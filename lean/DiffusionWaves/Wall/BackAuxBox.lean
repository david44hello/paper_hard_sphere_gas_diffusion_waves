-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.BackAuxCol

public import DiffusionWaves.Wall.GrowthAuxHit

public import DiffusionWaves.Wall.GrowthAuxFlux

public import DiffusionWaves.Wall.UniqueAuxA

public import GasFollowsEuler.Steps.GoodTimesAuxLib

import Mathlib.Tactic

@[expose] public section

/-! # The mass of the difference in boxes of space and time -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

/-- A solution that is close to `M` in the times `[a₀, t]`. -/
structure Near (p α ρ θ a₀ t B : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  sol : IsWallSolution p α ρ θ (Ici 0) f f₀
  a0 : 0 ≤ a₀
  at_ : a₀ ≤ t
  B0 : 0 < B
  B1 : B ≤ 1
  bd : ∀ s ∈ Icc a₀ t, mirrorNorm p (fun z => f s z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal B

/-- The difference divided by its size. -/
noncomputable def dn (ρ θ B : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ := B⁻¹ * |f s z - maxwellian ρ 0 θ z.2|

variable {p α ρ θ a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

theorem maxw_meas (ρ θ : ℝ) : Measurable (maxwellian ρ 0 θ) := by unfold maxwellian; fun_prop

theorem ang_meas : Measurable ang := by unfold ang angR; fun_prop

theorem dn_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (dn ρ θ B f)) :=
  ((hf.sub ((maxw_meas ρ θ).comp measurable_snd.snd)).abs).const_mul _

theorem dn_nn (hB : 0 < B) (s : ℝ) (z : Phase) : 0 ≤ dn ρ θ B f s z := mul_nonneg (inv_nonneg.2 hB.le) (abs_nonneg _)

theorem Near.dn_ae (h : Near p α ρ θ a₀ t B f f₀) {s : ℝ} (hs : s ∈ Icc a₀ t) :
    ∀ᵐ z : Phase ∂volume, 0 < z.1 → ang z.2 ^ p * dn ρ θ B f s z ≤ 1 := by
  filter_upwards [norm_ae h.B0.le (h.bd s hs)] with z hz h0
  calc _ = B⁻¹ * (ang z.2 ^ p * |f s z - eqGas ρ 0 θ z|) := by unfold dn eqGas; ring
    _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hz h0) (inv_nonneg.2 h.B0.le)
    _ = 1 := inv_mul_cancel₀ h.B0.ne'

theorem sum_units {G : ℝ → ℝ≥0∞} {c : ℝ≥0∞} {x : ℝ} : ∀ n : ℕ, (∀ i : ℕ, i < n → (∫⁻ r in Ioo (x + i) (x + i + 1), G r) ≤ c) →
    (∫⁻ r in Ioc x (x + n), G r) ≤ n * c := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih fun i hi => h i (hi.trans n.lt_succ_self)
    have h2 := h n n.lt_succ_self
    have h3 : Ioc x (x + (n + 1 : ℕ)) ⊆ Ioc x (x + n) ∪ Ioc (x + n) (x + n + 1) := by
      intro r hr
      rcases le_or_gt r (x + n) with h' | h'
      · exact Or.inl ⟨hr.1, h'⟩
      · refine Or.inr ⟨h', ?_⟩
        have := hr.2; push_cast at this; linarith
    refine (lintegral_mono_set h3).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (a := x + n) (b := x + n + 1))]
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add h1 h2

theorem swap_box {H : ℝ → Phase → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) (I A : Set ℝ) :
    (∫⁻ r in I, ∫⁻ z in A ×ˢ (univ : Set Vec3), H r z) = ∫⁻ x in A, ∫⁻ r in I, ∫⁻ v : Vec3, H r (x, v) := by
  have h1 : ∀ r, (∫⁻ z in A ×ˢ (univ : Set Vec3), H r z) = ∫⁻ x in A, ∫⁻ v : Vec3, H r (x, v) := fun r => by
    rw [restrict_strip, lintegral_prod (fun z : ℝ × Vec3 => H r z) (hH.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp only [h1]
  refine lintegral_lintegral_swap ?_
  have h2 : Measurable fun k : (ℝ × ℝ) × Vec3 => H k.1.1 (k.1.2, k.2) :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact h2.lintegral_prod_right'.aemeasurable

/-- The mass of the difference in a box of space and time. -/
theorem box_mass (hp : 6 < p) (T N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₂ ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ {α ρ θ a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Near p α ρ θ a₀ t B f f₀ → t = a₀ + T →
      (∀ s ∈ Icc (a₀ + 1) t, ∀ x₀ ≥ (0 : ℝ), (∫⁻ r in Ioo (s - 1) s, ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R₂,
        ENNReal.ofReal (dn ρ θ B f r z)) ≤ ENNReal.ofReal κ) →
      ∀ x₁ ≥ (0 : ℝ), (∫⁻ r in Ioc a₀ t, ∫⁻ z in Icc x₁ (x₁ + N) ×ˢ (univ : Set Vec3), ENNReal.ofReal (dn ρ θ B f r z)) ≤ ENNReal.ofReal ε := by
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hI4 : Integrable (fun w : Vec3 => ang w ^ (-4 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  let κ := ε / (2 * (T * N + 1))
  have hκ : 0 < κ := by unfold κ; positivity
  let R₂ := I / κ + 1
  have hR₂ : 1 ≤ R₂ := by
    unfold R₂
    have : 0 ≤ I / κ := by positivity
    linarith
  have hR0 : 0 < R₂ := by linarith
  have hRI : R₂⁻¹ * I ≤ κ := by
    rw [inv_mul_le_iff₀ hR0]
    have : κ * R₂ = I + κ := by unfold R₂; field_simp
    linarith
  refine ⟨R₂, hR₂, κ, hκ, ?_⟩
  intro α ρ θ a₀ t B f f₀ h ht hm x₁ hx₁
  have hdm : Measurable (Function.uncurry fun r z => ENNReal.ofReal (dn ρ θ B f r z)) := (dn_meas h.sol.meas).ennreal_ofReal
  have hunit : ∀ s ∈ Icc (a₀ + 1) t, ∀ x₀ ≥ (0 : ℝ), (∫⁻ r in Ioo (s - 1) s, ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (dn ρ θ B f r z)) ≤ ENNReal.ofReal (2 * κ) := by
    intro s hs x₀ hx₀
    have h1 : ∀ r ∈ Ioo (s - 1) s, (∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (dn ρ θ B f r z)) ≤
        (∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R₂, ENNReal.ofReal (dn ρ θ B f r z)) + ENNReal.ofReal κ := by
      intro r hr
      have hrI : r ∈ Icc a₀ t := ⟨by linarith [hs.1, hr.1], hr.2.le.trans hs.2⟩
      have hsub : Ioo x₀ (x₀ + 1) ×ˢ (univ : Set Vec3) ⊆
          (Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R₂) ∪ (Ioo x₀ (x₀ + 1) ×ˢ (Metric.ball (0 : Vec3) R₂)ᶜ) := by
        rw [← prod_union, union_compl_self]
      refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_))
      have h2 : (∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (Metric.ball (0 : Vec3) R₂)ᶜ, ENNReal.ofReal (dn ρ θ B f r z)) ≤
          ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (Metric.ball (0 : Vec3) R₂)ᶜ, ENNReal.ofReal (R₂⁻¹ * ang z.2 ^ (-4 : ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (h.dn_ae hrI), ae_restrict_mem (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet.compl)] with z hz hzI
        refine ENNReal.ofReal_le_ofReal ?_
        have hx : 0 < z.1 := lt_of_le_of_lt hx₀ hzI.1.1
        have hv : R₂ ≤ ‖z.2‖ := by have := hzI.2; simpa using this
        have h3 := hz hx
        have h4 : R₂ ≤ ang z.2 := hv.trans (norm_le_ang _)
        have hap := ang_pos z.2
        have h5 : ang z.2 ^ (4 : ℝ) * |R₂ * dn ρ θ B f r z| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg hR0.le (dn_nn h.B0 _ _))]
          refine le_trans ?_ h3
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (dn_nn h.B0 _ _)
          calc ang z.2 ^ (4 : ℝ) * R₂ ≤ ang z.2 ^ (4 : ℝ) * ang z.2 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hap.le _)
            _ = ang z.2 ^ (4 + 1 : ℝ) := by rw [Real.rpow_add hap, Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_ang _) (by linarith)
        have h6 := (le_abs_self _).trans (GoodTimesAux.core_weight_unwrap h5)
        rw [le_inv_mul_iff₀ hR0]
        linarith
      refine h2.trans ((lintegral_mono_set (prod_mono le_rfl (subset_univ _))).trans ?_)
      have hg : Measurable fun v : Vec3 => ENNReal.ofReal (R₂⁻¹ * ang v ^ (-4 : ℝ)) := ((ang_meas.pow_const _).const_mul _).ennreal_ofReal
      rw [restrict_strip, lintegral_prod (fun z : ℝ × Vec3 => ENNReal.ofReal (R₂⁻¹ * ang z.2 ^ (-4 : ℝ))) (hg.comp measurable_snd).aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
      rw [show x₀ + 1 - x₀ = 1 by ring, ENNReal.ofReal_one, mul_one,
        ← ofReal_integral_eq_lintegral_ofReal (hI4.const_mul _) (Eventually.of_forall fun w => mul_nonneg (inv_nonneg.2 hR0.le) (Real.rpow_nonneg (ang_pos w).le _)),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal hRI
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo, show s - (s - 1) = 1 by ring, ENNReal.ofReal_one, mul_one,
      two_mul, ENNReal.ofReal_add hκ.le hκ.le]
    exact add_le_add (hm s hs x₀ hx₀) le_rfl
  have hspace : ∀ s ∈ Icc (a₀ + 1) t, (∫⁻ r in Ioo (s - 1) s, ∫⁻ z in Ioc x₁ (x₁ + N) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (dn ρ θ B f r z)) ≤ N * ENNReal.ofReal (2 * κ) := by
    intro s hs
    rw [swap_box hdm]
    refine sum_units N fun i _ => ?_
    rw [← swap_box hdm]
    exact hunit s hs _ (by positivity)
  have htime : (∫⁻ r in Ioc a₀ (a₀ + T), ∫⁻ z in Ioc x₁ (x₁ + N) ×ˢ (univ : Set Vec3), ENNReal.ofReal (dn ρ θ B f r z)) ≤
      T * (N * ENNReal.ofReal (2 * κ)) := by
    refine sum_units T fun i hi => ?_
    have h1 : ((i : ℝ) + 1) ≤ T := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have h2 := hspace (a₀ + i + 1) ⟨by linarith, by rw [ht]; linarith⟩
    rwa [show a₀ + i + 1 - 1 = a₀ + (i : ℝ) by ring] at h2
  rw [swap_box hdm, ← setLIntegral_congr (Ioc_ae_eq_Icc (a := x₁) (b := x₁ + N)), ← swap_box hdm, ht]
  refine htime.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : κ * (2 * (T * N + 1)) = ε := by unfold κ; field_simp
  have h2 : (T : ℝ) * (N * (2 * κ)) = κ * (2 * (T * N + 1)) - 2 * κ := by ring
  linarith

end DiffusionWaves.WallBack
