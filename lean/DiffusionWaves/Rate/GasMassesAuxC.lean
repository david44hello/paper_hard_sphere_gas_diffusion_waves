-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Kinetic.FluidBoundsAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# The mean of a gas at late times

The density and the momentum of the mean are smooth in `x`, their derivatives are integrable, and the moments of the mean are those of its fluid.
-/

namespace DiffusionWaves.GM

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux DiffusionWaves.FB

open scoped ENNReal Topology

/-- The mean of functions that are integrable in `x`, uniformly in `t`, is integrable in `x`. -/
lemma mol_int {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {Q : ℝ → ℝ → ℝ} (hQ : Measurable (Function.uncurry Q)) {t : ℝ} {B : ℝ≥0∞} (hB : B < ⊤)
    (hb : ∀ r ∈ Icc (t - 1) t, (∫⁻ x, ‖Q r x‖ₑ) ≤ B) : Integrable (Mol α β Q t) := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q => α q.2.1 * β q.2.2 * Q (t - q.2.1) (q.1 - q.2.2)
  have mα : Measurable α := hα.smooth.continuous.measurable
  have mβ : Measurable β := hβ.smooth.continuous.measurable
  have iα : Integrable α := hα.smooth.continuous.integrable_of_hasCompactSupport hα.compact
  have iβ : Integrable β := hβ.smooth.continuous.integrable_of_hasCompactSupport hβ.compact
  have mF : Measurable F := ((mα.comp (by fun_prop)).mul (mβ.comp (by fun_prop))).mul
    (hQ.comp (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) => (t - q.2.1, q.1 - q.2.2)))
  have iab : Integrable (fun r : ℝ × ℝ => α r.1 * β r.2) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := iα.mul_prod iβ
  have iF : Integrable F ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    refine ⟨mF.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ mF.eNorm.aemeasurable]
    refine lt_of_le_of_lt (b := ∫⁻ r : ℝ × ℝ, ‖α r.1 * β r.2‖ₑ * B ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) ?_ ?_
    · refine lintegral_mono fun r => ?_
      simp only [F, eNorm_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
      by_cases hr : r.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)
      · refine mul_le_mul_right ?_ _
        have e := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x => ‖Q (t - r.1) x‖ₑ) r.2
        exact e.le.trans (hb _ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      · rw [hα.supp _ hr]; simp
    · rw [lintegral_mul_const' _ _ hB.ne]
      exact ENNReal.mul_lt_top iab.2 hB
  refine iF.integral_prod_left.congr ?_
  filter_upwards [iF.prod_right_ae] with x hx
  exact integral_prod _ hx

/-- The moments of the excess of the mean over the fiber. -/
def Cell (g : Vec3 → ℝ) : Prop :=
  Integrable (fun v => g v - stdGas v) volume ∧ (∀ j : Fin 3, Integrable (fun v => (g v - stdGas v) * v j) volume) ∧
  Integrable (fun v => (g v - stdGas v) * ‖v‖ ^ 2) volume ∧ (∫ v, g v - stdGas v) = dens g - 1 ∧
  (∀ j : Fin 3, (∫ v, (g v - stdGas v) * v j) = dens g * meanV g j) ∧
  (∫ v, (g v - stdGas v) * ‖v‖ ^ 2) = 3 * (dens g * tempV g - 1) + dens g * ‖meanV g‖ ^ 2

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma cell_of (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (x : ℝ) :
    0 < tempV (fun v => moll f t (x, v)) ∧ Cell (fun v => moll f t (x, v)) := by
  obtain ⟨s1, s2, s3, -⟩ := h.state hε ht x
  obtain ⟨r1, r2, r3⟩ := h.rlo hε t x
  have hr : rhx (mm a b f) t x ≠ 0 := by linarith
  have hP := h.DM_pbd t x
  have e : ∀ᵐ v : Vec3, moll f t (x, v) - stdGas v = DM a b f t x v := by
    filter_upwards [h.moll_eq t x ht] with v hv
    rw [hv]; ring
  have i := fun k => mF_int hP h.hp k
  have m := fun k => h.DM_mom t x k
  unfold mF at m
  have key : ∀ k : Fin 9, Integrable (fun v => (moll f t (x, v) - stdGas v) * phi k v) volume ∧
      (∫ v, (moll f t (x, v) - stdGas v) * phi k v) = mm a b f k t x := by
    intro k
    have e' : (fun v => DM a b f t x v * phi k v) =ᵐ[volume] fun v => (moll f t (x, v) - stdGas v) * phi k v := by
      filter_upwards [e] with v hv
      rw [hv]
    exact ⟨(i k).congr e', by rw [← integral_congr_ae e', m k]⟩
  have p0 : phi 0 = fun _ => 1 := rfl
  have p1 : phi 1 = fun v => v 0 := rfl
  have p2 : phi 2 = fun v => v 1 := rfl
  have p3 : phi 3 = fun v => v 2 := rfl
  have p4 : phi 4 = fun v => ‖v‖ ^ 2 := rfl
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  have k4 := key 4
  simp only [p0, mul_one] at k0
  simp only [p1] at k1
  simp only [p2] at k2
  simp only [p3] at k3
  simp only [p4] at k4
  have u0 : ux (mm a b f) 0 t x = (rhx (mm a b f) t x)⁻¹ * mm a b f 1 t x := rfl
  have u1 : ux (mm a b f) 1 t x = (rhx (mm a b f) t x)⁻¹ * mm a b f 2 t x := rfl
  have u2 : ux (mm a b f) 2 t x = (rhx (mm a b f) t x)⁻¹ * mm a b f 3 t x := rfl
  refine ⟨by rw [s3]; linarith, k0.1, ?_, k4.1, ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact k1.1
    · exact k2.1
    · exact k3.1
  · rw [k0.2, s1]; unfold rhx; ring
  · intro j
    rw [s1, s2 j]
    fin_cases j
    · refine k1.2.trans ?_
      change _ = rhx (mm a b f) t x * ux (mm a b f) 0 t x
      rw [u0, mul_inv_cancel_left₀ hr]
    · refine k2.2.trans ?_
      change _ = rhx (mm a b f) t x * ux (mm a b f) 1 t x
      rw [u1, mul_inv_cancel_left₀ hr]
    · refine k3.2.trans ?_
      change _ = rhx (mm a b f) t x * ux (mm a b f) 2 t x
      rw [u2, mul_inv_cancel_left₀ hr]
  · have hn : ‖meanV (fun v => moll f t (x, v))‖ ^ 2 = nU (ux (mm a b f)) t x := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, s2]
      unfold nU; ring
    rw [k4.2, hn, s1, s3]
    unfold thx
    field_simp
    ring

/-- The density of the mean and the derivative of the mass coordinate. -/
lemma mass_deriv (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (ts x : ℝ) :
    HasDerivAt (massY ts f t) (dens fun v => moll f t (x, v)) x := by
  have e : (fun x => dens fun v => moll f t (x, v)) = rhx (mm a b f) t := funext fun x => (h.state hε ht x).1
  have hs : ContDiff ℝ (⊤ : ℕ∞) (mm a b f 0 t) :=
    (mol_smooth ts_chi ts_chi (h.qm_av 0)).comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous (fun x => dens fun v => moll f t (x, v)) := by
    rw [e]; exact continuous_const.add hs.continuous
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact h1.sub_const _

/-- The derivatives of the density and of the momentum are integrable. -/
lemma dens_deriv (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) {t : ℝ} (ht : t ∈ Ico (a + 1) b) {B : ℝ≥0∞} (hB : B < ⊤)
    (hb : ∀ r ∈ Icc (t - 1) t, (∫⁻ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * (f r z - eqGas 1 0 1 z)‖ₑ) ≤ B) :
    Differentiable ℝ (fun x => dens fun v => moll f t (x, v)) ∧
    Differentiable ℝ (fun x => (dens fun v => moll f t (x, v)) * meanV (fun v => moll f t (x, v)) 0) ∧
    Integrable (deriv (fun x => dens fun v => moll f t (x, v))) volume ∧
    Integrable (deriv (fun x => (dens fun v => moll f t (x, v)) * meanV (fun v => moll f t (x, v)) 0)) volume := by
  have e0 : (fun x => dens fun v => moll f t (x, v)) = fun x => 1 + mm a b f 0 t x := funext fun x => (h.state hε ht x).1
  have e1 : (fun x => (dens fun v => moll f t (x, v)) * meanV (fun v => moll f t (x, v)) 0) = mm a b f 1 t := by
    funext x
    obtain ⟨s1, s2, -⟩ := h.state hε ht x
    have hr : rhx (mm a b f) t x ≠ 0 := by linarith [(h.rlo hε t x).1]
    rw [s1, s2 0]
    change rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 1 t x) = _
    rw [mul_inv_cancel_left₀ hr]
  have hs : ∀ k, Differentiable ℝ (mm a b f k t) := fun k =>
    ((mol_smooth ts_chi ts_chi (h.qm_av k)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hp : ∀ k : Fin 9, k = 0 ∨ k = 1 → ∀ v : Vec3, |phi k v| ≤ 1 + ‖v‖ ^ 2 := by
    intro k hk v
    rcases hk with rfl | rfl
    · change |(1 : ℝ)| ≤ _
      rw [abs_one]; linarith [sq_nonneg ‖v‖]
    · change |v 0| ≤ _
      have h1 := LinInv.coord_le v 0
      nlinarith [sq_nonneg (‖v‖ - 1)]
  have hd : ∀ k : Fin 9, k = 0 ∨ k = 1 → Integrable (deriv (mm a b f k t)) volume := by
    intro k hk
    have e : deriv (mm a b f k t) = Mol chi (deriv chi) (qm a b f k) t :=
      congrFun (mol_dy ts_chi ts_chi (h.qm_av k)) t
    rw [e]
    refine mol_int ts_chi ts_chi.deriv (qm_meas h.sol.meas k) hB fun r hr => ?_
    have hr' : r ∈ Ico a b := ⟨by linarith [ht.1, hr.1], lt_of_le_of_lt hr.2 ht.2⟩
    refine le_trans ?_ (hb r hr)
    have mG : Measurable fun z : Phase => ‖(1 + ‖z.2‖ ^ 2) * (f r z - eqGas 1 0 1 z)‖ₑ := by
      have h1 : Measurable (f r) := measurable_curry_left h.sol.meas r
      have h2 : Measurable (eqGas 1 0 1) := CorrAux.continuous_stdGas.measurable.comp measurable_snd
      exact ((by fun_prop : Measurable fun z : Phase => 1 + ‖z.2‖ ^ 2).mul (h1.sub h2)).eNorm
    rw [Measure.volume_eq_prod, lintegral_prod _ mG.aemeasurable]
    refine lintegral_mono fun x => ?_
    unfold qm mF
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
    have e2 : DD a b f r (x, v) = f r (x, v) - eqGas 1 0 1 (x, v) := by
      unfold DD; rw [indicator_of_mem hr']; rfl
    dsimp only
    rw [e2, eNorm_mul, eNorm_mul, mul_comm]
    refine mul_le_mul_left ?_ _
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hp k hk v).trans (le_abs_self _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; exact (hs 0).const_add 1
  · rw [e1]; exact hs 1
  · rw [e0]
    have : deriv (fun x => 1 + mm a b f 0 t x) = deriv (mm a b f 0 t) := by
      funext x; exact deriv_const_add 1
    rw [this]; exact hd 0 (Or.inl rfl)
  · rw [e1]; exact hd 1 (Or.inr rfl)

/-- **The mean at late times.** -/
theorem moll_regular {p A : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hA : ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A * t ^ (-(1 / 2) : ℝ)))
    (hc : ∀ b ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 b,
      (∫⁻ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * (f s z - eqGas 1 0 1 z)‖ₑ) ≤ ENNReal.ofReal B) (ts : ℝ) :
    ∀ᶠ t in atTop, (∀ x, 1 / 2 ≤ dens fun v => moll f t (x, v)) ∧
      (∀ x, HasDerivAt (massY ts f t) (dens fun v => moll f t (x, v)) x) ∧
      Differentiable ℝ (fun x => dens fun v => moll f t (x, v)) ∧
      Differentiable ℝ (fun x => (dens fun v => moll f t (x, v)) * meanV (fun v => moll f t (x, v)) 0) ∧
      Integrable (deriv (fun x => dens fun v => moll f t (x, v))) volume ∧
      Integrable (deriv (fun x => (dens fun v => moll f t (x, v)) * meanV (fun v => moll f t (x, v)) 0)) volume ∧
      ∀ x, 0 < tempV (fun v => moll f t (x, v)) ∧ Cell (fun v => moll f t (x, v)) := by
  have hq := cq_nonneg p
  let ε : ℝ := 1 / (50 * (cq p + 1))
  have hε0 : 0 < ε := by positivity
  have hε : cq p * ε ≤ 1 / 50 := by
    simp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlim : Tendsto (fun t : ℝ => A * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul A
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε0))
  let a := max 1 a₁
  have ha1 : 1 ≤ a := le_max_left _ _
  filter_upwards [eventually_ge_atTop (a + 1)] with t ht
  have h : Gs p ε a (t + 3) f f₀ := ⟨hp, by linarith, by linarith, hε0.le, hf, fun s hs =>
    (hA s (ha1.trans hs.1)).trans (ENNReal.ofReal_le_ofReal (ha₁ s ((le_max_right _ _).trans hs.1)).le)⟩
  have htI : t ∈ Ico (a + 1) (t + 3) := ⟨ht, by linarith⟩
  obtain ⟨B, _, hB⟩ := hc t (by linarith)
  obtain ⟨d1, d2, d3, d4⟩ := dens_deriv h hε htI (B := ENNReal.ofReal B) ENNReal.ofReal_lt_top
    fun r hr => hB r ⟨by linarith [hr.1], hr.2⟩
  exact ⟨fun x => by rw [(h.state hε htI x).1]; exact (h.rlo hε t x).1, fun x => mass_deriv h hε htI ts x, d1, d2, d3, d4,
    fun x => cell_of h hε htI x⟩

end DiffusionWaves.GM
