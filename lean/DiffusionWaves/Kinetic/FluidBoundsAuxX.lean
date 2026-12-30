-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxV

import Mathlib.Tactic

@[expose] public section

/-!
# The size of the smooth part at a point

It is bounded by the first five moments of the mean and by the derivatives.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-- The difference of a function at two points of the unit interval. -/
lemma slope_nn {F F' : ℝ → Vec3 → ℝ} (hd : ∀ z v, HasDerivAt (fun z => F z v) (F' z v) z) (hc : ∀ v, Continuous fun z => F' z v)
    (hm : Measurable fun q : ℝ × Vec3 => F' q.1 q.2) {x x₁ x₂ : ℝ} (h₁ : x₁ ∈ Icc (x - 1) x) (h₂ : x₂ ∈ Icc (x - 1) x) :
    nn 0 (fun v => F x₁ v - F x₂ v) ≤ ∫⁻ q in Icc (x - 1) x, nn 0 (F' q) := by
  have h1 : ∀ v, ‖F x₁ v - F x₂ v‖ₑ ≤ ∫⁻ q in Icc (x - 1) x, ‖F' q v‖ₑ := by
    intro v
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q v) ((hc v).intervalIntegrable _ _), intervalIntegral]
    have gen : ∀ y z : ℝ, y ∈ Icc (x - 1) x → z ∈ Icc (x - 1) x → ‖∫ q in Ioc y z, F' q v‖ₑ ≤ ∫⁻ q in Icc (x - 1) x, ‖F' q v‖ₑ :=
      fun y z hy hz => (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set fun r hr => ⟨hy.1.trans hr.1.le, hr.2.trans hz.2⟩)
    rcases le_total x₂ x₁ with h | h
    · rw [Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure, sub_zero]
      exact gen x₂ x₁ h₂ h₁
    · rw [Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure, zero_sub, eNorm_neg]
      exact gen x₁ x₂ h₁ h₂
  have h2 : ∀ v, ENNReal.ofReal (ang v ^ 0 * (F x₁ v - F x₂ v) ^ 2) ≤ ∫⁻ q in Icc (x - 1) x, ENNReal.ofReal (ang v ^ 0 * F' q v ^ 2) := by
    intro v
    simp only [pow_zero, one_mul, ofReal_sq_abs]
    exact (pow_le_pow_left (h1 v) 2).trans (ivl_sq (hm.comp measurable_prodMk_right).eNorm x)
  unfold nn
  refine (lintegral_mono h2).trans (le_of_eq ?_)
  refine lintegral_lintegral_swap ?_
  have : Measurable fun q : Vec3 × ℝ => ENNReal.ofReal (ang q.1 ^ 0 * F' q.2 q.1 ^ 2) := by
    have h3 : Measurable fun q : Vec3 × ℝ => F' q.2 q.1 := hm.comp measurable_swap
    simp only [pow_zero, one_mul]
    exact (h3.pow_const 2).ennreal_ofReal
  exact this.aemeasurable

lemma nn_sub (m : ℕ) {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g) : nn m (fun v => f v - g v) ≤ 2 * nn m f + 2 * nn m g := by
  have h := nn_add m (f := f) (g := fun v => (-1) * g v) hf (hg.const_mul _)
  rw [nn_smul] at h
  have e : (fun v => f v + -1 * g v) = fun v => f v - g v := by funext v; ring
  rw [e] at h
  simpa using h

lemma nn_tri {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g) : nn 0 f ≤ 2 * nn 0 (fun v => f v - g v) + 2 * nn 0 g := by
  have h := nn_add 0 (f := fun v => f v - g v) (g := g) (hf.sub hg) hg
  simpa only [sub_add_cancel] using h

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C)

include hS hT

lemma Dg_slope (j : ℕ) (r : ℝ) {x x₁ x₂ : ℝ} (h₁ : x₁ ∈ Icc (x - 1) x) (h₂ : x₂ ∈ Icc (x - 1) x) :
    nn 0 (fun v => Dg a T g j r x₁ v - Dg a T g j r x₂ v) ≤ ∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g (j + 1) r q) :=
  slope_nn (F := fun z v => Dg a T g j r z v) (fun z v => Dg_deriv hS hT j r z v) (fun v => (Dg_smooth hS hT (j + 1) r v).continuous)
    ((Dg_jm hS hT (j + 1)).comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (r, ((q.1, q.2) : Phase)))) h₁ h₂

include hγ hC

/-- The difference at two times. -/
lemma time_nn {t r : ℝ} (ht : t ∈ Icc (a + 1) T) (hr : r ∈ Icc (t - 1) t) (x : ℝ) : nn 0 (fun v => Dg a T g 0 t x v - Dg a T g 0 r x v) ≤
    4 * (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 t q)) + 4 * (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 r q)) +
      2 * bx (fun t x => nn 0 (Tc a T g s t x)) t x := by
  have htT : t ∈ Icc a T := ⟨by linarith [ht.1], ht.2⟩
  have hrT : r ∈ Icc a T := ⟨by linarith [ht.1, hr.1], hr.2.trans ht.2⟩
  have hx : x ∈ Icc (x - 1) x := ⟨by linarith, le_rfl⟩
  have jD := fun j r => (Dg_jm hS hT j).comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (r, ((q.1, q.2) : Phase)))
  have mD := fun j r x => Dg_meas hS hT j r x
  have mTc := Tc_jm hS hT
  set F : ℝ → Vec3 → ℝ := fun z v => Dg a T g 0 t z v - Dg a T g 0 r z v with hF
  set I := ∫⁻ q in Icc (x - 1) x, nn 0 (fun v => Dg a T g 1 t q v - Dg a T g 1 r q v) with hI
  have h1 : ∀ y ∈ Icc (x - 1) x, nn 0 (fun v => F x v - F y v) ≤ I := fun y hy =>
    slope_nn (fun z v => (Dg_deriv hS hT 0 t z v).sub (Dg_deriv hS hT 0 r z v))
      (fun v => (Dg_smooth hS hT 1 t v).continuous.sub (Dg_smooth hS hT 1 r v).continuous) ((jD 1 t).sub (jD 1 r)) hx hy
  have h2 : ∀ᵐ y : ℝ, nn 0 (F y) ≤ ∫⁻ z in Icc (t - 1) t, nn 0 (Tc a T g s z y) := by
    filter_upwards [g_time_ae hS hT hγ hC htT, g_time_ae hS hT hγ hC hrT] with y e1 e2
    obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
    have mv : ∀ v, Measurable fun z => Tc a T g s z y v := fun v => mTc.comp (by fun_prop : Measurable fun z : ℝ => (z, ((y, v) : Phase)))
    have h3 : ∀ᵐ v : Vec3, ENNReal.ofReal (ang v ^ 0 * F y v ^ 2) ≤ ∫⁻ z in Icc (t - 1) t, ENNReal.ofReal (ang v ^ 0 * Tc a T g s z y v ^ 2) := by
      filter_upwards [e1, e2] with v f1 f2
      have ii : ∀ y' z' : ℝ, IntervalIntegrable (fun z => Tc a T g s z y v) volume y' z' := fun y' z' => by
        rw [intervalIntegrable_iff]
        exact Integrable.mono' (g := fun _ => K * ang v) (integrableOn_const (by simp [uIoc])) (mv v).aestronglyMeasurable
          (Eventually.of_forall fun z => (hb z y v).1)
      simp only [pow_zero, one_mul, ofReal_sq_abs]
      have h4 : ‖F y v‖ₑ ≤ ∫⁻ z in Icc (t - 1) t, ‖Tc a T g s z y v‖ₑ := by
        simp only [hF]
        rw [f1, f2, intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _), intervalIntegral.integral_of_le hr.2]
        exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set fun z hz => ⟨hr.1.trans hz.1.le, hz.2⟩)
      exact (pow_le_pow_left h4 2).trans (ivl_sq (mv v).eNorm t)
    unfold nn
    refine (lintegral_mono_ae h3).trans (le_of_eq ?_)
    refine lintegral_lintegral_swap ?_
    have : Measurable fun q : Vec3 × ℝ => ENNReal.ofReal (ang q.1 ^ 0 * Tc a T g s q.2 y q.1 ^ 2) := by
      have h3 : Measurable fun q : Vec3 × ℝ => Tc a T g s q.2 y q.1 := mTc.comp (by fun_prop : Measurable fun q : Vec3 × ℝ => (q.2, ((y, q.1) : Phase)))
      simp only [pow_zero, one_mul]
      exact (h3.pow_const 2).ennreal_ofReal
    exact this.aemeasurable
  have mFx : ∀ z, Measurable (F z) := fun z => (mD 0 t z).sub (mD 0 r z)
  have h5 : ∀ᵐ y : ℝ, y ∈ Icc (x - 1) x → nn 0 (F x) ≤ 2 * I + 2 * ∫⁻ z in Icc (t - 1) t, nn 0 (Tc a T g s z y) := by
    filter_upwards [h2] with y hy hyI
    exact (nn_tri (mFx x) (mFx y)).trans (add_le_add (mul_le_mul_right (h1 y hyI) _) (mul_le_mul_right hy _))
  have hv : volume (Icc (x - 1) x) = 1 := by rw [Real.volume_Icc]; norm_num
  have mTT : Measurable fun z : ℝ × ℝ => nn 0 (Tc a T g s z.2 z.1) := (jm_nn mTc 0).comp measurable_swap
  have h6 : nn 0 (F x) ≤ 2 * I + 2 * bx (fun t x => nn 0 (Tc a T g s t x)) t x := by
    calc nn 0 (F x) = ∫⁻ y in Icc (x - 1) x, nn 0 (F x) := by
          simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv, mul_one]
      _ ≤ ∫⁻ y in Icc (x - 1) x, (2 * I + 2 * ∫⁻ z in Icc (t - 1) t, nn 0 (Tc a T g s z y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h5] with y hy h7
          exact h7 hy
      _ = 2 * I + 2 * ∫⁻ y in Icc (x - 1) x, ∫⁻ z in Icc (t - 1) t, nn 0 (Tc a T g s z y) := by
          have e : (∫⁻ y in Icc (x - 1) x, 2 * ∫⁻ z in Icc (t - 1) t, nn 0 (Tc a T g s z y)) =
              2 * ∫⁻ y in Icc (x - 1) x, ∫⁻ z in Icc (t - 1) t, nn 0 (Tc a T g s z y) := lintegral_const_mul' _ _ (by norm_num)
          rw [lintegral_add_left measurable_const, e]
          simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv, mul_one]
      _ = _ := by rw [lintegral_lintegral_swap mTT.aemeasurable]; rfl
  have h7 : I ≤ 2 * (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 t q)) + 2 * ∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 r q) := by
    have m1 : Measurable fun q => nn 0 (Dg a T g 1 t q) := (jm_nn (Dg_jm hS hT 1) 0).comp measurable_prodMk_left
    rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num), ← lintegral_add_left (m1.const_mul 2)]
    exact lintegral_mono fun q => nn_sub 0 (mD 1 t q) (mD 1 r q)
  refine h6.trans ?_
  calc _ ≤ 2 * (2 * (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 t q)) + 2 * ∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 r q)) +
        2 * bx (fun t x => nn 0 (Tc a T g s t x)) t x := by gcongr
    _ = _ := by ring

end Kin

/-- The integral with the weight of the mean. -/
lemma ker_lint {A : ℝ} (hk : ∀ t x, ∀ p : ℝ × ℝ, |chi (t - p.1) * chi (x - p.2)| ≤ (Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun _ => A) p)
    {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t x : ℝ) :
    (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (chi (t - w.1) * chi (x - w.2)) * P w.1 w.2) ≤ ENNReal.ofReal A * bx P t x := by
  rw [bx_eq hP, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  refine lintegral_mono fun w => ?_
  have h1 := hk t x w
  by_cases hb : w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
  · rw [indicator_of_mem hb] at h1 ⊢
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h1)) _
  · rw [indicator_of_notMem hb] at h1 ⊢
    rw [abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))]; simp

lemma ker_one (t x : ℝ) : (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (chi (t - w.1) * chi (x - w.2))) = 1 := by
  obtain ⟨A, hA, hk⟩ := ker_box ts_chi ts_chi
  have mκ := ker_meas ts_chi ts_chi t x
  have iκ : Integrable fun w : ℝ × ℝ => chi (t - w.1) * chi (x - w.2) :=
    (box_int A t x).mono' mκ.aestronglyMeasurable (Eventually.of_forall fun w => hk t x w)
  rw [← ofReal_integral_eq_lintegral_ofReal iκ (Eventually.of_forall fun w => mul_nonneg (chi_nonneg _) (chi_nonneg _)),
    Measure.volume_eq_prod, integral_prod_mul (fun r => chi (t - r)) (fun q => chi (x - q)), e1chi, e1chi, one_mul, ENNReal.ofReal_one]

/-- The integral over a unit interval, as a function of the square. -/
lemma bx_line {P : ℝ → ℝ → ℝ≥0∞} (t x : ℝ) : bx (fun r _ => ∫⁻ q in Icc (x - 1) x, P r q) t x = bx P t x := by
  unfold bx
  refine lintegral_congr fun r => ?_
  have hv : volume (Icc (x - 1) x) = 1 := by rw [Real.volume_Icc]; norm_num
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv, mul_one]

/-- **The size of the smooth part at a point.** -/
theorem g_size (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ ε₁ > (0 : ℝ),
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C →
      ∀ η : ℝ, η ≤ ε₁ → ∀ t ∈ Icc (a + 1) T, (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x,
        nn 0 (Dg a T g 0 t x) ≤ K * (bx (pT a T g s) t x + bx (pG a T g 1) t x + bx (pS a T s) t x + bx (pR p a T d₁) t x +
          (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 t q)) + ∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≤ 4), ENNReal.ofReal (mm a b f j t x ^ 2)) := by
  obtain ⟨A, hA, hk⟩ := ker_box ts_chi ts_chi
  obtain ⟨K₁, hK₁, ε₁, hε₁, pt⟩ := point_est H hV
  obtain ⟨Kt, hKt, tt⟩ := TT_nn
  obtain ⟨Ko, hKo, hosc⟩ := osc_sq
  obtain ⟨K₀, hK₀, hd0⟩ := mol_dm_sq hp 0
  set α := ENNReal.ofReal A with hα
  have hαt : α ≠ ⊤ := ENNReal.ofReal_ne_top
  set K : ℝ≥0∞ := 16 + (16 + 4) * α + 8 * Kt + 2 * K₁ * α + 2 * K₁ * (5 * (2 * Ko)) + 2 * K₁ * (5 * (4 * K₀)) + 2 * K₁ * (5 * 4) with hK
  have hKtop : K ≠ ⊤ := by
    have h2 := ENNReal.mul_ne_top (a := 2) (by norm_num) hK₁
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hαt⟩, ENNReal.mul_ne_top (by norm_num) hKt⟩, ENNReal.mul_ne_top h2 hαt⟩,
      ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hKo))⟩,
      ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hK₀))⟩, ENNReal.mul_ne_top h2 (by norm_num)⟩
  refine ⟨K, hKtop, ε₁, hε₁, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη t ht hDc x => ?_⟩
  obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
  obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
  have mD := fun j r x => Dg_meas hS hT j r x
  have mT : Measurable (Function.uncurry (pT a T g s)) := by
    have : Jm fun t x v => Tc a T g s t x v - Proj (Tc a T g s t x) v := (Tc_jm hS hT).sub (jm_Proj (Tc_jm hS hT))
    exact jm_nn this 0
  have mS : Measurable (Function.uncurry (pS a T s)) := jm_nn (Ds_jm hS hT) 0
  have mG : Measurable (Function.uncurry (pG a T g 1)) := jm_nn (Dg_jm hS hT 1) 1
  have mG0 : Measurable (Function.uncurry fun t x => nn 0 (Dg a T g 1 t x)) := jm_nn (Dg_jm hS hT 1) 0
  set bT := bx (pT a T g s) t x with hbT
  set bS := bx (pS a T s) t x with hbS
  set bG := bx (pG a T g 1) t x with hbG
  set bRr := bx (pR p a T d₁) t x with hbR
  set L := ∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 t q) with hL
  set Smm := ∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≤ 4), ENNReal.ofReal (mm a b f j t x ^ 2) with hSmm
  set M : Fin 9 → ℝ := fun k => Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x with hM
  have bD : bx (fun t x => nn 0 (Dg a T g 1 t x)) t x ≤ bG := bx_mono fun r _ y => nn_mono (by norm_num) _
  set κ : ℝ × ℝ → ℝ := fun w => chi (t - w.1) * chi (x - w.2) with hκ
  have mκ : Measurable κ := ker_meas ts_chi ts_chi t x
  -- the derivative in the time
  have bTc : bx (fun t x => nn 0 (Tc a T g s t x)) t x ≤ Kt * (bT + bG + bS) := by
    have h2 : ∀ r y, nn 0 (Tc a T g s r y) ≤ Kt * (pT a T g s r y + pG a T g 1 r y + pS a T s r y) := fun r y => by
      have eT : Tc a T g s r y = TT (Dg a T g 0 r y) (Dg a T g 1 r y) (Dg a T s 0 r y) := by unfold Tc; rfl
      have := (tt B₀ _ _ _ (h0 r y) (h1 r y).pg (Ds_pg hS hT hγ hC r y)).2
      unfold pT pS pG
      rw [eT]
      refine this.trans (mul_le_mul_right ?_ _)
      gcongr
      exact nn_mono (by norm_num) _
    refine (bx_mono fun r _ y => h2 r y).trans (le_of_eq ?_)
    have m2 : Measurable (Function.uncurry fun r y => pT a T g s r y + pG a T g 1 r y) := mT.add mG
    rw [bx_const_mul hKt, bx_add m2, bx_add mT]
  -- the bound at a point of the square
  set W : ℝ → ℝ → ℝ≥0∞ := fun r y => (16 + 4) * (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 r q)) +
    2 * K₁ * (pT a T g s r y + pG a T g 1 r y + pS a T s r y) with hW
  set Sc : ℝ × ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (m5 (Dg a T g 0 w.1 w.2)) with hSc
  have ptw : ∀ w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x, nn 0 (Dg a T g 0 t x) ≤ (16 * L + 8 * bx (fun t x => nn 0 (Tc a T g s t x)) t x) +
      (W w.1 w.2 + 2 * K₁ * Sc w) := by
    intro w hw
    have hx : x ∈ Icc (x - 1) x := ⟨by linarith, le_rfl⟩
    have a1 := nn_tri (mD 0 t x) (mD 0 w.1 w.2)
    have a2 := (pt hS hT hγ hC η hη w.1 w.2 (hDc w.1 hw.1 w.2)).2.1
    have a3 : nn 0 (fun v => Dg a T g 0 t x v - Dg a T g 0 w.1 w.2 v) ≤ 2 * nn 0 (fun v => Dg a T g 0 t x v - Dg a T g 0 w.1 x v) +
        2 * nn 0 (fun v => Dg a T g 0 w.1 x v - Dg a T g 0 w.1 w.2 v) := by
      have := nn_add 0 (f := fun v => Dg a T g 0 t x v - Dg a T g 0 w.1 x v) (g := fun v => Dg a T g 0 w.1 x v - Dg a T g 0 w.1 w.2 v)
        ((mD 0 t x).sub (mD 0 w.1 x)) ((mD 0 w.1 x).sub (mD 0 w.1 w.2))
      simpa only [sub_add_sub_cancel] using this
    have a4 := time_nn hS hT hγ hC ht hw.1 x
    have a5 := Dg_slope hS hT 0 w.1 hx hw.2
    refine a1.trans ((add_le_add (mul_le_mul_right (a3.trans (add_le_add (mul_le_mul_right a4 _) (mul_le_mul_right a5 _))) _)
      (mul_le_mul_right a2 _)).trans (le_of_eq ?_))
    simp only [hW, hSc, zero_add]
    ring
  -- the moments
  have mj : ∀ j, Measurable fun w : ℝ × ℝ => mg (Dg a T g 0 w.1 w.2) j := fun j => mgD_jm hS hT 0 j
  have mSc : Measurable Sc := by
    have := mj 0
    have := mj 1
    have := mj 2
    have := mj 3
    have := mj 4
    simp only [hSc, m5]
    fun_prop
  have hosc' : ∀ j : Fin 9, j ≤ 4 → (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) j ^ 2)) ≤
      2 * (Ko * (bG + bS)) + (4 * (K₀ * bRr) + 4 * Smm) := by
    intro j hj
    have hMj : ENNReal.ofReal (M j ^ 2) ≤ 2 * (K₀ * bRr) + 2 * Smm := by
      have e : M j = mm a b f j t x + -Mol chi chi (dm a T d₁ j) t x := by
        have := mm_dyj hG hS hT ht 0 j x
        simp only [Function.iterate_zero, id] at this
        rw [this]; ring
      rw [e]
      refine (ofReal_add_sq _ _).trans ?_
      rw [neg_sq, add_comm]
      refine add_le_add (mul_le_mul_right (hd0 hG hS hT j t x) _) (mul_le_mul_right ?_ _)
      exact Finset.single_le_sum (f := fun j : Fin 9 => ENNReal.ofReal (mm a b f j t x ^ 2)) (fun _ _ => zero_le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have m1 : Measurable fun w : ℝ × ℝ => 2 * (ENNReal.ofReal (κ w) * ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - M j) ^ 2)) :=
      (mκ.ennreal_ofReal.mul ((((mj j).sub_const _).pow_const 2).ennreal_ofReal)).const_mul 2
    calc _ ≤ ∫⁻ w : ℝ × ℝ, (2 * (ENNReal.ofReal (κ w) * ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - M j) ^ 2)) +
          ENNReal.ofReal (κ w) * (2 * ENNReal.ofReal (M j ^ 2))) := by
          refine lintegral_mono fun w => ?_
          refine (mul_le_mul_right (sq_sub_add _ (M j)) _).trans (le_of_eq ?_)
          ring
      _ = 2 * (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - M j) ^ 2)) + 2 * ENNReal.ofReal (M j ^ 2) := by
          rw [lintegral_add_left m1, lintegral_const_mul' _ _ (by norm_num), lintegral_mul_const _ mκ.ennreal_ofReal, ker_one, one_mul]
      _ ≤ 2 * (Ko * (bG + bS)) + 2 * (2 * (K₀ * bRr) + 2 * Smm) := by
          gcongr
          exact (hosc hS hT hγ hC t ht x j hj).trans (mul_le_mul_right (add_le_add bD le_rfl) _)
      _ = _ := by ring
  have bSc : (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * Sc w) ≤ 5 * (2 * (Ko * (bG + bS)) + (4 * (K₀ * bRr) + 4 * Smm)) := by
    have mm' : ∀ j, Measurable fun w : ℝ × ℝ => ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) j ^ 2) := fun j =>
      mκ.ennreal_ofReal.mul ((mj j).pow_const 2).ennreal_ofReal
    have e : ∀ w, ENNReal.ofReal (κ w) * Sc w = ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) 0 ^ 2) +
        ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) 1 ^ 2) + ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) 2 ^ 2) +
        ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) 3 ^ 2) + ENNReal.ofReal (κ w) * ENNReal.ofReal (mg (Dg a T g 0 w.1 w.2) 4 ^ 2) := by
      intro w
      simp only [hSc, m5]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    simp only [e]
    rw [lint5 (mm' 0) (mm' 1) (mm' 2) (mm' 3)]
    refine (add_le_add (add_le_add (add_le_add (add_le_add (hosc' 0 (by decide)) (hosc' 1 (by decide))) (hosc' 2 (by decide))) (hosc' 3 (by decide)))
      (hosc' 4 (by decide))).trans (le_of_eq ?_)
    ring
  -- the mean of the bound
  have mline : Measurable (Function.uncurry fun r (_ : ℝ) => ∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 r q)) := by
    have h2 : Measurable fun r => ∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 r q) := mG0.lintegral_prod_right'
    exact h2.comp measurable_fst
  have mW : Measurable (Function.uncurry W) := (mline.const_mul _).add (((mT.add mG).add mS).const_mul _)
  have bW : bx W t x ≤ (16 + 4) * bG + 2 * K₁ * (bT + bG + bS) := by
    have m2 : Measurable (Function.uncurry fun r y => pT a T g s r y + pG a T g 1 r y) := mT.add mG
    simp only [hW]
    rw [bx_add (mline.const_mul _), bx_const_mul (by norm_num), bx_const_mul (ENNReal.mul_ne_top (by norm_num) hK₁), bx_line, bx_add m2, bx_add mT]
    gcongr
  have total : nn 0 (Dg a T g 0 t x) ≤ (16 * L + 8 * bx (fun t x => nn 0 (Tc a T g s t x)) t x) + (α * bx W t x +
      2 * K₁ * (5 * (2 * (Ko * (bG + bS)) + (4 * (K₀ * bRr) + 4 * Smm)))) := by
    set Z := 16 * L + 8 * bx (fun t x => nn 0 (Tc a T g s t x)) t x with hZ
    have m1 : Measurable fun w : ℝ × ℝ => ENNReal.ofReal (κ w) * Z := mκ.ennreal_ofReal.mul_const _
    have m2 : Measurable fun w : ℝ × ℝ => ENNReal.ofReal (κ w) * W w.1 w.2 := mκ.ennreal_ofReal.mul mW
    calc nn 0 (Dg a T g 0 t x) = ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * nn 0 (Dg a T g 0 t x) := by
          rw [lintegral_mul_const _ mκ.ennreal_ofReal, ker_one, one_mul]
      _ ≤ ∫⁻ w : ℝ × ℝ, (ENNReal.ofReal (κ w) * Z + (ENNReal.ofReal (κ w) * W w.1 w.2 + 2 * K₁ * (ENNReal.ofReal (κ w) * Sc w))) := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
          · refine (mul_le_mul_right (ptw w hw) _).trans (le_of_eq ?_)
            ring
          · have h3 := hk t x w
            rw [indicator_of_notMem hw] at h3
            have z : κ w = 0 := abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))
            rw [z]; simp
      _ = Z + ((∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * W w.1 w.2) + 2 * K₁ * ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * Sc w) := by
          rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_mul_const _ mκ.ennreal_ofReal, ker_one, one_mul,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hK₁)]
      _ ≤ _ := by gcongr; exact ker_lint hk mW t x
  refine total.trans ?_
  set X := bT + bG + bS + bRr + L + Smm with hX
  have x1 : L ≤ X := by rw [hX]; exact le_add_self.trans le_self_add
  have x2 : bT + bG + bS ≤ X := by rw [hX]; simp only [add_assoc]; gcongr; exact le_self_add
  have x3 : bG ≤ X := le_trans (le_add_self.trans le_self_add) x2
  have x4 : bG + bS ≤ X := le_trans (by rw [add_assoc]; exact le_add_self) x2
  have x5 : bRr ≤ X := by rw [hX]; exact (le_add_self.trans le_self_add).trans le_self_add
  have x6 : Smm ≤ X := by rw [hX]; exact le_add_self
  calc _ ≤ (16 * X + 8 * (Kt * X)) + (α * ((16 + 4) * X + 2 * K₁ * X) + 2 * K₁ * (5 * (2 * (Ko * X) + (4 * (K₀ * X) + 4 * X)))) := by
        gcongr
        · exact bTc.trans (mul_le_mul_right x2 _)
        · exact bW.trans (add_le_add (mul_le_mul_right x3 _) (mul_le_mul_right x2 _))
    _ = _ := by rw [hK]; ring

end DiffusionWaves.FB
