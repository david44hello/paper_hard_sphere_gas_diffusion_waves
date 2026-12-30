-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxN

public import DiffusionWaves.Line.Entropy

import Mathlib.Tactic

@[expose] public section

/-!
# The energies of a splitting as functions of the time
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The energies with the compensating terms. -/
noncomputable def EE (κ ε₁ : ℝ) (z : ℕ → ℝ → Vec3 → ℝ) (j : ℕ) : ℝ := nX (z j) + nX (z (j + 1)) + ε₁ * KK κ z j

noncomputable def EZ (κ ε₁ : ℝ) (z : ℕ → ℝ → Vec3 → ℝ) : ℝ := nX (z 1) + ε₁ * KK κ z 0

/-- Their derivatives in the time. -/
noncomputable def DE (κ ε₁ : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (j : ℕ) : ℝ :=
  2 * (∫ y : Phase, z j y.1 y.2 * Tz z σ j y.1 y.2) + 2 * (∫ y : Phase, z (j + 1) y.1 y.2 * Tz z σ (j + 1) y.1 y.2) + ε₁ * KT κ z σ j

noncomputable def DZ (κ ε₁ : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) : ℝ := 2 * (∫ y : Phase, z 1 y.1 y.2 * Tz z σ 1 y.1 y.2) + ε₁ * KT κ z σ 0

noncomputable def DT (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ) : ℝ := 2 * ∫ y : Phase, Tz z σ 0 y.1 y.2 * Uz z σ σ' y.1 y.2

lemma comb2 {a T e : ℝ} {X K X' K' : ℝ → ℝ} (iX : IntervalIntegrable X' volume a T) (iK : IntervalIntegrable K' volume a T)
    (hX : ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, X t₁ = X t₀ + ∫ r in t₀..t₁, X' r)
    (hK : ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, K t₁ = K t₀ + ∫ r in t₀..t₁, K' r) :
    IntervalIntegrable (fun r => X' r + e * K' r) volume a T ∧
      ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, X t₁ + e * K t₁ = X t₀ + e * K t₀ + ∫ r in t₀..t₁, (X' r + e * K' r) := by
  refine ⟨iX.add (iK.const_mul e), fun t₀ h₀ t₁ h₁ => ?_⟩
  rw [intervalIntegral.integral_add (ii_sub iX h₀ h₁) ((ii_sub iK h₀ h₁).const_mul e), intervalIntegral.integral_const_mul, hX t₀ h₀ t₁ h₁, hK t₀ h₀ t₁ h₁]
  ring

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

/-- The energies are integrals of their derivatives. -/
theorem energy_id (hγ : 0 < γ) (hC : 1 ≤ C) (κ ε₁ : ℝ) : ∃ s' : ℝ → ℝ → Vec3 → ℝ,
    (∀ᵐ r ∂(volume.restrict (Ioc a T)), Snap C (Sr p d₁ r) (zg a T g r) (zg a T s r) (s' r)) ∧
    (IntervalIntegrable (fun r => DZ κ ε₁ (zg a T g r) (zg a T s r)) volume a T ∧ ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T,
      EZ κ ε₁ (zg a T g t₁) = EZ κ ε₁ (zg a T g t₀) + ∫ r in t₀..t₁, DZ κ ε₁ (zg a T g r) (zg a T s r)) ∧
    (∀ j, j ≤ 2 → IntervalIntegrable (fun r => DE κ ε₁ (zg a T g r) (zg a T s r) j) volume a T ∧ ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T,
      EE κ ε₁ (zg a T g t₁) j = EE κ ε₁ (zg a T g t₀) j + ∫ r in t₀..t₁, DE κ ε₁ (zg a T g r) (zg a T s r) j) ∧
    (IntervalIntegrable (fun r => DT (zg a T g r) (zg a T s r) (s' r)) volume a T ∧ ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T,
      nX (Tt a T g s 0 t₁) = nX (Tt a T g s 0 t₀) + ∫ r in t₀..t₁, DT (zg a T g r) (zg a T s r) (s' r)) ∧
    (∀ t ∈ Icc a T, NN 0 (Tt a T g s 0 t) < ⊤) ∧ nX (Tt a T g s 0 a) ≤ C := by
  obtain ⟨s', ms', hs1, hs2⟩ := hS.s_time
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := time_id hS hT hγ hC ms' hs1 hs2 κ
  refine ⟨s', snap_ae hS hT hγ hC ms' hs2, ?_, fun j hj => ?_, ⟨h5, h6⟩, h3, h4⟩
  · exact comb2 (X := fun t => nX (zg a T g t 1)) (K := fun t => KK κ (zg a T g t) 0) (h1 1 (by norm_num)).1 (h2 0 (by norm_num)).1
      (h1 1 (by norm_num)).2 (h2 0 (by norm_num)).2
  · obtain ⟨a1, a2⟩ := h1 j (by omega)
    obtain ⟨a3, a4⟩ := h1 (j + 1) (by omega)
    obtain ⟨k1, k2⟩ := comb2 (e := 1) (X := fun t => nX (zg a T g t j)) (K := fun t => nX (zg a T g t (j + 1))) a1 a3 a2 a4
    simp only [one_mul] at k1 k2
    exact comb2 (X := fun t => nX (zg a T g t j) + nX (zg a T g t (j + 1))) (K := fun t => KK κ (zg a T g t) j) k1 (h2 j hj).1 k2 (h2 j hj).2

/-! ### The rough part as a function of the time -/

omit hS hT in
lemma S_nonneg (p : ℝ) (d₁ : ℝ → Phase → ℝ) (r : ℝ) : 0 ≤ Sr p d₁ r := ENNReal.toReal_nonneg

lemma S_ii (hγ : 0 < γ) : IntervalIntegrable (Sr p d₁) volume a T := by
  rw [intervalIntegrable_iff, uIoc_of_le hT.1]
  exact integrable_toReal_of_lintegral_ne_top (rough_meas hS).aemeasurable (rough_lt hS hT hγ).ne

lemma S_w (hγ : 0 < γ) (hC : 1 ≤ C) {w : ℝ → ℝ} (cw : Continuous w) {M : ℝ} (hM : 0 ≤ M) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc a T) (h₁ : t₁ ∈ Icc t₀ T)
    (hw : ∀ r ∈ Ioc t₀ t₁, w r ≤ M * Real.exp (2 * γ * (r - a))) : ∫ r in t₀..t₁, w r * Sr p d₁ r ≤ M * C := by
  have iS := ii_sub (S_ii hS hT hγ) h₀ h₁
  have i1 : IntervalIntegrable (fun r => w r * Sr p d₁ r) volume t₀ t₁ := iS.continuousOn_mul cw.continuousOn
  have ce : Continuous fun r => Real.exp (2 * γ * (r - a)) := by fun_prop
  have i2 : IntervalIntegrable (fun r => Real.exp (2 * γ * (r - a)) * Sr p d₁ r) volume t₀ t₁ := iS.continuousOn_mul ce.continuousOn
  have h1 : ∫ r in t₀..t₁, w r * Sr p d₁ r ≤ ∫ r in t₀..t₁, M * (Real.exp (2 * γ * (r - a)) * Sr p d₁ r) := by
    refine int_mono_ae h₁.1 i1 (i2.const_mul M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw r hr) (S_nonneg p d₁ r)
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hM
  rw [intervalIntegral.integral_of_le h₁.1]
  have h2 := rough_w hS hγ h₀.1 (h₁.2.trans_lt hT.2)
  have mr := rough_meas hS
  have h3 : ∫ r in Ioc t₀ t₁, Real.exp (2 * γ * (r - a)) * Sr p d₁ r = (∫⁻ r in Ioc t₀ t₁, ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * roughSq p d₁ r).toReal := by
    have h4 := integral_toReal (μ := volume.restrict (Ioc t₀ t₁)) (f := fun r => ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * roughSq p d₁ r)
      (ce.measurable.ennreal_ofReal.mul mr).aemeasurable (by
        filter_upwards [ae_sub (rough_ae hS hT hγ) h₀ h₁] with r hr
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr)
    rw [← h4]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  rw [h3]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h2

lemma S_tail (hγ : 0 < γ) (hC : 1 ≤ C) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc a T) (h₁ : t₁ ∈ Icc t₀ T) :
    ∫ r in t₀..t₁, Sr p d₁ r ≤ Real.exp (-(γ * (t₀ - a))) * C := by
  have h := S_w hS hT hγ hC (w := fun _ => 1) continuous_const (Real.exp_pos (-(γ * (t₀ - a)))).le h₀ h₁ fun r hr => by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 := h₀.1
    have h2 := hr.1
    nlinarith
  simpa using h

lemma S_exp (hγ : 0 < γ) (hC : 1 ≤ C) {c₂ : ℝ} (hc : c₂ ≤ γ) :
    ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Sr p d₁ r ≤ Real.exp (-(c₂ * (T - a))) * C := by
  refine S_w hS hT hγ hC (by fun_prop) (Real.exp_pos _).le (left_mem_Icc.mpr hT.1) (right_mem_Icc.mpr hT.1) fun r hr => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h2 := hr.1
  nlinarith

lemma S_sqrt_ii (hγ : 0 < γ) : IntervalIntegrable (fun r => Real.sqrt (Sr p d₁ r)) volume a T := by
  have iS := S_ii hS hT hγ
  have ms : Measurable (Sr p d₁) := (rough_meas hS).ennreal_toReal
  have h1 : IntervalIntegrable (fun r => 1 + Sr p d₁ r) volume a T := intervalIntegrable_const.add iS
  refine h1.mono_fun' ms.sqrt.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h2 := S_nonneg p d₁ r
  simp only
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

lemma S_sqrt (hγ : 0 < γ) (hC : 1 ≤ C) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc a T) (h₁ : t₁ ∈ Icc t₀ T) :
    ∫ r in t₀..t₁, Real.sqrt (Sr p d₁ r) ≤ (1 / γ + C) * Real.exp (-(γ * (t₀ - a))) := by
  have iS := ii_sub (S_ii hS hT hγ) h₀ h₁
  have ce : Continuous fun r => Real.exp (γ * (r - a)) := by fun_prop
  have cn : Continuous fun r => Real.exp (-(γ * (r - a))) := by fun_prop
  have i2 : IntervalIntegrable (fun r => Real.exp (γ * (r - a)) * Sr p d₁ r) volume t₀ t₁ := iS.continuousOn_mul ce.continuousOn
  have i1 := cn.intervalIntegrable (μ := volume) t₀ t₁
  have h1 : ∫ r in t₀..t₁, Real.sqrt (Sr p d₁ r) ≤ ∫ r in t₀..t₁, (Real.exp (-(γ * (r - a))) + Real.exp (γ * (r - a)) * Sr p d₁ r) := by
    refine int_mono_ae h₁.1 (ii_sub (S_sqrt_ii hS hT hγ) h₀ h₁) (i1.add i2) (Eventually.of_forall fun r => ?_)
    have h2 := S_nonneg p d₁ r
    have h3 := Real.exp_pos (γ * (r - a))
    have h4 := Real.sq_sqrt h2
    rw [Real.exp_neg]
    set q := Real.exp (γ * (r - a))
    set y := Real.sqrt (Sr p d₁ r)
    rw [← h4]
    have e : q⁻¹ + q * y ^ 2 - y = ((q * y - 1) ^ 2 + 1 + (q * y) ^ 2) / (2 * q) := by field_simp; ring
    have : 0 ≤ ((q * y - 1) ^ 2 + 1 + (q * y) ^ 2) / (2 * q) := by positivity
    linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_add i1 i2]
  have h2 : ∫ r in t₀..t₁, Real.exp (γ * (r - a)) * Sr p d₁ r ≤ Real.exp (-(γ * (t₀ - a))) * C := by
    refine S_w hS hT hγ hC ce (Real.exp_pos _).le h₀ h₁ fun r hr => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := hr.1
    nlinarith
  have h3 : ∫ r in t₀..t₁, Real.exp (-(γ * (r - a))) = -(1 / γ) * Real.exp (-(γ * (t₁ - a))) - -(1 / γ) * Real.exp (-(γ * (t₀ - a))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -(1 / γ) * Real.exp (-(γ * (r - a)))) (fun r _ => ?_) i1
    have h5 : HasDerivAt (fun r => γ * (r - a)) γ r := by simpa using ((hasDerivAt_id r).sub_const a).const_mul γ
    have h4 : HasDerivAt (fun r => -(γ * (r - a))) (-γ) r := h5.fun_neg
    refine (h4.exp.const_mul (-(1 / γ))).congr_deriv ?_
    field_simp
  have h4 : 0 ≤ 1 / γ * Real.exp (-(γ * (t₁ - a))) := by positivity
  rw [h3]
  linarith

/-! ### The norms -/

lemma z_ii (j : ℕ) : IntervalIntegrable (fun r => nD (zg a T g r j)) volume a T :=
  tn_int (tn_mono (by norm_num) (g_tn2 hS hT j)) hT.1

lemma zR_tn (j : ℕ) : TN a T 1 fun r => pr (zg a T g r j) :=
  tn_pr (k := 0) (tn_mono (by norm_num) (g_tn2 hS hT j)) fun r x => ((g_fam hS hT r).bz j).pg x

lemma zR_ii (j : ℕ) : IntervalIntegrable (fun r => nR (zg a T g r j)) volume a T := tn_int (zR_tn hS hT j) hT.1

lemma T_pg (hγ : 0 < γ) (hC : 1 ≤ C) (r x : ℝ) : Pg 1 (Tt a T g s 0 r x) := by
  obtain ⟨K, -, hb⟩ := Tc_le hS hT hγ (by linarith)
  exact ⟨(pm_of_jm (T_jm hS hT 0) r).slice x, K, fun v => by rw [pow_one]; exact (hb r x v).1⟩

lemma TR_tn (hγ : 0 < γ) (hC : 1 ≤ C) : TN a T 1 fun r => pr (Tt a T g s 0 r) :=
  tn_pr (k := 1) (T_tn hS hT hγ hC le_rfl 0 (by norm_num)) (T_pg hS hT hγ hC)

lemma TR_ii (hγ : 0 < γ) (hC : 1 ≤ C) : IntervalIntegrable (fun r => nR (Tt a T g s 0 r)) volume a T := tn_int (TR_tn hS hT hγ hC) hT.1

omit hT in
lemma zX_a (hab : a ≤ T) (j : ℕ) : nX (zg a T g a j) = 0 := by
  have e : zg a T g a j = fun _ _ => 0 := by funext x v; exact g_a hS hab j x v
  rw [e]; unfold nX NN nn; simp

omit hT in
lemma KK_a (hab : a ≤ T) (κ : ℝ) (j : ℕ) : KK κ (zg a T g a) j = 0 := by
  unfold KK
  have e : ∀ y : Phase, zg a T g a (j + 1) y.1 y.2 = 0 := fun y => g_a hS hab (j + 1) y.1 y.2
  simp [e]

end Kin

end DiffusionWaves.FB.EN
