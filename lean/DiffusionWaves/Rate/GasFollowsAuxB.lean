-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The damping for a linear equation with a source
-/

namespace DiffusionWaves.GW

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler SplitAux GF

open scoped ENNReal Topology

/-- The solution of a linear equation with a damping and an initial value. -/
lemma damped' {φ q : ℝ → ℝ} {a T ν : ℝ} (φ₀ : ℝ) (hψ : IntervalIntegrable (fun r => q r - ν * φ r) volume a T)
    (hφ : ∀ t ∈ Icc a T, φ t = φ₀ + ∫ r in a..t, (q r - ν * φ r)) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    φ t = Real.exp (-(ν * (t - s))) * φ s + ∫ r in s..t, Real.exp (-(ν * (t - r))) * q r := by
  obtain ⟨h1, h2⟩ := exp_ac (φ := φ) hψ φ₀ hφ ν hs hst ht
  have e : ∀ r, Real.exp (-(ν * (t - r))) * q r = Real.exp (-(ν * t)) * (Real.exp (ν * r) * (q r - ν * φ r + ν * φ r)) := fun r => by
    rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]; congr 2; ring
  simp only [e]
  have e1 : Real.exp (-(ν * t)) * Real.exp (ν * t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(ν * t)) * Real.exp (ν * s) = Real.exp (-(ν * (t - s))) := by rw [← Real.exp_add]; congr 1; ring
  rw [intervalIntegral.integral_const_mul, ← h2, ← e2]
  linear_combination (-φ t) * e1

/-- `h` solves the linear equation with the source `q` along the free paths, for the times in `[s₁, t₂]`. -/
def LinSol (h q : ℝ → ℝ → Vec3 → ℝ) (s₁ t₂ : ℝ) : Prop := ∀ y v, ∀ t ∈ Icc s₁ t₂,
  IntervalIntegrable (fun r => Lop (h r (y + r * v 0)) v + q r (y + r * v 0) v) volume s₁ t ∧
    h t (y + t * v 0) v = h s₁ (y + s₁ * v 0) v + ∫ r in s₁..t, (Lop (h r (y + r * v 0)) v + q r (y + r * v 0) v)

/-- One step of the damping. -/
lemma lin_step (H : CitedInputs) {δ : ℝ} (hδ : 0 < δ) : ∃ R ≥ (1 : ℝ), ∃ K > (0 : ℝ), ∀ {h q : ℝ → ℝ → Vec3 → ℝ} {s₀ t₂ : ℝ}, LinSol h q s₀ t₂ →
    ∀ (s₁ A m σ : ℝ), s₀ ≤ s₁ → 0 ≤ m → 0 ≤ σ → (∀ r ∈ Icc s₀ t₂, ∀ x, ∃ B, VB 4 B (h r x)) →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |h r x v| ≤ A * wt 4 v) → (∀ r ∈ Icc s₁ t₂, ∀ x, ∫ w in bll R, |h r x w| ≤ m) →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |q r x v| ≤ σ * (nuM v * wt 4 v)) → ∀ t ∈ Icc s₁ t₂, ∀ x v,
        |h t x v| ≤ (Real.exp (-(nu0 * (t - s₁))) * A + δ * A + K * (m + σ)) * wt 4 v := by
  obtain ⟨R, hR, CR, hCR, hker⟩ := ker_small hδ
  have hn0 := nu0_pos
  refine ⟨R, hR, CR / nu0 + 1, by positivity, fun {h q s₀ t₂} hS s₁ A m σ has hm hσ hB hA hmb hs t ht x v => ?_⟩
  set ν := nuM v with hν
  have hνp : 0 < ν := nuM_pos v
  have hν0 : nu0 ≤ ν := nu0_le v
  have hw := wt_pos 4 v
  have mm : ∀ r ∈ Icc s₀ t₂, ∀ y, Measurable (h r y) := fun r hr y => (hB r hr y).choose_spec.1
  have vb : ∀ r ∈ Icc s₁ t₂, ∀ y, VB 4 A (h r y) := fun r hr y => ⟨mm r ⟨has.trans hr.1, hr.2⟩ y, hA r hr y⟩
  have hA0 : 0 ≤ A := (vb t ht x).nonneg
  have hat : s₀ ≤ t := has.trans ht.1
  set y₀ := x - t * v 0 with hy₀
  set y : ℝ → ℝ := fun r => y₀ + r * v 0 with hy
  set φ : ℝ → ℝ := fun r => h r (y r) v with hφ
  set Q₁ : ℝ → ℝ := fun r => (∫ w, kG v w * h r (y r) w) + q r (y r) v with hq
  have e0 : ∀ r ∈ Icc s₀ t, Lop (h r (y r)) v + q r (y r) v = Q₁ r - ν * φ r := by
    intro r hr
    obtain ⟨B, hB'⟩ := hB r ⟨hr.1, hr.2.trans ht.2⟩ (y r)
    rw [Lop_ker H hB' v]
    simp only [hq, hφ, hν]
    ring
  have hE := fun r (hr : r ∈ Icc s₀ t) => hS y₀ v r ⟨hr.1, hr.2.trans ht.2⟩
  have i1 : IntervalIntegrable (fun r => Q₁ r - ν * φ r) volume s₀ t := by
    refine (hE t ⟨hat, le_rfl⟩).1.congr fun r hr => ?_
    rw [uIoc_of_le hat] at hr
    exact e0 r ⟨hr.1.le, hr.2⟩
  have e1 : ∀ r ∈ Icc s₀ t, φ r = φ s₀ + ∫ z in s₀..r, (Q₁ z - ν * φ z) := by
    intro r hr
    refine ((hE r hr).2).trans (congrArg₂ _ rfl (intervalIntegral.integral_congr fun z hz => ?_))
    rw [uIcc_of_le hr.1] at hz
    exact e0 z ⟨hz.1, hz.2.trans hr.2⟩
  have e2 := damped' (φ s₀) i1 e1 has ht.1 le_rfl
  have e3 : φ t = h t x v := by
    simp only [hφ, hy, hy₀]; congr 1; ring
  set Q := ν * (δ * A) + CR * m + ν * σ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have bq : ∀ r ∈ Icc s₁ t, |Q₁ r| ≤ wt 4 v * Q := by
    intro r hr
    have hr2 : r ∈ Icc s₁ t₂ := ⟨hr.1, hr.2.trans ht.2⟩
    have b1 := hker A _ (vb r hr2 (y r)) v
    have b3 := hs r hr2 (y r) v
    have b4 : CR * (∫ w in bll R, |h r (y r) w|) ≤ CR * m := mul_le_mul_of_nonneg_left (hmb r hr2 _) hCR
    have b5 := mul_le_mul_of_nonneg_left b4 hw.le
    calc |Q₁ r| ≤ |∫ w, kG v w * h r (y r) w| + |q r (y r) v| := abs_add_le _ _
      _ ≤ wt 4 v * (δ * nuM v * A + CR * m) + σ * (nuM v * wt 4 v) := by linarith
      _ = _ := by rw [hQ, hν]; ring
  have b6 : |∫ r in s₁..t, Real.exp (-(ν * (t - r))) * Q₁ r| ≤ wt 4 v * Q * ν⁻¹ := by
    have cE : Continuous fun r => Real.exp (-(ν * (t - r))) * (wt 4 v * Q) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun r => Real.exp (-(ν * (t - r))) * Q₁ r)
      (g := fun r => Real.exp (-(ν * (t - r))) * (wt 4 v * Q)) ht.1 (Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (bq r ⟨hr.1.le, hr.2⟩) (Real.exp_pos _).le) (cE.intervalIntegrable s₁ t)
    refine h1.trans ?_
    rw [intervalIntegral.integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_int hνp) (by positivity)
  have b7 : Q * ν⁻¹ ≤ δ * A + (CR / nu0 + 1) * (m + σ) := by
    have h1 : Q * ν⁻¹ = δ * A + CR * m * ν⁻¹ + σ := by rw [hQ]; field_simp
    have h2 : CR * m * ν⁻¹ ≤ CR * m * nu0⁻¹ := by gcongr
    have h3 : 0 ≤ CR / nu0 * σ := by positivity
    rw [h1]
    have h4 : CR * m * nu0⁻¹ = CR / nu0 * m := by rw [div_eq_mul_inv]; ring
    rw [h4] at h2
    nlinarith
  have b8 : |φ s₁| ≤ A * wt 4 v := hA s₁ ⟨le_rfl, ht.1.trans ht.2⟩ _ v
  have b9 : Real.exp (-(ν * (t - s₁))) ≤ Real.exp (-(nu0 * (t - s₁))) := Real.exp_le_exp.mpr (by nlinarith [ht.1])
  rw [← e3, e2]
  calc _ ≤ |Real.exp (-(ν * (t - s₁))) * φ s₁| + |∫ r in s₁..t, Real.exp (-(ν * (t - r))) * Q₁ r| := abs_add_le _ _
    _ ≤ Real.exp (-(nu0 * (t - s₁))) * (A * wt 4 v) + wt 4 v * Q * ν⁻¹ := by
        refine add_le_add ?_ b6
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul b9 b8 (abs_nonneg _) (Real.exp_pos _).le
    _ = (Real.exp (-(nu0 * (t - s₁))) * A + Q * ν⁻¹) * wt 4 v := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        linarith

/-- **The damping.** -/
theorem lin_damp (H : CitedInputs) : ∃ R ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ), ∃ L > (0 : ℝ), ∀ {h q : ℝ → ℝ → Vec3 → ℝ} {s₁ t₂ : ℝ}, LinSol h q s₁ t₂ →
    ∀ (A m σ : ℝ), 0 ≤ m → 0 ≤ σ → 0 ≤ A → (∀ r ∈ Icc s₁ t₂, ∀ x, Measurable (h r x)) →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |h r x v| ≤ A * wt 4 v) → (∀ r ∈ Icc s₁ t₂, ∀ x, ∫ w in bll R, |h r x w| ≤ m) →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |q r x v| ≤ σ * (nuM v * wt 4 v)) → ∀ (n : ℕ), ∀ t ∈ Icc (s₁ + n * L) t₂, ∀ x v,
        |h t x v| ≤ (A * (1 / 2) ^ n + K * (m + σ)) * wt 4 v := by
  obtain ⟨R, hR, K, hK, hstep⟩ := lin_step H (δ := 1 / 8) (by norm_num)
  have hn0 := nu0_pos
  refine ⟨R, hR, 2 * K + 1, by linarith, 2 / nu0, by positivity,
    fun {h q s₁ t₂} hS A m σ hm hσ hA0 mh hA hmb hs n t ht x v => ?_⟩
  have hD : 0 ≤ K * (m + σ) := by positivity
  have key := halved (P := fun r A => ∀ x v, |h r x v| ≤ A * wt 4 v) (L := 2 / nu0) (D := K * (m + σ)) (A := A) (s := s₁) (t := t₂) (by positivity)
    (fun r x y hxy h z v => (h z v).trans (mul_le_mul_of_nonneg_right hxy (wt_pos 4 v).le)) hA
    (fun x₁ hx₁ A' hA' _ hP r hr z v => ?_) hA0 hD n t ht x v
  · refine key.trans (mul_le_mul_of_nonneg_right ?_ (wt_pos 4 v).le)
    nlinarith
  · have hw := wt_pos 4 v
    have hL : 0 < 2 / nu0 := by positivity
    have hr1 : r ∈ Icc x₁ t₂ := ⟨by linarith [hr.1], hr.2⟩
    have h1 := hstep hS x₁ A' m σ hx₁.1 hm hσ (fun r hr y => ⟨A, mh r hr y, hA r hr y⟩) hP (fun r hr => hmb r ⟨hx₁.1.trans hr.1, hr.2⟩)
      (fun r hr => hs r ⟨hx₁.1.trans hr.1, hr.2⟩) r hr1 z v
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
    have h2 : Real.exp (-(nu0 * (r - x₁))) ≤ 1 / 4 := by
      have h3 : 2 ≤ nu0 * (r - x₁) := by
        have : 2 / nu0 ≤ r - x₁ := by linarith [hr.1]
        rw [div_le_iff₀ hn0] at this
        linarith
      calc Real.exp (-(nu0 * (r - x₁))) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1 ^ 2)⁻¹ := by rw [← Real.exp_natCast_mul, ← Real.exp_neg]; norm_num
        _ ≤ (2 ^ 2)⁻¹ := by gcongr; have := Real.add_one_le_exp 1; linarith
        _ = _ := by norm_num
    have h6 := mul_le_mul_of_nonneg_right h2 hA'
    nlinarith

end DiffusionWaves.GW
