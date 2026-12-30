-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRow

public import BoltzmannRelaxation.Proofs.PartG

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Schur's lemma -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma wE_ne_zero (p : ℝ) (v : Vec3) : wE p v ≠ 0 := by
  rw [wE, Ne, ENNReal.ofReal_eq_zero, not_le]; exact wt_pos p v

lemma wE_ne_top (p : ℝ) (v : Vec3) : wE p v ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The Cauchy--Schwarz inequality for a measure and a weight. -/
lemma cs_weight {α : Type*} [MeasurableSpace α] {μ : Measure α} {k W G : α → ℝ≥0∞} (hk : Measurable k) (hW : Measurable W)
    (hG : Measurable G) (h0 : ∀ x, W x ≠ 0) (ht : ∀ x, W x ≠ ⊤) :
    (∫⁻ x, k x * G x ∂μ) ^ 2 ≤ (∫⁻ x, k x * W x ∂μ) * ∫⁻ x, k x * ((W x)⁻¹ * G x ^ 2) ∂μ := by
  have hsq : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h := lintegral_mul_sq_le (μ := μ) (a := fun x => (k x * W x) ^ (1 / 2 : ℝ))
    (b := fun x => (k x * (W x)⁻¹) ^ (1 / 2 : ℝ) * G x) (by fun_prop) (by fun_prop)
  have h1 : ∀ x, (k x * W x) ^ (1 / 2 : ℝ) * ((k x * (W x)⁻¹) ^ (1 / 2 : ℝ) * G x) = k x * G x := fun x => by
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      show k x * W x * (k x * (W x)⁻¹) = k x * k x * (W x * (W x)⁻¹) by ring, ENNReal.mul_inv_cancel (h0 x) (ht x), mul_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two, hsq]
  simp_rw [h1, mul_pow, hsq] at h
  simpa only [mul_assoc] using h

lemma ofReal_wt_inv (p : ℝ) (v : Vec3) : (wE p v)⁻¹ = ENNReal.ofReal (ang v ^ p) := by
  unfold wE
  rw [← ENNReal.ofReal_inv_of_pos (wt_pos p v)]
  congr 1
  exact inv_eq_of_mul_eq_one_left (wt_cancel p v)

/-- **Schur's lemma** with the weight `⟨v⟩^{-p}` for the rows and `⟨v⟩²` for the columns. -/
lemma schur {p r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) {k : Vec3 → Vec3 → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {S : Set Vec3}
    (hS : MeasurableSet S) (hrow : ∀ v ∈ S, kop k (wE p) v ≤ ENNReal.ofReal (r * (nuM v * wt p v)))
    (hcol : ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v in S, ENNReal.ofReal (ang v ^ 2) * kop k G v) ≤
      ENNReal.ofReal c * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G w) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v in S, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * kop k G v ^ 2) ≤
      ENNReal.ofReal (r * c) * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2 := by
  have hwm := wE_meas p
  have hpow : ∀ v, ang v ^ (p + 2) = ang v ^ p * ang v ^ 2 := fun v => by
    rw [Real.rpow_add (ang_pos v)]; norm_cast
  calc _ ≤ ∫⁻ v in S, ENNReal.ofReal r * (ENNReal.ofReal (ang v ^ 2) * kop k (fun w => (wE p w)⁻¹ * G w ^ 2) v) := by
        refine setLIntegral_mono' hS fun v hv => ?_
        have h := cs_weight (μ := volume) (slice_meas hk v) hwm hG (wE_ne_zero p) (wE_ne_top p)
        change kop k G v ^ 2 ≤ kop k (wE p) v * kop k (fun w => (wE p w)⁻¹ * G w ^ 2) v at h
        have hnv := nuM_pos v
        have ha := ang_pos v
        have hw := wt_pos p v
        calc _ ≤ ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) *
              (ENNReal.ofReal (r * (nuM v * wt p v)) * kop k (fun w => (wE p w)⁻¹ * G w ^ 2) v) := by
              gcongr
              exact h.trans (mul_le_mul_left (hrow v hv) _)
          _ = _ := by
              rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal r), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr]
              congr 2
              rw [hpow]
              calc (nuM v)⁻¹ * (ang v ^ p * ang v ^ 2) * (r * (nuM v * wt p v)) =
                    ((nuM v)⁻¹ * nuM v) * (ang v ^ p * wt p v) * (r * ang v ^ 2) := by ring
                _ = _ := by rw [inv_mul_cancel₀ hnv.ne', wt_cancel, one_mul, one_mul]
    _ = ENNReal.ofReal r * ∫⁻ v in S, ENNReal.ofReal (ang v ^ 2) * kop k (fun w => (wE p w)⁻¹ * G w ^ 2) v :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal c * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * ((wE p w)⁻¹ * G w ^ 2)) := by
        gcongr
        exact hcol _ (by fun_prop)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr]
        congr 1
        refine lintegral_congr fun w => ?_
        have hnv := nuM_pos w
        have ha := ang_pos w
        rw [ofReal_wt_inv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hpow]
        congr 2
        ring

end DiffusionWaves.SplitAux
