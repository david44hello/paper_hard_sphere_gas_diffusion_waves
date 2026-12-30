-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxM

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Tactic

@[expose] public section

/-!
# An interpolation inequality

`∫ (K')⁴ dx ≤ 9 η² ∫ (K'')² dx` for a smooth function `K` with `|K| ≤ η`.
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter FB

open scoped ENNReal Topology

lemma gn_one {u u' u'' : ℝ → ℝ} {η B : ℝ} (h1 : ∀ x, HasDerivAt u (u' x) x) (h2 : ∀ x, HasDerivAt u' (u'' x) x) (hc : Continuous u'')
    (hu : ∀ x, |u x| ≤ η) (hB : ∀ x, |u' x| ≤ B) (i1 : Integrable fun x => u' x ^ 2) (i2 : Integrable fun x => u'' x ^ 2) :
    (∫⁻ x, ENNReal.ofReal (u' x ^ 4)) ≤ ENNReal.ofReal (9 * η ^ 2) * ∫⁻ x, ENNReal.ofReal (u'' x ^ 2) := by
  have c0 : Continuous u := continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  have c1 : Continuous u' := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hu 0)
  have sB : ∀ x, u' x ^ 2 ≤ B ^ 2 := fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have sη : ∀ x, u x ^ 2 ≤ η ^ 2 := fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu x) 2
  have i4 : Integrable fun x => u' x ^ 4 := by
    refine (i1.const_mul (B ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sB x, sq_nonneg (u' x)]
  have i3 : Integrable fun x => u x * (3 * u' x ^ 2 * u'' x) := by
    refine ((i4.const_mul (1 / 2)).add (i2.const_mul (9 / 2 * η ^ 2))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg (u' x))]
    have := hu x
    calc |u x| * (3 * u' x ^ 2 * |u'' x|) ≤ η * (3 * u' x ^ 2 * |u'' x|) := by gcongr
      _ ≤ 1 / 2 * u' x ^ 4 + 9 / 2 * η ^ 2 * u'' x ^ 2 := by
          rw [← sq_abs (u'' x)]; nlinarith [sq_nonneg (u' x ^ 2 - 3 * η * |u'' x|)]
  have ip : Integrable fun x => u x * u' x ^ 3 := by
    refine (i1.const_mul (η * B)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |u x| * |u' x| ^ 3 = |u x| * |u' x| * |u' x| ^ 2 := by ring
      _ ≤ η * B * |u' x| ^ 2 := by gcongr; exacts [hu x, hB x]
      _ = _ := by rw [sq_abs]
  have hd : ∀ x, HasDerivAt (fun x => u x * u' x ^ 3) (u' x ^ 4 + u x * (3 * u' x ^ 2 * u'' x)) x := fun x => by
    convert (h1 x).fun_mul ((h2 x).fun_pow 3) using 1
    push_cast; ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd (i4.add i3) ip
  have hz' : ∫ x, u' x ^ 4 = -∫ x, u x * (3 * u' x ^ 2 * u'' x) := by
    have := integral_add i4 i3
    linarith
  have hle : -∫ x, u x * (3 * u' x ^ 2 * u'' x) ≤ ∫ x, (1 / 2 * u' x ^ 4 + 9 / 2 * η ^ 2 * u'' x ^ 2) := by
    rw [← integral_neg]
    refine integral_mono i3.neg ((i4.const_mul (1 / 2)).add (i2.const_mul (9 / 2 * η ^ 2))) fun x => ?_
    change -(u x * (3 * u' x ^ 2 * u'' x)) ≤ 1 / 2 * u' x ^ 4 + 9 / 2 * η ^ 2 * u'' x ^ 2
    nlinarith [sq_nonneg (u' x ^ 2 + 3 * u x * u'' x), mul_le_mul_of_nonneg_right (sη x) (sq_nonneg (u'' x))]
  rw [integral_add (i4.const_mul (1 / 2)) (i2.const_mul (9 / 2 * η ^ 2)), integral_const_mul, integral_const_mul, ← hz'] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (Eventually.of_forall fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun x => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- The inequality for a function in the class `LC`. -/
lemma gn_LC {J : Set ℝ} (hJ : IsOpen J) {K : ℝ → ℝ → ℝ} (h : LC J 2 K) {t : ℝ} (ht : t ∈ J) {η : ℝ} (hu : ∀ x, |K t x| ≤ η) :
    (∫⁻ x, ENNReal.ofReal ((dy^[1] K) t x ^ 4)) ≤ ENNReal.ofReal (9 * η ^ 2) * ∫⁻ x, ENNReal.ofReal ((dy^[2] K) t x ^ 2) := by
  have s1 := h.2.2
  have s2 := s1.2.2
  have b1 := s1.base
  have b2 := LC.base s2
  have hS : ({t} : Set ℝ) ⊆ J := singleton_subset_iff.mpr ht
  obtain ⟨B, hB⟩ := b1.2.1 {t} hS isCompact_singleton
  obtain ⟨C1, hC1⟩ := b1.2.2 {t} hS isCompact_singleton
  obtain ⟨C2, hC2⟩ := b2.2.2 {t} hS isCompact_singleton
  exact gn_one (fun x => (h.base.1.hasDy hJ ht x).1) (fun x => (b1.1.hasDy hJ ht x).1) (sm_slice hJ b2.1 ht) hu (hB t rfl)
    (hC1 t rfl).1 (hC2 t rfl).1

end DiffusionWaves.FT
