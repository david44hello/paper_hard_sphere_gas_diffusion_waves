-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

import Mathlib.Tactic

import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-! # Derivatives in `x` and bounds of the source at one time -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology Convolution

/-- A convolution with a test function is smooth, and derivatives fall on the test function. -/
lemma cv_smooth {ψ : ℝ → ℝ} (hψ : Tst ψ) {K : STV → ℝ} (hK : Measurable K) {t M : ℝ} {v : Vec3} (hb : ∀ x, |K (t, x, v)| ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => cvR ψ K (t, x, v)) ∧ ∀ x, HasDerivAt (fun x => cvR ψ K (t, x, v)) (cvR (deriv ψ) K (t, x, v)) x := by
  have hm : Measurable fun x : ℝ => K (t, x, v) := hK.comp (by fun_prop)
  have hl : LocallyIntegrable (fun x : ℝ => K (t, x, v)) volume := by
    refine (locallyIntegrable_const M).mono hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hb x).trans (le_abs_self M)
  have e : ∀ χ : ℝ → ℝ, (fun x => cvR χ K (t, x, v)) = (χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x : ℝ => K (t, x, v)) := fun χ => by
    funext x; rfl
  refine ⟨?_, fun x => ?_⟩
  · rw [e]; exact hψ.2.contDiff_convolution_left _ hψ.1 hl
  · have h := hψ.2.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hψ.1.of_le (by exact_mod_cast le_top)) hl x
    rw [e]; exact h

lemma tst_iter {ψ : ℝ → ℝ} (hψ : Tst ψ) (j : ℕ) : Tst (deriv^[j] ψ) := by
  induction j generalizing ψ with
  | zero => exact hψ
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih hψ.deriv

lemma cv_dX {K : STV → ℝ} (hK : Measurable K) {t : ℝ} (hb : ∀ v, ∃ M, ∀ x, |K (t, x, v)| ≤ M) (j : ℕ) {ψ : ℝ → ℝ} (hψ : Tst ψ) :
    dX^[j] (fun x v => cvR ψ K (t, x, v)) = fun x v => cvR (deriv^[j] ψ) K (t, x, v) := by
  induction j generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih hψ.deriv]
    congr 1
    funext x v
    obtain ⟨M, hM⟩ := hb v
    exact ((cv_smooth hψ hK hM).2 x).deriv

/-- The size of an operator with a bounded kernel at bounded velocities. -/
lemma opR_lin {B Cb : ℝ} {m : Vec3 → Vec3 → ℝ} (hm : NK B Cb m) : ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : STV → ℝ} {A : ℝ}, (∀ z, |G z| ≤ A) →
    ∀ z, |opR m G z| ≤ L * A := by
  have hC := hm.nonneg
  refine ⟨Cb * (∫⁻ v, bx B v).toReal, by positivity, fun {G A} hA z => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA (0, 0, 0))
  have h1 : ENNReal.ofReal |opR m G z| ≤ ENNReal.ofReal (Cb * A * (∫⁻ v, bx B v).toReal) := by
    refine (opR_abs (hm.le le_rfl) G z).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (bx_int B).ne]
    unfold lft kop kBx aE
    rw [← lintegral_const_mul _ (bx_meas B)]
    refine lintegral_mono fun w => ?_
    refine (mul_le_mul' (mul_le_mul_right (mul_le_mul_left (bx_le B z.2.2) (bx B w)) (ENNReal.ofReal Cb))
      (ENNReal.ofReal_le_ofReal (hA (z.1, z.2.1, w)))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hC]; ring
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans (le_of_eq (by ring))

/-- An average with a probability density keeps a bound. -/
lemma cvR_le {ε : ℝ} {φ : ℝ → ℝ} (hφ : Mol ε φ) {F : STV → ℝ} {M : ℝ} {z : STV} (h : ∀ y, |F (z.1, y, z.2.2)| ≤ M) : |cvR φ F z| ≤ M := by
  have h1 := norm_integral_le_of_norm_le (f := fun y => φ y * F (z.1, z.2.1 - y, z.2.2)) (hφ.int.mul_const M) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg y)]
    exact mul_le_mul_of_nonneg_left (h _) (hφ.nonneg y))
  rw [integral_mul_const, hφ.one, one_mul, Real.norm_eq_abs] at h1
  exact h1

end DiffusionWaves.SplitAux
