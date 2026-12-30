-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

import Mathlib.Tactic

@[expose] public section

/-! # The convolution in `x` and the average in `v` along the paths -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The product rule for the Duhamel formula, in integrated form. -/
lemma path_prod {a t n g0 : ℝ} (hat : a ≤ t) {Q g χ χ' : ℝ → ℝ} (hQ : IntervalIntegrable Q volume a t)
    (hg : ∀ s ∈ Icc a t, g s = Real.exp (-(n * (s - a))) * g0 + ∫ r in Ioc a s, Real.exp (-(n * (s - r))) * Q r)
    (hχ : ∀ s, HasDerivAt χ (χ' s) s) (hc : Continuous χ') :
    g t * χ t - g a * χ a = ∫ s in a..t, (Q s * χ s - n * g s * χ s + g s * χ' s) := by
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ → ℝ, G0 = fun s => Real.exp (n * a) * g0 + ∫ r in a..s, Real.exp (n * r) * Q r := ⟨_, rfl⟩
  have hcχ : Continuous χ := continuous_iff_continuousAt.mpr fun s => (hχ s).continuousAt
  have hy : ∀ s ∈ Icc a t, g s = Real.exp (-(n * s)) * G0 s := fun s hs => by
    rw [hg s hs, hG0]
    dsimp only
    rw [intervalIntegral.integral_of_le hs.1, mul_add, ← integral_const_mul, ← mul_assoc, ← Real.exp_add]
    congr 1
    · congr 2; ring
    · refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have iD : IntervalIntegrable (fun r => Real.exp (n * r) * Q r) volume a t :=
    hQ.continuousOn_mul (by fun_prop : Continuous fun r : ℝ => Real.exp (n * r)).continuousOn
  have hd : ∀ r, HasDerivAt (fun s => Real.exp (-(n * s)) * χ s) (-n * Real.exp (-(n * r)) * χ r + Real.exp (-(n * r)) * χ' r) r := fun r => by
    have h1 : HasDerivAt (fun s : ℝ => -(n * s)) (-(n * 1)) r := ((hasDerivAt_id' r).const_mul n).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(n * s))) (-n * Real.exp (-(n * r))) r := by
      convert h1.exp using 1
      ring
    exact h2.mul (hχ r)
  have cw : Continuous fun r => -n * Real.exp (-(n * r)) * χ r + Real.exp (-(n * r)) * χ' r := by fun_prop
  have key := ac_prod_sub_eq_integral hat iD (cw.intervalIntegrable _ _) (y := G0) (w := fun s => Real.exp (-(n * s)) * χ s)
    (fun s _ => by rw [hG0]; simp only [intervalIntegral.integral_same, add_zero]) (fun s _ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (cw.intervalIntegrable _ _)]; ring)
  rw [hy t ⟨hat, le_rfl⟩, hy a ⟨le_rfl, hat⟩]
  calc _ = G0 t * (Real.exp (-(n * t)) * χ t) - G0 a * (Real.exp (-(n * a)) * χ a) := by ring
    _ = _ := key
    _ = _ := intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hat] at hs
        have e1 : Real.exp (n * s) * Real.exp (-(n * s)) = 1 := by rw [← Real.exp_add]; simp
        rw [hy s hs]
        linear_combination Q s * χ s * e1

/-- The convolution as an integral over the starting points of the paths. -/
lemma cvR_path (ψ : ℝ → ℝ) (G : STV → ℝ) (a r x : ℝ) (w : Vec3) :
    cvR ψ G (r, x, w) = ∫ y, ψ (x - (r - a) * w 0 - y) * G (r, y + (r - a) * w 0, w) := by
  unfold cvR
  rw [← integral_sub_left_eq_self (fun y => ψ y * G (r, x - y, w)) volume (x - (r - a) * w 0)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  ring_nf

lemma path_int{ψ : ℝ → ℝ} (hψ : Integrable ψ) {G : STV → ℝ} (hG : Bd G) (a r x : ℝ) (w : Vec3) :
    Integrable fun y => ψ (x - (r - a) * w 0 - y) * G (r, y + (r - a) * w 0, w) := by
  obtain ⟨hG, A, hA, h⟩ := hG
  exact (hψ.comp_sub_left _).mul_bdd (c := A) (hG.comp (by fun_prop : Measurable fun y : ℝ => ((r, y + (r - a) * w 0, w) : STV))).aestronglyMeasurable
    (Eventually.of_forall fun y => h _)

lemma uIoc_fin (a t : ℝ) : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a t)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

/-- Integrability over the times and the starting points. -/
lemma path_int2 {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : Integrable ψ) {G : STV → ℝ} (hG : Bd G) (a t x : ℝ) (w : Vec3) :
    Integrable (fun q : ℝ × ℝ => ψ (x - (q.1 - a) * w 0 - q.2) * G (q.1, q.2 + (q.1 - a) * w 0, w)) ((volume.restrict (uIoc a t)).prod volume) := by
  obtain ⟨hG, A, hA, h⟩ := hG
  have h1 : Integrable (fun q : ℝ × ℝ => ψ (x - (q.1 - a) * w 0 - q.2)) ((volume.restrict (uIoc a t)).prod volume) := by
    have hm : Measurable fun q : ℝ × ℝ => ψ (x - (q.1 - a) * w 0 - q.2) := hψm.comp (by fun_prop)
    have hf := uIoc_fin a t
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun r => hψ.comp_sub_left (x - (r - a) * w 0), ?_⟩
    have e : ∀ r : ℝ, (∫ y, ‖ψ (x - (r - a) * w 0 - y)‖) = ∫ y, ‖ψ y‖ := fun r => integral_sub_left_eq_self (fun y => ‖ψ y‖) volume _
    simp only [e]
    exact integrable_const _
  exact h1.mul_bdd (c := A) (hG.comp (by fun_prop : Measurable fun q : ℝ × ℝ => ((q.1, q.2 + (q.1 - a) * w 0, w) : STV))).aestronglyMeasurable
    (Eventually.of_forall fun y => h _)

lemma bd_ii {G : STV → ℝ} (hG : Bd G) {f : ℝ → STV} (hf : Measurable f) (a t : ℝ) : IntervalIntegrable (fun r => G (f r)) volume a t := by
  obtain ⟨hG, A, hA, h⟩ := hG
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := A) (by simp) (hG.comp hf).aestronglyMeasurable (Eventually.of_forall fun r => h _)

/-- The convolution with a test function keeps bounded functions bounded. -/
lemma bd_cv {ψ : ℝ → ℝ} (hψ : Tst ψ) {G : STV → ℝ} (hG : Bd G) : Bd (cvR ψ G) := by
  obtain ⟨hG, A, hA, h⟩ := hG
  refine ⟨cvR_meas hψ.1.continuous.measurable hG, (∫ y, |ψ y|) * A, mul_nonneg (integral_nonneg fun y => abs_nonneg _) hA, fun z => ?_⟩
  unfold cvR
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hψ.int.abs.mul_const A) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

/-- The convolution of the solution has a derivative in time. -/
lemma cv_ftc {φ : ℝ → ℝ} (hT : Tst φ) {a t : ℝ} (hat : a ≤ t) {d q : STV → ℝ} {d₀ : Phase → ℝ} (hd : Bd d) (hq : Bd q)
    (h1 : Bd fun y : STV => y.2.2 0 * d y) (h2 : Bd fun y : STV => q y - nuM y.2.2 * d y)
    (heq : ∀ s ∈ Icc a t, ∀ x v, d (s, x, v) = fre a d₀ (s, x, v) + duh a q (s, x, v)) (x : ℝ) (w : Vec3) :
    cvR φ d (t, x, w) - cvR φ d (a, x, w) =
      ∫ r in a..t, (cvR φ (fun y => q y - nuM y.2.2 * d y) (r, x, w) - cvR (deriv φ) (fun y => y.2.2 0 * d y) (r, x, w)) := by
  have hT' := hT.deriv
  have hφm := hT.1.continuous.measurable
  have hφm' := hT'.1.continuous.measurable
  set F : ℝ → ℝ → ℝ := fun r y => φ (x - (r - a) * w 0 - y) * (q (r, y + (r - a) * w 0, w) - nuM w * d (r, y + (r - a) * w 0, w)) -
    deriv φ (x - (r - a) * w 0 - y) * (w 0 * d (r, y + (r - a) * w 0, w)) with hF
  have hswap : (∫ r in a..t, ∫ y, F r y) = ∫ y, ∫ r in a..t, F r y :=
    intervalIntegral_integral_swap ((path_int2 hφm hT.int h2 a t x w).sub (path_int2 hφm' hT'.int h1 a t x w))
  have hin : ∀ r, (∫ y, F r y) = cvR φ (fun y => q y - nuM y.2.2 * d y) (r, x, w) - cvR (deriv φ) (fun y => y.2.2 0 * d y) (r, x, w) := fun r => by
    rw [cvR_path φ _ a, cvR_path (deriv φ) _ a]
    exact integral_sub (path_int hT.int h2 a r x w) (path_int hT'.int h1 a r x w)
  simp only [← hin]
  rw [hswap, cvR_path φ d a t, cvR_path φ d a a, ← integral_sub (path_int hT.int hd a t x w) (path_int hT.int hd a a x w)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hχ : ∀ s, HasDerivAt (fun s => φ (x - (s - a) * w 0 - y)) (-(w 0) * deriv φ (x - (s - a) * w 0 - y)) s := fun s => by
    have h3 : HasDerivAt (fun s : ℝ => x - (s - a) * w 0 - y) (-(1 * w 0)) s :=
      ((((hasDerivAt_id' s).sub_const a).mul_const (w 0)).const_sub x).sub_const y
    have h4 := ((hT.1.differentiable (by simp)) (x - (s - a) * w 0 - y)).hasDerivAt.comp s h3
    exact h4.congr_deriv (by ring)
  have hc : Continuous fun s => -(w 0) * deriv φ (x - (s - a) * w 0 - y) :=
    continuous_const.mul (hT'.1.continuous.comp (by fun_prop))
  have h5 := path_prod (n := nuM w) (g0 := d₀ (y, w)) hat (Q := fun r => q (r, y + (r - a) * w 0, w)) (g := fun r => d (r, y + (r - a) * w 0, w))
    (bd_ii hq (f := fun r => (r, y + (r - a) * w 0, w)) (by fun_prop) a t) (fun s hs => by
      dsimp only
      rw [heq s hs]
      unfold fre duh
      dsimp only
      congr 1
      · congr 3; ring
      · refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        dsimp only
        congr 4; ring) hχ hc
  dsimp only at h5 ⊢
  rw [mul_comm (φ _), mul_comm (φ _), h5]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hF]
  ring

/-- The average in the velocity of a function with a derivative in time. -/
lemma op_ftc {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) {D Φ : STV → ℝ} (hD : Bd D) (hΦ : Bd Φ) {a t x : ℝ}
    (h : ∀ w, D (t, x, w) - D (a, x, w) = ∫ r in a..t, Φ (r, x, w)) (v : Vec3) :
    opR k D (t, x, v) - opR k D (a, x, v) = ∫ r in a..t, opR k Φ (r, x, v) := by
  have hi : Integrable (Function.uncurry fun (r : ℝ) (w : Vec3) => k v w * Φ (r, x, w)) ((volume.restrict (uIoc a t)).prod volume) := by
    obtain ⟨hΦm, A, hA, hΦb⟩ := hΦ
    have h1 : Integrable (k v) := box_int (sec_meas hk.meas v) (hk.bdd v) fun w hw => hk.supp v w (Or.inr hw)
    have hf := uIoc_fin a t
    have h2 := (integrable_const (μ := volume.restrict (uIoc a t)) (1 : ℝ)).mul_prod h1
    simp only [one_mul] at h2
    exact h2.mul_bdd (c := A) (hΦm.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => ((q.1, x, q.2) : STV))).aestronglyMeasurable
      (Eventually.of_forall fun y => hΦb _)
  unfold opR
  rw [intervalIntegral_integral_swap hi, ← integral_sub (opR_int hk hD (t, x, v)) (opR_int hk hD (a, x, v))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← mul_sub, h w, intervalIntegral.integral_const_mul]

end DiffusionWaves.SplitAux
