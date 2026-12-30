-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetingsPart1

import Mathlib

@[expose] public section

/-!
# The integral over the pairs `x ≤ y` in time

Two conservation laws `∂ₜd + ∂_y f = r` and `∂ₜe + ∂_y g = s`. The integral of `d(t, x) e(t, y)` over `x ≤ y` changes by the
integrals of `d g - e f`, of `r e` and of `d s`. First for `x` and `y` in `[-N, N]`, then `N → ∞`.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

/-! ### Integrals over pairs -/

/-- The pairs `x ≤ y`. -/
def upper : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}

lemma upper_meas : MeasurableSet upper := measurableSet_le measurable_fst measurable_snd

/-- The pairs `x ≤ y` in `[-N, N]`. -/
def upperBox (N : ℝ) : Set (ℝ × ℝ) := upper ∩ (Icc (-N) N ×ˢ Icc (-N) N)

lemma upperBox_meas (N : ℝ) : MeasurableSet (upperBox N) :=
  upper_meas.inter (measurableSet_Icc.prod measurableSet_Icc)

variable {φ ψ : ℝ → ℝ}

lemma upper_left (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    ∫ q in upper, φ q.1 * ψ q.2 ∂((volume : Measure ℝ).prod volume) = ∫ y, (∫ x in Iic y, φ x) * ψ y := by
  rw [← integral_indicator upper_meas, integral_prod_symm _ ((hφ.mul_prod hψ).indicator upper_meas)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_mul_const, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ≤ y <;> simp [upper, indicator, h]

lemma upper_right (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    ∫ q in upper, φ q.1 * ψ q.2 ∂((volume : Measure ℝ).prod volume) = ∫ x, φ x * ∫ y in Ioi x, ψ y := by
  rw [← integral_indicator upper_meas, integral_prod _ ((hφ.mul_prod hψ).indicator upper_meas)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_Ici_eq_integral_Ioi, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : x ≤ y <;> simp [upper, indicator, h]

lemma upper_left_int (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    Integrable (fun y => (∫ x in Iic y, φ x) * ψ y) volume := by
  refine ((hφ.mul_prod hψ).indicator upper_meas).integral_prod_right.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_mul_const, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ≤ y <;> simp [upper, indicator, h]

lemma upper_right_int (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    Integrable (fun x => φ x * ∫ y in Ioi x, ψ y) volume := by
  refine ((hφ.mul_prod hψ).indicator upper_meas).integral_prod_left.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_Ici_eq_integral_Ioi, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : x ≤ y <;> simp [upper, indicator, h]

lemma upperBox_eq (N : ℝ) :
    ∫ q in upperBox N, φ q.1 * ψ q.2 ∂((volume : Measure ℝ).prod volume) =
      ∫ q in upper, (Icc (-N) N).indicator φ q.1 * (Icc (-N) N).indicator ψ q.2 ∂((volume : Measure ℝ).prod volume) := by
  rw [← integral_indicator (upperBox_meas N), ← integral_indicator upper_meas]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hmem : q ∈ upperBox N ↔ q ∈ upper ∧ q.1 ∈ Icc (-N) N ∧ q.2 ∈ Icc (-N) N := by
    unfold upperBox; rw [mem_inter_iff, mem_prod]
  by_cases h : q ∈ upper
  · rw [indicator_of_mem h]
    by_cases h1 : q.1 ∈ Icc (-N) N
    · by_cases h2 : q.2 ∈ Icc (-N) N
      · rw [indicator_of_mem (hmem.2 ⟨h, h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]
      · rw [indicator_of_notMem fun k => h2 (hmem.1 k).2.2, indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem fun k => h1 (hmem.1 k).2.1, indicator_of_notMem h1, zero_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem fun k => h (hmem.1 k).1]

lemma cont_box (hφ : Continuous φ) (N : ℝ) : Integrable ((Icc (-N) N).indicator φ) volume :=
  (hφ.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

/-- The first function is a derivative. -/
lemma upperBox_left {φ' : ℝ → ℝ} (hd : ∀ y, HasDerivAt φ (φ' y) y) (hφ' : Continuous φ') (hψ : Continuous ψ) {N : ℝ} :
    ∫ q in upperBox N, φ' q.1 * ψ q.2 ∂((volume : Measure ℝ).prod volume) = ∫ y in Icc (-N) N, (φ y - φ (-N)) * ψ y := by
  rw [upperBox_eq, upper_left (cont_box hφ' N) (cont_box hψ N), ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : y ∈ Icc (-N) N
  · simp only [indicator_of_mem h]
    congr 1
    rw [setIntegral_indicator measurableSet_Icc]
    have h1 : Iic y ∩ Icc (-N) N = Icc (-N) y := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans h.2⟩⟩
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hφ'.intervalIntegrable _ _)
  · simp only [indicator_of_notMem h, mul_zero]

/-- The second function is a derivative. -/
lemma upperBox_right {ψ' : ℝ → ℝ} (hφ : Continuous φ) (hd : ∀ y, HasDerivAt ψ (ψ' y) y) (hψ' : Continuous ψ') {N : ℝ} :
    ∫ q in upperBox N, φ q.1 * ψ' q.2 ∂((volume : Measure ℝ).prod volume) = ∫ x in Icc (-N) N, φ x * (ψ N - ψ x) := by
  rw [upperBox_eq, upper_right (cont_box hφ N) (cont_box hψ' N), ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ Icc (-N) N
  · simp only [indicator_of_mem h]
    congr 1
    rw [setIntegral_indicator measurableSet_Icc]
    have h1 : Ioi x ∩ Icc (-N) N = Ioc x N := by
      ext y; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, h.1.trans hy.1.le, hy.2⟩⟩
    rw [h1, ← intervalIntegral.integral_of_le h.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hψ'.intervalIntegrable _ _)
  · simp only [indicator_of_notMem h, zero_mul]

/-! ### Fields that are continuously differentiable up to the end points -/

section field

variable {a b : ℝ} {u v : MeetField}

lemma slice_cont (hc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc a b) : Continuous (v t) :=
  continuousOn_univ.mp (hc.comp (Continuous.prodMk_right t).continuousOn fun y _ => ⟨ht, mem_univ y⟩)

lemma time_cont (hc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (y : ℝ) : ContinuousOn (fun t => v t y) (Icc a b) :=
  hc.comp (Continuous.prodMk_left y).continuousOn fun t ht => ⟨ht, mem_univ y⟩

variable (hs : ∀ t ∈ Icc a b, ∀ y, ContDiffAt ℝ 1 (Function.uncurry v) (t, y))
include hs

lemma field_cont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
  fun q hq => (hs q.1 hq.1 q.2).continuousAt.continuousWithinAt

lemma field_dt {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ) :
    HasDerivAt (fun s => v s y) (fderiv ℝ (Function.uncurry v) (t, y) (1, 0)) t := by
  have h := ((hs t ht y).differentiableAt one_ne_zero).hasFDerivAt
  exact h.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))

lemma field_dy {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ) :
    HasDerivAt (v t) (fderiv ℝ (Function.uncurry v) (t, y) (0, 1)) y := by
  have h := ((hs t ht y).differentiableAt one_ne_zero).hasFDerivAt
  exact h.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))

lemma field_dt_cont : ContinuousOn (Function.uncurry (dt v)) (Icc a b ×ˢ univ) := by
  intro q hq
  have h : ContinuousAt (fun z => fderiv ℝ (Function.uncurry v) z (1, 0)) q :=
    ((hs q.1 hq.1 q.2).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact h.continuousWithinAt.congr (fun z hz => (field_dt hs hz.1 z.2).deriv) (field_dt hs hq.1 q.2).deriv

lemma field_dy_cont : ContinuousOn (Function.uncurry (dy v)) (Icc a b ×ˢ univ) := by
  intro q hq
  have h : ContinuousAt (fun z => fderiv ℝ (Function.uncurry v) z (0, 1)) q :=
    ((hs q.1 hq.1 q.2).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact h.continuousWithinAt.congr (fun z hz => (field_dy hs hz.1 z.2).deriv) (field_dy hs hq.1 q.2).deriv

end field

/-! ### Integrability in time and space -/

section product

variable {a b : ℝ} {u v : MeetField}

lemma prod_aesm {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β]
    {ν : Measure β} [SFinite ν] {F : ℝ × β → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ univ)) :
    AEStronglyMeasurable F ((volume.restrict (Ioc a b)).prod ν) := by
  have h1 := (hF.mono (prod_mono Ioc_subset_Icc_self subset_rfl)).aestronglyMeasurable (μ := (volume : Measure ℝ).prod ν)
    (measurableSet_Ioc.prod MeasurableSet.univ)
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1

lemma field_prod_int (hc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hab : a ≤ b) {R : ℝ}
    (hb : MeetBudget a b (fun t y => |v t y|) R) : Integrable (Function.uncurry v) ((volume.restrict (Ioc a b)).prod volume) := by
  obtain ⟨g, hg, -, hvg⟩ := hb
  have hm := prod_aesm (ν := (volume : Measure ℝ)) hc
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    exact (integrable_norm_iff (slice_cont hc ht').aestronglyMeasurable).1 (hvg t ht').1
  · refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg) hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact (hvg t (Ioc_subset_Icc_self ht)).2

lemma pair_cont (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ)) (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => u q.1 q.2.1 * v q.1 q.2.2) (Icc a b ×ˢ univ) := by
  have h1 : MapsTo (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  have h2 : MapsTo (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  exact (hu.comp (by fun_prop) h1).mul (hv.comp (by fun_prop) h2)

lemma pair_prod_int (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ)) (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hab : a ≤ b) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume a b)
    (h : ∀ t ∈ Icc a b, Integrable (u t) volume ∧ Integrable (v t) volume ∧ (∫ x, |u t x|) * (∫ y, |v t y|) ≤ G t) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => u q.1 q.2.1 * v q.1 q.2.2)
      ((volume.restrict (Ioc a b)).prod ((volume : Measure ℝ).prod volume)) := by
  have hc := pair_cont hu hv
  have hm := prod_aesm (ν := (volume : Measure ℝ).prod volume) hc
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨h1, h2, -⟩ := h t (Ioc_subset_Icc_self ht)
    exact h1.mul_prod h2
  · refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hG) hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨h1, h2, h3⟩ := h t (Ioc_subset_Icc_self ht)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) h3
    simp only [norm_mul, Real.norm_eq_abs]
    exact integral_prod_mul (fun x => |u t x|) (fun y => |v t y|)

/-- A continuous function on a compact box. -/
lemma box_prod_int {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ univ)) (N : ℝ) :
    Integrable F ((volume.restrict (Ioc a b)).prod (((volume : Measure ℝ).prod volume).restrict (upperBox N))) := by
  have h1 : IntegrableOn F (Icc a b ×ˢ (Icc (-N) N ×ˢ Icc (-N) N)) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (hF.mono (prod_mono subset_rfl (subset_univ _))).integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  rw [Measure.prod_restrict]
  exact h1.mono_set (prod_mono Ioc_subset_Icc_self inter_subset_right)

end product

/-- An integrable function is not bounded from below by a positive number near infinity. -/
lemma not_eventually_pos {h : ℝ → ℝ} (hh : Integrable h volume) {c : ℝ} (hc : 0 < c) : ¬ ∀ᶠ x in atTop, c ≤ h x := by
  intro he
  obtain ⟨X, hX⟩ := eventually_atTop.1 he
  have h1 : IntegrableOn (fun _ : ℝ => c) (Ioi X) volume := by
    refine Integrable.mono' hh.integrableOn aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hc.le]
    exact hX x (le_of_lt hx)
  rw [integrableOn_const_iff] at h1
  rcases h1 with h1 | h1
  · exact hc.ne' (by simpa using h1)
  · simp at h1

end MeetWork

end DiffusionWaves
