-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxT

public import DiffusionWaves.Kinetic.Defs

public import GasFollowsEuler.Steps.CitedRegularityAux

public import Mathlib.Analysis.Calculus.ContDiff.Convolution

public import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Tactic

@[expose] public section

/-!
# Means over squares in the plane of `(t, x)`

Smoothness, derivatives and bounds for the means of a function of `(t, x)` with a product of two smooth functions.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter

open scoped ENNReal Topology Convolution

/-- The mean of `Q` with the weight `α(r) β(q)`. -/
noncomputable def Mol (α β : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ r : ℝ, ∫ q : ℝ, α r * β q * Q (t - r) (x - q)

/-- A smooth function with support in `[1/4, 3/4]`. -/
structure Ts (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) α
  supp : ∀ r, r ∉ Icc (1 / 4 : ℝ) (3 / 4) → α r = 0

lemma ts_chi : Ts chi := by
  refine ⟨chiB.contDiff_normed, fun r hr => ?_⟩
  have h := chiB.support_normed_eq (μ := volume)
  by_contra hne
  have h1 : r ∈ Function.support (chiB.normed volume) := hne
  rw [h, Metric.mem_ball, Real.dist_eq] at h1
  have h2 : chiB.rOut = 1 / 4 := rfl
  rw [h2, abs_lt] at h1
  exact hr ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma chi_nonneg (r : ℝ) : 0 ≤ chi r := chiB.nonneg_normed r

lemma chi_int : ∫ r, chi r = 1 := chiB.integral_normed

lemma Ts.deriv {α : ℝ → ℝ} (h : Ts α) : Ts (deriv α) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2, fun r hr => ?_⟩
  have : α =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with s hs
    exact h.supp s hs
  rw [this.deriv_eq]
  simp

lemma Ts.compact {α : ℝ → ℝ} (h : Ts α) : HasCompactSupport α :=
  HasCompactSupport.intro isCompact_Icc fun r hr => h.supp r hr

lemma Ts.bound {α : ℝ → ℝ} (h : Ts α) : ∃ C > (0 : ℝ), ∀ r, |α r| ≤ C := by
  obtain ⟨C, hC⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  exact ⟨max C 1, by positivity, fun r => (hC r).trans (le_max_left _ _)⟩

/-- A function that can be averaged: measurable, and bounded almost everywhere. -/
structure Av (C : ℝ) (Q : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry Q)
  bd : ∀ᵐ p : ℝ × ℝ, |Q p.1 p.2| ≤ C

lemma Av.swap {C : ℝ} {Q : ℝ → ℝ → ℝ} (h : Av C Q) : Av C (fun x t => Q t x) := by
  refine ⟨h.meas.comp measurable_swap, ?_⟩
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h.bd

lemma Av.locInt {C : ℝ} {Q : ℝ → ℝ → ℝ} (h : Av C Q) : LocallyIntegrable (Function.uncurry Q) (volume : Measure (ℝ × ℝ)) := by
  refine (locallyIntegrable_const C).mono h.meas.aestronglyMeasurable ?_
  filter_upwards [h.bd] with p hp
  rw [Real.norm_eq_abs]
  exact hp.trans (le_abs_self C)

variable {α β : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {C : ℝ}

/-- The kernel is bounded by a multiple of the indicator of a square. -/
lemma ker_box (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ t x, ∀ p : ℝ × ℝ, |α (t - p.1) * β (x - p.2)| ≤
    (Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun _ => A) p := by
  obtain ⟨A, hA, ha⟩ := hα.bound
  obtain ⟨B, hB, hb⟩ := hβ.bound
  refine ⟨A * B, by positivity, fun t x p => ?_⟩
  by_cases h : p ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
  · rw [indicator_of_mem h, abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) hA.le
  · rw [indicator_of_notMem h]
    refine le_of_eq ?_
    rw [abs_eq_zero, mul_eq_zero]
    by_contra hc
    push Not at hc
    have h1 : t - p.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      by_contra h2; exact hc.1 (hα.supp _ h2)
    have h2 : x - p.2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      by_contra h2; exact hc.2 (hβ.supp _ h2)
    exact h ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩

lemma ker_meas (hα : Ts α) (hβ : Ts β) (t x : ℝ) : Measurable fun p : ℝ × ℝ => α (t - p.1) * β (x - p.2) := by
  have := hα.smooth.continuous.measurable
  have := hβ.smooth.continuous.measurable
  fun_prop

lemma box_int (A t x : ℝ) : Integrable ((Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun _ : ℝ × ℝ => A)) := by
  refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
  exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

lemma molI_int (hα : Ts α) (hβ : Ts β) (h : Av C Q) (t x : ℝ) :
    Integrable fun p : ℝ × ℝ => α (t - p.1) * β (x - p.2) * Q p.1 p.2 := by
  obtain ⟨A, hA, hk⟩ := ker_box hα hβ
  refine (box_int (A * |C|) t x).mono' ((ker_meas hα hβ t x).mul h.meas).aestronglyMeasurable ?_
  filter_upwards [h.bd] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hk t x p
  have h2 := hp.trans (le_abs_self C)
  by_cases hb : p ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
  · rw [indicator_of_mem hb] at h1 ⊢
    exact mul_le_mul h1 h2 (abs_nonneg _) hA.le
  · rw [indicator_of_notMem hb] at h1 ⊢
    rw [le_antisymm h1 (abs_nonneg _), zero_mul]

lemma mol_prod (hα : Ts α) (hβ : Ts β) (h : Av C Q) (t x : ℝ) :
    Mol α β Q t x = ∫ p : ℝ × ℝ, α (t - p.1) * β (x - p.2) * Q p.1 p.2 := by
  rw [Measure.volume_eq_prod, integral_prod _ (molI_int hα hβ h t x)]
  unfold Mol
  rw [← integral_sub_left_eq_self (fun r => ∫ q, α (t - r) * β (x - q) * Q r q) volume t]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  rw [← integral_sub_left_eq_self (fun q => α (t - (t - r)) * β (x - q) * Q (t - r) q) volume x]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [sub_sub_cancel]

lemma mol_swap (hα : Ts α) (hβ : Ts β) (h : Av C Q) (t x : ℝ) : Mol α β Q t x = Mol β α (fun x t => Q t x) x t := by
  rw [mol_prod hα hβ h, mol_prod hβ hα h.swap, Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

lemma mol_smooth (hα : Ts α) (hβ : Ts β) (h : Av C Q) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (Mol α β Q)) := by
  set k : ℝ × ℝ → ℝ := fun p => α p.1 * β p.2 with hk
  have hks : ContDiff ℝ (⊤ : ℕ∞) k := (hα.smooth.comp contDiff_fst).mul (hβ.smooth.comp contDiff_snd)
  have hkc : HasCompactSupport k := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).prod (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)))
      fun p hp => ?_
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · simp [hk, hα.supp _ hp]
    · simp [hk, hβ.supp _ hp]
  have h1 := hkc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) h.locInt hks
  have e : Function.uncurry (Mol α β Q) = (Function.uncurry Q ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) := by
    funext p
    obtain ⟨t, x⟩ := p
    simp only [Function.uncurry]
    rw [mol_prod hα hβ h, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hk, ContinuousLinearMap.mul_apply', Prod.fst_sub, Prod.snd_sub]
    rw [show Function.uncurry Q p = Q p.1 p.2 from rfl]
    ring
  rw [e]
  exact h1

lemma mol_hasDt (hα : Ts α) (hβ : Ts β) (h : Av C Q) (t x : ℝ) :
    HasDerivAt (fun s => Mol α β Q s x) (Mol (deriv α) β Q t x) t := by
  obtain ⟨A, hA, hk⟩ := ker_box hα.deriv hβ
  have e : (fun s => Mol α β Q s x) = fun s => ∫ p : ℝ × ℝ, α (s - p.1) * β (x - p.2) * Q p.1 p.2 :=
    funext fun s => mol_prod hα hβ h s x
  rw [e, mol_prod hα.deriv hβ h]
  set S : Set (ℝ × ℝ) := Icc (t - 2) (t + 1) ×ˢ Icc (x - 1) x with hS
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t 1) (bound := S.indicator fun _ => A * |C|)
    (Metric.ball_mem_nhds t one_pos) (Eventually.of_forall fun s => ((ker_meas hα hβ s x).mul h.meas).aestronglyMeasurable)
    (molI_int hα hβ h t x) (F' := fun s p => deriv α (s - p.1) * β (x - p.2) * Q p.1 p.2)
    ((ker_meas hα.deriv hβ t x).mul h.meas).aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [h.bd] with p hp s hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hk s x p
    have h2 := hp.trans (le_abs_self C)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    by_cases hb : p ∈ Icc (s - 1) s ×ˢ Icc (x - 1) x
    · have hb' : p ∈ S := ⟨⟨by linarith [hb.1.1, hs.1], by linarith [hb.1.2, hs.2]⟩, hb.2⟩
      rw [indicator_of_mem hb] at h1
      rw [indicator_of_mem hb']
      exact mul_le_mul h1 h2 (abs_nonneg _) hA.le
    · rw [indicator_of_notMem hb] at h1
      rw [le_antisymm h1 (abs_nonneg _), zero_mul]
      exact indicator_nonneg (fun _ _ => by positivity) _
  · refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
    exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  · refine Eventually.of_forall fun p s _ => ?_
    have h1 : HasDerivAt (fun s => α (s - p.1)) (deriv α (s - p.1)) s :=
      HasDerivAt.comp_sub_const s p.1 ((hα.smooth.differentiable (by simp)) (s - p.1)).hasDerivAt
    exact (h1.mul_const _).mul_const _

lemma mol_dt (hα : Ts α) (hβ : Ts β) (h : Av C Q) : dt (Mol α β Q) = Mol (deriv α) β Q :=
  funext fun t => funext fun x => (mol_hasDt hα hβ h t x).deriv

lemma mol_dy (hα : Ts α) (hβ : Ts β) (h : Av C Q) : dy (Mol α β Q) = Mol α (deriv β) Q := by
  funext t x
  have e : Mol α β Q t = fun x => Mol β α (fun x t => Q t x) x t := funext fun x => mol_swap hα hβ h t x
  unfold dy
  rw [e, (mol_hasDt hβ hα h.swap x t).deriv, ← mol_swap hα hβ.deriv h]

/-! ### Bounds by integrals over squares -/

/-- The integral over the square `[t - 1, t] × [x - 1, x]`. -/
noncomputable def bx (P : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) : ℝ≥0∞ := ∫⁻ r in Icc (t - 1) t, ∫⁻ q in Icc (x - 1) x, P r q

lemma bx_mono {P P' : ℝ → ℝ → ℝ≥0∞} {t x : ℝ} (h : ∀ r ∈ Icc (t - 1) t, ∀ q, P r q ≤ P' r q) : bx P t x ≤ bx P' t x :=
  setLIntegral_mono' measurableSet_Icc fun r hr => lintegral_mono fun q => h r hr q

lemma bx_add {P P' : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t x : ℝ) :
    bx (fun r q => P r q + P' r q) t x = bx P t x + bx P' t x := by
  unfold bx
  rw [← lintegral_add_left (by exact hP.lintegral_prod_right')]
  refine lintegral_congr fun r => ?_
  exact lintegral_add_left (hP.comp measurable_prodMk_left) _

lemma bx_const_mul {P : ℝ → ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (t x : ℝ) :
    bx (fun r q => c * P r q) t x = c * bx P t x := by
  unfold bx
  simp_rw [lintegral_const_mul' _ _ hc]

lemma bx_eq {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t x : ℝ) :
    bx P t x = ∫⁻ p in Icc (t - 1) t ×ˢ Icc (x - 1) x, P p.1 p.2 := by
  unfold bx
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (lintegral_prod (μ := volume.restrict (Icc (t - 1) t)) (ν := volume.restrict (Icc (x - 1) x))
    (fun p : ℝ × ℝ => P p.1 p.2) hP.aemeasurable).symm

/-- The integral in `x`. -/
lemma bx_int {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t : ℝ) :
    (∫⁻ x, bx P t x) = ∫⁻ r in Icc (t - 1) t, ∫⁻ x, P r x := by
  unfold bx
  have h1 : ∀ r x, (∫⁻ q in Icc (x - 1) x, P r q) = ∫⁻ q in Icc (-1 : ℝ) 0, P r (x + q) := by
    intro r x
    have h2 := (measurePreserving_add_left (volume : Measure ℝ) x).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft x) (P r) (Icc (x - 1) x)
    rw [← h2]
    congr 2
    ext q
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  simp_rw [h1]
  have hm2 : Measurable (fun p : ℝ × ℝ => ∫⁻ q in Icc (-1 : ℝ) 0, P p.2 (p.1 + q)) := by
    have : Measurable (fun p : (ℝ × ℝ) × ℝ => P p.1.2 (p.1.1 + p.2)) :=
      hP.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1 + p.2))
    exact this.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hm3 : Measurable (fun p : ℝ × ℝ => P r (p.1 + p.2)) :=
    hP.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (r, p.1 + p.2))
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  simp_rw [lintegral_add_right_eq_self (fun x => P r x)]
  simp

/-- The integral in `t`. -/
lemma time_int {p : ℝ → ℝ≥0∞} (hp : Measurable p) (t₁ t₂ : ℝ) :
    (∫⁻ t in Icc t₁ t₂, ∫⁻ r in Icc (t - 1) t, p r) ≤ ∫⁻ r in Icc (t₁ - 1) t₂, p r := by
  have h1 : ∀ t, (∫⁻ r in Icc (t - 1) t, p r) = ∫⁻ r, (if r ∈ Icc (t - 1) t then p r else 0) := by
    intro t
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Icc (t - 1) t <;> simp [hr]
  simp_rw [h1]
  have hm : Measurable (fun q : ℝ × ℝ => if q.2 ∈ Icc (q.1 - 1) q.1 then p q.2 else 0) := by
    refine Measurable.ite ?_ (hp.comp measurable_snd) measurable_const
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Icc (t₁ - 1) t₂
  · rw [indicator_of_mem hr]
    calc _ ≤ ∫⁻ t in Icc r (r + 1), p r := by
          rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_mono fun t => ?_
          simp only [indicator]
          split_ifs with h1 h2 h3 h4 <;> first | exact le_rfl | exact zero_le | skip
          exact absurd ⟨h2.2, by linarith [h2.1]⟩ h3
      _ = p r := by simp
  · rw [indicator_of_notMem hr]
    refine le_of_eq ?_
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun t ht => ?_]
    · simp
    · simp only
      rw [ite_eq_right]
      intro h2
      exact hr ⟨by linarith [h2.1, ht.1], by linarith [h2.2, ht.2]⟩

/-- The square of a mean. -/
lemma mol_sq (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ (C : ℝ) (Q : ℝ → ℝ → ℝ), Av C Q → ∀ t x,
    ENNReal.ofReal (Mol α β Q t x ^ 2) ≤ ENNReal.ofReal A * bx (fun r q => ENNReal.ofReal (Q r q ^ 2)) t x := by
  obtain ⟨A, hA, hk⟩ := ker_box hα hβ
  refine ⟨A ^ 2, by positivity, fun C Q h t x => ?_⟩
  have hsq : ∀ y : ℝ, ENNReal.ofReal (y ^ 2) = ‖y‖ₑ ^ 2 := fun y => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hm : Measurable (Function.uncurry fun r q => ENNReal.ofReal (Q r q ^ 2)) := (h.meas.pow_const 2).ennreal_ofReal
  set S : Set (ℝ × ℝ) := Icc (t - 1) t ×ˢ Icc (x - 1) x with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSv : (volume : Measure (ℝ × ℝ)) S = 1 := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have h1 : ‖Mol α β Q t x‖ₑ ≤ ENNReal.ofReal A * ∫⁻ p in S, ‖Q p.1 p.2‖ₑ := by
    rw [mol_prod hα hβ h]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSm]
    refine lintegral_mono fun p => ?_
    have h2 := hk t x p
    rw [eNorm_mul]
    by_cases hb : p ∈ S
    · rw [indicator_of_mem hb] at h2 ⊢
      refine mul_le_mul_left ?_ _
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal h2
    · rw [indicator_of_notMem hb] at h2 ⊢
      rw [Real.eNorm_eq_ofReal_abs, le_antisymm h2 (abs_nonneg _), ENNReal.ofReal_zero, zero_mul]
  have h3 : (∫⁻ p in S, ‖Q p.1 p.2‖ₑ) ^ 2 ≤ bx (fun r q => ENNReal.ofReal (Q r q ^ 2)) t x := by
    have h4 := GasFollowsEuler.lintegral_mul_sq_le (μ := volume.restrict S) (a := fun _ => (1 : ℝ≥0∞))
      (b := fun p : ℝ × ℝ => ‖Q p.1 p.2‖ₑ) (by fun_prop) (by exact h.meas.eNorm.aemeasurable)
    simp only [one_mul, one_pow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hSv] at h4
    rw [bx_eq hm]
    simp_rw [hsq]
    exact h4
  rw [hsq]
  refine (pow_le_pow_left h1 2).trans ?_
  rw [mul_pow, ← ENNReal.ofReal_pow hA.le]
  exact mul_le_mul_right h3 _

/-- If `Q` is bounded and in `L²` of the plane, its means are bounded and in `L²` with all their derivatives. -/
lemma mol_LC (h : Av C Q) (h2 : (∫⁻ r, ∫⁻ x, ENNReal.ofReal (Q r x ^ 2)) < ⊤) (n : ℕ) :
    ∀ {α β : ℝ → ℝ}, Ts α → Ts β → LC univ n (Mol α β Q) := by
  have base : ∀ {α β : ℝ → ℝ}, Ts α → Ts β → Sm univ (Mol α β Q) ∧ Bd univ (Mol α β Q) ∧ Sq univ (Mol α β Q) := by
    intro α β hα hβ
    have hs := mol_smooth hα hβ h
    refine ⟨hs.contDiffOn, fun S _ _ => ?_, fun S _ _ => ?_⟩
    · obtain ⟨A, hA, hk⟩ := ker_box hα hβ
      refine ⟨A * |C|, fun t _ x => ?_⟩
      rw [mol_prod hα hβ h, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (box_int (A * |C|) t x) ?_).trans ?_
      · filter_upwards [h.bd] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hk t x p
        have h2 := hp.trans (le_abs_self C)
        by_cases hb : p ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
        · rw [indicator_of_mem hb] at h1 ⊢
          exact mul_le_mul h1 h2 (abs_nonneg _) hA.le
        · rw [indicator_of_notMem hb] at h1 ⊢
          rw [le_antisymm h1 (abs_nonneg _), zero_mul]
      · rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const]
        refine le_of_eq ?_
        have : (volume : Measure (ℝ × ℝ)).real (Icc (t - 1) t ×ˢ Icc (x - 1) x) = 1 := by
          rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
          norm_num
        rw [this, one_smul]
    · obtain ⟨A, hA, hk⟩ := mol_sq hα hβ
      have hm : Measurable (Function.uncurry fun r q => ENNReal.ofReal (Q r q ^ 2)) := (h.meas.pow_const 2).ennreal_ofReal
      refine ⟨(ENNReal.ofReal A * ∫⁻ r, ∫⁻ x, ENNReal.ofReal (Q r x ^ 2)).toReal, fun t _ => ?_⟩
      have h3 : (∫⁻ x, ENNReal.ofReal (Mol α β Q t x ^ 2)) ≤ ENNReal.ofReal A * ∫⁻ r, ∫⁻ x, ENNReal.ofReal (Q r x ^ 2) := by
        refine (lintegral_mono fun x => hk C Q h t x).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, bx_int hm]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      have h4 : (ENNReal.ofReal A * ∫⁻ r, ∫⁻ x, ENNReal.ofReal (Q r x ^ 2)) < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2
      have hc : Continuous (fun x => Mol α β Q t x) :=
        hs.continuous.comp (by fun_prop : Continuous fun x : ℝ => (t, x))
      have hi : Integrable (fun x => Mol α β Q t x ^ 2) := by
        refine ⟨(hc.pow 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
        exact h3.trans_lt h4
      refine ⟨hi, ?_⟩
      rw [← ENNReal.ofReal_le_iff_le_toReal h4.ne, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)]
      exact h3
  induction n with
  | zero => exact fun hα hβ => base hα hβ
  | succ n ih =>
    intro α β hα hβ
    refine ⟨base hα hβ, ?_, ?_⟩
    · rw [mol_dt hα hβ h]; exact ih hα.deriv hβ
    · rw [mol_dy hα hβ h]; exact ih hα hβ.deriv

end DiffusionWaves.FB
