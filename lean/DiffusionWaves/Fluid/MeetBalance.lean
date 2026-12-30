-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetingsPart1

public import DiffusionWaves.Fluid.Smooth

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

public import DiffusionWaves.Fluid.MeetBalanceAux

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

lemma meet_left_measurable {a b M R : ℝ} {d f : MeetField}
    (hd : MeetCurrent a b d f M R) {t : ℝ} (ht : t ∈ Icc a b) :
    Measurable (meetLeft d t) := by
  have hi := (hd.mass t ht).1
  have hmono : Monotone (meetLeft d t) := by
    intro x y hxy
    unfold meetLeft
    rw [← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Iic]
    refine integral_mono (hi.indicator measurableSet_Iic)
      (hi.indicator measurableSet_Iic) ?_
    intro z
    by_cases hx : z ∈ Iic x
    · have hy : z ∈ Iic y := le_trans hx hxy
      rw [indicator_of_mem hx, indicator_of_mem hy]
    · rw [indicator_of_notMem hx]
      by_cases hy : z ∈ Iic y
      · rw [indicator_of_mem hy]
        exact hd.nonneg t ht z
      · rw [indicator_of_notMem hy]
  exact hmono.measurable

lemma meet_pair_integrable {a b M N R S : ℝ} {d f e g : MeetField}
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun y => meetLeft d t y * e t y) volume := by
  have hi := (he.mass t ht).1
  refine (hi.const_mul M).mono'
    ((meet_left_measurable hd ht).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => by
    obtain ⟨hl, hu⟩ := (meet_primitive_bounds hd ht y).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (he.nonneg t ht y))]
    exact mul_le_mul_of_nonneg_right hu (he.nonneg t ht y)

lemma meet_density_flux_integrable
    {a b M N R S : ℝ} {d f e g : MeetField}
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun y => d t y * g t y) volume := by
  obtain ⟨D, hD⟩ := hd.bounded
  obtain ⟨_, k, _, _, hk⟩ := he.flux_int
  have hi := (hk t ht).1
  have hc : Continuous (g t) := by
    rw [continuous_iff_continuousAt]
    intro y
    have h := (he.smooth_f t ht y).continuousAt
    have hemb : ContinuousAt (fun x : ℝ => (t, x)) y :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact h.comp hemb
  refine (hi.const_mul D).mono'
    ((hd.mass t ht).1.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd.nonneg t ht y)]
    exact mul_le_mul_of_nonneg_right (hD t ht y) (abs_nonneg _)

lemma meet_cross_integrable {a b M N R S : ℝ} {d f e g : MeetField}
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (meetCross d f e g t) volume :=
  (meet_density_flux_integrable hd he ht).sub
    (meet_density_flux_integrable he hd ht)

lemma has_dt {a b : ℝ} {v : MeetField} (hs : ∀ t ∈ Icc a b, ∀ y, ContDiffAt ℝ 1 (Function.uncurry v) (t, y)) {t : ℝ}
    (ht : t ∈ Icc a b) (y : ℝ) : HasDerivAt (fun s => v s y) (dt v t y) t := (field_dt hs ht y).differentiableAt.hasDerivAt

lemma has_dy {a b : ℝ} {v : MeetField} (hs : ∀ t ∈ Icc a b, ∀ y, ContDiffAt ℝ 1 (Function.uncurry v) (t, y)) {t : ℝ}
    (ht : t ∈ Icc a b) (y : ℝ) : HasDerivAt (v t) (dy v t y) y := (field_dy hs ht y).differentiableAt.hasDerivAt

lemma box_int {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (N : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => φ q.1 * ψ q.2) (upperBox N) ((volume : Measure ℝ).prod volume) :=
  (((hφ.comp continuous_fst).mul (hψ.comp continuous_snd)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set inter_subset_right

/-- The balance on a bounded triangle for one time. -/
lemma box_balance {f g d e f' g' p q : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hg : ∀ y, HasDerivAt g (g' y) y)
    (hf' : Continuous f') (hg' : Continuous g') (hd : Continuous d) (he : Continuous e) (hp : Continuous p) (hq : Continuous q) (N : ℝ) :
    ∫ z in upperBox N, (p z.1 * e z.2 + d z.1 * q z.2) ∂((volume : Measure ℝ).prod volume) =
      (∫ y in Icc (-N) N, (d y * g y - e y * f y)) +
        (∫ z in upperBox N, ((p z.1 + f' z.1) * e z.2 + d z.1 * (q z.2 + g' z.2)) ∂((volume : Measure ℝ).prod volume)) +
          (f (-N) * (∫ y in Icc (-N) N, e y) - g N * ∫ x in Icc (-N) N, d x) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hI : ∀ k : ℝ → ℝ, Continuous k → IntegrableOn k (Icc (-N) N) volume := fun k hk => hk.continuousOn.integrableOn_compact isCompact_Icc
  have hef : IntegrableOn (fun y => e y * f y) (Icc (-N) N) volume := hI _ (he.mul hfc)
  have hdg : IntegrableOn (fun y => d y * g y) (Icc (-N) N) volume := hI _ (hd.mul hgc)
  have h1 := upperBox_left hf hf' he (N := N)
  have h2 := upperBox_right hd hg hg' (N := N)
  have h3 : ∫ y in Icc (-N) N, (f y - f (-N)) * e y = (∫ y in Icc (-N) N, e y * f y) - f (-N) * ∫ y in Icc (-N) N, e y := by
    rw [← integral_const_mul, ← integral_sub hef ((hI _ he).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h4 : ∫ x in Icc (-N) N, d x * (g N - g x) = g N * (∫ x in Icc (-N) N, d x) - ∫ y in Icc (-N) N, d y * g y := by
    rw [← integral_const_mul, ← integral_sub ((hI _ hd).const_mul _) hdg]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h5 : ∫ z in upperBox N, ((p z.1 + f' z.1) * e z.2 + d z.1 * (q z.2 + g' z.2)) ∂((volume : Measure ℝ).prod volume) =
      (∫ z in upperBox N, (p z.1 * e z.2 + d z.1 * q z.2) ∂((volume : Measure ℝ).prod volume)) +
        ((∫ z in upperBox N, f' z.1 * e z.2 ∂((volume : Measure ℝ).prod volume)) +
          ∫ z in upperBox N, d z.1 * g' z.2 ∂((volume : Measure ℝ).prod volume)) := by
    have i1 : IntegrableOn (fun z : ℝ × ℝ => p z.1 * e z.2 + d z.1 * q z.2) (upperBox N) ((volume : Measure ℝ).prod volume) :=
      (box_int hp he N).add (box_int hd hq N)
    have i2 : IntegrableOn (fun z : ℝ × ℝ => f' z.1 * e z.2 + d z.1 * g' z.2) (upperBox N) ((volume : Measure ℝ).prod volume) :=
      (box_int hf' he N).add (box_int hd hg' N)
    rw [← integral_add (box_int hf' he N) (box_int hd hg' N), ← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [h5, h1, h2, h3, h4, integral_sub hdg hef]
  ring

lemma set_int_le {k : ℝ → ℝ} (hk : Integrable k volume) (h0 : ∀ y, 0 ≤ k y) {M : ℝ} (hM : (∫ y, k y) ≤ M) (N : ℝ) :
    |∫ y in Icc (-N) N, k y| ≤ M := by
  rw [abs_of_nonneg (integral_nonneg h0)]
  exact (setIntegral_le_integral hk (Eventually.of_forall h0)).trans hM

lemma upperBox_mono : Monotone upperBox := fun N K h =>
  inter_subset_inter_right _ (prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h))

lemma upperBox_union : ⋃ N, upperBox N = upper := by
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨N, h, -⟩; exact h
  · intro h
    refine ⟨max |q.1| |q.2|, h, ?_⟩
    exact ⟨abs_le.1 (le_max_left _ _), abs_le.1 (le_max_right _ _)⟩

lemma line_union : ⋃ N : ℝ, Icc (-N) N = univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨|y|, abs_le.1 le_rfl⟩

lemma meet_balance_evolution {a b M N R S : ℝ} {d f e g : MeetField}
    (hab : a ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S)
    (hip : ∀ t ∈ Icc a b, Integrable (fun y => meetLeft d t y * e t y) volume)
    (hic : ∀ t ∈ Icc a b, Integrable (meetCross d f e g t) volume) :
    MeetFinite a b (meetBalance d f e g) ∧
    meetIntegral a b (meetBalance d f e g) =
      meetPair d e b - meetPair d e a := by
  obtain ⟨D, hD⟩ := hd.bounded
  obtain ⟨E, hE⟩ := he.bounded
  obtain ⟨Kf, hKf⟩ := hd.flux_int
  obtain ⟨Kg, hKg⟩ := he.flux_int
  have hdc := field_cont hd.smooth_d
  have hfc := field_cont hd.smooth_f
  have hec := field_cont he.smooth_d
  have hgc := field_cont he.smooth_f
  have hdd := field_dt_cont hd.smooth_d
  have hed := field_dt_cont he.smooth_d
  have hff := field_dy_cont hd.smooth_f
  have hgg := field_dy_cont he.smooth_f
  obtain ⟨r, hr⟩ : ∃ r : MeetField, r = fun t y => dt d t y + dy f t y := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : MeetField, s = fun t y => dt e t y + dy g t y := ⟨_, rfl⟩
  have hrc : ContinuousOn (Function.uncurry r) (Icc a b ×ˢ univ) := by rw [hr]; exact hdd.add hff
  have hsc : ContinuousOn (Function.uncurry s) (Icc a b ×ˢ univ) := by rw [hs]; exact hed.add hgg
  have hfp := field_prod_int hfc hab hKf
  have hgp := field_prod_int hgc hab hKg
  have hIoc : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ)), q.1 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hX : Integrable (Function.uncurry (meetCross d f e g)) ((volume.restrict (Ioc a b)).prod volume) := by
    refine Integrable.mono' ((hgp.norm.const_mul D).add (hfp.norm.const_mul E)) (prod_aesm ((hdc.mul hgc).sub (hec.mul hfc))) ?_
    filter_upwards [hIoc] with q hq
    have hq' := Ioc_subset_Icc_self hq
    simp only [Function.uncurry, meetCross, Pi.add_apply, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hd.nonneg q.1 hq' q.2)]
      exact mul_le_mul_of_nonneg_right (hD q.1 hq' q.2) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (he.nonneg q.1 hq' q.2)]
      exact mul_le_mul_of_nonneg_right (hE q.1 hq' q.2) (abs_nonneg _)
  obtain ⟨kr, hkr, -, hrb⟩ := hd.source
  obtain ⟨ks, hks, -, hsb⟩ := he.source
  have hri : ∀ t ∈ Icc a b, Integrable (r t) volume ∧ (∫ y, |r t y|) ≤ kr t := fun t ht =>
    ⟨(integrable_norm_iff (slice_cont hrc ht).aestronglyMeasurable).1 (by rw [hr]; exact (hrb t ht).1), by rw [hr]; exact (hrb t ht).2⟩
  have hsi : ∀ t ∈ Icc a b, Integrable (s t) volume ∧ (∫ y, |s t y|) ≤ ks t := fun t ht =>
    ⟨(integrable_norm_iff (slice_cont hsc ht).aestronglyMeasurable).1 (by rw [hs]; exact (hsb t ht).1), by rw [hs]; exact (hsb t ht).2⟩
  have hdb : ∀ t ∈ Icc a b, Integrable (d t) volume ∧ (∫ y, |d t y|) ≤ M := fun t ht => by
    simp only [abs_of_nonneg (hd.nonneg t ht _)]; exact hd.mass t ht
  have heb : ∀ t ∈ Icc a b, Integrable (e t) volume ∧ (∫ y, |e t y|) ≤ N := fun t ht => by
    simp only [abs_of_nonneg (he.nonneg t ht _)]; exact he.mass t ht
  have hW1 := pair_prod_int hrc hec hab (hkr.mul_const N) fun t ht => ⟨(hri t ht).1, (heb t ht).1,
    mul_le_mul (hri t ht).2 (heb t ht).2 (integral_nonneg fun _ => abs_nonneg _) ((integral_nonneg fun _ => abs_nonneg _).trans (hri t ht).2)⟩
  have hW2 := pair_prod_int hdc hsc hab (hks.const_mul M) fun t ht => ⟨(hdb t ht).1, (hsi t ht).1,
    mul_le_mul (hdb t ht).2 (hsi t ht).2 (integral_nonneg fun _ => abs_nonneg _) hM⟩
  have hW : Integrable (fun q : ℝ × (ℝ × ℝ) => r q.1 q.2.1 * e q.1 q.2.2 + d q.1 q.2.1 * s q.1 q.2.2)
      ((volume.restrict (Ioc a b)).prod ((volume : Measure ℝ).prod volume)) := hW1.add hW2
  have hF : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dt d q.1 q.2.1 * e q.1 q.2.2 + d q.1 q.2.1 * dt e q.1 q.2.2) (Icc a b ×ˢ univ) :=
    (pair_cont hdd hec).add (pair_cont hdc hed)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  -- the parts on a bounded triangle
  let P : ℝ → ℝ := fun K => (∫ z in upperBox K, d b z.1 * e b z.2 ∂((volume : Measure ℝ).prod volume)) -
    ∫ z in upperBox K, d a z.1 * e a z.2 ∂((volume : Measure ℝ).prod volume)
  let A : ℝ → ℝ := fun K => ∫ t in Ioc a b, ∫ y in Icc (-K) K, meetCross d f e g t y
  let B : ℝ → ℝ := fun K => ∫ t in Ioc a b, ∫ z in upperBox K, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume)
  let h : ℝ → ℝ := fun K => N * (∫ t in Ioc a b, ‖f t (-K)‖) + M * ∫ t in Ioc a b, ‖g t K‖
  have hP : ∀ K, P K = ∫ t in Ioc a b, ∫ z in upperBox K, (dt d t z.1 * e t z.2 + d t z.1 * dt e t z.2) ∂((volume : Measure ℝ).prod volume) := fun K => by
    rw [integral_integral_swap (f := fun t (z : ℝ × ℝ) => dt d t z.1 * e t z.2 + d t z.1 * dt e t z.2) (box_prod_int hF K)]
    simp only [P]
    rw [← integral_sub (box_int (slice_cont hdc hb) (slice_cont hec hb) K) (box_int (slice_cont hdc ha) (slice_cont hec ha) K)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← intervalIntegral.integral_of_le hab]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => d t z.1 * e t z.2) (fun t ht => ?_) ?_
    · rw [uIcc_of_le hab] at ht
      exact (has_dt hd.smooth_d ht z.1).mul (has_dt he.smooth_d ht z.2)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact ((time_cont hdd z.1).mul (time_cont hec z.2)).add ((time_cont hdc z.1).mul (time_cont hed z.2))
  have hC : ∀ K, |P K - A K - B K| ≤ h K := fun K => by
    have i1 := (box_prod_int hF K).integral_prod_left
    have i2 : Integrable (fun t => ∫ y in Icc (-K) K, meetCross d f e g t y) (volume.restrict (Ioc a b)) :=
      (hX.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
    have i3 : Integrable (fun t => ∫ z in upperBox K, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume)) (volume.restrict (Ioc a b)) :=
      (hW.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
    have j1 : IntegrableOn (fun t => ‖f t (-K)‖) (Ioc a b) volume :=
      (((time_cont hfc (-K)).norm).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have j2 : IntegrableOn (fun t => ‖g t K‖) (Ioc a b) volume :=
      (((time_cont hgc K).norm).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [hP K]
    simp only [A, B, h]
    have i12 : Integrable (fun t => (∫ z in upperBox K, (dt d t z.1 * e t z.2 + d t z.1 * dt e t z.2) ∂((volume : Measure ℝ).prod volume)) -
      ∫ y in Icc (-K) K, meetCross d f e g t y) (volume.restrict (Ioc a b)) := i1.sub i2
    rw [← integral_sub i1 i2, ← integral_sub i12 i3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (j1.const_mul N) (j2.const_mul M), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((j1.const_mul N).add (j2.const_mul M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have h1 := box_balance (fun y => has_dy hd.smooth_f ht' y) (fun y => has_dy he.smooth_f ht' y) (slice_cont hff ht') (slice_cont hgg ht')
      (slice_cont hdc ht') (slice_cont hec ht') (slice_cont hdd ht') (slice_cont hed ht') K
    have h2 : ∫ z in upperBox K, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume) =
        ∫ z in upperBox K, ((dt d t z.1 + dy f t z.1) * e t z.2 + d t z.1 * (dt e t z.2 + dy g t z.2)) ∂((volume : Measure ℝ).prod volume) := by
      rw [hr, hs]
    have h3 : (∫ y in Icc (-K) K, meetCross d f e g t y) = ∫ y in Icc (-K) K, (d t y * g t y - e t y * f t y) := rfl
    rw [h1, h2, h3, Real.norm_eq_abs]
    have h4 := set_int_le (hd.mass t ht').1 (hd.nonneg t ht') (hd.mass t ht').2 K
    have h5 := set_int_le (he.mass t ht').1 (he.nonneg t ht') (he.mass t ht').2 K
    have h6 : |f t (-K) * (∫ y in Icc (-K) K, e t y) - g t K * ∫ x in Icc (-K) K, d t x| ≤ N * ‖f t (-K)‖ + M * ‖g t K‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm N, mul_comm M]
      exact add_le_add (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
    refine le_trans (le_of_eq ?_) h6
    congr 1
    ring
  have hh : Integrable h volume := by
    have h1 : Integrable (fun y => ∫ t in Ioc a b, ‖f t y‖) volume := hfp.norm.integral_prod_right
    have h2 : Integrable (fun y => ∫ t in Ioc a b, ‖g t y‖) volume := hgp.norm.integral_prod_right
    exact (h1.comp_neg.const_mul N).add (h2.const_mul M)
  -- the limit
  have lP : Tendsto P atTop (𝓝 (meetPair d e b - meetPair d e a)) := by
    have h1 : ∀ t ∈ Icc a b, Tendsto (fun K => ∫ z in upperBox K, d t z.1 * e t z.2 ∂((volume : Measure ℝ).prod volume)) atTop (𝓝 (meetPair d e t)) := fun t ht => by
      have h2 := tendsto_setIntegral_of_monotone upperBox_meas upperBox_mono (f := fun z : ℝ × ℝ => d t z.1 * e t z.2)
        (μ := (volume : Measure ℝ).prod volume) ((hdb t ht).1.mul_prod (heb t ht).1).integrableOn
      rw [upperBox_union, upper_left (hdb t ht).1 (heb t ht).1] at h2
      exact h2
    exact (h1 b hb).sub (h1 a ha)
  have lA : Tendsto A atTop (𝓝 (∫ t in Ioc a b, ∫ y, meetCross d f e g t y)) := by
    have h2 := tendsto_setIntegral_of_monotone (s := fun K : ℝ => (univ : Set ℝ) ×ˢ Icc (-K) K) (fun K => MeasurableSet.univ.prod measurableSet_Icc)
      (fun K L hKL => prod_mono subset_rfl (Icc_subset_Icc (neg_le_neg hKL) hKL)) (hX.integrableOn)
    have h3 : ⋃ K : ℝ, (univ : Set ℝ) ×ˢ Icc (-K) K = univ := by rw [← prod_iUnion, line_union, univ_prod_univ]
    rw [h3, setIntegral_univ, integral_prod _ hX] at h2
    refine h2.congr fun K => ?_
    rw [setIntegral_prod _ hX.integrableOn, setIntegral_univ]
    rfl
  have lB : Tendsto B atTop (𝓝 (∫ t in Ioc a b, ∫ z in upper, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume))) := by
    have h2 := tendsto_setIntegral_of_monotone (s := fun K : ℝ => (univ : Set ℝ) ×ˢ upperBox K) (fun K => MeasurableSet.univ.prod (upperBox_meas K))
      (fun K L hKL => prod_mono subset_rfl (upperBox_mono hKL)) (hW.integrableOn)
    have h3 : ⋃ K : ℝ, (univ : Set ℝ) ×ˢ upperBox K = univ ×ˢ upper := by rw [← prod_iUnion, upperBox_union]
    rw [h3, setIntegral_prod _ hW.integrableOn, setIntegral_univ] at h2
    refine h2.congr fun K => ?_
    rw [setIntegral_prod _ hW.integrableOn, setIntegral_univ]
  have hlim : meetPair d e b - meetPair d e a - (∫ t in Ioc a b, ∫ y, meetCross d f e g t y) -
      (∫ t in Ioc a b, ∫ z in upper, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume)) = 0 := by
    by_contra hne
    have h1 := ((lP.sub lA).sub lB).abs
    have h2 := half_lt_self (abs_pos.2 hne)
    refine not_eventually_pos hh (half_pos (abs_pos.2 hne)) ?_
    filter_upwards [h1.eventually (lt_mem_nhds h2)] with K hK
    exact hK.le.trans (hC K)
  -- the balance at one time
  have hone : ∀ t ∈ Icc a b, Integrable (meetBalance d f e g t) volume ∧ (∫ y, meetBalance d f e g t y) = (∫ y, meetCross d f e g t y) +
      ∫ z in upper, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume) := fun t ht => by
    have k1 := upper_right_int (hri t ht).1 (heb t ht).1
    have k2 := upper_left_int (hdb t ht).1 (hsi t ht).1
    have k3 := hic t ht
    have k4 : meetBalance d f e g t = fun y => (meetCross d f e g t y + (∫ x in Iic y, d t x) * s t y) + r t y * ∫ x in Ioi y, e t x := by
      funext y; rw [hr, hs]; unfold meetBalance meetLeft meetRight; ring
    have k5 : Integrable (fun y => meetCross d f e g t y + (∫ x in Iic y, d t x) * s t y) volume := k3.add k2
    refine ⟨by rw [k4]; exact k5.add k1, ?_⟩
    rw [k4, integral_add k5 k1, integral_add k3 k2, integral_add ((hri t ht).1.mul_prod (heb t ht).1).integrableOn ((hdb t ht).1.mul_prod (hsi t ht).1).integrableOn,
      upper_right (hri t ht).1 (heb t ht).1, upper_left (hdb t ht).1 (hsi t ht).1]
    ring
  have m1 : Integrable (fun t => ∫ y, meetCross d f e g t y) (volume.restrict (Ioc a b)) := hX.integral_prod_left
  have m2 : Integrable (fun t => ∫ z in upper, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume)) (volume.restrict (Ioc a b)) :=
    (hW.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have m3 : (fun t => ∫ y, meetBalance d f e g t y) =ᵐ[volume.restrict (Ioc a b)] fun t => (∫ y, meetCross d f e g t y) +
      ∫ z in upper, (r t z.1 * e t z.2 + d t z.1 * s t z.2) ∂((volume : Measure ℝ).prod volume) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hone t (Ioc_subset_Icc_self ht)).2
  refine ⟨⟨fun t ht => (hone t ht).1, ?_⟩, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (m1.add m2).congr m3.symm
  · unfold meetIntegral
    rw [intervalIntegral.integral_of_le hab, integral_congr_ae m3, integral_add m1 m2]
    linarith

theorem meet_balance_identity {a b M N R S : ℝ} {d f e g : MeetField}
    (hab : a ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S) :
    (∀ t ∈ Icc a b, Integrable (fun y => meetLeft d t y * e t y) volume) ∧
    (∀ t ∈ Icc a b, Integrable (meetCross d f e g t) volume) ∧
    MeetFinite a b (meetBalance d f e g) ∧
    meetIntegral a b (meetBalance d f e g) =
      meetPair d e b - meetPair d e a := by
  have hip : ∀ t ∈ Icc a b,
      Integrable (fun y => meetLeft d t y * e t y) volume :=
    fun _ ht => meet_pair_integrable hd he ht
  have hic : ∀ t ∈ Icc a b, Integrable (meetCross d f e g t) volume :=
    fun _ ht => meet_cross_integrable hd he ht
  exact ⟨hip, hic, meet_balance_evolution hab hM hN hd he hip hic⟩

end MeetWork

end DiffusionWaves
