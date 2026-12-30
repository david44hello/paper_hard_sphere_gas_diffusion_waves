-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxA

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### Bounds at the ends of free paths -/

lemma rational_end_bounds {a b W : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b))
    (hq : ∀ q : ℚ, (q : ℝ) ∈ Ioo a b → F q ≤ W) :
    F a ≤ W ∧ F b ≤ W := by
  have hd : ∀ u v : ℝ, a ≤ u → v ≤ b → u < v →
      ∃ r ∈ Ioo u v, F r ≤ W := by
    intro u v ha hb huv
    obtain ⟨q, hu, hv⟩ := exists_rat_btwn huv
    exact ⟨q, ⟨hu, hv⟩, hq q ⟨ha.trans_lt hu, hv.trans_le hb⟩⟩
  constructor
  · by_contra! h
    obtain ⟨δ, hδ, hs⟩ := Metric.continuousWithinAt_iff.mp
      (hc a ⟨le_rfl, hab.le⟩) (F a - W) (sub_pos.mpr h)
    obtain ⟨r, ⟨hr, hr'⟩, hF⟩ := hd a (min b (a + δ)) le_rfl
      (min_le_left _ _) (lt_min hab (by linarith))
    have hrb := hr'.trans_le (min_le_left _ _)
    have hrd := hr'.trans_le (min_le_right _ _)
    have hd' : dist r a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)]
      linarith
    have hh := hs (show r ∈ Icc a b from ⟨hr.le, hrb.le⟩) hd'
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  · by_contra! h
    obtain ⟨δ, hδ, hs⟩ := Metric.continuousWithinAt_iff.mp
      (hc b ⟨hab.le, le_rfl⟩) (F b - W) (sub_pos.mpr h)
    obtain ⟨r, ⟨hr, hr'⟩, hF⟩ := hd (max a (b - δ)) b
      (le_max_left _ _) le_rfl (max_lt hab (by linarith))
    have hra := (le_max_left _ _).trans_lt hr
    have hrd := (le_max_right _ _).trans_lt hr
    have hd' : dist r b < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr')]
      linarith
    have hh := hs (show r ∈ Icc a b from ⟨hra.le, hr'.le⟩) hd'
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]

def PathEndBounds (p W T : ℝ) (f : ℝ → Phase → ℝ) (z : Phase) : Prop :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b →
    (∀ r ∈ Ioo a b, 0 < z.1 + r * z.2 0) →
    0 ≤ z.1 + a * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
    ang z.2 ^ p * f a (ecShift a z) ≤ W ∧
      ang z.2 ^ p * f b (ecShift b z) ≤ W

lemma path_end_bounds {p α ρ θ T W : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hW : 0 ≤ W) (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) :
    ∀ᵐ z : Phase ∂volume, PathEndBounds p W T f z := by
  have ham : MeasurableSet aboveMirror :=
    measurableSet_lt measurable_const measurable_fst
  have hrat : ∀ᵐ z : Phase ∂volume, ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T →
      0 < z.1 + (q : ℝ) * z.2 0 → ang z.2 ^ p * f q (ecShift q z) ≤ W := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : (q : ℝ) ∈ Icc 0 T
    · have he : ∀ᵐ y ∂(volume.restrict aboveMirror),
          ENNReal.ofReal (ang y.2 ^ p * |f q y|) ≤ mirrorNorm p (f q) := by
        unfold mirrorNorm
        apply ae_le_essSup
        exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
      have he' := (ae_restrict_iff' ham).mp he
      filter_upwards [(ecShift_mp q).quasiMeasurePreserving.ae he'] with z hz
      intro _ hz0
      have h := (ENNReal.ofReal_le_ofReal_iff hW).mp
        ((hz (show ecShift q z ∈ aboveMirror from hz0)).trans (hb q hq))
      rw [abs_of_nonneg (hf.nonneg q hq (ecShift q z))] at h
      exact h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hf.mild, hrat] with z hz hq
  intro a ha b hb' hab hpos hxa hxb
  have hi := (hz a ha b hb' hab.le hpos hxa hxb).1
  have hc : ContinuousOn (fun r => f r (ecShift r z)) (Icc a b) := by
    have hc' := (hi.absolutelyContinuousOnInterval_intervalIntegral
      (c := a) left_mem_uIcc).continuousOn
    rw [uIcc_of_le hab.le] at hc'
    have hconst : ContinuousOn (fun _ : ℝ => f a (ecShift a z)) (Icc a b) :=
      continuousOn_const
    refine (hconst.add hc').congr ?_
    intro r hr
    have hrT : r ∈ Icc 0 T := ⟨ha.1.trans hr.1, hr.2.trans hb'.2⟩
    have hxr : 0 ≤ z.1 + r * z.2 0 := by
      rcases hr.1.eq_or_lt with h | h
      · subst r
        exact hxa
      rcases hr.2.eq_or_lt with h' | h'
      · subst r
        exact hxb
      exact (hpos r ⟨h, h'⟩).le
    exact (hz a ha r hrT hr.1
      (fun s hs => hpos s ⟨hs.1, hs.2.trans_le hr.2⟩) hxa hxr).2
  apply rational_end_bounds hab (continuousOn_const.mul hc)
  intro q hqr
  exact hq q ⟨ha.1.trans hqr.1.le, hqr.2.le.trans hb'.2⟩ (hpos q hqr)

lemma wall_reverse_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {P : X × Y → Prop} (h : ∀ᵐ q ∂μ.prod ν, P q) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := by
  have hs : MeasurePreserving (Prod.swap : Y × X → X × Y) (ν.prod μ) (μ.prod ν) := by
    refine ⟨measurable_swap, ?_⟩
    rw [Measure.prod_swap]
  have h' : ∀ᵐ q ∂ν.prod μ, P q.swap := hs.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

lemma wall_ae_nongrazing : ∀ᵐ v : Vec3 ∂volume, v 0 ≠ 0 := by
  have hp : ∀ᵐ q ∂(volume : Measure Vec3).prod (volume : Measure ℝ),
      q.1 0 + q.2 ≠ 0 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [] with v
      filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ -v 0 by simp [ae_iff]] with s hs
      exact fun h => hs (by linarith)
    · have hm : MeasurableSet {q : Vec3 × ℝ | q.1 0 + q.2 = 0} :=
        measurableSet_eq_fun (by fun_prop) measurable_const
      exact hm.compl
  obtain ⟨s, hs⟩ := (wall_reverse_ae (volume : Measure Vec3)
    (volume : Measure ℝ) hp).exists
  have ht : MeasurePreserving (fun v : Vec3 => v + (-s) • e1) volume volume :=
    measurePreserving_add_right volume _
  filter_upwards [ht.quasiMeasurePreserving.ae hs] with v hv
  simpa [PiLp.add_apply, PiLp.smul_apply, e1, stdBasis_apply, add_assoc] using hv

lemma wall_ae_contact {P : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, P z) :
    ∀ᵐ v : Vec3 ∂volume, v 0 ≠ 0 ∧ ∀ᵐ s : ℝ ∂volume, P (s * (-v 0), v) := by
  have h' := wall_reverse_ae (volume : Measure ℝ) (volume : Measure Vec3) h
  filter_upwards [h', wall_ae_nongrazing] with v hv hv0
  refine ⟨hv0, ?_⟩
  rw [ae_iff] at hv ⊢
  change volume ((fun s : ℝ => s * (-v 0)) ⁻¹' {x : ℝ | ¬ P (x, v)}) = 0
  rw [Real.volume_preimage_mul_right (neg_ne_zero.mpr hv0), hv]
  simp

lemma wall_trace_point {p W T s : ℝ} {f : ℝ → Phase → ℝ} {v : Vec3}
    (hs : s ∈ Ioo 0 T) (hv : v 0 ≠ 0)
    (h : PathEndBounds p W T f (s * (-v 0), v)) :
    ang v ^ p * f s (0, v) ≤ W := by
  have he : s * (-v 0) + s * v 0 = 0 := by ring
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
  have hT := hs.1.trans hs.2
  rcases lt_or_gt_of_ne hv with hu | hu
  · have hpos : ∀ r ∈ Ioo (0 : ℝ) s, 0 < s * (-v 0) + r * v 0 := by
      intro r hr
      nlinarith [mul_pos (sub_pos.mpr hr.2) (neg_pos.mpr hu)]
    have h0 : 0 ≤ s * (-v 0) + 0 * v 0 := by
      rw [zero_mul, add_zero]
      exact (mul_pos hs.1 (neg_pos.mpr hu)).le
    have hh := (h 0 ⟨le_rfl, hT.le⟩ s hs' hs.1 hpos h0 he.ge).2
    simpa only [ecShift, he] using hh
  · have hpos : ∀ r ∈ Ioo s T, 0 < s * (-v 0) + r * v 0 := by
      intro r hr
      nlinarith [mul_pos (sub_pos.mpr hr.1) hu]
    have hT' : 0 ≤ s * (-v 0) + T * v 0 := by
      nlinarith [mul_pos (sub_pos.mpr hs.2) hu]
    have hh := (h s hs' T ⟨hT.le, le_rfl⟩ hs.2 hpos he.ge hT').1
    simpa only [ecShift, he] using hh

lemma wall_trace_bound {p α ρ θ T W : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hW : 0 ≤ W) (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Ioo 0 T →
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f s (0, v) ≤ W := by
  have hc := wall_ae_contact (path_end_bounds hf hW hb)
  have hp : ∀ᵐ q ∂(volume : Measure Vec3).prod (volume : Measure ℝ),
      q.2 ∈ Ioo 0 T → ang q.1 ^ p * f q.2 (0, q.1) ≤ W := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hc] with v hv
      filter_upwards [hv.2] with s hs
      intro hs'
      exact wall_trace_point hs' hv.1 hs
    · have hm : Measurable (fun q : Vec3 × ℝ => f q.2 (0, q.1)) :=
        hf.meas.comp (show Measurable
          (fun q : Vec3 × ℝ => (q.2, ((0 : ℝ), q.1))) by fun_prop)
      have hle : MeasurableSet {q : Vec3 × ℝ | ang q.1 ^ p * f q.2 (0, q.1) ≤ W} := by
        apply measurableSet_le _ measurable_const
        exact (show Measurable (fun q : Vec3 × ℝ => ang q.1 ^ p) by
          unfold ang angR
          fun_prop).mul hm
      have ht : MeasurableSet {q : Vec3 × ℝ | q.2 ∈ Ioo 0 T} :=
        measurable_snd measurableSet_Ioo
      simp only [imp_iff_not_or]
      exact ht.compl.union hle
  filter_upwards [wall_reverse_ae (volume : Measure Vec3)
    (volume : Measure ℝ) hp] with s hs
  intro hs'
  filter_upwards [hs] with v hv
  exact hv hs'

/-! ### The integrated wall term -/

noncomputable def wallCurrent (ρ θ ε : ℝ) (f : ℝ → Phase → ℝ)
    (q : ℝ × Vec3) : ℝ :=
  q.2 0 * relDensity (f q.1 (0, q.2) + ε * maxwellian ρ 0 θ q.2)
    (maxwellian ρ 0 θ q.2)

lemma wallCurrent_meas (ρ θ ε : ℝ) {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (wallCurrent ρ θ ε f) := by
  have hm : Measurable (fun q : ℝ × Vec3 => f q.1 (0, q.2)) :=
    hf.comp (show Measurable (fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2))) by fun_prop)
  unfold wallCurrent relDensity maxwellian
  fun_prop

lemma wallCurrent_bound {p ρ θ ε W D : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hε : 0 < ε) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hDb : ∀ v : Vec3, ang v ^ p * maxwellian ρ 0 θ v ≤ D)
    {f : ℝ → Phase → ℝ} {s : ℝ} {v : Vec3}
    (hf : 0 ≤ f s (0, v)) (hb : ang v ^ p * f s (0, v) ≤ W) :
    ENNReal.ofReal ‖wallCurrent ρ θ ε f (s, v)‖ ≤
      velocityEnvelope p ρ θ (W + ε * D) v := by
  have hm := maxwellian_pos hρ hθ (0 : Vec3) v
  have hx := add_pos_of_nonneg_of_pos hf (mul_pos hε hm)
  have hd := wall_density_nonneg hx hm
  have hb' : ang v ^ p * |f s (0, v) + ε * maxwellian ρ 0 θ v| ≤ W + ε * D := by
    rw [abs_of_pos hx]
    linarith only [hb, mul_le_mul_of_nonneg_left (hDb v) hε.le]
  unfold wallCurrent
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd, ENNReal.ofReal_mul (abs_nonneg _)]
  exact envelope_point hp hρ hθ (by positivity) v hx.le hb'

lemma wallCurrent_integrable {p ρ θ ε W a b : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hε : 0 < ε) (hW : 0 ≤ W)
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ s ∈ Icc a b, ∀ v, 0 ≤ f s (0, v))
    (hb : ∀ᵐ s ∂volume.restrict (Icc a b),
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f s (0, v) ≤ W) :
    Integrable (wallCurrent ρ θ ε f)
      ((volume.restrict (Icc a b)).prod (volume : Measure Vec3)) := by
  obtain ⟨D, hD, hDb⟩ := wall_gas_weight (p := p) (by linarith) hρ hθ
  let G := velocityEnvelope p ρ θ (W + ε * D)
  let J := wallCurrent ρ θ ε f
  let μ := (volume.restrict (Icc a b)).prod (volume : Measure Vec3)
  have hG : Measurable G := envelope_meas _ _ _ _
  have hJ : Measurable J := wallCurrent_meas ρ θ ε hf
  have hfin : (∫⁻ v, G v) ≠ ⊤ :=
    envelope_finite hp hρ hθ (by positivity : 0 ≤ W + ε * D)
  have hdom : ∀ᵐ q ∂μ, ENNReal.ofReal ‖J q‖ ≤ G q.2 := by
    unfold μ
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with s hs hs'
      filter_upwards [hs] with v hv
      exact wallCurrent_bound hp hρ hθ hε hW hD hDb (hf0 s hs' v) hv
    · exact measurableSet_le (by fun_prop) (hG.comp measurable_snd)
  have hfin' : (∫⁻ q, G q.2 ∂μ) < ⊤ := by
    unfold μ
    rw [lintegral_prod (fun q : ℝ × Vec3 => G q.2)
      (hG.comp measurable_snd).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) ENNReal.ofReal_lt_top
  have hi : Integrable (fun q => ‖J q‖) μ := by
    refine ⟨hJ.norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => norm_nonneg (J q))]
    exact lt_of_le_of_lt (lintegral_mono_ae hdom) hfin'
  exact hi.mono' hJ.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)

lemma wallCurrent_nonpos {ρ θ ε a b : ℝ} {f : ℝ → Phase → ℝ}
    (hi : Integrable (wallCurrent ρ θ ε f)
      ((volume.restrict (Icc a b)).prod (volume : Measure Vec3)))
    (hs : ∀ᵐ s ∂volume.restrict (Icc a b),
      wallEntropyFlux ρ θ ε (fun v => f s (0, v)) ≤ 0) :
    (∫ q, wallCurrent ρ θ ε f q
      ∂((volume.restrict (Icc a b)).prod (volume : Measure Vec3))) ≤ 0 := by
  rw [integral_prod _ hi]
  exact integral_nonpos_of_ae hs

end DiffusionWaves.WallEnt
