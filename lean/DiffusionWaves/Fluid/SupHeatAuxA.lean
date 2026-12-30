-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupremumPart1

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

noncomputable def heatWeight (t v : ℝ) : ℝ :=
  (Real.sqrt (1 + (t - v)))⁻¹

lemma heatWeight_nonneg (t v : ℝ) : 0 ≤ heatWeight t v := by
  unfold heatWeight
  positivity

lemma heatWeight_integral {q t M : ℝ}
    (hM : 0 < M) (hqt : q ≤ t) (hq : t - (1 / M) ^ 2 ≤ q) :
    ContinuousOn (heatWeight t) (Icc q t) ∧
    (∫ v in Icc q t, heatWeight t v) ≤ 2 / M := by
  have hpos (v : ℝ) (hv : v ∈ Icc q t) : 0 < 1 + (t - v) := by
    linarith [hv.2]
  have hc : ContinuousOn (heatWeight t) (Icc q t) := by
    intro v hv
    have hh : ContinuousAt (fun z : ℝ => Real.sqrt (1 + (t - z))) v := by
      fun_prop
    exact (hh.inv₀ (Real.sqrt_pos.mpr (hpos v hv)).ne').continuousWithinAt
  have hi : IntervalIntegrable (heatWeight t) volume q t :=
    (show ContinuousOn (heatWeight t) (uIcc q t) by
      rwa [uIcc_of_le hqt]).intervalIntegrable
  have hd : ∀ v ∈ uIcc q t,
      HasDerivAt (fun z : ℝ => -2 * Real.sqrt (1 + (t - z)))
        (heatWeight t v) v := by
    intro v hv
    rw [uIcc_of_le hqt] at hv
    have ha : HasDerivAt (fun z : ℝ => 1 + (t - z)) (-1) v := by
      simpa using! (((hasDerivAt_id' v).const_sub t).const_add (1 : ℝ))
    have hp := hpos v hv
    have he : heatWeight t v = -2 * (-1 / (2 * Real.sqrt (1 + (t - v)))) := by
      unfold heatWeight
      have hn := (Real.sqrt_pos.mpr hp).ne'
      field_simp
      <;> ring
    rw [he]
    exact (ha.sqrt hp.ne').const_mul (-2)
  refine ⟨hc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hqt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_self, add_zero,
    Real.sqrt_one]
  have hs : Real.sqrt (1 + (t - q)) ≤ 1 + 1 / M := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [show 0 < 1 / M by positivity]
  have he : 2 / M = 2 * (1 / M) := by ring
  rw [he]
  linarith

lemma heat_source {W : ScalarMode} {r s M L A t u : ℝ}
    (hA : 0 < A) (hM : 0 < M) (hL : 0 ≤ L)
    (hs : ScalarSize W r s M L A)
    (ht : t ∈ Icc r s) (hu : u ∈ Icc r t) :
    (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (heatWeight t p.1 * |W.f p.1 p.2|)) ≤
      ENNReal.ofReal (3 * A * L) := by
  let q := max u (t - (1 / M) ^ 2)
  have huq : u ≤ q := le_max_left _ _
  have hq : t - (1 / M) ^ 2 ≤ q := le_max_right _ _
  have hqt : q ≤ t := max_le hu.2 (sub_le_self _ (sq_nonneg _))
  have hsub : Icc q t ⊆ Icc r s :=
    fun v hv => ⟨hu.1.trans (huq.trans hv.1), hv.2.trans ht.2⟩
  let f : ℝ × ℝ → ENNReal :=
    fun p => ENNReal.ofReal (heatWeight t p.1 * |W.f p.1 p.2|)
  have hfar : (∫⁻ p in Icc u q ×ˢ (univ : Set ℝ), f p) ≤
      ENNReal.ofReal (A * L) := by
    by_cases he : u = q
    · rw [← he]
      have hz : (volume : Measure (ℝ × ℝ)).restrict
          (Icc u u ×ˢ (univ : Set ℝ)) = 0 := by
        change ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Icc u u ×ˢ (univ : Set ℝ)) = 0
        rw [← Measure.prod_restrict]
        simp
      rw [hz]
      simp
    have hqu : u < q := lt_of_le_of_ne huq he
    have hqe : q = t - (1 / M) ^ 2 := by
      have hu' : u ≤ t - (1 / M) ^ 2 := by
        by_contra hnot
        have he' : q = u := max_eq_left (le_of_not_ge hnot)
        exact he he'.symm
      exact max_eq_right hu'
    have hw (v : ℝ) (hv : v ∈ Icc u q) : heatWeight t v ≤ M := by
      have hl : 1 / M ≤ Real.sqrt (1 + (t - v)) := by
        calc
          _ = Real.sqrt ((1 / M) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (1 + (t - v)) :=
            Real.sqrt_le_sqrt (by linarith [hv.2])
      have hp : 0 < Real.sqrt (1 + (t - v)) :=
        lt_of_lt_of_le (by positivity) hl
      unfold heatWeight
      rw [inv_eq_one_div, div_le_iff₀ hp]
      have hh := (div_le_iff₀ hM).1 hl
      linarith
    calc
      _ ≤ ∫⁻ p in Icc u q ×ˢ (univ : Set ℝ),
          ENNReal.ofReal M * ENNReal.ofReal |W.f p.1 p.2| := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
          with p hp
        dsimp only [f]
        rw [← ENNReal.ofReal_mul hM.le]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hw p.1 hp.1) (abs_nonneg _))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (A * L / M) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans (lintegral_mono_set ?_) hs.source_total
        intro p hp
        exact ⟨⟨hu.1.trans hp.1.1, hp.1.2.trans (hqt.trans ht.2)⟩, hp.2⟩
      _ = ENNReal.ofReal (A * L) := by
        rw [← ENNReal.ofReal_mul hM.le]
        congr 1
        field_simp
  have hnear : (∫⁻ p in Icc q t ×ˢ (univ : Set ℝ), f p) ≤
      ENNReal.ofReal (2 * A * L) := by
    obtain ⟨hc, hint⟩ := heatWeight_integral hM hqt hq
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ => heatWeight t p.1 * |W.f p.1 p.2|)
        (Icc q t ×ˢ (univ : Set ℝ)) :=
      (hc.comp continuous_fst.continuousOn
        (fun (p : ℝ × ℝ) (hp : p ∈ Icc q t ×ˢ (univ : Set ℝ)) => hp.1)).mul
        (hs.cont_f.abs.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
    have hm : AEMeasurable f
        ((volume : Measure (ℝ × ℝ)).restrict (Icc q t ×ˢ (univ : Set ℝ))) :=
      (hcont.aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)).aemeasurable.ennreal_ofReal
    have hstrip : (volume : Measure (ℝ × ℝ)).restrict
        (Icc q t ×ˢ (univ : Set ℝ)) =
        ((volume : Measure ℝ).restrict (Icc q t)).prod (volume : Measure ℝ) := by
      change ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Icc q t ×ˢ (univ : Set ℝ)) = _
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hstrip] at hm ⊢
    rw [lintegral_prod _ hm]
    calc
      _ ≤ ∫⁻ v in Icc q t, ENNReal.ofReal (heatWeight t v * (A * M * L)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        dsimp only [f]
        simp only [ENNReal.ofReal_mul (heatWeight_nonneg t v)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left (hs.source_slice v (hsub hv)) (by positivity)
      _ ≤ ENNReal.ofReal (2 * A * L) := by
        have hi : IntegrableOn (fun v => heatWeight t v * (A * M * L))
            (Icc q t) volume :=
          (hc.mul continuousOn_const).integrableOn_compact isCompact_Icc
        have hn : ∀ᵐ v ∂(volume.restrict (Icc q t)),
            0 ≤ heatWeight t v * (A * M * L) :=
          ae_of_all _ (fun v => mul_nonneg (heatWeight_nonneg t v) (by positivity))
        rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_mul_const]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hint
          (by positivity : 0 ≤ A * M * L)).trans ?_
        exact le_of_eq (by field_simp)
  have hcover : Icc u t ×ˢ (univ : Set ℝ) ⊆
      (Icc u q ×ˢ (univ : Set ℝ)) ∪ (Icc q t ×ˢ (univ : Set ℝ)) := by
    intro p hp
    rcases le_total p.1 q with h | h
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨⟨h, hp.1.2⟩, hp.2⟩
  change (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ), f p) ≤ _
  calc
    _ ≤ ∫⁻ p in (Icc u q ×ˢ (univ : Set ℝ)) ∪
        (Icc q t ×ˢ (univ : Set ℝ)), f p := lintegral_mono_set hcover
    _ ≤ (∫⁻ p in Icc u q ×ˢ (univ : Set ℝ), f p) +
        ∫⁻ p in Icc q t ×ˢ (univ : Set ℝ), f p := by
      apply lintegral_union_le
    _ ≤ ENNReal.ofReal (A * L) + ENNReal.ofReal (2 * A * L) :=
      add_le_add hfar hnear
    _ = ENNReal.ofReal (3 * A * L) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end SupWork

end DiffusionWaves
