-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxB

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### Transport on the half line -/

noncomputable def wallInside (F : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  if 0 < z.1 then F r z else 0

def WallPath (a b : ℝ) (H S : ℝ → Phase → ℝ) (z : Phase) : Prop :=
  ∀ l r : ℝ, a ≤ l → l < r → r ≤ b →
    (∀ u ∈ Ioo l r, 0 < (ecShift u z).1) →
    0 ≤ (ecShift l z).1 → 0 ≤ (ecShift r z).1 →
    H r (ecShift r z) - H l (ecShift l z) =
      ∫ u in l..r, S u (ecShift u z)

noncomputable def wallDefect (a b : ℝ) (H S : ℝ → Phase → ℝ) (z : Phase) : ℝ :=
  wallInside H b (ecShift b z) - wallInside H a (ecShift a z) -
    ∫ u in a..b, wallInside S u (ecShift u z)

lemma wall_delta (z : Phase) (s t : ℝ) :
    (ecShift t z).1 - (ecShift s z).1 = (t - s) * z.2 0 := by
  simp only [ecShift]
  ring

lemma wall_segment_pos {a b l r : ℝ} {H S : ℝ → Phase → ℝ} {z : Phase}
    (h : WallPath a b H S z) (hv : z.2 0 ≠ 0)
    (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b)
    (hxl : 0 ≤ (ecShift l z).1) (hxr : 0 ≤ (ecShift r z).1) :
    (∫ u in l..r, wallInside S u (ecShift u z)) =
      H r (ecShift r z) - H l (ecShift l z) := by
  have hp : ∀ u ∈ Ioo l r, 0 < (ecShift u z).1 := by
    intro u hu
    rcases lt_or_gt_of_ne hv with hv' | hv'
    · linarith only [wall_delta z u r, hxr,
        mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) hv']
    · linarith only [wall_delta z l u, hxl, mul_pos (sub_pos.mpr hu.1) hv']
  rw [h l r hl hlr hr hp hxl hxr, intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_of_le hlr.le]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ r by simp [ae_iff]] with u hu
  intro hur
  exact ite_eq_left (hp u ⟨hur.1, lt_of_le_of_ne hur.2 hu⟩)

lemma wall_segment_zero (S : ℝ → Phase → ℝ) {z : Phase} {l r : ℝ}
    (hlr : l ≤ r) (hxl : (ecShift l z).1 ≤ 0) (hxr : (ecShift r z).1 ≤ 0) :
    (∫ u in l..r, wallInside S u (ecShift u z)) = 0 := by
  rw [intervalIntegral.integral_of_le hlr]
  apply integral_eq_zero_of_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [] with u
  intro hu
  have hx : (ecShift u z).1 ≤ 0 := by
    rcases le_total (z.2 0) 0 with hv | hv
    · linarith only [wall_delta z l u, hxl,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.1.le) hv]
    · linarith only [wall_delta z u r, hxr, mul_nonneg (sub_nonneg.mpr hu.2) hv]
  exact ite_eq_right (not_lt.mpr hx)

lemma wall_defect_jump {a b s : ℝ} {H S : ℝ → Phase → ℝ} {z : Phase}
    (hab : a < b) (h : WallPath a b H S z)
    (hi : IntervalIntegrable (fun u => wallInside S u (ecShift u z)) volume a b)
    (hv : z.2 0 ≠ 0) (hs : (ecShift s z).1 = 0) (hsa : s ≠ a) (hsb : s ≠ b) :
    |z.2 0| * wallDefect a b H S z =
      (Icc a b).indicator (fun u => z.2 0 * H u (0, z.2)) s := by
  have hx : ∀ t, (ecShift t z).1 = (t - s) * z.2 0 := by
    intro t
    linarith only [wall_delta z s t, hs]
  have he : ecShift s z = (0, z.2) := Prod.ext hs rfl
  unfold wallDefect
  by_cases hsi : s ∈ Icc a b
  · have has := lt_of_le_of_ne hsi.1 (Ne.symm hsa)
    have hsb' := lt_of_le_of_ne hsi.2 hsb
    have hi₁ : IntervalIntegrable (fun u => wallInside S u (ecShift u z)) volume a s := by
      apply hi.mono_set
      rw [uIcc_of_le has.le, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hsb'.le
    have hi₂ : IntervalIntegrable (fun u => wallInside S u (ecShift u z)) volume s b := by
      apply hi.mono_set
      rw [uIcc_of_le hsb'.le, uIcc_of_le hab.le]
      exact Icc_subset_Icc has.le le_rfl
    rw [Set.indicator_of_mem hsi,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    rcases lt_or_gt_of_ne hv with hv' | hv'
    · have hxa : 0 < (ecShift a z).1 := by
        rw [hx]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr has) hv'
      have hxb : (ecShift b z).1 < 0 := by
        rw [hx]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hsb') hv'
      rw [wall_segment_pos h hv le_rfl has hsb'.le hxa.le hs.ge,
        wall_segment_zero S hsb'.le hs.le hxb.le, abs_of_neg hv']
      simp only [wallInside, ite_eq_left hxa, ite_eq_right (not_lt.mpr hxb.le), he]
      ring
    · have hxa : (ecShift a z).1 < 0 := by
        rw [hx]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr has) hv'
      have hxb : 0 < (ecShift b z).1 := by
        rw [hx]
        exact mul_pos (sub_pos.mpr hsb') hv'
      rw [wall_segment_zero S has.le hxa.le hs.le,
        wall_segment_pos h hv has.le hsb' le_rfl hs.ge hxb.le, abs_of_pos hv']
      simp only [wallInside, ite_eq_right (not_lt.mpr hxa.le), ite_eq_left hxb, he]
      ring
  · rw [Set.indicator_of_notMem hsi]
    have hout : s < a ∨ b < s := by
      by_contra! hn
      exact hsi ⟨hn.1, hn.2⟩
    have hside : (0 < (ecShift a z).1 ∧ 0 < (ecShift b z).1) ∨
        ((ecShift a z).1 ≤ 0 ∧ (ecShift b z).1 ≤ 0) := by
      rw [hx, hx]
      rcases hout with hlt | hlt
      · have hlt' := hlt.trans hab
        rcases lt_or_gt_of_ne hv with hv' | hv'
        · exact Or.inr ⟨(mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hv').le,
            (mul_neg_of_pos_of_neg (sub_pos.mpr hlt') hv').le⟩
        · exact Or.inl ⟨mul_pos (sub_pos.mpr hlt) hv', mul_pos (sub_pos.mpr hlt') hv'⟩
      · have hlt' := hab.trans hlt
        rcases lt_or_gt_of_ne hv with hv' | hv'
        · exact Or.inl ⟨mul_pos_of_neg_of_neg (sub_neg.mpr hlt') hv',
            mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hv'⟩
        · exact Or.inr ⟨(mul_neg_of_neg_of_pos (sub_neg.mpr hlt') hv').le,
            (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hv').le⟩
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [wall_segment_pos h hv le_rfl hab le_rfl ha.le hb.le]
      simp only [wallInside, ite_eq_left ha, ite_eq_left hb, sub_self, mul_zero]
    · rw [wall_segment_zero S hab.le ha hb]
      simp only [wallInside, ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb),
        sub_self, mul_zero]

lemma wall_rescale (g : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∫ s : ℝ, |c| * g (s * c)) = ∫ x, g x := by
  rw [integral_const_mul, Measure.integral_comp_mul_right, smul_eq_mul, abs_inv,
    ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hc).ne', one_mul]

lemma wall_defect_integral {a b : ℝ} (hab : a < b)
    {H S : ℝ → Phase → ℝ} {J : ℝ × Vec3 → ℝ}
    (hJ : Integrable J ((volume.restrict (Icc a b)).prod (volume : Measure Vec3)))
    (he : ∀ s v, J (s, v) = v 0 * H s (0, v))
    (hD : Integrable (wallDefect a b H S) volume)
    (h : ∀ᵐ z : Phase ∂volume, WallPath a b H S z ∧
      IntervalIntegrable (fun u => wallInside S u (ecShift u z)) volume a b) :
    (∫ z, wallDefect a b H S z) =
      ∫ q, J q ∂((volume.restrict (Icc a b)).prod (volume : Measure Vec3)) := by
  rw [Measure.volume_eq_prod] at hD ⊢
  rw [integral_prod_symm _ hD, integral_prod_symm _ hJ]
  apply integral_congr_ae
  filter_upwards [wall_ae_contact h] with v hv
  rw [← integral_indicator measurableSet_Icc,
    ← wall_rescale (fun x => wallDefect a b H S (x, v)) (neg_ne_zero.mpr hv.1)]
  apply integral_congr_ae
  filter_upwards [hv.2, show ∀ᵐ s : ℝ ∂volume, s ≠ a by simp [ae_iff],
    show ∀ᵐ s : ℝ ∂volume, s ≠ b by simp [ae_iff]] with s hs hsa hsb
  have hz : (ecShift s (s * (-v 0), v)).1 = 0 := by
    simp only [ecShift]
    ring
  have hj := wall_defect_jump hab hs.1 hs.2 hv.1 hz hsa hsb
  simpa only [abs_neg, he] using hj

noncomputable def wallSlab (a b : ℝ) : Measure (ℝ × Phase) :=
  (volume.restrict (Ioc a b)).prod volume

noncomputable def wallFlow (q : ℝ × Phase) : ℝ × Phase :=
  (q.1, ecShift q.1 q.2)

lemma wallFlow_mp (a b : ℝ) :
    MeasurePreserving wallFlow (wallSlab a b) (wallSlab a b) := by
  have hm : Measurable wallFlow := by
    unfold wallFlow ecShift
    fun_prop
  refine ⟨hm, ?_⟩
  ext A hA
  unfold wallSlab
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
  apply lintegral_congr_ae
  filter_upwards [] with r
  change volume (ecShift r ⁻¹' (Prod.mk r ⁻¹' A)) = volume (Prod.mk r ⁻¹' A)
  have hr : Measurable (Prod.mk r : Phase → ℝ × Phase) := by fun_prop
  rw [← Measure.map_apply (ecShift_mp r).measurable (hr hA), (ecShift_mp r).map_eq]

lemma wall_pull {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → X} (hm : MeasurePreserving φ μ μ) {g : X → ℝ} (hi : Integrable g μ) :
    Integrable (fun x => g (φ x)) μ ∧ (∫ x, g (φ x) ∂μ) = ∫ x, g x ∂μ := by
  exact ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,
    ec_mp_integral hm hi.aestronglyMeasurable⟩

lemma wall_transport {a b : ℝ} (hab : a < b)
    {H S : ℝ → Phase → ℝ} {J : ℝ × Vec3 → ℝ}
    (hJ : Integrable J ((volume.restrict (Icc a b)).prod (volume : Measure Vec3)))
    (he : ∀ s v, J (s, v) = v 0 * H s (0, v))
    (ha : Integrable (wallInside H a) volume)
    (hb : Integrable (wallInside H b) volume)
    (hS : Integrable (Function.uncurry (wallInside S)) (wallSlab a b))
    (h : ∀ᵐ z : Phase ∂volume, WallPath a b H S z) :
    (∫ z, wallInside H b z) - (∫ z, wallInside H a z) =
      (∫ q, wallInside S q.1 q.2 ∂wallSlab a b) +
      ∫ q, J q ∂((volume.restrict (Icc a b)).prod (volume : Measure Vec3)) := by
  obtain ⟨hia, hea⟩ := wall_pull (ecShift_mp a) ha
  obtain ⟨hib, heb⟩ := wall_pull (ecShift_mp b) hb
  obtain ⟨hi, hi'⟩ := wall_pull (wallFlow_mp a b) hS
  let F : ℝ × Phase → ℝ := fun q => wallInside S q.1 (ecShift q.1 q.2)
  have hF : Integrable F ((volume.restrict (Ioc a b)).prod (volume : Measure Phase)) := hi
  have hFi : ∀ᵐ z : Phase ∂volume,
      Integrable (fun r => F (r, z)) (volume.restrict (Ioc a b)) := by
    first | exact hF.prod_left_ae | exact hF.prod_right_ae
  have hpath : ∀ᵐ z : Phase ∂volume, WallPath a b H S z ∧
      IntervalIntegrable (fun u => wallInside S u (ecShift u z)) volume a b := by
    filter_upwards [h, hFi] with z hz hz'
    exact ⟨hz, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hz'⟩
  have hint : Integrable
      (fun z : Phase => ∫ u in a..b, wallInside S u (ecShift u z)) volume := by
    simp only [intervalIntegral.integral_of_le hab.le]
    first | exact hF.integral_prod_left | exact hF.integral_prod_right
  have hD : Integrable (wallDefect a b H S) volume := (hib.sub hia).sub hint
  have heq := wall_defect_integral hab hJ he hD hpath
  have heS : (∫ z : Phase, ∫ u in a..b, wallInside S u (ecShift u z)) =
      ∫ q, wallInside S q.1 q.2 ∂wallSlab a b := by
    simp only [intervalIntegral.integral_of_le hab.le]
    exact (integral_prod_symm _ hF).symm.trans hi'
  have h1 := integral_sub (hib.sub hia) hint
  have h2 := integral_sub hib hia
  simp only [Pi.sub_apply] at h1
  unfold wallDefect at heq
  rw [h1, h2, heb, hea, heS] at heq
  linarith only [heq]

def WallTestBound (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ H S : ℝ → Phase → ℝ,
    (∀ s v, H s (0, v) =
      relDensity (f s (0, v) + ε * maxwellian ρ 0 θ v) (maxwellian ρ 0 θ v)) →
    Integrable (wallInside H a) volume →
    Integrable (wallInside H b) volume →
    Integrable (Function.uncurry (wallInside S)) (wallSlab a b) →
    (∀ᵐ z : Phase ∂volume, WallPath a b H S z) →
    (∫ z, wallInside H b z) - (∫ z, wallInside H a z) ≤
      ∫ q, wallInside S q.1 q.2 ∂wallSlab a b

end DiffusionWaves.WallEnt
