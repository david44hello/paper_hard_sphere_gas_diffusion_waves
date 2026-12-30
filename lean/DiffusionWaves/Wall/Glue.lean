-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Unique

public import DiffusionWaves.Wall.LocalExistence

public import DiffusionWaves.Wall.Restart

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem wall_glue {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {α a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 a) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g (f a)) :
    ∃ k : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Icc 0 (a + T)) k f₀ ∧ (∀ t ∈ Icc 0 a, k t = f t) ∧
      ∀ t ∈ Ioc 0 T, k (a + t) = g t := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℝ → Phase → ℝ, k = fun t z => if t ≤ a then f t z else g (t - a) z := ⟨_, rfl⟩
  have hkf : ∀ {t : ℝ}, t ≤ a → k t = f t := fun {t} ht => by rw [hk]; funext z; exact if_pos ht
  have hkg : ∀ {t : ℝ}, a < t → k t = g (t - a) := fun {t} ht => by rw [hk]; funext z; exact if_neg (not_le.2 ht)
  have haI : a ∈ Icc 0 a := ⟨ha, le_rfl⟩
  have hgI : ∀ {t : ℝ}, a ≤ t → t ∈ Icc 0 (a + T) → t - a ∈ Icc 0 T := fun h ht => ⟨by linarith, by linarith [ht.2]⟩
  have habove : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst
  refine ⟨k, ⟨?_, fun t ht z => ?_, fun S hS => ?_, ?_, ?_, ?_⟩, fun t ht => hkf ht.2, fun t ht => ?_⟩
  · have h : Function.uncurry k = fun q : ℝ × Phase => if q.1 ≤ a then Function.uncurry f q else Function.uncurry g (q.1 - a, q.2) := by
      rw [hk]; rfl
    rw [h]
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hf.meas
      (hg.meas.comp (show Measurable fun q : ℝ × Phase => ((q.1 - a, q.2) : ℝ × Phase) by fun_prop))
  · rcases le_or_gt t a with h | h
    · rw [hkf h]; exact hf.nonneg t ⟨ht.1, h⟩ z
    · rw [hkg h]; exact hg.nonneg _ (hgI h.le ht) z
  · obtain ⟨W, hW⟩ := hf.bounded a haI
    obtain ⟨W', hW'⟩ := hg.bounded T ⟨hT, le_rfl⟩
    refine ⟨max W W', fun t ht => ?_⟩
    rcases le_or_gt t a with h | h
    · rw [hkf h]; exact (hW t ⟨ht.1, h⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [hkg h]; exact (hW' _ (hgI h.le ⟨ht.1, ht.2.trans hS.2⟩)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · rw [hkf ha]; exact hf.init
  · have hinit := (path_mp a).quasiMeasurePreserving.ae ((ae_restrict_iff' habove).1 hg.init)
    have hne : ∀ᵐ z : Phase ∂volume, z.1 + a * z.2 0 ≠ 0 := by
      have h0 : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 := by
        have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
        exact Measure.quasiMeasurePreserving_fst.ae this
      exact (path_mp a).quasiMeasurePreserving.ae h0
    filter_upwards [hf.mild, (path_mp a).quasiMeasurePreserving.ae hg.mild, hinit, hne] with z h1 h2 h3 h4
    have hx : ∀ r : ℝ, z.1 + a * z.2 0 + (r - a) * z.2 0 = z.1 + r * z.2 0 := fun r => by ring
    have hstart : 0 ≤ z.1 + a * z.2 0 → k a (z.1 + a * z.2 0, z.2) = g 0 (z.1 + a * z.2 0, z.2) := fun h => by
      rw [hkf le_rfl]; exact (h3 (lt_of_le_of_ne h (Ne.symm h4))).symm
    have hfirst : ∀ s ∈ Icc 0 (a + T), ∀ t ∈ Icc 0 (a + T), s ≤ t → t ≤ a → (∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0) →
        0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + t * z.2 0 →
        IntervalIntegrable (fun r => Q (fun w => k r (z.1 + r * z.2 0, w)) z.2) volume s t ∧
        k t (z.1 + t * z.2 0, z.2) = k s (z.1 + s * z.2 0, z.2) + ∫ r in s..t, Q (fun w => k r (z.1 + r * z.2 0, w)) z.2 := by
      intro s hs t ht hst hta hpos hs0 ht0
      obtain ⟨g1, g2⟩ := h1 s ⟨hs.1, hst.trans hta⟩ t ⟨ht.1, hta⟩ hst hpos hs0 ht0
      have he : EqOn (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) (fun r => Q (fun w => k r (z.1 + r * z.2 0, w)) z.2) (uIcc s t) := fun r hr => by
        rw [uIcc_of_le hst] at hr
        simp only [hkf (hr.2.trans hta)]
      refine ⟨g1.congr (fun r hr => he (uIoc_subset_uIcc hr)), ?_⟩
      rw [hkf hta, hkf (hst.trans hta), g2, intervalIntegral.integral_congr he]
    have hsecond : ∀ s ∈ Icc 0 (a + T), ∀ t ∈ Icc 0 (a + T), a ≤ s → s ≤ t → a < t → (∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0) →
        0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + t * z.2 0 →
        IntervalIntegrable (fun r => Q (fun w => k r (z.1 + r * z.2 0, w)) z.2) volume s t ∧
        k t (z.1 + t * z.2 0, z.2) = k s (z.1 + s * z.2 0, z.2) + ∫ r in s..t, Q (fun w => k r (z.1 + r * z.2 0, w)) z.2 := by
      intro s hs t ht has hst hat hpos hs0 ht0
      obtain ⟨g1, g2⟩ := h2 (s - a) (hgI has hs) (t - a) (hgI hat.le ht) (by linarith) (fun r hr => by
        have := hpos (r + a) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have he := hx (r + a)
        rw [add_sub_cancel_right] at he
        rwa [he]) (by rwa [hx]) (by rwa [hx])
      simp only [hx] at g2
      have g3 := g1.comp_sub_right a
      simp only [sub_add_cancel, hx] at g3
      have he : ∀ r ∈ Ioc s t, Q (fun w => g (r - a) (z.1 + r * z.2 0, w)) z.2 = Q (fun w => k r (z.1 + r * z.2 0, w)) z.2 := fun r hr => by
        simp only [hkg (has.trans_lt hr.1)]
      have hks : k s (z.1 + s * z.2 0, z.2) = g (s - a) (z.1 + s * z.2 0, z.2) := by
        rcases eq_or_lt_of_le has with h | h
        · subst h; rw [hstart hs0, sub_self]
        · rw [hkg h]
      refine ⟨g3.congr (fun r hr => he r (by rwa [uIoc_of_le hst] at hr)), ?_⟩
      rw [hks, hkg hat, g2]
      congr 1
      have g4 := intervalIntegral.integral_comp_sub_right (a := s) (b := t) (fun r => Q (fun w => g r (z.1 + a * z.2 0 + r * z.2 0, w)) z.2) a
      simp only [hx] at g4
      rw [← g4, intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      exact setIntegral_congr_fun measurableSet_Ioc he
    intro s hs t ht hst hpos hs0 ht0
    rcases le_or_gt t a with hta | hta
    · exact hfirst s hs t ht hst hta hpos hs0 ht0
    rcases le_or_gt a s with has | has
    · exact hsecond s hs t ht has hst hta hpos hs0 ht0
    have hmid := hpos a ⟨has, hta⟩
    have haT : a ∈ Icc 0 (a + T) := ⟨ha, by linarith⟩
    obtain ⟨g1, g2⟩ := hfirst s hs a haT has.le le_rfl (fun r hr => hpos r ⟨hr.1, hr.2.trans hta⟩) hs0 hmid.le
    obtain ⟨g3, g4⟩ := hsecond a haT t ht le_rfl hta.le hta (fun r hr => hpos r ⟨has.trans hr.1, hr.2⟩) hmid.le ht0
    refine ⟨g1.trans g3, ?_⟩
    rw [g4, g2, add_assoc, intervalIntegral.integral_add_adjacent_intervals g1 g3]
  · have hta : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hf.wall, (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hg.wall, hta] with t h1 h2 h3 ht ht0
    rcases lt_or_gt_of_ne h3 with h | h
    · rw [hkf h.le]; exact h1 ⟨ht.1, h.le⟩ ht0
    · rw [hkg h]; exact h2 (hgI h.le ht) (by linarith)
  · rw [hkg (by linarith [ht.1]), add_sub_cancel_left]

end DiffusionWaves
