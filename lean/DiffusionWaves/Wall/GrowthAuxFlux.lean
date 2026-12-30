-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.GrowthAuxNull

public import GasFollowsEuler.Steps.FluxAux

import Mathlib.Tactic

@[expose] public section

/-!
# The flux along a path above the wall

The function is changed on the left side of the path: there it is constant along each free path. The changed function solves the
equation on the whole line, with the source cut off on the left side of the path.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `∂_t F + w₁ ∂_x F = q` along almost every free path, as long as it is above the wall. -/
def WallMild (T : ℝ) (F q : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → (∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0) →
    0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + t * z.2 0 →
      IntervalIntegrable (fun r => q r (z.1 + r * z.2 0, z.2)) volume s t ∧
      F t (z.1 + t * z.2 0, z.2) = F s (z.1 + s * z.2 0, z.2) + ∫ r in s..t, q r (z.1 + r * z.2 0, z.2)

/-- A function that is constant before `σ` and after `e`. -/
theorem clamp_ac {s t σ e : ℝ} (hs : s ≤ σ) (hσe : σ ≤ e) (_he : e ≤ t) {φ ψ φ' ψ' : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ volume σ e) (hφ : ∀ r ∈ Icc σ e, φ r = φ σ + ∫ q in σ..r, ψ q)
    (h1 : ∀ r ∈ Icc s t, r ≤ σ → φ' r = φ σ) (h2 : ∀ r ∈ Icc σ e, φ' r = φ r)
    (h3 : ∀ r ∈ Icc s t, e ≤ r → φ' r = φ e)
    (h4 : ∀ r ∈ Icc s t, ψ' r = (Icc σ e).indicator ψ r) :
    ∀ t' ∈ Icc s t, IntervalIntegrable ψ' volume s t' ∧ φ' t' = φ' s + ∫ r in s..t', ψ' r := by
  intro t' ht'
  have hψi : IntegrableOn ψ (Icc σ e) volume := (intervalIntegrable_iff_integrableOn_Icc_of_le hσe).mp hψ
  have hind : Integrable ((Icc σ e).indicator ψ) volume := (integrable_indicator_iff measurableSet_Icc).mpr hψi
  have hcongr : EqOn ψ' ((Icc σ e).indicator ψ) (Ioc s t') := fun r hr => h4 r ⟨hr.1.le, hr.2.trans ht'.2⟩
  have hs0 : φ' s = φ σ := h1 s ⟨le_rfl, ht'.1.trans ht'.2⟩ hs
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.1).mpr
    (hind.integrableOn.congr_fun hcongr.symm measurableSet_Ioc), ?_⟩
  rw [hs0, intervalIntegral.integral_of_le ht'.1, setIntegral_congr_fun measurableSet_Ioc hcongr,
    setIntegral_indicator measurableSet_Icc]
  rcases le_total t' σ with h | h
  · rw [h1 t' ht' h]
    have hz : volume (Ioc s t' ∩ Icc σ e) = 0 := by
      refine measure_mono_null (t := {σ}) (fun r hr => ?_) (by simp)
      exact le_antisymm (hr.1.2.trans h) hr.2.1
    rw [Measure.restrict_eq_zero.mpr hz, integral_zero_measure, add_zero]
  have hae : ∀ u, σ ≤ u → u ≤ e → u ≤ t' → (∀ r ∈ Ioc s t', r ≤ e → r ≤ u) →
      ∫ r in Ioc s t' ∩ Icc σ e, ψ r = ∫ r in σ..u, ψ r := by
    intro u hu hue hut hmax
    rw [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_set ?_
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ s := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with r hr
    refine ⟨fun h => ⟨h.2.1, hmax r h.1 h.2.2⟩, fun h => ?_⟩
    exact ⟨⟨lt_of_le_of_ne (hs.trans h.1) (Ne.symm hr), h.2.trans hut⟩, h.1, h.2.trans hue⟩
  rcases le_total t' e with h' | h'
  · rw [hae t' h h' le_rfl (fun r hr _ => hr.2), h2 t' ⟨h, h'⟩, hφ t' ⟨h, h'⟩]
  · rw [hae e hσe le_rfl h' (fun r _ hr => hr), h3 t' ht' h', hφ e ⟨hσe, le_rfl⟩]

/-- The function that agrees with `F` on the right side of the path `a + b r` and is constant along the free paths on its left side. -/
noncomputable def rightPart (a b s t : ℝ) (F : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  if 0 ≤ z.1 - a - b * r then F r z
  else if z.2 0 - b ≠ 0 ∧ r - (z.1 - a - b * r) / (z.2 0 - b) ∈ Icc s t then
    F (r - (z.1 - a - b * r) / (z.2 0 - b)) (z.1 - (z.1 - a - b * r) / (z.2 0 - b) * z.2 0, z.2)
  else 0

/-- The source on the right side of the path. -/
noncomputable def rightSource (a b : ℝ) (q : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  if 0 ≤ z.1 - a - b * r then q r z else 0

theorem rightPart_meas (a b s t : ℝ) {F : ℝ → Phase → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (rightPart a b s t F)) := by
  have h1 : Measurable fun k : ℝ × Phase => k.2.1 - a - b * k.1 := by fun_prop
  have h2 : Measurable fun k : ℝ × Phase => k.2.2 0 - b := by fun_prop
  have h3 : Measurable fun k : ℝ × Phase => (k.2.1 - a - b * k.1) / (k.2.2 0 - b) := h1.div h2
  have h4 : Measurable fun k : ℝ × Phase => k.1 - (k.2.1 - a - b * k.1) / (k.2.2 0 - b) := measurable_fst.sub h3
  have h5 : Measurable fun k : ℝ × Phase =>
      F (k.1 - (k.2.1 - a - b * k.1) / (k.2.2 0 - b)) (k.2.1 - (k.2.1 - a - b * k.1) / (k.2.2 0 - b) * k.2.2 0, k.2.2) :=
    hF.comp (h4.prodMk ((measurable_snd.fst.sub (h3.mul (by fun_prop))).prodMk measurable_snd.snd))
  refine Measurable.ite (measurableSet_le measurable_const h1) hF (Measurable.ite ?_ h5 measurable_const)
  exact (measurableSet_eq_fun h2 measurable_const).compl.inter (h4 measurableSet_Icc)

theorem rightSource_meas (a b : ℝ) {q : ℝ → Phase → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (rightSource a b q)) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) hq measurable_const

/-- The changed function solves the equation on the whole line. -/
theorem rightPart_mild {T a b s t : ℝ} {F q : ℝ → Phase → ℝ} (hmild : WallMild T F q) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hpath : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    ∀ᵐ z : Phase ∂volume, ∀ t' ∈ Icc s t,
      IntervalIntegrable (fun r => rightSource a b q r (z.1 + (r - s) * z.2 0, z.2)) volume s t' ∧
      rightPart a b s t F t' (z.1 + (t' - s) * z.2 0, z.2) = rightPart a b s t F s z +
        ∫ r in s..t', rightSource a b q r (z.1 + (r - s) * z.2 0, z.2) := by
  have hv : ∀ᵐ z : Phase ∂volume, z.2 0 ≠ 0 := by
    exact ae_phase_first_ne
  filter_upwards [(FluxTools.shift_mp (-s)).quasiMeasurePreserving.ae hmild, hv] with z hz hw
  simp only [FluxTools.shift_apply] at hz
  have hx : ∀ r : ℝ, z.1 + -s * z.2 0 + r * z.2 0 = z.1 + (r - s) * z.2 0 := fun r => by ring
  simp only [hx] at hz
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun r => F r (z.1 + (r - s) * z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun r => q r (z.1 + (r - s) * z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun r => z.1 + (r - s) * z.2 0 - a - b * r := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = z.2 0 - b := ⟨_, rfl⟩
  have hDr : ∀ r r', D r' = D r + (r' - r) * k := fun r r' => by rw [hD, hk]; ring
  have hsource : ∀ r, rightSource a b q r (z.1 + (r - s) * z.2 0, z.2) = if 0 ≤ D r then ψ r else 0 := fun r => by
    rw [hD, hψ]; rfl
  have hpart : ∀ r, rightPart a b s t F r (z.1 + (r - s) * z.2 0, z.2) =
      if 0 ≤ D r then φ r else if k ≠ 0 ∧ r - D r / k ∈ Icc s t then φ (r - D r / k) else 0 := fun r => by
    have h : z.1 + (r - s) * z.2 0 - D r / k * z.2 0 = z.1 + (r - D r / k - s) * z.2 0 := by ring
    simp only [rightPart]
    rw [show z.1 + (r - s) * z.2 0 - a - b * r = D r by rw [hD], ← hk, h, hφ]
  have hpart0 : rightPart a b s t F s z = rightPart a b s t F s (z.1 + (s - s) * z.2 0, z.2) := by simp
  rw [hpart0]
  simp only [hsource, hpart]
  -- the equation on an interval of times in which the free path is on the right side
  have hgood : ∀ σ e, s ≤ σ → σ ≤ e → e ≤ t → 0 ≤ D σ → 0 ≤ D e → IntervalIntegrable ψ volume σ e ∧
      ∀ r ∈ Icc σ e, φ r = φ σ + ∫ u in σ..r, ψ u := by
    intro σ e hσ hσe he h1 h2
    have hpos : ∀ r ∈ Icc σ e, 0 ≤ D r := fun r hr => by
      have h3 := hDr r σ
      have h4 := hDr r e
      rcases le_total 0 k with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 hr.1) h]
      · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (neg_nonneg.2 h)]
    have hy : ∀ r ∈ Icc σ e, 0 ≤ z.1 + (r - s) * z.2 0 := fun r hr => by
      have h3 := hpos r hr
      have h4 := hpath r ⟨hσ.trans hr.1, hr.2.trans he⟩
      rw [hD] at h3
      simp only at h3
      linarith
    have hin : ∀ r ∈ Ioo σ e, 0 < z.1 + (r - s) * z.2 0 := fun r hr => by
      rcases lt_or_gt_of_ne hw with h | h
      · nlinarith [hy e ⟨hσe, le_rfl⟩, mul_pos (sub_pos.2 hr.2) (neg_pos.2 h)]
      · nlinarith [hy σ ⟨le_rfl, hσe⟩, mul_pos (sub_pos.2 hr.1) h]
    have hI : ∀ r ∈ Icc σ e, r ∈ Icc 0 T := fun r hr => ⟨hs.trans (hσ.trans hr.1), hr.2.trans (he.trans ht)⟩
    rw [hφ, hψ]
    refine ⟨(hz σ (hI σ ⟨le_rfl, hσe⟩) e (hI e ⟨hσe, le_rfl⟩) hσe hin (hy σ ⟨le_rfl, hσe⟩) (hy e ⟨hσe, le_rfl⟩)).1, fun r hr => ?_⟩
    exact (hz σ (hI σ ⟨le_rfl, hσe⟩) r (hI r hr) hr.1 (fun u hu => hin u ⟨hu.1, hu.2.trans_le hr.2⟩)
      (hy σ ⟨le_rfl, hσe⟩) (hy r hr)).2
  -- the free path is on the left side all the time
  have hzero : (∀ r ∈ Icc s t, (if 0 ≤ D r then φ r else if k ≠ 0 ∧ r - D r / k ∈ Icc s t then φ (r - D r / k) else 0) = 0) →
      (∀ r ∈ Icc s t, ¬ 0 ≤ D r) → ∀ t' ∈ Icc s t, IntervalIntegrable (fun r => if 0 ≤ D r then ψ r else 0) volume s t' ∧
        (if 0 ≤ D t' then φ t' else if k ≠ 0 ∧ t' - D t' / k ∈ Icc s t then φ (t' - D t' / k) else 0) =
        (if 0 ≤ D s then φ s else if k ≠ 0 ∧ s - D s / k ∈ Icc s t then φ (s - D s / k) else 0) +
          ∫ r in s..t', if 0 ≤ D r then ψ r else 0 := by
    intro h1 h2 t' ht'
    have h3 : EqOn (fun _ => (0 : ℝ)) (fun r => if 0 ≤ D r then ψ r else 0) (uIcc s t') := fun r hr => by
      rw [uIcc_of_le ht'.1] at hr
      exact (ite_eq_right (h2 r ⟨hr.1, hr.2.trans ht'.2⟩)).symm
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr (fun r hr => h3 (uIoc_subset_uIcc hr)), ?_⟩
    rw [h1 t' ht', h1 s ⟨le_rfl, hst⟩, ← intervalIntegral.integral_congr h3]
    simp
  by_cases hk0 : k = 0
  · have hDc : ∀ r, D r = D s := fun r => by rw [hDr s r, hk0]; ring
    by_cases h0 : 0 ≤ D s
    · obtain ⟨h1, h2⟩ := hgood s t le_rfl hst le_rfl h0 (by rwa [hDc])
      refine clamp_ac le_rfl hst le_rfl h1 h2 (fun r hr h => ?_) (fun r _ => ?_) (fun r hr h => ?_) (fun r hr => ?_)
      · rw [le_antisymm h hr.1, ite_eq_left h0]
      · rw [hDc r, ite_eq_left h0]
      · rw [le_antisymm hr.2 h, hDc t, ite_eq_left h0]
      · rw [hDc r, ite_eq_left h0, indicator_of_mem hr]
    · refine hzero (fun r _ => ?_) (fun r _ => by rwa [hDc r])
      rw [hDc r, ite_eq_right h0, ite_eq_right (fun h => h.1 hk0)]
  -- the time at which the free path meets the path
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = s - D s / k := ⟨_, rfl⟩
  have hDc : ∀ r, D r = (r - c) * k := fun r => by
    rw [hDr s r, hc]; field_simp; ring
  have hmeet : ∀ r, r - D r / k = c := fun r => by rw [hDc r]; field_simp; ring
  simp only [hmeet] at hzero ⊢
  by_cases hcI : c ∈ Icc s t
  swap
  · rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · -- on the right side up to the time `c`
      by_cases hcs : c < s
      · refine hzero (fun r hr => ?_) (fun r hr => ?_)
        · rw [ite_eq_right (by rw [hDc r]; nlinarith [hr.1]), ite_eq_right (fun h => hcI h.2)]
        · rw [hDc r]; nlinarith [hr.1]
      · have hct : t < c := not_le.1 fun h => hcI ⟨not_lt.1 hcs, h⟩
        have h0 : ∀ r ∈ Icc s t, 0 ≤ D r := fun r hr => by rw [hDc r]; nlinarith [hr.2]
        obtain ⟨h1, h2⟩ := hgood s t le_rfl hst le_rfl (h0 s ⟨le_rfl, hst⟩) (h0 t ⟨hst, le_rfl⟩)
        refine clamp_ac le_rfl hst le_rfl h1 h2 (fun r hr h => ?_) (fun r hr => ite_eq_left (h0 r hr)) (fun r hr h => ?_) (fun r hr => ?_)
        · rw [ite_eq_left (h0 r hr), le_antisymm h hr.1]
        · rw [ite_eq_left (h0 r hr), le_antisymm hr.2 h]
        · rw [ite_eq_left (h0 r hr), indicator_of_mem hr]
    · by_cases hct : t < c
      · refine hzero (fun r hr => ?_) (fun r hr => ?_)
        · rw [ite_eq_right (by rw [hDc r]; nlinarith [hr.2]), ite_eq_right (fun h => hcI h.2)]
        · rw [hDc r]; nlinarith [hr.2]
      · have hcs : c < s := not_le.1 fun h => hcI ⟨h, not_lt.1 hct⟩
        have h0 : ∀ r ∈ Icc s t, 0 ≤ D r := fun r hr => by rw [hDc r]; nlinarith [hr.1]
        obtain ⟨h1, h2⟩ := hgood s t le_rfl hst le_rfl (h0 s ⟨le_rfl, hst⟩) (h0 t ⟨hst, le_rfl⟩)
        refine clamp_ac le_rfl hst le_rfl h1 h2 (fun r hr h => ?_) (fun r hr => ite_eq_left (h0 r hr)) (fun r hr h => ?_) (fun r hr => ?_)
        · rw [ite_eq_left (h0 r hr), le_antisymm h hr.1]
        · rw [ite_eq_left (h0 r hr), le_antisymm hr.2 h]
        · rw [ite_eq_left (h0 r hr), indicator_of_mem hr]
  have hval : ∀ r, ¬ 0 ≤ D r → (if 0 ≤ D r then φ r else if k ≠ 0 ∧ c ∈ Icc s t then φ c else 0) = φ c := fun r hr => by
    rw [ite_eq_right hr, ite_eq_left ⟨hk0, hcI⟩]
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hiff : ∀ r, 0 ≤ D r ↔ r ≤ c := fun r => by
      rw [hDc r]
      exact ⟨fun h => not_lt.1 fun h' => by nlinarith, fun h => by nlinarith⟩
    obtain ⟨h1, h2⟩ := hgood s c le_rfl hcI.1 hcI.2 ((hiff s).2 hcI.1) ((hiff c).2 le_rfl)
    refine clamp_ac le_rfl hcI.1 hcI.2 h1 h2 (fun r hr h => ?_) (fun r hr => ite_eq_left ((hiff r).2 hr.2)) (fun r hr h => ?_) (fun r hr => ?_)
    · rw [ite_eq_left ((hiff r).2 (h.trans hcI.1)), le_antisymm h hr.1]
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [← h', ite_eq_left ((hiff c).2 le_rfl)]
      · exact hval r (fun h0 => absurd ((hiff r).1 h0) (not_le.2 h'))
    · by_cases h : r ≤ c
      · rw [ite_eq_left ((hiff r).2 h), indicator_of_mem (⟨hr.1, h⟩ : r ∈ Icc s c)]
      · rw [ite_eq_right (fun h0 => h ((hiff r).1 h0)), indicator_of_notMem (fun h0 : r ∈ Icc s c => h h0.2)]
  · have hiff : ∀ r, 0 ≤ D r ↔ c ≤ r := fun r => by
      rw [hDc r]
      exact ⟨fun h => not_lt.1 fun h' => by nlinarith, fun h => by nlinarith⟩
    obtain ⟨h1, h2⟩ := hgood c t hcI.1 hcI.2 le_rfl ((hiff c).2 le_rfl) ((hiff t).2 hcI.2)
    refine clamp_ac hcI.1 hcI.2 le_rfl h1 h2 (fun r hr h => ?_) (fun r hr => ite_eq_left ((hiff r).2 hr.1)) (fun r hr h => ?_) (fun r hr => ?_)
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [h', ite_eq_left ((hiff c).2 le_rfl)]
      · exact hval r (fun h0 => absurd ((hiff r).1 h0) (not_le.2 h'))
    · rw [ite_eq_left ((hiff r).2 (hcI.2.trans h)), le_antisymm hr.2 h]
    · by_cases h : c ≤ r
      · rw [ite_eq_left ((hiff r).2 h), indicator_of_mem (⟨h, hr.2⟩ : r ∈ Icc c t)]
      · rw [ite_eq_right (fun h0 => h ((hiff r).1 h0)), indicator_of_notMem (fun h0 : r ∈ Icc c t => h h0.1)]

/-- **Flux along a path above the wall:** it is at most the mean flux in the strip on the right side of the path, plus the mass in the strip at
both ends, plus the integral of the source. -/
theorem wall_flux {T L : ℝ} (hL : 0 < L) {F q : ℝ → Phase → ℝ} (hFm : Measurable (Function.uncurry F)) (hqm : Measurable (Function.uncurry q))
    (hF0 : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ F t z) (hmild : WallMild T F q) (b a s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hpath : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    (∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * F r (a + b * r, w))) ≤
      ENNReal.ofReal (1 / L) * (∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * F r z)) +
        ((∫⁻ z in Icc (a + b * s) (a + b * s + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F s z)) +
          (∫⁻ z in Icc (a + b * t) (a + b * t + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F t z)) +
          ∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z|) := by
  have h0 : ∀ r ∈ Icc s t, ∀ z, 0 ≤ rightPart a b s t F r z := fun r hr z => by
    have hI : ∀ {u : ℝ}, u ∈ Icc s t → u ∈ Icc 0 T := fun hu => ⟨hs.trans hu.1, hu.2.trans ht⟩
    unfold rightPart
    split_ifs with h1 h2
    · exact hF0 r (hI hr) z
    · exact hF0 _ (hI h2.2) _
    · exact le_rfl
  obtain ⟨h, -⟩ := FluxTools.flux_every_path hL (rightPart_meas a b s t hFm) (rightSource_meas a b hqm) h0
    (rightPart_mild hmild hs hst ht hpath) b (a + b * s) s t le_rfl hst le_rfl
  have hx : ∀ r, a + b * s + b * (r - s) = a + b * r := fun r => by ring
  simp only [hx] at h
  have hFe : ∀ r (z : Phase), z ∈ Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3) → rightPart a b s t F r z = F r z := fun r z hz =>
    ite_eq_left (by linarith [hz.1.1])
  have hqe : ∀ r (z : Phase), z ∈ Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3) → rightSource a b q r z = q r z := fun r z hz =>
    ite_eq_left (by linarith [hz.1.1])
  have hsm : ∀ r, MeasurableSet (Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3)) := fun r => measurableSet_Icc.prod MeasurableSet.univ
  have e1 : ∀ r (w : Vec3), rightPart a b s t F r (a + b * r, w) = F r (a + b * r, w) := fun r w => ite_eq_left (by linarith)
  have e2 : ∀ r, (∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * rightPart a b s t F r z)) =
      ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * F r z) := fun r =>
    setLIntegral_congr_fun (hsm r) fun z hz => by simp only [hFe r z hz]
  have e3 : ∀ r, (∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (rightPart a b s t F r z)) =
      ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r z) := fun r =>
    setLIntegral_congr_fun (hsm r) fun z hz => by simp only [hFe r z hz]
  have e4 : ∀ r, (∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |rightSource a b q r z|) =
      ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z| := fun r =>
    setLIntegral_congr_fun (hsm r) fun z hz => by simp only [hqe r z hz]
  simpa only [e1, e2, e3, e4] using h

end DiffusionWaves
