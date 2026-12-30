-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.UniqueAuxC

import Mathlib.Tactic

@[expose] public section

/-! # The balance along the free paths above the wall -/

namespace DiffusionWaves.WallUniq

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Functions above the wall, extended by zero -/

/-- The function above the wall, and zero below it. -/
noncomputable def cut (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ := if 0 < z.1 then f s z else 0

lemma cut_pos {f : ℝ → Phase → ℝ} {s x : ℝ} (hx : 0 < x) (v : Vec3) : cut f s (x, v) = f s (x, v) := ite_eq_left hx

lemma cut_neg {f : ℝ → Phase → ℝ} {s x : ℝ} (hx : x ≤ 0) (v : Vec3) : cut f s (x, v) = 0 := ite_eq_right (not_lt.2 hx)

lemma cut_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (cut f)) := by
  have hx : Measurable (fun q : ℝ × Phase => q.2.1) := measurable_fst.comp measurable_snd
  have h : Function.uncurry (cut f) = fun q : ℝ × Phase => if 0 < q.2.1 then f q.1 q.2 else 0 := rfl
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const hx) hf measurable_const

lemma cut_nonneg {f : ℝ → Phase → ℝ} {s : ℝ} (hf : ∀ z, 0 ≤ f s z) (z : Phase) : 0 ≤ cut f s z := by
  unfold cut; split_ifs
  · exact hf z
  · exact le_rfl

lemma cut_norm {p M s : ℝ} (hM : 0 ≤ M) {f : ℝ → Phase → ℝ} (hf : mirrorNorm p (f s) ≤ ENNReal.ofReal M) :
    phaseNorm p (cut f s) ≤ ENNReal.ofReal M := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [norm_ae hM hf] with z hz
  refine ENNReal.ofReal_le_ofReal ?_
  unfold cut; split_ifs with h
  · exact hz h
  · rw [abs_zero, mul_zero]; exact hM

/-! ### The weight -/

/-- One for the particles that move to the wall, and zero for the others. -/
noncomputable def left (v : Vec3) : ℝ := {v : Vec3 | v 0 < 0}.indicator (fun _ => 1) v

lemma left_measurable : Measurable left := measurable_const.indicator left_meas

lemma left_nonneg (v : Vec3) : 0 ≤ left v := indicator_nonneg (fun _ _ => zero_le_one) v

lemma left_le_one (v : Vec3) : left v ≤ 1 := by
  unfold left; by_cases hv : v ∈ {v : Vec3 | v 0 < 0}
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem hv]; exact zero_le_one

/-- The weight. -/
noncomputable def uPhi (r A : ℝ) (y : Phase) : ℝ := uW r y.1 * ang y.2 ^ 2 + A * left y.2 * uW 1 y.1

/-- The integrand of the balance above the wall. -/
noncomputable def uK (r A : ℝ) (f g : ℝ → Phase → ℝ) (s : ℝ) (y : Phase) : ℝ :=
  uG r (cut f) (cut g) s y + A * uE (cut f) (cut g) s y

/-- The difference at the wall with the weight. -/
noncomputable def uB (A : ℝ) (f g : ℝ → Phase → ℝ) (k : ℝ × Vec3) : ℝ :=
  |f k.1 (0, k.2) - g k.1 (0, k.2)| * (ang k.2 ^ 2 + A * left k.2)

lemma uK_measurable (r A : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => uK r A f g q.1 q.2) :=
  (uG_measurable r (cut_measurable hf) (cut_measurable hg)).add
    ((uE_measurable (cut_measurable hf) (cut_measurable hg)).const_mul A)

lemma uK_alive (r A : ℝ) (f g : ℝ → Phase → ℝ) {s x : ℝ} (hx : 0 < x) (v : Vec3) :
    uK r A f g s (x, v) = sgn0 (f s (x, v) - g s (x, v)) * (Q (fun u => f s (x, u)) v - Q (fun u => g s (x, u)) v) *
      (uW r x * ang v ^ 2 + A * left v * uW 1 x) +
        |f s (x, v) - g s (x, v)| * (uW' r x * v 0 * ang v ^ 2 + A * left v * (uW' 1 x * v 0)) := by
  have h1 : (fun u => cut f s (x, u)) = fun u => f s (x, u) := funext fun u => cut_pos hx u
  have h2 : (fun u => cut g s (x, u)) = fun u => g s (x, u) := funext fun u => cut_pos hx u
  unfold uK uG uE left
  simp only [h1, h2, cut_pos hx]
  by_cases hv : v ∈ {v : Vec3 | v 0 < 0}
  · simp only [indicator_of_mem hv]; ring
  · simp only [indicator_of_notMem hv]; ring

lemma uK_dead (r A : ℝ) (f g : ℝ → Phase → ℝ) {s x : ℝ} (hx : x ≤ 0) (v : Vec3) : uK r A f g s (x, v) = 0 := by
  have h1 : (fun u => cut f s (x, u)) = fun _ => 0 := funext fun u => cut_neg hx u
  have h2 : (fun u => cut g s (x, u)) = fun _ => 0 := funext fun u => cut_neg hx u
  unfold uK uG uE
  simp only [h1, h2, cut_neg hx, sub_self, mul_zero, abs_zero, zero_mul, add_zero, zero_add, indicator_zero]

/-! ### The equation on a part of the path -/

lemma char_part {a t : ℝ} (hat : a ≤ t) {D q w w' : ℝ → ℝ} (hq : IntervalIntegrable q volume a t)
    (hD : ∀ s ∈ Icc a t, D s = D a + ∫ τ in a..s, q τ) (hw' : IntervalIntegrable w' volume a t)
    (hw : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, w' τ) :
    |D t| * w t = |D a| * w a + ∫ s in a..t, (sgn0 (D s) * q s * w s + |D s| * w' s) := by
  have habs : ∀ s ∈ Icc a t, IntervalIntegrable (fun τ => sgn0 (D τ) * q τ) volume a s ∧
      |D s| = |D a| + ∫ τ in a..s, sgn0 (D τ) * q τ := by
    intro s hs
    have hqs : IntervalIntegrable q volume a s := hq.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hat]; exact Icc_subset_Icc_right hs.2)
    have hDs : ∀ s' ∈ Icc a s, D s' = D a + ∫ τ in a..s', q τ := fun s' hs' => hD s' ⟨hs'.1, hs'.2.trans hs.2⟩
    have hneg : ∀ s' ∈ Icc a s, (-D s') = (-D a) + ∫ τ in a..s', -(q τ) := by
      intro s' hs'
      rw [hDs s' hs', intervalIntegral.integral_neg]; ring
    obtain ⟨hp1_int, hp1⟩ := ac_pos_part_sub_eq_integral hs.1 0 hqs hDs
    obtain ⟨hp2_int, hp2⟩ := ac_pos_part_sub_eq_integral (g := fun s => -D s) (q := fun τ => -(q τ)) hs.1 0 hqs.neg hneg
    have hmax : ∀ y : ℝ, |y| = max y 0 + max (-y) 0 := by
      intro y
      rcases le_total y 0 with hle | hge
      · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (by linarith)]; ring
    have hfun : (fun τ => sgn0 (D τ) * q τ) =
        fun τ => posPartDeriv 0 (D τ) * q τ + posPartDeriv 0 (-D τ) * -(q τ) := by
      ext τ; simp only [sgn0]; ring
    refine ⟨by rw [hfun]; exact hp1_int.add hp2_int, ?_⟩
    rw [hfun, intervalIntegral.integral_add hp1_int hp2_int, ← hp1, ← hp2, hmax (D s), hmax (D a)]
    simp only [sub_zero]; ring
  have h := ac_prod_sub_eq_integral hat (y := fun s => |D s|) (w := w) (habs t ⟨hat, le_rfl⟩).1 hw'
    (fun s hs => (habs s hs).2) hw
  linarith

/-- The balance on a part `[a, b]` of the path that is above the wall. The other times up to `t` do not contribute. -/
lemma part_balance {p α ρ θ T : ℝ} (r A : ℝ) {f g : ℝ → Phase → ℝ} {f₀ g₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g g₀) :
    ∀ᵐ z : Phase ∂volume, ∀ a b t : ℝ, 0 ≤ a → a ≤ b → b ≤ t → t ≤ T → (∀ s ∈ Ioo a b, 0 < z.1 + s * z.2 0) →
      0 ≤ z.1 + a * z.2 0 → 0 ≤ z.1 + b * z.2 0 → (∀ s ∈ Ioc 0 t, s ∉ Icc a b → z.1 + s * z.2 0 ≤ 0) →
        |f b (z.1 + b * z.2 0, z.2) - g b (z.1 + b * z.2 0, z.2)| * uPhi r A (z.1 + b * z.2 0, z.2) =
          |f a (z.1 + a * z.2 0, z.2) - g a (z.1 + a * z.2 0, z.2)| * uPhi r A (z.1 + a * z.2 0, z.2) +
            ∫ s in Ioc 0 t, uK r A f g s (z.1 + s * z.2 0, z.2) := by
  filter_upwards [hf.mild, hg.mild] with z hfm hgm a b t ha hab hbt htT halive h0a h0b hdead
  have hmem : ∀ {s : ℝ}, s ∈ Icc a b → s ∈ Icc 0 T := fun hs => ⟨ha.trans hs.1, hs.2.trans (hbt.trans htT)⟩
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hnn : ∀ s ∈ Icc a b, 0 ≤ z.1 + s * z.2 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; exact h0a
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · rw [h']; exact h0b
    exact (halive s ⟨h, h'⟩).le
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun s => f s (z.1 + s * z.2 0, z.2) - g s (z.1 + s * z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun s => Q (fun w => f s (z.1 + s * z.2 0, w)) z.2 -
    Q (fun w => g s (z.1 + s * z.2 0, w)) z.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = A * left z.2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s => uW r (z.1 + s * z.2 0) * ang z.2 ^ 2 + c * uW 1 (z.1 + s * z.2 0) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ → ℝ, w' = fun s => uW' r (z.1 + s * z.2 0) * z.2 0 * ang z.2 ^ 2 +
    c * (uW' 1 (z.1 + s * z.2 0) * z.2 0) := ⟨_, rfl⟩
  have hF := fun (s : ℝ) (hs : s ∈ Icc a b) => hfm a (hmem haI) s (hmem hs) hs.1
    (fun u hu => halive u ⟨hu.1, hu.2.trans_le hs.2⟩) h0a (hnn s hs)
  have hG := fun (s : ℝ) (hs : s ∈ Icc a b) => hgm a (hmem haI) s (hmem hs) hs.1
    (fun u hu => halive u ⟨hu.1, hu.2.trans_le hs.2⟩) h0a (hnn s hs)
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hqi : IntervalIntegrable q volume a b := by rw [hq]; exact (hF b hbI).1.sub (hG b hbI).1
  have hDe : ∀ s ∈ Icc a b, D s = D a + ∫ τ in a..s, q τ := by
    intro s hs
    rw [hD, hq]
    simp only
    rw [intervalIntegral.integral_sub (hF s hs).1 (hG s hs).1, (hF s hs).2, (hG s hs).2]
    ring
  have hw'c : Continuous w' := by
    rw [hw']
    have h1 : Continuous fun s : ℝ => uW' r (z.1 + s * z.2 0) := (uW'_continuous r).comp (by fun_prop)
    have h2 : Continuous fun s : ℝ => uW' 1 (z.1 + s * z.2 0) := (uW'_continuous 1).comp (by fun_prop)
    exact ((h1.mul continuous_const).mul continuous_const).add (continuous_const.mul (h2.mul continuous_const))
  have hwe : ∀ s ∈ Icc a b, w s = w a + ∫ τ in a..s, w' τ := by
    intro s _
    have hd : ∀ τ ∈ uIcc a s, HasDerivAt w (w' τ) τ := by
      intro τ _
      have h1 : HasDerivAt (fun τ : ℝ => z.1 + τ * z.2 0) (z.2 0) τ := by
        have h2 := ((hasDerivAt_id τ).mul_const (z.2 0)).const_add z.1
        simpa using h2
      rw [hw, hw']
      exact (((uW_hasDerivAt r _).comp τ h1).mul_const _).add (((uW_hasDerivAt 1 _).comp τ h1).const_mul c)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw'c.intervalIntegrable _ _)]
    ring
  have h := char_part hab hqi hDe (hw'c.intervalIntegrable _ _) hwe
  have hint : (∫ s in Ioc 0 t, uK r A f g s (z.1 + s * z.2 0, z.2)) =
      ∫ s in a..b, (sgn0 (D s) * q s * w s + |D s| * w' s) := by
    have hne : ∀ x : ℝ, ∀ᵐ s : ℝ ∂volume, s ≠ x := fun x => by simp [ae_iff, measure_singleton]
    rw [intervalIntegral.integral_of_le hab]
    have h1 : (∫ s in Ioc 0 t, uK r A f g s (z.1 + s * z.2 0, z.2)) =
        ∫ s in Ioc a b, uK r A f g s (z.1 + s * z.2 0, z.2) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
        (Ioc_subset_Ioc ha hbt) ?_
      filter_upwards [hne a] with s hsa hs
      refine uK_dead r A f g (hdead s hs.1 fun hs' => hs.2 ⟨lt_of_le_of_ne hs'.1 (Ne.symm hsa), hs'.2⟩) z.2
    rw [h1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hne b] with s hsb hs
    rw [uK_alive r A f g (halive s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩) z.2, hD, hq, hw, hw', hc]
  rw [hint]
  have hphi : ∀ s : ℝ, uPhi r A (z.1 + s * z.2 0, z.2) = w s := fun s => by rw [hw, hc]; rfl
  rw [hphi, hphi]
  rw [hD] at h ⊢
  exact h

/-- The balance along almost every path. A path meets the wall at the time `-x / v₁`. -/
lemma path_balance {p α ρ θ T t : ℝ} (r A : ℝ) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g f₀) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z : Phase ∂volume, |cut f t (uShift t z) - cut g t (uShift t z)| * uPhi r A (uShift t z) +
        {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (-z.1 / z.2 0, z.2) =
      {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (-z.1 / z.2 0, z.2) +
        ∫ s in Ioc 0 t, uK r A f g s (uShift s z) := by
  have hx0 : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 := by
    have h : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [part_balance r A hf hg, ae_phase_first_ne, hx0, (uShift_mp t).quasiMeasurePreserving.ae hx0,
    (ae_restrict_iff' above_meas).1 hf.init, (ae_restrict_iff' above_meas).1 hg.init] with z hpart hv hx hxt hfi hgi
  simp only [uShift_apply] at hxt ⊢
  have ht0 := ht.1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -z.1 / z.2 0 := ⟨_, rfl⟩
  have hτv : z.1 + τ * z.2 0 = 0 := by rw [hτ]; field_simp; ring
  have hline : ∀ s : ℝ, z.1 + s * z.2 0 = (s - τ) * z.2 0 := fun s => by linarith
  rw [← hτ]
  have hB : uPhi r A (0, z.2) = ang z.2 ^ 2 + A * left z.2 := by simp [uPhi, uW]
  have hinit : 0 < z.1 → |f 0 (z.1 + 0 * z.2 0, z.2) - g 0 (z.1 + 0 * z.2 0, z.2)| = 0 := by
    intro hz
    have h1 := hfi hz
    have h2 := hgi hz
    have h3 : ((z.1 + 0 * z.2 0, z.2) : Phase) = z := by simp
    rw [h3, h1, h2, sub_self, abs_zero]
  have hdead0 : (∀ s ∈ Ioc 0 t, z.1 + s * z.2 0 ≤ 0) → (∫ s in Ioc 0 t, uK r A f g s (z.1 + s * z.2 0, z.2)) = 0 := by
    intro h
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => uK_dead r A f g (h s hs) z.2
  have hind : ∀ S : Set (ℝ × Vec3), (τ, z.2) ∉ S → S.indicator (uB A f g) (τ, z.2) = 0 := fun S h => indicator_of_notMem h _
  have hnoL : τ ∉ Ioo 0 t → {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (τ, z.2) = 0 :=
    fun h => hind _ fun h' => h h'.2
  have hnoR : τ ∉ Ioo 0 t → {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (τ, z.2) = 0 :=
    fun h => hind _ fun h' => h h'.2
  rcases lt_or_gt_of_ne hv with hvn | hvp
  · -- the particles that move to the wall
    rw [hind {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} fun h => absurd h.1 (not_lt.2 hvn.le), zero_add]
    rcases lt_or_gt_of_ne hx with hxn | hxp
    · have hτ0 : τ < 0 := by
        by_contra h
        have h1 := hline 0
        nlinarith [not_lt.1 h]
      have hd : ∀ s, 0 ≤ s → z.1 + s * z.2 0 ≤ 0 := fun s hs => by nlinarith
      rw [cut_neg (hd t ht0), cut_neg (hd t ht0), hdead0 fun s hs => hd s hs.1.le,
        hnoL fun h => absurd h.1 (not_lt.2 hτ0.le)]
      simp
    · have hτ0 : 0 < τ := by
        by_contra h
        have h1 := hline 0
        nlinarith [not_lt.1 h]
      rcases lt_or_gt_of_ne hxt with htn | htp
      · have hτt : τ < t := by
          by_contra h
          have h1 := hline t
          nlinarith [not_lt.1 h]
        have h1 := hpart 0 τ t le_rfl hτ0.le hτt.le ht.2 (fun s hs => by rw [hline]; nlinarith [hs.2]) (by simp; exact hxp.le)
          hτv.ge (fun s hs hs' => by
            have h2 : τ < s := by by_contra h2; exact hs' ⟨hs.1.le, not_lt.1 h2⟩
            rw [hline]; nlinarith)
        rw [hinit hxp, zero_mul, zero_add, hτv, hB] at h1
        have hmem : (τ, z.2) ∈ {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t} := ⟨hvn, hτ0, hτt⟩
        rw [cut_neg htn.le, cut_neg htn.le, indicator_of_mem hmem, ← h1]
        simp [uB]
      · have htτ : t < τ := by
          by_contra h
          have h1 := hline t
          nlinarith [not_lt.1 h]
        have h1 := hpart 0 t t le_rfl ht0 le_rfl ht.2 (fun s hs => by rw [hline]; nlinarith [hs.2]) (by simp; exact hxp.le)
          htp.le (fun s hs hs' => absurd ⟨hs.1.le, hs.2⟩ hs')
        rw [hinit hxp, zero_mul, zero_add] at h1
        rw [cut_pos htp, cut_pos htp, hnoL fun h => absurd h.2 (not_lt.2 htτ.le), add_zero, h1]
  · -- the particles that leave the wall
    rw [hind {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t} fun h => absurd h.1 (not_lt.2 hvp.le), add_zero]
    rcases lt_or_gt_of_ne hx with hxn | hxp
    · have hτ0 : 0 < τ := by
        by_contra h
        have h1 := hline 0
        nlinarith [not_lt.1 h]
      rcases lt_or_gt_of_ne hxt with htn | htp
      · have htτ : t < τ := by
          by_contra h
          have h1 := hline t
          nlinarith [not_lt.1 h]
        rw [cut_neg htn.le, cut_neg htn.le, hdead0 fun s hs => by rw [hline]; nlinarith [hs.2],
          hnoR fun h => absurd h.2 (not_lt.2 htτ.le)]
        simp
      · have hτt : τ < t := by
          by_contra h
          have h1 := hline t
          nlinarith [not_lt.1 h]
        have h1 := hpart τ t t hτ0.le hτt.le le_rfl ht.2 (fun s hs => by rw [hline]; nlinarith [hs.1]) hτv.ge
          htp.le (fun s hs hs' => by
            have h2 : s < τ := by by_contra h2; exact hs' ⟨not_lt.1 h2, hs.2⟩
            rw [hline]; nlinarith)
        rw [hτv, hB] at h1
        have hmem : (τ, z.2) ∈ {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} := ⟨hvp, hτ0, hτt⟩
        rw [cut_pos htp, cut_pos htp, indicator_of_mem hmem, h1]
        simp [uB]
    · have hτ0 : τ < 0 := by
        by_contra h
        have h1 := hline 0
        nlinarith [not_lt.1 h]
      have hal : ∀ s, 0 ≤ s → 0 < z.1 + s * z.2 0 := fun s hs => by rw [hline]; nlinarith
      have h1 := hpart 0 t t le_rfl ht0 le_rfl ht.2 (fun s hs => hal s hs.1.le) (hal 0 le_rfl).le
        (hal t ht0).le (fun s hs hs' => absurd ⟨hs.1.le, hs.2⟩ hs')
      rw [hinit hxp, zero_mul, zero_add] at h1
      rw [cut_pos (hal t ht0), cut_pos (hal t ht0), hnoR fun h => absurd h.1 (not_lt.2 hτ0.le), zero_add, h1]

end DiffusionWaves.WallUniq
