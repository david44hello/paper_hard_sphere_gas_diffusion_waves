-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Restart

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Tactic

@[expose] public section

/-! # Functions that are the integral of their derivative along the free paths -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- With damping a function stays below the larger one of the barrier and its first value, up to the integral of the source. -/
theorem wcn_damped_short {y d H : ℝ → ℝ} {s b c k D e : ℝ} (hsb : s ≤ b) (hc : 0 < c) (hk : c ≤ k)
    (hd : IntervalIntegrable d volume s b) (he : ∀ u ∈ Icc s b, y u = y s + ∫ v in s..u, d v)
    (hH : IntervalIntegrable H volume s b) (hH₀ : ∀ᵐ u ∂volume.restrict (Ioc s b), 0 ≤ H u)
    (hsrc : ∀ᵐ u ∂volume.restrict (Ioc s b), |d u + k * y u| ≤ k * D + H u) (hint : (∫ v in s..b, H v) ≤ e) :
    |y b| ≤ max D |y s| + e := by
  obtain ⟨β, hβ⟩ : ∃ β, β = max D |y s| := ⟨_, rfl⟩
  have hk0 : 0 < k := hc.trans_le hk
  rw [← hβ]
  have main : ∀ l : ℝ, |l| = 1 → l * y b ≤ β + ∫ v in s..b, H v := by
    intro l hl
    let z : ℝ → ℝ := fun u => l * y u - β - ∫ v in s..u, H v
    let E : ℝ → ℝ := fun u => l * d u - H u
    have hsub : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume s b → ∀ u ∈ Icc s b, ∀ w ∈ Icc s b, IntervalIntegrable g volume u w := by
      intro g hg u hu w hw
      apply hg.mono_set
      rw [uIcc_of_le hsb]
      exact uIcc_subset_Icc hu hw
    have hEi : IntervalIntegrable E volume s b := (hd.const_mul l).sub hH
    have hs : s ∈ Icc s b := ⟨le_rfl, hsb⟩
    have hz : ∀ u ∈ Icc s b, ∀ w ∈ Icc s b, z w - z u = ∫ v in u..w, E v := by
      intro u hu w hw
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub hd s hs u hu) (hsub hd u hu w hw)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hsub hH s hs u hu) (hsub hH u hu w hw)
      unfold E
      rw [intervalIntegral.integral_sub ((hsub hd u hu w hw).const_mul l) (hsub hH u hu w hw), intervalIntegral.integral_const_mul]
      unfold z
      rw [he u hu, he w hw]
      linear_combination h2 - l * h1
    have hzcont : ContinuousOn z (Icc s b) := by
      have h1 : ContinuousOn (fun u => z s + ∫ q in s..u, E q) (Icc s b) := by
        apply continuousOn_const.add
        have := intervalIntegral.continuousOn_primitive_interval' hEi (a := s) left_mem_uIcc
        rwa [uIcc_of_le hsb] at this
      apply h1.congr
      intro u hu
      linarith [hz s hs u hu]
    have hzs : z s ≤ 0 := by
      have h1 : l * y s ≤ β := by
        rw [hβ]
        apply (le_abs_self _).trans
        rw [abs_mul, hl, one_mul]
        exact le_max_right _ _
      simp only [z, intervalIntegral.integral_same]
      linarith
    have hneg : ∀ᵐ u ∂volume.restrict (Ioc s b), 0 < z u → E u ≤ 0 := by
      filter_upwards [hH₀, hsrc, ae_restrict_mem measurableSet_Ioc] with u h0 hs' huI hzu
      have hJ : 0 ≤ ∫ q in s..u, H q := by
        rw [intervalIntegral.integral_of_le huI.1.le]
        exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right huI.2) hH₀)
      have h1 : l * (d u + k * y u) ≤ k * D + H u := by
        apply (le_abs_self _).trans
        rw [abs_mul, hl, one_mul]
        exact hs'
      have h2 : D ≤ l * y u := by
        have h3 : 0 < l * y u - β - ∫ q in s..u, H q := hzu
        have h4 : D ≤ β := by rw [hβ]; exact le_max_left _ _
        linarith
      have h5 := mul_le_mul_of_nonneg_left h2 hk0.le
      change l * d u - H u ≤ 0
      linarith [mul_comm l (d u + k * y u)]
    have hzt : z b ≤ 0 := by
      by_contra! hpos
      let S := {u | u ∈ Icc s b ∧ z u ≤ 0}
      have hSne : S.Nonempty := ⟨s, hs, hzs⟩
      have hSbdd : BddAbove S := ⟨b, fun u hu => hu.1.2⟩
      have hSclosed : IsClosed S := by
        have : S = Icc s b ∩ z ⁻¹' Iic 0 := by ext u; simp [S]
        rw [this]
        exact hzcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      obtain ⟨hs0I, hs0⟩ := hSclosed.csSup_mem hSne hSbdd
      set s0 := sSup S
      have h1 := hz s0 hs0I b ⟨hsb, le_rfl⟩
      have h2 : ∫ u in s0..b, E u ≤ 0 := by
        rw [intervalIntegral.integral_of_le hs0I.2]
        apply integral_nonpos_of_ae
        have h3 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hs0I.1) hneg
        filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with u hu huI
        apply hu
        by_contra! hle
        have : u ≤ s0 := le_csSup hSbdd ⟨⟨hs0I.1.trans huI.1.le, huI.2⟩, hle⟩
        exact absurd huI.1 (not_lt.2 this)
      linarith
    have : l * y b - β - ∫ q in s..b, H q ≤ 0 := hzt
    linarith
  refine le_trans ?_ (add_le_add le_rfl hint)
  rcases abs_cases (y b) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; simpa using main 1 (by simp)
  · rw [h]; simpa using main (-1) (by simp)

/-- A bound at almost every time holds at every time. -/
theorem wcn_bound_of_ae {y d : ℝ → ℝ} {s b W : ℝ} (hsb : s < b) (hd : IntervalIntegrable d volume s b)
    (he : ∀ u ∈ Icc s b, y u = y s + ∫ v in s..u, d v) (h : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo s b → |y u| ≤ W) : ∀ u ∈ Icc s b, |y u| ≤ W := by
  have hy : ContinuousOn y (Icc s b) := by
    have h1 : ContinuousOn (fun u => y s + ∫ v in s..u, d v) (Icc s b) := by
      apply continuousOn_const.add
      have := intervalIntegral.continuousOn_primitive_interval' hd (a := s) left_mem_uIcc
      rwa [uIcc_of_le hsb.le] at this
    exact h1.congr he
  have h1 : (fun u => |y u|) =ᵐ[volume.restrict (Icc s b)] fun u => min |y u| W := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with u hu huI
    exact (min_eq_left (hu huI)).symm
  have h2 := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsb.ne h1 hy.abs (hy.abs.inf continuousOn_const)
  intro u hu
  exact (h2 hu).trans_le (min_le_right _ _)

/-- The square of a function that is the integral of its derivative. -/
theorem wcn_square_path {y d : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hd : IntervalIntegrable d volume s t)
    (he : ∀ u ∈ Icc s t, y u = y s + ∫ v in s..u, d v) :
    IntervalIntegrable (fun r => 2 * y r * d r) volume s t ∧ y t ^ 2 = y s ^ 2 + ∫ r in s..t, 2 * y r * d r := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun u => y s + ∫ v in s..u, d v := ⟨_, rfl⟩
  have hac : AbsolutelyContinuousOnInterval Y s t := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => y s) s t :=
      LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) ((LipschitzWith.const (y s)).lipschitzOnWith)
    have h2 := hd.absolutelyContinuousOnInterval_intervalIntegral (c := s) left_mem_uIcc
    rw [hY]
    exact h1.fun_add h2
  have hYy : ∀ u ∈ uIcc s t, Y u = y u := fun u hu => by
    rw [uIcc_of_le hst] at hu
    rw [hY, he u hu]
  have hyc : ContinuousOn (fun u => 2 * y u) (uIcc s t) :=
    (continuousOn_const.mul hac.continuousOn).congr fun u hu => by
      change 2 * y u = 2 * Y u
      rw [hYy u hu]
  refine ⟨hd.continuousOn_mul hyc, ?_⟩
  have h1 := hac.integral_deriv_mul_eq_sub hac
  have h2 : (∫ r in s..t, deriv Y r * Y r + Y r * deriv Y r) = ∫ r in s..t, 2 * y r * d r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd.ae_hasDerivAt_integral] with r hr hrI
    have hrI' := uIoc_subset_uIcc hrI
    have h3 : HasDerivAt Y (d r) r := by
      rw [hY]
      simpa using (hr hrI' s left_mem_uIcc).const_add (y s)
    rw [h3.deriv, hYy r hrI']
    ring
  rw [h2, hYy t right_mem_uIcc, hYy s left_mem_uIcc] at h1
  linarith

/-- What holds at every time for almost every point holds along almost every free path for almost every time. -/
theorem wcn_path_lift {a t : ℝ} {P : ℝ × Phase → Prop} (hm : MeasurableSet {q | P q}) (hb : ∀ u ∈ Icc a t, ∀ᵐ z : Phase ∂volume, P (u, z)) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ u : ℝ ∂volume, u ∈ Icc a t → P (u, (z.1 + u * z.2 0, z.2)) := by
  have hmap : Measurable fun q : ℝ × Phase => ((q.1, (q.2.1 + q.1 * q.2.2 0, q.2.2)) : ℝ × Phase) := by fun_prop
  have hs : MeasurableSet {q : ℝ × Phase | q.1 ∈ Icc a t → P (q.1, (q.2.1 + q.1 * q.2.2 0, q.2.2))} := by
    have h1 : MeasurableSet {q : ℝ × Phase | q.1 ∈ Icc a t} := measurable_fst measurableSet_Icc
    have h2 : MeasurableSet {q : ℝ × Phase | P (q.1, (q.2.1 + q.1 * q.2.2 0, q.2.2))} := hmap hm
    exact h1.imp h2
  apply (Measure.ae_ae_comm hs).mp
  filter_upwards with u
  by_cases h : u ∈ Icc a t
  · filter_upwards [(path_mp u).quasiMeasurePreserving.ae (hb u h)] with z hz
    exact fun _ => hz
  · exact Eventually.of_forall fun _ hu => (h hu).elim

/-- What holds for almost every point above the wall holds for almost every velocity at almost every point. -/
theorem wcn_slices {P : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, 0 < z.1 → P z) :
    ∀ᵐ z : Phase ∂volume, 0 < z.1 → (∀ᵐ w : Vec3 ∂volume, P (z.1, w)) ∧ P z := by
  have h1 : ∀ᵐ x : ℝ ∂volume, ∀ᵐ w : Vec3 ∂volume, 0 < x → P (x, w) := Measure.ae_ae_of_ae_prod h
  have h2 : ∀ᵐ z : Phase ∂volume, ∀ᵐ w : Vec3 ∂volume, 0 < z.1 → P (z.1, w) := Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [h, h2] with z h3 h4 h0
  exact ⟨by filter_upwards [h4] with w hw using hw h0, h3 h0⟩

end DiffusionWaves
