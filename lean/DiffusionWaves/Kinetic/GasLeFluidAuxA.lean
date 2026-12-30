-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic

@[expose] public section

/-!
# Functions of the time that are integrals

An exponential weight, the choice of a good time, and the decay of a function with a damped growth.
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter

open scoped Topology

/-- An integral with an exponential weight. -/
lemma exp_ac {φ ψ : ℝ → ℝ} {a T : ℝ} (hψ : IntervalIntegrable ψ volume a T) (φ₀ : ℝ) (hφ : ∀ t ∈ Icc a T, φ t = φ₀ + ∫ r in a..t, ψ r) (c : ℝ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable (fun r => Real.exp (c * r) * (ψ r + c * φ r)) volume s t ∧
      Real.exp (c * t) * φ t - Real.exp (c * s) * φ s = ∫ r in s..t, Real.exp (c * r) * (ψ r + c * φ r) := by
  have haT : a ≤ T := hs.trans (hst.trans ht)
  have hsub : uIcc s t ⊆ uIcc a T := by rw [uIcc_of_le hst, uIcc_of_le haT]; exact Icc_subset_Icc hs ht
  have hψ' : IntervalIntegrable ψ volume s t := hψ.mono_set hsub
  have h1 : AbsolutelyContinuousOnInterval (fun x => ∫ r in a..x, ψ r) a T :=
    hψ.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hc : ContinuousOn φ (Icc a T) := by
    have h2 := h1.continuousOn
    rw [uIcc_of_le haT] at h2
    exact (continuousOn_const.add h2).congr hφ
  have hcs : ContinuousOn φ (uIcc s t) := hc.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht)
  have hexp : Continuous fun r : ℝ => Real.exp (c * r) := by fun_prop
  have i1 : IntervalIntegrable (fun r => Real.exp (c * r) * (ψ r + c * φ r)) volume s t :=
    (hψ'.add (hcs.intervalIntegrable.const_mul c)).continuousOn_mul hexp.continuousOn
  refine ⟨i1, ?_⟩
  set P : ℝ → ℝ := fun x => φ₀ + ∫ r in a..x, ψ r with hP
  have hPac : AbsolutelyContinuousOnInterval P s t := by
    have h3 := h1.mono hsub
    have h4 : AbsolutelyContinuousOnInterval (fun _ : ℝ => φ₀) s t :=
      (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval
    exact h4.add h3
  have hEac : AbsolutelyContinuousOnInterval (fun r : ℝ => Real.exp (c * r)) s t :=
    (by fun_prop : ContDiff ℝ 1 fun r : ℝ => Real.exp (c * r)).contDiffOn.absolutelyContinuousOnInterval
  have key := hEac.integral_deriv_mul_eq_sub hPac
  have eP : ∀ r ∈ Icc a T, P r = φ r := fun r hr => (hφ r hr).symm
  rw [eP t ⟨hs.trans hst, ht⟩, eP s ⟨hs, hst.trans ht⟩] at key
  rw [← key]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hψ] with r hr hrs
  rw [uIoc_of_le hst] at hrs
  have hrT : r ∈ Icc a T := ⟨hs.trans hrs.1.le, hrs.2.trans ht⟩
  have d1 : HasDerivAt P (ψ r) r := (hr (by rw [uIcc_of_le haT]; exact hrT) a (by simp)).const_add φ₀
  have d2 : HasDerivAt (fun r : ℝ => Real.exp (c * r)) (Real.exp (c * r) * c) r := by
    have := ((hasDerivAt_id r).const_mul c).exp
    simpa using this
  rw [d1.deriv, d2.deriv, eP r hrT]
  ring

/-- The square of an integral. -/
lemma sq_ac {φ ψ : ℝ → ℝ} {a T : ℝ} (hψ : IntervalIntegrable ψ volume a T) (hφ : ∀ t ∈ Icc a T, φ t = ∫ r in a..t, ψ r)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) : φ t ^ 2 - φ s ^ 2 = ∫ r in s..t, 2 * (φ r * ψ r) := by
  have haT : a ≤ T := hs.trans (hst.trans ht)
  have hsub : uIcc s t ⊆ uIcc a T := by rw [uIcc_of_le hst, uIcc_of_le haT]; exact Icc_subset_Icc hs ht
  set P : ℝ → ℝ := fun x => ∫ r in a..x, ψ r with hP
  have hPac : AbsolutelyContinuousOnInterval P s t :=
    (hψ.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).mono hsub
  have key := hPac.integral_deriv_mul_eq_sub hPac
  have eP : ∀ r ∈ Icc a T, P r = φ r := fun r hr => (hφ r hr).symm
  rw [eP t ⟨hs.trans hst, ht⟩, eP s ⟨hs, hst.trans ht⟩] at key
  rw [pow_two, pow_two, ← key]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hψ] with r hr hrs
  rw [uIoc_of_le hst] at hrs
  have hrT : r ∈ Icc a T := ⟨hs.trans hrs.1.le, hrs.2.trans ht⟩
  have d1 : HasDerivAt P (ψ r) r := hr (by rw [uIcc_of_le haT]; exact hrT) a (by simp)
  rw [d1.deriv, eP r hrT]
  ring

/-- The solution of a linear equation with a damping. -/
lemma damped {φ q : ℝ → ℝ} {a T ν : ℝ} (hψ : IntervalIntegrable (fun r => q r - ν * φ r) volume a T)
    (hφ : ∀ t ∈ Icc a T, φ t = ∫ r in a..t, (q r - ν * φ r)) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable (fun r => Real.exp (-(ν * (t - r))) * q r) volume s t ∧
      φ t = Real.exp (-(ν * (t - s))) * φ s + ∫ r in s..t, Real.exp (-(ν * (t - r))) * q r := by
  obtain ⟨h1, h2⟩ := exp_ac (φ := φ) hψ 0 (fun t ht => by rw [zero_add]; exact hφ t ht) ν hs hst ht
  have e : ∀ r, Real.exp (-(ν * (t - r))) * q r = Real.exp (-(ν * t)) * (Real.exp (ν * r) * (q r - ν * φ r + ν * φ r)) := fun r => by
    rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]; congr 2; ring
  simp only [e]
  refine ⟨h1.const_mul _, ?_⟩
  have e1 : Real.exp (-(ν * t)) * Real.exp (ν * t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(ν * t)) * Real.exp (ν * s) = Real.exp (-(ν * (t - s))) := by rw [← Real.exp_add]; congr 1; ring
  rw [intervalIntegral.integral_const_mul, ← h2, ← e2]
  linear_combination (-φ t) * e1

/-- The mass of the damping. -/
lemma exp_int {ν s t : ℝ} (hν : 0 < ν) : ∫ r in s..t, Real.exp (-(ν * (t - r))) ≤ ν⁻¹ := by
  have h : ∀ r ∈ uIcc s t, HasDerivAt (fun r => ν⁻¹ * Real.exp (-(ν * (t - r)))) (Real.exp (-(ν * (t - r)))) r := fun r _ => by
    have h1 : HasDerivAt (fun r : ℝ => -(ν * (t - r))) ν r := by
      have := (((hasDerivAt_id r).const_sub t).const_mul ν).fun_neg
      simpa using this
    have := h1.exp.const_mul ν⁻¹
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun r => Real.exp (-(ν * (t - r)))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have : 0 ≤ ν⁻¹ * Real.exp (-(ν * (t - s))) := by positivity
  linarith

/-- A function with a small mean takes a small value. -/
lemma small_value {m : ℝ → ℝ} {α β K : ℝ} (hαβ : α < β) (hm : IntervalIntegrable m volume α β) (hK : ∫ r in α..β, m r ≤ K) :
    ∃ s ∈ Icc α β, m s ≤ K / (β - α) := by
  by_contra hcon
  push Not at hcon
  have hb : 0 < β - α := sub_pos.mpr hαβ
  have h1 : ∫ r in α..β, (K / (β - α)) < ∫ r in α..β, m r := by
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hαβ.le intervalIntegrable_const hm ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using (hcon r ⟨hr.1.le, hr.2⟩).le
    · have h2 : Ioc α β ⊆ {x | K / (β - α) < m x} := fun r hr => hcon r ⟨hr.1.le, hr.2⟩
      rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_right.mpr h2, Real.volume_Ioc]
      simpa using hαβ
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hb.ne'] at h1
  linarith

/-- A mean in time with an exponential weight is small at some time of a long interval. -/
lemma mean_small {D m : ℝ → ℝ} {a T c K : ℝ} (hc : 0 < c) (hD : IntervalIntegrable D volume a T) (hD0 : ∀ r, 0 ≤ D r)
    (hK : ∫ r in a..T, D r ≤ K) (hm : ∀ t ∈ Icc a T, m t = Real.exp (-(c * (t - a))) + ∫ r in a..t, Real.exp (-(c * (t - r))) * D r)
    {α β : ℝ} (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ T) : ∃ s ∈ Icc α β, m s ≤ (1 + 2 * K) / c / (β - α) := by
  have haT : a ≤ T := hα.trans (hαβ.le.trans hβ)
  have hexp : Continuous fun r : ℝ => Real.exp (c * (r - a)) := by fun_prop
  have iE : IntervalIntegrable (fun r => Real.exp (c * (r - a)) * D r) volume a T := hD.continuousOn_mul hexp.continuousOn
  set φ : ℝ → ℝ := fun t => Real.exp (c * (t - a)) * m t with hφ
  have e1 : ∀ t ∈ Icc a T, φ t = 1 + ∫ r in a..t, Real.exp (c * (r - a)) * D r := by
    intro t ht
    change Real.exp (c * (t - a)) * m t = _
    rw [hm t ht, mul_add, ← Real.exp_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · rw [← Real.exp_zero]; congr 1; ring
    · refine intervalIntegral.integral_congr fun r _ => ?_
      beta_reduce
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨i1, e2⟩ := exp_ac iE 1 e1 (-c) hα hαβ.le hβ
  have e3 : ∀ r, Real.exp (-c * r) * (Real.exp (c * (r - a)) * D r + -c * φ r) = Real.exp (-(c * a)) * (D r - c * m r) := fun r => by
    change Real.exp (-c * r) * (Real.exp (c * (r - a)) * D r + -c * (Real.exp (c * (r - a)) * m r)) = _
    rw [show -c * (Real.exp (c * (r - a)) * m r) = Real.exp (c * (r - a)) * (-c * m r) by ring, ← mul_add, ← mul_assoc, ← Real.exp_add]
    congr 1
    · congr 1; ring
    · ring
  have e4 : ∀ r, Real.exp (-c * r) * φ r = Real.exp (-(c * a)) * m r := fun r => by
    change Real.exp (-c * r) * (Real.exp (c * (r - a)) * m r) = _
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  simp only [e3, e4] at i1 e2
  have hsub : uIcc α β ⊆ uIcc a T := by rw [uIcc_of_le hαβ.le, uIcc_of_le haT]; exact Icc_subset_Icc hα hβ
  have iD : IntervalIntegrable D volume α β := hD.mono_set hsub
  have i2 : IntervalIntegrable (fun r => D r - c * m r) volume α β := by
    have := i1.const_mul (Real.exp (c * a))
    refine this.congr fun r _ => ?_
    beta_reduce
    rw [← mul_assoc, ← Real.exp_add]; simp
  have i3 : IntervalIntegrable m volume α β := by
    have := (iD.sub i2).const_mul c⁻¹
    refine this.congr fun r _ => ?_
    field_simp
    ring
  rw [intervalIntegral.integral_const_mul, ← mul_sub] at e2
  have e5 : m β - m α = ∫ r in α..β, (D r - c * m r) := mul_left_cancel₀ (Real.exp_pos _).ne' e2
  rw [intervalIntegral.integral_sub iD (i3.const_mul c), intervalIntegral.integral_const_mul] at e5
  have part : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ T → (∫ r in x..y, D r) ≤ K := fun {x y} hx hxy hy =>
    (intervalIntegral.integral_mono_interval hx hxy hy (Eventually.of_forall hD0) hD).trans hK
  have b1 : m α ≤ 1 + K := by
    rw [hm α ⟨hα, hαβ.le.trans hβ⟩]
    refine add_le_add (Real.exp_le_one_iff.mpr (by nlinarith)) ?_
    have iDα : IntervalIntegrable D volume a α := hD.mono_set (by rw [uIcc_of_le hα, uIcc_of_le haT]; exact Icc_subset_Icc le_rfl (hαβ.le.trans hβ))
    refine (intervalIntegral.integral_mono_on hα (iDα.continuousOn_mul (by fun_prop)) iDα fun r hr => ?_).trans (part le_rfl hα (hαβ.le.trans hβ))
    refine mul_le_of_le_one_left (hD0 r) (Real.exp_le_one_iff.mpr ?_)
    nlinarith [hr.2]
  have b2 : 0 ≤ m β := by
    rw [hm β ⟨hα.trans hαβ.le, hβ⟩]
    have : 0 ≤ ∫ r in a..β, Real.exp (-(c * (β - r))) * D r :=
      intervalIntegral.integral_nonneg (hα.trans hαβ.le) fun r _ => mul_nonneg (Real.exp_pos _).le (hD0 r)
    have := Real.exp_pos (-(c * (β - a)))
    linarith
  have b3 := part hα hαβ.le hβ
  refine small_value hαβ i3 ?_
  rw [le_div_iff₀ hc]
  linarith

/-- A continuous function with a damped growth is small after some time. -/
lemma damped_small {u : ℝ → ℝ} {s t c E U : ℝ} (hc : 0 < c) (hE : 0 < E) (hst : s ≤ t) (hu : ContinuousOn u (Icc s t))
    (h : ∀ x ∈ Icc s t, ∀ y ∈ Icc x t, u y - u x ≤ ∫ r in x..y, (E - c * u r)) (hU : u s ≤ U) (hL : U ≤ E * (t - s)) : u t ≤ 2 * E / c := by
  by_contra hcon
  push Not at hcon
  have hK : 0 < 2 * E / c := by positivity
  have step : ∀ x ∈ Icc s t, (∀ r ∈ Ioc x t, 2 * E / c < u r) → u t ≤ u x - E * (t - x) := by
    intro x hx hr
    have h1 := h x hx t ⟨hx.2, le_rfl⟩
    have iu : IntervalIntegrable u volume x t := (hu.mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable
    have h2 : ∫ r in x..t, (E - c * u r) ≤ ∫ _r in x..t, -E := by
      refine intervalIntegral.integral_mono_ae_restrict hx.2 (intervalIntegrable_const.sub (iu.const_mul c)) intervalIntegrable_const ?_
      have hz : ∀ᵐ r ∂(volume.restrict (Icc x t)), r ∈ Ioc x t := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [hz] with r hr'
      have := hr r hr'
      rw [div_lt_iff₀ hc] at this
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    nlinarith
  by_cases hS : ∃ r ∈ Icc s t, u r ≤ 2 * E / c
  · set S : Set ℝ := {r ∈ Icc s t | u r ≤ 2 * E / c} with hSd
    have hcl : IsClosed S := by
      have := hu.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 2 * E / c))
      exact this
    have hne : S.Nonempty := by obtain ⟨r, h1, h2⟩ := hS; exact ⟨r, h1, h2⟩
    have hbdd : BddAbove S := ⟨t, fun r hr => hr.1.2⟩
    have hmem := hcl.csSup_mem hne hbdd
    have h3 := step (sSup S) hmem.1 fun r hr => by
      by_contra hle
      push Not at hle
      have : r ∈ S := ⟨⟨hmem.1.1.trans hr.1.le, hr.2⟩, hle⟩
      exact absurd (le_csSup hbdd this) (not_le.mpr hr.1)
    have h4 : 0 ≤ E * (t - sSup S) := mul_nonneg hE.le (sub_nonneg.mpr hmem.1.2)
    linarith [hmem.2]
  · push Not at hS
    have := step s ⟨le_rfl, hst⟩ fun r hr => hS r ⟨hr.1.le, hr.2⟩
    linarith

/-- A quantity that is halved in each step, up to an error. -/
lemma halved {P : ℝ → ℝ → Prop} {L D A s t : ℝ} (hL : 0 ≤ L) (hP : ∀ r x y, x ≤ y → P r x → P r y) (h0 : ∀ r ∈ Icc s t, P r A)
    (hstep : ∀ x ∈ Icc s t, ∀ A' : ℝ, 0 ≤ A' → A' ≤ A + 2 * D → (∀ r ∈ Icc x t, P r A') → ∀ r ∈ Icc (x + L) t, P r (A' / 2 + D)) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (n : ℕ) : ∀ r ∈ Icc (s + n * L) t, P r (A * (1 / 2) ^ n + 2 * D) := by
  induction n with
  | zero => intro r hr; simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hr ⊢; exact hP _ _ _ (by linarith) (h0 r hr)
  | succ n ih =>
    intro r hr
    have hq : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hq1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    push_cast at hr
    have hnL : 0 ≤ (n : ℝ) * L := by positivity
    have := hstep (s + n * L) ⟨by linarith, by linarith [hr.1, hr.2]⟩ (A * (1 / 2) ^ n + 2 * D) (by positivity) (by nlinarith) ih r
      ⟨by linarith [hr.1], hr.2⟩
    refine hP _ _ _ (le_of_eq ?_) this
    rw [pow_succ]; ring

end DiffusionWaves.GF
