-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxB

public import DiffusionWaves.Fluid.BackExistsAuxD

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

/-- The point with its time moved into the interval. -/
def backClamp (A : BackData) (p : BackPoint) : BackPoint :=
  (max A.T (min A.t p.1), p.2)

lemma backClamp_continuous (A : BackData) : Continuous (backClamp A) := by
  unfold backClamp
  fun_prop

lemma backClamp_mem (A : BackData) (p : BackPoint) : backClamp A p ∈ backStrip A :=
  ⟨⟨le_max_left _ _, max_le A.hT.le (min_le_left _ _)⟩, mem_univ _⟩

lemma backClamp_eq (A : BackData) {p : BackPoint} (hp : p ∈ backStrip A) :
    backClamp A p = p := by
  simp only [backClamp, min_eq_right hp.1.2, max_eq_right hp.1.1]

/-- The extension of a function by its values at the ends of the interval. -/
def backExt (A : BackData) (u : BackPoint → ℝ) (p : BackPoint) : ℝ := u (backClamp A p)

lemma backExt_eq (A : BackData) (u : BackPoint → ℝ) {p : BackPoint} (hp : p ∈ backStrip A) :
    backExt A u p = u p := by
  rw [backExt, backClamp_eq A hp]

lemma backExt_continuous {A : BackData} {u : BackPoint → ℝ} (hu : backNice A u) :
    Continuous (backExt A u) := by
  obtain ⟨M, hM⟩ := hu
  exact hM.cont.comp_continuous (backClamp_continuous A) (backClamp_mem A)

lemma backExt_bound {A : BackData} {u : BackPoint → ℝ} (hu : backNice A u) :
    ∃ M, ∀ p, |backExt A u p| ≤ M := by
  obtain ⟨M, hM⟩ := hu
  exact ⟨M * backTop A, fun p => hM.uniform _ (backClamp_mem A p)⟩

lemma backExt_hasDerivAt {A : BackData} {u : BackPoint → ℝ} (hd : backYD A u) (r y : ℝ) :
    HasDerivAt (fun x => backExt A u (r, x)) (backExt A (backY u) (r, y)) y :=
  (hd (backClamp A (r, y)) (backClamp_mem A _)).hasDerivAt

/-- The mean over the second Gaussian variable of the kernel. -/
lemma backEval_inner {A : BackData} {u : BackPoint → ℝ} (hu : backJet A 1 u)
    {s : ℝ} (hs : s ∈ Icc A.T A.t) (y η : ℝ) (hη : s + (A.δ * |η|) ^ 2 ≤ A.t) :
    ∫ x, backEval A u (s, y) (η, x) =
      A.δ ^ 2 * |η| * heatAv A.D (backExt A (backY u)) (A.δ * |η|)
        (s + (A.δ * |η|) ^ 2) y := by
  have hD := A.hD
  obtain ⟨M, hM⟩ := backExt_bound hu.1
  obtain ⟨M', hM'⟩ := backExt_bound (backJet_nice hu.2.2)
  have h := heatAv_parts hD (backExt_continuous hu.1)
    (backExt_continuous (backJet_nice hu.2.2)) hM hM' (backExt_hasDerivAt hu.2.1)
    (A.δ * |η|) (s + (A.δ * |η|) ^ 2) y
  have he : ∀ x, backEval A u (s, y) (η, x) = A.δ * (2 * A.D)⁻¹ *
      (x * gaussian A.D x * backExt A u (s + (A.δ * |η|) ^ 2, y + A.δ * |η| * x)) := by
    intro x
    have hmem : (s + (A.δ * |η|) ^ 2, y + A.δ * |η| * x) ∈ backStrip A :=
      ⟨⟨hs.1.trans (le_add_of_nonneg_right (sq_nonneg _)), hη⟩, mem_univ _⟩
    rw [backExt_eq A u hmem]
    have hη' : backTime A.δ (s, y).1 (η, x) ≤ A.t := hη
    unfold backEval backRaw
    rw [if_pos hη']
    simp only [backTime, backShift, gaussian]
    ring
  simp_rw [he]
  rw [integral_const_mul, h]
  field_simp

lemma backEval_inner_zero {A : BackData} {u : BackPoint → ℝ}
    {s : ℝ} (y η : ℝ) (hη : ¬ s + (A.δ * |η|) ^ 2 ≤ A.t) :
    ∫ x, backEval A u (s, y) (η, x) = 0 := by
  have he : ∀ x, backEval A u (s, y) (η, x) = 0 := by
    intro x
    have hη' : ¬ backTime A.δ (s, y).1 (η, x) ≤ A.t := hη
    unfold backEval backRaw
    rw [if_neg hη', zero_mul]
  simp_rw [he, integral_zero]

/-- The potential as an integral over the time. -/
lemma backOp_eq_time {A : BackData} {u : BackPoint → ℝ} (hu : backJet A 1 u)
    {s : ℝ} (hs : s ∈ Icc A.T A.t) (y : ℝ) :
    backOp A u (s, y) =
      ∫ r in s..A.t, heatAv A.D (backExt A (backY u)) (Real.sqrt (r - s)) r y := by
  have hδ := A.hδ
  have hu₀ := hu.1
  obtain ⟨M, hM⟩ := hu₀
  have hp : (s, y) ∈ backStrip A := ⟨hs, mem_univ _⟩
  obtain ⟨M', hM'⟩ := backExt_bound (backJet_nice hu.2.2)
  have hc := heatAv_continuous A.hD (backExt_continuous (backJet_nice hu.2.2)) hM'
  let Φ : ℝ → ℝ := fun r => heatAv A.D (backExt A (backY u)) (Real.sqrt (r - s)) r y
  have hΦ : Continuous Φ :=
    hc.comp (show Continuous (fun r : ℝ => (Real.sqrt (r - s), r, y)) by fun_prop)
  let G : ℝ → ℝ := fun η =>
    if s + (A.δ * η) ^ 2 ≤ A.t then A.δ ^ 2 * η * Φ (s + (A.δ * η) ^ 2) else 0
  have hinner : ∀ η : ℝ, (∫ x, backEval A u (s, y) (η, x)) = G |η| := by
    intro η
    by_cases h : s + (A.δ * |η|) ^ 2 ≤ A.t
    · simp only [G, if_pos h, Φ]
      rw [backEval_inner hu hs y η h, add_sub_cancel_left,
        Real.sqrt_sq (mul_nonneg hδ.le (abs_nonneg _))]
    · simp only [G, if_neg h]
      exact backEval_inner_zero y η h
  have hfub : backOp A u (s, y) = ∫ η, ∫ x, backEval A u (s, y) (η, x) := by
    have hi := backEval_integrable hM hp
    exact integral_prod _ hi
  rw [hfub]
  simp_rw [hinner]
  rw [integral_comp_abs (f := G)]
  let b := Real.sqrt (A.t - s) / A.δ
  have hts : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) hδ.le
  have hbe : (A.δ * b) ^ 2 = A.t - s := by
    unfold b
    rw [mul_div_cancel₀ _ hδ.ne', Real.sq_sqrt hts]
  have hiff : ∀ η : ℝ, 0 < η → (s + (A.δ * η) ^ 2 ≤ A.t ↔ η ≤ b) := by
    intro η hη
    have h₁ : s + (A.δ * η) ^ 2 ≤ A.t ↔ (A.δ * η) ^ 2 ≤ (A.δ * b) ^ 2 := by
      rw [hbe]
      constructor <;> intro h <;> linarith
    rw [h₁, sq_le_sq₀ (by positivity) (by positivity), mul_le_mul_iff_right₀ hδ]
  have hG : (∫ η in Ioi (0 : ℝ), G η) =
      ∫ η in Ioc 0 b, A.δ ^ 2 * η * Φ (s + (A.δ * η) ^ 2) := by
    have he : ∀ η ∈ Ioi (0 : ℝ), G η =
        (Iic b).indicator (fun η => A.δ ^ 2 * η * Φ (s + (A.δ * η) ^ 2)) η := by
      intro η hη
      by_cases h : η ≤ b
      · rw [indicator_of_mem (show η ∈ Iic b from h)]
        exact if_pos ((hiff η hη).mpr h)
      · rw [indicator_of_notMem (show η ∉ Iic b from h)]
        exact if_neg (fun h' => h ((hiff η hη).mp h'))
    rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic]
  rw [hG, ← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := b)
    (f := fun η => s + (A.δ * η) ^ 2) (f' := fun η => 2 * A.δ ^ 2 * η) (g := Φ)
    (fun η _ => by
      have h := ((((hasDerivAt_id' η).const_mul A.δ).pow 2).const_add s)
      refine HasDerivAt.congr_deriv (f := fun η => s + (A.δ * η) ^ 2) h ?_
      simp only [mul_one]
      ring)
    (by fun_prop) hΦ
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    hbe, add_sub_cancel] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro η _
  simp only [Function.comp_apply]
  ring

/-- The equation for the potential, integrated over the time. -/
lemma backOp_time {A : BackData} {u : BackPoint → ℝ} (hu : backJet A 3 u)
    {s : ℝ} (hs : s ∈ Icc A.T A.t) (y : ℝ) :
    backOp A u (s, y) = ∫ r in s..A.t,
      (backExt A (backY u) (r, y) + A.D * backExt A (backOp A (backY (backY u))) (r, y)) := by
  have hD := A.hD
  have hj₁ := hu.2.2
  have hj₂ := hj₁.2.2
  have hn₁ := backJet_nice hj₁
  have hn₂ := backJet_nice hj₂
  have hn₃ := backJet_nice hj₂.2.2
  obtain ⟨M₁, hM₁⟩ := backExt_bound hn₁
  obtain ⟨M₂, hM₂⟩ := backExt_bound hn₂
  obtain ⟨M₃, hM₃⟩ := backExt_bound hn₃
  have hc₁ := backExt_continuous hn₁
  have hc₂ := backExt_continuous hn₂
  have hc₃ := backExt_continuous hn₃
  let U := backExt A (backY (backY (backY u)))
  let K : ℝ → ℝ → ℝ := fun r z => heatAv A.D U (Real.sqrt (r - z)) r y
  have hK : Continuous (Function.uncurry K) :=
    (heatAv_continuous hD hc₃ hM₃).comp
      (show Continuous (fun p : ℝ × ℝ => (Real.sqrt (p.1 - p.2), p.1, y)) by fun_prop)
  have h₁ : ∀ r ∈ Icc s A.t,
      heatAv A.D (backExt A (backY u)) (Real.sqrt (r - s)) r y =
        backExt A (backY u) (r, y) + A.D * ∫ z in s..r, K r z := by
    intro r hr
    rw [heatAv_time hD hc₁ hc₂ hc₃ hM₁ hM₂ hM₃ (backExt_hasDerivAt hj₁.2.1)
      (backExt_hasDerivAt hj₂.2.1) (sub_nonneg.mpr hr.1) r y]
    have h := intervalIntegral.integral_comp_sub_left
      (fun z => heatAv A.D U (Real.sqrt z) r y) r (a := s) (b := r)
    rw [sub_self] at h
    rw [← h]
  have h₂ : ∀ z ∈ Icc s A.t, (∫ r in z..A.t, K r z) =
      backExt A (backOp A (backY (backY u))) (z, y) := by
    intro z hz
    have hz' : z ∈ Icc A.T A.t := ⟨hs.1.trans hz.1, hz.2⟩
    rw [backExt_eq A _ (show (z, y) ∈ backStrip A from ⟨hz', mem_univ _⟩),
      backOp_eq_time hj₂ hz' y]
  have hop : backNice A (backOp A (backY (backY u))) := by
    obtain ⟨M, hM⟩ := hn₂
    exact ⟨_, hM.op⟩
  have hcy : Continuous (fun r : ℝ => (r, y)) := by fun_prop
  have hi₁ : IntervalIntegrable (fun r => backExt A (backY u) (r, y)) volume s A.t :=
    (hc₁.comp hcy).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun r => A.D * backExt A (backOp A (backY (backY u))) (r, y))
      volume s A.t :=
    (((backExt_continuous hop).comp hcy).const_mul A.D).intervalIntegrable _ _
  have hKi : IntervalIntegrable (fun r => A.D * ∫ z in s..r, K r z) volume s A.t := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hK continuous_id
  rw [backOp_eq_time (backJet_drop (backJet_drop hu)) hs y]
  rw [intervalIntegral.integral_congr (g := fun r => backExt A (backY u) (r, y) +
    A.D * ∫ z in s..r, K r z) (by rw [uIcc_of_le hs.2]; exact h₁)]
  rw [intervalIntegral.integral_add hi₁ hKi, intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    triangle_swap hK hs.2]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.2]
  exact h₂

lemma backOp_hasDerivWithinAt {A : BackData} {u : BackPoint → ℝ} (hu : backJet A 3 u)
    {p : BackPoint} (hp : p ∈ backStrip A) :
    HasDerivWithinAt (fun s => backOp A u (s, p.2))
      (-(backY u p + A.D * backOp A (backY (backY u)) p)) (Icc A.T A.t) p.1 := by
  have hn₁ := backJet_nice hu.2.2
  have hop : backNice A (backOp A (backY (backY u))) := by
    obtain ⟨M, hM⟩ := backJet_nice hu.2.2.2.2
    exact ⟨_, hM.op⟩
  let Ψ : ℝ → ℝ := fun r => backExt A (backY u) (r, p.2) +
    A.D * backExt A (backOp A (backY (backY u))) (r, p.2)
  have hΨ : Continuous Ψ := by
    have h₁ := backExt_continuous hn₁
    have h₂ := backExt_continuous hop
    unfold Ψ
    fun_prop
  have hd : HasDerivAt (fun s => ∫ r in s..A.t, Ψ r) (-Ψ p.1) p.1 :=
    (intervalIntegral.integral_hasStrictDerivAt_left (hΨ.intervalIntegrable _ _)
      (hΨ.stronglyMeasurableAtFilter _ _) hΨ.continuousAt).hasDerivAt
  have hv : Ψ p.1 = backY u p + A.D * backOp A (backY (backY u)) p := by
    unfold Ψ
    rw [backExt_eq A _ hp, backExt_eq A _ hp]
  rw [← hv]
  exact hd.hasDerivWithinAt.congr (fun s hs => backOp_time hu hs p.2) (backOp_time hu hp.1 p.2)

end

end DiffusionWaves.BackExists
