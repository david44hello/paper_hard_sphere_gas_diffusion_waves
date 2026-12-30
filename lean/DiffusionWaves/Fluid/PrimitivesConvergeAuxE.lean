-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxB

public import DiffusionWaves.Fluid.WaveMass

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

/-- The step of the heat equation that moves with the speed `b`. -/
noncomputable def step (D b t y : ℝ) : ℝ := errE ((y - b * t) / Real.sqrt (4 * D * t))

/-- The derivative of the step. -/
noncomputable def stepK (D b t y : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 2) : ℝ) * Real.exp (-((y - b * t) / Real.sqrt (4 * D * t)) ^ 2) /
    Real.sqrt (4 * D * t)

lemma step_y {D b t : ℝ} (y : ℝ) : HasDerivAt (step D b t) (stepK D b t y) y := by
  have h := (errE_hasDerivAt ((y - b * t) / Real.sqrt (4 * D * t))).comp y
    (((hasDerivAt_id' y).sub_const (b * t)).div_const (Real.sqrt (4 * D * t)))
  have he : stepK D b t y = Real.pi ^ (-(1 / 2) : ℝ) *
      Real.exp (-((y - b * t) / Real.sqrt (4 * D * t)) ^ 2) * (1 / Real.sqrt (4 * D * t)) := by
    unfold stepK
    ring
  rw [he]
  exact h

lemma step_yy {D b t : ℝ} (hD : 0 < D) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (stepK D b t) (-((y - b * t) / (2 * D * t)) * stepK D b t y) y := by
  have hs : 0 < 4 * D * t := by positivity
  have h₁ := ((hasDerivAt_id' y).sub_const (b * t)).div_const (Real.sqrt (4 * D * t))
  have h := (((h₁.pow 2).neg.exp).const_mul (Real.pi ^ (-(1 / 2) : ℝ))).div_const (Real.sqrt (4 * D * t))
  have h₂ := Real.sq_sqrt hs.le
  have h₃ : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 hs
  refine h.congr_deriv ?_
  unfold stepK
  generalize Real.sqrt (4 * D * t) = r at h₂ h₃ ⊢
  have h₄ : 2 * D * t = r ^ 2 / 2 := by rw [h₂]; ring
  rw [h₄]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.neg_apply, Pi.pow_apply]
  field_simp

lemma step_t {D b t : ℝ} (hD : 0 < D) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun r => step D b r y) (-(b + (y - b * t) / (2 * t)) * stepK D b t y) t := by
  have hs : 0 < 4 * D * t := by positivity
  have h₀ : HasDerivAt (fun r : ℝ => 4 * D * r) (4 * D) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * D)
  have h₁ : HasDerivAt (fun r : ℝ => y - b * r) (-b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_sub y
  have h₃ : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 hs
  have h := (errE_hasDerivAt ((y - b * t) / Real.sqrt (4 * D * t))).comp t
    (h₁.div (h₀.sqrt hs.ne') h₃.ne')
  have h₂ := Real.sq_sqrt hs.le
  refine h.congr_deriv ?_
  unfold stepK
  generalize Real.sqrt (4 * D * t) = r at h₂ h₃ ⊢
  have h₄ : 4 * D = r ^ 2 / t := by rw [h₂]; field_simp
  rw [h₄]
  field_simp
  ring

lemma stepK_bound {D b T t : ℝ} (hD : 0 < D) (hT : 0 < T) (ht : T ≤ t) (y : ℝ) :
    0 ≤ stepK D b t y ∧ stepK D b t y ≤ 1 / Real.sqrt (4 * D * T) := by
  have hs : 0 < 4 * D * T := by positivity
  have hm : Real.sqrt (4 * D * T) ≤ Real.sqrt (4 * D * t) := Real.sqrt_le_sqrt (by gcongr)
  have h₃ : 0 < Real.sqrt (4 * D * T) := Real.sqrt_pos.2 hs
  have hp : Real.pi ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hp₀ : 0 ≤ Real.pi ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg Real.pi_pos.le _
  have he : Real.exp (-((y - b * t) / Real.sqrt (4 * D * t)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  unfold stepK
  refine ⟨by positivity, div_le_div₀ zero_le_one ?_ h₃ hm⟩
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul hp he (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- The mean value of the step does not depend on the time. -/
lemma step_dual {D b T t x : ℝ} {ψ : ℝ → ℝ → ℝ} (hD : 0 < D) (hT : 0 < T) (htt : T < t)
    (hψ : BackDensity D b T t x (fun _ _ => 0) ψ) :
    (∫ y, ψ t y * step D b t y) = ∫ y, ψ T y * step D b T y := by
  have pos : ∀ s ∈ Icc T t, 0 < s := fun s hs => hT.trans_le hs.1
  let R := 1 / Real.sqrt (4 * D * T)
  have hR : 0 ≤ R := by unfold R; positivity
  let Qt := fun s y => -(b + (y - b * s) / (2 * s)) * stepK D b s y
  let Qyy := fun s y => -((y - b * s) / (2 * D * s)) * stepK D b s y
  have hz : ∀ s ∈ Icc T t, ∀ y,
      psdDual D b (fun _ _ => 0) ψ Qt (stepK D b) Qyy (fun _ _ => 0) (fun _ _ => 0) s y = 0 := by
    intro s hs y
    have := pos s hs
    have h : -(b + (y - b * s) / (2 * s)) * stepK D b s y + (b + 0) * stepK D b s y -
        D * (-((y - b * s) / (2 * D * s)) * stepK D b s y) - 0 = 0 := by
      field_simp
      ring
    simp only [psdDual, Qt, Qyy]
    rw [h]
    ring
  have h0 : lsqInt T t (fun _ _ => 0) := ⟨fun _ _ => integrable_zero _ _ _, by simp⟩
  obtain ⟨hi, hv⟩ := psd_int_congr h0 hz
  have cy : ∀ s, 0 < s → Continuous (stepK D b s) := fun s hs =>
    continuous_iff_continuousAt.mpr fun y => (step_yy hD hs y).continuousAt
  have hc : ContinuousOn (Function.uncurry (step D b)) (Icc T t ×ˢ univ) := by
    have cE : Continuous errE := continuous_iff_continuousAt.mpr fun z => (errE_hasDerivAt z).continuousAt
    refine cE.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro z hz'
    have := pos z.1 hz'.1
    positivity
  have h := psd_duality (N := 1) (M := (|b| + (1 + |b| * t) / (2 * T)) * R + R) htt hψ
    contDiffOn_const (fun s _ y => by simp) ⟨0, fun s _ y => by simp [dy]⟩ hc
    (fun s hs y => by
      change |step D b s y| ≤ 1
      unfold step
      rw [abs_of_nonneg (errE_nonneg _)]
      exact errE_le_one _)
    (fun s hs y => step_t hD (pos s (Ioo_subset_Icc_self hs)) y)
    (fun s hs y => step_y y)
    (fun s hs y => step_yy hD (pos s (Ioo_subset_Icc_self hs)) y)
    (fun s hs y => hasDerivAt_const y (0 : ℝ))
    (fun s hs => by
      have := cy s (pos s (Ioo_subset_Icc_self hs))
      change Continuous fun y => -(b + (y - b * s) / (2 * s)) * stepK D b s y
      fun_prop)
    (fun s hs y => by
      have hs' := Ioo_subset_Icc_self hs
      have hs₀ := pos s hs'
      have ht₀ := hT.trans htt
      obtain ⟨k₀, k₁⟩ := stepK_bound (b := b) hD hT hs'.1 y
      have hbt : 0 ≤ |b| * t := by positivity
      have e₁ : |y - b * s| ≤ (1 + |b| * t) * (1 + |y|) := by
        have h₁ : |y - b * s| ≤ |y| + |b| * s := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos hs₀]
        have h₂ : |b| * s ≤ |b| * t := mul_le_mul_of_nonneg_left hs'.2 (abs_nonneg _)
        nlinarith [abs_nonneg y, mul_nonneg hbt (abs_nonneg y)]
      have e₂ : |(y - b * s) / (2 * s)| ≤ (1 + |b| * t) * (1 + |y|) / (2 * T) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
        exact div_le_div₀ (by positivity) e₁ (by positivity) (by linarith [hs'.1])
      have e₃ : |(-(b + (y - b * s) / (2 * s)))| ≤ (|b| + (1 + |b| * t) / (2 * T)) * (1 + |y|) := by
        rw [abs_neg]
        refine (abs_add_le _ _).trans ?_
        have h₁ : (1 + |b| * t) * (1 + |y|) / (2 * T) = (1 + |b| * t) / (2 * T) * (1 + |y|) := by ring
        rw [h₁] at e₂
        nlinarith [mul_nonneg (abs_nonneg b) (abs_nonneg y)]
      change |-(b + (y - b * s) / (2 * s)) * stepK D b s y| ≤ _
      rw [abs_mul, abs_of_nonneg k₀]
      have h₂ := mul_le_mul e₃ k₁ k₀ (by positivity)
      have h₃ : 0 ≤ R * (1 + |y|) := by positivity
      change _ ≤ (|b| + (1 + |b| * t) / (2 * T)) * (1 + |y|) * R at h₂
      linarith)
    (fun s hs y => by
      obtain ⟨k₀, k₁⟩ := stepK_bound (b := b) hD hT (Ioo_subset_Icc_self hs).1 y
      have ht₀ := hT.trans htt
      rw [abs_of_nonneg k₀]
      have h₃ : 0 ≤ (|b| + (1 + |b| * t) / (2 * T)) * R := by positivity
      change _ ≤ R at k₁
      linarith)
    (fun s hs y => by
      have ht₀ := hT.trans htt
      rw [abs_zero]
      positivity) hi
  rw [hv] at h
  have h₁ : lsqVal T t (fun _ _ => 0) = 0 := by simp [lsqVal]
  rw [h₁] at h
  linarith

/-- For late times the step differs little from its mean value at an earlier time. -/
theorem step_small {D : ℝ} (hD : 0 < D) (b : ℝ) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x : ℝ, ∀ ψ : ℝ → ℝ → ℝ,
      BackDensity D b a t x (fun _ _ => 0) ψ →
        Integrable (fun y => ψ a y * step D b a y) ∧
          |step D b t x - ∫ y, ψ a y * step D b a y| ≤ ε := by
  obtain ⟨κ, hκ, hheat⟩ := psd_heat_mean
  intro ε hε
  have hlim : Tendsto (fun a : ℝ => 1 / Real.sqrt (4 * D * a) * κ) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun a : ℝ => Real.sqrt (4 * D * a)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    have h₂ := (tendsto_inv_atTop_zero.comp h₁).mul_const κ
    simpa only [Function.comp_def, zero_mul, one_div] using h₂
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (ge_mem_nhds hε)] with a ha hsm
  intro t ht x ψ hψ
  have haa : a ∈ Icc a t := ⟨le_rfl, ht.le⟩
  have cs : ∀ s, Continuous (step D b s) := fun s =>
    continuous_iff_continuousAt.mpr fun y => (step_y y).continuousAt
  refine ⟨?_, ?_⟩
  · have h := (hψ.mass a haa).1
    refine h.mono' (h.aestronglyMeasurable.mul (cs a).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hψ.pos a haa y)]
    refine mul_le_of_le_one_right (hψ.pos a haa y).le ?_
    unfold step
    rw [abs_of_nonneg (errE_nonneg _)]
    exact errE_le_one _
  · rw [← step_dual hD ha ht hψ, hψ.final, abs_sub_comm]
    have hm := hψ.mass t ⟨ht.le, le_rfl⟩
    rw [hψ.final] at hm
    have h := hheat x (1 / Real.sqrt (4 * D * a)) 0 (step D b t x) (step D b t) (cs t) (fun y => by
      rw [add_zero]
      exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := step D b t) (f' := stepK D b t) (fun z _ => (step_y z).hasDerivWithinAt)
        (fun z _ => by
          obtain ⟨k₀, k₁⟩ := stepK_bound (b := b) hD ha ht.le z
          rw [Real.norm_eq_abs, abs_of_nonneg k₀]
          exact k₁) (mem_univ x) (mem_univ y)) hm
    linarith

end PConv

end DiffusionWaves
