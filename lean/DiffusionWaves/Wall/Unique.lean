-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

import DiffusionWaves.Wall.UniqueAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler WallUniq

open scoped ENNReal Topology

/-- **Uniqueness** above the wall. -/
theorem wall_unique {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {α T : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g f₀) :
    ∀ t ∈ Icc 0 T, f t =ᵐ[volume.restrict aboveMirror] g t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨W₁, hW₁⟩ := hf.bounded T ⟨hT, le_rfl⟩
  obtain ⟨W₂, hW₂⟩ := hg.bounded T ⟨hT, le_rfl⟩
  obtain ⟨M, hM, hM₁, hM₂⟩ : ∃ M : ℝ, 0 ≤ M ∧ W₁ ≤ M ∧ W₂ ≤ M :=
    ⟨max 0 (max W₁ W₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hfb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal M := fun s hs =>
    (hW₁ s hs).trans (ENNReal.ofReal_le_ofReal hM₁)
  have hgb : ∀ s ∈ Icc 0 T, mirrorNorm p (g s) ≤ ENNReal.ofReal M := fun s hs =>
    (hW₂ s hs).trans (ENNReal.ofReal_le_ofReal hM₂)
  have hF := cut_measurable hf.meas
  have hG := cut_measurable hg.meas
  have hFb : ∀ s ∈ Icc 0 T, phaseNorm p (cut f s) ≤ ENNReal.ofReal M := fun s hs => cut_norm hM (hfb s hs)
  have hGb : ∀ s ∈ Icc 0 T, phaseNorm p (cut g s) ≤ ENNReal.ofReal M := fun s hs => cut_norm hM (hgb s hs)
  obtain ⟨A, hA, hAe⟩ := emit_finite hρ hθ
  have hC := uC_nonneg (p := p) hM hA
  have hI2 : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 2)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  -- the bound for each radius
  have hbound : ∀ r : ℝ, 1 ≤ r → uX r (cut f) (cut g) t ≤
      (2 * M * Real.pi * uTail p r) * T * Real.exp (uC p M A * (t - 0)) := by
    intro r hr
    have hpi := Real.pi_pos
    have htail := uTail_nonneg p r
    refine uniq_gronwall (B := (r * Real.pi) * (2 * M * ∫ v : Vec3, ang v ^ (-(p - 2)))) hT (by positivity) hC
      (by positivity) (uX_measurable r hF hG) (fun s hs => ?_) (fun s hs => ?_) t ht
    · exact (uX_integrable (r := r) hp hM hr hF hG (hFb s hs) (hGb s hs)).2
    · exact wall_X_le hp hM hr hρ hθ hα hA hAe hf hg hfb hgb hs
  -- the weight increases with the radius
  have hX1 := uX_integrable (r := 1) (s := t) hp hM le_rfl hF hG (hFb t ht) (hGb t ht)
  have hmono : ∀ r : ℝ, 1 ≤ r → uX 1 (cut f) (cut g) t ≤ uX r (cut f) (cut g) t := by
    intro r hr
    refine integral_mono hX1.1 (uX_integrable hp hM hr hF hG (hFb t ht) (hGb t ht)).1 fun z => ?_
    exact mul_le_mul_of_nonneg_right (uW_mono hr z.1) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hlim : Tendsto (fun n : ℕ => (2 * M * Real.pi * uTail p n) * T * Real.exp (uC p M A * (t - 0)))
      atTop (𝓝 0) := by
    have h := (((uTail_tendsto hp).const_mul (2 * M * Real.pi)).mul_const T).mul_const
      (Real.exp (uC p M A * (t - 0)))
    simpa using h
  have hzero : uX 1 (cut f) (cut g) t = 0 := by
    refine le_antisymm (ge_of_tendsto hlim ?_) hX1.2.1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (hmono n hn').trans (hbound n hn')
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun z : Phase => mul_nonneg (uW_pos 1 z.1).le
      (mul_nonneg (sq_nonneg (ang z.2)) (abs_nonneg (cut f t z - cut g t z)))) hX1.1).mp hzero
  refine (ae_restrict_iff' above_meas).2 ?_
  filter_upwards [hae] with z hz hz0
  have h1 : uW 1 z.1 ≠ 0 := (uW_pos 1 z.1).ne'
  have h2 : ang z.2 ^ 2 ≠ 0 := (pow_pos (ang_pos z.2) 2).ne'
  have h3 := (mul_eq_zero.mp hz).resolve_left h1
  have h4 := sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2))
  rw [show z = (z.1, z.2) from rfl, cut_pos hz0, cut_pos hz0] at h4
  exact h4

end DiffusionWaves
