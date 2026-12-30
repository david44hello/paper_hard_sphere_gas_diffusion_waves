-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.ScaleDefs

public import DiffusionWaves.Defs

public import GasFollowsEuler.Interface

public import DiffusionWaves.Line.ScaleGas

public import DiffusionWaves.Line.ScaleSolution

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The norms before and after the change of the units are equivalent. -/
theorem phaseNorm_rescale {p ρ θ : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ C ≥ (1 : ℝ), ∀ g : Phase → ℝ, phaseNorm p (rescale₀ ρ θ g) ≤ ENNReal.ofReal C * phaseNorm p g ∧
      phaseNorm p g ≤ ENNReal.ofReal C * phaseNorm p (rescale₀ ρ θ g) := by
  have hs : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hk : 0 < ρ⁻¹ * θ ^ (3 / 2 : ℝ) := mul_pos (inv_pos.2 hρ) (Real.rpow_pos_of_pos hθ _)
  set A := ρ⁻¹ * θ ^ (3 / 2 : ℝ) * max 1 (θ ^ (1 / 2 : ℝ))⁻¹ ^ p with hA
  set B := (ρ⁻¹ * θ ^ (3 / 2 : ℝ))⁻¹ * max 1 ((θ ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ p with hB
  refine ⟨max 1 (max A B), le_max_left _ _, fun g => ⟨?_, ?_⟩⟩
  · refine (phaseNorm_scale_le hp (inv_pos.2 hρ) hs hk.le g).trans ?_
    gcongr
    exact (le_max_left A B).trans (le_max_right _ _)
  · have h := phaseNorm_scale_le hp hρ (inv_pos.2 hs) (inv_pos.2 hk).le (rescale₀ ρ θ g)
    have hg : (fun z : Phase => (ρ⁻¹ * θ ^ (3 / 2 : ℝ))⁻¹ * rescale₀ ρ θ g (ρ * z.1, (θ ^ (1 / 2 : ℝ))⁻¹ • z.2)) = g := by
      ext z
      simp only [rescale₀]
      rw [inv_mul_cancel_left₀ hk.ne', inv_mul_cancel_left₀ hρ.ne', smul_inv_smul₀ hs.ne']
    rw [hg] at h
    refine h.trans ?_
    gcongr
    exact (le_max_right A B).trans (le_max_right _ _)

end DiffusionWaves
