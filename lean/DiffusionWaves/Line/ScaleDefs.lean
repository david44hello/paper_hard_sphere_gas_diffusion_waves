-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

public import GasFollowsEuler.Interface

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The change of the units that gives the Maxwellian the density one and the temperature one. -/
noncomputable def rescale (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  ρ⁻¹ * θ ^ (3 / 2 : ℝ) * f (ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) * t) (ρ⁻¹ * z.1, θ ^ (1 / 2 : ℝ) • z.2)

/-- The same change of the units for a function of `(x, v)`. -/
noncomputable def rescale₀ (ρ θ : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ :=
  ρ⁻¹ * θ ^ (3 / 2 : ℝ) * g (ρ⁻¹ * z.1, θ ^ (1 / 2 : ℝ) • z.2)

end DiffusionWaves
