-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Linear

@[expose] public section
set_option autoImplicit false

/-! The gas that is the same Maxwellian at every point. -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The gas in equilibrium: at every point `x` it is the Maxwellian `M` with the density `ρ`, the mean velocity `U` and the
temperature `θ`. -/
noncomputable def eqGas (ρ : ℝ) (U : Vec3) (θ : ℝ) (z : Phase) : ℝ := maxwellian ρ U θ z.2

end DiffusionWaves
