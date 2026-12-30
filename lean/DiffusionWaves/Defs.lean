-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The gas in equilibrium: at every point `x` it is the Maxwellian `M` with the density `ρ`, the mean velocity `U` and the
temperature `θ`. -/
noncomputable def eqGas (ρ : ℝ) (U : Vec3) (θ : ℝ) (z : Phase) : ℝ := maxwellian ρ U θ z.2

end DiffusionWaves
