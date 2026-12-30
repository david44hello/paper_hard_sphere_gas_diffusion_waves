-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.CitedAveraging

public import GasFollowsEuler.Steps.CitedCarleman

public import GasFollowsEuler.Steps.CitedGainLoss

public import GasFollowsEuler.Steps.CitedMaxwellians

public import GasFollowsEuler.Steps.CitedRegularity

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The published theorems on the collision operator and on velocity averaging that the proofs use are themselves proved, so the main theorems
need no hypothesis of this kind. -/
theorem cited : CitedInputs where
  carleman := carleman_representation
  gainLoss := gain_loss carleman_representation
  gainRegularity := gain_regularity
  maxwellians := boltzmann_equation_solutions
  averaging := velocity_averaging

end DiffusionWaves
