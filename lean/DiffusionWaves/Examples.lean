-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

public import GasFollowsEuler.Steps.Mirror

import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

/-!
# An example

A layer without gas, `-1 ≤ x ≤ 1`, in a gas that is a Maxwellian everywhere else. This datum satisfies the hypotheses of the theorems on
the line and above the wall, and its mass differs from the one of the Maxwellian.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

end DiffusionWaves
