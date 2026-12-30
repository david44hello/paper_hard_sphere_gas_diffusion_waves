-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxSol
public import DiffusionWaves.Kinetic.SplittingAuxBoot
public import DiffusionWaves.Kinetic.SplittingAuxEnt
public import DiffusionWaves.Kinetic.SplittingAuxSq

@[expose] public section

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The source `s = M^{-1/2} 𝒜 d₁` in the equation of the smooth part. -/
noncomputable def src (φ : ℝ → ℝ) (B : ℝ) (d₁ : STV → ℝ) (t x : ℝ) (v : Vec3) : ℝ := (sM v)⁻¹ * cvR φ (opR (kS B) d₁) (t, x, v)

end DiffusionWaves.SplitAux
