-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.ViscosityDefs

public import DiffusionWaves.Kinetic.Defs

public import GasFollowsEuler.Steps.LinInverse

public import DiffusionWaves.Kinetic.GasParTools

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- These constants exist and are positive. -/
theorem exists_gasPar (H : CitedInputs) : ∃ V : FluidPar, IsGasPar V := by
  obtain ⟨χ₂, h₂⟩ := LinInv.solution H (m := 3) (by norm_num) (src_zeta₂ (by norm_num)) orth_zeta₂
  obtain ⟨-, χ₄, -, h₄⟩ := exists_linSolutions H (m := 3) (by norm_num)
  have p2 := (weakSol_of h₂).pos H ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, by simp [zeta₂]⟩
  have p4 := (weakSol_of h₄).pos H ⟨EuclideanSpace.single 0 1, by simp [zeta₄]; norm_num⟩
  exact ⟨⟨5 / 3, 4 / 3 * ∫ v, stdGas v * zeta₂ v * χ₂ v, ∫ v, stdGas v * zeta₂ v * χ₂ v, 2 / 5 * ∫ v, stdGas v * zeta₄ v * χ₄ v,
    by norm_num, by positivity, p2, by positivity⟩, rfl, ⟨χ₂, h₂, rfl⟩, rfl, ⟨χ₄, h₄, rfl⟩⟩

end DiffusionWaves
