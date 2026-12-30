-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.ViscosityDefs

public import DiffusionWaves.Kinetic.Defs

public import GasFollowsEuler.Steps.LinInverse

public import DiffusionWaves.Kinetic.GasParExists

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- They are determined by the gas. -/
theorem gasPar_unique (H : CitedInputs) {V V' : FluidPar} (hV : IsGasPar V) (hV' : IsGasPar V') : V = V' := by
  obtain ⟨γ1, ⟨χ₂, h2, e2⟩, s1, ⟨χ₄, h4, e4⟩⟩ := hV
  obtain ⟨γ1', ⟨χ₂', h2', e2'⟩, s1', ⟨χ₄', h4', e4'⟩⟩ := hV'
  have u2 := (weakSol_of h2).unique H (weakSol_of h2')
  have u4 := (weakSol_of h4).unique H (weakSol_of h4')
  have k2 : V.μ₂ = V'.μ₂ := by rw [e2, e2', u2]
  cases V; cases V'
  simp only [FluidPar.mk.injEq] at *
  exact ⟨by rw [γ1, γ1'], by rw [s1, s1', k2], k2, by rw [e4, e4', u4]⟩

end DiffusionWaves
