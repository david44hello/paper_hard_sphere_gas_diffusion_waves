-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Linear
public import RegistryChallenge.Equilibrium
public import RegistryChallenge.Parameters
public import RegistryChallenge.Diffusivity
public import RegistryChallenge.Waves

@[expose] public section
set_option autoImplicit false

/-! The viscosity and the heat conduction of the hard-sphere gas. -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `ζ₂ = v₁ v₂`. -/
noncomputable def zeta₂ (v : Vec3) : ℝ := v 0 * v 1

/-- The constants of the gas: `γ = 5/3`, the viscosity `μ = ∫ M ζ₂ χ₂` and the heat conduction `κ = ∫ M ζ₄ χ₄`, where `𝓛_M χ₂ = ζ₂` and
`𝓛_M χ₄ = ζ₄` with `χ₂`, `χ₄` orthogonal to the null space, and `μ₁ = 4μ/3`, `μ₂ = μ`, `α = 2κ/5`. -/
structure IsGasPar (V : FluidPar) : Prop where
  γ_eq : V.γ = 5 / 3
  viscosity : ∃ χ₂ : Vec3 → ℝ, IsLinSolution 3 zeta₂ χ₂ ∧ V.μ₂ = ∫ v, stdGas v * zeta₂ v * χ₂ v
  shear : V.μ₁ = 4 / 3 * V.μ₂
  heat : ∃ χ₄ : Vec3 → ℝ, IsLinSolution 3 zeta₄ χ₄ ∧ V.α = 2 / 5 * ∫ v, stdGas v * zeta₄ v * χ₄ v

end DiffusionWaves
