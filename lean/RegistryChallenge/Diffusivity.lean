-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Linear
public import RegistryChallenge.Equilibrium
public import RegistryChallenge.Parameters

@[expose] public section
set_option autoImplicit false

/-! The diffusivity of the sound waves. -/

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The coefficient `D = μ₁/2 + (γ-1) α/2` of the diffusion of the sound waves. -/
noncomputable def FluidPar.D (P : FluidPar) : ℝ := P.μ₁ / 2 + (P.γ - 1) * P.α / 2

end DiffusionWaves
