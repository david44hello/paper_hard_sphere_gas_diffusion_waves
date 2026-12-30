-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Linear
public import RegistryChallenge.Equilibrium

@[expose] public section
set_option autoImplicit false

/-! The constants of a viscous fluid that conducts heat. -/

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The adiabatic exponent, the two viscosities and the heat conduction. -/
structure FluidPar where
  γ : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  α : ℝ
  one_lt_γ : 1 < γ
  μ₁_pos : 0 < μ₁
  μ₂_pos : 0 < μ₂
  α_pos : 0 < α

end DiffusionWaves
