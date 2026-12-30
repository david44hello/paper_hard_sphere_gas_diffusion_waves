-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Linear
public import RegistryChallenge.Equilibrium
public import RegistryChallenge.Parameters
public import RegistryChallenge.Diffusivity

@[expose] public section
set_option autoImplicit false

/-! The wave of heat and the sound wave. -/

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- `E(ζ) = π^{-1/2} ∫_{-∞}^ζ e^{-r²} dr`. -/
noncomputable def errE (ζ : ℝ) : ℝ := Real.pi ^ (-(1 / 2) : ℝ) * ∫ r in Iic ζ, Real.exp (-r ^ 2)

/-- The wave of heat with the mass `m`, that is `m` times the heat kernel of `∂_t z = κ ∂_x² z`. -/
noncomputable def heatWave (κ m t x : ℝ) : ℝ := m / Real.sqrt (4 * Real.pi * κ * t) * Real.exp (-x ^ 2 / (4 * κ * t))

/-- The sound wave with the mass `m`: it solves `∂_t z + (γ+1)/4 z ∂_x z = D ∂_x² z` and has the form `t^{-1/2} k(t^{-1/2} x)`. For `γ = 5/3` this is the function
(7.1) of the paper. -/
noncomputable def soundWave (γ D m t x : ℝ) : ℝ :=
  deriv (fun x' => -(8 * D / (γ + 1)) * Real.log (1 + (Real.exp (-(m * (γ + 1) / (8 * D))) - 1) * errE (x' / Real.sqrt (4 * D * t)))) x

end DiffusionWaves
