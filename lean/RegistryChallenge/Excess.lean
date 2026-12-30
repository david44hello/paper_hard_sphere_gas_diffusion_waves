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
public import RegistryChallenge.Viscosity

@[expose] public section
set_option autoImplicit false

/-! The excess of mass, momentum and energy in intervals. -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The excess of mass, momentum and energy in every interval of `x` is at most `K₀`, the hypothesis (6.1). -/
def ExcessBound (K₀ : ℝ) (f₀ M : Phase → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ < x₂ → |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v))| ≤ K₀ ∧
    (∀ i : Fin 3, |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v)) * v i| ≤ K₀) ∧
    |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v)) * ‖v‖ ^ 2| ≤ K₀

end DiffusionWaves
