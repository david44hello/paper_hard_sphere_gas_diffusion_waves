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
public import RegistryChallenge.Excess
public import RegistryChallenge.FiveWaves

@[expose] public section
set_option autoImplicit false

/-! The half line above a wall: reflection of the velocity, the norm and the relative entropy. -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The reflection `𝖱 v = (-v₁, v₂, v₃)`. -/
noncomputable def mirrorV (v : Vec3) : Vec3 := v - (2 * v 0) • e1

/-- The half space `x > 0`. -/
def aboveMirror : Set Phase := {z | 0 < z.1}

/-- `‖·‖_p` for functions on `x > 0`. -/
noncomputable def mirrorNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) (volume.restrict aboveMirror)

/-- The relative entropy on the half line `x > 0`. -/
noncomputable def mirrorEnt (f g : Phase → ℝ) : ℝ≥0∞ := ∫⁻ z in aboveMirror, ENNReal.ofReal (relDensity (f z) (g z))

end GasFollowsEuler
