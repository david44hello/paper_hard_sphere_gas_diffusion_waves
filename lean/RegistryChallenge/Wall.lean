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
public import RegistryChallenge.HalfLine

@[expose] public section
set_option autoImplicit false

/-! Maxwell's boundary condition, and solutions above a wall. -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `∫_{v₁ < 0} |v₁| g dv`, the flux of the particles that hit the wall `x = 0`. -/
noncomputable def hitFlux (g : Vec3 → ℝ) : ℝ := ∫ v in {v : Vec3 | v 0 < 0}, |v 0| * g v

/-- `j_M = ∫_{v₁ > 0} v₁ M dv`. -/
noncomputable def wallFlux (ρ θ : ℝ) : ℝ := ∫ v in {v : Vec3 | 0 < v 0}, v 0 * maxwellian ρ 0 θ v

/-- A solution above a wall of Maxwell's type at `x = 0`, which has the temperature `θ` and the velocity of the Maxwellian `M`, for the
times in `I ⊆ [0, ∞)`. The gas fills `x > 0`. Along almost every free path, as long as it is above the wall, the solution is the integral
of its derivative `Q(f, f)`. So `f t (0, v)` is the limit along the path that ends or begins at the wall. The wall reflects the part
`1 - α` as a mirror and emits the part `α` with the distribution of `M`. -/
structure IsWallSolution (p α ρ θ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ f t z
  bounded : ∀ T ∈ I, ∃ W : ℝ, ∀ t ∈ Icc 0 T, mirrorNorm p (f t) ≤ ENNReal.ofReal W
  init : f 0 =ᵐ[volume.restrict aboveMirror] f₀
  mild : ∀ᵐ z : Phase ∂volume, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0) →
    0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + t * z.2 0 →
      IntervalIntegrable (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) volume s t ∧
      f t (z.1 + t * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) + ∫ r in s..t, Q (fun w => f r (z.1 + r * z.2 0, w)) z.2
  wall : ∀ᵐ t : ℝ ∂volume, t ∈ I → 0 < t → ∀ᵐ v : Vec3 ∂volume, 0 < v 0 →
    f t (0, v) = (1 - α) * f t (0, mirrorV v) + α * (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux (fun w => f t (0, w))

end DiffusionWaves
