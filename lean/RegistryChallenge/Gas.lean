-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions

@[expose] public section
set_option autoImplicit false

/-! The norm, the relative entropy and solutions on the line. -/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-- The unit vector in the direction of the `x`-axis. -/
noncomputable def e1 : Vec3 := stdBasis 0

/-- The density `ρ = ∫ g dv`. -/
noncomputable def dens (g : Vec3 → ℝ) : ℝ := ∫ v, g v

/-- The density `h[a|b] = a log (a / b) - a + b` of the relative entropy. -/
noncomputable def relDensity (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

/-- `Δφ = φ(v') + φ(w') - φ(v) - φ(w)`. -/
noncomputable def collDiff (φ : Vec3 → ℝ) (v w σ : Vec3) : ℝ :=
  φ (vPost v w σ) + φ (wPost v w σ) - φ v - φ w

/-- The phase space `ℝ × ℝ³` of a gas whose state depends on one space variable. -/
abbrev Phase := ℝ × Vec3

/-- `sup_x ‖g(x, ·)‖_p = ess sup ⟨v⟩^p |g(x, v)|`. -/
noncomputable def phaseNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume

/-- The relative entropy `H(f | g) = ∫∫ (f log (f / g) - f + g) dv dx`. Its integrand is not negative. -/
noncomputable def relEnt (f g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f z) (g z))

/-- `f` is a solution of `∂_t f + v₁ ∂_x f = ε⁻¹ Q(f, f)` for the times in `I`, with the datum `f₀` at the time `t₀`:
it is measurable and not negative, bounded in `‖·‖_p` on bounded time intervals, and along almost every free path
`(t, x + (t - t₀) v₁, v)` it is the integral of its derivative `ε⁻¹ Q(f, f)`. -/
structure IsSolution (ε p t₀ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ f t z
  bounded : ∀ T ∈ I, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume] f₀
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ I,
    IntervalIntegrable (fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2) volume t₀ t ∧
    f t (z.1 + (t - t₀) * z.2 0, z.2) =
      f t₀ z + ε⁻¹ * ∫ s in t₀..t, Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2

end GasFollowsEuler
