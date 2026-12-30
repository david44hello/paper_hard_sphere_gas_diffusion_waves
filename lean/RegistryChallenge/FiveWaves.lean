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

@[expose] public section
set_option autoImplicit false

/-! The five numbers and the five diffusion waves of Theorem 1.3. -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The five numbers `m_+, m_-, m_S, m_2, m_3`: the integrals of `f₀ - M` with the weights `v₁ ± (c_*/5) |v|²`, `(|v|² - 5)/2`, `v₂`, `v₃`, where `c_* = (5/3)^{1/2}`. -/
noncomputable def fiveMasses (f₀ : Phase → ℝ) (i : Fin 5) : ℝ :=
  ∫ z : Phase, (match i with
    | 0 => z.2 0 + Real.sqrt (5 / 3) / 5 * ‖z.2‖ ^ 2
    | 1 => z.2 0 - Real.sqrt (5 / 3) / 5 * ‖z.2‖ ^ 2
    | 2 => (‖z.2‖ ^ 2 - 5) / 2
    | 3 => z.2 1
    | 4 => z.2 2) * (f₀ z - eqGas 1 0 1 z)

/-- The sum `f^*` of the five diffusion waves: two sound waves, a wave of heat and two shear waves. -/
noncomputable def fiveWaves (V : FluidPar) (m : Fin 5 → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  stdGas z.2 * (1 / 2 * (z.2 0 + ‖z.2‖ ^ 2 / (3 * Real.sqrt (5 / 3))) * soundWave (5 / 3) V.D (m 0) t (z.1 - Real.sqrt (5 / 3) * t) +
    1 / 2 * (z.2 0 - ‖z.2‖ ^ 2 / (3 * Real.sqrt (5 / 3))) * soundWave (5 / 3) V.D (m 1) t (z.1 + Real.sqrt (5 / 3) * t) +
    1 / 5 * (‖z.2‖ ^ 2 - 5) * heatWave V.α (m 2) t z.1 + z.2 1 * heatWave V.μ₂ (m 3) t z.1 + z.2 2 * heatWave V.μ₂ (m 4) t z.1)

end DiffusionWaves
