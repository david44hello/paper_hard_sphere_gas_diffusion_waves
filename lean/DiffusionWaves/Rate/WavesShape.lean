-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The five waves as functions of `(t, x)`: two sound waves, the wave of heat and the two shear waves. -/
noncomputable def waveAt (V : FluidPar) (m : Fin 5 → ℝ) (i : Fin 5) (t x : ℝ) : ℝ :=
  match i with
  | 0 => soundWave (5 / 3) V.D (m 0) t (x - Real.sqrt (5 / 3) * t)
  | 1 => soundWave (5 / 3) V.D (m 1) t (x + Real.sqrt (5 / 3) * t)
  | 2 => heatWave V.α (m 2) t x
  | 3 => heatWave V.μ₂ (m 3) t x
  | 4 => heatWave V.μ₂ (m 4) t x

/-- The disturbance of the gas that belongs to five functions `a i` of `(t, x)`. -/
noncomputable def waveSum (a : Fin 5 → ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  stdGas z.2 * (1 / 2 * (z.2 0 + ‖z.2‖ ^ 2 / (3 * Real.sqrt (5 / 3))) * a 0 t z.1 + 1 / 2 * (z.2 0 - ‖z.2‖ ^ 2 / (3 * Real.sqrt (5 / 3))) * a 1 t z.1 +
    1 / 5 * (‖z.2‖ ^ 2 - 5) * a 2 t z.1 + z.2 1 * a 3 t z.1 + z.2 2 * a 4 t z.1)

theorem fiveWaves_eq (V : FluidPar) (m : Fin 5 → ℝ) : fiveWaves V m = waveSum (waveAt V m) := rfl

theorem FluidPar.D_pos (V : FluidPar) : 0 < V.D := by
  have h1 := V.μ₁_pos; have h2 := V.α_pos; have h3 := V.one_lt_γ
  have h4 := mul_pos (sub_pos.2 h3) h2
  unfold FluidPar.D; linarith

end DiffusionWaves
