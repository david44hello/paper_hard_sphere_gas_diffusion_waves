-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasLateSizeAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The bounds of `gas_late` for a gas whose distance to `M` is of the order `t^{-1/2}`: then the fluid and the function `J_*` have the size `t^{-1/2}` too. -/
theorem gas_late_size (H : CitedInputs) {p P h : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) {V : FluidPar} (hV : IsGasPar V) :
    ∃ ts ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ T₁ ≥ ts, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h → ∀ T ≥ T₁, ∃ Jst : ℝ → ℝ → ℝ, LateFlow V C T (gasFlow V ts f) Jst ∧
        ∀ A ≥ (1 : ℝ), (∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A * t ^ (-(1 / 2) : ℝ))) →
          ∀ t ≥ T, ∀ y, (gasFlow V ts f).absU t y + Jst t y ≤ C * A * t ^ (-(1 / 2) : ℝ) :=
  FB.GL.gas_late_size_main H hp hP hh hV

end DiffusionWaves
