-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.Normalized

public import DiffusionWaves.Fluid.Quiet

public import DiffusionWaves.Kinetic.ViscosityDefs
public import DiffusionWaves.Kinetic.GasParExists
public import DiffusionWaves.Kinetic.GasParUnique
public import DiffusionWaves.Kinetic.GasParSymm

public import DiffusionWaves.Kinetic.GasLateAuxD

public import DiffusionWaves.Kinetic.GasLateAuxE

public import DiffusionWaves.Kinetic.GasLateAuxS

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Section 6.1:** for late times the fluid of the gas has the bounds of `LateFlow`. The time `ts` fixes the zero of the mass coordinate. -/
theorem gas_late (H : CitedInputs) {p P h : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) {V : FluidPar} (hV : IsGasPar V) :
    ∃ ts ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ T₁ ≥ ts, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        ∀ T ≥ T₁, ∃ Jst : ℝ → ℝ → ℝ, LateFlow V C T (gasFlow V ts f) Jst :=
  FB.GL.gas_late_main H hp hP hh hV

end DiffusionWaves
