-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.Normalized

public import DiffusionWaves.Fluid.Quiet

public import DiffusionWaves.Kinetic.ViscosityDefs
public import DiffusionWaves.Kinetic.GasParExists
public import DiffusionWaves.Kinetic.GasParUnique
public import DiffusionWaves.Kinetic.GasParSymm

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasQuietAuxE

public import DiffusionWaves.Kinetic.GasQuietAuxM

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Lemma 6.9:** a long time interval in which the distance to `M` is at most `2 ε`. -/
theorem gas_quiet (H : CitedInputs) {p P h ts : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hts : 1 ≤ ts) {V : FluidPar} (hV : IsGasPar V) :
    ∃ C ≥ (1 : ℝ), ∃ T₁ ≥ ts, ∀ Λ ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ T ≥ T₁, ∀ t : ℝ, T ≤ t - Λ * ε ^ (-2 : ℝ) → Λ * ε ^ (-2 : ℝ) ≤ t / 4 →
          (∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ)) t, phaseNorm p (fun z => f s z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (2 * ε)) →
            QuietFlow V C T Λ ε t (gasFlow V ts f) :=
  gas_quiet_main H hp hP hh hts hV

end DiffusionWaves
