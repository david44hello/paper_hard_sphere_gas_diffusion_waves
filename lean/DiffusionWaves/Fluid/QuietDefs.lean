-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The fluid in a long time interval with a small amplitude, Lemma 6.9: `H = Λ ε⁻²`, and the bounds hold in `[t - H/2, t]`. -/
structure QuietFlow (P : FluidPar) (C T Λ ε t : ℝ) (F : Flow) : Prop where
  early : T ≤ t - Λ * ε ^ (-2 : ℝ)
  size : ∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t, ∀ y, F.absU s y ≤ C * ε ∧ F.absDU 1 s y ≤ C * ε ^ (3 / 2 : ℝ)
  first : ∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t, sq (F.absDU 1) s ≤ C * ε ^ 2 ∧
    sq (F.absDU 2) s + sq (F.absDU 3) s + sq (F.absDR 0) s ≤ C * ε ^ 4
  second : ∫ s in (t - Λ * ε ^ (-2 : ℝ) / 2)..t, (sq (F.absDU 3) s + sq (F.absDR 2) s) ≤ C * ε ^ 4
  third : ∫ s in (t - Λ * ε ^ (-2 : ℝ) / 2)..t, sq (F.absDR 1) s ≤ C * Λ ^ (1 / 2 : ℝ) * ε ^ 3

end DiffusionWaves
