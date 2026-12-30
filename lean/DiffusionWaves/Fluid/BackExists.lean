-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

import DiffusionWaves.Fluid.BackExistsAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The density exists for a smooth `β` whose derivatives are bounded. -/
theorem exists_backDensity {Ds bs T t y₀ : ℝ} (hD : 0 < Ds) (hT : T < t) {β : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIT : Icc T t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    (hb : ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |(dt^[m] (dy^[j] β)) s y| ≤ B) : ∃ ψ, BackDensity Ds bs T t y₀ β ψ :=
  BackExists.exists_density hD hT hI hIT hβ hb

end DiffusionWaves
