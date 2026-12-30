-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart2

public import DiffusionWaves.Fluid.StageGradientAuxJ

public import DiffusionWaves.Fluid.StageGradientAuxK

public import DiffusionWaves.Fluid.Meetings

public import DiffusionWaves.Fluid.Supremum

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

theorem stage_gradient_rate (B : StageSetup P C₀) (w : Bool) :
    B.Uniform (B.ProductRate .grad w) := by
  exact product_rate B .grad w (fun _ hD => grad_rate P B.one hD)

end StageWork

end

end DiffusionWaves
