-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradient

public import DiffusionWaves.Fluid.StageMixedAuxA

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

theorem stage_mixed_rate (B : StageSetup P C₀) (w : Bool) :
    B.Uniform (B.ProductRate .mixed w) := by
  exact product_rate B .mixed w (fun _ hD => mixed_rate P B.one hD)

end StageWork

end

end DiffusionWaves
