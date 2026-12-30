-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupRate

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

structure FluxControl (W : ScalarMode) (F : Flow) (r s M K : ℝ) : Prop where
  smooth_z : ∀ t ∈ Icc r s, ∀ y,
    ContDiffAt ℝ 2 (Function.uncurry W.z) (t, y)
  smooth_k : ∀ t ∈ Icc r s, ∀ y,
    ContDiffAt ℝ 2 (Function.uncurry W.k) (t, y)
  cont_E : ContinuousOn (Function.uncurry W.E) (Icc r s ×ˢ univ)
  cont_Q : ContinuousOn (Function.uncurry W.Q) (Icc r s ×ˢ univ)
  cont_f : ContinuousOn (Function.uncurry W.f) (Icc r s ×ˢ univ)
  trace : ∀ t ∈ Icc r s, ∀ y,
    |W.z t y - W.v t y| + |dy W.z t y| + |dy W.k t y| ≤
      K * (F.absDU 1 t y + F.absU t y ^ 2)
  quadratic : ∀ t ∈ Icc r s, ∀ y, |W.Q t y| ≤ K * F.absU t y ^ 2
  flux : ∀ t ∈ Icc r s, ∀ y, W.E t y ^ 2 ≤ K * fluidRate F (M ^ 2) t y
  source : ∀ t ∈ Icc r s, ∀ y,
    |W.f t y| ≤ K * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2)

end SupWork

end DiffusionWaves
