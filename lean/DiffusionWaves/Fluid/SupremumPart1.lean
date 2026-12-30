-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

noncomputable def supScale (x m δ : ℝ) : ℝ :=
  x + (δ ^ (1 / 2 : ℝ) + m) * m

noncomputable def supError (L a m B : ℝ) : ℝ :=
  L + a * m + B / (a ^ 20 * m ^ 18)

structure ScalarMode where
  c : ℝ
  d : ℝ
  v : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  k : ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  Q : ℝ → ℝ → ℝ
  E : ℝ → ℝ → ℝ
  f : ℝ → ℝ → ℝ

/-- The corrected unknown is `z - ∂y k`. -/
def ScalarBalance (W : ScalarMode) (r s : ℝ) : Prop :=
  ∀ t ∈ Icc r s, ∀ y,
    DifferentiableAt ℝ (W.G t) y ∧
    dt W.z t y + W.c * dy W.z t y = dy W.G t y + W.f t y ∧
    W.G t y =
      W.d * dy W.z t y + dt W.k t y + W.c * dy W.k t y -
        W.d * dy (dy W.k) t y + W.Q t y + W.E t y

structure ScalarSize (W : ScalarMode) (r s M L A : ℝ) : Prop where
  smooth_z : ∀ t ∈ Icc r s, ∀ y,
    ContDiffAt ℝ 2 (Function.uncurry W.z) (t, y)
  smooth_k : ∀ t ∈ Icc r s, ∀ y,
    ContDiffAt ℝ 2 (Function.uncurry W.k) (t, y)
  cont_E : ContinuousOn (Function.uncurry W.E) (Icc r s ×ˢ univ)
  cont_Q : ContinuousOn (Function.uncurry W.Q) (Icc r s ×ˢ univ)
  cont_f : ContinuousOn (Function.uncurry W.f) (Icc r s ×ˢ univ)
  bounded : ∃ D : ℝ, ∀ t ∈ Icc r s, ∀ y, |W.z t y| ≤ D
  trace : ∀ t ∈ Icc r s, ∀ y,
    |W.z t y - W.v t y| + |dy W.z t y| + |dy W.k t y| ≤ A * L
  initial : ∀ y, |W.v r y| ≤ A * L
  quadratic : ∀ t ∈ Icc r s, ∀ y, |W.Q t y| ≤ A * M ^ 2
  energy :
    (∫⁻ p in Icc r s ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (W.E p.1 p.2 ^ 2)) ≤ ENNReal.ofReal (A * L ^ 2)
  source_slice : ∀ t ∈ Icc r s,
    (∫⁻ y, ENNReal.ofReal |W.f t y|) ≤ ENNReal.ofReal (A * M * L)
  source_total :
    (∫⁻ p in Icc r s ×ˢ (univ : Set ℝ),
      ENNReal.ofReal |W.f p.1 p.2|) ≤ ENNReal.ofReal (A * L / M)

def ScalarStart (W : ScalarMode) (r s B : ℝ) : Prop :=
  (∀ t ∈ Icc r s, ∀ y, W.Q t y = 0) ∨
    (∀ t ∈ Icc r s,
      Integrable (fun y => W.v t y ^ 20) volume ∧
      (∫ y, W.v t y ^ 20) ≤ B)

end SupWork

end DiffusionWaves
