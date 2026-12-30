-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxI

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

variable {P : FluidPar} {C₀ : ℝ}

/-- An estimate with one constant gives the uniform statement. -/
lemma product_rate (B : StageSetup P C₀) (j : StageKind) (w : Bool)
    (h : ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : StageSlab P C₀, C₀ * I.n ≤ 1 / 2 →
      I.Waves D → I.SpaceIntegrable → ∀ t ∈ I.times, ∀ w : Bool,
        DifferentiableAt ℝ (I.K j w) t ∧
        |deriv (I.K j w) t - I.leading j w t| ≤ C * I.cost t) :
    B.Uniform (B.ProductRate j w) := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  obtain ⟨C, hC, hc⟩ := h D hD
  have hC₀ : 0 < C₀ := by linarith [B.one]
  unfold StageSetup.Uniform
  filter_upwards [hw, stage_budget B, eventually_ge_atTop C₀, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (|B.coeff j w| * C)] with L hW hb hL hL₀ hLC
  intro I hn hs t ht
  have hsmall : C₀ * I.n ≤ 1 / 2 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
    have h₂ := mul_le_mul_of_nonneg_right hL I.n_pos.le
    have h₃ := mul_nonneg hL₀.le I.n_pos.le
    nlinarith only [h₁, h₂, h₃]
  obtain ⟨h₁, h₂⟩ := hc I hsmall (hW I hn hs) (hb I hn hs).1 t ht w
  refine ⟨h₁, ?_⟩
  have hcost : 0 ≤ I.cost t := by
    have he : 0 ≤ I.e t := integral_nonneg (fun y => I.point_err_nonneg t y)
    exact add_nonneg he (mul_nonneg (I.k_nonneg t) (add_nonneg (I.Y_nonneg t) I.X_nonneg))
  calc
    _ ≤ |B.coeff j w| * (C * I.cost t) := mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    _ = |B.coeff j w| * C * I.cost t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hLC hcost

end StageWork

end DiffusionWaves
