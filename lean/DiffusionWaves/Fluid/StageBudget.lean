-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart1

public import DiffusionWaves.Fluid.StageBudgetAux

public import DiffusionWaves.Fluid.StageBudgetAuxF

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

theorem stage_budget (B : StageSetup P C₀) :
    B.Uniform StageBudget := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  have hC : 0 ≤ C₀ := by linarith [B.one]
  unfold StageSetup.Uniform
  filter_upwards [hw, stage_budget_continuity B, stage_remainder_integral B,
    eventually_ge_atTop B.Cs, eventually_ge_atTop C₀,
    eventually_gt_atTop (0 : ℝ)] with L hW hc hm hL hLC hL₀
  intro I hn hs
  have hsmall : C₀ * I.n ≤ 1 / 2 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
    have h₂ := mul_le_mul_of_nonneg_right hLC I.n_pos.le
    have h₃ := mul_nonneg hL₀.le I.n_pos.le
    nlinarith only [h₁, h₂, h₃]
  obtain ⟨hc₁, hc₂⟩ := hc I hn hs
  refine ⟨I.space_integrable hC hsmall hD (hW I hn hs),
    stage_k_primitive I hC hsmall (B.smooth I hn) hL hc₁, ?_⟩
  exact stage_primitive_of_bound I (g := I.m) le_rfl hc₂ I.m_nonneg
    (fun _ _ => rfl) (hm I hn hs)

end StageWork

end

end DiffusionWaves
