-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart5

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

/- The dissipation of the small terms has the coefficient `2` in the gradients and at most `2 ^ 22 + 1` in the reaction. -/

lemma total_diss_eq (v : StagePoint) :
    v.total.diss = 2 * ((v.p ^ 9 * v.dp) ^ 2 + (v.m ^ 9 * v.dm) ^ 2) +
      v.z ^ 2 * (4 * v.r ^ 20 + (v.p ^ 20 + v.m ^ 20)) := by
  simp only [StagePoint.total, StagePoint.termA, StagePoint.termB,
    StagePoint.termC, StagePoint.termC', StagePoint.termD, StagePoint.termD',
    StagePoint.termE, StagePoint.termF, StagePoint.termF', StagePoint.termG,
    StagePoint.termH, Charge.join, Charge.direct, Charge.product, Charge.multiple]
  ring

lemma total_diss_le (v : StagePoint) :
    v.total.diss ≤ 2 * ((v.p ^ 9 * v.dp) ^ 2 + (v.m ^ 9 * v.dm) ^ 2) +
      (2 ^ 22 + 1) * (v.z ^ 2 * (v.p ^ 20 + v.m ^ 20)) := by
  rw [total_diss_eq]
  have h := mul_le_mul_of_nonneg_left (stage_sum_pow v.p v.m) (sq_nonneg v.z)
  unfold StagePoint.r
  nlinarith only [h]

/- The new constant covers both coefficients, for every weight that is at least `exp (-Cs)`. -/

lemma A_covers (B : StageSetup P C₀) {w : ℝ} (hw : Real.exp (-B.Cs) ≤ w) :
    2 ≤ B.A * w * (20 * 19 * (P.μ₁ / 2 + (P.γ - 1) * P.α / 2)) ∧
      2 ^ 22 + 1 ≤ B.A * w * Real.sqrt P.γ := by
  have hμ := P.μ₁_pos
  have hi : P.μ₁⁻¹ * P.μ₁ = 1 := inv_mul_cancel₀ hμ.ne'
  have hi₀ := inv_pos.mpr hμ
  have hα := mul_pos (sub_pos.mpr P.one_lt_γ) P.α_pos
  have hs : 1 ≤ Real.sqrt P.γ := Real.one_le_sqrt.mpr P.one_lt_γ.le
  have hA : 2 ^ 23 + P.μ₁⁻¹ ≤ B.A * w := by
    calc
      _ = B.A * Real.exp (-B.Cs) := by
        unfold StageSetup.A
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw B.A_pos.le
  have h₀ : 0 ≤ B.A * w := by linarith only [hA, hi₀]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hA hμ.le
    have h₂ := mul_nonneg h₀ hα.le
    nlinarith only [h₁, h₂, hi, hμ]
  · have h₁ := mul_le_mul_of_nonneg_left hs h₀
    linarith only [h₁, hA, hi₀]

end StageWork

end

end DiffusionWaves
