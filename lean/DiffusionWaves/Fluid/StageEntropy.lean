-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart5

public import DiffusionWaves.Fluid.StageEntropyAuxF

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

theorem stage_entropy_rate (B : StageSetup P C₀) :
    B.Uniform B.EnergyRate := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  obtain ⟨C, hC, hc⟩ := half_rate B B.one hD
  have hC₀ : 0 < C₀ := by linarith [B.one]
  have hρ := B.ρ_pos
  have hA := B.A_pos
  unfold StageSetup.Uniform
  filter_upwards [hw, stage_budget B, eventually_ge_atTop C₀, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (4 * D / B.ρ), eventually_ge_atTop (B.A * (2 * C))]
    with L hW hb hL hL₀ hLD hLC
  intro I hn hs t ht
  have hn₀ := I.n_pos
  have h₁ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
  have h₂ := mul_nonneg hL₀.le hn₀.le
  have hsmall : C₀ * I.n ≤ 1 / 2 := by
    have h₃ := mul_le_mul_of_nonneg_right hL hn₀.le
    nlinarith only [h₁, h₂, h₃]
  have hnear : D * I.n ≤ B.ρ / 4 := by
    have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp hLD) hn₀.le
    have h₄ := mul_le_mul_of_nonneg_left h₁ hρ.le
    have h₅ := mul_nonneg hρ.le h₂
    nlinarith only [h₃, h₄, h₅]
  have hsp := (hb I hn hs).1
  obtain ⟨K, htK, hK, hin⟩ := I.exists_near hC₀.le hsmall (hW I hn hs)
    (by positivity : 0 < B.ρ / 4) hnear ht
  have hi : I.Inside B K := fun s hs' w y => (hin s hs' w y).trans (by linarith only [hρ])
  obtain ⟨p₁, p₂⟩ := hc I hsmall (hW I hn hs) hsp K hK hi t htK ht true
  obtain ⟨m₁, m₂⟩ := hc I hsmall (hW I hn hs) hsp K hK hi t htK ht false
  have hd := d_le B (B.smooth I hn) hsp hK htK ht
  have hder := ((p₁.hasDerivAt.add m₁.hasDerivAt).const_mul B.A).congr_of_eventuallyEq
    (energy_split B hK hi htK)
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  have hcost : 0 ≤ I.cost t := by
    have he : 0 ≤ I.e t := integral_nonneg (fun y => I.point_err_nonneg t y)
    exact add_nonneg he (mul_nonneg (I.k_nonneg t) (add_nonneg (I.Y_nonneg t) I.X_nonneg))
  have hsum := mul_le_mul_of_nonneg_left (add_le_add p₂ m₂) hA.le
  have hL' := mul_le_mul_of_nonneg_right hLC hcost
  have hsrc : B.source I t = B.A *
      ((stageSign true * (20 * Real.sqrt P.γ * (1 / P.cp) / 2) *
          (I.reflection true t + I.selfTerm true t) -
        380 * (P.μ₁ / 2 - (P.γ - 1) * P.α / 2) * I.cross true t) +
      (stageSign false * (20 * Real.sqrt P.γ * (1 / P.cp) / 2) *
          (I.reflection false t + I.selfTerm false t) -
        380 * (P.μ₁ / 2 - (P.γ - 1) * P.α / 2) * I.cross false t)) := by
    have e : 20 * Real.sqrt P.γ / (2 * P.cp) = 20 * Real.sqrt P.γ * (1 / P.cp) / 2 := by
      rw [mul_comm 2 P.cp, ← div_div]
      ring
    unfold StageSetup.source
    rw [e]
    simp only [stageSign, if_true, Bool.false_eq_true, if_false]
    ring
  rw [hsrc]
  linarith only [hd, hsum, hL']

end StageWork

end

end DiffusionWaves
