-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxI

public import DiffusionWaves.Fluid.StageGradientAuxD

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

/-- The rate of the product of both waves with the entropy. -/
lemma mixed_rate (P : FluidPar) {C₀ D : ℝ} (hC : 1 ≤ C₀) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : StageSlab P C₀, C₀ * I.n ≤ 1 / 2 → I.Waves D → I.SpaceIntegrable →
      ∀ t ∈ I.times, ∀ w : Bool, DifferentiableAt ℝ (I.K .mixed w) t ∧
        |deriv (I.K .mixed w) t - I.leading .mixed w t| ≤ C * I.cost t := by
  have hC₀ : 0 ≤ C₀ := by linarith
  obtain ⟨M, -, hdat⟩ := StageSlab.exists_dat P hC hD
  obtain ⟨A, hA, ha⟩ := Dat.mixRem_small (M := M)
  refine ⟨A * (1 + ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19)), by positivity, ?_⟩
  intro I hn hw hi t ht w
  obtain ⟨K, htK, hK⟩ := I.exists_good hC₀ hn ht
  have hs := hK.2.1 htK
  have zz := I.spB_zz hK htK
  have sW := I.spB_weight hK htK w zz.bd
  have sg := I.spB_reg hK htK (reg_heat P)
  have r₁₉ := I.sp_r19 hK htK w
  have r₁₈ := I.sp_r18 hK htK w
  have sm := I.sp_wave hK htK (!w)
  have sS : Sp (I.F.S t) (dy I.F.S t) := I.sp_tame hK htK I.h.solves.tame_S 0
  have su : Sp (dy I.F.u t) (dy (dy I.F.u) t) := I.sp_tame hK htK I.h.solves.tame_u 1
  have nS : Nice K I.F.S (dt I.F.S) := hK.2.2.2 _ I.h.solves.tame_S 0
  have bA : ∀ s : ℝ, Sp (fun y => (19 * I.wave w t y ^ 18 * I.wave (!w) t y +
        s * I.wave w t y ^ 19) * I.F.S t y)
      (fun y => (342 * I.wave w t y ^ 17 * dy (I.wave w) t y * I.wave (!w) t y +
        19 * I.wave w t y ^ 18 * dy (I.wave (!w)) t y +
        s * (19 * I.wave w t y ^ 18 * dy (I.wave w) t y)) * I.F.S t y +
        (19 * I.wave w t y ^ 18 * I.wave (!w) t y + s * I.wave w t y ^ 19) * dy I.F.S t y) :=
    fun s => ((((r₁₈.smul 19).mul sm).add (r₁₉.smul s)).mul sS).congr
      (fun y => by ring) (fun y => by ring)
  have bC : Sp (fun y => I.wave w t y ^ 19 * I.wave (!w) t y)
      (fun y => 19 * I.wave w t y ^ 18 * dy (I.wave w) t y * I.wave (!w) t y +
        I.wave w t y ^ 19 * dy (I.wave (!w)) t y) := r₁₉.mul sm
  have F₁ : Zer _ := flux_zero r₁₉ (sm.mul sS) sW
  have F₂ : Zer _ := flux_zero r₁₉ (sm.mul su) sW
  have F₃ : Zer _ := flux_zero (I.sp_Ju hK htK) (bA 1) sW
  have F₄ : Zer _ := flux_zero (I.sp_JS hK htK) (bA (-1)) (sg.mul sW)
  have F₅ : Zer _ := flux_zero (I.sp_JS hK htK) bC sW
  have hG := (((F₁.smul (-(stageSign w * Real.sqrt P.γ))).add
    (F₂.smul (-(stageSign w * Real.sqrt P.γ * P.α)))).add F₃).add (F₄.smul (stageSign w)) |>.add F₅
  have hL : Integrable (fun y => I.wave w t y ^ 19 * dy (I.wave (!w)) t y *
      I.F.S t y * I.weight w t y) volume := by
    have h := (r₁₉.env.mul sm.envd).integrable_mul (sS.env.mulb sW.bd) (mem_univ (0 : ℝ))
    refine h.congr (Eventually.of_forall fun y => ?_)
    ring
  refine I.rate_finish hC₀ hD hw hi ht hA .mixed w
    (I.K_time hK htK w ((I.wave_nice hK (!w)).mul nS)) hL
    (c := stageSign w * (2 * Real.sqrt P.γ)) rfl hG ?_
  intro y
  obtain ⟨v, ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩,
    ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩, hE⟩ := hdat I hn hw K hK t htK ht w y
  have h₂ : v.al * dy (dy I.F.u) t y = v.Sty - v.Sy := by
    rw [c₃, b₃, b₂, meet_st_space I.h.solves hs y]
    ring
  have id := v.mix_identity (dy (meetJu P I.F) t y) (dy (meetEntropyFlux P I.F) t y)
    (dy (dy I.F.u) t y) h₂
  unfold Dat.mixA Dat.mixA' at id
  rw [a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₄, b₅, b₆, b₇, b₈, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈] at id
  have e₁ := I.wave_equation w hs y
  have e₂ := I.wave_equation (!w) hs y
  rw [StageSlab.sign_not] at e₂
  refine le_trans (le_of_eq (congrArg abs ?_)) ((ha v).trans (mul_le_mul_of_nonneg_left hE hA))
  rw [e₁, e₂, I.entropy_time hs y]
  linear_combination id

end StageWork

end DiffusionWaves
