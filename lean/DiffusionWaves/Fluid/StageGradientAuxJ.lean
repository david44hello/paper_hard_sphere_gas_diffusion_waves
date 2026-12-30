-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxI

public import DiffusionWaves.Fluid.StageGradientAuxC

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

/-- The rate of the product with the derivative of the other wave. -/
lemma grad_rate (P : FluidPar) {C₀ D : ℝ} (hC : 1 ≤ C₀) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : StageSlab P C₀, C₀ * I.n ≤ 1 / 2 → I.Waves D → I.SpaceIntegrable →
      ∀ t ∈ I.times, ∀ w : Bool, DifferentiableAt ℝ (I.K .grad w) t ∧
        |deriv (I.K .grad w) t - I.leading .grad w t| ≤ C * I.cost t := by
  have hC₀ : 0 ≤ C₀ := by linarith
  obtain ⟨M, -, hdat⟩ := StageSlab.exists_dat P hC hD
  obtain ⟨A, hA, ha⟩ := Dat.gradRem_small (M := M)
  refine ⟨A * (1 + ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19)), by positivity, ?_⟩
  intro I hn hw hi t ht w
  obtain ⟨K, htK, hK⟩ := I.exists_good hC₀ hn ht
  have hs := hK.2.1 htK
  have zz := I.spB_zz hK htK
  have sW := I.spB_weight hK htK w zz.bd
  have sg := I.spB_reg hK htK (reg_heat P)
  have r₁₉ := I.sp_r19 hK htK w
  have r₁₈ := I.sp_r18 hK htK w
  have sr := I.sp_wave_dy hK htK w
  have sm := I.sp_wave_dy hK htK (!w)
  have b₁ : Sp (fun y => 19 * I.wave w t y ^ 18 * (dy (I.wave (!w)) t y - dy (I.wave w) t y))
      (fun y => 342 * I.wave w t y ^ 17 * dy (I.wave w) t y *
        (dy (I.wave (!w)) t y - dy (I.wave w) t y) +
        19 * I.wave w t y ^ 18 * (I.waveYY (!w) t y - I.waveYY w t y)) :=
    ((r₁₈.smul 19).mul (sm.add (sr.smul (-1)))).congr (fun y => by ring) (fun y => by ring)
  have b₂ : Sp (fun y => 19 * I.wave w t y ^ 18 * (dy (I.wave (!w)) t y + dy (I.wave w) t y))
      (fun y => 342 * I.wave w t y ^ 17 * dy (I.wave w) t y *
        (dy (I.wave (!w)) t y + dy (I.wave w) t y) +
        19 * I.wave w t y ^ 18 * (I.waveYY (!w) t y + I.waveYY w t y)) :=
    ((r₁₈.smul 19).mul (sm.add sr)).congr (fun y => by ring) (fun y => by ring)
  have F₁ : Zer _ := flux_zero r₁₉ (I.sp_wave_dt hK htK (!w)) sW
  have F₂ : Zer _ := flux_zero (I.sp_Ju hK htK) b₁ sW
  have F₃ : Zer _ := flux_zero (I.sp_Ju hK htK) r₁₉ (zz.mul sW)
  have F₄ : Zer _ := flux_zero (I.sp_JS hK htK) b₂ (sg.mul sW)
  have F₅ : Zer _ := flux_zero (I.sp_JS hK htK) r₁₉ (sg.mul (zz.mul sW))
  have hG := (((F₁.add F₂).add (F₃.smul (stageSign w))).add (F₄.smul (stageSign w))).add
    (F₅.smul (-1))
  have hL : Integrable (fun y => I.wave w t y ^ 18 * dy (I.wave w) t y *
      dy (I.wave (!w)) t y * I.weight w t y) volume := by
    have h := (r₁₈.mul (I.sp_wave_dy hK htK w)).env.integrable_mul
      (sm.env.mulb sW.bd) (mem_univ (0 : ℝ))
    refine h.congr (Eventually.of_forall fun y => ?_)
    ring
  refine I.rate_finish hC₀ hD hw hi ht hA .grad w
    (I.K_time hK htK w (I.wave_dy_nice hK (!w))) hL (c := -stageSign w * (38 * Real.sqrt P.γ))
    ?_ hG ?_
  · change -stageSign w * (38 * Real.sqrt P.γ) * I.cross w t = _
    congr 1
    unfold StageSlab.cross
    cases w
    · apply integral_congr_ae
      filter_upwards with y
      change I.F.rm P t y ^ 18 * dy (I.F.rp P) t y * dy (I.F.rm P) t y * _ =
        I.F.rm P t y ^ 18 * dy (I.F.rm P) t y * dy (I.F.rp P) t y * _
      ring
    · rfl
  · intro y
    obtain ⟨v, ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩,
      ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩, hE⟩ := hdat I hn hw K hK t htK ht w y
    have id := v.grad_identity (dy (meetJu P I.F) t y) (dy (meetEntropyFlux P I.F) t y)
      (dt (dy (I.wave (!w))) t y)
    rw [a₁, a₂, a₄, a₅, a₆, a₇, b₄, b₅, b₆, b₇, b₈, c₁, c₂, c₄, c₅, c₆, c₇, c₈, c₉] at id
    have e₁ := I.wave_equation w hs y
    have e₂ := I.wave_equation (!w) hs y
    rw [StageSlab.sign_not] at e₂
    refine le_trans (le_of_eq (congrArg abs ?_)) ((ha v).trans (mul_le_mul_of_nonneg_left hE hA))
    rw [e₁, e₂]
    linear_combination id

end StageWork

end DiffusionWaves
