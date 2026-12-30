-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageEntropyAuxD

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork MeetWork.AcousticAux

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

namespace StageSlab

variable {I : StageSlab P C₀} {B : StageSetup P C₀}

/-- The derivative of the flux of the entropy in the space. -/
lemma at₂_flux (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    HasDerivAt (I.at₂ w B.ξ s)
      (soundf P (I.F.p' s y) * I.at₂ w (dt B.η) s y * (stageSign w * dy (I.wave w) s y) +
        -(soundf P (I.F.p' s y) * I.at₂ w (dy B.η) s y) *
          (stageSign w * dy (I.wave (!w)) s y)) y := by
  have hm := hi.mem hs w y
  have hc : P.chat (I.first w s y - I.second w s y) = soundf P (I.F.p' s y) := by
    have e : I.first w s y - I.second w s y = I.F.rp P s y - I.F.rm P s y := by
      cases w <;> simp [first, second, wave, stageSign] <;> ring
    have hp1 : I.F.p' s y + 1 = I.F.p s y := sub_add_cancel _ _
    unfold soundf
    rw [e, hp1]
    exact chat_invariants P I.F (I.h.solves.p_pos s (hK.2.1 hs) y)
  have e₁ : I.at₂ w (dt B.ξ) s y = P.chat (I.first w s y - I.second w s y) * I.at₂ w (dt B.η) s y :=
    B.entropy.flux_p _ hm.1 _ hm.2
  have e₂ : I.at₂ w (dy B.ξ) s y =
      -(P.chat (I.first w s y - I.second w s y) * I.at₂ w (dy B.η) s y) :=
    B.entropy.flux_m _ hm.1 _ hm.2
  refine (at₂_space hK hi w B.ξ_smooth hs y).congr_deriv ?_
  rw [e₁, e₂, hc]

/-- The first derivatives of the entropy as functions of the space. -/
lemma at₂_firsts (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {t : ℝ} (ht : t ∈ K) :
    Sp (I.at₂ w (dt B.η) t) (fun y =>
      I.at₂ w (dt (dt B.η)) t y * (stageSign w * dy (I.wave w) t y) +
        I.at₂ w (dt (dy B.η)) t y * (stageSign w * dy (I.wave (!w)) t y)) ∧
    Sp (I.at₂ w (dy B.η) t) (fun y =>
      I.at₂ w (dt (dy B.η)) t y * (stageSign w * dy (I.wave w) t y) +
        I.at₂ w (dy (dy B.η)) t y * (stageSign w * dy (I.wave (!w)) t y)) := by
  obtain ⟨N, hN, hb⟩ := B.exists_bound
  have h₁ := B.η_smooth.first B.box_open
  have h₂ := B.η_smooth.second B.box_open
  have w₁ := (I.wave_dy_nice hK w).env.smul (stageSign w)
  have w₂ := (I.wave_dy_nice hK (!w)).env.smul (stageSign w)
  have c₁ := at₂_bd hK hi w (h₁.first B.box_open) hN (fun a b ha hb' => (hb a b ha hb').2.2.1)
  have c₂ := at₂_bd hK hi w (h₂.first B.box_open) hN (fun a b ha hb' => (hb a b ha hb').2.2.2.1)
  have c₃ := at₂_bd hK hi w (h₂.second B.box_open) hN (fun a b ha hb' => (hb a b ha hb').2.2.2.2)
  have e₁ := at₂_env hK hi w h₁ (fun a b ha hb' => (hb a b ha hb').2.1.1)
  have e₂ := at₂_env hK hi w h₂ (fun a b ha hb' => (hb a b ha hb').2.1.2)
  refine ⟨⟨fun y => ?_, e₁.slice ht, ((Env.bmul c₁ w₁).add (Env.bmul c₂ w₂)).slice ht⟩,
    ⟨fun y => at₂_space hK hi w h₂ ht y, e₂.slice ht,
      ((Env.bmul c₂ w₁).add (Env.bmul c₃ w₂)).slice ht⟩⟩
  refine (at₂_space hK hi w h₁ ht y).congr_deriv ?_
  have e : I.at₂ w (dy (dt B.η)) t y = I.at₂ w (dt (dy B.η)) t y :=
    B.η_smooth.commute B.box_open (hi.mem ht w y)
  rw [e]

/-- The energy of one of the two waves. -/
noncomputable def half (I : StageSlab P C₀) (B : StageSetup P C₀) (w : Bool) (t : ℝ) : ℝ :=
  ∫ y, I.at₂ w B.η t y * I.weight w t y

lemma half_maj (hK : I.Good K) (hi : I.Inside B K) (w : Bool) : Maj K (I.at₂ w B.η) := by
  obtain ⟨N, hN, hb⟩ := B.exists_bound
  exact at₂_maj hK hi w B.η_smooth (fun a b ha hb' => (hb a b ha hb').1.1)

lemma half_time (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {t : ℝ} (ht : t ∈ K) :
    Integrable (fun y =>
      (I.at₂ w (dt B.η) t y * (stageSign w * dt (I.wave w) t y) +
        I.at₂ w (dy B.η) t y * (stageSign w * dt (I.wave (!w)) t y)) * I.weight w t y +
          I.at₂ w B.η t y * I.weightT w t y) volume ∧
    HasDerivAt (I.half B w) (∫ y,
      ((I.at₂ w (dt B.η) t y * (stageSign w * dt (I.wave w) t y) +
        I.at₂ w (dy B.η) t y * (stageSign w * dt (I.wave (!w)) t y)) * I.weight w t y +
          I.at₂ w B.η t y * I.weightT w t y)) t := by
  obtain ⟨N, hN, hb⟩ := B.exists_bound
  have e₁ := at₂_env hK hi w (B.η_smooth.first B.box_open)
    (fun a b ha hb' => (hb a b ha hb').2.1.1)
  have e₂ := at₂_env hK hi w (B.η_smooth.second B.box_open)
    (fun a b ha hb' => (hb a b ha hb').2.1.2)
  exact deriv_double hK.1 ht (half_maj hK hi w)
    ((e₁.maj_mul (first_nice hK w).envt).add (e₂.maj_mul (second_nice hK w).envt))
    (fun s hs y => at₂_time hK hi w B.η_smooth hs y) (I.weight_bd hK w) (I.weightT_bd hK w)
    (fun s hs y => I.weight_time hK w hs y)

/-- The flux of the entropy with the weight. -/
lemma flux_zer (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {t : ℝ} (ht : t ∈ K) :
    Zer (fun y => (soundf P (I.F.p' t y) * I.at₂ w (dt B.η) t y *
        (stageSign w * dy (I.wave w) t y) +
        -(soundf P (I.F.p' t y) * I.at₂ w (dy B.η) t y) *
          (stageSign w * dy (I.wave (!w)) t y)) * I.weight w t y +
      I.at₂ w B.ξ t y * (-(stageSign w * I.z t y ^ 2 * I.weight w t y))) := by
  obtain ⟨N, hN, hb⟩ := B.exists_bound
  have h₁ := at₂_maj hK hi w B.ξ_smooth (fun a b ha hb' => (hb a b ha hb').1.2)
  have hs := (I.spB_reg hK ht (reg_sound P)).bd
  obtain ⟨s₁, s₂⟩ := at₂_firsts hK hi w ht
  have w₁ := ((I.sp_wave hK ht w).smul (stageSign w)).envd
  have w₂ := ((I.sp_wave hK ht (!w)).smul (stageSign w)).envd
  have i₁ := (Env.bmul hs s₁.env).integrable_mul w₁ (mem_univ (0 : ℝ))
  have i₂ := ((Env.bmul hs s₂.env).smul (-1)).integrable_mul w₂ (mem_univ (0 : ℝ))
  have i : Integrable (fun y => soundf P (I.F.p' t y) * I.at₂ w (dt B.η) t y *
        (stageSign w * dy (I.wave w) t y) +
        -(soundf P (I.F.p' t y) * I.at₂ w (dy B.η) t y) *
          (stageSign w * dy (I.wave (!w)) t y)) volume := by
    refine (i₁.add i₂).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  exact flux_one (fun y => at₂_flux hK hi w ht y) (h₁.integrable ht) i
    (I.spB_weight hK ht w (I.spB_zz hK ht).bd)

/-- The dissipation of one of the two waves. -/
noncomputable def loss (I : StageSlab P C₀) (w : Bool) (t y : ℝ) : ℝ :=
  380 * (P.μ₁ / 2 + (P.γ - 1) * P.α / 2) *
    (I.wave w t y ^ 18 * dy (I.wave w) t y ^ 2 * I.weight w t y) +
  Real.sqrt P.γ * (I.wave w t y ^ 20 * I.z t y ^ 2 * I.weight w t y)

/-- The main terms are integrable. -/
lemma main_integrable (hK : I.Good K) (w : Bool) {t : ℝ} (ht : t ∈ K) :
    Integrable (I.loss w t) volume ∧
    Integrable (fun y => I.wave w t y ^ 18 * dy (I.F.rp P) t y *
      dy (I.F.rm P) t y * I.weight w t y) volume ∧
    Integrable (fun y => I.wave w t y ^ 19 * dy (I.wave (!w)) t y *
      I.F.S t y * I.weight w t y) volume ∧
    Integrable (fun y => I.wave w t y ^ 19 * dy (I.wave w) t y *
      I.F.S t y * I.weight w t y) volume := by
  have zz := I.spB_zz hK ht
  have sW := I.spB_weight hK ht w zz.bd
  have r₁₉ := I.sp_r19 hK ht w
  have r₁₈ := I.sp_r18 hK ht w
  have sr := I.sp_wave hK ht w
  have sm := I.sp_wave hK ht (!w)
  have sp := I.sp_wave hK ht true
  have sq := I.sp_wave hK ht false
  have sS : Sp (I.F.S t) (dy I.F.S t) := I.sp_tame hK ht I.h.solves.tame_S 0
  have h0 := mem_univ (0 : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ := ((r₁₈.env.mul sr.envd).integrable_mul (sr.envd.mulb sW.bd) h0).const_mul
      (380 * (P.μ₁ / 2 + (P.γ - 1) * P.α / 2))
    have h₂ := (r₁₉.env.integrable_mul (sr.env.mulb (zz.bd.mul sW.bd)) h0).const_mul
      (Real.sqrt P.γ)
    refine (h₁.add h₂).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, loss]
    ring
  · refine ((r₁₈.env.mul sp.envd).integrable_mul (sq.envd.mulb sW.bd) h0).congr
      (Eventually.of_forall fun y => ?_)
    change I.wave w t y ^ 18 * dy (I.F.rp P) t y * (dy (I.F.rm P) t y * I.weight w t y) = _
    ring
  · refine ((r₁₉.env.mul sm.envd).integrable_mul (sS.env.mulb sW.bd) h0).congr
      (Eventually.of_forall fun y => ?_)
    ring
  · refine ((r₁₉.env.mul sr.envd).integrable_mul (sS.env.mulb sW.bd) h0).congr
      (Eventually.of_forall fun y => ?_)
    ring

/-- From a pointwise estimate to an estimate of integrals. -/
lemma integral_finish (hC : 0 ≤ C₀) {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    (hi : I.SpaceIntegrable) {t : ℝ} (ht : t ∈ I.times) {C : ℝ} (hC' : 0 ≤ C) {F S G : ℝ → ℝ}
    (hF : Integrable F volume) (hS : Integrable S volume) (hG : Zer G)
    (hp : ∀ y, |F y - S y - G y| ≤ C * ((I.point t y).total.err +
      I.k t * ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20))) :
    |(∫ y, F y) - ∫ y, S y| ≤ C * (1 + ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19)) * I.cost t := by
  obtain ⟨x₁, x₂⟩ := I.extra_bound hC hD hw ht
  have he := (hi t ht).1
  have hk := I.k_nonneg t
  have hX := I.X_nonneg
  have hY := I.Y_nonneg t
  have h₁ := stage_integral_abs_bound ((he.add (x₁.const_mul (I.k t))).const_mul C) hp
  have e₁ : (∫ y, (F y - S y - G y)) = (∫ y, F y) - ∫ y, S y := by
    have hq : Integrable (fun y => F y - S y) volume := hF.sub hS
    rw [integral_sub hq hG.1, integral_sub hF hS, hG.2, sub_zero]
  rw [e₁] at h₁
  refine h₁.trans ?_
  have e₂ : (∫ y, C * ((I.point t y).total.err + I.k t *
      ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20))) =
      C * (I.e t + I.k t * ∫ y, ((I.point t y).r ^ 19 * I.F.absDU 1 t y +
        (I.point t y).r ^ 20)) := by
    rw [integral_const_mul]
    have h := integral_add he (x₁.const_mul (I.k t))
    rw [integral_const_mul] at h
    exact congrArg (C * ·) h
  refine (le_of_eq e₂).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC'
  have he₀ : 0 ≤ I.e t := integral_nonneg (fun y => I.point_err_nonneg t y)
  have h₂ := mul_le_mul_of_nonneg_left x₂ hk
  have h₃ : 0 ≤ I.k t * (I.Y t + I.X) := mul_nonneg hk (add_nonneg hY hX)
  have h₄ : 0 ≤ ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19) * I.e t := by positivity
  unfold cost
  linarith only [h₂, h₃, h₄]

/-- The integrals of the main terms. -/
lemma main_integral (hK : I.Good K) (w : Bool) {t : ℝ} (ht : t ∈ K) (c₁ c₂ : ℝ) :
    Integrable (fun y => -I.loss w t y - c₁ * (I.wave w t y ^ 18 * dy (I.F.rp P) t y *
        dy (I.F.rm P) t y * I.weight w t y) +
      c₂ * (I.wave w t y ^ 19 * dy (I.wave (!w)) t y * I.F.S t y * I.weight w t y +
        I.wave w t y ^ 19 * dy (I.wave w) t y * I.F.S t y * I.weight w t y)) volume ∧
    (∫ y, (-I.loss w t y - c₁ * (I.wave w t y ^ 18 * dy (I.F.rp P) t y *
        dy (I.F.rm P) t y * I.weight w t y) +
      c₂ * (I.wave w t y ^ 19 * dy (I.wave (!w)) t y * I.F.S t y * I.weight w t y +
        I.wave w t y ^ 19 * dy (I.wave w) t y * I.F.S t y * I.weight w t y))) =
      -(∫ y, I.loss w t y) - c₁ * I.cross w t + c₂ * (I.reflection w t + I.selfTerm w t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := main_integrable (I := I) hK w ht
  have i₁ : Integrable (fun y => -I.loss w t y) volume := h₁.neg
  have i₂ := h₂.const_mul c₁
  have i₃ : Integrable (fun y => I.wave w t y ^ 19 * dy (I.wave (!w)) t y * I.F.S t y *
      I.weight w t y + I.wave w t y ^ 19 * dy (I.wave w) t y * I.F.S t y * I.weight w t y)
      volume := h₃.add h₄
  have i₄ : Integrable (fun y => -I.loss w t y - c₁ * (I.wave w t y ^ 18 * dy (I.F.rp P) t y *
        dy (I.F.rm P) t y * I.weight w t y)) volume := i₁.sub i₂
  refine ⟨i₄.add (i₃.const_mul c₂), ?_⟩
  rw [integral_add i₄ (i₃.const_mul c₂), integral_sub i₁ i₂, integral_neg, integral_const_mul,
    integral_const_mul, integral_add h₃ h₄]
  rfl

end StageSlab

end StageWork

end DiffusionWaves
