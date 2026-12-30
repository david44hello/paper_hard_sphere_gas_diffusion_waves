-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxF

public import DiffusionWaves.Fluid.StageGradientAuxB

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

lemma stage_err_ge (v : StagePoint) (h₁ : 0 ≤ v.n) (h₂ : 0 ≤ v.U) (h₃ : 0 ≤ v.U₂) (h₄ : 0 ≤ v.R)
    (h₅ : 0 ≤ v.J) (h₆ : 0 ≤ v.z) (h₇ : 0 ≤ v.g) (h₈ : 0 ≤ v.Λ) :
    v.n ^ 19 * v.U * v.J + v.n ^ 18 * v.U₂ * v.J + v.n ^ 19 * |v.src| +
    v.n * v.r ^ 19 * |v.S| * v.U + |v.p| ^ 17 * |v.dp| * v.U * v.J + |v.m| ^ 17 * |v.dm| * v.U * v.J +
    v.z ^ 2 * v.r ^ 19 * v.J + v.z ^ 2 * v.r ^ 18 * v.U * v.J + v.n * v.z ^ 2 * v.r ^ 20 +
    v.z * v.Λ * |v.p| ^ 19 * |v.m| + v.z * v.Λ * |v.m| ^ 19 * |v.p| +
    v.z * v.g * v.r ^ 19 * (v.r + v.J) + v.z ^ 4 * v.r ^ 19 * v.J ≤ v.total.err := by
  have hr : 0 ≤ v.r := by unfold StagePoint.r; positivity
  have eA : v.termA.err = v.n ^ 19 * v.U * v.J + v.n ^ 18 * v.U * v.R +
      v.n ^ 18 * v.U₂ * v.J + v.n ^ 19 * |v.src| := by
    simp only [StagePoint.termA, Charge.direct]
    exact abs_of_nonneg (by positivity)
  have eB : v.termB.err = v.n * v.r ^ 19 * |v.S| * v.U := by
    simp only [StagePoint.termB, Charge.direct]
    exact abs_of_nonneg (by positivity)
  have eC : 0 ≤ v.termC.err := by
    simp only [StagePoint.termC, StagePoint.termC', Charge.join, Charge.direct, Charge.product]
    positivity
  have eD : v.termD.err = |v.p| ^ 17 * |v.dp| * v.U * v.J + |v.m| ^ 17 * |v.dm| * v.U * v.J := by
    simp only [StagePoint.termD, StagePoint.termD', Charge.join, Charge.product, abs_mul, abs_pow,
      abs_of_nonneg h₂, abs_of_nonneg h₅]
    ring
  have eE : v.termE.err = v.z ^ 2 * v.r ^ 19 * v.J + v.z ^ 2 * v.r ^ 18 * v.U * v.J +
      v.n * v.z ^ 2 * v.r ^ 20 := by
    simp only [StagePoint.termE, Charge.join, Charge.product, Charge.direct, Charge.multiple]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  have eF : v.termF.err = v.z * v.Λ * |v.p| ^ 19 * |v.m| + v.z * v.Λ * |v.m| ^ 19 * |v.p| := by
    simp only [StagePoint.termF, StagePoint.termF', Charge.join, Charge.product, abs_mul, abs_pow,
      abs_of_nonneg h₆, abs_of_nonneg h₈]
    ring
  have eG : v.termG.err = v.z * v.g * v.r ^ 19 * (v.r + v.J) := by
    simp only [StagePoint.termG, Charge.product]
    rw [abs_of_nonneg (by positivity)]
    ring
  have eH : v.termH.err = v.z ^ 4 * v.r ^ 19 * v.J := by
    simp only [StagePoint.termH, Charge.product]
    rw [abs_of_nonneg (by positivity)]
    ring
  have e : v.total.err = v.termA.err + v.termB.err + v.termC.err + v.termD.err + v.termE.err +
      v.termF.err + v.termG.err + v.termH.err := rfl
  have hx : 0 ≤ v.n ^ 18 * v.U * v.R := by positivity
  rw [e, eA, eB, eD, eE, eF, eG, eH]
  linarith only [eC, hx]

namespace StageSlab

lemma heat_cp (P : FluidPar) : P.γ / P.cp = P.γ - 1 := by
  have h := gamma_pos P
  have h' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  unfold FluidPar.cp
  field_simp

/-- The equation of the pressure. -/
lemma pressure_time (I : StageSlab P C₀) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    deriv (stageAmp P) (I.F.p' s y) * dt I.F.p' s y =
      -(soundf P (I.F.p' s y) * Real.exp (-(I.F.S s y / P.cp)) * dy I.F.u s y) +
        heatf P (I.F.p' s y) * dt I.F.S s y := by
  have hJ := I.h.solves.isOpen
  have hp := I.h.solves.p_pos s hs y
  have hγ := gamma_pos P
  have hp1 : I.F.p' s y + 1 = I.F.p s y := sub_add_cancel _ _
  have ha := amp_deriv P (I.pressure_gt hs y)
  have hd : HasDerivAt (fun r => I.F.p r y) (dt I.F.p' s y) s := by
    have h := ((I.h.solves.tame_p.meet_smooth hJ).diff_t hs y).hasDerivAt.add_const 1
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact (sub_add_cancel _ _).symm
  have hS : HasDerivAt (fun r => I.F.S r y) (dt I.F.S s y) s :=
    ((I.h.solves.tame_S.meet_smooth hJ).diff_t hs y).hasDerivAt
  have hτ := (hd.rpow_const (p := -(1 / P.γ)) (Or.inl hp.ne')).mul (hS.div_const P.cp).exp
  have e₁ : dt (I.F.τ P) s y = _ := hτ.deriv
  rw [I.h.solves.eq_τ s hs y] at e₁
  unfold soundf heatf
  rw [hp1] at ha ⊢
  have hc := sound_pos P hp
  let c := P.sound (I.F.p s y)
  let A := I.F.p s y ^ (-(1 / P.γ) - 1)
  let e := Real.exp (I.F.S s y / P.cp)
  let e' := Real.exp (-(I.F.S s y / P.cp))
  have hee : e * e' = 1 := by
    unfold e e'
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hA1 : I.F.p s y ^ (-(1 / P.γ)) = A * I.F.p s y := by
    unfold A
    rw [← Real.rpow_add_one hp.ne']
    congr 1
    ring
  have hAc : A * c ^ 2 = P.γ := by
    unfold A c FluidPar.sound
    rw [mul_pow, Real.sq_sqrt hγ.le, ← Real.rpow_natCast, ← Real.rpow_mul hp.le,
      mul_left_comm, ← Real.rpow_add hp]
    have : -(1 / P.γ) - 1 + (P.γ + 1) / (2 * P.γ) * ((2 : ℕ) : ℝ) = 0 := by
      push_cast
      field_simp
      ring
    rw [this, Real.rpow_zero, mul_one]
  have hcp := heat_cp P
  have hU : dy I.F.u s y = A * e * (-(dt I.F.p' s y) / P.γ + I.F.p s y * dt I.F.S s y / P.cp) := by
    rw [e₁, hA1]
    change _ = _
    ring
  have hq : c ^ 2 * e' * dy I.F.u s y = -(dt I.F.p' s y) + (P.γ - 1) * I.F.p s y * dt I.F.S s y := by
    rw [hU]
    calc
      _ = (A * c ^ 2) * (e * e') * (-(dt I.F.p' s y) / P.γ + I.F.p s y * dt I.F.S s y / P.cp) := by ring
      _ = (P.γ * P.γ⁻¹) * (-(dt I.F.p' s y)) + (P.γ / P.cp) * I.F.p s y * dt I.F.S s y := by
        rw [hAc, hee]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hγ.ne', hcp, one_mul]
  apply mul_right_cancel₀ hc.ne'
  change _ * c = (-(c * e' * dy I.F.u s y) + (P.γ - 1) * I.F.p s y / c * dt I.F.S s y) * c
  have hdiv : (P.γ - 1) * I.F.p s y / c * dt I.F.S s y * c =
      (P.γ - 1) * I.F.p s y * dt I.F.S s y := by
    have hc' : c ≠ 0 := hc.ne'
    field_simp
  calc
    _ = (deriv (stageAmp P) (I.F.p' s y) * c) * dt I.F.p' s y := by ring
    _ = dt I.F.p' s y := by rw [ha, one_mul]
    _ = -(c ^ 2 * e' * dy I.F.u s y) + (P.γ - 1) * I.F.p s y * dt I.F.S s y := by
      rw [hq]
      ring
    _ = _ := by
      rw [add_mul, hdiv]
      ring

noncomputable def coolf (I : StageSlab P C₀) (s y : ℝ) : ℝ :=
  soundf P (I.F.p' s y) * (1 - Real.exp (-(I.F.S s y / P.cp)))

lemma entropy_time (I : StageSlab P C₀) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    dt I.F.S s y = dy (meetEntropyFlux P I.F) s y + I.F.src s y :=
  I.h.solves.eq_S s hs y

/-- The equation of a sound wave. -/
lemma wave_equation (I : StageSlab P C₀) (w : Bool) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    dt (I.wave w) s y =
      -(stageSign w * soundf P (I.F.p' s y) * dy (I.wave w) s y) +
      (stageSign w * I.coolf s y * dy I.F.u s y + dy (meetJu P I.F) s y +
        stageSign w * heatf P (I.F.p' s y) * (dy (meetEntropyFlux P I.F) s y + I.F.src s y)) := by
  have hu : dt I.F.u s y + dy I.F.p s y = dy (meetJu P I.F) s y := I.h.solves.eq_u s hs y
  rw [(meet_pressure_smooth I.h.solves).2 s hs y] at hu
  have ha : deriv (stageAmp P) (I.F.p' s y) * soundf P (I.F.p' s y) = 1 :=
    amp_deriv P (I.pressure_gt hs y)
  rw [I.wave_dt w hs y, I.wave_dy w hs y, I.pressure_time hs y, I.entropy_time hs y]
  have hu' : dt I.F.u s y = dy (meetJu P I.F) s y - dy I.F.p' s y := by linarith only [hu]
  rw [hu']
  unfold coolf
  have hp : dy I.F.p' s y = stageSign w * stageSign w *
      (deriv (stageAmp P) (I.F.p' s y) * soundf P (I.F.p' s y)) * dy I.F.p' s y := by
    rw [ha]
    rcases sign_sq w with h | h <;> rw [h] <;> ring
  linear_combination (-1) * hp

lemma sign_not (w : Bool) : stageSign (!w) = -stageSign w := by cases w <;> simp [stageSign]

/- The functions of the space at a fixed time. -/

noncomputable def waveYY (I : StageSlab P C₀) (w : Bool) (s y : ℝ) : ℝ :=
  (dy^[2] I.F.u) s y + stageSign w *
    (deriv (deriv (stageAmp P)) (I.F.p' s y) * dy I.F.p' s y * dy I.F.p' s y +
      deriv (stageAmp P) (I.F.p' s y) * (dy^[2] I.F.p') s y)

lemma sp_tame (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioo (I.t₀ - 1) I.b) f) (j : ℕ) : Sp ((dy^[j] f) t) ((dy^[j + 1] f) t) := by
  refine ⟨fun y => ?_, (hK.2.2.2 f hf j).env.slice ht, (hK.2.2.2 f hf (j + 1)).env.slice ht⟩
  rw [Function.iterate_succ_apply']
  exact (((hf.meet_smooth I.h.solves.isOpen).iter_space I.h.solves.isOpen j).diff_y
    (hK.2.1 ht) y).hasDerivAt

lemma sp_wave (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (I.wave w t) (dy (I.wave w) t) :=
  ⟨fun y => ((I.wave_smooth w).diff_y (hK.2.1 ht) y).hasDerivAt,
    (I.wave_nice hK w).env.slice ht, (I.wave_dy_nice hK w).env.slice ht⟩

lemma spB_reg (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) {φ : ℝ → ℝ} (hφ : Reg φ) :
    SpB (fun y => φ (I.F.p' t y)) (fun y => deriv φ (I.F.p' t y) * dy I.F.p' t y) := by
  have hp := hK.2.2.2 _ I.h.solves.tame_p 0
  have hp₁ := hK.2.2.2 _ I.h.solves.tame_p 1
  have hd := (I.sp_tame hK ht I.h.solves.tame_p 0).der
  refine ⟨fun y => (hφ.has (I.pressure_gt (hK.2.1 ht) y)).comp y (hd y), ?_, ?_⟩
  · exact (Bd.comp_reg hφ hp.env hK.2.2.1).slice ht
  · exact ((Bd.comp_reg hφ.deriv hp.env hK.2.2.1).mul hp₁.env.bd).slice ht

lemma sp_wave_dy (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (dy (I.wave w) t) (I.waveYY w t) := by
  refine ⟨I.wave_dyy w (hK.2.1 ht), (I.wave_dy_nice hK w).env.slice ht, ?_⟩
  have hp := hK.2.2.2 _ I.h.solves.tame_p 0
  have hp₁ := (hK.2.2.2 _ I.h.solves.tame_p 1).env
  have hp₂ := (hK.2.2.2 _ I.h.solves.tame_p 2).env
  have hu₂ := (hK.2.2.2 _ I.h.solves.tame_u 2).env
  have b₁ := Bd.comp_reg (reg_amp P).deriv hp.env hK.2.2.1
  have b₂ := Bd.comp_reg (reg_amp P).deriv.deriv hp.env hK.2.2.1
  exact (hu₂.add (((Env.bmul (b₂.mul hp₁.bd) hp₁).add (Env.bmul b₁ hp₂)).smul
    (stageSign w))).slice ht

lemma sp_wave_dt (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (dt (I.wave w) t) (dt (dy (I.wave w)) t) := by
  have hJ := I.h.solves.isOpen
  refine ⟨fun y => ?_, (I.wave_nice hK w).envt.slice ht, (I.wave_dy_nice hK w).envt.slice ht⟩
  rw [(I.wave_smooth w).commute hJ (hK.2.1 ht) y]
  exact (((I.wave_smooth w).time hJ).diff_y (hK.2.1 ht) y).hasDerivAt

lemma sp_Ju (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) :
    Sp (meetJu P I.F t) (dy (meetJu P I.F) t) := by
  have h := ((I.sp_tame hK ht I.h.solves.tame_u 1).smul P.μ₁).add
    (I.sp_tame hK ht I.h.solves.tame_Ru 0)
  have h' : Sp (meetJu P I.F t) _ := h
  exact h'.congr (fun _ => rfl) (fun y => (h'.der y).deriv)

lemma sp_JS (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) :
    Sp (meetEntropyFlux P I.F t) (dy (meetEntropyFlux P I.F) t) := by
  have h := (((I.sp_tame hK ht I.h.solves.tame_S 1).add
    ((I.sp_tame hK ht I.h.solves.tame_p 1).mulB (I.spB_reg hK ht reg_inv))).smul P.α).add
    (I.sp_tame hK ht I.h.solves.tame_RS 0)
  have h' := h.congr (b := meetEntropyFlux P I.F t) (fun y => by
    unfold meetEntropyFlux
    rw [(meet_pressure_smooth I.h.solves).2 t (hK.2.1 ht) y, div_eq_mul_inv]
    have : invf (I.F.p' t y) = (I.F.p t y)⁻¹ := by
      unfold invf Flow.p'
      rw [sub_add_cancel]
    rw [this]
    rfl) (fun _ => rfl)
  exact h'.congr (fun _ => rfl) (fun y => (h'.der y).deriv)

lemma spB_weight (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool)
    (hz : Bd (univ : Set ℝ) (fun _ y => I.z t y ^ 2)) :
    SpB (I.weight w t) (fun y => -(stageSign w * I.z t y ^ 2 * I.weight w t y)) := by
  refine ⟨I.weight_space hK w ht, (I.weight_bd hK w).slice ht, ?_⟩
  have h := ((hz.smul (stageSign w)).mul ((I.weight_bd hK w).slice ht)).smul (-1)
  refine (congrArg (Bd univ) (funext fun s => funext fun y => ?_)).mp h
  ring

noncomputable def zzY (I : StageSlab P C₀) (s y : ℝ) : ℝ :=
  (I.Λ ^ 2)⁻¹ * (2 * dy (I.F.St P) s y * dy (dy (I.F.St P)) s y)

lemma spB_zz (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) :
    SpB (fun y => I.z t y ^ 2) (I.zzY t) := by
  have hv : Sp (dy (I.F.St P) t) (dy (dy (I.F.St P)) t) :=
    ⟨fun y => (((meet_st_smooth I.h.solves).space I.h.solves.isOpen).diff_y
      (hK.2.1 ht) y).hasDerivAt, (I.st_nice hK).env.slice ht, (I.st_second_env hK).slice ht⟩
  refine ((hv.mul hv).smul (I.Λ ^ 2)⁻¹).toB.congr (fun y => ?_) (fun y => ?_)
  · rw [I.z_sq]
    ring
  · unfold zzY
    ring

end StageSlab

end StageWork

end DiffusionWaves
