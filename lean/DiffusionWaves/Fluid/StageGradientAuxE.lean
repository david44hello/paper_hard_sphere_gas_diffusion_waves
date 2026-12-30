-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart2

public import DiffusionWaves.Fluid.StageGradientAuxA

public import DiffusionWaves.Fluid.StageBudgetAuxA

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ}

lemma reg_amp (P : FluidPar) : Reg (stageAmp P) :=
  fun x hx => contDiffAt_const.mul ((reg_rpow _ x hx).sub contDiffAt_const)

lemma amp_deriv (P : FluidPar) {x : ℝ} (hx : -1 < x) :
    deriv (stageAmp P) x * P.sound (x + 1) = 1 := by
  have hγ := gamma_pos P
  have hγ' : 0 < P.γ - 1 := by linarith [P.one_lt_γ]
  have hs : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  have hx' : 0 < x + 1 := by linarith
  have hbase : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id' x).add_const 1
  have hpow := hbase.rpow_const (p := (P.γ - 1) / (2 * P.γ)) (Or.inl hx'.ne')
  have h := (hpow.sub_const 1).const_mul (2 * Real.sqrt P.γ / (P.γ - 1))
  have h' : deriv (stageAmp P) x = 2 * Real.sqrt P.γ / (P.γ - 1) *
      (1 * ((P.γ - 1) / (2 * P.γ)) * (x + 1) ^ ((P.γ - 1) / (2 * P.γ) - 1)) := h.deriv
  rw [h']
  unfold FluidPar.sound
  have he : (x + 1) ^ ((P.γ - 1) / (2 * P.γ) - 1) * (x + 1) ^ ((P.γ + 1) / (2 * P.γ)) = 1 := by
    rw [← Real.rpow_add hx']
    have : (P.γ - 1) / (2 * P.γ) - 1 + (P.γ + 1) / (2 * P.γ) = 0 := by
      field_simp
      ring
    rw [this, Real.rpow_zero]
  have hq := Real.mul_self_sqrt hγ.le
  calc
    _ = (Real.sqrt P.γ * Real.sqrt P.γ) / P.γ * ((P.γ - 1) / (P.γ - 1)) *
        ((x + 1) ^ ((P.γ - 1) / (2 * P.γ) - 1) * (x + 1) ^ ((P.γ + 1) / (2 * P.γ))) := by
      field_simp
    _ = 1 := by rw [he, hq, div_self hγ.ne', div_self hγ'.ne']; norm_num

variable {K : Set ℝ} {f f' g : ℝ → ℝ → ℝ}

lemma sign_sq (w : Bool) : stageSign w = 1 ∨ stageSign w = -1 := by cases w <;> simp [stageSign]

namespace StageSlab

/-- A small open interval of times on which all functions are controlled. -/
def Good (I : StageSlab P C₀) (K : Set ℝ) : Prop :=
  IsOpen K ∧ K ⊆ Ioo (I.t₀ - 1) I.b ∧ (∀ s ∈ K, ∀ y, |I.F.p' s y| ≤ 3 / 4) ∧
  ∀ f : ℝ → ℝ → ℝ, Tame (Ioo (I.t₀ - 1) I.b) f → ∀ j,
    Nice K (dy^[j] f) (dt (dy^[j] f))

lemma exists_good (I : StageSlab P C₀) (hC : 0 ≤ C₀) (hn : C₀ * I.n ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ I.times) : ∃ K, t ∈ K ∧ I.Good K := by
  have hs := I.h.solves
  have ho := I.mem_open ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs.isOpen t ho
  have hK : Icc (t - ε / 2) (t + ε / 2) ⊆ Ioo (I.t₀ - 1) I.b := by
    intro s hs'
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2]
  have hp := tame_nice hs.isOpen hs.tame_p hK 0
  obtain ⟨M, hM, hm⟩ := hp.envt.bdd
  let r := min (ε / 2) (1 / (4 * (M + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr₁ : r ≤ ε / 2 := min_le_left _ _
  have hr₂ : M * r ≤ 1 / 4 := by
    have h : r ≤ 1 / (4 * (M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hr, hM]
  have hsub : Ioo (t - r) (t + r) ⊆ Icc (t - ε / 2) (t + ε / 2) :=
    fun s hs' => ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  refine ⟨Ioo (t - r) (t + r), ⟨by linarith, by linarith⟩, isOpen_Ioo, hsub.trans hK, ?_, ?_⟩
  · intro s hs' y
    have ht' : t ∈ Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
    have h : ‖I.F.p' s y - I.F.p' t y‖ ≤ M * ‖s - t‖ :=
      (convex_Ioo (t - r) (t + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => I.F.p' s y) (f' := fun s => dt I.F.p' s y)
        (fun q hq => (hp.der q (hsub hq) y).hasDerivWithinAt)
        (fun q hq => hm q (hsub hq) y) ht' hs'
    have h₁ : |s - t| ≤ r := abs_le.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have h₂ : |I.F.p' t y| ≤ 1 / 2 := by
      refine le_trans ?_ ((I.U_bound hC ht y).1.trans hn)
      unfold Flow.absU
      linarith [abs_nonneg (I.F.u t y), abs_nonneg (I.F.w₁ t y),
        abs_nonneg (I.F.w₂ t y), abs_nonneg (I.F.S t y)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have h₃ := mul_le_mul_of_nonneg_left h₁ hM
    have h₄ := abs_add_le (I.F.p' s y - I.F.p' t y) (I.F.p' t y)
    rw [sub_add_cancel] at h₄
    linarith only [h, h₂, h₃, h₄, hr₂]
  · intro f hf j
    exact (tame_nice hs.isOpen hf hK j).mono hsub

lemma pressure_gt (I : StageSlab P C₀) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    -1 < I.F.p' s y := by
  have h := I.h.solves.p_pos s hs y
  unfold Flow.p'
  linarith only [h]

lemma wave_smooth (I : StageSlab P C₀) (w : Bool) :
    MeetSmooth (Ioo (I.t₀ - 1) I.b) (I.wave w) := by
  intro s hs y
  have hu := I.h.solves.tame_u.meet_smooth I.h.solves.isOpen s hs y
  have hp := I.h.solves.tame_p.meet_smooth I.h.solves.isOpen s hs y
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => stageAmp P (I.F.p' z.1 z.2)) (s, y) :=
    ContDiffAt.comp (g := stageAmp P) (f := Function.uncurry I.F.p') (s, y)
      (reg_amp P _ (I.pressure_gt hs y)) hp
  have h := hu.add (contDiffAt_const (c := stageSign w) |>.mul ha)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact congrFun (I.wave_eq w z.1) z.2

lemma wave_dy (I : StageSlab P C₀) (w : Bool) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    dy (I.wave w) s y = dy I.F.u s y + stageSign w *
      (deriv (stageAmp P) (I.F.p' s y) * dy I.F.p' s y) := by
  have hu := (I.h.solves.tame_u.meet_smooth I.h.solves.isOpen).diff_y hs y
  have hp := (I.h.solves.tame_p.meet_smooth I.h.solves.isOpen).diff_y hs y
  unfold dy
  rw [I.wave_eq]
  exact (hu.hasDerivAt.add
    ((((reg_amp P).has (I.pressure_gt hs y)).comp y hp.hasDerivAt).const_mul _)).deriv

lemma wave_dt (I : StageSlab P C₀) (w : Bool) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    dt (I.wave w) s y = dt I.F.u s y + stageSign w *
      (deriv (stageAmp P) (I.F.p' s y) * dt I.F.p' s y) := by
  have hu := (I.h.solves.tame_u.meet_smooth I.h.solves.isOpen).diff_t hs y
  have hp := (I.h.solves.tame_p.meet_smooth I.h.solves.isOpen).diff_t hs y
  have he : (fun r => I.wave w r y) = fun r =>
      I.F.u r y + stageSign w * stageAmp P (I.F.p' r y) := by
    funext r
    exact congrFun (I.wave_eq w r) y
  unfold dt
  rw [he]
  exact (hu.hasDerivAt.add
    ((((reg_amp P).has (I.pressure_gt hs y)).comp s hp.hasDerivAt).const_mul _)).deriv

/-- The second derivative of a wave in the space. -/
lemma wave_dyy (I : StageSlab P C₀) (w : Bool) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    HasDerivAt (dy (I.wave w) s) ((dy^[2] I.F.u) s y + stageSign w *
      (deriv (deriv (stageAmp P)) (I.F.p' s y) * dy I.F.p' s y * dy I.F.p' s y +
        deriv (stageAmp P) (I.F.p' s y) * (dy^[2] I.F.p') s y)) y := by
  have ho := I.h.solves.isOpen
  have hu := ((I.h.solves.tame_u.meet_smooth ho).space ho).diff_y hs y
  have hp := (I.h.solves.tame_p.meet_smooth ho).diff_y hs y
  have hp₂ := ((I.h.solves.tame_p.meet_smooth ho).space ho).diff_y hs y
  have he : dy (I.wave w) s = fun y => dy I.F.u s y + stageSign w *
      (deriv (stageAmp P) (I.F.p' s y) * dy I.F.p' s y) := funext (I.wave_dy w hs)
  rw [he]
  have h₁ : HasDerivAt (fun y => deriv (stageAmp P) (I.F.p' s y))
      (deriv (deriv (stageAmp P)) (I.F.p' s y) * dy I.F.p' s y) y :=
    ((reg_amp P).deriv.has (I.pressure_gt hs y)).comp y hp.hasDerivAt
  exact hu.hasDerivAt.add ((h₁.mul hp₂.hasDerivAt).const_mul _)

lemma wave_nice (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) :
    Nice K (I.wave w) (dt (I.wave w)) := by
  have hu := hK.2.2.2 _ I.h.solves.tame_u 0
  have hp := hK.2.2.2 _ I.h.solves.tame_p 0
  have h0 : stageAmp P 0 = 0 := by simp [stageAmp]
  have h := hu.add ((hp.comp_reg (reg_amp P) h0 hK.2.2.1).smul (stageSign w))
  exact (h.of_eq hK.1 (fun s _ y => congrFun (I.wave_eq w s) y)).self

lemma wave_dy_nice (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) :
    Nice K (dy (I.wave w)) (dt (dy (I.wave w))) := by
  have hu := hK.2.2.2 _ I.h.solves.tame_u 1
  have hp := hK.2.2.2 _ I.h.solves.tame_p 0
  have hp₁ := hK.2.2.2 _ I.h.solves.tame_p 1
  let φ : ℝ → ℝ := fun x => deriv (stageAmp P) x - deriv (stageAmp P) 0
  have hφ : Reg φ := fun x hx => ((reg_amp P).deriv x hx).sub contDiffAt_const
  have h := hu.add ((((hp.comp_reg hφ (sub_self _) hK.2.2.1).mul hp₁).add
    (hp₁.smul (deriv (stageAmp P) 0))).smul (stageSign w))
  refine (h.of_eq hK.1 (fun s hs y => ?_)).self
  rw [I.wave_dy w (hK.2.1 hs) y]
  simp only [φ, Function.iterate_zero_apply, Function.iterate_one]
  ring

end StageSlab

end StageWork

end DiffusionWaves
