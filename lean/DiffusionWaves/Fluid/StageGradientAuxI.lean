-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxH

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

/-- An integrable function with the integral zero. -/
def Zer (f : ℝ → ℝ) : Prop := Integrable f volume ∧ (∫ y, f y) = 0

lemma Zer.add {f g : ℝ → ℝ} (hf : Zer f) (hg : Zer g) : Zer (fun y => f y + g y) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

lemma Zer.smul {f : ℝ → ℝ} (hf : Zer f) (c : ℝ) : Zer (fun y => c * f y) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2, mul_zero]⟩

namespace StageSlab

lemma point_err_nonneg (I : StageSlab P C₀) (t y : ℝ) : 0 ≤ (I.point t y).total.err := by
  have hn := I.n_pos
  have hΛ := I.Λ_pos
  obtain ⟨_, _, _, _, h₂, h₃, h₄⟩ := field_parts I.F t y
  have h₅ : 0 ≤ I.F.J t y := add_nonneg h₂ h₄
  have h₆ : 0 ≤ I.z t y := div_nonneg (abs_nonneg _) hΛ.le
  have h₇ := (I.g_parts t y).1
  have h := stage_err_ge (I.point t y) hn.le h₂ h₃ h₄ h₅ h₆ h₇ hΛ.le
  refine le_trans ?_ h
  have hr : 0 ≤ (I.point t y).r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have a₁ : 0 ≤ (I.point t y).n := hn.le
  have a₂ : 0 ≤ (I.point t y).U := h₂
  have a₃ : 0 ≤ (I.point t y).U₂ := h₃
  have a₄ : 0 ≤ (I.point t y).J := h₅
  have a₅ : 0 ≤ (I.point t y).z := h₆
  have a₆ : 0 ≤ (I.point t y).g := h₇
  have a₇ : 0 ≤ (I.point t y).Λ := hΛ.le
  positivity

/-- From the pointwise estimate to the estimate of the rate. -/
lemma rate_finish (I : StageSlab P C₀) (hC : 0 ≤ C₀) {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    (hi : I.SpaceIntegrable) {t : ℝ} (ht : t ∈ I.times) {C : ℝ} (hC' : 0 ≤ C)
    (j : StageKind) (w : Bool) {F L G : ℝ → ℝ} {c : ℝ}
    (hF : Integrable F volume ∧ HasDerivAt (I.K j w) (∫ y, F y) t)
    (hL : Integrable L volume) (hlead : I.leading j w t = c * ∫ y, L y) (hG : Zer G)
    (hp : ∀ y, |F y - c * L y - G y| ≤ C * ((I.point t y).total.err +
      I.k t * ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20))) :
    DifferentiableAt ℝ (I.K j w) t ∧
    |deriv (I.K j w) t - I.leading j w t| ≤
      C * (1 + ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19)) * I.cost t := by
  refine ⟨hF.2.differentiableAt, ?_⟩
  obtain ⟨x₁, x₂⟩ := I.extra_bound hC hD hw ht
  have he := (hi t ht).1
  have hk := I.k_nonneg t
  have hX := I.X_nonneg
  have hY := I.Y_nonneg t
  have h₁ := stage_integral_abs_bound ((he.add (x₁.const_mul (I.k t))).const_mul C) hp
  have e₁ : (∫ y, (F y - c * L y - G y)) = deriv (I.K j w) t - I.leading j w t := by
    have hq : Integrable (fun y => F y - c * L y) volume := hF.1.sub (hL.const_mul c)
    rw [integral_sub hq hG.1, integral_sub hF.1 (hL.const_mul c),
      integral_const_mul, hG.2, sub_zero, hF.2.deriv, hlead]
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

lemma sp_r19 (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (fun y => I.wave w t y ^ 19)
      (fun y => 19 * I.wave w t y ^ 18 * dy (I.wave w) t y) :=
  ((I.sp_wave hK ht w).pow 18).congr (fun _ => rfl) (fun y => by norm_num)

lemma sp_r18 (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (fun y => I.wave w t y ^ 18)
      (fun y => 18 * I.wave w t y ^ 17 * dy (I.wave w) t y) :=
  ((I.sp_wave hK ht w).pow 17).congr (fun _ => rfl) (fun y => by norm_num)

lemma sp_r20 (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (fun y => I.wave w t y ^ 20)
      (fun y => 20 * I.wave w t y ^ 19 * dy (I.wave w) t y) :=
  ((I.sp_wave hK ht w).pow 19).congr (fun _ => rfl) (fun y => by norm_num)

/-- The derivative in the time of the products with the waves. -/
lemma K_time (I : StageSlab P C₀) (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool)
    {g g' : ℝ → ℝ → ℝ} (hg : Nice K g g') :
    Integrable (fun y => ((19 * I.wave w t y ^ 18 * dt (I.wave w) t y) * I.weight w t y +
      I.wave w t y ^ 19 * I.weightT w t y) * g t y +
        I.wave w t y ^ 19 * I.weight w t y * g' t y) volume ∧
    HasDerivAt (fun s => ∫ y, I.wave w s y ^ 19 * I.weight w s y * g s y)
      (∫ y, (((19 * I.wave w t y ^ 18 * dt (I.wave w) t y) * I.weight w t y +
        I.wave w t y ^ 19 * I.weightT w t y) * g t y +
          I.wave w t y ^ 19 * I.weight w t y * g' t y)) t := by
  have hf : Nice K (fun s y => I.wave w s y ^ 19)
      (fun s y => 19 * I.wave w s y ^ 18 * dt (I.wave w) s y) :=
    ((I.wave_nice hK w).pow 18).congr (fun s _ y => by norm_num)
  exact deriv_triple hK.1 ht hf hg (I.weight_bd hK w) (I.weightT_bd hK w)
    (fun s hs y => I.weight_time hK w hs y)

end StageSlab

end StageWork

end DiffusionWaves
