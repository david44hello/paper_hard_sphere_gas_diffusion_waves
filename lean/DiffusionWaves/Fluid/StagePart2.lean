-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageBudget

public import DiffusionWaves.Fluid.StagePart2A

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

lemma stage_integral_abs_bound {f g : ℝ → ℝ}
    (hg : Integrable g volume) (h : ∀ x, |f x| ≤ g x) :
    |∫ x, f x| ≤ ∫ x, g x := by
  by_cases hf : Integrable f volume
  · have hi : |∫ x, f x| ≤ ∫ x, |f x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    exact hi.trans (integral_mono hf.abs hg h)
  · rw [integral_undef hf, abs_zero]
    exact integral_nonneg (fun x => (abs_nonneg _).trans (h x))

lemma stage_even_pow (x : ℝ) :
    |x| ^ 20 = x ^ 20 := by
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 20)]

lemma stage_wave_product (x y : ℝ) :
    |x| ^ 19 * |y| ≤ x ^ 20 + y ^ 20 := by
  rw [← stage_even_pow x, ← stage_even_pow y]
  rcases le_total |x| |y| with h | h
  · have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg x) h 19) (abs_nonneg y)
    have h₂ : 0 ≤ |x| ^ 20 := by positivity
    nlinarith only [h₁, h₂]
  · have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg x) 19)
    have h₂ : 0 ≤ |y| ^ 20 := by positivity
    nlinarith only [h₁, h₂]

namespace StageSlab

lemma wave_pow_integrable (I : StageSlab P C₀) {D : ℝ}
    (hD : 0 < D) (hw : I.Waves D) {t : ℝ} (ht : t ∈ I.times)
    (w : Bool) :
    Integrable (fun y => I.wave w t y ^ 20) volume := by
  have hi := (I.absU_L2 ht).2.const_mul ((D * I.n) ^ 18 * D ^ 2)
  apply hi.mono'
  · exact ((hw t ht w).1.pow 20).aestronglyMeasurable
  · filter_upwards with y
    obtain ⟨hu, hn, _⟩ := (hw t ht w).2 y
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hn 18
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_pow]
    calc
      |I.wave w t y| ^ 20 =
          |I.wave w t y| ^ 18 * |I.wave w t y| ^ 2 := by ring
      _ ≤ (D * I.n) ^ 18 * (D * I.F.absU t y) ^ 2 := h₃
      _ = _ := by ring

lemma Y_integrable (I : StageSlab P C₀) {D : ℝ}
    (hD : 0 < D) (hw : I.Waves D) {t : ℝ} (ht : t ∈ I.times) :
    Integrable (fun y => I.F.rp P t y ^ 20 + I.F.rm P t y ^ 20) volume := by
  exact (I.wave_pow_integrable hD hw ht true).add
    (I.wave_pow_integrable hD hw ht false)

lemma K_grad_bound (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    {t : ℝ} (ht : t ∈ I.times) (w : Bool) :
    |I.K .grad w t| ≤ D ^ 20 * (2 * C₀) * I.X := by
  let f := fun y => I.wave w t y ^ 19 * I.weight w t y *
    dy (I.wave (!w)) t y
  let T := D ^ 20 * I.n ^ 18
  have hn := I.n_pos
  have hT : 0 ≤ T := by unfold T; positivity
  have hH := I.size_pos
  let g := fun y => T * (I.size ^ 2 * I.F.absU t y ^ 2 +
    I.F.absDU 1 t y ^ 2)
  have hi₁ := (I.absU_L2 ht).2.const_mul (I.size ^ 2)
  have hi₂ := (I.U_L2 ht 1).2
  have hi : Integrable g volume := (hi₁.add hi₂).const_mul T
  have hp : ∀ y, |I.size * f y| ≤ g y := by
    intro y
    obtain ⟨hu, hn', _⟩ := (hw t ht w).2 y
    have hd := ((hw t ht (!w)).2 y).2.2
    have hw₀ := I.weight_pos w t y
    have hw₁ := I.weight_le_one w t y
    have hu₀ : 0 ≤ I.F.absU t y := by
      unfold Flow.absU
      positivity
    have hd₀ : 0 ≤ I.F.absDU 1 t y := by
      unfold Flow.absDU
      positivity
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hn' 18
    have hprod : |I.wave w t y| ^ 19 ≤
        (D * I.n) ^ 18 * (D * I.F.absU t y) := by
      rw [show (19 : ℕ) = 18 + 1 by decide, pow_succ]
      exact mul_le_mul hpow hu (abs_nonneg _) (by positivity)
    have hcross : I.size * I.F.absU t y * I.F.absDU 1 t y ≤
        I.size ^ 2 * I.F.absU t y ^ 2 + I.F.absDU 1 t y ^ 2 := by
      have h₁ := sq_nonneg (I.size * I.F.absU t y - I.F.absDU 1 t y)
      have h₂ : 0 ≤ I.size ^ 2 * I.F.absU t y ^ 2 +
          I.F.absDU 1 t y ^ 2 := by positivity
      nlinarith only [h₁, h₂]
    unfold f g
    simp only [abs_mul, abs_pow, abs_of_pos hH, abs_of_pos hw₀]
    calc
      _ ≤ I.size * (((D * I.n) ^ 18 * (D * I.F.absU t y)) * 1 *
          (D * I.F.absDU 1 t y)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hprod hw₁ hw₀.le (by positivity))
            hd (abs_nonneg _) (by positivity)) hH.le
      _ = T * (I.size * I.F.absU t y * I.F.absDU 1 t y) := by
        unfold T
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcross hT
  have hb := stage_integral_abs_bound hi hp
  have heq : (∫ y, g y) =
      T * (I.size ^ 2 * sq I.F.absU t + sq (I.F.absDU 1) t) := by
    unfold g sq
    rw [integral_const_mul, integral_add hi₁ hi₂, integral_const_mul]
  rw [heq, integral_const_mul, abs_mul, abs_of_pos hH] at hb
  have h₁ := mul_le_mul_of_nonneg_left
    (I.h.U_sq t (I.mem_near ht)) (sq_nonneg I.size)
  have h₂ := I.DU_sq_bound hC ht
  have h₃ : I.size ^ 2 * sq I.F.absU t + sq (I.F.absDU 1) t ≤
      2 * C₀ * I.size ^ 2 := by
    linarith only [h₁, h₂]
  apply le_of_mul_le_mul_left _ hH
  change I.size * |∫ y, f y| ≤ _
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left h₃ hT).trans
  change T * (2 * C₀ * I.size ^ 2) ≤
    I.size * (D ^ 20 * (2 * C₀) * (I.n ^ 18 * I.size))
  unfold T
  exact le_of_eq (by ring)

lemma K_entropy_bound (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    {t : ℝ} (ht : t ∈ I.times) (w v : Bool) :
    |∫ y, I.wave w t y ^ 19 * I.weight w t y *
      (I.wave v t y * I.F.S t y)| ≤ C₀ * I.n * I.Y t := by
  have hi := (I.Y_integrable hD hw ht).const_mul (C₀ * I.n)
  have h := I.n_pos
  unfold Y Flow.Y
  rw [← integral_const_mul]
  apply stage_integral_abs_bound hi
  intro y
  have hs : |I.F.S t y| ≤ C₀ * I.n := by
    apply le_trans _ (I.U_bound hC ht y).1
    unfold Flow.absU
    linarith [abs_nonneg (I.F.p' t y), abs_nonneg (I.F.u t y),
      abs_nonneg (I.F.w₁ t y), abs_nonneg (I.F.w₂ t y)]
  have hp : |I.wave w t y| ^ 19 * |I.wave v t y| ≤
      I.F.rp P t y ^ 20 + I.F.rm P t y ^ 20 := by
    cases w <;> cases v
    · simp only [wave, Bool.false_eq_true, if_false]
      rw [← pow_succ, stage_even_pow]
      exact le_add_of_nonneg_left (by positivity)
    · simp only [wave, Bool.false_eq_true, if_false, if_true]
      rw [add_comm]
      exact stage_wave_product _ _
    · simp only [wave, Bool.false_eq_true, if_false, if_true]
      exact stage_wave_product _ _
    · simp only [wave, if_true]
      rw [← pow_succ, stage_even_pow]
      exact le_add_of_nonneg_right (by positivity)
  have hw₀ := I.weight_pos w t y
  have hw₁ := I.weight_le_one w t y
  simp only [abs_mul, abs_pow, abs_of_pos hw₀]
  calc
    _ = |I.F.S t y| * ((|I.wave w t y| ^ 19 * |I.wave v t y|) *
        I.weight w t y) := by ring
    _ ≤ C₀ * I.n * ((I.F.rp P t y ^ 20 + I.F.rm P t y ^ 20) * 1) :=
      mul_le_mul hs (mul_le_mul hp hw₁ hw₀.le (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

lemma K_bound (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    (j : StageKind) (w : Bool) {t : ℝ} (ht : t ∈ I.times) :
    |I.K j w t| ≤ (D ^ 20 * (2 * C₀) + C₀) * (I.X + I.n * I.Y t) := by
  have hx := I.X_nonneg
  have hn := I.n_pos
  have hy := I.Y_nonneg t
  have h₁ : D ^ 20 * (2 * C₀) * I.X ≤
      (D ^ 20 * (2 * C₀) + C₀) * (I.X + I.n * I.Y t) :=
    mul_le_mul (le_add_of_nonneg_right hC)
      (le_add_of_nonneg_right (by positivity)) hx (by positivity)
  have h₂ : C₀ * I.n * I.Y t ≤
      (D ^ 20 * (2 * C₀) + C₀) * (I.X + I.n * I.Y t) := by
    rw [mul_assoc C₀]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_left hx) (by positivity) (by positivity)
  cases j with
  | grad => exact (I.K_grad_bound hC hD hw ht w).trans h₁
  | mixed => exact (I.K_entropy_bound hC hD hw ht w (!w)).trans h₂
  | pure => exact (I.K_entropy_bound hC hD hw ht w w).trans h₂

end StageSlab

def StageSetup.ProductRate (B : StageSetup P C₀)
    (j : StageKind) (w : Bool) (L : ℝ) (I : StageSlab P C₀) : Prop :=
  ∀ t ∈ I.times,
    DifferentiableAt ℝ (I.K j w) t ∧
    |B.coeff j w| * |deriv (I.K j w) t - I.leading j w t| ≤ L * I.cost t

lemma stage_expansion_of_rate (B : StageSetup P C₀)
    (j : StageKind) (w : Bool) (hr : B.Uniform (B.ProductRate j w)) :
    B.Uniform (B.Expansion j w) := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  have hC : 0 ≤ C₀ := by linarith [B.one]
  unfold StageSetup.Uniform
  filter_upwards [hw, hr, eventually_ge_atTop
    (|B.coeff j w| * (D ^ 20 * (2 * C₀) + C₀))] with L hW hR hL
  intro I hn hs t ht
  obtain ⟨hd, he⟩ := hR I hn hs t ht
  refine ⟨hd, ?_, he⟩
  have hb := I.K_bound hC hD (hW I hn hs) j w ht
  have hx := I.X_nonneg
  have hy := I.Y_nonneg t
  have hn' := I.n_pos
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

end StageWork

end

end DiffusionWaves
