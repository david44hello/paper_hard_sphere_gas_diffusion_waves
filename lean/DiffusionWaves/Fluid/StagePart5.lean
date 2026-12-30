-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePure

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

lemma stage_gradient_products (B : StageSetup P C₀) (w : Bool) :
    B.Uniform (B.Expansion .grad w) := by
  exact stage_expansion_of_rate B .grad w (stage_gradient_rate B w)

lemma stage_mixed_products (B : StageSetup P C₀) (w : Bool) :
    B.Uniform (B.Expansion .mixed w) := by
  exact stage_expansion_of_rate B .mixed w (stage_mixed_rate B w)

lemma stage_pure_products (B : StageSetup P C₀) (w : Bool) :
    B.Uniform (B.Expansion .pure w) := by
  exact stage_expansion_of_rate B .pure w (stage_pure_rate B w)

lemma stage_K₁ (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I L
      (B.correction I .grad true) (B.main I .grad true)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_gradient_products B true] with L h
  intro I hn hs
  exact stageControl_of_expansion B I .grad true L (h I hn hs)

lemma stage_K₂ (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I L
      (B.correction I .grad false) (B.main I .grad false)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_gradient_products B false] with L h
  intro I hn hs
  exact stageControl_of_expansion B I .grad false L (h I hn hs)

lemma stage_K₃ (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I L
      (B.correction I .mixed true) (B.main I .mixed true)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_mixed_products B true] with L h
  intro I hn hs
  exact stageControl_of_expansion B I .mixed true L (h I hn hs)

lemma stage_K₄ (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I L
      (B.correction I .mixed false) (B.main I .mixed false)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_mixed_products B false] with L h
  intro I hn hs
  exact stageControl_of_expansion B I .mixed false L (h I hn hs)

lemma stage_K₅ (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I L
      (B.correction I .pure true) (B.main I .pure true)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_pure_products B true] with L h
  intro I hn hs
  exact stageControl_of_expansion B I .pure true L (h I hn hs)

lemma stage_K₆ (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I L
      (B.correction I .pure false) (B.main I .pure false)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_pure_products B false] with L h
  intro I hn hs
  exact stageControl_of_expansion B I .pure false L (h I hn hs)

def stageSix (f : StageKind → Bool → ℝ → ℝ) : ℝ → ℝ :=
  f .grad true + f .grad false + f .mixed true + f .mixed false +
    f .pure true + f .pure false

lemma stage_products (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageControl I (6 * L)
      (stageSix (B.correction I)) (stageSix (B.main I))) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_K₁ B, stage_K₂ B, stage_K₃ B, stage_K₄ B,
    stage_K₅ B, stage_K₆ B] with L h₁ h₂ h₃ h₄ h₅ h₆
  intro I hn hs
  have h := stageControl_add
    (stageControl_add
      (stageControl_add
        (stageControl_add
          (stageControl_add (h₁ I hn hs) (h₂ I hn hs))
          (h₃ I hn hs))
        (h₄ I hn hs))
      (h₅ I hn hs))
    (h₆ I hn hs)
  rw [show L + L + L + L + L + L = 6 * L by ring] at h
  exact h

/- Step 3. The balance. -/

namespace StageSetup

def energy (B : StageSetup P C₀) (I : StageSlab P C₀) (t : ℝ) :=
  B.A * ∫ y,
    (B.η (I.F.rp P t y) (I.F.rm P t y) * I.weight true t y +
      B.η (-I.F.rm P t y) (-I.F.rp P t y) * I.weight false t y)

def functional (B : StageSetup P C₀) (I : StageSlab P C₀) :=
  B.energy I + stageSix (B.correction I)

def source (B : StageSetup P C₀) (I : StageSlab P C₀) (t : ℝ) :=
  B.A * (
    (20 * Real.sqrt P.γ / (2 * P.cp)) *
      (I.reflection true t + I.selfTerm true t -
        I.reflection false t - I.selfTerm false t) -
    20 * 19 * (P.μ₁ / 2 - (P.γ - 1) * P.α / 2) *
      (I.cross true t + I.cross false t))

lemma cancellation (B : StageSetup P C₀) (I : StageSlab P C₀) (t : ℝ) :
    B.source I t + stageSix (B.main I) t = 0 := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  have hp : 0 < P.cp := by
    unfold FluidPar.cp
    exact div_pos hγ (sub_pos.mpr P.one_lt_γ)
  simp only [source, stageSix, Pi.add_apply, main, coeff,
    StageSlab.leading, stageSign, if_true, Bool.false_eq_true, if_false]
  field_simp
  <;> ring

def EnergyEstimate (B : StageSetup P C₀) (L : ℝ)
    (I : StageSlab P C₀) : Prop :=
  ∀ t ∈ I.times,
    DifferentiableAt ℝ (B.energy I) t ∧
    2 * I.Y t ≤ B.energy I t ∧ B.energy I t ≤ L * I.Y t ∧
    deriv (B.energy I) t + I.d t ≤ B.source I t + L * I.cost t

end StageSetup

lemma stage_sum_pow (x y : ℝ) :
    (|x| + |y|) ^ 20 ≤ 2 ^ 20 * (x ^ 20 + y ^ 20) := by
  rcases le_total |x| |y| with h | h
  · have h₁ : |x| + |y| ≤ 2 * |y| := by linarith only [h]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 20
    rw [mul_pow, stage_even_pow] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have h₁ : |x| + |y| ≤ 2 * |x| := by linarith only [h]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 20
    rw [mul_pow, stage_even_pow] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))

namespace StageSetup

lemma A_pos (B : StageSetup P C₀) : 0 < B.A := by
  have hμ := P.μ₁_pos
  unfold A
  positivity

def energyRadius (B : StageSetup P C₀) :=
  min (B.ρ / 2) (1 / (B.A * (|B.G| + 1) * 2 ^ 20))

lemma energyRadius_pos (B : StageSetup P C₀) :
    0 < B.energyRadius := by
  have hρ := B.ρ_pos
  have hA := B.A_pos
  unfold energyRadius
  positivity

lemma energy_domain (B : StageSetup P C₀) {x y : ℝ}
    (h : |x| + |y| ≤ B.energyRadius) :
    x ∈ Ioo (-B.ρ) B.ρ ∧ y ∈ Ioo (-B.ρ) B.ρ := by
  have h₁ := h.trans (min_le_left _ _)
  have hx : |x| < B.ρ := by
    linarith only [h₁, B.ρ_pos, abs_nonneg y]
  have hy : |y| < B.ρ := by
    linarith only [h₁, B.ρ_pos, abs_nonneg x]
  exact ⟨abs_lt.mp hx, abs_lt.mp hy⟩

lemma energy_atom (B : StageSetup P C₀) {x y w : ℝ}
    (hr : |x| + |y| ≤ B.energyRadius)
    (hw : Real.exp (-B.Cs) ≤ w) (hw' : w ≤ 1) :
    4 * x ^ 20 - (x ^ 20 + y ^ 20) ≤ B.A * (B.η x y * w) ∧
    B.A * (B.η x y * w) ≤ B.A * x ^ 20 + (x ^ 20 + y ^ 20) := by
  have hA := B.A_pos
  have hw₀ := (Real.exp_pos _).trans_le hw
  obtain ⟨hx, hy⟩ := B.energy_domain hr
  have hη := (B.entropy.main x hx y hy).1
  have hr' := hr.trans (min_le_right _ _)
  have hsmall : B.A * (|B.G| + 1) * 2 ^ 20 * (|x| + |y|) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity :
      0 < B.A * (|B.G| + 1) * 2 ^ 20)).mp hr'
    linarith only [h]
  have hG : B.G ≤ |B.G| + 1 := by linarith [le_abs_self B.G]
  have h₁ : |B.η x y - x ^ 20| ≤
      (|B.G| + 1) * (|x| + |y|) ^ 21 :=
    hη.trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have h₂ : B.A * |B.η x y - x ^ 20| ≤ x ^ 20 + y ^ 20 := by
    calc
      _ ≤ B.A * ((|B.G| + 1) * (|x| + |y|) ^ 21) :=
        mul_le_mul_of_nonneg_left h₁ hA.le
      _ = (B.A * (|B.G| + 1) * (|x| + |y|)) *
          (|x| + |y|) ^ 20 := by ring
      _ ≤ (B.A * (|B.G| + 1) * (|x| + |y|)) *
          (2 ^ 20 * (x ^ 20 + y ^ 20)) :=
        mul_le_mul_of_nonneg_left (stage_sum_pow x y) (by positivity)
      _ = (B.A * (|B.G| + 1) * 2 ^ 20 * (|x| + |y|)) *
          (x ^ 20 + y ^ 20) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmall
  have he : |B.A * ((B.η x y - x ^ 20) * w)| ≤ x ^ 20 + y ^ 20 := by
    rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hw₀, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hw').trans h₂
  have hl : 4 ≤ B.A * w := by
    calc
      4 ≤ B.A * Real.exp (-B.Cs) := by
        have hμ := inv_pos.mpr P.μ₁_pos
        unfold A
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith only [hμ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hA.le
  have hu : B.A * w ≤ B.A := mul_le_of_le_one_right hA.le hw'
  have hl' := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ x ^ 20)
  have hu' := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x ^ 20)
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  constructor <;> nlinarith only [hl', hu', he₁, he₂]

def density (B : StageSetup P C₀) (I : StageSlab P C₀)
    (t y : ℝ) :=
  B.A * (B.η (I.F.rp P t y) (I.F.rm P t y) * I.weight true t y +
    B.η (-I.F.rm P t y) (-I.F.rp P t y) * I.weight false t y)

lemma density_bounds (B : StageSetup P C₀) (I : StageSlab P C₀)
    (hs : I.SmoothBound B.Cs) {t : ℝ} (ht : t ∈ I.times) (y : ℝ)
    (hr : |I.F.rp P t y| + |I.F.rm P t y| ≤ B.energyRadius) :
    2 * (I.F.rp P t y ^ 20 + I.F.rm P t y ^ 20) ≤ B.density I t y ∧
    B.density I t y ≤ (B.A + 2) *
      (I.F.rp P t y ^ 20 + I.F.rm P t y ^ 20) := by
  have hr' : |-I.F.rm P t y| + |-I.F.rp P t y| ≤ B.energyRadius := by
    rw [abs_neg, abs_neg, add_comm]
    exact hr
  obtain ⟨hp₁, hp₂⟩ := B.energy_atom hr
    (I.weight_lower hs ht true y) (I.weight_le_one true t y)
  obtain ⟨hm₁, hm₂⟩ := B.energy_atom hr'
    (I.weight_lower hs ht false y) (I.weight_le_one false t y)
  have he₁ : (-I.F.rm P t y) ^ 20 = I.F.rm P t y ^ 20 := by ring
  have he₂ : (-I.F.rp P t y) ^ 20 = I.F.rp P t y ^ 20 := by ring
  rw [he₁, he₂] at hm₁ hm₂
  unfold density
  constructor <;> linarith only [hp₁, hp₂, hm₁, hm₂]

lemma density_measurable (B : StageSetup P C₀)
    (I : StageSlab P C₀) {D : ℝ} (hw : I.Waves D)
    {t : ℝ} (ht : t ∈ I.times)
    (hr : ∀ y, |I.F.rp P t y| + |I.F.rm P t y| ≤ B.energyRadius) :
    Measurable (B.density I t) := by
  have hp : Continuous (I.F.rp P t) := (hw t ht true).1
  have hm : Continuous (I.F.rm P t) := (hw t ht false).1
  have hc := B.entropy.smooth_η.continuousOn
  have hopen : IsOpen (Ioo (-B.ρ) B.ρ ×ˢ Ioo (-B.ρ) B.ρ) :=
    isOpen_Ioo.prod isOpen_Ioo
  have h₁ : Continuous (fun y => B.η (I.F.rp P t y) (I.F.rm P t y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hmem : (I.F.rp P t y, I.F.rm P t y) ∈
        Ioo (-B.ρ) B.ρ ×ˢ Ioo (-B.ρ) B.ρ := B.energy_domain (hr y)
    exact ContinuousAt.comp (f := fun y => (I.F.rp P t y, I.F.rm P t y)) (hc.continuousAt (hopen.mem_nhds hmem))
      (hp.continuousAt.prodMk_nhds hm.continuousAt)
  have h₂ : Continuous (fun y => B.η (-I.F.rm P t y) (-I.F.rp P t y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hr' : |-I.F.rm P t y| + |-I.F.rp P t y| ≤ B.energyRadius := by
      rw [abs_neg, abs_neg, add_comm]
      exact hr y
    have hmem : (-I.F.rm P t y, -I.F.rp P t y) ∈
        Ioo (-B.ρ) B.ρ ×ˢ Ioo (-B.ρ) B.ρ := B.energy_domain hr'
    exact ContinuousAt.comp (f := fun y => (-I.F.rm P t y, -I.F.rp P t y)) (hc.continuousAt (hopen.mem_nhds hmem))
      (hm.neg.continuousAt.prodMk_nhds hp.neg.continuousAt)
  exact measurable_const.mul
    ((h₁.measurable.mul (I.weight_measurable ht true)).add
      (h₂.measurable.mul (I.weight_measurable ht false)))

lemma energy_comparison (B : StageSetup P C₀)
    (I : StageSlab P C₀) {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    (hs : I.SmoothBound B.Cs) {t : ℝ} (ht : t ∈ I.times)
    (hr : ∀ y, |I.F.rp P t y| + |I.F.rm P t y| ≤ B.energyRadius) :
    2 * I.Y t ≤ B.energy I t ∧ B.energy I t ≤ (B.A + 2) * I.Y t := by
  have hi := I.Y_integrable hD hw ht
  have hi₁ := hi.const_mul (2 : ℝ)
  have hi₂ := hi.const_mul (B.A + 2)
  have hb := fun y => B.density_bounds I hs ht y (hr y)
  have hd : Integrable (B.density I t) volume := by
    apply hi₂.mono' (B.density_measurable I hw ht hr).aestronglyMeasurable
    filter_upwards with y
    have h₀ : 0 ≤ B.density I t y :=
      (show 0 ≤ 2 * (I.F.rp P t y ^ 20 + I.F.rm P t y ^ 20) by
        positivity).trans (hb y).1
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    exact (hb y).2
  have hl := integral_mono hi₁ hd (fun y => (hb y).1)
  have hu := integral_mono hd hi₂ (fun y => (hb y).2)
  have he : (∫ y, B.density I t y) = B.energy I t := by
    unfold density energy
    rw [integral_const_mul]
  rw [integral_const_mul, he] at hl
  rw [he, integral_const_mul] at hu
  exact ⟨hl, hu⟩

def EnergyRate (B : StageSetup P C₀) (L : ℝ)
    (I : StageSlab P C₀) : Prop :=
  ∀ t ∈ I.times, DifferentiableAt ℝ (B.energy I) t ∧
    deriv (B.energy I) t + I.d t ≤ B.source I t + L * I.cost t

end StageSetup

end StageWork

end

end DiffusionWaves
