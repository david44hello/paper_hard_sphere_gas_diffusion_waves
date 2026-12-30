-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxA

public import DiffusionWaves.Fluid.BackBounds

public import DiffusionWaves.Fluid.LateDefs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

lemma ll_restrict {I J : Set ℝ} {f : ℝ → ℝ≥0∞} (h : I ⊆ J) :
    (∫⁻ x in I, f x) ≤ ∫⁻ x in J, f x :=
  lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl

lemma ll_mix {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ≥0∞} {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : AEMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal a * g x + ENNReal.ofReal b * h x)
    (hg' : (∫⁻ x, g x ∂μ) ≤ ENNReal.ofReal A)
    (hh' : (∫⁻ x, h x ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (a * A + b * B) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal a * g x + ENNReal.ofReal b * h x ∂μ :=
      lintegral_mono_ae hfg
    _ = ENNReal.ofReal a * (∫⁻ x, g x ∂μ) +
        ENNReal.ofReal b * (∫⁻ x, h x ∂μ) := by
      have hm : AEMeasurable (fun x => ENNReal.ofReal a * g x) μ :=
        aemeasurable_const.mul hg
      rw [lintegral_add_left' hm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal A +
        ENNReal.ofReal b * ENNReal.ofReal B :=
      add_le_add (mul_le_mul_of_nonneg_left hg' bot_le)
        (mul_le_mul_of_nonneg_left hh' bot_le)
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg ha hA) (mul_nonneg hb hB),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

lemma ll_point_mix {a b f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfg : f ≤ a * g + b * h) :
    ENNReal.ofReal f ≤ ENNReal.ofReal a * ENNReal.ofReal g +
      ENNReal.ofReal b * ENNReal.ofReal h := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  exact (ENNReal.ofReal_le_ofReal hfg).trans ENNReal.ofReal_add_le

lemma ll_young {x y f g h : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hf : f ^ 2 ≤ g * h) :
    ENNReal.ofReal f ≤ ENNReal.ofReal (y / x) * ENNReal.ofReal g +
      ENNReal.ofReal (x / y) * ENNReal.ofReal h := by
  apply ll_point_mix (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    f ^ 2 ≤ g * h := hf
    _ = (y / x * g) * (x / y * h) := by field_simp
    _ ≤ (y / x * g + x / y * h) ^ 2 := by
      have hp : 0 ≤ (y / x * g) * (x / y * h) := by positivity
      nlinarith [sq_nonneg (y / x * g), sq_nonneg (x / y * h)]

lemma ll_cs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ≥0∞} {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : AEMeasurable g μ)
    (hfg : ∀ᵐ z ∂μ, f z ≤ ENNReal.ofReal (y / x) * g z +
      ENNReal.ofReal (x / y) * h z)
    (hg' : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal (A * x ^ 2))
    (hh' : (∫⁻ z, h z ∂μ) ≤ ENNReal.ofReal (B * y ^ 2)) :
    (∫⁻ z, f z ∂μ) ≤ ENNReal.ofReal ((A + B) * (x * y)) := by
  have h := ll_mix (by positivity : 0 ≤ y / x) (by positivity : 0 ≤ x / y)
    (by positivity : 0 ≤ A * x ^ 2) (by positivity : 0 ≤ B * y ^ 2)
    hg hfg hg' hh'
  convert h using 2
  field_simp
  <;> ring

lemma ll_section {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (s : ℝ) : Measurable (f s) := by
  exact hf.comp (measurable_const.prodMk measurable_id)

lemma ll_sq_meas {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun s => ∫⁻ y, ENNReal.ofReal (f s y ^ 2)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2 ^ 2)) :=
    (hf.pow_const 2).ennreal_ofReal
  exact hm.lintegral_prod_right'

lemma ll_meas {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun s => ∫⁻ y, ENNReal.ofReal (f s y)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2)) :=
    hf.ennreal_ofReal
  exact hm.lintegral_prod_right'

lemma ll_mass {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) :
    (∫⁻ y, ENNReal.ofReal (ψ s y)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hψ.mass s hs).1
    (Eventually.of_forall fun y => (hψ.pos s hs y).le)]
  simp [(hψ.mass s hs).2]

lemma ll_weight_sq {ψ f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ y, ψ y ≤ B) :
    (∫⁻ y, ENNReal.ofReal (ψ y * f y ^ 2)) ≤
      ENNReal.ofReal B * (∫⁻ y, ENNReal.ofReal (f y ^ 2)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (ψ y * f y ^ 2) ≤
    ENNReal.ofReal B * ENNReal.ofReal (f y ^ 2)
  rw [← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hp y) (sq_nonneg _))

lemma ll_global {P : FluidPar} {C T t B : ℝ} {F : Flow}
    {Jst ψ : ℝ → ℝ → ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : LateFlow P C T F Jst)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc T t) :
    (∫⁻ s in I, ∫⁻ y, ENNReal.ofReal (ψ s y * Jst s y ^ 2)) ≤
      ENNReal.ofReal (B * C) := by
  rw [ENNReal.ofReal_mul hB]
  calc
    _ ≤ ∫⁻ s in I, ENNReal.ofReal B *
        (∫⁻ y, ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hI] with s hs
      apply (ll_weight_sq hB (hp s (hsub hs))).trans
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
    _ = ENNReal.ofReal B *
        (∫⁻ s in I, ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hI' : I ⊆ Ici T := hsub.trans Icc_subset_Ici_self
      exact (ll_restrict (f := fun s =>
        ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2)) hI').trans hF.J_total

lemma ll_zeta_two {ψ z : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ y, 0 ≤ ψ y) (hp' : ∀ y, ψ y ≤ B)
    (hm : Measurable ψ) (hz : Measurable z)
    (hmass : (∫⁻ y, ENNReal.ofReal (ψ y)) = 1) :
    (∫⁻ y, ENNReal.ofReal (ψ y * z y)) ≤
      ENNReal.ofReal (B + 1) * (∫⁻ y, ENNReal.ofReal (z y ^ 2)) ^ (1 / 2 : ℝ) := by
  let M := ∫⁻ y, ENNReal.ofReal (z y ^ 2)
  have hψ2 : (∫⁻ y, ENNReal.ofReal (ψ y ^ 2)) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (ψ y) := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (ψ y ^ 2) ≤
          ENNReal.ofReal B * ENNReal.ofReal (ψ y)
        rw [← ENNReal.ofReal_mul hB, pow_two]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hp' y) (hp y))
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]
  by_cases htop : M = ∞
  · change _ ≤ ENNReal.ofReal (B + 1) * M ^ (1 / 2 : ℝ)
    have hb : ENNReal.ofReal (B + 1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hb]
    exact le_top
  by_cases hzero : M = 0
  · have hz0 : (fun y => ENNReal.ofReal (z y ^ 2)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff ((hz.pow_const 2).ennreal_ofReal)).mp hzero
    have hprod : (∫⁻ y, ENNReal.ofReal (ψ y * z y)) = 0 := by
      apply (lintegral_eq_zero_iff (hm.mul hz).ennreal_ofReal).mpr
      filter_upwards [hz0] with y hy
      change ENNReal.ofReal (z y ^ 2) = 0 at hy
      have hzy : z y = 0 := by
        have := ENNReal.ofReal_eq_zero.mp hy
        nlinarith [sq_nonneg (z y)]
      simp [hzy]
    rw [hprod]
    exact bot_le
  let r := Real.sqrt M.toReal
  have hr : 0 < r := Real.sqrt_pos.2 (ENNReal.toReal_pos hzero htop)
  have hr2 : r ^ 2 = M.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hm2 : M = ENNReal.ofReal (1 * r ^ 2) := by
    rw [one_mul, hr2, ENNReal.ofReal_toReal htop]
  have hcs : (∫⁻ y, ENNReal.ofReal (ψ y * z y)) ≤
      ENNReal.ofReal ((B + 1) * (1 * r)) := by
    refine ll_cs (x := 1) (y := r) (A := B) (B := 1)
      (g := fun y => ENNReal.ofReal (ψ y ^ 2))
      (h := fun y => ENNReal.ofReal (z y ^ 2))
      (by norm_num) hr hB (by norm_num)
      (hm.pow_const 2).ennreal_ofReal.aemeasurable ?_ ?_ ?_
    · exact Eventually.of_forall fun y =>
        ll_young (by norm_num) hr (sq_nonneg _) (sq_nonneg _) (by rw [mul_pow])
    · simpa using hψ2
    · exact hm2.le
  have hr' : ENNReal.ofReal r = M ^ (1 / 2 : ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (show 0 ≤ M.toReal from ENNReal.toReal_nonneg)
      (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_toReal htop]
  rw [one_mul, ENNReal.ofReal_mul (by linarith : 0 ≤ B + 1), hr'] at hcs
  exact hcs

lemma ll_zeta {Ds bs T t y₀ C B : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (ζ₁ ζ₂ : ℝ → ℝ → ℝ) (hm₁ : Measurable (Function.uncurry ζ₁))
    (hm₂ : Measurable (Function.uncurry ζ₂))
    (hz : ∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y)
    (hz₁ : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ s y)) ≤ ENNReal.ofReal C)
    (hz₂ : (∫⁻ s in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal C) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * (ζ₁ s y + ζ₂ s y))) ≤
      ENNReal.ofReal (B * C + (B + 1) * C) := by
  refine ll_mix hB (by linarith : 0 ≤ B + 1) hC hC
    (g := fun s => ∫⁻ y, ENNReal.ofReal (ζ₁ s y))
    (h := fun s => (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ))
    (ll_meas hm₁).aemeasurable ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hcont : Continuous (ψ s) := by
      have hc : Continuous (fun y : ℝ => (s, y)) :=
        continuous_const.prodMk continuous_id
      exact hψ.smooth.continuousOn.comp_continuous hc
        (fun y => ⟨hs, mem_univ y⟩)
    have h2 := ll_zeta_two hB (fun y => (hψ.pos s hs y).le) (hp s hs)
      hcont.measurable (ll_section hm₂ s) (ll_mass hψ hs)
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (ζ₁ s y) +
          ENNReal.ofReal (ψ s y * ζ₂ s y) := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (ψ s y * (ζ₁ s y + ζ₂ s y)) ≤
          ENNReal.ofReal B * ENNReal.ofReal (ζ₁ s y) +
            ENNReal.ofReal (ψ s y * ζ₂ s y)
        rw [← ENNReal.ofReal_mul hB]
        apply le_trans _ ENNReal.ofReal_add_le
        apply ENNReal.ofReal_le_ofReal
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (hp s hs y)
          (hz s hs.1 y).1) le_rfl
      _ = ENNReal.ofReal B * (∫⁻ y, ENNReal.ofReal (ζ₁ s y)) +
          (∫⁻ y, ENNReal.ofReal (ψ s y * ζ₂ s y)) := by
        have hm : Measurable (fun y => ENNReal.ofReal B * ENNReal.ofReal (ζ₁ s y)) :=
          measurable_const.mul (ll_section hm₁ s).ennreal_ofReal
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add le_rfl h2
  · exact (ll_restrict (Icc_subset_Ici_self : Icc T t ⊆ Ici T)).trans hz₁
  · exact (ll_restrict (Icc_subset_Ici_self : Icc T t ⊆ Ici T)).trans hz₂

lemma ll_mvt {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    ∃ z, |z - x| ≤ |y - x| ∧ f y - f x = deriv f z * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      hf.differentiableOn
    refine ⟨z, ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hz.1), abs_of_pos (sub_pos.mpr h)]
      linarith [hz.2]
    · try rw [slope_def_field] at he
      exact ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm
  · subst y
    exact ⟨x, le_rfl, by simp⟩
  · obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      hf.differentiableOn
    refine ⟨z, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.mpr hz.2), abs_of_neg (sub_neg.mpr h)]
      linarith [hz.1]
    · try rw [slope_def_field] at he
      have ha := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
      linarith

lemma ll_fisher_point {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hp : ∀ x, 0 < f x)
    (x : ℝ) {L : ℝ} (hL : 0 < L) (hd : |deriv f x| ≤ L)
    (hdd : ∀ z, |z - x| ≤ 1 → |deriv (deriv f) z| ≤ L) :
    deriv f x ^ 2 / f x ≤ 4 * L := by
  let v := -deriv f x / (2 * L)
  have hv : |v| ≤ 1 := by
    unfold v
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * L)]
    exact (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr (by linarith)
  have hv' : deriv f x = -(2 * L * v) := by
    unfold v
    field_simp
    <;> ring
  obtain ⟨z, hz, he⟩ := ll_mvt hf x (x + v)
  rw [add_sub_cancel_left] at hz he
  obtain ⟨w, hw, he'⟩ := ll_mvt hf' x z
  have hb : |deriv f z - deriv f x| ≤ L * |v| := by
    rw [he', abs_mul]
    exact mul_le_mul (hdd w (hw.trans (hz.trans hv))) hz (abs_nonneg _) hL.le
  have herr : (deriv f z - deriv f x) * v ≤ L * v ^ 2 := by
    calc
      _ ≤ |(deriv f z - deriv f x) * v| := le_abs_self _
      _ = |deriv f z - deriv f x| * |v| := abs_mul _ _
      _ ≤ L * |v| * |v| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = _ := by rw [mul_assoc, ← pow_two, sq_abs]
  have hsmall : L * v ^ 2 ≤ f x := by
    rw [hv'] at herr
    nlinarith [hp (x + v)]
  apply (div_le_iff₀ (hp x)).mpr
  calc
    _ = 4 * L * (L * v ^ 2) := by rw [hv']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)

lemma ll_slice_smooth {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) :
    ContDiff ℝ (⊤ : ℕ∞) (ψ s) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (s, y)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp (hψ.smooth.comp hc.contDiffOn
    (fun y _ => ⟨hs, mem_univ y⟩))

lemma ll_deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ 1 (deriv f) := by
  have h₂ : ContDiff ℝ (1 + 1) f :=
    hf.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) + 1 ≤ ⊤))
  have h := contDiff_succ_iff_deriv.mp h₂
  first
  | exact h.2.2
  | exact h.2

open Real MeasureTheory.Measure in
lemma ll_exp_integrable :
    Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
  let g := (Iic (0 : ℝ)).indicator Real.exp
  have hg : Integrable g volume :=
    (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
  have hg' : Integrable (fun x : ℝ => g (-x)) volume := by
    first
    | exact hg.comp_neg
    | exact hg.comp_measurePreserving (measurePreserving_neg (volume : Measure ℝ))
  have hgn : ∀ x, 0 ≤ g x := by
    intro x
    simp only [g, Set.indicator]
    split <;> positivity
  have hc : Continuous (fun x : ℝ => Real.exp (-|x|)) := by fun_prop
  apply (hg.add hg').mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖Real.exp (-|x|)‖ ≤ g x + g (-x)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total x 0 with hx | hx
    · have he : g x = Real.exp x :=
        Set.indicator_of_mem (mem_Iic.mpr hx) _
      rw [abs_of_nonpos hx, neg_neg, he]
      exact le_add_of_nonneg_right (hgn _)
    · have he : g (-x) = Real.exp (-x) :=
        Set.indicator_of_mem (mem_Iic.mpr (neg_nonpos.mpr hx)) _
      rw [abs_of_nonneg hx, he]
      exact le_add_of_nonneg_left (hgn _)

lemma ll_fisher_majorant {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧
      ∀ s ∈ Icc T t, ∀ y, dy ψ s y ^ 2 / ψ s y ≤ G y := by
  obtain ⟨D, hD⟩ := hψ.decay
  let K := |D| + 1
  have hK : 0 < K := by unfold K; positivity
  have hDK : D ≤ K := by unfold K; linarith [le_abs_self D]
  refine ⟨fun y => (4 * K * Real.exp 1) * Real.exp (-|y|),
    ll_exp_integrable.const_mul _, ?_⟩
  intro s hs y
  have hc := ll_slice_smooth hψ hs
  have hd : Differentiable ℝ (ψ s) := hc.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv (ψ s)) :=
    (ll_deriv_smooth hc).differentiable (by simp)
  let L := K * Real.exp (1 - |y|)
  have hL : 0 < L := by unfold L; positivity
  have hlocal : ∀ z, |z - y| ≤ 1 →
      |dy ψ s z| ≤ L ∧ |(dy^[2] ψ) s z| ≤ L := by
    intro z hz
    have hzy : |y| ≤ |z| + 1 := by
      have h := abs_add_le z (y - z)
      rw [add_sub_cancel, abs_sub_comm y z] at h
      linarith
    have hbound : D * Real.exp (-|z|) ≤ L := by
      unfold L
      apply le_trans (mul_le_mul_of_nonneg_right hDK (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
    have h := (hD s hs z).trans hbound
    constructor <;> linarith [hψ.pos s hs z, abs_nonneg (dy ψ s z),
      abs_nonneg ((dy^[2] ψ) s z)]
  have h1 : |deriv (ψ s) y| ≤ L := (hlocal y (by simp)).1
  have h2 : ∀ z, |z - y| ≤ 1 → |deriv (deriv (ψ s)) z| ≤ L :=
    fun z hz => (hlocal z hz).2
  have h := ll_fisher_point hd hd' (hψ.pos s hs) y hL h1 h2
  calc
    dy ψ s y ^ 2 / ψ s y ≤ 4 * L := h
    _ = _ := by
      unfold L
      rw [sub_eq_add_neg, Real.exp_add]
      ring

lemma ll_fisher_meas {Ds bs T t y₀ a b : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    AEMeasurable (fun s => ∫ y, dy ψ s y ^ 2 / ψ s y)
      (volume.restrict (Icc a b)) ∧
    AEMeasurable (fun s => ∫⁻ y, ENNReal.ofReal (dy ψ s y ^ 2 / ψ s y))
      (volume.restrict (Icc a b)) := by
  let r : ℝ → ℝ := fun s => max a (min s b)
  have hr : ∀ s, r s ∈ Icc T t := by
    intro s
    exact ⟨ha.trans (le_max_left _ _),
      (max_le hab (min_le_right _ _)).trans hb⟩
  have hr' : ∀ s ∈ Icc a b, r s = s := by
    intro s hs
    unfold r
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hrc : Continuous r := continuous_const.max (continuous_id.min continuous_const)
  let p : ℝ × ℝ → ℝ := fun z => ψ (r z.1) z.2
  let d : ℝ × ℝ → ℝ := fun z => dy ψ (r z.1) z.2
  have hp : Continuous p :=
    hψ.smooth.continuousOn.comp_continuous
      ((hrc.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hr z.1, mem_univ z.2⟩)
  let q : ℝ → ℝ × ℝ → ℝ :=
    fun h z => h⁻¹ * (p (z.1, z.2 + h) - p z)
  have hq : ∀ h, Measurable (q h) := by
    intro h
    have hc : Continuous (fun z : ℝ × ℝ => (z.1, z.2 + h)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hcont : Continuous (q h) :=
      continuous_const.mul ((hp.comp hc).sub hp)
    exact hcont.measurable
  have hlim : ∀ z, Tendsto (fun h => q h z) (𝓝[≠] (0 : ℝ)) (𝓝 (d z)) := by
    intro z
    have hd : HasDerivAt (ψ (r z.1)) (dy ψ (r z.1) z.2) z.2 :=
      ((ll_slice_smooth hψ (hr z.1)).differentiable (by simp) z.2).hasDerivAt
    simpa only [q, p, d, smul_eq_mul, add_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  have hd : Measurable d := by
    refine measurable_of_tendsto_metrizable' (f := q) (𝓝[≠] (0 : ℝ)) hq ?_
    first
    | exact tendsto_pi_nhds.mpr hlim
    | exact hlim
  let G : ℝ × ℝ → ℝ := fun z => d z ^ 2 / p z
  have hG : Measurable G := (hd.pow_const 2).div hp.measurable
  have h₁ : Measurable (fun s : ℝ => ∫ y : ℝ, G (s, y)) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have h₂ : Measurable (fun s : ℝ => ∫⁻ y : ℝ, ENNReal.ofReal (G (s, y))) :=
    hG.ennreal_ofReal.lintegral_prod_right'
  constructor
  · apply h₁.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [G, d, p, hr' s hs]
  · apply h₂.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [G, d, p, hr' s hs]

lemma ll_sup_meas {Ds bs T t y₀ a b B : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B) :
    AEMeasurable (fun s => (⨆ y, ψ s y) ^ 2) (volume.restrict (Icc a b)) := by
  let r : ℝ → ℝ := fun s => max a (min s b)
  have hr : ∀ s, r s ∈ Icc T t := by
    intro s
    exact ⟨ha.trans (le_max_left _ _),
      (max_le hab (min_le_right _ _)).trans hb⟩
  have hrc : Continuous r := continuous_const.max (continuous_id.min continuous_const)
  have hcont : ∀ y, Continuous (fun s => ψ (r s) y) := by
    intro y
    exact hψ.smooth.continuousOn.comp_continuous
      (hrc.prodMk continuous_const) (fun s => ⟨hr s, mem_univ y⟩)
  have hm : Measurable (fun s => ⨆ y, ψ (r s) y) := by
    apply measurable_of_Ioi
    intro c
    have he : (fun s => ⨆ y, ψ (r s) y) ⁻¹' Ioi c =
        ⋃ y, (fun s => ψ (r s) y) ⁻¹' Ioi c := by
      ext s
      simp only [mem_preimage, mem_Ioi, mem_iUnion]
      exact lt_ciSup_iff (show BddAbove (range (ψ (r s))) from
        ⟨B, by rintro _ ⟨y, rfl⟩; exact hp _ (hr s) y⟩)
    rw [he]
    exact (isOpen_iUnion fun y => isOpen_Ioi.preimage (hcont y)).measurableSet
  apply (hm.pow_const 2).aemeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have he : r s = s := by
    unfold r
    rw [min_eq_left hs.2, max_eq_right hs.1]
  simp only [he]

lemma ll_interval_convert {f : ℝ → ℝ} {a b A : ℝ} (hab : a ≤ b)
    (hi : IntegrableOn f (Icc a b)) (hn : ∀ s ∈ Icc a b, 0 ≤ f s)
    (h : (∫ s in a..b, f s) ≤ A) :
    (∫⁻ s in Icc a b, ENNReal.ofReal (f s)) ≤ ENNReal.ofReal A := by
  have hn' : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hn s hs
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn']
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc]
  rwa [intervalIntegral.integral_of_le hab] at h

lemma ll_fisher_integral {Ds bs T t y₀ a b A : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (h : (∫ s in a..b, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ A) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (dy ψ s y ^ 2 / ψ s y)) ≤
      ENNReal.ofReal A := by
  obtain ⟨G, hG, hbound⟩ := ll_fisher_majorant hψ
  let f := fun s y => dy ψ s y ^ 2 / ψ s y
  have hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ f s y := by
    intro s hs y
    exact div_nonneg (sq_nonneg _) (hψ.pos s hs y).le
  have hi : ∀ s ∈ Icc T t, Integrable (f s) volume := by
    intro s hs
    have hc := ll_slice_smooth hψ hs
    have hd := ll_deriv_smooth hc
    have hm : Measurable (f s) :=
      (hd.continuous.measurable.pow_const 2).div hc.continuous.measurable
    apply hG.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn s hs y)]
      exact hbound s hs y
  have hsub : Icc a b ⊆ Icc T t := Icc_subset_Icc ha hb
  have hnon : ∀ s ∈ Icc a b, 0 ≤ ∫ y, f s y := by
    intro s hs
    exact integral_nonneg (hn s (hsub hs))
  have htime : IntegrableOn (fun s => ∫ y, f s y) (Icc a b) := by
    have hc : IntegrableOn (fun _ : ℝ => ∫ y, G y) (Icc a b) :=
      integrableOn_const measure_Icc_lt_top.ne
    apply hc.mono' (ll_fisher_meas hψ ha hab hb).1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon s hs)]
    exact integral_mono (hi s (hsub hs)) hG (hbound s (hsub hs))
  apply le_trans _ (ll_interval_convert hab htime hnon h)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ofReal_integral_eq_lintegral_ofReal (hi s (hsub hs))
    (Eventually.of_forall (hn s (hsub hs)))).ge

lemma ll_sup_bounds {Ds bs T t y₀ B : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B) {s : ℝ} (hs : s ∈ Icc T t) :
    0 ≤ (⨆ y, ψ s y) ∧ (⨆ y, ψ s y) ≤ B ∧ ∀ y, ψ s y ≤ ⨆ z, ψ s z := by
  have hba : BddAbove (range (ψ s)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hp s hs y
  have hle : ∀ y, ψ s y ≤ ⨆ z, ψ s z := fun y => le_ciSup hba y
  exact ⟨(hψ.pos s hs 0).le.trans (hle 0), ciSup_le (hp s hs), hle⟩

lemma ll_sup_integral {Ds bs T t y₀ a b B A : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (h : (∫ s in a..b, (⨆ y, ψ s y) ^ 2) ≤ A) :
    (∫⁻ s in Icc a b, ENNReal.ofReal ((⨆ y, ψ s y) ^ 2)) ≤ ENNReal.ofReal A := by
  have hi : IntegrableOn (fun s => (⨆ y, ψ s y) ^ 2) (Icc a b) := by
    have hc : IntegrableOn (fun _ : ℝ => B ^ 2) (Icc a b) :=
      integrableOn_const measure_Icc_lt_top.ne
    apply hc.mono' (ll_sup_meas hψ ha hab hb hp).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    obtain ⟨h0, h1, _⟩ := ll_sup_bounds hψ hp (Icc_subset_Icc ha hb hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h0 h1 2
  exact ll_interval_convert hab hi (fun _ _ => sq_nonneg _) h

lemma ll_sup_l1 {Ds bs T t y₀ a b B H R : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (hB : 0 ≤ B) (hH : 0 < H) (hR : 0 < R) (hlen : b - a ≤ R ^ 4)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (h : (∫ s in a..b, (⨆ y, ψ s y) ^ 2) ≤ B * H ^ 4) :
    (∫⁻ s in Icc a b, ENNReal.ofReal (⨆ y, ψ s y)) ≤
      ENNReal.ofReal ((B + 1) * (H ^ 2 * R ^ 2)) := by
  refine ll_cs (x := H ^ 2) (y := R ^ 2) (A := B) (B := 1)
    (g := fun s => ENNReal.ofReal ((⨆ y, ψ s y) ^ 2))
    (h := fun _ => ENNReal.ofReal 1)
    (by positivity) (by positivity) hB (by norm_num)
    (ll_sup_meas hψ ha hab hb hp).ennreal_ofReal ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      ll_young (by positivity) (by positivity) (sq_nonneg _) (by norm_num)
        (by rw [mul_one])
  · rw [← pow_mul]
    exact ll_sup_integral hψ ha hab hb hp h
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [ENNReal.ofReal_one, one_mul, ← pow_mul]
    exact ENNReal.ofReal_le_ofReal hlen

lemma ll_pair {Ds bs T t y₀ a b A D x y : ℝ} {β ψ Jst : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hx : 0 < x) (hy : 0 < y)
    (hf : (∫ s in a..b, ∫ z, dy ψ s z ^ 2 / ψ s z) ≤ A * x ^ 2)
    (hJ : (∫⁻ s in Icc a b, ∫⁻ z, ENNReal.ofReal (ψ s z * Jst s z ^ 2)) ≤
      ENNReal.ofReal (D * y ^ 2)) :
    (∫⁻ s in Icc a b, ∫⁻ z, ENNReal.ofReal (|dy ψ s z| * Jst s z)) ≤
      ENNReal.ofReal ((A + D) * (x * y)) := by
  refine ll_cs hx hy hA hD
    (g := fun s => ∫⁻ z, ENNReal.ofReal (dy ψ s z ^ 2 / ψ s z))
    (h := fun s => ∫⁻ z, ENNReal.ofReal (ψ s z * Jst s z ^ 2))
    (ll_fisher_meas hψ ha hab hb).2 ?_ (ll_fisher_integral hψ ha hab hb hf) hJ
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs' := Icc_subset_Icc ha hb hs
  have hc := ll_slice_smooth hψ hs'
  have hd := ll_deriv_smooth hc
  have hm : Measurable (fun z => ENNReal.ofReal (dy ψ s z ^ 2 / ψ s z)) :=
    ((hd.continuous.measurable.pow_const 2).div hc.continuous.measurable).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (y / x) * ENNReal.ofReal (dy ψ s z ^ 2 / ψ s z) +
        ENNReal.ofReal (x / y) * ENNReal.ofReal (ψ s z * Jst s z ^ 2) := by
      apply lintegral_mono
      intro z
      have hp := hψ.pos s hs' z
      apply ll_young hx hy (div_nonneg (sq_nonneg _) hp.le)
        (mul_nonneg hp.le (sq_nonneg _))
      rw [mul_pow, sq_abs]
      apply le_of_eq
      field_simp
    _ = _ := by
      have hm' : Measurable (fun z => ENNReal.ofReal (y / x) *
          ENNReal.ofReal (dy ψ s z ^ 2 / ψ s z)) :=
        measurable_const.mul hm
      rw [lintegral_add_left hm',
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The integral of `|∂_y ψ|` over a time interval of the length `r` before the last time. -/
lemma bwDyadic {D bs a b y₀ E : ℝ} {β ψ : ℝ → ℝ → ℝ} (hE : 0 ≤ E)
    (hψ : BackDensity D bs a b y₀ β ψ)
    (hf : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (s₂ = b ∧ b - s₁ ≤ 1 ∨ 0 < b - s₂ ∧ b - s₁ ≤ 2 * (b - s₂)) →
      (∫ s in s₁..s₂, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ E) :
    ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ 2 ^ n → r ≤ b - a →
      (∫⁻ s in Icc (b - r) b, ∫⁻ y, ENNReal.ofReal |dy ψ s y|) ≤
        ENNReal.ofReal ((E + 1) * (4 * Real.sqrt r + 2)) := by
  have hone : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
      (s₂ = b ∧ b - s₁ ≤ 1 ∨ 0 < b - s₂ ∧ b - s₁ ≤ 2 * (b - s₂)) →
      (∫⁻ s in Icc s₁ s₂, ∫⁻ y, ENNReal.ofReal |dy ψ s y|) ≤
        ENNReal.ofReal ((E + 1) * Real.sqrt (s₂ - s₁)) := by
    intro s₁ s₂ h₁ h₂ h₃ h₄
    have hy : 0 < Real.sqrt (s₂ - s₁) := Real.sqrt_pos.2 (sub_pos.2 h₂)
    have h := ll_pair (Jst := fun _ _ => 1) hψ h₁ h₂.le h₃ hE zero_le_one one_pos hy
      (by simpa using hf s₁ s₂ h₁ h₂.le h₃ h₄) (by
        rw [one_mul, Real.sq_sqrt (sub_nonneg.2 h₂.le)]
        simp only [one_pow, mul_one]
        calc
          _ ≤ ∫⁻ _s in Icc s₁ s₂, 1 := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (ll_mass hψ (Icc_subset_Icc h₁ h₃ hs)).le
          _ = _ := by simp)
    simpa using h
  intro n
  induction n with
  | zero =>
    intro r hr hr₁ hra
    have h := hone (b - r) b (by linarith) (by linarith) le_rfl
      (Or.inl ⟨rfl, by simpa using hr₁⟩)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sub_sub_cancel]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith [Real.sqrt_nonneg r]
  | succ n ih =>
    intro r hr hr₁ hra
    have h₁ := ih (r / 2) (by linarith) (by rw [pow_succ] at hr₁; linarith) (by linarith)
    have h₂ := hone (b - r) (b - r / 2) (by linarith) (by linarith) (by linarith)
      (Or.inr ⟨by linarith, by linarith⟩)
    rw [show b - r / 2 - (b - r) = r / 2 by ring] at h₂
    have hsub : Icc (b - r) b ⊆ Icc (b - r) (b - r / 2) ∪ Icc (b - r / 2) b := by
      intro s hs
      rcases le_total s (b - r / 2) with h | h
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨h, hs.2⟩
    have hq : 5 * Real.sqrt (r / 2) ≤ 4 * Real.sqrt r := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by linarith)]
      linarith
    calc
      _ ≤ (∫⁻ s in Icc (b - r) (b - r / 2), ∫⁻ y, ENNReal.ofReal |dy ψ s y|) +
          ∫⁻ s in Icc (b - r / 2) b, ∫⁻ y, ENNReal.ofReal |dy ψ s y| :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
      _ ≤ _ := add_le_add h₂ h₁
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith

/-- The integral of `|∂_y ψ|` over all times is at most a multiple of `1 / ε`, and at some early time it is a multiple of `ε`. -/
lemma bwWeight {D A : ℝ} (hD : 0 < D) (hA : 1 ≤ A) :
    ∃ κ > (0 : ℝ), ∃ N ≥ (1 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) (1 / 8), ∀ (t b bs y₀ : ℝ)
      (β ψ : ℝ → ℝ → ℝ), b ∈ Icc (t - ε⁻¹) t →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β)
        (Icc (t - 1 * ε ^ (-2 : ℝ) / 4) b ×ˢ (univ : Set ℝ)) →
      (∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) b, ∀ y, |β s y| ≤ κ) →
      BackDensity D bs (t - 1 * ε ^ (-2 : ℝ) / 4) b y₀ β ψ →
      ∫ s in (t - 1 * ε ^ (-2 : ℝ) / 4)..b, ∫ y, ψ s y * β s y ^ 2 ≤ A →
      (∃ u ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8),
        (∫⁻ y, ENNReal.ofReal |dy ψ u y|) ≤ ENNReal.ofReal (N * ε)) ∧
      (∫⁻ s in Icc (t - 1 * ε ^ (-2 : ℝ) / 4) b, ∫⁻ y, ENNReal.ofReal |dy ψ s y|) ≤
        ENNReal.ofReal (N * ε⁻¹) := by
  obtain ⟨κ, hκ, C, hC, hbounds⟩ := backDensity_bounds hD
  let E := C * (1 + A)
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨κ, hκ, 16 * (E + 1) + 1, by linarith, ?_⟩
  intro ε hε t b bs y₀ β ψ hb hβ hβκ hψ hen
  have he := hε.1
  have he8 := hε.2
  let q := ε⁻¹
  have hq : 8 < q := by
    rw [show (8 : ℝ) = (1 / 8)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) he).2 he8
  have hqe : q * ε = 1 := inv_mul_cancel₀ he.ne'
  have hpow : ε ^ (-2 : ℝ) = q ^ 2 := by
    rw [Real.rpow_neg he.le, Real.rpow_two, inv_pow]
  have hb₁ : t - q ≤ b := hb.1
  have hb₂ : b ≤ t := hb.2
  generalize ha₀ : t - 1 * ε ^ (-2 : ℝ) / 4 = a at hβ hβκ hψ hen ⊢
  have ha : a = t - q ^ 2 / 4 := by rw [← ha₀, hpow, one_mul]
  have hab : a < b := by rw [ha]; nlinarith
  obtain ⟨_, hf⟩ := hbounds bs a b y₀ A β ψ hab hβ hβκ hψ hen (by linarith)
  have hf' : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (s₂ = b ∧ b - s₁ ≤ 1 ∨ 0 < b - s₂ ∧ b - s₁ ≤ 2 * (b - s₂)) →
      (∫ s in s₁..s₂, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ E :=
    fun s₁ s₂ h₁ h₂ h₃ h₄ => (hf s₁ s₂ h₁ h₂ h₃ h₄).1
  constructor
  · let m := (a + b) / 2
    have ham : a < m := by unfold m; linarith
    have hmb : m ≤ b := by unfold m; linarith
    have hlen : q ^ 2 / 16 ≤ m - a := by unfold m; nlinarith
    have hfi := ll_fisher_integral hψ le_rfl ham.le hmb
      (hf' a m le_rfl ham.le hmb (Or.inr ⟨by unfold m; linarith, by unfold m; linarith⟩))
    let x := Real.sqrt (1 / (8 * (m - a)))
    have hma : 0 < m - a := sub_pos.2 ham
    have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
    have hx₂ : x ^ 2 = 1 / (8 * (m - a)) := Real.sq_sqrt (by positivity)
    obtain ⟨u, hu, hI⟩ := qsChoose
      (v := fun s => ∫⁻ y, ENNReal.ofReal (dy ψ s y ^ 2 / ψ s y))
      ham.le le_rfl hE hx (by rw [hx₂]; field_simp) hfi
    have hx₃ : x ^ 2 ≤ 2 * ε ^ 2 := by
      rw [hx₂, div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hlen (sq_nonneg ε)
      have h' : ε ^ 2 * (q ^ 2 / 16) = 1 / 16 := by
        rw [show ε ^ 2 * (q ^ 2 / 16) = (q * ε) ^ 2 / 16 by ring, hqe]
        norm_num
      nlinarith
    have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans hmb⟩
    refine ⟨u, ⟨hu.1, hu.2.trans ?_⟩, ?_⟩
    · rw [hpow, one_mul]
      unfold m
      linarith
    · have hc := ll_slice_smooth hψ hu'
      have hd := ll_deriv_smooth hc
      have hm : Measurable (fun z => ENNReal.ofReal (dy ψ u z ^ 2 / ψ u z)) :=
        ((hd.continuous.measurable.pow_const 2).div hc.continuous.measurable).ennreal_ofReal
      have hmix := ll_mix (μ := (volume : Measure ℝ))
        (f := fun z => ENNReal.ofReal |dy ψ u z|)
        (g := fun z => ENNReal.ofReal (dy ψ u z ^ 2 / ψ u z))
        (h := fun z => ENNReal.ofReal (ψ u z))
        (a := 1 / ε) (b := ε / 1) (A := 8 * (E + 1) * x ^ 2) (B := 1)
        (by positivity) (by positivity) (by positivity) zero_le_one hm.aemeasurable
        (Eventually.of_forall fun z => by
          have hp := hψ.pos u hu' z
          apply ll_young he one_pos (div_nonneg (sq_nonneg _) hp.le) hp.le
          rw [sq_abs]
          apply le_of_eq
          field_simp)
        hI (by rw [ll_mass hψ hu', ENNReal.ofReal_one])
      refine hmix.trans (ENNReal.ofReal_le_ofReal ?_)
      have h₁ : 1 / ε * (8 * (E + 1) * x ^ 2) ≤ 1 / ε * (8 * (E + 1) * (2 * ε ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx₃ (by positivity)) (by positivity)
      have h₂ : 1 / ε * (8 * (E + 1) * (2 * ε ^ 2)) = 16 * (E + 1) * ε := by
        field_simp
        ring
      linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b - a) (one_lt_two : (1 : ℝ) < 2)
    have h := bwDyadic hE hψ hf' n (b - a) (sub_pos.2 hab) hn.le le_rfl
    rw [sub_sub_cancel] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : Real.sqrt (b - a) ≤ q := by
      apply Real.sqrt_le_iff.2
      constructor
      · linarith
      · nlinarith
    change _ ≤ (16 * (E + 1) + 1) * q
    nlinarith

end BecomesWavesAux

end DiffusionWaves
