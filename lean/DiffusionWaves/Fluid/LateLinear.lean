-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

private lemma ll_restrict {I J : Set ℝ} {f : ℝ → ℝ≥0∞} (h : I ⊆ J) :
    (∫⁻ x in I, f x) ≤ ∫⁻ x in J, f x :=
  lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl

private lemma ll_mix {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma ll_point_mix {a b f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfg : f ≤ a * g + b * h) :
    ENNReal.ofReal f ≤ ENNReal.ofReal a * ENNReal.ofReal g +
      ENNReal.ofReal b * ENNReal.ofReal h := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  exact (ENNReal.ofReal_le_ofReal hfg).trans ENNReal.ofReal_add_le

private lemma ll_young {x y f g h : ℝ} (hx : 0 < x) (hy : 0 < y)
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

private lemma ll_cs {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma ll_section {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (s : ℝ) : Measurable (f s) := by
  exact hf.comp (measurable_const.prodMk measurable_id)

private lemma ll_sq_meas {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun s => ∫⁻ y, ENNReal.ofReal (f s y ^ 2)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2 ^ 2)) :=
    (hf.pow_const 2).ennreal_ofReal
  exact hm.lintegral_prod_right'

private lemma ll_meas {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun s => ∫⁻ y, ENNReal.ofReal (f s y)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2)) :=
    hf.ennreal_ofReal
  exact hm.lintegral_prod_right'

private lemma ll_mass {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) :
    (∫⁻ y, ENNReal.ofReal (ψ s y)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hψ.mass s hs).1
    (Eventually.of_forall fun y => (hψ.pos s hs y).le)]
  simp [(hψ.mass s hs).2]

private lemma ll_weight_sq {ψ f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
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

private lemma ll_global {P : FluidPar} {C T t B : ℝ} {F : Flow}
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

private lemma ll_zeta_two {ψ z : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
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

private lemma ll_zeta {Ds bs T t y₀ C B : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_mvt {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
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

private lemma ll_fisher_point {f : ℝ → ℝ} (hf : Differentiable ℝ f)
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

private lemma ll_slice_smooth {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) :
    ContDiff ℝ (⊤ : ℕ∞) (ψ s) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (s, y)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp (hψ.smooth.comp hc.contDiffOn
    (fun y _ => ⟨hs, mem_univ y⟩))

private lemma ll_deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ 1 (deriv f) := by
  have h₂ : ContDiff ℝ (1 + 1) f :=
    hf.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) + 1 ≤ ⊤))
  have h := contDiff_succ_iff_deriv.mp h₂
  first
  | exact h.2.2
  | exact h.2

open Real MeasureTheory.Measure in
private lemma ll_exp_integrable :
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

private lemma ll_fisher_majorant {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_fisher_meas {Ds bs T t y₀ a b : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_sup_meas {Ds bs T t y₀ a b B : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_interval_convert {f : ℝ → ℝ} {a b A : ℝ} (hab : a ≤ b)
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

private lemma ll_fisher_integral {Ds bs T t y₀ a b A : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_sup_bounds {Ds bs T t y₀ B : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B) {s : ℝ} (hs : s ∈ Icc T t) :
    0 ≤ (⨆ y, ψ s y) ∧ (⨆ y, ψ s y) ≤ B ∧ ∀ y, ψ s y ≤ ⨆ z, ψ s z := by
  have hba : BddAbove (range (ψ s)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hp s hs y
  have hle : ∀ y, ψ s y ≤ ⨆ z, ψ s z := fun y => le_ciSup hba y
  exact ⟨(hψ.pos s hs 0).le.trans (hle 0), ciSup_le (hp s hs), hle⟩

private lemma ll_sup_integral {Ds bs T t y₀ a b B A : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_sup_l1 {Ds bs T t y₀ a b B H R : ℝ} {β ψ : ℝ → ℝ → ℝ}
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

private lemma ll_pair {Ds bs T t y₀ a b A D x y : ℝ} {β ψ Jst : ℝ → ℝ → ℝ}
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

private lemma ll_split_space {ψ J J₁ J₂ : ℝ → ℝ} {B S : ℝ}
    (hB : 0 ≤ B) (hS : 0 ≤ S) (hp : ∀ y, 0 ≤ ψ y)
    (hpB : ∀ y, ψ y ≤ B) (hpS : ∀ y, ψ y ≤ S)
    (hJ : ∀ y, 0 ≤ J y) (hs : ∀ y, J y ≤ J₁ y + J₂ y)
    (hm : Measurable J₂) :
    (∫⁻ y, ENNReal.ofReal (ψ y * J y ^ 2)) ≤
      ENNReal.ofReal (2 * B) * (∫⁻ y, ENNReal.ofReal (J₂ y ^ 2)) +
      ENNReal.ofReal (2 * S) * (∫⁻ y, ENNReal.ofReal (J₁ y ^ 2)) := by
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2 * B) * ENNReal.ofReal (J₂ y ^ 2) +
        ENNReal.ofReal (2 * S) * ENNReal.ofReal (J₁ y ^ 2) := by
      apply lintegral_mono
      intro y
      apply ll_point_mix (by positivity) (by positivity)
      have h1 : J y ^ 2 ≤ 2 * (J₁ y ^ 2 + J₂ y ^ 2) := by
        apply (pow_le_pow_left₀ (hJ y) (hs y) 2).trans
        nlinarith [sq_nonneg (J₁ y - J₂ y)]
      have h2 := mul_le_mul_of_nonneg_left h1 (hp y)
      have h3 := mul_le_mul_of_nonneg_right (hpB y) (sq_nonneg (J₂ y))
      have h4 := mul_le_mul_of_nonneg_right (hpS y) (sq_nonneg (J₁ y))
      nlinarith
    _ = _ := by
      have hm' : Measurable (fun y => ENNReal.ofReal (2 * B) *
          ENNReal.ofReal (J₂ y ^ 2)) :=
        measurable_const.mul (hm.pow_const 2).ennreal_ofReal
      rw [lintegral_add_left hm',
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma ll_split_time {P : FluidPar} {C T t u a b B M N : ℝ} {F : Flow}
    {Jst ψ J₁ J₂ : ℝ → ℝ → ℝ} {Ds bs y₀ : ℝ} {β : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (hi : Icc a b ⊆ Icc T t) (hu : Icc a b ⊆ Icc u (2 * u))
    (hm₂ : Measurable (Function.uncurry J₂))
    (hsplit : ∀ s ∈ Icc u (2 * u), ∀ y,
      0 ≤ J₁ s y ∧ 0 ≤ J₂ s y ∧ Jst s y ≤ J₁ s y + J₂ s y)
    (h₁ : ∀ s ∈ Icc u (2 * u), (∫⁻ y, ENNReal.ofReal (J₁ s y ^ 2)) ≤ ENNReal.ofReal M)
    (h₂ : (∫⁻ s in Icc u (2 * u), ∫⁻ y, ENNReal.ofReal (J₂ s y ^ 2)) ≤ ENNReal.ofReal M)
    (hS : (∫⁻ s in Icc a b, ENNReal.ofReal (⨆ y, ψ s y)) ≤ ENNReal.ofReal N) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * Jst s y ^ 2)) ≤
      ENNReal.ofReal (2 * B * M + 2 * M * N) := by
  refine ll_mix (by positivity : 0 ≤ 2 * B) (by positivity : 0 ≤ 2 * M) hM hN
    (g := fun s => ∫⁻ y, ENNReal.ofReal (J₂ s y ^ 2))
    (h := fun s => ENNReal.ofReal (⨆ y, ψ s y))
    (ll_sq_meas hm₂).aemeasurable ?_ ((ll_restrict hu).trans h₂) hS
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  obtain ⟨h0, _, hle⟩ := ll_sup_bounds hψ hp (hi hs)
  have hJ : ∀ y, 0 ≤ Jst s y := by
    intro y
    apply le_trans _ (hF.J_le s (hi hs).1 y)
    unfold Flow.absDU Flow.absDR
    positivity
  apply (ll_split_space hB h0 (fun y => (hψ.pos s (hi hs) y).le)
    (hp s (hi hs)) hle hJ (fun y => (hsplit s (hu hs) y).2.2)
    (ll_section hm₂ s)).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ENNReal.ofReal (2 * (⨆ y, ψ s y)) * ENNReal.ofReal M :=
      mul_le_mul_of_nonneg_left (h₁ s (hu hs)) bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (⨆ y, ψ s y)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M)]
      congr 1
      ring

private lemma ll_root_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private lemma ll_root_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private lemma ll_root_half {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2) : ℝ) = 1 / (x ^ (1 / 4 : ℝ)) ^ 2 := by
  rw [Real.rpow_neg hx, ← Real.rpow_mul_natCast hx, one_div]
  norm_num

private def ll_shape (t a b : ℝ) : Prop :=
  b = t ∧ t - a ≤ 1 ∨ 0 < t - b ∧ t - a ≤ 2 * (t - b)

private def ll_bounds (T t B H : ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b, T ≤ a → a ≤ b → b ≤ t → ll_shape t a b →
    (∫ s in a..b, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ B * H ^ 4 ∧
    (∫ s in a..b, (⨆ y, ψ s y) ^ 2) ≤ B * H ^ 4

private noncomputable def ll_area (ψ Jst : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * Jst s y)

private lemma ll_one_dyadic {P : FluidPar} {C Ds bs T t y₀ u a b B H R : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hF : LateFlow P C T F Jst) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B) (hbds : ll_bounds T t B H ψ)
    (hu : T ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (htu : t ≤ 2 * u)
    (hshape : ll_shape t a b) (hlen : b - a ≤ R ^ 4) :
    ll_area ψ Jst a b ≤ ENNReal.ofReal
      ((B + (2 * B * C + 2 * C * (B + 1))) *
        (R / u ^ (1 / 4 : ℝ) * H ^ 3)) := by
  let U := u ^ (1 / 4 : ℝ)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one (hF.one_le.trans hu)
  have hU : 0 < U := by unfold U; positivity
  have hH0 : 0 < H := by linarith
  have hR0 : 0 < R := by linarith
  have ha := hu.trans hua
  obtain ⟨hf, hs⟩ := hbds a b ha hab hbt hshape
  obtain ⟨J₁, J₂, _, hm₂, hsplit, h₁, h₂⟩ := hF.J_split u hu
  have he : C * u ^ (-(1 / 2) : ℝ) = C / U ^ 2 := by
    rw [ll_root_half hu0.le]
    unfold U
    ring
  rw [he] at h₁ h₂
  have hS := ll_sup_l1 hψ ha hab hbt hB hH0 hR0 hlen hp hs
  have hq := ll_split_time hF hψ hB (by positivity : 0 ≤ C / U ^ 2)
    (by positivity : 0 ≤ (B + 1) * (H ^ 2 * R ^ 2)) hp
    (Icc_subset_Icc ha hbt) (Icc_subset_Icc hua (hbt.trans htu))
    hm₂ hsplit h₁ h₂ hS
  have hq' :
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * Jst s y ^ 2)) ≤
        ENNReal.ofReal ((2 * B * C + 2 * C * (B + 1)) * (R * H / U) ^ 2) := by
    apply hq.trans
    apply ENNReal.ofReal_le_ofReal
    have hHR : 1 ≤ H ^ 2 * R ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (one_le_pow₀ hR)
    have hnon : 0 ≤ 2 * B * (C / U ^ 2) := by positivity
    calc
      _ ≤ 2 * B * (C / U ^ 2) * (H ^ 2 * R ^ 2) +
          2 * (C / U ^ 2) * ((B + 1) * (H ^ 2 * R ^ 2)) := by
        exact add_le_add (le_mul_of_one_le_right hnon hHR) le_rfl
      _ = _ := by ring
  have hf' : (∫ s in a..b, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ B * (H ^ 2) ^ 2 := by
    rw [← pow_mul]
    exact hf
  have h := ll_pair hψ ha hab hbt hB
    (by positivity : 0 ≤ 2 * B * C + 2 * C * (B + 1))
    (by positivity : 0 < H ^ 2) (by positivity : 0 < R * H / U) hf' hq'
  unfold ll_area
  apply h.trans
  apply le_of_eq
  congr 1
  change _ = (B + (2 * B * C + 2 * C * (B + 1))) * (R / U * H ^ 3)
  ring

private lemma ll_area_split (ψ Jst : ℝ → ℝ → ℝ) (a b c : ℝ) :
    ll_area ψ Jst a c ≤ ll_area ψ Jst a b + ll_area ψ Jst b c := by
  let f := fun s => ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * Jst s y)
  have hs : Icc a c ⊆ Icc a b ∪ Icc b c := by
    intro s h
    rcases le_total s b with hsb | hbs
    · exact Or.inl ⟨h.1, hsb⟩
    · exact Or.inr ⟨hbs, h.2⟩
  change (∫⁻ s in Icc a c, f s) ≤ (∫⁻ s in Icc a b, f s) + ∫⁻ s in Icc b c, f s
  apply (ll_restrict hs).trans
  rw [← lintegral_add_measure]
  exact lintegral_mono' (Measure.restrict_union_le _ _) le_rfl

private lemma ll_geom_step {K D q W : ℝ} (hq : 1 < q)
    (hK : K = D * q / (q - 1)) :
    D * (q * W) + K * W = K * (q * W) := by
  have hne : q - 1 ≠ 0 := by linarith
  rw [hK]
  field_simp
  <;> ring

private lemma ll_geom {ψ Jst : ℝ → ℝ → ℝ} {u t U H D q : ℝ}
    (hu : u ≤ t) (ht : t ≤ 2 * u) (hU : 1 ≤ U) (hU4 : U ^ 4 = u)
    (hH : 1 ≤ H) (hD : 0 ≤ D) (hq : 1 < q) (hq4 : q ^ 4 = 2)
    (hpiece : ∀ a b R : ℝ, u ≤ a → a ≤ b → b ≤ t → 1 ≤ R →
      ll_shape t a b → b - a ≤ R ^ 4 →
      ll_area ψ Jst a b ≤ ENNReal.ofReal (D * (R / U * H ^ 3))) :
    ll_area ψ Jst u t ≤
      ENNReal.ofReal ((D * q / (q - 1) * q) * H ^ 3) := by
  let K := D * q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hU0 : 0 < U := by linarith
  have hH0 : 0 < H := by linarith
  have hK : 0 ≤ K := by
    unfold K
    exact div_nonneg (mul_nonneg hD hq0.le) (by linarith)
  have hDK : D ≤ K := by
    unfold K
    apply (le_div_iff₀ (by linarith : 0 < q - 1)).mpr
    nlinarith
  have hind : ∀ n : ℕ, ll_area ψ Jst (max u (t - (q ^ n) ^ 4)) t ≤
      ENNReal.ofReal (K * (q ^ n / U * H ^ 3)) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_pow]
      have hle : max u (t - 1) ≤ t := max_le hu (by linarith)
      have hlen : t - max u (t - 1) ≤ 1 := by
        linarith [le_max_right u (t - 1)]
      apply (hpiece (max u (t - 1)) t 1 (le_max_left _ _) hle le_rfl
        le_rfl (Or.inl ⟨rfl, hlen⟩) (by simpa using hlen)).trans
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDK (by positivity))
    | succ n ih =>
      have hn : 1 ≤ q ^ n := one_le_pow₀ hq.le
      have hn' : 1 ≤ q ^ (n + 1) := one_le_pow₀ hq.le
      have hpow : (q ^ (n + 1)) ^ 4 = (q ^ n) ^ 4 * 2 := by
        rw [pow_succ q n, mul_pow, hq4]
      have hpos : 0 < (q ^ n) ^ 4 := by positivity
      by_cases hsmall : t - (q ^ n) ^ 4 ≤ u
      · rw [max_eq_left hsmall] at ih
        have hsmall' : t - (q ^ (n + 1)) ^ 4 ≤ u := by
          rw [hpow]
          linarith
        rw [max_eq_left hsmall']
        apply ih.trans
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ hU0.le
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hq.le
      · have hlarge : u < t - (q ^ n) ^ 4 := lt_of_not_ge hsmall
        rw [max_eq_right hlarge.le] at ih
        let a := max u (t - (q ^ (n + 1)) ^ 4)
        let b := t - (q ^ n) ^ 4
        have hua : u ≤ a := le_max_left _ _
        have hab : a ≤ b := by
          unfold a b
          apply max_le hlarge.le
          rw [hpow]
          linarith
        have hbt : b ≤ t := by unfold b; linarith
        have hta : t - a ≤ (q ^ (n + 1)) ^ 4 := by
          have := le_max_right u (t - (q ^ (n + 1)) ^ 4)
          unfold a
          linarith
        have hshape : ll_shape t a b := by
          right
          unfold b
          rw [hpow] at hta
          constructor <;> linarith
        have hlen : b - a ≤ (q ^ (n + 1)) ^ 4 := by linarith
        have hnew := hpiece a b (q ^ (n + 1)) hua hab hbt hn' hshape hlen
        apply (ll_area_split ψ Jst a b t).trans
        apply (add_le_add hnew ih).trans
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply le_of_eq
        congr 1
        rw [pow_succ]
        have he := ll_geom_step (D := D) (K := K)
          (W := q ^ n / U * H ^ 3) hq rfl
        convert he using 1 <;> ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U hq
  have hex : ∃ n : ℕ, U < q ^ n := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : U < q ^ m := Nat.find_spec hex
  have hm' : q ^ m ≤ q * U := by
    by_cases h0 : m = 0
    · rw [h0, pow_zero]
      exact one_le_mul_of_one_le_of_one_le hq.le hU
    · have hpred : q ^ (m - 1) ≤ U := by
        apply le_of_not_gt
        intro h
        have hle : m ≤ m - 1 := Nat.find_min' hex h
        omega
      have he : m = m - 1 + 1 := by omega
      calc
        q ^ m = q ^ (m - 1) * q := by
          rw [← pow_succ, ← he]
        _ ≤ U * q := mul_le_mul_of_nonneg_right hpred hq0.le
        _ = _ := mul_comm _ _
  have hsize : u ≤ (q ^ m) ^ 4 := by
    rw [← hU4]
    exact pow_le_pow_left₀ hU0.le hm.le 4
  have hcover : t - (q ^ m) ^ 4 ≤ u := by linarith
  have h := hind m
  rw [max_eq_left hcover] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  change K * (q ^ m / U * H ^ 3) ≤ K * q * H ^ 3
  rw [mul_assoc K q]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hU0).mpr hm') (by positivity)) hK

private lemma ll_early {P : FluidPar} {C Ds bs T t y₀ B H : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hH : 1 ≤ H)
    (hF : LateFlow P C T F Jst) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B) (hbds : ll_bounds T t B H ψ)
    (ht : T ≤ t / 2) :
    ll_area ψ Jst T (t / 2) ≤ ENNReal.ofReal ((B + B * C) * H ^ 3) := by
  have hT : 1 ≤ T := hF.one_le
  have ht' : t / 2 ≤ t := by linarith
  have hshape : ll_shape t T (t / 2) := by
    right
    constructor <;> linarith
  have hf := (hbds T (t / 2) le_rfl ht ht' hshape).1
  have hf' : (∫ s in T..t / 2, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ B * (H ^ 2) ^ 2 := by
    rw [← pow_mul]
    exact hf
  have hJ := ll_global hC hB hF hp measurableSet_Icc
    (Icc_subset_Icc (le_refl T) ht')
  have hJ' : (∫⁻ s in Icc T (t / 2), ∫⁻ y, ENNReal.ofReal (ψ s y * Jst s y ^ 2)) ≤
      ENNReal.ofReal (B * C * (1 : ℝ) ^ 2) := by simpa using hJ
  have hH0 : 0 < H := by linarith
  have h := ll_pair hψ le_rfl ht ht' hB (mul_nonneg hB hC)
    (by positivity : 0 < H ^ 2) zero_lt_one hf' hJ'
  unfold ll_area
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ hH (by norm_num : 2 ≤ 3)

private lemma ll_all_dyadic {P : FluidPar} {C Ds bs T t y₀ B H q : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hH : 1 ≤ H) (hq : 1 < q) (hq4 : q ^ 4 = 2)
    (hF : LateFlow P C T F Jst) (ht : T < t) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hp : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B) (hbds : ll_bounds T t B H ψ) :
    ll_area ψ Jst T t ≤ ENNReal.ofReal
      (((B + B * C) + (B + (2 * B * C + 2 * C * (B + 1))) * q / (q - 1) * q) *
        H ^ 3) := by
  let u := max T (t / 2)
  let U := u ^ (1 / 4 : ℝ)
  let D := B + (2 * B * C + 2 * C * (B + 1))
  have hD : 0 ≤ D := by unfold D; positivity
  have hT : 1 ≤ T := hF.one_le
  have hu : T ≤ u := le_max_left _ _
  have hu1 : 1 ≤ u := hT.trans hu
  have hut : u ≤ t := max_le ht.le (by linarith)
  have htu : t ≤ 2 * u := by
    have := le_max_right T (t / 2)
    unfold u
    linarith
  have hU : 1 ≤ U := Real.one_le_rpow hu1 (by norm_num)
  have hU4 : U ^ 4 = u := ll_root_four (by linarith)
  have hlate : ll_area ψ Jst u t ≤ ENNReal.ofReal ((D * q / (q - 1) * q) * H ^ 3) := by
    apply ll_geom hut htu hU hU4 hH hD hq hq4
    intro a b R hua hab hbt hR hshape hlen
    exact ll_one_dyadic hC hB hH hR hF hψ hp hbds hu hua hab hbt htu hshape hlen
  have hearly : ll_area ψ Jst T u ≤ ENNReal.ofReal ((B + B * C) * H ^ 3) := by
    rcases le_total T (t / 2) with h | h
    · unfold u
      rw [max_eq_right h]
      exact ll_early hC hB hH hF hψ hp hbds h
    · unfold u
      rw [max_eq_left h]
      simp [ll_area]
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hH0 : 0 < H := by linarith
  apply (ll_area_split ψ Jst T u t).trans
  apply (add_le_add hearly hlate).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  unfold D
  ring

/-- **Lemma 6.5:** the terms that are linear in `J_*`, in the mean with the weight `ψ`. -/
theorem late_linear (P : FluidPar) {C Ds : ℝ} (hC : 1 ≤ C) (hD : 0 < Ds) : ∃ κ > (0 : ℝ), ∃ C' ≥ (1 : ℝ),
    ∀ (T t bs y₀ e : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ), LateFlow P C T F Jst → T < t →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) → (∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ) → BackDensity Ds bs T t y₀ β ψ →
      ∫ s in T..t, ∫ y, ψ s y * β s y ^ 2 ≤ e → 0 ≤ e →
        (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * Jst s y)) ≤ ENNReal.ofReal (C' * (1 + e) ^ (3 / 4 : ℝ)) ∧
        (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * Jst s y ^ 2)) ≤ ENNReal.ofReal C' ∧
        ∀ ζ₁ ζ₂ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ζ₁) → Measurable (Function.uncurry ζ₂) → (∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y) →
          (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ s y)) ≤ ENNReal.ofReal C →
          (∫⁻ s in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal C →
            (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * (ζ₁ s y + ζ₂ s y))) ≤ ENNReal.ofReal C' := by
  obtain ⟨κ, hκ, B, hB, hback⟩ := backDensity_bounds hD
  let q := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq4 : q ^ 4 = 2 := ll_root_four (by norm_num)
  let L := (B + B * C) + (B + (2 * B * C + 2 * C * (B + 1))) * q / (q - 1) * q
  let Z := B * C + (B + 1) * C
  let C' := max 1 (max L (max (B * C) Z))
  have hL : L ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B * C ≤ C' :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hZ : Z ≤ C' :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 0 ≤ B := by linarith
  refine ⟨κ, hκ, C', le_max_left _ _, ?_⟩
  intro T t bs y₀ e F Jst β ψ hF ht hβ hb hψ he he0
  obtain ⟨hp, hd⟩ := hback bs T t y₀ e β ψ ht hβ hb hψ he he0
  let H := (1 + e) ^ (1 / 4 : ℝ)
  have he1 : 1 ≤ 1 + e := by linarith
  have he' : 0 ≤ 1 + e := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow he1 (by norm_num)
  have hH4 : H ^ 4 = 1 + e := ll_root_four he'
  have hH3 : H ^ 3 = (1 + e) ^ (3 / 4 : ℝ) := ll_root_three he'
  have hbds : ll_bounds T t B H ψ := by
    intro a b ha hab hbt hshape
    rw [hH4]
    exact hd a b ha hab hbt hshape
  refine ⟨?_, ?_, ?_⟩
  · have h := ll_all_dyadic hC0 hB0 hH hq hq4 hF ht hψ hp hbds
    change ll_area ψ Jst T t ≤ ENNReal.ofReal (C' * (1 + e) ^ (3 / 4 : ℝ))
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    rw [hH3]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  · exact (ll_global hC0 hB0 hF hp measurableSet_Icc (Subset.rfl)).trans
      (ENNReal.ofReal_le_ofReal hBC)
  · intro ζ₁ ζ₂ hm₁ hm₂ hz hz₁ hz₂
    exact (ll_zeta hC0 hB0 hψ hp ζ₁ ζ₂ hm₁ hm₂ hz hz₁ hz₂).trans
      (ENNReal.ofReal_le_ofReal hZ)

end DiffusionWaves
