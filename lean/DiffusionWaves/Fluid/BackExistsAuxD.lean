-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxA

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

/-- The mean of `h(r, y + v x)` over the Gaussian in `x`. -/
def heatAv (D : ℝ) (h : BackPoint → ℝ) (v r y : ℝ) : ℝ :=
  ∫ x, gaussian D x * h (r, y + v * x)

lemma gaussian_integrable₀ {a : ℝ} (ha : 0 < a) : Integrable (gaussian a) volume := by
  simpa using gaussian_integrable ha 0

lemma gaussian_continuous (a : ℝ) : Continuous (gaussian a) := by
  unfold gaussian
  fun_prop

lemma gaussian_nonneg (a x : ℝ) : 0 ≤ gaussian a x := by
  unfold gaussian
  positivity

lemma gaussian_deriv' {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (gaussian a) (-(x / (2 * a)) * gaussian a x) x := by
  unfold gaussian
  have h := (((hasDerivAt_id' x).pow 2).const_mul (-(1 / (4 * a)))).exp.const_mul
    (Real.sqrt (4 * Real.pi * a))⁻¹
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma gaussian_moment {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => x * gaussian a x) volume := by
  have h := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * a))).const_mul
    (Real.sqrt (4 * Real.pi * a))⁻¹
  apply h.congr
  filter_upwards with x
  unfold gaussian
  ring

lemma heatAv_continuous {D : ℝ} (hD : 0 < D) {h : BackPoint → ℝ} (hc : Continuous h)
    {M : ℝ} (hM : ∀ p, |h p| ≤ M) :
    Continuous (fun z : ℝ × ℝ × ℝ => heatAv D h z.1 z.2.1 z.2.2) := by
  have hg := gaussian_continuous D
  unfold heatAv
  apply continuous_of_dominated (bound := fun x => gaussian D x * M)
  · intro z
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro z
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussian_nonneg D x)]
    exact mul_le_mul_of_nonneg_left (hM _) (gaussian_nonneg D x)
  · exact (gaussian_integrable₀ hD).mul_const M
  · filter_upwards with x
    fun_prop

lemma heatAv_parts {D : ℝ} (hD : 0 < D) {h h' : BackPoint → ℝ} (hc : Continuous h)
    (hc' : Continuous h') {M M' : ℝ} (hM : ∀ p, |h p| ≤ M) (hM' : ∀ p, |h' p| ≤ M')
    (hd : ∀ r y, HasDerivAt (fun x => h (r, x)) (h' (r, y)) y) (v r y : ℝ) :
    ∫ x, x * gaussian D x * h (r, y + v * x) = 2 * D * v * heatAv D h' v r y := by
  have hg := gaussian_continuous D
  have hbm : ∀ (f : BackPoint → ℝ), Continuous f → ∀ N, (∀ p, |f p| ≤ N) → ∀ (g : ℝ → ℝ),
      Integrable g volume → Integrable (fun x => g x * f (r, y + v * x)) volume := by
    intro f hf N hN g hgi
    apply hgi.mul_bdd (c := N)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards with x
      exact hN _
  have hu : ∀ x : ℝ, HasDerivAt (fun x => h (r, y + v * x)) (h' (r, y + v * x) * v) x := by
    intro x
    have hi : HasDerivAt (fun x : ℝ => y + v * x) v x := by
      simpa using ((hasDerivAt_id' x).const_mul v).const_add y
    exact (hd r (y + v * x)).comp x hi
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => h (r, y + v * x)) (u' := fun x => h' (r, y + v * x) * v)
    (v := gaussian D) (v' := fun x => -(x / (2 * D)) * gaussian D x)
    (fun x _ => hu x) (fun x _ => gaussian_deriv' hD x)
    (by
      apply ((hbm h hc M hM _ (gaussian_moment hD)).const_mul (-(1 / (2 * D)))).congr
      filter_upwards with x
      simp only [Pi.mul_apply]
      ring)
    (by
      apply ((hbm h' hc' M' hM' _ (gaussian_integrable₀ hD)).const_mul v).congr
      filter_upwards with x
      simp only [Pi.mul_apply]
      ring)
    (by
      apply (hbm h hc M hM _ (gaussian_integrable₀ hD)).congr
      filter_upwards with x
      simp only [Pi.mul_apply]
      ring)
  have h₁ : (∫ x, h (r, y + v * x) * (-(x / (2 * D)) * gaussian D x)) =
      -(1 / (2 * D)) * ∫ x, x * gaussian D x * h (r, y + v * x) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have h₂ : (∫ x, h' (r, y + v * x) * v * gaussian D x) = v * heatAv D h' v r y := by
    unfold heatAv
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [h₁, h₂] at hparts
  have h₃ : 1 / (2 * D) * (∫ x, x * gaussian D x * h (r, y + v * x)) =
      v * heatAv D h' v r y := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)] at h₃
  linarith

lemma heatAv_hasDerivAt {D : ℝ} (hD : 0 < D) {h h' h'' : BackPoint → ℝ} (hc : Continuous h)
    (hc' : Continuous h') (hc'' : Continuous h'') {M M' M'' : ℝ} (hM : ∀ p, |h p| ≤ M)
    (hM' : ∀ p, |h' p| ≤ M') (hM'' : ∀ p, |h'' p| ≤ M'')
    (hd : ∀ r y, HasDerivAt (fun x => h (r, x)) (h' (r, y)) y)
    (hd' : ∀ r y, HasDerivAt (fun x => h' (r, x)) (h'' (r, y)) y) (v r y : ℝ) :
    HasDerivAt (fun w => heatAv D h w r y) (2 * D * v * heatAv D h'' v r y) v := by
  have hg := gaussian_continuous D
  rw [← heatAv_parts hD hc' hc'' hM' hM'' hd' v r y]
  unfold heatAv
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => gaussian D x * h (r, y + w * x))
    (F' := fun w x => x * gaussian D x * h' (r, y + w * x))
    (bound := fun x => ‖x * gaussian D x‖ * M') (μ := volume) (x₀ := v)
    (show (univ : Set ℝ) ∈ 𝓝 v from univ_mem) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall (fun w => Continuous.aestronglyMeasurable (by fun_prop))
  · apply (gaussian_integrable₀ hD).mul_bdd (c := M)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards with x
      exact hM _
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall (fun x w _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM' _) (norm_nonneg _)
  · exact (gaussian_moment hD).norm.mul_const M'
  · refine Eventually.of_forall (fun x w _ => ?_)
    have hi : HasDerivAt (fun w : ℝ => y + w * x) x w := by
      simpa using ((hasDerivAt_id' w).mul_const x).const_add y
    have hh := ((hd r (y + w * x)).comp w hi).const_mul (gaussian D x)
    refine HasDerivAt.congr_deriv (f := fun w => gaussian D x * h (r, y + w * x)) hh ?_
    ring

lemma heatAv_zero {D : ℝ} (hD : 0 < D) (h : BackPoint → ℝ) (r y : ℝ) :
    heatAv D h 0 r y = h (r, y) := by
  have hm := gaussian_mass hD 0
  simp only [sub_zero] at hm
  unfold heatAv
  simp only [zero_mul, add_zero]
  rw [integral_mul_const, hm, one_mul]

/-- The heat equation for the mean, integrated over the time. -/
lemma heatAv_time {D : ℝ} (hD : 0 < D) {h h' h'' : BackPoint → ℝ} (hc : Continuous h)
    (hc' : Continuous h') (hc'' : Continuous h'') {M M' M'' : ℝ} (hM : ∀ p, |h p| ≤ M)
    (hM' : ∀ p, |h' p| ≤ M') (hM'' : ∀ p, |h'' p| ≤ M'')
    (hd : ∀ r y, HasDerivAt (fun x => h (r, x)) (h' (r, y)) y)
    (hd' : ∀ r y, HasDerivAt (fun x => h' (r, x)) (h'' (r, y)) y) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (r y : ℝ) :
    heatAv D h (Real.sqrt ρ) r y =
      h (r, y) + D * ∫ z in (0 : ℝ)..ρ, heatAv D h'' (Real.sqrt z) r y := by
  have hcont : ∀ f : BackPoint → ℝ, Continuous f → ∀ N, (∀ p, |f p| ≤ N) →
      Continuous (fun z => heatAv D f (Real.sqrt z) r y) := by
    intro f hf N hN
    exact (heatAv_continuous hD hf hN).comp
      (show Continuous (fun z : ℝ => (Real.sqrt z, r, y)) by fun_prop)
  have hderiv : ∀ z ∈ Ioo 0 ρ, HasDerivAt (fun z => heatAv D h (Real.sqrt z) r y)
      (D * heatAv D h'' (Real.sqrt z) r y) z := by
    intro z hz
    have hs := (Real.hasDerivAt_sqrt hz.1.ne')
    have hh := (heatAv_hasDerivAt hD hc hc' hc'' hM hM' hM'' hd hd' (Real.sqrt z) r y).comp z hs
    have hsp : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    refine HasDerivAt.congr_deriv (f := fun z => heatAv D h (Real.sqrt z) r y) hh ?_
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ
    (hcont h hc M hM).continuousOn hderiv
    (((hcont h'' hc'' M'' hM'').const_mul D).intervalIntegrable 0 ρ)
  rw [Real.sqrt_zero, heatAv_zero hD, intervalIntegral.integral_const_mul] at hi
  linarith

lemma triangle_swap {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ r in a..b, ∫ z in a..r, K r z = ∫ z in a..b, ∫ r in z..b, K r z := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  let F : ℝ → ℝ → ℝ := fun r z => ({p : ℝ × ℝ | p.2 < p.1}).indicator (Function.uncurry K) (r, z)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have h₁ : IntegrableOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)
        ((volume : Measure ℝ).prod volume) :=
      hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h₂ := h₁.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at h₂
    exact h₂.indicator hset
  have hl : ∀ r ∈ Ioc a b, (∫ z in a..r, K r z) = ∫ z in Ioc a b, F r z := by
    intro r hr
    have he : (fun z => F r z) = (Iio r).indicator (K r) := by
      funext z
      by_cases h : z < r <;> simp [F, h, Function.uncurry]
    rw [he, setIntegral_indicator measurableSet_Iio,
      intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
    congr 2
    ext z
    simp only [mem_Ioo, mem_inter_iff, mem_Ioc, mem_Iio]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, h₂.le.trans hr.2⟩, h₂⟩
    · rintro ⟨⟨h₁, _⟩, h₂⟩
      exact ⟨h₁, h₂⟩
  have hr' : ∀ z ∈ Ioc a b, (∫ r in z..b, K r z) = ∫ r in Ioc a b, F r z := by
    intro z hz
    have he : (fun r => F r z) = (Ioi z).indicator (fun r => K r z) := by
      funext r
      by_cases h : z < r <;> simp [F, h, Function.uncurry]
    rw [he, setIntegral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le hz.2]
    congr 2
    ext r
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨hz.1.trans h₁, h₂⟩, h₁⟩
    · rintro ⟨⟨_, h₁⟩, h₂⟩
      exact ⟨h₂, h₁⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc hl, setIntegral_congr_fun measurableSet_Ioc hr']
  exact integral_integral_swap hi

end

end DiffusionWaves.BackExists
