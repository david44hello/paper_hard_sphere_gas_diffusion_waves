-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.WavesDefs

public import DiffusionWaves.Fluid.Quiet

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

theorem heatWave_mass {κ m t : ℝ} (hκ : 0 < κ) (ht : 0 < t) : ∫ x, heatWave κ m t x = m := by
  have hb : ∀ x : ℝ, -x ^ 2 / (4 * κ * t) = -(4 * κ * t)⁻¹ * x ^ 2 := fun x => by ring
  unfold heatWave
  simp only [hb]
  rw [integral_const_mul, integral_gaussian, div_inv_eq_mul, show Real.pi * (4 * κ * t) = 4 * Real.pi * κ * t by ring]
  exact div_mul_cancel₀ m (Real.sqrt_pos.2 (by positivity)).ne'

lemma gauss_integrable : Integrable fun r : ℝ => Real.exp (-r ^ 2) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

lemma pi_half : Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt Real.pi = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; norm_num

lemma gauss_total : Real.pi ^ (-(1 / 2) : ℝ) * ∫ r : ℝ, Real.exp (-r ^ 2) = 1 := by
  have h : ∫ r : ℝ, Real.exp (-r ^ 2) = Real.sqrt Real.pi := by simpa using integral_gaussian 1
  rw [h, pi_half]

lemma errE_hasDerivAt (ζ : ℝ) : HasDerivAt errE (Real.pi ^ (-(1 / 2) : ℝ) * Real.exp (-ζ ^ 2)) ζ := by
  have hc : Continuous fun r : ℝ => Real.exp (-r ^ 2) := by fun_prop
  have h : errE = fun ζ => Real.pi ^ (-(1 / 2) : ℝ) * ((∫ r in Iic (0 : ℝ), Real.exp (-r ^ 2)) + ∫ r in (0 : ℝ)..ζ, Real.exp (-r ^ 2)) := by
    funext ζ
    rw [← intervalIntegral.integral_Iic_sub_Iic gauss_integrable.integrableOn gauss_integrable.integrableOn]
    unfold errE; ring
  rw [h]
  exact ((hc.integral_hasStrictDerivAt 0 ζ).hasDerivAt.const_add _).const_mul _

lemma errE_nonneg (ζ : ℝ) : 0 ≤ errE ζ :=
  mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (setIntegral_nonneg measurableSet_Iic fun r _ => (Real.exp_pos _).le)

lemma errE_le_one (ζ : ℝ) : errE ζ ≤ 1 := by
  rw [← gauss_total]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral gauss_integrable (Eventually.of_forall fun r => (Real.exp_pos _).le))
    (Real.rpow_nonneg Real.pi_pos.le _)

lemma errE_top : Tendsto errE atTop (𝓝 1) := by
  rw [← gauss_total]
  exact ((aecover_Iic tendsto_id).integral_tendsto_of_countably_generated gauss_integrable).const_mul _

lemma errE_neg (ζ : ℝ) : errE (-ζ) = 1 - errE ζ := by
  have h1 : ∫ r in Iic (-ζ), Real.exp (-r ^ 2) = ∫ r in Ioi ζ, Real.exp (-r ^ 2) := by
    have := integral_comp_neg_Iic (-ζ) (fun r : ℝ => Real.exp (-r ^ 2))
    simpa using this
  have h2 := integral_add_compl (measurableSet_Iic (a := ζ)) gauss_integrable
  rw [compl_Iic] at h2
  have h3 := gauss_total
  rw [← h2, mul_add] at h3
  unfold errE
  rw [h1]; linarith

lemma errE_bot : Tendsto errE atBot (𝓝 0) := by
  have h : Tendsto (fun ζ => 1 - errE (-ζ)) atBot (𝓝 (1 - 1)) := (errE_top.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  refine h.congr fun ζ => ?_
  rw [errE_neg]; ring

/-- The number `q - 1` with `q = exp (-m (γ + 1) / (8 D))` in the transformation of Hopf and Cole. -/
noncomputable def hopfQ (γ D m : ℝ) : ℝ := Real.exp (-(m * (γ + 1) / (8 * D))) - 1

/-- The solution of the heat equation that belongs to the sound wave. -/
noncomputable def hopfPhi (γ D m t x : ℝ) : ℝ := 1 + hopfQ γ D m * errE (x / Real.sqrt (4 * D * t))

lemma hopfPhi_lower (γ D m : ℝ) : ∃ b > (0 : ℝ), ∀ t x, b ≤ hopfPhi γ D m t x := by
  have hq : 0 < 1 + hopfQ γ D m := by unfold hopfQ; linarith [Real.exp_pos (-(m * (γ + 1) / (8 * D)))]
  refine ⟨min 1 (1 + hopfQ γ D m), lt_min one_pos hq, fun t x => ?_⟩
  unfold hopfPhi
  have h0 := errE_nonneg (x / Real.sqrt (4 * D * t))
  have h1 := errE_le_one (x / Real.sqrt (4 * D * t))
  rcases le_total 0 (hopfQ γ D m) with h | h
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg h h0))
  · refine (min_le_right _ _).trans ?_
    nlinarith

lemma hopfPhi_pos (γ D m t x : ℝ) : 0 < hopfPhi γ D m t x := by
  obtain ⟨b, hb, h⟩ := hopfPhi_lower γ D m
  exact hb.trans_le (h t x)

lemma hopfPhi_hasDerivAt {γ D m t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (hopfPhi γ D m t) (hopfQ γ D m * heatWave D 1 t x) x := by
  have hs : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 (by positivity)
  have h1 : HasDerivAt (fun x' : ℝ => x' / Real.sqrt (4 * D * t)) (1 / Real.sqrt (4 * D * t)) x := (hasDerivAt_id x).div_const _
  have h2 := (((errE_hasDerivAt (x / Real.sqrt (4 * D * t))).comp x h1).const_mul (hopfQ γ D m)).const_add 1
  refine h2.congr_deriv ?_
  have h3 : (x / Real.sqrt (4 * D * t)) ^ 2 = x ^ 2 / (4 * D * t) := by rw [div_pow, Real.sq_sqrt (by positivity)]
  have h4 : Real.sqrt (4 * Real.pi * D * t) = Real.sqrt Real.pi * Real.sqrt (4 * D * t) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  have h5 : Real.pi ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt Real.pi := by
    rw [eq_div_iff (Real.sqrt_pos.2 Real.pi_pos).ne', pi_half]
  unfold heatWave
  rw [h3, h4, h5, neg_div]
  field_simp

/-- The formula for the sound wave: it is a logarithmic derivative. -/
lemma soundWave_hasDerivAt {γ D m t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x' => -(8 * D / (γ + 1)) * Real.log (hopfPhi γ D m t x'))
      (-(8 * D / (γ + 1)) * (hopfQ γ D m * heatWave D 1 t x / hopfPhi γ D m t x)) x :=
  ((hopfPhi_hasDerivAt hD ht x).log (hopfPhi_pos γ D m t x).ne').const_mul _

lemma soundWave_formula {γ D m t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    soundWave γ D m t x = -(8 * D / (γ + 1)) * (hopfQ γ D m * heatWave D 1 t x / hopfPhi γ D m t x) :=
  (soundWave_hasDerivAt hD ht x).deriv

lemma heatWave_integrable {κ m t : ℝ} (hκ : 0 < κ) (ht : 0 < t) : Integrable (heatWave κ m t) := by
  have hb : ∀ x : ℝ, -x ^ 2 / (4 * κ * t) = -(4 * κ * t)⁻¹ * x ^ 2 := fun x => by ring
  unfold heatWave
  simp only [hb]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

theorem soundWave_mass {γ D m t : ℝ} (hγ : 1 < γ) (hD : 0 < D) (ht : 0 < t) : ∫ x, soundWave γ D m t x = m := by
  have hg : 0 < γ + 1 := by linarith
  obtain ⟨b, hb, hlow⟩ := hopfPhi_lower γ D m
  have hs : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 (by positivity)
  have hcont : Continuous fun x => -(8 * D / (γ + 1)) * (hopfQ γ D m * heatWave D 1 t x / hopfPhi γ D m t x) := by
    have h1 : Continuous (heatWave D 1 t) := by unfold heatWave; fun_prop
    have h2 : Continuous (hopfPhi γ D m t) := continuous_iff_continuousAt.2 fun x => (hopfPhi_hasDerivAt hD ht x).continuousAt
    exact continuous_const.mul ((continuous_const.mul h1).div h2 fun x => (hopfPhi_pos γ D m t x).ne')
  have hint : Integrable fun x => -(8 * D / (γ + 1)) * (hopfQ γ D m * heatWave D 1 t x / hopfPhi γ D m t x) := by
    refine ((heatWave_integrable (m := 1) hD ht).const_mul (8 * D / (γ + 1) * (|hopfQ γ D m| / b))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hk : 0 ≤ heatWave D 1 t x := by unfold heatWave; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8 * D / (γ + 1)), abs_div, abs_mul, abs_of_nonneg hk,
      abs_of_pos (hopfPhi_pos γ D m t x), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hb (hlow t x)
  have hlim : ∀ {l : Filter ℝ} {c : ℝ}, Tendsto (fun x => errE (x / Real.sqrt (4 * D * t))) l (𝓝 c) → 0 < 1 + hopfQ γ D m * c →
      Tendsto (fun x => -(8 * D / (γ + 1)) * Real.log (hopfPhi γ D m t x)) l (𝓝 (-(8 * D / (γ + 1)) * Real.log (1 + hopfQ γ D m * c))) :=
    fun h hpos => ((Real.continuousAt_log hpos.ne').tendsto.comp ((h.const_mul _).const_add 1)).const_mul _
  have hq : 1 + hopfQ γ D m * 1 = Real.exp (-(m * (γ + 1) / (8 * D))) := by unfold hopfQ; ring
  have hbot := hlim (errE_bot.comp (tendsto_id.atBot_div_const hs)) (by simp)
  have htop := hlim (errE_top.comp (tendsto_id.atTop_div_const hs)) (by rw [hq]; exact Real.exp_pos _)
  have h := integral_of_hasDerivAt_of_tendsto (fun x => soundWave_hasDerivAt (γ := γ) (m := m) hD ht x) hint hbot htop
  rw [hq, Real.log_exp, mul_zero, add_zero, Real.log_one, mul_zero, sub_zero] at h
  simp only [soundWave_formula hD ht]
  rw [h]; field_simp

end DiffusionWaves
