-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib

@[expose] public section

namespace DiffusionWaves

namespace KornAux

open MeasureTheory Set Filter

open scoped ENNReal Topology FourierTransform SchwartzMap ContDiff LineDeriv

/-- The plane with the Euclidean norm. -/
abbrev KW := WithLp 2 (ℝ × ℝ)

/-- The character with the frequency `ξ`. -/
noncomputable def fwave (ξ q : ℝ × ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * (q.1 * ξ.1 + q.2 * ξ.2)) : ℂ) * Complex.I)

/-- The Fourier integral on the plane. -/
noncomputable def ftrans (f : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) : ℂ :=
  ∫ q, fwave ξ q * (f q : ℂ)

noncomputable def fcoord : KW ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

theorem fcoord_apply (w : KW) : fcoord w = WithLp.ofLp w := rfl

/-- A smooth function with compact support as a rapidly decreasing function. -/
noncomputable def flift (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    𝓢(KW, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun w : KW => ((f (fcoord w) : ℝ) : ℂ))
    ((hc.comp_homeomorph fcoord.toHomeomorph).comp_left (g := fun x : ℝ => (x : ℂ))
      Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (hf.comp fcoord.contDiff))

theorem flift_apply (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : KW) :
    flift f hf hc w = ((f (fcoord w) : ℝ) : ℂ) := rfl

theorem fcoord_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ × ℝ → E) :
    ∫ w : KW, g (fcoord w) = ∫ q, g q :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding g

theorem fcoord_integrable {E : Type*} [NormedAddCommGroup E] (g : ℝ × ℝ → E) :
    Integrable (fun w : KW => g (fcoord w)) ↔ Integrable g :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding

theorem ftrans_eq (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : KW) :
    ftrans f (fcoord w) = 𝓕 (flift f hf hc) w := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold ftrans
  rw [← fcoord_integral]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hi : inner ℝ v w = (fcoord v).1 * (fcoord w).1 + (fcoord v).2 * (fcoord w).2 := by
    rw [WithLp.prod_inner_apply]
    simp only [fcoord_apply, RCLike.inner_apply, conj_trivial]
    ring
  simp only [hi, smul_eq_mul]
  rfl

/-- The partial derivatives in the coordinate directions. -/
noncomputable def fdir (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

noncomputable def fpd (i : Fin 2) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ f q (fdir i)

theorem fpd_smooth (i : Fin 2) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fpd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fpd_compact (i : Fin 2) {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (fpd i f) :=
  hc.fderiv_apply (𝕜 := ℝ) (fdir i)

theorem flift_deriv (i : Fin 2) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    flift (fpd i f) (fpd_smooth i hf) (fpd_compact i hc) =
      ∂_{fcoord.symm (fdir i)} (flift f hf hc) := by
  ext w
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, flift_apply]
  have h₁ : HasFDerivAt f (fderiv ℝ f (fcoord w)) (fcoord w) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have h₂ : HasFDerivAt (fun v : KW => f (fcoord v))
      ((fderiv ℝ f (fcoord w)).comp (fcoord : KW →L[ℝ] ℝ × ℝ)) w :=
    h₁.comp w fcoord.hasFDerivAt
  have h₃ : HasFDerivAt (fun v : KW => ((f (fcoord v) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ f (fcoord w)).comp (fcoord : KW →L[ℝ] ℝ × ℝ))) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w h₂
  change _ = fderiv ℝ (fun v : KW => ((f (fcoord v) : ℝ) : ℂ)) w _
  rw [h₃.fderiv]
  simp [fpd]

noncomputable def fco (i : Fin 2) (ξ : ℝ × ℝ) : ℝ := if i = 0 then ξ.1 else ξ.2

theorem ftrans_deriv (i : Fin 2) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ξ : ℝ × ℝ) :
    ‖ftrans (fpd i f) ξ‖ ^ 2 = 4 * Real.pi ^ 2 * (fco i ξ ^ 2 * ‖ftrans f ξ‖ ^ 2) := by
  obtain ⟨w, rfl⟩ := fcoord.surjective ξ
  rw [ftrans_eq _ (fpd_smooth i hf) (fpd_compact i hc), ftrans_eq f hf hc, flift_deriv i f hf hc,
    SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun x : KW => inner ℝ x (fcoord.symm (fdir i))).HasTemperateGrowth := by
    fun_prop
  have hi : inner ℝ w (fcoord.symm (fdir i)) = fco i (fcoord w) := by
    rw [WithLp.prod_inner_apply]
    by_cases h : i = 0 <;> simp [fdir, fco, h, fcoord]
  rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, hi]
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_smul, hn, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
  ring

theorem fnorm_le (w : KW) : ‖fcoord w‖ ≤ ‖w‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 w
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact le_of_sq_le_sq (by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  · exact le_of_sq_le_sq (by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

theorem ftrans_cont (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (ftrans f) := by
  have h : ftrans f = fun ξ => 𝓕 (flift f hf hc) (fcoord.symm ξ) := by
    funext ξ
    rw [← ftrans_eq, ContinuousLinearEquiv.apply_symm_apply]
  rw [h]
  exact (𝓕 (flift f hf hc)).continuous.comp fcoord.symm.continuous

theorem ftrans_decay (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, (1 + ‖ξ‖) ^ 2 * ‖ftrans f ξ‖ ≤ M := by
  obtain ⟨A, hA, ha⟩ := (𝓕 (flift f hf hc)).decay 0 0
  obtain ⟨B, hB, hb⟩ := (𝓕 (flift f hf hc)).decay 2 0
  refine ⟨2 * A + 2 * B, by positivity, fun ξ => ?_⟩
  obtain ⟨w, rfl⟩ := fcoord.surjective ξ
  rw [ftrans_eq f hf hc]
  have h₁ := ha w
  have h₂ := hb w
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h₁ h₂
  have h₃ := fnorm_le w
  have h₄ : (1 + ‖fcoord w‖) ^ 2 ≤ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg (fcoord w), norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg (𝓕 (flift f hf hc) w))
  linarith

theorem ftrans_sq (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun ξ => ‖ftrans f ξ‖ ^ 2) ∧ (∫ ξ, ‖ftrans f ξ‖ ^ 2) = ∫ q, f q ^ 2 := by
  constructor
  · rw [← fcoord_integrable]
    simp_rw [ftrans_eq f hf hc]
    exact ((𝓕 (flift f hf hc)).memLp 2 (by simp)).integrable_norm_pow (by simp)
  · rw [← fcoord_integral, ← fcoord_integral (fun q => f q ^ 2)]
    simp_rw [ftrans_eq f hf hc]
    rw [SchwartzMap.integral_norm_sq_fourier]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [flift_apply]

/-- The weighted transform controls the gradient. -/
theorem ftrans_grad (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun ξ => ((1 + ‖ξ‖) * ‖ftrans f ξ‖) ^ 2) ∧
      (∫ q, f q ^ 2) + (∫ q, fpd 0 f q ^ 2) + (∫ q, fpd 1 f q ^ 2) ≤
        100 * ∫ ξ, ((1 + ‖ξ‖) * ‖ftrans f ξ‖) ^ 2 := by
  obtain ⟨h, e⟩ := ftrans_sq f hf hc
  obtain ⟨h₀, e₀⟩ := ftrans_sq _ (fpd_smooth 0 hf) (fpd_compact 0 hc)
  obtain ⟨h₁, e₁⟩ := ftrans_sq _ (fpd_smooth 1 hf) (fpd_compact 1 hc)
  have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi' : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have hd (i : Fin 2) (ξ : ℝ × ℝ) := ftrans_deriv i f hf hc ξ
  have hsq (ξ : ℝ × ℝ) : ‖ξ‖ ^ 2 ≤ fco 0 ξ ^ 2 + fco 1 ξ ^ 2 ∧
      fco 0 ξ ^ 2 ≤ ‖ξ‖ ^ 2 ∧ fco 1 ξ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have ha : fco 0 ξ = ξ.1 := by simp [fco]
    have hb : fco 1 ξ = ξ.2 := by simp [fco]
    rw [ha, hb, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |ξ.1| |ξ.2| with hh | hh
    · rw [max_eq_right hh, sq_abs]
      exact ⟨by nlinarith [sq_nonneg ξ.1], sq_le_sq.2 hh, le_rfl⟩
    · rw [max_eq_left hh, sq_abs]
      exact ⟨by nlinarith [sq_nonneg ξ.2], le_rfl, sq_le_sq.2 hh⟩
  have hw : Integrable (fun ξ => ((1 + ‖ξ‖) * ‖ftrans f ξ‖) ^ 2) := by
    refine (((h.const_mul 2).add h₀).add h₁).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((continuous_const.add continuous_norm).mul
        (ftrans_cont f hf hc).norm).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      change _ ≤ 2 * ‖ftrans f ξ‖ ^ 2 + ‖ftrans (fpd 0 f) ξ‖ ^ 2 + ‖ftrans (fpd 1 f) ξ‖ ^ 2
      rw [hd 0 ξ, hd 1 ξ, mul_pow]
      obtain ⟨hs, -, -⟩ := hsq ξ
      have hx : (1 + ‖ξ‖) ^ 2 ≤ 2 + 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
      have hy := sq_nonneg ‖ftrans f ξ‖
      have hz := mul_le_mul_of_nonneg_right hx hy
      have hu := mul_le_mul_of_nonneg_right hs hy
      have hv : 0 ≤ (fco 0 ξ ^ 2 + fco 1 ξ ^ 2) * ‖ftrans f ξ‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hpi hv]
  refine ⟨hw, ?_⟩
  have h₂ : Integrable (fun ξ => ‖ftrans f ξ‖ ^ 2 + ‖ftrans (fpd 0 f) ξ‖ ^ 2) := h.add h₀
  rw [← e, ← e₀, ← e₁, ← integral_add h h₀, ← integral_add h₂ h₁, ← integral_const_mul]
  refine integral_mono ((h.add h₀).add h₁) (hw.const_mul _) fun ξ => ?_
  change ‖ftrans f ξ‖ ^ 2 + ‖ftrans (fpd 0 f) ξ‖ ^ 2 + ‖ftrans (fpd 1 f) ξ‖ ^ 2 ≤
    100 * ((1 + ‖ξ‖) * ‖ftrans f ξ‖) ^ 2
  rw [hd 0 ξ, hd 1 ξ, mul_pow]
  obtain ⟨-, hs, ht⟩ := hsq ξ
  have hy := sq_nonneg ‖ftrans f ξ‖
  have hu := mul_le_mul_of_nonneg_right (add_le_add hs ht) hy
  have hv : 0 ≤ (fco 0 ξ ^ 2 + fco 1 ξ ^ 2) * ‖ftrans f ξ‖ ^ 2 := by positivity
  have hw := mul_le_mul_of_nonneg_right hpi' hv
  have hz : 0 ≤ ‖ξ‖ * ‖ftrans f ξ‖ ^ 2 := by positivity
  have hq : 0 ≤ ‖ξ‖ ^ 2 * ‖ftrans f ξ‖ ^ 2 := by positivity
  nlinarith

end KornAux

end DiffusionWaves
