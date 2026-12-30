-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxB

public import DiffusionWaves.Fluid.BecomesWavesAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- A smooth function with the value zero and the derivative zero is quadratically small. -/
lemma bwSecond {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (1, 0)) (h₀ : f (1, 0) = 0)
    (h₁ : HasDerivAt (fun p : ℝ => f (p, 0)) 0 1) (h₂ : HasDerivAt (fun S : ℝ => f (1, S)) 0 0) :
    ∃ M ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ p S U : ℝ, |p - 1| ≤ U → |S| ≤ U → U < δ →
      |f (p, S)| ≤ M * U ^ 2 := by
  have hd : HasFDerivAt f (fderiv ℝ f (1, 0)) (1, 0) :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have e₁ : fderiv ℝ f (1, 0) (1, 0) = 0 := by
    have hc : HasDerivAt (fun p : ℝ => (p, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 1 :=
      (hasDerivAt_id (1 : ℝ)).prodMk (hasDerivAt_const (1 : ℝ) (0 : ℝ))
    exact (HasFDerivAt.comp_hasDerivAt (1 : ℝ) hd hc).unique h₁
  have e₂ : fderiv ℝ f (1, 0) (0, 1) = 0 := by
    have hc : HasDerivAt (fun S : ℝ => ((1 : ℝ), S)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd hc).unique h₂
  have hz : fderiv ℝ f (1, 0) = 0 := by
    ext
    · simpa using e₁
    · simpa using e₂
  have hC : ContDiffAt ℝ 1 (fderiv ℝ f) (1, 0) := hf.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hC.exists_lipschitzOnWith
  have hev : ∀ᶠ z in 𝓝 ((1 : ℝ), (0 : ℝ)), z ∈ t ∧ DifferentiableAt ℝ f z := by
    refine (show ∀ᶠ z in 𝓝 ((1 : ℝ), (0 : ℝ)), z ∈ t from ht).and ?_
    exact (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨K + 1, by simp, δ, hδ, ?_⟩
  intro p S U hp hS hU
  have hU₀ : 0 ≤ U := (abs_nonneg _).trans hp
  have hn : ‖((p, S) : ℝ × ℝ) - (1, 0)‖ ≤ U := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sub_zero]
    exact max_le hp hS
  have hsub : Metric.closedBall ((1 : ℝ), (0 : ℝ)) U ⊆ Metric.ball ((1 : ℝ), (0 : ℝ)) δ :=
    Metric.closedBall_subset_ball hU
  have hx : ((1 : ℝ), (0 : ℝ)) ∈ Metric.closedBall ((1 : ℝ), (0 : ℝ)) U :=
    Metric.mem_closedBall_self hU₀
  have h := (convex_closedBall ((1 : ℝ), (0 : ℝ)) U).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := fderiv ℝ f) (C := K * U)
    (fun z hz => (hball (hsub hz)).2.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz' => by
      have h := hK.norm_sub_le (hball (hsub hz')).1 (hball (hsub hx)).1
      rw [hz, sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ K.2)
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hz')
    hx (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hn : (p, S) ∈ _)
  rw [h₀, sub_zero, Real.norm_eq_abs] at h
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left hn (mul_nonneg K.2 hU₀ : 0 ≤ (K : ℝ) * U)
  refine h'.trans ?_
  nlinarith [sq_nonneg U]

def bwSpeedF (P : FluidPar) (z : ℝ × ℝ) : ℝ :=
  qsVel P z.1 z.2 - Real.sqrt P.γ - (P.γ + 1) / 2 * qsRiem P z.1 +
    Real.sqrt P.γ / (2 * P.cp) * z.2

def bwMassF (P : FluidPar) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt P.γ * (z.2 / P.cp - (z.1 ^ (-(1 / P.γ)) * Real.exp (z.2 / P.cp) - 1)) - qsRiem P z.1

structure bwCoef (P : FluidPar) (M U p S : ℝ) : Prop where
  react : |qsVel P p S * qsH' P S - Real.sqrt P.γ / (2 * P.cp)| ≤ M * U
  speed : |qsVel P p S - Real.sqrt P.γ - (P.γ + 1) / 2 * qsRiem P p| ≤ M * (|S| + U ^ 2)
  mass : |bwMassF P (p, S)| ≤ M * U ^ 2

lemma bwPow_smooth (r : ℝ) : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => z.1 ^ r) (1, 0) :=
  contDiffAt_fst.rpow_const_of_ne (by simp)

lemma bwRiem_smooth (P : FluidPar) : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => qsRiem P z.1) (1, 0) :=
  contDiffAt_const.mul ((bwPow_smooth _).sub contDiffAt_const)

lemma bwVel_smooth (P : FluidPar) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => qsVel P z.1 z.2) (1, 0) :=
  ((contDiffAt_const.mul (bwPow_smooth _)).mul (contDiffAt_const.add
    (contDiffAt_snd.div_const P.cp).neg.exp)).div_const 2

lemma bwCoefficients (P : FluidPar) :
    ∃ M ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ p S U : ℝ,
      |p - 1| ≤ U → |S| ≤ U → U < δ → bwCoef P M U p S := by
  have hγ := qsGamma P
  have hg : 0 < P.γ - 1 := sub_pos.2 P.one_lt_γ
  have hr : 0 < Real.sqrt P.γ := Real.sqrt_pos.2 hγ
  have hr₂ : Real.sqrt P.γ ^ 2 = P.γ := Real.sq_sqrt hγ.le
  have hcp : 0 < P.cp := div_pos hγ hg
  have hs₁ : P.sound 1 = Real.sqrt P.γ := by simp [FluidPar.sound]
  have hR₁ : qsRiem P 1 = 0 := by simp [qsRiem]
  have hR : HasDerivAt (qsRiem P) (1 / Real.sqrt P.γ) 1 := by
    have h := qsRiemDeriv P (hasDerivAt_id (1 : ℝ)) one_pos
    simpa [hs₁] using h
  have hE : HasDerivAt (fun S : ℝ => Real.exp (S / P.cp)) (1 / P.cp) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).div_const P.cp).exp
    simpa using h
  have hE' : HasDerivAt (fun S : ℝ => qsE P S) (-(1 / P.cp)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).div_const P.cp).neg.exp
    simpa [qsE] using h
  have hE₀ : qsE P 0 = 1 := by simp [qsE]
  obtain ⟨M₁, hM₁, δ₁, hδ₁, h₁⟩ := bwSecond (f := bwSpeedF P)
    ((((bwVel_smooth P).sub contDiffAt_const).sub
      (contDiffAt_const.mul (bwRiem_smooth P))).add (contDiffAt_const.mul contDiffAt_snd))
    (by
      simp only [bwSpeedF, qsVel, hs₁, hR₁, hE₀]
      ring)
    (by
      have hp := ((hasDerivAt_id (1 : ℝ)).rpow_const (p := (P.γ + 1) / (2 * P.γ))
        (Or.inl one_ne_zero)).const_mul (Real.sqrt P.γ)
      have h := (((((hp.mul_const (1 + qsE P 0)).div_const 2).sub_const (Real.sqrt P.γ)).sub
        (hR.const_mul ((P.γ + 1) / 2))).add_const (Real.sqrt P.γ / (2 * P.cp) * 0))
      refine h.congr_deriv ?_
      simp only [hE₀, id, Real.one_rpow]
      field_simp
      rw [hr₂]
      ring)
    (by
      have h := (((((hE'.const_add 1).const_mul (P.sound 1)).div_const 2).sub_const
        (Real.sqrt P.γ)).sub_const ((P.γ + 1) / 2 * qsRiem P 1)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt P.γ / (2 * P.cp)))
      refine h.congr_deriv ?_
      rw [hs₁]
      field_simp
      ring)
  obtain ⟨M₂, hM₂, δ₂, hδ₂, h₂⟩ := bwSecond (f := bwMassF P)
    ((contDiffAt_const.mul ((contDiffAt_snd.div_const P.cp).sub
      (((bwPow_smooth _).mul (contDiffAt_snd.div_const P.cp).exp).sub contDiffAt_const))).sub
      (bwRiem_smooth P))
    (by simp [bwMassF, hR₁])
    (by
      have hp := (hasDerivAt_id (1 : ℝ)).rpow_const (p := -(1 / P.γ)) (Or.inl one_ne_zero)
      have h := ((((hp.mul_const (Real.exp (0 / P.cp))).sub_const 1).const_sub
        (0 / P.cp)).const_mul (Real.sqrt P.γ)).sub hR
      refine h.congr_deriv ?_
      simp only [id, Real.one_rpow, zero_div, Real.exp_zero]
      field_simp
      rw [hr₂]
      ring)
    (by
      have h := ((((hasDerivAt_id (0 : ℝ)).div_const P.cp).sub
        ((hE.const_mul ((1 : ℝ) ^ (-(1 / P.γ)))).sub_const 1)).const_mul
          (Real.sqrt P.γ)).sub_const (qsRiem P 1)
      refine h.congr_deriv ?_
      simp)
  have hd₃ : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsVel P z.1 z.2 * qsH' P z.2) (1, 0) := by
    have he : 1 + qsE P 0 ≠ 0 := by unfold qsE; positivity
    have hEd : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsE P z.2) (1, 0) :=
      (qsDiffConst differentiableAt_snd P.cp).neg.exp
    have hH' : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsH' P z.2) (1, 0) :=
      qsDiffDiv (qsDiffConst (hEd.const_mul 2) P.cp) ((hEd.const_add 1).pow 2)
        (pow_ne_zero _ he)
    exact ((bwVel_smooth P).differentiableAt (by norm_num)).mul hH'
  obtain ⟨M₃, hM₃, hm₃⟩ := qsLocalLinear hd₃
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.mem_nhds_iff.mp hm₃
  let G := Real.sqrt P.γ / (2 * P.cp)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨M₁ + M₂ + M₃ + G, by linarith, min δ₁ (min δ₂ δ₃), by positivity, ?_⟩
  intro p S U hp hS hU
  simp only [lt_min_iff] at hU
  obtain ⟨hU₁, hU₂, hU₃⟩ := hU
  have hU₀ : 0 ≤ U := (abs_nonneg _).trans hp
  have b₁ := h₁ p S U hp hS hU₁
  have b₂ := h₂ p S U hp hS hU₂
  have hn : ‖((p, S) : ℝ × ℝ) - (1, 0)‖ ≤ U := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sub_zero]
    exact max_le hp hS
  have b₃ := (h₃ (show ((p, S) : ℝ × ℝ) ∈ Metric.ball (1, 0) δ₃ by
    rw [Metric.mem_ball, dist_eq_norm]; exact hn.trans_lt hU₃)).1
  have hU2 := sq_nonneg U
  refine ⟨?_, ?_, ?_⟩
  · have hv : qsVel P 1 0 * qsH' P 0 = Real.sqrt P.γ / (2 * P.cp) := by
      unfold qsVel qsH'
      rw [hs₁, hE₀]
      field_simp
      norm_num
    simp only [hv] at b₃
    refine b₃.trans ?_
    have := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ M₃)
    nlinarith
  · have he : qsVel P p S - Real.sqrt P.γ - (P.γ + 1) / 2 * qsRiem P p =
        bwSpeedF P (p, S) - G * S := by
      unfold bwSpeedF G
      ring
    rw [he]
    refine (qsAbsSub b₁ (qsAbsMul (le_refl |G|) (le_refl |S|))).trans ?_
    rw [abs_of_pos hG]
    nlinarith [abs_nonneg S, mul_nonneg (by linarith : 0 ≤ M₁ + M₂ + M₃) (abs_nonneg S),
      mul_nonneg (by linarith : 0 ≤ M₂ + M₃ + G) hU2]
  · refine b₂.trans ?_
    nlinarith [mul_nonneg (by linarith : 0 ≤ M₁ + M₃ + G) hU2]

end

end BecomesWavesAux

end DiffusionWaves
