-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxF

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

set_option maxHeartbeats 800000 in
/-- The rest `qsRem` without its term with `∂_y S̃`. -/
lemma bwErrorBounds (P : FluidPar) {C M ε T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (he : 0 < ε) (he1 : ε ≤ 1) (y : ℝ)
    (hu : F.absU s y ≤ C * ε) (hd : F.absDU 1 s y ≤ C * ε)
    (hc : qsCoef P M (F.absU s y) (F.p s y) (F.S s y)) :
    |qsRem P F s y - qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y) *
        dy (F.St P) s y| ≤ qsRemConst P C M *
      (ε * F.absU s y * F.absDU 1 s y +
        |F.src s y| + ε * |qsQ F ε s y| + ε * |F.absDR 1 s y|) := by
  let d := F.absDU 1 s y
  let U := F.absU s y
  let N := |qsQ F ε s y| + |F.absDR 1 s y|
  let Z : ℝ := 0
  let X := ε * U * d + U * Z + |F.src s y| + ε * N
  have hd0 : 0 ≤ d := by unfold d Flow.absDU; positivity
  have hu0 : 0 ≤ U := by unfold U Flow.absU; positivity
  have hN0 : 0 ≤ N := by unfold N; positivity
  have hZ0 : 0 ≤ Z := le_rfl
  have hC0 : 0 ≤ C := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hdt0 : 0 ≤ qsDtConst P C M := by unfold qsDtConst; positivity
  have hU : U ≤ C * ε := hu
  have hq : F.absDU 2 s y + F.absDR 0 s y + ε * d ≤ N :=
    (le_abs_self (qsQ F ε s y)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hq0 : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have hR0 : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have hqN : F.absDU 2 s y ≤ N := by linarith [mul_nonneg he.le hd0]
  have hRN : F.absDR 0 s y ≤ N := by linarith [mul_nonneg he.le hd0]
  have hed : ε * d ≤ N := by linarith
  have hUd : U * d ≤ C * N := by
    nlinarith [mul_le_mul_of_nonneg_right hU hd0,
      mul_le_mul_of_nonneg_left hed hC0]
  have hru : |F.Ru s y| ≤ N := by
    refine le_trans ?_ hRN
    unfold Flow.absDR
    simp only [Function.iterate_zero_apply]
    linarith [abs_nonneg (F.R₁ s y), abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]
  have hrs : |F.RS s y| ≤ N := by
    refine le_trans ?_ hRN
    unfold Flow.absDR
    exact le_add_of_nonneg_left (by positivity)
  have hdru : |dy F.Ru s y| ≤ N := by
    have h : |dy F.Ru s y| ≤ F.absDR 1 s y := by
      unfold Flow.absDR
      simp only [Function.iterate_one]
      linarith [abs_nonneg (dy F.R₁ s y), abs_nonneg (dy F.R₂ s y),
        abs_nonneg (dy F.RS s y)]
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨hp, hy, hS, _, hyy, hSS⟩ := qsDUbounds P hF hs y
  have ht : |dt F.S s y| ≤ qsDtConst P C M * N :=
    qsDtBound P hF hs hC hM he he1 y hd hc.inv
  have hcorr := qsAbsAdd (qsAbsScale (qsA P) (hyy.trans hqN))
    (qsAbsScale (qsB P) (hSS.trans hqN))
  have hpc : |qsPC P (F.p s y) (F.S s y) * dy F.p s y| ≤ M * C * N := by
    refine (qsAbsMul hc.pc hp).trans ?_
    change M * U * d ≤ M * C * N
    nlinarith [mul_le_mul_of_nonneg_left hUd hM0]
  have hv : |P.D * qsV P (F.p s y) (F.S s y) * dy F.S s y| ≤
      |P.D| * M * C * N := by
    refine (qsAbsMul (qsAbsScale P.D hc.v) hS).trans ?_
    change |P.D| * (M * U) * d ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hUd
      (mul_nonneg (abs_nonneg P.D) hM0)]
  · have hx₁ : ε * U * d ≤ X := by
      unfold X
      linarith [mul_nonneg hu0 hZ0, abs_nonneg (F.src s y), mul_nonneg he.le hN0]
    have hx₂ : U * Z ≤ X := by
      unfold X
      linarith [mul_nonneg (mul_nonneg he.le hu0) hd0,
        abs_nonneg (F.src s y), mul_nonneg he.le hN0]
    have hx₃ : |F.src s y| ≤ X := by
      unfold X
      linarith [mul_nonneg (mul_nonneg he.le hu0) hd0,
        mul_nonneg hu0 hZ0, mul_nonneg he.le hN0]
    have hx₄ : ε * N ≤ X := by
      unfold X
      linarith [mul_nonneg (mul_nonneg he.le hu0) hd0,
        mul_nonneg hu0 hZ0, abs_nonneg (F.src s y)]
    have hUN : U * N ≤ C * X := by
      nlinarith [mul_le_mul_of_nonneg_right hU hN0,
        mul_le_mul_of_nonneg_left hx₄ hC0]
    have hU2 : U ^ 2 * d ≤ C * X := by
      nlinarith [mul_le_mul_of_nonneg_right hU (mul_nonneg hu0 hd0),
        mul_le_mul_of_nonneg_left hx₁ hC0]
    have he2 : |(1 - qsE P (F.S s y)) ^ 2| ≤ (M * U) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hc.entropy 2
    have h₁ : |P.sound (F.p s y) * qsH P (F.S s y) / 4 *
        (1 - qsE P (F.S s y)) ^ 2 * dy F.u s y| ≤ M ^ 3 * C * X := by
      refine (qsAbsMul (qsAbsMul hc.quad he2) hy).trans ?_
      change M * (M * U) ^ 2 * d ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hU2 (pow_nonneg hM0 3)]
    have h₂ : |(qsTC P (F.p s y) (F.S s y) - qsK P) * dt F.S s y| ≤
        M * C * qsDtConst P C M * X := by
      refine (qsAbsMul hc.tc ht).trans ?_
      change M * U * (qsDtConst P C M * N) ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hUN (mul_nonneg hM0 hdt0)]
    have h₃ := qsAbsScale (qsK P) hx₃
    have h₄ : |qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y) *
        (0 - P.α * dy (dy F.u) s y)| ≤
        M ^ 2 * (1 + C * |P.α|) * X := by
      have hz : |(0 : ℝ)| ≤ Z := by simp [Z]
      refine (qsAbsMul (qsAbsMul hc.vel hc.v)
        (qsAbsSub hz (qsAbsScale P.α (hyy.trans hqN)))).trans ?_
      change M * (M * U) * (Z + |P.α| * N) ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hx₂ (sq_nonneg M),
        mul_le_mul_of_nonneg_left hUN (mul_nonneg (sq_nonneg M) (abs_nonneg P.α))]
    have hb : |F.betaW P s y| ≤ M * U := hc.beta
    have h₅ : |F.betaW P s y *
        (qsA P * dy (dy F.u) s y + qsB P * dy (dy F.S) s y)| ≤
        M * C * (|qsA P| + |qsB P|) * X := by
      refine (qsAbsMul hb hcorr).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hUN
        (mul_nonneg hM0 (add_nonneg (abs_nonneg (qsA P)) (abs_nonneg (qsB P))))]
    rw [qsRemEq P hF hs y]
    have h₆ := (qsAbsSub (qsAbsAdd (qsAbsAdd (qsAbsAdd h₁ h₂) h₃) h₄) h₅)
    refine (le_of_eq (congrArg abs (by ring))).trans (h₆.trans ?_)
    unfold qsRemConst X Z U d N
    exact le_of_eq (by ring)

end

end BecomesWavesAux

end DiffusionWaves
