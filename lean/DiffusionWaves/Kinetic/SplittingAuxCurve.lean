-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxSpace

public import DiffusionWaves.Kinetic.SplittingAuxMol

public import DiffusionWaves.Kinetic.SplittingAuxGam

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Tactic

@[expose] public section

/-! # Smooth curves in Banach spaces -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The solution of a quadratic equation depends smoothly on the parameter if the right side does. -/
theorem smooth_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    {c s : ℝ → E} (hs : ContDiff ℝ (⊤ : ℕ∞) s) (heq : ∀ x, c x = A (c x) + B (c x) (c x) + s x) (hA : ‖A‖ ≤ 1 / 4)
    (hB1 : ∀ x u, ‖B u (c x)‖ ≤ 1 / 8 * ‖u‖) (hB2 : ∀ x u, ‖B (c x) u‖ ≤ 1 / 8 * ‖u‖) : ContDiff ℝ (⊤ : ℕ∞) c := by
  -- the curve is continuous
  have hlip : ∀ x y, ‖c x - c y‖ ≤ 2 * ‖s x - s y‖ := fun x y => by
    have e : c x - c y = A (c x - c y) + B (c x - c y) (c x) + B (c y) (c x - c y) + (s x - s y) := by
      have e0 : B (c x - c y) (c x) = B (c x) (c x) - B (c y) (c x) := by rw [map_sub]; rfl
      rw [e0, map_sub, map_sub]
      nth_rewrite 1 [heq x, heq y]
      abel
    have h1 : ‖A (c x - c y)‖ ≤ 1 / 4 * ‖c x - c y‖ := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h2 := hB1 x (c x - c y)
    have h3 := hB2 y (c x - c y)
    have h4 : ‖c x - c y‖ ≤ ‖A (c x - c y)‖ + ‖B (c x - c y) (c x)‖ + ‖B (c y) (c x - c y)‖ + ‖s x - s y‖ := by
      nth_rewrite 1 [e]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith
  have hcont : Continuous c := by
    rw [continuous_iff_continuousAt]
    intro y
    have h1 : Tendsto (fun x => 2 * ‖s x - s y‖) (𝓝 y) (𝓝 0) := by
      have h2 : Tendsto (fun x => s x - s y) (𝓝 y) (𝓝 (s y - s y)) := (hs.continuous.tendsto y).sub tendsto_const_nhds
      rw [sub_self] at h2
      simpa using (h2.norm).const_mul 2
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun x => hlip x y) h1)
  let F : E → E := fun u => u - (A u + B u u)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_id.sub (A.contDiff.add (B.contDiff.clm_apply contDiff_id))
  have hFc : ∀ x, F (c x) = s x := fun x => by
    change c x - (A (c x) + B (c x) (c x)) = s x
    nth_rewrite 1 [heq x]
    abel
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set u₀ := c x₀ with hu₀
  let S : E →L[ℝ] E := A + ((B u₀).comp (ContinuousLinearMap.id ℝ E) + B.flip u₀)
  have hS : ‖S‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound S (by norm_num : (0 : ℝ) ≤ 1 / 2) fun u => ?_) (by norm_num)
    change ‖A u + (B u₀ u + B u u₀)‖ ≤ 1 / 2 * ‖u‖
    have h1 : ‖A u‖ ≤ 1 / 4 * ‖u‖ := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h2 := hB1 x₀ u
    have h3 := hB2 x₀ u
    have h4 := (norm_add_le (A u) (B u₀ u + B u u₀)).trans (add_le_add le_rfl (norm_add_le _ _))
    linarith
  let T : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub S hS)
  have hT : (T : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - S := by
    ext u
    change ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub S hS) u = _
    rw [ContinuousLinearEquiv.unitsEquiv_apply, Units.val_oneSub]
    rfl
  have hder : HasFDerivAt F (T : E →L[ℝ] E) u₀ := by
    rw [hT]
    exact (hasFDerivAt_id u₀).sub (A.hasFDerivAt.add (B.hasFDerivAt.clm_apply (hasFDerivAt_id u₀)))
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hG := hF.contDiffAt.to_localInverse hder hn
  have hev : ∀ᶠ x in 𝓝 x₀, hF.contDiffAt.localInverse hder hn (s x) = c x := by
    have h1 := (hF.contDiffAt.hasStrictFDerivAt hder hn).eventually_left_inverse
    have h2 := (hcont.tendsto x₀).eventually h1
    filter_upwards [h2] with x hx
    rw [← hFc x]; exact hx
  have hGs : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => hF.contDiffAt.localInverse hder hn (s x)) x₀ := by
    refine ContDiffAt.comp x₀ ?_ hs.contDiffAt
    rw [← hFc x₀]; exact hG
  exact hGs.congr_of_eventuallyEq (hev.mono fun x hx => hx.symm)

/-! ### Test functions -/

/-- Smooth functions with compact support. -/
def Tst (ψ : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ

lemma Tst.deriv {ψ : ℝ → ℝ} (h : Tst ψ) : Tst (deriv ψ) := ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.deriv⟩

lemma Tst.shift {ψ : ℝ → ℝ} (h : Tst ψ) (x : ℝ) : Tst fun y => ψ (x + y) :=
  ⟨h.1.comp (contDiff_const.add contDiff_id), h.2.comp_homeomorph (Homeomorph.addLeft x)⟩

lemma Tst.sub {ψ χ : ℝ → ℝ} (h : Tst ψ) (h' : Tst χ) : Tst fun y => ψ y - χ y := ⟨h.1.sub h'.1, h.2.sub h'.2⟩

lemma Tst.smul {ψ : ℝ → ℝ} (h : Tst ψ) (c : ℝ) : Tst fun y => c * ψ y := ⟨contDiff_const.mul h.1, h.2.mul_left⟩

lemma Tst.int {ψ : ℝ → ℝ} (h : Tst ψ) : Integrable ψ := h.1.continuous.integrable_of_hasCompactSupport h.2

/-- The remainder of Taylor's formula in `L¹`. -/
lemma taylor_L1 {ψ : ℝ → ℝ} (h : Tst ψ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ e : ℝ, |e| ≤ 1 → (∫ y, |ψ (e + y) - ψ y - e * deriv ψ y|) ≤ D * e ^ 2 := by
  obtain ⟨M, hM⟩ := h.deriv.deriv.2.exists_bound_of_continuous h.deriv.deriv.1.continuous
  obtain ⟨R, hR⟩ := h.2.isCompact.isBounded.subset_closedBall 0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd : Differentiable ℝ ψ := h.1.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv ψ) := h.deriv.1.differentiable (by simp)
  have hlip : ∀ x y, |deriv ψ x - deriv ψ y| ≤ M * |x - y| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv ψ) (s := univ) (C := M) (fun z _ => hdd z) (fun z _ => hM z) convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using this
  have hpt : ∀ e y, |ψ (e + y) - ψ y - e * deriv ψ y| ≤ M * e ^ 2 := fun e y => by
    let f : ℝ → ℝ := fun t => ψ (t + y) - t * deriv ψ y
    have hf : ∀ t, HasDerivAt f (deriv ψ (t + y) - deriv ψ y) t := fun t => by
      have h1 : HasDerivAt (fun t => ψ (t + y)) (deriv ψ (t + y)) t := by
        simpa using (hd (t + y)).hasDerivAt.comp_add_const t y
      have h2 : HasDerivAt (fun t => t * deriv ψ y) (deriv ψ y) t := by simpa using (hasDerivAt_id t).mul_const (deriv ψ y)
      exact h1.sub h2
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun t => deriv ψ (t + y) - deriv ψ y) (s := uIcc 0 e) (C := M * |e|)
      (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => by
        rw [Real.norm_eq_abs]
        refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
        rw [add_sub_cancel_right]
        have := abs_sub_left_of_mem_uIcc ht
        simpa using this) (convex_uIcc 0 e) left_mem_uIcc right_mem_uIcc
    have h4 : f e - f 0 = ψ (e + y) - ψ y - e * deriv ψ y := by simp only [f]; rw [zero_add, zero_mul]; ring
    rw [h4, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h3
    calc _ ≤ M * |e| * |e| := h3
      _ = _ := by rw [mul_assoc, abs_mul_abs_self]; ring
  have hsupp : ∀ y, R < |y| → ψ y = 0 := fun y hy => by
    by_contra hne
    have := hR (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  have hsupp' : ∀ y, R < |y| → deriv ψ y = 0 := fun y hy => by
    by_contra hne
    have := hR (support_deriv_subset hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  set R' := max R 0 + 1 with hR'
  have hR'0 : 0 < R' := by have := le_max_right R 0; linarith
  refine ⟨M * (2 * R'), by positivity, fun e he => ?_⟩
  have hbd : ∀ y, |ψ (e + y) - ψ y - e * deriv ψ y| ≤ (Icc (-R') R').indicator (fun _ => M * e ^ 2) y := fun y => by
    by_cases hy : y ∈ Icc (-R') R'
    · rw [indicator_of_mem hy]; exact hpt e y
    · rw [indicator_of_notMem hy]
      have h1 : R' < |y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy | hy
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hy)
      have h2 : R < |y| := by have := le_max_left R 0; linarith
      have h3 : R < |e + y| := by
        have h4 : |y| ≤ |e + y| + |e| := by
          calc |y| = |(e + y) - e| := by ring_nf
            _ ≤ _ := abs_sub _ _
        have := le_max_left R 0; linarith
      rw [hsupp y h2, hsupp _ h3, hsupp' y h2]; simp
  have hi : Integrable ((Icc (-R') R').indicator fun _ => M * e ^ 2) := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hi2 : Integrable fun y => |ψ (e + y) - ψ y - e * deriv ψ y| := (((h.shift e).sub h).sub (h.deriv.smul e)).int.abs
  refine (integral_mono hi2 hi hbd).trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

/-- A linear map from test functions to a Banach space that is bounded in `L¹` maps translations to smooth curves. -/
theorem mol_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (ℝ → ℝ) → E) {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ ψ χ, Tst ψ → Tst χ → L (fun y => ψ y - χ y) = L ψ - L χ) (hsmul : ∀ (c : ℝ) ψ, Tst ψ → L (fun y => c * ψ y) = c • L ψ)
    (hbd : ∀ ψ, Tst ψ → ‖L ψ‖ ≤ C * ∫ y, |ψ y|) {ψ : ℝ → ℝ} (hψ : Tst ψ) : ContDiff ℝ (⊤ : ℕ∞) fun x => L fun y => ψ (x + y) := by
  have hder : ∀ ψ, Tst ψ → ∀ x, HasDerivAt (fun x => L fun y => ψ (x + y)) (L fun y => deriv ψ (x + y)) x := fun ψ hψ x => by
    obtain ⟨D, hD, hT⟩ := taylor_L1 (hψ.shift x)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hdx : ∀ y, deriv (fun y => ψ (x + y)) y = deriv ψ (x + y) := fun y => by rw [deriv_comp_const_add]
    have hO : (fun e : ℝ => L (fun y => ψ (x + e + y)) - L (fun y => ψ (x + y)) - e • L fun y => deriv ψ (x + y)) =O[𝓝 0] fun e => e ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (C * D) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with e he
      have he' : |e| ≤ 1 := by simpa using (mem_ball_zero_iff.mp he).le
      have h1 := (((hψ.shift (x + e)).sub (hψ.shift x)).sub ((hψ.deriv.shift x).smul e))
      have e1 : L (fun y => ψ (x + e + y)) - L (fun y => ψ (x + y)) - e • L (fun y => deriv ψ (x + y)) =
          L fun y => (ψ (x + e + y) - ψ (x + y)) - e * deriv ψ (x + y) := by
        rw [hsub _ _ ((hψ.shift (x + e)).sub (hψ.shift x)) ((hψ.deriv.shift x).smul e), hsub _ _ (hψ.shift (x + e)) (hψ.shift x),
          hsmul _ _ (hψ.deriv.shift x)]
      rw [e1]
      refine (hbd _ h1).trans ?_
      have h2 := hT e he'
      simp only [hdx] at h2
      have e2 : (∫ y, |ψ (x + e + y) - ψ (x + y) - e * deriv ψ (x + y)|) = ∫ y, |ψ (x + (e + y)) - ψ (x + y) - e * deriv ψ (x + y)| := by
        simp only [add_assoc]
      rw [e2, Real.norm_of_nonneg (sq_nonneg e), mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hC
    refine hO.trans_isLittleO ?_
    simpa only [pow_one] using (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 2))
  have hall : ∀ n : ℕ, ∀ ψ, Tst ψ → ContDiff ℝ n fun x => L fun y => ψ (x + y) := by
    intro n
    induction n with
    | zero =>
      intro ψ hψ
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hder ψ hψ x).continuousAt)
    | succ n ih =>
      intro ψ hψ
      have hd : deriv (fun x => L fun y => ψ (x + y)) = fun x => L fun y => deriv ψ (x + y) := funext fun x => (hder ψ hψ x).deriv
      push_cast
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x => (hder ψ hψ x).differentiableAt, fun h => absurd h (by simp), ?_⟩
      rw [hd]; exact ih _ hψ.deriv
  exact contDiff_infty.mpr fun n => hall n ψ hψ

end DiffusionWaves.SplitAux
