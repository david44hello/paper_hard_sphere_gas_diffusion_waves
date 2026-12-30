-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateSquareAuxC

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The integrand of the duality: the equation of `Q` with the weight `ψ`, where `∂_y L` is moved to `ψ`. -/
noncomputable def lsqDual (D b : ℝ) (β ψ Qt Qy Qyy L Ly : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ψ s y * (Qt s y + (b + β s y) * Qy s y - D * Qyy s y - Ly s y) - dy ψ s y * L s y

/-- The current in space. -/
noncomputable def lsqCurrent (D b : ℝ) (β ψ Q Qy L : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  -(((b + β s y) * ψ s y + D * dy ψ s y) * Q s y) + D * ψ s y * Qy s y + ψ s y * L s y

lemma lsq_current_deriv {D b T t y₀ : ℝ} {β ψ Q Qt Qy Qyy L Ly : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b T t y₀ β ψ)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ)
    (hQy : HasDerivAt (Q s) (Qy s y) y) (hQyy : HasDerivAt (Qy s) (Qyy s y) y)
    (hL : HasDerivAt (L s) (Ly s y) y) :
    dt ψ s y = -(dy β s y * ψ s y + (b + β s y) * dy ψ s y) - D * (dy^[2] ψ) s y ∧
    HasDerivAt (lsqCurrent D b β ψ Q Qy L s)
      (dt ψ s y * Q s y + ψ s y * Qt s y - lsqDual D b β ψ Qt Qy Qyy L Ly s y) y := by
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨h₁, h₂⟩ := lsq_slice_deriv hψ.smooth hs' y
  have hb := (lsq_slice_deriv hβ hs' y).1
  have hbb : HasDerivAt (fun x => b + β s x) (dy β s y) y := hb.const_add b
  have hj : HasDerivAt (fun x => (b + β s x) * ψ s x)
      (dy β s y * ψ s y + (b + β s y) * dy ψ s y) y := hbb.mul h₁
  have he : dt ψ s y = -(dy β s y * ψ s y + (b + β s y) * dy ψ s y) - D * (dy^[2] ψ) s y := by
    have h := hψ.eq s hs y
    have hj' : dy (fun s' x => (b + β s' x) * ψ s' x) s y =
        dy β s y * ψ s y + (b + β s y) * dy ψ s y := hj.deriv
    rw [hj'] at h
    linarith
  refine ⟨he, ?_⟩
  have hd₁ : HasDerivAt (fun x => D * dy ψ s x) (D * (dy^[2] ψ) s y) y := h₂.const_mul D
  have hd₂ : HasDerivAt (fun x => D * ψ s x) (D * dy ψ s y) y := h₁.const_mul D
  have h : HasDerivAt (lsqCurrent D b β ψ Q Qy L s)
      (-(((dy β s y * ψ s y + (b + β s y) * dy ψ s y) + D * (dy^[2] ψ) s y) * Q s y +
          ((b + β s y) * ψ s y + D * dy ψ s y) * Qy s y) +
        ((D * dy ψ s y) * Qy s y + (D * ψ s y) * Qyy s y) +
        (dy ψ s y * L s y + ψ s y * Ly s y)) y :=
    ((((hj.add hd₁).mul hQy).neg).add (hd₂.mul hQyy)).add (h₁.mul hL)
  convert h using 1
  rw [he]
  unfold lsqDual
  ring

/-- **Duality on the time interval.** The integral of the equation of `Q` against `ψ` is the difference of two mean values of `Q`. -/
lemma lsq_duality {D b T t y₀ N M : ℝ} {β ψ Q Qt Qy Qyy L Ly : ℝ → ℝ → ℝ}
    (htt : T < t) (hψ : BackDensity D b T t y₀ β ψ)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1)
    (hby : ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |dy β s y| ≤ B)
    (hQc : ContinuousOn (Function.uncurry Q) (Icc T t ×ˢ univ))
    (hQ : ∀ s ∈ Icc T t, ∀ y, |Q s y| ≤ N)
    (hQt : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (fun r => Q r y) (Qt s y) s)
    (hQy : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (Q s) (Qy s y) y)
    (hQyy : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (Qy s) (Qyy s y) y)
    (hL : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (L s) (Ly s y) y)
    (hQtc : ∀ s ∈ Ioo T t, Continuous (Qt s))
    (hQt' : ∀ s ∈ Ioo T t, ∀ y, |Qt s y| ≤ M * (1 + |y|))
    (hQy' : ∀ s ∈ Ioo T t, ∀ y, |Qy s y| ≤ M)
    (hL' : ∀ s ∈ Ioo T t, ∀ y, |L s y| ≤ M)
    (hR : lsqInt T t (lsqDual D b β ψ Qt Qy Qyy L Ly)) :
    |lsqVal T t (lsqDual D b β ψ Qt Qy Qyy L Ly)| ≤ 2 * N := by
  obtain ⟨B₁, hB₁⟩ := hby
  obtain ⟨B, hB⟩ := hψ.decay
  have hTI : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
  have htI : t ∈ Icc T t := ⟨htt.le, le_rfl⟩
  have hB₁0 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ T hTI 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hQ T hTI 0)
  have hmid : (T + t) / 2 ∈ Ioo T t := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hQy' _ hmid 0)
  have hdec (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      ψ s y ≤ B * Real.exp (-|y|) ∧ |dy ψ s y| ≤ B * Real.exp (-|y|) ∧
        |(dy^[2] ψ) s y| ≤ B * Real.exp (-|y|) := by
    have h := hB s hs y
    have h₀ := (hψ.pos s hs y).le
    have h₁ := abs_nonneg (dy ψ s y)
    have h₂ := abs_nonneg ((dy^[2] ψ) s y)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hψc (s : ℝ) (hs : s ∈ Icc T t) : Continuous (ψ s) := (lsq_slice hψ.smooth hs).continuous
  have hQs (s : ℝ) (hs : s ∈ Icc T t) : Continuous (Q s) :=
    hQc.comp_continuous (f := fun y : ℝ => (s, y)) (by fun_prop) (fun _ => ⟨hs, mem_univ _⟩)
  have hyc (y : ℝ) {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc T t ×ˢ univ)) :
      ContinuousOn (fun s => g s y) (Icc T t) :=
    hg.comp (f := fun s : ℝ => (s, y)) (by fun_prop) (fun s hs => ⟨hs, mem_univ _⟩)
  let G : ℝ → ℝ := fun s => ∫ y, ψ s y * Q s y
  -- the mean value is bounded
  have hG (s : ℝ) (hs : s ∈ Icc T t) : |G s| ≤ N := by
    have hm := hψ.mass s hs
    calc |G s| ≤ ∫ y, ‖ψ s y * Q s y‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, ψ s y * N := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hm.1.mul_const N)
          (ae_of_all _ fun y => ?_)
        change ‖ψ s y * Q s y‖ ≤ ψ s y * N
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos s hs y)]
        exact mul_le_mul_of_nonneg_left (hQ s hs y) (hψ.pos s hs y).le
      _ = N := by rw [integral_mul_const, hm.2, one_mul]
  -- and continuous
  have hint : ∀ s ∈ Icc T t, ∀ y, ‖ψ s y * Q s y‖ ≤ B * N * Real.exp (-|y|) := by
    intro s hs y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos s hs y)]
    have := mul_le_mul (hdec s hs y).1 (hQ s hs y) (abs_nonneg _)
      ((hψ.pos s hs y).le.trans (hdec s hs y).1)
    linarith
  have hGc : ContinuousOn G (Icc T t) := by
    refine continuousOn_of_dominated (bound := fun y => B * N * Real.exp (-|y|))
      (fun s hs => ((hψc s hs).mul (hQs s hs)).aestronglyMeasurable)
      (fun s hs => ae_of_all _ (hint s hs)) (lsq_exp_int.const_mul _) (ae_of_all _ fun y => ?_)
    exact (hyc y hψ.smooth.continuousOn).mul (hyc y hQc)
  -- its derivative
  let W : ℝ → ℝ → ℝ := fun s y => dt ψ s y * Q s y + ψ s y * Qt s y
  let K := B * ((B₁ + (|b| + 1) + |D|) * N + M)
  have hW (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) : ‖W s y‖ ≤ K * lsqTail y := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨d₀, d₁, d₂⟩ := hdec s hs' y
    have hp := (hψ.pos s hs' y).le
    let e := B * Real.exp (-|y|)
    have he : 0 ≤ e := hp.trans d₀
    have hbb : |b + β s y| ≤ |b| + 1 :=
      (abs_add_le _ _).trans (add_le_add le_rfl (hb s hs' y))
    have ht : |dt ψ s y| ≤ (B₁ + (|b| + 1) + |D|) * e := by
      rw [(lsq_current_deriv (Qt := Qt) hψ hβ hs y (hQy s hs y) (hQyy s hs y) (hL s hs y)).1]
      have h₁ : |dy β s y * ψ s y| ≤ B₁ * e := by
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul (hB₁ s hs' y) d₀ hp hB₁0
      have h₂ : |(b + β s y) * dy ψ s y| ≤ (|b| + 1) * e := by
        rw [abs_mul]
        exact mul_le_mul hbb d₁ (abs_nonneg _) (by positivity)
      have h₃ : |D * (dy^[2] ψ) s y| ≤ |D| * e := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left d₂ (abs_nonneg _)
      rw [abs_le] at h₁ h₂ h₃ ⊢
      constructor <;> linarith
    have h₁ : |dt ψ s y * Q s y| ≤ (B₁ + (|b| + 1) + |D|) * e * N := by
      rw [abs_mul]
      exact mul_le_mul ht (hQ s hs' y) (abs_nonneg _) (by positivity)
    have h₂ : |ψ s y * Qt s y| ≤ e * (M * (1 + |y|)) := by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul d₀ (hQt' s hs y) (abs_nonneg _) he
    have h₃ : e ≤ e * (1 + |y|) := by nlinarith [abs_nonneg y, mul_nonneg he (abs_nonneg y)]
    have h₄ : (B₁ + (|b| + 1) + |D|) * N * e ≤ (B₁ + (|b| + 1) + |D|) * N * (e * (1 + |y|)) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    have h₅ : K * lsqTail y = (B₁ + (|b| + 1) + |D|) * N * (e * (1 + |y|)) + e * (M * (1 + |y|)) := by
      unfold K lsqTail e
      ring
    rw [h₅]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hWd (s : ℝ) (hs : s ∈ Ioo T t) :
      Integrable (W s) volume ∧ HasDerivAt G (∫ y, W s y) s := by
    have hs' := Ioo_subset_Icc_self hs
    have hdtc : Continuous (dt ψ s) := by
      have he : dt ψ s = fun y => -(dy β s y * ψ s y + (b + β s y) * dy ψ s y) - D * (dy^[2] ψ) s y :=
        funext fun y => (lsq_current_deriv (Qt := Qt) hψ hβ hs y (hQy s hs y) (hQyy s hs y) (hL s hs y)).1
      have c₁ : Continuous (dy β s) :=
        continuous_iff_continuousAt.mpr fun y => (lsq_slice_deriv hβ hs' y).2.continuousAt
      have c₂ : Continuous (dy ψ s) :=
        continuous_iff_continuousAt.mpr fun y => (lsq_slice_deriv hψ.smooth hs' y).2.continuousAt
      have c₃ : Continuous ((dy^[2] ψ) s) :=
        ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 (lsq_slice hψ.smooth hs')).2).2).continuous
      have c₄ : Continuous (β s) := (lsq_slice hβ hs').continuous
      rw [he]
      exact (((c₁.mul (hψc s hs')).add ((continuous_const.add c₄).mul c₂)).neg).sub
        (continuous_const.mul c₃)
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s y => ψ s y * Q s y) (F' := W)
      (bound := fun y => K * lsqTail y) (Ioo_mem_nhds hs.1 hs.2) ?_ ?_ ?_
      (ae_of_all _ fun y r hr => hW r hr y) (lsq_tail_int.const_mul K)
      (ae_of_all _ fun y r hr => (lsq_time_deriv hψ.smooth hr y).mul (hQt r hr y))
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hr' := Ioo_subset_Icc_self hr
      exact ((hψc r hr').mul (hQs r hr')).aestronglyMeasurable
    · exact (lsq_exp_int.const_mul (B * N)).mono'
        ((hψc s hs').mul (hQs s hs')).aestronglyMeasurable (ae_of_all _ (hint s hs'))
    · exact ((hdtc.mul (hQs s hs')).add ((hψc s hs').mul (hQtc s hs))).aestronglyMeasurable
  -- the current has the integral zero
  have hzero (s : ℝ) (hs : s ∈ Ioo T t) :
      (∫ y, W s y) = ∫ y, lsqDual D b β ψ Qt Qy Qyy L Ly s y := by
    have hs' := Ioo_subset_Icc_self hs
    have hd (y : ℝ) := (lsq_current_deriv (Qt := Qt) hψ hβ hs y (hQy s hs y) (hQyy s hs y) (hL s hs y)).2
    have hi := (hWd s hs).1.sub (hR.1 s hs')
    have hc : Integrable (lsqCurrent D b β ψ Q Qy L s) volume := by
      have hcc : Continuous (lsqCurrent D b β ψ Q Qy L s) :=
        continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
      refine (lsq_exp_int.const_mul (B * ((|b| + 1 + |D|) * N + |D| * M + M))).mono'
        hcc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      obtain ⟨d₀, d₁, d₂⟩ := hdec s hs' y
      have hp := (hψ.pos s hs' y).le
      let e := B * Real.exp (-|y|)
      have he : 0 ≤ e := hp.trans d₀
      have hbb : |b + β s y| ≤ |b| + 1 :=
        (abs_add_le _ _).trans (add_le_add le_rfl (hb s hs' y))
      have h₁ : |(b + β s y) * ψ s y + D * dy ψ s y| ≤ (|b| + 1 + |D|) * e := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hp, add_mul]
        exact add_le_add (mul_le_mul hbb d₀ hp (by positivity))
          (mul_le_mul_of_nonneg_left d₁ (abs_nonneg _))
      have h₂ : |((b + β s y) * ψ s y + D * dy ψ s y) * Q s y| ≤ (|b| + 1 + |D|) * e * N := by
        rw [abs_mul]
        exact mul_le_mul h₁ (hQ s hs' y) (abs_nonneg _) (by positivity)
      have h₃ : |D * ψ s y * Qy s y| ≤ |D| * e * M := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left d₀ (abs_nonneg _)) (hQy' s hs y)
          (abs_nonneg _) (by positivity)
      have h₄ : |ψ s y * L s y| ≤ e * M := by
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul d₀ (hL' s hs y) (abs_nonneg _) he
      have h₅ : B * ((|b| + 1 + |D|) * N + |D| * M + M) * Real.exp (-|y|) =
          (|b| + 1 + |D|) * e * N + |D| * e * M + e * M := by
        unfold e
        ring
      rw [h₅, Real.norm_eq_abs]
      unfold lsqCurrent
      rw [abs_le] at h₂ h₃ h₄ ⊢
      constructor <;> linarith
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hd hi hc
    have h' := integral_sub (hWd s hs).1 (hR.1 s hs')
    have h'' : (∫ y, (W s y - lsqDual D b β ψ Qt Qy Qyy L Ly s y)) = 0 := h
    rw [h'] at h''
    linarith
  have hRi : IntervalIntegrable (fun s => ∫ y, lsqDual D b β ψ Qt Qy Qyy L Ly s y) volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htt.le]
    exact hR.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt.le hGc
    (fun s hs => by have h := (hWd s hs).2; rw [hzero s hs] at h; exact h) hRi
  have hval : lsqVal T t (lsqDual D b β ψ Qt Qy Qyy L Ly) = G t - G T := by
    rw [← hftc, intervalIntegral.integral_of_le htt.le, ← integral_Icc_eq_integral_Ioc]
    rfl
  rw [hval]
  have h₁ := abs_le.mp (hG t htI)
  have h₂ := abs_le.mp (hG T hTI)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DiffusionWaves
