-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxA

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

/-- The majorant `(1 + |y|) e^{-|y|}` of all products with the density. -/
noncomputable def psdTail (y : ℝ) : ℝ := (1 + |y|) * Real.exp (-|y|)

lemma psd_tail_nonneg (y : ℝ) : 0 ≤ psdTail y := by unfold psdTail; positivity

lemma psd_exp_le_tail (y : ℝ) : Real.exp (-|y|) ≤ psdTail y := by
  unfold psdTail
  nlinarith [mul_nonneg (abs_nonneg y) (Real.exp_pos (-|y|)).le]

lemma psd_tail_cont : Continuous psdTail := by unfold psdTail; fun_prop

lemma psd_exp_int : Integrable (fun y : ℝ => Real.exp (-|y|)) volume := by
  have hl : IntegrableOn Real.exp (Iic (0 : ℝ)) := integrableOn_exp_Iic 0
  have hr : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) := by
    exact integrableOn_exp_neg_Ioi 0
  have hl' : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Iic 0) := by
    refine Integrable.congr hl ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    simp [abs_of_nonpos (show y ≤ 0 from hy)]
  have hr' : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Ioi 0) := by
    refine Integrable.congr hr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp [abs_of_pos (show 0 < y from hy)]
  have hu : Iic (0 : ℝ) ∪ Ioi 0 = univ := by
    ext y
    simp
  simpa only [hu, integrableOn_univ] using hl'.union hr'

lemma psd_tail_int : Integrable psdTail volume := by
  have h := (psd_exp_int.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)).const_mul 2
  refine h.mono' psd_tail_cont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (psd_tail_nonneg y)]
  unfold psdTail
  have hy : |1 / 2 * y| = |y| / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  rw [hy]
  have h₁ := Real.add_one_le_exp (|y| / 2)
  have h₂ : Real.exp (-|y|) = Real.exp (-(|y| / 2)) * Real.exp (-(|y| / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  have h₃ : Real.exp (|y| / 2) * Real.exp (-(|y| / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h₄ := Real.exp_pos (-(|y| / 2))
  have h₅ : (1 + |y|) * Real.exp (-(|y| / 2)) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right (show 1 + |y| ≤ 2 * Real.exp (|y| / 2) by linarith) h₄.le
    linarith
  rw [h₂]
  nlinarith

lemma psd_tail_lsqInt {T t M : ℝ} {f : ℝ → ℝ → ℝ} (htt : T < t)
    (hc : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ M * psdTail y) : lsqInt T t f := by
  have hi (s : ℝ) (hs : s ∈ Icc T t) : Integrable (f s) volume := by
    have hk : Continuous (fun y : ℝ => (s, y)) := by fun_prop
    have hcs : Continuous (f s) := hc.comp_continuous hk (fun _ => ⟨hs, mem_univ _⟩)
    exact (psd_tail_int.const_mul M).mono' hcs.aestronglyMeasurable (ae_of_all _ (hb s hs))
  refine ⟨hi, ?_⟩
  let r : ℝ → ℝ := fun s => max T (min t s)
  have hr : Continuous r := by
    unfold r
    fun_prop
  have hrmem (s : ℝ) : r s ∈ Icc T t :=
    ⟨le_max_left _ _, max_le htt.le (min_le_left _ _)⟩
  have hrc : Continuous (fun x : ℝ × ℝ => (r x.1, x.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  have hcc : Continuous (fun x : ℝ × ℝ => f (r x.1) x.2) :=
    hc.comp_continuous hrc (fun x => ⟨hrmem x.1, mem_univ _⟩)
  have hm : StronglyMeasurable (fun s => ∫ y, f (r s) y) := by
    exact hcc.stronglyMeasurable.integral_prod_right
  have hmeas : AEStronglyMeasurable (fun s => ∫ y, f s y)
      (volume.restrict (Icc T t)) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hrs : r s = s := by
      simp [r, min_eq_right hs.2, max_eq_right hs.1]
    rw [hrs]
  have hconst : Integrable (fun _ : ℝ => ∫ y, M * psdTail y) (volume.restrict (Icc T t)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi s hs).norm (psd_tail_int.const_mul M) (hb s hs))

lemma psd_int_congr {T t : ℝ} {f g : ℝ → ℝ → ℝ} (hf : lsqInt T t f)
    (he : ∀ s ∈ Icc T t, ∀ y, g s y = f s y) :
    lsqInt T t g ∧ lsqVal T t g = lsqVal T t f := by
  have h (s : ℝ) (hs : s ∈ Icc T t) : g s = f s := funext (he s hs)
  have ha : (fun s => ∫ y, f s y) =ᵐ[volume.restrict (Icc T t)] (fun s => ∫ y, g s y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact congrArg (fun k : ℝ → ℝ => ∫ y, k y) (h s hs).symm
  exact ⟨⟨fun s hs => by rw [h s hs]; exact hf.1 s hs, hf.2.congr ha⟩, integral_congr_ae ha.symm⟩

lemma psd_slice {T t : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc T t) : ContDiff ℝ (⊤ : ℕ∞) (g s) := by
  apply contDiffOn_univ.mp
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨hs, mem_univ y⟩)

/-- The space derivatives on the closed slab. -/
lemma psd_slice_deriv {T t : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    HasDerivAt (g s) (dy g s y) y ∧ HasDerivAt (dy g s) ((dy^[2] g) s y) y := by
  have h := psd_slice hg hs
  have h' : ContDiff ℝ (⊤ : ℕ∞) (deriv (g s)) := (contDiff_infty_iff_deriv.1 h).2
  exact ⟨(h.differentiable (by simp) y).hasDerivAt,
    (h'.differentiable (by simp) y).hasDerivAt⟩

lemma psd_dy_slab {T t : ℝ} (htt : T < t) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ)) :
    ContinuousOn (Function.uncurry (dy g)) (Icc T t ×ˢ univ) := by
  let E := Icc T t ×ˢ (univ : Set ℝ)
  have hE : UniqueDiffOn ℝ E := (uniqueDiffOn_Icc htt).prod uniqueDiffOn_univ
  have hf : ContinuousOn (fderivWithin ℝ (Function.uncurry g) E) E :=
    hg.continuousOn_fderivWithin hE (by simp)
  have hc : ContinuousOn (fun x => fderivWithin ℝ (Function.uncurry g) E x (0, 1)) E :=
    hf.clm_apply continuousOn_const
  refine hc.congr ?_
  rintro ⟨s, y⟩ hx
  have hd := ((hg.differentiableOn (by simp)) (s, y) hx).hasFDerivWithinAt
  have hp : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have hq := hd.comp_hasDerivWithinAt (s := univ) y hp.hasDerivWithinAt
    (fun r _ => ⟨hx.1, mem_univ r⟩)
  rw [hasDerivWithinAt_univ] at hq
  exact hq.deriv

lemma psd_time_deriv {T t : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun r => g r y) (dt g s y) s :=
  (lsq_partial_form isOpen_Ioo (hg.mono (prod_mono Ioo_subset_Icc_self le_rfl)) s hs y).1
    |>.differentiableAt.hasDerivAt

/-- The primitive in space that vanishes at zero. -/
noncomputable def psdPrim (f : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, f s x

lemma psd_prim_cont {T t : ℝ} (htt : T < t) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) :
    ContinuousOn (Function.uncurry (psdPrim f)) (Icc T t ×ˢ univ) := by
  let r : ℝ → ℝ := fun s => max T (min t s)
  have hr : Continuous r := by
    unfold r
    fun_prop
  have hrmem (s : ℝ) : r s ∈ Icc T t :=
    ⟨le_max_left _ _, max_le htt.le (min_le_left _ _)⟩
  let k : ℝ × ℝ → ℝ → ℝ := fun x z => f (r x.1) z
  have hk : Continuous (Function.uncurry k) :=
    hf.comp_continuous (f := fun x : (ℝ × ℝ) × ℝ => (r x.1.1, x.2))
      ((hr.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
      (fun x => ⟨hrmem x.1.1, mem_univ _⟩)
  have hc : Continuous (fun x : ℝ × ℝ => ∫ z in (0 : ℝ)..x.2, k x z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hk continuous_snd
  refine hc.continuousOn.congr ?_
  rintro ⟨s, y⟩ hx
  have hrs : r s = s := by
    simp [r, min_eq_right hx.1.2, max_eq_right hx.1.1]
  change (∫ z in (0 : ℝ)..y, f s z) = ∫ z in (0 : ℝ)..y, f (r s) z
  rw [hrs]

lemma psd_prim_bound {f : ℝ → ℝ → ℝ} {s B : ℝ} (hb : ∀ y, |f s y| ≤ B) (y : ℝ) :
    |psdPrim f s y| ≤ B * |y| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
    (f := f s) (C := B) (fun x _ => hb x)
  simpa [psdPrim] using h

lemma psd_prim_time {T t B : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ∀ s ∈ Icc T t, Continuous (f s)) (hg : ∀ s ∈ Icc T t, Continuous (g s))
    (hd : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun r => f r y) (g s y) s)
    (hb : ∀ s ∈ Icc T t, ∀ y, |g s y| ≤ B) {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun r => psdPrim f r y) (psdPrim g s y) s := by
  have hs' := Ioo_subset_Icc_self hs
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => B) (F := f) (F' := g) (Ioo_mem_nhds hs.1 hs.2) ?_
    ((hf s hs').intervalIntegrable _ _) (hg s hs').aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hf r (Ioo_subset_Icc_self hr)).aestronglyMeasurable
  · exact ae_of_all _ fun x _ r hr => hb r (Ioo_subset_Icc_self hr) x
  · exact ae_of_all _ fun x _ r hr => hd r (Ioo_subset_Icc_self hr) x

/-- The integrand of the duality: the equation of `Q` with the weight `ψ`, where `∂_y L` is moved to `ψ`. -/
noncomputable def psdDual (D b : ℝ) (β ψ Qt Qy Qyy L Ly : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ψ s y * (Qt s y + (b + β s y) * Qy s y - D * Qyy s y - Ly s y) - dy ψ s y * L s y

/-- The current in space. -/
noncomputable def psdCurrent (D b : ℝ) (β ψ Q Qy L : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  -(((b + β s y) * ψ s y + D * dy ψ s y) * Q s y) + D * ψ s y * Qy s y + ψ s y * L s y

lemma psd_current_deriv {D b T t y₀ : ℝ} {β ψ Q Qt Qy Qyy L Ly : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b T t y₀ β ψ)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ)
    (hQy : HasDerivAt (Q s) (Qy s y) y) (hQyy : HasDerivAt (Qy s) (Qyy s y) y)
    (hL : HasDerivAt (L s) (Ly s y) y) :
    dt ψ s y = -(dy β s y * ψ s y + (b + β s y) * dy ψ s y) - D * (dy^[2] ψ) s y ∧
    HasDerivAt (psdCurrent D b β ψ Q Qy L s)
      (dt ψ s y * Q s y + ψ s y * Qt s y - psdDual D b β ψ Qt Qy Qyy L Ly s y) y := by
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨h₁, h₂⟩ := psd_slice_deriv hψ.smooth hs' y
  have hb := (psd_slice_deriv hβ hs' y).1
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
  have h : HasDerivAt (psdCurrent D b β ψ Q Qy L s)
      (-(((dy β s y * ψ s y + (b + β s y) * dy ψ s y) + D * (dy^[2] ψ) s y) * Q s y +
          ((b + β s y) * ψ s y + D * dy ψ s y) * Qy s y) +
        ((D * dy ψ s y) * Qy s y + (D * ψ s y) * Qyy s y) +
        (dy ψ s y * L s y + ψ s y * Ly s y)) y :=
    ((((hj.add hd₁).mul hQy).neg).add (hd₂.mul hQyy)).add (h₁.mul hL)
  convert h using 1
  rw [he]
  unfold psdDual
  ring

/-- **Duality on the time interval.** The integral of the equation of `Q` against `ψ` is the difference of two mean values of `Q`. -/
lemma psd_duality {D b T t y₀ N M : ℝ} {β ψ Q Qt Qy Qyy L Ly : ℝ → ℝ → ℝ}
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
    (hR : lsqInt T t (psdDual D b β ψ Qt Qy Qyy L Ly)) :
    lsqVal T t (psdDual D b β ψ Qt Qy Qyy L Ly) = (∫ y, ψ t y * Q t y) - ∫ y, ψ T y * Q T y := by
  obtain ⟨B₁, hB₁⟩ := hby
  obtain ⟨B, hB⟩ := hψ.decay
  have hTI : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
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
  have hψc (s : ℝ) (hs : s ∈ Icc T t) : Continuous (ψ s) := (psd_slice hψ.smooth hs).continuous
  have hQs (s : ℝ) (hs : s ∈ Icc T t) : Continuous (Q s) :=
    hQc.comp_continuous (f := fun y : ℝ => (s, y)) (by fun_prop) (fun _ => ⟨hs, mem_univ _⟩)
  have hyc (y : ℝ) {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc T t ×ˢ univ)) :
      ContinuousOn (fun s => g s y) (Icc T t) :=
    hg.comp (f := fun s : ℝ => (s, y)) (by fun_prop) (fun s hs => ⟨hs, mem_univ _⟩)
  let G : ℝ → ℝ := fun s => ∫ y, ψ s y * Q s y
  -- the mean value is continuous
  have hint : ∀ s ∈ Icc T t, ∀ y, ‖ψ s y * Q s y‖ ≤ B * N * Real.exp (-|y|) := by
    intro s hs y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos s hs y)]
    have := mul_le_mul (hdec s hs y).1 (hQ s hs y) (abs_nonneg _)
      ((hψ.pos s hs y).le.trans (hdec s hs y).1)
    linarith
  have hGc : ContinuousOn G (Icc T t) := by
    refine continuousOn_of_dominated (bound := fun y => B * N * Real.exp (-|y|))
      (fun s hs => ((hψc s hs).mul (hQs s hs)).aestronglyMeasurable)
      (fun s hs => ae_of_all _ (hint s hs)) (psd_exp_int.const_mul _) (ae_of_all _ fun y => ?_)
    exact (hyc y hψ.smooth.continuousOn).mul (hyc y hQc)
  -- its derivative
  let W : ℝ → ℝ → ℝ := fun s y => dt ψ s y * Q s y + ψ s y * Qt s y
  let K := B * ((B₁ + (|b| + 1) + |D|) * N + M)
  have hW (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) : ‖W s y‖ ≤ K * psdTail y := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨d₀, d₁, d₂⟩ := hdec s hs' y
    have hp := (hψ.pos s hs' y).le
    let e := B * Real.exp (-|y|)
    have he : 0 ≤ e := hp.trans d₀
    have hbb : |b + β s y| ≤ |b| + 1 :=
      (abs_add_le _ _).trans (add_le_add le_rfl (hb s hs' y))
    have ht : |dt ψ s y| ≤ (B₁ + (|b| + 1) + |D|) * e := by
      rw [(psd_current_deriv (Qt := Qt) hψ hβ hs y (hQy s hs y) (hQyy s hs y) (hL s hs y)).1]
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
    have h₅ : K * psdTail y = (B₁ + (|b| + 1) + |D|) * N * (e * (1 + |y|)) + e * (M * (1 + |y|)) := by
      unfold K psdTail e
      ring
    rw [h₅]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hWd (s : ℝ) (hs : s ∈ Ioo T t) :
      Integrable (W s) volume ∧ HasDerivAt G (∫ y, W s y) s := by
    have hs' := Ioo_subset_Icc_self hs
    have hdtc : Continuous (dt ψ s) := by
      have he : dt ψ s = fun y => -(dy β s y * ψ s y + (b + β s y) * dy ψ s y) - D * (dy^[2] ψ) s y :=
        funext fun y => (psd_current_deriv (Qt := Qt) hψ hβ hs y (hQy s hs y) (hQyy s hs y) (hL s hs y)).1
      have c₁ : Continuous (dy β s) :=
        continuous_iff_continuousAt.mpr fun y => (psd_slice_deriv hβ hs' y).2.continuousAt
      have c₂ : Continuous (dy ψ s) :=
        continuous_iff_continuousAt.mpr fun y => (psd_slice_deriv hψ.smooth hs' y).2.continuousAt
      have c₃ : Continuous ((dy^[2] ψ) s) :=
        ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 (psd_slice hψ.smooth hs')).2).2).continuous
      have c₄ : Continuous (β s) := (psd_slice hβ hs').continuous
      rw [he]
      exact (((c₁.mul (hψc s hs')).add ((continuous_const.add c₄).mul c₂)).neg).sub
        (continuous_const.mul c₃)
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s y => ψ s y * Q s y) (F' := W)
      (bound := fun y => K * psdTail y) (Ioo_mem_nhds hs.1 hs.2) ?_ ?_ ?_
      (ae_of_all _ fun y r hr => hW r hr y) (psd_tail_int.const_mul K)
      (ae_of_all _ fun y r hr => (psd_time_deriv hψ.smooth hr y).mul (hQt r hr y))
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hr' := Ioo_subset_Icc_self hr
      exact ((hψc r hr').mul (hQs r hr')).aestronglyMeasurable
    · exact (psd_exp_int.const_mul (B * N)).mono'
        ((hψc s hs').mul (hQs s hs')).aestronglyMeasurable (ae_of_all _ (hint s hs'))
    · exact ((hdtc.mul (hQs s hs')).add ((hψc s hs').mul (hQtc s hs))).aestronglyMeasurable
  -- the current has the integral zero
  have hzero (s : ℝ) (hs : s ∈ Ioo T t) :
      (∫ y, W s y) = ∫ y, psdDual D b β ψ Qt Qy Qyy L Ly s y := by
    have hs' := Ioo_subset_Icc_self hs
    have hd (y : ℝ) := (psd_current_deriv (Qt := Qt) hψ hβ hs y (hQy s hs y) (hQyy s hs y) (hL s hs y)).2
    have hi := (hWd s hs).1.sub (hR.1 s hs')
    have hc : Integrable (psdCurrent D b β ψ Q Qy L s) volume := by
      have hcc : Continuous (psdCurrent D b β ψ Q Qy L s) :=
        continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
      refine (psd_exp_int.const_mul (B * ((|b| + 1 + |D|) * N + |D| * M + M))).mono'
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
      unfold psdCurrent
      rw [abs_le] at h₂ h₃ h₄ ⊢
      constructor <;> linarith
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hd hi hc
    have h' := integral_sub (hWd s hs).1 (hR.1 s hs')
    have h'' : (∫ y, (W s y - psdDual D b β ψ Qt Qy Qyy L Ly s y)) = 0 := h
    rw [h'] at h''
    linarith
  have hRi : IntervalIntegrable (fun s => ∫ y, psdDual D b β ψ Qt Qy Qyy L Ly s y) volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htt.le]
    exact hR.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt.le hGc
    (fun s hs => by have h := (hWd s hs).2; rw [hzero s hs] at h; exact h) hRi
  have hval : lsqVal T t (psdDual D b β ψ Qt Qy Qyy L Ly) = G t - G T := by
    rw [← hftc, intervalIntegral.integral_of_le htt.le, ← integral_Icc_eq_integral_Ioc]
    rfl
  exact hval

lemma lsq_alg_sub {P : FluidPar} {T : ℝ} {F : Flow} {f g : ℝ → ℝ → ℝ}
    (hf : lsqAlg P T F f) (hg : lsqAlg P T F g) :
    lsqAlg P T F (fun s y => f s y - g s y) := by
  refine .congr (.add hf (.mul (.const (-1)) hg)) ?_
  intro s hs y
  ring

noncomputable def lsqRatio (P : FluidPar) : ℝ :=
  Real.sqrt P.γ / P.cp

lemma psd_alg_d {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => f r y) (dt f s y) s ∧ HasDerivAt (f s) (dy f s y) y := by
  obtain ⟨g, h, _, _, hd⟩ := lsq_alg_deriv hF hf
  exact ⟨(hd s hs y).1.differentiableAt.hasDerivAt, (hd s hs y).2.differentiableAt.hasDerivAt⟩

/-- The viscous flux of the velocity. -/
noncomputable def psdJu (P : FluidPar) (F : Flow) (s x : ℝ) : ℝ :=
  P.μ₁ * dy F.u s x + F.Ru s x

/-- The flux of the entropy. -/
noncomputable def psdJS (P : FluidPar) (F : Flow) (s x : ℝ) : ℝ :=
  P.α * (dy F.S s x + dy F.p s x / F.p s x) + F.RS s x

lemma psd_algs {P : FluidPar} {T : ℝ} {F : Flow} (hF : F.Solves P (Ioi (T - 1))) :
    lsqAlg P T F F.u ∧ lsqAlg P T F F.S ∧ lsqAlg P T F F.p' ∧ lsqAlg P T F (F.τ P) ∧
      lsqAlg P T F (F.z P 0) ∧ lsqAlg P T F (psdJu P F) ∧ lsqAlg P T F (psdJS P F) ∧
        lsqAlg P T F (lsqFlux P F) := by
  have hp : lsqAlg P T F F.p' := .jet _ hF.tame_p 0 0
  have hv : lsqAlg P T F F.u := .jet _ hF.tame_u 0 0
  have hS : lsqAlg P T F F.S := .jet _ hF.tame_S 0 0
  have hdu : lsqAlg P T F (dy F.u) := .jet _ hF.tame_u 0 1
  have hdS : lsqAlg P T F (dy F.S) := .jet _ hF.tame_S 0 1
  have hdp : lsqAlg P T F (dy F.p) := by
    refine .congr (.jet F.p' hF.tame_p 0 1) ?_
    intro s hs y
    exact (lsq_z_deriv hF s hs y).1.symm
  have hτ : lsqAlg P T F (F.τ P) := by
    refine .congr (.mul (.power (-(1 / P.γ))) (.expo P.cp⁻¹)) ?_
    intro s hs y
    unfold Flow.τ
    rw [show F.S s y / P.cp = P.cp⁻¹ * F.S s y by rw [div_eq_mul_inv, mul_comm]]
  have hsc : lsqAlg P T F (fun s y => F.S s y / P.cp) := by
    refine .congr (.mul hS (.const P.cp⁻¹)) ?_
    intro s hs y
    exact div_eq_mul_inv _ _
  have hz : lsqAlg P T F (F.z P 0) :=
    .add hv (.mul (.const (Real.sqrt P.γ)) (lsq_alg_sub hsc (lsq_alg_sub hτ (.const 1))))
  have hrat : lsqAlg P T F (fun s y => dy F.p s y / F.p s y) := by
    refine .congr (.mul hdp (.power (-1))) ?_
    intro s hs y
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  have h₁ : lsqAlg P T F (psdJu P F) :=
    .add (.mul (.const P.μ₁) hdu) (.jet _ hF.tame_Ru 0 0)
  have h₂ : lsqAlg P T F (psdJS P F) :=
    .add (.mul (.const P.α) (.add hdS hrat)) (.jet _ hF.tame_RS 0 0)
  exact ⟨hv, hS, hp, hτ, hz, h₁, h₂,
    lsq_alg_sub (.add (lsq_alg_sub h₁ hp) (.mul (.const (Real.sqrt P.γ / P.cp)) h₂))
      (.mul (.const (Real.sqrt P.γ)) hv)⟩

/-- The conservation law of the wave that moves to the right. -/
lemma psd_z_time {P : FluidPar} {T : ℝ} {F : Flow} (hF : F.Solves P (Ioi (T - 1)))
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => F.z P 0 r y)
      (dy (lsqFlux P F) s y + lsqRatio P * F.src s y) s := by
  obtain ⟨hv, hS, hp, hτ, hz, h₁, h₂, h₃⟩ := psd_algs hF
  have hut := psd_alg_d hF hv hs y
  have hSt := psd_alg_d hF hS hs y
  have hτt := (psd_alg_d hF hτ hs y).1
  have hd := hut.1.add (((hSt.1.div_const P.cp).sub (hτt.sub_const 1)).const_mul (Real.sqrt P.γ))
  have hf : dy (lsqFlux P F) s y = dy (psdJu P F) s y - dy F.p' s y +
      Real.sqrt P.γ / P.cp * dy (psdJS P F) s y - Real.sqrt P.γ * dy F.u s y :=
    ((((psd_alg_d hF h₁ hs y).2.sub (psd_alg_d hF hp hs y).2).add
      ((psd_alg_d hF h₂ hs y).2.const_mul (Real.sqrt P.γ / P.cp))).sub
        (hut.2.const_mul (Real.sqrt P.γ))).deriv
  have e₁ : dt F.u s y + dy F.p s y = dy (psdJu P F) s y := hF.eq_u s hs y
  have e₂ : dt F.S s y = dy (psdJS P F) s y + F.src s y := hF.eq_S s hs y
  have e₃ : dt (F.τ P) s y = dy F.u s y := hF.eq_τ s hs y
  have e₄ := (lsq_z_deriv hF s hs y).1
  have he : dy (lsqFlux P F) s y + lsqRatio P * F.src s y =
      dt F.u s y + Real.sqrt P.γ * (dt F.S s y / P.cp - dt (F.τ P) s y) := by
    rw [hf, e₂, e₃, e₄, ← e₁]
    unfold lsqRatio
    ring
  rw [he]
  exact hd

/-- A function that grows at most linearly around the centre differs from its mean with the heat kernel at most by a constant. -/
lemma psd_heat_mean : ∃ κ ≥ (0 : ℝ), ∀ (y₀ B E a : ℝ) (f : ℝ → ℝ), Continuous f →
    (∀ y, |f y - a| ≤ B * |y - y₀| + E) →
    Integrable (heatOne y₀) volume ∧ ∫ y, heatOne y₀ y = 1 →
      |(∫ y, heatOne y₀ y * f y) - a| ≤ B * κ + E := by
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2) : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  let g : ℝ → ℝ := fun x => heatOne 0 x * |x|
  have hg : Integrable g volume := by
    have h := ((integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).norm).const_mul c
    refine h.congr (ae_of_all _ fun x => ?_)
    change c * ‖x * Real.exp (-(1 / 4) * x ^ 2)‖ = heatOne 0 x * |x|
    unfold heatOne
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show -(x - 0) ^ 2 / 4 = -(1 / 4) * x ^ 2 by ring]
    ring
  have hpos (y₀ y : ℝ) : 0 ≤ heatOne y₀ y := mul_nonneg hc (Real.exp_pos _).le
  refine ⟨∫ x, g x, integral_nonneg fun x => mul_nonneg (hpos 0 x) (abs_nonneg x), ?_⟩
  intro y₀ B E a f hf hb hm
  have hs : (fun y => g (y - y₀)) = fun y => heatOne y₀ y * |y - y₀| := by
    funext y
    simp only [g, heatOne, sub_zero]
  have hgi : Integrable (fun y => heatOne y₀ y * |y - y₀|) volume := by
    rw [← hs]
    exact hg.comp_sub_right y₀
  have hgv : (∫ y, heatOne y₀ y * |y - y₀|) = ∫ x, g x := by
    rw [← hs]
    exact integral_sub_right_eq_self g y₀
  have hmaj : Integrable (fun y => B * (heatOne y₀ y * |y - y₀|) + E * heatOne y₀ y) volume :=
    (hgi.const_mul B).add (hm.1.const_mul E)
  have hheat : Continuous (heatOne y₀) := by unfold heatOne; fun_prop
  have hpt (y : ℝ) : ‖heatOne y₀ y * (f y - a)‖ ≤
      B * (heatOne y₀ y * |y - y₀|) + E * heatOne y₀ y := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos y₀ y)]
    have := mul_le_mul_of_nonneg_left (hb y) (hpos y₀ y)
    linarith
  have hi : Integrable (fun y => heatOne y₀ y * (f y - a)) volume :=
    hmaj.mono' (hheat.mul (hf.sub continuous_const)).aestronglyMeasurable (ae_of_all _ hpt)
  have he : (∫ y, heatOne y₀ y * f y) = (∫ y, heatOne y₀ y * (f y - a)) + a := by
    have h := integral_add hi (hm.1.mul_const a)
    rw [integral_mul_const, hm.2, one_mul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change heatOne y₀ y * f y = heatOne y₀ y * (f y - a) + heatOne y₀ y * a
    ring
  rw [he, add_sub_cancel_right]
  have h := norm_integral_le_of_norm_le hmaj (ae_of_all _ hpt)
  rw [integral_add (hgi.const_mul B) (hm.1.const_mul E), integral_const_mul, integral_const_mul,
    hgv, hm.2, mul_one, Real.norm_eq_abs] at h
  exact h

theorem slowreg_open (T : ℝ) : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
  isOpen_Ioi.prod isOpen_univ

theorem slowreg_mem {T s : ℝ} (hs : T ≤ s) (y : ℝ) : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
  ⟨show T - 1 < s by linarith, mem_univ _⟩

/-- The extension of a function by its value at the time `T`. -/
theorem slowclamp {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi (T - 1) ×ˢ univ)) :
    Continuous (fun p : ℝ × ℝ => g (max T p.1) p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => (max T p.1, p.2)) := by fun_prop
  exact hg.comp_continuous hc (fun p => slowreg_mem (le_max_left T p.1) p.2)

/-- The part of the sources is at most their total mass, since the density has the mass one. -/
theorem slowsource {T t R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) {ψ r q : ℝ → ℝ → ℝ}
    (hpos : ∀ s ∈ Icc T t, ∀ y, 0 ≤ ψ s y)
    (hmass : ∀ s ∈ Icc T t, Integrable (ψ s) volume ∧ ∫ y, ψ s y = 1)
    (cq : ContinuousOn (Function.uncurry q) (Ioi (T - 1) ×ˢ univ))
    (hsrc : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal S)
    (hres : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) ≤ ENNReal.ofReal R) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |ψ s y * (r s y + ∫ w in (0 : ℝ)..y, q s w)|) ≤
      ENNReal.ofReal (R + S) := by
  let m := fun s => ∫⁻ y, ENNReal.ofReal |q (max T s) y|
  have hm : Measurable m := by
    have h := (slowclamp cq).abs.measurable.ennreal_ofReal
    exact h.lintegral_prod_right'
  have hme : ∀ s ∈ Icc T t, m s = ∫⁻ y, ENNReal.ofReal |q s y| := by
    intro s hs
    simp only [m, max_eq_right hs.1]
  have hq : ∀ s ∈ Icc T t, ∀ y, ENNReal.ofReal |∫ w in (0 : ℝ)..y, q s w| ≤ m s := by
    intro s hs y
    rw [hme s hs, ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
    calc
      _ ≤ ∫⁻ w in uIoc 0 y, ‖q s w‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ w, ‖q s w‖ₑ := setLIntegral_le_lintegral _ _
      _ = _ := by
        apply lintegral_congr
        intro w
        beta_reduce
        rw [← ofReal_norm, Real.norm_eq_abs]
  rw [ENNReal.ofReal_add hR hS]
  calc
    _ ≤ ∫⁻ s in Icc T t, ((∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) + m s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h₁ : (∫⁻ y, ENNReal.ofReal (ψ s y) * m s) = m s := by
        rw [lintegral_mul_const'' _ (hmass s hs).1.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal (hmass s hs).1 (ae_of_all _ (hpos s hs)),
          (hmass s hs).2, ENNReal.ofReal_one, one_mul]
      have h₂ : AEMeasurable (fun y => ENNReal.ofReal (ψ s y) * m s) volume :=
        (hmass s hs).1.aemeasurable.ennreal_ofReal.mul_const _
      calc
        _ ≤ ∫⁻ y, (ENNReal.ofReal (ψ s y * |r s y|) + ENNReal.ofReal (ψ s y) * m s) := by
          apply lintegral_mono
          intro y
          have hp := hpos s hs y
          calc
            _ ≤ ENNReal.ofReal (ψ s y * |r s y| + ψ s y * |∫ w in (0 : ℝ)..y, q s w|) := by
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul, abs_of_nonneg hp, ← mul_add]
              exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hp
            _ = ENNReal.ofReal (ψ s y * |r s y|) +
                ENNReal.ofReal (ψ s y) * ENNReal.ofReal |∫ w in (0 : ℝ)..y, q s w| := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hp (q := |∫ w in (0 : ℝ)..y, q s w|)]
            _ ≤ _ := by
              beta_reduce
              gcongr
              exact hq s hs y
        _ = _ := by rw [lintegral_add_right' _ h₂, h₁]
    _ = (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) + ∫⁻ s in Icc T t, m s :=
      lintegral_add_right _ hm
    _ ≤ _ := by
      apply add_le_add hres
      refine le_trans (le_of_eq ?_) hsrc
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hme s hs

end PConv

end DiffusionWaves
