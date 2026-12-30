-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateSquareAuxB

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The majorant `(1 + |y|) e^{-|y|}` of all products with the density. -/
noncomputable def lsqTail (y : ℝ) : ℝ := (1 + |y|) * Real.exp (-|y|)

lemma lsq_tail_nonneg (y : ℝ) : 0 ≤ lsqTail y := by unfold lsqTail; positivity

lemma lsq_tail_cont : Continuous lsqTail := by unfold lsqTail; fun_prop

lemma lsq_exp_int : Integrable (fun y : ℝ => Real.exp (-|y|)) volume := by
  have hl : IntegrableOn Real.exp (Iic (0 : ℝ)) := integrableOn_exp_Iic 0
  have hr : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) := by
    first
    | exact integrableOn_exp_neg_Ioi 0
    | exact exp_neg_integrableOn_Ioi 0
    | simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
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
    simp [le_or_gt]
  simpa only [hu, integrableOn_univ] using hl'.union hr'

lemma lsq_tail_int : Integrable lsqTail volume := by
  have h := (lsq_exp_int.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)).const_mul 2
  refine h.mono' lsq_tail_cont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lsq_tail_nonneg y)]
  unfold lsqTail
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

lemma lsq_tail_lsqInt {T t M : ℝ} {f : ℝ → ℝ → ℝ} (htt : T < t)
    (hc : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ M * lsqTail y) : lsqInt T t f := by
  have hi (s : ℝ) (hs : s ∈ Icc T t) : Integrable (f s) volume := by
    have hk : Continuous (fun y : ℝ => (s, y)) := by fun_prop
    have hcs : Continuous (f s) := hc.comp_continuous hk (fun _ => ⟨hs, mem_univ _⟩)
    exact (lsq_tail_int.const_mul M).mono' hcs.aestronglyMeasurable (ae_of_all _ (hb s hs))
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
    first
    | exact hcc.stronglyMeasurable.integral_prod_right
    | exact hcc.stronglyMeasurable.integral_prod_right'
  have hmeas : AEStronglyMeasurable (fun s => ∫ y, f s y)
      (volume.restrict (Icc T t)) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hrs : r s = s := by
      simp [r, min_eq_right hs.2, max_eq_right hs.1]
    rw [hrs]
  have hconst : Integrable (fun _ : ℝ => ∫ y, M * lsqTail y) (volume.restrict (Icc T t)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi s hs).norm (lsq_tail_int.const_mul M) (hb s hs))

lemma lsq_int_congr {T t : ℝ} {f g : ℝ → ℝ → ℝ} (hf : lsqInt T t f)
    (he : ∀ s ∈ Icc T t, ∀ y, g s y = f s y) :
    lsqInt T t g ∧ lsqVal T t g = lsqVal T t f := by
  have h (s : ℝ) (hs : s ∈ Icc T t) : g s = f s := funext (he s hs)
  have ha : (fun s => ∫ y, f s y) =ᵐ[volume.restrict (Icc T t)] (fun s => ∫ y, g s y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact congrArg (fun k : ℝ → ℝ => ∫ y, k y) (h s hs).symm
  exact ⟨⟨fun s hs => by rw [h s hs]; exact hf.1 s hs, hf.2.congr ha⟩, integral_congr_ae ha.symm⟩

lemma lsq_slice {T t : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc T t) : ContDiff ℝ (⊤ : ℕ∞) (g s) := by
  apply contDiffOn_univ.mp
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨hs, mem_univ y⟩)

/-- The space derivatives on the closed slab. -/
lemma lsq_slice_deriv {T t : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    HasDerivAt (g s) (dy g s y) y ∧ HasDerivAt (dy g s) ((dy^[2] g) s y) y := by
  have h := lsq_slice hg hs
  have h' : ContDiff ℝ (⊤ : ℕ∞) (deriv (g s)) := (contDiff_infty_iff_deriv.1 h).2
  exact ⟨(h.differentiable (by simp) y).hasDerivAt,
    (h'.differentiable (by simp) y).hasDerivAt⟩

lemma lsq_dy_slab {T t : ℝ} (htt : T < t) {g : ℝ → ℝ → ℝ}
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

lemma lsq_time_deriv {T t : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun r => g r y) (dt g s y) s :=
  (lsq_partial_form isOpen_Ioo (hg.mono (prod_mono Ioo_subset_Icc_self le_rfl)) s hs y).1
    |>.differentiableAt.hasDerivAt

/-- The primitive in space that vanishes at zero. -/
noncomputable def lsqPrim (f : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, f s x

lemma lsq_prim_cont {T t : ℝ} (htt : T < t) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) :
    ContinuousOn (Function.uncurry (lsqPrim f)) (Icc T t ×ˢ univ) := by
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

lemma lsq_prim_bound {f : ℝ → ℝ → ℝ} {s B : ℝ} (hb : ∀ y, |f s y| ≤ B) (y : ℝ) :
    |lsqPrim f s y| ≤ B * |y| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
    (f := f s) (C := B) (fun x _ => hb x)
  simpa [lsqPrim] using h

lemma lsq_prim_time {T t B : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ∀ s ∈ Icc T t, Continuous (f s)) (hg : ∀ s ∈ Icc T t, Continuous (g s))
    (hd : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun r => f r y) (g s y) s)
    (hb : ∀ s ∈ Icc T t, ∀ y, |g s y| ≤ B) {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun r => lsqPrim f r y) (lsqPrim g s y) s := by
  have hs' := Ioo_subset_Icc_self hs
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => B) (F := f) (F' := g) (Ioo_mem_nhds hs.1 hs.2) ?_
    ((hf s hs').intervalIntegrable _ _) (hg s hs').aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hf r (Ioo_subset_Icc_self hr)).aestronglyMeasurable
  · exact ae_of_all _ fun x _ r hr => hb r (Ioo_subset_Icc_self hr) x
  · exact ae_of_all _ fun x _ r hr => hd r (Ioo_subset_Icc_self hr) x

end DiffusionWaves
