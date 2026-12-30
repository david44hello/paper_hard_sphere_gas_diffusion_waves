-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietCross

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private abbrev SmoothQ (T : ℝ) (f : ℝ → ℝ → ℝ) :=
  ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioi (T - 1) ×ˢ univ)

private lemma smoothQ_fd {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry f))
      (Ioi (T - 1) ×ˢ univ) := by
  exact hf.fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)

private lemma smoothQ_coord_y {T s : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f)
    (hs : T - 1 < s) (y : ℝ) :
    dy f s y = fderiv ℝ (Function.uncurry f) (s, y) (0, 1) := by
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hp : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := (hf.differentiableOn (by simp) _ hp).differentiableAt (ho.mem_nhds hp)
  have hi : HasDerivAt (fun x : ℝ => (s, x)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  exact (hd.hasFDerivAt.comp_hasDerivAt y hi).deriv

private lemma smoothQ_coord_t {T s : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f)
    (hs : T - 1 < s) (y : ℝ) :
    dt f s y = fderiv ℝ (Function.uncurry f) (s, y) (1, 0) := by
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hp : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := (hf.differentiableOn (by simp) _ hp).differentiableAt (ho.mem_nhds hp)
  have hi : HasDerivAt (fun x : ℝ => (x, y)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  exact (hd.hasFDerivAt.comp_hasDerivAt s hi).deriv

private lemma smoothQ_y {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f) :
    SmoothQ T (dy f) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ))
      (Ioi (T - 1) ×ˢ univ) := contDiffOn_const
  refine ((smoothQ_fd hf).clm_apply hc).congr ?_
  intro p hp
  exact smoothQ_coord_y hf hp.1 p.2

private lemma smoothQ_t {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f) :
    SmoothQ T (dt f) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => ((1, 0) : ℝ × ℝ))
      (Ioi (T - 1) ×ˢ univ) := contDiffOn_const
  refine ((smoothQ_fd hf).clm_apply hc).congr ?_
  intro p hp
  exact smoothQ_coord_t hf hp.1 p.2

private lemma smoothQ_hasDeriv_y {T s : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f)
    (hs : T - 1 < s) (y : ℝ) : HasDerivAt (f s) (dy f s y) y := by
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hp : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := (hf.differentiableOn (by simp) _ hp).differentiableAt (ho.mem_nhds hp)
  have h : DifferentiableAt ℝ (f s) y := by
    have hi : DifferentiableAt ℝ (fun x : ℝ => (s, x)) y :=
      (differentiableAt_const s).prodMk differentiableAt_id
    exact hd.comp y hi
  exact h.hasDerivAt

private lemma smoothQ_hasDeriv_t {T s : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f)
    (hs : T - 1 < s) (y : ℝ) :
    HasDerivAt (fun x => f x y) (dt f s y) s := by
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hp : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := (hf.differentiableOn (by simp) _ hp).differentiableAt (ho.mem_nhds hp)
  have h : DifferentiableAt ℝ (fun x => f x y) s := by
    have hi : DifferentiableAt ℝ (fun x : ℝ => (x, y)) s :=
      differentiableAt_id.prodMk (differentiableAt_const y)
    exact hd.comp s hi
  exact h.hasDerivAt

set_option maxHeartbeats 3000000 in
/-- The derivatives in the time and in `y` commute. -/
private lemma smoothQ_mixed {T s : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmoothQ T f)
    (hs : T - 1 < s) (y : ℝ) : dt (dy f) s y = dy (dt f) s y := by
  let F := Function.uncurry f
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hp : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := ((smoothQ_fd hf).differentiableOn (by simp) _ hp).differentiableAt
    (ho.mem_nhds hp)
  have hi₁ : HasDerivAt (fun x : ℝ => (x, y)) e₁ s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hi₂ : HasDerivAt (fun x : ℝ => (s, x)) e₂ y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have h₁ := (hd.hasFDerivAt.comp_hasDerivAt s hi₁).clm_apply
    (hasDerivAt_const s e₂)
  have h₂ := (hd.hasFDerivAt.comp_hasDerivAt y hi₂).clm_apply
    (hasDerivAt_const y e₁)
  have he₁ : (fun x => dy f x y) =ᶠ[𝓝 s]
      (fun x => fderiv ℝ F (x, y) e₂) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact smoothQ_coord_y hf hx y
  have he₂ : dt f s = (fun x => fderiv ℝ F (s, x) e₁) := by
    funext x
    exact smoothQ_coord_t hf hs x
  have ha : dt (dy f) s y = fderiv ℝ (fderiv ℝ F) (s, y) e₁ e₂ := by
    unfold dt
    rw [he₁.deriv_eq]
    simpa only [F, Function.comp_def, map_zero, add_zero, zero_add] using h₁.deriv
  have hb : dy (dt f) s y = fderiv ℝ (fderiv ℝ F) (s, y) e₂ e₁ := by
    change deriv (dt f s) y = _
    rw [he₂]
    simpa only [F, Function.comp_def, map_zero, add_zero, zero_add] using h₂.deriv
  rw [ha, hb]
  exact (hf.contDiffAt (ho.mem_nhds hp)).isSymmSndFDerivAt (by simp) e₁ e₂

private lemma smoothQ_p {P : FluidPar} {T : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) : SmoothQ T F.p := by
  have h : SmoothQ T (fun s y => F.p' s y + 1) :=
    hF.tame_p.1.add contDiffOn_const
  have e : (fun s y => F.p' s y + 1) = F.p := by
    funext s y
    simp [Flow.p']
  rw [e] at h
  exact h

private lemma smoothQ_inv_p {P : FluidPar} {T : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) :
    SmoothQ T (fun s y => (F.p s y)⁻¹) := by
  exact (smoothQ_p hF).inv (fun x hx => (hF.p_pos x.1 hx.1 x.2).ne')

private lemma smoothQ_St {P : FluidPar} {T : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) : SmoothQ T (F.St P) := by
  have h : SmoothQ T (fun s y => P.α * dy F.u s y) :=
    contDiffOn_const.mul (smoothQ_y hF.tame_u.1)
  exact hF.tame_S.1.add h

private lemma smoothQ_Ft {P : FluidPar} {T : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) : SmoothQ T (F.Ft P) := by
  have hp : SmoothQ T (fun s y => (F.p s y)⁻¹ - 1) :=
    (smoothQ_inv_p hF).sub contDiffOn_const
  have h₁ : SmoothQ T (fun s y => P.α * ((F.p s y)⁻¹ - 1) * dy F.p s y) :=
    (contDiffOn_const.mul hp).mul (smoothQ_y (smoothQ_p hF))
  have h₂ : SmoothQ T (fun s y => P.α * (P.μ₁ - P.α) * (dy^[2] F.u) s y) :=
    contDiffOn_const.mul (smoothQ_y (smoothQ_y hF.tame_u.1))
  have h₃ : SmoothQ T (fun s y => P.α * dy F.Ru s y) :=
    contDiffOn_const.mul (smoothQ_y hF.tame_Ru.1)
  exact ((h₁.add hF.tame_RS.1).add h₂).add h₃

/-- The equation `∂_t S̃ = ∂_y (α ∂_y S̃ + F) + σ`. -/
private lemma entropy_equation {P : FluidPar} {T : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) {s : ℝ} (hs : T - 1 < s) (y : ℝ) :
    dt (F.St P) s y =
      dy (fun t x => P.α * dy (F.St P) t x + F.Ft P t x) s y + F.src s y := by
  let J : ℝ → ℝ → ℝ :=
    fun t x => P.α * (dy F.S t x + dy F.p t x / F.p t x) + F.RS t x
  have hJ : SmoothQ T J := by
    have hd : SmoothQ T (fun t x => dy F.p t x / F.p t x) := by
      simp only [div_eq_mul_inv]
      exact (smoothQ_y (smoothQ_p hF)).mul (smoothQ_inv_p hF)
    have ha : SmoothQ T (fun t x => P.α * (dy F.S t x + dy F.p t x / F.p t x)) :=
      contDiffOn_const.mul ((smoothQ_y hF.tame_S.1).add hd)
    exact ha.add hF.tame_RS.1
  have ht : dt (F.St P) s y = dt F.S s y + P.α * dt (dy F.u) s y :=
    ((smoothQ_hasDeriv_t hF.tame_S.1 hs y).add
      ((smoothQ_hasDeriv_t (smoothQ_y hF.tame_u.1) hs y).const_mul P.α)).deriv
  have hflux : (fun x => P.α * dy (F.St P) s x + F.Ft P s x) =
      (fun x => J s x + P.α * dt F.u s x) := by
    funext x
    have hu : dy (fun t z => P.μ₁ * dy F.u t z + F.Ru t z) s x =
        P.μ₁ * dy (dy F.u) s x + dy F.Ru s x :=
      (((smoothQ_hasDeriv_y (smoothQ_y hF.tame_u.1) hs x).const_mul P.μ₁).add
        (smoothQ_hasDeriv_y hF.tame_Ru.1 hs x)).deriv
    have hst : dy (F.St P) s x = dy F.S s x + P.α * dy (dy F.u) s x :=
      ((smoothQ_hasDeriv_y hF.tame_S.1 hs x).add
        ((smoothQ_hasDeriv_y (smoothQ_y hF.tame_u.1) hs x).const_mul P.α)).deriv
    have he := hF.eq_u s hs x
    rw [hu] at he
    rw [hst, show dt F.u s x =
        P.μ₁ * dy (dy F.u) s x + dy F.Ru s x - dy F.p s x by linarith]
    change P.α * (dy F.S s x + P.α * dy (dy F.u) s x) +
      (P.α * ((F.p s x)⁻¹ - 1) * dy F.p s x + F.RS s x +
        P.α * (P.μ₁ - P.α) * dy (dy F.u) s x + P.α * dy F.Ru s x) =
      P.α * (dy F.S s x + dy F.p s x / F.p s x) + F.RS s x +
        P.α * (P.μ₁ * dy (dy F.u) s x + dy F.Ru s x - dy F.p s x)
    simp only [div_eq_mul_inv]
    ring
  have hdy : dy (fun t x => P.α * dy (F.St P) t x + F.Ft P t x) s y =
      dy J s y + P.α * dy (dt F.u) s y := by
    change deriv (fun x => P.α * dy (F.St P) s x + F.Ft P s x) y = _
    rw [hflux]
    exact ((smoothQ_hasDeriv_y hJ hs y).add
      ((smoothQ_hasDeriv_y (smoothQ_t hF.tame_u.1) hs y).const_mul P.α)).deriv
  have he : dt F.S s y = dy J s y + F.src s y := hF.eq_S s hs y
  rw [ht, he, smoothQ_mixed hF.tame_u.1 hs y, hdy]
  ring

private def SqFamily (I : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (I ×ˢ univ) ∧
  ∃ B : ℝ, ∀ s ∈ I, Integrable (fun y => f s y ^ 2) volume ∧ sq f s ≤ B

private lemma SqFamily.slice {I : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily I f) {s : ℝ} (hs : s ∈ I) : Continuous (f s) := by
  exact hf.1.comp_continuous (continuous_const.prodMk continuous_id)
    (fun y => ⟨hs, mem_univ y⟩)

private lemma SqFamily.int {I : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily I f) {s : ℝ} (hs : s ∈ I) :
    Integrable (fun y => f s y ^ 2) volume := by
  obtain ⟨B, hB⟩ := hf.2
  exact (hB s hs).1

private lemma SqFamily.abs {I : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily I f) : SqFamily I (fun s y => |f s y|) := by
  refine ⟨hf.1.abs, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨B, fun s hs => ?_⟩
  simpa only [sq, sq_abs] using hB s hs

private lemma sq_nonneg_q (f : ℝ → ℝ → ℝ) (s : ℝ) : 0 ≤ sq f s :=
  integral_nonneg fun _ => sq_nonneg _

private lemma sq_scale (c : ℝ) (f : ℝ → ℝ → ℝ) (s : ℝ) :
    sq (fun t y => c * f t y) s = c ^ 2 * sq f s := by
  simp only [sq, mul_pow, integral_const_mul]

private lemma SqFamily.scale {I : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily I f) (c : ℝ) : SqFamily I (fun s y => c * f s y) := by
  refine ⟨continuousOn_const.mul hf.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨c ^ 2 * B, fun s hs => ⟨?_, ?_⟩⟩
  · simpa only [mul_pow] using (hB s hs).1.const_mul (c ^ 2)
  · rw [sq_scale]
    exact mul_le_mul_of_nonneg_left (hB s hs).2 (sq_nonneg _)

private lemma sq_add_aux {I : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : SqFamily I f) (hg : SqFamily I g) {s : ℝ} (hs : s ∈ I) :
    Integrable (fun y => (f s y + g s y) ^ 2) volume ∧
    sq (fun t y => f t y + g t y) s ≤ 2 * (sq f s + sq g s) := by
  have h := ((hf.int hs).add (hg.int hs)).const_mul (2 : ℝ)
  have hb : ∀ y, (f s y + g s y) ^ 2 ≤ 2 * (f s y ^ 2 + g s y ^ 2) := by
    intro y
    nlinarith [sq_nonneg (f s y - g s y)]
  have hi : Integrable (fun y => (f s y + g s y) ^ 2) volume := by
    refine h.mono' (((hf.slice hs).add (hg.slice hs)).pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hb y
  refine ⟨hi, ?_⟩
  calc
    sq (fun t y => f t y + g t y) s
        ≤ ∫ y, 2 * (f s y ^ 2 + g s y ^ 2) := integral_mono hi h hb
    _ = 2 * (sq f s + sq g s) := by
      rw [integral_const_mul, integral_add (hf.int hs) (hg.int hs)]
      rfl

private lemma SqFamily.add {I : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : SqFamily I f) (hg : SqFamily I g) :
    SqFamily I (fun s y => f s y + g s y) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨2 * (B + D), fun s hs => ⟨(sq_add_aux hf hg hs).1, ?_⟩⟩
  exact (sq_add_aux hf hg hs).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add (hB s hs).2 (hD s hs).2) (by norm_num))

private lemma tame_y_q {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) : Tame (Ioi (T - 1)) (dy f) := by
  refine ⟨smoothQ_y hf.1, ?_⟩
  intro m j K hK hc
  simpa only [Function.iterate_succ_apply] using hf.2 m (j + 1) K hK hc

private lemma tame_iter_q {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (j : ℕ) :
    Tame (Ioi (T - 1)) (dy^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact tame_y_q ih

private lemma family_tame {T l t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hl : T ≤ l) :
    SqFamily (Icc l t) f := by
  have hsub : Icc l t ⊆ Ioi (T - 1) := by
    intro s hs
    exact show T - 1 < s by linarith [hs.1]
  refine ⟨hf.1.continuousOn.mono (prod_mono hsub (Subset.refl _)), ?_⟩
  simpa only [Function.iterate_zero_apply] using
    hf.2 0 0 (Icc l t) hsub isCompact_Icc

private lemma family_DU {P : FluidPar} {T l t : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) (hl : T ≤ l) (j : ℕ) :
    SqFamily (Icc l t) (F.absDU j) := by
  have hp := (family_tame (t := t) (tame_iter_q hF.tame_p j) hl).abs
  have hu := (family_tame (t := t) (tame_iter_q hF.tame_u j) hl).abs
  have hw₁ := (family_tame (t := t) (tame_iter_q hF.tame_w₁ j) hl).abs
  have hw₂ := (family_tame (t := t) (tame_iter_q hF.tame_w₂ j) hl).abs
  have hS := (family_tame (t := t) (tame_iter_q hF.tame_S j) hl).abs
  exact (((hp.add hu).add hw₁).add hw₂).add hS

private lemma family_DR {P : FluidPar} {T l t : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) (hl : T ≤ l) (j : ℕ) :
    SqFamily (Icc l t) (F.absDR j) := by
  have hu := (family_tame (t := t) (tame_iter_q hF.tame_Ru j) hl).abs
  have h₁ := (family_tame (t := t) (tame_iter_q hF.tame_R₁ j) hl).abs
  have h₂ := (family_tame (t := t) (tame_iter_q hF.tame_R₂ j) hl).abs
  have hS := (family_tame (t := t) (tame_iter_q hF.tame_RS j) hl).abs
  exact ((hu.add h₁).add h₂).add hS

private def clampQ (l t : ℝ) (f : ℝ → ℝ → ℝ) (s y : ℝ) :=
  f (max l (min s t)) y

private lemma clampQ_eq {l t s : ℝ} (f : ℝ → ℝ → ℝ) (hs : s ∈ Icc l t) :
    clampQ l t f s = f s := by
  funext y
  simp [clampQ, min_eq_left hs.2, max_eq_right hs.1]

private lemma SqFamily.clamp {l t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily (Icc l t) f) (hlt : l ≤ t) :
    Continuous (Function.uncurry (clampQ l t f)) := by
  have hc : Continuous (fun p : ℝ × ℝ => (max l (min p.1 t), p.2)) :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
  exact hf.1.comp_continuous hc
    (fun p => ⟨⟨le_max_left _ _, max_le hlt (min_le_right _ _)⟩, mem_univ _⟩)

private lemma SqFamily.time {l t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily (Icc l t) f) (hlt : l ≤ t) :
    IntegrableOn (sq f) (Icc l t) volume := by
  obtain ⟨B, hB⟩ := hf.2
  have hconst : IntegrableOn (fun _ : ℝ => B) (Icc l t) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hm : StronglyMeasurable (sq (clampQ l t f)) := by
    exact ((hf.clamp hlt).pow 2).stronglyMeasurable.integral_prod_right'
  have hi : IntegrableOn (sq (clampQ l t f)) (Icc l t) volume := by
    refine hconst.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg_q _ _)]
    simpa only [sq, clampQ_eq f hs] using (hB s hs).2
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp only [sq, clampQ_eq f hs]

private lemma SqFamily.lintegral {l t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SqFamily (Icc l t) f) (hlt : l ≤ t) :
    (∫⁻ s in Icc l t, ∫⁻ y, ENNReal.ofReal (f s y ^ 2)) =
      ENNReal.ofReal (∫ s in l..t, sq f s) := by
  rw [intervalIntegral.integral_of_le hlt, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal (hf.time hlt)
    (ae_of_all _ (fun s => sq_nonneg_q f s))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ofReal_integral_eq_lintegral_ofReal (hf.int hs)
    (ae_of_all _ (fun y => sq_nonneg (f s y)))).symm

private def SmallFlux (D A Λ δ ε : ℝ) : Prop :=
  ∀ (t a b y₀ : ℝ) (ψ q : ℝ → ℝ → ℝ),
    a ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8) →
    b ∈ Icc (t - ε⁻¹) t →
    BackDensity D 0 a b y₀ (fun _ _ => 0) ψ →
    Measurable (Function.uncurry q) →
    ((∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤ ENNReal.ofReal (A * ε ^ 4)) ∨
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤ ENNReal.ofReal (A * Λ * ε ^ 3)) →
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
      ENNReal.ofReal (δ * ε)

/-- The first integral of Lemma 6.10 is small for a small `ε`. -/
private lemma smallFlux_exists {D A Λ δ : ℝ} (hD : 0 < D) (hA : 1 ≤ A)
    (hΛ : 1 ≤ Λ) (hδ : 0 < δ) :
    ∃ e ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) e, SmallFlux D A Λ δ ε := by
  obtain ⟨κ, hκ, h⟩ := quiet_small hD hA
  obtain ⟨e, he, hh⟩ := h Λ hΛ δ hδ
  refine ⟨e, he, ?_⟩
  intro ε hε t a b y₀ ψ q ha hb hψ hq hsize
  have hβ : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun _ _ : ℝ => (0 : ℝ))) (Icc a b ×ˢ univ) :=
    contDiffOn_const
  have hk : ∀ s ∈ Icc a b, ∀ y : ℝ, |(0 : ℝ)| ≤ κ :=
    fun _ _ _ => by simpa using hκ.le
  have he₀ : (∫ s in a..b, ∫ y, ψ s y * (0 : ℝ) ^ 2) ≤ A := by
    simpa using (show 0 ≤ A by linarith)
  exact ((hh ε hε t a ha b hb 0 y₀ (fun _ _ => 0) ψ q hβ hk hψ he₀ hq).1 hsize).1

private lemma smallFlux_apply {D A Λ δ ε l t a b y₀ : ℝ}
    {ψ q : ℝ → ℝ → ℝ} (hsmall : SmallFlux D A Λ δ ε)
    (hlt : l ≤ t) (hla : l ≤ a)
    (ha : a ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8))
    (hb : b ∈ Icc (t - ε⁻¹) t)
    (hψ : BackDensity D 0 a b y₀ (fun _ _ => 0) ψ)
    (hq : SqFamily (Icc l t) q)
    (hsize : (∀ s ∈ Icc l t, sq q s ≤ A * ε ^ 4) ∨
      (∫ s in l..t, sq q s) ≤ A * Λ * ε ^ 3) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
      ENNReal.ofReal (δ * ε) := by
  have hsub : Icc a b ⊆ Icc l t := Icc_subset_Icc hla hb.2
  have hh := hsmall t a b y₀ ψ (clampQ l t q) ha hb hψ (hq.clamp hlt).measurable
  have heq : (∫⁻ s in Icc a b, ∫⁻ y,
      ENNReal.ofReal (|dy ψ s y| * |q s y|)) =
      ∫⁻ s in Icc a b, ∫⁻ y,
        ENNReal.ofReal (|dy ψ s y| * |clampQ l t q s y|) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [clampQ_eq q (hsub hs)]
  rw [heq]
  apply hh
  rcases hsize with hsize | hsize
  · left
    intro s hs
    rw [clampQ_eq q (hsub hs),
      ← ofReal_integral_eq_lintegral_ofReal (hq.int (hsub hs))
        (ae_of_all _ (fun y => sq_nonneg (q s y)))]
    exact ENNReal.ofReal_le_ofReal (hsize s (hsub hs))
  · right
    calc
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (clampQ l t q s y ^ 2))
          = ∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (q s y ^ 2) := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [clampQ_eq q (hsub hs)]
      _ ≤ ∫⁻ s in Icc l t, ∫⁻ y, ENNReal.ofReal (q s y ^ 2) :=
        lintegral_mono_set hsub
      _ = ENNReal.ofReal (∫ s in l..t, sq q s) := hq.lintegral hlt
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsize

private noncomputable def flux₀ (F : Flow) (B ε : ℝ) (s y : ℝ) :=
  B * (ε * F.absDU 1 s y + (F.absDU 2 s y + F.absDR 0 s y))

private noncomputable def flux₁ (F : Flow) (B : ℝ) (s y : ℝ) :=
  B * F.absDR 1 s y

private lemma flux_families {P : FluidPar} {T l t : ℝ} {F : Flow}
    (hF : F.Solves P (Ioi (T - 1))) (hl : T ≤ l) (B ε : ℝ) :
    SqFamily (Icc l t) (flux₀ F B ε) ∧ SqFamily (Icc l t) (flux₁ F B) := by
  have h₁ := family_DU (t := t) hF hl 1
  have h₂ := family_DU (t := t) hF hl 2
  have hr := family_DR (t := t) hF hl 0
  have hr' := family_DR (t := t) hF hl 1
  exact ⟨((h₁.scale ε).add (h₂.add hr)).scale B, hr'.scale B⟩

private lemma flux₀_sq {P : FluidPar} {C T Λ ε t B : ℝ} {F : Flow}
    (hC : 1 ≤ C) (hF : F.Solves P (Ioi (T - 1)))
    (hQ : QuietFlow P C T Λ ε t F)
    (hl : T ≤ t - Λ * ε ^ (-2 : ℝ) / 2) :
    ∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t,
      sq (flux₀ F B ε) s ≤ (1 + 8 * B ^ 2 * C) * ε ^ 4 := by
  intro s hs
  have h₁ := family_DU (t := t) hF hl 1
  have h₂ := family_DU (t := t) hF hl 2
  have hr := family_DR (t := t) hF hl 0
  have hh := (sq_add_aux (h₁.scale ε) (h₂.add hr) hs).2
  rw [sq_scale] at hh
  have hh' := (sq_add_aux h₂ hr hs).2
  obtain ⟨hu, hv⟩ := hQ.first s hs
  have ht : sq (F.absDU 2) s + sq (F.absDR 0) s ≤ C * ε ^ 4 := by
    linarith [sq_nonneg_q (F.absDU 3) s]
  have hmain :
      sq (fun r y => ε * F.absDU 1 r y + (F.absDU 2 r y + F.absDR 0 r y)) s ≤
      6 * C * ε ^ 4 := by
    have hs₁ := mul_le_mul_of_nonneg_left hu (sq_nonneg ε)
    linarith only [hh, hh', ht, hs₁]
  unfold flux₀
  rw [sq_scale]
  calc
    _ ≤ B ^ 2 * (6 * C * ε ^ 4) :=
      mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ ≤ _ := by
      have hc : 0 ≤ C := by linarith
      nlinarith [show 0 ≤ B ^ 2 * C * ε ^ 4 by positivity,
        show 0 ≤ ε ^ 4 by positivity]

private lemma flux₁_sq {P : FluidPar} {C T Λ ε t B : ℝ} {F : Flow}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (hQ : QuietFlow P C T Λ ε t F) :
    (∫ s in (t - Λ * ε ^ (-2 : ℝ) / 2)..t, sq (flux₁ F B) s) ≤
      (1 + 8 * B ^ 2 * C) * Λ * ε ^ 3 := by
  have hc : 0 ≤ C := by linarith
  have hΛ₀ : 0 ≤ Λ := by linarith
  have hroot : Λ ^ (1 / 2 : ℝ) ≤ Λ := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hΛ₀, Real.sqrt_nonneg Λ]
  have h : (fun s => sq (flux₁ F B) s) =
      (fun s => B ^ 2 * sq (F.absDR 1) s) := by
    funext s
    exact sq_scale B (F.absDR 1) s
  rw [h, intervalIntegral.integral_const_mul]
  calc
    _ ≤ B ^ 2 * (C * Λ ^ (1 / 2 : ℝ) * ε ^ 3) :=
      mul_le_mul_of_nonneg_left hQ.third (sq_nonneg _)
    _ ≤ B ^ 2 * (C * Λ * ε ^ 3) := by gcongr
    _ ≤ _ := by
      have h₁ : 0 ≤ B ^ 2 * C * Λ * ε ^ 3 := by positivity
      have h₂ : 0 ≤ Λ * ε ^ 3 := by positivity
      linarith only [h₁, h₂]

private lemma DU_parts (F : Flow) (j : ℕ) (s y : ℝ) :
    |(dy^[j] F.p') s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.u) s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.w₁) s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.w₂) s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.S) s y| ≤ F.absDU j s y := by
  unfold Flow.absDU
  have h₁ := abs_nonneg ((dy^[j] F.p') s y)
  have h₂ := abs_nonneg ((dy^[j] F.u) s y)
  have h₃ := abs_nonneg ((dy^[j] F.w₁) s y)
  have h₄ := abs_nonneg ((dy^[j] F.w₂) s y)
  have h₅ := abs_nonneg ((dy^[j] F.S) s y)
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma DR_parts (F : Flow) (j : ℕ) (s y : ℝ) :
    |(dy^[j] F.Ru) s y| ≤ F.absDR j s y ∧
    |(dy^[j] F.R₁) s y| ≤ F.absDR j s y ∧
    |(dy^[j] F.R₂) s y| ≤ F.absDR j s y ∧
    |(dy^[j] F.RS) s y| ≤ F.absDR j s y := by
  unfold Flow.absDR
  have h₁ := abs_nonneg ((dy^[j] F.Ru) s y)
  have h₂ := abs_nonneg ((dy^[j] F.R₁) s y)
  have h₃ := abs_nonneg ((dy^[j] F.R₂) s y)
  have h₄ := abs_nonneg ((dy^[j] F.RS) s y)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma U_parts (F : Flow) (s y : ℝ) :
    |F.p s y - 1| ≤ F.absU s y ∧ |F.S s y| ≤ F.absU s y ∧
    |F.w₁ s y| ≤ F.absU s y ∧ |F.w₂ s y| ≤ F.absU s y := by
  unfold Flow.absU Flow.p'
  have h₁ := abs_nonneg (F.p s y - 1)
  have h₂ := abs_nonneg (F.u s y)
  have h₃ := abs_nonneg (F.w₁ s y)
  have h₄ := abs_nonneg (F.w₂ s y)
  have h₅ := abs_nonneg (F.S s y)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma reciprocal_small {p d : ℝ} (hd : |p - 1| ≤ d) (h : d ≤ 1 / 2) :
    |p⁻¹ - 1| ≤ 2 * d := by
  have hp : 1 / 2 ≤ p := by linarith [(abs_le.mp hd).1]
  have hp' : 0 < p := by linarith
  have hd' : 0 ≤ d := (abs_nonneg _).trans hd
  rw [show p⁻¹ - 1 = (1 - p) / p by field_simp,
    abs_div, abs_of_pos hp', abs_sub_comm, div_le_iff₀ hp']
  nlinarith

private noncomputable def fluxConst (P : FluidPar) (C : ℝ) :=
  1 + 2 * P.α * C + |P.α * (P.μ₁ - P.α)| + P.α

private lemma fluxConst_bounds (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ fluxConst P C ∧ 2 * P.α * C ≤ fluxConst P C ∧
    |P.α * (P.μ₁ - P.α)| ≤ fluxConst P C ∧ P.α ≤ fluxConst P C := by
  have hα := P.α_pos
  have hc : 0 < C := by linarith
  have h₁ := abs_nonneg (P.α * (P.μ₁ - P.α))
  have h₂ : 0 ≤ 2 * P.α * C := by positivity
  unfold fluxConst
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The fluxes of `S̃`, `w₁` and `w₂` are at most the sum of the two model fluxes. -/
private lemma flux_pointwise {P : FluidPar} {C T Λ ε t s : ℝ} {F : Flow}
    (hC : 1 ≤ C) (hε : 0 < ε) (hε' : C * ε ≤ 1 / 2)
    (hF : F.Solves P (Ioi (T - 1))) (hQ : QuietFlow P C T Λ ε t F)
    (hs : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) (hsT : T - 1 < s) (y : ℝ) :
    |F.Ft P s y| ≤ |flux₀ F (fluxConst P C) ε s y| + |flux₁ F (fluxConst P C) s y| ∧
    |F.R₁ s y| ≤ |flux₀ F (fluxConst P C) ε s y| + |flux₁ F (fluxConst P C) s y| ∧
    |F.R₂ s y| ≤ |flux₀ F (fluxConst P C) ε s y| + |flux₁ F (fluxConst P C) s y| := by
  let B := fluxConst P C
  obtain ⟨hB, hBC, hBμ, hBα⟩ := fluxConst_bounds P hC
  have hα := P.α_pos
  have hc : 0 < C := by linarith
  have hB₀ : 0 ≤ B := by dsimp [B]; linarith
  have hdu : 0 ≤ F.absDU 1 s y := (abs_nonneg _).trans (DU_parts F 1 s y).1
  have hdu₂ : 0 ≤ F.absDU 2 s y := (abs_nonneg _).trans (DU_parts F 2 s y).1
  have hdr : 0 ≤ F.absDR 0 s y := (abs_nonneg _).trans (DR_parts F 0 s y).1
  have hdr₁ : 0 ≤ F.absDR 1 s y := (abs_nonneg _).trans (DR_parts F 1 s y).1
  have hp := reciprocal_small ((U_parts F s y).1.trans (hQ.size s hs y).1) hε'
  have hdp : |dy F.p s y| ≤ F.absDU 1 s y := by
    have he : dy F.p' s y = dy F.p s y :=
      ((smoothQ_hasDeriv_y (smoothQ_p hF) hsT y).sub_const 1).deriv
    rw [← he]
    exact (DU_parts F 1 s y).1
  have hmain : |P.α * ((F.p s y)⁻¹ - 1) * dy F.p s y| ≤
      B * (ε * F.absDU 1 s y) := by
    rw [abs_mul, abs_mul, abs_of_pos hα]
    calc
      _ ≤ P.α * (2 * (C * ε)) * F.absDU 1 s y := by gcongr
      _ = (2 * P.α * C) * (ε * F.absDU 1 s y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBC (by positivity)
  have hsecond : |P.α * (P.μ₁ - P.α) * (dy^[2] F.u) s y| ≤
      B * F.absDU 2 s y := by
    rw [abs_mul]
    exact mul_le_mul hBμ (DU_parts F 2 s y).2.1 (abs_nonneg _) hB₀
  have hthird : |P.α * dy F.Ru s y| ≤ B * F.absDR 1 s y := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul hBα (DR_parts F 1 s y).1 (abs_nonneg _) hB₀
  have hr : F.absDR 0 s y ≤ B * F.absDR 0 s y := le_mul_of_one_le_left hdr hB
  have hrS : |F.RS s y| ≤ B * F.absDR 0 s y :=
    (DR_parts F 0 s y).2.2.2.trans hr
  have hl : B * (ε * F.absDU 1 s y) + B * F.absDR 0 s y +
      B * F.absDU 2 s y + B * F.absDR 1 s y ≤
      |flux₀ F B ε s y| + |flux₁ F B s y| := by
    calc
      _ = flux₀ F B ε s y + flux₁ F B s y := by
        unfold flux₀ flux₁
        ring
      _ ≤ _ := add_le_add (le_abs_self _) (le_abs_self _)
  have hR : F.absDR 0 s y ≤ |flux₀ F B ε s y| + |flux₁ F B s y| := by
    have h₁ : 0 ≤ B * (ε * F.absDU 1 s y) := by positivity
    have h₂ : 0 ≤ B * F.absDU 2 s y := by positivity
    have h₃ : 0 ≤ B * F.absDR 1 s y := by positivity
    linarith only [hl, hr, h₁, h₂, h₃]
  refine ⟨?_, (DR_parts F 0 s y).2.1.trans hR, (DR_parts F 0 s y).2.2.1.trans hR⟩
  unfold Flow.Ft
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hmain hrS)) hsecond))
      hthird).trans hl)

private lemma flat_terminal {T b d : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SmoothQ T f) (hb : T - 1 < b)
    (hd : ∀ y, |dy f b y| ≤ d) (y₀ y : ℝ) :
    |f b y - f b y₀| ≤ d * |y - y₀| := by
  have hdiff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ (f b) x :=
    fun x _ => (smoothQ_hasDeriv_y hf hb x).differentiableAt
  have hbound : ∀ x ∈ (univ : Set ℝ), ‖deriv (f b) x‖ ≤ d := by
    intro x _
    rw [Real.norm_eq_abs]
    exact hd x
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound (mem_univ y₀) (mem_univ y)

/-- `S̃`, `w₁` and `w₂` change slowly in `y` at the last time. -/
private lemma terminal_bounds {P : FluidPar} {C T Λ ε t b : ℝ} {F : Flow}
    (hC : 1 ≤ C) (hε : 0 < ε) (hF : F.Solves P (Ioi (T - 1)))
    (hQ : QuietFlow P C T Λ ε t F)
    (hb : b ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) (hbT : T - 1 < b)
    (y₀ : ℝ) :
    let L := (1 + P.α) * C * ε ^ (3 / 2 : ℝ)
    (∀ y, |F.St P b y - F.S b y₀| ≤ L * (1 + |y - y₀|)) ∧
    (∀ y, |F.w₁ b y - F.w₁ b y₀| ≤ L * (1 + |y - y₀|)) ∧
    (∀ y, |F.w₂ b y - F.w₂ b y₀| ≤ L * (1 + |y - y₀|)) := by
  let d := C * ε ^ (3 / 2 : ℝ)
  let L := (1 + P.α) * C * ε ^ (3 / 2 : ℝ)
  have hc : 0 < C := by linarith
  have hα := P.α_pos
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hL : L = d + P.α * d := by dsimp [L, d]; ring
  have hdL : d ≤ L := by rw [hL]; exact le_add_of_nonneg_right (by positivity)
  have hαL : P.α * d ≤ L := by rw [hL]; linarith
  have hL₀ : 0 ≤ L := hd.trans hdL
  have hdu : ∀ y, |dy F.u b y| ≤ d :=
    fun y => (DU_parts F 1 b y).2.1.trans (hQ.size b hb y).2
  have hdS : ∀ y, |dy F.S b y| ≤ d :=
    fun y => (DU_parts F 1 b y).2.2.2.2.trans (hQ.size b hb y).2
  have hd₁ : ∀ y, |dy F.w₁ b y| ≤ d :=
    fun y => (DU_parts F 1 b y).2.2.1.trans (hQ.size b hb y).2
  have hd₂ : ∀ y, |dy F.w₂ b y| ≤ d :=
    fun y => (DU_parts F 1 b y).2.2.2.1.trans (hQ.size b hb y).2
  have hle : ∀ y : ℝ, d * |y - y₀| ≤ L * (1 + |y - y₀|) := by
    intro y
    exact mul_le_mul hdL (by linarith) (abs_nonneg _) hL₀
  refine ⟨?_, fun y => (flat_terminal hF.tame_w₁.1 hbT hd₁ y₀ y).trans (hle y),
    fun y => (flat_terminal hF.tame_w₂.1 hbT hd₂ y₀ y).trans (hle y)⟩
  intro y
  calc
    |F.St P b y - F.S b y₀| = |(F.S b y - F.S b y₀) + P.α * dy F.u b y| := by
      unfold Flow.St
      congr 1
      ring
    _ ≤ |F.S b y - F.S b y₀| + |P.α * dy F.u b y| := abs_add_le _ _
    _ ≤ L * |y - y₀| + L := by
      apply add_le_add
      · exact (flat_terminal hF.tame_S.1 hbT hdS y₀ y).trans
          (mul_le_mul_of_nonneg_right hdL (abs_nonneg _))
      · rw [abs_mul, abs_of_pos hα]
        exact (mul_le_mul_of_nonneg_left (hdu y) hα.le).trans hαL
    _ = L * (1 + |y - y₀|) := by ring

private def HeatEstimate (D M : ℝ) : Prop :=
  ∀ (a b y₀ R : ℝ), 0 < R → R ^ 2 ≤ b - a →
    ∃ ψ : ℝ → ℝ → ℝ, BackDensity D 0 a b y₀ (fun _ _ => 0) ψ ∧
    ∀ (T K L x d : ℝ) (q g r u v : ℝ → ℝ → ℝ),
      T ≤ a → 0 ≤ K → 0 ≤ L → 0 ≤ d →
      SmoothQ T q → SmoothQ T g → SmoothQ T r →
      (∃ B : ℝ, ∀ s ∈ Icc a b, ∀ y, |q s y| ≤ B) →
      (∀ s ∈ Icc a b, ∀ y, dt q s y =
        dy (fun t z => D * dy q t z + g t z) s y + r s y) →
      (∀ y₁ y₂, |∫ y in y₁..y₂, q a y| ≤ K) →
      (∀ y, |q b y - x| ≤ L * (1 + |y - y₀|)) →
      ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ) →
      ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ y, |g s y| ≤ |u s y| + |v s y|) →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |u s y|)) ≤
        ENNReal.ofReal d →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |v s y|)) ≤
        ENNReal.ofReal d →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) ≤
        ENNReal.ofReal d →
      |x| ≤ M * (K / R + L) + 3 * d

/-- The heat kernel of the width `w` with the center `z`. -/
private noncomputable def bellQ (w z y : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * w))⁻¹ * Real.exp (-(4 * w)⁻¹ * (y - z) ^ 2)

private noncomputable def widthQ (D b s : ℝ) : ℝ :=
  1 + D * (b - s)

/-- The solution of the backward heat equation that is the heat kernel at the time one for `s = b`. -/
private noncomputable def heatQ (D b z s y : ℝ) : ℝ :=
  bellQ (widthQ D b s) z y

private lemma widthQ_ge {D b s : ℝ} (hD : 0 < D) (hs : s ≤ b) :
    1 ≤ widthQ D b s := by
  unfold widthQ
  exact le_add_of_nonneg_right (mul_nonneg hD.le (sub_nonneg.mpr hs))

private lemma widthQ_deriv (D b s : ℝ) : HasDerivAt (widthQ D b) (-D) s := by
  have h : HasDerivAt (fun x : ℝ => 1 + D * (b - x)) (D * -1) s :=
    (((hasDerivAt_id' s).const_sub b).const_mul D).const_add 1
  have he : widthQ D b = fun x : ℝ => 1 + D * (b - x) := rfl
  rw [he]
  exact h.congr_deriv (by ring)

private lemma bellQ_pos {w : ℝ} (hw : 0 < w) (z y : ℝ) :
    0 < bellQ w z y := by
  unfold bellQ
  positivity

private lemma bellQ_mass {w : ℝ} (hw : 0 < w) (z : ℝ) :
    Integrable (bellQ w z) volume ∧ (∫ y, bellQ w z y) = 1 := by
  have hp : 0 < (4 * w)⁻¹ := by positivity
  have hi := (integrable_exp_neg_mul_sq hp).comp_sub_right z
  refine ⟨hi.const_mul _, ?_⟩
  unfold bellQ
  rw [integral_const_mul]
  have ht : (∫ x : ℝ, Real.exp (-(4 * w)⁻¹ * (x - z) ^ 2)) =
      ∫ x : ℝ, Real.exp (-(4 * w)⁻¹ * x ^ 2) :=
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(4 * w)⁻¹ * x ^ 2)) z
  rw [ht, integral_gaussian]
  rw [show Real.pi / (4 * w)⁻¹ = 4 * Real.pi * w by
    rw [div_inv_eq_mul]; ring]
  exact inv_mul_cancel₀ (by positivity)

private lemma bellQ_y {w : ℝ} (hw : 0 < w) (z y : ℝ) :
    HasDerivAt (bellQ w z) (-(y - z) / (2 * w) * bellQ w z y) y := by
  have h := ((((hasDerivAt_id' y).sub_const z).pow 2).const_mul
    (-(4 * w)⁻¹)).exp.const_mul (Real.sqrt (4 * Real.pi * w))⁻¹
  convert h using 1 <;> try rfl
  unfold bellQ
  simp only [Pi.pow_apply]
  norm_num
  <;> field_simp
  <;> ring

private lemma bellQ_yy {w : ℝ} (hw : 0 < w) (z y : ℝ) :
    deriv (deriv (bellQ w z)) y =
      ((y - z) ^ 2 / (4 * w ^ 2) - 1 / (2 * w)) * bellQ w z y := by
  have he : deriv (bellQ w z) =
      (fun x => -(x - z) / (2 * w) * bellQ w z x) :=
    funext fun x => (bellQ_y hw z x).deriv
  rw [he]
  have h : deriv (fun x => -(x - z) / (2 * w) * bellQ w z x) y =
      -1 / (2 * w) * bellQ w z y +
        -(y - z) / (2 * w) * (-(y - z) / (2 * w) * bellQ w z y) :=
    ((((hasDerivAt_id' y).sub_const z).neg.div_const (2 * w)).mul
      (bellQ_y hw z y)).deriv
  rw [h]
  field_simp
  <;> ring

private lemma bellQ_w {w : ℝ} (hw : 0 < w) (z y : ℝ) :
    HasDerivAt (fun v => bellQ v z y)
      (((y - z) ^ 2 / (4 * w ^ 2) - 1 / (2 * w)) * bellQ w z y) w := by
  have hp : 0 < 4 * Real.pi * w := by positivity
  have hs : 0 < Real.sqrt (4 * Real.pi * w) := by positivity
  have hc : HasDerivAt (fun v : ℝ => (Real.sqrt (4 * Real.pi * v))⁻¹)
      (-(1 / (2 * w)) * (Real.sqrt (4 * Real.pi * w))⁻¹) w := by
    have hh := (((hasDerivAt_id' w).const_mul (4 * Real.pi)).sqrt hp.ne').inv hs.ne'
    rw [Real.sq_sqrt hp.le] at hh
    convert hh using 1 <;> try rfl
    field_simp
    <;> ring
  have he := (((((hasDerivAt_id' w).const_mul 4).inv
    (by positivity : 4 * w ≠ 0)).neg).mul_const ((y - z) ^ 2)).exp
  convert hc.mul he using 1 <;> try rfl
  unfold bellQ
  simp only [Pi.neg_apply, Pi.inv_apply]
  field_simp
  <;> ring

private lemma heatQ_equation {D b s : ℝ} (hD : 0 < D) (hs : s ≤ b) (z y : ℝ) :
    dt (heatQ D b z) s y + D * (dy^[2] (heatQ D b z)) s y = 0 := by
  have hw : 0 < widthQ D b s := lt_of_lt_of_le zero_lt_one (widthQ_ge hD hs)
  have hd : HasDerivAt (widthQ D b) (-D) s := widthQ_deriv D b s
  have ht : dt (heatQ D b z) s y =
      (((y - z) ^ 2 / (4 * widthQ D b s ^ 2) - 1 / (2 * widthQ D b s)) *
        bellQ (widthQ D b s) z y) * (-D) :=
    ((bellQ_w hw z y).comp s hd).deriv
  rw [ht]
  change _ + D * deriv (deriv (bellQ (widthQ D b s) z)) y = 0
  rw [bellQ_yy hw]
  ring

private lemma heatQ_smooth {D a b : ℝ} (hD : 0 < D) (z : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (heatQ D b z))
      (Icc a b ×ˢ univ) := by
  let I := Icc a b ×ˢ (univ : Set ℝ)
  let w : ℝ × ℝ → ℝ := fun p => widthQ D b p.1
  have hw : ∀ p ∈ I, 0 < w p := by
    intro p hp
    exact lt_of_lt_of_le zero_lt_one (widthQ_ge hD hp.1.2)
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) w I := by
    unfold w widthQ
    fun_prop
  have hc₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => 4 * Real.pi * w p) I :=
    contDiffOn_const.mul hc
  have hc₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => 4 * w p) I :=
    contDiffOn_const.mul hc
  have hp : ∀ p ∈ I, 0 < 4 * Real.pi * w p := by
    intro p h
    have := hw p h
    positivity
  have hr := (hc₁.sqrt (fun p h => (hp p h).ne')).inv
    (fun p h => (Real.sqrt_pos.2 (hp p h)).ne')
  have hi := hc₂.inv (fun p h => (mul_pos (by norm_num) (hw p h)).ne')
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2 - z) ^ 2) I := by
    fun_prop
  exact hr.mul (hi.neg.mul hy).exp

private lemma bellQ_wide {w : ℝ} (hw : 0 < w) (z y : ℝ) :
    let u := |y - z| / Real.sqrt w
    (2 + u + u ^ 2) * bellQ w z y ≤ 32 * bellQ (2 * w) z y := by
  let u := |y - z| / Real.sqrt w
  have hu : u ^ 2 = (y - z) ^ 2 / w := by
    unfold u
    rw [div_pow, sq_abs, Real.sq_sqrt hw.le]
  have hp : 2 + u + u ^ 2 ≤ 16 * Real.exp (u ^ 2 / 8) := by
    nlinarith [Real.add_one_le_exp (u ^ 2 / 8), sq_nonneg (u - 1)]
  have hc : (Real.sqrt (4 * Real.pi * w))⁻¹ ≤
      2 * (Real.sqrt (4 * Real.pi * (2 * w)))⁻¹ := by
    have h₁ : 0 < 4 * Real.pi * w := by positivity
    have h₂ : 0 < 4 * Real.pi * (2 * w) := by positivity
    rw [← one_div, ← one_div, ← mul_div_assoc,
      div_le_div_iff₀ (Real.sqrt_pos.2 h₁) (Real.sqrt_pos.2 h₂)]
    nlinarith [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le,
      Real.sqrt_nonneg (4 * Real.pi * w),
      Real.sqrt_nonneg (4 * Real.pi * (2 * w))]
  have he : Real.exp (u ^ 2 / 8) * Real.exp (-(4 * w)⁻¹ * (y - z) ^ 2) =
      Real.exp (-(4 * (2 * w))⁻¹ * (y - z) ^ 2) := by
    rw [← Real.exp_add, hu]
    congr 1
    field_simp
    <;> ring
  change (2 + u + u ^ 2) * bellQ w z y ≤ _
  calc
    _ ≤ (16 * Real.exp (u ^ 2 / 8)) * bellQ w z y :=
      mul_le_mul_of_nonneg_right hp (bellQ_pos hw z y).le
    _ = 16 * (Real.sqrt (4 * Real.pi * w))⁻¹ *
        (Real.exp (u ^ 2 / 8) * Real.exp (-(4 * w)⁻¹ * (y - z) ^ 2)) := by
          unfold bellQ
          ring
    _ ≤ 16 * (2 * (Real.sqrt (4 * Real.pi * (2 * w)))⁻¹) *
        Real.exp (-(4 * (2 * w))⁻¹ * (y - z) ^ 2) := by
          rw [he]
          gcongr
    _ = _ := by unfold bellQ; ring

private lemma bellQ_deriv_bound {w : ℝ} (hw : 1 ≤ w) (z y : ℝ) :
    bellQ w z y + Real.sqrt w * |deriv (bellQ w z) y| +
      |deriv (deriv (bellQ w z)) y| ≤ 32 * bellQ (2 * w) z y := by
  have hw₀ : 0 < w := by linarith
  have hs : 0 < Real.sqrt w := by positivity
  have hb := bellQ_pos hw₀ z y
  let u := |y - z| / Real.sqrt w
  have hu : 0 ≤ u := by unfold u; positivity
  have hu₂ : u ^ 2 = (y - z) ^ 2 / w := by
    unfold u
    rw [div_pow, sq_abs, Real.sq_sqrt hw₀.le]
  have h₁ : Real.sqrt w * |deriv (bellQ w z) y| = u / 2 * bellQ w z y := by
    rw [(bellQ_y hw₀ z y).deriv, abs_mul, abs_div, abs_neg,
      abs_of_pos (show 0 < 2 * w by positivity), abs_of_pos hb]
    unfold u
    field_simp
    <;> simp only [Real.sq_sqrt hw₀.le]
    <;> ring
  have h₂ : (y - z) ^ 2 / (4 * w ^ 2) ≤ u ^ 2 := by
    rw [hu₂]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hw₀ (by nlinarith)
  have h₃ : 1 / (2 * w) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * w)]
    linarith
  have hh : |(y - z) ^ 2 / (4 * w ^ 2) - 1 / (2 * w)| ≤ u ^ 2 + 1 := by
    have ha : 0 ≤ (y - z) ^ 2 / (4 * w ^ 2) := by positivity
    have hc : 0 ≤ 1 / (2 * w) := by positivity
    exact abs_le.mpr ⟨by linarith [sq_nonneg u], by linarith⟩
  rw [h₁, bellQ_yy hw₀, abs_mul, abs_of_pos hb]
  refine le_trans ?_ (bellQ_wide hw₀ z y)
  change _ ≤ (2 + u + u ^ 2) * bellQ w z y
  nlinarith [mul_le_mul_of_nonneg_right hh hb.le, mul_nonneg hu hb.le]

private lemma bellQ_decay {w W : ℝ} (hw : 1 ≤ w) (hW : w ≤ W) (z y : ℝ) :
    bellQ (2 * w) z y ≤ Real.exp (|z| + 2 * W) * Real.exp (-|y|) := by
  have hw₀ : 0 < w := by linarith
  have hc : (Real.sqrt (4 * Real.pi * (2 * w)))⁻¹ ≤ 1 := by
    have hp : 1 ≤ 4 * Real.pi * (2 * w) := by
      nlinarith [Real.pi_gt_three]
    have hs : 1 ≤ Real.sqrt (4 * Real.pi * (2 * w)) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 4 * Real.pi * (2 * w) by positivity),
        Real.sqrt_nonneg (4 * Real.pi * (2 * w))]
    exact inv_le_one_of_one_le₀ hs
  have htr : |y| ≤ |y - z| + |z| := by
    simpa using abs_add_le (y - z) z
  have hsq : |y - z| - 2 * w ≤ (y - z) ^ 2 / (8 * w) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * w)]
    nlinarith [sq_nonneg (|y - z| - 4 * w), sq_abs (y - z)]
  unfold bellQ
  rw [← Real.exp_add]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hc).trans ?_
  apply Real.exp_le_exp.mpr
  rw [show -(4 * (2 * w))⁻¹ * (y - z) ^ 2 = -((y - z) ^ 2 / (8 * w)) by
    field_simp <;> ring]
  linarith

/-- The heat kernel is a density that runs backward, with the speed zero. -/
private lemma heatQ_back {D a b : ℝ} (hD : 0 < D) (z : ℝ) :
    BackDensity D 0 a b z (fun _ _ => 0) (heatQ D b z) := by
  have hw : ∀ s ∈ Icc a b, 1 ≤ widthQ D b s :=
    fun _ hs => widthQ_ge hD hs.2
  refine ⟨heatQ_smooth hD z, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs y
    exact bellQ_pos (lt_of_lt_of_le zero_lt_one (hw s hs)) z y
  · intro s hs
    exact bellQ_mass (lt_of_lt_of_le zero_lt_one (hw s hs)) z
  · refine ⟨32 * Real.exp (|z| + 2 * widthQ D b a), ?_⟩
    intro s hs y
    have hW : widthQ D b s ≤ widthQ D b a := by
      unfold widthQ
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 b) hD.le
      linarith
    have hsqrt : 1 ≤ Real.sqrt (widthQ D b s) := by
      have hp := hw s hs
      nlinarith [Real.sq_sqrt (show 0 ≤ widthQ D b s by linarith),
        Real.sqrt_nonneg (widthQ D b s)]
    have h₁ := bellQ_deriv_bound (hw s hs) z y
    have h₂ := bellQ_decay (hw s hs) hW z y
    have h₃ := le_mul_of_one_le_left
      (abs_nonneg (deriv (bellQ (widthQ D b s) z) y)) hsqrt
    change bellQ (widthQ D b s) z y + |deriv (bellQ (widthQ D b s) z) y| +
      |deriv (deriv (bellQ (widthQ D b s) z)) y| ≤ _
    linarith only [h₁, h₂, h₃]
  · intro s hs y
    have he := heatQ_equation hD hs.2.le z y
    have hz : dy (fun s' x => ((0 : ℝ) + 0) * heatQ D b z s' x) s y = 0 := by
      simp [dy]
    rw [hz, add_zero]
    exact he
  · funext y
    unfold heatQ widthQ bellQ heatOne
    rw [sub_self, mul_zero, add_zero, mul_one,
      Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi), ← Real.sqrt_eq_rpow]
    congr 2
    ring

private lemma bellQ_test {w A : ℝ} (hw : 0 < w) (z : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (h : ∀ y, |f y| ≤ A * bellQ w z y) :
    Integrable f volume ∧ |∫ y, f y| ≤ A := by
  obtain ⟨hi, hm⟩ := bellQ_mass hw z
  have ha := hi.const_mul A
  have hi' : Integrable f volume := by
    refine ha.mono' hf.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact h y
  refine ⟨hi', ?_⟩
  calc
    |∫ y, f y| ≤ ∫ y, |f y| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume) f
    _ ≤ ∫ y, A * bellQ w z y := integral_mono hi'.abs ha h
    _ = A := by rw [integral_const_mul, hm, mul_one]

private lemma bellQ_cont {w : ℝ} (hw : 0 < w) (z : ℝ) :
    Continuous (bellQ w z) :=
  continuous_iff_continuousAt.mpr fun y => (bellQ_y hw z y).continuousAt

/-- Integration by parts: a bounded primitive of `f` gives the factor `w^{-1/2}`. -/
private lemma bellQ_initial {w K : ℝ} (hw : 1 ≤ w) (hK : 0 ≤ K) (z : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hpr : ∀ x y, |∫ v in x..y, f v| ≤ K) :
    |∫ y, bellQ w z y * f y| ≤ 32 * K / Real.sqrt w := by
  have hw₀ : 0 < w := by linarith
  have hs : 0 < Real.sqrt w := by positivity
  let Z : ℝ → ℝ := fun y => ∫ v in (0 : ℝ)..y, f v
  have hZ : ∀ y, |Z y| ≤ K := fun y => hpr 0 y
  have hdZ : ∀ y, HasDerivAt Z (f y) y := by
    intro y
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 y) ⟨univ, univ_mem, hf.aestronglyMeasurable⟩
      hf.continuousAt
  have hcZ : Continuous Z :=
    continuous_iff_continuousAt.mpr fun y => (hdZ y).continuousAt
  have hc := bellQ_cont hw₀ z
  have hd : Continuous (deriv (bellQ w z)) := by
    have he : deriv (bellQ w z) =
        (fun x => -(x - z) / (2 * w) * bellQ w z x) :=
      funext fun x => (bellQ_y hw₀ z x).deriv
    rw [he]
    exact (((continuous_id.sub continuous_const).neg.div_const _).mul hc)
  have hi : Integrable (fun y => bellQ w z y * f y) volume := by
    refine (bellQ_test hw₀ z (f := fun y => bellQ w z y * f y)
      (hc.mul hf) (A := B) ?_).1
    intro y
    rw [abs_mul, abs_of_pos (bellQ_pos hw₀ z y), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y) (bellQ_pos hw₀ z y).le
  have hiZ : Integrable (fun y => bellQ w z y * Z y) volume := by
    refine (bellQ_test hw₀ z (f := fun y => bellQ w z y * Z y)
      (hc.mul hcZ) (A := K) ?_).1
    intro y
    rw [abs_mul, abs_of_pos (bellQ_pos hw₀ z y), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hZ y) (bellQ_pos hw₀ z y).le
  have hb : ∀ y, |deriv (bellQ w z) y * Z y| ≤
      32 * K / Real.sqrt w * bellQ (2 * w) z y := by
    intro y
    have hh := bellQ_deriv_bound hw z y
    have h₁ : Real.sqrt w * |deriv (bellQ w z) y| ≤ 32 * bellQ (2 * w) z y := by
      linarith [bellQ_pos hw₀ z y, abs_nonneg (deriv (deriv (bellQ w z)) y)]
    rw [abs_mul]
    calc
      _ ≤ |deriv (bellQ w z) y| * K :=
        mul_le_mul_of_nonneg_left (hZ y) (abs_nonneg _)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs]
        linarith only [mul_le_mul_of_nonneg_right h₁ hK]
  obtain ⟨hi', hb'⟩ := bellQ_test (by positivity : 0 < 2 * w) z
    (f := fun y => deriv (bellQ w z) y * Z y) (hd.mul hcZ) hb
  have hp : ∀ y, HasDerivAt (fun x => bellQ w z x * Z x)
      (deriv (bellQ w z) y * Z y + bellQ w z y * f y) y := by
    intro y
    exact (bellQ_y hw₀ z y).differentiableAt.hasDerivAt.mul (hdZ y)
  have hz : (∫ y, (deriv (bellQ w z) y * Z y + bellQ w z y * f y)) = 0 := by
    apply integral_eq_zero_of_hasDerivAt_of_integrable hp
    <;> first | exact hiZ | exact hi'.add hi
  rw [integral_add hi' hi] at hz
  rw [show (∫ y, bellQ w z y * f y) =
    -(∫ y, deriv (bellQ w z) y * Z y) by linarith, abs_neg]
  exact hb'

private lemma heatQ_initial {D a b R K : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hR₂ : R ^ 2 ≤ b - a) (hK : 0 ≤ K) (z : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hpr : ∀ x y, |∫ v in x..y, f v| ≤ K) :
    |∫ y, heatQ D b z a y * f y| ≤ 32 / Real.sqrt D * (K / R) := by
  have hab : a ≤ b := by linarith [sq_nonneg R]
  have hw := widthQ_ge hD hab
  have hs : Real.sqrt D * R ≤ Real.sqrt (widthQ D b a) := by
    have h₁ := Real.sq_sqrt hD.le
    have h₂ := Real.sq_sqrt (show 0 ≤ widthQ D b a by linarith)
    have h₃ : (Real.sqrt D * R) ^ 2 ≤ widthQ D b a := by
      rw [mul_pow, h₁]
      unfold widthQ
      linarith [mul_le_mul_of_nonneg_left hR₂ hD.le]
    nlinarith [Real.sqrt_nonneg (widthQ D b a)]
  refine (bellQ_initial hw hK z hf hB hpr).trans ?_
  calc
    _ ≤ 32 * K / (Real.sqrt D * R) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    _ = _ := by ring

private lemma heatQ_terminal {D b z L x : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hclose : ∀ y, |f y - x| ≤ L * (1 + |y - z|)) :
    |(∫ y, heatQ D b z b y * f y) - x| ≤ 32 * L := by
  have he : heatQ D b z b = bellQ 1 z := by
    funext y
    simp [heatQ, widthQ]
  rw [he]
  have hw : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨hi, hm⟩ := bellQ_mass hw z
  have hh : ∀ y, |bellQ 1 z y * (f y - x)| ≤
      32 * L * bellQ (2 * 1) z y := by
    intro y
    have hb := bellQ_pos hw z y
    have hwide := bellQ_wide hw z y
    simp only [Real.sqrt_one, div_one] at hwide
    have h₁ : (1 + |y - z|) * bellQ 1 z y ≤ 32 * bellQ (2 * 1) z y := by
      refine le_trans ?_ hwide
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg |y - z|]) hb.le
    rw [abs_mul, abs_of_pos hb]
    calc
      _ ≤ bellQ 1 z y * (L * (1 + |y - z|)) :=
        mul_le_mul_of_nonneg_left (hclose y) hb.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₁ hL]
  obtain ⟨hj, hbound⟩ := bellQ_test (by norm_num : (0 : ℝ) < 2 * 1) z
    (f := fun y => bellQ 1 z y * (f y - x))
    ((bellQ_cont hw z).mul (hf.sub continuous_const)) hh
  have hix := hi.mul_const x
  have hif : Integrable (fun y => bellQ 1 z y * f y) volume := by
    have hsum := hj.add hix
    refine hsum.congr ?_
    filter_upwards with y
    simp only [Pi.add_apply]
    ring
  have hsub : (fun y => bellQ 1 z y * (f y - x)) =
      (fun y => bellQ 1 z y * f y - bellQ 1 z y * x) := by
    funext y
    ring
  rw [hsub, integral_sub hif hix, integral_mul_const, hm, one_mul] at hbound
  exact hbound

private abbrev OnQ (a b : ℝ) (f : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)

/-- The integral over the time. -/
private noncomputable def avgQ (a b : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ) :=
  ∫ s in Icc a b, f s y

private lemma onQ_int {a b : ℝ} {f : ℝ → ℝ → ℝ} (hf : OnQ a b f) (y : ℝ) :
    IntegrableOn (fun s => f s y) (Icc a b) volume := by
  have h : ContinuousOn (fun s => f s y) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, mem_univ _⟩)
  exact h.integrableOn_compact isCompact_Icc

private lemma onQ_slice {a b s : ℝ} {f : ℝ → ℝ → ℝ} (hf : OnQ a b f)
    (hs : s ∈ Icc a b) : Continuous (f s) := by
  exact hf.comp_continuous (continuous_const.prodMk continuous_id)
    (fun y => ⟨hs, mem_univ y⟩)

private lemma onQ_clamp {a b : ℝ} {f : ℝ → ℝ → ℝ} (hf : OnQ a b f)
    (hab : a ≤ b) : Continuous (Function.uncurry (clampQ a b f)) := by
  have hc : Continuous (fun p : ℝ × ℝ => (max a (min p.1 b), p.2)) :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
  exact hf.comp_continuous hc
    (fun p => ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, mem_univ _⟩)

private lemma avgQ_meas {a b : ℝ} {f : ℝ → ℝ → ℝ} (hf : OnQ a b f)
    (hab : a ≤ b) : StronglyMeasurable (avgQ a b f) := by
  have hc : Continuous (fun p : ℝ × ℝ => clampQ a b f p.2 p.1) :=
    (onQ_clamp hf hab).comp (continuous_snd.prodMk continuous_fst)
  have hm : StronglyMeasurable (avgQ a b (clampQ a b f)) :=
    hc.stronglyMeasurable.integral_prod_right'
  have he : avgQ a b f = avgQ a b (clampQ a b f) := by
    funext y
    unfold avgQ
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [clampQ_eq f hs]
  rw [he]
  exact hm

private lemma avgQ_add {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : OnQ a b f) (hg : OnQ a b g) (y : ℝ) :
    avgQ a b (fun s x => f s x + g s x) y =
      avgQ a b f y + avgQ a b g y := by
  exact integral_add (onQ_int hf y) (onQ_int hg y)

private lemma avgQ_sub {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : OnQ a b f) (hg : OnQ a b g) (y : ℝ) :
    avgQ a b (fun s x => f s x - g s x) y =
      avgQ a b f y - avgQ a b g y := by
  exact integral_sub (onQ_int hf y) (onQ_int hg y)

private lemma avgQ_mul (a b c : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ) :
    avgQ a b (fun s x => c * f s x) y = c * avgQ a b f y := by
  unfold avgQ
  rw [integral_const_mul]

private lemma avgQ_dom {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : OnQ a b f) (hg : OnQ a b g)
    (h : ∀ s ∈ Icc a b, ∀ y, |f s y| ≤ g s y) (y : ℝ) :
    |avgQ a b f y| ≤ avgQ a b g y := by
  unfold avgQ
  calc
    _ ≤ ∫ s in Icc a b, |f s y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Icc a b))
          (fun s => f s y)
    _ ≤ _ := by
      refine integral_mono_ae (onQ_int hf y).abs (onQ_int hg y) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact h s hs y

private lemma avgQ_integrable {a b d : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hd : 0 ≤ d) (hf : OnQ a b f)
    (hn : ∀ s ∈ Icc a b, ∀ y, 0 ≤ f s y)
    (hl : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (f s y)) ≤ ENNReal.ofReal d) :
    Integrable (avgQ a b f) volume ∧ (∫ y, avgQ a b f y) ≤ d := by
  have hpos : ∀ y, 0 ≤ avgQ a b f y := by
    intro y
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hn s hs y
  have hc := onQ_clamp hf hab
  have hm : Measurable (Function.uncurry
      (fun s y => ENNReal.ofReal (clampQ a b f s y))) :=
    hc.measurable.ennreal_ofReal
  have hh : (∫⁻ y, ENNReal.ofReal (avgQ a b f y)) ≤ ENNReal.ofReal d := by
    calc
      _ = ∫⁻ y, ∫⁻ s in Icc a b, ENNReal.ofReal (clampQ a b f s y) := by
        apply lintegral_congr
        intro y
        have hn' : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ f s y := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact hn s hs y
        unfold avgQ
        rw [ofReal_integral_eq_lintegral_ofReal (onQ_int hf y) hn']
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [clampQ_eq f hs]
      _ = ∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (clampQ a b f s y) :=
        (lintegral_lintegral_swap
          (f := fun s y => ENNReal.ofReal (clampQ a b f s y)) hm.aemeasurable).symm
      _ = ∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (f s y) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [clampQ_eq f hs]
      _ ≤ _ := hl
  have hi : Integrable (avgQ a b f) volume := by
    refine ⟨(avgQ_meas hf hab).aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ‖avgQ a b f y‖ₑ) < ⊤
    simp only [Real.eNorm_eq_ofReal_abs, fun y => abs_of_nonneg (hpos y)]
    exact hh.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp hh

private lemma avgQ_uniform {a b C : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hf : OnQ a b f)
    (hn : ∀ s ∈ Icc a b, ∀ y, 0 ≤ f s y)
    (hi : ∀ s ∈ Icc a b, Integrable (f s) volume ∧ (∫ y, f s y) ≤ C) :
    Integrable (avgQ a b f) volume := by
  have hc : IntegrableOn (fun _ : ℝ => C) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine (avgQ_integrable hab (d := ∫ _s in Icc a b, C)
    (integral_nonneg fun _ => hC) hf hn ?_).1
  rw [ofReal_integral_eq_lintegral_ofReal hc (ae_of_all _ fun _ => hC)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hi s hs).1
    (ae_of_all _ (hn s hs))]
  exact ENNReal.ofReal_le_ofReal (hi s hs).2

private lemma avgQ_deriv {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : OnQ a b f) (hg : OnQ a b g)
    (hfg : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (f s) (g s y) y) (y : ℝ) :
    HasDerivAt (avgQ a b f) (avgQ a b g y) y := by
  let J := Icc (y - 1) (y + 1)
  have hJ : J ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (Icc a b ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn
    (hg.mono (prod_mono (Subset.refl _) (subset_univ J)))
  have hm : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (fun s => f s x)
      (volume.restrict (Icc a b)) :=
    Eventually.of_forall fun x => (onQ_int hf x).aestronglyMeasurable
  have hb : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ x ∈ J, ‖g s x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    intro x hx
    exact hM (s, x) ⟨hs, hx⟩
  have hmi : IntegrableOn (fun _ : ℝ => M) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc a b),
      ∀ x ∈ J, HasDerivAt (fun v => f s v) (g s x) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact fun x _ => hfg s hs x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => f s x) (F' := fun x s => g s x)
    (bound := fun _ => M) hJ hm (onQ_int hf y)
    (onQ_int hg y).aestronglyMeasurable hb hmi hdiff).2

private lemma heatQ_regular {D a b : ℝ} (hD : 0 < D) (z : ℝ) :
    let ψ := heatQ D b z
    OnQ a b (dy ψ) ∧ OnQ a b (dy (dy ψ)) ∧
    (∀ s ∈ Icc a b, ∀ y, HasDerivAt (ψ s) (dy ψ s y) y) ∧
    (∀ s ∈ Icc a b, ∀ y, HasDerivAt (dy ψ s) (dy (dy ψ) s y) y) ∧
    (∀ s ∈ Icc a b, ∀ y,
      HasDerivAt (fun x => ψ x y) (-D * dy (dy ψ) s y) s) := by
  let ψ := heatQ D b z
  let I := Icc a b ×ˢ (univ : Set ℝ)
  let w : ℝ × ℝ → ℝ := fun p => widthQ D b p.1
  have hw : ∀ s ∈ Icc a b, 0 < widthQ D b s :=
    fun _ hs => lt_of_lt_of_le zero_lt_one (widthQ_ge hD hs.2)
  have hw' : ∀ p ∈ I, 0 < w p := fun p hp => hw p.1 hp.1
  have hc : ContinuousOn w I := by
    unfold w widthQ
    fun_prop
  have hy : ContinuousOn (fun p : ℝ × ℝ => p.2 - z) I :=
    continuous_snd.continuousOn.sub continuousOn_const
  have hp : OnQ a b ψ := (heatQ_smooth hD z).continuousOn
  have h₁ : OnQ a b (dy ψ) := by
    have hl : ContinuousOn (fun p : ℝ × ℝ => -(p.2 - z) / (2 * w p)) I :=
      hy.neg.div (continuousOn_const.mul hc)
        (fun p h => (mul_pos (by norm_num) (hw' p h)).ne')
    refine (hl.mul hp).congr ?_
    intro p h
    exact (bellQ_y (hw p.1 h.1) z p.2).deriv
  have h₂ : OnQ a b (dy (dy ψ)) := by
    have hl : ContinuousOn (fun p : ℝ × ℝ =>
        (p.2 - z) ^ 2 / (4 * w p ^ 2) - 1 / (2 * w p)) I := by
      refine ((hy.pow 2).div (continuousOn_const.mul (hc.pow 2)) ?_).sub
        (continuousOn_const.div (continuousOn_const.mul hc) ?_)
      · intro p h
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hw' p h).ne')
      · intro p h
        exact mul_ne_zero (by norm_num) (hw' p h).ne'
    refine (hl.mul hp).congr ?_
    intro p h
    exact bellQ_yy (hw p.1 h.1) z p.2
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · intro s hs y
    exact (bellQ_y (hw s hs) z y).differentiableAt.hasDerivAt
  · intro s hs y
    have he : dy ψ s =
        (fun x => -(x - z) / (2 * widthQ D b s) * bellQ (widthQ D b s) z x) :=
      funext fun x => (bellQ_y (hw s hs) z x).deriv
    have hh : DifferentiableAt ℝ (dy ψ s) y := by
      rw [he]
      exact ((((hasDerivAt_id' y).sub_const z).neg.div_const
        (2 * widthQ D b s)).mul (bellQ_y (hw s hs) z y)).differentiableAt
    exact hh.hasDerivAt
  · intro s hs y
    have hd : HasDerivAt (widthQ D b) (-D) s := widthQ_deriv D b s
    have ht : DifferentiableAt ℝ (fun x => ψ x y) s :=
      ((bellQ_w (hw s hs) z y).comp s hd).differentiableAt
    have he : dt ψ s y = -D * dy (dy ψ) s y := by
      have hh : dt ψ s y + D * dy (dy ψ) s y = 0 :=
        heatQ_equation hD hs.2 z y
      linarith
    rw [← he]
    exact ht.hasDerivAt

private lemma heatQ_avg_weights {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) (z : ℝ) :
    let ψ := heatQ D b z
    Integrable (avgQ a b ψ) volume ∧
      Integrable (avgQ a b (fun s y => |dy ψ s y|)) volume := by
  let ψ := heatQ D b z
  have hp : BackDensity D 0 a b z (fun _ _ => 0) ψ := heatQ_back hD z
  have hy : OnQ a b (dy ψ) := (heatQ_regular (a := a) (b := b) hD z).1
  refine ⟨avgQ_uniform hab (C := 1) zero_le_one hp.smooth.continuousOn
    (fun s hs y => (hp.pos s hs y).le)
    (fun s hs => ⟨(hp.mass s hs).1, (hp.mass s hs).2.le⟩), ?_⟩
  refine avgQ_uniform hab (C := 32) (by norm_num) hy.abs
    (fun _ _ _ => abs_nonneg _) ?_
  intro s hs
  have hw := widthQ_ge hD hs.2
  have hw₀ : 0 < widthQ D b s := by linarith
  have hroot : 1 ≤ Real.sqrt (widthQ D b s) := by
    nlinarith [Real.sq_sqrt hw₀.le, Real.sqrt_nonneg (widthQ D b s)]
  have hh : ∀ y, ‖|dy ψ s y|‖ ≤ 32 * bellQ (2 * widthQ D b s) z y := by
    intro y
    rw [Real.norm_eq_abs, abs_abs]
    have h := bellQ_deriv_bound hw z y
    have h' := le_mul_of_one_le_left
      (abs_nonneg (deriv (bellQ (widthQ D b s) z) y)) hroot
    change |deriv (bellQ (widthQ D b s) z) y| ≤ _
    linarith [bellQ_pos hw₀ z y,
      abs_nonneg (deriv (deriv (bellQ (widthQ D b s) z)) y)]
  obtain ⟨hi, hm⟩ := bellQ_mass (by positivity : 0 < 2 * widthQ D b s) z
  have hi' := hi.const_mul (32 : ℝ)
  have hj : Integrable (fun y => |dy ψ s y|) volume :=
    hi'.mono' (onQ_slice hy hs).abs.aestronglyMeasurable (ae_of_all _ hh)
  refine ⟨hj, ?_⟩
  calc
    _ ≤ ∫ y, 32 * bellQ (2 * widthQ D b s) z y := by
      apply integral_mono hj hi'
      intro y
      simpa only [Real.norm_eq_abs, abs_abs] using hh y
    _ = 32 := by rw [integral_const_mul, hm, mul_one]

private lemma heatQ_flux_bound {D a b : ℝ} (hD : 0 < D) (z : ℝ)
    {g u v : ℝ → ℝ → ℝ} (hg : OnQ a b g)
    (hgu : ∀ s ∈ Icc a b, ∀ y, |g s y| ≤ |u s y| + |v s y|) :
    ∃ N ≥ (0 : ℝ), ∀ s ∈ Icc a b, ∀ y,
      heatQ D b z s y * |g s y| ≤
        2 * widthQ D b a * (|dy (heatQ D b z) s y| * |u s y| +
          |dy (heatQ D b z) s y| * |v s y|) + N * heatQ D b z s y := by
  have hc : IsCompact (Icc a b ×ˢ Icc (z - 1) (z + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, hN⟩ := hc.exists_bound_of_continuousOn
    (hg.mono (prod_mono (Subset.refl _) (subset_univ _)))
  refine ⟨|N|, abs_nonneg _, ?_⟩
  intro s hs y
  let w := widthQ D b s
  let W := widthQ D b a
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (widthQ_ge hD hs.2)
  have hwW : w ≤ W := by
    unfold w W widthQ
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 b) hD.le]
  have hW := hw.trans_le hwW
  have hp : 0 < heatQ D b z s y := bellQ_pos hw z y
  by_cases h : |y - z| ≤ 1
  · have hy : y ∈ Icc (z - 1) (z + 1) := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp h
      constructor <;> linarith
    have hb : |g s y| ≤ |N| := by
      have hh : ‖g s y‖ ≤ N := hN (s, y) ⟨hs, hy⟩
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (le_abs_self _)
    refine le_trans (mul_le_mul_of_nonneg_left hb hp.le) ?_
    rw [mul_comm _ |N|]
    apply le_add_of_nonneg_left
    change 0 ≤ 2 * W * _
    positivity
  · have hy : 1 ≤ |y - z| := le_of_not_ge h
    have hd : heatQ D b z s y ≤ 2 * W * |dy (heatQ D b z) s y| := by
      change bellQ w z y ≤ 2 * W * |deriv (bellQ w z) y|
      rw [(bellQ_y hw z y).deriv, abs_mul, abs_div, abs_neg,
        abs_of_pos (show 0 < 2 * w by positivity), abs_of_pos (bellQ_pos hw z y)]
      have hh : 1 ≤ 2 * W * (|y - z| / (2 * w)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * w)]
        nlinarith
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (bellQ_pos hw z y).le hh
    refine le_trans (mul_le_mul hd (hgu s hs y) (abs_nonneg _)
      (by positivity)) ?_
    calc
      _ = 2 * W * (|dy (heatQ D b z) s y| * |u s y| +
          |dy (heatQ D b z) s y| * |v s y|) := by ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hp.le)

private lemma zero_limit_of_bounded_integrals {H : ℝ → ℝ} {C m : ℝ}
    (hC : 0 ≤ C) (hc : Continuous H)
    (hb : ∀ x y, x ≤ y → |∫ t in x..y, H t| ≤ C)
    (hfar : ∀ δ > (0 : ℝ), ∀ L > (0 : ℝ), ∃ x : ℝ,
      ∀ t ∈ Icc x (x + L), |H t - m| < δ) : m = 0 := by
  by_contra hm
  have hp := abs_pos.mpr hm
  let L := (2 * C + 2) / |m|
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨x, hx⟩ := hfar (|m| / 2) (by positivity) L hL
  have hxy : x ≤ x + L := by linarith
  have hi : IntervalIntegrable H volume x (x + L) := hc.intervalIntegrable _ _
  have h₁ : (m - |m| / 2) * L ≤ ∫ t in x..x + L, H t := by
    calc
      _ = ∫ _t in x..x + L, (m - |m| / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hxy intervalIntegrable_const hi
        intro t ht
        linarith [(abs_lt.mp (hx t ht)).1]
  have h₂ : (∫ t in x..x + L, H t) ≤ (m + |m| / 2) * L := by
    calc
      _ ≤ ∫ _t in x..x + L, (m + |m| / 2) := by
        apply intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const
        intro t ht
        linarith [(abs_lt.mp (hx t ht)).2]
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have h₃ : |m| * L = 2 * C + 2 := by
    unfold L
    field_simp
  obtain ⟨h₄, h₅⟩ := abs_le.mp (hb x (x + L) hxy)
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h] at h₁ h₃
    linarith
  · rw [abs_of_nonpos h] at h₂ h₃
    linarith

/-- The integral of `H'` is zero if `H'` and `H - A'` are integrable and `A` is bounded. -/
private lemma integral_deriv_of_flux {H F A A' : ℝ → ℝ}
    (hH : ∀ y, HasDerivAt H (F y) y)
    (hA : ∀ y, HasDerivAt A (A' y) y)
    (hi : Integrable F volume)
    (hB : Integrable (fun y => H y - A' y) volume)
    {M : ℝ} (hM : ∀ y, |A y| ≤ M) :
    (∫ y, F y) = 0 := by
  let G := fun y => H y - A' y
  let C := 2 * M + ∫ y, ‖G y‖
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC : 0 ≤ C := by
    unfold C
    exact add_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hc : Continuous H :=
    continuous_iff_continuousAt.mpr fun y => (hH y).continuousAt
  have hb : ∀ x y, x ≤ y → |∫ t in x..y, H t| ≤ C := by
    intro x y hxy
    have hiH : IntervalIntegrable H volume x y := hc.intervalIntegrable _ _
    have hiG : IntervalIntegrable G volume x y := hB.intervalIntegrable
    have he : (∫ t in x..y, (H t - G t)) = A y - A x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hiH.sub hiG)
      intro t _
      change HasDerivAt A (H t - (H t - A' t)) t
      simpa using hA t
    rw [intervalIntegral.integral_sub hiH hiG] at he
    have hG : |∫ t in x..y, G t| ≤ ∫ t, ‖G t‖ := by
      rw [intervalIntegral.integral_of_le hxy, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hB.norm (ae_of_all _ fun _ => norm_nonneg _))
    have hAA := (abs_sub _ _).trans (add_le_add (hM y) (hM x))
    change |∫ t in x..y, H t| ≤ 2 * M + ∫ t, ‖G t‖
    rw [show (∫ t in x..y, H t) = A y - A x + ∫ t in x..y, G t by linarith]
    exact (abs_add_le _ _).trans (add_le_add (by linarith) hG)
  have ht := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _ => hH x) hi.integrableOn
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _ => hH x) hi.integrableOn
  have ht₀ : limUnder atTop H = 0 := by
    refine zero_limit_of_bounded_integrals hC hc hb ?_
    intro δ hδ L hL
    obtain ⟨x, hx⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht δ hδ)
    refine ⟨x, ?_⟩
    intro t h
    simpa only [Real.dist_eq] using hx t h.1
  have hl₀ : limUnder atBot H = 0 := by
    refine zero_limit_of_bounded_integrals hC hc hb ?_
    intro δ hδ L hL
    obtain ⟨x, hx⟩ := eventually_atBot.1 (Metric.tendsto_nhds.mp hl δ hδ)
    refine ⟨x - L, ?_⟩
    intro t h
    simpa only [Real.dist_eq] using hx t (by linarith [h.2])
  rw [integral_of_hasDerivAt_of_tendsto hH hi hl ht, ht₀, hl₀, sub_zero]

set_option maxHeartbeats 3000000 in
private lemma heatQ_duality {D a b z T d : ℝ} (hD : 0 < D) (hab : a < b)
    (hT : T ≤ a) (hd : 0 ≤ d) {q g r u v : ℝ → ℝ → ℝ}
    (hq : SmoothQ T q) (hg : SmoothQ T g) (hr : SmoothQ T r)
    (hbound : ∃ B : ℝ, ∀ s ∈ Icc a b, ∀ y, |q s y| ≤ B)
    (heq : ∀ s ∈ Icc a b, ∀ y, dt q s y =
      dy (fun t x => D * dy q t x + g t x) s y + r s y)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hgu : ∀ s ∈ Icc a b, ∀ y, |g s y| ≤ |u s y| + |v s y|)
    (h₁ : (∫⁻ s in Icc a b, ∫⁻ y,
      ENNReal.ofReal (|dy (heatQ D b z) s y| * |u s y|)) ≤ ENNReal.ofReal d)
    (h₂ : (∫⁻ s in Icc a b, ∫⁻ y,
      ENNReal.ofReal (|dy (heatQ D b z) s y| * |v s y|)) ≤ ENNReal.ofReal d)
    (h₃ : (∫⁻ s in Icc a b, ∫⁻ y,
      ENNReal.ofReal (heatQ D b z s y * |r s y|)) ≤ ENNReal.ofReal d) :
    |(∫ y, heatQ D b z b y * q b y) - (∫ y, heatQ D b z a y * q a y)| ≤
      3 * d := by
  let ψ := heatQ D b z
  have hp : BackDensity D 0 a b z (fun _ _ => 0) ψ := heatQ_back hD z
  have hψ : OnQ a b ψ := hp.smooth.continuousOn
  obtain ⟨hy, hyy, hdy, hdyy, hdt⟩ :=
    heatQ_regular (a := a) (b := b) hD z
  have hsT : ∀ s ∈ Icc a b, T - 1 < s := by
    intro s hs
    linarith [hs.1]
  have hsub : Icc a b ⊆ Ioi (T - 1) := fun s hs => hsT s hs
  have hqc : OnQ a b q :=
    hq.continuousOn.mono (prod_mono hsub (Subset.refl _))
  have hgc : OnQ a b g :=
    hg.continuousOn.mono (prod_mono hsub (Subset.refl _))
  have hrc : OnQ a b r :=
    hr.continuousOn.mono (prod_mono hsub (Subset.refl _))
  have hqy : OnQ a b (dy q) :=
    (smoothQ_y hq).continuousOn.mono (prod_mono hsub (Subset.refl _))
  have hqt : OnQ a b (dt q) :=
    (smoothQ_t hq).continuousOn.mono (prod_mono hsub (Subset.refl _))
  let U := fun s y => |dy ψ s y| * |u s y|
  let V := fun s y => |dy ψ s y| * |v s y|
  let R := fun s y => ψ s y * |r s y|
  have hU : OnQ a b U := hy.abs.mul hu.abs
  have hV : OnQ a b V := hy.abs.mul hv.abs
  have hR : OnQ a b R := hψ.mul hrc.abs
  obtain ⟨iU, bU⟩ := avgQ_integrable hab.le hd hU
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) h₁
  obtain ⟨iV, bV⟩ := avgQ_integrable hab.le hd hV
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) h₂
  obtain ⟨iR, bR⟩ := avgQ_integrable hab.le hd hR
    (fun s hs y => mul_nonneg (hp.pos s hs y).le (abs_nonneg _)) h₃
  let E := fun s y => ψ s y * r s y - dy ψ s y * g s y
  have hE : OnQ a b E := (hψ.mul hrc).sub (hy.mul hgc)
  have hUV : OnQ a b (fun s y => U s y + V s y) := hU.add hV
  have hEV : OnQ a b (fun s y => R s y + (U s y + V s y)) := hR.add hUV
  have he₀ : ∀ s ∈ Icc a b, ∀ y, |E s y| ≤ R s y + (U s y + V s y) := by
    intro s hs y
    unfold E U V R
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hp.pos s hs y), ← mul_add]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hgu s hs y) (abs_nonneg _))
  have he₁ : ∀ y, |avgQ a b E y| ≤
      avgQ a b R y + (avgQ a b U y + avgQ a b V y) := by
    intro y
    have hh := avgQ_dom hE hEV he₀ y
    rw [avgQ_add hR hUV, avgQ_add hU hV] at hh
    exact hh
  have iE : Integrable (avgQ a b E) volume := by
    refine (iR.add (iU.add iV)).mono' (avgQ_meas hE hab.le).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact he₁ y
  have bE : |∫ y, avgQ a b E y| ≤ 3 * d := by
    calc
      _ ≤ ∫ y, |avgQ a b E y| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume) (avgQ a b E)
      _ ≤ ∫ y, (avgQ a b R y + (avgQ a b U y + avgQ a b V y)) :=
        integral_mono iE.abs (iR.add (iU.add iV)) he₁
      _ ≤ _ := by
        have e₁ : (∫ y, (avgQ a b U y + avgQ a b V y)) =
            (∫ y, avgQ a b U y) + ∫ y, avgQ a b V y := integral_add iU iV
        have e₂ : (∫ y, (avgQ a b R y + (avgQ a b U y + avgQ a b V y))) =
            (∫ y, avgQ a b R y) + ∫ y, (avgQ a b U y + avgQ a b V y) :=
          integral_add iR (iU.add iV)
        rw [e₂, e₁]
        linarith
  obtain ⟨B, hB⟩ := hbound
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB a ha 0)
  have iq : ∀ s ∈ Icc a b, Integrable (fun y => ψ s y * q s y) volume := by
    intro s hs
    have hc := (onQ_slice hψ hs).mul (onQ_slice hqc hs)
    refine ((hp.mass s hs).1.const_mul B).mono' hc.aestronglyMeasurable ?_
    filter_upwards with y
    change ‖ψ s y * q s y‖ ≤ B * ψ s y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp.pos s hs y), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB s hs y) (hp.pos s hs y).le
  let J := fun s y => D * dy q s y + g s y
  let H := fun s y => ψ s y * J s y - D * dy ψ s y * q s y
  let A := fun s y => D * (ψ s y * q s y)
  let A' := fun s y => D * (dy ψ s y * q s y + ψ s y * dy q s y)
  let W := fun s y => ψ s y * dt q s y - D * dy (dy ψ) s y * q s y
  have hJ : OnQ a b J := (continuousOn_const.mul hqy).add hgc
  have hH : OnQ a b H :=
    (hψ.mul hJ).sub ((continuousOn_const.mul hy).mul hqc)
  have hA : OnQ a b A := continuousOn_const.mul (hψ.mul hqc)
  have hA' : OnQ a b A' :=
    continuousOn_const.mul ((hy.mul hqc).add (hψ.mul hqy))
  have hW : OnQ a b W :=
    (hψ.mul hqt).sub ((continuousOn_const.mul hyy).mul hqc)
  have hJs : SmoothQ T J :=
    (contDiffOn_const.mul (smoothQ_y hq)).add hg
  have hAd : ∀ y, HasDerivAt (avgQ a b A) (avgQ a b A' y) y := by
    apply avgQ_deriv hA hA'
    intro s hs y
    exact ((hdy s hs y).mul (smoothQ_hasDeriv_y hq (hsT s hs) y)).const_mul D
  have hHd : ∀ y, HasDerivAt (avgQ a b H)
      (avgQ a b (fun s x => W s x - E s x) y) y := by
    refine avgQ_deriv hH (hW.sub hE) ?_
    intro s hs y
    have h := ((hdy s hs y).mul (smoothQ_hasDeriv_y hJs (hsT s hs) y)).sub
      (((hdyy s hs y).const_mul D).mul (smoothQ_hasDeriv_y hq (hsT s hs) y))
    have he : dt q s y = dy J s y + r s y := heq s hs y
    convert h using 1 <;> try rfl
    unfold W E
    rw [he]
    change _ = dy ψ s y * (D * dy q s y + g s y) + ψ s y * dy J s y -
      (D * dy (dy ψ) s y * q s y + D * dy ψ s y * dy q s y)
    ring
  have hWt : ∀ y, avgQ a b W y = ψ b y * q b y - ψ a y * q a y := by
    intro y
    have hi : IntervalIntegrable (fun s => W s y) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      exact onQ_int hW y
    have hh : ∀ s ∈ uIcc a b, HasDerivAt (fun t => ψ t y * q t y) (W s y) s := by
      intro s hs
      rw [uIcc_of_le hab.le] at hs
      have ht := (hdt s hs y).mul (smoothQ_hasDeriv_t hq (hsT s hs) y)
      convert ht using 1 <;> try rfl
      unfold W
      ring
    unfold avgQ
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi
  let F := fun y => (ψ b y * q b y - ψ a y * q a y) - avgQ a b E y
  have hdF : ∀ y, HasDerivAt (avgQ a b H) (F y) y := by
    intro y
    have hh := hHd y
    rw [avgQ_sub hW hE, hWt] at hh
    exact hh
  have iF : Integrable F volume := ((iq b hb).sub (iq a ha)).sub iE
  obtain ⟨N, hN, hNg⟩ := heatQ_flux_bound hD z hgc hgu
  obtain ⟨iψ, iy⟩ := heatQ_avg_weights hD hab.le z
  let Y := fun s y => |dy ψ s y|
  let c := 2 * widthQ D b a
  let k := 2 * D * B
  let P := fun s y => c * (U s y + V s y) + N * ψ s y
  let Q := fun s y => P s y + k * Y s y
  have hY : OnQ a b Y := hy.abs
  have hP₁ : OnQ a b (fun s y => c * (U s y + V s y)) :=
    continuousOn_const.mul hUV
  have hP₂ : OnQ a b (fun s y => N * ψ s y) := continuousOn_const.mul hψ
  have hP : OnQ a b P := hP₁.add hP₂
  have hQ₂ : OnQ a b (fun s y => k * Y s y) := continuousOn_const.mul hY
  have hQ : OnQ a b Q := hP.add hQ₂
  have hdiff : OnQ a b (fun s y => H s y - A' s y) := hH.sub hA'
  have hdom : ∀ s ∈ Icc a b, ∀ y, |H s y - A' s y| ≤ Q s y := by
    intro s hs y
    have he : H s y - A' s y =
        ψ s y * g s y - 2 * D * dy ψ s y * q s y := by
      unfold H A' J
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (hp.pos s hs y), abs_mul, abs_mul,
      abs_of_pos (show 0 < 2 * D by positivity)]
    refine add_le_add (hNg s hs y) ?_
    change 2 * D * |dy ψ s y| * |q s y| ≤ 2 * D * B * |dy ψ s y|
    calc
      _ ≤ 2 * D * |dy ψ s y| * B :=
        mul_le_mul_of_nonneg_left (hB s hs y) (by positivity)
      _ = _ := by ring
  have iQ : Integrable (avgQ a b Q) volume := by
    have he : avgQ a b Q = fun y =>
        c * (avgQ a b U y + avgQ a b V y) + N * avgQ a b ψ y +
          k * avgQ a b Y y := by
      funext y
      unfold Q
      rw [avgQ_add hP hQ₂]
      unfold P
      rw [avgQ_add hP₁ hP₂, avgQ_mul, avgQ_mul, avgQ_mul, avgQ_add hU hV]
    rw [he]
    exact (((iU.add iV).const_mul c).add (iψ.const_mul N)).add (iy.const_mul k)
  have iHA : Integrable (fun y => avgQ a b H y - avgQ a b A' y) volume := by
    refine iQ.mono'
      ((avgQ_meas hH hab.le).sub (avgQ_meas hA' hab.le)).aestronglyMeasurable ?_
    filter_upwards with y
    have hh := avgQ_dom hdiff hQ hdom y
    rw [avgQ_sub hH hA'] at hh
    rw [Real.norm_eq_abs]
    exact hh
  obtain ⟨Bψ, hBψ⟩ := hp.decay
  have hbA : ∀ y, |avgQ a b A y| ≤
      ∫ _s in Icc a b, D * (|Bψ| * B) := by
    intro y
    have hconst : OnQ a b (fun _ _ => D * (|Bψ| * B)) := continuousOn_const
    refine avgQ_dom hA hconst ?_ y
    intro s hs x
    have h₀ := hBψ s hs x
    have h₁' : ψ s x ≤ Bψ * Real.exp (-|x|) := by
      linarith [abs_nonneg (dy ψ s x), abs_nonneg ((dy^[2] ψ) s x)]
    have h₂' : ψ s x ≤ |Bψ| := by
      calc
        _ ≤ Bψ * Real.exp (-|x|) := h₁'
        _ ≤ |Bψ| * Real.exp (-|x|) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |Bψ| := mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
    unfold A
    rw [abs_mul, abs_of_pos hD, abs_mul, abs_of_pos (hp.pos s hs x)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h₂' (hB s hs x) (abs_nonneg _) (abs_nonneg _)) hD.le
  have hz := integral_deriv_of_flux hdF hAd iF iHA hbA
  unfold F at hz
  have e₁ : (∫ y, (ψ b y * q b y - ψ a y * q a y)) =
      (∫ y, ψ b y * q b y) - ∫ y, ψ a y * q a y := integral_sub (iq b hb) (iq a ha)
  have e₂ : (∫ y, (ψ b y * q b y - ψ a y * q a y - avgQ a b E y)) =
      (∫ y, (ψ b y * q b y - ψ a y * q a y)) - ∫ y, avgQ a b E y :=
    integral_sub ((iq b hb).sub (iq a ha)) iE
  rw [e₂, e₁] at hz
  have he : (∫ y, ψ b y * q b y) - (∫ y, ψ a y * q a y) =
      ∫ y, avgQ a b E y := sub_eq_zero.mp hz
  change |(∫ y, ψ b y * q b y) - (∫ y, ψ a y * q a y)| ≤ 3 * d
  rw [he]
  exact bE

/-- The backward heat equation, with a bounded primitive at the initial time. -/
private lemma heat_estimate_exists {D : ℝ} (hD : 0 < D) :
    ∃ M ≥ (1 : ℝ), HeatEstimate D M := by
  let M := 32 / Real.sqrt D + 32
  have hM₁ : 32 / Real.sqrt D ≤ M := by unfold M; linarith
  have hM₂ : 32 ≤ M := by
    unfold M
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨M, by linarith, ?_⟩
  intro a b z R hR hR₂
  have hab : a < b := by nlinarith
  refine ⟨heatQ D b z, heatQ_back hD z, ?_⟩
  intro T K L x d q g r u v hT hK hL hd hq hg hr hbound heq hpr hclose
    hu hv hgu h₁ h₂ h₃
  have hdual := heatQ_duality hD hab hT hd hq hg hr hbound heq hu hv hgu h₁ h₂ h₃
  obtain ⟨B, hB⟩ := hbound
  have hc : ∀ s ∈ Icc a b, Continuous (q s) := by
    intro s hs
    exact continuous_iff_continuousAt.mpr fun y =>
      (smoothQ_hasDeriv_y hq (show T - 1 < s by linarith [hs.1]) y).continuousAt
  have hia := left_mem_Icc.mpr hab.le
  have hib := right_mem_Icc.mpr hab.le
  have hi := heatQ_initial hD hR hR₂ hK z (hc a hia) (hB a hia) hpr
  have ht := heatQ_terminal (D := D) (b := b) hL (hc b hib) hclose
  have hi' := hi.trans (mul_le_mul_of_nonneg_right hM₁
    (div_nonneg hK hR.le))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right hM₂ hL)
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi'
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht'
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdual
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma quiet_geometry {Λ ε t b : ℝ} (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (he : ε ≤ 1 / 8) (hb : b ∈ Icc (t - ε⁻¹) t) :
    let H := Λ * ε ^ (-2 : ℝ)
    let R := Real.sqrt Λ / (4 * ε)
    0 < H ∧ 0 < R ∧ R ^ 2 ≤ b - (t - H / 4) := by
  have hΛ₀ : 0 < Λ := by linarith
  have hH : Λ * ε ^ (-2 : ℝ) = Λ / ε ^ 2 := by
    rw [Real.rpow_neg hε.le, Real.rpow_two, div_eq_mul_inv]
  have hr : (Real.sqrt Λ / (4 * ε)) ^ 2 = Λ / (16 * ε ^ 2) := by
    rw [div_pow, Real.sq_sqrt hΛ₀.le]
    ring
  have hgap : Λ / (16 * ε ^ 2) + ε⁻¹ ≤ Λ / ε ^ 2 / 4 := by
    field_simp
    nlinarith
  dsimp only
  refine ⟨by positivity, by positivity, ?_⟩
  rw [hH, hr]
  linarith [hb.1]

private lemma terminal_small {G C α η ε : ℝ} (hG : 0 < G) (hC : 0 < C)
    (hα : 0 < α) (hη : 0 < η) (hε : 0 < ε)
    (he : ε < (η / (2 * (G * ((1 + α) * C)))) ^ 2) :
    G * ((1 + α) * C * ε ^ (3 / 2 : ℝ)) ≤ η / 2 * ε := by
  let Z := G * ((1 + α) * C)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hp : 0 < η / (2 * Z) := by positivity
  have hs : Real.sqrt ε ≤ η / (2 * Z) := by
    have hs₀ := Real.sqrt_nonneg ε
    have hs₂ := Real.sq_sqrt hε.le
    change ε < (η / (2 * Z)) ^ 2 at he
    nlinarith
  have hz : Z * Real.sqrt ε ≤ η / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * Z by positivity)).mp hs
    linarith
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hε, Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    _ = Z * Real.sqrt ε * ε := by dsimp [Z]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz hε.le

set_option maxHeartbeats 2000000 in
/-- The entropy and the shear flow after a long time with the amplitude `ε` (the first part of the proof of Theorem 6.1). -/
theorem quiet_entropy (P : FluidPar) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) : ∃ C' ≥ (1 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ η > (0 : ℝ),
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → QuietFlow P C T Λ ε t F →
      (∀ s ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        ∀ s ∈ Icc (t - ε⁻¹) t, ∀ y, |F.S s y| + |F.w₁ s y| + |F.w₂ s y| ≤ (C' * Λ ^ (-(1 / 2) : ℝ) + η) * ε := by
  have hc : 0 < C := by linarith
  have hk : 0 < K := by linarith
  have hα := P.α_pos
  let B := fluxConst P C
  let A := 1 + 8 * B ^ 2 * C
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨Mα, hMα, hheatα⟩ := heat_estimate_exists P.α_pos
  obtain ⟨Mμ, hMμ, hheatμ⟩ := heat_estimate_exists P.μ₂_pos
  let G := Mα + Mμ + Mμ
  have hG : 1 ≤ G := by dsimp [G]; linarith
  have hG₀ : 0 < G := by linarith
  obtain ⟨C₁, hC₁, T₀, hT₀, hcross⟩ := quiet_cross P hC hA
  refine ⟨4 * G * K, ?_, T₀, hT₀, ?_⟩
  · nlinarith
  intro Λ hΛ η hη
  let δ := η / 18
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨e₁, he₁, h₁⟩ := smallFlux_exists P.α_pos hA hΛ hδ
  obtain ⟨e₂, he₂, h₂⟩ := smallFlux_exists P.μ₂_pos hA hΛ hδ
  obtain ⟨e₃, he₃, h₃⟩ := hcross Λ hΛ δ hδ
  let e₄ := (η / (2 * (G * ((1 + P.α) * C)))) ^ 2
  have he₄ : 0 < e₄ := by dsimp [e₄]; positivity
  let e := min e₁ (min e₂ (min e₃ (min (1 / 8) (min (1 / (2 * C)) e₄))))
  have he : 0 < e := by
    dsimp [e]
    exact lt_min he₁.1 (lt_min he₂.1 (lt_min he₃.1
      (lt_min (by norm_num) (lt_min (by positivity) he₄))))
  have he' : e < 1 := (min_le_left _ _).trans_lt he₁.2
  refine ⟨e, ⟨he, he'⟩, ?_⟩
  intro ε hε T t F Jst hT hF hQ hprim b hb y₀
  have hε₀ := hε.1
  have hε' := hε.2
  simp only [e, lt_min_iff] at hε'
  obtain ⟨heps₁, heps₂, heps₃, heps₄, heps₅, heps₆⟩ := hε'
  have hp : C * ε ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp heps₅
    linarith
  let H := Λ * ε ^ (-2 : ℝ)
  let l := t - H / 2
  let a := t - H / 4
  let R := Real.sqrt Λ / (4 * ε)
  let L := (1 + P.α) * C * ε ^ (3 / 2 : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hgeo := quiet_geometry hΛ hε₀ heps₄.le hb
  have hH : 0 < H := hgeo.1
  have hR : 0 < R := hgeo.2.1
  have hR₂ : R ^ 2 ≤ b - a := hgeo.2.2
  have hab : a ≤ b := by linarith [sq_nonneg R]
  have hearly : T ≤ t - H := hQ.early
  have hTl : T ≤ l := by dsimp [l]; linarith
  have hla : l ≤ a := by dsimp [l, a]; linarith
  have hTa := hTl.trans hla
  have hlt : l ≤ t := by dsimp [l]; linarith
  have ha : a ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8) := by
    change t - H / 4 ∈ Icc (t - H / 4) (t - H / 8)
    exact ⟨le_rfl, by linarith⟩
  have hsub : Icc a b ⊆ Icc l t := Icc_subset_Icc hla hb.2
  have hb' : b ∈ Icc l t := ⟨hla.trans hab, hb.2⟩
  have hsT : ∀ s ∈ Icc a b, T - 1 < s := by
    intro s hs
    linarith [hs.1]
  have hbT : T - 1 < b := by linarith
  have hsmallα := h₁ ε ⟨hε₀, heps₁⟩
  have hsmallμ := h₂ ε ⟨hε₀, heps₂⟩
  have hsource := h₃ ε ⟨hε₀, heps₃⟩ T t F Jst hT hF hQ a ha b hb y₀
  obtain ⟨hu, hv⟩ := flux_families (t := t) hF.solves hTl B ε
  have hu₀ : ∀ s ∈ Icc l t, sq (flux₀ F B ε) s ≤ A * ε ^ 4 :=
    flux₀_sq hC hF.solves hQ hTl
  have hv₀ : (∫ s in l..t, sq (flux₁ F B) s) ≤ A * Λ * ε ^ 3 :=
    flux₁_sq hC hΛ hε₀ hQ
  have hflux := fun s (hs : s ∈ Icc a b) y =>
    flux_pointwise hC hε₀ hp hF.solves hQ (hsub hs) (hsT s hs) y
  have hterm := terminal_bounds hC hε₀ hF.solves hQ hb' hbT y₀
  have hwork : ∀ (D M : ℝ), (D = P.α ∨ D = P.μ₂) →
      HeatEstimate D M → SmallFlux D A Λ δ ε →
      ∀ (q g r : ℝ → ℝ → ℝ) (x : ℝ),
      SmoothQ T q → SmoothQ T g → SmoothQ T r →
      (∃ Z : ℝ, ∀ s ∈ Icc a b, ∀ y, |q s y| ≤ Z) →
      (∀ s ∈ Icc a b, ∀ y, dt q s y =
        dy (fun t z => D * dy q t z + g t z) s y + r s y) →
      (∀ y₁ y₂, |∫ y in y₁..y₂, q a y| ≤ K) →
      (∀ y, |q b y - x| ≤ L * (1 + |y - y₀|)) →
      (∀ s ∈ Icc a b, ∀ y, |g s y| ≤ |flux₀ F B ε s y| + |flux₁ F B s y|) →
      (∀ s ∈ Icc a b, ∀ y, |r s y| ≤ |F.src s y|) →
      |x| ≤ M * (K / R + L) + 3 * (δ * ε) := by
    intro D M hD hheat hsmall q g r x hq hg hr hbound heq hpr hclose hg' hr'
    obtain ⟨ψ, hψ, htest⟩ := hheat a b y₀ R hR hR₂
    have h₀ := smallFlux_apply hsmall hlt hla ha hb hψ hu (Or.inl hu₀)
    have h₁' := smallFlux_apply hsmall hlt hla ha hb hψ hv (Or.inr hv₀)
    have h₂' := (hsource ψ).2 D hD hψ
    refine htest T K L x (δ * ε) q g r (flux₀ F B ε) (flux₁ F B)
      hTa hk.le hL (by positivity) hq hg hr hbound heq hpr hclose
      (hu.1.mono (prod_mono hsub (Subset.refl _)))
      (hv.1.mono (prod_mono hsub (Subset.refl _))) hg' h₀ h₁' ?_
    refine le_trans ?_ h₂'.2
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (hr' s hs y) (hψ.pos s hs y).le
  have hSbound : ∃ Z : ℝ, ∀ s ∈ Icc a b, ∀ y, |F.St P s y| ≤ Z := by
    refine ⟨C * ε + P.α * (C * ε ^ (3 / 2 : ℝ)), ?_⟩
    intro s hs y
    obtain ⟨hU, hDU⟩ := hQ.size s (hsub hs) y
    unfold Flow.St
    refine (abs_add_le _ _).trans (add_le_add ((U_parts F s y).2.1.trans hU) ?_)
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left ((DU_parts F 1 s y).2.1.trans hDU) hα.le
  have hS := hwork P.α Mα (Or.inl rfl) hheatα hsmallα
    (F.St P) (F.Ft P) F.src (F.S b y₀)
    (smoothQ_St hF.solves) (smoothQ_Ft hF.solves) hF.solves.tame_src.1
    hSbound (fun s hs y => entropy_equation hF.solves (hsT s hs) y)
    (fun y₁ y₂ => hprim a hTa 2 y₁ y₂) hterm.1
    (fun s hs y => (hflux s hs y).1) (fun _ _ _ => le_rfl)
  have hw₁bound : ∃ Z : ℝ, ∀ s ∈ Icc a b, ∀ y, |F.w₁ s y| ≤ Z := by
    exact ⟨C * ε, fun s hs y =>
      (U_parts F s y).2.2.1.trans (hQ.size s (hsub hs) y).1⟩
  have hw₂bound : ∃ Z : ℝ, ∀ s ∈ Icc a b, ∀ y, |F.w₂ s y| ≤ Z := by
    exact ⟨C * ε, fun s hs y =>
      (U_parts F s y).2.2.2.trans (hQ.size s (hsub hs) y).1⟩
  have hzero : SmoothQ T (fun _ _ => 0) := contDiffOn_const
  have hw₁ := hwork P.μ₂ Mμ (Or.inr rfl) hheatμ hsmallμ
    F.w₁ F.R₁ (fun _ _ => 0) (F.w₁ b y₀)
    hF.solves.tame_w₁.1 hF.solves.tame_R₁.1 hzero hw₁bound
    (fun s hs y => by simpa using hF.solves.eq_w₁ s (hsT s hs) y)
    (fun y₁ y₂ => hprim a hTa 3 y₁ y₂) hterm.2.1
    (fun s hs y => (hflux s hs y).2.1)
    (fun s _ y => by simp)
  have hw₂ := hwork P.μ₂ Mμ (Or.inr rfl) hheatμ hsmallμ
    F.w₂ F.R₂ (fun _ _ => 0) (F.w₂ b y₀)
    hF.solves.tame_w₂.1 hF.solves.tame_R₂.1 hzero hw₂bound
    (fun s hs y => by simpa using hF.solves.eq_w₂ s (hsT s hs) y)
    (fun y₁ y₂ => hprim a hTa 4 y₁ y₂) hterm.2.2
    (fun s hs y => (hflux s hs y).2.2)
    (fun s _ y => by simp)
  have hsum : |F.S b y₀| + |F.w₁ b y₀| + |F.w₂ b y₀| ≤
      G * (K / R + L) + 9 * (δ * ε) := by
    dsimp only [G]
    linarith only [hS, hw₁, hw₂]
  have hLsmall : G * L ≤ η / 2 * ε :=
    terminal_small hG₀ hc hα hη hε₀ heps₆
  have hΛ₀ : 0 ≤ Λ := by linarith
  have hscale : K / R = 4 * K * Λ ^ (-(1 / 2) : ℝ) * ε := by
    rw [Real.rpow_neg hΛ₀, ← Real.sqrt_eq_rpow]
    dsimp [R]
    rw [div_div_eq_mul_div]
    ring
  refine hsum.trans ?_
  rw [hscale]
  dsimp only [δ]
  linarith only [hLsmall]

end DiffusionWaves
