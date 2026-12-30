-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepInteractionAuxA

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

/-- The nearest point of a closed interval. -/
noncomputable def steepClamp (a b t : ℝ) : ℝ := max a (min t b)

lemma steep_clamp_cont (a b : ℝ) : Continuous (steepClamp a b) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma steep_clamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : steepClamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma steep_clamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : steepClamp a b t = t := by
  simp only [steepClamp, min_eq_left ht.2, max_eq_right ht.1]

lemma steep_clamp_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (fun z : ℝ × ℝ => f (steepClamp a b z.1) z.2) :=
  hc.comp_continuous
    (((steep_clamp_cont a b).comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨steep_clamp_mem hab z.1, mem_univ _⟩)

/-- Differentiation of an integral over `ℝ` with an integrable majorant of the time derivative. -/
lemma steep_evolution {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (hG : Integrable G volume) (hφ : ∀ t ∈ Icc a b, Integrable (φ t) volume)
    (hd : ∀ t ∈ Icc a b, ∀ y, HasDerivAt (fun s => φ s y) (φ' t y) t)
    (hc : ContinuousOn (Function.uncurry φ') (Icc a b ×ˢ univ))
    (hb : ∀ t ∈ Icc a b, ∀ y, |φ' t y| ≤ G y) :
    ∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume a b ∧
      (∀ t ∈ Icc a b, HasDerivAt ψ (v t) t) ∧
      ∀ t ∈ Icc a b, ψ t = (∫ y, φ t y) ∧ v t = ∫ y, φ' t y := by
  let g : ℝ → ℝ → ℝ := fun t y => φ' (steepClamp a b t) y
  have hgc : Continuous (Function.uncurry g) := steep_clamp_lift hab hc
  have hgb : ∀ t y, |g t y| ≤ G y := fun t y => hb _ (steep_clamp_mem hab t) y
  let v : ℝ → ℝ := fun t => ∫ y, g t y
  have hs : ∀ t, Continuous (g t) := fun t =>
    hgc.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous v := by
    apply continuous_of_dominated (bound := G)
      (fun t => (hs t).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hgb t y) hG
    exact Eventually.of_forall fun y =>
      hgc.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun t => (∫ y, φ a y) + ∫ s in a..t, v s, v,
    hv.intervalIntegrable a b, ?_, ?_⟩
  · intro t _
    exact ((hv.integral_hasStrictDerivAt a t).hasDerivAt).const_add _
  · intro t ht
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    refine ⟨?_, ?_⟩
    · haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a t)) :=
        ⟨by
          rw [Measure.restrict_apply_univ, uIoc_of_le ht.1]
          exact measure_Ioc_lt_top⟩
      have hi : Integrable (Function.uncurry g)
          ((volume.restrict (Set.uIoc a t)).prod volume) := by
        have hm : Integrable (fun z : ℝ × ℝ => G z.2)
            ((volume.restrict (Set.uIoc a t)).prod volume) := by
          have h := hG.comp_snd (volume.restrict (Set.uIoc a t))
          exact h
        refine hm.mono' hgc.aestronglyMeasurable ?_
        exact Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]; exact hgb z.1 z.2
      have hswap := intervalIntegral_integral_swap (μ := volume) hi
      change (∫ y, φ a y) + (∫ s in a..t, ∫ y, g s y) = ∫ y, φ t y
      rw [hswap]
      have he : ∀ y, (∫ s in a..t, g s y) = φ t y - φ a y := by
        intro y
        have hci : Continuous (fun s => g s y) :=
          hgc.comp (continuous_id.prodMk continuous_const)
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φ s y)
          _ (hci.intervalIntegrable a t)
        intro s hst
        rw [uIcc_of_le ht.1] at hst
        have hs' : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
        have h := hd s hs' y
        change HasDerivAt _ (φ' (steepClamp a b s) y) s
        rwa [steep_clamp_eq hs']
      simp only [he]
      rw [integral_sub (hφ t ht) (hφ a ha)]
      ring
    · change (∫ y, φ' (steepClamp a b t) y) = _
      rw [steep_clamp_eq ht]

lemma steep_strip_integrable {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hn : ∀ t ∈ Icc a b, ∀ y, 0 ≤ f t y)
    (hf : ∀ t ∈ Icc a b, Integrable (f t) volume ∧ (∫ y, f t y) ≤ M) :
    Integrable (fun y => ∫ s in a..b, f s y) volume := by
  let g : ℝ → ℝ → ℝ := fun t y => f (steepClamp a b t) y
  have hgc : Continuous (Function.uncurry g) := steep_clamp_lift hab hc
  have hgi : ∀ t, Integrable (g t) volume ∧ (∫ y, g t y) ≤ M :=
    fun t => hf _ (steep_clamp_mem hab t)
  have hgn : ∀ t y, 0 ≤ g t y := fun t y => hn _ (steep_clamp_mem hab t) y
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod volume) := by
    rw [integrable_prod_iff hgc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => (hgi t).1, ?_⟩
    have hsm : StronglyMeasurable (fun t => ∫ y, ‖Function.uncurry g (t, y)‖) :=
      hgc.norm.stronglyMeasurable.integral_prod_right'
    have hM : Integrable (fun _ : ℝ => M) (volume.restrict (Ioc a b)) :=
      integrable_const M
    refine hM.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have he : (∫ y, ‖Function.uncurry g (t, y)‖) = ∫ y, g t y := by
      congr 1
      funext y
      exact Real.norm_of_nonneg (hgn t y)
    rw [he, Real.norm_of_nonneg (integral_nonneg (hgn t))]
    exact (hgi t).2
  have h := hi.integral_prod_right
  refine h.congr (Eventually.of_forall fun y => ?_)
  change (∫ s, g s y ∂(volume.restrict (Ioc a b))) = ∫ s in a..b, f s y
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change f (steepClamp a b s) y = f s y
  rw [steep_clamp_eq ⟨hs.1.le, hs.2⟩]

/-- An integrable majorant in time of the square of a function. -/
lemma steep_envelope {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ → ℝ}
    (hf : SteepL2 a b f) (hf' : SteepL2 a b f')
    (hd : ∀ t ∈ Icc a b, ∀ y, HasDerivAt (fun s => f s y) (f' t y) t) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ t ∈ Icc a b, ∀ y, f t y ^ 2 ≤ G y := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨M', hM'⟩ := hf'.bound
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hc : ContinuousOn (Function.uncurry fun t y => f t y ^ 2 + f' t y ^ 2)
      (Icc a b ×ˢ univ) := (hf.cont.pow 2).add (hf'.cont.pow 2)
  have hi := steep_strip_integrable (M := M + M') hab hc
    (fun t _ y => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t ht => ⟨(hM t ht).1.add (hM' t ht).1, by
      rw [integral_add (hM t ht).1 (hM' t ht).1]
      exact add_le_add (hM t ht).2 (hM' t ht).2⟩)
  refine ⟨fun y => f a y ^ 2 + ∫ s in a..b, (f s y ^ 2 + f' s y ^ 2),
    (hM a ha).1.add hi, ?_⟩
  intro t ht y
  have hslice : ∀ g : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ) →
      ContinuousOn (fun s => g s y) (Icc a b) := fun g hg =>
    hg.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
  have h₁ := hslice f hf.cont
  have h₂ := hslice f' hf'.cont
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hi₁ : IntervalIntegrable (fun s => 2 * (f s y * f' s y)) volume a t :=
    (continuousOn_const.mul ((h₁.mul h₂).mono hsub)).intervalIntegrable
  have hq : ContinuousOn (fun s => f s y ^ 2 + f' s y ^ 2) (Icc a b) :=
    (h₁.pow 2).add (h₂.pow 2)
  have hi₂ : IntervalIntegrable (fun s => f s y ^ 2 + f' s y ^ 2) volume a t :=
    (hq.mono hsub).intervalIntegrable
  have hi₃ : IntervalIntegrable (fun s => f s y ^ 2 + f' s y ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have he : (∫ s in a..t, 2 * (f s y * f' s y)) = f t y ^ 2 - f a y ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f s y ^ 2) _ hi₁
    intro s hs
    have h := (hd s (hsub hs) y).pow 2
    convert h using 1
    norm_num
    ring
  have hle : (∫ s in a..t, 2 * (f s y * f' s y)) ≤
      ∫ s in a..t, (f s y ^ 2 + f' s y ^ 2) :=
    intervalIntegral.integral_mono_on ht.1 hi₁ hi₂ fun s _ => by
      nlinarith only [sq_nonneg (f s y - f' s y)]
  have hle' : (∫ s in a..t, (f s y ^ 2 + f' s y ^ 2)) ≤
      ∫ s in a..b, (f s y ^ 2 + f' s y ^ 2) :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun s => add_nonneg (sq_nonneg _) (sq_nonneg _)) hi₃
  change f t y ^ 2 ≤ f a y ^ 2 + _
  linarith only [he, hle, hle']

/-- Differentiation in a parameter of an integral over a segment. -/
lemma steep_param_deriv {a b r ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {g g' : ℝ → ℝ → ℝ}
    (hg : ∀ s ∈ Icc (r - ε) (r + ε), Continuous (g s))
    (hc : ContinuousOn (Function.uncurry g') (Icc (r - ε) (r + ε) ×ˢ Icc a b))
    (hd : ∀ s ∈ Icc (r - ε) (r + ε), ∀ x, HasDerivAt (fun q => g q x) (g' s x) s) :
    HasDerivAt (fun s => ∫ x in a..b, g s x) (∫ x in a..b, g' r x) r := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hn : Icc (r - ε) (r + ε) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hr : r ∈ Icc (r - ε) (r + ε) := mem_of_mem_nhds hn
  have hsub : Set.uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hcr : ContinuousOn (g' r) (Icc a b) :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hr, hx⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := g') (bound := fun _ => M) hn ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hn] with s hs
    exact (hg s hs).aestronglyMeasurable
  · exact (hg r hr).intervalIntegrable a b
  · exact ((hcr.mono hsub).aestronglyMeasurable measurableSet_uIoc)
  · exact Eventually.of_forall fun x hx s hs => hM (s, x) ⟨hs, hsub hx⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ s hs => hd s hs x

section

variable {σ L : ℝ}

lemma SteepKernel.prim_time (k : SteepKernel σ L) {J : Set ℝ} (hJ : IsOpen J)
    {z z' : ℝ → ℝ → ℝ}
    (hz : ContinuousOn (Function.uncurry z) (J ×ˢ univ))
    (hz' : ContinuousOn (Function.uncurry z') (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ y, HasDerivAt (fun s => z s y) (z' t y) t)
    {t : ℝ} (ht : t ∈ J) (y : ℝ) :
    HasDerivAt (fun s => k.prim (z s) y) (k.prim (z' t) y) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ t ht
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ J := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold SteepKernel.prim
  apply steep_param_deriv (g := fun s x => k.w x * z s (y + x))
    (g' := fun s x => k.w x * z' s (y + x)) k.le (half_pos hε)
  · intro s hs
    have h : Continuous (z s) :=
      hz.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hsub hs, mem_univ x⟩)
    exact k.cont.mul (h.comp (continuous_const.add continuous_id))
  · have h : ContinuousOn (fun q : ℝ × ℝ => z' q.1 (y + q.2))
        (Icc (t - ε / 2) (t + ε / 2) ×ˢ Icc k.a k.b) :=
      hz'.comp (f := fun q : ℝ × ℝ => (q.1, y + q.2)) (by fun_prop)
        (fun q hq => ⟨hsub hq.1, mem_univ _⟩)
    exact ((k.cont.comp continuous_snd).continuousOn).mul h
  · intro s hs x
    exact (hd s (hsub hs) (y + x)).const_mul (k.w x)

lemma SteepKernel.prim_space (k : SteepKernel σ L) {z z' : ℝ → ℝ}
    (hz' : Continuous z') (hd : ∀ y, HasDerivAt z (z' y) y) (y : ℝ) :
    HasDerivAt (k.prim z) (k.prim z' y) y := by
  have hz : Continuous z :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h := steep_param_deriv (g := fun s x => k.w x * z (s + x))
    (g' := fun s x => k.w x * z' (s + x)) (r := y) k.le zero_lt_one
    (fun s _ => k.cont.mul (hz.comp (continuous_const.add continuous_id)))
    ((k.cont.comp continuous_snd).mul
      (hz'.comp (continuous_fst.add continuous_snd))).continuousOn
    (fun s _ x => by
      have h := (hd (s + x)).comp s ((hasDerivAt_id' s).add_const x)
      simpa only [mul_one] using! h.const_mul (k.w x))
  exact h

lemma SteepKernel.prim_cont (k : SteepKernel σ L) {a b : ℝ} (hab : a ≤ b)
    {z : ℝ → ℝ → ℝ}
    (hz : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun t y => k.prim (z t) y) (Icc a b ×ˢ univ) := by
  have hg := steep_clamp_lift hab hz
  have hf : Continuous (Function.uncurry fun (q : ℝ × ℝ) (x : ℝ) =>
      k.w x * z (steepClamp a b q.1) (q.2 + x)) := by
    have h₁ : Continuous (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2 + r.2)) := by fun_prop
    exact (k.cont.comp continuous_snd).mul (hg.comp h₁)
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf k.a k.b
  refine h.continuousOn.congr ?_
  rintro ⟨t, y⟩ ⟨ht, _⟩
  change (∫ x in k.a..k.b, k.w x * z t (y + x)) =
    ∫ x in k.a..k.b, k.w x * z (steepClamp a b t) (y + x)
  rw [steep_clamp_eq ht]

end

end SteepWork

end DiffusionWaves
