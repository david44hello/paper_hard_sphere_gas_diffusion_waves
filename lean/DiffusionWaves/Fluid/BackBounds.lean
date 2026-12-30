-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import DiffusionWaves.Fluid.BackExists

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

/-- The center of the Gaussian that runs backward from `y₀` with the speed `bs`. -/
private noncomputable def backCenter (bs t y₀ s : ℝ) : ℝ :=
  y₀ - bs * (t - s)

/-- The scale `A = 1 + Ds (t - s)` of this Gaussian, whose variance is `2 A`. -/
private noncomputable def backScale (Ds t s : ℝ) : ℝ :=
  1 + Ds * (t - s)

/-- The density of the Fisher information. -/
private noncomputable def backFisher (ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  dy ψ s y ^ 2 / ψ s y

/-- The density of the Fisher information relative to the Gaussian. -/
private noncomputable def backRelative (Ds bs t y₀ : ℝ)
    (ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  (dy ψ s y + (y - backCenter bs t y₀ s) * ψ s y /
    (2 * backScale Ds t s)) ^ 2 / ψ s y

/-- The density of the entropy relative to the Gaussian, without the constant `log (4 π) / 2`. -/
private noncomputable def backEntropy (Ds bs t y₀ : ℝ)
    (ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ψ s y * (Real.log (ψ s y) + Real.log (backScale Ds t s) / 2 +
    (y - backCenter bs t y₀ s) ^ 2 / (4 * backScale Ds t s))

/-- The density of the time derivative of the relative entropy. -/
private noncomputable def backDissipation (Ds bs t y₀ : ℝ)
    (β ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  Ds * backRelative Ds bs t y₀ ψ s y +
    β s y * (dy ψ s y + (y - backCenter bs t y₀ s) * ψ s y /
      (2 * backScale Ds t s))

/-- The mass of an interval. -/
private noncomputable def backWindow (ψ : ℝ → ℝ → ℝ) (s a b : ℝ) : ℝ :=
  ∫ y in a..b, ψ s y

/-- The function `r (2 - r)` that bounds the mass of an interval of the length `r ≤ 1`. -/
private noncomputable def backBarrier (r : ℝ) : ℝ :=
  r * (2 - r)

private lemma backScale_pos {Ds t s : ℝ} (hD : 0 < Ds) (hs : s ≤ t) :
    0 < backScale Ds t s := by
  unfold backScale
  have := mul_nonneg hD.le (sub_nonneg.mpr hs)
  linarith

private lemma backScale_one_le {Ds t s : ℝ} (hD : 0 < Ds) (hs : s ≤ t) :
    1 ≤ backScale Ds t s := by
  unfold backScale
  exact le_add_of_nonneg_right (mul_nonneg hD.le (sub_nonneg.mpr hs))

private lemma back_slice {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (h : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) :
    ContDiff ℝ (⊤ : ℕ∞) (ψ s) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (s, y)) :=
    contDiff_const.prodMk contDiff_id
  have hm : MapsTo (fun y : ℝ => (s, y)) univ (Icc T t ×ˢ (univ : Set ℝ)) :=
    fun _ _ => ⟨hs, mem_univ _⟩
  exact contDiffOn_univ.mp (h.smooth.comp hp.contDiffOn hm)

private lemma back_slice_deriv {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (h : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    HasDerivAt (ψ s) (dy ψ s y) y := by
  exact ((back_slice h hs).differentiable (by simp) y).hasDerivAt

private lemma back_slice_dy_continuous {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) : Continuous (dy ψ s) := by
  exact (back_slice h hs).continuous_deriv (by simp)

private lemma back_slice_fisher_continuous {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) : Continuous (backFisher ψ s) := by
  exact ((back_slice_dy_continuous h hs).pow 2).div
    (back_slice h hs).continuous (fun y => (h.pos s hs y).ne')

private lemma back_slice_relative_continuous {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) :
    Continuous (backRelative Ds bs t y₀ ψ s) := by
  have hp := (back_slice h hs).continuous
  have hd := back_slice_dy_continuous h hs
  unfold backRelative
  exact ((hd.add (((continuous_id.sub continuous_const).mul hp).div_const _)).pow 2).div
    hp (fun y => (h.pos s hs y).ne')

private lemma back_heat_le_one (y₀ y : ℝ) : heatOne y₀ y ≤ 1 := by
  have hp : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : (4 * Real.pi) ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num)
  have he : Real.exp (-(y - y₀) ^ 2 / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (y - y₀)]
  unfold heatOne
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (by simpa using he)

private lemma back_barrier_ge {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ≤ backBarrier r := by
  unfold backBarrier
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]

private lemma back_window_le_length {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s a b : ℝ} (hs : s ∈ Icc T t) (hab : a ≤ b)
    (hp : ∀ y ∈ Icc a b, ψ s y ≤ 1) :
    backWindow ψ s a b ≤ b - a := by
  have hi : IntervalIntegrable (ψ s) volume a b :=
    (back_slice h hs).continuous.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hab hi hj hp
  simpa [backWindow] using hm

private lemma back_window_le_mass {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s a b : ℝ} (hs : s ∈ Icc T t) (hab : a ≤ b) :
    backWindow ψ s a b ≤ 1 := by
  unfold backWindow
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_le_integral (h.mass s hs).1
    (Eventually.of_forall fun y => (h.pos s hs y).le)).trans (h.mass s hs).2.le

private lemma back_strip_extend {T t : ℝ} (ht : T ≤ t)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) :
    ∃ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) ∧
      ∀ s ∈ Icc T t, g s = f s := by
  let u := fun s : ℝ => max T (min t s)
  have hu : Continuous u := by unfold u; fun_prop
  have hum : ∀ s, u s ∈ Icc T t := fun s =>
    ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hc : Continuous (fun p : ℝ × ℝ => (u p.1, p.2)) :=
    (hu.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun p : ℝ × ℝ => (u p.1, p.2)) univ
      (Icc T t ×ˢ (univ : Set ℝ)) := fun p _ => ⟨hum _, mem_univ _⟩
  refine ⟨fun s => f (u s), continuousOn_univ.mp
    (hf.comp hc.continuousOn hm), ?_⟩
  intro s hs
  have he : u s = s :=
    (congrArg (max T) (min_eq_right hs.2)).trans (max_eq_right hs.1)
  exact congrArg f he

private lemma back_strip_slice {T t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc T t) : Continuous (f s) := by
  have hm : MapsTo (fun y : ℝ => (s, y)) univ
      (Icc T t ×ˢ (univ : Set ℝ)) := fun _ _ => ⟨hs, mem_univ _⟩
  exact continuousOn_univ.mp (hf.comp
    (continuous_const.prodMk continuous_id).continuousOn hm)

private lemma back_strip_gradient {T t : ℝ} (ht : T < t)
    {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Icc T t ×ˢ univ)) :
    ContinuousOn (Function.uncurry (dy f)) (Icc T t ×ˢ univ) ∧
    ∃ w : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry w) (Icc T t ×ˢ univ) ∧
      ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (fun u => f u y) (w s y) s := by
  let K := Icc T t ×ˢ (univ : Set ℝ)
  let G := fderivWithin ℝ (Function.uncurry f) K
  have hu : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have hc : ContinuousOn G K := by
    unfold G
    apply hf.continuousOn_fderivWithin
    all_goals first | exact hu | simp
  have hd : ∀ p ∈ K, HasFDerivWithinAt (Function.uncurry f) (G p) K p :=
    fun p hp => (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt
  constructor
  · have hg : ContinuousOn (fun p => G p (0, 1)) K :=
      hc.clm_apply continuousOn_const
    apply hg.congr
    rintro ⟨s, y⟩ hp
    have hm : MapsTo (fun z : ℝ => (s, z)) univ K :=
      fun _ _ => ⟨hp.1, mem_univ _⟩
    have hi : HasDerivAt (fun z : ℝ => (s, z)) (0, 1) y :=
      (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
    have hh := (hasFDerivWithinAt_univ.mp
      ((hd (s, y) hp).comp y hi.hasFDerivAt.hasFDerivWithinAt hm)).hasDerivAt
    simpa [Function.comp_def, Function.uncurry, dy] using hh.deriv
  · refine ⟨fun s y => G (s, y) (1, 0), hc.clm_apply continuousOn_const, ?_⟩
    intro s hs y
    have hm : MapsTo (fun z : ℝ => (z, y)) (Icc T t) K :=
      fun _ hz => ⟨hz, mem_univ _⟩
    have hi : HasDerivAt (fun z : ℝ => (z, y)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
    have hp : (s, y) ∈ K := ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
    have hh := (((hd (s, y) hp).comp s hi.hasFDerivAt.hasFDerivWithinAt hm).hasFDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
    simpa [Function.comp_def, Function.uncurry] using hh

private lemma back_strip_window_continuous {T t : ℝ} (ht : T ≤ t)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => backWindow f p.1 p.2.1 p.2.2)
      (Icc T t ×ˢ univ) := by
  obtain ⟨g, hg, he⟩ := back_strip_extend ht hf
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => ∫ y in p.2.1..p.2.2, g p.1 y) := by
    have hg' : Continuous (Function.uncurry
        (fun p : ℝ × ℝ × ℝ => g p.1)) :=
      hg.comp (continuous_fst.fst.prodMk continuous_snd)
    have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hg' continuous_snd.snd
    have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hg' continuous_snd.fst
    refine (h₁.sub h₂).congr fun p => ?_
    have hs : Continuous (g p.1) := hg.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_interval_sub_left
      (hs.intervalIntegrable _ _) (hs.intervalIntegrable _ _)
  apply hc.continuousOn.congr
  intro p hp
  change (∫ y in p.2.1..p.2.2, f p.1 y) = ∫ y in p.2.1..p.2.2, g p.1 y
  rw [he _ hp.1]

private lemma back_strip_box_continuous {T t a b : ℝ} (ht : T ≤ t) (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) :
    ContinuousOn (fun s => ∫ y in Icc a b, f s y) (Icc T t) := by
  have hm : MapsTo (fun s : ℝ => (s, a, b)) (Icc T t)
      (Icc T t ×ˢ (univ : Set (ℝ × ℝ))) := fun _ hs => ⟨hs, mem_univ _⟩
  have hc := (back_strip_window_continuous ht hf).comp
    (continuous_id.prodMk continuous_const).continuousOn hm
  apply hc.congr
  intro s _
  change (∫ y in Icc a b, f s y) = ∫ y in a..b, f s y
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma back_strip_box_deriv {T t a b : ℝ} {f w : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc T t ×ˢ univ))
    (hd : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (fun u => f u y) (w s y) s)
    {s : ℝ} (hs : s ∈ Ioo T t) :
    HasDerivAt (fun u => ∫ y in Icc a b, f u y)
      (∫ y in Icc a b, w s y) s := by
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  have hsub : Icc T t ×ˢ Icc a b ⊆ Icc T t ×ˢ (univ : Set ℝ) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hw.mono hsub)
  let μ := volume.restrict (Icc a b)
  have hm : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (f u) μ := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact (back_strip_slice hf hu).aestronglyMeasurable
  have hi : Integrable (f s) μ := (back_strip_slice hf hs').integrableOn_Icc
  have hm' : AEStronglyMeasurable (w s) μ :=
    (back_strip_slice hw hs').aestronglyMeasurable
  have hb : ∀ᵐ y ∂μ, ∀ u ∈ Ioo T t, ‖w u y‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    intro u hu
    exact hC (u, y) ⟨⟨hu.1.le, hu.2.le⟩, hy⟩
  have hci : Integrable (fun _ : ℝ => C) μ :=
    integrableOn_const measure_Icc_lt_top.ne
  have hd' : ∀ᵐ y ∂μ, ∀ u ∈ Ioo T t, HasDerivAt (fun z => f z y) (w u y) u :=
    Eventually.of_forall fun y u hu => hd u hu y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hs.1 hs.2) hm hi hm' hb hci hd').2

private lemma back_slice_second {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    HasDerivAt (dy ψ s) ((dy^[2] ψ) s y) y := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (deriv (ψ s)) :=
    (contDiff_infty_iff_deriv.mp (back_slice h hs)).2
  exact (hc.differentiable (by simp) y).hasDerivAt

/-- The flux of the mass: `∂_s ψ = -∂_y` of it. -/
private noncomputable def backFlow (Ds bs : ℝ) (β ψ : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  (bs + β s y) * ψ s y + Ds * dy ψ s y

private lemma back_flow_deriv {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ}
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (backFlow Ds bs β ψ s) (-dt ψ s y) y := by
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  have hm : MapsTo (fun z : ℝ => (s, z)) univ (Icc T t ×ˢ (univ : Set ℝ)) :=
    fun _ _ => ⟨hs', mem_univ _⟩
  have hc : ContDiff ℝ (⊤ : ℕ∞) (β s) :=
    contDiffOn_univ.mp (hβ.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hm)
  have hp : DifferentiableAt ℝ (fun z => (bs + β s z) * ψ s z) y :=
    (differentiableAt_const bs |>.add (hc.differentiable (by simp) y)).mul
      (back_slice_deriv h hs' y).differentiableAt
  have he : -dt ψ s y =
      deriv (fun z => (bs + β s z) * ψ s z) y + Ds * (dy^[2] ψ) s y := by
    have hh := h.eq s hs y
    have hy : dy (fun s' x => (bs + β s' x) * ψ s' x) s y =
        deriv (fun z => (bs + β s z) * ψ s z) y := rfl
    rw [hy] at hh
    linarith
  rw [he]
  exact hp.hasDerivAt.add ((back_slice_second h hs' y).const_mul Ds)

private lemma back_window_regular {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hT : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => backWindow ψ p.1 p.2.1 p.2.2)
      (Icc T t ×ˢ univ) ∧
    ∀ s ∈ Ioo T t, ∀ a b : ℝ, a ≤ b →
      HasDerivAt (fun u => backWindow ψ u a b)
        (((bs + β s a) * ψ s a + Ds * dy ψ s a) -
          ((bs + β s b) * ψ s b + Ds * dy ψ s b)) s := by
  refine ⟨back_strip_window_continuous hT.le h.smooth.continuousOn, ?_⟩
  obtain ⟨_, w, hw, hd⟩ := back_strip_gradient hT h.smooth
  intro s hs a b hab
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  have hder := back_strip_box_deriv (a := a) (b := b)
    h.smooth.continuousOn hw hd hs
  have hfun : (fun u => backWindow ψ u a b) =
      (fun u => ∫ y in Icc a b, ψ u y) := by
    funext u
    unfold backWindow
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  have hfd : ∀ y, HasDerivAt (fun z => -backFlow Ds bs β ψ s z) (w s y) y := by
    intro y
    have he : dt ψ s y = w s y := (hd s hs y).deriv
    have hn := (back_flow_deriv hβ h hs y).fun_neg
    rwa [neg_neg, he] at hn
  have hi : (∫ y in Icc a b, w s y) =
      backFlow Ds bs β ψ s a - backFlow Ds bs β ψ s b := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hfd y) ((back_strip_slice hw hs').intervalIntegrable _ _)]
    ring
  rw [hfun]
  rw [hi] at hder
  exact hder

private lemma back_window_left {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) (a b : ℝ) :
    HasDerivAt (fun x => backWindow ψ s x b - backBarrier (b - x))
      (-ψ s a + (2 - 2 * (b - a))) a := by
  have hc := (back_slice h hs).continuous
  have hw : HasDerivAt (fun x => backWindow ψ s x b) (-ψ s a) a := by
    exact intervalIntegral.integral_hasDerivAt_left
      (hc.intervalIntegrable a b) hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
  have hr := (hasDerivAt_id' a).const_sub b
  have hb := hr.mul (hr.const_sub 2)
  unfold backBarrier
  convert hw.sub hb using 1 <;> ring

private lemma back_window_right {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) (a b : ℝ) :
    HasDerivAt (fun x => backWindow ψ s a x - backBarrier (x - a))
      (ψ s b - (2 - 2 * (b - a))) b := by
  have hc := (back_slice h hs).continuous
  have hw : HasDerivAt (fun x => backWindow ψ s a x) (ψ s b) b := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable a b) hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
  have hr := (hasDerivAt_id' b).sub_const a
  have hb := hr.mul (hr.const_sub 2)
  unfold backBarrier
  convert hw.sub hb using 1 <;> ring

private lemma back_positive_right {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have hsub : Ioi x ⊆ {x}ᶜ := by
    intro y hy
    exact ne_of_gt hy
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono x hsub)
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hyx
  have hxy : x < y := hyx
  rw [slope_def_field] at hy
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hy)

private lemma back_second_nonpos {f g : ℝ → ℝ} {x d : ℝ}
    (hm : IsLocalMax f x) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : HasDerivAt g d x) : d ≤ 0 := by
  have hz : g x = 0 := hm.hasDerivAt_eq_zero (hf x)
  by_contra! hd
  have hpos := back_positive_right hg hd
  rw [hz] at hpos
  have hall : ∀ᶠ y in 𝓝 x, f y ≤ f x ∧ (x < y → 0 < g y) := by
    exact hm.and (eventually_nhdsWithin_iff.mp hpos)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hall
  let b := x + ε / 2
  have hxb : x < b := by dsimp [b]; linarith
  have hb : dist b x < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxb)]
    dsimp [b]
    linarith
  have hcont : ContinuousOn f (Icc x b) :=
    (continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt).continuousOn
  obtain ⟨z, hz', hsg⟩ :=
    exists_hasDerivAt_eq_slope f g hxb hcont (fun z _ => hf z)
  have hzdist : dist z x < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz'.1)]
    have := hz'.2
    dsimp [b] at this
    linarith
  have hgz := (he hzdist).2 hz'.1
  rw [hsg] at hgz
  have hfb := (he hb).1
  exact (not_lt_of_ge hfb)
    (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxb)).mp hgz))

/-- At a maximum of the excess in both ends of the interval the mass does not decrease in time. -/
private lemma back_window_flux_nonneg {Ds bs T t y₀ κ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds)
    (hκ : κ ≤ Ds)
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ)
    (h : BackDensity Ds bs T t y₀ β ψ)
    {s a b : ℝ} (hs : s ∈ Icc T t) (hab : a ≤ b)
    (hl : IsLocalMax (fun x => backWindow ψ s x b - backBarrier (b - x)) a)
    (hr : IsLocalMax (fun x => backWindow ψ s a x - backBarrier (x - a)) b) :
    0 ≤ ((bs + β s a) * ψ s a + Ds * dy ψ s a) -
      ((bs + β s b) * ψ s b + Ds * dy ψ s b) := by
  have ha := hl.hasDerivAt_eq_zero (back_window_left h hs a b)
  have hb' := hr.hasDerivAt_eq_zero (back_window_right h hs a b)
  have hpa : ψ s a = 2 - 2 * (b - a) := by linarith
  have hpb : ψ s b = ψ s a := by linarith
  have hpa' : ψ s a ≤ 2 := by linarith
  have hda : -dy ψ s a + 2 ≤ 0 := by
    apply back_second_nonpos hl (fun x => back_window_left h hs x b)
    have hd := (back_slice_deriv h hs a).neg
    have hx := (((hasDerivAt_id' a).const_sub b).const_mul 2).const_sub 2
    convert hd.add hx using 1 <;> ring
  have hdb : dy ψ s b + 2 ≤ 0 := by
    apply back_second_nonpos hr (fun x => back_window_right h hs a x)
    have hx := (((hasDerivAt_id' b).sub_const a).const_mul 2).const_sub 2
    convert (back_slice_deriv h hs b).sub hx using 1 <;> ring
  have hba := (abs_le.mp (hb s hs a)).1
  have hbb := (abs_le.mp (hb s hs b)).2
  have hdiff : -(2 * Ds) ≤ β s a - β s b := by linarith
  have hm := mul_le_mul_of_nonneg_right hdiff (h.pos s hs a).le
  have hm' := mul_le_mul_of_nonneg_left hpa' hD.le
  have hd' := mul_le_mul_of_nonneg_left
    (show 4 ≤ dy ψ s a - dy ψ s b by linarith) hD.le
  rw [hpb]
  nlinarith

private lemma back_tail {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ∃ R : ℝ, 1 < R ∧ ∀ s ∈ Icc T t, ∀ y, R - 1 ≤ |y| → ψ s y ≤ 1 := by
  obtain ⟨B, hB⟩ := h.decay
  refine ⟨|B| + 2, by linarith [abs_nonneg B], ?_⟩
  intro s hs y hy
  have hp : ψ s y ≤ B * Real.exp (-|y|) := by
    linarith [hB s hs y, abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
  have he : B ≤ Real.exp |y| := by
    linarith [le_abs_self B, Real.add_one_le_exp |y|]
  calc
    ψ s y ≤ B * Real.exp (-|y|) := hp
    _ ≤ Real.exp |y| * Real.exp (-|y|) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private noncomputable def backWindowSet (T t R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc T t ∧ p.2.1 ∈ Icc (-R) R ∧
    p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 + 1}

private lemma back_window_compact (T t R : ℝ) :
    IsCompact (backWindowSet T t R) := by
  have hc : IsClosed (backWindowSet T t R) := by
    unfold backWindowSet
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd.fst).inter
        ((isClosed_le continuous_snd.fst continuous_snd.snd).inter
          (isClosed_le continuous_snd.snd
            (continuous_snd.fst.add continuous_const))))
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Icc T t ×ˢ (Icc (-R) R ×ˢ Icc (-R) (R + 1)))).of_isClosed_subset hc
  rintro ⟨s, a, b⟩ ⟨hs, ha, hab, hab'⟩
  exact ⟨hs, ha, ha.1.trans hab, hab'.trans (add_le_add_left ha.2 _)⟩

/-- The excess of the mass of an interval over the barrier, with a weight that is zero at the time `T`. -/
private noncomputable def backWindowExcess (T : ℝ) (ψ : ℝ → ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - T) * (backWindow ψ p.1 p.2.1 p.2.2 - backBarrier (p.2.2 - p.2.1))

private lemma back_window_excess_boundary {Ds bs T t y₀ R : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    (htail : ∀ s ∈ Icc T t, ∀ y, R - 1 ≤ |y| → ψ s y ≤ 1)
    {s a b : ℝ} (hp : (s, a, b) ∈ backWindowSet T t R)
    (hex : 0 < backWindowExcess T ψ (s, a, b)) :
    s ∈ Ioo T t ∧ a ∈ Ioo (-R) R ∧ a < b ∧ b < a + 1 := by
  obtain ⟨hs, ha, hab, hab'⟩ := hp
  change s ∈ Icc T t at hs
  change a ∈ Icc (-R) R at ha
  change a ≤ b at hab
  change b ≤ a + 1 at hab'
  change 0 < (s - T) * (backWindow ψ s a b - backBarrier (b - a)) at hex
  have hst : T < s := by
    by_contra! hx
    have heq := le_antisymm hx hs.1
    rw [heq] at hex
    simp at hex
  have hw : backBarrier (b - a) < backWindow ψ s a b :=
    sub_pos.mp (pos_of_mul_pos_right hex (sub_nonneg.mpr hs.1))
  have hlen := back_barrier_ge (sub_nonneg.mpr hab) (show b - a ≤ 1 by linarith)
  have hnot : ¬ ∀ y ∈ Icc a b, ψ s y ≤ 1 := by
    intro hle
    exact (not_le_of_gt hw) ((back_window_le_length h hs hab hle).trans hlen)
  have hst' : s < t := by
    by_contra! hx
    have heq := le_antisymm hs.2 hx
    apply hnot
    intro y _
    rw [heq, h.final]
    exact back_heat_le_one _ _
  have ha' : -R < a := by
    by_contra! hx
    apply hnot
    intro y hy
    apply htail s hs
    linarith [neg_le_abs y, hy.2]
  have ha'' : a < R := by
    by_contra! hx
    apply hnot
    intro y hy
    apply htail s hs
    linarith [le_abs_self y, hy.1]
  have hab₁ : a < b := by
    by_contra! hx
    have heq := le_antisymm hab hx
    rw [heq] at hw
    simp [backWindow, backBarrier] at hw
  have hab₂ : b < a + 1 := by
    by_contra! hx
    have heq : b - a = 1 := by linarith
    have hm := back_window_le_mass h hs hab
    rw [heq] at hw
    norm_num [backBarrier] at hw
    linarith
  exact ⟨⟨hst, hst'⟩, ⟨ha', ha''⟩, hab₁, hab₂⟩

set_option maxHeartbeats 800000 in
/-- The mass of an interval of the length `r ≤ 1` is at most `r (2 - r)`, by the maximum principle. -/
private lemma back_window_comparison {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ∀ s ∈ Ioc T t, ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
      backWindow ψ s a b ≤ backBarrier (b - a) := by
  obtain ⟨R, hR, htail⟩ := back_tail h
  obtain ⟨hc, hd⟩ := back_window_regular hT hβ h
  have hsub : backWindowSet T t R ⊆ Icc T t ×ˢ (univ : Set (ℝ × ℝ)) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  have hec : ContinuousOn (backWindowExcess T ψ) (backWindowSet T t R) := by
    have hc' := hc.mono hsub
    unfold backWindowExcess backBarrier
    exact (continuous_fst.sub continuous_const).continuousOn.mul
      (hc'.sub (by fun_prop))
  intro s hs a b hab hab'
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2⟩
  by_contra! hbad
  have ha : a ∈ Icc (-R) R := by
    by_contra hn
    have hsmall : ∀ y ∈ Icc a b, ψ s y ≤ 1 := by
      intro y hy
      apply htail s hs'
      by_cases hx : -R ≤ a
      · have hx' : R < a := lt_of_not_ge (fun hh => hn ⟨hx, hh⟩)
        linarith [le_abs_self y, hy.1]
      · have hx' : a < -R := lt_of_not_ge hx
        linarith [neg_le_abs y, hy.2]
    have hl := back_window_le_length h hs' hab hsmall
    exact (not_le_of_gt hbad) (hl.trans
      (back_barrier_ge (sub_nonneg.mpr hab) (by linarith)))
  have hp : (s, a, b) ∈ backWindowSet T t R := ⟨hs', ha, hab, hab'⟩
  have hp' : 0 < backWindowExcess T ψ (s, a, b) :=
    mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hbad)
  obtain ⟨⟨u, l, r⟩, hq, hmax⟩ :=
    (back_window_compact T t R).exists_isMaxOn ⟨_, hp⟩ hec
  have hq' : 0 < backWindowExcess T ψ (u, l, r) :=
    hp'.trans_le (hmax hp)
  obtain ⟨hu, hl, hlr, hlr'⟩ := back_window_excess_boundary h htail hq hq'
  have hu' : u ∈ Icc T t := ⟨hu.1.le, hu.2.le⟩
  have hl' : l ∈ Icc (-R) R := ⟨hl.1.le, hl.2.le⟩
  have hut : 0 < u - T := sub_pos.mpr hu.1
  have hleft : IsLocalMax
      (fun x => backWindow ψ u x r - backBarrier (r - x)) l := by
    filter_upwards [Ioo_mem_nhds hl.1 hl.2, Ioo_mem_nhds
      (show r - 1 < l by linarith) hlr] with x hx hx'
    have hxq : (u, x, r) ∈ backWindowSet T t R :=
      ⟨hu', ⟨hx.1.le, hx.2.le⟩, hx'.2.le, by
        change r ≤ x + 1
        linarith [hx'.1]⟩
    exact le_of_mul_le_mul_left (hmax hxq) hut
  have hright : IsLocalMax
      (fun x => backWindow ψ u l x - backBarrier (x - l)) r := by
    filter_upwards [Ioo_mem_nhds hlr hlr'] with x hx
    have hxq : (u, l, x) ∈ backWindowSet T t R :=
      ⟨hu', hl', hx.1.le, hx.2.le⟩
    exact le_of_mul_le_mul_left (hmax hxq) hut
  have htime : IsLocalMax
      (fun x => (x - T) * (backWindow ψ x l r - backBarrier (r - l))) u := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    exact hmax (show (x, l, r) ∈ backWindowSet T t R from
      ⟨⟨hx.1.le, hx.2.le⟩, hl', hlr.le, hlr'.le⟩)
  have hflux := back_window_flux_nonneg hD le_rfl hb h hu' hlr.le hleft hright
  have hzero := htime.hasDerivAt_eq_zero
    (((hasDerivAt_id' u).sub_const T).mul ((hd u hu l r hlr.le).sub_const
      (backBarrier (r - l))))
  change 0 < (u - T) * (backWindow ψ u l r - backBarrier (r - l)) at hq'
  have hpos := pos_of_mul_pos_right hq' hut.le
  have hnonneg := mul_nonneg hut.le hflux
  linarith

/-- So `ψ ≤ 2`. -/
private lemma back_uniform_bound {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ 2 := by
  have hw := back_window_comparison hD hT hβ hb h
  have hu : ∀ s ∈ Ioc T t, ∀ y, ψ s y ≤ 2 := by
    intro s hs y
    have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2⟩
    by_contra! hbad
    have hd := back_window_right h hs' y y
    have hpos := back_positive_right hd (by linarith)
    have hh : ∀ᶠ z in 𝓝[>] y, z ≤ y + 1 :=
      (eventually_le_nhds (show y < y + 1 by linarith)).filter_mono
        nhdsWithin_le_nhds
    have hy : ∀ᶠ z in 𝓝[>] y, y < z := self_mem_nhdsWithin
    obtain ⟨z, hz, hyz, hz'⟩ := (hpos.and (hy.and hh)).exists
    have hw' := hw s hs y z (le_of_lt hyz) hz'
    have heq : backWindow ψ s y y - backBarrier (y - y) = 0 := by
      simp [backWindow, backBarrier]
    rw [heq] at hz
    exact (not_lt_of_ge (sub_nonpos.mpr hw')) hz
  intro s hs y
  rcases hs.1.eq_or_lt with he | he
  · subst s
    have hp : ContinuousOn (fun u : ℝ => (u, y)) (Icc T t) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hm : MapsTo (fun u : ℝ => (u, y)) (Icc T t)
        (Icc T t ×ˢ (univ : Set ℝ)) := fun _ hx => ⟨hx, mem_univ _⟩
    have hc : ContinuousOn (fun u => ψ u y) (Icc T t) :=
      h.smooth.continuousOn.comp hp hm
    have hn : Icc T t ∈ 𝓝[>] T :=
      mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self
    have ht : Tendsto (fun u => ψ u y) (𝓝[>] T) (𝓝 (ψ T y)) :=
      (hc T ⟨le_rfl, hT.le⟩).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr hn))
    apply le_of_tendsto ht
    filter_upwards [Ioc_mem_nhdsGT hT] with u hu'
    exact hu u hu' y
  · exact hu s ⟨he, hs.2⟩ y

private lemma back_relative_algebra {p q x A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    q ^ 2 / p + (p + x * q) / A ≤
      (q + x * p / (2 * A)) ^ 2 / p + p / A := by
  have hh : 0 ≤ x ^ 2 * p / (4 * A ^ 2) := by positivity
  have he :
      (q + x * p / (2 * A)) ^ 2 / p + p / A =
        q ^ 2 / p + (p + x * q) / A + x ^ 2 * p / (4 * A ^ 2) := by
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right hh

private lemma back_dissipation_algebra {D p q b : ℝ} (hD : 0 < D) (hp : 0 < p) :
    D / 2 * (q ^ 2 / p) ≤ D * (q ^ 2 / p) + b * q + p * b ^ 2 / (2 * D) := by
  have hh : 0 ≤ (D * q + b * p) ^ 2 / (2 * D * p) := by positivity
  have he :
      D * (q ^ 2 / p) + b * q + p * b ^ 2 / (2 * D) =
        D / 2 * (q ^ 2 / p) + (D * q + b * p) ^ 2 / (2 * D * p) := by
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right hh

private lemma back_dissipation_pointwise {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    Ds / 2 * backRelative Ds bs t y₀ ψ s y ≤
      backDissipation Ds bs t y₀ β ψ s y + ψ s y * β s y ^ 2 / (2 * Ds) := by
  exact back_dissipation_algebra hD (h.pos s hs y)

private lemma back_fisher_pointwise {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    backFisher ψ s y +
        (ψ s y + (y - backCenter bs t y₀ s) * dy ψ s y) / backScale Ds t s ≤
      backRelative Ds bs t y₀ ψ s y + ψ s y / backScale Ds t s := by
  exact back_relative_algebra (h.pos s hs y) (backScale_pos hD hs.2)

private lemma back_entropy_lower_pointwise {p A x : ℝ} (hp : 0 < p) (hA : 0 < A) :
    -(Real.exp (-(x ^ 2 / (4 * A))) / Real.sqrt A) ≤
      p * (Real.log p + Real.log A / 2 + x ^ 2 / (4 * A)) := by
  let z := Real.log p + Real.log A / 2 + x ^ 2 / (4 * A)
  have he : p * Real.exp (-z) =
      Real.exp (-(x ^ 2 / (4 * A))) / Real.sqrt A := by
    have hz : -z = -(x ^ 2 / (4 * A)) - Real.log A / 2 - Real.log p := by
      dsimp [z]
      ring
    rw [hz, Real.exp_sub, Real.exp_sub, Real.exp_log hp,
      Real.exp_half, Real.exp_log hA]
    field_simp
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) hp.le
  change -(Real.exp (-(x ^ 2 / (4 * A))) / Real.sqrt A) ≤ p * z
  rw [← he]
  nlinarith

private lemma back_entropy_final {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hT : T < t)
    (h : BackDensity Ds bs T t y₀ β ψ) (y : ℝ) :
    backEntropy Ds bs t y₀ ψ t y ≤ 0 := by
  have hpt := h.pos t ⟨hT.le, le_rfl⟩ y
  have hp : ψ t y ≤ Real.exp (-(y - y₀) ^ 2 / 4) := by
    rw [h.final]
    unfold heatOne
    have hc : (4 * Real.pi) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(y - y₀) ^ 2 / 4)).le
  have hl := Real.log_le_log hpt hp
  rw [Real.log_exp] at hl
  unfold backEntropy backScale backCenter
  apply mul_nonpos_of_nonneg_of_nonpos hpt.le
  simp only [sub_self, mul_zero, add_zero, sub_zero, Real.log_one, zero_div, mul_one]
  linarith

private lemma back_entropy_integrableOn {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) (a b : ℝ) :
    IntegrableOn (backEntropy Ds bs t y₀ ψ s) (Icc a b) := by
  have hc := (back_slice h hs).continuous
  have hl := hc.log (fun y => (h.pos s hs y).ne')
  have he : Continuous (backEntropy Ds bs t y₀ ψ s) := by
    unfold backEntropy
    exact hc.mul ((hl.add continuous_const).add
      (((continuous_id.sub continuous_const).pow 2).div_const _))
  exact he.integrableOn_Icc

private lemma back_entropy_initial {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (h : BackDensity Ds bs T t y₀ β ψ) (a b : ℝ) :
    -Real.sqrt (4 * Real.pi) ≤
      ∫ y in Icc a b, backEntropy Ds bs t y₀ ψ T y := by
  let A := backScale Ds t T
  let c := backCenter bs t y₀ T
  let g := fun y : ℝ => Real.exp (-((y - c) ^ 2 / (4 * A))) / Real.sqrt A
  have hA : 0 < A := backScale_pos hD hT.le
  have hgauss : (∫ y, g y) = Real.sqrt (4 * Real.pi) := by
    have hg : (∫ y : ℝ, Real.exp (-((y - c) ^ 2 / (4 * A)))) =
        Real.sqrt (Real.pi / (1 / (4 * A))) := by
      calc
        _ = ∫ y : ℝ, Real.exp (-(1 / (4 * A)) * (y - c) ^ 2) := by
          apply integral_congr_ae
          filter_upwards with y
          congr 1
          ring
        _ = ∫ y : ℝ, Real.exp (-(1 / (4 * A)) * y ^ 2) := by
          exact integral_sub_right_eq_self
            (fun y : ℝ => Real.exp (-(1 / (4 * A)) * y ^ 2)) c
        _ = _ := integral_gaussian _
    unfold g
    rw [integral_div, hg]
    have he : Real.pi / (1 / (4 * A)) = 4 * Real.pi * A := by
      field_simp
    rw [he, Real.sqrt_mul (by positivity)]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hA).ne'
  have hgi : Integrable g := by
    by_contra hn
    have hz := integral_undef hn
    rw [hgauss] at hz
    exact (show 0 < Real.sqrt (4 * Real.pi) by positivity).ne' hz
  have hgn : ∀ y, 0 ≤ g y := by
    intro y
    dsimp [g]
    positivity
  have hg' : (∫ y in Icc a b, g y) ≤ Real.sqrt (4 * Real.pi) := by
    rw [← hgauss]
    exact setIntegral_le_integral hgi (Eventually.of_forall hgn)
  have hs : T ∈ Icc T t := ⟨le_rfl, hT.le⟩
  have hle : (∫ y in Icc a b, -g y) ≤
      ∫ y in Icc a b, backEntropy Ds bs t y₀ ψ T y := by
    apply integral_mono (hgi.integrableOn.neg) (back_entropy_integrableOn h hs a b)
    intro y
    exact back_entropy_lower_pointwise (h.pos T hs y) hA
  rw [integral_neg] at hle
  linarith

/-- Minus the logarithm of the Gaussian, without the constant. -/
private noncomputable def backPotential (Ds bs t y₀ s y : ℝ) : ℝ :=
  Real.log (backScale Ds t s) / 2 +
    (y - backCenter bs t y₀ s) ^ 2 / (4 * backScale Ds t s)

/-- The flux of the relative entropy. -/
private noncomputable def backFlux (Ds bs t y₀ : ℝ)
    (β ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  backFlow Ds bs β ψ s y *
      (1 + Real.log (ψ s y) + backPotential Ds bs t y₀ s y) -
    bs * ψ s y + Ds * ((y - backCenter bs t y₀ s) * ψ s y) /
      (2 * backScale Ds t s)

/-- The time derivative of the density of the relative entropy. -/
private noncomputable def backRate (Ds bs t y₀ : ℝ)
    (ψ w : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  w s y * (1 + Real.log (ψ s y) + backPotential Ds bs t y₀ s y) +
    ψ s y * (-(Ds / (2 * backScale Ds t s)) -
      bs * (y - backCenter bs t y₀ s) / (2 * backScale Ds t s) +
      Ds * (y - backCenter bs t y₀ s) ^ 2 / (4 * backScale Ds t s ^ 2))

private lemma back_potential_time {Ds bs t y₀ s y : ℝ}
    (hD : 0 < Ds) (hs : s ≤ t) :
    HasDerivAt (fun u => backPotential Ds bs t y₀ u y)
      (-(Ds / (2 * backScale Ds t s)) -
        bs * (y - backCenter bs t y₀ s) / (2 * backScale Ds t s) +
        Ds * (y - backCenter bs t y₀ s) ^ 2 / (4 * backScale Ds t s ^ 2)) s := by
  have hA := backScale_pos hD hs
  have ha : HasDerivAt (backScale Ds t) (-Ds) s := by
    unfold backScale
    convert (((hasDerivAt_id' s).const_sub t).const_mul Ds).const_add 1 using 1 <;> ring
  have hx : HasDerivAt (fun u => y - backCenter bs t y₀ u) (-bs) s := by
    unfold backCenter
    convert ((((hasDerivAt_id' s).const_sub t).const_mul bs).const_sub y₀).const_sub y
      using 1 <;> ring
  have hx2 : HasDerivAt (fun u => (y - backCenter bs t y₀ u) ^ 2)
      (2 * (y - backCenter bs t y₀ s) * (-bs)) s := by
    simpa using hx.fun_pow 2
  unfold backPotential
  convert ((ha.log hA.ne').div_const 2).fun_add
    (hx2.fun_div (ha.const_mul 4) (by positivity)) using 1
  field_simp
  ring

private lemma back_entropy_time {Ds bs T t y₀ : ℝ}
    {β ψ w : ℝ → ℝ → ℝ} (hD : 0 < Ds)
    (h : BackDensity Ds bs T t y₀ β ψ)
    (hw : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (fun u => ψ u y) (w s y) s)
    (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun u => backEntropy Ds bs t y₀ ψ u y)
      (backRate Ds bs t y₀ ψ w s y) s := by
  have hp := h.pos s ⟨hs.1.le, hs.2.le⟩ y
  have hd := hw s hs y
  have hv := back_potential_time (bs := bs) (y₀ := y₀) (y := y) hD hs.2.le
  have he : (fun u => backEntropy Ds bs t y₀ ψ u y) =
      (fun u => ψ u y * (Real.log (ψ u y) + backPotential Ds bs t y₀ u y)) := by
    funext u
    unfold backEntropy backPotential
    ring
  rw [he]
  unfold backRate
  convert hd.fun_mul ((hd.log hp.ne').fun_add hv) using 1
  rw [mul_add (ψ s y) (w s y / ψ s y), mul_div_cancel₀ _ hp.ne']
  ring

private lemma back_flux_algebra {D b B p q A x r Z : ℝ}
    (hp : 0 < p) (hA : 0 < A) :
    -r * Z + ((b + B) * p + D * q) * (q / p + 2 * x / (4 * A)) -
        b * q + D * (p + x * q) / (2 * A) =
      D * ((q + x * p / (2 * A)) ^ 2 / p) + B * (q + x * p / (2 * A)) -
        (r * Z + p * (-(D / (2 * A)) - b * x / (2 * A) +
          D * x ^ 2 / (4 * A ^ 2))) := by
  field_simp
  ring

set_option maxHeartbeats 600000 in
private lemma back_flux_deriv {Ds bs T t y₀ : ℝ}
    {β ψ w : ℝ → ℝ → ℝ} (hD : 0 < Ds)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (h : BackDensity Ds bs T t y₀ β ψ)
    (hw : ∀ s ∈ Ioo T t, ∀ y, HasDerivAt (fun u => ψ u y) (w s y) s)
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (backFlux Ds bs t y₀ β ψ s)
      (backDissipation Ds bs t y₀ β ψ s y - backRate Ds bs t y₀ ψ w s y) y := by
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  have hp := h.pos s hs' y
  have hA := backScale_pos hD hs.2.le
  have hd := back_slice_deriv h hs' y
  have hx := (hasDerivAt_id' y).sub_const (backCenter bs t y₀ s)
  have hv : HasDerivAt (backPotential Ds bs t y₀ s)
      (2 * (y - backCenter bs t y₀ s) / (4 * backScale Ds t s)) y := by
    unfold backPotential
    convert ((hx.pow 2).div_const (4 * backScale Ds t s)).const_add
      (Real.log (backScale Ds t s) / 2) using 1 <;> ring
  have hz := ((hd.log hp.ne').const_add 1).fun_add hv
  have he : dt ψ s y = w s y := (hw s hs y).deriv
  have hf := back_flow_deriv hβ h hs y
  rw [he] at hf
  have hm := ((hf.fun_mul hz).fun_sub (hd.const_mul bs)).fun_add
    (((hx.fun_mul hd).const_mul Ds).div_const (2 * backScale Ds t s))
  simp only [one_mul] at hm
  have hflow : backFlow Ds bs β ψ s y =
      (bs + β s y) * ψ s y + Ds * dy ψ s y := rfl
  rw [hflow] at hm
  rw [back_flux_algebra (D := Ds) (b := bs) (B := β s y)
    (q := dy ψ s y) (x := y - backCenter bs t y₀ s) (r := w s y)
    (Z := 1 + Real.log (ψ s y) + backPotential Ds bs t y₀ s y) hp hA] at hm
    <;> exact hm

private lemma back_deriv_lipschitz {f g : ℝ → ℝ} {B : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, |g x| ≤ B) (x y : ℝ) :
    |f x - f y| ≤ B * |x - y| := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun z => (hd z).continuousAt)
  have hh : ∀ a b : ℝ, a < b → |f b - f a| ≤ B * |b - a| := by
    intro a b hab
    obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn
      (fun z _ => hd z)
    have hle := hb z
    rw [hz, abs_div] at hle
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))).mp hle
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact hh x y h
  · simp [h]
  · exact hh y x h

private lemma back_deriv_sqrt {f g k : ℝ → ℝ} {B : ℝ}
    (hp : ∀ x, 0 < f x) (hd : ∀ x, HasDerivAt f (g x) x)
    (hd' : ∀ x, HasDerivAt g (k x) x) (hb : ∀ x, |k x| ≤ B) (y : ℝ) :
    |g y| ≤ (1 + B) * Real.sqrt (f y) := by
  let r := Real.sqrt (f y)
  have hr : 0 < r := Real.sqrt_pos.2 (hp y)
  have hr' : r ^ 2 = f y := Real.sq_sqrt (hp y).le
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb y)
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun z => (hd z).continuousAt)
  have hl : ∀ z, |z - y| ≤ r → |g z - g y| ≤ B * r :=
    fun z hz => (back_deriv_lipschitz hd' hb z y).trans
      (mul_le_mul_of_nonneg_left hz hB)
  change |g y| ≤ (1 + B) * r
  apply abs_le.mpr
  constructor
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g
      (show y < y + r by linarith) hc.continuousOn (fun z _ => hd z)
    have hle := (abs_le.mp (hl z (abs_le.mpr
      ⟨by linarith [hz.1], by linarith [hz.2]⟩))).2
    have he' := (eq_div_iff (show y + r - y ≠ 0 by linarith)).mp he
    have hgz : -r ≤ g z := by
      apply le_of_mul_le_mul_right _ hr
      nlinarith [hp (y + r)]
    linarith
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g
      (show y - r < y by linarith) hc.continuousOn (fun z _ => hd z)
    have hle := (abs_le.mp (hl z (abs_le.mpr
      ⟨by linarith [hz.1], by linarith [hz.2]⟩))).1
    have he' := (eq_div_iff (show y - (y - r) ≠ 0 by linarith)).mp he
    have hgz : g z ≤ r := by
      apply le_of_mul_le_mul_right _ hr
      nlinarith [hp (y - r)]
    linarith

private lemma back_small_log {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    Real.sqrt (Real.sqrt p) * |Real.log p| ≤ 4 := by
  let u := Real.sqrt (Real.sqrt p)
  have hu : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hp)
  have he : u ^ 4 = p := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    dsimp [u]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have hlog : Real.log p = 4 * Real.log u := by
    calc
      _ = Real.log (u ^ 4) := congrArg Real.log he.symm
      _ = _ := by rw [Real.log_pow]; norm_num
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hl
  have hh := mul_le_mul_of_nonneg_left hl hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne'] at hh
  rw [abs_of_nonpos (Real.log_nonpos hp.le hp'), hlog]
  change u * -(4 * Real.log u) ≤ 4
  nlinarith

private lemma back_fourth_decay {p B z : ℝ} (hp : 0 < p)
    (hB : 1 ≤ B) (hz : 0 ≤ z) (he : p ≤ B * Real.exp (-z)) :
    Real.sqrt (Real.sqrt p) * Real.exp (z / 16) ^ 4 ≤ B := by
  let u := Real.sqrt (Real.sqrt p)
  let v := Real.exp (z / 16)
  have hu : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hp)
  have hv : 0 < v := Real.exp_pos _
  have hu4 : u ^ 4 = p := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    dsimp [u]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have hv16 : v ^ 16 = Real.exp z := by
    unfold v
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
    <;> ring
  have hpow : (u * v ^ 4) ^ 4 ≤ B := by
    rw [mul_pow, hu4, ← pow_mul, show (4 * 4 : ℕ) = 16 by decide, hv16]
    calc
      _ ≤ B * Real.exp (-z) * Real.exp z :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = B := by rw [mul_assoc, ← Real.exp_add]; simp
  change u * v ^ 4 ≤ B
  by_contra! hbad
  have hx : 1 < u * v ^ 4 := hB.trans_lt hbad
  have hx' : u * v ^ 4 ≤ (u * v ^ 4) ^ 2 := by nlinarith
  have hx'' : (u * v ^ 4) ^ 2 ≤ (u * v ^ 4) ^ 4 := by
    nlinarith [sq_nonneg ((u * v ^ 4) ^ 2 - 1)]
  exact (not_le_of_gt hbad) (hx'.trans (hx''.trans hpow))

set_option maxHeartbeats 800000 in
private lemma back_flux_estimate {D b B p q A x u v M : ℝ}
    (hD : 0 < D) (hA : 1 ≤ A) (hM : 1 ≤ M)
    (hp : 0 < p) (hp' : p ≤ 1) (hu : u = Real.sqrt (Real.sqrt p))
    (hv : 1 ≤ v) (huv : u * v ^ 4 ≤ M)
    (hb : |B| ≤ D) (hq : |q| ≤ (1 + M) * Real.sqrt p)
    (hx : |x| ≤ (16 + M) * v) (hl : |Real.log A| ≤ M) :
    |((b + B) * p + D * q) *
        (1 + Real.log p + (Real.log A / 2 + x ^ 2 / (4 * A))) -
        b * p + D * (x * p) / (2 * A)| * v ≤
      ((|b| + D + D * (1 + M)) * (5 + M + (16 + M) ^ 2) +
        |b| + D * (16 + M)) * M := by
  have hA' : 0 < A := by linarith
  have hM' : 0 < M := by linarith
  have hv' : 0 < v := by linarith
  have hu' : 0 < u := by rw [hu]; positivity
  have hu2 : u ^ 2 = Real.sqrt p := by
    rw [hu, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hp2 : p ≤ u ^ 2 := by
    rw [hu2]
    exact (Real.le_sqrt hp.le hp.le).mpr (by nlinarith)
  have hu1 : u ≤ 1 := by
    have hh : Real.sqrt p ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hp'
    nlinarith
  have hp1 : p ≤ u := by nlinarith
  have hv2 : 1 ≤ v ^ 2 := by nlinarith
  have hv3 : 1 ≤ v ^ 3 := one_le_pow₀ hv
  have hv4 : v ^ 3 ≤ v ^ 4 := by
    exact pow_le_pow_right₀ hv (by decide)
  have huv3 : u * v ^ 3 ≤ M :=
    (mul_le_mul_of_nonneg_left hv4 hu'.le).trans huv
  let F := |b| + D + D * (1 + M)
  let L := 5 + M + (16 + M) ^ 2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hf : |(b + B) * p + D * q| ≤ F * u ^ 2 := by
    calc
      _ ≤ |(b + B) * p| + |D * q| := abs_add_le _ _
      _ = |b + B| * p + D * |q| := by
        rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hD]
      _ ≤ (|b| + D) * u ^ 2 + D * ((1 + M) * u ^ 2) := by
        have hbb := (abs_add_le b B).trans (add_le_add le_rfl hb)
        rw [hu2] at hp2 ⊢
        gcongr
      _ = _ := by unfold F; ring
  have hx2 : |x ^ 2 / (4 * A)| ≤ (16 + M) ^ 2 * v ^ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / (4 * A))]
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, mul_pow] at hh
    apply le_trans _ hh
    exact div_le_self (sq_nonneg _) (by linarith)
  have hla : |Real.log A / 2| ≤ M := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hz : u * |1 + Real.log p + (Real.log A / 2 + x ^ 2 / (4 * A))| ≤
      L * v ^ 2 := by
    have hlog : u * |Real.log p| ≤ 4 := by rw [hu]; exact back_small_log hp hp'
    have haux : u * (16 + M) ^ 2 * v ^ 2 ≤ (16 + M) ^ 2 * v ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu1 (sq_nonneg (16 + M))) (sq_nonneg v)
    calc
      _ ≤ u * ((|1| + |Real.log p|) + (M + (16 + M) ^ 2 * v ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hu'.le
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
          ((abs_add_le _ _).trans (add_le_add hla hx2)))
      _ ≤ _ := by
        rw [abs_one]
        unfold L
        nlinarith [mul_le_mul_of_nonneg_right hu1 hM'.le,
          mul_le_mul_of_nonneg_left hv2 hM'.le]
  have hm : |((b + B) * p + D * q) *
      (1 + Real.log p + (Real.log A / 2 + x ^ 2 / (4 * A)))| * v ≤ F * L * M := by
    rw [abs_mul]
    calc
      _ ≤ F * u ^ 2 * |1 + Real.log p + (Real.log A / 2 + x ^ 2 / (4 * A))| * v := by
        gcongr
      _ = F * (u * |1 + Real.log p + (Real.log A / 2 + x ^ 2 / (4 * A))|) *
          (u * v) := by ring
      _ ≤ F * (L * v ^ 2) * (u * v) := by gcongr
      _ = F * L * (u * v ^ 3) := by ring
      _ ≤ _ := by gcongr
  have hpv : p * v ≤ M := by
    calc
      _ ≤ u * v ^ 3 := mul_le_mul hp1
        (by simpa using pow_le_pow_right₀ hv (show 1 ≤ 3 by decide)) hv'.le hu'.le
      _ ≤ _ := huv3
  have hbp : |b * p| * v ≤ |b| * M := by
    rw [abs_mul, abs_of_pos hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpv (abs_nonneg _)
  have hxp : |D * (x * p) / (2 * A)| * v ≤ D * (16 + M) * M := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hp,
      abs_of_pos (by positivity : 0 < 2 * A)]
    calc
      _ ≤ D * (|x| * p) * v :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith)) hv'.le
      _ ≤ D * ((16 + M) * v * u) * v := by gcongr
      _ = D * (16 + M) * (u * v ^ 2) := by ring
      _ ≤ _ := by
        have hh : u * v ^ 2 ≤ M :=
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hv (show 2 ≤ 3 by decide)) hu'.le).trans huv3
        gcongr
  calc
    _ ≤ (|((b + B) * p + D * q) *
          (1 + Real.log p + (Real.log A / 2 + x ^ 2 / (4 * A)))| +
          |b * p| + |D * (x * p) / (2 * A)|) * v :=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add (abs_sub _ _) le_rfl)) hv'.le
    _ ≤ _ := by
      change _ ≤ (F * L + |b| + D * (16 + M)) * M
      linarith

/-- The flux of the relative entropy is small at the ends of long intervals. -/
private lemma back_flux_tail {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc T t,
      backFlux Ds bs t y₀ β ψ s n - backFlux Ds bs t y₀ β ψ s (-(n : ℝ)) ≤
        1 / (t - T) := by
  obtain ⟨B, hB⟩ := h.decay
  obtain ⟨R, _, hR⟩ := back_tail h
  have hc : Continuous (backCenter bs t y₀) := by unfold backCenter; fun_prop
  have ha : Continuous (backScale Ds t) := by unfold backScale; fun_prop
  have hl : ContinuousOn (fun s => Real.log (backScale Ds t s)) (Icc T t) :=
    ha.continuousOn.log (fun s hs => (backScale_pos hD hs.2).ne')
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc T t))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  let M := 1 + |B| + |C| + |L|
  have hM : 1 ≤ M := by
    unfold M
    linarith [abs_nonneg B, abs_nonneg C, abs_nonneg L]
  have hBM : B ≤ M := by
    unfold M
    linarith [le_abs_self B, abs_nonneg C, abs_nonneg L]
  have hCM : C ≤ M := by
    unfold M
    linarith [abs_nonneg B, le_abs_self C, abs_nonneg L]
  have hLM : L ≤ M := by
    unfold M
    linarith [abs_nonneg B, abs_nonneg C, le_abs_self L]
  let K := ((|bs| + Ds + Ds * (1 + M)) * (5 + M + (16 + M) ^ 2) +
    |bs| + Ds * (16 + M)) * M
  have hbound : ∀ s ∈ Icc T t, ∀ y, R - 1 ≤ |y| →
      |backFlux Ds bs t y₀ β ψ s y| * Real.exp (|y| / 16) ≤ K := by
    intro s hs y hy
    have hp := h.pos s hs y
    have hdec : ψ s y ≤ M * Real.exp (-|y|) := by
      have hh := mul_le_mul_of_nonneg_right hBM (Real.exp_pos (-|y|)).le
      linarith [hB s hs y, abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
    have hsec : ∀ z, |(dy^[2] ψ) s z| ≤ M := by
      intro z
      have he : Real.exp (-|z|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
      have hm := mul_le_mul hBM he (Real.exp_pos _).le (by linarith : 0 ≤ M)
      linarith [hB s hs z, h.pos s hs z, abs_nonneg (dy ψ s z)]
    have hq := back_deriv_sqrt (h.pos s hs) (back_slice_deriv h hs)
      (back_slice_second h hs) hsec y
    have hv : 1 ≤ Real.exp (|y| / 16) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have hx : |y - backCenter bs t y₀ s| ≤ (16 + M) * Real.exp (|y| / 16) := by
      have hc' := hC s hs
      rw [Real.norm_eq_abs] at hc'
      have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ M by linarith)
      linarith [abs_sub y (backCenter bs t y₀ s), Real.add_one_le_exp (|y| / 16)]
    have hl' := hL s hs
    rw [Real.norm_eq_abs] at hl'
    exact back_flux_estimate hD (backScale_one_le hD hs.2) hM hp
      (hR s hs y hy) rfl hv (back_fourth_decay hp hM (abs_nonneg y) hdec)
      (hb s hs y) hq hx (hl'.trans hLM)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (R - 1) (32 * K * (t - T)))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro s hs
  have hn' : max (R - 1) (32 * K * (t - T)) ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  have hr := (max_le_iff.mp hn').1
  have hk := (max_le_iff.mp hn').2
  have ha' : |(n : ℝ)| = n := abs_of_nonneg (by positivity)
  have h₁ := hbound s hs n (by rwa [ha'])
  have h₂ := hbound s hs (-(n : ℝ)) (by rwa [abs_neg, ha'])
  rw [ha'] at h₁
  rw [abs_neg, ha'] at h₂
  let v := Real.exp ((n : ℝ) / 16)
  have hv : 0 < v := Real.exp_pos _
  have hv' : 2 * K * (t - T) ≤ v := by
    unfold v
    linarith [Real.add_one_le_exp ((n : ℝ) / 16)]
  have hm : (backFlux Ds bs t y₀ β ψ s n -
      backFlux Ds bs t y₀ β ψ s (-(n : ℝ))) * v ≤ 2 * K := by
    have hu := mul_le_mul_of_nonneg_right
      (le_abs_self (backFlux Ds bs t y₀ β ψ s n)) hv.le
    have hl' := mul_le_mul_of_nonneg_right
      (neg_le_abs (backFlux Ds bs t y₀ β ψ s (-(n : ℝ)))) hv.le
    dsimp [v] at *
    linarith
  apply (le_div_iff₀ (sub_pos.mpr hT)).mpr
  apply le_of_mul_le_mul_right _ hv
  have hh := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hT.le)
  linarith

private lemma back_entropy_continuous {Ds bs T t y₀ : ℝ}
    {β ψ w : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (h : BackDensity Ds bs T t y₀ β ψ)
    (hw : ContinuousOn (Function.uncurry w) (Icc T t ×ˢ univ)) :
    ContinuousOn (Function.uncurry (backEntropy Ds bs t y₀ ψ)) (Icc T t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (backRate Ds bs t y₀ ψ w)) (Icc T t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (backDissipation Ds bs t y₀ β ψ)) (Icc T t ×ˢ univ) := by
  let K := Icc T t ×ˢ (univ : Set ℝ)
  have hp : ContinuousOn (fun z : ℝ × ℝ => ψ z.1 z.2) K := h.smooth.continuousOn
  have hd : ContinuousOn (fun z : ℝ × ℝ => dy ψ z.1 z.2) K :=
    (back_strip_gradient hT h.smooth).1
  have hb : ContinuousOn (fun z : ℝ × ℝ => β z.1 z.2) K := hβ.continuousOn
  have hw' : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) K := hw
  have hx : ContinuousOn (fun z : ℝ × ℝ => z.2 - backCenter bs t y₀ z.1) K := by
    unfold backCenter
    fun_prop
  have ha : ContinuousOn (fun z : ℝ × ℝ => backScale Ds t z.1) K := by
    unfold backScale
    fun_prop
  have hn : ∀ z ∈ K, ψ z.1 z.2 ≠ 0 := fun z hz => (h.pos _ hz.1 _).ne'
  have hnA : ∀ z ∈ K, backScale Ds t z.1 ≠ 0 :=
    fun z hz => (backScale_pos hD hz.1.2).ne'
  have hn2 : ∀ z ∈ K, 2 * backScale Ds t z.1 ≠ 0 :=
    fun z hz => mul_ne_zero (by norm_num) (hnA z hz)
  have hn4 : ∀ z ∈ K, 4 * backScale Ds t z.1 ≠ 0 :=
    fun z hz => mul_ne_zero (by norm_num) (hnA z hz)
  have hn4' : ∀ z ∈ K, 4 * backScale Ds t z.1 ^ 2 ≠ 0 :=
    fun z hz => mul_ne_zero (by norm_num) (pow_ne_zero _ (hnA z hz))
  have hl := hp.log hn
  have hlA := (ha.log hnA).div_const 2
  have hv := (hx.pow 2).div (continuousOn_const.mul ha) hn4
  have hq := hd.add ((hx.mul hp).div (continuousOn_const.mul ha) hn2)
  refine ⟨hp.mul ((hl.add hlA).add hv), ?_, ?_⟩
  · exact (hw'.mul ((continuousOn_const.add hl).add (hlA.add hv))).add
      (hp.mul (((continuousOn_const.div (continuousOn_const.mul ha) hn2).neg.sub
        ((continuousOn_const.mul hx).div (continuousOn_const.mul ha) hn2)).add
        ((continuousOn_const.mul (hx.pow 2)).div
          (continuousOn_const.mul (ha.pow 2)) hn4')))
  · exact (continuousOn_const.mul ((hq.pow 2).div hp hn)).add (hb.mul hq)

/-- The balance of the relative entropy on a long interval. -/
private lemma back_entropy_box_balance {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ∀ᶠ n : ℕ in atTop,
      IntegrableOn
        (fun s => ∫ y in Icc (-(n : ℝ)) n, backDissipation Ds bs t y₀ β ψ s y)
        (Icc T t) ∧
      (∫ s in Icc T t, ∫ y in Icc (-(n : ℝ)) n,
        backDissipation Ds bs t y₀ β ψ s y) ≤
        (∫ y in Icc (-(n : ℝ)) n, backEntropy Ds bs t y₀ ψ t y) -
        (∫ y in Icc (-(n : ℝ)) n, backEntropy Ds bs t y₀ ψ T y) + 1 := by
  obtain ⟨_, w, hw, hd⟩ := back_strip_gradient hT h.smooth
  obtain ⟨hc, hr, hj⟩ := back_entropy_continuous hD hT hβ h hw
  filter_upwards [back_flux_tail hD hT hb h] with n hn
  let a := -(n : ℝ)
  let b := (n : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let H := fun s => ∫ y in Icc a b, backEntropy Ds bs t y₀ ψ s y
  let U := fun s => ∫ y in Icc a b, backRate Ds bs t y₀ ψ w s y
  let J := fun s => ∫ y in Icc a b, backDissipation Ds bs t y₀ β ψ s y
  have hH : ContinuousOn H (Icc T t) :=
    back_strip_box_continuous hT.le hab hc
  have hU : ContinuousOn U (Icc T t) :=
    back_strip_box_continuous hT.le hab hr
  have hJ : ContinuousOn J (Icc T t) :=
    back_strip_box_continuous hT.le hab hj
  have hiU : IntegrableOn U (Icc T t) := hU.integrableOn_Icc
  have hiJ : IntegrableOn J (Icc T t) := hJ.integrableOn_Icc
  have hder : ∀ s ∈ Ioo T t, HasDerivAt H (U s) s := by
    intro s hs
    exact back_strip_box_deriv hc hr (back_entropy_time hD h hd) hs
  have hint : (∫ s in Icc T t, U s) = H t - H T := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hH hder
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hiU)
  have hpoint : ∀ s ∈ Ioo T t, J s ≤ U s + 1 / (t - T) := by
    intro s hs
    have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
    have hj' := back_strip_slice hj hs'
    have hr' := back_strip_slice hr hs'
    have hji : IntegrableOn (backDissipation Ds bs t y₀ β ψ s) (Icc a b) :=
      hj'.integrableOn_Icc
    have hri : IntegrableOn (backRate Ds bs t y₀ ψ w s) (Icc a b) :=
      hr'.integrableOn_Icc
    have he : J s - U s =
        backFlux Ds bs t y₀ β ψ s b - backFlux Ds bs t y₀ β ψ s a := by
      unfold J U
      rw [← integral_sub hji hri, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => back_flux_deriv hD hβ h hd hs y)
        ((hj'.sub hr').intervalIntegrable _ _)
    exact sub_le_iff_le_add'.mp (he.le.trans (hn s hs'))
  have hci : IntegrableOn (fun _ : ℝ => 1 / (t - T)) (Icc T t) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hle : (∫ s in Icc T t, J s) ≤ ∫ s in Icc T t, U s + 1 / (t - T) := by
    rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    apply integral_mono_ae (hiJ.mono_set Ioo_subset_Icc_self)
      ((hiU.add hci).mono_set Ioo_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hpoint s hs
  have hconst : (∫ _s in Icc T t, 1 / (t - T)) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hT.ne']
  rw [integral_add hiU hci, hint, hconst] at hle
  exact ⟨hiJ, hle⟩

private lemma back_energy_integrable {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ Ds)
    (h : BackDensity Ds bs T t y₀ β ψ) :
    IntegrableOn (fun s => ∫ y, ψ s y * β s y ^ 2) (Icc T t) ∧
    ∀ s ∈ Icc T t, Integrable (fun y => ψ s y * β s y ^ 2) := by
  have hi : ∀ s ∈ Icc T t, Integrable (fun y => ψ s y * β s y ^ 2) := by
    intro s hs
    have hp := (back_slice h hs).continuous
    have hm : MapsTo (fun y : ℝ => (s, y)) univ (Icc T t ×ˢ (univ : Set ℝ)) :=
      fun _ _ => ⟨hs, mem_univ _⟩
    have hc : Continuous (β s) :=
      continuousOn_univ.mp (hβ.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hm)
    apply ((h.mass s hs).1.mul_const (Ds ^ 2)).mono'
      (hp.mul (hc.pow 2)).aestronglyMeasurable
    filter_upwards with y
    have hsq : β s y ^ 2 ≤ Ds ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (β s y)) (hb s hs y) 2
    change ‖ψ s y * β s y ^ 2‖ ≤ ψ s y * Ds ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.pos s hs y).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hsq (h.pos s hs y).le
  refine ⟨?_, hi⟩
  by_cases ht : T ≤ t
  · let u := fun s : ℝ => max T (min t s)
    have hu : Continuous u := by unfold u; fun_prop
    have hum : ∀ s, u s ∈ Icc T t := fun s =>
      ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
    have hue : ∀ s ∈ Icc T t, u s = s := by
      intro s hs
      exact (congrArg (max T) (min_eq_right hs.2)).trans (max_eq_right hs.1)
    have hc : Continuous (fun p : ℝ × ℝ => (u p.1, p.2)) :=
      (hu.comp continuous_fst).prodMk continuous_snd
    have hm : MapsTo (fun p : ℝ × ℝ => (u p.1, p.2)) univ
        (Icc T t ×ˢ (univ : Set ℝ)) := fun p _ => ⟨hum _, mem_univ _⟩
    have hp : Continuous (fun p : ℝ × ℝ => ψ (u p.1) p.2) :=
      continuousOn_univ.mp (h.smooth.continuousOn.comp hc.continuousOn hm)
    have hbc : Continuous (fun p : ℝ × ℝ => β (u p.1) p.2) :=
      continuousOn_univ.mp (hβ.continuousOn.comp hc.continuousOn hm)
    have hmeas : StronglyMeasurable (fun s => ∫ y, ψ (u s) y * β (u s) y ^ 2) :=
      (hp.mul (hbc.pow 2)).stronglyMeasurable.integral_prod_right
    have hmeas' : AEStronglyMeasurable (fun s => ∫ y, ψ s y * β s y ^ 2)
        (volume.restrict (Icc T t)) := by
      apply hmeas.aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [hue s hs]
    apply (integrableOn_const (s := Icc T t) (C := Ds ^ 2)
      (measure_Icc_lt_top.ne)).mono' hmeas'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hn : 0 ≤ ∫ y, ψ s y * β s y ^ 2 :=
      integral_nonneg fun y => mul_nonneg (h.pos s hs y).le (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      _ ≤ ∫ y, ψ s y * Ds ^ 2 := by
        apply integral_mono (hi s hs) ((h.mass s hs).1.mul_const _)
        intro y
        apply mul_le_mul_of_nonneg_left _ (h.pos s hs y).le
        simpa only [sq_abs] using pow_le_pow_left₀
          (abs_nonneg (β s y)) (hb s hs y) 2
      _ = Ds ^ 2 := by rw [integral_mul_const, (h.mass s hs).2, one_mul]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge ht)]
    simp

private lemma back_box_exhaustion (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y) = ⨆ n : ℕ, ∫⁻ y in Icc (-(n : ℝ)) n, f y := by
  let g := fun n : ℕ => (Icc (-(n : ℝ)) n).indicator f
  have hgm : ∀ n, Measurable (g n) :=
    fun n => hf.indicator measurableSet_Icc
  have hmono : Monotone g := by
    intro m n hmn y
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    by_cases hy : y ∈ Icc (-(m : ℝ)) m
    · have hy' : y ∈ Icc (-(n : ℝ)) n :=
        ⟨(neg_le_neg hmn').trans hy.1, hy.2.trans hmn'⟩
      simp [g, hy, hy']
    · simp [g, hy]
  have heq : (fun y => ⨆ n, g n y) = f := by
    funext y
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hy : y ∈ Icc (-(n : ℝ)) n <;> simp [g, hy]
    · obtain ⟨n, hn⟩ := exists_nat_ge |y|
      have hy : y ∈ Icc (-(n : ℝ)) n := abs_le.mp hn
      exact le_iSup_of_le n (by simp [g, hy])
  calc
    _ = ∫⁻ y, ⨆ n, g n y := by rw [heq]
    _ = ⨆ n, ∫⁻ y, g n y := lintegral_iSup hgm hmono
    _ = _ := by
      apply iSup_congr
      intro n
      exact lintegral_indicator measurableSet_Icc _

private lemma back_iSup_bound {f : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : Monotone f) (hb : ∀ᶠ n in atTop, f n ≤ B) :
    (⨆ n, f n) ≤ B := by
  apply iSup_le
  intro n
  obtain ⟨m, hmn, hmb⟩ := ((eventually_ge_atTop n).and hb).exists
  exact (hm hmn).trans hmb

private lemma back_box_fisher {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hD : 0 < Ds) (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) {R : ℝ}
    (hR : |backCenter bs t y₀ s| ≤ R) :
    (∫⁻ y in Icc (-R) R, ENNReal.ofReal (backFisher ψ s y)) ≤
      (∫⁻ y, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) +
        ENNReal.ofReal (1 / backScale Ds t s) := by
  let A := backScale Ds t s
  let c := backCenter bs t y₀ s
  let J := fun y => (ψ s y + (y - c) * dy ψ s y) / A
  have hA : 0 < A := backScale_pos hD hs.2
  have hR' : -R ≤ R := by linarith [abs_nonneg (backCenter bs t y₀ s)]
  have hp := (back_slice h hs).continuous
  have hd := back_slice_dy_continuous h hs
  have hf := back_slice_fisher_continuous h hs
  have hg := back_slice_relative_continuous h hs
  have hj : Continuous J := by
    exact (hp.add ((continuous_id.sub continuous_const).mul hd)).div_const _
  have hfi : IntegrableOn (backFisher ψ s) (Icc (-R) R) := hf.integrableOn_Icc
  have hgi : IntegrableOn (backRelative Ds bs t y₀ ψ s) (Icc (-R) R) :=
    hg.integrableOn_Icc
  have hji : IntegrableOn J (Icc (-R) R) := hj.integrableOn_Icc
  have hpi : IntegrableOn (fun y => ψ s y / A) (Icc (-R) R) :=
    (hp.div_const A).integrableOn_Icc
  have hjd : ∀ y, HasDerivAt (fun x => (x - c) * ψ s x / A) (J y) y := by
    intro y
    unfold J
    convert (((hasDerivAt_id' y).sub_const c).mul
      (back_slice_deriv h hs y)).div_const A using 1 <;> ring
  have hjint : 0 ≤ ∫ y in Icc (-R) R, J y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hjd y) (hj.intervalIntegrable _ _)]
    have hc : -R ≤ c ∧ c ≤ R := abs_le.mp hR
    exact sub_nonneg.mpr (le_trans
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc.1)
          (h.pos s hs (-R)).le) hA.le)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) (h.pos s hs R).le) hA.le))
  have hmass : (∫ y in Icc (-R) R, ψ s y / A) ≤ 1 / A := by
    rw [integral_div]
    apply div_le_div_of_nonneg_right _ hA.le
    exact (setIntegral_le_integral (h.mass s hs).1
      (Eventually.of_forall fun y => (h.pos s hs y).le)).trans (h.mass s hs).2.le
  have hi :
      (∫ y in Icc (-R) R, backFisher ψ s y + J y) ≤
        ∫ y in Icc (-R) R, backRelative Ds bs t y₀ ψ s y + ψ s y / A := by
    apply integral_mono (hfi.add hji) (hgi.add hpi)
    intro y
    exact back_fisher_pointwise hD h hs y
  rw [integral_add hfi hji, integral_add hgi hpi] at hi
  have hn : ∀ y, 0 ≤ backFisher ψ s y :=
    fun y => div_nonneg (sq_nonneg _) (h.pos s hs y).le
  have hgn : ∀ y, 0 ≤ backRelative Ds bs t y₀ ψ s y :=
    fun y => div_nonneg (sq_nonneg _) (h.pos s hs y).le
  have hr : (∫ y in Icc (-R) R, backFisher ψ s y) ≤
      (∫ y in Icc (-R) R, backRelative Ds bs t y₀ ψ s y) + 1 / A := by
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hn)]
  calc
    _ ≤ ENNReal.ofReal ((∫ y in Icc (-R) R, backRelative Ds bs t y₀ ψ s y) +
          1 / A) := ENNReal.ofReal_le_ofReal hr
    _ = (∫⁻ y in Icc (-R) R, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) +
          ENNReal.ofReal (1 / A) := by
        rw [ENNReal.ofReal_add (integral_nonneg hgn) (by positivity),
          ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgn)]
    _ ≤ _ := add_le_add_left (setLIntegral_le_lintegral _ _) _

private lemma back_fisher_relative {Ds bs T t y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hD : 0 < Ds) (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) :
    (∫⁻ y, ENNReal.ofReal (backFisher ψ s y)) ≤
      (∫⁻ y, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) +
        ENNReal.ofReal (1 / backScale Ds t s) := by
  rw [back_box_exhaustion _ (back_slice_fisher_continuous h hs).measurable.ennreal_ofReal]
  apply back_iSup_bound
  · intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact lintegral_mono' (Measure.restrict_mono
      (Icc_subset_Icc (neg_le_neg hmn') hmn') le_rfl) le_rfl
  · obtain ⟨N, hN⟩ := exists_nat_ge |backCenter bs t y₀ s|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact back_box_fisher hD h hs (hN.trans (by exact_mod_cast hn))

private lemma back_relative_continuous {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (h : BackDensity Ds bs T t y₀ β ψ) :
    ContinuousOn (Function.uncurry (backRelative Ds bs t y₀ ψ)) (Icc T t ×ˢ univ) := by
  let K := Icc T t ×ˢ (univ : Set ℝ)
  have hp : ContinuousOn (fun z : ℝ × ℝ => ψ z.1 z.2) K := h.smooth.continuousOn
  have hd : ContinuousOn (fun z : ℝ × ℝ => dy ψ z.1 z.2) K :=
    (back_strip_gradient hT h.smooth).1
  have hx : ContinuousOn (fun z : ℝ × ℝ => z.2 - backCenter bs t y₀ z.1) K := by
    unfold backCenter
    fun_prop
  have ha : ContinuousOn (fun z : ℝ × ℝ => 2 * backScale Ds t z.1) K := by
    unfold backScale
    fun_prop
  have hn : ∀ z ∈ K, ψ z.1 z.2 ≠ 0 := fun z hz => (h.pos _ hz.1 _).ne'
  have hnA : ∀ z ∈ K, 2 * backScale Ds t z.1 ≠ 0 :=
    fun z hz => mul_ne_zero (by norm_num) (backScale_pos hD hz.1.2).ne'
  exact ((hd.add ((hx.mul hp).div ha hnA)).pow 2).div hp hn

private lemma back_strip_exhaustion {T t : ℝ} (ht : T ≤ t)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (f s y)) =
      ⨆ n : ℕ, ∫⁻ s in Icc T t, ∫⁻ y in Icc (-(n : ℝ)) n,
        ENNReal.ofReal (f s y) := by
  obtain ⟨g, hg, he⟩ := back_strip_extend ht hf
  let G := fun n : ℕ => fun s : ℝ =>
    ∫⁻ y in Icc (-(n : ℝ)) n, ENNReal.ofReal (g s y)
  have hm : ∀ n, Measurable (G n) := by
    intro n
    exact hg.measurable.ennreal_ofReal.lintegral_prod_right'
  have hmono : Monotone G := by
    intro m n hmn s
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact lintegral_mono' (Measure.restrict_mono
      (Icc_subset_Icc (neg_le_neg hmn') hmn') le_rfl) le_rfl
  calc
    _ = ∫⁻ s in Icc T t, ⨆ n, G n s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      unfold G
      rw [he s hs]
      exact back_box_exhaustion _ (back_strip_slice hf hs).measurable.ennreal_ofReal
    _ = ⨆ n, ∫⁻ s in Icc T t, G n s := lintegral_iSup hm hmono
    _ = _ := by
      apply iSup_congr
      intro n
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      unfold G
      rw [he s hs]

/-- The relative Fisher information is integrable in time, with a bound by `1 + e`. -/
private lemma back_relative_global {Ds bs T t y₀ e : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (hT : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ Ds)
    (h : BackDensity Ds bs T t y₀ β ψ)
    (he : ∫ s in T..t, ∫ y, ψ s y * β s y ^ 2 ≤ e) (he' : 0 ≤ e) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) ≤
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi) + 1 + e / (2 * Ds)) * (2 / Ds)) := by
  have hbal := back_entropy_box_balance hD hT hβ hb h
  have hene := back_energy_integrable hD hβ hb h
  have hbox : ∀ᶠ n : ℕ in atTop,
      (∫⁻ s in Icc T t, ∫⁻ y in Icc (-(n : ℝ)) n,
        ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) ≤
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi) + 1 + e / (2 * Ds)) * (2 / Ds)) := by
    filter_upwards [hbal] with n hn
    let K := Icc (-(n : ℝ)) (n : ℝ)
    let U := fun s => ∫ y in K, backDissipation Ds bs t y₀ β ψ s y
    let E := fun s => ∫ y, ψ s y * β s y ^ 2
    let M := fun s => (U s + E s / (2 * Ds)) * (2 / Ds)
    have hiU : IntegrableOn U (Icc T t) := hn.1
    have hiE : IntegrableOn E (Icc T t) := hene.1
    have hiM : IntegrableOn M (Icc T t) :=
      (hiU.add (hiE.div_const _)).mul_const _
    have hfinal : (∫ y in K, backEntropy Ds bs t y₀ ψ t y) ≤ 0 :=
      integral_nonpos (back_entropy_final hT h)
    have hinit : -Real.sqrt (4 * Real.pi) ≤
        ∫ y in K, backEntropy Ds bs t y₀ ψ T y :=
      back_entropy_initial hD hT h _ _
    have hu : (∫ s in Icc T t, U s) ≤ Real.sqrt (4 * Real.pi) + 1 := by
      have hb' : (∫ s in Icc T t, U s) ≤
          (∫ y in K, backEntropy Ds bs t y₀ ψ t y) -
          (∫ y in K, backEntropy Ds bs t y₀ ψ T y) + 1 := hn.2
      linarith
    have heI : (∫ s in Icc T t, E s) ≤ e := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact he
    have hm : (∫ s in Icc T t, M s) ≤
        (Real.sqrt (4 * Real.pi) + 1 + e / (2 * Ds)) * (2 / Ds) := by
      unfold M
      rw [integral_mul_const, integral_add hiU (hiE.div_const _), integral_div]
      exact mul_le_mul_of_nonneg_right
        (add_le_add hu (div_le_div_of_nonneg_right heI (by positivity))) (by positivity)
    have hpoint : ∀ s ∈ Icc T t,
        (∫ y in K, backRelative Ds bs t y₀ ψ s y) ≤ M s := by
      intro s hs
      have hp := (back_slice h hs).continuous
      have hd := back_slice_dy_continuous h hs
      have hg := back_slice_relative_continuous h hs
      have hmap : MapsTo (fun y : ℝ => (s, y)) univ
          (Icc T t ×ˢ (univ : Set ℝ)) := fun _ _ => ⟨hs, mem_univ _⟩
      have hbc : Continuous (β s) :=
        continuousOn_univ.mp (hβ.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hmap)
      have hdc : Continuous (backDissipation Ds bs t y₀ β ψ s) := by
        unfold backDissipation
        exact (continuous_const.mul hg).add (hbc.mul
          (hd.add (((continuous_id.sub continuous_const).mul hp).div_const _)))
      have hdi : IntegrableOn (backDissipation Ds bs t y₀ β ψ s) K :=
        hdc.integrableOn_Icc
      have hgi : IntegrableOn (backRelative Ds bs t y₀ ψ s) K :=
        hg.integrableOn_Icc
      have hei : IntegrableOn (fun y => ψ s y * β s y ^ 2) K :=
        (hene.2 s hs).integrableOn
      have heK : (∫ y in K, ψ s y * β s y ^ 2) ≤ E s :=
        setIntegral_le_integral (hene.2 s hs) (Eventually.of_forall
          fun y => mul_nonneg (h.pos s hs y).le (sq_nonneg _))
      have hi :
          (∫ y in K, Ds / 2 * backRelative Ds bs t y₀ ψ s y) ≤
            ∫ y in K, backDissipation Ds bs t y₀ β ψ s y +
              ψ s y * β s y ^ 2 / (2 * Ds) := by
        exact integral_mono (hgi.const_mul _) (hdi.add (hei.div_const _))
          (back_dissipation_pointwise hD h hs)
      rw [integral_const_mul, integral_add hdi (hei.div_const _), integral_div] at hi
      have hbase : Ds / 2 * (∫ y in K, backRelative Ds bs t y₀ ψ s y) ≤
          U s + E s / (2 * Ds) :=
        hi.trans (add_le_add le_rfl (div_le_div_of_nonneg_right heK (by positivity)))
      have hmul := mul_le_mul_of_nonneg_right hbase (show 0 ≤ 2 / Ds by positivity)
      unfold M
      convert hmul using 1
      field_simp
    have hmn : ∀ᵐ s ∂volume.restrict (Icc T t), 0 ≤ M s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (integral_nonneg (fun y => div_nonneg (sq_nonneg _)
        (h.pos s hs y).le)).trans (hpoint s hs)
    calc
      _ ≤ ∫⁻ s in Icc T t, ENNReal.ofReal (M s) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hgi : IntegrableOn (backRelative Ds bs t y₀ ψ s) K :=
          (back_slice_relative_continuous h hs).integrableOn_Icc
        have hgn : ∀ y, 0 ≤ backRelative Ds bs t y₀ ψ s y :=
          fun y => div_nonneg (sq_nonneg _) (h.pos s hs y).le
        change (∫⁻ y in K, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgn)]
        exact ENNReal.ofReal_le_ofReal (hpoint s hs)
      _ = ENNReal.ofReal (∫ s in Icc T t, M s) :=
        (ofReal_integral_eq_lintegral_ofReal hiM hmn).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hm
  have hpass :
      (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) =
      ⨆ n : ℕ, ∫⁻ s in Icc T t, ∫⁻ y in Icc (-(n : ℝ)) n,
        ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y) := by
    exact back_strip_exhaustion hT.le (back_relative_continuous hD hT h)
  rw [hpass]
  apply back_iSup_bound _ hbox
  intro m n hmn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  apply lintegral_mono
  intro s
  exact lintegral_mono' (Measure.restrict_mono
    (Icc_subset_Icc (neg_le_neg hmn') hmn') le_rfl) le_rfl

private lemma back_dyadic_length {Ds t a b : ℝ}
    (hD : 0 < Ds) (hab : a ≤ b) (hbt : b ≤ t)
    (hw : b = t ∧ t - a ≤ 1 ∨ 0 < t - b ∧ t - a ≤ 2 * (t - b)) :
    (b - a) * (1 / backScale Ds t b) ≤ 1 + 1 / Ds := by
  have hA := backScale_pos hD hbt
  rcases hw with ⟨rfl, hlen⟩ | ⟨hpos, hlen⟩
  · simp only [backScale, sub_self, mul_zero, add_zero, div_one, mul_one]
    exact hlen.trans (le_add_of_nonneg_right (by positivity))
  · have h : (b - a) * (1 / backScale Ds t b) ≤ 1 / Ds := by
      rw [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ hA hD).mpr
      unfold backScale
      have hlen' : b - a ≤ t - b := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hlen' hD.le]
    linarith

private lemma back_dyadic_remainder {Ds t a b : ℝ}
    (hD : 0 < Ds) (hab : a ≤ b) (hbt : b ≤ t)
    (hw : b = t ∧ t - a ≤ 1 ∨ 0 < t - b ∧ t - a ≤ 2 * (t - b)) :
    (∫⁻ s in Icc a b, ENNReal.ofReal (1 / backScale Ds t s)) ≤
      ENNReal.ofReal (1 + 1 / Ds) := by
  have hA := backScale_pos hD hbt
  calc
    _ ≤ ∫⁻ _s in Icc a b, ENNReal.ofReal (1 / backScale Ds t b) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      apply ENNReal.ofReal_le_ofReal
      apply one_div_le_one_div_of_le hA
      unfold backScale
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 t) hD.le)
    _ = ENNReal.ofReal ((b - a) * (1 / backScale Ds t b)) := by
      rw [setLIntegral_const, Real.volume_Icc,
        ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (back_dyadic_length hD hab hbt hw)

private noncomputable def backConstant (Ds : ℝ) : ℝ :=
  2 + (Real.sqrt (4 * Real.pi) + 1 + 1 / (2 * Ds)) * (2 / Ds) + (1 + 1 / Ds)

private lemma backConstant_two_le {Ds : ℝ} (hD : 0 < Ds) :
    2 ≤ backConstant Ds := by
  unfold backConstant
  have h₁ : 0 ≤ (Real.sqrt (4 * Real.pi) + 1 + 1 / (2 * Ds)) * (2 / Ds) :=
    by positivity
  have h₂ : 0 ≤ 1 + 1 / Ds := by positivity
  linarith

private lemma backConstant_bound {Ds e : ℝ} (hD : 0 < Ds) (he : 0 ≤ e) :
    (Real.sqrt (4 * Real.pi) + 1 + e / (2 * Ds)) * (2 / Ds) + (1 + 1 / Ds) ≤
      backConstant Ds * (1 + e) := by
  let A := Real.sqrt (4 * Real.pi) + 1
  let B := 1 / (2 * Ds)
  let L := 2 / Ds
  let M := 1 + 1 / Ds
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hh : 0 ≤ 2 + B * L + (2 + A * L + M) * e := by positivity
  have heq : e / (2 * Ds) = B * e := by dsimp [B]; ring
  rw [heq]
  change (A + B * e) * L + M ≤ (2 + (A + B) * L + M) * (1 + e)
  linarith

/-- The Fisher information on a dyadic time interval. -/
private lemma back_fisher_dyadic {Ds bs T t y₀ e a b : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (hD : 0 < Ds) (he : 0 ≤ e)
    (h : BackDensity Ds bs T t y₀ β ψ)
    (hr : (∫⁻ s in Icc T t, ∫⁻ y,
      ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) ≤
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi) + 1 + e / (2 * Ds)) * (2 / Ds)))
    (ha : T ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hw : b = t ∧ t - a ≤ 1 ∨ 0 < t - b ∧ t - a ≤ 2 * (t - b)) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (backFisher ψ s y)) ≤
      ENNReal.ofReal (backConstant Ds * (1 + e)) := by
  have hsub : Icc a b ⊆ Icc T t := Icc_subset_Icc ha hbt
  have hm : Measurable (fun s => ENNReal.ofReal (1 / backScale Ds t s)) := by
    unfold backScale
    fun_prop
  calc
    _ ≤ ∫⁻ s in Icc a b,
        (∫⁻ y, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) +
          ENNReal.ofReal (1 / backScale Ds t s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact back_fisher_relative hD h (hsub hs)
    _ = (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (backRelative Ds bs t y₀ ψ s y)) +
        (∫⁻ s in Icc a b, ENNReal.ofReal (1 / backScale Ds t s)) :=
      lintegral_add_right _ hm
    _ ≤ ENNReal.ofReal ((Real.sqrt (4 * Real.pi) + 1 + e / (2 * Ds)) * (2 / Ds)) +
        ENNReal.ofReal (1 + 1 / Ds) :=
      add_le_add ((lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans hr)
        (back_dyadic_remainder hD hab hbt hw)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (backConstant_bound hD he)

private lemma back_limit_left {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) :
    Tendsto (ψ s) atBot (𝓝 0) := by
  obtain ⟨B, hB⟩ := h.decay
  have hu : ∀ᶠ y in atBot, ψ s y ≤ B * Real.exp y := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have hh := hB s hs y
    rw [abs_of_nonpos hy, neg_neg] at hh
    linarith [abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
  have ht : Tendsto (fun y : ℝ => B * Real.exp y) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul B)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun y => (h.pos s hs y).le) hu

/-- `ψ ^ 2` is at most the Fisher information, since the mass is one. -/
private lemma back_sup_pointwise {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t)
    (hfin : (∫⁻ y, ENNReal.ofReal (backFisher ψ s y)) ≠ ∞) (y : ℝ) :
    ψ s y ^ 2 ≤ (∫⁻ z, ENNReal.ofReal (backFisher ψ s z)).toReal := by
  let p := ψ s y
  let I := (∫⁻ z, ENNReal.ofReal (backFisher ψ s z)).toReal
  have hp := (back_slice h hs).continuous
  have hd := back_slice_dy_continuous h hs
  have hf := back_slice_fisher_continuous h hs
  have hpoint : ∀ z, 2 * p * dy ψ s z ≤ backFisher ψ s z + p ^ 2 * ψ s z := by
    intro z
    have hz := h.pos s hs z
    unfold backFisher
    rw [← sub_le_iff_le_add]
    apply (le_div_iff₀ hz).mpr
    nlinarith [sq_nonneg (dy ψ s z - p * ψ s z)]
  have hint : ∀ x ≤ y, 2 * p * (ψ s y - ψ s x) ≤ I + p ^ 2 := by
    intro x hxy
    have hfi : IntegrableOn (backFisher ψ s) (Icc x y) := hf.integrableOn_Icc
    have hdi : IntegrableOn (dy ψ s) (Icc x y) := hd.integrableOn_Icc
    have hpi : IntegrableOn (ψ s) (Icc x y) := hp.integrableOn_Icc
    have hn : ∀ z, 0 ≤ backFisher ψ s z :=
      fun z => div_nonneg (sq_nonneg _) (h.pos s hs z).le
    have hF : (∫ z in Icc x y, backFisher ψ s z) ≤ I := by
      have hle : (∫⁻ z in Icc x y, ENNReal.ofReal (backFisher ψ s z)) ≤
          ∫⁻ z, ENNReal.ofReal (backFisher ψ s z) :=
        setLIntegral_le_lintegral _ _
      have ht := ENNReal.toReal_mono hfin hle
      rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hn),
        ENNReal.toReal_ofReal (integral_nonneg hn)] at ht
      exact ht
    have hP : (∫ z in Icc x y, ψ s z) ≤ 1 :=
      (setIntegral_le_integral (h.mass s hs).1
        (Eventually.of_forall fun z => (h.pos s hs z).le)).trans (h.mass s hs).2.le
    have hD : (∫ z in Icc x y, dy ψ s z) = ψ s y - ψ s x := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => back_slice_deriv h hs z) (hd.intervalIntegrable _ _)
    have hi : (∫ z in Icc x y, 2 * p * dy ψ s z) ≤
        ∫ z in Icc x y, backFisher ψ s z + p ^ 2 * ψ s z :=
      integral_mono (hdi.const_mul _) (hfi.add (hpi.const_mul _)) hpoint
    rw [integral_const_mul, hD, integral_add hfi (hpi.const_mul _),
      integral_const_mul] at hi
    exact hi.trans (add_le_add hF (by
      simpa using mul_le_mul_of_nonneg_left hP (sq_nonneg p)))
  have ht : Tendsto (fun x => 2 * p * (ψ s y - ψ s x)) atBot
      (𝓝 (2 * p * (ψ s y - 0))) :=
    (tendsto_const_nhds.sub (back_limit_left h hs)).const_mul _
  have hh := le_of_tendsto ht (show ∀ᶠ x in atBot,
      2 * p * (ψ s y - ψ s x) ≤ I + p ^ 2 from
    (eventually_le_atBot y).mono hint)
  change p ^ 2 ≤ I
  change 2 * p * (p - 0) ≤ I + p ^ 2 at hh
  nlinarith

private lemma back_sup_fisher {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) :
    ENNReal.ofReal ((⨆ y, ψ s y) ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (backFisher ψ s y) := by
  by_cases hfin : (∫⁻ y, ENNReal.ofReal (backFisher ψ s y)) = ∞
  · rw [hfin]
    exact le_top
  let I := (∫⁻ y, ENNReal.ofReal (backFisher ψ s y)).toReal
  have hI : 0 ≤ I := ENNReal.toReal_nonneg
  have hub : ∀ y, ψ s y ≤ Real.sqrt I := by
    intro y
    have hsq := back_sup_pointwise h hs hfin y
    exact (Real.le_sqrt (h.pos s hs y).le hI).mpr hsq
  have hb : BddAbove (Set.range (ψ s)) := ⟨Real.sqrt I, by
    rintro _ ⟨y, rfl⟩
    exact hub y⟩
  have hsuple : (⨆ y, ψ s y) ≤ Real.sqrt I := ciSup_le hub
  have hsupn : 0 ≤ ⨆ y, ψ s y :=
    (h.pos s hs 0).le.trans (le_ciSup hb 0)
  have hsq : (⨆ y, ψ s y) ^ 2 ≤ I := by
    have hh := pow_le_pow_left₀ hsupn hsuple 2
    rwa [Real.sq_sqrt hI] at hh
  exact (ENNReal.ofReal_le_ofReal hsq).trans (ENNReal.ofReal_toReal_le)

private lemma back_sup_measurable {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    (hu : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ 2)
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    AEStronglyMeasurable (fun s => (⨆ y, ψ s y) ^ 2)
      (volume.restrict (Icc a b)) := by
  let u := fun s : ℝ => max a (min b s)
  have huc : Continuous u := by unfold u; fun_prop
  have hum : ∀ s, u s ∈ Icc T t := by
    intro s
    exact ⟨ha.trans (le_max_left _ _),
      max_le (hab.trans hbt) ((min_le_left _ _).trans hbt)⟩
  have hue : ∀ s ∈ Icc a b, u s = s := by
    intro s hs
    exact (congrArg (max a) (min_eq_right hs.2)).trans (max_eq_right hs.1)
  have hc : ∀ y, Continuous (fun s => ψ (u s) y) := by
    intro y
    have hm : MapsTo (fun s => (u s, y)) univ
        (Icc T t ×ˢ (univ : Set ℝ)) := fun _ _ => ⟨hum _, mem_univ _⟩
    exact continuousOn_univ.mp (h.smooth.continuousOn.comp
      (huc.prodMk continuous_const).continuousOn hm)
  have hb : ∀ s, BddAbove (Set.range (ψ (u s))) := by
    intro s
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hu _ (hum s) y
  have hl : LowerSemicontinuous (fun s => ⨆ y, ψ (u s) y) := by
    intro s r hr
    have hx : ∃ y, r < ψ (u s) y := by
      by_contra! hn
      exact (not_le_of_gt hr) (ciSup_le hn)
    obtain ⟨y, hy⟩ := hx
    filter_upwards [(hc y).continuousAt.eventually (lt_mem_nhds hy)] with x hx
    exact hx.trans_le (le_ciSup (hb x) y)
  apply (hl.measurable.pow_const 2).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [hue s hs]

private lemma back_fisher_time_measurable {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    AEStronglyMeasurable (fun s => ∫ y, backFisher ψ s y)
      (volume.restrict (Icc a b)) := by
  rcases (ha.trans (hab.trans hbt)).eq_or_lt with he | ht
  · have he' : a = b := by linarith
    subst b
    simp
  have hp : ContinuousOn (fun z : ℝ × ℝ => ψ z.1 z.2) (Icc T t ×ˢ univ) :=
    h.smooth.continuousOn
  have hd : ContinuousOn (fun z : ℝ × ℝ => dy ψ z.1 z.2) (Icc T t ×ˢ univ) :=
    (back_strip_gradient ht h.smooth).1
  have hc : ContinuousOn (Function.uncurry (backFisher ψ)) (Icc T t ×ˢ univ) :=
    (hd.pow 2).div hp (fun z hz => (h.pos _ hz.1 _).ne')
  obtain ⟨g, hg, he⟩ := back_strip_extend ht.le hc
  have hm : StronglyMeasurable (fun s => ∫ y, g s y) :=
    hg.stronglyMeasurable.integral_prod_right
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [he s (Icc_subset_Icc ha hbt hs)]

private lemma back_real_integral_bound {a b C : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hn : ∀ s ∈ Icc a b, 0 ≤ f s)
    (hi : (∫⁻ s in Icc a b, ENNReal.ofReal (f s)) ≤ ENNReal.ofReal C) :
    (∫ s in a..b, f s) ≤ C := by
  have hn' : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hn s hs
  have hf : IntegrableOn f (Icc a b) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ s in Icc a b, ‖f s‖ₑ) =
        ∫⁻ s in Icc a b, ENNReal.ofReal (f s) := by
      apply lintegral_congr_ae
      filter_upwards [hn'] with s hs
      exact Real.eNorm_of_nonneg hs
    rw [heq]
    exact hi.trans_lt ENNReal.ofReal_lt_top
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn'] at hi
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hi

private lemma back_real_fisher {Ds bs T t y₀ : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    {s : ℝ} (hs : s ∈ Icc T t) :
    ENNReal.ofReal (∫ y, backFisher ψ s y) ≤
      ∫⁻ y, ENNReal.ofReal (backFisher ψ s y) := by
  have hn : ∀ y, 0 ≤ backFisher ψ s y :=
    fun y => div_nonneg (sq_nonneg _) (h.pos s hs y).le
  have hm : AEStronglyMeasurable (backFisher ψ s) volume :=
    (back_slice_fisher_continuous h hs).aestronglyMeasurable
  by_cases hfin : (∫⁻ y, ENNReal.ofReal (backFisher ψ s y)) = ∞
  · rw [hfin]
    exact le_top
  have hi : Integrable (backFisher ψ s) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ y, ‖backFisher ψ s y‖ₑ) =
        ∫⁻ y, ENNReal.ofReal (backFisher ψ s y) := by
      apply lintegral_congr
      intro y
      exact Real.eNorm_of_nonneg (hn y)
    rw [heq]
    exact lt_top_iff_ne_top.mpr hfin
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)).le

private lemma back_real_dyadic {Ds bs T t y₀ C a b : ℝ}
    {β ψ : ℝ → ℝ → ℝ} (h : BackDensity Ds bs T t y₀ β ψ)
    (hu : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ 2)
    (ha : T ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hC : 0 ≤ C)
    (hi : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (backFisher ψ s y)) ≤
      ENNReal.ofReal C) :
    (∫ s in a..b, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ C ∧
    (∫ s in a..b, (⨆ y, ψ s y) ^ 2) ≤ C := by
  have hsub : Icc a b ⊆ Icc T t := Icc_subset_Icc ha hbt
  constructor
  · change (∫ s in a..b, ∫ y, backFisher ψ s y) ≤ C
    apply back_real_integral_bound hab hC (back_fisher_time_measurable h ha hab hbt)
    · intro s hs
      apply integral_nonneg
      intro y
      exact div_nonneg (sq_nonneg _) (h.pos s (hsub hs) y).le
    · apply le_trans _ hi
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact back_real_fisher h (hsub hs)
  · apply back_real_integral_bound hab hC (back_sup_measurable h hu ha hab hbt)
    · intro s _
      exact sq_nonneg _
    · apply le_trans _ hi
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact back_sup_fisher h (hsub hs)

/-- **Lemma 6.4.** Bounds for the density on dyadic time intervals, with constants that depend only on `Ds`, if `|β| ≤ κ`. -/
theorem backDensity_bounds {Ds : ℝ} (hD : 0 < Ds) : ∃ κ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (bs T t y₀ e : ℝ) (β ψ : ℝ → ℝ → ℝ), T < t →
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) → (∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ) → BackDensity Ds bs T t y₀ β ψ →
      ∫ s in T..t, ∫ y, ψ s y * β s y ^ 2 ≤ e → 0 ≤ e →
        (∀ s ∈ Icc T t, ∀ y, ψ s y ≤ C) ∧ ∀ s₁ s₂, T ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → (s₂ = t ∧ t - s₁ ≤ 1 ∨ 0 < t - s₂ ∧ t - s₁ ≤ 2 * (t - s₂)) →
          ∫ s in s₁..s₂, ∫ y, dy ψ s y ^ 2 / ψ s y ≤ C * (1 + e) ∧
          ∫ s in s₁..s₂, (⨆ y, ψ s y) ^ 2 ≤ C * (1 + e) := by
  have hC := backConstant_two_le hD
  refine ⟨Ds, hD, backConstant Ds, by linarith, ?_⟩
  intro bs T t y₀ e β ψ hT hβ hb h he he'
  have hu := back_uniform_bound hD hT hβ hb h
  have hr := back_relative_global hD hT hβ hb h he he'
  constructor
  · intro s hs y
    exact (hu s hs y).trans hC
  · intro s₁ s₂ hs₁ hs₁₂ hs₂ hw
    have hi := back_fisher_dyadic hD he' h hr hs₁ hs₁₂ hs₂ hw
    exact back_real_dyadic h hu hs₁ hs₁₂ hs₂
      (mul_nonneg (by linarith) (by linarith)) hi

end DiffusionWaves
