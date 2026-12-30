-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Defs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

private def diss (F : Flow) (t : ℝ) : ℝ :=
  sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t

private def high (F : Flow) (t : ℝ) : ℝ :=
  sq (dy^[3] F.u) t + sq (F.absDR 2) t

private def productSq (F : Flow) (t : ℝ) : ℝ :=
  ∫ y, F.absDU 1 t y ^ 2 * F.J t y ^ 2

private def forceSq (P : FluidPar) (F : Flow) (t : ℝ) : ℝ :=
  sq (dy (F.Ft P)) t + sq F.src t

private def gradSq (P : FluidPar) (F : Flow) (t : ℝ) : ℝ :=
  sq (dy (F.St P)) t

private def hessSq (P : FluidPar) (F : Flow) (t : ℝ) : ℝ :=
  sq (dy^[2] (F.St P)) t

private def cost (F : Flow) (n t : ℝ) : ℝ :=
  n ^ 2 * diss F t + high F t + sq (F.absDR 1) t + productSq F t

private def K (c : ℝ) : ℝ := c * (1 + c)

private lemma sq_nonneg' (k : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ sq k t :=
  integral_nonneg fun _ => sq_nonneg _

private lemma diss_nonneg (F : Flow) (t : ℝ) : 0 ≤ diss F t :=
  add_nonneg (add_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)) (sq_nonneg' _ _)

private lemma force_nonneg (P : FluidPar) (F : Flow) (t : ℝ) :
    0 ≤ forceSq P F t :=
  add_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)

private lemma K_pos {c : ℝ} (hc : 1 ≤ c) : 0 < K c := by
  unfold K
  have : 0 < c := by linarith
  positivity

private lemma le_K {c : ℝ} (hc : 1 ≤ c) : c ≤ K c := by
  unfold K
  nlinarith [sq_nonneg c]

private def L (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Integrable (fun x => f x ^ 2) volume

private lemma L.add {f g : ℝ → ℝ} (hf : L f) (hg : L g) :
    L (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  apply ((hf.2.add hg.2).const_mul 2).mono'
    ((hf.1.add hg.1).pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖(f x + g x) ^ 2‖ ≤ 2 * (f x ^ 2 + g x ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x + g x))]
  nlinarith [sq_nonneg (f x - g x)]

private lemma L.abs {f : ℝ → ℝ} (hf : L f) : L (fun x => |f x|) := by
  refine ⟨hf.1.abs, ?_⟩
  simpa only [sq_abs] using hf.2

private lemma L.scale {f : ℝ → ℝ} (hf : L f) (c : ℝ) :
    L (fun x => c * f x) := by
  refine ⟨continuous_const.mul hf.1, ?_⟩
  simpa only [mul_pow] using hf.2.const_mul (c ^ 2)

private lemma L.pair {f g : ℝ → ℝ} (hf : L f) (hg : L g) :
    Integrable (fun x => f x * g x) volume := by
  apply (hf.2.add hg.2).mono' (hf.1.mul hg.1).aestronglyMeasurable
  filter_upwards with x
  change ‖f x * g x‖ ≤ f x ^ 2 + g x ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x),
    sq_nonneg (f x), sq_nonneg (g x)]

private lemma L.mul_of_bound {f g : ℝ → ℝ} (hf : L f) (hg : L g)
    {B : ℝ} (hb : ∀ x, f x ^ 2 ≤ B) :
    L (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  apply (hg.2.const_mul B).mono' ((hf.1.mul hg.1).pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)

private lemma L.sq_le {f g : ℝ → ℝ} (hf : L f) (hg : L g)
    (h : ∀ x, |f x| ≤ g x) :
    (∫ x, f x ^ 2) ≤ ∫ x, g x ^ 2 := by
  apply integral_mono hf.2 hg.2
  intro x
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (h x) 2

private lemma tame_y {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ (⊤ : ℕ∞) (k t) := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (t, x)) :=
    contDiff_const.prodMk contDiff_id
  rw [← contDiffOn_univ]
  exact hk.1.comp he.contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)

private lemma smooth_fderiv_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) x := by
  exact hf.fderiv_right (by simp)

private lemma smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hd := smooth_fderiv_at (hf.contDiffAt (x := x))
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ f z 1) x
  exact hd.clm_apply contDiffAt_const

private lemma tame_y_iter {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((dy^[j] k) t) := by
  induction j with
  | zero => exact tame_y hk ht
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_deriv ih

private lemma tame_L {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    L ((dy^[j] k) t) := by
  obtain ⟨_, h⟩ := hk.2 0 j {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  exact ⟨(tame_y_iter hk ht j).continuous, (h t (mem_singleton t)).1⟩

private lemma tame_diff_y {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    Differentiable ℝ ((dy^[j] k) t) :=
  (tame_y_iter hk ht j).differentiable (by simp)

private lemma tame_has_y {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    {t : ℝ} (ht : t ∈ I) (j : ℕ) (y : ℝ) :
    HasDerivAt ((dy^[j] k) t) (dy (dy^[j] k) t y) y :=
  (tame_diff_y hk ht j y).hasDerivAt

private lemma tame_has_t {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    (ho : IsOpen I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (fun s => k s y) (dt k t y) t := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (s, y)) :=
    contDiff_id.prodMk contDiff_const
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => k s y) I :=
    hk.1.comp he.contDiffOn (fun s hs => ⟨hs, mem_univ y⟩)
  exact ((h.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt

private def Regular (I : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry k) (t, y)

private lemma tame_regular {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) (ho : IsOpen I) : Regular I k := by
  intro t ht y
  exact hk.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)

private lemma Regular.y_eq {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dy k t y = fderiv ℝ (Function.uncurry k) (t, y) (0, 1) := by
  have hd : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  exact (((hk t ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    y hd).deriv

private lemma Regular.t_eq {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt k t y = fderiv ℝ (Function.uncurry k) (t, y) (1, 0) := by
  have hd : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  exact (((hk t ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hd).deriv

private lemma Regular.partial {I : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : Regular I k) (ho : IsOpen I) (v : ℝ × ℝ)
    (he : ∀ t ∈ I, ∀ y, l t y = fderiv ℝ (Function.uncurry k) (t, y) v) :
    Regular I l := by
  intro t ht y
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (Function.uncurry k) z v) (t, y) :=
    (smooth_fderiv_at (hk t ht y)).clm_apply contDiffAt_const
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, y), z.1 ∈ I :=
    (continuous_fst.tendsto (t, y)) (ho.mem_nhds ht)
  filter_upwards [hn] with z hz
  exact he z.1 hz z.2

private lemma Regular.space {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) (ho : IsOpen I) : Regular I (dy k) :=
  hk.partial ho (0, 1) (fun _ ht => hk.y_eq ht)

private lemma Regular.time {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) (ho : IsOpen I) : Regular I (dt k) :=
  hk.partial ho (1, 0) (fun _ ht => hk.t_eq ht)

private lemma Regular.has_y {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (k t) (dy k t y) y := by
  rw [hk.y_eq ht y]
  have hd : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  exact ((hk t ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hd

private lemma Regular.has_t {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (fun s => k s y) (dt k t y) t := by
  rw [hk.t_eq ht y]
  have hd : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  exact ((hk t ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd

private lemma Regular.mixed {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Regular I k) (ho : IsOpen I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (fun s => dy k s y) (dy (dt k) t y) t := by
  let f := Function.uncurry k
  let D := fderiv ℝ f
  have hx : ContDiffAt ℝ (⊤ : ℕ∞) f (t, y) := hk t ht y
  have hd : DifferentiableAt ℝ D (t, y) :=
    (smooth_fderiv_at hx).differentiableAt (by simp)
  have et : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have ey : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have htD : HasDerivAt (fun s => D (s, y) (0, 1))
      (fderiv ℝ D (t, y) (1, 0) (0, 1)) t := by
    exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      t (hd.hasFDerivAt.comp_hasDerivAt t et)
  have hyD : HasDerivAt (fun x => D (t, x) (1, 0))
      (fderiv ℝ D (t, y) (0, 1) (1, 0)) y := by
    exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      y (hd.hasFDerivAt.comp_hasDerivAt y ey)
  have hy' : HasDerivAt (dt k t)
      (fderiv ℝ D (t, y) (0, 1) (1, 0)) y := by
    apply hyD.congr_of_eventuallyEq
    filter_upwards with x
    exact hk.t_eq ht x
  have hs : fderiv ℝ D (t, y) (1, 0) (0, 1) =
      fderiv ℝ D (t, y) (0, 1) (1, 0) :=
    hx.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  change HasDerivAt _ (deriv (dt k t) y) t
  rw [hy'.deriv, ← hs]
  apply htD.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht] with s hs'
  exact hk.y_eq hs' y

private lemma mixed_deriv {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) (ho : IsOpen I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (fun s => dy k s y) (dy (dt k) t y) t := by
  exact (tame_regular hk ho).mixed ho ht y

private lemma space_parts {f g f' g' : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (f' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x)
    (hf : L f) (hg : L g)
    (h₁ : Integrable (fun x => f x * g' x) volume)
    (h₂ : Integrable (fun x => f' x * g x) volume) :
    (∫ x, f x * g' x) = -(∫ x, f' x * g x) := by
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := g) (u' := f') (v' := g')
    (fun x _ => df x) (fun x _ => dg x) h₁ h₂ (hf.pair hg)

private lemma sobolev_sq {f g : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (hf : L f) (hg : L g) (x : ℝ) :
    f x ^ 2 ≤ (∫ y, f y ^ 2) + ∫ y, g y ^ 2 := by
  let u := fun y => f y ^ 2
  let v := fun y => 2 * (f y * g y)
  let w := fun y => f y ^ 2 + g y ^ 2
  have hu : Integrable u volume := hf.2
  have hv : Integrable v volume := (hf.pair hg).const_mul 2
  have hw : Integrable w volume := hf.2.add hg.2
  have du (y : ℝ) : HasDerivAt u (v y) y := by
    have hd := (df y).mul (df y)
    have he : v y = g y * f y + f y * g y := by
      unfold v
      ring
    rw [he]
    unfold u
    simp only [pow_two]
    exact hd
  have hmajor (y : ℝ) : ‖v y‖ ≤ w y := by
    unfold v w
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [sq_nonneg (f y - g y), sq_nonneg (f y + g y)]
  have hvar (a b : ℝ) (hab : a ≤ b) :
      ‖u b - u a‖ ≤ ∫ y, w y := by
    have he : (∫ y in a..b, v y) = u b - u a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => du y) hv.intervalIntegrable
    rw [← he, intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ y in Ioc a b, ‖v y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioc a b, w y :=
        integral_mono hv.norm.integrableOn hw.integrableOn hmajor
      _ ≤ ∫ y, w y :=
        setIntegral_le_integral hw
          (Filter.Eventually.of_forall fun y => by
            change 0 ≤ f y ^ 2 + g y ^ 2
            positivity)
  have hdiff (y : ℝ) : u x - u y ≤ ∫ z, w z := by
    rcases le_total y x with hy | hy
    · exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact hvar y x hy)
    · have he := hvar x y hy
      rw [norm_sub_rev] at he
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact he)
  have he : (∫ y, w y) = (∫ y, f y ^ 2) + ∫ y, g y ^ 2 :=
    integral_add hf.2 hg.2
  rw [← he]
  change u x ≤ _
  by_contra! hbad
  let d := u x - ∫ y, w y
  have hd : 0 < d := sub_pos.mpr hbad
  have hi : Integrable (fun _ : ℝ => d) volume := by
    apply hu.mono' aestronglyMeasurable_const
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos hd]
    unfold d
    linarith only [hdiff y]
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff.mp hi).resolve_left hd.ne'
  have hlt := hfin.measure_univ_lt_top
  simpa using hlt

private lemma interpolation {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) {t : ℝ} (ht : t ∈ I) (a b : ℝ) :
    2 * a * b * sq (dy k) t ≤
      a ^ 2 * sq k t + b ^ 2 * sq (dy^[2] k) t := by
  have h₀ : L (k t) := tame_L hk ht 0
  have h₁ : L (dy k t) := tame_L hk ht 1
  have h₂ : L ((dy^[2] k) t) := tame_L hk ht 2
  have hp : (∫ x, k t x * (dy^[2] k) t x) = -sq (dy k) t := by
    have h := space_parts (f := k t) (g := dy k t)
      (f' := dy k t) (g' := (dy^[2] k) t)
      (tame_has_y hk ht 0) (tame_has_y hk ht 1) h₀ h₁
      (h₀.pair h₂) (h₁.pair h₁)
    simpa only [sq, pow_two] using h
  have hmono :
      (∫ x, -(2 * a * b) * (k t x * (dy^[2] k) t x)) ≤
      ∫ x, (a ^ 2 * k t x ^ 2 + b ^ 2 * (dy^[2] k) t x ^ 2) := by
    apply integral_mono ((h₀.pair h₂).const_mul _)
      ((h₀.2.const_mul _).add (h₂.2.const_mul _))
    intro x
    change -(2 * a * b) * (k t x * (dy^[2] k) t x) ≤
      a ^ 2 * k t x ^ 2 + b ^ 2 * (dy^[2] k) t x ^ 2
    nlinarith only [sq_nonneg (a * k t x + b * (dy^[2] k) t x)]
  rw [integral_const_mul, hp, integral_add (h₀.2.const_mul _) (h₂.2.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  unfold sq at *
  linarith

private lemma fourth_deriv {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) {t : ℝ} (ht : t ∈ I)
    {B : ℝ} (hb : ∀ x, k t x ^ 2 ≤ B) :
    Integrable (fun x => dy k t x ^ 4) volume ∧
      (∫ x, dy k t x ^ 4) ≤ 9 * B * sq (dy^[2] k) t := by
  let v := dy k t
  let w := (dy^[2] k) t
  have h₀ : L (k t) := tame_L hk ht 0
  have h₁ : L v := tame_L hk ht 1
  have h₂ : L w := tame_L hk ht 2
  have dv : ∀ x, HasDerivAt v (w x) x := tame_has_y hk ht 1
  have bv := sobolev_sq dv h₁ h₂
  have hsq : L (fun x => v x ^ 2) := by
    simpa only [pow_two] using h₁.mul_of_bound h₁ bv
  have hcub : L (fun x => v x ^ 3) := by
    have h := h₁.mul_of_bound hsq bv
    have he : (fun x => v x ^ 3) = (fun x => v x * v x ^ 2) := by
      funext x
      ring
    rw [he]
    exact h
  have h4 : Integrable (fun x => v x ^ 4) volume := by
    simpa only [← pow_mul, show 2 * 2 = 4 by rfl] using hsq.2
  have ha : Integrable (fun x => k t x * (3 * v x ^ 2 * w x)) volume := by
    have h := (hsq.pair (h₀.mul_of_bound h₂ hb)).const_mul 3
    apply h.congr
    filter_upwards with x
    ring
  have hb4 : Integrable (fun x => v x * v x ^ 3) volume :=
    h₁.pair hcub
  have dc : ∀ x, HasDerivAt (fun z => v z ^ 3) (3 * v x ^ 2 * w x) x := by
    intro x
    have hd := (dv x).pow 3
    norm_num at hd
    exact hd
  have hp : (∫ x, k t x * (3 * v x ^ 2 * w x)) = -(∫ x, v x ^ 4) := by
    have h := space_parts (f := k t) (g := fun x => v x ^ 3)
      (f' := v) (g' := fun x => 3 * v x ^ 2 * w x)
      (tame_has_y hk ht 0) dc h₀ hcub ha hb4
    have he : (fun x => v x * v x ^ 3) = (fun x => v x ^ 4) := by
      funext x
      ring
    rw [he] at h
    exact h
  have hm :
      (∫ x, (-2 : ℝ) * (k t x * (3 * v x ^ 2 * w x))) ≤
      ∫ x, (v x ^ 4 + 9 * B * w x ^ 2) := by
    apply integral_mono (ha.const_mul _) (h4.add (h₂.2.const_mul _))
    intro x
    have hx := mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (w x))
    change (-2 : ℝ) * (k t x * (3 * v x ^ 2 * w x)) ≤
      v x ^ 4 + 9 * B * w x ^ 2
    nlinarith only [hx, sq_nonneg (v x ^ 2 + 3 * k t x * w x)]
  rw [integral_const_mul, hp, integral_add h4 (h₂.2.const_mul _),
    integral_const_mul] at hm
  refine ⟨h4, ?_⟩
  change (∫ x, v x ^ 4) ≤ 9 * B * ∫ x, w x ^ 2
  linarith

private lemma absDU_L {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    L (F.absDU j t) := by
  exact ((((tame_L h.tame_p ht j).abs.add
    (tame_L h.tame_u ht j).abs).add
    (tame_L h.tame_w₁ ht j).abs).add
    (tame_L h.tame_w₂ ht j).abs).add
    (tame_L h.tame_S ht j).abs

private lemma absDR_L {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    L (F.absDR j t) := by
  exact (((tame_L h.tame_Ru ht j).abs.add
    (tame_L h.tame_R₁ ht j).abs).add
    (tame_L h.tame_R₂ ht j).abs).add
    (tame_L h.tame_RS ht j).abs

private lemma dr_parts (F : Flow) (j : ℕ) (t : ℝ) :
    (∀ y, |(dy^[j] F.Ru) t y| ≤ F.absDR j t y) ∧
    (∀ y, |(dy^[j] F.R₁) t y| ≤ F.absDR j t y) ∧
    (∀ y, |(dy^[j] F.R₂) t y| ≤ F.absDR j t y) ∧
    (∀ y, |(dy^[j] F.RS) t y| ≤ F.absDR j t y) := by
  unfold Flow.absDR
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩ <;>
    linarith [abs_nonneg ((dy^[j] F.Ru) t y), abs_nonneg ((dy^[j] F.R₁) t y),
      abs_nonneg ((dy^[j] F.R₂) t y), abs_nonneg ((dy^[j] F.RS) t y)]

private lemma du_parts (F : Flow) (j : ℕ) (t : ℝ) :
    (∀ y, |(dy^[j] F.p') t y| ≤ F.absDU j t y) ∧
    (∀ y, |(dy^[j] F.u) t y| ≤ F.absDU j t y) ∧
    (∀ y, |(dy^[j] F.w₁) t y| ≤ F.absDU j t y) ∧
    (∀ y, |(dy^[j] F.w₂) t y| ≤ F.absDU j t y) ∧
    (∀ y, |(dy^[j] F.S) t y| ≤ F.absDU j t y) := by
  unfold Flow.absDU
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩ <;>
    linarith [abs_nonneg ((dy^[j] F.p') t y), abs_nonneg ((dy^[j] F.u) t y),
      abs_nonneg ((dy^[j] F.w₁) t y), abs_nonneg ((dy^[j] F.w₂) t y),
      abs_nonneg ((dy^[j] F.S) t y)]

private lemma four_sq (a b c d : ℝ) :
    (|a| + |b| + |c| + |d|) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h : (|a| + |b| + |c| + |d|) ^ 2 ≤
      4 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2 + |d| ^ 2) := by
    nlinarith only [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|),
      sq_nonneg (|a| - |d|), sq_nonneg (|b| - |c|),
      sq_nonneg (|b| - |d|), sq_nonneg (|c| - |d|)]
  simpa only [sq_abs] using h

private lemma dr_sq_upper {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    sq (F.absDR j) t ≤ 4 * (sq (dy^[j] F.Ru) t + sq (dy^[j] F.R₁) t +
      sq (dy^[j] F.R₂) t + sq (dy^[j] F.RS) t) := by
  have ha := (tame_L h.tame_Ru ht j).2
  have hb := (tame_L h.tame_R₁ ht j).2
  have hc := (tame_L h.tame_R₂ ht j).2
  have hd := (tame_L h.tame_RS ht j).2
  have hab : Integrable (fun x => (dy^[j] F.Ru) t x ^ 2 +
      (dy^[j] F.R₁) t x ^ 2) volume := ha.add hb
  have habc : Integrable (fun x => (dy^[j] F.Ru) t x ^ 2 +
      (dy^[j] F.R₁) t x ^ 2 + (dy^[j] F.R₂) t x ^ 2) volume := hab.add hc
  unfold sq
  rw [← integral_add ha hb, ← integral_add hab hc,
    ← integral_add habc hd, ← integral_const_mul]
  apply integral_mono (absDR_L h ht j).2 ((habc.add hd).const_mul _)
  intro x
  exact four_sq ((dy^[j] F.Ru) t x) ((dy^[j] F.R₁) t x)
    ((dy^[j] F.R₂) t x) ((dy^[j] F.RS) t x)

private lemma dr_interpolation {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * a * b * sq (F.absDR 1) t ≤
      16 * (a ^ 2 * diss F t + b ^ 2 * high F t) := by
  have hd : sq (F.absDR 0) t ≤ diss F t := by
    unfold diss
    linarith [sq_nonneg' (F.absDU 2) t, sq_nonneg' (F.absDR 1) t]
  have hh : sq (F.absDR 2) t ≤ high F t := by
    unfold high
    linarith [sq_nonneg' (dy^[3] F.u) t]
  have each (k : ℝ → ℝ → ℝ) (hk : Tame I k)
      (h₀ : ∀ y, |k t y| ≤ F.absDR 0 t y)
      (h₂ : ∀ y, |(dy^[2] k) t y| ≤ F.absDR 2 t y) :
      2 * a * b * sq (dy k) t ≤ a ^ 2 * diss F t + b ^ 2 * high F t := by
    have e₀ : sq k t ≤ sq (F.absDR 0) t :=
      (tame_L hk ht 0).sq_le (absDR_L h ht 0) h₀
    have e₂ : sq (dy^[2] k) t ≤ sq (F.absDR 2) t :=
      (tame_L hk ht 2).sq_le (absDR_L h ht 2) h₂
    exact (interpolation hk ht a b).trans
      (add_le_add (mul_le_mul_of_nonneg_left (e₀.trans hd) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (e₂.trans hh) (sq_nonneg _)))
  obtain ⟨u₀, v₀, w₀, s₀⟩ := dr_parts F 0 t
  obtain ⟨u₂, v₂, w₂, s₂⟩ := dr_parts F 2 t
  have hu := each F.Ru h.tame_Ru u₀ u₂
  have hv := each F.R₁ h.tame_R₁ v₀ v₂
  have hw := each F.R₂ h.tame_R₂ w₀ w₂
  have hs := each F.RS h.tame_RS s₀ s₂
  have hm := mul_le_mul_of_nonneg_left (dr_sq_upper h ht 1)
    (show 0 ≤ 2 * a * b by positivity)
  change 2 * a * b * sq (F.absDR 1) t ≤
    2 * a * b * (4 * (sq (dy F.Ru) t + sq (dy F.R₁) t +
      sq (dy F.R₂) t + sq (dy F.RS) t)) at hm
  linarith only [hm, hu, hv, hw, hs]

private lemma dr_pointwise {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    F.absDR 0 t x ^ 2 ≤ 16 * diss F t := by
  have each (k : ℝ → ℝ → ℝ) (hk : Tame I k)
      (h₀ : ∀ y, |k t y| ≤ F.absDR 0 t y)
      (h₁ : ∀ y, |dy k t y| ≤ F.absDR 1 t y) :
      k t x ^ 2 ≤ diss F t := by
    have e₀ : sq k t ≤ sq (F.absDR 0) t :=
      (tame_L hk ht 0).sq_le (absDR_L h ht 0) h₀
    have e₁ : sq (dy k) t ≤ sq (F.absDR 1) t :=
      (tame_L hk ht 1).sq_le (absDR_L h ht 1) h₁
    have eh : k t x ^ 2 ≤ sq k t + sq (dy k) t :=
      sobolev_sq (tame_has_y hk ht 0) (tame_L hk ht 0) (tame_L hk ht 1) x
    unfold diss
    linarith only [e₀, e₁, eh, sq_nonneg' (F.absDU 2) t]
  obtain ⟨u₀, v₀, w₀, s₀⟩ := dr_parts F 0 t
  obtain ⟨u₁, v₁, w₁, s₁⟩ := dr_parts F 1 t
  have hu := each F.Ru h.tame_Ru u₀ u₁
  have hv := each F.R₁ h.tame_R₁ v₀ v₁
  have hw := each F.R₂ h.tame_R₂ w₀ w₁
  have hs := each F.RS h.tame_RS s₀ s₁
  have he := four_sq (F.Ru t x) (F.R₁ t x) (F.R₂ t x) (F.RS t x)
  change (|F.Ru t x| + |F.R₁ t x| + |F.R₂ t x| + |F.RS t x|) ^ 2 ≤ _
  linarith only [he, hu, hv, hw, hs]

private def Fourth (f : ℝ → ℝ) (M : ℝ) : Prop :=
  Continuous f ∧ Integrable (fun x => f x ^ 4) volume ∧ (∫ x, f x ^ 4) ≤ M

private lemma Fourth.add {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Fourth f A) (hg : Fourth g B) :
    Fourth (fun x => f x + g x) (8 * (A + B)) := by
  have hp (x : ℝ) :
      (f x + g x) ^ 4 ≤ 8 * (f x ^ 4 + g x ^ 4) := by
    nlinarith only [sq_nonneg ((f x - g x) * (f x + g x)),
      sq_nonneg ((f x - g x) * f x), sq_nonneg ((f x - g x) * g x)]
  have hi : Integrable (fun x => 8 * (f x ^ 4 + g x ^ 4)) volume :=
    (hf.2.1.add hg.2.1).const_mul (8 : ℝ)
  have hj : Integrable (fun x => (f x + g x) ^ 4) volume := by
    apply hi.mono' ((hf.1.add hg.1).pow 4).aestronglyMeasurable
    filter_upwards with x
    change ‖(f x + g x) ^ 4‖ ≤ 8 * (f x ^ 4 + g x ^ 4)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (f x + g x) ^ 4)]
    exact hp x
  refine ⟨hf.1.add hg.1, hj, ?_⟩
  have hm := integral_mono hj hi hp
  rw [integral_const_mul, integral_add hf.2.1 hg.2.1] at hm
  linarith only [hm, hf.2.2, hg.2.2]

private lemma du_fourth {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I)
    {B : ℝ} (hb : ∀ x, F.absU t x ≤ B) :
    Fourth (F.absDU 1 t) (8776 * (9 * B ^ 2 * diss F t)) := by
  have each (k : ℝ → ℝ → ℝ) (hk : Tame I k)
      (h₀ : ∀ y, |k t y| ≤ F.absDU 0 t y)
      (h₂ : ∀ y, |(dy^[2] k) t y| ≤ F.absDU 2 t y) :
      Fourth (fun x => |dy k t x|) (9 * B ^ 2 * diss F t) := by
    have hkB (x : ℝ) : k t x ^ 2 ≤ B ^ 2 := by
      have hl : |k t x| ≤ B := (h₀ x).trans (hb x)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2
    obtain ⟨hi, he⟩ := fourth_deriv hk ht hkB
    have hn : sq (dy^[2] k) t ≤ diss F t := by
      have hm : sq (dy^[2] k) t ≤ sq (F.absDU 2) t :=
        (tame_L hk ht 2).sq_le (absDU_L h ht 2) h₂
      unfold diss
      linarith only [hm, sq_nonneg' (F.absDR 0) t, sq_nonneg' (F.absDR 1) t]
    have habs : (fun x => |dy k t x| ^ 4) = (fun x => dy k t x ^ 4) := by
      funext x
      rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
    refine ⟨(tame_L hk ht 1).1.abs, ?_, ?_⟩
    · rw [habs]
      exact hi
    · rw [habs]
      exact he.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  obtain ⟨p₀, u₀, v₀, w₀, s₀⟩ := du_parts F 0 t
  obtain ⟨p₂, u₂, v₂, w₂, s₂⟩ := du_parts F 2 t
  have hp := each F.p' h.tame_p p₀ p₂
  have hu := each F.u h.tame_u u₀ u₂
  have hv := each F.w₁ h.tame_w₁ v₀ v₂
  have hw := each F.w₂ h.tame_w₂ w₀ w₂
  have hs := each F.S h.tame_S s₀ s₂
  have hall := (((hp.add hu).add hv).add hw).add hs
  refine ⟨hall.1, hall.2.1, ?_⟩
  exact hall.2.2.trans_eq (by ring)

private def productC (c : ℝ) : ℝ :=
  2 * (8776 * (9 * c ^ 2) + 16 * K c)

private lemma productC_pos {c : ℝ} (hc : 1 ≤ c) : 0 < productC c := by
  have hk := K_pos hc
  unfold productC
  positivity

private lemma product_bound {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I)
    {c n : ℝ} (hu : ∀ x, F.absU t x ≤ c * n)
    (hs : sq (F.absDU 1) t ≤ K c * n ^ 2) :
    productSq F t ≤ productC c * n ^ 2 * diss F t := by
  have hf := du_fourth h ht hu
  have hl := absDU_L h ht 1
  have hr := absDR_L h ht 0
  have hp (x : ℝ) :
      F.absDU 1 t x ^ 2 * F.J t x ^ 2 ≤
        2 * (F.absDU 1 t x ^ 4 + 16 * diss F t * F.absDU 1 t x ^ 2) := by
    have he := mul_le_mul_of_nonneg_left (dr_pointwise h ht x)
      (sq_nonneg (F.absDU 1 t x))
    unfold Flow.J
    nlinarith only [he,
      sq_nonneg (F.absDU 1 t x ^ 2 - F.absDU 1 t x * F.absDR 0 t x)]
  have hi : Integrable (fun x => 2 * (F.absDU 1 t x ^ 4 +
      16 * diss F t * F.absDU 1 t x ^ 2)) volume :=
    (hf.2.1.add (hl.2.const_mul (16 * diss F t))).const_mul (2 : ℝ)
  have hj : Integrable (fun x => F.absDU 1 t x ^ 2 * F.J t x ^ 2) volume := by
    have hc : Continuous (F.J t) := hl.1.add hr.1
    apply hi.mono' ((hl.1.pow 2).mul (hc.pow 2)).aestronglyMeasurable
    filter_upwards with x
    change ‖F.absDU 1 t x ^ 2 * F.J t x ^ 2‖ ≤
      2 * (F.absDU 1 t x ^ 4 + 16 * diss F t * F.absDU 1 t x ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg (F.absDU 1 t x)) (sq_nonneg (F.J t x)))]
    exact hp x
  have hm := integral_mono hj hi hp
  rw [integral_const_mul, integral_add hf.2.1 (hl.2.const_mul _),
    integral_const_mul] at hm
  have hd := diss_nonneg F t
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * diss F t by positivity)
  unfold productSq productC
  unfold sq at he
  linarith only [hm, hf.2.2, he]

private lemma dy_st {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) :
    dy (F.St P) t = fun y => dy F.S t y + P.α * (dy^[2] F.u) t y := by
  funext y
  exact ((tame_has_y h.tame_S ht 0 y).add
    ((tame_has_y h.tame_u ht 1 y).const_mul P.α)).deriv

private lemma entropy_equation {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (F.St P) t y = P.α * (dy^[2] (F.St P)) t y +
      dy (F.Ft P) t y + F.src t y := by
  have htime : dt (F.St P) t y =
      dt F.S t y + P.α * dy (dt F.u) t y := by
    exact ((tame_has_t h.tame_S h.isOpen ht y).add
      ((mixed_deriv h.tame_u h.isOpen ht y).const_mul P.α)).deriv
  have hu : dt F.u t = fun x =>
      P.μ₁ * (dy^[2] F.u) t x + dy F.Ru t x - dy F.p t x := by
    funext x
    have hd : dy (fun s z => P.μ₁ * dy F.u s z + F.Ru s z) t x =
        P.μ₁ * (dy^[2] F.u) t x + dy F.Ru t x :=
      (((tame_has_y h.tame_u ht 1 x).const_mul P.μ₁).add
        (tame_has_y h.tame_Ru ht 0 x)).deriv
    have he := h.eq_u t ht x
    rw [hd] at he
    linarith
  have hp : ContDiff ℝ (⊤ : ℕ∞) (F.p t) := by
    have he : F.p t = fun x => F.p' t x + 1 := by
      funext x
      simp [Flow.p']
    rw [he]
    exact (tame_y h.tame_p ht).add contDiff_const
  have dp : Differentiable ℝ (F.p t) := hp.differentiable (by simp)
  have ddp : Differentiable ℝ (dy F.p t) :=
    (smooth_deriv hp).differentiable (by simp)
  let G : ℝ → ℝ := fun x =>
    P.α * (dy F.S t x + dy F.p t x / F.p t x) + F.RS t x
  have dG : Differentiable ℝ G :=
    (((tame_diff_y h.tame_S ht 1).add
      (ddp.div dp (fun x => (h.p_pos t ht x).ne'))).const_mul P.α).add
        (tame_diff_y h.tame_RS ht 0)
  have du : Differentiable ℝ (dt F.u t) := by
    rw [hu]
    exact (((tame_diff_y h.tame_u ht 2).const_mul P.μ₁).add
      (tame_diff_y h.tame_Ru ht 1)).sub ddp
  have ds : Differentiable ℝ (dy (F.St P) t) := by
    rw [dy_st h ht]
    exact (tame_diff_y h.tame_S ht 1).add
      ((tame_diff_y h.tame_u ht 2).const_mul P.α)
  have hflux : F.Ft P t = fun x =>
      G x + P.α * dt F.u t x - P.α * dy (F.St P) t x := by
    funext x
    rw [hu, dy_st h ht]
    simp only [Flow.Ft, G, div_eq_mul_inv]
    ring
  have hdflux : dy (F.Ft P) t y = deriv G y + P.α * dy (dt F.u) t y -
      P.α * (dy^[2] (F.St P)) t y := by
    change deriv (F.Ft P t) y = _
    rw [hflux]
    exact (((dG y).hasDerivAt.add ((du y).hasDerivAt.const_mul P.α)).sub
      ((ds y).hasDerivAt.const_mul P.α)).deriv
  have hS : dt F.S t y = deriv G y + F.src t y := h.eq_S t ht y
  rw [htime, hS, hdflux]
  ring

private lemma grad_bound {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) :
    gradSq P F t ≤ 2 * (1 + P.α ^ 2) *
      (sq (F.absDU 1) t + sq (F.absDU 2) t) := by
  have hs : L (dy F.S t) := tame_L h.tame_S ht 1
  have hu : L ((dy^[2] F.u) t) := tame_L h.tame_u ht 2
  have h₁ : sq (dy F.S) t ≤ sq (F.absDU 1) t :=
    hs.sq_le (absDU_L h ht 1) (du_parts F 1 t).2.2.2.2
  have h₂ : sq (dy^[2] F.u) t ≤ sq (F.absDU 2) t :=
    hu.sq_le (absDU_L h ht 2) (du_parts F 2 t).2.1
  have hm :
      (∫ x, (dy F.S t x + P.α * (dy^[2] F.u) t x) ^ 2) ≤
      ∫ x, 2 * (dy F.S t x ^ 2 + P.α ^ 2 * (dy^[2] F.u) t x ^ 2) := by
    apply integral_mono (hs.add (hu.scale P.α)).2
      ((hs.2.add (hu.2.const_mul _)).const_mul _)
    intro x
    change (dy F.S t x + P.α * (dy^[2] F.u) t x) ^ 2 ≤
      2 * (dy F.S t x ^ 2 + P.α ^ 2 * (dy^[2] F.u) t x ^ 2)
    nlinarith only [sq_nonneg (dy F.S t x - P.α * (dy^[2] F.u) t x)]
  rw [integral_const_mul, integral_add hs.2 (hu.2.const_mul _),
    integral_const_mul] at hm
  have he := mul_le_mul_of_nonneg_left h₂ (sq_nonneg P.α)
  have hn := mul_nonneg (sq_nonneg P.α) (sq_nonneg' (F.absDU 1) t)
  have hn' := sq_nonneg' (F.absDU 2) t
  unfold gradSq sq
  rw [dy_st h ht]
  unfold sq at h₁ he hn hn'
  linarith only [hm, h₁, he, hn, hn']

private def W (A : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry k) (A ×ˢ univ) ∧
    ∃ B : ℝ, ∀ t ∈ A, Integrable (fun x => k t x ^ 2) volume ∧ sq k t ≤ B

private lemma W.slice {A : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W A k) {t : ℝ} (ht : t ∈ A) : L (k t) := by
  obtain ⟨_, hb⟩ := hk.2
  refine ⟨?_, (hb t ht).1⟩
  rw [← continuousOn_univ]
  exact hk.1.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨ht, mem_univ x⟩)

private lemma W.congr {A : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : W A k) (he : ∀ t ∈ A, l t = k t) : W A l := by
  obtain ⟨B, hb⟩ := hk.2
  refine ⟨hk.1.congr ?_, B, ?_⟩
  · intro z hz
    exact congrFun (he z.1 hz.1) z.2
  · intro t ht
    unfold sq
    rw [he t ht]
    exact hb t ht

private lemma W.add {A : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : W A k) (hl : W A l) : W A (fun t x => k t x + l t x) := by
  obtain ⟨B, hb⟩ := hk.2
  obtain ⟨C, hc⟩ := hl.2
  refine ⟨hk.1.add hl.1, 2 * (B + C), ?_⟩
  intro t ht
  have h₁ := hk.slice ht
  have h₂ := hl.slice ht
  have h₃ := (h₁.add h₂).2
  refine ⟨h₃, ?_⟩
  have hm : (∫ x, (k t x + l t x) ^ 2) ≤
      ∫ x, 2 * (k t x ^ 2 + l t x ^ 2) := by
    apply integral_mono h₃ ((h₁.2.add h₂.2).const_mul _)
    intro x
    change (k t x + l t x) ^ 2 ≤ 2 * (k t x ^ 2 + l t x ^ 2)
    nlinarith only [sq_nonneg (k t x - l t x)]
  rw [integral_const_mul, integral_add h₁.2 h₂.2] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hb t ht).2 (hc t ht).2) (by norm_num))

private lemma W.scale {A : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W A k) (c : ℝ) : W A (fun t x => c * k t x) := by
  obtain ⟨B, hb⟩ := hk.2
  refine ⟨continuousOn_const.mul hk.1, c ^ 2 * B, ?_⟩
  intro t ht
  refine ⟨((hk.slice ht).scale c).2, ?_⟩
  unfold sq
  simp only [mul_pow, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb t ht).2 (sq_nonneg c)

private lemma W.abs {A : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W A k) : W A (fun t x => |k t x|) := by
  obtain ⟨B, hb⟩ := hk.2
  refine ⟨hk.1.abs, B, ?_⟩
  intro t ht
  simpa only [sq, sq_abs] using hb t ht

private lemma W.mul {A : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : W A k) (hl : W A l) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ t ∈ A, ∀ x, k t x ^ 2 ≤ M) :
    W A (fun t x => k t x * l t x) := by
  obtain ⟨B, hb⟩ := hl.2
  refine ⟨hk.1.mul hl.1, M * B, ?_⟩
  intro t ht
  have hg := hl.slice ht
  have hi := ((hk.slice ht).mul_of_bound hg (h t ht)).2
  refine ⟨hi, ?_⟩
  have he : (∫ x, (k t x * l t x) ^ 2) ≤ ∫ x, M * l t x ^ 2 := by
    apply integral_mono hi (hg.2.const_mul M)
    intro x
    change (k t x * l t x) ^ 2 ≤ M * l t x ^ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (h t ht x) (sq_nonneg _)
  rw [integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hb t ht).2 hm)

private lemma tame_W {I A : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) (ho : IsOpen I) (hi : A ⊆ I) (ha : IsCompact A)
    (m j : ℕ) : W A (dt^[m] (dy^[j] k)) := by
  have hy : Regular I (dy^[j] k) := by
    induction j with
    | zero => exact tame_regular hk ho
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.space ho
  have hr : Regular I (dt^[m] (dy^[j] k)) := by
    induction m with
    | zero => exact hy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.time ho
  refine ⟨?_, hk.2 m j A hi ha⟩
  intro z hz
  exact (hr z.1 (hi hz.1) z.2).continuousAt.continuousWithinAt

private lemma tame_uniform {I A : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) (hi : A ⊆ I) (ha : IsCompact A) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ A, ∀ x, (dy^[j] k) t x ^ 2 ≤ B := by
  obtain ⟨B, hb⟩ := hk.2 0 j A hi ha
  obtain ⟨C, hc⟩ := hk.2 0 (j + 1) A hi ha
  refine ⟨max 0 (B + C), le_max_left _ _, ?_⟩
  intro t ht x
  have hd := sobolev_sq (tame_has_y hk (hi ht) j)
    (tame_L hk (hi ht) j)
    (g := dy (dy^[j] k) t)
    (by
      have he := tame_L hk (hi ht) (j + 1)
      rw [Function.iterate_succ_apply'] at he
      exact he) x
  have h₁ : sq (dy^[j] k) t ≤ B := (hb t ht).2
  have h₂ : sq (dy^[j + 1] k) t ≤ C := (hc t ht).2
  rw [Function.iterate_succ_apply'] at h₂
  exact hd.trans ((add_le_add h₁ h₂).trans (le_max_right _ _))

private lemma absDU_W {P : FluidPar} {F : Flow} {I A : Set ℝ}
    (h : F.Solves P I) (hi : A ⊆ I) (ha : IsCompact A) (j : ℕ) :
    W A (F.absDU j) := by
  exact ((((tame_W h.tame_p h.isOpen hi ha 0 j).abs.add
    (tame_W h.tame_u h.isOpen hi ha 0 j).abs).add
    (tame_W h.tame_w₁ h.isOpen hi ha 0 j).abs).add
    (tame_W h.tame_w₂ h.isOpen hi ha 0 j).abs).add
    (tame_W h.tame_S h.isOpen hi ha 0 j).abs

private lemma absDR_W {P : FluidPar} {F : Flow} {I A : Set ℝ}
    (h : F.Solves P I) (hi : A ⊆ I) (ha : IsCompact A) (j : ℕ) :
    W A (F.absDR j) := by
  exact (((tame_W h.tame_Ru h.isOpen hi ha 0 j).abs.add
    (tame_W h.tame_R₁ h.isOpen hi ha 0 j).abs).add
    (tame_W h.tame_R₂ h.isOpen hi ha 0 j).abs).add
    (tame_W h.tame_RS h.isOpen hi ha 0 j).abs

private lemma product_W {P : FluidPar} {F : Flow} {I A : Set ℝ}
    (h : F.Solves P I) (hi : A ⊆ I) (ha : IsCompact A) :
    W A (fun t x => F.absDU 1 t x * F.J t x) := by
  obtain ⟨B₁, hb₁, h₁⟩ := tame_uniform h.tame_p hi ha 1
  obtain ⟨B₂, hb₂, h₂⟩ := tame_uniform h.tame_u hi ha 1
  obtain ⟨B₃, hb₃, h₃⟩ := tame_uniform h.tame_w₁ hi ha 1
  obtain ⟨B₄, hb₄, h₄⟩ := tame_uniform h.tame_w₂ hi ha 1
  obtain ⟨B₅, hb₅, h₅⟩ := tame_uniform h.tame_S hi ha 1
  have hu := absDU_W h hi ha 1
  have hj : W A F.J := hu.add (absDR_W h hi ha 0)
  apply hu.mul hj (M := 8 * (B₁ + B₂ + B₃ + B₄ + B₅)) (by positivity)
  intro t ht x
  let a := (dy^[1] F.p') t x
  let b := (dy^[1] F.u) t x
  let c := (dy^[1] F.w₁) t x
  let d := (dy^[1] F.w₂) t x
  let e := (dy^[1] F.S) t x
  have hh : (|a| + |b| + |c| + |d| + |e|) ^ 2 ≤
      2 * ((|a| + |b| + |c| + |d|) ^ 2 + e ^ 2) := by
    have hs := sq_nonneg (|a| + |b| + |c| + |d| - |e|)
    have he := sq_abs e
    nlinarith only [hs, he]
  change (|a| + |b| + |c| + |d| + |e|) ^ 2 ≤ _
  have ha' : a ^ 2 ≤ B₁ := h₁ t ht x
  have hb' : b ^ 2 ≤ B₂ := h₂ t ht x
  have hc' : c ^ 2 ≤ B₃ := h₃ t ht x
  have hd' : d ^ 2 ≤ B₄ := h₄ t ht x
  have he' : e ^ 2 ≤ B₅ := h₅ t ht x
  linarith only [hh, four_sq a b c d, ha', hb', hc', hd', he', hb₅]

private lemma st_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) : Regular I (F.St P) := by
  intro t ht y
  exact (tame_regular h.tame_S h.isOpen t ht y).add
    (contDiffAt_const.mul
      ((tame_regular h.tame_u h.isOpen).space h.isOpen t ht y))

private lemma hess_st {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) :
    (dy^[2] (F.St P)) t =
      fun y => (dy^[2] F.S) t y + P.α * (dy^[3] F.u) t y := by
  funext y
  change deriv (dy (F.St P) t) y = _
  rw [dy_st h ht]
  exact ((tame_has_y h.tame_S ht 1 y).add
    ((tame_has_y h.tame_u ht 2 y).const_mul P.α)).deriv

private lemma st_windows {P : FluidPar} {F : Flow} {I A : Set ℝ}
    (h : F.Solves P I) (hi : A ⊆ I) (ha : IsCompact A) :
    W A (dy (F.St P)) ∧ W A (dy^[2] (F.St P)) ∧
    W A (dt (F.St P)) ∧ W A (dt (dy (F.St P))) := by
  have ws (m j : ℕ) := tame_W h.tame_S h.isOpen hi ha m j
  have wu (m j : ℕ) := tame_W h.tame_u h.isOpen hi ha m j
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((ws 0 1).add ((wu 0 2).scale P.α)).congr
      (fun _ ht => dy_st h (hi ht))
  · exact ((ws 0 2).add ((wu 0 3).scale P.α)).congr
      (fun _ ht => hess_st h (hi ht))
  · apply ((ws 1 0).add ((wu 1 1).scale P.α)).congr
    intro t ht
    funext x
    exact ((tame_has_t h.tame_S h.isOpen (hi ht) x).add
      (((tame_regular h.tame_u h.isOpen).space h.isOpen).has_t
        (hi ht) x |>.const_mul P.α)).deriv
  · apply ((ws 1 1).add ((wu 1 2).scale P.α)).congr
    intro t ht
    funext x
    have hs := ((tame_regular h.tame_S h.isOpen).space h.isOpen).has_t (hi ht) x
    have hu := (((tame_regular h.tame_u h.isOpen).space h.isOpen).space
      h.isOpen).has_t (hi ht) x
    have hd := hs.add (hu.const_mul P.α)
    apply HasDerivAt.deriv
    apply hd.congr_of_eventuallyEq
    filter_upwards [h.isOpen.mem_nhds (hi ht)] with s hs'
    exact congrFun (dy_st h hs') x

private lemma flux_W {P : FluidPar} {F : Flow} {I A : Set ℝ}
    (h : F.Solves P I) (hi : A ⊆ I) (ha : IsCompact A) :
    W A (dy (F.Ft P)) := by
  obtain ⟨_, hw, hu, _⟩ := st_windows h hi ha
  have hs : W A F.src := tame_W h.tame_src h.isOpen hi ha 0 0
  apply ((hu.add (hw.scale (-P.α))).add (hs.scale (-1))).congr
  intro t ht
  funext x
  have he := entropy_equation h (hi ht) x
  linarith only [he]

private lemma W.meas {a b : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W (Icc a b) k) :
    AEStronglyMeasurable (Function.uncurry k)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod (volume : Measure ℝ)) := by
  have hc : ContinuousOn (Function.uncurry k) (Ioc a b ×ˢ (univ : Set ℝ)) :=
    hk.1.mono (fun _ hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩)
  have hm : AEStronglyMeasurable (Function.uncurry k)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Ioc a b ×ˢ (univ : Set ℝ))) :=
    hc.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hm
  exact hm

private lemma W.sq_prod {a b : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W (Icc a b) k) (hab : a ≤ b) :
    Integrable (fun z : ℝ × ℝ => k z.1 z.2 ^ 2)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod (volume : Measure ℝ)) := by
  obtain ⟨B, hb⟩ := hk.2
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => k z.1 z.2 ^ 2)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod (volume : Measure ℝ)) :=
    hk.meas.pow 2
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hb t ⟨ht.1.le, ht.2⟩).1
  · have hc : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc a b)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp intervalIntegrable_const
    apply hc.mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖∫ x, ‖k t x ^ 2‖‖ ≤ B
    have he : (fun x => ‖k t x ^ 2‖) = (fun x => k t x ^ 2) := by
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (k t x))]
    rw [he, Real.norm_eq_abs]
    change |sq k t| ≤ B
    rw [abs_of_nonneg (sq_nonneg' k t)]
    exact (hb t ⟨ht.1.le, ht.2⟩).2

private lemma W.time_integrable {a b : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W (Icc a b) k) (hab : a ≤ b) :
    IntervalIntegrable (sq k) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hk.sq_prod hab).integral_prod_left

private lemma W.pair_prod {a b : ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : W (Icc a b) k) (hl : W (Icc a b) l) (hab : a ≤ b) :
    Integrable (fun z : ℝ × ℝ => k z.1 z.2 * l z.1 z.2)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod (volume : Measure ℝ)) := by
  apply ((hk.sq_prod hab).add (hl.sq_prod hab)).mono' (hk.meas.mul hl.meas)
  filter_upwards with z
  change ‖k z.1 z.2 * l z.1 z.2‖ ≤ k z.1 z.2 ^ 2 + l z.1 z.2 ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith only [sq_nonneg (k z.1 z.2 - l z.1 z.2),
    sq_nonneg (k z.1 z.2 + l z.1 z.2), sq_nonneg (k z.1 z.2),
    sq_nonneg (l z.1 z.2)]

private lemma pressure_y {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (F.p t) (dy F.p' t x) x := by
  have he : F.p t = fun y => F.p' t y + 1 := by
    funext y
    simp [Flow.p']
  rw [he]
  exact (tame_has_y h.tame_p ht 0 x).add_const 1

private lemma flux_deriv {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dy (F.Ft P) t x =
      -(P.α * (F.p t x)⁻¹ ^ 2) * dy F.p' t x ^ 2 +
      P.α * ((F.p t x)⁻¹ - 1) * (dy^[2] F.p') t x +
      dy F.RS t x + P.α * (P.μ₁ - P.α) * (dy^[3] F.u) t x +
      P.α * (dy^[2] F.Ru) t x := by
  have hp : dy F.p t = dy F.p' t := by
    funext y
    exact (pressure_y h ht y).deriv
  have he : F.Ft P t = fun y =>
      P.α * ((F.p t y)⁻¹ - 1) * dy F.p' t y + F.RS t y +
      P.α * (P.μ₁ - P.α) * (dy^[2] F.u) t y + P.α * dy F.Ru t y := by
    funext y
    unfold Flow.Ft
    rw [hp]
  have dp := ((pressure_y h ht x).inv (h.p_pos t ht x).ne').sub_const 1
  have hd := ((((dp.const_mul P.α).mul (tame_has_y h.tame_p ht 1 x)).add
    (tame_has_y h.tame_RS ht 0 x)).add
    ((tame_has_y h.tame_u ht 2 x).const_mul (P.α * (P.μ₁ - P.α)))).add
    ((tame_has_y h.tame_Ru ht 1 x).const_mul P.α)
  change deriv (F.Ft P t) x = _
  rw [he]
  apply hd.deriv.trans
  change P.α * (-dy F.p' t x / F.p t x ^ 2) * dy F.p' t x +
      P.α * ((F.p t x)⁻¹ - 1) * (dy^[2] F.p') t x +
      dy F.RS t x + P.α * (P.μ₁ - P.α) * (dy^[3] F.u) t x +
      P.α * (dy^[2] F.Ru) t x = _
  simp only [div_eq_mul_inv, inv_pow]
  ring

private lemma five_sq (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (a - e), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

private lemma sq_mul_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : y ^ 2 ≤ B) :
    (x * y) ^ 2 ≤ A ^ 2 * B := by
  have ha : x ^ 2 ≤ A ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [mul_pow]
  exact mul_le_mul ha hy (sq_nonneg _) (sq_nonneg _)

private def forceC (P : FluidPar) (c : ℝ) : ℝ :=
  5 * ((4 * P.α) ^ 2 + (2 * P.α * c) ^ 2 + 1 +
    (P.α * (P.μ₁ - P.α)) ^ 2 + P.α ^ 2) + c ^ 2

private def density (F : Flow) (n t x : ℝ) : ℝ :=
  n ^ 2 * (F.absDU 2 t x ^ 2 + F.absDR 0 t x ^ 2 + F.absDR 1 t x ^ 2) +
  ((dy^[3] F.u) t x ^ 2 + F.absDR 2 t x ^ 2) + F.absDR 1 t x ^ 2 +
  F.absDU 1 t x ^ 2 * F.J t x ^ 2

private lemma force_point {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I)
    {c n : ℝ} (hc : 1 ≤ c) (hn : 0 ≤ n) (hsmall : c * n ≤ 1 / 2)
    (hu : ∀ y, F.absU t y ≤ c * n)
    (hs : ∀ y, |F.src t y| ≤ c * (F.absDU 1 t y * F.J t y)) (x : ℝ) :
    dy (F.Ft P) t x ^ 2 + F.src t x ^ 2 ≤ forceC P c * density F n t x := by
  let Q := density F n t x
  have ha := P.α_pos
  have hc' : 0 ≤ c := by linarith
  have hp' : |F.p t x - 1| ≤ c * n :=
    ((du_parts F 0 t).1 x).trans (hu x)
  have hp : 1 / 2 ≤ F.p t x := by
    linarith [(abs_le.mp hp').1]
  have hp₀ := h.p_pos t ht x
  have hinv : |(F.p t x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp₀), ← one_div, div_le_iff₀ hp₀]
    linarith
  have hinv' : |(F.p t x)⁻¹ - 1| ≤ 2 * (c * n) := by
    have he : (F.p t x)⁻¹ - 1 = -(F.p t x - 1) * (F.p t x)⁻¹ := by
      field_simp
      ring
    rw [he, abs_mul, abs_neg, mul_comm]
    exact mul_le_mul hinv hp' (abs_nonneg _) (by norm_num)
  have hv : 0 ≤ F.absDU 1 t x :=
    (abs_nonneg _).trans ((du_parts F 1 t).1 x)
  have hr : 0 ≤ F.absDR 0 t x :=
    (abs_nonneg _).trans ((dr_parts F 0 t).1 x)
  have hj : F.absDU 1 t x ≤ F.J t x := le_add_of_nonneg_right hr
  have hp₁ : |dy F.p' t x| ≤ F.absDU 1 t x := (du_parts F 1 t).1 x
  have hp₂ : |(dy^[2] F.p') t x| ≤ F.absDU 2 t x := (du_parts F 2 t).1 x
  have hs₁ : |dy F.RS t x| ≤ F.absDR 1 t x := (dr_parts F 1 t).2.2.2 x
  have hr₂ : |(dy^[2] F.Ru) t x| ≤ F.absDR 2 t x := (dr_parts F 2 t).1 x
  have hq₁ : F.absDU 1 t x ^ 2 * F.J t x ^ 2 ≤ Q := by
    unfold Q density
    exact le_add_of_nonneg_left (by positivity)
  have hq₂ : n ^ 2 * F.absDU 2 t x ^ 2 ≤ Q := by
    unfold Q density
    have h₀ := mul_nonneg (sq_nonneg n) (sq_nonneg (F.absDR 0 t x))
    have h₁ := mul_nonneg (sq_nonneg n) (sq_nonneg (F.absDR 1 t x))
    linarith only [h₀, h₁, sq_nonneg ((dy^[3] F.u) t x),
      sq_nonneg (F.absDR 2 t x), sq_nonneg (F.absDR 1 t x),
      mul_nonneg (sq_nonneg (F.absDU 1 t x)) (sq_nonneg (F.J t x))]
  have hq₃ : F.absDR 1 t x ^ 2 ≤ Q := by
    unfold Q density
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hq₄ : (dy^[3] F.u) t x ^ 2 ≤ Q := by
    unfold Q density
    exact (((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans
      (le_add_of_nonneg_right (by positivity))
  have hq₅ : F.absDR 2 t x ^ 2 ≤ Q := by
    unfold Q density
    exact (((le_add_of_nonneg_left (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans
      (le_add_of_nonneg_right (by positivity))
  have hv₁ : dy F.p' t x ^ 2 ≤ F.absDU 1 t x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp₁ 2
  have hv₂ : dy F.p' t x ^ 2 ≤ F.J t x ^ 2 :=
    hv₁.trans (pow_le_pow_left₀ hv hj 2)
  have h₁ : (-(P.α * (F.p t x)⁻¹ ^ 2) * dy F.p' t x ^ 2) ^ 2 ≤
      (4 * P.α) ^ 2 * Q := by
    apply sq_mul_bound
    · rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ P.α * (F.p t x)⁻¹ ^ 2)]
      have he : (F.p t x)⁻¹ ^ 2 ≤ 2 ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hinv 2
      linarith only [mul_le_mul_of_nonneg_left he ha.le]
    · rw [pow_two (dy F.p' t x ^ 2)]
      exact (mul_le_mul hv₁ hv₂ (sq_nonneg _) (sq_nonneg _)).trans hq₁
  have h₂ : (P.α * ((F.p t x)⁻¹ - 1) * (dy^[2] F.p') t x) ^ 2 ≤
      (2 * P.α * c) ^ 2 * Q := by
    have he : |P.α * ((F.p t x)⁻¹ - 1)| ≤ 2 * P.α * c * n := by
      rw [abs_mul, abs_of_pos ha]
      linarith only [mul_le_mul_of_nonneg_left hinv' ha.le]
    have he' : (dy^[2] F.p') t x ^ 2 ≤ F.absDU 2 t x ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp₂ 2
    exact (sq_mul_bound he he').trans (by
      linarith only [mul_le_mul_of_nonneg_left hq₂ (sq_nonneg (2 * P.α * c))])
  have h₃ : dy F.RS t x ^ 2 ≤ Q := by
    have he : dy F.RS t x ^ 2 ≤ F.absDR 1 t x ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs₁ 2
    exact he.trans hq₃
  have h₄ : (P.α * (P.μ₁ - P.α) * (dy^[3] F.u) t x) ^ 2 ≤
      (P.α * (P.μ₁ - P.α)) ^ 2 * Q := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hq₄ (sq_nonneg _)
  have h₅ : (P.α * (dy^[2] F.Ru) t x) ^ 2 ≤ P.α ^ 2 * Q := by
    have he : (dy^[2] F.Ru) t x ^ 2 ≤ F.absDR 2 t x ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr₂ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (he.trans hq₅) (sq_nonneg _)
  have h₆ : F.src t x ^ 2 ≤ c ^ 2 * Q := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (hs x) 2
    rw [sq_abs, mul_pow, mul_pow] at he
    exact he.trans (mul_le_mul_of_nonneg_left hq₁ (sq_nonneg _))
  have hsum := five_sq (-(P.α * (F.p t x)⁻¹ ^ 2) * dy F.p' t x ^ 2)
    (P.α * ((F.p t x)⁻¹ - 1) * (dy^[2] F.p') t x) (dy F.RS t x)
    (P.α * (P.μ₁ - P.α) * (dy^[3] F.u) t x) (P.α * (dy^[2] F.Ru) t x)
  rw [flux_deriv h ht]
  change _ ≤ forceC P c * Q
  unfold forceC
  linarith only [hsum, h₁, h₂, h₃, h₄, h₅, h₆]

private lemma density_integral {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (n : ℝ) :
    Integrable (density F n t) volume ∧
    (∫ x, density F n t x) = cost F n t := by
  have ha := (absDU_L h ht 2).2
  have hb := (absDR_L h ht 0).2
  have hc := (absDR_L h ht 1).2
  have hd := (tame_L h.tame_u ht 3).2
  have he := (absDR_L h ht 2).2
  have hw := ((product_W h (singleton_subset_iff.mpr ht)
    isCompact_singleton).slice (mem_singleton t)).2
  have hf : Integrable (fun x => F.absDU 1 t x ^ 2 * F.J t x ^ 2) volume := by
    simpa only [mul_pow] using hw
  have hab : Integrable (fun x => F.absDU 2 t x ^ 2 + F.absDR 0 t x ^ 2)
      volume := ha.add hb
  have habc : Integrable (fun x => F.absDU 2 t x ^ 2 + F.absDR 0 t x ^ 2 +
      F.absDR 1 t x ^ 2) volume := hab.add hc
  have hde : Integrable (fun x => (dy^[3] F.u) t x ^ 2 + F.absDR 2 t x ^ 2)
      volume := hd.add he
  have hg : Integrable (fun x => n ^ 2 * (F.absDU 2 t x ^ 2 +
      F.absDR 0 t x ^ 2 + F.absDR 1 t x ^ 2) +
      ((dy^[3] F.u) t x ^ 2 + F.absDR 2 t x ^ 2)) volume :=
    (habc.const_mul _).add hde
  have hh : Integrable (fun x => n ^ 2 * (F.absDU 2 t x ^ 2 +
      F.absDR 0 t x ^ 2 + F.absDR 1 t x ^ 2) +
      ((dy^[3] F.u) t x ^ 2 + F.absDR 2 t x ^ 2) + F.absDR 1 t x ^ 2)
      volume := hg.add hc
  refine ⟨hh.add hf, ?_⟩
  unfold density cost diss high productSq sq
  rw [integral_add hh hf, integral_add hg hc,
    integral_add (habc.const_mul _) hde, integral_const_mul,
    integral_add hab hc, integral_add ha hb, integral_add hd he]

private lemma force_bound (P : FluidPar) {c : ℝ} (hc : 1 ≤ c) :
    ∃ B > (0 : ℝ), ∀ (F : Flow) (I : Set ℝ), F.Solves P I →
      ∀ t ∈ I, ∀ n : ℝ, 0 ≤ n → c * n ≤ 1 / 2 →
      (∀ y, F.absU t y ≤ c * n) →
      (∀ y, |F.src t y| ≤ c * (F.absDU 1 t y * F.J t y)) →
      forceSq P F t ≤ B * cost F n t := by
  have hc' : 0 < c := by linarith
  refine ⟨forceC P c, by unfold forceC; positivity, ?_⟩
  intro F I h t ht n hn hsmall hu hs
  have hf := ((flux_W h (singleton_subset_iff.mpr ht)
    isCompact_singleton).slice (mem_singleton t)).2
  have hg : Integrable (fun x => F.src t x ^ 2) volume :=
    (tame_L h.tame_src ht 0).2
  obtain ⟨hi, he⟩ := density_integral h ht n
  have hm : (∫ x, dy (F.Ft P) t x ^ 2 + F.src t x ^ 2) ≤
      ∫ x, forceC P c * density F n t x :=
    integral_mono (hf.add hg) (hi.const_mul _) (force_point h ht hc hn hsmall hu hs)
  rw [integral_add hf hg, integral_const_mul, he] at hm
  exact hm

private lemma time_integrability {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hp : ∀ t ∈ Icc a b, ∀ y, 1 / 2 ≤ F.p t y) :
    IntervalIntegrable (diss F) volume a b ∧
    IntervalIntegrable (high F) volume a b ∧
    IntervalIntegrable (sq (F.absDR 1)) volume a b ∧
    IntervalIntegrable (productSq F) volume a b ∧
    IntervalIntegrable (forceSq P F) volume a b ∧
    IntervalIntegrable (hessSq P F) volume a b := by
  have hu := (absDU_W h hi isCompact_Icc 2).time_integrable hab
  have hr₀ := (absDR_W h hi isCompact_Icc 0).time_integrable hab
  have hr₁ := (absDR_W h hi isCompact_Icc 1).time_integrable hab
  have hr₂ := (absDR_W h hi isCompact_Icc 2).time_integrable hab
  have hu₃ := (tame_W h.tame_u h.isOpen hi isCompact_Icc 0 3).time_integrable hab
  have hs := (tame_W h.tame_src h.isOpen hi isCompact_Icc 0 0).time_integrable hab
  have hf := (flux_W h hi isCompact_Icc).time_integrable hab
  have hh := (st_windows h hi isCompact_Icc).2.1.time_integrable hab
  have hw := (product_W h hi isCompact_Icc).time_integrable hab
  have he : productSq F = sq (fun t x => F.absDU 1 t x * F.J t x) := by
    funext t
    unfold productSq sq
    simp only [mul_pow]
  rw [he]
  exact ⟨(hu.add hr₀).add hr₁, hu₃.add hr₂, hr₁, hw, hf.add hs, hh⟩

private lemma W.time_cont {a b : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : W (Icc a b) k) (x : ℝ) :
    ContinuousOn (fun t => k t x) (Icc a b) := by
  exact hk.1.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => ⟨ht, mem_univ x⟩)

private lemma sq_change {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hr : Regular I k) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hk : W (Icc a b) k) (hd : W (Icc a b) (dt k)) :
    IntervalIntegrable (fun t => ∫ x, 2 * (k t x * dt k t x)) volume a b ∧
    (∫ t in a..b, ∫ x, 2 * (k t x * dt k t x)) = sq k b - sq k a := by
  let f := fun t x => 2 * (k t x * dt k t x)
  have hp : Integrable (Function.uncurry f)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod (volume : Measure ℝ)) :=
    (hk.pair_prod hd hab).const_mul 2
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hp.integral_prod_left
  · have hft (x : ℝ) : (∫ t in Ioc a b, f t x) = k b x ^ 2 - k a x ^ 2 := by
      rw [← intervalIntegral.integral_of_le hab]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hab] at ht
        have h₁ := hr.has_t (hi ht) x
        have h₂ := h₁.mul h₁
        have he : f t x = dt k t x * k t x + k t x * dt k t x := by
          unfold f
          ring
        rw [he]
        simp only [pow_two]
        exact h₂
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab]
        exact continuousOn_const.mul ((hk.time_cont x).mul (hd.time_cont x))
    have ha := (hk.slice (show a ∈ Icc a b from ⟨le_rfl, hab⟩)).2
    have hb := (hk.slice (show b ∈ Icc a b from ⟨hab, le_rfl⟩)).2
    change (∫ t in a..b, ∫ x, f t x) = _
    rw [intervalIntegral.integral_of_le hab, integral_integral_swap (f := f) hp]
    simp_rw [hft]
    exact integral_sub hb ha

private lemma energy_scalar {α v w f g : ℝ} (ha : 0 < α)
    (he : v = α * w + f + g) :
    (-2) * (w * v) + α * w ^ 2 ≤ 2 / α * (f ^ 2 + g ^ 2) := by
  rw [he]
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc α (2 / α), mul_div_cancel₀ _ ha.ne']
  nlinarith only [sq_nonneg (α * w + f + g), sq_nonneg (f - g)]

private lemma entropy_energy_at {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I)
    (he : ∀ y, dt (F.St P) t y =
      P.α * (dy^[2] (F.St P)) t y + dy (F.Ft P) t y + F.src t y) :
    (∫ x, 2 * (dy (F.St P) t x * dt (dy (F.St P)) t x)) +
      P.α * hessSq P F t ≤ 2 / P.α * forceSq P F t := by
  let k := F.St P
  let v := dy k t
  let w := (dy^[2] k) t
  let u := dt k t
  let z := dt (dy k) t
  let r := dy (F.Ft P) t
  have hi : ({t} : Set ℝ) ⊆ I := singleton_subset_iff.mpr ht
  obtain ⟨hv', hw', hu', hz'⟩ := st_windows h hi isCompact_singleton
  have hv : L v := hv'.slice (mem_singleton t)
  have hw : L w := hw'.slice (mem_singleton t)
  have hu : L u := hu'.slice (mem_singleton t)
  have hz : L z := hz'.slice (mem_singleton t)
  have hr : L r := (flux_W h hi isCompact_singleton).slice (mem_singleton t)
  have hs : L (F.src t) := tame_L h.tame_src ht 0
  have hk : Regular I k := st_regular h
  have dv : ∀ x, HasDerivAt v (w x) x :=
    (hk.space h.isOpen).has_y ht
  have du : ∀ x, HasDerivAt u (z x) x := by
    intro x
    have hm : z x = dy (dt k) t x := (hk.mixed h.isOpen ht x).deriv
    rw [hm]
    exact (hk.time h.isOpen).has_y ht x
  have hparts : (∫ x, v x * z x) = -(∫ x, w x * u x) :=
    space_parts dv du hv hu (hv.pair hz) (hw.pair hu)
  have hleft : Integrable (fun x => (-2 : ℝ) * (w x * u x)) volume :=
    (hw.pair hu).const_mul _
  have hright : Integrable (fun x => r x ^ 2 + F.src t x ^ 2) volume :=
    hr.2.add hs.2
  have hm :
      (∫ x, (-2 : ℝ) * (w x * u x) + P.α * w x ^ 2) ≤
      ∫ x, 2 / P.α * (r x ^ 2 + F.src t x ^ 2) := by
    apply integral_mono (hleft.add (hw.2.const_mul _)) (hright.const_mul _)
    intro x
    exact energy_scalar P.α_pos (he x)
  rw [integral_add hleft (hw.2.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add hr.2 hs.2] at hm
  change (∫ x, 2 * (v x * z x)) + P.α * (∫ x, w x ^ 2) ≤
    2 / P.α * ((∫ x, r x ^ 2) + ∫ x, F.src t x ^ 2)
  rw [integral_const_mul, hparts]
  linarith only [hm]

private lemma entropy_energy {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (he : ∀ t ∈ Icc a b, ∀ y, dt (F.St P) t y =
      P.α * (dy^[2] (F.St P)) t y + dy (F.Ft P) t y + F.src t y)
    (hf : IntervalIntegrable (forceSq P F) volume a b)
    (hh : IntervalIntegrable (hessSq P F) volume a b) :
    gradSq P F b + P.α * (∫ s in a..b, hessSq P F s) ≤
      gradSq P F a + 2 / P.α * (∫ s in a..b, forceSq P F s) := by
  obtain ⟨hv, _, _, hz⟩ := st_windows h hi isCompact_Icc
  obtain ⟨hm, heq⟩ := sq_change ((st_regular h).space h.isOpen) hab hi hv hz
  have hmono :
      (∫ t in a..b, ((∫ x, 2 * (dy (F.St P) t x * dt (dy (F.St P)) t x)) +
        P.α * hessSq P F t)) ≤
      ∫ t in a..b, 2 / P.α * forceSq P F t := by
    apply intervalIntegral.integral_mono_on hab (hm.add (hh.const_mul _))
      (hf.const_mul _)
    intro t ht
    exact entropy_energy_at h (hi ht) (he t ht)
  rw [intervalIntegral.integral_add hm (hh.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    heq] at hmono
  unfold gradSq
  linarith only [hmono]

private lemma first_xi {P : FluidPar} {c t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow}
    (hc : 1 ≤ c) (h : NearBounds P c t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b) :
    c * XI t₀ N₀ N (∫ s in t₀..t, Δ s) t₀ t ≤ K c * N t ^ 2 := by
  have hc' : 0 ≤ c := by linarith
  have h₀ := h.N₀_pos
  have h₁ := h.N₀_lt
  have h₂ := h.N₀_le t ht
  have hsq : N₀ ^ 2 ≤ N t ^ 2 := pow_le_pow_left₀ h₀.le h₂ 2
  have hsmall : N₀ ^ 2 ≤ 1 := by nlinarith
  have hfour : N₀ ^ 4 ≤ N t ^ 2 := by
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hsmall (sq_nonneg N₀)]
  have hd := mul_le_mul_of_nonneg_left (h.Δ_le t ht) (sq_nonneg (N t))
  unfold XI K
  rw [if_pos rfl]
  calc
    _ ≤ c * (N t ^ 2 + N t ^ 2 * c) :=
      mul_le_mul_of_nonneg_left (add_le_add hfour hd) hc'
    _ = _ := by ring

private lemma split_diss {P : FluidPar} {c t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow}
    (hc : 1 ≤ c) (h : NearBounds P c t₀ b N₀ N Δ F)
    {t₁ t₂ q : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b)
    (hq₁ : N t₁ ≤ q)
    (hqd : (∫ s in t₁..t₂, Δ s) ^ (1 / 2 : ℝ) * N t₂ ≤ q)
    (hi₁ : IntervalIntegrable (diss F) volume t₀ t₁)
    (hi₂ : IntervalIntegrable (diss F) volume t₁ t₂) :
    (∫ s in t₀..t₂, diss F s) ≤ 3 * K c * q ^ 2 := by
  let d := ∫ s in t₁..t₂, Δ s
  have h₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have hn₁ := h.N₀_pos.trans_le (h.N₀_le t₁ ht₁)
  have hn₂ := h.N₀_pos.trans_le (h.N₀_le t₂ ht₂')
  have hc' : 0 ≤ c := by linarith
  have hk := K_pos hc
  have hd : 0 ≤ d :=
    intervalIntegral.integral_nonneg ht₂.1 (fun s _ => h.Δ_nonneg s)
  have hq : N t₁ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hn₁.le hq₁ 2
  have hds : N t₂ ^ 2 * d ≤ q ^ 2 := by
    change d ^ (1 / 2 : ℝ) * N t₂ ≤ q at hqd
    rw [← Real.sqrt_eq_rpow] at hqd
    have hm := pow_le_pow_left₀
      (mul_nonneg (Real.sqrt_nonneg d) hn₂.le) hqd 2
    rw [mul_pow, Real.sq_sqrt hd, mul_comm] at hm
    exact hm
  have hbase : (if t₁ = t₀ then N₀ ^ 4 else N t₁ ^ 2) ≤ q ^ 2 := by
    split
    · have hn := h.N₀_le t₁ ht₁
      have hn' := h.N₀_pos
      have hlt := h.N₀_lt
      have hsmall : N₀ ^ 2 ≤ 1 := by nlinarith
      have hpow := pow_le_pow_left₀ hn'.le hn 2
      nlinarith only [hpow, hq, mul_le_mul_of_nonneg_left hsmall (sq_nonneg N₀)]
    · exact hq
  have ha : (∫ s in t₀..t₁, diss F s) ≤ K c * q ^ 2 := by
    exact (h.R2_int t₀ h₀ t₁ ht₁).trans
      ((first_xi hc h ht₁).trans (mul_le_mul_of_nonneg_left hq hk.le))
  have hb : (∫ s in t₁..t₂, diss F s) ≤ K c * (q ^ 2 + q ^ 2) := by
    refine (h.R2_int t₁ ht₁ t₂ ht₂).trans ?_
    change c * ((if t₁ = t₀ then N₀ ^ 4 else N t₁ ^ 2) + N t₂ ^ 2 * d) ≤ _
    exact (mul_le_mul_of_nonneg_left (add_le_add hbase hds) hc').trans
      (mul_le_mul_of_nonneg_right (le_K hc) (by positivity))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  linarith only [ha, hb]

private lemma integrated_dr {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    {n q k : ℝ} (hn : 0 < n) (hq : 0 < q)
    (iD : IntervalIntegrable (diss F) volume a b)
    (iH : IntervalIntegrable (high F) volume a b)
    (iR : IntervalIntegrable (sq (F.absDR 1)) volume a b)
    (hD : (∫ s in a..b, diss F s) ≤ 3 * k * q ^ 2)
    (hH : (∫ s in a..b, high F s) ≤ k * n ^ 4) :
    (∫ s in a..b, sq (F.absDR 1) s) ≤ 32 * k * (n ^ 2 * q) := by
  have hm :
      (∫ s in a..b, 2 * n ^ 2 * q * sq (F.absDR 1) s) ≤
      ∫ s in a..b, 16 * ((n ^ 2) ^ 2 * diss F s + q ^ 2 * high F s) := by
    apply intervalIntegral.integral_mono_on hab (iR.const_mul _)
      (((iD.const_mul _).add (iH.const_mul _)).const_mul _)
    intro s hs
    exact dr_interpolation h (hi hs) (sq_nonneg n) hq.le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (iD.const_mul _) (iH.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hd := mul_le_mul_of_nonneg_left hD (sq_nonneg (n ^ 2))
  have hh := mul_le_mul_of_nonneg_left hH (sq_nonneg q)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * n ^ 2 * q by positivity)
  linarith only [hm, hd, hh]

private lemma integrated_product {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    {c n : ℝ} (hc : 1 ≤ c)
    (hu : ∀ t ∈ Icc a b, ∀ y, F.absU t y ≤ c * n)
    (hs : ∀ t ∈ Icc a b, sq (F.absDU 1) t ≤ K c * n ^ 2)
    (iD : IntervalIntegrable (diss F) volume a b)
    (iW : IntervalIntegrable (productSq F) volume a b)
    (hD : (∫ s in a..b, diss F s) ≤ K c * n ^ 2) :
    (∫ s in a..b, productSq F s) ≤ productC c * K c * n ^ 4 := by
  have hm :
      (∫ s in a..b, productSq F s) ≤
      ∫ s in a..b, productC c * n ^ 2 * diss F s := by
    apply intervalIntegral.integral_mono_on hab iW (iD.const_mul _)
    intro t ht
    exact product_bound h (hi ht) (hu t ht) (hs t ht)
  rw [intervalIntegral.integral_const_mul] at hm
  have hp := productC_pos hc
  exact hm.trans ((mul_le_mul_of_nonneg_left hD
    (show 0 ≤ productC c * n ^ 2 by positivity)).trans_eq (by ring))

private lemma integrated_force {P : FluidPar} {F : Flow}
    {a b c n q B : ℝ} (hab : a ≤ b) (hc : 1 ≤ c) (hB : 0 < B)
    (hnq : n ^ 2 ≤ q)
    (iD : IntervalIntegrable (diss F) volume a b)
    (iH : IntervalIntegrable (high F) volume a b)
    (iR : IntervalIntegrable (sq (F.absDR 1)) volume a b)
    (iW : IntervalIntegrable (productSq F) volume a b)
    (iF : IntervalIntegrable (forceSq P F) volume a b)
    (hD : (∫ s in a..b, diss F s) ≤ K c * n ^ 2)
    (hH : (∫ s in a..b, high F s) ≤ K c * n ^ 4)
    (hR : (∫ s in a..b, sq (F.absDR 1) s) ≤ 32 * K c * (n ^ 2 * q))
    (hW : (∫ s in a..b, productSq F s) ≤ productC c * K c * n ^ 4)
    (hF : ∀ t ∈ Icc a b, forceSq P F t ≤ B * cost F n t) :
    (∫ s in a..b, forceSq P F s) ≤
      B * ((34 + productC c) * K c) * (n ^ 2 * q) := by
  have iC : IntervalIntegrable (cost F n) volume a b :=
    (((iD.const_mul (n ^ 2)).add iH).add iR).add iW
  have hm :
      (∫ s in a..b, forceSq P F s) ≤ ∫ s in a..b, B * cost F n s :=
    intervalIntegral.integral_mono_on hab iF (iC.const_mul B) hF
  rw [intervalIntegral.integral_const_mul] at hm
  have hk := K_pos hc
  have hp := productC_pos hc
  have hfour : n ^ 4 ≤ n ^ 2 * q := by
    nlinarith only [mul_le_mul_of_nonneg_left hnq (sq_nonneg n)]
  have hd := mul_le_mul_of_nonneg_left hD (sq_nonneg n)
  have he := mul_le_mul_of_nonneg_left hfour hk.le
  have hw := mul_le_mul_of_nonneg_left hfour
    (show 0 ≤ productC c * K c by positivity)
  have hcst : (∫ s in a..b, cost F n s) ≤
      (34 + productC c) * K c * (n ^ 2 * q) := by
    unfold cost
    rw [intervalIntegral.integral_add (((iD.const_mul _).add iH).add iR) iW,
      intervalIntegral.integral_add ((iD.const_mul _).add iH) iR,
      intervalIntegral.integral_add (iD.const_mul _) iH,
      intervalIntegral.integral_const_mul]
    linarith only [hd, hH, hR, hW, he, hw]
  exact hm.trans ((mul_le_mul_of_nonneg_left hcst hB.le).trans_eq (by ring))

private lemma subinterval_force {P : FluidPar} {F : Flow} {a b t : ℝ}
    (ht : t ∈ Icc a b)
    (i₁ : IntervalIntegrable (forceSq P F) volume a t)
    (i₂ : IntervalIntegrable (forceSq P F) volume t b) :
    (∫ s in a..t, forceSq P F s) ≤ ∫ s in a..b, forceSq P F s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht.2 (fun s _ => force_nonneg P F s))

private lemma initial_entropy {P : FluidPar} {c t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow}
    (h : NearBounds P c t₀ b N₀ N Δ F)
    (hc : 1 ≤ c) {n q : ℝ} (hn : N₀ ≤ n) (hnq : n ^ 2 ≤ q) :
    gradSq P F t₀ ≤ 2 * (1 + P.α ^ 2) * c * (n ^ 2 * q) := by
  have ht : t₀ ∈ Ioo (t₀ - 1) b := ⟨by linarith, h.lt⟩
  have hc' : 0 ≤ c := by linarith
  have hfour : N₀ ^ 4 ≤ n ^ 2 * q := by
    have hm := pow_le_pow_left₀ h.N₀_pos.le hn 4
    nlinarith only [hm, mul_le_mul_of_nonneg_left hnq (sq_nonneg n)]
  calc
    _ ≤ 2 * (1 + P.α ^ 2) *
        (sq (F.absDU 1) t₀ + sq (F.absDU 2) t₀) := grad_bound h.solves ht
    _ ≤ 2 * (1 + P.α ^ 2) * (c * N₀ ^ 4) :=
      mul_le_mul_of_nonneg_left h.start (by positivity)
    _ ≤ 2 * (1 + P.α ^ 2) * (c * (n ^ 2 * q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour hc') (by positivity)
    _ = _ := by ring

private lemma energy_consequences {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hp : ∀ t ∈ Icc a b, ∀ y, 1 / 2 ≤ F.p t y)
    {A B M : ℝ}
    (h₀ : gradSq P F a ≤ A * M)
    (hf : (∫ s in a..b, forceSq P F s) ≤ B * M) :
    (∀ t ∈ Icc a b, gradSq P F t ≤ (A + 2 / P.α * B) * M) ∧
    (∫ s in a..b, (sq (dy^[2] (F.St P)) s + sq (dy (F.Ft P)) s + sq F.src s)) ≤
      ((A + 2 / P.α * B) / P.α + B) * M := by
  have hα := P.α_pos
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      gradSq P F t + P.α * (∫ s in a..t, hessSq P F s) ≤
        (A + 2 / P.α * B) * M := by
    have hsub₁ : Icc a t ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hsub₂ : Icc t b ⊆ Icc a b := fun _ hx => ⟨ht.1.trans hx.1, hx.2⟩
    obtain ⟨_, _, _, _, if₁, ih₁⟩ :=
      time_integrability h ht.1 (hsub₁.trans hi) (fun s hs => hp s (hsub₁ hs))
    obtain ⟨_, _, _, _, if₂, _⟩ :=
      time_integrability h ht.2 (hsub₂.trans hi) (fun s hs => hp s (hsub₂ hs))
    have hem := entropy_energy h ht.1 (hsub₁.trans hi)
      (fun s hs => entropy_equation h (hi (hsub₁ hs))) if₁ ih₁
    have hfm := (subinterval_force ht if₁ if₂).trans hf
    have hm := mul_le_mul_of_nonneg_left hfm (show 0 ≤ 2 / P.α by positivity)
    linarith only [hem, h₀, hm]
  constructor
  · intro t ht
    have hh : 0 ≤ ∫ s in a..t, hessSq P F s :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ => sq_nonneg' _ _)
    exact (le_add_of_nonneg_right (mul_nonneg hα.le hh)).trans (he t ht)
  · obtain ⟨_, _, _, _, iF, iH⟩ := time_integrability h hab hi hp
    have hm := he b ⟨hab, le_rfl⟩
    have hg : 0 ≤ gradSq P F b := sq_nonneg' _ _
    have hh : (∫ s in a..b, hessSq P F s) ≤
        (A + 2 / P.α * B) / P.α * M := by
      apply le_of_mul_le_mul_left _ hα
      calc
        _ ≤ (A + 2 / P.α * B) * M := by linarith only [hm, hg]
        _ = _ := by field_simp
    have heq : (fun s => sq (dy^[2] (F.St P)) s + sq (dy (F.Ft P)) s +
        sq F.src s) = fun s => hessSq P F s + forceSq P F s := by
      funext s
      unfold hessSq forceSq
      ring
    rw [heq, intervalIntegral.integral_add iH iF]
    linarith only [hh, hf]

/-- **Lemma 5.7:** the entropy `S̃` and products of derivatives. Here `Λ²` belongs to `I = [t₁, t₂]`, and the integrals begin at `t₀`. -/
theorem entropy_smooth (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, N t₂ ≤ κ →
        (∀ t ∈ Icc t₀ t₂, sq (dy (F.St P)) t ≤ C * Lam2 (N t₁) (N t₂) (∫ s in t₁..t₂, Δ s)) ∧
        ∫ s in t₀..t₂, (sq (dy^[2] (F.St P)) s + sq (dy (F.Ft P)) s + sq F.src s) ≤
          C * Lam2 (N t₁) (N t₂) (∫ s in t₁..t₂, Δ s) ∧
        ∫ s in t₀..t₂, ∫ y, F.absDU 1 s y ^ 2 * F.J s y ^ 2 ≤ C * N t₂ ^ 4 := by
  obtain ⟨B, hB, hforce⟩ := force_bound P hC₀
  have hc : 0 < C₀ := by linarith
  have hk := K_pos hC₀
  have hw := productC_pos hC₀
  have hα := P.α_pos
  let A := 2 * (1 + P.α ^ 2) * C₀
  let D := B * ((34 + productC C₀) * K C₀)
  let E := A + 2 / P.α * D
  let W := productC C₀ * K C₀
  let C := E + (E / P.α + D) + W
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hW : 0 < W := by unfold W; positivity
  have hEd : 0 < E / P.α := by positivity
  have hC : 0 < C := by unfold C; positivity
  have hEC : E ≤ C := by unfold C; linarith
  have hIC : E / P.α + D ≤ C := by unfold C; linarith
  have hWC : W ≤ C := by unfold C; linarith
  let κ := 1 / (2 * C₀)
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · unfold κ
      positivity
    · unfold κ
      rw [div_lt_iff₀ (by positivity : 0 < 2 * C₀)]
      linarith
  refine ⟨C, hC, κ, hκ, ?_⟩
  intro t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ hnκ
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have hab : t₀ ≤ t₂ := ht₂'.1
  have hn₁ : 0 < N t₁ := h.N₀_pos.trans_le (h.N₀_le t₁ ht₁)
  have hn : 0 < N t₂ := h.N₀_pos.trans_le (h.N₀_le t₂ ht₂')
  have hsmall : C₀ * N t₂ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hnκ hc.le
    have he : C₀ * κ = 1 / 2 := by
      unfold κ
      field_simp
    exact hm.trans_eq he
  let d := ∫ s in t₁..t₂, Δ s
  let q := N t₁ + d ^ (1 / 2 : ℝ) * N t₂ + N t₂ ^ 2
  have hd : 0 ≤ d :=
    intervalIntegral.integral_nonneg ht₂.1 (fun s _ => h.Δ_nonneg s)
  have hdr : 0 ≤ d ^ (1 / 2 : ℝ) := Real.rpow_nonneg hd _
  have hdn : 0 ≤ d ^ (1 / 2 : ℝ) * N t₂ := mul_nonneg hdr hn.le
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : N t₁ ≤ q := by
    unfold q
    linarith [sq_nonneg (N t₂)]
  have hqd : d ^ (1 / 2 : ℝ) * N t₂ ≤ q := by
    unfold q
    linarith [sq_nonneg (N t₂)]
  have hnq : N t₂ ^ 2 ≤ q := by
    unfold q
    linarith
  have hM : 0 ≤ N t₂ ^ 2 * q := by positivity
  have htime : ∀ t ∈ Icc t₀ t₂, t ∈ Ico t₀ b := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt ht₂.2⟩
  have hi : Icc t₀ t₂ ⊆ Ioo (t₀ - 1) b := by
    intro t ht
    exact ⟨by linarith [ht.1], (htime t ht).2⟩
  have hu : ∀ t ∈ Icc t₀ t₂, ∀ y, F.absU t y ≤ C₀ * N t₂ := by
    intro t ht y
    exact (h.U_le t (htime t ht) y).1.trans
      (mul_le_mul_of_nonneg_left
        (h.N_mono (htime t ht) ht₂' ht.2) hc.le)
  have hp : ∀ t ∈ Icc t₀ t₂, ∀ y, 1 / 2 ≤ F.p t y := by
    intro t ht y
    have hm : |F.p' t y| ≤ F.absU t y := (du_parts F 0 t).1 y
    have he := (hm.trans (hu t ht y)).trans hsmall
    have hl := (abs_le.mp he).1
    unfold Flow.p' at hl
    linarith
  have hs : ∀ t ∈ Icc t₀ t₂, sq (F.absDU 1) t ≤ K C₀ * N t₂ ^ 2 := by
    intro t ht
    have he := (h.R2_sup t₀ ht₀ t₂ ht₂' t ht).trans (first_xi hC₀ h ht₂')
    linarith only [he, sq_nonneg' (F.absDU 2) t, sq_nonneg' (F.absDR 0) t]
  obtain ⟨iD, iH, iR, iW, iF, _⟩ := time_integrability h.solves hab hi hp
  have hsub₁ : Icc t₀ t₁ ⊆ Icc t₀ t₂ :=
    fun _ ht => ⟨ht.1, ht.2.trans ht₂.1⟩
  have hsub₂ : Icc t₁ t₂ ⊆ Icc t₀ t₂ :=
    fun _ ht => ⟨ht₁.1.trans ht.1, ht.2⟩
  have iD₁ := (time_integrability h.solves ht₁.1 (hsub₁.trans hi)
    (fun t ht => hp t (hsub₁ ht))).1
  have iD₂ := (time_integrability h.solves ht₂.1 (hsub₂.trans hi)
    (fun t ht => hp t (hsub₂ ht))).1
  have hD₀ : (∫ s in t₀..t₂, diss F s) ≤ K C₀ * N t₂ ^ 2 :=
    (h.R2_int t₀ ht₀ t₂ ht₂').trans (first_xi hC₀ h ht₂')
  have hD₁ : (∫ s in t₀..t₂, diss F s) ≤ 3 * K C₀ * q ^ 2 :=
    split_diss hC₀ h ht₁ ht₂ hq₁ hqd iD₁ iD₂
  have hH : (∫ s in t₀..t₂, high F s) ≤ K C₀ * N t₂ ^ 4 :=
    (h.R3 t₂ ht₂').trans (mul_le_mul_of_nonneg_right (le_K hC₀) (by positivity))
  have hR := integrated_dr h.solves hab hi hn hq iD iH iR hD₁ hH
  have hprod := integrated_product h.solves hab hi hC₀ hu hs iD iW hD₀
  have hF : (∫ s in t₀..t₂, forceSq P F s) ≤ D * (N t₂ ^ 2 * q) := by
    apply integrated_force hab hC₀ hB hnq iD iH iR iW iF hD₀ hH hR hprod
    intro t ht
    exact hforce F _ h.solves t (hi ht) (N t₂) hn.le hsmall
      (hu t ht) (h.src_le t (htime t ht))
  have hinit : gradSq P F t₀ ≤ A * (N t₂ ^ 2 * q) :=
    initial_entropy h hC₀ (h.N₀_le t₂ ht₂') hnq
  obtain ⟨hgrad, hint⟩ := energy_consequences h.solves hab hi hp hinit hF
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (hgrad t ht).trans (mul_le_mul_of_nonneg_right hEC hM)
  · exact hint.trans (mul_le_mul_of_nonneg_right hIC hM)
  · exact hprod.trans (mul_le_mul_of_nonneg_right hWC (by positivity))

end

end DiffusionWaves
