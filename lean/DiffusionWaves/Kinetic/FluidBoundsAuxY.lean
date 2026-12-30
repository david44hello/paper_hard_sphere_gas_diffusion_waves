-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxT

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

public import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.Tactic

@[expose] public section

/-!
# The change to the mass coordinate

`Y(t, x)` has the derivative `ρ` in `x` and `-ρ u` in `t`. Its inverse is smooth, and functions of `(t, x)` with bounds for all their
derivatives go over into such functions of `(t, y)`.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-- `Y` is a mass coordinate for the density `ρ` and the velocity `u`, for the times in `J`. -/
structure MC (J : Set ℝ) (ρ u Y : ℝ → ℝ → ℝ) : Prop where
  isOpen : IsOpen J
  lo : ∀ t ∈ J, ∀ x, 1 / 2 ≤ ρ t x
  hi : ∀ t ∈ J, ∀ x, ρ t x ≤ 2
  smY : Sm J Y
  dyY : ∀ t ∈ J, ∀ x, dy Y t x = ρ t x
  dtY : ∀ t ∈ J, ∀ x, dt Y t x = -(ρ t x * u t x)
  bcρ : ∀ n, BC J n ρ
  bcu : ∀ n, BC J n u

/-- The inverse of `Y(t, ·)`. -/
noncomputable def Xi (Y : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := Function.invFun (Y t) y

variable {J : Set ℝ} {ρ u Y K : ℝ → ℝ → ℝ}

lemma MC.hasDy (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) (x : ℝ) : HasDerivAt (Y t) (ρ t x) x := by
  have := (h.smY.hasDy h.isOpen ht x).1
  rwa [h.dyY t ht] at this

lemma MC.mono (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) : StrictMono (Y t) :=
  strictMono_of_deriv_pos fun x => by
    rw [(h.hasDy ht x).deriv]
    linarith [h.lo t ht x]

lemma MC.cont (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) : Continuous (Y t) :=
  continuous_iff_continuousAt.mpr fun x => (h.hasDy ht x).continuousAt

lemma MC.surj (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) : Function.Surjective (Y t) := by
  have hm : Monotone fun x => Y t x - 1 / 2 * x := by
    refine monotone_of_deriv_nonneg (fun x => ((h.hasDy ht x).sub ((hasDerivAt_id' x).const_mul (1 / 2))).differentiableAt) fun x => ?_
    rw [((h.hasDy ht x).fun_sub ((hasDerivAt_id' x).const_mul (1 / 2))).deriv]
    linarith [h.lo t ht x]
  refine (h.cont ht).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop (f₁ := fun x => Y t 0 + 1 / 2 * x) ?_
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := hm hx
    simp only at this
    linarith
  · refine tendsto_atBot_mono' atBot (f₁ := fun x => Y t 0 + 1 / 2 * x) ?_
      (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [eventually_le_atBot 0] with x hx
    have := hm hx
    simp only at this
    linarith

lemma MC.left (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) (x : ℝ) : Xi Y t (Y t x) = x :=
  Function.leftInverse_invFun (h.mono ht).injective x

lemma MC.right (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) (y : ℝ) : Y t (Xi Y t y) = y :=
  Function.rightInverse_invFun (h.surj ht) y

/-- The linear map `(a, b) ↦ (a, m a + r b)`. -/
noncomputable def shear (m r : ℝ) (hr : r ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (m • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - m • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun q => by
      ext
      · simp
      · simp [hr])
    (fun q => by
      ext
      · simp
      · simp [hr])

lemma MC.smX (h : MC J ρ u Y) : Sm J (Xi Y) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  set x := Xi Y t y with hx
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, Y q.1 q.2) with hΦ
  have hY := h.smY.at h.isOpen ht x
  have hΦs : ContDiffAt ℝ (⊤ : ℕ∞) Φ (t, x) := contDiffAt_fst.prodMk hY
  have hr : ρ t x ≠ 0 := by linarith [h.lo t ht x]
  have hd : HasFDerivAt Φ ((shear (dt Y t x) (ρ t x) hr : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t, x) := by
    have h1 := hasFDerivAt_fst.prodMk (h.smY.diffAt h.isOpen ht x).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext
    · simp [shear]
    · simp [shear, (h.smY.hasDt h.isOpen ht x).2]
    · simp [shear]
    · simp [shear, ← h.dyY t ht x, (h.smY.hasDy h.isOpen ht x).2]
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hΦs.to_localInverse hd hn
  have hst := hΦs.hasStrictFDerivAt' hd hn
  have e1 : Φ (t, x) = (t, y) := by simp only [hΦ, hx, h.right ht]
  rw [e1] at hinv
  have hrt := hst.eventually_right_inverse
  have hte := hst.localInverse_tendsto
  rw [e1] at hrt hte
  have hJ : ∀ᶠ q in 𝓝 (t, x), q.1 ∈ J := continuous_fst.continuousAt.eventually_mem (h.isOpen.mem_nhds ht)
  refine (contDiffAt_snd.comp (t, y) hinv).congr_of_eventuallyEq ?_
  filter_upwards [hrt, hte.eventually hJ] with q hq hqJ
  simp only [Function.uncurry, Function.comp]
  have h1 : Y (hst.localInverse Φ _ (t, x) q).1 (hst.localInverse Φ _ (t, x) q).2 = q.2 := by
    have := congrArg Prod.snd hq
    exact this
  have h2 : (hst.localInverse Φ _ (t, x) q).1 = q.1 := by
    have := congrArg Prod.fst hq
    exact this
  have h3 := h.left hqJ (hst.localInverse Φ _ (t, x) q).2
  rw [h1, h2] at h3
  exact h3

/-- Functions in the mass coordinate. -/
noncomputable def cy (Y K : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := K t (Xi Y t y)

lemma MC.sm_cy (h : MC J ρ u Y) (hK : Sm J K) : Sm J (cy Y K) :=
  ContDiffOn.comp (t := J ×ˢ univ) (g := Function.uncurry K) (f := fun q : ℝ × ℝ => (q.1, Xi Y q.1 q.2)) hK
    (contDiffOn_fst.prodMk h.smX) fun q hq => ⟨hq.1, mem_univ _⟩

lemma MC.hasDyX (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) (y : ℝ) : HasDerivAt (Xi Y t) (ρ t (Xi Y t y))⁻¹ y := by
  have h1 := (h.smX.hasDy h.isOpen ht y).1
  have h2 := (h.hasDy ht (Xi Y t y)).comp y h1
  have h3 : (Y t) ∘ (Xi Y t) = id := funext (h.right ht)
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_id y)
  have hr : ρ t (Xi Y t y) ≠ 0 := by linarith [h.lo t ht (Xi Y t y)]
  have h5 : dy (Xi Y) t y = (ρ t (Xi Y t y))⁻¹ := eq_inv_of_mul_eq_one_right h4
  rwa [h5] at h1

lemma MC.hasDtX (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) (y : ℝ) : HasDerivAt (fun s => Xi Y s y) (u t (Xi Y t y)) t := by
  have h1 := (h.smX.hasDt h.isOpen ht y).1
  set x := Xi Y t y with hx
  have h2 : HasDerivAt (fun s => Y s (Xi Y s y)) (fderiv ℝ (Function.uncurry Y) (t, x) (1, dt (Xi Y) t y)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, Xi Y s y)) t (h.smY.diffAt h.isOpen ht x).hasFDerivAt
      ((hasDerivAt_id' t).prodMk h1)
  have h3 : (fun s => Y s (Xi Y s y)) =ᶠ[𝓝 t] fun _ => y := by
    filter_upwards [h.isOpen.mem_nhds ht] with s hs
    exact h.right hs y
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const t y)
  have e : ((1, dt (Xi Y) t y) : ℝ × ℝ) = (1, 0) + dt (Xi Y) t y • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [e, map_add, map_smul, ← (h.smY.hasDt h.isOpen ht x).2, ← (h.smY.hasDy h.isOpen ht x).2, h.dyY t ht, h.dtY t ht,
    smul_eq_mul] at h4
  have hr : ρ t x ≠ 0 := by linarith [h.lo t ht x]
  have h5 : dt (Xi Y) t y = u t x := by
    have : ρ t x * (dt (Xi Y) t y - u t x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h6 | h6
    · exact absurd h6 hr
    · linarith
  rwa [h5] at h1

/-- The derivative in the mass coordinate. -/
lemma MC.dy_cy (h : MC J ρ u Y) (hK : Sm J K) : ∀ t ∈ J, ∀ y, dy (cy Y K) t y = cy Y (fun t x => (ρ t x)⁻¹ * dy K t x) t y := by
  intro t ht y
  have h1 := (hK.hasDy h.isOpen ht (Xi Y t y)).1.comp y (h.hasDyX ht y)
  refine h1.deriv.trans ?_
  simp only [cy]
  ring

/-- The derivative in the time for a fixed mass coordinate. -/
lemma MC.dt_cy (h : MC J ρ u Y) (hK : Sm J K) :
    ∀ t ∈ J, ∀ y, dt (cy Y K) t y = cy Y (fun t x => dt K t x + u t x * dy K t x) t y := by
  intro t ht y
  set x := Xi Y t y with hx
  have h2 : HasDerivAt (fun s => K s (Xi Y s y)) (fderiv ℝ (Function.uncurry K) (t, x) (1, u t x)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, Xi Y s y)) t (hK.diffAt h.isOpen ht x).hasFDerivAt
      ((hasDerivAt_id' t).prodMk (h.hasDtX ht y))
  refine h2.deriv.trans ?_
  have e : ((1, u t x) : ℝ × ℝ) = (1, 0) + u t x • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [e, map_add, map_smul, ← (hK.hasDt h.isOpen ht x).2, ← (hK.hasDy h.isOpen ht x).2, smul_eq_mul]
  simp only [cy, ← hx]

/-- The change of variables for functions with values in `[0, ∞]`. -/
lemma MC.lint (h : MC J ρ u Y) {t : ℝ} (ht : t ∈ J) (G : ℝ → ℝ≥0∞) :
    (∫⁻ y, G (Xi Y t y)) = ∫⁻ x, ENNReal.ofReal (ρ t x) * G x := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun x _ => (h.hasDy ht x).hasDerivWithinAt)
    (h.mono ht).injective.injOn (fun y => G (Xi Y t y))
  rw [image_univ, (h.surj ht).range_eq, setLIntegral_univ, setLIntegral_univ] at h1
  rw [h1]
  refine lintegral_congr fun x => ?_
  rw [h.left ht, abs_of_nonneg (by linarith [h.lo t ht x])]

lemma MC.sq_cy (h : MC J ρ u Y) (hs : Sm J K) (hK : Sq J K) : Sq J (cy Y K) := by
  intro S hS hc
  obtain ⟨C, hC⟩ := hK S hS hc
  refine ⟨2 * C, fun t ht => ?_⟩
  obtain ⟨i, b⟩ := hC t ht
  have h1 : (∫⁻ y, ENNReal.ofReal (cy Y K t y ^ 2)) ≤ ENNReal.ofReal (2 * C) := by
    have := h.lint (hS ht) (fun x => ENNReal.ofReal (K t x ^ 2))
    simp only [cy]
    rw [this]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal 2 * ENNReal.ofReal (K t x ^ 2) :=
          lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (h.hi t (hS ht) x)) _
      _ = ENNReal.ofReal (2 * ∫ x, K t x ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal i
            (Eventually.of_forall fun x => sq_nonneg _), ENNReal.ofReal_mul two_pos.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hi : Integrable fun y => cy Y K t y ^ 2 := by
    refine ⟨((sm_slice h.isOpen (h.sm_cy hs) (hS ht)).pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have hC0 : 0 ≤ 2 * C := by linarith [(integral_nonneg fun x => sq_nonneg (K t x) : 0 ≤ ∫ x, K t x ^ 2)]
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)]
  exact h1

lemma Bd.cy (hK : Bd J K) : Bd J (cy Y K) := by
  intro S hS hc
  obtain ⟨C, hC⟩ := hK S hS hc
  exact ⟨C, fun t ht y => hC t ht _⟩

lemma MC.bc_cy (h : MC J ρ u Y) {n : ℕ} (hK : BC J n K) : BC J n (FB.cy Y K) := by
  induction n generalizing K with
  | zero => exact ⟨h.sm_cy hK.1, hK.2.cy⟩
  | succ n ih =>
    have hi := (h.bcρ n).inv h.isOpen (by norm_num : (0 : ℝ) < 1 / 2) h.lo
    exact ⟨⟨h.sm_cy hK.1.1, hK.1.2.cy⟩,
      (ih (hK.2.1.add h.isOpen ((h.bcu n).mul h.isOpen hK.2.2))).congr h.isOpen (h.dt_cy hK.1.1),
      (ih (hi.mul h.isOpen hK.2.2)).congr h.isOpen (h.dy_cy hK.1.1)⟩

lemma MC.lc_cy (h : MC J ρ u Y) {n : ℕ} (hK : LC J n K) : LC J n (FB.cy Y K) := by
  induction n generalizing K with
  | zero => exact ⟨h.sm_cy hK.1, hK.2.1.cy, h.sq_cy hK.1 hK.2.2⟩
  | succ n ih =>
    have hi := (h.bcρ n).inv h.isOpen (by norm_num : (0 : ℝ) < 1 / 2) h.lo
    exact ⟨⟨h.sm_cy hK.1.1, hK.1.2.1.cy, h.sq_cy hK.1.1 hK.1.2.2⟩,
      (ih (hK.2.1.add h.isOpen (LC.mul h.isOpen (h.bcu n) hK.2.2))).congr h.isOpen (h.dt_cy hK.1.1),
      (ih (LC.mul h.isOpen hi hK.2.2)).congr h.isOpen (h.dy_cy hK.1.1)⟩

end DiffusionWaves.FB
