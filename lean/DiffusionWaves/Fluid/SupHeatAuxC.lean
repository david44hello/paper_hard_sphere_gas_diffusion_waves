-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupremumPart1

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

/-- The slope in space of a function that is smooth in both variables. -/
lemma jet_space {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (h : ContDiffAt ℝ n (Function.uncurry g) (t, y)) :
    ContDiffAt ℝ m (Function.uncurry (dy g)) (t, y) := by
  have hc : ContDiffAt ℝ n
      (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.2) ((t, y), y) := by
    have hh := h.comp ((t, y), y)
      (show ContDiffAt ℝ n
        (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) ((t, y), y) by fun_prop)
    exact hh
  have hd : ContDiffAt ℝ m
      (fun p : ℝ × ℝ => fderiv ℝ (g p.1) p.2) (t, y) :=
    ContDiffAt.fderiv (f := fun p : ℝ × ℝ => g p.1)
      (g := fun p : ℝ × ℝ => p.2) hc (by fun_prop) hmn
  change ContDiffAt ℝ m
    (fun p : ℝ × ℝ => (fderiv ℝ (g p.1) p.2) 1) (t, y)
  exact hd.clm_apply contDiffAt_const

lemma jet_time {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (h : ContDiffAt ℝ n (Function.uncurry g) (t, y)) :
    ContDiffAt ℝ m (Function.uncurry (dt g)) (t, y) := by
  let k : ℝ → ℝ → ℝ := fun x v => g v x
  have hk : ContDiffAt ℝ n (Function.uncurry k) (y, t) := by
    have hh := h.comp (y, t)
      (show ContDiffAt ℝ n
        (fun p : ℝ × ℝ => (p.2, p.1)) (y, t) by fun_prop)
    exact hh
  exact (jet_space hmn hk).comp (t, y)
    (show ContDiffAt ℝ m
      (fun p : ℝ × ℝ => (p.2, p.1)) (t, y) by fun_prop)

lemma slice_deriv {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (h : ContDiffAt ℝ 1 (Function.uncurry g) (t, y)) :
    HasDerivAt (g t) (dy g t y) y ∧ HasDerivAt (fun v => g v y) (dt g t y) t := by
  have hd := h.differentiableAt (by norm_num)
  have h₁ : DifferentiableAt ℝ (g t) y := by
    have hh := hd.comp y (show DifferentiableAt ℝ (fun x : ℝ => (t, x)) y by fun_prop)
    exact hh
  have h₂ : DifferentiableAt ℝ (fun v => g v y) t := by
    have hh := DifferentiableAt.comp (g := Function.uncurry g) t hd
      (show DifferentiableAt ℝ (fun x : ℝ => (x, y)) t by fun_prop)
    exact hh
  exact ⟨h₁.hasDerivAt, h₂.hasDerivAt⟩

/-- A test function with its derivatives on a strip, zero with its slopes at
the two ends of an interval. -/
structure TestFun (u t a b : ℝ) (ψ ψs ψ₁ ψ₂ ψ₁s : ℝ → ℝ → ℝ) : Prop where
  ds : ∀ s ∈ Icc u t, ∀ y, HasDerivAt (fun v => ψ v y) (ψs s y) s
  dy₁ : ∀ s ∈ Icc u t, ∀ y, HasDerivAt (ψ s) (ψ₁ s y) y
  dy₂ : ∀ s ∈ Icc u t, ∀ y, HasDerivAt (ψ₁ s) (ψ₂ s y) y
  d₁s : ∀ s ∈ Icc u t, ∀ y, HasDerivAt (fun v => ψ₁ v y) (ψ₁s s y) s
  ds₁ : ∀ s ∈ Icc u t, ∀ y, HasDerivAt (ψs s) (ψ₁s s y) y
  c₀ : ContinuousOn (Function.uncurry ψ) (Icc u t ×ˢ univ)
  cs : ContinuousOn (Function.uncurry ψs) (Icc u t ×ˢ univ)
  c₁ : ContinuousOn (Function.uncurry ψ₁) (Icc u t ×ˢ univ)
  c₂ : ContinuousOn (Function.uncurry ψ₂) (Icc u t ×ˢ univ)
  c₁s : ContinuousOn (Function.uncurry ψ₁s) (Icc u t ×ˢ univ)
  left : ∀ s ∈ Icc u t, ψ s a = 0 ∧ ψ₁ s a = 0 ∧ ψs s a = 0
  right : ∀ s ∈ Icc u t, ψ s b = 0 ∧ ψ₁ s b = 0 ∧ ψs s b = 0

/-- The integrand of the tested equation. -/
noncomputable def testRate (W : ScalarMode) (ψ ψs ψ₁ ψ₂ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  (W.z s y - dy W.k s y) * (ψs s y + W.c * ψ₁ s y + W.d * ψ₂ s y) -
    (W.Q s y + W.E s y) * ψ₁ s y + W.f s y * ψ s y

/-- The time slope of the tested quantity. -/
noncomputable def testSlope (W : ScalarMode) (ψ ψs ψ₁ ψ₁s : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  dt W.z s y * ψ s y + W.z s y * ψs s y +
    (dt W.k s y * ψ₁ s y + W.k s y * ψ₁s s y)

lemma strip_slice {g : ℝ → ℝ → ℝ} {u t s : ℝ}
    (h : ContinuousOn (Function.uncurry g) (Icc u t ×ˢ univ)) (hs : s ∈ Icc u t) :
    Continuous (g s) := by
  rw [← continuousOn_univ]
  exact h.comp (f := fun y : ℝ => (s, y)) (by fun_prop) (fun y _ => ⟨hs, mem_univ y⟩)

lemma strip_time {g : ℝ → ℝ → ℝ} {u t : ℝ}
    (h : ContinuousOn (Function.uncurry g) (Icc u t ×ˢ univ)) (y : ℝ) :
    ContinuousOn (fun s => g s y) (Icc u t) :=
  h.comp (f := fun s : ℝ => (s, y)) (by fun_prop) (fun s hs => ⟨hs, mem_univ y⟩)

lemma strip_cont {m : WithTop ℕ∞} {g : ℝ → ℝ → ℝ} {u t : ℝ}
    (h : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ m (Function.uncurry g) (v, x)) :
    ContinuousOn (Function.uncurry g) (Icc u t ×ˢ univ) :=
  fun p hp => (h p.1 hp.1 p.2).continuousAt.continuousWithinAt

lemma strip_integrable {g : ℝ → ℝ → ℝ} {u t : ℝ} (a b : ℝ) (hut : u ≤ t)
    (h : ContinuousOn (Function.uncurry g) (Icc u t ×ˢ univ)) :
    IntegrableOn (Function.uncurry g) (uIoc u t ×ˢ uIoc a b) := by
  have hc : IntegrableOn (Function.uncurry g) (Icc u t ×ˢ uIcc a b) :=
    (h.mono (prod_mono subset_rfl (subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod isCompact_uIcc)
  refine hc.mono_set (prod_mono ?_ uIoc_subset_uIcc)
  rw [uIoc_of_le hut]
  exact Ioc_subset_Icc_self

lemma testRate_cont {W : ScalarMode} {u t a b : ℝ} {ψ ψs ψ₁ ψ₂ ψ₁s : ℝ → ℝ → ℝ}
    (hz : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x))
    (hk : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x))
    (hE : ContinuousOn (Function.uncurry W.E) (Icc u t ×ˢ univ))
    (hQ : ContinuousOn (Function.uncurry W.Q) (Icc u t ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry W.f) (Icc u t ×ˢ univ))
    (hψ : TestFun u t a b ψ ψs ψ₁ ψ₂ ψ₁s) :
    ContinuousOn (Function.uncurry (testRate W ψ ψs ψ₁ ψ₂)) (Icc u t ×ˢ univ) := by
  have cz := strip_cont hz
  have ck₁ : ContinuousOn (Function.uncurry (dy W.k)) (Icc u t ×ˢ univ) :=
    strip_cont (m := 1) (fun v hv x => jet_space (by norm_num) (hk v hv x))
  exact ((cz.sub ck₁).mul ((hψ.cs.add (continuousOn_const.mul hψ.c₁)).add
    (continuousOn_const.mul hψ.c₂))).sub ((hQ.add hE).mul hψ.c₁) |>.add (hf.mul hψ.c₀)

lemma testSlope_cont {W : ScalarMode} {u t a b : ℝ} {ψ ψs ψ₁ ψ₂ ψ₁s : ℝ → ℝ → ℝ}
    (hz : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x))
    (hk : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x))
    (hψ : TestFun u t a b ψ ψs ψ₁ ψ₂ ψ₁s) :
    ContinuousOn (Function.uncurry (testSlope W ψ ψs ψ₁ ψ₁s)) (Icc u t ×ˢ univ) := by
  have cz := strip_cont hz
  have ck := strip_cont hk
  have czs : ContinuousOn (Function.uncurry (dt W.z)) (Icc u t ×ˢ univ) :=
    strip_cont (m := 1) (fun v hv x => jet_time (by norm_num) (hz v hv x))
  have cks : ContinuousOn (Function.uncurry (dt W.k)) (Icc u t ×ˢ univ) :=
    strip_cont (m := 1) (fun v hv x => jet_time (by norm_num) (hk v hv x))
  exact ((czs.mul hψ.c₀).add (cz.mul hψ.cs)).add ((cks.mul hψ.c₁).add (ck.mul hψ.c₁s))

/-- One time slice: integration by parts in space. -/
lemma slice_identity {W : ScalarMode} {u t a b : ℝ} {ψ ψs ψ₁ ψ₂ ψ₁s : ℝ → ℝ → ℝ}
    (hb : ScalarBalance W u t)
    (hz : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x))
    (hk : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x))
    (hE : ContinuousOn (Function.uncurry W.E) (Icc u t ×ˢ univ))
    (hQ : ContinuousOn (Function.uncurry W.Q) (Icc u t ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry W.f) (Icc u t ×ˢ univ))
    (hψ : TestFun u t a b ψ ψs ψ₁ ψ₂ ψ₁s) {s : ℝ} (hs : s ∈ Icc u t) :
    (∫ y in a..b, testSlope W ψ ψs ψ₁ ψ₁s s y) =
      ∫ y in a..b, testRate W ψ ψs ψ₁ ψ₂ s y := by
  let H : ℝ → ℝ := fun y =>
    W.c * (W.z s y * ψ s y) - W.G s y * ψ s y + W.d * (W.z s y * ψ₁ s y) -
      W.k s y * ψs s y - W.d * (dy W.k s y * ψ₁ s y)
  have cR := strip_slice (testRate_cont hz hk hE hQ hf hψ) hs
  have cS := strip_slice (testSlope_cont hz hk hψ) hs
  have hd : ∀ y ∈ uIcc a b, HasDerivAt H
      (testRate W ψ ψs ψ₁ ψ₂ s y - testSlope W ψ ψs ψ₁ ψ₁s s y) y := by
    intro y _
    obtain ⟨hG, he₁, he₂⟩ := hb s hs y
    have h₁ := (slice_deriv ((hz s hs y).of_le (by norm_num))).1
    have h₂ := (slice_deriv ((hk s hs y).of_le (by norm_num))).1
    have h₃ := (slice_deriv (jet_space (m := 1) (by norm_num) (hk s hs y))).1
    have h₄ : HasDerivAt (W.G s) (dy W.G s y) y := hG.hasDerivAt
    have p₀ := hψ.dy₁ s hs y
    have p₁ := hψ.dy₂ s hs y
    have ps := hψ.ds₁ s hs y
    have hh := ((((h₁.mul p₀).const_mul W.c).sub (h₄.mul p₀)).add
      ((h₁.mul p₁).const_mul W.d)).sub (h₂.mul ps) |>.sub ((h₃.mul p₁).const_mul W.d)
    refine hh.congr_deriv ?_
    unfold testRate testSlope
    linear_combination (ψ s y) * he₁ - (ψ₁ s y) * he₂
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cR.sub cS).intervalIntegrable _ _)
  have ha : H a = 0 := by
    obtain ⟨q₀, q₁, qs⟩ := hψ.left s hs
    simp only [H, q₀, q₁, qs]
    ring
  have hb' : H b = 0 := by
    obtain ⟨q₀, q₁, qs⟩ := hψ.right s hs
    simp only [H, q₀, q₁, qs]
    ring
  rw [intervalIntegral.integral_sub (cR.intervalIntegrable _ _)
    (cS.intervalIntegrable _ _), ha, hb'] at hi
  linarith

/-- The balance tested on a rectangle. -/
lemma weak_identity {W : ScalarMode} {u t a b : ℝ} {ψ ψs ψ₁ ψ₂ ψ₁s : ℝ → ℝ → ℝ}
    (hut : u ≤ t) (hb : ScalarBalance W u t)
    (hz : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x))
    (hk : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x))
    (hE : ContinuousOn (Function.uncurry W.E) (Icc u t ×ˢ univ))
    (hQ : ContinuousOn (Function.uncurry W.Q) (Icc u t ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry W.f) (Icc u t ×ˢ univ))
    (hψ : TestFun u t a b ψ ψs ψ₁ ψ₂ ψ₁s) :
    (∫ y in a..b, (W.z t y - dy W.k t y) * ψ t y) -
      (∫ y in a..b, (W.z u y - dy W.k u y) * ψ u y) =
      ∫ s in u..t, ∫ y in a..b, testRate W ψ ψs ψ₁ ψ₂ s y := by
  have cR := testRate_cont hz hk hE hQ hf hψ
  have cS := testSlope_cont hz hk hψ
  have cz := strip_cont hz
  have ck := strip_cont hk
  have ck₁ : ContinuousOn (Function.uncurry (dy W.k)) (Icc u t ×ˢ univ) :=
    strip_cont (m := 1) (fun v hv x => jet_space (by norm_num) (hk v hv x))
  have hedge (s : ℝ) (hs : s ∈ Icc u t) :
      (∫ y in a..b, (W.z s y - dy W.k s y) * ψ s y) =
        ∫ y in a..b, (W.z s y * ψ s y + W.k s y * ψ₁ s y) := by
    have c₀ := strip_slice hψ.c₀ hs
    have c₁ := strip_slice hψ.c₁ hs
    have cz' := strip_slice cz hs
    have ck' := strip_slice ck hs
    have ck₁' := strip_slice ck₁ hs
    have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun x => W.k s x * ψ s x)
        (dy W.k s y * ψ s y + W.k s y * ψ₁ s y) y := fun y _ =>
      (slice_deriv ((hk s hs y).of_le (by norm_num))).1.mul (hψ.dy₁ s hs y)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((ck₁'.mul c₀).add (ck'.mul c₁)).intervalIntegrable _ _)
    rw [(hψ.left s hs).1, (hψ.right s hs).1, mul_zero, mul_zero, sub_zero] at hi
    have h₁ : IntervalIntegrable (fun y => (W.z s y - dy W.k s y) * ψ s y) volume a b :=
      ((cz'.sub ck₁').mul c₀).intervalIntegrable _ _
    have h₂ : IntervalIntegrable
        (fun y => dy W.k s y * ψ s y + W.k s y * ψ₁ s y) volume a b :=
      ((ck₁'.mul c₀).add (ck'.mul c₁)).intervalIntegrable _ _
    have hj := intervalIntegral.integral_add h₁ h₂
    rw [hi, add_zero] at hj
    rw [← hj]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    ring
  have ht : t ∈ Icc u t := ⟨hut, le_rfl⟩
  have hu : u ∈ Icc u t := ⟨le_rfl, hut⟩
  have hint (s : ℝ) (hs : s ∈ Icc u t) : IntervalIntegrable
      (fun y => W.z s y * ψ s y + W.k s y * ψ₁ s y) volume a b :=
    (((strip_slice cz hs).mul (strip_slice hψ.c₀ hs)).add
      ((strip_slice ck hs).mul (strip_slice hψ.c₁ hs))).intervalIntegrable _ _
  rw [hedge t ht, hedge u hu, ← intervalIntegral.integral_sub (hint t ht) (hint u hu)]
  have htime (y : ℝ) : (W.z t y * ψ t y + W.k t y * ψ₁ t y) -
      (W.z u y * ψ u y + W.k u y * ψ₁ u y) =
      ∫ s in u..t, testSlope W ψ ψs ψ₁ ψ₁s s y := by
    have hd : ∀ s ∈ uIcc u t, HasDerivAt
        (fun v => W.z v y * ψ v y + W.k v y * ψ₁ v y)
        (testSlope W ψ ψs ψ₁ ψ₁s s y) s := by
      intro s hs
      rw [uIcc_of_le hut] at hs
      exact ((slice_deriv ((hz s hs y).of_le (by norm_num))).2.mul (hψ.ds s hs y)).add
        ((slice_deriv ((hk s hs y).of_le (by norm_num))).2.mul (hψ.d₁s s hs y))
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_).symm
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hut]
    exact strip_time cS y
  simp_rw [htime]
  rw [← intervalIntegral_intervalIntegral_swap (strip_integrable a b hut cS)]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le hut] at hs
  exact slice_identity hb hz hk hE hQ hf hψ hs

end SupWork

end DiffusionWaves
