-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Defs

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Tactic

@[expose] public section

/-!
# Calculus for integrals of products

The derivative in the time of an integral of a product, the integration by parts in `x`, and inequalities for products of derivatives on
the line.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The product rule for functions that are integrals. -/
lemma prod_ftc {U U' W W' : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) (iU : IntervalIntegrable U' volume a t) (iW : IntervalIntegrable W' volume a t)
    (hU : ∀ r ∈ Icc a t, U r = U a + ∫ q in a..r, U' q) (hW : ∀ r ∈ Icc a t, W r = W a + ∫ q in a..r, W' q) :
    IntervalIntegrable (fun r => U' r * W r + U r * W' r) volume a t ∧ U t * W t = U a * W a + ∫ r in a..t, (U' r * W r + U r * W' r) := by
  set F := fun r => ∫ q in a..r, U' q with hF
  set G := fun r => ∫ q in a..r, W' q with hG
  have aF : AbsolutelyContinuousOnInterval F a t := iU.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have aG : AbsolutelyContinuousOnInterval G a t := iW.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have key := aF.integral_deriv_mul_eq_sub aG
  have F0 : F a = 0 := by simp [hF]
  have G0 : G a = 0 := by simp [hG]
  have tt : t ∈ Icc a t := ⟨hat, le_rfl⟩
  have e1 : (∫ r in a..t, deriv F r * G r + F r * deriv G r) = ∫ r in a..t, (U' r * G r + F r * W' r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [iU.ae_hasDerivAt_integral, iW.ae_hasDerivAt_integral] with r h1 h2 hr
    have hr' : r ∈ uIcc a t := uIoc_subset_uIcc hr
    rw [(h1 hr' a (by simp)).deriv, (h2 hr' a (by simp)).deriv]
  rw [e1, F0, G0, zero_mul, sub_zero] at key
  have i1 : IntervalIntegrable (fun r => U' r * G r) volume a t := iU.mul_continuousOn aG.continuousOn
  have i2 : IntervalIntegrable (fun r => F r * W' r) volume a t := iW.continuousOn_mul aF.continuousOn
  have i3 : IntervalIntegrable (fun r => U' r * W a) volume a t := iU.mul_const _
  have i4 : IntervalIntegrable (fun r => U a * W' r) volume a t := iW.const_mul _
  have hi := (i1.add i2).add (i3.add i4)
  have e2 : ∀ r ∈ uIcc a t, U' r * G r + F r * W' r + (U' r * W a + U a * W' r) = U' r * W r + U r * W' r := by
    intro r hr
    rw [uIcc_of_le hat] at hr
    rw [hU r hr, hW r hr]
    simp only [hF, hG]
    ring
  refine ⟨hi.congr fun r hr => e2 r (uIoc_subset_uIcc hr), ?_⟩
  rw [← intervalIntegral.integral_congr e2, intervalIntegral.integral_add (i1.add i2) (i3.add i4), key,
    intervalIntegral.integral_add i3 i4, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hU t tt, hW t tt]
  simp only [hF, hG]
  ring

/-- The integral of a product of two functions of `(t, x)` that are integrals in the time. -/
theorem ac_bilin {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {a T : ℝ} (haT : a ≤ T) {u u' w w' : ℝ → α → ℝ}
    (hu : ∀ᵐ x ∂μ, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => u' r x) volume a t ∧ u t x = u a x + ∫ r in a..t, u' r x)
    (hw : ∀ᵐ x ∂μ, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => w' r x) volume a t ∧ w t x = w a x + ∫ r in a..t, w' r x)
    (hi : Integrable (fun q : ℝ × α => u' q.1 q.2 * w q.1 q.2 + u q.1 q.2 * w' q.1 q.2) ((volume.restrict (Ioc a T)).prod μ))
    (h0 : Integrable (fun x => u a x * w a x) μ) :
    (∀ t ∈ Icc a T, Integrable (fun x => u t x * w t x) μ) ∧
    IntervalIntegrable (fun r => ∫ x, (u' r x * w r x + u r x * w' r x) ∂μ) volume a T ∧
    ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, ∫ x, u t₁ x * w t₁ x ∂μ = (∫ x, u t₀ x * w t₀ x ∂μ) +
      ∫ r in t₀..t₁, ∫ x, (u' r x * w r x + u r x * w' r x) ∂μ := by
  set F : ℝ × α → ℝ := fun q => u' q.1 q.2 * w q.1 q.2 + u q.1 q.2 * w' q.1 q.2 with hF
  have hiF : IntervalIntegrable (fun r => ∫ x, F (r, x) ∂μ) volume a T := by
    rw [intervalIntegrable_iff, uIoc_of_le haT]
    exact hi.integral_prod_left
  have hit : ∀ t ∈ Icc a T, Integrable F ((volume.restrict (Ioc a t)).prod μ) := fun t ht =>
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have key : ∀ t ∈ Icc a T, ∀ᵐ x ∂μ, u t x * w t x = u a x * w a x + ∫ r in Ioc a t, F (r, x) := by
    intro t ht
    filter_upwards [hu, hw] with x h1 h2
    have := (prod_ftc ht.1 (h1 t ht).1 (h2 t ht).1 (fun r hr => (h1 r ⟨hr.1, hr.2.trans ht.2⟩).2) fun r hr => (h2 r ⟨hr.1, hr.2.trans ht.2⟩).2).2
    rw [this, intervalIntegral.integral_of_le ht.1]
  have val : ∀ t ∈ Icc a T, Integrable (fun x => u t x * w t x) μ ∧
      ∫ x, u t x * w t x ∂μ = (∫ x, u a x * w a x ∂μ) + ∫ r in a..t, ∫ x, F (r, x) ∂μ := by
    intro t ht
    have h1 := (hit t ht).integral_prod_right
    refine ⟨(h0.add h1).congr ?_, ?_⟩
    · filter_upwards [key t ht] with x hx
      rw [hx]; rfl
    · rw [integral_congr_ae (key t ht), integral_add h0 h1, intervalIntegral.integral_of_le ht.1]
      congr 1
      exact (integral_integral_swap (f := fun r x => F (r, x)) (hit t ht)).symm
  refine ⟨fun t ht => (val t ht).1, hiF, fun t₀ h₀ t₁ h₁ => ?_⟩
  have t1 : t₁ ∈ Icc a T := ⟨h₀.1.trans h₁.1, h₁.2⟩
  have j0 : IntervalIntegrable (fun r => ∫ x, F (r, x) ∂μ) volume a t₀ := hiF.mono_set (by
    rw [uIcc_of_le h₀.1, uIcc_of_le haT]; exact Icc_subset_Icc le_rfl h₀.2)
  have j1 : IntervalIntegrable (fun r => ∫ x, F (r, x) ∂μ) volume t₀ t₁ := hiF.mono_set (by
    rw [uIcc_of_le h₁.1, uIcc_of_le haT]; exact Icc_subset_Icc h₀.1 h₁.2)
  rw [(val t₁ t1).2, (val t₀ h₀).2, ← intervalIntegral.integral_add_adjacent_intervals j0 j1, add_assoc]

/-- Integration by parts in `x` for functions of `(x, v)`. -/
theorem x_parts {u u' w w' : ℝ → Vec3 → ℝ} (hu : ∀ᵐ v : Vec3, ∀ x, HasDerivAt (fun x => u x v) (u' x v) x)
    (hw : ∀ᵐ v : Vec3, ∀ x, HasDerivAt (fun x => w x v) (w' x v) x) (i1 : Integrable (fun z : Phase => u' z.1 z.2 * w z.1 z.2) volume)
    (i2 : Integrable (fun z : Phase => u z.1 z.2 * w' z.1 z.2) volume) (i3 : Integrable (fun z : Phase => u z.1 z.2 * w z.1 z.2) volume) :
    ∫ z : Phase, u' z.1 z.2 * w z.1 z.2 = -∫ z : Phase, u z.1 z.2 * w' z.1 z.2 := by
  have h : ∫ z : Phase, (u' z.1 z.2 * w z.1 z.2 + u z.1 z.2 * w' z.1 z.2) = 0 := by
    have i12 : Integrable (fun z : Phase => u' z.1 z.2 * w z.1 z.2 + u z.1 z.2 * w' z.1 z.2) volume := i1.add i2
    rw [Measure.volume_eq_prod] at i12 i3 ⊢
    rw [integral_prod_symm _ i12]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu, hw, i12.prod_left_ae, i3.prod_left_ae] with v h1 h2 h3 h4
    exact integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => u x v * w x v) (fun x => (h1 x).mul (h2 x)) h3 h4
  rw [integral_add i1 i2] at h
  linarith

/-! ### Products of derivatives on the line -/

lemma abs_le_sqrt_mul {x A q : ℝ} (hA : 0 ≤ A) (h : x ^ 2 ≤ A ^ 2 * q) : |x| ≤ A * Real.sqrt q := by
  rw [← Real.sqrt_sq hA, ← Real.sqrt_mul (sq_nonneg A)]
  exact Real.abs_le_sqrt h

lemma pt2 {A q k p r s : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hk : 0 ≤ k) (hp : p ^ 2 ≤ A ^ 2 * q) (hr : r ^ 2 ≤ A ^ 2 * k) (hs : s ^ 2 ≤ q * k) :
    |r * q + 2 * (p * s)| ≤ 1 / 2 * q ^ 2 + 9 / 2 * A ^ 2 * k := by
  have a1 := abs_le_sqrt_mul hA hp
  have a2 := abs_le_sqrt_mul hA hr
  have a3 : |s| ≤ Real.sqrt q * Real.sqrt k := by rw [← Real.sqrt_mul hq]; exact Real.abs_le_sqrt hs
  set η := Real.sqrt q with hη
  set κ := Real.sqrt k with hκ
  have e1 : η ^ 2 = q := Real.sq_sqrt hq
  have e2 : κ ^ 2 = k := Real.sq_sqrt hk
  have n1 : 0 ≤ η := Real.sqrt_nonneg _
  have n2 : 0 ≤ κ := Real.sqrt_nonneg _
  have b1 : |r * q| ≤ A * κ * q := by rw [abs_mul, abs_of_nonneg hq]; gcongr
  have b2 : |p * s| ≤ A * η * (η * κ) := by rw [abs_mul]; gcongr
  have b3 : |r * q + 2 * (p * s)| ≤ 3 * (A * κ * q) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 : ℝ), abs_two]
    have : A * η * (η * κ) = A * κ * q := by rw [← e1]; ring
    linarith
  refine b3.trans ?_
  rw [← e2]
  nlinarith [sq_nonneg (q - 3 * (A * κ))]

lemma pt3 {A q k p r s : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hk : 0 ≤ k) (hp : p ^ 2 ≤ A ^ 2 * q) (hr : r ^ 2 ≤ A ^ 2 * k) (hs : s ^ 2 ≤ q * k) :
    |r * q ^ 2 + 4 * (p * q * s)| ≤ 1 / 2 * q ^ 3 + 25 / 2 * A ^ 2 * (q * k) := by
  have a1 := abs_le_sqrt_mul hA hp
  have a2 := abs_le_sqrt_mul hA hr
  have a3 : |s| ≤ Real.sqrt q * Real.sqrt k := by rw [← Real.sqrt_mul hq]; exact Real.abs_le_sqrt hs
  set η := Real.sqrt q with hη
  set κ := Real.sqrt k with hκ
  have e1 : η ^ 2 = q := Real.sq_sqrt hq
  have e2 : κ ^ 2 = k := Real.sq_sqrt hk
  have n1 : 0 ≤ η := Real.sqrt_nonneg _
  have n2 : 0 ≤ κ := Real.sqrt_nonneg _
  have b1 : |r * q ^ 2| ≤ A * κ * q ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg q)]; gcongr
  have b2 : |p * q * s| ≤ A * η * q * (η * κ) := by rw [abs_mul, abs_mul, abs_of_nonneg hq]; gcongr
  have b3 : |r * q ^ 2 + 4 * (p * q * s)| ≤ 5 * (A * κ * q ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : A * η * q * (η * κ) = A * κ * q ^ 2 := by nth_rewrite 2 [← e1]; rw [← e1]; ring
    linarith
  refine b3.trans ?_
  rw [← e2]
  nlinarith [mul_nonneg hq (sq_nonneg (q - 5 * (A * κ)))]

lemma pt4 {t q m l : ℝ} (ht : 0 < t) (hq : 0 ≤ q) (hl : 0 ≤ l) (hm : m ^ 2 ≤ q * l) : |m * q| ≤ t * q ^ 3 + l / (4 * t) := by
  have a3 : |m| ≤ Real.sqrt q * Real.sqrt l := by rw [← Real.sqrt_mul hq]; exact Real.abs_le_sqrt hm
  set η := Real.sqrt q with hη
  set κ := Real.sqrt l with hκ
  have e1 : η ^ 2 = q := Real.sq_sqrt hq
  have e2 : κ ^ 2 = l := Real.sq_sqrt hl
  have n1 : 0 ≤ η := Real.sqrt_nonneg _
  have n2 : 0 ≤ κ := Real.sqrt_nonneg _
  have b1 : |m * q| ≤ η * κ * q := by rw [abs_mul, abs_of_nonneg hq]; gcongr
  refine b1.trans ?_
  rw [← e2, ← e1]
  have e : t * (η ^ 2) ^ 3 + κ ^ 2 / (4 * t) - η * κ * η ^ 2 = (2 * t * η ^ 3 - κ) ^ 2 / (4 * t) := by field_simp; ring
  have : 0 ≤ (2 * t * η ^ 3 - κ) ^ 2 / (4 * t) := by positivity
  linarith

/-- Scalar functions on the line that behave like the products of the derivatives of a function with values in a space with a scalar
product. -/
structure Ln (A Q : ℝ) (p q r s k m l : ℝ → ℝ) : Prop where
  hA : 0 < A
  dp : ∀ x, HasDerivAt p (q x + r x) x
  dq : ∀ x, HasDerivAt q (2 * s x) x
  ds : ∀ x, HasDerivAt s (k x + m x) x
  mr : Measurable r
  mkk : Measurable k
  mm : Measurable m
  q0 : ∀ x, 0 ≤ q x
  k0 : ∀ x, 0 ≤ k x
  l0 : ∀ x, 0 ≤ l x
  hp : ∀ x, p x ^ 2 ≤ A ^ 2 * q x
  hr : ∀ x, r x ^ 2 ≤ A ^ 2 * k x
  hs : ∀ x, s x ^ 2 ≤ q x * k x
  hm : ∀ x, m x ^ 2 ≤ q x * l x
  qQ : ∀ x, q x ≤ Q
  iq : Integrable q
  ik : Integrable k
  il : Integrable l

section Line

variable {A Q : ℝ} {p q r s k m l : ℝ → ℝ} (H : Ln A Q p q r s k m l)

include H

lemma Ln.cont : Continuous p ∧ Continuous q ∧ Continuous s :=
  ⟨continuous_iff_continuousAt.mpr fun x => (H.dp x).continuousAt, continuous_iff_continuousAt.mpr fun x => (H.dq x).continuousAt,
    continuous_iff_continuousAt.mpr fun x => (H.ds x).continuousAt⟩

lemma Ln.Q0 : 0 ≤ Q := (H.q0 0).trans (H.qQ 0)

lemma Ln.i2 : Integrable (fun x => q x ^ 2) := by
  obtain ⟨cp, cq, cs⟩ := H.cont
  refine (H.iq.const_mul Q).mono' (cq.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (H.qQ x) (H.q0 x)

lemma Ln.i3 : Integrable (fun x => q x ^ 3) := by
  obtain ⟨cp, cq, cs⟩ := H.cont
  refine (H.i2.const_mul Q).mono' (cq.pow 3).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (H.q0 x) _), pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right (H.qQ x) (sq_nonneg _)

lemma Ln.iqk : Integrable (fun x => q x * k x) := by
  obtain ⟨cp, cq, cs⟩ := H.cont
  refine (H.ik.const_mul Q).mono' (cq.measurable.mul H.mkk).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (H.q0 x) (H.k0 x))]
  exact mul_le_mul_of_nonneg_right (H.qQ x) (H.k0 x)

/-- `∫ q² ≤ 9 A² ∫ k`. -/
theorem Ln.gn2 : ∫ x, q x ^ 2 ≤ 9 * A ^ 2 * ∫ x, k x := by
  obtain ⟨cp, cq, cs⟩ := H.cont
  have mr := H.mr
  have b := fun x => pt2 H.hA.le (H.q0 x) (H.k0 x) (H.hp x) (H.hr x) (H.hs x)
  have idom := (H.i2.const_mul (1 / 2)).add (H.ik.const_mul (9 / 2 * A ^ 2))
  have i1 : Integrable fun x => r x * q x + 2 * (p x * s x) :=
    idom.mono' (by fun_prop : Measurable fun x => r x * q x + 2 * (p x * s x)).aestronglyMeasurable (Eventually.of_forall b)
  have ip : Integrable fun x => p x * q x := by
    refine (H.i2.add (H.iq.const_mul (A ^ 2))).mono' (cp.mul cq).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h1 := H.hp x
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (p x + q x), sq_nonneg (p x - q x), sq_nonneg (p x), sq_nonneg (q x)]
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => p x * q x)
    (f' := fun x => q x ^ 2 + (r x * q x + 2 * (p x * s x))) (fun x => ((H.dp x).mul (H.dq x)).congr_deriv (by ring)) (H.i2.add i1) ip
  rw [integral_add H.i2 i1] at hz
  have h2 : -(∫ x, (r x * q x + 2 * (p x * s x))) ≤ ∫ x, (1 / 2 * q x ^ 2 + 9 / 2 * A ^ 2 * k x) := by
    rw [← integral_neg]
    exact integral_mono i1.neg idom fun x => (neg_le_abs _).trans (b x)
  rw [integral_add (H.i2.const_mul _) (H.ik.const_mul _), integral_const_mul, integral_const_mul] at h2
  linarith

/-- `∫ q k ≤ 25 A² ∫ l`. -/
theorem Ln.gn3 : ∫ x, q x * k x ≤ 25 * A ^ 2 * ∫ x, l x := by
  obtain ⟨cp, cq, cs⟩ := H.cont
  have mr := H.mr
  have mm := H.mm
  have mk := H.mkk
  have hA := H.hA
  -- the first identity
  have b := fun x => pt3 hA.le (H.q0 x) (H.k0 x) (H.hp x) (H.hr x) (H.hs x)
  have idom := (H.i3.const_mul (1 / 2)).add (H.iqk.const_mul (25 / 2 * A ^ 2))
  have i1 : Integrable fun x => r x * q x ^ 2 + 4 * (p x * q x * s x) :=
    idom.mono' (by fun_prop : Measurable fun x => r x * q x ^ 2 + 4 * (p x * q x * s x)).aestronglyMeasurable (Eventually.of_forall b)
  have ip : Integrable fun x => p x * q x ^ 2 := by
    refine (H.i3.add (H.i2.const_mul (A ^ 2))).mono' (cp.mul (cq.pow 2)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h1 := H.hp x
    have h0 := H.q0 x
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    have h3 := mul_nonneg h0 (sub_nonneg.mpr h1)
    constructor <;> nlinarith [mul_nonneg h0 (sq_nonneg (p x + q x)), mul_nonneg h0 (sq_nonneg (p x - q x)), mul_nonneg h0 (sq_nonneg (p x)),
      mul_nonneg h0 (sq_nonneg (q x))]
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => p x * q x ^ 2)
    (f' := fun x => q x ^ 3 + (r x * q x ^ 2 + 4 * (p x * q x * s x))) (fun x => ((H.dp x).mul ((H.dq x).pow 2)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]; ring)) (H.i3.add i1) ip
  rw [integral_add H.i3 i1] at hz
  have h2 : -(∫ x, (r x * q x ^ 2 + 4 * (p x * q x * s x))) ≤ ∫ x, (1 / 2 * q x ^ 3 + 25 / 2 * A ^ 2 * (q x * k x)) := by
    rw [← integral_neg]
    exact integral_mono i1.neg idom fun x => (neg_le_abs _).trans (b x)
  rw [integral_add (H.i3.const_mul _) (H.iqk.const_mul _), integral_const_mul, integral_const_mul] at h2
  -- the second identity
  set t := 1 / (50 * A ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have b' := fun x => pt4 ht0 (H.q0 x) (H.l0 x) (H.hm x)
  have idom' := (H.i3.const_mul t).add (H.il.div_const (4 * t))
  have j1 : Integrable fun x => m x * q x :=
    idom'.mono' (by fun_prop : Measurable fun x => m x * q x).aestronglyMeasurable (Eventually.of_forall b')
  have j2 : Integrable fun x => 2 * s x ^ 2 := by
    refine (H.iqk.const_mul 2).mono' (by fun_prop : Measurable fun x => 2 * s x ^ 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [H.hs x]
  have jp : Integrable fun x => s x * q x := by
    refine (H.iqk.add H.i2).mono' (cs.mul cq).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h1 := H.hs x
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (s x + q x), sq_nonneg (s x - q x), sq_nonneg (s x), sq_nonneg (q x)]
  have j3 := j1.add j2
  have hz' := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => s x * q x)
    (f' := fun x => q x * k x + (m x * q x + 2 * s x ^ 2)) (fun x => ((H.ds x).mul (H.dq x)).congr_deriv (by ring)) (H.iqk.add j3) jp
  rw [integral_add H.iqk (show Integrable fun x => m x * q x + 2 * s x ^ 2 from j3), integral_add j1 j2] at hz'
  have h3 : -(∫ x, m x * q x) ≤ ∫ x, (t * q x ^ 3 + l x / (4 * t)) := by
    rw [← integral_neg]
    exact integral_mono j1.neg idom' fun x => (neg_le_abs _).trans (b' x)
  rw [integral_add (H.i3.const_mul _) (H.il.div_const _), integral_const_mul, integral_div] at h3
  have h4 : 0 ≤ ∫ x, 2 * s x ^ 2 := integral_nonneg fun x => by positivity
  have h5 : ∫ x, q x ^ 3 ≤ 25 * A ^ 2 * ∫ x, q x * k x := by linarith
  have h6 : t * ∫ x, q x ^ 3 ≤ 1 / 2 * ∫ x, q x * k x := by
    calc _ ≤ t * (25 * A ^ 2 * ∫ x, q x * k x) := by gcongr
      _ = _ := by rw [ht]; field_simp; ring
  have h7 : (∫ x, l x) / (4 * t) = 25 / 2 * A ^ 2 * ∫ x, l x := by rw [ht]; field_simp; ring
  rw [h7] at h3
  linarith

end Line

end DiffusionWaves.FB.EN
