-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

def gaussian (a x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * a))⁻¹ * Real.exp (-(1 / (4 * a)) * x ^ 2)

lemma gaussian_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < gaussian a x := by
  unfold gaussian
  positivity

lemma gaussian_one (y₀ y : ℝ) :
    gaussian 1 (y - y₀) = heatOne y₀ y := by
  unfold gaussian heatOne
  rw [mul_one, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi)]
  congr 2
  ring

lemma gaussian_integrable {a : ℝ} (ha : 0 < a) (y₀ : ℝ) :
    Integrable (fun y => gaussian a (y - y₀)) volume := by
  have h := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * a))
  simpa only [gaussian, sub_eq_add_neg] using
    (h.comp_add_right (-y₀)).const_mul (Real.sqrt (4 * Real.pi * a))⁻¹

lemma gaussian_mass {a : ℝ} (ha : 0 < a) (y₀ : ℝ) :
    (∫ y, gaussian a (y - y₀)) = 1 := by
  have h : Real.pi / (1 / (4 * a)) = 4 * Real.pi * a := by
    field_simp
  simp only [gaussian, sub_eq_add_neg]
  rw [integral_const_mul]
  rw [integral_add_right_eq_self
    (fun x : ℝ => Real.exp (-(1 / (4 * a)) * x ^ 2)) (-y₀)]
  rw [integral_gaussian, h, inv_mul_cancel₀ (by positivity)]

lemma heatOne_pos (y₀ y : ℝ) : 0 < heatOne y₀ y := by
  rw [← gaussian_one]
  exact gaussian_pos one_pos _

lemma heatOne_deriv (y₀ y : ℝ) :
    HasDerivAt (heatOne y₀) (-(y - y₀) / 2 * heatOne y₀ y) y := by
  have h := (((((hasDerivAt_id' y).sub_const y₀).pow 2).neg.div_const 4).exp).const_mul
    ((4 * Real.pi) ^ (-(1 / 2) : ℝ))
  unfold heatOne
  simp only [Pi.neg_apply, Pi.pow_apply] at h
  convert h using 1 <;> ring

abbrev BackPoint := ℝ × ℝ

def backTime (δ s : ℝ) (q : BackPoint) : ℝ :=
  s + (δ * |q.1|) ^ 2

def backShift (δ : ℝ) (p q : BackPoint) : BackPoint :=
  (backTime δ p.1 q, p.2 + δ * |q.1| * q.2)

def backRaw (D δ t s : ℝ) (q : BackPoint) : ℝ :=
  if backTime δ s q ≤ t then
    δ * ((2 * D)⁻¹ * (Real.sqrt (4 * Real.pi * D))⁻¹) * q.2 *
      Real.exp (-(1 / (4 * D)) * q.2 ^ 2)
  else 0

def backWeight (D δ t y₀ : ℝ) (p : BackPoint) : ℝ :=
  Real.exp ((t - p.1) / δ ^ 2 -
    (p.2 - y₀) ^ 2 / (4 + 8 * D * (t - p.1)))

def backMajor (D B : ℝ) (q : BackPoint) : ℝ :=
  (((2 * D)⁻¹ * (Real.sqrt (4 * Real.pi * D))⁻¹) * B * Real.exp (4 * D)) *
    (Real.exp (-(1 : ℝ) * q.1 ^ 2) *
      Real.exp (-(1 / (16 * D)) * q.2 ^ 2))

lemma backMajor_integrable {D : ℝ} (hD : 0 < D) (B : ℝ) :
    Integrable (backMajor D B) volume := by
  have h₁ := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have h₂ := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (16 * D))
  unfold backMajor
  exact (h₁.mul_prod h₂).const_mul _

lemma backMajor_nonneg {D B : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (q : BackPoint) : 0 ≤ backMajor D B q := by
  unfold backMajor
  positivity

lemma exists_backStep {D : ℝ} (hD : 0 < D) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ * (∫ q, backMajor D B q) ≤ 1 / 2 := by
  let M := ∫ q, backMajor D B q
  refine ⟨1 / (2 * (|M| + 1)), by positivity, ?_⟩
  change 1 / (2 * (|M| + 1)) * M ≤ 1 / 2
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (|M| + 1))).2
  linarith [le_abs_self M]

structure BackData where
  D : ℝ
  T : ℝ
  t : ℝ
  y₀ : ℝ
  B : ℝ
  δ : ℝ
  b : BackPoint → ℝ
  hD : 0 < D
  hT : T < t
  hB : 0 ≤ B
  hδ : 0 < δ
  hb : Continuous b
  bound : ∀ p, |b p| ≤ B
  small : δ * (∫ q, backMajor D B q) ≤ 1 / 2

def backBase (A : BackData) (p : BackPoint) : ℝ :=
  gaussian (1 + A.D * (A.t - p.1)) (p.2 - A.y₀)

def backW (A : BackData) : BackPoint → ℝ :=
  backWeight A.D A.δ A.t A.y₀

def backCoeff (A : BackData) (p q : BackPoint) : ℝ :=
  backRaw A.D A.δ A.t p.1 q * A.b (backShift A.δ p q)

def backApply (A : BackData) (u : BackPoint → ℝ) (p : BackPoint) : ℝ :=
  ∫ q, backCoeff A p q * u (backShift A.δ p q)

def backC : ℝ := (Real.sqrt (4 * Real.pi))⁻¹

lemma backC_pos : 0 < backC := by
  unfold backC
  positivity

lemma backW_pos (A : BackData) (p : BackPoint) : 0 < backW A p := by
  exact Real.exp_pos _

lemma backBase_measurable (A : BackData) : Measurable (backBase A) := by
  unfold backBase gaussian
  fun_prop

lemma backShift_continuous (δ : ℝ) :
    Continuous (Function.uncurry (backShift δ)) := by
  unfold Function.uncurry backShift backTime
  fun_prop

lemma backCoeff_measurable (A : BackData) :
    Measurable (Function.uncurry (backCoeff A)) := by
  have hb := A.hb.measurable
  unfold Function.uncurry backCoeff backRaw backShift backTime
  apply Measurable.mul
  · apply Measurable.ite
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · fun_prop
    · exact measurable_const
  · fun_prop

lemma backApply_measurable (A : BackData) {u : BackPoint → ℝ}
    (hu : Measurable u) : Measurable (backApply A u) := by
  have hm : Measurable (fun z : BackPoint × BackPoint =>
      backCoeff A z.1 z.2 * u (backShift A.δ z.1 z.2)) :=
    (backCoeff_measurable A).mul
      (hu.comp (backShift_continuous A.δ).measurable)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma backBase_bound (A : BackData) (p : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) :
    |backBase A p| ≤ backC * backW A p := by
  have hD := A.hD
  have hr : 0 ≤ A.t - p.1 := sub_nonneg.mpr hp.2
  have ha : 0 < 1 + A.D * (A.t - p.1) := by positivity
  have h₁ : (Real.sqrt (4 * Real.pi * (1 + A.D * (A.t - p.1))))⁻¹ ≤ backC := by
    unfold backC
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * Real.pi)
      (mul_nonneg hD.le hr)]
  have h₂ : (p.2 - A.y₀) ^ 2 / (4 + 8 * A.D * (A.t - p.1)) ≤
      (p.2 - A.y₀) ^ 2 / (4 * (1 + A.D * (A.t - p.1))) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith [mul_nonneg hD.le hr]
  have h₃ : -(1 / (4 * (1 + A.D * (A.t - p.1)))) * (p.2 - A.y₀) ^ 2 ≤
      (A.t - p.1) / A.δ ^ 2 -
        (p.2 - A.y₀) ^ 2 / (4 + 8 * A.D * (A.t - p.1)) := by
    have hn : 0 ≤ (A.t - p.1) / A.δ ^ 2 := div_nonneg hr (sq_nonneg _)
    rw [neg_mul, div_mul_eq_mul_div, one_mul]
    linarith
  rw [abs_of_pos (show 0 < backBase A p from gaussian_pos ha _)]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr h₃) (Real.exp_pos _).le backC_pos.le

lemma backW_integrable (A : BackData) {s : ℝ} (hs : s ∈ Icc A.T A.t) :
    Integrable (fun y => backW A (s, y)) volume := by
  have hD := A.hD
  have hr : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
  have h := integrable_exp_neg_mul_sq
    (by positivity : 0 < 1 / (4 + 8 * A.D * (A.t - s)))
  have hi := (h.comp_add_right (-A.y₀)).const_mul (Real.exp ((A.t - s) / A.δ ^ 2))
  apply hi.congr
  filter_upwards with y
  simp only [backW, backWeight, ← Real.exp_add]
  congr 1
  ring

lemma backWeight_decay (A : BackData) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc A.T A.t, ∀ y,
      backW A (s, y) ≤ C * Real.exp (-|y|) := by
  let R := 4 + 8 * A.D * (A.t - A.T)
  refine ⟨Real.exp ((A.t - A.T) / A.δ ^ 2 + |A.y₀| + R / 4),
    Real.exp_pos _, ?_⟩
  intro s hs y
  have hD := A.hD
  have hr : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
  have hd : 0 < 4 + 8 * A.D * (A.t - s) := by positivity
  have hR : 4 + 8 * A.D * (A.t - s) ≤ R := by
    unfold R
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hs.1)]
  have hq : |y - A.y₀| - (4 + 8 * A.D * (A.t - s)) / 4 ≤
      (y - A.y₀) ^ 2 / (4 + 8 * A.D * (A.t - s)) := by
    apply (le_div_iff₀ hd).2
    nlinarith [sq_nonneg (2 * |y - A.y₀| - (4 + 8 * A.D * (A.t - s))),
      sq_abs (y - A.y₀)]
  have ht : (A.t - s) / A.δ ^ 2 ≤ (A.t - A.T) / A.δ ^ 2 :=
    div_le_div_of_nonneg_right (sub_le_sub_left hs.1 _) (sq_nonneg _)
  have hy : |y| ≤ |y - A.y₀| + |A.y₀| := by
    simpa using abs_add_le (y - A.y₀) A.y₀
  unfold backW backWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

lemma backShift_mem (A : BackData) (p q : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) (hq : backTime A.δ p.1 q ≤ A.t) :
    (backShift A.δ p q).1 ∈ Icc A.T A.t := by
  exact ⟨hp.1.trans (le_add_of_nonneg_right (sq_nonneg _)), hq⟩

lemma back_space_square {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (v x Y : ℝ) :
    Y ^ 2 / (c + 8 * D * v ^ 2) ≤
      (Y + v * x) ^ 2 / c + x ^ 2 / (8 * D) := by
  have hd : 0 < c + 8 * D * v ^ 2 := by positivity
  apply (div_le_iff₀ hd).2
  field_simp
  nlinarith [sq_nonneg (c * x + 8 * D * v * (Y + v * x))]

lemma back_exponent (A : BackData) (p q : BackPoint)
    (hq : backTime A.δ p.1 q ≤ A.t) :
    |q.2| + -(1 / (4 * A.D)) * q.2 ^ 2 +
      ((A.t - (backShift A.δ p q).1) / A.δ ^ 2 -
        ((backShift A.δ p q).2 - A.y₀) ^ 2 /
          (4 + 8 * A.D * (A.t - (backShift A.δ p q).1))) ≤
      4 * A.D + (-(1 : ℝ) * q.1 ^ 2 + -(1 / (16 * A.D)) * q.2 ^ 2) +
        ((A.t - p.1) / A.δ ^ 2 -
          (p.2 - A.y₀) ^ 2 / (4 + 8 * A.D * (A.t - p.1))) := by
  let v := A.δ * |q.1|
  let c := 4 + 8 * A.D * (A.t - backTime A.δ p.1 q)
  have hD := A.hD
  have hδ := A.hδ
  have hc : 0 < c := by
    have := sub_nonneg.mpr hq
    unfold c
    positivity
  have hspace := back_space_square hD hc v q.2 (p.2 - A.y₀)
  have he : c + 8 * A.D * v ^ 2 = 4 + 8 * A.D * (A.t - p.1) := by
    unfold c v backTime
    ring
  rw [he] at hspace
  have hx : |q.2| ≤ q.2 ^ 2 / (16 * A.D) + 4 * A.D := by
    have he' : |q.2| - 4 * A.D ≤ q.2 ^ 2 / (16 * A.D) := by
      apply (le_div_iff₀ (by positivity : 0 < 16 * A.D)).2
      nlinarith [sq_nonneg (|q.2| - 8 * A.D), sq_abs q.2]
    linarith
  have ht : (A.t - backTime A.δ p.1 q) / A.δ ^ 2 =
      (A.t - p.1) / A.δ ^ 2 - q.1 ^ 2 := by
    unfold backTime
    rw [mul_pow, sq_abs]
    field_simp
    ring
  have hxy : p.2 + A.δ * |q.1| * q.2 - A.y₀ =
      p.2 - A.y₀ + v * q.2 := by
    unfold v
    ring
  simp only [backShift, hxy, ht]
  change |q.2| + -(1 / (4 * A.D)) * q.2 ^ 2 +
      ((A.t - p.1) / A.δ ^ 2 - q.1 ^ 2 -
        (p.2 - A.y₀ + v * q.2) ^ 2 / c) ≤ _
  have he₁ : 1 / (4 * A.D) * q.2 ^ 2 = 4 * (q.2 ^ 2 / (16 * A.D)) := by
    field_simp
    <;> ring
  have he₂ : 1 / (16 * A.D) * q.2 ^ 2 = q.2 ^ 2 / (16 * A.D) := by ring
  have he₃ : q.2 ^ 2 / (8 * A.D) = 2 * (q.2 ^ 2 / (16 * A.D)) := by
    field_simp
    <;> ring
  linarith

lemma back_kernel_bound (A : BackData) (p q : BackPoint)
    (hq : backTime A.δ p.1 q ≤ A.t) :
    |backCoeff A p q| * backW A (backShift A.δ p q) ≤
      A.δ * backMajor A.D A.B q * backW A p := by
  let c := (2 * A.D)⁻¹ * (Real.sqrt (4 * Real.pi * A.D))⁻¹
  have hD := A.hD
  have hδ := A.hδ
  have hB := A.hB
  have hc : 0 < c := by unfold c; positivity
  have hx : |q.2| ≤ Real.exp |q.2| := by
    linarith [Real.add_one_le_exp |q.2|]
  have hw := backW_pos A (backShift A.δ p q)
  have hcoef : |backCoeff A p q| =
      A.δ * c * |q.2| * Real.exp (-(1 / (4 * A.D)) * q.2 ^ 2) *
        |A.b (backShift A.δ p q)| := by
    unfold backCoeff backRaw
    rw [if_pos hq]
    change |A.δ * c * q.2 * _ * _| = _
    simp only [abs_mul, abs_of_pos hδ, abs_of_pos hc, abs_of_pos (Real.exp_pos _)]
  rw [hcoef]
  calc
    _ ≤ A.δ * c * Real.exp |q.2| * Real.exp (-(1 / (4 * A.D)) * q.2 ^ 2) *
        A.B * backW A (backShift A.δ p q) := by
      gcongr
      exact A.bound _
    _ = (A.δ * c * A.B) *
        (Real.exp |q.2| * Real.exp (-(1 / (4 * A.D)) * q.2 ^ 2) *
          backW A (backShift A.δ p q)) := by ring
    _ ≤ (A.δ * c * A.B) *
        (Real.exp (4 * A.D) *
          (Real.exp (-(1 : ℝ) * q.1 ^ 2) *
            Real.exp (-(1 / (16 * A.D)) * q.2 ^ 2)) * backW A p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [backW, backWeight, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (back_exponent A p q hq)
    _ = _ := by
      unfold backMajor c
      ring

lemma back_integrand_bound (A : BackData) {u : BackPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → |u p| ≤ M * backW A p)
    (p q : BackPoint) (hp : p.1 ∈ Icc A.T A.t) :
    |backCoeff A p q * u (backShift A.δ p q)| ≤
      (M * (A.δ * backW A p)) * backMajor A.D A.B q := by
  by_cases hq : backTime A.δ p.1 q ≤ A.t
  · rw [abs_mul]
    calc
      _ ≤ |backCoeff A p q| * (M * backW A (backShift A.δ p q)) :=
        mul_le_mul_of_nonneg_left (hu _ (backShift_mem A p q hp hq)) (abs_nonneg _)
      _ = M * (|backCoeff A p q| * backW A (backShift A.δ p q)) := by ring
      _ ≤ M * (A.δ * backMajor A.D A.B q * backW A p) :=
        mul_le_mul_of_nonneg_left (back_kernel_bound A p q hq) hM
      _ = _ := by ring
  · have hδ := A.hδ
    have hw := backW_pos A p
    have hm := backMajor_nonneg A.hD A.hB q
    simp only [backCoeff, backRaw, if_neg hq, zero_mul, abs_zero]
    positivity

lemma backApply_bound (A : BackData) {u : BackPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → |u p| ≤ M * backW A p)
    (p : BackPoint) (hp : p.1 ∈ Icc A.T A.t) :
    |backApply A u p| ≤ (1 / 2 * M) * backW A p := by
  have hw := backW_pos A p
  have hi := (backMajor_integrable A.hD A.B).const_mul (M * (A.δ * backW A p))
  unfold backApply
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ q, (M * (A.δ * backW A p)) * backMajor A.D A.B q := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with q
      rw [Real.norm_eq_abs]
      exact back_integrand_bound A hM hu p q hp
    _ = (A.δ * (∫ q, backMajor A.D A.B q)) * (M * backW A p) := by
      rw [integral_const_mul]
      ring
    _ ≤ 1 / 2 * (M * backW A p) :=
      mul_le_mul_of_nonneg_right A.small (by positivity)
    _ = _ := by ring

def backTerm (A : BackData) : ℕ → BackPoint → ℝ
  | 0 => backBase A
  | n + 1 => backApply A (backTerm A n)

lemma backTerm_measurable (A : BackData) (n : ℕ) :
    Measurable (backTerm A n) := by
  induction n with
  | zero => exact backBase_measurable A
  | succ n hn => exact backApply_measurable A hn

lemma backTerm_bound (A : BackData) (n : ℕ) (p : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) :
    |backTerm A n p| ≤ ((1 / 2 : ℝ) ^ n * backC) * backW A p := by
  induction n generalizing p with
  | zero =>
    simpa only [backTerm, pow_zero, one_mul] using backBase_bound A p hp
  | succ n hn =>
    have hc := backC_pos
    have h := backApply_bound A
      (show 0 ≤ (1 / 2 : ℝ) ^ n * backC by positivity) hn p hp
    rw [backTerm, pow_succ]
    exact h.trans_eq (by ring)

lemma back_geometric :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  convert hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) using 1
  norm_num

lemma back_summable {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, |f n| ≤ (1 / 2 : ℝ) ^ n * C) : Summable f := by
  apply Summable.of_norm_bounded (back_geometric.summable.mul_right C)
  intro n
  rw [Real.norm_eq_abs]
  exact h n

lemma back_tsum_bound {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, |f n| ≤ (1 / 2 : ℝ) ^ n * C) :
    |∑' n, f n| ≤ 2 * C := by
  have hs := back_summable h
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * C := by
      apply Summable.tsum_le_tsum _ hs.norm (back_geometric.summable.mul_right C)
      intro n
      rw [Real.norm_eq_abs]
      exact h n
    _ = 2 * C := (back_geometric.mul_right C).tsum_eq

def backSum (A : BackData) (p : BackPoint) : ℝ :=
  ∑' n, backTerm A n p

lemma backSum_summable (A : BackData) (p : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) :
    Summable (fun n => backTerm A n p) := by
  apply back_summable (C := backC * backW A p)
  intro n
  rw [← mul_assoc]
  exact backTerm_bound A n p hp

lemma backSum_bound (A : BackData) (p : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) :
    |backSum A p| ≤ 2 * (backC * backW A p) := by
  apply back_tsum_bound
  intro n
  rw [← mul_assoc]
  exact backTerm_bound A n p hp

lemma backSum_decay (A : BackData) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc A.T A.t, ∀ y,
      |backSum A (s, y)| ≤ C * Real.exp (-|y|) := by
  obtain ⟨C, hC, hc⟩ := backWeight_decay A
  have h := backC_pos
  refine ⟨2 * (backC * C), by positivity, ?_⟩
  intro s hs y
  calc
    _ ≤ 2 * (backC * backW A (s, y)) := backSum_bound A _ hs
    _ ≤ 2 * (backC * (C * Real.exp (-|y|))) := by
      gcongr
      exact hc s hs y
    _ = _ := by ring

lemma back_integral_series {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hg : Integrable g μ)
    (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, |f n x| ≤ (1 / 2 : ℝ) ^ n * g x) :
    Integrable (fun x => ∑' n, f n x) μ ∧
      (∫ x, ∑' n, f n x ∂μ) = ∑' n, ∫ x, f n x ∂μ := by
  have hi : ∀ n, Integrable (f n) μ := by
    intro n
    apply (hg.const_mul ((1 / 2 : ℝ) ^ n)).mono' (hm n).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hb n x
  have hs : Summable (fun n => ∫ x, ‖f n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun x => norm_nonneg (f n x)))
      _ (back_geometric.summable.mul_right (∫ x, g x ∂μ))
    intro n
    rw [← integral_const_mul]
    apply integral_mono (hi n).norm (hg.const_mul _)
    intro x
    change ‖f n x‖ ≤ (1 / 2 : ℝ) ^ n * g x
    rw [Real.norm_eq_abs]
    exact hb n x
  refine ⟨?_, (integral_tsum_of_summable_integral_norm hi hs).symm⟩
  apply (hg.const_mul 2).mono' (Measurable.tsum hm).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact back_tsum_bound (fun n => hb n x)

lemma backSum_mild (A : BackData) (p : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) :
    backSum A p = backBase A p + backApply A (backSum A) p := by
  let f : ℕ → BackPoint → ℝ := fun n q =>
    backCoeff A p q * backTerm A n (backShift A.δ p q)
  let g : BackPoint → ℝ := fun q =>
    (backC * (A.δ * backW A p)) * backMajor A.D A.B q
  have hg : Integrable g volume :=
    (backMajor_integrable A.hD A.B).const_mul _
  have hm : ∀ n, Measurable (f n) := by
    intro n
    have hc : Measurable (fun q => backCoeff A p q) :=
      (backCoeff_measurable A).comp (measurable_const.prodMk measurable_id)
    have hq : Measurable (fun q => backShift A.δ p q) :=
      (backShift_continuous A.δ).measurable.comp (measurable_const.prodMk measurable_id)
    exact hc.mul ((backTerm_measurable A n).comp hq)
  have hb : ∀ n q, |f n q| ≤ (1 / 2 : ℝ) ^ n * g q := by
    intro n q
    have hc := backC_pos
    have h := back_integrand_bound A
      (show 0 ≤ (1 / 2 : ℝ) ^ n * backC by positivity)
      (backTerm_bound A n) p q hp
    exact h.trans_eq (by unfold g; ring)
  have hi := (back_integral_series hg hm hb).2
  have he : backApply A (backSum A) p = ∑' n, backTerm A (n + 1) p := by
    change (∫ q, backCoeff A p q * (∑' n, backTerm A n (backShift A.δ p q))) =
      ∑' n, ∫ q, f n q
    rw [← hi]
    apply integral_congr_ae
    filter_upwards with q
    unfold f
    rw [tsum_mul_left]
  rw [he]
  exact (backSum_summable A p hp).tsum_eq_zero_add

lemma backRaw_neg (A : BackData) (s : ℝ) (q : BackPoint) :
    backRaw A.D A.δ A.t s (-q) = -backRaw A.D A.δ A.t s q := by
  unfold backRaw backTime
  simp only [Prod.fst_neg, Prod.snd_neg, abs_neg, neg_sq]
  split <;> ring

lemma back_inner_integral (A : BackData) (u : BackPoint → ℝ)
    (s : ℝ) (q : BackPoint) :
    (∫ y, backCoeff A (s, y) q * u (backShift A.δ (s, y) q)) =
      backRaw A.D A.δ A.t s q *
        ∫ z, A.b (backTime A.δ s q, z) * u (backTime A.δ s q, z) := by
  simp only [backCoeff, backShift, mul_assoc]
  rw [integral_const_mul]
  exact congrArg (fun r => backRaw A.D A.δ A.t s q * r)
    (integral_add_right_eq_self
      (fun z : ℝ => A.b (backTime A.δ s q, z) * u (backTime A.δ s q, z))
      (A.δ * (|q.1| * q.2)))

lemma backApply_mass (A : BackData) {u : BackPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hm : Measurable u)
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → |u p| ≤ M * backW A p)
    (s : ℝ) (hs : s ∈ Icc A.T A.t) :
    (∫ y, backApply A u (s, y)) = 0 := by
  let F : ℝ → BackPoint → ℝ := fun y q =>
    backCoeff A (s, y) q * u (backShift A.δ (s, y) q)
  have hf : Measurable (Function.uncurry F) := by
    have h : Measurable (fun z : ℝ × BackPoint => ((s, z.1), z.2)) := by fun_prop
    exact ((backCoeff_measurable A).comp h).mul
      (hm.comp ((backShift_continuous A.δ).measurable.comp h))
  have hi : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume : Measure BackPoint)) := by
    have h := ((backW_integrable A hs).const_mul (M * A.δ)).mul_prod
      (backMajor_integrable A.hD A.B)
    apply h.mono' hf.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (back_integrand_bound A hM hu (s, z.1) z.2 hs).trans_eq (by ring)
  change (∫ y, ∫ q, F y q) = 0
  rw [integral_integral_swap hi]
  let J : BackPoint → ℝ := fun q => ∫ y, F y q
  have hneg : ∀ q, J (-q) = -J q := by
    intro q
    unfold J F
    rw [back_inner_integral, back_inner_integral, backRaw_neg]
    simp only [backTime, Prod.fst_neg, abs_neg, neg_mul]
  have he : (∫ q, J (-q)) = ∫ q, J q := integral_neg_eq_self J volume
  simp_rw [hneg] at he
  rw [integral_neg] at he
  change (∫ q, J q) = 0
  linarith

lemma backSum_mass (A : BackData) (s : ℝ) (hs : s ∈ Icc A.T A.t) :
    Integrable (fun y => backSum A (s, y)) volume ∧
      (∫ y, backSum A (s, y)) = 1 := by
  let f : ℕ → ℝ → ℝ := fun n y => backTerm A n (s, y)
  have hm : ∀ n, Measurable (f n) := by
    intro n
    exact (backTerm_measurable A n).comp (measurable_const.prodMk measurable_id)
  have hb : ∀ n y, |f n y| ≤ (1 / 2 : ℝ) ^ n * (backC * backW A (s, y)) := by
    intro n y
    rw [← mul_assoc]
    exact backTerm_bound A n _ hs
  obtain ⟨hi, he⟩ := back_integral_series
    ((backW_integrable A hs).const_mul backC) hm hb
  refine ⟨hi, he.trans ?_⟩
  have hz : ∀ n : ℕ, n ≠ 0 → (∫ y, f n y) = 0 := by
    intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      have hc := backC_pos
      exact backApply_mass A (show 0 ≤ (1 / 2 : ℝ) ^ n * backC by positivity)
        (backTerm_measurable A n) (backTerm_bound A n) s hs
  rw [tsum_eq_single 0 hz]
  have hD := A.hD
  have hr := sub_nonneg.mpr hs.2
  exact gaussian_mass (by positivity : 0 < 1 + A.D * (A.t - s)) A.y₀

lemma backSum_final (A : BackData) :
    (fun y => backSum A (A.t, y)) = heatOne A.y₀ := by
  funext y
  rw [backSum_mild A _ (show A.t ∈ Icc A.T A.t from ⟨A.hT.le, le_rfl⟩)]
  have hz : backApply A (backSum A) (A.t, y) = 0 := by
    unfold backApply
    have he : ∀ᵐ q : BackPoint ∂volume,
        backCoeff A (A.t, y) q * backSum A (backShift A.δ (A.t, y) q) = 0 := by
      have ha : ∀ᵐ q : BackPoint ∂volume, q.1 ≠ 0 := by
        change ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), q.1 ≠ 0
        rw [ae_iff]
        refine measure_mono_null ?_ (show
          ((volume : Measure ℝ).prod (volume : Measure ℝ))
            (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 by
              rw [Measure.prod_prod, measure_singleton, zero_mul])
        intro q hq
        change ¬q.1 ≠ 0 at hq
        exact ⟨not_not.mp hq, mem_univ _⟩
      filter_upwards [ha] with q hq
      have hδ := A.hδ
      have ht : ¬backTime A.δ A.t q ≤ A.t := by
        unfold backTime
        have hp : 0 < (A.δ * |q.1|) ^ 2 := by positivity
        linarith
      simp [backCoeff, backRaw, ht]
    exact integral_eq_zero_of_ae he
  rw [hz, add_zero]
  simpa only [backBase, sub_self, mul_zero, add_zero] using gaussian_one A.y₀ y

def backSolution (A : BackData) (s y : ℝ) : ℝ :=
  backSum A (s, y)

def backFlat (A : BackData) (p : BackPoint) : ℝ :=
  Real.exp ((A.t - p.1) / A.δ ^ 2)

lemma backW_le_flat (A : BackData) (p : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) :
    backW A p ≤ backFlat A p := by
  have hD := A.hD
  have hr := sub_nonneg.mpr hp.2
  unfold backW backWeight backFlat
  apply Real.exp_le_exp.mpr
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

lemma back_flat_kernel (A : BackData) (p q : BackPoint)
    (hp : p.1 ∈ Icc A.T A.t) (hq : backTime A.δ p.1 q ≤ A.t) :
    |backCoeff A p q| * backFlat A (backShift A.δ p q) ≤
      A.δ * backMajor A.D A.B q * backFlat A p := by
  let A' : BackData := { A with y₀ := (backShift A.δ p q).2 }
  have hk : |backCoeff A p q| * backW A' (backShift A.δ p q) ≤
      A.δ * backMajor A.D A.B q * backW A' p :=
    back_kernel_bound A' p q hq
  have hz : backW A' (backShift A.δ p q) =
      backFlat A (backShift A.δ p q) := by
    simp [backW, backWeight, backFlat, A']
  rw [hz] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (backW_le_flat A' p hp)
    (mul_nonneg A.hδ.le (backMajor_nonneg A.hD A.hB q)))

lemma back_flat_integrand (A : BackData) {u : BackPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → |u p| ≤ M * backFlat A p)
    (p q : BackPoint) (hp : p.1 ∈ Icc A.T A.t) :
    |backCoeff A p q * u (backShift A.δ p q)| ≤
      (M * (A.δ * backFlat A p)) * backMajor A.D A.B q := by
  by_cases hq : backTime A.δ p.1 q ≤ A.t
  · rw [abs_mul]
    calc
      _ ≤ |backCoeff A p q| * (M * backFlat A (backShift A.δ p q)) :=
        mul_le_mul_of_nonneg_left (hu _ (backShift_mem A p q hp hq)) (abs_nonneg _)
      _ = M * (|backCoeff A p q| * backFlat A (backShift A.δ p q)) := by ring
      _ ≤ M * (A.δ * backMajor A.D A.B q * backFlat A p) :=
        mul_le_mul_of_nonneg_left (back_flat_kernel A p q hp hq) hM
      _ = _ := by ring
  · have hδ := A.hδ
    have hw : 0 < backFlat A p := Real.exp_pos _
    have hm := backMajor_nonneg A.hD A.hB q
    simp only [backCoeff, backRaw, if_neg hq, zero_mul, abs_zero]
    positivity

lemma back_flat_integrable (A : BackData) {u : BackPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hm : Measurable u)
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → |u p| ≤ M * backFlat A p)
    (p : BackPoint) (hp : p.1 ∈ Icc A.T A.t) :
    Integrable (fun q => backCoeff A p q * u (backShift A.δ p q)) volume := by
  have hc : Measurable (fun q => backCoeff A p q) :=
    (backCoeff_measurable A).comp (measurable_const.prodMk measurable_id)
  have hq : Measurable (fun q => backShift A.δ p q) :=
    (backShift_continuous A.δ).measurable.comp (measurable_const.prodMk measurable_id)
  apply ((backMajor_integrable A.hD A.B).const_mul
    (M * (A.δ * backFlat A p))).mono' (hc.mul (hm.comp hq)).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_eq_abs]
  exact back_flat_integrand A hM hu p q hp

lemma back_flat_apply_bound (A : BackData) {u : BackPoint → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → |u p| ≤ M * backFlat A p)
    (p : BackPoint) (hp : p.1 ∈ Icc A.T A.t) :
    |backApply A u p| ≤ (1 / 2 * M) * backFlat A p := by
  have hw : 0 < backFlat A p := Real.exp_pos _
  have hi := (backMajor_integrable A.hD A.B).const_mul (M * (A.δ * backFlat A p))
  unfold backApply
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ q, (M * (A.δ * backFlat A p)) * backMajor A.D A.B q := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with q
      rw [Real.norm_eq_abs]
      exact back_flat_integrand A hM hu p q hp
    _ = (A.δ * (∫ q, backMajor A.D A.B q)) * (M * backFlat A p) := by
      rw [integral_const_mul]
      ring
    _ ≤ 1 / 2 * (M * backFlat A p) :=
      mul_le_mul_of_nonneg_right A.small (by positivity)
    _ = _ := by ring

lemma back_mild_unique (A : BackData) (u : BackPoint → ℝ)
    (hm : Measurable u)
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc A.T A.t, ∀ y,
      |u (s, y)| ≤ C * Real.exp (-|y|))
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t →
      u p = backBase A p + backApply A u p) :
    ∀ p : BackPoint, p.1 ∈ Icc A.T A.t → u p = backSum A p := by
  obtain ⟨C, hC, hc⟩ := hw
  have hc₀ := backC_pos
  have h₁ : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t →
      |u p| ≤ C * backFlat A p := by
    intro p hp
    apply (hc p.1 hp p.2).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    exact (neg_nonpos.mpr (abs_nonneg _)).trans
      (div_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg _))
  have h₂ : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t →
      |backSum A p| ≤ (2 * backC) * backFlat A p := by
    intro p hp
    apply (backSum_bound A p hp).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (backW_le_flat A p hp) (by positivity)
  have hms : Measurable (backSum A) := Measurable.tsum (backTerm_measurable A)
  have hd : ∀ n : ℕ, ∀ p : BackPoint, p.1 ∈ Icc A.T A.t →
      |u p - backSum A p| ≤
        ((1 / 2 : ℝ) ^ n * (C + 2 * backC)) * backFlat A p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [pow_zero, one_mul, add_mul]
      exact (abs_sub _ _).trans (add_le_add (h₁ p hp) (h₂ p hp))
    | succ n ih =>
      intro p hp
      have hk := back_flat_apply_bound A (u := fun z => u z - backSum A z)
        (show 0 ≤ (1 / 2 : ℝ) ^ n * (C + 2 * backC) by positivity) ih p hp
      have hi := back_flat_integrable A hC.le hm h₁ p hp
      have hj := back_flat_integrable A
        (show 0 ≤ 2 * backC by positivity) hms h₂ p hp
      unfold backApply at hk
      simp only [mul_sub] at hk
      rw [integral_sub hi hj] at hk
      rw [hu p hp, backSum_mild A p hp, add_sub_add_left_eq_sub, pow_succ]
      unfold backApply
      exact hk.trans_eq (by ring)
  intro p hp
  have hlim : Tendsto (fun n : ℕ =>
      ((1 / 2 : ℝ) ^ n * (C + 2 * backC)) * backFlat A p) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
          (C + 2 * backC)).mul_const (backFlat A p)
  have hz : |u p - backSum A p| ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall (fun n => hd n p hp))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end

end DiffusionWaves.BackExists
