-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupHeatAuxA

public import DiffusionWaves.Fluid.SupHeatAuxC

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

/-- The backward heat kernel of final width one that moves with speed `c`. -/
noncomputable def bk (c d t p s y : ℝ) : ℝ :=
  (Real.sqrt (1 + d * (t - s)))⁻¹ *
    Real.exp (-((y - p - c * (s - t)) ^ 2 * (1 + d * (t - s))⁻¹ / 4))

noncomputable def bk₁ (c d t p s y : ℝ) : ℝ :=
  -((y - p - c * (s - t)) * (1 + d * (t - s))⁻¹ / 2) * bk c d t p s y

noncomputable def bk₂ (c d t p s y : ℝ) : ℝ :=
  ((y - p - c * (s - t)) ^ 2 * (1 + d * (t - s))⁻¹ ^ 2 / 4 -
    (1 + d * (t - s))⁻¹ / 2) * bk c d t p s y

noncomputable def bks (c d t p s y : ℝ) : ℝ :=
  -c * bk₁ c d t p s y - d * bk₂ c d t p s y

noncomputable def bk₁s (c d t p s y : ℝ) : ℝ :=
  (c * (1 + d * (t - s))⁻¹ / 2 -
    d * (y - p - c * (s - t)) * (1 + d * (t - s))⁻¹ ^ 2 / 2) * bk c d t p s y -
    (y - p - c * (s - t)) * (1 + d * (t - s))⁻¹ / 2 * bks c d t p s y

lemma bk_pos_time {d t s : ℝ} (hd : 0 < d) (hs : s ≤ t) : 1 ≤ 1 + d * (t - s) :=
  le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr hs))

lemma shift_dy (c t p s y : ℝ) :
    HasDerivAt (fun x : ℝ => x - p - c * (s - t)) 1 y :=
  ((hasDerivAt_id' y).sub_const p).sub_const _

lemma shift_ds (c t p s y : ℝ) :
    HasDerivAt (fun v : ℝ => y - p - c * (v - t)) (-c) s := by
  have h := (((hasDerivAt_id' s).sub_const t).const_mul c).const_sub (y - p)
  exact h.congr_deriv (by ring)

lemma width_ds {d t s : ℝ} (hd : 0 < d) (hs : s ≤ t) :
    HasDerivAt (fun v : ℝ => (1 + d * (t - v))⁻¹) (d * (1 + d * (t - s))⁻¹ ^ 2) s := by
  have hp := zero_lt_one.trans_le (bk_pos_time hd hs)
  have h := ((((hasDerivAt_id' s).const_sub t).const_mul d).const_add 1).fun_inv hp.ne'
  refine h.congr_deriv ?_
  field_simp

lemma root_ds {d t s : ℝ} (hd : 0 < d) (hs : s ≤ t) :
    HasDerivAt (fun v : ℝ => (Real.sqrt (1 + d * (t - v)))⁻¹)
      (d * (1 + d * (t - s))⁻¹ / 2 * (Real.sqrt (1 + d * (t - s)))⁻¹) s := by
  have hp := zero_lt_one.trans_le (bk_pos_time hd hs)
  have hr := Real.sqrt_pos.mpr hp
  have h := (((((hasDerivAt_id' s).const_sub t).const_mul d).const_add 1).sqrt
    hp.ne').fun_inv hr.ne'
  refine h.congr_deriv ?_
  rw [Real.sq_sqrt hp.le]
  field_simp

lemma bk_dy (c d t p s y : ℝ) :
    HasDerivAt (bk c d t p s) (bk₁ c d t p s y) y := by
  have hx := shift_dy c t p s y
  have h := ((((hx.fun_pow 2).mul_const (1 + d * (t - s))⁻¹).div_const 4).fun_neg.exp).const_mul
    (Real.sqrt (1 + d * (t - s)))⁻¹
  refine h.congr_deriv ?_
  unfold bk₁ bk
  push_cast
  ring

lemma bk₁_dy (c d t p s y : ℝ) :
    HasDerivAt (bk₁ c d t p s) (bk₂ c d t p s y) y := by
  have hx := shift_dy c t p s y
  have h := ((hx.mul_const (1 + d * (t - s))⁻¹).div_const 2).fun_neg.mul (bk_dy c d t p s y)
  refine h.congr_deriv ?_
  unfold bk₂ bk₁
  ring

lemma bk_ds {c d t p s : ℝ} (hd : 0 < d) (hs : s ≤ t) (y : ℝ) :
    HasDerivAt (fun v => bk c d t p v y) (bks c d t p s y) s := by
  have hx := shift_ds c t p s y
  have h := (root_ds hd hs).mul
    (((hx.fun_pow 2).fun_mul (width_ds hd hs)).div_const 4).fun_neg.exp
  refine h.congr_deriv ?_
  unfold bks bk₁ bk₂ bk
  push_cast
  ring

lemma bk₁_ds {c d t p s : ℝ} (hd : 0 < d) (hs : s ≤ t) (y : ℝ) :
    HasDerivAt (fun v => bk₁ c d t p v y) (bk₁s c d t p s y) s := by
  have hx := shift_ds c t p s y
  have h := ((hx.fun_mul (width_ds hd hs)).div_const 2).fun_neg.mul
    (bk_ds (c := c) (p := p) hd hs y)
  refine h.congr_deriv ?_
  unfold bk₁s
  ring

lemma bks_dy (c d t p s y : ℝ) :
    HasDerivAt (bks c d t p s) (bk₁s c d t p s y) y := by
  have hx := shift_dy c t p s y
  have h₂ := ((((hx.fun_pow 2).mul_const ((1 + d * (t - s))⁻¹ ^ 2)).div_const 4).sub_const
    ((1 + d * (t - s))⁻¹ / 2)).mul (bk_dy c d t p s y)
  have h := ((bk₁_dy c d t p s y).const_mul (-c)).sub (h₂.const_mul d)
  refine h.congr_deriv ?_
  unfold bk₁s bks bk₂ bk₁
  push_cast
  ring

/-- The cut-off on `[p - n, p + n]`. -/
noncomputable def cut (n p y : ℝ) : ℝ := (1 - ((y - p) / n) ^ 2) ^ 2

noncomputable def cut₁ (n p y : ℝ) : ℝ :=
  -4 * ((y - p) / n) * (1 - ((y - p) / n) ^ 2) / n

noncomputable def cut₂ (n p y : ℝ) : ℝ :=
  -4 * (1 - 3 * ((y - p) / n) ^ 2) / n / n

lemma ratio_dy (n p y : ℝ) : HasDerivAt (fun x : ℝ => (x - p) / n) (1 / n) y :=
  ((hasDerivAt_id' y).sub_const p).div_const n

lemma cut_dy (n p y : ℝ) : HasDerivAt (cut n p) (cut₁ n p y) y := by
  have h := (((ratio_dy n p y).fun_pow 2).const_sub 1).fun_pow 2
  refine h.congr_deriv ?_
  unfold cut₁
  push_cast
  ring

lemma cut₁_dy (n p y : ℝ) : HasDerivAt (cut₁ n p) (cut₂ n p y) y := by
  have h := (((ratio_dy n p y).const_mul (-4)).fun_mul
    (((ratio_dy n p y).fun_pow 2).const_sub 1)).div_const n
  refine h.congr_deriv ?_
  unfold cut₂
  push_cast
  ring

lemma bk_cont {c d t p u : ℝ} (hd : 0 < d) :
    ContinuousOn (Function.uncurry (bk c d t p)) (Icc u t ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × ℝ => (1 + d * (t - q.1))⁻¹) (Icc u t ×ˢ univ) := by
  have hp (q : ℝ × ℝ) (hq : q ∈ Icc u t ×ˢ (univ : Set ℝ)) : 0 < 1 + d * (t - q.1) :=
    zero_lt_one.trans_le (bk_pos_time hd hq.1.2)
  have hr : ContinuousOn (fun q : ℝ × ℝ => (1 + d * (t - q.1))⁻¹) (Icc u t ×ˢ univ) :=
    ContinuousOn.inv₀ (by fun_prop) (fun q hq => (hp q hq).ne')
  have hs : ContinuousOn (fun q : ℝ × ℝ => (Real.sqrt (1 + d * (t - q.1)))⁻¹)
      (Icc u t ×ˢ univ) :=
    ContinuousOn.inv₀ (by fun_prop) (fun q hq => (Real.sqrt_pos.mpr (hp q hq)).ne')
  have he : ContinuousOn (fun q : ℝ × ℝ =>
      -((q.2 - p - c * (q.1 - t)) ^ 2 * (1 + d * (t - q.1))⁻¹ / 4)) (Icc u t ×ˢ univ) :=
    (((show Continuous fun q : ℝ × ℝ => (q.2 - p - c * (q.1 - t)) ^ 2 by
      fun_prop).continuousOn.mul hr).div_const 4).neg
  exact ⟨hs.mul (Real.continuous_exp.comp_continuousOn he), hr⟩

lemma bk_conts {c d t p u : ℝ} (hd : 0 < d) :
    ContinuousOn (Function.uncurry (bk₁ c d t p)) (Icc u t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (bk₂ c d t p)) (Icc u t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (bks c d t p)) (Icc u t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (bk₁s c d t p)) (Icc u t ×ˢ univ) := by
  obtain ⟨hb, hr⟩ := bk_cont (c := c) (p := p) (u := u) (t := t) hd
  have hx : ContinuousOn (fun q : ℝ × ℝ => q.2 - p - c * (q.1 - t)) (Icc u t ×ˢ univ) := by
    fun_prop
  have h₁ : ContinuousOn (Function.uncurry (bk₁ c d t p)) (Icc u t ×ˢ univ) :=
    ((hx.mul hr).div_const 2).neg.mul hb
  have h₂ : ContinuousOn (Function.uncurry (bk₂ c d t p)) (Icc u t ×ˢ univ) :=
    ((((hx.pow 2).mul (hr.pow 2)).div_const 4).sub (hr.div_const 2)).mul hb
  have hs : ContinuousOn (Function.uncurry (bks c d t p)) (Icc u t ×ˢ univ) :=
    (continuousOn_const.mul h₁).sub (continuousOn_const.mul h₂)
  refine ⟨h₁, h₂, hs, ?_⟩
  exact ((((continuousOn_const.mul hr).div_const 2).sub
    (((continuousOn_const.mul hx).mul (hr.pow 2)).div_const 2)).mul hb).sub
      (((hx.mul hr).div_const 2).mul hs)

/-- The kernel times the cut-off is a test function. -/
lemma kernel_test {c d t p u n : ℝ} (hd : 0 < d) (hn : 0 < n) :
    TestFun u t (p - n) (p + n)
      (fun s y => bk c d t p s y * cut n p y)
      (fun s y => bks c d t p s y * cut n p y)
      (fun s y => bk₁ c d t p s y * cut n p y + bk c d t p s y * cut₁ n p y)
      (fun s y => bk₂ c d t p s y * cut n p y + bk₁ c d t p s y * cut₁ n p y +
        (bk₁ c d t p s y * cut₁ n p y + bk c d t p s y * cut₂ n p y))
      (fun s y => bk₁s c d t p s y * cut n p y + bks c d t p s y * cut₁ n p y) := by
  obtain ⟨h₀, -⟩ := bk_cont (c := c) (p := p) (u := u) (t := t) hd
  obtain ⟨h₁, h₂, hs, h₁s⟩ := bk_conts (c := c) (p := p) (u := u) (t := t) hd
  have k₀ : ContinuousOn (fun q : ℝ × ℝ => cut n p q.2) (Icc u t ×ˢ univ) := by
    unfold cut; fun_prop
  have k₁ : ContinuousOn (fun q : ℝ × ℝ => cut₁ n p q.2) (Icc u t ×ˢ univ) := by
    unfold cut₁; fun_prop
  have k₂ : ContinuousOn (fun q : ℝ × ℝ => cut₂ n p q.2) (Icc u t ×ˢ univ) := by
    unfold cut₂; fun_prop
  have l₀ : cut n p (p - n) = 0 := by unfold cut; field_simp; ring
  have l₁ : cut₁ n p (p - n) = 0 := by unfold cut₁; field_simp; ring
  have r₀ : cut n p (p + n) = 0 := by unfold cut; field_simp; ring
  have r₁ : cut₁ n p (p + n) = 0 := by unfold cut₁; field_simp; ring
  exact {
    ds := fun s hs y => (bk_ds hd hs.2 y).mul_const _
    dy₁ := fun s _ y => (bk_dy c d t p s y).mul (cut_dy n p y)
    dy₂ := fun s _ y => ((bk₁_dy c d t p s y).mul (cut_dy n p y)).add
      ((bk_dy c d t p s y).mul (cut₁_dy n p y))
    d₁s := fun s hs y => ((bk₁_ds hd hs.2 y).mul_const _).add
      ((bk_ds hd hs.2 y).mul_const _)
    ds₁ := fun s _ y => (bks_dy c d t p s y).mul (cut_dy n p y)
    c₀ := h₀.mul k₀
    cs := hs.mul k₀
    c₁ := (h₁.mul k₀).add (h₀.mul k₁)
    c₂ := ((h₂.mul k₀).add (h₁.mul k₁)).add ((h₁.mul k₁).add (h₀.mul k₂))
    c₁s := (h₁s.mul k₀).add (hs.mul k₁)
    left := fun s _ => by simp only [l₀, l₁, mul_zero, add_zero, and_self]
    right := fun s _ => by simp only [r₀, r₁, mul_zero, add_zero, and_self] }

/-- The Gaussian that dominates the kernel and its slope. -/
noncomputable def env (c d t p s y : ℝ) : ℝ :=
  Real.exp (-((y - p - c * (s - t)) ^ 2 * (1 + d * (t - s))⁻¹ / 8))

lemma env_bounds {d t s : ℝ} (hd : 0 < d) (hs : s ≤ t) (c p y : ℝ) :
    0 < env c d t p s y ∧ env c d t p s y ≤ 1 := by
  have hp := zero_lt_one.trans_le (bk_pos_time hd hs)
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have : 0 ≤ (y - p - c * (s - t)) ^ 2 * (1 + d * (t - s))⁻¹ / 8 := by positivity
  linarith

lemma bk_size {d t s : ℝ} (hd : 0 < d) (hs : s ≤ t) (c p y : ℝ) :
    0 ≤ bk c d t p s y ∧
    bk c d t p s y ≤ (Real.sqrt (1 + d * (t - s)))⁻¹ * env c d t p s y ∧
    |bk₁ c d t p s y| ≤ (Real.sqrt (1 + d * (t - s)))⁻¹ ^ 2 * env c d t p s y := by
  have hp := zero_lt_one.trans_le (bk_pos_time hd hs)
  have hr := Real.sqrt_pos.mpr hp
  set x := y - p - c * (s - t) with hx
  set q := (Real.sqrt (1 + d * (t - s)))⁻¹ with hq
  have hq₀ : 0 < q := inv_pos.mpr hr
  have hqq : (1 + d * (t - s))⁻¹ = q ^ 2 := by
    rw [hq, inv_pow, Real.sq_sqrt hp.le]
  have he : env c d t p s y = Real.exp (-(x ^ 2 * q ^ 2 / 8)) := by
    unfold env
    rw [hqq]
  have hb : bk c d t p s y = q * Real.exp (-(x ^ 2 * q ^ 2 / 4)) := by
    unfold bk
    rw [hqq]
  have hsplit : Real.exp (-(x ^ 2 * q ^ 2 / 4)) =
      Real.exp (-(x ^ 2 * q ^ 2 / 8)) * Real.exp (-(x ^ 2 * q ^ 2 / 8)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle : Real.exp (-(x ^ 2 * q ^ 2 / 8)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ x ^ 2 * q ^ 2 / 8 := by positivity
      linarith)
  have hE := Real.exp_pos (-(x ^ 2 * q ^ 2 / 8))
  refine ⟨by rw [hb]; positivity, ?_, ?_⟩
  · rw [hb, he, hsplit]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hE.le hle) hq₀.le
  · have hslope : |x| * q / 2 * Real.exp (-(x ^ 2 * q ^ 2 / 8)) ≤ 1 := by
      have h₁ := Real.add_one_le_exp (x ^ 2 * q ^ 2 / 8)
      have h₂ : |x| * q / 2 ≤ x ^ 2 * q ^ 2 / 8 + 1 := by
        rw [← sq_abs x]
        nlinarith [sq_nonneg (|x| * q - 2)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h₂.trans h₁
    unfold bk₁
    rw [abs_mul, abs_neg, ← hx, hqq, hb, he, hsplit]
    rw [abs_of_nonneg (by positivity : 0 ≤ q * (Real.exp (-(x ^ 2 * q ^ 2 / 8)) *
      Real.exp (-(x ^ 2 * q ^ 2 / 8)))), abs_div, abs_mul, abs_of_nonneg (sq_nonneg q),
      abs_two]
    calc
      _ = q ^ 2 * Real.exp (-(x ^ 2 * q ^ 2 / 8)) *
          (|x| * q / 2 * Real.exp (-(x ^ 2 * q ^ 2 / 8))) := by ring
      _ ≤ q ^ 2 * Real.exp (-(x ^ 2 * q ^ 2 / 8)) * 1 :=
        mul_le_mul_of_nonneg_left hslope (by positivity)
      _ = _ := mul_one _

lemma env_integral {d t s : ℝ} (hd : 0 < d) (hs : s ≤ t) (c p : ℝ) :
    Integrable (env c d t p s) volume ∧
    (∫ y, env c d t p s y) ≤ 6 * Real.sqrt (1 + d * (t - s)) := by
  have hp := zero_lt_one.trans_le (bk_pos_time hd hs)
  set ρ := 1 + d * (t - s) with hρ
  have hb : 0 < ρ⁻¹ / 8 := by positivity
  have he : env c d t p s = fun y =>
      (fun x : ℝ => Real.exp (-(ρ⁻¹ / 8) * x ^ 2)) (y - (p + c * (s - t))) := by
    funext y
    unfold env
    rw [← hρ]
    congr 1
    ring
  rw [he]
  refine ⟨(integrable_exp_neg_mul_sq hb).comp_sub_right _, ?_⟩
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(ρ⁻¹ / 8) * x ^ 2)),
    integral_gaussian]
  have h₁ : Real.pi / (ρ⁻¹ / 8) = 8 * Real.pi * ρ := by field_simp
  have h₂ : 6 * Real.sqrt ρ = Real.sqrt (36 * ρ) := by
    rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h₁, h₂]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])

lemma env_interval {d t s a b : ℝ} (hd : 0 < d) (hs : s ≤ t) (hab : a ≤ b) (c p : ℝ) :
    (∫ y in a..b, env c d t p s y) ≤ 6 * Real.sqrt (1 + d * (t - s)) := by
  obtain ⟨hi, hl⟩ := env_integral hd hs c p
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_le_integral hi
    (ae_of_all _ (fun y => (env_bounds hd hs c p y).1.le))).trans hl

/-- The time integrals of the widths. -/
lemma width_integrals {κ d t u : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκd : κ ≤ d)
    (hut : u ≤ t) :
    (∫ s in u..t, (Real.sqrt (1 + d * (t - s)))⁻¹) ≤ 2 / κ * Real.sqrt (t - u) ∧
    (∫ s in u..t, (Real.sqrt (1 + d * (t - s)))⁻¹ ^ 3) ≤ 2 / κ := by
  have hd := hκ.trans_le hκd
  have hroot (s : ℝ) (hs : s ∈ uIcc u t) : HasDerivAt
      (fun v : ℝ => Real.sqrt (1 + d * (t - v)))
      (-d / (2 * Real.sqrt (1 + d * (t - s)))) s := by
    rw [uIcc_of_le hut] at hs
    have hp := zero_lt_one.trans_le (bk_pos_time hd hs.2)
    have h := ((((hasDerivAt_id' s).const_sub t).const_mul d).const_add 1).sqrt hp.ne'
    exact h.congr_deriv (by ring)
  have hc : ContinuousOn (fun s : ℝ => (Real.sqrt (1 + d * (t - s)))⁻¹) (uIcc u t) := by
    refine ContinuousOn.inv₀ (by fun_prop) (fun s hs => ?_)
    rw [uIcc_of_le hut] at hs
    exact (Real.sqrt_pos.mpr (zero_lt_one.trans_le (bk_pos_time hd hs.2))).ne'
  have hone : Real.sqrt (1 + d * (t - t)) = 1 := by simp
  have hτ : 0 ≤ t - u := sub_nonneg.mpr hut
  constructor
  · have hder : ∀ s ∈ uIcc u t, HasDerivAt
        (fun v : ℝ => -(2 / d) * Real.sqrt (1 + d * (t - v)))
        (Real.sqrt (1 + d * (t - s)))⁻¹ s := by
      intro s hs
      refine ((hroot s hs).const_mul (-(2 / d))).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable, hone]
    have hle : Real.sqrt (1 + d * (t - u)) ≤ 1 + d / κ * Real.sqrt (t - u) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h₁ : d ≤ (d / κ) ^ 2 := by
        have hκ₂ : κ ^ 2 ≤ d := by nlinarith
        rw [div_pow, le_div_iff₀ (by positivity), pow_two d]
        exact mul_le_mul_of_nonneg_left hκ₂ hd.le
      have h₂ := Real.sq_sqrt hτ
      have h₃ : 0 ≤ d / κ * Real.sqrt (t - u) := by positivity
      calc
        1 + d * (t - u) ≤ 1 + (d / κ) ^ 2 * (t - u) := by gcongr
        _ = 1 + (d / κ * Real.sqrt (t - u)) ^ 2 := by rw [mul_pow, h₂]
        _ ≤ _ := by nlinarith
    calc
      _ = 2 / d * (Real.sqrt (1 + d * (t - u)) - 1) := by ring
      _ ≤ 2 / d * (d / κ * Real.sqrt (t - u)) := by gcongr; linarith
      _ = _ := by field_simp
  · have hder : ∀ s ∈ uIcc u t, HasDerivAt
        (fun v : ℝ => 2 / d * (Real.sqrt (1 + d * (t - v)))⁻¹)
        ((Real.sqrt (1 + d * (t - s)))⁻¹ ^ 3) s := by
      intro s hs
      have hs' := hs
      rw [uIcc_of_le hut] at hs'
      have hp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (bk_pos_time hd hs'.2))
      refine (((hroot s hs).fun_inv hp.ne').const_mul (2 / d)).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.pow 3).intervalIntegrable, hone]
    have h₁ : 0 ≤ 2 / d * (Real.sqrt (1 + d * (t - u)))⁻¹ := by positivity
    have h₂ : 2 / d ≤ 2 / κ := by gcongr
    linarith

lemma width_weight {κ d t s : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκd : κ ≤ d) (hs : s ≤ t) :
    (Real.sqrt (1 + d * (t - s)))⁻¹ ≤ κ⁻¹ * heatWeight t s := by
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hs
  have hp : 0 < Real.sqrt (1 + (t - s)) := Real.sqrt_pos.mpr (by positivity)
  unfold heatWeight
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have h : κ * Real.sqrt (1 + (t - s)) = Real.sqrt (κ ^ 2 * (1 + (t - s))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ.le]
  rw [h]
  refine Real.sqrt_le_sqrt ?_
  have h₁ : κ ^ 2 ≤ 1 := by nlinarith
  have h₂ : κ ^ 2 ≤ d := by nlinarith
  nlinarith

lemma cut_size {n p y : ℝ} (hn : 1 ≤ n) (hy : y ∈ Icc (p - n) (p + n)) :
    0 ≤ cut n p y ∧ cut n p y ≤ 1 ∧ |cut₁ n p y| ≤ 4 / n ∧ |cut₂ n p y| ≤ 8 / n := by
  have hn₀ := zero_lt_one.trans_le hn
  set q := (y - p) / n with hq
  have hq₁ : |q| ≤ 1 := by
    rw [hq, abs_div, abs_of_pos hn₀, div_le_one hn₀, abs_le]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hq₂ : q ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one q).mpr hq₁
  have hq₃ := sq_nonneg q
  refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
  · unfold cut
    rw [← hq]
    nlinarith
  · unfold cut₁
    rw [← hq, abs_div, abs_of_pos hn₀]
    refine div_le_div_of_nonneg_right ?_ hn₀.le
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q ^ 2)]
    norm_num
    nlinarith [abs_nonneg q]
  · unfold cut₂
    rw [← hq, abs_div, abs_div, abs_of_pos hn₀]
    refine (div_le_self (by positivity) hn).trans ?_
    refine div_le_div_of_nonneg_right ?_ hn₀.le
    rw [abs_le]
    constructor <;> linarith

end SupWork

end DiffusionWaves
