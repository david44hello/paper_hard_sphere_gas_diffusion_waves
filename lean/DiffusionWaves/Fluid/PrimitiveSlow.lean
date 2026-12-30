-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateLinear

public import DiffusionWaves.Fluid.LateCross

public import DiffusionWaves.Fluid.PrimitiveSlowAuxB

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The heat kernel `(4πv)^{-1/2} exp(-(y-a)²/(4v))`. -/
private noncomputable def slowG (v a y : ℝ) : ℝ :=
  Real.exp (-(y - a) ^ 2 / (4 * v)) / (Real.sqrt (4 * Real.pi) * Real.sqrt v)

private noncomputable def slowV (D t s : ℝ) : ℝ := 1 + D * (t - s)

/-- The heat kernel that runs backward in time, with `v = 1 + D (t - s)`. -/
private noncomputable def slowP (D t a s y : ℝ) : ℝ :=
  slowG (slowV D t s) a y

private lemma slowV_one {D t s : ℝ} (hD : 0 < D) (hs : s ≤ t) :
    1 ≤ slowV D t s := by
  unfold slowV
  exact le_add_of_nonneg_right (mul_nonneg hD.le (sub_nonneg.mpr hs))

private lemma slowV_pos {D t s : ℝ} (hD : 0 < D) (hs : s ≤ t) :
    0 < slowV D t s :=
  lt_of_lt_of_le zero_lt_one (slowV_one hD hs)

private lemma slowG_pos {v : ℝ} (hv : 0 < v) (a y : ℝ) :
    0 < slowG v a y := by
  unfold slowG
  positivity

private lemma slowG_one (a : ℝ) : slowG 1 a = heatOne a := by
  funext y
  unfold slowG heatOne
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp only [Real.sqrt_one, mul_one]
  ring

private lemma slowG_mass {v : ℝ} (hv : 0 < v) (a : ℝ) :
    Integrable (slowG v a) volume ∧ ∫ y, slowG v a y = 1 := by
  let b : ℝ := 1 / (4 * v)
  have hb : 0 < b := by unfold b; positivity
  let g : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  have hg : Integrable g volume := by
    exact integrable_exp_neg_mul_sq hb
  have he : slowG v a =
      fun y => g (y - a) / (Real.sqrt (4 * Real.pi) * Real.sqrt v) := by
    funext y
    unfold slowG g b
    congr 2
    ring
  rw [he]
  constructor
  · exact (hg.comp_sub_right a).div_const _
  · rw [integral_div, integral_sub_right_eq_self g a]
    change (∫ x : ℝ, Real.exp (-b * x ^ 2)) /
      (Real.sqrt (4 * Real.pi) * Real.sqrt v) = 1
    rw [integral_gaussian]
    have hh : Real.pi / b = 4 * Real.pi * v := by
      unfold b
      field_simp
      <;> ring
    rw [hh, Real.sqrt_mul (by positivity)]
    exact div_self (by positivity)

private lemma slowG_deriv {v : ℝ} (hv : 0 < v) (a y : ℝ) :
    HasDerivAt (slowG v a) (-(y - a) / (2 * v) * slowG v a y) y := by
  have h := (((((hasDerivAt_id' y).sub_const a).pow 2).neg.div_const
    (4 * v)).exp).div_const (Real.sqrt (4 * Real.pi) * Real.sqrt v)
  unfold slowG
  convert h using 1
  <;> norm_num
  <;> field_simp
  <;> ring

private lemma slowG_deriv₂ {v : ℝ} (hv : 0 < v) (a y : ℝ) :
    HasDerivAt (deriv (slowG v a))
      (((y - a) ^ 2 / (4 * v ^ 2) - 1 / (2 * v)) * slowG v a y) y := by
  have he : deriv (slowG v a) = fun x => -(x - a) / (2 * v) * slowG v a x := by
    funext x
    exact (slowG_deriv hv a x).deriv
  rw [he]
  have h := (((hasDerivAt_id' y).sub_const a).neg.div_const (2 * v)).mul
    (slowG_deriv hv a y)
  convert h using 1
  <;> simp only [Pi.neg_apply, Pi.mul_apply]
  <;> field_simp
  <;> ring

private lemma slowP_dy {D t s : ℝ} (hD : 0 < D) (hs : s ≤ t) (a y : ℝ) :
    dy (slowP D t a) s y =
      -(y - a) / (2 * slowV D t s) * slowP D t a s y :=
  (slowG_deriv (slowV_pos hD hs) a y).deriv

private lemma slowP_dy₂ {D t s : ℝ} (hD : 0 < D) (hs : s ≤ t) (a y : ℝ) :
    (dy^[2] (slowP D t a)) s y =
      ((y - a) ^ 2 / (4 * slowV D t s ^ 2) - 1 / (2 * slowV D t s)) *
        slowP D t a s y :=
  (slowG_deriv₂ (slowV_pos hD hs) a y).deriv

private lemma slowP_dt {D t s : ℝ} (hD : 0 < D) (hs : s ≤ t) (a y : ℝ) :
    dt (slowP D t a) s y =
      -D * (((y - a) ^ 2 / (4 * slowV D t s ^ 2) - 1 / (2 * slowV D t s)) *
        slowP D t a s y) := by
  have hv := slowV_pos hD hs
  have hw : HasDerivAt (slowV D t) (-D) s := by
    unfold slowV
    simpa using ((((hasDerivAt_id' s).const_sub t).const_mul D).const_add 1)
  have hn := ((hasDerivAt_const s (-(y - a) ^ 2)).div
    (hw.const_mul 4) (by positivity)).exp
  have hd := (hw.sqrt hv.ne').const_mul (Real.sqrt (4 * Real.pi))
  have h := hn.div hd (by positivity)
  unfold dt slowP slowG
  refine h.deriv.trans ?_
  simp only [Pi.div_apply]
  have hr := Real.sq_sqrt hv.le
  have hp := Real.sqrt_pos.2 hv
  generalize Real.sqrt (slowV D t s) = r at hr hp ⊢
  rw [← hr]
  field_simp
  <;> ring

private lemma slowG_sup {v : ℝ} (hv : 0 < v) (a y : ℝ) :
    slowG v a y ≤ 1 / Real.sqrt v := by
  have he : Real.exp (-(y - a) ^ 2 / (4 * v)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hp : 1 ≤ Real.sqrt (4 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three]
  unfold slowG
  calc
    _ ≤ 1 / (Real.sqrt (4 * Real.pi) * Real.sqrt v) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ ≤ 1 / Real.sqrt v := by
      apply one_div_le_one_div_of_le (by positivity)
      exact le_mul_of_one_le_left (by positivity) hp

private lemma slowG_exp {v : ℝ} (hv : 0 < v) (a y : ℝ) :
    (1 + (y - a) ^ 2 / (8 * v)) * slowG v a y ≤
      Real.exp (-((y - a) ^ 2 / (8 * v))) / (Real.sqrt (4 * Real.pi) * Real.sqrt v) := by
  let q := (y - a) ^ 2 / (8 * v)
  have hq : 1 + q ≤ Real.exp q := by
    linarith [Real.add_one_le_exp q]
  have he : -(y - a) ^ 2 / (4 * v) = -q + -q := by
    unfold q
    ring
  unfold slowG
  rw [he, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ Real.exp q * Real.exp (-q + -q) :=
      mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
    _ = Real.exp (-q) := by rw [← Real.exp_add]; congr 1; ring

private lemma slowG_fisher_point {v : ℝ} (hv : 0 < v) (a y : ℝ) :
    deriv (slowG v a) y ^ 2 / slowG v a y ≤ 4 / v * slowG (4 * v) a y := by
  have hg := slowG_pos hv a y
  have hq : 0 ≤ (y - a) ^ 2 / (8 * v) := by positivity
  have he := slowG_exp hv a y
  have h₁ : (y - a) ^ 2 / (8 * v) * slowG v a y ≤
      Real.exp (-((y - a) ^ 2 / (8 * v))) / (Real.sqrt (4 * Real.pi) * Real.sqrt v) :=
    (mul_le_mul_of_nonneg_right (by linarith :
      (y - a) ^ 2 / (8 * v) ≤ 1 + (y - a) ^ 2 / (8 * v)) hg.le).trans he
  have h₂ : Real.exp (-((y - a) ^ 2 / (8 * v))) /
      (Real.sqrt (4 * Real.pi) * Real.sqrt v) ≤ 2 * slowG (4 * v) a y := by
    unfold slowG
    have h4 : Real.sqrt (4 * v) = 2 * Real.sqrt v := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h4]
    have hm : -((y - a) ^ 2 / (8 * v)) ≤ -(y - a) ^ 2 / (4 * (4 * v)) := by
      field_simp
      <;> nlinarith [sq_nonneg (y - a)]
    calc
      _ ≤ Real.exp (-(y - a) ^ 2 / (4 * (4 * v))) /
          (Real.sqrt (4 * Real.pi) * Real.sqrt v) :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hm) (by positivity)
      _ = _ := by ring
  rw [(slowG_deriv hv a y).deriv]
  calc
    _ = 2 / v * ((y - a) ^ 2 / (8 * v) * slowG v a y) := by
      field_simp
      <;> ring
    _ ≤ 2 / v * (2 * slowG (4 * v) a y) :=
      mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)
    _ = _ := by ring

private lemma slowG_fisher {v : ℝ} (hv : 0 < v) (a : ℝ) :
    Integrable (fun y => deriv (slowG v a) y ^ 2 / slowG v a y) volume ∧
      ∫ y, deriv (slowG v a) y ^ 2 / slowG v a y ≤ 4 / v := by
  obtain ⟨hi, hm⟩ := slowG_mass (show 0 < 4 * v by positivity) a
  have hc : Continuous (slowG v a) := by
    unfold slowG
    fun_prop
  have hdc : Continuous (deriv (slowG v a)) := by
    have he : deriv (slowG v a) = fun y => -(y - a) / (2 * v) * slowG v a y := by
      funext y
      exact (slowG_deriv hv a y).deriv
    rw [he]
    fun_prop
  have hf : Integrable (fun y => deriv (slowG v a) y ^ 2 / slowG v a y) volume := by
    apply (hi.const_mul (4 / v)).mono'
    · exact ((hdc.pow 2).div hc (fun y => (slowG_pos hv a y).ne')).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (slowG_pos hv a y).le)]
      exact slowG_fisher_point hv a y
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ y, 4 / v * slowG (4 * v) a y :=
      integral_mono hf (hi.const_mul _) (slowG_fisher_point hv a)
    _ = 4 / v := by rw [integral_const_mul, hm, mul_one]

private lemma slowG_decay {v V : ℝ} (hv : 1 ≤ v) (hV : v ≤ V) (a y : ℝ) :
    slowG v a y + |deriv (slowG v a) y| + |deriv (deriv (slowG v a)) y| ≤
      4 * Real.exp (|a| + 2 * V) * Real.exp (-|y|) := by
  have hv₀ : 0 < v := by linarith
  have hg := slowG_pos hv₀ a y
  let q := (y - a) ^ 2 / (8 * v)
  have hq : 0 ≤ q := by unfold q; positivity
  have h₁ : |-(y - a) / (2 * v)| ≤ 1 + q := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * v)]
    unfold q
    field_simp
    <;> nlinarith [sq_nonneg (|y - a| - 2), sq_abs (y - a)]
  have h₂ : |(y - a) ^ 2 / (4 * v ^ 2) - 1 / (2 * v)| ≤ 1 + 2 * q := by
    have ha : (y - a) ^ 2 / (4 * v ^ 2) ≤ 2 * q := by
      unfold q
      field_simp
      <;> nlinarith [mul_nonneg (sq_nonneg (y - a)) (sub_nonneg.mpr hv)]
    have hb : 1 / (2 * v) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hc : 0 ≤ (y - a) ^ 2 / (4 * v ^ 2) := by positivity
    have hd : 0 ≤ 1 / (2 * v) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |y| ≤ |a| + 2 * V + q := by
    have ha : |y| ≤ |y - a| + |a| := by
      simpa using abs_add_le (y - a) a
    have hb : |y - a| ≤ 2 * v + q := by
      unfold q
      field_simp
      <;> nlinarith [sq_nonneg (|y - a| - 4 * v), sq_abs (y - a)]
    linarith
  have hd : 1 ≤ Real.sqrt (4 * Real.pi) * Real.sqrt v := by
    have hp : 1 ≤ Real.sqrt (4 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hr : 1 ≤ Real.sqrt v := by
      rw [Real.le_sqrt (by norm_num) hv₀.le]
      simpa
    exact one_le_mul_of_one_le_of_one_le hp hr
  have he : (1 + q) * slowG v a y ≤ Real.exp (|a| + 2 * V) * Real.exp (-|y|) := by
    calc
      _ ≤ Real.exp (-q) / (Real.sqrt (4 * Real.pi) * Real.sqrt v) :=
        slowG_exp hv₀ a y
      _ ≤ Real.exp (-q) := div_le_self (Real.exp_pos _).le hd
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
  rw [(slowG_deriv hv₀ a y).deriv, (slowG_deriv₂ hv₀ a y).deriv,
    abs_mul, abs_mul, abs_of_pos hg]
  have ha := mul_le_mul_of_nonneg_right h₁ hg.le
  have hb := mul_le_mul_of_nonneg_right h₂ hg.le
  nlinarith only [ha, hb, he, hg, mul_nonneg hq hg.le]

private lemma slow_back {D T t : ℝ} (hD : 0 < D) (a : ℝ) :
    BackDensity D 0 T t a (fun _ _ => 0) (slowP D t a) := by
  constructor
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hv := slowV_pos hD hx.1.2
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => slowG (slowV D t p.1) a p.2) x
    unfold slowG slowV
    unfold slowV at hv
    fun_prop (disch := positivity)
  · intro s hs y
    exact slowG_pos (slowV_pos hD hs.2) a y
  · intro s hs
    exact slowG_mass (slowV_pos hD hs.2) a
  · refine ⟨4 * Real.exp (|a| + 2 * slowV D t T), ?_⟩
    intro s hs y
    have hV : slowV D t s ≤ slowV D t T := by
      unfold slowV
      gcongr
      exact hs.1
    exact slowG_decay (slowV_one hD hs.2) hV a y
  · intro s hs y
    rw [slowP_dt hD hs.2.le, slowP_dy₂ hD hs.2.le]
    have hz : dy (fun s' x => ((0 : ℝ) + 0) * slowP D t a s' x) s y = 0 := by
      simp [dy]
    rw [hz]
    ring
  · change slowG (slowV D t t) a = heatOne a
    simp [slowV, slowG_one]

private noncomputable def slowWeight (D t u s : ℝ) : ℝ :=
  u ^ 4 / (Real.sqrt (slowV D t s) * (Real.sqrt (slowV D t s) + u ^ 4) ^ 2)

private lemma slowWeight_nonneg (D t u s : ℝ) : 0 ≤ slowWeight D t u s := by
  unfold slowWeight
  positivity

private lemma slowWeight_integral {D T t u : ℝ} (hD : 0 < D) (hT : T ≤ t)
    (hu : 1 ≤ u) :
    (∫⁻ s in Icc T t, ENNReal.ofReal (slowWeight D t u s)) ≤
      ENNReal.ofReal (2 / D) := by
  have hu₀ : 0 < u := by linarith
  let H := fun s => (2 * u ^ 4 / D) / (Real.sqrt (slowV D t s) + u ^ 4)
  have hc : ContinuousOn (slowWeight D t u) (Icc T t) := by
    intro s hs
    have hv := slowV_pos hD hs.2
    apply ContinuousAt.continuousWithinAt
    unfold slowWeight slowV
    unfold slowV at hv
    fun_prop (disch := positivity)
  have hi : IntegrableOn (slowWeight D t u) (Icc T t) :=
    hc.integrableOn_compact isCompact_Icc
  have hd : ∀ s ∈ uIcc T t, HasDerivAt H (slowWeight D t u s) s := by
    intro s hs
    rw [uIcc_of_le hT] at hs
    have hv := slowV_pos hD hs.2
    have hw : HasDerivAt (slowV D t) (-D) s := by
      unfold slowV
      simpa using ((((hasDerivAt_id' s).const_sub t).const_mul D).const_add 1)
    have h := (hasDerivAt_const s (2 * u ^ 4 / D)).div
      ((hw.sqrt hv.ne').add_const (u ^ 4)) (by positivity)
    unfold H slowWeight
    convert h using 1
    <;> field_simp
    <;> ring
  have hint : IntervalIntegrable (slowWeight D t u) volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hi.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (slowWeight_nonneg D t u))]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h₀ : 0 ≤ H T := by unfold H; positivity
  have h₁ : H t ≤ 2 / D := by
    unfold H
    rw [div_le_iff₀ (by positivity)]
    field_simp
    <;> nlinarith [Real.sqrt_nonneg (slowV D t t)]
  linarith

private lemma slow_slice_algebra {u r C K b A I : ℝ}
    (hu : 1 ≤ u) (hr : 1 ≤ r) (hC : 1 ≤ C) (hK : 1 ≤ K) (hb : 0 ≤ b)
    (hsmall : u ^ 8 * A ≤ C ^ 2)
    (hlarge : u ^ 2 * A ≤ C * K ^ 2 * (r * b + 5 * (u ^ 4 / r ^ 2)))
    (hprod : 2 * u * K * r * I ≤ K ^ 2 * r * b + u ^ 2 * A) :
    I ≤ (11 * C ^ 2 * K / u) * (b + u ^ 4 / (r * (r + u ^ 4) ^ 2)) := by
  have hu₀ : 0 < u := by linarith
  have hr₀ : 0 < r := by linarith
  have hC₀ : 0 < C := by linarith
  have hK₀ : 0 < K := by linarith
  let d := u ^ 4 / (r * (r + u ^ 4) ^ 2)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : r * d = u ^ 4 / (r + u ^ 4) ^ 2 := by
    unfold d
    field_simp
  have hK₂ : 1 ≤ K ^ 2 := by nlinarith
  have hC₂ : 1 ≤ C ^ 2 := by nlinarith
  have ha : u ^ 2 * A ≤ 20 * C ^ 2 * K ^ 2 * r * (b + d) := by
    rcases le_total r (u ^ 4) with h | h
    · have h₁ : 1 / u ^ 6 ≤ 4 * (r * d) := by
        rw [hd']
        field_simp
        have hs : (r + u ^ 4) ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
          gcongr
          linarith
        have hu₂ : 1 ≤ u ^ 2 := by nlinarith
        nlinarith only [hs, mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ 4 * u ^ 8 by positivity)]
      have h₂ : u ^ 2 * A ≤ C ^ 2 * (1 / u ^ 6) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        convert hsmall using 1 <;> ring
      calc
        _ ≤ C ^ 2 * (1 / u ^ 6) := h₂
        _ ≤ C ^ 2 * (4 * (r * d)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
        _ = 4 * C ^ 2 * 1 * r * d := by ring
        _ ≤ 20 * C ^ 2 * K ^ 2 * r * (b + d) := by
          gcongr
          · norm_num
          · exact le_add_of_nonneg_left hb
    · have h₁ : u ^ 4 / r ^ 2 ≤ 4 * (r * d) := by
        rw [hd']
        have hs : (r + u ^ 4) ^ 2 ≤ (2 * r) ^ 2 := by
          gcongr
          linarith
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ u ^ 4 by positivity)]
      have h₂ : r * b + 5 * (u ^ 4 / r ^ 2) ≤ 20 * r * (b + d) := by
        nlinarith only [h₁, mul_nonneg hr₀.le hb]
      calc
        _ ≤ C * K ^ 2 * (r * b + 5 * (u ^ 4 / r ^ 2)) := hlarge
        _ ≤ C ^ 2 * K ^ 2 * (20 * r * (b + d)) := by
          gcongr
          nlinarith
        _ = _ := by ring
  have h₁ : K ^ 2 * r * b ≤ C ^ 2 * K ^ 2 * r * (b + d) := by
    calc
      _ = 1 * K ^ 2 * r * b := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right hd
  have h₂ : 0 ≤ C ^ 2 * K ^ 2 * r * (b + d) := by positivity
  change I ≤ (11 * C ^ 2 * K / u) * (b + d)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * u * K * r by positivity)
  calc
    _ ≤ K ^ 2 * r * b + u ^ 2 * A := hprod
    _ ≤ 22 * C ^ 2 * K ^ 2 * r * (b + d) := by linarith only [h₁, ha, h₂]
    _ = _ := by field_simp <;> ring

private lemma slow_ibp {v a C K : ℝ} (hv : 0 < v) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (z Z : ℝ → ℝ) (hz : Differentiable ℝ z)
    (hZ : ∀ y, HasDerivAt Z (z y) y)
    (hb : ∀ y, |Z y| ≤ K)
    (hc : ∀ y, |z y| ≤ C ∧ |deriv z y| ≤ C ^ 2) :
    let g := slowG v a
    let E := fun y => deriv g y * Z y * z y + g y * z y ^ 2 + g y * Z y * deriv z y
    Integrable E volume ∧ ∫ y, E y = 0 := by
  let g := slowG v a
  let W := fun y => deriv g y ^ 2 / g y
  let E := fun y => deriv g y * Z y * z y + g y * z y ^ 2 + g y * Z y * deriv z y
  let f := fun y => g y * Z y * z y
  change Integrable E volume ∧ ∫ y, E y = 0
  have hC₀ : 0 < C := by linarith
  have hK₀ : 0 < K := by linarith
  have hg : ∀ y, 0 < g y := slowG_pos hv a
  have hgi : Integrable g volume := (slowG_mass hv a).1
  have hwi : Integrable W volume := (slowG_fisher hv a).1
  have hd : ∀ y, HasDerivAt f (E y) y := by
    intro y
    have hgy : HasDerivAt g (deriv g y) y :=
      (slowG_deriv hv a y).differentiableAt.hasDerivAt
    have h := (hgy.mul (hZ y)).mul (hz y).hasDerivAt
    unfold f E
    convert h using 1
    <;> simp only [Pi.mul_apply]
    <;> ring
  have hm : Measurable E := by
    have he : E = deriv f := funext fun y => (hd y).deriv.symm
    rw [he]
    exact measurable_deriv f
  have hbound : ∀ y, |deriv g y| ≤ W y + g y := by
    intro y
    have hgy := hg y
    unfold W
    rw [← sub_le_iff_le_add, le_div_iff₀ hgy]
    nlinarith [sq_nonneg (|deriv g y| - g y), sq_abs (deriv g y),
      sq_nonneg (g y), sq_nonneg (deriv g y)]
  have hi : Integrable E volume := by
    apply ((((hwi.add hgi).mul_const K).mul_const C).add
      ((hgi.mul_const (C ^ 2)).add ((hgi.mul_const K).mul_const (C ^ 2)))).mono'
      hm.aestronglyMeasurable
    filter_upwards with y
    have hgy := hg y
    have hw : 0 ≤ W y := div_nonneg (sq_nonneg _) hgy.le
    have h₁ : |deriv g y * Z y * z y| ≤ (W y + g y) * K * C := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul (hbound y) (hb y) (abs_nonneg _) (by positivity))
        (hc y).1 (abs_nonneg _) (by positivity)
    have h₂ : |g y * z y ^ 2| ≤ g y * C ^ 2 := by
      rw [abs_mul, abs_of_pos hgy, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hc y).1 2) hgy.le
    have h₃ : |g y * Z y * deriv z y| ≤ g y * K * C ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hgy]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb y) hgy.le)
        (hc y).2 (abs_nonneg _) (by positivity)
    change ‖E y‖ ≤ (W y + g y) * K * C +
      (g y * C ^ 2 + g y * K * C ^ 2)
    rw [Real.norm_eq_abs]
    unfold E
    exact (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
        (by ring_nf; exact le_rfl))
  have hlim (l : Filter ℝ) (hl : l = atBot ∨ l = atTop) :
      Tendsto f l (𝓝 0) := by
    have hq : Tendsto (fun y : ℝ => -(y - a) ^ 2 / (4 * v)) l atBot := by
      refine tendsto_atBot.2 ?_
      intro b
      rcases hl with rfl | rfl
      · filter_upwards [eventually_le_atBot (a + b - v)] with y hy
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (y - a + 2 * v),
          mul_le_mul_of_nonneg_left hy hv.le]
      · filter_upwards [eventually_ge_atTop (a + v - b)] with y hy
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (y - a - 2 * v),
          mul_le_mul_of_nonneg_left hy hv.le]
    have hgl : Tendsto g l (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp hq).div_const
        (Real.sqrt (4 * Real.pi) * Real.sqrt v)
      rw [zero_div] at h
      exact h
    have hp : Tendsto (fun y => g y * K * C) l (𝓝 0) := by
      simpa only [zero_mul] using (hgl.mul_const K).mul_const C
    have hn : Tendsto (fun y => -(g y * K * C)) l (𝓝 0) := by
      simpa only [neg_zero] using hp.neg
    have hf : ∀ y, |f y| ≤ g y * K * C := by
      intro y
      have hgy := hg y
      unfold f
      rw [abs_mul, abs_mul, abs_of_pos hgy]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb y) hgy.le)
        (hc y).1 (abs_nonneg _) (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn hp
      (fun y => (abs_le.mp (hf y)).1) (fun y => (abs_le.mp (hf y)).2)
  have hbot := hlim atBot (Or.inl rfl)
  have htop := hlim atTop (Or.inr rfl)
  refine ⟨hi, ?_⟩
  have he : (∫ y, E y) = (0 : ℝ) - 0 := by
    apply integral_of_hasDerivAt_of_tendsto hd <;> assumption
  simpa using he

/-- The product of `|z|` and `J` at one time, for a function `z` with a bounded primitive. -/
private lemma slow_slice {v a u C K : ℝ} (hv : 1 ≤ v) (hu : 1 ≤ u)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (z J : ℝ → ℝ)
    (hz : Differentiable ℝ z) (hJ : Measurable J)
    (hsize : ∀ y, 0 ≤ J y ∧ J y ≤ C ∧ |z y| ≤ C / u ^ 4 ∧ |deriv z y| ≤ C * J y)
    (hprim : ∀ x y, |∫ w in x..y, z w| ≤ K)
    (hj : Integrable (fun y => J y ^ 2) volume) :
    (∫⁻ y, ENNReal.ofReal (slowG v a y * |z y| * J y)) ≤
      ENNReal.ofReal ((11 * C ^ 2 * K / u) *
        ((∫ y, J y ^ 2) + u ^ 4 / (Real.sqrt v * (Real.sqrt v + u ^ 4) ^ 2))) := by
  have hv₀ : 0 < v := by linarith
  have hu₀ : 0 < u := by linarith
  have hC₀ : 0 < C := by linarith
  have hK₀ : 0 < K := by linarith
  let g := slowG v a
  let r := Real.sqrt v
  let Z := fun y => ∫ w in (0 : ℝ)..y, z w
  let E := fun y => deriv g y * Z y * z y + g y * z y ^ 2 + g y * Z y * deriv z y
  let A := fun y => g y * z y ^ 2
  let I := fun y => g y * |z y| * J y
  let W := fun y => deriv g y ^ 2 / g y
  have hr : 1 ≤ r := by
    unfold r
    rw [Real.le_sqrt (by norm_num) hv₀.le]
    simpa
  have hr₀ : 0 < r := by linarith
  have hr₂ : r ^ 2 = v := Real.sq_sqrt hv₀.le
  have hg : ∀ y, 0 < g y := slowG_pos hv₀ a
  have hgr : ∀ y, r * g y ≤ 1 := by
    intro y
    have h := slowG_sup hv₀ a y
    change g y ≤ 1 / r at h
    rw [le_div_iff₀ hr₀] at h
    linarith
  have hu₄ : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hz₀ : ∀ y, |z y| ≤ C := by
    intro y
    exact (hsize y).2.2.1.trans (div_le_self hC₀.le hu₄)
  have hZ : ∀ y, HasDerivAt Z (z y) y := by
    intro y
    exact intervalIntegral.integral_hasDerivAt_right
      (hz.continuous.intervalIntegrable _ _)
      (hz.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
      hz.continuous.continuousAt
  have hb : ∀ y, |Z y| ≤ K := fun y => hprim 0 y
  have hc : ∀ y, |z y| ≤ C ∧ |deriv z y| ≤ C ^ 2 := by
    intro y
    refine ⟨hz₀ y, (hsize y).2.2.2.trans ?_⟩
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hsize y).2.1 hC₀.le
  obtain ⟨hE, hE₀⟩ := slow_ibp (a := a) hv₀ hC hK z Z hz hZ hb hc
  change Integrable E volume at hE
  change (∫ y, E y) = 0 at hE₀
  obtain ⟨hgint, hgm⟩ := slowG_mass hv₀ a
  change Integrable g volume at hgint
  change (∫ y, g y) = 1 at hgm
  obtain ⟨hW, hW₀⟩ := slowG_fisher hv₀ a
  change Integrable W volume at hW
  change (∫ y, W y) ≤ 4 / v at hW₀
  have hA : Integrable A volume := by
    apply (hgint.mul_const (C ^ 2)).mono'
    · exact hgint.aestronglyMeasurable.mul (hz.continuous.pow 2).aestronglyMeasurable
    · filter_upwards with y
      have hg₀ := (hg y).le
      change ‖g y * z y ^ 2‖ ≤ g y * C ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg₀ (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hg₀
      rw [← sq_abs (z y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz₀ y) 2
  have hI₀ : ∀ y, 0 ≤ I y := by
    intro y
    exact mul_nonneg (mul_nonneg (hg y).le (abs_nonneg _)) (hsize y).1
  have hI : Integrable I volume := by
    apply (hgint.mul_const (C ^ 2)).mono'
    · exact (hgint.aestronglyMeasurable.mul
        hz.continuous.abs.aestronglyMeasurable).mul hJ.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (hI₀ y)]
      unfold I
      rw [mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hz₀ y) (hsize y).2.1 (hsize y).1 hC₀.le) (hg y).le
  have hsmall : u ^ 8 * (∫ y, A y) ≤ C ^ 2 := by
    have hp : ∀ y, u ^ 8 * A y ≤ C ^ 2 * g y := by
      intro y
      have h := (le_div_iff₀ (show 0 < u ^ 4 by positivity)).mp (hsize y).2.2.1
      have hh := pow_le_pow_left₀ (show 0 ≤ |z y| * u ^ 4 by positivity) h 2
      rw [mul_pow, sq_abs] at hh
      unfold A
      nlinarith only [mul_le_mul_of_nonneg_right hh (hg y).le]
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ y, C ^ 2 * g y := integral_mono (hA.const_mul _) (hgint.const_mul _) hp
      _ = C ^ 2 := by rw [integral_const_mul, hgm, mul_one]
  have hprod : 2 * u * K * r * (∫ y, I y) ≤
      K ^ 2 * r * (∫ y, J y ^ 2) + u ^ 2 * (∫ y, A y) := by
    have hp : ∀ y, 2 * u * K * r * I y ≤
        K ^ 2 * r * J y ^ 2 + u ^ 2 * A y := by
      intro y
      have hh := mul_nonneg hr₀.le (sq_nonneg (K * J y - u * g y * |z y|))
      have ha := mul_le_mul_of_nonneg_right (hgr y)
        (show 0 ≤ u ^ 2 * g y * |z y| ^ 2 from
          mul_nonneg (mul_nonneg (sq_nonneg _) (hg y).le) (sq_nonneg _))
      unfold I A
      rw [← sq_abs (z y)]
      nlinarith only [hh, ha]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hj.const_mul _) (hA.const_mul _)]
    exact integral_mono (hI.const_mul _) ((hj.const_mul _).add (hA.const_mul _)) hp
  have hlarge : u ^ 2 * (∫ y, A y) ≤
      C * K ^ 2 * (r * (∫ y, J y ^ 2) + 5 * (u ^ 4 / r ^ 2)) := by
    have hp : ∀ y, u ^ 2 * A y ≤
        2 * u ^ 2 * E y + u ^ 2 * K ^ 2 * W y +
        C * K ^ 2 * r * J y ^ 2 + C * K ^ 2 * (u ^ 4 / r ^ 2) * g y := by
      intro y
      have hgy := hg y
      have hZ₂ : Z y ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (Z y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
      have h₁ : -(2 * deriv g y * Z y * z y) ≤ g y * z y ^ 2 + K ^ 2 * W y := by
        unfold W
        rw [← mul_div_assoc, add_comm, ← sub_le_iff_le_add, le_div_iff₀ hgy]
        nlinarith only [sq_nonneg (g y * z y + deriv g y * Z y),
          mul_le_mul_of_nonneg_right hZ₂ (sq_nonneg (deriv g y))]
      have h₂ : -(g y * Z y * deriv z y) ≤ g y * K * (C * J y) := by
        calc
          _ ≤ |g y * Z y * deriv z y| := neg_le_abs _
          _ = g y * |Z y| * |deriv z y| := by
            rw [abs_mul, abs_mul, abs_of_pos hgy]
          _ ≤ _ := by
            have hj₀ := (hsize y).1
            gcongr
            · exact hb y
            · exact (hsize y).2.2.2
      have h₃ : 2 * u ^ 2 * g y * J y ≤ r * J y ^ 2 + (u ^ 4 / r ^ 2) * g y := by
        rw [div_mul_eq_mul_div, add_comm, ← sub_le_iff_le_add,
          le_div_iff₀ (by positivity)]
        have hs := mul_nonneg hr₀.le (sq_nonneg (r * J y - u ^ 2 * g y))
        have ht := mul_le_mul_of_nonneg_right (hgr y)
          (show 0 ≤ u ^ 4 * g y from mul_nonneg (by positivity) hgy.le)
        nlinarith only [hs, ht]
      have h₄ : 0 ≤ r * J y ^ 2 + (u ^ 4 / r ^ 2) * g y := by positivity
      have h₅ := mul_le_mul_of_nonneg_left h₃
        (show 0 ≤ C * K by positivity)
      have h₆ := mul_le_mul_of_nonneg_right
        (show C * K ≤ C * K ^ 2 from
          mul_le_mul_of_nonneg_left (by nlinarith) hC₀.le) h₄
      unfold A E
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg u),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg u), h₅, h₆]
    have hmain := integral_mono (hA.const_mul (u ^ 2))
      ((((hE.const_mul (2 * u ^ 2)).add (hW.const_mul (u ^ 2 * K ^ 2))).add
        (hj.const_mul (C * K ^ 2 * r))).add
        (hgint.const_mul (C * K ^ 2 * (u ^ 4 / r ^ 2)))) hp
    have hadd {f₁ f₂ : ℝ → ℝ} (hi₁ : Integrable f₁ volume)
        (hi₂ : Integrable f₂ volume) :
        (∫ y, (f₁ + f₂) y) = (∫ y, f₁ y) + ∫ y, f₂ y :=
      integral_add hi₁ hi₂
    rw [hadd
      (((hE.const_mul _).add (hW.const_mul _)).add (hj.const_mul _))
      (hgint.const_mul _),
      hadd ((hE.const_mul _).add (hW.const_mul _)) (hj.const_mul _),
      hadd (hE.const_mul _) (hW.const_mul _)] at hmain
    simp only [integral_const_mul, hE₀, hgm, mul_zero, zero_add, mul_one] at hmain
    have hW₁ : u ^ 2 * K ^ 2 * (∫ y, W y) ≤
        4 * C * K ^ 2 * (u ^ 4 / r ^ 2) := by
      calc
        _ ≤ u ^ 2 * K ^ 2 * (4 / v) :=
          mul_le_mul_of_nonneg_left hW₀ (by positivity)
        _ = 4 * 1 * K ^ 2 * (u ^ 2 / r ^ 2) := by rw [hr₂]; ring
        _ ≤ _ := by
          have hu₂₄ : u ^ 2 ≤ u ^ 4 :=
            pow_le_pow_right₀ hu (by norm_num : (2 : ℕ) ≤ 4)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4))
              (sq_nonneg K))
            (div_le_div_of_nonneg_right hu₂₄ (sq_nonneg r))
            (by positivity) (by positivity)
    linarith only [hmain, hW₁]
  have hbj : 0 ≤ ∫ y, J y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  change (∫⁻ y, ENNReal.ofReal (I y)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hI₀)]
  exact ENNReal.ofReal_le_ofReal
    (slow_slice_algebra hu hr hC hK hbj hsmall hlarge hprod)

private lemma slow_static_aux {D T t u C K B : ℝ}
    (hD : 0 < D) (hT : T ≤ t) (hu : 1 ≤ u) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (a : ℝ) (z J : ℝ → ℝ → ℝ)
    (hJ : Measurable (Function.uncurry J))
    (hz : ∀ s ∈ Icc T t, Differentiable ℝ (z s))
    (hsize : ∀ s ∈ Icc T t, ∀ y,
      0 ≤ J s y ∧ J s y ≤ C ∧ |z s y| ≤ C / u ^ 4 ∧ |dy z s y| ≤ C * J s y)
    (hprim : ∀ s ∈ Icc T t, ∀ x y, |∫ w in x..y, z s w| ≤ K)
    (htotal : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (J s y ^ 2)) ≤ ENNReal.ofReal B) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (slowP D t a s y * |z s y| * J s y)) ≤
      ENNReal.ofReal ((11 * C ^ 2 * K / u) * (B + 2 / D)) := by
  let M := 11 * C ^ 2 * K / u
  let b := fun s => ∫⁻ y, ENNReal.ofReal (J s y ^ 2)
  let d := fun s => ENNReal.ofReal (slowWeight D t u s)
  have hu₀ : 0 < u := by linarith
  have hC₀ : 0 < C := by linarith
  have hK₀ : 0 < K := by linarith
  have hM : 0 < M := by unfold M; positivity
  have hb : Measurable b := by
    exact (hJ.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hslice : ∀ s ∈ Icc T t,
      (∫⁻ y, ENNReal.ofReal (slowP D t a s y * |z s y| * J s y)) ≤
      ENNReal.ofReal M * (b s + d s) := by
    intro s hs
    by_cases hfin : b s = ⊤
    · rw [hfin, top_add, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hM)]
      exact le_top
    have hm : Measurable (J s) := by
      exact hJ.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun y => J s y ^ 2) volume := by
      refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ y, ‖J s y ^ 2‖ₑ) < ⊤
      simp only [Real.enorm_eq_ofReal_abs, abs_pow, sq_abs]
      exact lt_top_iff_ne_top.mpr hfin
    have he : b s = ENNReal.ofReal (∫ y, J s y ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)).symm
    have hb₀ : 0 ≤ ∫ y, J s y ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [he]
    unfold d
    rw [← ENNReal.ofReal_add hb₀ (slowWeight_nonneg D t u s),
      ← ENNReal.ofReal_mul hM.le]
    exact slow_slice (slowV_one hD hs.2) hu hC hK (z s) (J s) (hz s hs) hm
      (hsize s hs) (hprim s hs) hi
  calc
    _ ≤ ∫⁻ s in Icc T t, ENNReal.ofReal M * (b s + d s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hslice s hs
    _ = ENNReal.ofReal M * ((∫⁻ s in Icc T t, b s) + ∫⁻ s in Icc T t, d s) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hb]
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal B + ENNReal.ofReal (2 / D)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add htotal (slowWeight_integral hD hT hu)) bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_add hB (by positivity), ← ENNReal.ofReal_mul hM.le]

private lemma slow_J_nonneg {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    0 ≤ J s y := by
  apply le_trans _ (hF.J_le s hs y)
  unfold Flow.absDU Flow.absDR
  positivity

private lemma slow_J_total {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) (t : ℝ) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (J s y ^ 2)) ≤ ENNReal.ofReal C := by
  calc
    _ ≤ ∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (J s y ^ 2) := by
      exact lintegral_mono_set Icc_subset_Ici_self
    _ ≤ ∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (J s y ^ 2 + F.absDR 1 s y ^ 2) := by
      apply lintegral_mono
      intro s
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ _ := hF.J_total

private lemma slow_tame_slice {T s : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hs : T ≤ s) :
    ContDiff ℝ 2 (f s) := by
  have hmem : s ∈ Ioi (T - 1) := by simpa using (show T - 1 < s by linarith)
  have hop : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have h := hf.1.contDiffAt (hop.mem_nhds (show (s, y) ∈ Ioi (T - 1) ×ˢ
    (univ : Set ℝ) from ⟨hmem, mem_univ _⟩))
  have hg : ContDiffAt ℝ 2 (fun x : ℝ => (s, x)) y := by fun_prop
  exact (h.of_le (by norm_num)).comp y hg

private lemma slow_component {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) {s : ℝ} (hs : T ≤ s)
    (i : Fin 5) (hi : 2 ≤ i) :
    Differentiable ℝ (F.z P i s) ∧
      ∀ y, |F.z P i s y| ≤ (1 + P.α) * (F.absU s y + J s y) ∧
        |dy (F.z P i) s y| ≤ (1 + P.α) * J s y := by
  have hα := P.α_pos
  have hu := slow_tame_slice hF.solves.tame_u hs
  have hS := slow_tame_slice hF.solves.tame_S hs
  have hw₁ := slow_tame_slice hF.solves.tame_w₁ hs
  have hw₂ := slow_tame_slice hF.solves.tame_w₂ hs
  have hdu : Differentiable ℝ (deriv (F.u s)) := by
    have hsuc : ContDiff ℝ (1 + 1) (F.u s) := by
      simpa only [one_add_one_eq_two] using hu
    have hd : ContDiff ℝ 1 (deriv (F.u s)) := by
      rw [contDiff_succ_iff_deriv] at hsuc
      tauto
    exact hd.differentiable (by norm_num)
  have hS' := hS.differentiable (by norm_num)
  have hu₀ : ∀ y, 0 ≤ F.absU s y := by
    intro y
    unfold Flow.absU
    positivity
  have hJ₀ := slow_J_nonneg hF hs
  have hparts : ∀ y, |dy F.u s y| ≤ J s y ∧
      |dy F.S s y| ≤ J s y ∧ |dy (dy F.u) s y| ≤ J s y ∧
      |dy F.w₁ s y| ≤ J s y ∧ |dy F.w₂ s y| ≤ J s y := by
    intro y
    have hj := hF.J_le s hs y
    simp only [Flow.absDU, Flow.absDR, Function.iterate_zero_apply,
      Function.iterate_one, Function.iterate_succ_apply] at hj
    constructor
    · linarith [abs_nonneg (dy F.p' s y), abs_nonneg (dy F.w₁ s y),
        abs_nonneg (dy F.w₂ s y), abs_nonneg (dy F.S s y),
        abs_nonneg (dy (dy F.p') s y), abs_nonneg (dy (dy F.u) s y),
        abs_nonneg (dy (dy F.w₁) s y), abs_nonneg (dy (dy F.w₂) s y),
        abs_nonneg (dy (dy F.S) s y), abs_nonneg (F.Ru s y),
        abs_nonneg (F.R₁ s y), abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]
    · have hp := abs_nonneg (dy F.p' s y)
      have hu₁ := abs_nonneg (dy F.u s y)
      have hw₁' := abs_nonneg (dy F.w₁ s y)
      have hw₂' := abs_nonneg (dy F.w₂ s y)
      have hs₁ := abs_nonneg (dy F.S s y)
      have hp₂ := abs_nonneg (dy (dy F.p') s y)
      have hu₂ := abs_nonneg (dy (dy F.u) s y)
      have hw₁₂ := abs_nonneg (dy (dy F.w₁) s y)
      have hw₂₂ := abs_nonneg (dy (dy F.w₂) s y)
      have hs₂ := abs_nonneg (dy (dy F.S) s y)
      have hr := abs_nonneg (F.Ru s y)
      have hr₁ := abs_nonneg (F.R₁ s y)
      have hr₂ := abs_nonneg (F.R₂ s y)
      have hr₃ := abs_nonneg (F.RS s y)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hU : ∀ y, |F.S s y| ≤ F.absU s y ∧ |F.w₁ s y| ≤ F.absU s y ∧
      |F.w₂ s y| ≤ F.absU s y := by
    intro y
    unfold Flow.absU
    have hp := abs_nonneg (F.p' s y)
    have hu' := abs_nonneg (F.u s y)
    have hw₁' := abs_nonneg (F.w₁ s y)
    have hw₂' := abs_nonneg (F.w₂ s y)
    have hs' := abs_nonneg (F.S s y)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hmul : ∀ y, F.absU s y ≤ (1 + P.α) * (F.absU s y + J s y) ∧
      J s y ≤ (1 + P.α) * J s y := by
    intro y
    have h₁ := mul_nonneg hα.le (hu₀ y)
    have h₂ := mul_nonneg hα.le (hJ₀ y)
    exact ⟨by nlinarith [hJ₀ y], by nlinarith⟩
  fin_cases i
  · norm_num at hi
  · norm_num at hi
  · change Differentiable ℝ (fun y => F.S s y + P.α * deriv (F.u s) y) ∧ _
    refine ⟨hS'.add (hdu.const_mul _), ?_⟩
    intro y
    constructor
    · change |F.S s y + P.α * dy F.u s y| ≤ _
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos hα]
      have hh := mul_le_mul_of_nonneg_left (hparts y).1 hα.le
      nlinarith [(hU y).1, mul_nonneg hα.le (hu₀ y), hJ₀ y]
    · have hd : dy (F.z P 2) s y = dy F.S s y + P.α * dy (dy F.u) s y := by
        exact ((hS' y).hasDerivAt.add ((hdu y).hasDerivAt.const_mul P.α)).deriv
      change |dy (F.z P 2) s y| ≤ _
      rw [hd]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos hα]
      have hh := mul_le_mul_of_nonneg_left (hparts y).2.2.1 hα.le
      nlinarith [(hparts y).2.1]
  · refine ⟨hw₁.differentiable (by norm_num), ?_⟩
    intro y
    exact ⟨(hU y).2.1.trans (hmul y).1, (hparts y).2.2.2.1.trans (hmul y).2⟩
  · refine ⟨hw₂.differentiable (by norm_num), ?_⟩
    intro y
    exact ⟨(hU y).2.2.trans (hmul y).1, (hparts y).2.2.2.2.trans (hmul y).2⟩

/-- The bound (6.18): `∬ ψ |z_i| J_* ≤ B T^{-1/16} K` for the entropy and the shear flow. -/
private lemma slow_static (P : FluidPar) {C D : ℝ} (hC : 1 ≤ C) (hD : 0 < D) :
    ∃ B ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ), ∀ T t a : ℝ, ∀ F : Flow, ∀ J : ℝ → ℝ → ℝ,
      LateFlow P C T F J → T ≤ t →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      ∀ i : Fin 5, 2 ≤ i →
        (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
          (slowP D t a s y * |F.z P i s y| * J s y)) ≤
            ENNReal.ofReal (B * T ^ (-(1 / 16) : ℝ) * K) := by
  let L := (1 + P.α) * C
  have hα := P.α_pos
  have hC₀ : 0 < C := by linarith
  have hCL : C ≤ L := by
    unfold L
    nlinarith
  have hL : 1 ≤ L := hC.trans hCL
  let B := 11 * L ^ 2 * (C + 2 / D)
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro K hK T t a F J hF hT hprim i hi
  let u := T ^ (1 / 16 : ℝ)
  have hT₁ := hF.one_le
  have hT₀ : 0 < T := by linarith
  have hu : 1 ≤ u := Real.one_le_rpow hT₁ (by norm_num)
  have hu₀ : 0 < u := by linarith
  have hu₄ : u ^ 4 = T ^ (1 / 4 : ℝ) := by
    unfold u
    rw [show (1 / 4 : ℝ) = (1 / 16 : ℝ) * (4 : ℕ) by norm_num,
      Real.rpow_mul hT₀.le, Real.rpow_natCast]
  have hsize : ∀ s ∈ Icc T t, ∀ y,
      0 ≤ J s y ∧ J s y ≤ L ∧ |F.z P i s y| ≤ L / u ^ 4 ∧
        |dy (F.z P i) s y| ≤ L * J s y := by
    intro s hs y
    have hs₀ : 0 < s := hT₀.trans_le hs.1
    have hJ := slow_J_nonneg hF hs.1 y
    have hU : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
    have htot : F.absU s y + J s y ≤ C / u ^ 4 := by
      have hm : T ^ (1 / 4 : ℝ) ≤ s ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hT₀.le hs.1 (by norm_num)
      calc
        _ ≤ C * s ^ (-(1 / 4) : ℝ) := hF.size s hs.1 y
        _ = C / s ^ (1 / 4 : ℝ) := by rw [Real.rpow_neg hs₀.le, ← div_eq_mul_inv]
        _ ≤ C / u ^ 4 := by
          rw [hu₄]
          exact div_le_div_of_nonneg_left hC₀.le (by positivity) hm
    obtain ⟨hz, hd⟩ := (slow_component hF hs.1 i hi).2 y
    refine ⟨hJ, ?_, ?_, ?_⟩
    · have ht := div_le_self hC₀.le (one_le_pow₀ hu : 1 ≤ u ^ 4)
      linarith
    · calc
        _ ≤ (1 + P.α) * (F.absU s y + J s y) := hz
        _ ≤ (1 + P.α) * (C / u ^ 4) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
        _ = L / u ^ 4 := by unfold L; ring
    · exact hd.trans (mul_le_mul_of_nonneg_right
        (show 1 + P.α ≤ L from le_mul_of_one_le_right (by positivity) hC) hJ)
  have h := slow_static_aux hD hT hu hL hK hC₀.le a (F.z P i) J hF.meas_J
    (fun s hs => (slow_component hF hs.1 i hi).1) hsize
    (fun s hs => hprim s hs i) (slow_J_total hF t)
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hT₀.le]
  calc
    _ = B * u⁻¹ * K := by unfold B; ring
    _ ≤ max 1 B * u⁻¹ * K := by gcongr; exact le_max_right _ _

/-- The bounds of the weighted integrals along the heat kernel `ψ`. -/
private def SlowControl (P : FluidPar) (C T t L H : ℝ) (F : Flow)
    (J ψ : ℝ → ℝ → ℝ) : Prop :=
  (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * J s y)) ≤ ENNReal.ofReal L ∧
  (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * J s y ^ 2)) ≤ ENNReal.ofReal L ∧
  (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
    (ψ s y * (F.rp P s y ^ 2 + F.rm P s y ^ 2))) ≤ ENNReal.ofReal L ∧
  (∀ ζ₁ ζ₂ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ζ₁) →
    Measurable (Function.uncurry ζ₂) →
    (∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y) →
    (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ s y)) ≤ ENNReal.ofReal C →
    (∫⁻ s in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal C →
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * (ζ₁ s y + ζ₂ s y))) ≤
      ENNReal.ofReal L) ∧
  ∀ i : Fin 5, 2 ≤ i →
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.z P i s y| * J s y)) ≤
      ENNReal.ofReal H

private lemma slow_controls (P : FluidPar) {C D : ℝ} (hC : 1 ≤ C) (hD : 0 < D) :
    ∃ T₀ ≥ (1 : ℝ), ∃ L ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
    ∀ K ≥ (1 : ℝ), ∀ T t : ℝ, ∀ F : Flow, ∀ J : ℝ → ℝ → ℝ,
      T₀ ≤ T → LateFlow P C T F J → T < t →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      ∀ a, SlowControl P C T t L (B * T ^ (-(1 / 16) : ℝ) * K) F J (slowP D t a) := by
  obtain ⟨κ₁, hκ₁, L₁, hL₁, hlin⟩ := late_linear P hC hD
  obtain ⟨κ₂, hκ₂, T₀, hT₀, L₂, hL₂, hcross⟩ := late_cross P hC hD
  obtain ⟨B, hB, hstat⟩ := slow_static P hC hD
  refine ⟨T₀, hT₀, max L₁ L₂, hL₁.trans (le_max_left _ _), B, hB, ?_⟩
  intro K hK T t F J hT hF htt hprim a
  let β : ℝ → ℝ → ℝ := fun _ _ => 0
  have hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) := by
    exact contDiffOn_const
  have hb₁ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ₁ := by
    intro s hs y
    simpa [β] using hκ₁.le
  have hb₂ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ₂ := by
    intro s hs y
    simpa [β] using hκ₂.le
  have hψ : BackDensity D 0 T t a β (slowP D t a) := slow_back hD a
  have he : (∫ s in T..t, ∫ y, slowP D t a s y * β s y ^ 2) ≤ 0 := by
    simp [β]
  obtain ⟨h₁, h₂, hζ⟩ := hlin T t 0 a 0 F J β (slowP D t a)
    hF htt hβ hb₁ hψ he le_rfl
  have h₃ := (hcross T t 0 a F J β (slowP D t a) hT hF htt hβ hb₂ hψ).2.2 rfl
  simp only [add_zero, Real.one_rpow, mul_one] at h₁
  have hL₁' := ENNReal.ofReal_le_ofReal (le_max_left L₁ L₂)
  have hL₂' := ENNReal.ofReal_le_ofReal (le_max_right L₁ L₂)
  refine ⟨h₁.trans hL₁', h₂.trans hL₁', h₃.trans hL₂', ?_, ?_⟩
  · intro ζ₁ ζ₂ hm₁ hm₂ hp hi₁ hi₂
    exact (hζ ζ₁ ζ₂ hm₁ hm₂ hp hi₁ hi₂).trans hL₁'
  · exact hstat K hK T t a F J hF htt.le hprim

private noncomputable def slowError (F : Flow) (i : Fin 5) : ℝ → ℝ → ℝ :=
  if i = 2 then F.RS else if i = 3 then F.R₁ else F.R₂

private noncomputable def slowDiff (P : FluidPar) (i : Fin 5) : ℝ :=
  if i = 2 then P.α else P.μ₂

private lemma slow_errorForm {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) (i : Fin 5) :
    ErrorForm P C T F J (slowError F i) := by
  unfold slowError
  split
  · exact hF.err_S
  · split
    · exact hF.err_1
    · exact hF.err_2

private lemma slow_basic {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F J)
    {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    |F.p s y - 1| ≤ C ∧ |F.S s y| ≤ C ∧ J s y ≤ C ∧
      |dy F.u s y| ≤ J s y ∧ |dy F.p s y| ≤ J s y := by
  have hs₁ := hF.one_le.trans hs
  have hs₀ : 0 < s := by linarith
  have hC₀ : 0 < C := by linarith
  have hj := slow_J_nonneg hF hs y
  have hsize := hF.size s hs y
  rw [Real.rpow_neg hs₀.le, ← div_eq_mul_inv] at hsize
  have ht := hsize.trans (div_le_self hC₀.le
    (Real.one_le_rpow hs₁ (by norm_num)))
  have h₁ : F.absDU 1 s y ≤ J s y := by
    apply le_trans _ (hF.J_le s hs y)
    have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
    have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
    linarith
  change |dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| +
    |dy F.w₂ s y| + |dy F.S s y| ≤ J s y at h₁
  have hp : dy F.p' s y = dy F.p s y := by
    change deriv (fun x => F.p s x - 1) y = deriv (F.p s) y
    rw [deriv_sub_const]
  rw [hp] at h₁
  unfold Flow.absU Flow.p' at ht
  have hp₀ := abs_nonneg (F.p s y - 1)
  have hu₀ := abs_nonneg (F.u s y)
  have hw₁ := abs_nonneg (F.w₁ s y)
  have hw₂ := abs_nonneg (F.w₂ s y)
  have hS₀ := abs_nonneg (F.S s y)
  have hdp := abs_nonneg (dy F.p s y)
  have hdu := abs_nonneg (dy F.u s y)
  have hdw₁ := abs_nonneg (dy F.w₁ s y)
  have hdw₂ := abs_nonneg (dy F.w₂ s y)
  have hdS := abs_nonneg (dy F.S s y)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma slow_time_diff {T s : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hs : T ≤ s) (y : ℝ) :
    DifferentiableAt ℝ (fun x => f x y) s := by
  have hop : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hmem : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    ⟨show T - 1 < s by linarith, mem_univ _⟩
  have hd := (hf.1.contDiffAt (hop.mem_nhds hmem)).differentiableAt
    (by norm_num)
  have hg : DifferentiableAt ℝ (fun x : ℝ => (x, y)) s := by fun_prop
  exact hd.comp s hg

private lemma slow_tau_diff {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) {s : ℝ} (hs : T ≤ s)
    (y : ℝ) : DifferentiableAt ℝ (fun x => F.τ P x y) s := by
  have hp : DifferentiableAt ℝ (fun x => F.p x y) s := by
    simpa only [Flow.p', sub_add_cancel] using
      (slow_time_diff hF.solves.tame_p hs y).add_const 1
  have hS := slow_time_diff hF.solves.tame_S hs y
  have hp₀ := hF.solves.p_pos s (show T - 1 < s by linarith) y
  unfold Flow.τ
  apply DifferentiableAt.mul
  · exact hp.rpow_const (Or.inl hp₀.ne')
  · exact (hS.div_const _).exp

private lemma slow_pressure_inv (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ A ≥ (1 : ℝ), ∀ (T : ℝ) (F : Flow) (J : ℝ → ℝ → ℝ),
      LateFlow P C T F J → ∀ s ≥ T, ∀ y, (F.p s y)⁻¹ ≤ A := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hcp : 0 < P.cp := by
    unfold FluidPar.cp
    exact div_pos hγ (by linarith [P.one_lt_γ])
  have hC₀ : 0 < C := by linarith
  let R : ℝ := (2 * C) ^ 4
  let e : ℝ := -(1 / P.γ)
  let U := Real.exp (C / P.cp)
  let V := (1 / 2 : ℝ) ^ e * U + C * R
  have hR : 0 < R := by unfold R; positivity
  have he : e ≤ 0 := by unfold e; exact neg_nonpos.mpr (by positivity)
  have hU : 0 < U := Real.exp_pos _
  have hV : 0 < V := by unfold V; positivity
  refine ⟨max 1 ((V * U) ^ P.γ), le_max_left _ _, ?_⟩
  intro T F J hF s hs y
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one (hF.one_le.trans hs)
  have hsR : T ≤ s + R := by linarith
  have hp := hF.solves.p_pos s (show T - 1 < s by linarith) y
  have hRpow : R ^ (1 / 4 : ℝ) = 2 * C := by
    unfold R
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hhalf : 1 / 2 ≤ F.p (s + R) y := by
    have hsize := hF.size (s + R) hsR y
    have hr : 2 * C ≤ (s + R) ^ (1 / 4 : ℝ) := by
      rw [← hRpow]
      exact Real.rpow_le_rpow hR.le (by linarith) (by norm_num)
    rw [Real.rpow_neg (by positivity : 0 ≤ s + R), ← div_eq_mul_inv] at hsize
    have hdiv : C / (s + R) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hj := slow_J_nonneg hF hsR y
    unfold Flow.absU Flow.p' at hsize
    linarith [neg_le_abs (F.p (s + R) y - 1), abs_nonneg (F.u (s + R) y),
      abs_nonneg (F.w₁ (s + R) y), abs_nonneg (F.w₂ (s + R) y),
      abs_nonneg (F.S (s + R) y)]
  have hτR : F.τ P (s + R) y ≤ (1 / 2 : ℝ) ^ e * U := by
    have hS := (abs_le.mp (slow_basic hC hF hsR y).2.1).2
    unfold Flow.τ
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf he)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hS hcp.le))
      (Real.exp_pos _).le (by positivity)
  let f := fun x => F.τ P x y
  have hd : ∀ x ∈ Icc s (s + R), DifferentiableAt ℝ f x := by
    intro x hx
    exact slow_tau_diff hF (hs.trans hx.1) y
  have hb : ∀ x ∈ Icc s (s + R), ‖deriv f x‖ ≤ C := by
    intro x hx
    have hxT := hs.trans hx.1
    change ‖dt (F.τ P) x y‖ ≤ C
    rw [hF.solves.eq_τ x (show T - 1 < x by linarith) y, Real.norm_eq_abs]
    have hh := slow_basic hC hF hxT y
    exact hh.2.2.2.1.trans hh.2.2.1
  have hsr : s ≤ s + R := by linarith
  have hm := (convex_Icc s (s + R)).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr hsr) (right_mem_Icc.mpr hsr)
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hR] at hm
  have hτ : F.τ P s y ≤ V := by
    unfold V
    unfold f at hm
    linarith [(abs_le.mp hm).1]
  have hS := (abs_le.mp (slow_basic hC hF hs y).2.1).1
  have hexp : Real.exp (-(F.S s y / P.cp)) ≤ U := by
    apply Real.exp_le_exp.mpr
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hcp.le
  have hpow : F.p s y ^ e ≤ V * U := by
    calc
      _ = F.τ P s y * Real.exp (-(F.S s y / P.cp)) := by
        unfold Flow.τ e
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul hτ hexp (Real.exp_pos _).le hV.le
  apply le_trans _ (le_max_right _ _)
  calc
    _ = (F.p s y ^ e) ^ P.γ := by
      rw [← Real.rpow_mul hp.le]
      have heγ : e * P.γ = -1 := by unfold e; field_simp
      rw [heγ, Real.rpow_neg_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow hγ.le

private lemma slow_pressure_sound (P : FluidPar) {C A : ℝ}
    (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ M ≥ (1 : ℝ), ∀ p u : ℝ, 0 < p → |p - 1| ≤ C → p⁻¹ ≤ A →
      |p - 1| ≤ M *
        (|u + 2 * Real.sqrt P.γ / (P.γ - 1) *
          (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)| +
         |u - 2 * Real.sqrt P.γ / (P.γ - 1) *
          (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)|) := by
  have hγ := P.one_lt_γ
  have hγ₀ : 0 < P.γ := by linarith
  have hC₀ : 0 < C := by linarith
  have hA₀ : 0 < A := by linarith
  let q := (P.γ - 1) / (2 * P.γ)
  let d := 2 * Real.sqrt P.γ / (P.γ - 1)
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have hd : 0 < d := div_pos (by positivity) (by linarith)
  let M := (1 + C) * (1 + A ^ q) / (q * (2 * d))
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro p u hp hpc hpa
  have hpinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hpinv
  have h₁ : |p - 1| ≤ (1 + C) * |Real.log p| := by
    apply abs_le.mpr
    constructor
    · have hl := Real.log_le_sub_one_of_pos hp
      have hm := mul_nonneg hC₀.le (abs_nonneg (Real.log p))
      linarith [neg_le_abs (Real.log p)]
    · have hupper : p ≤ 1 + C := by linarith [(abs_le.mp hpc).2]
      have hpl : p - 1 ≤ p * Real.log p := by
        have ht := mul_le_mul_of_nonneg_left hpinv hp.le
        rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at ht
        linarith
      exact hpl.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans
        (mul_le_mul_of_nonneg_right hupper (abs_nonneg _)))
  let r := p ^ q
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hrA : r⁻¹ ≤ A ^ q := by
    unfold r
    rw [← Real.inv_rpow hp.le]
    exact Real.rpow_le_rpow (inv_pos.mpr hp).le hpa hq.le
  have h₂ : q * |Real.log p| ≤ (1 + A ^ q) * |r - 1| := by
    have hl : q * |Real.log p| = |Real.log r| := by
      unfold r
      rw [Real.log_rpow hp, abs_mul, abs_of_pos hq]
    rw [hl]
    apply abs_le.mpr
    constructor
    · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
      rw [Real.log_inv] at hi
      have hh : r⁻¹ - 1 ≤ A ^ q * |r - 1| := by
        calc
          _ = r⁻¹ * (-(r - 1)) := by field_simp <;> ring
          _ ≤ r⁻¹ * |r - 1| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_pos.mpr hr).le
          _ ≤ _ := mul_le_mul_of_nonneg_right hrA (abs_nonneg _)
      linarith [abs_nonneg (r - 1)]
    · have hh := Real.log_le_sub_one_of_pos hr
      have hm := mul_nonneg (Real.rpow_nonneg hA₀.le q) (abs_nonneg (r - 1))
      linarith [le_abs_self (r - 1)]
  let a := u + d * (r - 1)
  let b := u - d * (r - 1)
  have h₃ : 2 * d * |r - 1| ≤ |a| + |b| := by
    have he : a - b = 2 * d * (r - 1) := by unfold a b; ring
    have hh := abs_sub a b
    rw [he, abs_mul, abs_of_pos (show 0 < 2 * d by positivity)] at hh
    exact hh
  change |p - 1| ≤ max 1 M * (|a| + |b|)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 M) (by positivity))
  unfold M
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ q * (2 * d) by positivity)
  have hb := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (1 + C) * (2 * d) by positivity)
  have hc := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (1 + C) * (1 + A ^ q) by positivity)
  nlinarith only [ha, hb, hc]

private noncomputable def slowMajor (P : FluidPar) (F : Flow)
    (J : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  F.rp P s y ^ 2 + F.rm P s y ^ 2 + J s y ^ 2 +
    |F.St P s y| * J s y + |F.w₁ s y| * J s y + |F.w₂ s y| * J s y

private noncomputable def slowPressure (P : FluidPar) (F : Flow)
    (i : Fin 5) (s y : ℝ) : ℝ :=
  if i = 2 then P.α * ((F.p s y)⁻¹ - 1) * dy F.p s y else 0

private lemma slow_major_point {P : FluidPar} {C T A M : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) (hM : 1 ≤ M)
    (hF : LateFlow P C T F J) {s : ℝ} (hs : T ≤ s) (y : ℝ)
    (hinv : (F.p s y)⁻¹ ≤ A)
    (hp : |F.p s y - 1| ≤ M * (|F.rp P s y| + |F.rm P s y|))
    (i : Fin 5) :
    C * (F.absU s y * J s y) + |slowPressure P F i s y| ≤
      (C * (M + 2 + P.α) + P.α * A * M) * slowMajor P F J s y := by
  have hα := P.α_pos
  have hC₀ : 0 < C := by linarith
  have hA₀ : 0 < A := by linarith
  have hM₀ : 0 < M := by linarith
  have hj := slow_J_nonneg hF hs y
  have hd := slow_basic hC hF hs y
  have hpos := hF.solves.p_pos s (show T - 1 < s by linarith) y
  let r := |F.rp P s y| + |F.rm P s y|
  let N := F.rp P s y ^ 2 + F.rm P s y ^ 2 + J s y ^ 2
  let W := slowMajor P F J s y
  have hN : 0 ≤ N := by unfold N; positivity
  have hW : N ≤ W := by
    unfold W slowMajor N
    linarith [mul_nonneg (abs_nonneg (F.St P s y)) hj,
      mul_nonneg (abs_nonneg (F.w₁ s y)) hj,
      mul_nonneg (abs_nonneg (F.w₂ s y)) hj]
  have hW₀ := hN.trans hW
  have hr : r * J s y ≤ N := by
    unfold r N
    nlinarith [sq_nonneg (|F.rp P s y| - J s y),
      sq_nonneg (|F.rm P s y| - J s y),
      sq_abs (F.rp P s y), sq_abs (F.rm P s y),
      sq_nonneg (F.rp P s y), sq_nonneg (F.rm P s y)]
  have hu : |F.u s y| ≤ r := by
    have he : F.rp P s y + F.rm P s y = 2 * F.u s y := by
      unfold Flow.rp Flow.rm
      ring
    have hh := abs_add_le (F.rp P s y) (F.rm P s y)
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    unfold r
    linarith [abs_nonneg (F.u s y)]
  have hS : |F.S s y| ≤ |F.St P s y| + P.α * J s y := by
    have he : F.S s y = F.St P s y - P.α * dy F.u s y := by
      unfold Flow.St
      ring
    calc
      _ = |F.St P s y - P.α * dy F.u s y| := congrArg abs he
      _ ≤ |F.St P s y| + |P.α * dy F.u s y| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hα]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.2.2.2.1 hα.le)
  have hpj : |F.p s y - 1| * J s y ≤ M * W := by
    calc
      _ ≤ M * r * J s y := mul_le_mul_of_nonneg_right hp hj
      _ = M * (r * J s y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr.trans hW) hM₀.le
  have huj := (mul_le_mul_of_nonneg_right hu hj).trans (hr.trans hW)
  have hSj := mul_le_mul_of_nonneg_right hS hj
  have hjW : J s y ^ 2 ≤ W := by
    apply le_trans _ hW
    unfold N
    linarith [sq_nonneg (F.rp P s y), sq_nonneg (F.rm P s y)]
  have hrest : |F.St P s y| * J s y + |F.w₁ s y| * J s y +
      |F.w₂ s y| * J s y ≤ W := by
    unfold W slowMajor
    unfold N at hN
    linarith
  have hU : F.absU s y * J s y ≤ (M + 2 + P.α) * W := by
    unfold Flow.absU Flow.p'
    nlinarith only [hpj, huj, hSj, hrest, mul_le_mul_of_nonneg_left hjW hα.le]
  have hpr : |slowPressure P F i s y| ≤ P.α * A * M * W := by
    unfold slowPressure
    split
    · have he : (F.p s y)⁻¹ - 1 = (F.p s y)⁻¹ * (-(F.p s y - 1)) := by
        field_simp
        <;> ring
      rw [he, abs_mul, abs_mul, abs_mul, abs_of_pos hα,
        abs_of_pos (inv_pos.mpr hpos), abs_neg]
      calc
        _ ≤ P.α * (A * |F.p s y - 1|) * J s y := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv (abs_nonneg _)) hα.le)
            hd.2.2.2.2 (abs_nonneg _) (by positivity)
        _ = P.α * A * (|F.p s y - 1| * J s y) := by ring
        _ ≤ P.α * A * (M * W) :=
          mul_le_mul_of_nonneg_left hpj (by positivity)
        _ = _ := by ring
    · rw [abs_zero]
      exact mul_nonneg (by positivity) hW₀
  change C * (F.absU s y * J s y) + |slowPressure P F i s y| ≤
    (C * (M + 2 + P.α) + P.α * A * M) * W
  rw [add_mul, mul_assoc C]
  exact add_le_add (mul_le_mul_of_nonneg_left hU hC₀.le) hpr

private noncomputable def slowCost (T t : ℝ) (f : ℝ → ℝ → ℝ) : ENNReal :=
  ∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (f s y)

private lemma slow_cost_mono {T t : ℝ} {f g : ℝ → ℝ → ℝ}
    (h : ∀ s ∈ Icc T t, ∀ y, f s y ≤ g s y) :
    slowCost T t f ≤ slowCost T t g := by
  unfold slowCost
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  apply lintegral_mono
  intro y
  exact ENNReal.ofReal_le_ofReal (h s hs y)

private lemma slow_cost_mul {T t c B : ℝ} {f : ℝ → ℝ → ℝ}
    (hc : 0 ≤ c) (hf : slowCost T t f ≤ ENNReal.ofReal B) :
    slowCost T t (fun s y => c * f s y) ≤ ENNReal.ofReal (c * B) := by
  unfold slowCost at *
  simp only [ENNReal.ofReal_mul hc]
  have he : ∀ s, (∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (f s y)) =
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (f s y) := by
    intro s
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left hf bot_le

private def SlowMeas (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ => f (max T p.1) p.2)

private lemma slow_meas_of_meas {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : SlowMeas T f := by
  exact hf.comp ((measurable_const.max measurable_fst).prodMk measurable_snd)

private lemma slow_cost_add {T t B₁ B₂ : ℝ} {f g : ℝ → ℝ → ℝ}
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (hm : SlowMeas T f)
    (hf : slowCost T t f ≤ ENNReal.ofReal B₁)
    (hg : slowCost T t g ≤ ENNReal.ofReal B₂) :
    slowCost T t (fun s y => f s y + g s y) ≤ ENNReal.ofReal (B₁ + B₂) := by
  let F := fun s y => ENNReal.ofReal (f (max T s) y)
  let G := fun s y => ENNReal.ofReal (g s y)
  have hmF : Measurable (Function.uncurry F) := by
    exact hm.ennreal_ofReal
  have htime : Measurable (fun s => ∫⁻ y, F s y) :=
    hmF.lintegral_prod_right'
  have hslice : ∀ s, Measurable (F s) := by
    intro s
    exact hmF.comp (measurable_const.prodMk measurable_id)
  have hF : (∫⁻ s in Icc T t, ∫⁻ y, F s y) = slowCost T t f := by
    unfold slowCost
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [F, max_eq_right hs.1]
  rw [ENNReal.ofReal_add h₁ h₂]
  calc
    _ ≤ ∫⁻ s in Icc T t, (∫⁻ y, F s y) + ∫⁻ y, G s y := by
      unfold slowCost
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [← lintegral_add_left (hslice s)]
      apply lintegral_mono
      intro y
      simp only [F, G, max_eq_right hs.1]
      exact ENNReal.ofReal_add_le
    _ = slowCost T t f + slowCost T t g := by
      rw [lintegral_add_left htime, hF]
      rfl
    _ ≤ _ := add_le_add hf hg

private lemma slow_tame_cont {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) :
    Continuous (fun p : ℝ × ℝ => f (max T p.1) p.2) := by
  have hg : Continuous (fun p : ℝ × ℝ => (max T p.1, p.2)) := by fun_prop
  apply hf.1.continuousOn.comp_continuous hg
  intro p
  exact ⟨show T - 1 < max T p.1 by
    linarith [le_max_left T p.1], mem_univ _⟩

private lemma slow_major_cost {P : FluidPar} {C T t L H D a : ℝ}
    {F : Flow} {J : ℝ → ℝ → ℝ} (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hF : LateFlow P C T F J)
    (hc : SlowControl P C T t L H F J (slowP D t a)) :
    slowCost T t (fun s y => slowP D t a s y * slowMajor P F J s y) ≤
      ENNReal.ofReal (2 * L + 3 * H) := by
  let ψ := slowP D t a
  let r := fun s y => ψ s y * (F.rp P s y ^ 2 + F.rm P s y ^ 2)
  let j := fun s y => ψ s y * J s y ^ 2
  let w₁ := fun s y => ψ s y * |F.w₁ s y| * J s y
  let w₂ := fun s y => ψ s y * |F.w₂ s y| * J s y
  let z := fun s y => ψ s y * |F.St P s y| * J s y
  have hL₀ : 0 ≤ L := by linarith
  have hψ : SlowMeas T ψ := by
    unfold SlowMeas ψ slowP slowG slowV
    fun_prop
  have hJ : SlowMeas T J := slow_meas_of_meas hF.meas_J
  have hm₁ : SlowMeas T w₁ := by
    exact (hψ.mul (slow_tame_cont hF.solves.tame_w₁).measurable.abs).mul hJ
  have hm₂ : SlowMeas T w₂ := by
    exact (hψ.mul (slow_tame_cont hF.solves.tame_w₂).measurable.abs).mul hJ
  have hmj : SlowMeas T j := hψ.mul (hJ.pow_const 2)
  have hmr : SlowMeas T r := by
    have hp : Continuous (fun p : ℝ × ℝ => F.p (max T p.1) p.2) := by
      have h := slow_tame_cont hF.solves.tame_p
      have he : (fun p : ℝ × ℝ => F.p (max T p.1) p.2) =
          (fun p : ℝ × ℝ => F.p' (max T p.1) p.2 + 1) := by
        funext p
        simp [Flow.p']
      rw [he]
      exact h.add continuous_const
    have hu := slow_tame_cont hF.solves.tame_u
    have hp₀ : ∀ p : ℝ × ℝ, F.p (max T p.1) p.2 ≠ 0 := by
      intro p
      exact (hF.solves.p_pos _ (show T - 1 < max T p.1 by
        linarith [le_max_left T p.1]) _).ne'
    have hr : Continuous (fun p : ℝ × ℝ =>
        F.rp P (max T p.1) p.2 ^ 2 + F.rm P (max T p.1) p.2 ^ 2) := by
      have hq : Continuous (fun p : ℝ × ℝ =>
          F.p (max T p.1) p.2 ^ ((P.γ - 1) / (2 * P.γ))) :=
        hp.rpow_const (fun p => Or.inl (hp₀ p))
      have hz := (hq.sub (continuous_const (y := (1 : ℝ)))).const_mul (2 * Real.sqrt P.γ / (P.γ - 1))
      exact ((hu.add hz).pow 2).add ((hu.sub hz).pow 2)
    exact hψ.mul hr.measurable
  have hr : slowCost T t r ≤ ENNReal.ofReal L := hc.2.2.1
  have hj : slowCost T t j ≤ ENNReal.ofReal L := hc.2.1
  have hw₁ : slowCost T t w₁ ≤ ENNReal.ofReal H := hc.2.2.2.2 3 (by decide)
  have hw₂ : slowCost T t w₂ ≤ ENNReal.ofReal H := hc.2.2.2.2 4 (by decide)
  have hz : slowCost T t z ≤ ENNReal.ofReal H := hc.2.2.2.2 2 (by decide)
  have h₁ := slow_cost_add hH hH hm₂ hw₂ hz
  have h₂ := slow_cost_add hH (by positivity : 0 ≤ H + H) hm₁ hw₁ h₁
  have h₃ := slow_cost_add hL₀ (by positivity : 0 ≤ H + (H + H)) hmj hj h₂
  have h₄ := slow_cost_add hL₀ (by positivity : 0 ≤ L + (H + (H + H))) hmr hr h₃
  rw [show 2 * L + 3 * H = L + (L + (H + (H + H))) by ring]
  apply le_trans _ h₄
  apply slow_cost_mono
  intro s hs y
  unfold r j w₁ w₂ z ψ slowMajor
  exact le_of_eq (by ring)

private lemma slow_remainder_cost {P : FluidPar} {C T t L H D a A : ℝ}
    {F : Flow} {J ζ₁ ζ₂ R : ℝ → ℝ → ℝ}
    (hL : 1 ≤ L) (hH : 0 ≤ H) (hD : 0 < D) (hA : 0 ≤ A)
    (hF : LateFlow P C T F J)
    (hc : SlowControl P C T t L H F J (slowP D t a))
    (hm₁ : Measurable (Function.uncurry ζ₁))
    (hm₂ : Measurable (Function.uncurry ζ₂))
    (hz : slowCost T t (fun s y => slowP D t a s y * (ζ₁ s y + ζ₂ s y)) ≤
      ENNReal.ofReal L)
    (hr : ∀ s ≥ T, ∀ y, |R s y| ≤ A * slowMajor P F J s y + ζ₁ s y + ζ₂ s y) :
    slowCost T t (fun s y => slowP D t a s y * |R s y|) ≤
      ENNReal.ofReal (L + A * (2 * L + 3 * H)) := by
  have hL₀ : 0 ≤ L := by linarith
  have hψ : SlowMeas T (slowP D t a) := by
    unfold SlowMeas slowP slowG slowV
    fun_prop
  have hm : SlowMeas T (fun s y => slowP D t a s y * (ζ₁ s y + ζ₂ s y)) := by
    exact hψ.mul ((slow_meas_of_meas (T := T) hm₁).add
      (slow_meas_of_meas (T := T) hm₂))
  have hmaj := slow_cost_mul hA (slow_major_cost hL hH hF hc)
  have ht := slow_cost_add hL₀ (by positivity : 0 ≤ A * (2 * L + 3 * H)) hm hz hmaj
  apply le_trans _ ht
  apply slow_cost_mono
  intro s hs y
  have hp : 0 < slowP D t a s y := slowG_pos (slowV_pos hD hs.2) a y
  have hh := mul_le_mul_of_nonneg_left (hr s hs.1 y) hp.le
  linarith only [hh]

private noncomputable def slowBase (F : Flow) (i : Fin 5) : ℝ → ℝ → ℝ :=
  if i = 2 then F.S else if i = 3 then F.w₁ else F.w₂

private noncomputable def slowShift (P : FluidPar) (F : Flow) (i : Fin 5)
    (n : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  if i = 2 then fun s y => P.α * F.u s y - n s y else fun s y => -n s y

private noncomputable def slowAux (P : FluidPar) (F : Flow) (i : Fin 5)
    (m : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  if i = 2 then fun s y => m s y + P.α * (P.μ₁ * dy F.u s y + F.Ru s y) else m

private noncomputable def slowFlux (P : FluidPar) (F : Flow) (i : Fin 5) :
    ℝ → ℝ → ℝ :=
  if i = 2 then
    fun s y => P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y
  else fun s y => P.μ₂ * dy (slowBase F i) s y + slowError F i s y

private noncomputable def slowSource (F : Flow) (i : Fin 5) : ℝ → ℝ → ℝ :=
  if i = 2 then F.src else fun _ _ => 0

private noncomputable def slowPrim (U V : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..y, U s w) + V s y

private lemma slow_base_tame {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) (i : Fin 5) :
    Tame (Ioi (T - 1)) (slowBase F i) := by
  unfold slowBase
  split
  · exact hF.solves.tame_S
  · split
    · exact hF.solves.tame_w₁
    · exact hF.solves.tame_w₂

private lemma slow_base_eq {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J) (i : Fin 5)
    {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    dt (slowBase F i) s y = dy (slowFlux P F i) s y + slowSource F i s y := by
  have hs' : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
  by_cases hi : i = 2
  · simpa only [slowBase, slowFlux, slowSource, if_pos hi] using hF.solves.eq_S s hs' y
  · by_cases hj : i = 3
    · simpa only [slowBase, slowFlux, slowError, slowSource, if_neg hi, if_pos hj,
        add_zero] using hF.solves.eq_w₁ s hs' y
    · simpa only [slowBase, slowFlux, slowError, slowSource, if_neg hi, if_neg hj,
        add_zero] using hF.solves.eq_w₂ s hs' y

private lemma slow_tame_deriv {T s : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hs : T ≤ s) :
    Differentiable ℝ (dy f s) := by
  have h : ContDiff ℝ (1 + 1) (f s) := by
    simpa only [one_add_one_eq_two] using slow_tame_slice hf hs
  have hd : ContDiff ℝ 1 (deriv (f s)) := by
    rw [contDiff_succ_iff_deriv] at h
    tauto
  exact hd.differentiable (by norm_num)

private lemma slow_shift_dy {P : FluidPar} {C T : ℝ} {F : Flow}
    {J n : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hn : Tame (Ioi (T - 1)) n) (i : Fin 5) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    HasDerivAt (slowShift P F i n s)
      ((if i = 2 then P.α * dy F.u s y else 0) - dy n s y) y := by
  have hny := ((slow_tame_slice hn hs).differentiable (by norm_num) y).hasDerivAt
  have huy := ((slow_tame_slice hF.solves.tame_u hs).differentiable
    (by norm_num) y).hasDerivAt
  unfold slowShift
  by_cases hi : i = 2
  · rw [if_pos hi, if_pos hi]
    exact (huy.const_mul P.α).sub hny
  · rw [if_neg hi, if_neg hi, zero_sub]
    exact hny.neg

private lemma slow_prim_deriv {P : FluidPar} {C T : ℝ} {F : Flow}
    {J n : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hn : Tame (Ioi (T - 1)) n) (i : Fin 5) (hi : 2 ≤ i)
    {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    HasDerivAt (slowPrim (slowBase F i) (slowShift P F i n) s)
      (F.z P i s y - dy n s y) y := by
  have hc := (slow_tame_slice (slow_base_tame hF i) hs).continuous
  have h₁ : HasDerivAt (fun x => ∫ w in (0 : ℝ)..x, slowBase F i s w)
      (slowBase F i s y) y :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter volume (𝓝 y))
      hc.continuousAt
  have h₂ := slow_shift_dy hF hn i hs y
  have he : F.z P i s y =
      slowBase F i s y + (if i = 2 then P.α * dy F.u s y else 0) := by
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · simp [Flow.z, Flow.St, slowBase]
    · simp [Flow.z, slowBase]
    · simp [Flow.z, slowBase]
  rw [he, add_sub_assoc]
  exact h₁.add h₂

private lemma slow_prim_difference {P : FluidPar} {C T : ℝ} {F : Flow}
    {J n : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hn : Tame (Ioi (T - 1)) n) (i : Fin 5) (hi : 2 ≤ i)
    {s : ℝ} (hs : T ≤ s) (x y : ℝ) :
    (∫ w in x..y, F.z P i s w) =
      (slowPrim (slowBase F i) (slowShift P F i n) s y + n s y) -
      (slowPrim (slowBase F i) (slowShift P F i n) s x + n s x) := by
  let Q := slowPrim (slowBase F i) (slowShift P F i n)
  have hd : ∀ w ∈ uIcc x y,
      HasDerivAt (fun v => Q s v + n s v) (F.z P i s w) w := by
    intro w hw
    have h₁ := slow_prim_deriv hF hn i hi hs w
    have h₂ := ((slow_tame_slice hn hs).differentiable (by norm_num) w).hasDerivAt
    have h := h₁.add h₂
    change HasDerivAt (fun v => Q s v + n s v)
      (F.z P i s w - dy n s w + dy n s w) w at h
    rwa [sub_add_cancel] at h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((slow_component hF hs i hi).1.continuous.intervalIntegrable x y)

private lemma slow_residual_eq {P : FluidPar} {C T D : ℝ} {F : Flow}
    {J n m : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hn : Tame (Ioi (T - 1)) n) (hm : Tame (Ioi (T - 1)) m)
    (i : Fin 5) (hd : slowDiff P i = D) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    slowFlux P F i s y + dt (slowShift P F i n) s y -
        D * dy (slowBase F i) s y - dy (slowAux P F i m) s y =
      slowError F i s y - dt n s y - dy m s y + slowPressure P F i s y := by
  subst D
  have hnt := (slow_time_diff hn hs y).hasDerivAt
  by_cases hi : i = 2
  · subst i
    let G := fun s y => P.μ₁ * dy F.u s y + F.Ru s y
    have hg : Differentiable ℝ (G s) :=
      ((slow_tame_deriv hF.solves.tame_u hs).const_mul P.μ₁).add
        ((slow_tame_slice hF.solves.tame_Ru hs).differentiable (by norm_num))
    have haux : dy (slowAux P F 2 m) s y = dy m s y + P.α * dy G s y := by
      have hmy := ((slow_tame_slice hm hs).differentiable (by norm_num) y).hasDerivAt
      exact (hmy.add ((hg y).hasDerivAt.const_mul P.α)).deriv
    have hv : dt (slowShift P F 2 n) s y = P.α * dt F.u s y - dt n s y := by
      have hut := (slow_time_diff hF.solves.tame_u hs y).hasDerivAt
      exact ((hut.const_mul P.α).sub hnt).deriv
    have hu : dt F.u s y + dy F.p s y = dy G s y :=
      hF.solves.eq_u s (show T - 1 < s by linarith) y
    rw [haux, hv, ← hu]
    simp only [slowFlux, slowBase, slowDiff, slowError, slowPressure, if_true]
    rw [div_eq_mul_inv]
    ring
  · have hv : dt (slowShift P F i n) s y = -dt n s y := by
      unfold slowShift
      rw [if_neg hi]
      exact hnt.neg.deriv
    rw [hv]
    simp only [slowFlux, slowDiff, slowAux, slowPressure, if_neg hi]
    ring

private lemma slow_size_parts {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F J)
    {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    F.absU s y + J s y ≤ C ∧ |F.Ru s y| ≤ J s y ∧
      F.absDU 1 s y ≤ J s y ∧ F.J s y ≤ J s y := by
  have h₁ := hF.one_le.trans hs
  have h₀ : 0 < s := by linarith
  have hC₀ : 0 < C := by linarith
  have h := hF.size s hs y
  rw [Real.rpow_neg h₀.le, ← div_eq_mul_inv] at h
  have ht := h.trans (div_le_self hC₀.le (Real.one_le_rpow h₁ (by norm_num)))
  have hj := hF.J_le s hs y
  have ha : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
  have hb : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have hc : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have hr : |F.Ru s y| ≤ F.absDR 0 s y := by
    change |F.Ru s y| ≤ |F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y|
    linarith [abs_nonneg (F.R₁ s y), abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]
  unfold Flow.J
  exact ⟨ht, by linarith, by linarith, by linarith⟩

private lemma slow_source_cost {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F J)
    (t : ℝ) (i : Fin 5) :
    slowCost T t (fun s y => |slowSource F i s y|) ≤ ENNReal.ofReal (C * C) := by
  have hC₀ : 0 ≤ C := by linarith
  have ht : slowCost T t (fun s y => J s y ^ 2) ≤ ENNReal.ofReal C :=
    slow_J_total hF t
  apply le_trans _ (slow_cost_mul hC₀ ht)
  apply slow_cost_mono
  intro s hs y
  unfold slowSource
  split
  · obtain ⟨_, _, h₁, h₂⟩ := slow_size_parts hC hF hs.1 y
    have hJ : 0 ≤ F.J s y := by unfold Flow.J Flow.absDU Flow.absDR; positivity
    apply (hF.src_le s hs.1 y).trans
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ hJ (slow_J_nonneg hF hs.1 y)) hC₀
  · rw [abs_zero]
    positivity

private noncomputable def slowN (P : FluidPar) (C : ℝ) : ℝ :=
  C + P.α * (P.μ₁ + 1)

private lemma slow_shift_sizes {P : FluidPar} {C T : ℝ} {F : Flow}
    {J n m : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F J)
    (hn : Tame (Ioi (T - 1)) n) (i : Fin 5)
    {s : ℝ} (hs : T ≤ s) (y : ℝ)
    (hnm : |n s y| + |m s y| + |dy n s y| + |dy m s y| ≤ C * J s y) :
    |n s y| ≤ C ^ 2 ∧ |slowBase F i s y| ≤ C ∧
      |slowShift P F i n s y| ≤ slowN P C * C ∧
      |dy (slowShift P F i n) s y| ≤ slowN P C * J s y ∧
      |slowAux P F i m s y| ≤ slowN P C * J s y := by
  have hα := P.α_pos
  have hμ := P.μ₁_pos
  have hC₀ : 0 < C := by linarith
  have hj := slow_J_nonneg hF hs y
  have hbasic := slow_basic hC hF hs y
  have hjC := hbasic.2.2.1
  obtain ⟨hsize, hRu, _, _⟩ := slow_size_parts hC hF hs y
  have hU : |F.u s y| ≤ C ∧ |F.S s y| ≤ C ∧
      |F.w₁ s y| ≤ C ∧ |F.w₂ s y| ≤ C := by
    unfold Flow.absU at hsize
    have hp := abs_nonneg (F.p' s y)
    have hu := abs_nonneg (F.u s y)
    have hw₁ := abs_nonneg (F.w₁ s y)
    have hw₂ := abs_nonneg (F.w₂ s y)
    have hS := abs_nonneg (F.S s y)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hn₀ := abs_nonneg (n s y)
  have hm₀ := abs_nonneg (m s y)
  have hdn₀ := abs_nonneg (dy n s y)
  have hdm₀ := abs_nonneg (dy m s y)
  have hn₁ : |n s y| ≤ C * J s y := by linarith
  have hm₁ : |m s y| ≤ C * J s y := by linarith
  have hdn₁ : |dy n s y| ≤ C * J s y := by linarith
  have hn₂ : |n s y| ≤ C ^ 2 := by
    rw [pow_two]
    exact hn₁.trans (mul_le_mul_of_nonneg_left hjC hC₀.le)
  have hNC : C + P.α ≤ slowN P C := by
    unfold slowN
    nlinarith [mul_nonneg hα.le hμ.le]
  have hNC' : C ≤ slowN P C := by linarith
  refine ⟨hn₂, ?_, ?_, ?_, ?_⟩
  · unfold slowBase
    split
    · exact hU.2.1
    · split
      · exact hU.2.2.1
      · exact hU.2.2.2
  · unfold slowShift
    split
    · apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_pos hα]
      have h₁ := mul_le_mul_of_nonneg_left hU.1 hα.le
      have h₂ := mul_le_mul_of_nonneg_right hNC hC₀.le
      nlinarith only [h₁, h₂, hn₂]
    · rw [abs_neg]
      exact hn₂.trans (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hNC' hC₀.le)
  · have hd : dy (slowShift P F i n) s y =
        (if i = 2 then P.α * dy F.u s y else 0) - dy n s y :=
      (slow_shift_dy hF hn i hs y).deriv
    rw [hd]
    apply (abs_sub _ _).trans
    split
    · rw [abs_mul, abs_of_pos hα]
      have h₁ := mul_le_mul_of_nonneg_left hbasic.2.2.2.1 hα.le
      have h₂ := mul_le_mul_of_nonneg_right hNC hj
      nlinarith only [h₁, h₂, hdn₁]
    · rw [abs_zero, zero_add]
      exact hdn₁.trans (mul_le_mul_of_nonneg_right hNC' hj)
  · unfold slowAux
    split
    · apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos hα]
      have h₁ : |P.μ₁ * dy F.u s y + F.Ru s y| ≤ (P.μ₁ + 1) * J s y := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_pos hμ]
        nlinarith only [mul_le_mul_of_nonneg_left hbasic.2.2.2.1 hμ.le, hRu]
      unfold slowN
      nlinarith only [hm₁, mul_le_mul_of_nonneg_left h₁ hα.le]
    · exact hm₁.trans (mul_le_mul_of_nonneg_right hNC' hj)

private noncomputable def slowMean (v a : ℝ) (Q : ℝ → ℝ) : ℝ :=
  ∫ y, slowG v a y * Q y

private lemma slow_mean_bound {v a c k M : ℝ} (hv : 0 < v)
    (hk : 0 ≤ k) (hM : 0 ≤ M) (Q : ℝ → ℝ) (hc : Continuous Q)
    (hb : ∀ y, |Q y - c| ≤ k + M * |y - a|) :
    |slowMean v a Q - c| ≤ k + M * (1 + 16 * v) := by
  let g := slowG v a
  let W := fun y => deriv g y ^ 2 / g y
  let R := fun y => g y * (Q y - c)
  have hg : ∀ y, 0 < g y := slowG_pos hv a
  obtain ⟨hgi, hgm⟩ := slowG_mass hv a
  obtain ⟨hwi, hwm⟩ := slowG_fisher hv a
  change Integrable g volume at hgi
  change (∫ y, g y) = 1 at hgm
  change Integrable W volume at hwi
  change (∫ y, W y) ≤ 4 / v at hwm
  have hpoint : ∀ y, g y * |y - a| ≤ g y + 4 * v ^ 2 * W y := by
    intro y
    have hg₀ := hg y
    have he : 4 * v ^ 2 * W y = g y * (y - a) ^ 2 := by
      unfold W
      have hd : deriv g y = -(y - a) / (2 * v) * g y :=
        (slowG_deriv hv a y).deriv
      rw [hd]
      field_simp
      <;> ring
    rw [he]
    have h : |y - a| ≤ 1 + (y - a) ^ 2 := by
      nlinarith [sq_nonneg (|y - a| - 1), sq_abs (y - a), sq_nonneg (y - a)]
    nlinarith only [mul_le_mul_of_nonneg_left h hg₀.le]
  have hbound : ∀ y, ‖R y‖ ≤ (k + M) * g y + (M * (4 * v ^ 2)) * W y := by
    intro y
    unfold R
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg y)]
    have h₁ := mul_le_mul_of_nonneg_left (hb y) (hg y).le
    have h₂ := mul_le_mul_of_nonneg_left (hpoint y) hM
    nlinarith only [h₁, h₂]
  have hr : Integrable R volume := by
    apply ((hgi.const_mul (k + M)).add (hwi.const_mul (M * (4 * v ^ 2)))).mono'
    · exact hgi.aestronglyMeasurable.mul
        (hc.sub continuous_const).aestronglyMeasurable
    · exact ae_of_all _ hbound
  have he : slowMean v a Q - c = ∫ y, R y := by
    have hq : (fun y => g y * Q y) = fun y => R y + g y * c := by
      funext y
      unfold R
      ring
    change (∫ y, g y * Q y) - c = _
    rw [hq, integral_add hr (hgi.mul_const c), integral_mul_const, hgm]
    ring
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, ‖R y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (k + M) * g y + (M * (4 * v ^ 2)) * W y :=
      integral_mono hr.norm
        ((hgi.const_mul _).add (hwi.const_mul _)) hbound
    _ = (k + M) + M * (4 * v ^ 2) * (∫ y, W y) := by
      rw [integral_add (hgi.const_mul _) (hwi.const_mul _),
        integral_const_mul, integral_const_mul, hgm, mul_one]
    _ ≤ (k + M) + M * (4 * v ^ 2) * (4 / v) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hwm (by positivity))
    _ = _ := by field_simp <;> ring

private lemma slow_mean_oscillation {v K : ℝ} (hv : 0 < v) (hK : 0 ≤ K)
    (Q : ℝ → ℝ) (hc : Continuous Q) (hb : ∀ x y, |Q y - Q x| ≤ K)
    (a b : ℝ) :
    |slowMean v b Q - slowMean v a Q| ≤ K := by
  have h₁ : ∀ y, |Q y - slowMean v a Q| ≤ K := by
    intro y
    rw [abs_sub_comm]
    simpa using slow_mean_bound (a := a) (c := Q y) hv hK
      (le_refl (0 : ℝ)) Q hc (fun x => by simpa using hb y x)
  simpa using slow_mean_bound (a := b) (c := slowMean v a Q) hv hK
    (le_refl (0 : ℝ)) Q hc (fun y => by simpa using h₁ y)

private lemma slow_mean_terminal {M : ℝ} (hM : 0 ≤ M)
    (Q : ℝ → ℝ) (hd : Differentiable ℝ Q)
    (hb : ∀ y, |deriv Q y| ≤ M) (a : ℝ) :
    |slowMean 1 a Q - Q a| ≤ 17 * M := by
  have hl : ∀ y, |Q y - Q a| ≤ 0 + M * |y - a| := by
    intro y
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) (fun x _ => by simpa only [Real.norm_eq_abs] using hb x)
      (mem_univ a) (mem_univ y)
    simpa only [Real.norm_eq_abs, zero_add] using h
  have h := slow_mean_bound (a := a) (c := Q a) zero_lt_one
    (le_refl (0 : ℝ)) hM Q hd.continuous hl
  linarith

private def SlowRegular (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s > T - 1, ∀ y, ContDiffAt ℝ 1 (Function.uncurry f) (s, y)

private lemma slow_tame_regular {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) : SlowRegular T f := by
  intro s hs y
  have hmem : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    ⟨show T - 1 < s by linarith, mem_univ _⟩
  exact (hf.1.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).of_le
    (by norm_num)

private lemma slow_tame_regular_dy {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) : SlowRegular T (dy f) := by
  let S := Ioi (T - 1) ×ˢ (univ : Set ℝ)
  have hop : IsOpen S := isOpen_Ioi.prod isOpen_univ
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry f)) S :=
    hf.1.fderiv_of_isOpen hop (by norm_num)
  have hc : ContDiffOn ℝ 1
      (fun p => fderiv ℝ (Function.uncurry f) p (0, 1)) S :=
    hd.clm_apply contDiffOn_const
  have he : EqOn (Function.uncurry (dy f))
      (fun p => fderiv ℝ (Function.uncurry f) p (0, 1)) S := by
    intro p hp
    have h := (hf.1.contDiffAt (hop.mem_nhds hp)).differentiableAt (by norm_num)
    have hg : HasDerivAt (fun x : ℝ => (p.1, x)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact (h.hasFDerivAt.comp_hasDerivAt p.2 hg).deriv
  intro s hs y
  exact (hc.congr he).contDiffAt (hop.mem_nhds
    (show (s, y) ∈ S from ⟨show T - 1 < s by linarith, mem_univ _⟩))

private lemma slow_data_regular {P : FluidPar} {C T : ℝ} {F : Flow}
    {J n m : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hn : Tame (Ioi (T - 1)) n) (hm : Tame (Ioi (T - 1)) m)
    (i : Fin 5) :
    SlowRegular T (slowBase F i) ∧ SlowRegular T (slowShift P F i n) ∧
      SlowRegular T (slowFlux P F i) ∧ SlowRegular T (slowAux P F i m) ∧
      SlowRegular T (slowSource F i) := by
  have hb := slow_base_tame hF i
  refine ⟨slow_tame_regular hb, ?_, ?_, ?_, ?_⟩
  · intro s hs y
    have hu := slow_tame_regular hF.solves.tame_u s hs y
    have hn' := slow_tame_regular hn s hs y
    unfold slowShift
    split
    · exact (contDiffAt_const.mul hu).sub hn'
    · exact hn'.neg
  · intro s hs y
    have hp' := slow_tame_regular hF.solves.tame_p s hs y
    have hp : ContDiffAt ℝ 1 (Function.uncurry F.p) (s, y) := by
      have he : Function.uncurry F.p =
          fun p => Function.uncurry F.p' p + (1 : ℝ) := by
        funext p
        simp [Function.uncurry, Flow.p']
      rw [he]
      exact hp'.add contDiffAt_const
    have hdp : ContDiffAt ℝ 1 (Function.uncurry (dy F.p)) (s, y) := by
      have he : dy F.p = dy F.p' := by
        funext x z
        change deriv (F.p x) z = deriv (fun w => F.p x w - 1) z
        rw [deriv_sub_const]
      rw [he]
      exact slow_tame_regular_dy hF.solves.tame_p s hs y
    have hp₀ := hF.solves.p_pos s (show T - 1 < s by linarith) y
    have hr : SlowRegular T (slowError F i) := by
      unfold slowError
      split
      · exact slow_tame_regular hF.solves.tame_RS
      · split
        · exact slow_tame_regular hF.solves.tame_R₁
        · exact slow_tame_regular hF.solves.tame_R₂
    unfold slowFlux
    split
    · have hS := slow_tame_regular_dy hF.solves.tame_S s hs y
      have hRS := slow_tame_regular hF.solves.tame_RS s hs y
      exact (contDiffAt_const.mul (hS.add (hdp.div hp hp₀.ne'))).add hRS
    · exact (contDiffAt_const.mul (slow_tame_regular_dy hb s hs y)).add (hr s hs y)
  · intro s hs y
    have hm' := slow_tame_regular hm s hs y
    have hu := slow_tame_regular_dy hF.solves.tame_u s hs y
    have hr := slow_tame_regular hF.solves.tame_Ru s hs y
    unfold slowAux
    split
    · exact hm'.add (contDiffAt_const.mul ((contDiffAt_const.mul hu).add hr))
    · exact hm'
  · unfold slowSource
    split
    · exact slow_tame_regular hF.solves.tame_src
    · intro s hs y
      exact contDiffAt_const

/-- The mean of `∫₀ʸ U + V` changes from `T` to `t` by a constant that does not depend on the center, up to `R + G + S`. -/
private lemma slow_heat_balance {D T t M R G S : ℝ}
    (hD : 0 < D) (htt : T < t) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hG : 0 ≤ G) (hS : 0 ≤ S)
    (U V f b q : ℝ → ℝ → ℝ)
    (hU : SlowRegular T U) (hV : SlowRegular T V)
    (hf : SlowRegular T f) (hb : SlowRegular T b) (hq : SlowRegular T q)
    (heq : ∀ s ≥ T, ∀ y, dt U s y = dy f s y + q s y)
    (hsize : ∀ s ∈ Icc T t, ∀ y,
      |U s y| ≤ M ∧ |V s y| ≤ M ∧ |b s y| ≤ M)
    (hsrc : slowCost T t (fun s y => |q s y|) ≤ ENNReal.ofReal S)
    (hres : ∀ a, slowCost T t (fun s y => slowP D t a s y *
      |f s y + dt V s y - D * dy U s y - dy b s y|) ≤ ENNReal.ofReal R)
    (hflux : ∀ a, slowCost T t (fun s y => |dy (slowP D t a) s y| *
      |b s y - D * dy V s y|) ≤ ENNReal.ofReal G) :
    ∃ c : ℝ, ∀ a,
      |slowMean 1 a (slowPrim U V t) -
        slowMean (slowV D t T) a (slowPrim U V T) - c| ≤ R + G + S := by
  refine ⟨-∫ σ in T..t, f (max T σ) 0, fun a => ?_⟩
  have hback := slow_back (T := T) (t := t) hD a
  obtain ⟨B, hB⟩ := hback.decay
  have hreg : ∀ g, SlowRegular T g → SlowReg T g :=
    fun g hg p hp => (hg p.1 hp.1 p.2).contDiffWithinAt
  have hB₀ : 0 ≤ B := by
    have h₁ := hB T (left_mem_Icc.2 htt.le) 0
    have h₂ := hback.pos T (left_mem_Icc.2 htt.le) 0
    rw [abs_zero, neg_zero, Real.exp_zero, mul_one] at h₁
    linarith [abs_nonneg (dy (slowP D t a) T 0), abs_nonneg ((dy^[2] (slowP D t a)) T 0)]
  have cψ : ContinuousOn (Function.uncurry (slowP D t a)) (Icc T t ×ˢ univ) :=
    hback.smooth.continuousOn
  have cv : ContinuousOn (fun p : ℝ × ℝ => slowV D t p.1) (Icc T t ×ˢ univ) := by
    unfold slowV
    fun_prop
  have hv : ∀ p ∈ Icc T t ×ˢ (univ : Set ℝ), 0 < slowV D t p.1 :=
    fun p hp => slowV_pos hD hp.1.2
  have cψ₁ : ContinuousOn (Function.uncurry (dy (slowP D t a))) (Icc T t ×ˢ univ) := by
    have h : ContinuousOn (fun p : ℝ × ℝ => -(p.2 - a) / (2 * slowV D t p.1) *
        slowP D t a p.1 p.2) (Icc T t ×ˢ univ) := by
      refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (continuousOn_const.mul cv) ?_) cψ
      intro p hp
      have := hv p hp
      positivity
    exact h.congr (fun p hp => slowP_dy hD hp.1.2 a p.2)
  have cψ₂ : ContinuousOn (Function.uncurry (dy^[2] (slowP D t a))) (Icc T t ×ˢ univ) := by
    have h : ContinuousOn (fun p : ℝ × ℝ => ((p.2 - a) ^ 2 / (4 * slowV D t p.1 ^ 2) -
        1 / (2 * slowV D t p.1)) * slowP D t a p.1 p.2) (Icc T t ×ˢ univ) := by
      refine ContinuousOn.mul (ContinuousOn.sub
        (ContinuousOn.div (by fun_prop) (continuousOn_const.mul (cv.pow 2)) ?_)
        (ContinuousOn.div (by fun_prop) (continuousOn_const.mul cv) ?_)) cψ
      · intro p hp
        have := hv p hp
        positivity
      · intro p hp
        have := hv p hp
        positivity
    exact h.congr (fun p hp => slowP_dy₂ hD hp.1.2 a p.2)
  have dψ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun s => slowP D t a s y)
      (-D * (dy^[2] (slowP D t a)) s y) s := by
    intro s hs y
    have hd : DifferentiableAt ℝ (fun s => slowP D t a s y) s := by
      have hv₀ := slowV_pos hD hs.2
      change DifferentiableAt ℝ (fun s => slowG (slowV D t s) a y) s
      unfold slowG slowV
      unfold slowV at hv₀
      fun_prop (disch := positivity)
    have h := hd.hasDerivAt
    have he : deriv (fun s => slowP D t a s y) s = -D * (dy^[2] (slowP D t a)) s y := by
      rw [slowP_dy₂ hD hs.2]
      exact slowP_dt hD hs.2 a y
    rwa [he] at h
  have dψ₁ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (slowP D t a s) (dy (slowP D t a) s y) y := by
    intro s hs y
    rw [slowP_dy hD hs.2]
    exact slowG_deriv (slowV_pos hD hs.2) a y
  have dψ₂ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (dy (slowP D t a) s)
      ((dy^[2] (slowP D t a)) s y) y := by
    intro s hs y
    rw [slowP_dy₂ hD hs.2]
    exact slowG_deriv₂ (slowV_pos hD hs.2) a y
  have hdec : ∀ s ∈ Icc T t, ∀ y,
      |slowP D t a s y| + |dy (slowP D t a) s y| ≤ B * Real.exp (-|y|) := by
    intro s hs y
    have h₁ := hB s hs y
    have h₂ := abs_nonneg ((dy^[2] (slowP D t a)) s y)
    have h₃ := abs_of_pos (hback.pos s hs y)
    linarith
  have h := slowprim_balance hD htt.le hM hR hG hS hB₀ (hreg U hU) (hreg V hV) (hreg f hf)
    (hreg b hb) (hreg q hq) heq hsize cψ cψ₁ cψ₂ dψ dψ₁ dψ₂
    (fun s hs y => (hback.pos s hs y).le) hback.mass
    hdec hsrc (hres a) (hflux a)
  have hV₁ : slowMean 1 a (slowPrim U V t) = slowMean (slowV D t t) a (slowPrim U V t) := by
    rw [show slowV D t t = 1 by simp [slowV]]
  rw [sub_neg_eq_add, hV₁]
  exact h

private lemma slow_endpoint_bound {P : FluidPar} {C T t D K E : ℝ} {F : Flow}
    {J n : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hD : 0 < D)
    (hK : 1 ≤ K) (hF : LateFlow P C T F J) (htt : T < t)
    (hn : Tame (Ioi (T - 1)) n) (i : Fin 5) (hi : 2 ≤ i)
    (hinit : ∀ x y, |∫ w in x..y, F.z P i T w| ≤ K)
    (hnb : ∀ s ≥ T, ∀ y, |n s y| ≤ C ^ 2 ∧ |dy n s y| ≤ C ^ 2)
    (hbalance : ∃ c : ℝ, ∀ a,
      |slowMean 1 a (slowPrim (slowBase F i) (slowShift P F i n) t) -
        slowMean (slowV D t T) a (slowPrim (slowBase F i) (slowShift P F i n) T) -
        c| ≤ E) :
    ∀ x y, |∫ w in x..y, F.z P i t w| ≤
      K + 4 * C ^ 2 + 34 * ((1 + P.α) * C + C ^ 2) + 2 * E := by
  let Q := slowPrim (slowBase F i) (slowShift P F i n)
  let M := (1 + P.α) * C + C ^ 2
  have hα := P.α_pos
  have hC₀ : 0 < C := by linarith
  have hM : 0 ≤ M := by unfold M; positivity
  have hd : ∀ s ≥ T, Differentiable ℝ (Q s) := by
    intro s hs y
    exact (slow_prim_deriv hF hn i hi hs y).differentiableAt
  have hTosc : ∀ x y, |Q T y - Q T x| ≤ K + 2 * C ^ 2 := by
    intro x y
    have h := hinit x y
    rw [slow_prim_difference hF hn i hi le_rfl x y] at h
    change |(Q T y + n T y) - (Q T x + n T x)| ≤ K at h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hnb T le_rfl x).1
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hnb T le_rfl y).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htder : ∀ y, |deriv (Q t) y| ≤ M := by
    intro y
    have he : deriv (Q t) y = F.z P i t y - dy n t y :=
      (slow_prim_deriv hF hn i hi htt.le y).deriv
    rw [he]
    apply (abs_sub _ _).trans
    have hz := ((slow_component hF htt.le i hi).2 y).1
    have hs := (slow_size_parts hC hF htt.le y).1
    exact add_le_add (hz.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
      (hnb t htt.le y).2
  obtain ⟨c, hc⟩ := hbalance
  intro x y
  let A := fun a => slowMean 1 a (Q t)
  let B := fun a => slowMean (slowV D t T) a (Q T)
  have hB : |B y - B x| ≤ K + 2 * C ^ 2 :=
    slow_mean_oscillation (slowV_pos hD htt.le) (by positivity)
      (Q T) (hd T le_rfl).continuous hTosc x y
  have hAx : |A x - Q t x| ≤ 17 * M :=
    slow_mean_terminal hM (Q t) (hd t htt.le) htder x
  have hAy : |A y - Q t y| ≤ 17 * M :=
    slow_mean_terminal hM (Q t) (hd t htt.le) htder y
  have hcx : |A x - B x - c| ≤ E := hc x
  have hcy : |A y - B y - c| ≤ E := hc y
  have hnx := (hnb t htt.le x).1
  have hny := (hnb t htt.le y).1
  rw [slow_prim_difference hF hn i hi htt.le x y]
  change |(Q t y + n t y) - (Q t x + n t x)| ≤ K + 4 * C ^ 2 + 34 * M + 2 * E
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hB
  obtain ⟨hax₁, hax₂⟩ := abs_le.mp hAx
  obtain ⟨hay₁, hay₂⟩ := abs_le.mp hAy
  obtain ⟨hcx₁, hcx₂⟩ := abs_le.mp hcx
  obtain ⟨hcy₁, hcy₂⟩ := abs_le.mp hcy
  obtain ⟨hnx₁, hnx₂⟩ := abs_le.mp hnx
  obtain ⟨hny₁, hny₂⟩ := abs_le.mp hny
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma slow_corrected_test (P : FluidPar) {C L D A : ℝ} (hC : 1 ≤ C)
    (hL : 1 ≤ L) (hD : 0 < D) (hA : 0 ≤ A) :
    ∃ B ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ H ≥ (0 : ℝ),
    ∀ (T t : ℝ) (F : Flow) (J : ℝ → ℝ → ℝ), LateFlow P C T F J → T < t →
      (∀ a, SlowControl P C T t L H F J (slowP D t a)) →
      ∀ i : Fin 5, 2 ≤ i → slowDiff P i = D →
      (∀ x y, |∫ w in x..y, F.z P i T w| ≤ K₁) →
      ∀ n m ζ₁ ζ₂ : ℝ → ℝ → ℝ,
      Tame (Ioi (T - 1)) n → Tame (Ioi (T - 1)) m →
      Measurable (Function.uncurry ζ₁) → Measurable (Function.uncurry ζ₂) →
      (∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y ∧
        |n s y| + |m s y| + |dy n s y| + |dy m s y| ≤ C * J s y ∧
        |slowError F i s y - dt n s y - dy m s y + slowPressure P F i s y| ≤
          A * slowMajor P F J s y + ζ₁ s y + ζ₂ s y) →
      (∀ a, (∫⁻ s in Icc T t, ∫⁻ y,
        ENNReal.ofReal (slowP D t a s y * (ζ₁ s y + ζ₂ s y))) ≤ ENNReal.ofReal L) →
      ∀ x y, |∫ w in x..y, F.z P i t w| ≤ K₁ + B * (1 + H) := by
  let N := slowN P C
  let M := (1 + P.α) * C + C ^ 2
  let G := (N + D * N) * L
  let B := 1 + 4 * C ^ 2 + 34 * M + 2 * (L + A * (2 * L + 3) + G + C * C)
  have hα := P.α_pos
  have hμ := P.μ₁_pos
  have hC₀ : 0 < C := by linarith
  have hL₀ : 0 < L := by linarith
  have hN : 0 < N := by unfold N slowN; positivity
  have hM : 0 < M := by unfold M; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hB : 1 ≤ B := by
    unfold B
    linarith [sq_nonneg C, mul_nonneg hA (show 0 ≤ 2 * L + 3 by positivity),
      mul_self_nonneg C]
  refine ⟨B, hB, ?_⟩
  intro K₁ hK₁ H hH T t F J hF htt hcontrol i hi hdiff hinit
    n m ζ₁ ζ₂ hn hm hm₁ hm₂ hp hz
  let R := L + A * (2 * L + 3 * H)
  have hR : 0 ≤ R := by unfold R; positivity
  have hparts : ∀ s ≥ T, ∀ y,
      |n s y| ≤ C ^ 2 ∧ |slowBase F i s y| ≤ C ∧
      |slowShift P F i n s y| ≤ N * C ∧
      |dy (slowShift P F i n) s y| ≤ N * J s y ∧
      |slowAux P F i m s y| ≤ N * J s y := by
    intro s hs y
    exact slow_shift_sizes hC hF hn i hs y (hp s hs y).2.2.1
  have hnb : ∀ s ≥ T, ∀ y, |n s y| ≤ C ^ 2 ∧ |dy n s y| ≤ C ^ 2 := by
    intro s hs y
    refine ⟨(hparts s hs y).1, ?_⟩
    have h₁ := (hp s hs y).2.2.1
    have h₂ := mul_le_mul_of_nonneg_left (slow_basic hC hF hs y).2.2.1 hC₀.le
    nlinarith only [h₁, h₂, abs_nonneg (n s y), abs_nonneg (m s y),
      abs_nonneg (dy m s y)]
  have hsize : ∀ s ∈ Icc T t, ∀ y,
      |slowBase F i s y| ≤ C + N * C ∧
      |slowShift P F i n s y| ≤ C + N * C ∧
      |slowAux P F i m s y| ≤ C + N * C := by
    intro s hs y
    obtain ⟨_, hu, hv, _, hb⟩ := hparts s hs.1 y
    have hj := (slow_basic hC hF hs.1 y).2.2.1
    exact ⟨hu.trans (le_add_of_nonneg_right (by positivity)),
      hv.trans (le_add_of_nonneg_left hC₀.le),
      (hb.trans (mul_le_mul_of_nonneg_left hj hN.le)).trans
        (le_add_of_nonneg_left hC₀.le)⟩
  have hres : ∀ a, slowCost T t (fun s y => slowP D t a s y *
      |slowFlux P F i s y + dt (slowShift P F i n) s y -
        D * dy (slowBase F i) s y - dy (slowAux P F i m) s y|) ≤
        ENNReal.ofReal R := by
    intro a
    refine slow_remainder_cost (R := fun s y => slowFlux P F i s y + dt (slowShift P F i n) s y -
        D * dy (slowBase F i) s y - dy (slowAux P F i m) s y) hL hH hD hA hF (hcontrol a) hm₁ hm₂ (hz a) ?_
    intro s hs y
    beta_reduce
    rw [slow_residual_eq hF hn hm i hdiff hs y]
    exact (hp s hs y).2.2.2
  have hflux : ∀ a, slowCost T t (fun s y => |dy (slowP D t a) s y| *
      |slowAux P F i m s y - D * dy (slowShift P F i n) s y|) ≤
        ENNReal.ofReal G := by
    intro a
    have hc : slowCost T t (fun s y => |dy (slowP D t a) s y| * J s y) ≤
        ENNReal.ofReal L := (hcontrol a).1
    apply le_trans _ (slow_cost_mul (show 0 ≤ N + D * N by positivity) hc)
    apply slow_cost_mono
    intro s hs y
    obtain ⟨_, _, _, hv, hb⟩ := hparts s hs.1 y
    have hh : |slowAux P F i m s y - D * dy (slowShift P F i n) s y| ≤
        (N + D * N) * J s y := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_pos hD]
      nlinarith only [hb, mul_le_mul_of_nonneg_left hv hD.le]
    calc
      _ ≤ |dy (slowP D t a) s y| * ((N + D * N) * J s y) :=
        mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨hu, hv, hf, hb, hq⟩ := slow_data_regular hF hn hm i
  have heq : ∀ s ≥ T, ∀ y,
      dt (slowBase F i) s y = dy (slowFlux P F i) s y + slowSource F i s y :=
    fun s hs y => slow_base_eq hF i hs y
  have hbalance := slow_heat_balance hD htt
    (show 0 ≤ C + N * C by positivity) hR hG (show 0 ≤ C * C by positivity)
    (slowBase F i) (slowShift P F i n) (slowFlux P F i)
    (slowAux P F i m) (slowSource F i) hu hv hf hb hq heq hsize
    (slow_source_cost hC hF t i) hres hflux
  intro x y
  have hend := slow_endpoint_bound hC hD hK₁ hF htt hn i hi hinit hnb hbalance x y
  have hcoef : 6 * A ≤ B := by
    unfold B
    nlinarith only [sq_nonneg C, hM, hL₀, hG, mul_self_nonneg C,
      mul_nonneg hA hL₀.le]
  have hmul := mul_le_mul_of_nonneg_right hcoef hH
  have hconst : 4 * C ^ 2 + 34 * M + 2 * (L + A * (2 * L) + G + C * C) ≤ B := by
    unfold B
    linarith only [hA]
  change |∫ w in x..y, F.z P i t w| ≤
    K₁ + 4 * C ^ 2 + 34 * M + 2 * (R + G + C * C) at hend
  unfold R at hend
  nlinarith only [hend, hmul, hconst]

/-- The growth of a primitive is at most the bound of the weighted products. -/
private lemma slow_duality (P : FluidPar) {C L D : ℝ} (hC : 1 ≤ C)
    (hL : 1 ≤ L) (hD : 0 < D) :
    ∃ B ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ H ≥ (0 : ℝ),
    ∀ (T t : ℝ) (F : Flow) (J : ℝ → ℝ → ℝ), LateFlow P C T F J → T < t →
      (∀ a, SlowControl P C T t L H F J (slowP D t a)) →
      ∀ i : Fin 5, 2 ≤ i → slowDiff P i = D →
      (∀ x y, |∫ w in x..y, F.z P i T w| ≤ K₁) →
      ∀ x y, |∫ w in x..y, F.z P i t w| ≤ K₁ + B * (1 + H) := by
  obtain ⟨A, hA, hinv⟩ := slow_pressure_inv P hC
  obtain ⟨M, hM, hsound⟩ := slow_pressure_sound P hC hA
  have hC₀ : 0 < C := by linarith
  have hA₀ : 0 < A := by linarith
  have hM₀ : 0 < M := by linarith
  have hα := P.α_pos
  let Q := C * (M + 2 + P.α) + P.α * A * M
  have hQ : 0 ≤ Q := by unfold Q; positivity
  obtain ⟨B, hB, htest⟩ := slow_corrected_test P hC hL hD hQ
  refine ⟨B, hB, ?_⟩
  intro K₁ hK₁ H hH T t F J hF htt hcontrol i hi hdiff hinit
  obtain ⟨n, m, ζ₁, ζ₂, hn, hm, hm₁, hm₂, hp, hi₁, hi₂⟩ := slow_errorForm hF i
  refine htest K₁ hK₁ H hH T t F J hF htt hcontrol i hi hdiff hinit
    n m ζ₁ ζ₂ hn hm hm₁ hm₂ ?_ ?_
  · intro s hs y
    obtain ⟨hz₁, hz₂, hnm, herr⟩ := hp s hs y
    refine ⟨hz₁, hz₂, hnm, ?_⟩
    have hp₀ := hF.solves.p_pos s (show T - 1 < s by linarith) y
    have ha := hinv T F J hF s hs y
    have hsp : |F.p s y - 1| ≤ M * (|F.rp P s y| + |F.rm P s y|) :=
      hsound (F.p s y) (F.u s y) hp₀ (slow_basic hC hF hs y).1 ha
    have hmajor := slow_major_point hC hA hM hF hs y ha hsp i
    apply (abs_add_le _ _).trans
    unfold Q
    linarith only [herr, hmajor]
  · intro a
    exact (hcontrol a).2.2.2.1 ζ₁ ζ₂ hm₁ hm₂
      (fun s hs y => ⟨(hp s hs y).1, (hp s hs y).2.1⟩) hi₁ hi₂

private lemma slow_final_algebra {K₁ K T B M X : ℝ} (hK₁ : 1 ≤ K₁)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hX : X ≤ K₁ + M * (1 + B * T ^ (-(1 / 16) : ℝ) * K)) :
    X ≤ (1 + M * B) * (K₁ + K ^ (3 / 4 : ℝ) + T ^ (-(1 / 16) : ℝ) * K) := by
  have hK₀ : 0 < K := by linarith
  have hT₀ : 0 < T := by linarith
  have hM₀ : 0 < M := by linarith
  have hB₀ : 0 < B := by linarith
  have hp : 0 ≤ K ^ (3 / 4 : ℝ) := by positivity
  have hq : 0 ≤ T ^ (-(1 / 16) : ℝ) * K := by positivity
  have hr : M ≤ M * B * K₁ := by
    calc
      _ ≤ M * B := le_mul_of_one_le_right hM₀.le hB
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hK₁
  have hs : 0 ≤ M * B * K ^ (3 / 4 : ℝ) := by positivity
  nlinarith only [hX, hp, hq, hr, hs]

private lemma slow_for_diffusion (P : FluidPar) {C D : ℝ} (hC : 1 ≤ C) (hD : 0 < D) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ),
    ∀ (T t : ℝ) (F : Flow) (J : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F J →
      T < t → (∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      ∀ i : Fin 5, 2 ≤ i → slowDiff P i = D → ∀ y₁ y₂,
        |∫ y in y₁..y₂, F.z P i t y| ≤
          C' * (K₁ + K ^ (3 / 4 : ℝ) + T ^ (-(1 / 16) : ℝ) * K) := by
  obtain ⟨T₀, hT₀, L, hL, B, hB, hcontrol⟩ := slow_controls P hC hD
  obtain ⟨M, hM, hdual⟩ := slow_duality P hC hL hD
  have hM₀ : 0 < M := by linarith
  have hB₀ : 0 < B := by linarith
  refine ⟨T₀, hT₀, 1 + M * B, le_add_of_nonneg_right (by positivity), ?_⟩
  intro K₁ hK₁ K hK T t F J hT hF htt hinit hprim i hi hdiff y₁ y₂
  have hT₁ := hF.one_le
  have hT₀' : 0 < T := by linarith
  have hK₀ : 0 < K := by linarith
  have hH : 0 ≤ B * T ^ (-(1 / 16) : ℝ) * K := by positivity
  have hc := hcontrol K hK T t F J hT hF htt hprim
  have hx := hdual K₁ hK₁ _ hH T t F J hF htt hc i hi hdiff (hinit i) y₁ y₂
  exact slow_final_algebra hK₁ hK hT₁ hB hM hx

/-- The primitives of the entropy and of the shear flow (the second part of the proof of Proposition 6.7). -/
theorem primitive_slow (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) : ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ),
    ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → T ≤ t → (∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        ∀ i : Fin 5, 2 ≤ i → ∀ y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ C' * (K₁ + K ^ (3 / 4 : ℝ) + T ^ (-(1 / 16) : ℝ) * K) := by
  obtain ⟨T₁, hT₁, C₁, hC₁, h₁⟩ := slow_for_diffusion P hC P.α_pos
  obtain ⟨T₂, hT₂, C₂, hC₂, h₂⟩ := slow_for_diffusion P hC P.μ₂_pos
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), max C₁ C₂,
    hC₁.trans (le_max_left _ _), ?_⟩
  intro K₁ hK₁ K hK T t F Jst hT hF htt hinit hprim i hi y₁ y₂
  have hT₀ : 0 < T := lt_of_lt_of_le zero_lt_one hF.one_le
  have hK₀ : 0 < K := by linarith
  have hK₁₀ : 0 < K₁ := by linarith
  have hR : 0 ≤ K₁ + K ^ (3 / 4 : ℝ) + T ^ (-(1 / 16) : ℝ) * K := by positivity
  rcases htt.eq_or_lt with he | hlt
  · subst t
    calc
      _ ≤ K₁ := hinit i y₁ y₂
      _ ≤ K₁ + K ^ (3 / 4 : ℝ) + T ^ (-(1 / 16) : ℝ) * K := by
        exact (le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := le_mul_of_one_le_left hR (hC₁.trans (le_max_left _ _))
  · by_cases he : i = 2
    · have hd : slowDiff P i = P.α := by simp [slowDiff, he]
      exact (h₁ K₁ hK₁ K hK T t F Jst ((le_max_left _ _).trans hT) hF hlt
        hinit hprim i hi hd y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
    · have hd : slowDiff P i = P.μ₂ := by simp [slowDiff, he]
      exact (h₂ K₁ hK₁ K hK T t F Jst ((le_max_right _ _).trans hT) hF hlt
        hinit hprim i hi hd y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)

end DiffusionWaves
