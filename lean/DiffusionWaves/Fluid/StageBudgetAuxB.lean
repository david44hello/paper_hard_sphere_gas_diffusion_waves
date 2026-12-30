-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageBudgetAux

public import DiffusionWaves.Fluid.Meetings

public import DiffusionWaves.Fluid.Supremum

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

/-! ### The remainders of the small terms, one point -/

section point

variable {n s ρ D C S : ℝ}

lemma young_s {x y : ℝ} (hs : 0 < s) : x * y ≤ (s * x ^ 2 + y ^ 2 / s) / 2 := by
  have h : 0 ≤ (s * x - y) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  have h1 : (s * x - y) ^ 2 / s = s * x ^ 2 - 2 * (x * y) + y ^ 2 / s := by field_simp; ring
  linarith

lemma div_bound {x : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hS : s ≤ S) : x ≤ S * (x / s) := by
  have h : x = s * (x / s) := by field_simp
  calc x = s * (x / s) := h
    _ ≤ S * (x / s) := mul_le_mul_of_nonneg_right hS (div_nonneg hx hs.le)

lemma rem_a (hn : 0 < n) (hn1 : n ≤ 1) (hs : 0 < s) (hS : s ≤ S) (hS1 : 1 ≤ S) (hC : 1 ≤ C) {U U₂ R src : ℝ} (hU : 0 ≤ U)
    (hU₂ : 0 ≤ U₂) (hR : 0 ≤ R) (hsrc : |src| ≤ C * (U * (U + R))) :
    |(n ^ 19 * U * (U + R) + n ^ 18 * U * R + n ^ 18 * U₂ * (U + R) + n ^ 19 * (|src|) : ℝ)| ≤
      n ^ 18 * (3 * C * S * (n * U ^ 2 + s * U ^ 2 + (U₂ ^ 2 + R ^ 2) / s)) := by
  rw [abs_of_nonneg (by positivity)]
  have h1 := young_s (x := U) (y := R) hs
  have h2 := young_s (x := U) (y := U₂) hs
  have h3 := div_bound (sq_nonneg U₂) hs hS
  have h4 := div_bound (sq_nonneg R) hs hS
  set a := U₂ ^ 2 / s with ha
  set b := R ^ 2 / s with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have h5 : (U₂ ^ 2 + R ^ 2) / s = a + b := add_div _ _ _
  have hUR : 0 ≤ U * R := by positivity
  have h6 : U₂ * R ≤ (U₂ ^ 2 + R ^ 2) / 2 := by nlinarith [sq_nonneg (U₂ - R)]
  have h7 : n * (U * (U + R)) ≤ n * U ^ 2 + (s * U ^ 2 + b) / 2 := by
    have : n * (U * R) ≤ U * R := mul_le_of_le_one_left hUR hn1
    nlinarith
  have hsU : 0 ≤ s * U ^ 2 := by positivity
  have hnU : 0 ≤ n * U ^ 2 := by positivity
  have h8 : n * |src| ≤ C * (n * U ^ 2 + (s * U ^ 2 + b) / 2) := by
    calc n * |src| ≤ n * (C * (U * (U + R))) := mul_le_mul_of_nonneg_left hsrc hn.le
      _ = C * (n * (U * (U + R))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by linarith)
  have hCS : C ≤ C * S := le_mul_of_one_le_right (by linarith) hS1
  have hSC : S ≤ C * S := le_mul_of_one_le_left (by linarith) hC
  have hCS1 : 1 ≤ C * S := hC.trans hCS
  have h9 : n * (U * (U + R)) + U * R + U₂ * (U + R) + n * |src| ≤ 3 * C * S * (n * U ^ 2 + s * U ^ 2 + (a + b)) := by
    have e1 : C * (n * U ^ 2) ≤ C * S * (n * U ^ 2) := mul_le_mul_of_nonneg_right hCS hnU
    have e2 : C * (s * U ^ 2) ≤ C * S * (s * U ^ 2) := mul_le_mul_of_nonneg_right hCS hsU
    have e3 : C * b ≤ C * S * b := mul_le_mul_of_nonneg_right hCS hb0
    have e4 : S * a ≤ C * S * a := mul_le_mul_of_nonneg_right hSC ha0
    have e5 : S * b ≤ C * S * b := mul_le_mul_of_nonneg_right hSC hb0
    have e6 : n * U ^ 2 ≤ C * S * (n * U ^ 2) := le_mul_of_one_le_left hnU hCS1
    have e7 : s * U ^ 2 ≤ C * S * (s * U ^ 2) := le_mul_of_one_le_left hsU hCS1
    have e8 : a ≤ C * S * a := le_mul_of_one_le_left ha0 hCS1
    have e9 : b ≤ C * S * b := le_mul_of_one_le_left hb0 hCS1
    nlinarith
  rw [h5]
  calc _ = n ^ 18 * (n * (U * (U + R)) + U * R + U₂ * (U + R) + n * |src|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)

lemma pow_split {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (j k : ℕ) : x ^ (j + k) ≤ M ^ j * x ^ k := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxM j) (by positivity)

lemma rem_b (hn : 0 < n) (hρ : 0 < ρ) (hD : 0 < D) {p m Z U : ℝ} (hU : 0 ≤ U) (hr : |p| + |m| ≤ 2 * D * n) :
    |n * (|p| + |m|) ^ 19 * |Z| * U| ≤
      n ^ 18 * ((2 * D) ^ 18 * (n * ρ * (Z ^ 2 * (p ^ 2 + m ^ 2)) + n * U ^ 2 / ρ)) := by
  rw [abs_of_nonneg (by positivity)]
  have hr0 : 0 ≤ |p| + |m| := by positivity
  have h1 := pow_split hr0 hr 18 1
  have h2 := young_s (x := (|p| + |m|) * |Z|) (y := U) hρ
  have h3 : ((|p| + |m|) * |Z|) ^ 2 ≤ 2 * (Z ^ 2 * (p ^ 2 + m ^ 2)) := by
    rw [mul_pow, sq_abs]
    have : (|p| + |m|) ^ 2 ≤ 2 * (p ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (|p| - |m|), sq_abs p, sq_abs m]
    nlinarith [sq_nonneg Z]
  have h4 : (|p| + |m|) * |Z| * U ≤ ρ * (Z ^ 2 * (p ^ 2 + m ^ 2)) + U ^ 2 / ρ := by
    have h5 : 0 ≤ U ^ 2 / ρ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hρ.le]
  calc n * (|p| + |m|) ^ 19 * |Z| * U = n * (|p| + |m|) ^ (18 + 1) * (|Z| * U) := by ring
    _ ≤ n * ((2 * D * n) ^ 18 * (|p| + |m|) ^ 1) * (|Z| * U) := by gcongr
    _ = n ^ 18 * ((2 * D) ^ 18 * (n * ((|p| + |m|) * |Z| * U))) := by ring
    _ ≤ n ^ 18 * ((2 * D) ^ 18 * (n * (ρ * (Z ^ 2 * (p ^ 2 + m ^ 2)) + U ^ 2 / ρ))) := by gcongr
    _ = _ := by ring

lemma rem_c (hn : 0 < n) (hs : 0 < s) (hD : 0 < D) {al a da u₂ q U U₂ : ℝ} (hal : 0 < al) (hU : 0 ≤ U) (hU₂ : 0 ≤ U₂)
    (ha : |a| ≤ D * n) (hda : |da| ≤ D * U) (hu : |u₂| ≤ al * U₂) :
    (a ^ 9 * q) ^ 2 + |a ^ 18 * da * u₂| ≤
      n ^ 18 * (D ^ 16 * (q ^ 2 * a ^ 2 / n ^ 2) + D ^ 19 * al * (s * U ^ 2 + U₂ ^ 2 / s)) := by
  have h1 := pow_split (abs_nonneg a) ha 16 2
  have h2 := pow_le_pow_left₀ (abs_nonneg a) ha 18
  have h3 := young_s (x := U) (y := U₂) hs
  have e1 : a ^ 18 = |a| ^ 18 := by rw [show (18 : ℕ) = 2 * 9 by norm_num, pow_mul, pow_mul, sq_abs]
  have h4 : (a ^ 9 * q) ^ 2 ≤ n ^ 18 * (D ^ 16 * (q ^ 2 * a ^ 2 / n ^ 2)) := by
    calc (a ^ 9 * q) ^ 2 = |a| ^ (16 + 2) * q ^ 2 := by rw [← e1]; ring
      _ ≤ (D * n) ^ 16 * |a| ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg q)
      _ = _ := by rw [sq_abs]; field_simp
  have h5 : |a ^ 18 * da * u₂| ≤ n ^ 18 * (D ^ 19 * al * (s * U ^ 2 + U₂ ^ 2 / s)) := by
    rw [abs_mul, abs_mul, abs_pow]
    have h6 : 0 ≤ s * U ^ 2 + U₂ ^ 2 / s := by positivity
    calc |a| ^ 18 * |da| * |u₂| ≤ (D * n) ^ 18 * (D * U) * (al * U₂) := by gcongr
      _ = n ^ 18 * (D ^ 19 * al * (U * U₂)) := by ring
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ _ := add_le_add h4 h5
    _ = _ := by ring

lemma rem_d (hn : 0 < n) (hD : 0 < D) {a U J : ℝ} (ha : |a| ≤ D * n) :
    (a ^ 8 * U * J) ^ 2 ≤ n ^ 18 * (D ^ 16 * (U ^ 2 * J ^ 2 / n ^ 2)) := by
  have h2 := pow_le_pow_left₀ (abs_nonneg a) ha 16
  have e1 : a ^ 16 = |a| ^ 16 := by rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, pow_mul, sq_abs]
  calc (a ^ 8 * U * J) ^ 2 = |a| ^ 16 * (U ^ 2 * J ^ 2) := by rw [← e1]; ring
    _ ≤ (D * n) ^ 16 * (U ^ 2 * J ^ 2) := by gcongr
    _ = _ := by field_simp

lemma rem_e {z r U J jj M : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ M) (hU : 0 ≤ U) (hUJ : U ≤ J) (hJ : J ^ 2 ≤ jj) :
    (z * r ^ 9 * J) ^ 2 + |z ^ 2 * r ^ 18 * U * J| ≤ M ^ 18 * (2 * (z ^ 2 * jj)) := by
  have hJ0 : 0 ≤ J := hU.trans hUJ
  have h1 := pow_le_pow_left₀ hr0 hr 18
  have hjj : 0 ≤ jj := (sq_nonneg J).trans hJ
  rw [abs_of_nonneg (by positivity)]
  have h2 : U * J ≤ J ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hUJ hJ0
  calc (z * r ^ 9 * J) ^ 2 + z ^ 2 * r ^ 18 * U * J = r ^ 18 * (z ^ 2 * (J ^ 2 + U * J)) := by ring
    _ ≤ M ^ 18 * (z ^ 2 * (jj + jj)) := by gcongr; exact h2.trans hJ
    _ = _ := by ring

lemma rem_f (hn : 0 < n) (hD : 0 < D) {Lam a b : ℝ} (ha : |a| ≤ D * n) (hL : Lam ^ 2 = n ^ 2 * s) :
    (Lam * a ^ 9 * b) ^ 2 ≤ n ^ 18 * (D ^ 16 * (s * (a ^ 2 * b ^ 2))) := by
  have hs : 0 ≤ s := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (pow_pos hn 2) h
    linarith [sq_nonneg Lam]
  have h1 := pow_split (abs_nonneg a) ha 16 2
  have e1 : a ^ 18 = |a| ^ 18 := by rw [show (18 : ℕ) = 2 * 9 by norm_num, pow_mul, pow_mul, sq_abs]
  calc (Lam * a ^ 9 * b) ^ 2 = Lam ^ 2 * (|a| ^ (16 + 2) * b ^ 2) := by rw [← e1]; ring
    _ ≤ Lam ^ 2 * ((D * n) ^ 16 * |a| ^ 2 * b ^ 2) := by gcongr
    _ = _ := by rw [hL, sq_abs]; ring

lemma rem_g (hn : 0 < n) (hD : 0 < D) (hC : 0 < C) {g r J : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2 * D * n) (hJ0 : 0 ≤ J) (hJ : J ≤ 2 * C * n) :
    (g * r ^ 9 * (r + J)) ^ 2 ≤ n ^ 18 * ((2 * D) ^ 18 * (2 * D + 2 * C) ^ 2 * (n ^ 2 * g ^ 2)) := by
  calc (g * r ^ 9 * (r + J)) ^ 2 = r ^ 18 * (r + J) ^ 2 * g ^ 2 := by ring
    _ ≤ (2 * D * n) ^ 18 * (2 * D * n + 2 * C * n) ^ 2 * g ^ 2 := by gcongr
    _ = _ := by ring

lemma rem_h (hn : 0 < n) (hD : 0 < D) (hC : 0 < C) {z r J b : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2 * D * n) (hJ0 : 0 ≤ J) (hJ : J ≤ 2 * C * n)
    (hz : n ^ 2 * z ^ 4 ≤ b) :
    (z ^ 3 * r ^ 9 * J) ^ 2 ≤ n ^ 18 * ((2 * D) ^ 18 * (2 * C) ^ 2 * (z ^ 2 * b)) := by
  calc (z ^ 3 * r ^ 9 * J) ^ 2 = r ^ 18 * J ^ 2 * (z ^ 2 * z ^ 4) := by ring
    _ ≤ (2 * D * n) ^ 18 * (2 * C * n) ^ 2 * (z ^ 2 * z ^ 4) := by gcongr
    _ = n ^ 18 * ((2 * D) ^ 18 * (2 * C) ^ 2 * (z ^ 2 * (n ^ 2 * z ^ 4))) := by ring
    _ ≤ _ := by gcongr

end point

/-- The bound of a function by the mean squares of the function and its derivative, on the scale `μ`. -/
lemma sobolev_scale {v : ℝ → ℝ} (hv : Differentiable ℝ v) (hd : Continuous (deriv v)) (hi : Integrable (fun y => v y ^ 2) volume)
    (hj : Integrable (fun y => deriv v y ^ 2) volume) {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    v y ^ 2 ≤ 2 * (μ * ∫ x, v x ^ 2) + (∫ x, deriv v x ^ 2) / μ := by
  let w : ℝ → ℝ := fun x => v (x / μ)
  have hw : ∀ x, HasDerivAt w (deriv v (x / μ) * (1 / μ)) x := fun x =>
    (hv (x / μ)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const μ)
  have hw' : deriv w = fun x => deriv v (x / μ) * (1 / μ) := funext fun x => (hw x).deriv
  have h1 : Integrable (fun x => w x ^ 2) volume := hi.comp_div hμ.ne'
  have h2 : (fun x => deriv w x ^ 2) = fun x => (1 / μ) ^ 2 * (fun u => deriv v u ^ 2) (x / μ) := by
    funext x; rw [hw']; ring
  have h3 : Integrable (fun x => deriv w x ^ 2) volume := by
    rw [h2]; exact (hj.comp_div hμ.ne').const_mul _
  have h4 := MeetWork.meet_sobolev (fun x => (hw x).differentiableAt) (by rw [hw']; fun_prop) h1 h3 (y * μ)
  have h5 : w (y * μ) = v y := by simp only [w]; rw [mul_div_cancel_right₀ _ hμ.ne']
  have h6 : (∫ x, w x ^ 2) = μ * ∫ x, v x ^ 2 := by
    have := Measure.integral_comp_div (fun u => v u ^ 2) μ
    rw [abs_of_pos hμ, smul_eq_mul] at this
    exact this
  have h7 : (∫ x, deriv w x ^ 2) = (∫ x, deriv v x ^ 2) / μ := by
    rw [h2, integral_const_mul, Measure.integral_comp_div (fun u => deriv v u ^ 2) μ, abs_of_pos hμ, smul_eq_mul]
    field_simp
  rw [h5, h6, h7] at h4
  exact h4

lemma opt_scale {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (hB : 0 ≤ B) (h : ∀ μ > (0 : ℝ), x ≤ 2 * (μ * A) + B / μ) : x ^ 2 ≤ 8 * A * B := by
  rcases hx.eq_or_lt with h0 | h0
  · have h9 : 0 ≤ 8 * A * B := by positivity
    rw [← h0]; simpa using h9
  have h1 := h (x / (4 * A)) (by positivity)
  have h2 : 2 * (x / (4 * A) * A) + B / (x / (4 * A)) = x / 2 + 4 * A * B / x := by field_simp; ring
  rw [h2] at h1
  have h3 : x / 2 ≤ 4 * A * B / x := by linarith
  rw [le_div_iff₀ h0] at h3
  nlinarith

end StageWork

end

end DiffusionWaves
