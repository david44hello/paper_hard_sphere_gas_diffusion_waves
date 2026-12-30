-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupHeatAuxA

public import DiffusionWaves.Fluid.SupHeatAuxB

public import DiffusionWaves.Fluid.SupHeatAuxC

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

lemma kernel_cont (c d t p s n : ℝ) :
    Continuous (fun y => bk c d t p s y * cut n p y) :=
  continuous_iff_continuousAt.mpr
    (fun y => ((bk_dy c d t p s y).mul (cut_dy n p y)).continuousAt)

lemma slice_cont {m : WithTop ℕ∞} {g : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∀ x, ContDiffAt ℝ m (Function.uncurry g) (t, x)) : Continuous (g t) :=
  continuous_iff_continuousAt.mpr (fun x =>
    ContinuousAt.comp (g := Function.uncurry g) (f := fun y : ℝ => (t, y))
      (h x).continuousAt (by fun_prop))

lemma bk_final (c d t p y : ℝ) :
    bk c d t p t y = Real.exp (-((y - p) ^ 2 / 4)) := by
  simp [bk]

/-- The mass of the final kernel is not small. -/
lemma mass_lower {c d t p n : ℝ} (hd : 0 < d) (hn : 2 ≤ n) :
    1 / 2 ≤ ∫ y in (p - n)..(p + n), bk c d t p t y * cut n p y := by
  have hn₀ : 0 < n := by linarith
  have hc := kernel_cont c d t p t n
  have hnn (y : ℝ) : 0 ≤ bk c d t p t y * cut n p y :=
    mul_nonneg (bk_size hd le_rfl c p y).1 (sq_nonneg _)
  have h₁ : (∫ y in (p - 1)..(p + 1), bk c d t p t y * cut n p y) ≤
      ∫ y in (p - n)..(p + n), bk c d t p t y * cut n p y :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ hnn) (hc.intervalIntegrable _ _)
  have h₂ : (∫ _ in (p - 1)..(p + 1), (1 / 4 : ℝ)) ≤
      ∫ y in (p - 1)..(p + 1), bk c d t p t y * cut n p y := by
    refine intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun y hy => ?_)
    have hx : (y - p) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb : 3 / 4 ≤ bk c d t p t y := by
      rw [bk_final]
      have := Real.add_one_le_exp (-((y - p) ^ 2 / 4))
      linarith
    have hr : ((y - p) / n) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have hk : 9 / 16 ≤ cut n p y := by
      unfold cut
      nlinarith
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
  linarith

/-- The value at the final time is close to the average. -/
lemma final_point {W : ScalarMode} {t p n R : ℝ} (hd : 0 < W.d) (hn : 2 ≤ n) (hR : 0 ≤ R)
    (hz : ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (t, x))
    (hk : ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (t, x))
    (hder : ∀ x, |dy W.z t x| + |dy W.k t x| ≤ R) :
    |W.z t p| ≤ 2 * (|∫ y in (p - n)..(p + n),
      (W.z t y - dy W.k t y) * (bk W.c W.d t p t y * cut n p y)| + 18 * R) := by
  have hn₁ : 1 ≤ n := one_le_two.trans hn
  have hab : p - n ≤ p + n := by linarith
  have cz : Continuous (W.z t) := slice_cont hz
  have ck : Continuous (dy W.k t) :=
    slice_cont (m := 1) (fun x => jet_space (by norm_num) (hk x))
  have cψ := kernel_cont W.c W.d t p t n
  have hm := mass_lower (c := W.c) (t := t) (p := p) hd hn
  set m := ∫ y in (p - n)..(p + n), bk W.c W.d t p t y * cut n p y
  set I := ∫ y in (p - n)..(p + n),
    (W.z t y - dy W.k t y) * (bk W.c W.d t p t y * cut n p y)
  let r : ℝ → ℝ := fun y =>
    (W.z t p - W.z t y + dy W.k t y) * (bk W.c W.d t p t y * cut n p y)
  have cr : Continuous r := ((continuous_const.sub cz).add ck).mul cψ
  have hsum : W.z t p * m = I + ∫ y in (p - n)..(p + n), r y := by
    have hi : IntervalIntegrable (fun y => (W.z t y - dy W.k t y) *
        (bk W.c W.d t p t y * cut n p y)) volume (p - n) (p + n) :=
      ((cz.sub ck).mul cψ).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi (cr.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    dsimp only [r]
    ring
  have hval (y : ℝ) : |W.z t p - W.z t y| ≤ R * |p - y| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := W.z t) (C := R) (s := univ)
      (x := y) (y := p)
      (fun x _ => (slice_deriv ((hz x).of_le (by norm_num))).1.differentiableAt)
      (fun x _ => by
        change |dy W.z t x| ≤ R
        linarith [hder x, abs_nonneg (dy W.k t x)])
      convex_univ (mem_univ y) (mem_univ p)
    exact h
  have hr (y : ℝ) (hy : y ∈ Icc (p - n) (p + n)) :
      |r y| ≤ 3 * R * env W.c W.d t p t y := by
    obtain ⟨hb₀, hb₁, hb₂⟩ := bk_size hd (le_refl t) W.c p y
    obtain ⟨hc₀, hc₁, -, -⟩ := cut_size hn₁ hy
    have hone : (Real.sqrt (1 + W.d * (t - t)))⁻¹ = 1 := by simp
    rw [hone, one_mul] at hb₁
    rw [hone, one_pow, one_mul] at hb₂
    have hslope : |p - y| * bk W.c W.d t p t y ≤ 2 * env W.c W.d t p t y := by
      have he : bk₁ W.c W.d t p t y = -((y - p) / 2) * bk W.c W.d t p t y := by
        simp [bk₁]
      rw [he, abs_mul, abs_neg, abs_div, abs_two, abs_of_nonneg hb₀, abs_sub_comm] at hb₂
      linarith
    have hk' : |dy W.k t y| ≤ R := by linarith [hder y, abs_nonneg (dy W.z t y)]
    have hsz : |W.z t p - W.z t y + dy W.k t y| ≤ R * |p - y| + R :=
      (abs_add_le _ _).trans (add_le_add (hval y) hk')
    dsimp only [r]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb₀ hc₀)]
    calc
      _ ≤ (R * |p - y| + R) * bk W.c W.d t p t y :=
        mul_le_mul hsz (mul_le_of_le_one_right hb₀ hc₁) (mul_nonneg hb₀ hc₀)
          (by positivity)
      _ = R * (|p - y| * bk W.c W.d t p t y) + R * bk W.c W.d t p t y := by ring
      _ ≤ R * (2 * env W.c W.d t p t y) + R * env W.c W.d t p t y := by gcongr
      _ = _ := by ring
  have hrest : |∫ y in (p - n)..(p + n), r y| ≤ 18 * R := by
    have hi : IntervalIntegrable (fun y => 3 * R * env W.c W.d t p t y) volume
        (p - n) (p + n) :=
      ((env_integral hd (le_refl t) W.c p).1.const_mul (3 * R)).intervalIntegrable
    have h := intervalIntegral.norm_integral_le_of_norm_le (f := r) hab
      (ae_of_all _ (fun y hy => show |r y| ≤ _ from hr y (Ioc_subset_Icc_self hy))) hi
    refine (show |∫ y in (p - n)..(p + n), r y| ≤ _ from h).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have he := env_interval hd (le_refl t) hab W.c p
    have hone : Real.sqrt (1 + W.d * (t - t)) = 1 := by simp
    rw [hone, mul_one] at he
    calc
      _ ≤ 3 * R * 6 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hfin : |W.z t p| * m ≤ |I| + 18 * R := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ m), ← abs_mul, hsum]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hrest)
  nlinarith [abs_nonneg (W.z t p)]

/-- The average at the first time. -/
lemma start_bound {W : ScalarMode} {κ u t p n R b : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκd : κ ≤ W.d) (hut : u < t) (hn : 1 ≤ n)
    (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hder : ∀ x, |dy W.z u x| + |dy W.k u x| ≤ R)
    {w : ℝ → ℝ} (hw : Integrable w volume) (hw₀ : ∀ x, 0 ≤ w x)
    (hzw : ∀ x, |W.z u x| ≤ b + w x) :
    |∫ y in (p - n)..(p + n),
      (W.z u y - dy W.k u y) * (bk W.c W.d t p u y * cut n p y)| ≤
      6 * (b + R) + κ⁻¹ * ((∫ x, w x) / Real.sqrt (t - u)) := by
  have hd := hκ.trans_le hκd
  have hab : p - n ≤ p + n := by linarith
  have hτ : 0 < t - u := sub_pos.mpr hut
  have hroot := Real.sqrt_pos.mpr (zero_lt_one.trans_le (bk_pos_time hd hut.le))
  have hrt := Real.sqrt_pos.mpr hτ
  have hwide : (Real.sqrt (1 + W.d * (t - u)))⁻¹ ≤ κ⁻¹ * (Real.sqrt (t - u))⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have h : κ * Real.sqrt (t - u) = Real.sqrt (κ ^ 2 * (t - u)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ.le]
    rw [h]
    refine Real.sqrt_le_sqrt ?_
    have h₂ : κ ^ 2 ≤ W.d := by nlinarith
    nlinarith
  set q := (Real.sqrt (1 + W.d * (t - u)))⁻¹ with hq
  have hq₀ : 0 ≤ q := by positivity
  let g : ℝ → ℝ := fun y => (b + R) * q * env W.c W.d t p u y + q * w y
  have hi₁ : Integrable (fun y => (b + R) * q * env W.c W.d t p u y) volume :=
    (env_integral hd hut.le W.c p).1.const_mul _
  have hi₂ : Integrable (fun y => q * w y) volume := hw.const_mul q
  have hpt (y : ℝ) (hy : y ∈ Icc (p - n) (p + n)) :
      ‖(W.z u y - dy W.k u y) * (bk W.c W.d t p u y * cut n p y)‖ ≤ g y := by
    obtain ⟨hb₀, hb₁, -⟩ := bk_size hd hut.le W.c p y
    obtain ⟨hc₀, hc₁, -, -⟩ := cut_size hn hy
    obtain ⟨he₀, he₁⟩ := env_bounds hd hut.le W.c p y
    have hk' : |dy W.k u y| ≤ R := by linarith [hder y, abs_nonneg (dy W.z u y)]
    have hsz : |W.z u y - dy W.k u y| ≤ b + w y + R :=
      (abs_sub _ _).trans (add_le_add (hzw y) hk')
    have hwy := hw₀ y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hb₀ hc₀)]
    calc
      _ ≤ (b + w y + R) * (q * env W.c W.d t p u y) :=
        mul_le_mul hsz ((mul_le_of_le_one_right hb₀ hc₁).trans hb₁)
          (mul_nonneg hb₀ hc₀) (by positivity)
      _ = (b + R) * q * env W.c W.d t p u y + q * w y * env W.c W.d t p u y := by ring
      _ ≤ g y := by
        refine add_le_add le_rfl ?_
        exact mul_le_of_le_one_right (mul_nonneg hq₀ hwy) he₁
  have h := intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ (fun y hy => hpt y (Ioc_subset_Icc_self hy)))
    (hi₁.add hi₂).intervalIntegrable
  refine (show |_| ≤ _ from h).trans ?_
  change (∫ y in (p - n)..(p + n),
    ((b + R) * q * env W.c W.d t p u y + q * w y)) ≤ _
  rw [intervalIntegral.integral_add hi₁.intervalIntegrable hi₂.intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hw₁ : (∫ y in (p - n)..(p + n), w y) ≤ ∫ y, w y := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hw (ae_of_all _ hw₀)
  have hw₂ : 0 ≤ ∫ y, w y := integral_nonneg hw₀
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (b + R) * q * (6 * Real.sqrt (1 + W.d * (t - u))) :=
        mul_le_mul_of_nonneg_left (env_interval hd hut.le hab _ _) (by positivity)
      _ = 6 * (b + R) * (q * Real.sqrt (1 + W.d * (t - u))) := by ring
      _ = 6 * (b + R) := by rw [hq, inv_mul_cancel₀ hroot.ne', mul_one]
  · calc
      _ ≤ q * ∫ y, w y := mul_le_mul_of_nonneg_left hw₁ hq₀
      _ ≤ κ⁻¹ * (Real.sqrt (t - u))⁻¹ * ∫ y, w y :=
        mul_le_mul_of_nonneg_right hwide hw₂
      _ = _ := by ring

end SupWork

end DiffusionWaves
