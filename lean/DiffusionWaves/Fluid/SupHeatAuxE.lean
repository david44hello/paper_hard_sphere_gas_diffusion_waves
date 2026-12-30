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

/-- The pointwise size of the tested equation. -/
lemma rate_point {W : ScalarMode} {κ t n p s y V H R : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκd : κ ≤ W.d) (hs : s ≤ t) (hn : 1 ≤ n)
    (hy : y ∈ Icc (p - n) (p + n)) (hR : 0 < R)
    (hv : |W.z s y - dy W.k s y| ≤ V) (hQ : |W.Q s y| ≤ H) :
    |testRate W (fun s y => bk W.c W.d t p s y * cut n p y)
      (fun s y => bks W.c W.d t p s y * cut n p y)
      (fun s y => bk₁ W.c W.d t p s y * cut n p y + bk W.c W.d t p s y * cut₁ n p y)
      (fun s y => bk₂ W.c W.d t p s y * cut n p y + bk₁ W.c W.d t p s y * cut₁ n p y +
        (bk₁ W.c W.d t p s y * cut₁ n p y + bk W.c W.d t p s y * cut₂ n p y)) s y| ≤
      ((V * (4 * |W.c| + 16 * W.d) + 4 * H + 32 * R) / n +
        H * (Real.sqrt (1 + W.d * (t - s)))⁻¹ ^ 2 +
        2 * R * (Real.sqrt (1 + W.d * (t - s)))⁻¹ ^ 4) * env W.c W.d t p s y +
      (W.E s y ^ 2 / R + κ⁻¹ * (heatWeight t s * |W.f s y|)) := by
  have hd := hκ.trans_le hκd
  have hn₀ := zero_lt_one.trans_le hn
  obtain ⟨hb₀, hb₁, hb₂⟩ := bk_size hd hs W.c p y
  obtain ⟨he₀, he₁⟩ := env_bounds hd hs W.c p y
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := cut_size hn hy
  have hw := width_weight hκ hκ₁ hκd hs
  have hq₁ : (Real.sqrt (1 + W.d * (t - s)))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact Real.one_le_sqrt.mpr (bk_pos_time hd hs)
  have hq₀ : 0 ≤ (Real.sqrt (1 + W.d * (t - s)))⁻¹ := by positivity
  set q := (Real.sqrt (1 + W.d * (t - s)))⁻¹
  set e := env W.c W.d t p s y
  set β := bk W.c W.d t p s y
  set β₁ := bk₁ W.c W.d t p s y with hβ₁
  set β₂ := bk₂ W.c W.d t p s y with hβ₂
  set χ := cut n p y
  set χ₁ := cut₁ n p y
  set χ₂ := cut₂ n p y
  have hV := (abs_nonneg _).trans hv
  have hH := (abs_nonneg _).trans hQ
  have hβe : β ≤ e := hb₁.trans (mul_le_of_le_one_left he₀.le hq₁)
  have hβ₁e : |β₁| ≤ e := hb₂.trans
    (mul_le_of_le_one_left he₀.le (pow_le_one₀ hq₀ hq₁))
  have hβa : |β| = β := abs_of_nonneg hb₀
  -- the part with the cut-off
  have hL : |β * χ₁ * W.c + 2 * W.d * (β₁ * χ₁) + W.d * (β * χ₂)| ≤
      (4 * |W.c| + 16 * W.d) / n * e := by
    have h₁ : |β * χ₁ * W.c| ≤ e * (4 / n) * |W.c| := by
      rw [abs_mul, abs_mul, hβa]
      gcongr
    have h₂ : |2 * W.d * (β₁ * χ₁)| ≤ 2 * W.d * (e * (4 / n)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hd]
      gcongr
    have h₃ : |W.d * (β * χ₂)| ≤ W.d * (e * (8 / n)) := by
      rw [abs_mul, abs_mul, abs_of_pos hd, hβa]
      gcongr
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h₁ h₂)) h₃).trans (le_of_eq ?_))
    ring
  have hψ₁ : |β₁ * χ + β * χ₁| ≤ (q ^ 2 + 4 / n) * e := by
    have h₁ : |β₁ * χ| ≤ q ^ 2 * e := by
      rw [abs_mul, abs_of_nonneg hc₀]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc₁).trans hb₂
    have h₂ : |β * χ₁| ≤ e * (4 / n) := by
      rw [abs_mul, hβa]
      gcongr
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    ring
  have hψ₂ : (β₁ * χ + β * χ₁) ^ 2 ≤ (2 * q ^ 4 + 32 / n) * e := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hψ₁ 2
    rw [sq_abs] at h₁
    refine h₁.trans ?_
    have h₂ : (q ^ 2 + 4 / n) ^ 2 ≤ 2 * q ^ 4 + 32 / n := by
      have h₃ : (4 / n) ^ 2 ≤ 16 / n := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hn₀]
        nlinarith
      have h₄ : (32 : ℝ) / n = 2 * (16 / n) := by ring
      rw [h₄]
      nlinarith [sq_nonneg (q ^ 2 - 4 / n)]
    have h₃ : e ^ 2 ≤ e := by nlinarith
    calc
      _ = (q ^ 2 + 4 / n) ^ 2 * e ^ 2 := by ring
      _ ≤ (2 * q ^ 4 + 32 / n) * e := by gcongr
  have hEψ : |W.E s y * (β₁ * χ + β * χ₁)| ≤
      W.E s y ^ 2 / R + R * ((2 * q ^ 4 + 32 / n) * e) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ₂ hR.le))
    set g := β₁ * χ + β * χ₁
    have h₁ : W.E s y ^ 2 / R + R * g ^ 2 =
        (W.E s y ^ 2 + (R * g) ^ 2) / R := by field_simp
    rw [h₁, le_div_iff₀ hR, abs_mul, ← sq_abs (W.E s y), ← sq_abs (R * g), abs_mul R,
      abs_of_pos hR]
    nlinarith [sq_nonneg (|W.E s y| - R * |g|), abs_nonneg (W.E s y), abs_nonneg g,
      mul_nonneg (abs_nonneg (W.E s y)) (mul_nonneg hR.le (abs_nonneg g))]
  have hQψ : |W.Q s y * (β₁ * χ + β * χ₁)| ≤ H * ((q ^ 2 + 4 / n) * e) := by
    rw [abs_mul]
    gcongr
  have hfψ : |W.f s y * (β * χ)| ≤ κ⁻¹ * (heatWeight t s * |W.f s y|) := by
    have h₁ : β * χ ≤ κ⁻¹ * heatWeight t s :=
      (mul_le_of_le_one_right hb₀ hc₁).trans
        (hb₁.trans ((mul_le_of_le_one_right hq₀ he₁).trans hw))
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb₀ hc₀)]
    calc
      _ ≤ |W.f s y| * (κ⁻¹ * heatWeight t s) := by gcongr
      _ = _ := by ring
  have hid : testRate W (fun s y => bk W.c W.d t p s y * cut n p y)
      (fun s y => bks W.c W.d t p s y * cut n p y)
      (fun s y => bk₁ W.c W.d t p s y * cut n p y + bk W.c W.d t p s y * cut₁ n p y)
      (fun s y => bk₂ W.c W.d t p s y * cut n p y + bk₁ W.c W.d t p s y * cut₁ n p y +
        (bk₁ W.c W.d t p s y * cut₁ n p y + bk W.c W.d t p s y * cut₂ n p y)) s y =
      (W.z s y - dy W.k s y) *
        (β * χ₁ * W.c + 2 * W.d * (β₁ * χ₁) + W.d * (β * χ₂)) -
      W.Q s y * (β₁ * χ + β * χ₁) - W.E s y * (β₁ * χ + β * χ₁) +
      W.f s y * (β * χ) := by
    unfold testRate bks
    ring
  have hzψ : |(W.z s y - dy W.k s y) *
      (β * χ₁ * W.c + 2 * W.d * (β₁ * χ₁) + W.d * (β * χ₂))| ≤
      V * ((4 * |W.c| + 16 * W.d) / n * e) := by
    rw [abs_mul]
    gcongr
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hzψ hQψ)) hEψ)) hfψ).trans (le_of_eq ?_))
  ring

end SupWork

end DiffusionWaves
