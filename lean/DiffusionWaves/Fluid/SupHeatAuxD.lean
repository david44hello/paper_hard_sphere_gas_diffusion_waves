-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupHeatAuxA

public import DiffusionWaves.Fluid.SupHeatAuxB

public import DiffusionWaves.Fluid.SupHeatAuxC

public import DiffusionWaves.Fluid.SupHeatAuxF

public import DiffusionWaves.Fluid.SupHeatAuxG

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

lemma drop_tail {x A B : ℝ} (h : ∀ n : ℝ, 2 ≤ n → x ≤ A + B / n) : x ≤ A := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  refine (h (max 2 (B / ε)) (le_max_left _ _)).trans ?_
  have hm : 0 < max 2 (B / ε) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h₁ : B / max 2 (B / ε) ≤ ε := by
    rw [div_le_iff₀ hm]
    have h₂ := (div_le_iff₀ hε).1 (le_max_right 2 (B / ε))
    linarith
  linarith

/-- The corrected heat equation tested against the kernel of final width one. -/
lemma corrected_heat_test {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ C > (0 : ℝ), ∀ (W : ScalarMode) (u t R H b : ℝ),
      d₀ ≤ W.d → u < t → 0 ≤ R → 0 ≤ H → 0 ≤ b →
      ScalarBalance W u t →
      (∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x)) →
      (∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x)) →
      ContinuousOn (Function.uncurry W.E) (Icc u t ×ˢ univ) →
      ContinuousOn (Function.uncurry W.Q) (Icc u t ×ˢ univ) →
      ContinuousOn (Function.uncurry W.f) (Icc u t ×ˢ univ) →
      (∃ D : ℝ, ∀ v ∈ Icc u t, ∀ x, |W.z v x| ≤ D) →
      (∀ v ∈ Icc u t, ∀ x, |dy W.z v x| + |dy W.k v x| ≤ R) →
      (∀ v ∈ Icc u t, ∀ x, |W.Q v x| ≤ H) →
      (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ), ENNReal.ofReal (W.E p.1 p.2 ^ 2)) ≤
        ENNReal.ofReal (R ^ 2) →
      (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ),
        ENNReal.ofReal (heatWeight t p.1 * |W.f p.1 p.2|)) ≤ ENNReal.ofReal R →
      ∀ w : ℝ → ℝ, Integrable w volume → (∀ x, 0 ≤ w x) →
      (∀ x, |W.z u x| ≤ b + w x) →
      ∀ y, |W.z t y| ≤ C * (R + b + H * Real.sqrt (t - u) +
        (∫ x, w x) / Real.sqrt (t - u)) := by
  let κ := min 1 d₀
  have hκ : 0 < κ := lt_min one_pos hd₀
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκi : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).mpr hκ₁
  refine ⟨100 * κ⁻¹, by positivity, ?_⟩
  -- first a positive size of the errors
  have main : ∀ (W : ScalarMode) (u t R H b : ℝ),
      d₀ ≤ W.d → u < t → 0 < R → 0 ≤ H → 0 ≤ b →
      ScalarBalance W u t →
      (∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x)) →
      (∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x)) →
      ContinuousOn (Function.uncurry W.E) (Icc u t ×ˢ univ) →
      ContinuousOn (Function.uncurry W.Q) (Icc u t ×ˢ univ) →
      ContinuousOn (Function.uncurry W.f) (Icc u t ×ˢ univ) →
      (∃ D : ℝ, ∀ v ∈ Icc u t, ∀ x, |W.z v x| ≤ D) →
      (∀ v ∈ Icc u t, ∀ x, |dy W.z v x| + |dy W.k v x| ≤ R) →
      (∀ v ∈ Icc u t, ∀ x, |W.Q v x| ≤ H) →
      (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ), ENNReal.ofReal (W.E p.1 p.2 ^ 2)) ≤
        ENNReal.ofReal (R ^ 2) →
      (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ),
        ENNReal.ofReal (heatWeight t p.1 * |W.f p.1 p.2|)) ≤ ENNReal.ofReal R →
      ∀ w : ℝ → ℝ, Integrable w volume → (∀ x, 0 ≤ w x) →
      (∀ x, |W.z u x| ≤ b + w x) →
      ∀ y, |W.z t y| ≤ 100 * κ⁻¹ * (R + b + H * Real.sqrt (t - u) +
        (∫ x, w x) / Real.sqrt (t - u)) := by
    intro W u t R H b hd hut hR hH hb hbal hz hk hE hQ hf hD hder hQH hen hso w hw hw₀ hzw p
    obtain ⟨D, hD⟩ := hD
    have hκd : κ ≤ W.d := (min_le_right _ _).trans hd
    have hWd := hκ.trans_le hκd
    have ht : t ∈ Icc u t := ⟨hut.le, le_rfl⟩
    have hu : u ∈ Icc u t := ⟨le_rfl, hut.le⟩
    have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD t ht p)
    have hv : ∀ s ∈ Icc u t, ∀ y, |W.z s y - dy W.k s y| ≤ D + R := by
      intro s hs y
      refine (abs_sub _ _).trans (add_le_add (hD s hs y) ?_)
      linarith [hder s hs y, abs_nonneg (dy W.z s y)]
    let B := (D + R) * (4 * |W.c| + 16 * W.d) + 4 * H + 32 * R
    have hB : 0 ≤ B := by positivity
    have hint : 0 ≤ ∫ x, w x := integral_nonneg hw₀
    have hq : 0 ≤ (∫ x, w x) / Real.sqrt (t - u) := by positivity
    have hh : 0 ≤ H * Real.sqrt (t - u) := by positivity
    refine drop_tail (B := 12 * (B * ((t - u) * Real.sqrt (1 + W.d * (t - u)))))
      (fun n hn => ?_)
    have hn₁ : 1 ≤ n := one_le_two.trans hn
    have hid := weak_identity hut.le hbal hz hk hE hQ hf
      (kernel_test (c := W.c) (p := p) (u := u) (t := t) hWd (zero_lt_one.trans_le hn₁))
    have h₁ := final_point (p := p) hWd hn hR.le (hz t ht) (hk t ht) (hder t ht)
    have h₂ := start_bound (t := t) (p := p) hκ hκ₁ hκd hut hn₁ hR.le hb
      (hder u hu) hw hw₀ hzw
    have h₃ := rate_total (p := p) hκ hκ₁ hκd hut.le hn₁ hR (by positivity : 0 ≤ D + R) hH
      hz hk hE hQ hf hv hQH hen hso
    rw [← hid] at h₃
    have h₄ := abs_sub_abs_le_abs_sub
      (∫ y in (p - n)..(p + n), (W.z t y - dy W.k t y) * (bk W.c W.d t p t y * cut n p y))
      (∫ y in (p - n)..(p + n), (W.z u y - dy W.k u y) * (bk W.c W.d t p u y * cut n p y))
    have h₅ : 6 * (B / n * ((t - u) * Real.sqrt (1 + W.d * (t - u))) +
        H * (2 / κ * Real.sqrt (t - u)) + 2 * R * (2 / κ)) + (R + κ⁻¹ * R) =
        6 * (B * ((t - u) * Real.sqrt (1 + W.d * (t - u)))) / n +
        12 * κ⁻¹ * (H * Real.sqrt (t - u)) + 25 * (κ⁻¹ * R) + R := by
      ring
    have h₆ := h₃.trans_eq h₅
    have h₇ : R ≤ κ⁻¹ * R := le_mul_of_one_le_left hR.le hκi
    have h₈ : b ≤ κ⁻¹ * b := le_mul_of_one_le_left hb hκi
    have h₉ : 0 ≤ κ⁻¹ * (H * Real.sqrt (t - u)) := by positivity
    have h₁₀ : 0 ≤ κ⁻¹ * ((∫ x, w x) / Real.sqrt (t - u)) := by positivity
    have h₁₁ : 12 * (B * ((t - u) * Real.sqrt (1 + W.d * (t - u)))) / n =
        2 * (6 * (B * ((t - u) * Real.sqrt (1 + W.d * (t - u)))) / n) := by ring
    rw [h₁₁]
    linarith
  intro W u t R H b hd hut hR hH hb hbal hz hk hE hQ hf hD hder hQH hen hso w hw hw₀ hzw p
  have hC : 0 < 100 * κ⁻¹ := by positivity
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hδ : 0 < ε / (100 * κ⁻¹) := by positivity
  have h := main W u t (R + ε / (100 * κ⁻¹)) H b hd hut (by positivity) hH hb hbal hz hk
    hE hQ hf hD (fun v hv x => (hder v hv x).trans (le_add_of_nonneg_right hδ.le)) hQH
    (hen.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hR (le_add_of_nonneg_right hδ.le) 2)))
    (hso.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ.le))) w hw hw₀ hzw p
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

end SupWork

end DiffusionWaves
