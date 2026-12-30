-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import GasFollowsEuler.Steps.FluxAux

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The collisions on the paths that end at the wall

The collisions less than `s₁` before the contact are few since `s₁` is small. For the others the weight `1 / s` is at most `1 / s₁`, and pairs
with a small relative speed are counted with the threshold `κ₀ s₁ / s`.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem scaled_integral_le {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ u in Ico (-R) 0, k (-u * s)) ≤ ENNReal.ofReal s⁻¹ * ∫⁻ x in Icc 0 R, k x := by
  have h1 := FluxTools.lintegral_affine (neg_ne_zero.2 hs.ne') 0 (hk.indicator (measurableSet_Icc (a := (0 : ℝ)) (b := R)))
  rw [lintegral_indicator measurableSet_Icc, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hs)] at h1
  rw [← h1, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Ico (-R) 0
  · have h2 : -s * u + 0 ∈ Icc 0 R := by
      constructor
      · nlinarith [hu.2]
      · nlinarith [hu.1, hu.2]
    rw [indicator_of_mem hu, indicator_of_mem h2, show -s * u + 0 = -u * s by ring]
  · rw [indicator_of_notMem hu]; exact bot_le

theorem inverse_fourth {s₁ : ℝ} (hs₁ : 0 < s₁) : (∫⁻ s in Ioi s₁, ENNReal.ofReal (s₁ ^ 3 * s ^ (-4 : ℝ))) ≤ 1 := by
  have hi : IntegrableOn (fun s : ℝ => s₁ ^ 3 * s ^ (-4 : ℝ)) (Ioi s₁) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hs₁).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs₁, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : s₁ ^ (-4 + 1 : ℝ) = (s₁ ^ 3)⁻¹ := by
      rw [show (-4 + 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs₁.le, Real.rpow_natCast]
    rw [h1, show s₁ ^ 3 * (-(s₁ ^ 3)⁻¹ / (-4 + 1)) = (s₁ ^ 3 * (s₁ ^ 3)⁻¹) / 3 by ring, mul_inv_cancel₀ (by positivity)]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have : 0 < s := hs₁.trans hs
    simp only [Pi.zero_apply]
    positivity

theorem hit_sum {R κ₀ s₁ K₂ c Cr ϑ a t : ℝ} (hR : 0 ≤ R) (hκ₀ : 0 < κ₀) (hs₁ : 0 < s₁) (hK₂ : 0 ≤ K₂) (hc : 0 ≤ c) (hCr : 0 ≤ Cr) (hϑ : 0 ≤ ϑ)
    (hta : t ≤ a + 1) {N N₁ ρ₁ : ℝ → ℝ → ℝ≥0∞} (hN : Measurable fun k : ℝ × ℝ => N k.1 k.2) (hN₁ : Measurable fun k : ℝ × ℝ => N₁ k.1 k.2)
    (hρ₁ : Measurable fun k : ℝ × ℝ => ρ₁ k.1 k.2) (h0 : ∀ τ x, τ < a → N τ x = 0) (h1 : ∀ τ x, N τ x ≤ ENNReal.ofReal K₂)
    (h2 : ∀ τ x κ, 0 < κ → N τ x ≤ ENNReal.ofReal κ⁻¹ * N₁ τ x + ENNReal.ofReal (c * κ ^ 3) * ρ₁ τ x)
    (h3 : (∫⁻ τ, ∫⁻ x in Icc 0 R, N₁ τ x) ≤ ENNReal.ofReal ϑ) (h4 : ∀ τ, (∫⁻ x in Icc 0 R, ρ₁ τ x) ≤ ENNReal.ofReal Cr) :
    (∫⁻ u in Ico (-R) 0, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-u) * N (t - s) (-u * s)) ≤
      ENNReal.ofReal (R ^ 2 * K₂ * s₁ + R * ϑ / (κ₀ * s₁) + R * c * κ₀ ^ 3 * Cr) := by
  have hm : Measurable fun k : ℝ × ℝ => ENNReal.ofReal (-k.1) * N (t - k.2) (-k.1 * k.2) :=
    measurable_fst.neg.ennreal_ofReal.mul (hN.comp (show Measurable fun k : ℝ × ℝ => (t - k.2, -k.1 * k.2) by fun_prop))
  have hu : ∀ u ∈ Ico (-R) 0, ENNReal.ofReal (-u) ≤ ENNReal.ofReal R := fun u hu => ENNReal.ofReal_le_ofReal (by linarith [hu.1])
  -- the time just before the contact
  have hnear : ∀ u ∈ Ico (-R) 0, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-u) * N (t - s) (-u * s)) ≤
      ENNReal.ofReal (R * K₂ * s₁) + ∫⁻ s in Ioi s₁, ENNReal.ofReal (-u) * N (t - s) (-u * s) := fun u hu' => by
    rw [← Ioc_union_Ioi_eq_Ioi hs₁.le]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
    calc _ ≤ ∫⁻ _s in Ioc (0 : ℝ) s₁, ENNReal.ofReal R * ENNReal.ofReal K₂ :=
          lintegral_mono fun s => mul_le_mul' (hu u hu') (h1 _ _)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (by positivity)]
  -- the time before it
  have hfar : ∀ s ∈ Ioi s₁, (∫⁻ u in Ico (-R) 0, ENNReal.ofReal (-u) * N (t - s) (-u * s)) ≤
      ENNReal.ofReal (R / (κ₀ * s₁)) * (∫⁻ x in Icc 0 R, N₁ (t - s) x) + ENNReal.ofReal (R * c * κ₀ ^ 3 * Cr) * ENNReal.ofReal (s₁ ^ 3 * s ^ (-4 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := hs₁.trans hs
    by_cases hs1 : 1 < s
    · have hz : ∀ u, N (t - s) (-u * s) = 0 := fun u => h0 _ _ (by linarith)
      simp only [hz, mul_zero, lintegral_const, zero_mul]
      exact bot_le
    have hs1' : s ≤ 1 := not_lt.1 hs1
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = κ₀ * s₁ / s := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    have hNs : Measurable fun x => N (t - s) x := hN.comp (measurable_prodMk_left (x := t - s))
    have hN₁s : Measurable fun x => N₁ (t - s) x := hN₁.comp (measurable_prodMk_left (x := t - s))
    have hρ₁s : Measurable fun x => ρ₁ (t - s) x := hρ₁.comp (measurable_prodMk_left (x := t - s))
    have hx : (∫⁻ x in Icc 0 R, N (t - s) x) ≤
        ENNReal.ofReal κ⁻¹ * (∫⁻ x in Icc 0 R, N₁ (t - s) x) + ENNReal.ofReal (c * κ ^ 3) * ENNReal.ofReal Cr := by
      calc _ ≤ ∫⁻ x in Icc 0 R, (ENNReal.ofReal κ⁻¹ * N₁ (t - s) x + ENNReal.ofReal (c * κ ^ 3) * ρ₁ (t - s) x) :=
            lintegral_mono fun x => h2 _ _ _ hκ0
        _ = ENNReal.ofReal κ⁻¹ * (∫⁻ x in Icc 0 R, N₁ (t - s) x) + ENNReal.ofReal (c * κ ^ 3) * ∫⁻ x in Icc 0 R, ρ₁ (t - s) x := by
            rw [lintegral_add_left (hN₁s.const_mul _), lintegral_const_mul _ hN₁s, lintegral_const_mul _ hρ₁s]
        _ ≤ _ := by gcongr; exact h4 _
    calc _ ≤ ∫⁻ u in Ico (-R) 0, ENNReal.ofReal R * N (t - s) (-u * s) :=
          setLIntegral_mono' measurableSet_Ico fun u hu' => mul_le_mul_left (hu u hu') _
      _ = ENNReal.ofReal R * ∫⁻ u in Ico (-R) 0, N (t - s) (-u * s) :=
          lintegral_const_mul _ (hNs.comp (show Measurable fun u : ℝ => -u * s by fun_prop))
      _ ≤ ENNReal.ofReal R * (ENNReal.ofReal s⁻¹ * (ENNReal.ofReal κ⁻¹ * (∫⁻ x in Icc 0 R, N₁ (t - s) x) +
            ENNReal.ofReal (c * κ ^ 3) * ENNReal.ofReal Cr)) := by
          gcongr
          exact (scaled_integral_le hR hs0 hs1' hNs).trans (by gcongr)
      _ = (ENNReal.ofReal R * ENNReal.ofReal s⁻¹ * ENNReal.ofReal κ⁻¹) * (∫⁻ x in Icc 0 R, N₁ (t - s) x) +
            ENNReal.ofReal R * ENNReal.ofReal s⁻¹ * ENNReal.ofReal (c * κ ^ 3) * ENNReal.ofReal Cr := by ring
      _ = _ := by
          have e1 : R * s⁻¹ * κ⁻¹ = R / (κ₀ * s₁) := by rw [hκ]; field_simp
          have e2 : s ^ (-4 : ℝ) = (s ^ 4)⁻¹ := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
          have e3 : R * s⁻¹ * (c * κ ^ 3) * Cr = R * c * κ₀ ^ 3 * Cr * (s₁ ^ 3 * s ^ (-4 : ℝ)) := by
            rw [hκ, e2]; field_simp
          rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), e1, e3]
  have hI₁ : Measurable fun s => ∫⁻ x in Icc 0 R, N₁ (t - s) x :=
    (hN₁.comp (show Measurable fun k : ℝ × ℝ => (t - k.1, k.2) by fun_prop)).lintegral_prod_right'
  have htotal : (∫⁻ s in Ioi s₁, ∫⁻ u in Ico (-R) 0, ENNReal.ofReal (-u) * N (t - s) (-u * s)) ≤
      ENNReal.ofReal (R * ϑ / (κ₀ * s₁)) + ENNReal.ofReal (R * c * κ₀ ^ 3 * Cr) := by
    calc _ ≤ ∫⁻ s in Ioi s₁, (ENNReal.ofReal (R / (κ₀ * s₁)) * (∫⁻ x in Icc 0 R, N₁ (t - s) x) +
            ENNReal.ofReal (R * c * κ₀ ^ 3 * Cr) * ENNReal.ofReal (s₁ ^ 3 * s ^ (-4 : ℝ))) := setLIntegral_mono' measurableSet_Ioi hfar
      _ = ENNReal.ofReal (R / (κ₀ * s₁)) * (∫⁻ s in Ioi s₁, ∫⁻ x in Icc 0 R, N₁ (t - s) x) +
            ENNReal.ofReal (R * c * κ₀ ^ 3 * Cr) * ∫⁻ s in Ioi s₁, ENNReal.ofReal (s₁ ^ 3 * s ^ (-4 : ℝ)) := by
          rw [lintegral_add_left (hI₁.const_mul _), lintegral_const_mul _ hI₁, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (R / (κ₀ * s₁)) * ENNReal.ofReal ϑ + ENNReal.ofReal (R * c * κ₀ ^ 3 * Cr) * 1 := by
          gcongr
          · refine (setLIntegral_le_lintegral _ _).trans ?_
            exact (lintegral_sub_left_eq_self (fun τ => ∫⁻ x in Icc 0 R, N₁ τ x) t).le.trans h3
          · exact inverse_fourth hs₁
      _ = _ := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  calc _ ≤ ∫⁻ u in Ico (-R) 0, (ENNReal.ofReal (R * K₂ * s₁) + ∫⁻ s in Ioi s₁, ENNReal.ofReal (-u) * N (t - s) (-u * s)) :=
        setLIntegral_mono' measurableSet_Ico hnear
    _ = ENNReal.ofReal (R * K₂ * s₁) * ENNReal.ofReal R + ∫⁻ u in Ico (-R) 0, ∫⁻ s in Ioi s₁, ENNReal.ofReal (-u) * N (t - s) (-u * s) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ico, zero_sub, neg_neg]
    _ = ENNReal.ofReal (R * K₂ * s₁) * ENNReal.ofReal R + ∫⁻ s in Ioi s₁, ∫⁻ u in Ico (-R) 0, ENNReal.ofReal (-u) * N (t - s) (-u * s) := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ ENNReal.ofReal (R * K₂ * s₁) * ENNReal.ofReal R + (ENNReal.ofReal (R * ϑ / (κ₀ * s₁)) + ENNReal.ofReal (R * c * κ₀ ^ 3 * Cr)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end DiffusionWaves
