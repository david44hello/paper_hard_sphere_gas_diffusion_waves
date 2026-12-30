-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxGamB

public import DiffusionWaves.Kinetic.GasLeFluidAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The kernel of the linearized operator

It is small for large velocities, up to an integral over a ball.
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler SplitAux

open scoped ENNReal Topology

/-- The ball of the velocities at most `R`. -/
def bll (R : ℝ) : Set Vec3 := {w : Vec3 | ‖w‖ ≤ R}

lemma bll_meas (R : ℝ) : MeasurableSet (bll R) := measurableSet_le measurable_norm measurable_const

lemma bll_fin (R : ℝ) : volume (bll R) < ⊤ := by
  have : bll R = Metric.closedBall 0 R := by ext w; simp [bll]
  rw [this]; exact measure_closedBall_lt_top

lemma hh_far {r y₁ : ℝ} (hr : 0 < r) {y : Vec3} (h : r ≤ ‖y‖) (h1 : ‖y‖ ≤ y₁) : hh y ≤ 4 * kA * (r⁻¹ + y₁) := by
  unfold hh
  have := kA_pos
  have h2 : Real.exp (-‖y‖ ^ 2 / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖y‖; linarith)
  have h3 : ‖y‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr h
  have h4 : 0 ≤ ‖y‖⁻¹ + ‖y‖ := by positivity
  calc _ ≤ 4 * kA * (‖y‖⁻¹ + ‖y‖) * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr

lemma hh_close {y : Vec3} (h : ‖y‖ ≤ 1) : ENNReal.ofReal (hh y) ≤ ENNReal.ofReal (8 * kA) * (ENNReal.ofReal ‖y‖)⁻¹ := by
  have hk := kA_pos
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0]; unfold hh; simp
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr h0
  rw [← ENNReal.ofReal_inv_of_pos hy, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold hh
  have h2 : Real.exp (-‖y‖ ^ 2 / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖y‖; linarith)
  have h3 : ‖y‖ ≤ ‖y‖⁻¹ := h.trans (one_le_inv_iff₀.mpr ⟨hy, h⟩)
  have h4 : 0 ≤ ‖y‖⁻¹ + ‖y‖ := by positivity
  calc _ ≤ 4 * kA * (‖y‖⁻¹ + ‖y‖) * 1 := by gcongr
    _ ≤ 4 * kA * (‖y‖⁻¹ + ‖y‖⁻¹) * 1 := by gcongr
    _ = _ := by ring

/-- The kernel for bounded velocities. -/
lemma ker_near {R' δ : ℝ} (hR' : 0 < R') (hδ : 0 < δ) : ∃ R ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (X : Vec3 → ℝ≥0∞) (A : ℝ≥0∞), Measurable X → (∀ w, X w ≤ A) →
    ∀ v, ‖v‖ ≤ R' → (∫⁻ w, hE v w * X w) ≤ ENNReal.ofReal δ * A + ENNReal.ofReal C * ∫⁻ w in bll R, X w := by
  have hk := kA_pos
  have hpi := Real.pi_pos
  set M := hI 1 with hM
  have hM0 : 0 ≤ M := hI_nonneg 1
  set R := 1 + R' + 2 * M / δ with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ 2 * M / δ := by positivity
                         linarith
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r > (0 : ℝ), r ≤ 1 ∧ 8 * kA * (2 * Real.pi * r ^ 2) ≤ δ / 2 := by
    refine ⟨min 1 (δ / (32 * Real.pi * kA)), by positivity, min_le_left _ _, ?_⟩
    set r := min 1 (δ / (32 * Real.pi * kA)) with hr
    have a1 : r ≤ 1 := min_le_left _ _
    have a2 : r * (32 * Real.pi * kA) ≤ δ := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have a3 : 0 < r := by positivity
    have a4 : r ^ 2 ≤ r := by nlinarith
    calc _ = 16 * Real.pi * kA * r ^ 2 := by ring
      _ ≤ 16 * Real.pi * kA * r := by gcongr
      _ ≤ _ := by linarith
  refine ⟨R, hR1, 4 * kA * (r⁻¹ + (R' + R)), by positivity, fun X A hX hA v hv => ?_⟩
  set C := 4 * kA * (r⁻¹ + (R' + R)) with hC
  have m1 : Measurable fun w : Vec3 => ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ 1) := by have := hh_meas; fun_prop
  have mS : MeasurableSet {w : Vec3 | ‖v - w‖ ≤ r} := measurableSet_le (by fun_prop) measurable_const
  have m2 : Measurable ({w : Vec3 | ‖v - w‖ ≤ r}.indicator fun w => (ENNReal.ofReal ‖v - w‖)⁻¹) := (by fun_prop : Measurable fun w : Vec3 => (ENNReal.ofReal ‖v - w‖)⁻¹).indicator mS
  have pt : ∀ w, hE v w * X w ≤ ENNReal.ofReal (1 + (R - R'))⁻¹ * A * ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ 1) +
      (ENNReal.ofReal (8 * kA) * A * ({w : Vec3 | ‖v - w‖ ≤ r}.indicator (fun w => (ENNReal.ofReal ‖v - w‖)⁻¹) w) +
        ENNReal.ofReal C * (bll R).indicator X w) := by
    intro w
    have h0 := hh_nonneg (v - w)
    have hRR : 0 < 1 + (R - R') := by have : 0 ≤ 2 * M / δ := by positivity
                                      linarith
    by_cases hw : ‖w‖ ≤ R
    · by_cases hy : ‖v - w‖ ≤ r
      · refine le_trans ?_ (le_add_self.trans' le_self_add)
        rw [indicator_of_mem (show w ∈ {w : Vec3 | ‖v - w‖ ≤ r} from hy)]
        calc _ ≤ (ENNReal.ofReal (8 * kA) * (ENNReal.ofReal ‖v - w‖)⁻¹) * A := mul_le_mul' (hh_close (hy.trans hr1)) (hA w)
          _ = _ := by ring
      · push Not at hy
        refine le_trans ?_ (le_add_self.trans' le_add_self)
        rw [indicator_of_mem (show w ∈ bll R from hw)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (hh_far hr0 hy.le ?_)) _
        exact (norm_sub_le _ _).trans (add_le_add hv hw)
    · push Not at hw
      refine le_trans ?_ le_self_add
      have h1 : R - R' ≤ ‖v - w‖ := by
        have := norm_sub_norm_le w v
        rw [norm_sub_rev] at this
        linarith
      calc hE v w * X w ≤ (ENNReal.ofReal (1 + (R - R'))⁻¹ * ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ 1)) * A := by
            refine mul_le_mul' ?_ (hA w)
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_eq_div, le_div_iff₀ hRR, pow_one]
            gcongr
        _ = _ := by ring
  have e1 : (1 + (R - R'))⁻¹ * M ≤ δ / 2 := by
    have : 0 ≤ 2 * M / δ := by positivity
    have h2 : 1 + (R - R') = 2 + 2 * M / δ := by rw [hR]; ring
    rw [h2, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne', top_add]; exact le_top
  calc _ ≤ ∫⁻ w, (ENNReal.ofReal (1 + (R - R'))⁻¹ * A * ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ 1) +
      (ENNReal.ofReal (8 * kA) * A * ({w : Vec3 | ‖v - w‖ ≤ r}.indicator (fun w => (ENNReal.ofReal ‖v - w‖)⁻¹) w) +
        ENNReal.ofReal C * (bll R).indicator X w)) := lintegral_mono pt
    _ = ENNReal.ofReal (1 + (R - R'))⁻¹ * A * ENNReal.ofReal M + (ENNReal.ofReal (8 * kA) * A * (∫⁻ w in {w : Vec3 | ‖v - w‖ ≤ r}, (ENNReal.ofReal ‖v - w‖)⁻¹) +
        ENNReal.ofReal C * ∫⁻ w in bll R, X w) := by
        rw [lintegral_add_left (m1.const_mul _), lintegral_add_left (m2.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2,
          lintegral_const_mul _ (hX.indicator (bll_meas R)), hI_left 1 v, lintegral_indicator mS, lintegral_indicator (bll_meas R)]
    _ ≤ ENNReal.ofReal (1 + (R - R'))⁻¹ * A * ENNReal.ofReal M + (ENNReal.ofReal (8 * kA) * A * ENNReal.ofReal (2 * Real.pi * r ^ 2) +
        ENNReal.ofReal C * ∫⁻ w in bll R, X w) := by gcongr; exact ball_inv v hr0.le
    _ = (ENNReal.ofReal ((1 + (R - R'))⁻¹ * M) + ENNReal.ofReal (8 * kA * (2 * Real.pi * r ^ 2))) * A + ENNReal.ofReal C * ∫⁻ w in bll R, X w := by
        rw [ENNReal.ofReal_mul' hM0, ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * kA)]; ring
    _ ≤ (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2)) * A + ENNReal.ofReal C * ∫⁻ w in bll R, X w := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **The kernel is small up to an integral over a ball.** -/
lemma ker_small {δ : ℝ} (hδ : 0 < δ) : ∃ R ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), VB 4 A h → ∀ v,
    |∫ w, kG v w * h w| ≤ wt 4 v * (δ * nuM v * A + C * ∫ w in bll R, |h w|) := by
  obtain ⟨Cr, hCr, hrow⟩ := hE_row
  have hn := nu0_pos
  set R' := Cr / (δ * nu0) with hR'
  have hR'0 : 0 < R' := by positivity
  have hB : 0 < (1 + R') ^ 4 := by positivity
  obtain ⟨R, hR, C, hC, hnear⟩ := ker_near hR'0 (δ := δ * nu0 / (1 + R') ^ 4) (by positivity)
  refine ⟨R, hR, C * (1 + R') ^ 4, by positivity, fun A h hh v => ?_⟩
  have hA := hh.nonneg
  have hw := wt_pos 4 v
  have hnv := nuM_pos v
  set X : Vec3 → ℝ≥0∞ := fun w => ENNReal.ofReal |h w| with hX
  have mX : Measurable X := (continuous_abs.measurable.comp hh.1).ennreal_ofReal
  have iX : IntegrableOn (fun w => |h w|) (bll R) := by
    refine Integrable.mono' (g := fun _ => A) (integrableOn_const (bll_fin R).ne) (continuous_abs.measurable.comp hh.1).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (hh.2 w).trans (mul_le_of_le_one_right hA (wt_le_one (by norm_num) w))
  set L := ∫ w in bll R, |h w| with hL
  have hL0 : 0 ≤ L := integral_nonneg fun w => abs_nonneg _
  have eL : (∫⁻ w in bll R, X w) = ENNReal.ofReal L := by
    rw [hL, ofReal_integral_eq_lintegral_ofReal iX (Eventually.of_forall fun w => abs_nonneg _)]
  have h1 : ENNReal.ofReal |∫ w, kG v w * h w| ≤ ∫⁻ w, hE v w * X w := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (kG_abs v w)) _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h1.trans ?_
  by_cases hv : ‖v‖ ≤ R'
  · have h2 := hnear X (ENNReal.ofReal A) mX (fun w => ENNReal.ofReal_le_ofReal ((hh.2 w).trans (mul_le_of_le_one_right hA (wt_le_one (by norm_num) w)))) v hv
    refine h2.trans ?_
    rw [eL, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ wt 4 v * (1 + R') ^ 4 := by
      have h4 : ang v ≤ 1 + R' := ang_le_box hv
      have h5 : wt 4 v = (ang v ^ 4)⁻¹ := by
        unfold wt; rw [Real.rpow_neg (ang_pos v).le]; norm_cast
      have h6 := pow_pos (ang_pos v) 4
      rw [h5, inv_mul_eq_div, one_le_div h6]
      exact pow_le_pow_left₀ (ang_pos v).le h4 4
    have h7 := nu0_le v
    calc _ ≤ δ * nu0 / (1 + R') ^ 4 * A * (wt 4 v * (1 + R') ^ 4) + C * L * (wt 4 v * (1 + R') ^ 4) :=
          add_le_add (le_mul_of_one_le_right (by positivity) h3) (le_mul_of_one_le_right (by positivity) h3)
      _ = wt 4 v * (δ * nu0 * A + C * (1 + R') ^ 4 * L) := by field_simp
      _ ≤ _ := by gcongr
  · push Not at hv
    have h2 : (∫⁻ w, hE v w * X w) ≤ ENNReal.ofReal A * kop hE (wE 4) v := by
      unfold kop
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w => ?_
      calc _ ≤ hE v w * (ENNReal.ofReal A * wE 4 w) := by
            refine mul_le_mul_right ?_ _
            unfold wE; rw [← ENNReal.ofReal_mul hA]; exact ENNReal.ofReal_le_ofReal (hh.2 w)
        _ = _ := by ring
    refine h2.trans ((mul_le_mul_right (hrow v) _).trans ?_)
    rw [← ENNReal.ofReal_mul hA]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Cr ≤ δ * nuM v := by
      have h4 := nu0_ang v
      have h5 := norm_le_ang v
      have h6 : R' * (δ * nu0) = Cr := by rw [hR']; field_simp
      calc Cr = δ * (nu0 * R') := by rw [← h6]; ring
        _ ≤ δ * (nu0 * ang v) := by gcongr; linarith
        _ ≤ _ := by gcongr
    calc A * (Cr * wt 4 v) = wt 4 v * (Cr * A) := by ring
      _ ≤ wt 4 v * (δ * nuM v * A) := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hw.le
          have : 0 ≤ C * (1 + R') ^ 4 * L := by positivity
          linarith

end DiffusionWaves.GF
