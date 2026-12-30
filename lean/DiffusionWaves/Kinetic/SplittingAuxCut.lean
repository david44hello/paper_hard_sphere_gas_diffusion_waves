-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRow

import Mathlib.Tactic

@[expose] public section

/-! # The kernel of `𝒦`, cut off to a continuous kernel with compact support -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A continuous cut-off: one for `r ≤ 1`, zero for `r ≥ 2`. -/
noncomputable def cut1 (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

lemma cut1_cont : Continuous cut1 := by unfold cut1; fun_prop

lemma cut1_nonneg (r : ℝ) : 0 ≤ cut1 r := le_max_left _ _

lemma cut1_le (r : ℝ) : cut1 r ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut1_one {r : ℝ} (h : r ≤ 1) : cut1 r = 1 := by
  unfold cut1; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cut1_zero {r : ℝ} (h : 2 ≤ r) : cut1 r = 0 := by
  unfold cut1; exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The cut-off of the kernel: velocities at most `2 B`, and a distance of at least `1 / B` from the diagonal. -/
noncomputable def chiC (B : ℝ) (v w : Vec3) : ℝ := cut1 (‖v‖ / B) * cut1 (‖w‖ / B) * (1 - cut1 (B * ‖v - w‖))

lemma chiC_nonneg (B : ℝ) (v w : Vec3) : 0 ≤ chiC B v w :=
  mul_nonneg (mul_nonneg (cut1_nonneg _) (cut1_nonneg _)) (sub_nonneg.mpr (cut1_le _))

lemma chiC_le (B : ℝ) (v w : Vec3) : chiC B v w ≤ 1 := by
  unfold chiC
  refine mul_le_one₀ (mul_le_one₀ (cut1_le _) (cut1_nonneg _) (cut1_le _)) (sub_nonneg.mpr (cut1_le _)) ?_
  linarith [cut1_nonneg (B * ‖v - w‖)]

lemma chiC_cont (B : ℝ) : Continuous (Function.uncurry (chiC B)) := by
  have := cut1_cont
  have h : Continuous fun q : Vec3 × Vec3 => cut1 (‖q.1‖ / B) * cut1 (‖q.2‖ / B) * (1 - cut1 (B * ‖q.1 - q.2‖)) := by fun_prop
  exact h

/-- The continuous part of the kernel. -/
noncomputable def kS (B : ℝ) (v w : Vec3) : ℝ := chiC B v w * kap v w

/-- A bound for the rest of the kernel. -/
noncomputable def kR (B : ℝ) (v w : Vec3) : ℝ := (1 - chiC B v w) * kbar v w

lemma kS_meas (B : ℝ) : Measurable (Function.uncurry (kS B)) := (chiC_cont B).measurable.mul kap_meas

lemma kR_meas (B : ℝ) : Measurable (Function.uncurry (kR B)) :=
  (measurable_const.sub (chiC_cont B).measurable).mul kbar_meas

lemma kR_nonneg (B : ℝ) (v w : Vec3) : 0 ≤ kR B v w := mul_nonneg (sub_nonneg.mpr (chiC_le B v w)) (kbar_nonneg v w)

lemma kR_le (B : ℝ) (v w : Vec3) : kR B v w ≤ kbar v w :=
  mul_le_of_le_one_left (kbar_nonneg v w) (by linarith [chiC_nonneg B v w])

lemma kS_abs (B : ℝ) (v w : Vec3) : |kS B v w| ≤ kbar v w := by
  unfold kS
  rw [abs_mul, abs_of_nonneg (chiC_nonneg B v w)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (chiC_le B v w)).trans (kap_abs v w)

lemma rest_abs (B : ℝ) (v w : Vec3) : |kap v w - kS B v w| ≤ kR B v w := by
  unfold kS kR
  rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (chiC_le B v w))]
  exact mul_le_mul_of_nonneg_left (kap_abs v w) (sub_nonneg.mpr (chiC_le B v w))

lemma kS_supp {B : ℝ} (hB : 0 < B) {v w : Vec3} (h : 2 * B ≤ ‖v‖ ∨ 2 * B ≤ ‖w‖) : kS B v w = 0 := by
  unfold kS chiC
  rcases h with h | h
  · rw [cut1_zero ((le_div_iff₀ hB).mpr h)]; ring
  · rw [cut1_zero (r := ‖w‖ / B) ((le_div_iff₀ hB).mpr h)]; ring

lemma kap_contAt {v w : Vec3} (h : v ≠ w) : ContinuousAt (Function.uncurry kap) (v, w) := by
  have hd : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have h1 : ContinuousAt (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖) (v, w) := by fun_prop
  have hs := std_cont
  have h2 : ContinuousAt (fun q : Vec3 × Vec3 => 2 * (2 * 1 * kA / ‖q.1 - q.2‖ *
      Real.exp (-(((‖q.2 - 0‖ ^ 2 - ‖q.1 - 0‖ ^ 2) / ‖q.1 - q.2‖ - ‖q.1 - q.2‖) / 2) ^ 2 / (2 * 1))) - stdGas q.1 * ‖q.1 - q.2‖) (v, w) := by
    have h3 : ContinuousAt (fun q : Vec3 × Vec3 => (‖q.2 - 0‖ ^ 2 - ‖q.1 - 0‖ ^ 2) / ‖q.1 - q.2‖) (v, w) :=
      ContinuousAt.div₀ (by fun_prop) h1 hd
    have h4 : ContinuousAt (fun q : Vec3 × Vec3 => 2 * 1 * kA / ‖q.1 - q.2‖) (v, w) :=
      ContinuousAt.div₀ (by fun_prop) h1 hd
    fun_prop
  exact h2

lemma kS_cont {B : ℝ} (hB : 0 < B) : Continuous (Function.uncurry (kS B)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v, w⟩
  by_cases h : v = w
  · subst h
    have hev : (Function.uncurry (kS B)) =ᶠ[𝓝 (v, v)] fun _ => 0 := by
      have ho : IsOpen {q : Vec3 × Vec3 | B * ‖q.1 - q.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds (by simp : (v, v) ∈ {q : Vec3 × Vec3 | B * ‖q.1 - q.2‖ < 1})] with q hq
      have hq' : B * ‖q.1 - q.2‖ < 1 := hq
      unfold Function.uncurry kS chiC
      rw [cut1_one hq'.le]; ring
    exact continuousAt_const.congr hev.symm
  · exact (chiC_cont B).continuousAt.mul (kap_contAt h)

/-- The continuous part is bounded and has a bounded support. -/
lemma kS_bdd {B : ℝ} (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ ∀ v w, |kS B v w| ≤ C := by
  have hc := (isCompact_closedBall (0 : Vec3) (2 * B)).prod (isCompact_closedBall (0 : Vec3) (2 * B))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (kS_cont hB).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun v w => ?_⟩
  by_cases h : 2 * B ≤ ‖v‖ ∨ 2 * B ≤ ‖w‖
  · rw [kS_supp hB h, abs_zero]; exact le_max_of_le_right zero_le_one
  · push Not at h
    exact (hC (v, w) ⟨by simpa using h.1.le, by simpa using h.2.le⟩).trans (le_max_left _ _)

lemma kbar_near {v w : Vec3} (h : ‖v - w‖ ≤ 1) : kbar v w ≤ 5 * kA * ‖v - w‖⁻¹ := by
  have hA := kA_pos
  have h1 := kD_le v w
  have h2 := std_le v
  have h0 := norm_nonneg (v - w)
  have h3 : ‖v - w‖ ≤ ‖v - w‖⁻¹ := by
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4, inv_zero]
    · exact h.trans ((one_le_inv₀ h4).mpr h)
  unfold kbar
  have h5 : stdGas v * ‖v - w‖ ≤ kA * ‖v - w‖⁻¹ := mul_le_mul h2 h3 h0 hA.le
  nlinarith

/-- For bounded velocities the rest of the kernel is small if the cut-off is far out. -/
lemma cut_rest (H : CitedInputs) {p : ℝ} (hp : 6 < p) {B₀ ϱ : ℝ} (hB₀ : 0 < B₀) (hϱ : 0 < ϱ) :
    ∃ B₁ : ℝ, 1 ≤ B₁ ∧ ∀ B ≥ B₁, ∀ v, ‖v‖ ≤ B₀ → (∫⁻ w, ENNReal.ofReal (kR B v w) * wE p w) ≤ ENNReal.ofReal ϱ := by
  set p' := (p + 6) / 2 with hp'
  have hp6 : 6 < p' := by rw [hp']; linarith
  set δ := p - p' with hδ
  have hδ0 : 0 < δ := by rw [hδ, hp']; linarith
  obtain ⟨C, hC, hrow⟩ := row_all H hp6
  have hA := kA_pos
  have hn1 := nu1_pos
  set C₁ := C * (nu1 * (1 + B₀)) with hC₁
  set C₂ := 5 * kA * (2 * Real.pi * 4) with hC₂
  have hlim : Tendsto (fun B : ℝ => C₁ * B ^ (-δ) + C₂ * B ^ (-(2 : ℝ))) atTop (𝓝 (C₁ * 0 + C₂ * 0)) :=
    ((tendsto_rpow_neg_atTop hδ0).const_mul C₁).add ((tendsto_rpow_neg_atTop two_pos).const_mul C₂)
  rw [mul_zero, mul_zero, add_zero] at hlim
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hϱ))
  refine ⟨max (max B₂ B₀) 2, le_max_of_le_right one_le_two, fun B hB v hv => ?_⟩
  have hB2 : B₂ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hB0 : B₀ ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hBt : 2 ≤ B := (le_max_right _ _).trans hB
  have hBp : 0 < B := by linarith
  have hbd : ∀ w, ENNReal.ofReal (kR B v w) * wE p w ≤ ENNReal.ofReal (B ^ (-δ)) * (kbE v w * wE p' w) +
      {w : Vec3 | ‖v - w‖ ≤ 2 / B}.indicator (fun w => ENNReal.ofReal (5 * kA) * (ENNReal.ofReal ‖v - w‖)⁻¹) w := fun w => by
    have hkb := kbar_nonneg v w
    by_cases h1 : B < ‖w‖
    · refine le_add_right ?_
      have hw : wt p w ≤ B ^ (-δ) * wt p' w := by
        rw [show p = δ + p' by rw [hδ]; ring, ← wt_mul]
        refine mul_le_mul_of_nonneg_right ?_ (wt_pos p' w).le
        exact Real.rpow_le_rpow_of_nonpos hBp (h1.le.trans (norm_le_ang w)) (by linarith)
      unfold wE kbE
      rw [← ENNReal.ofReal_mul (kR_nonneg B v w), ← ENNReal.ofReal_mul hkb, ← ENNReal.ofReal_mul (Real.rpow_nonneg hBp.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc kR B v w * wt p w ≤ kbar v w * (B ^ (-δ) * wt p' w) :=
            mul_le_mul (kR_le B v w) hw (wt_pos p w).le hkb
        _ = _ := by ring
    · by_cases h2 : ‖v - w‖ ≤ 2 / B
      · refine le_add_left ?_
        rw [indicator_of_mem (show w ∈ {w : Vec3 | ‖v - w‖ ≤ 2 / B} from h2)]
        rcases eq_or_ne v w with rfl | hne
        · simp [hA]
        · have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          unfold wE
          rw [← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul (kR_nonneg B v w), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : ‖v - w‖ ≤ 1 := h2.trans ((div_le_one hBp).mpr hBt)
          calc kR B v w * wt p w ≤ kbar v w * 1 := mul_le_mul (kR_le B v w) (wt_le_one (by linarith) w) (wt_pos p w).le hkb
            _ ≤ _ := by rw [mul_one]; exact kbar_near h3
      · have h3 : kR B v w = 0 := by
          push Not at h1 h2
          unfold kR chiC
          rw [cut1_one ((div_le_one hBp).mpr (hv.trans hB0)), cut1_one ((div_le_one hBp).mpr h1),
            cut1_zero (by rw [div_lt_iff₀ hBp] at h2; linarith)]
          ring
        rw [h3, ENNReal.ofReal_zero, zero_mul]; exact bot_le
  have hball := ball_inv v (r := 2 / B) (by positivity)
  have hmS : MeasurableSet {w : Vec3 | ‖v - w‖ ≤ 2 / B} := measurableSet_le (by fun_prop) measurable_const
  have hkbm : Measurable fun w => kbE v w * wE p' w := (slice_meas kbE_meas v).mul (wE_meas p')
  calc _ ≤ _ := lintegral_mono hbd
    _ = ENNReal.ofReal (B ^ (-δ)) * kop kbE (wE p') v +
        ENNReal.ofReal (5 * kA) * ∫⁻ w in {w : Vec3 | ‖v - w‖ ≤ 2 / B}, (ENNReal.ofReal ‖v - w‖)⁻¹ := by
      rw [lintegral_add_left (hkbm.const_mul _), lintegral_const_mul _ hkbm, lintegral_indicator hmS,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    _ ≤ ENNReal.ofReal (B ^ (-δ)) * ENNReal.ofReal C₁ + ENNReal.ofReal (5 * kA) * ENNReal.ofReal (2 * Real.pi * (2 / B) ^ 2) := by
      refine add_le_add (mul_le_mul_right ((hrow v).trans (ENNReal.ofReal_le_ofReal ?_)) _) (mul_le_mul_right hball _)
      rw [hC₁]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h1 := nuM_le v
      have h2 : ang v ≤ 1 + B₀ := by nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
      calc nuM v * wt p' v ≤ (nu1 * ang v) * 1 := mul_le_mul h1 (wt_le_one (by linarith) v) (wt_pos p' v).le (by have := ang_pos v; positivity)
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hn1.le
    _ = ENNReal.ofReal (C₁ * B ^ (-δ) + C₂ * B ^ (-(2 : ℝ))) := by
      have h0 : 0 ≤ C₁ := by rw [hC₁]; have : 0 ≤ C := by linarith
                             positivity
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hBp.le _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hBp.le _) h0) (by positivity)]
      congr 1
      have h2 : B ^ (-(2 : ℝ)) = (B ^ 2)⁻¹ := by rw [Real.rpow_neg hBp.le]; norm_cast
      rw [h2, hC₂]
      field_simp
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hB₂ B hB2).le

end DiffusionWaves.SplitAux
