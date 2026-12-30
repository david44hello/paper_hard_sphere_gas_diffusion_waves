-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxGapT

public import GasFollowsEuler.Steps.CitedRegularityAux

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- One collision step from a slightly smaller ball to the whole ball. -/

/-- The directions `σ` for which the component along `ξ` is at most `3/5` have the probability `3/5`. -/
lemma nge_cap {ξ : Vec3} (hξ : ξ ≠ 0) :
    sphereProb {σ : Sphere2 | |inner ℝ ξ σ.1| ≤ 3 / 5 * ‖ξ‖} = ENNReal.ofReal (3 / 5) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hm : Measurable (fun ω : Sphere2 => inner ℝ ξ ω.1) := by fun_prop
  have h1 := map_inner_sphereProb hξ
  have h2 : {σ : Sphere2 | |inner ℝ ξ σ.1| ≤ 3 / 5 * ‖ξ‖} =
      (fun ω : Sphere2 => inner ℝ ξ ω.1) ⁻¹' Icc (-(3 / 5 * ‖ξ‖)) (3 / 5 * ‖ξ‖) := by
    ext σ
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
  rw [h2, ← Measure.map_apply hm measurableSet_Icc, h1, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  · congr 1
    field_simp
    ring
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma nge_post {R : ℝ} (hR : 0 < R) {x y : Vec3} {σ : Sphere2} (hx : ‖x‖ < R) (hy : ‖y‖ < R / 10)
    (hσ : |inner ℝ (x + y) σ.1| ≤ 3 / 5 * ‖x + y‖) :
    ‖vPost x y σ.1‖ < 9 / 10 * R ∧ ‖wPost x y σ.1‖ < 9 / 10 * R := by
  have hn : ‖σ.1‖ = 1 := by
    have := σ.2
    simpa using this
  have hE : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have h1 : ‖vPost x y σ.1‖ ^ 2 = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 4 + ‖x - y‖ / 2 * inner ℝ (x + y) σ.1 := by
    unfold vPost
    rw [norm_add_sq_real, norm_smul, norm_smul, hn, inner_smul_left, inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have h2 : ‖wPost x y σ.1‖ ^ 2 = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 4 - ‖x - y‖ / 2 * inner ℝ (x + y) σ.1 := by
    unfold wPost
    rw [norm_sub_sq_real, norm_smul, norm_smul, hn, inner_smul_left, inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have h3 : |‖x - y‖ / 2 * inner ℝ (x + y) σ.1| ≤ 3 / 20 * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ ‖x - y‖ / 2 * (3 / 5 * ‖x + y‖) := mul_le_mul_of_nonneg_left hσ (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (‖x - y‖ - ‖x + y‖)]
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  have h6 : ‖x‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg x]
  have h7 : ‖y‖ ^ 2 < (R / 10) ^ 2 := by nlinarith [norm_nonneg y]
  constructor <;> refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_ <;> nlinarith

set_option maxHeartbeats 1000000 in
theorem nineGapExtend {R : ℝ} (hR : 0 < R) : ∃ K ≥ (1 : ℝ), ∀ f : Vec3 → ℝ, Measurable f →
    ∫⁻ v in Metric.ball (0 : Vec3) R, ENNReal.ofReal (f v ^ 2) ≤
      ENNReal.ofReal K * ((∫⁻ v in Metric.ball (0 : Vec3) (9 / 10 * R), ENNReal.ofReal (f v ^ 2)) +
        nineForm (Metric.ball 0 R) f) := by
  classical
  let B := Metric.ball (0 : Vec3) R
  let b := Metric.ball (0 : Vec3) (9 / 10 * R)
  have hbB : b ⊆ B := Metric.ball_subset_ball (by linarith)
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hbm : MeasurableSet b := Metric.isOpen_ball.measurableSet
  -- the weight
  let κ : ℝ → ℝ≥0∞ := (Iic (2 * R ^ 2)).indicator fun _ => 1
  have hκ : Measurable κ := measurable_const.indicator measurableSet_Iic
  let V := (volume (Metric.closedBall (0 : Vec3) (2 * R))).toReal
  have hVf : volume (Metric.closedBall (0 : Vec3) (2 * R)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let C := 4 * R * V
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have hw (v : Vec3) : ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * κ (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ENNReal.ofReal C := by
    calc _ ≤ ∫⁻ w : Vec3, (Metric.closedBall (0 : Vec3) (2 * R)).indicator (fun _ => ENNReal.ofReal (4 * R)) w := by
          refine lintegral_mono fun w => ?_
          by_cases hE : ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ 2 * R ^ 2
          · have h1 : ‖v‖ ≤ 2 * R := by nlinarith [norm_nonneg v, sq_nonneg ‖w‖]
            have h2 : ‖w‖ ≤ 2 * R := by nlinarith [norm_nonneg w, sq_nonneg ‖v‖]
            rw [indicator_of_mem (by simpa using h2)]
            unfold κ
            rw [indicator_of_mem (by exact hE), mul_one]
            apply ENNReal.ofReal_le_ofReal
            linarith [norm_sub_le v w]
          · unfold κ
            rw [indicator_of_notMem (by exact hE), mul_zero]
            exact bot_le
      _ = ENNReal.ofReal (4 * R) * volume (Metric.closedBall (0 : Vec3) (2 * R)) := by
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      _ = _ := by
          unfold C
          rw [ENNReal.ofReal_mul (p := 4 * R) (q := V) (by positivity),
            show ENNReal.ofReal V = volume (Metric.closedBall (0 : Vec3) (2 * R)) from ENNReal.ofReal_toReal hVf]
  -- the lower bound for the number of collisions
  let U := (volume (Metric.ball (0 : Vec3) (R / 10))).toReal
  have hUf : volume (Metric.ball (0 : Vec3) (R / 10)) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : Vec3) (R / 10)).measure_lt_top).ne
  have hU : 0 < U := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by positivity)⟩).ne' hUf
  let m := (8 / 10 * R) * (3 / 5) * U
  have hm : 0 < m := by unfold m; positivity
  let K := m⁻¹ * (4 * (4 * C + 1)) + 1
  refine ⟨K, by unfold K; nlinarith [mul_nonneg (inv_pos.mpr hm).le (by positivity : 0 ≤ 4 * (4 * C + 1))], fun f hf => ?_⟩
  let G : Vec3 → ℝ≥0∞ := b.indicator fun v => ENNReal.ofReal (f v ^ 2)
  have hG : Measurable G := Measurable.indicator (by fun_prop) hbm
  have hGi : ∫⁻ v, G v = ∫⁻ v in b, ENNReal.ofReal (f v ^ 2) := lintegral_indicator hbm _
  let T : Vec3 → Vec3 → Sphere2 → ℝ≥0∞ := fun v w σ => ENNReal.ofReal ‖v - w‖ *
      (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * ((G (vPost v w σ.1) + G (wPost v w σ.1)) + (G v + G w)))
  let S : Vec3 → Vec3 → Sphere2 → ℝ≥0∞ := fun v w σ => ENNReal.ofReal ‖v - w‖ *
      (if v ∈ B ∧ w ∈ B ∧ vPost v w σ.1 ∈ B ∧ wPost v w σ.1 ∈ B then ENNReal.ofReal (collDiff f v w σ.1 ^ 2) else 0)
  have hpost : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
  have hpost' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
  have hT : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => T q.1.1 q.1.2 q.2) := by
    have e1 := hG.comp hpost
    have e2 := hG.comp hpost'
    exact (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => κ (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2)).mul
        ((e1.add e2).add (by fun_prop)))
  have hex : ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, T v w σ ∂sphereProb ≤ 4 * ENNReal.ofReal C * ∫⁻ v, G v :=
    ngt_exchange hκ hG hw
  -- the bound at a point outside the smaller ball
  have hpt (x : Vec3) (hx : x ∈ B \ b) : ENNReal.ofReal m * ENNReal.ofReal (f x ^ 2) ≤
      ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, (S x y σ + T x y σ) * 4 ∂sphereProb := by
    have hx1 : ‖x‖ < R := by simpa [B] using hx.1
    have hx2 : 9 / 10 * R ≤ ‖x‖ := by simpa [b] using hx.2
    let c := ENNReal.ofReal (8 / 10 * R) * ENNReal.ofReal (f x ^ 2)
    calc ENNReal.ofReal m * ENNReal.ofReal (f x ^ 2)
        = ∫⁻ y in Metric.ball (0 : Vec3) (R / 10), c * ENNReal.ofReal (3 / 5) := by
          rw [setLIntegral_const]
          unfold m c
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hUf]
          ring
      _ ≤ ∫⁻ y in Metric.ball (0 : Vec3) (R / 10), ∫⁻ σ : Sphere2, (S x y σ + T x y σ) * 4 ∂sphereProb := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
          have hy1 : ‖y‖ < R / 10 := by simpa using hy
          have hne : x + y ≠ 0 := by
            intro h0
            have h1 : x = -y := eq_neg_of_add_eq_zero_left h0
            rw [h1, norm_neg] at hx2
            linarith
          let A := {σ : Sphere2 | |inner ℝ (x + y) σ.1| ≤ 3 / 5 * ‖x + y‖}
          have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
          rw [← nge_cap hne, ← setLIntegral_const A c]
          refine le_trans (setLIntegral_mono' hA fun σ hσ => ?_) (setLIntegral_le_lintegral A _)
          obtain ⟨h1, h2⟩ := nge_post hR hx1 hy1 hσ
          have m1 : vPost x y σ.1 ∈ b := by simpa [b] using h1
          have m2 : wPost x y σ.1 ∈ b := by simpa [b] using h2
          have m3 : y ∈ b := by
            simp only [b, Metric.mem_ball, dist_zero_right]
            linarith
          have hd : 8 / 10 * R ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
          have hE : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * R ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
          unfold S T c
          rw [if_pos ⟨hx.1, hbB m3, hbB m1, hbB m2⟩]
          have hκ1 : κ (‖x‖ ^ 2 + ‖y‖ ^ 2) = 1 := by
            unfold κ
            exact indicator_of_mem (by exact hE) _
          rw [hκ1, one_mul, ← mul_add, mul_assoc]
          refine mul_le_mul (ENNReal.ofReal_le_ofReal hd) ?_ bot_le bot_le
          have g1 : G (vPost x y σ.1) = ENNReal.ofReal (f (vPost x y σ.1) ^ 2) := indicator_of_mem m1 _
          have g2 : G (wPost x y σ.1) = ENNReal.ofReal (f (wPost x y σ.1) ^ 2) := indicator_of_mem m2 _
          have g3 : G y = ENNReal.ofReal (f y ^ 2) := indicator_of_mem m3 _
          calc ENNReal.ofReal (f x ^ 2)
              ≤ ENNReal.ofReal (((f (vPost x y σ.1) ^ 2 + f (wPost x y σ.1) ^ 2) +
                  (f y ^ 2 + collDiff f x y σ.1 ^ 2)) * 4) := by
                apply ENNReal.ofReal_le_ofReal
                have h3 := ngt_sq (f (vPost x y σ.1)) (f (wPost x y σ.1)) (f y) (collDiff f x y σ.1)
                have h4 : f (vPost x y σ.1) + f (wPost x y σ.1) - f y - collDiff f x y σ.1 = f x := by
                  unfold collDiff
                  ring
                rw [h4] at h3
                linarith
            _ = ((G (vPost x y σ.1) + G (wPost x y σ.1)) + (G y + ENNReal.ofReal (collDiff f x y σ.1 ^ 2))) * 4 := by
                rw [ENNReal.ofReal_mul (by positivity), ngt_ofReal_sum, g1, g2, g3]
                norm_num
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ bot_le
                calc _ = ENNReal.ofReal (collDiff f x y σ.1 ^ 2) + ((G (vPost x y σ.1) + G (wPost x y σ.1)) + (0 + G y)) := by ring
                  _ ≤ _ := by gcongr; exact bot_le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hsum : ENNReal.ofReal m * ∫⁻ x in B \ b, ENNReal.ofReal (f x ^ 2) ≤
      4 * (nineForm B f + 4 * ENNReal.ofReal C * ∫⁻ v, G v) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    calc _ ≤ ∫⁻ x in B \ b, ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, (S x y σ + T x y σ) * 4 ∂sphereProb :=
          setLIntegral_mono' (hBm.diff hbm) hpt
      _ ≤ ∫⁻ x : Vec3, ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, (S x y σ + T x y σ) * 4 ∂sphereProb := setLIntegral_le_lintegral _ _
      _ = ((∫⁻ x : Vec3, ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, S x y σ ∂sphereProb) +
            ∫⁻ x : Vec3, ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, T x y σ ∂sphereProb) * 4 := by
          rw [← ngt_triple_add hT, mul_comm, ← ngt_triple_mul (by norm_num)]
          refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => mul_comm _ _
      _ ≤ ((∫⁻ x : Vec3, ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, S x y σ ∂sphereProb) + 4 * ENNReal.ofReal C * ∫⁻ v, G v) * 4 := by
          gcongr
      _ = _ := mul_comm _ _
  have hout : ∫⁻ x in B \ b, ENNReal.ofReal (f x ^ 2) ≤
      ENNReal.ofReal m⁻¹ * (4 * (nineForm B f + 4 * ENNReal.ofReal C * ∫⁻ v, G v)) := by
    calc _ = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m * ∫⁻ x in B \ b, ENNReal.ofReal (f x ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hm).le, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum bot_le
  have hsplit : ∫⁻ x in B, ENNReal.ofReal (f x ^ 2) ≤
      (∫⁻ x in b, ENNReal.ofReal (f x ^ 2)) + ∫⁻ x in B \ b, ENNReal.ofReal (f x ^ 2) := by
    have h1 : B ⊆ b ∪ (B \ b) := fun x hx => by
      by_cases h : x ∈ b
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    exact (lintegral_mono_set h1).trans (lintegral_union_le _ _ _)
  let X := ∫⁻ x in b, ENNReal.ofReal (f x ^ 2)
  let Y := nineForm B f
  change _ ≤ ENNReal.ofReal K * (X + Y)
  rw [hGi] at hout
  refine hsplit.trans ((add_le_add_right hout X).trans ?_)
  have hK : ENNReal.ofReal K = ENNReal.ofReal m⁻¹ * (4 * (4 * ENNReal.ofReal C + 1)) + 1 := by
    unfold K
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one]
    norm_num
  rw [hK]
  calc _ ≤ X + ENNReal.ofReal m⁻¹ * (4 * (Y + 4 * ENNReal.ofReal C * X)) +
        (Y + ENNReal.ofReal m⁻¹ * (4 * (4 * ENNReal.ofReal C * Y + X))) := le_add_of_nonneg_right bot_le
    _ = _ := by ring

end DiffusionWaves
