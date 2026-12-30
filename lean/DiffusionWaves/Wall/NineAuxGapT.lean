-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxB

public import GasFollowsEuler.Steps.HellingerAux

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- Integrals over collisions with a weight that depends only on the energy. -/

lemma ngt_triple_add {S T : Vec3 → Vec3 → Sphere2 → ℝ≥0∞} (hT : Measurable fun q : (Vec3 × Vec3) × Sphere2 => T q.1.1 q.1.2 q.2) :
    ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (S v w σ + T v w σ) ∂sphereProb =
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, S v w σ ∂sphereProb) +
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, T v w σ ∂sphereProb := by
  have h2 : Measurable (fun q : Vec3 × Vec3 => ∫⁻ σ, T q.1 q.2 σ ∂sphereProb) := hT.lintegral_prod_right'
  have h3 : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ, T v w σ ∂sphereProb) := h2.lintegral_prod_right'
  rw [← lintegral_add_right _ h3]
  refine lintegral_congr fun v => ?_
  have m1 : Measurable (fun w => ∫⁻ σ, T v w σ ∂sphereProb) := h2.comp measurable_prodMk_left
  rw [← lintegral_add_right _ m1]
  refine lintegral_congr fun w => ?_
  have m2 : Measurable (fun σ => T v w σ) := hT.comp (measurable_prodMk_left (x := (v, w)))
  rw [← lintegral_add_right _ m2]

lemma ngt_triple_mul {T : Vec3 → Vec3 → Sphere2 → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, c * T v w σ ∂sphereProb =
      c * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, T v w σ ∂sphereProb := by
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun v => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_const_mul' _ _ hc]

lemma ngt_exchange {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) {C : ℝ≥0∞}
    (hC : ∀ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * κ (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ C) :
    ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
      (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * ((G (vPost v w σ.1) + G (wPost v w σ.1)) + (G v + G w))) ∂sphereProb ≤
        4 * C * ∫⁻ v, G v := by
  let A : Vec3 → Vec3 → ℝ≥0∞ := fun v w => ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * (G v + G w))
  have hA : Measurable (Function.uncurry A) := by
    unfold A Function.uncurry
    fun_prop
  have h1 : ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * G v) ≤ C * ∫⁻ v, G v := by
    rw [← lintegral_const_mul _ hG]
    refine lintegral_mono fun v => ?_
    calc _ = ∫⁻ w : Vec3, (ENNReal.ofReal ‖v - w‖ * κ (‖v‖ ^ 2 + ‖w‖ ^ 2)) * G v :=
          lintegral_congr fun w => (mul_assoc _ _ _).symm
      _ = (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * κ (‖v‖ ^ 2 + ‖w‖ ^ 2)) * G v :=
          lintegral_mul_const _ (by fun_prop)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC v) bot_le
  have h2 : ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * G w) ≤ C * ∫⁻ v, G v := by
    rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
    refine le_trans (le_of_eq ?_) h1
    refine lintegral_congr fun v => lintegral_congr fun w => ?_
    rw [norm_sub_rev, add_comm (‖w‖ ^ 2)]
  have h3 : ∫⁻ v : Vec3, ∫⁻ w : Vec3, A v w ≤ 2 * C * ∫⁻ v, G v := by
    calc _ = (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * G v)) +
          ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * G w) := by
          have hA1 : Measurable (Function.uncurry fun v w : Vec3 =>
              ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * G v)) := by
            unfold Function.uncurry
            fun_prop
          have hA2 : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * G v)) :=
            hA1.lintegral_prod_right'
          rw [← lintegral_add_left hA2]
          refine lintegral_congr fun v => ?_
          rw [← lintegral_add_left (by fun_prop)]
          refine lintegral_congr fun w => ?_
          unfold A
          ring
      _ ≤ C * (∫⁻ v, G v) + C * ∫⁻ v, G v := add_le_add h1 h2
      _ = _ := by ring
  have h4 : ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
      (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * (G (vPost v w σ.1) + G (wPost v w σ.1))) ∂sphereProb = ∫⁻ v : Vec3, ∫⁻ w : Vec3, A v w := by
    have h := collision_exchange_lintegral
      (fun _ _ v' w' => κ (‖v'‖ ^ 2 + ‖w'‖ ^ 2) * (G v' + G w')) (by fun_prop)
    calc _ = _ := by
          refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
          rw [← norm_sq_vPost_add_wPost v w σ]
      _ = _ := h
      _ = _ := by
          refine lintegral_congr fun v => lintegral_congr fun w => ?_
          rw [lintegral_const, measure_univ, mul_one]
  have h5 : ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ _σ : Sphere2, A v w ∂sphereProb = ∫⁻ v : Vec3, ∫⁻ w : Vec3, A v w := by
    refine lintegral_congr fun v => lintegral_congr fun w => ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hA3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => A q.1.1 q.1.2) := by
    unfold A
    fun_prop
  calc _ = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (ENNReal.ofReal ‖v - w‖ *
      (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * (G (vPost v w σ.1) + G (wPost v w σ.1))) + A v w) ∂sphereProb := by
        refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
        unfold A
        ring
    _ = (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
      (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * (G (vPost v w σ.1) + G (wPost v w σ.1))) ∂sphereProb) +
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ _σ : Sphere2, A v w ∂sphereProb :=
        ngt_triple_add (T := fun v w _ => A v w) hA3
    _ ≤ 2 * C * (∫⁻ v, G v) + 2 * C * ∫⁻ v, G v := by
        rw [h4, h5]
        exact add_le_add h3 h3
    _ = _ := by ring

lemma ngt_sq (x y z t : ℝ) : (x + y - z - t) ^ 2 ≤ 4 * ((x ^ 2 + y ^ 2) + (z ^ 2 + t ^ 2)) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (z - t), sq_nonneg (x + z), sq_nonneg (x + t), sq_nonneg (y + z), sq_nonneg (y + t)]

lemma ngt_ofReal_sum (x y z t : ℝ) : ENNReal.ofReal ((x ^ 2 + y ^ 2) + (z ^ 2 + t ^ 2)) =
    (ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (y ^ 2)) + (ENNReal.ofReal (z ^ 2) + ENNReal.ofReal (t ^ 2)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

lemma ngt_exp (v : Vec3) : Real.exp (-‖v‖ ^ 2 / 20) ≤ 60 ^ 3 * ang v ^ (-(6 : ℝ)) := by
  have h1 : 1 + ‖v‖ ^ 2 / 60 ≤ Real.exp (‖v‖ ^ 2 / 60) := by
    have := Real.add_one_le_exp (‖v‖ ^ 2 / 60)
    linarith
  have h2 : ang v ^ 2 / 60 ≤ Real.exp (‖v‖ ^ 2 / 60) := by
    rw [ang_sq]
    linarith
  have h3 : (ang v ^ 2 / 60) ^ 3 ≤ Real.exp (‖v‖ ^ 2 / 20) := by
    refine (pow_le_pow_left₀ (by positivity) h2 3).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ha := ang_pos v
  have h4 : ang v ^ (-(6 : ℝ)) = (ang v ^ 6)⁻¹ := by
    rw [Real.rpow_neg ha.le]
    norm_cast
  rw [h4, show -‖v‖ ^ 2 / 20 = -(‖v‖ ^ 2 / 20) by ring, Real.exp_neg, ← div_eq_mul_inv]
  rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  calc ang v ^ 6 / 60 ^ 3 = (ang v ^ 2 / 60) ^ 3 := by ring
    _ ≤ _ := h3

lemma ngt_weight : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ *
    ENNReal.ofReal (4 * Real.exp (-(‖v‖ ^ 2 + ‖w‖ ^ 2) / 20)) ≤ ENNReal.ofReal C := by
  have hi : Integrable (fun w : Vec3 => ang w ^ (-(5 : ℝ))) := integrable_ang_rpow_neg (by norm_num)
  have h0 (w : Vec3) : 0 ≤ ang w ^ (-(5 : ℝ)) := Real.rpow_nonneg (ang_pos w).le _
  refine ⟨8 * 60 ^ 6 * (∫ w : Vec3, ang w ^ (-(5 : ℝ))) + 1, ?_, fun v => ?_⟩
  · have h00 : 0 ≤ ∫ w : Vec3, ang w ^ (-(5 : ℝ)) := integral_nonneg fun w => h0 w
    positivity
  calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (8 * 60 ^ 6 * ang w ^ (-(5 : ℝ))) := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have h1 := ngt_exp v
        have h2 := ngt_exp w
        have h3 := norm_sub_le_two_ang_mul v w
        have e1 : Real.exp (-(‖v‖ ^ 2 + ‖w‖ ^ 2) / 20) = Real.exp (-‖v‖ ^ 2 / 20) * Real.exp (-‖w‖ ^ 2 / 20) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have e2 (x : Vec3) : ang x * ang x ^ (-(6 : ℝ)) = ang x ^ (-(5 : ℝ)) := by
          nth_rewrite 1 [← Real.rpow_one (ang x)]
          rw [← Real.rpow_add (ang_pos x)]
          norm_num
        have h4 : ang v ^ (-(5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by norm_num)
        have p1 := ang_pos v
        have p2 := ang_pos w
        have p3 := Real.exp_pos (-‖v‖ ^ 2 / 20)
        have p4 := Real.exp_pos (-‖w‖ ^ 2 / 20)
        rw [e1]
        calc ‖v - w‖ * (4 * (Real.exp (-‖v‖ ^ 2 / 20) * Real.exp (-‖w‖ ^ 2 / 20)))
            ≤ (2 * ang v * ang w) * (4 * ((60 ^ 3 * ang v ^ (-(6 : ℝ))) * (60 ^ 3 * ang w ^ (-(6 : ℝ))))) := by
              gcongr
          _ = 8 * 60 ^ 6 * ((ang v * ang v ^ (-(6 : ℝ))) * (ang w * ang w ^ (-(6 : ℝ)))) := by ring
          _ = 8 * 60 ^ 6 * (ang v ^ (-(5 : ℝ)) * ang w ^ (-(5 : ℝ))) := by rw [e2, e2]
          _ ≤ 8 * 60 ^ 6 * (1 * ang w ^ (-(5 : ℝ))) := by
              have := h0 w
              gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (8 * 60 ^ 6 * ∫ w : Vec3, ang w ^ (-(5 : ℝ))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (Eventually.of_forall fun w => mul_nonneg (by norm_num) (h0 w)), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

lemma ngt_std (v w : Vec3) : stdGas v * stdGas w ≤ Real.exp (-(‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) := by
  have h1 (x : Vec3) : stdGas x ≤ Real.exp (-‖x‖ ^ 2 / 2) := by
    unfold stdGas maxwellian
    rw [sub_zero, one_mul, mul_one, mul_one]
    have h2 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three]) (by norm_num)
    exact mul_le_of_le_one_left (Real.exp_pos _).le h2
  calc _ ≤ Real.exp (-‖v‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) :=
        mul_le_mul (h1 v) (h1 w) (HellingerAux.std_pos w).le (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

set_option maxHeartbeats 1000000 in
/-- For a function that vanishes outside a large ball, the collisions that leave the ball have a very small weight. -/
theorem nineGapTail : ∃ K > (0 : ℝ), ∀ (l : ℝ) (h : Vec3 → ℝ), Measurable h → 0 < l →
    (∀ v, v ∉ Metric.ball (0 : Vec3) l → h v = 0) →
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
        ENNReal.ofReal (stdGas v * stdGas w * collDiff h v w σ.1 ^ 2) ∂sphereProb ≤
      nineForm (Metric.ball 0 l) h +
        ENNReal.ofReal (K * Real.exp (-(9 / 20) * l ^ 2)) * ∫⁻ v, ENNReal.ofReal (h v ^ 2) := by
  classical
  obtain ⟨C, hC, hw⟩ := ngt_weight
  refine ⟨4 * C, by positivity, fun l h hh hl hz => ?_⟩
  let ε := Real.exp (-(9 / 20) * l ^ 2)
  let κ : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal (4 * Real.exp (-E / 20))
  let G : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (h v ^ 2)
  have hκ : Measurable κ := by unfold κ; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hex := ngt_exchange hκ hG hw
  let T : Vec3 → Vec3 → Sphere2 → ℝ≥0∞ := fun v w σ => ENNReal.ofReal ‖v - w‖ *
      (κ (‖v‖ ^ 2 + ‖w‖ ^ 2) * ((G (vPost v w σ.1) + G (wPost v w σ.1)) + (G v + G w)))
  have hpost : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
  have hpost' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
  have hT : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => T q.1.1 q.1.2 q.2) := by
    have e1 := hG.comp hpost
    have e2 := hG.comp hpost'
    exact (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => κ (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2)).mul
        ((e1.add e2).add (by fun_prop)))
  let S : Vec3 → Vec3 → Sphere2 → ℝ≥0∞ := fun v w σ => ENNReal.ofReal ‖v - w‖ *
      (if v ∈ Metric.ball (0 : Vec3) l ∧ w ∈ Metric.ball (0 : Vec3) l ∧ vPost v w σ.1 ∈ Metric.ball (0 : Vec3) l ∧
        wPost v w σ.1 ∈ Metric.ball (0 : Vec3) l then ENNReal.ofReal (collDiff h v w σ.1 ^ 2) else 0)
  have hpt (v w : Vec3) (σ : Sphere2) : ENNReal.ofReal ‖v - w‖ *
      ENNReal.ofReal (stdGas v * stdGas w * collDiff h v w σ.1 ^ 2) ≤ S v w σ + ENNReal.ofReal ε * T v w σ := by
    have hs := ngt_std v w
    have hs0 : 0 ≤ stdGas v * stdGas w := mul_nonneg (HellingerAux.std_pos v).le (HellingerAux.std_pos w).le
    by_cases hB : v ∈ Metric.ball (0 : Vec3) l ∧ w ∈ Metric.ball (0 : Vec3) l ∧ vPost v w σ.1 ∈ Metric.ball (0 : Vec3) l ∧
        wPost v w σ.1 ∈ Metric.ball (0 : Vec3) l
    · refine le_trans ?_ (le_add_of_nonneg_right bot_le)
      unfold S
      rw [if_pos hB]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
      refine mul_le_of_le_one_left (sq_nonneg _) (hs.trans ?_)
      rw [Real.exp_le_one_iff]
      have := sq_nonneg ‖v‖
      have := sq_nonneg ‖w‖
      linarith
    · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      have hE : l ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
        have he := norm_sq_vPost_add_wPost v w σ
        by_contra hlt
        push Not at hlt
        apply hB
        simp only [Metric.mem_ball, dist_zero_right]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          refine lt_of_pow_lt_pow_left₀ 2 hl.le ?_ <;>
          nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖vPost v w σ.1‖, sq_nonneg ‖wPost v w σ.1‖]
      unfold T
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      unfold κ G
      rw [← ngt_ofReal_sum, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have h1 : Real.exp (-(‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) ≤ ε * Real.exp (-(‖v‖ ^ 2 + ‖w‖ ^ 2) / 20) := by
        unfold ε
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      have h2 : collDiff h v w σ.1 ^ 2 ≤ 4 * ((h (vPost v w σ.1) ^ 2 + h (wPost v w σ.1) ^ 2) + (h v ^ 2 + h w ^ 2)) :=
        ngt_sq _ _ _ _
      calc _ ≤ (ε * Real.exp (-(‖v‖ ^ 2 + ‖w‖ ^ 2) / 20)) *
            (4 * ((h (vPost v w σ.1) ^ 2 + h (wPost v w σ.1) ^ 2) + (h v ^ 2 + h w ^ 2))) :=
            mul_le_mul (hs.trans h1) h2 (sq_nonneg _) (by unfold ε; positivity)
        _ = _ := by ring
  calc _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (S v w σ + ENNReal.ofReal ε * T v w σ) ∂sphereProb :=
        lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => hpt v w σ
    _ = (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, S v w σ ∂sphereProb) +
          ENNReal.ofReal ε * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, T v w σ ∂sphereProb := by
        rw [← ngt_triple_mul ENNReal.ofReal_ne_top]
        exact ngt_triple_add (T := fun v w σ => ENNReal.ofReal ε * T v w σ) (hT.const_mul _)
    _ ≤ nineForm (Metric.ball 0 l) h + ENNReal.ofReal ε * (4 * ENNReal.ofReal C * ∫⁻ v, G v) := by
        refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left hex bot_le)
        rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by norm_num]
        change _ + ENNReal.ofReal ε * (4 * ENNReal.ofReal C * ∫⁻ v, G v) =
          _ + 4 * ENNReal.ofReal C * ENNReal.ofReal ε * ∫⁻ v, G v
        ring

end DiffusionWaves
