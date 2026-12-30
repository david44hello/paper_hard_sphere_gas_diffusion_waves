-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxGam

import Mathlib.Tactic

@[expose] public section

/-! # The operator `Γ` in square mean, and both operators on functions of `(t, x, v)` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma ang8_int : ∃ I : ℝ, 0 < I ∧ (∫⁻ v, ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2) ≤ ENNReal.ofReal I := by
  have hlt := lintegral_ang_rpow_neg_lt_top (by norm_num : (3 : ℝ) < 5)
  refine ⟨(∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(5 : ℝ)))).toReal + 1, by positivity, ?_⟩
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hlt.ne]
  refine le_add_right (le_of_eq (lintegral_congr fun v => ?_))
  have hv := ang_pos v
  unfold wE
  rw [← ENNReal.ofReal_pow (wt_pos 4 v).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold wt
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_add hv]
  norm_num

lemma ang3_rn (G : Vec3 → ℝ≥0∞) : (∫⁻ w, ENNReal.ofReal (ang w ^ 3) * G w ^ 2) ≤ ENNReal.ofReal (nu0 ^ 3)⁻¹ * ∫⁻ w, rn 3 w * G w ^ 2 := by
  have hn := nu0_pos
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  have hw := ang_pos w
  unfold rn
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (nu0_ang w) 3

/-- The gain term of `Γ` in square mean. -/
lemma gQ_sq : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, rn 1 v * gQ (wE 4) G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rn 3 w * G w ^ 2 := by
  obtain ⟨C, hC, h⟩ := sE_mom
  obtain ⟨I, hI, hI'⟩ := ang8_int
  have hn := nu0_pos
  have hn1 := nu1_pos
  have hA := kA_pos
  have hwm := wE_meas 4
  have hsm := sE_meas
  have hnm := nuM_meas
  have hang := measurable_ang
  set c₁ := 4 * Real.sqrt kA * nu1 ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by have := Real.sqrt_pos.mpr hA; positivity
  refine ⟨C * (c₁ * I * (nu0 ^ 3)⁻¹), by positivity, fun G hG => ?_⟩
  let X : Vec3 → ℝ≥0∞ := fun v => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * (sE w * (wE 4 (vPost v w σ.1) ^ 2 * G (wPost v w σ.1) ^ 2)) ∂sphereProb
  have hcs : ∀ v, gQ (wE 4) G v ^ 2 ≤ ENNReal.ofReal (C * nuM v) * X v := fun v => by
    have hv : Measurable fun q : Vec3 × Sphere2 => vPost v q.1 q.2.1 := by unfold vPost; fun_prop
    have hw : Measurable fun q : Vec3 × Sphere2 => wPost v q.1 q.2.1 := by unfold wPost; fun_prop
    have h1 : Measurable fun q : Vec3 × Sphere2 => wE 4 (vPost v q.1 q.2.1) := hwm.comp hv
    have h2 : Measurable fun q : Vec3 × Sphere2 => G (wPost v q.1 q.2.1) := hG.comp hw
    have hk : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖ * sE q.1 := by fun_prop
    have h3 := cs_weight (μ := volume.prod sphereProb) hk (W := fun _ => (1 : ℝ≥0∞)) measurable_const (h1.mul h2) (fun _ => one_ne_zero)
      (fun _ => ENNReal.one_ne_top)
    have e1 : (∫⁻ q : Vec3 × Sphere2, ENNReal.ofReal ‖v - q.1‖ * sE q.1 * (wE 4 (vPost v q.1 q.2.1) * G (wPost v q.1 q.2.1)) ∂(volume.prod sphereProb)) =
        gQ (wE 4) G v := by
      have hm : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖ * sE q.1 * (wE 4 (vPost v q.1 q.2.1) * G (wPost v q.1 q.2.1)) := by fun_prop
      rw [lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun w => lintegral_congr fun σ => mul_assoc _ _ _
    have e2 : (∫⁻ q : Vec3 × Sphere2, ENNReal.ofReal ‖v - q.1‖ * sE q.1 * 1 ∂(volume.prod sphereProb)) = nE sE v := by
      have hm : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖ * sE q.1 * 1 := by fun_prop
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun w => ?_
      change (∫⁻ _σ : Sphere2, ENNReal.ofReal ‖v - w‖ * sE w * 1 ∂sphereProb) = _
      rw [lintegral_const, measure_univ, mul_one, mul_one]
    have e3 : (∫⁻ q : Vec3 × Sphere2, ENNReal.ofReal ‖v - q.1‖ * sE q.1 * ((1 : ℝ≥0∞)⁻¹ * (wE 4 (vPost v q.1 q.2.1) * G (wPost v q.1 q.2.1)) ^ 2) ∂(volume.prod sphereProb)) =
        X v := by
      have hm : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖ * sE q.1 * ((1 : ℝ≥0∞)⁻¹ * (wE 4 (vPost v q.1 q.2.1) * G (wPost v q.1 q.2.1)) ^ 2) := by
        fun_prop
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun w => lintegral_congr fun σ => ?_
      rw [inv_one, one_mul, mul_pow]; ring
    simp only [Pi.mul_apply] at h3
    rw [e1, e2, e3] at h3
    exact h3.trans (mul_le_mul_left (h v) _)
  have hF : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => ENNReal.ofReal (nuM q.1.1 ^ 2) * (sE q.1.2 * (wE 4 q.2.1 ^ 2 * G q.2.2 ^ 2)) := by fun_prop
  have hex := collision_exchange_lintegral (fun v w v' w' => ENNReal.ofReal (nuM v ^ 2) * (sE w * (wE 4 v' ^ 2 * G w' ^ 2))) hF
  have hX : (∫⁻ v, ENNReal.ofReal (nuM v ^ 2) * X v) ≤ ENNReal.ofReal (c₁ * I * (nu0 ^ 3)⁻¹) * ∫⁻ w, rn 3 w * G w ^ 2 := by
    calc _ = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
          (ENNReal.ofReal (nuM v ^ 2) * (sE w * (wE 4 (vPost v w σ.1) ^ 2 * G (wPost v w σ.1) ^ 2))) ∂sphereProb := by
          refine lintegral_congr fun v => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun σ => by ring
      _ = _ := hex
      _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal c₁ * ((ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2) * (ENNReal.ofReal (ang w ^ 3) * G w ^ 2)) := by
          refine lintegral_mono fun v => lintegral_mono fun w => ?_
          have hv := one_le_ang v
          have hw := one_le_ang w
          have hb : ∀ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (ENNReal.ofReal (nuM (vPost v w σ.1) ^ 2) * (sE (wPost v w σ.1) * (wE 4 v ^ 2 * G w ^ 2))) ≤
              ENNReal.ofReal (c₁ * (ang v ^ 3 * ang w ^ 3)) * (wE 4 v ^ 2 * G w ^ 2) := fun σ => by
            unfold sE
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have h1 : ang (vPost v w σ.1) ^ 2 ≤ 2 * (ang v ^ 2 * ang w ^ 2) := by
              have h2 := ang_post v w σ
              have h3 := sq_nonneg (ang (wPost v w σ.1))
              have hv2 : 1 ≤ ang v ^ 2 := one_le_pow₀ hv
              have hw2 : 1 ≤ ang w ^ 2 := one_le_pow₀ hw
              nlinarith
            have h4 : nuM (vPost v w σ.1) ^ 2 ≤ nu1 ^ 2 * (2 * (ang v ^ 2 * ang w ^ 2)) := by
              calc _ ≤ (nu1 * ang (vPost v w σ.1)) ^ 2 := pow_le_pow_left₀ (nuM_pos _).le (nuM_le _) 2
                _ = nu1 ^ 2 * ang (vPost v w σ.1) ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
            calc _ ≤ (2 * ang v * ang w) * (nu1 ^ 2 * (2 * (ang v ^ 2 * ang w ^ 2))) * Real.sqrt kA :=
                  mul_le_mul (mul_le_mul (norm_sub_le_ang v w) h4 (sq_nonneg _) (by positivity)) (sM_le _) (sM_pos _).le (by positivity)
              _ = _ := by rw [hc₁]; ring
          refine (lintegral_mono hb).trans (le_of_eq ?_)
          have e4 : ENNReal.ofReal (c₁ * (ang v ^ 3 * ang w ^ 3)) = ENNReal.ofReal c₁ * (ENNReal.ofReal (ang v ^ 3) * ENNReal.ofReal (ang w ^ 3)) := by
            rw [ENNReal.ofReal_mul (p := c₁) hc₁0.le, ENNReal.ofReal_mul (p := ang v ^ 3) (by positivity)]
          rw [lintegral_const, measure_univ, mul_one, e4]
          ring
      _ = ENNReal.ofReal c₁ * ((∫⁻ v, ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2) * ∫⁻ w, ENNReal.ofReal (ang w ^ 3) * G w ^ 2) := by
          have m1 : Measurable fun v => ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2 := by fun_prop
          rw [← lintegral_mul_const _ m1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v => ?_
          have m2 : Measurable fun w => ENNReal.ofReal (ang w ^ 3) * G w ^ 2 := by fun_prop
          rw [← lintegral_const_mul _ m2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal I * (ENNReal.ofReal (nu0 ^ 3)⁻¹ * ∫⁻ w, rn 3 w * G w ^ 2)) := by
          gcongr
          exact ang3_rn G
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc₁0.le, ← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ∫⁻ v, ENNReal.ofReal C * (ENNReal.ofReal (nuM v ^ 2) * X v) := by
        refine lintegral_mono fun v => ?_
        have hv := nuM_pos v
        calc _ ≤ rn 1 v * (ENNReal.ofReal (C * nuM v) * X v) := mul_le_mul_right (hcs v) _
          _ = _ := by
              unfold rn
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le]
              congr 2; ring
    _ = ENNReal.ofReal C * ∫⁻ v, ENNReal.ofReal (nuM v ^ 2) * X v := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * _ := mul_le_mul_right hX _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]

/-- The loss term in which the two factors are exchanged. -/
lemma nS_sq : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, rn 1 v * (wE 4 v * nS G v) ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rn 3 w * G w ^ 2 := by
  obtain ⟨C, hC, h⟩ := sE_mom
  obtain ⟨I, hI, hI'⟩ := ang8_int
  have hn := nu0_pos
  have hn1 := nu1_pos
  have hs := Real.sqrt_pos.mpr kA_pos
  have hwm := wE_meas 4
  have hsm := sE_meas
  have hang := measurable_ang
  set c₁ := 2 * Real.sqrt kA with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨C * nu1 ^ 2 * c₁ * I * (nu0 ^ 3)⁻¹, by positivity, fun G hG => ?_⟩
  set J := ∫⁻ w, ENNReal.ofReal (ang w ^ 3) * G w ^ 2 with hJ
  have hcs : ∀ v, nS G v ^ 2 ≤ ENNReal.ofReal (C * nuM v) * (ENNReal.ofReal (c₁ * ang v) * J) := fun v => by
    have hk : Measurable fun w : Vec3 => ENNReal.ofReal ‖v - w‖ * sE w := by fun_prop
    have h1 := cs_weight (μ := volume) hk (W := fun _ : Vec3 => (1 : ℝ≥0∞)) measurable_const hG (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)
    simp only [mul_one, inv_one, one_mul] at h1
    have e1 : (∫⁻ w, ENNReal.ofReal ‖v - w‖ * sE w * G w) = nS G v := lintegral_congr fun w => mul_assoc _ _ _
    rw [e1] at h1
    refine h1.trans (mul_le_mul' (h v) ?_)
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    have hv := ang_pos v
    have hw := one_le_ang w
    unfold sE
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc _ ≤ (2 * ang v * ang w) * Real.sqrt kA := mul_le_mul (norm_sub_le_ang v w) (sM_le w) (sM_pos w).le (by positivity)
      _ = 2 * Real.sqrt kA * ang v * ang w ^ 1 := by ring
      _ ≤ 2 * Real.sqrt kA * ang v * ang w ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by norm_num)) (by positivity)
  calc _ ≤ ∫⁻ v, ENNReal.ofReal (C * nu1 ^ 2 * c₁) * ((ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2) * J) := by
        refine lintegral_mono fun v => ?_
        have hv := ang_pos v
        have hnv := nuM_pos v
        calc _ ≤ rn 1 v * (wE 4 v ^ 2 * (ENNReal.ofReal (C * nuM v) * (ENNReal.ofReal (c₁ * ang v) * J))) := by
              rw [mul_pow]; gcongr; exact hcs v
          _ = (rn 1 v * ENNReal.ofReal (C * nuM v) * ENNReal.ofReal (c₁ * ang v)) * (wE 4 v ^ 2 * J) := by ring
          _ ≤ (ENNReal.ofReal (C * nu1 ^ 2 * c₁) * ENNReal.ofReal (ang v ^ 3)) * (wE 4 v ^ 2 * J) := by
              refine mul_le_mul_left ?_ _
              unfold rn
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc nuM v ^ 1 * (C * nuM v) * (c₁ * ang v) = C * c₁ * ang v * nuM v ^ 2 := by ring
                _ ≤ C * c₁ * ang v * (nu1 * ang v) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnv.le (nuM_le v) 2) (by positivity)
                _ = _ := by ring
          _ = _ := by ring
    _ = ENNReal.ofReal (C * nu1 ^ 2 * c₁) * ((∫⁻ v, ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2) * J) := by
        have m1 : Measurable fun v => ENNReal.ofReal (ang v ^ 3) * wE 4 v ^ 2 := by fun_prop
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ m1]
    _ ≤ ENNReal.ofReal (C * nu1 ^ 2 * c₁) * (ENNReal.ofReal I * (ENNReal.ofReal (nu0 ^ 3)⁻¹ * ∫⁻ w, rn 3 w * G w ^ 2)) := by
        gcongr; exact ang3_rn G
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The operator `Γ` in square mean. -/
lemma gT_sq : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, rn 1 v * gT G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rn 3 w * G w ^ 2 := by
  obtain ⟨C, hC, h⟩ := sE_mom
  obtain ⟨C₁, hC₁, h₁⟩ := gQ_sq
  obtain ⟨C₂, hC₂, h₂⟩ := nS_sq
  have hwm := wE_meas 4
  have hsm := sE_meas
  have hr1 := rn_meas 1
  refine ⟨12 * (C₁ + (C ^ 2 + C₂)), by positivity, fun G hG => ?_⟩
  have hnSm : ∀ {F : Vec3 → ℝ≥0∞}, Measurable F → Measurable (nS F) := fun hF => nE_meas (hsm.mul hF)
  have hgm : Measurable (gQ (wE 4) G) := by
    have hm : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        (sE q.1.2 * (wE 4 (vPost q.1.1 q.1.2 q.2.1) * G (wPost q.1.1 q.1.2 q.2.1))) :=
      (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
        ((hsm.comp measurable_fst.snd).mul ((hwm.comp post_meas).mul (hG.comp post_meas')))
    have hm1 : Measurable fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, ENNReal.ofReal ‖q.1 - q.2‖ *
        (sE q.2 * (wE 4 (vPost q.1 q.2 σ.1) * G (wPost q.1 q.2 σ.1))) ∂sphereProb := Measurable.lintegral_prod_right' hm
    exact Measurable.lintegral_prod_right' hm1
  have hS1 := hnSm hwm
  have hS2 := hnSm hG
  set J := ∫⁻ w, rn 3 w * G w ^ 2 with hJ
  have hmid : (∫⁻ v, rn 1 v * (G v * nS (wE 4) v) ^ 2) ≤ ENNReal.ofReal (C ^ 2) * J := by
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have hnv := nuM_pos v
    have h1 : nS (wE 4) v ≤ ENNReal.ofReal (C * nuM v) := le_trans (nE_mono (fun w => mul_le_of_le_one_right bot_le (by
      unfold wE; rw [ENNReal.ofReal_le_one]; exact wt_le_one (by norm_num) w)) v) (h v)
    calc _ ≤ rn 1 v * (G v * ENNReal.ofReal (C * nuM v)) ^ 2 := by gcongr
      _ = (rn 1 v * ENNReal.ofReal ((C * nuM v) ^ 2)) * G v ^ 2 := by rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]; ring
      _ = _ := by
          unfold rn
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  calc _ ≤ ∫⁻ v, ENNReal.ofReal 12 * (rn 1 v * gQ (wE 4) G v ^ 2 + (rn 1 v * (G v * nS (wE 4) v) ^ 2 + rn 1 v * (wE 4 v * nS G v) ^ 2)) := by
        refine lintegral_mono fun v => ?_
        calc _ ≤ rn 1 v * (12 * (gQ (wE 4) G v ^ 2 + ((G v * nS (wE 4) v) ^ 2 + (wE 4 v * nS G v) ^ 2))) := by
              gcongr; exact sq_add3 _ _ _
          _ = _ := by rw [show ENNReal.ofReal 12 = 12 by simp]; ring
    _ = ENNReal.ofReal 12 * ((∫⁻ v, rn 1 v * gQ (wE 4) G v ^ 2) + ((∫⁻ v, rn 1 v * (G v * nS (wE 4) v) ^ 2) + ∫⁻ v, rn 1 v * (wE 4 v * nS G v) ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal 12 * (ENNReal.ofReal C₁ * J + (ENNReal.ofReal (C ^ 2) * J + ENNReal.ofReal C₂ * J)) := by
        gcongr
        · exact h₁ G hG
        · exact h₂ G hG
    _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) hC₂.le, ← ENNReal.ofReal_add hC₁.le (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]

/-! ### The operators on functions of `(t, x, v)` -/

/-- `Γ` at every `(t, x)`. -/
noncomputable def Gm (f g : STV → ℝ) (z : STV) : ℝ := Gam (fun w => f (z.1, z.2.1, w)) (fun w => g (z.1, z.2.1, w)) z.2.2

/-- Multiplication by `M^{1/2}`. -/
noncomputable def ms (f : STV → ℝ) (z : STV) : ℝ := sM z.2.2 * f z

lemma ms_meas {f : STV → ℝ} (hf : Measurable f) : Measurable (ms f) := (sM_meas.comp (by fun_prop)).mul hf

lemma Gm_eq (f g : STV → ℝ) (z : STV) : Gm f g z = (sM z.2.2)⁻¹ * Qb (ms f) (ms g) z := rfl

lemma Gm_meas {f g : STV → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable (Gm f g) :=
  ((sM_meas.comp (by fun_prop : Measurable fun z : STV => z.2.2)).inv).mul (Qb_meas (ms_meas hf) (ms_meas hg))

/-- A function of the size `M^{1/2} ⟨v⟩^{-4}` has every polynomial decay. -/
lemma ms_PB (p : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ {A : ℝ} {f : STV → ℝ}, PB 4 A f → PB p (K * A) (ms f) := by
  obtain ⟨K, hK, h⟩ := sM_wt p
  refine ⟨K, hK, fun {A f} hf => ⟨ms_meas hf.1, fun z => ?_⟩⟩
  have h1 := h.2 z.2.2
  have hA := hf.nonneg
  unfold ms
  rw [abs_mul]
  calc _ ≤ (K * wt p z.2.2) * (A * wt 4 z.2.2) := mul_le_mul h1 (hf.2 z) (abs_nonneg _) (mul_nonneg hK.le (wt_pos _ _).le)
    _ ≤ (K * wt p z.2.2) * (A * 1) := by
        have := wt_pos p z.2.2
        gcongr; exact wt_le_one (by norm_num) _
    _ = _ := by ring

lemma Gm_symm (f g : STV → ℝ) (z : STV) : Gm f g z = Gm g f z := by
  rw [Gm_eq, Gm_eq]; unfold Qb; rw [Qbilin_symm]

lemma Gm_add {A B C : ℝ} {f f' g : STV → ℝ} (hf : PB 4 A f) (hf' : PB 4 B f') (hg : PB 4 C g) (z : STV) :
    Gm (fun y => f y + f' y) g z = Gm f g z + Gm f' g z := by
  obtain ⟨K, hK, h⟩ := ms_PB 7
  have h1 := Qbilin_add (by norm_num : (6 : ℝ) < 7) ((h hf).slice z.1 z.2.1) ((h hf').slice z.1 z.2.1) ((h hg).slice z.1 z.2.1) z.2.2
  rw [Gm_eq, Gm_eq, Gm_eq, ← mul_add]
  congr 1
  refine Eq.trans ?_ h1
  unfold Qb ms
  congr 1
  funext w; ring

lemma Gm_smul (c : ℝ) (f g : STV → ℝ) (z : STV) : Gm (fun y => c * f y) g z = c * Gm f g z := by
  have h1 := Qbilin_smul c (fun w => ms f (z.1, z.2.1, w)) (fun w => ms g (z.1, z.2.1, w)) z.2.2
  rw [Gm_eq, Gm_eq, mul_left_comm]
  congr 1
  refine Eq.trans ?_ h1
  unfold Qb ms
  congr 1
  funext w; ring

lemma Gm_sub {A B C : ℝ} {f f' g : STV → ℝ} (hf : PB 4 A f) (hf' : PB 4 B f') (hg : PB 4 C g) (z : STV) :
    Gm (fun y => f y - f' y) g z = Gm f g z - Gm f' g z := by
  have hn : PB 4 B (fun y => (-1) * f' y) := ⟨hf'.1.const_mul _, fun z => by
    change |(-1) * f' z| ≤ _
    rw [neg_one_mul, abs_neg]; exact hf'.2 z⟩
  have h := Gm_add hf hn hg z
  rw [Gm_smul] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

/-- `Γ(f, f) - Γ(g, g) = Γ(f - g, f + g)`. -/
lemma Gm_quad {A B : ℝ} {f g : STV → ℝ} (hf : PB 4 A f) (hg : PB 4 B g) (z : STV) :
    Gm f f z - Gm g g z = Gm (fun y => f y - g y) (fun y => f y + g y) z := by
  rw [Gm_sub hf hg (hf.add hg), Gm_symm f (fun y => f y + g y), Gm_symm g (fun y => f y + g y), Gm_add hf hg hf, Gm_add hf hg hg, Gm_symm g f]
  ring

lemma Gm_abs {c : ℝ} {f g : STV → ℝ} (hf : Measurable f) (hg : PB 4 c g) (z : STV) : aE (Gm f g) z ≤ ENNReal.ofReal c * lft gT (aE f) z :=
  Gam_gT (hf.comp (by fun_prop)) (hg.slice z.1 z.2.1) z.2.2

/-- The operator `𝓛 + ν` at every `(t, x)`. -/
noncomputable def Kt (g : STV → ℝ) : STV → ℝ := opR kG g

lemma Kt_meas {g : STV → ℝ} (hg : Measurable g) : Measurable (Kt g) := opR_meas kG_meas hg

lemma Kt_abs (g : STV → ℝ) (z : STV) : aE (Kt g) z ≤ lft (kop hE) (aE g) z :=
  opR_abs (fun v w => ENNReal.ofReal_le_ofReal (kG_abs v w)) g z

lemma Kt_int {A : ℝ} {g : STV → ℝ} (hg : PB 4 A g) (z : STV) : Integrable fun w => kG z.2.2 w * g (z.1, z.2.1, w) := by
  obtain ⟨C, hC, h⟩ := hE_row
  have hm := sec_meas kG_meas z.2.2
  have hgm : Measurable fun w : Vec3 => g (z.1, z.2.1, w) := hg.1.comp (by fun_prop)
  refine ⟨(hm.mul hgm).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (g := fun w => ENNReal.ofReal A * (hE z.2.2 w * wE 4 w)) fun w => ?_) ?_
  · change ‖kG z.2.2 w * g (z.1, z.2.1, w)‖ₑ ≤ ENNReal.ofReal A * (hE z.2.2 w * wE 4 w)
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    calc _ ≤ hE z.2.2 w * (ENNReal.ofReal A * wE 4 w) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (kG_abs _ _)) ?_
          unfold wE; rw [← ENNReal.ofReal_mul hg.nonneg]; exact ENNReal.ofReal_le_ofReal (hg.2 _)
      _ = _ := by ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h _).trans_lt ENNReal.ofReal_lt_top)

lemma Kt_add {A B : ℝ} {f g : STV → ℝ} (hf : PB 4 A f) (hg : PB 4 B g) (z : STV) : Kt (fun y => f y + g y) z = Kt f z + Kt g z := by
  unfold Kt opR
  rw [← integral_add (Kt_int hf z) (Kt_int hg z)]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_add _ _ _)

lemma Kt_smul (c : ℝ) (f : STV → ℝ) (z : STV) : Kt (fun y => c * f y) z = c * Kt f z := by
  unfold Kt opR
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

/-- `𝒦 (M^{1/2} g) = M^{1/2} (𝓛 + ν) g`. -/
lemma kap_ms (g : STV → ℝ) (z : STV) : opR kap (ms g) z = sM z.2.2 * Kt g z := by
  unfold Kt opR
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  unfold ms kG
  have := sM_pos z.2.2
  field_simp

/-- `𝓛 g = (𝓛 + ν) g - ν g`, with the kernel. -/
lemma Lop_eq (H : CitedInputs) {A : ℝ} {g : STV → ℝ} (hg : PB 4 A g) (z : STV) :
    Lop (fun w => g (z.1, z.2.1, w)) z.2.2 = Kt g z - nuM z.2.2 * g z := by
  obtain ⟨K, hK, h⟩ := ms_PB 7
  have h1 := two_Q H (by norm_num : (6 : ℝ) < 7) ((h hg).slice z.1 z.2.1) z.2.2
  have hs := sM_pos z.2.2
  have h2 : (∫ w, kap z.2.2 w * ms g (z.1, z.2.1, w)) = sM z.2.2 * Kt g z := kap_ms g z
  unfold Lop
  have h3 : (2 * Qbilin stdGas (fun w => sM w * g (z.1, z.2.1, w)) z.2.2) = sM z.2.2 * Kt g z - nuM z.2.2 * (sM z.2.2 * g z) := by
    rw [← h2]; exact h1
  rw [h3]
  field_simp

end DiffusionWaves.SplitAux
