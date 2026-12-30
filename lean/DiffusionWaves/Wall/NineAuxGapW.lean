-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAuxB

public import GasFollowsEuler.Steps.HellingerAux

public import GasFollowsEuler.Steps.CitedMaxwellians

public import GasFollowsEuler.Steps.CitedCarleman

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- The spectral gap of the standard gas for all square integrable functions, without conditions on the moments. -/

lemma ngw_prod_int {h e : Vec3 → ℝ} (hh : Measurable h) (hi : Integrable (fun v => h v ^ 2))
    {m K : ℝ} (hm : 0 ≤ m) (he : LinInv.Gr m K e) : Integrable (fun v => stdGas v * (h v * e v)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ v, stdGas v * |e v| ≤ B := by
    obtain ⟨C, hC, hb⟩ := maxwellian_weighted_bound m 1 1 0 hm one_pos one_pos
    refine ⟨K * C, fun v => ?_⟩
    have h1 := hb v
    have h2 := (HellingerAux.std_pos v).le
    calc stdGas v * |e v| ≤ stdGas v * (K * ang v ^ m) := mul_le_mul_of_nonneg_left (he.bd v) h2
      _ = K * (ang v ^ m * stdGas v) := by ring
      _ ≤ K * C := mul_le_mul_of_nonneg_left h1 he.nonneg
  have h1 : Integrable (fun v => stdGas v * |e v|) :=
    (he.int hm).norm.congr (Eventually.of_forall fun v => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (HellingerAux.std_pos v)])
  have hms := HellingerAux.std_cont.measurable
  have hme := he.meas
  refine (h1.add (hi.const_mul B)).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  have h2 := (HellingerAux.std_pos v).le
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, Pi.add_apply]
  have h3 : |h v| ≤ 1 + h v ^ 2 := by nlinarith [sq_abs (h v), sq_nonneg (|h v| - 1), abs_nonneg (h v)]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h2 (abs_nonneg (e v)))
  have h5 := mul_le_mul_of_nonneg_right (hB v) (sq_nonneg (h v))
  nlinarith

lemma ngw_moment {h e i : Vec3 → ℝ} (hh : Measurable h) (hi : Integrable (fun v => h v ^ 2))
    {m K n L : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (he : LinInv.Gr m K e) (hg : LinInv.Gr n L i) :
    ∫ v, stdGas v * (h v - i v) * e v = (∫ v, stdGas v * (h v * e v)) - LinInv.avg (fun v => i v * e v) := by
  unfold LinInv.avg
  rw [← integral_sub (ngw_prod_int hh hi hm he) ((hg.mul he).int (by linarith))]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

set_option maxHeartbeats 1000000 in
theorem nineGapWhole : ∃ c > (0 : ℝ), ∀ h : Vec3 → ℝ, Measurable h → Integrable (fun v => h v ^ 2) →
    ∃ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ),
      ENNReal.ofReal c * ∫⁻ v : Vec3, ENNReal.ofReal (stdGas v * (h v - LinInv.inv a b d v) ^ 2) ≤
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
          ENNReal.ofReal (stdGas v * stdGas w * collDiff h v w σ.1 ^ 2) ∂sphereProb := by
  obtain ⟨c, hc, hgap⟩ :=
    (lem_grad carleman_representation boltzmann_equation_solutions 1 1 0 (by norm_num) (by norm_num)).2
  obtain ⟨c₂, hc₂, hlow⟩ := HellingerAux.std_nu_lower
  obtain ⟨C, hC, hup⟩ := HellingerAux.std_nu_upper
  refine ⟨c * c₂, mul_pos hc hc₂, fun h hh hi => ?_⟩
  have hgas : maxwellian 1 0 1 = stdGas := rfl
  simp only [hgas] at hgap
  let m0 := ∫ v, stdGas v * (h v * 1)
  let m1 := fun j : Fin 3 => ∫ v, stdGas v * (h v * v j)
  let m2 := ∫ v, stdGas v * (h v * ‖v‖ ^ 2)
  let d := (m2 - 3 * m0) / 6
  let a := m0 - 3 * d
  refine ⟨a, m1, d, ?_⟩
  have hI := LinInv.gr_inv a m1 d
  let q := fun v => h v - LinInv.inv a m1 d v
  have hqm : Measurable q := hh.sub hI.meas
  have hsm := HellingerAux.std_cont.measurable
  have hnm : Measurable (nu stdGas) := LinInv.measurable_nu
  have hsp (v : Vec3) := HellingerAux.std_pos v
  have e : (fun v => nu stdGas v * (stdGas v * q v) ^ 2 / stdGas v) = fun v => stdGas v * (nu stdGas v * q v ^ 2) := by
    funext v
    have := (hsp v).ne'
    field_simp
  -- the energy is finite
  have hB : ∃ B : ℝ, ∀ v, stdGas v * nu stdGas v ≤ B := by
    obtain ⟨D, hD, hb⟩ := maxwellian_weighted_bound 1 1 1 0 (by norm_num) one_pos one_pos
    refine ⟨C * D, fun v => ?_⟩
    have h1 := hb v
    rw [Real.rpow_one] at h1
    calc stdGas v * nu stdGas v ≤ stdGas v * (C * ang v) := mul_le_mul_of_nonneg_left (hup v) (hsp v).le
      _ = C * (ang v * stdGas v) := by ring
      _ ≤ C * D := mul_le_mul_of_nonneg_left h1 hC.le
  obtain ⟨B, hB⟩ := hB
  have hν (v : Vec3) : 0 ≤ nu stdGas v := (mul_nonneg hc₂.le (ang_pos v).le).trans (hlow v)
  have hE : Integrable (fun v => stdGas v * (nu stdGas v * q v ^ 2)) := by
    obtain ⟨L, hL⟩ := LinInv.gr_energy hI
    have h1 := (hL.int (by norm_num)).const_mul 2
    refine ((hi.const_mul (2 * B)).add h1).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    have h2 : 0 ≤ stdGas v * nu stdGas v := mul_nonneg (hsp v).le (hν v)
    rw [Real.norm_of_nonneg (mul_nonneg (hsp v).le (mul_nonneg (hν v) (sq_nonneg _)))]
    simp only [Pi.add_apply]
    have h3 : q v ^ 2 ≤ 2 * h v ^ 2 + 2 * LinInv.inv a m1 d v ^ 2 := by
      change (h v - LinInv.inv a m1 d v) ^ 2 ≤ _
      nlinarith [sq_nonneg (h v + LinInv.inv a m1 d v)]
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    have h5 := mul_le_mul_of_nonneg_right (hB v) (sq_nonneg (h v))
    nlinarith
  have hS : Integrable (fun v => stdGas v * q v ^ 2) := by
    refine (hE.const_mul c₂⁻¹).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hsp v).le (sq_nonneg _))]
    have h1 : c₂ ≤ nu stdGas v := by
      have := mul_le_mul_of_nonneg_left (one_le_ang v) hc₂.le
      linarith [hlow v]
    have h2 : 1 ≤ c₂⁻¹ * nu stdGas v := by
      rw [inv_mul_eq_div, le_div_iff₀ hc₂]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hsp v).le (sq_nonneg (q v)))
    nlinarith
  -- the moments vanish
  have g1 : LinInv.Gr 0 |1| (fun _ => (1 : ℝ)) := LinInv.gr_const 1
  have hz0 : (∫ v, stdGas v * q v) = 0 := by
    have h1 := ngw_moment hh hi le_rfl (by norm_num) g1 hI
    have h2 : LinInv.avg (fun v => LinInv.inv a m1 d v * 1) = a + 3 * d := by
      rw [← LinInv.avg_inv a m1 d]
      exact LinInv.avg_congr fun v => mul_one _
    rw [h2] at h1
    have h3 : (∫ v, stdGas v * q v) = ∫ v, stdGas v * (h v - LinInv.inv a m1 d v) * 1 :=
      integral_congr_ae (Eventually.of_forall fun v => (mul_one _).symm)
    rw [h3, h1]
    change m0 - (a + 3 * d) = 0
    unfold a
    ring
  have hz1 (j : Fin 3) : (∫ v, stdGas v * q v * v j) = 0 := by
    have h1 := ngw_moment hh hi (by norm_num) (by norm_num) (LinInv.gr_coord j) hI
    rw [LinInv.avg_inv_coord] at h1
    refine h1.trans ?_
    change m1 j - m1 j = 0
    ring
  have hz2 : (∫ v, ‖v‖ ^ 2 * (stdGas v * q v)) = 0 := by
    have h1 := ngw_moment hh hi (by norm_num) (by norm_num) LinInv.gr_sq hI
    rw [LinInv.avg_inv_sq] at h1
    have h3 : (∫ v, ‖v‖ ^ 2 * (stdGas v * q v)) = ∫ v, stdGas v * (h v - LinInv.inv a m1 d v) * ‖v‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
    rw [h3, h1]
    change m2 - (3 * a + 15 * d) = 0
    unfold a d
    ring
  have hv1 : Integrable (fun v => (stdGas v * q v) • v) := by
    have h1 := (ngw_prod_int hh hi (by norm_num) LinInv.gr_norm).norm
    have h2 := ((hI.mul LinInv.gr_norm).int (by norm_num)).norm
    refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, norm_smul, norm_mul, norm_norm]
    have h3 : ‖q v‖ ≤ ‖h v‖ + ‖LinInv.inv a m1 d v‖ := norm_sub_le _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg (stdGas v)) (norm_nonneg v))
    nlinarith
  have hmain := hgap (fun v => stdGas v * q v) (hsm.mul hqm) (by rw [e]; exact hE) hz0
    (LinInv.momentum_zero hv1 hz1) hz2
  rw [HellingerAux.linOp_form (g := fun v => stdGas v * q v) (hsm.mul hqm) (by rw [e]; exact hE), e] at hmain
  have hdm : Measurable (HellingerAux.gradDefect stdGas (fun v => stdGas v * q v)) := by
    unfold HellingerAux.gradDefect vPost wPost
    fun_prop
  have hd0 (z : (Vec3 × Vec3) × Sphere2) : 0 ≤ HellingerAux.gradDefect stdGas (fun v => stdGas v * q v) z := by
    unfold HellingerAux.gradDefect
    have h1 := (hsp z.1.1).le
    have h2 := (hsp z.1.2).le
    positivity
  have hr : ENNReal.ofReal (∫ z, HellingerAux.gradDefect stdGas (fun v => stdGas v * q v) z ∂collMeasure) ≤
      ∫⁻ z, ENNReal.ofReal (HellingerAux.gradDefect stdGas (fun v => stdGas v * q v) z) ∂collMeasure := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hd0) hdm.aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le
  have hl : c * c₂ * (∫ v, stdGas v * q v ^ 2) ≤ c * ∫ v, stdGas v * (nu stdGas v * q v ^ 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← integral_const_mul]
    refine integral_mono (hS.const_mul c₂) hE fun v => ?_
    have h1 : c₂ ≤ nu stdGas v := by
      have := mul_le_mul_of_nonneg_left (one_le_ang v) hc₂.le
      linarith [hlow v]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hsp v).le (sq_nonneg (q v)))
    beta_reduce
    nlinarith
  calc ENNReal.ofReal (c * c₂) * ∫⁻ v : Vec3, ENNReal.ofReal (stdGas v * q v ^ 2)
      = ENNReal.ofReal (c * c₂ * ∫ v, stdGas v * q v ^ 2) := by
        rw [ENNReal.ofReal_mul (mul_pos hc hc₂).le,
          ofReal_integral_eq_lintegral_ofReal hS (Eventually.of_forall fun v => mul_nonneg (hsp v).le (sq_nonneg _))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hl.trans hmain)
    _ ≤ _ := hr
    _ ≤ _ := by
      rw [HellingerAux.lintegral_coll hdm.ennreal_ofReal]
      refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hr1 (x : Vec3) : stdGas x * q x / stdGas x = q x := mul_div_cancel_left₀ _ (hsp x).ne'
      have hinv := LinInv.inv_coll a m1 d v w σ
      have h1 := (hsp v).le
      have h2 := (hsp w).le
      have h3 : q (vPost v w σ.1) + q (wPost v w σ.1) - (q v + q w) = collDiff h v w σ.1 := by
        unfold collDiff at hinv ⊢
        change h _ - LinInv.inv a m1 d _ + (h _ - LinInv.inv a m1 d _) - (h _ - LinInv.inv a m1 d _ + (h _ - LinInv.inv a m1 d _)) = _
        linarith
      unfold HellingerAux.gradDefect
      simp only [hr1, h3]
      have h4 : 0 ≤ ‖v - w‖ * (stdGas v * stdGas w * collDiff h v w σ.1 ^ 2) := by positivity
      nlinarith

end DiffusionWaves
