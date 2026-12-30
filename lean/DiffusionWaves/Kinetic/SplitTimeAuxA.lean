-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

import Mathlib.Tactic

@[expose] public section

/-! # Square means of the source at one time -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The square mean over `(x, v)` at the time `t`. -/
noncomputable def S2 (t : ℝ) (G : STV → ℝ) : ℝ≥0∞ := ∫⁻ z : Phase, aE G (t, z) ^ 2

lemma aE_two (G : STV → ℝ) (z : STV) : aE G z ^ 2 = ENNReal.ofReal (G z ^ 2) := by
  unfold aE; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

lemma S2_eq (t : ℝ) (G : STV → ℝ) : S2 t G = ∫⁻ z : Phase, ENNReal.ofReal (G (t, z) ^ 2) := lintegral_congr fun z => aE_two G (t, z)

lemma aE_slice {G : STV → ℝ} (hG : Measurable G) (t : ℝ) : Measurable fun z : Phase => aE G (t, z) := (aE_meas hG).comp measurable_prodMk_left

lemma S2_add {t : ℝ} {F G : STV → ℝ} (hF : Measurable F) : S2 t (fun z => F z + G z) ≤ 2 * (S2 t F + S2 t G) := by
  unfold S2
  rw [← lintegral_add_left ((aE_slice hF t).pow_const 2), ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono fun z => (pow_le_pow_left' (aE_add F G (t, z)) 2).trans (sq_add2 _ _)

lemma S2_sub {t : ℝ} {F G : STV → ℝ} (hF : Measurable F) : S2 t (fun z => F z - G z) ≤ 2 * (S2 t F + S2 t G) := by
  have h := S2_add (t := t) (G := fun z => -G z) hF
  have e : S2 t (fun z => -G z) = S2 t G := by unfold S2 aE; simp only [abs_neg]
  rw [e] at h
  simpa only [sub_eq_add_neg] using h

/-- Young's inequality for a signed kernel. -/
lemma S2_cv {ψ : ℝ → ℝ} (hψ : Measurable ψ) {G : STV → ℝ} (hG : Measurable G) (t : ℝ) :
    S2 t (cvR ψ G) ≤ (∫⁻ y, ENNReal.ofReal |ψ y|) ^ 2 * S2 t G := by
  have hψE : Measurable fun y => ENNReal.ofReal |ψ y| := (continuous_abs.measurable.comp hψ).ennreal_ofReal
  have h := cnv_sq hψE (aE_meas hG) (ρ := fun _ => 1) measurable_const t
  simp only [one_mul] at h
  refine le_trans (lintegral_mono fun z => pow_le_pow_left' ?_ 2) h
  unfold aE cvR cnv
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => le_of_eq ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

/-- `M^{-1/2}` is bounded at bounded velocities. -/
lemma sM_inv (M : ℝ) : ∃ σ : ℝ, 0 < σ ∧ ∀ v : Vec3, ‖v‖ ≤ M → (sM v)⁻¹ ≤ σ := by
  have h0 := Real.sqrt_pos.mpr kA_pos
  refine ⟨(Real.sqrt kA * Real.exp (-M ^ 2 / 4))⁻¹, by positivity, fun v hv => inv_anti₀ (by positivity) ?_⟩
  rw [sM_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0.le
  have := pow_le_pow_left₀ (norm_nonneg v) hv 2
  linarith

/-- An operator with a bounded kernel at bounded velocities, with the factor `M^{-1/2}`. -/
lemma S2_op {B : ℝ} (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) {G : STV → ℝ}, Measurable G →
    S2 t (fun z => (sM z.2.2)⁻¹ * opR (kS B) G z) ≤ ENNReal.ofReal C * S2 t G := by
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB
  obtain ⟨σ, hσ, hs⟩ := sM_inv (2 * B)
  set V := (∫⁻ v, bx (2 * B) v).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have eV : (∫⁻ v, bx (2 * B) v) = ENNReal.ofReal V := (ENNReal.ofReal_toReal (bx_int _).ne).symm
  have hbm := bx_meas (2 * B)
  refine ⟨(σ * Cb) ^ 2 * (V * V) + 1, by positivity, fun t {G} hG => ?_⟩
  have hGt : ∀ x, Measurable fun w : Vec3 => aE G (t, x, w) := fun x => slice_G (aE_meas hG) t x
  have hpt : ∀ x v, aE (fun z => (sM z.2.2)⁻¹ * opR (kS B) G z) (t, x, v) ^ 2 ≤
      ENNReal.ofReal ((σ * Cb) ^ 2) * (bx (2 * B) v * (ENNReal.ofReal V * ∫⁻ w, aE G (t, x, w) ^ 2)) := fun x v => by
    have h1 : aE (opR (kS B) G) (t, x, v) ≤ ENNReal.ofReal Cb * (bx (2 * B) v * ∫⁻ w, bx (2 * B) w * aE G (t, x, w)) := by
      refine (opR_abs (hk.le le_rfl) G (t, x, v)).trans (le_of_eq ?_)
      unfold lft kop kBx
      rw [← lintegral_const_mul' _ _ ((bx_le _ v).trans_lt ENNReal.one_lt_top).ne, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun w => by ring
    have h2 : aE (fun z => (sM z.2.2)⁻¹ * opR (kS B) G z) (t, x, v) ≤
        ENNReal.ofReal (σ * Cb) * (bx (2 * B) v * ∫⁻ w, bx (2 * B) w * aE G (t, x, w)) := by
      by_cases hv : ‖v‖ ≤ 2 * B
      · rw [ENNReal.ofReal_mul hσ.le, mul_assoc]
        refine le_trans ?_ (mul_le_mul_right h1 _)
        unfold aE
        rw [abs_mul, abs_of_pos (inv_pos.mpr (sM_pos _)), ← ENNReal.ofReal_mul hσ.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hs _ hv) (abs_nonneg _))
      · unfold aE
        dsimp only
        rw [kS_out hB G (z := (t, x, v)) hv, mul_zero, abs_zero, ENNReal.ofReal_zero]; exact bot_le
    have h3 := cs_weight (μ := volume) hbm (W := fun _ : Vec3 => (1 : ℝ≥0∞)) measurable_const (hGt x) (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)
    simp only [mul_one, inv_one, one_mul] at h3
    rw [eV] at h3
    calc _ ≤ (ENNReal.ofReal (σ * Cb) * (bx (2 * B) v * ∫⁻ w, bx (2 * B) w * aE G (t, x, w))) ^ 2 := pow_le_pow_left' h2 2
      _ = ENNReal.ofReal ((σ * Cb) ^ 2) * ((bx (2 * B) v * bx (2 * B) v) * (∫⁻ w, bx (2 * B) w * aE G (t, x, w)) ^ 2) := by
          rw [ENNReal.ofReal_pow (by positivity)]; ring
      _ ≤ _ := by
          rw [bx_sq]
          refine mul_le_mul_right (mul_le_mul_right (h3.trans (mul_le_mul_right (lintegral_mono fun w => ?_) _)) _) _
          exact mul_le_of_le_one_left' (bx_le _ w)
  have hGs : Measurable fun z : Phase => aE G (t, z) ^ 2 := (aE_slice hG t).pow_const 2
  have hsm : Measurable fun z : STV => (sM z.2.2)⁻¹ * opR (kS B) G z :=
    (sM_meas.comp (by fun_prop : Measurable fun z : STV => z.2.2)).inv.mul (opR_meas (kS_meas B) hG)
  unfold S2
  rw [phase_iter ((aE_slice hsm t).pow_const 2), phase_iter hGs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  calc _ ≤ ∫⁻ v, ENNReal.ofReal ((σ * Cb) ^ 2) * (bx (2 * B) v * (ENNReal.ofReal V * ∫⁻ w, aE G (t, x, w) ^ 2)) := lintegral_mono fun v => hpt x v
    _ = ENNReal.ofReal ((σ * Cb) ^ 2) * (ENNReal.ofReal V * (ENNReal.ofReal V * ∫⁻ w, aE G (t, x, w) ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ hbm, eV]
    _ = ENNReal.ofReal ((σ * Cb) ^ 2 * (V * V)) * ∫⁻ w, aE G (t, x, w) ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hV0]; ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

lemma cvR_sM (ψ : ℝ → ℝ) (K : STV → ℝ) (z : STV) : cvR ψ (fun y => (sM y.2.2)⁻¹ * K y) z = (sM z.2.2)⁻¹ * cvR ψ K z := by
  unfold cvR
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)

end DiffusionWaves.SplitAux
