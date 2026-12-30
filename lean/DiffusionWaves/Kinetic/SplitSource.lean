-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

public import DiffusionWaves.Kinetic.SplitTimeAuxA

public import DiffusionWaves.Kinetic.SplitSourceAuxA

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The source vanishes for large velocities, it is smooth in `x`, and it is bounded by the rough part at the same time. -/
theorem src_facts {p B ε₁ : ℝ} (hp : 6 < p) (hB : 1 ≤ B) {φ : ℝ → ℝ} (hφ : Mol ε₁ φ) (hT : Tst φ) : ∃ C ≥ (1 : ℝ),
    (∀ (d₁ : STV → ℝ) (t x : ℝ) (v : Vec3), C ≤ ‖v‖ → src φ B d₁ t x v = 0) ∧
    ∀ (d₁ : STV → ℝ), Measurable d₁ → ∀ (t A : ℝ), 0 ≤ A → (∀ x v, |d₁ (t, x, v)| ≤ A * wt p v) →
      (∀ v, ContDiff ℝ (⊤ : ℕ∞) fun x => src φ B d₁ t x v) ∧ (∀ x v, |src φ B d₁ t x v| ≤ C * A * wt 4 v) ∧
      ∀ j ≤ 4, (∫⁻ z : Phase, ENNReal.ofReal ((dX^[j] (src φ B d₁ t)) z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C * ∫⁻ z : Phase, ENNReal.ofReal (d₁ (t, z) ^ 2) := by
  have hp0 : 0 ≤ p := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB0
  obtain ⟨σ, hσ, hs⟩ := sM_inv (2 * B)
  obtain ⟨Co, hCo, hop⟩ := S2_op hB0
  obtain ⟨L, hL, hop'⟩ := opR_lin hk
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, N = fun j => ∫ y, |deriv^[j] φ y| := ⟨_, rfl⟩
  have hNE : ∀ j, (∫⁻ y, ENNReal.ofReal |deriv^[j] φ y|) = ENNReal.ofReal (N j) := fun j => by
    rw [hN]; exact (ofReal_integral_eq_lintegral_ofReal (tst_iter hT j).int.abs (Eventually.of_forall fun y => abs_nonneg _)).symm
  have hN0 : ∀ j, 0 ≤ N j := fun j => hN ▸ integral_nonneg fun y => abs_nonneg _
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ j ∈ Finset.range 5, N j ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  have hNj : ∀ j ≤ 4, N j ^ 2 ≤ E := fun j hj => by
    rw [hE]; exact Finset.single_le_sum (f := fun j => N j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  obtain ⟨U, hU⟩ : ∃ U, U = σ * L * (1 + 2 * B) ^ 4 := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hCE : 0 ≤ Co * E := by positivity
  refine ⟨1 + 2 * B + U + Co * E, by linarith, fun d₁ t x v hv => ?_, fun d₁ hd t A hA hdA => ?_⟩
  · have hz : ∀ y : ℝ, φ y * opR (kS B) d₁ (t, x - y, v) = 0 := fun y => by
      rw [kS_out hB0 d₁ (z := (t, x - y, v)) (by change ¬ ‖v‖ ≤ 2 * B; linarith), mul_zero]
    unfold src cvR
    simp only [hz, integral_zero, mul_zero]
  · obtain ⟨d, hde⟩ : ∃ d : STV → ℝ, d = fun z => d₁ (t, z.2) := ⟨_, rfl⟩
    have hdm : Measurable d := by rw [hde]; exact hd.comp (by fun_prop)
    have hdb : ∀ z, |d z| ≤ A := fun z => by
      rw [hde]; exact (hdA z.2.1 z.2.2).trans (mul_le_of_le_one_right hA (wt_le_one hp0 _))
    obtain ⟨K, hK⟩ : ∃ K : STV → ℝ, K = fun z => (sM z.2.2)⁻¹ * opR (kS B) d z := ⟨_, rfl⟩
    have hKm : Measurable K := by
      rw [hK]; exact (sM_meas.comp (by fun_prop : Measurable fun z : STV => z.2.2)).inv.mul (opR_meas (kS_meas B) hdm)
    have hsrc : src φ B d₁ t = fun x v => cvR φ K (t, x, v) := by
      funext x v; rw [hK, cvR_sM, hde]; rfl
    have hKb : ∀ z : STV, ‖z.2.2‖ ≤ 2 * B → |K z| ≤ σ * (L * A) := fun z hz => by
      rw [hK]; dsimp only
      rw [abs_mul, abs_of_pos (inv_pos.mpr (sM_pos _))]
      exact mul_le_mul (hs _ hz) (hop' hdb z) (abs_nonneg _) hσ.le
    have hK0 : ∀ z : STV, ¬ ‖z.2.2‖ ≤ 2 * B → K z = 0 := fun z hz => by
      rw [hK]; dsimp only
      rw [kS_out hB0 d hz, mul_zero]
    have hM : 0 ≤ σ * (L * A) := by positivity
    have hKB : ∀ v, ∃ M, ∀ x, |K (t, x, v)| ≤ M := fun v => ⟨σ * (L * A), fun x => by
      by_cases hv : ‖v‖ ≤ 2 * B
      · exact hKb (t, x, v) hv
      · rw [hK0 (t, x, v) hv, abs_zero]; exact hM⟩
    rw [hsrc]
    refine ⟨fun v => ?_, fun x v => ?_, fun j hj => ?_⟩
    · obtain ⟨M, hMb⟩ := hKB v
      exact (cv_smooth hT hKm hMb).1
    · by_cases hv : ‖v‖ ≤ 2 * B
      · refine (cvR_le hφ (z := (t, x, v)) fun y => hKb (t, y, v) hv).trans ?_
        have ha := ang_pos v
        have h1 : 1 ≤ (1 + 2 * B) ^ 4 * wt 4 v := by
          have e : wt 4 v = (ang v ^ 4)⁻¹ := by unfold wt; rw [Real.rpow_neg ha.le]; norm_cast
          rw [e, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_left₀ ha.le (ang_le_box hv) 4
        have hw := wt_pos 4 v
        calc σ * (L * A) ≤ σ * (L * A) * ((1 + 2 * B) ^ 4 * wt 4 v) := le_mul_of_one_le_right hM h1
          _ = U * A * wt 4 v := by rw [hU]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) hw.le
      · have h0 : |cvR φ K (t, x, v)| ≤ 0 := cvR_le hφ (z := (t, x, v)) fun y => by rw [hK0 (t, y, v) hv, abs_zero]
        have hw := wt_pos 4 v
        exact h0.trans (by positivity)
    · rw [cv_dX hKm hKB j hT]
      have h1 := S2_cv (tst_iter hT j).1.continuous.measurable hKm t
      have h2 : S2 t K ≤ ENNReal.ofReal Co * S2 t d := by rw [hK]; exact hop t hdm
      rw [hNE] at h1
      have e2 : S2 t d = ∫⁻ z : Phase, ENNReal.ofReal (d₁ (t, z) ^ 2) := by rw [S2_eq, hde]
      calc _ = S2 t (cvR (deriv^[j] φ) K) := (S2_eq t _).symm
        _ ≤ ENNReal.ofReal (N j) ^ 2 * (ENNReal.ofReal Co * S2 t d) := h1.trans (mul_le_mul_right h2 _)
        _ = ENNReal.ofReal (Co * N j ^ 2) * S2 t d := by
            rw [ENNReal.ofReal_mul hCo.le, ENNReal.ofReal_pow (hN0 j)]; ring
        _ ≤ _ := by
            rw [e2]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have := mul_le_mul_of_nonneg_left (hNj j hj) hCo.le
            linarith

end DiffusionWaves.SplitAux
