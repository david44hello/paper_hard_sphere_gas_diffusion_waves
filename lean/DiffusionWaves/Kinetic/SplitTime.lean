-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

public import DiffusionWaves.Kinetic.SplitTimeAuxB

public import DiffusionWaves.Kinetic.SplitTimeAuxC

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The source has a derivative in time, and it is bounded by the rough part at the same time. -/
theorem src_time (H : CitedInputs) {p B ε₁ : ℝ} (hp : 6 < p) (hB : 1 ≤ B) {φ : ℝ → ℝ} (hφ : Mol ε₁ φ) (hT : Tst φ) : ∃ C ≥ (1 : ℝ),
    ∀ {a b ε A₁ : ℝ} {c d₁ : STV → ℝ} {d₀ : Phase → ℝ}, a < b → ε ≤ 1 → A₁ ≤ 1 → PB p ε c → PB p A₁ d₁ → Measurable d₀ → (∀ z, |d₀ z| ≤ A₁ * wt p z.2) →
      (∀ z : STV, z.1 ∈ Ico a b → d₁ z = fre a d₀ z + duh a (linR B φ d₁ (Qb d₁ fun y => 2 * c y - d₁ y)) z) →
        ∃ s' : ℝ → ℝ → Vec3 → ℝ, Measurable (fun q : ℝ × Phase => s' q.1 q.2.1 q.2.2) ∧
          (∀ t ∈ Ico a b, ∀ x v, IntervalIntegrable (fun r => s' r x v) volume a t ∧
            src φ B d₁ t x v = src φ B d₁ a x v + ∫ r in a..t, s' r x v) ∧
          ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (s' t z.1 z.2 ^ 2)) ≤
            ENNReal.ofReal C * ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ (t, z) ^ 2) := by
  have hp0 : 0 ≤ p := by linarith
  have hB0 : 0 < B := by linarith
  have hn := nu1_pos
  obtain ⟨Cr, hCr, hrhs⟩ := S2_rhs (B := B) H hp hφ
  obtain ⟨Co, hCo, hop⟩ := S2_op hB0
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB0
  have hT' := hT.deriv
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ y, |deriv φ y| := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ integral_nonneg fun y => abs_nonneg _
  have hNE : (∫⁻ y, ENNReal.ofReal |deriv φ y|) = ENNReal.ofReal N := by
    rw [hN]; exact (ofReal_integral_eq_lintegral_ofReal hT'.int.abs (Eventually.of_forall fun y => abs_nonneg _)).symm
  have hφE : (∫⁻ y, ENNReal.ofReal |φ y|) = 1 := by
    rw [← hφ.mass]; exact lintegral_congr fun y => by rw [abs_of_nonneg (hφ.nonneg y)]
  obtain ⟨K, hK⟩ : ∃ K, K = Co * (2 * (2 * (Cr + nu1 ^ 2) + N ^ 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + 1, by linarith, fun {a b ε A₁ c d₁ d₀} hab hε hA₁ hc hd hd₀ _ heq => ?_⟩
  have hY : PB p 3 fun y => 2 * c y - d₁ y := ((two_PB hc).sub hd).mono (by linarith)
  have hrd := hrhs hd hY
  obtain ⟨q, hq⟩ : ∃ q, q = linR B φ d₁ (Qb d₁ fun y => 2 * c y - d₁ y) := ⟨_, rfl⟩
  have hqb : Bd q := hq ▸ linR_bd H hp hB0 hφ hd (Qb_bd H hp hd hY)
  rw [← hq] at heq hrd
  have hdb := hd.bd hp0
  have hA0 := hd.nonneg
  have hang : ∀ v, ang v * wt p v ≤ 1 := fun v => by
    calc _ = wt (-1) v * wt p v := by unfold wt; rw [neg_neg, Real.rpow_one]
      _ = wt (-1 + p) v := wt_mul _ _ _
      _ ≤ 1 := wt_le_one (by linarith) _
  have hv0 : ∀ v : Vec3, |v 0| ≤ ang v := fun v => (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0 : |v 0| ≤ ‖v‖).trans (norm_le_ang v)
  have hgr : ∀ z : STV, ang z.2.2 * |d₁ z| ≤ A₁ := fun z => by
    calc _ ≤ ang z.2.2 * (A₁ * wt p z.2.2) := mul_le_mul_of_nonneg_left (hd.2 z) (ang_pos _).le
      _ = A₁ * (ang z.2.2 * wt p z.2.2) := by ring
      _ ≤ A₁ := mul_le_of_le_one_right hA0 (hang _)
  have a1 : ∀ z : STV, |z.2.2 0 * d₁ z| ≤ 1 * ang z.2.2 * |d₁ z| := fun z => by
    rw [abs_mul, one_mul]; exact mul_le_mul_of_nonneg_right (hv0 _) (abs_nonneg _)
  have a2 : ∀ z : STV, |nuM z.2.2 * d₁ z| ≤ nu1 * ang z.2.2 * |d₁ z| := fun z => by
    rw [abs_mul, abs_of_pos (nuM_pos _)]; exact mul_le_mul_of_nonneg_right (nuM_le _) (abs_nonneg _)
  have h1 : Bd fun y : STV => y.2.2 0 * d₁ y :=
    ⟨(by fun_prop : Measurable fun y : STV => y.2.2 0).mul hd.1, A₁, hA0, fun z => (a1 z).trans (by rw [one_mul]; exact hgr z)⟩
  have h2' : Bd fun y : STV => nuM y.2.2 * d₁ y :=
    ⟨(nuM_meas.comp (by fun_prop : Measurable fun y : STV => y.2.2)).mul hd.1, nu1 * A₁, by positivity, fun z =>
      (a2 z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hgr z) hn.le)⟩
  have h2 : Bd fun y : STV => q y - nuM y.2.2 * d₁ y := hqb.sub h2'
  have b2 := Bd.cvR hφ h2
  have b1 := bd_cv hT' h1
  obtain ⟨Φ, hΦe⟩ : ∃ Φ : STV → ℝ, Φ = fun y => cvR φ (fun y => q y - nuM y.2.2 * d₁ y) y - cvR (deriv φ) (fun y => y.2.2 0 * d₁ y) y := ⟨_, rfl⟩
  have hΦ : Bd Φ := hΦe ▸ b2.sub b1
  have hOb := Bd.opR hk hΦ
  have hSm : Measurable fun z : STV => (sM z.2.2)⁻¹ * opR (kS B) Φ z :=
    (sM_meas.comp (by fun_prop : Measurable fun z : STV => z.2.2)).inv.mul hOb.1
  refine ⟨fun t x v => (sM v)⁻¹ * opR (kS B) Φ (t, x, v), hSm, fun t ht x v => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · exact (bd_ii hOb (f := fun r => (r, x, v)) (by fun_prop) a t).const_mul _
  · have h3 := op_ftc hk (Bd.cvR hφ hdb) hΦ (a := a) (t := t) (x := x) (fun w => by
      rw [hΦe]
      exact cv_ftc hT ht.1 hdb hqb h1 h2 (fun s hs x v => heq (s, x, v) ⟨hs.1, hs.2.trans_lt ht.2⟩) x w) v
    rw [opR_cvR hφ hk hdb, opR_cvR hφ hk hdb] at h3
    rw [intervalIntegral.integral_const_mul, ← h3]
    unfold src
    ring
  · have h4 := hop t hΦ.1
    have e1 : S2 t (fun y : STV => y.2.2 0 * d₁ y) ≤ ENNReal.ofReal (1 ^ 2) * J2 p t d₁ := S2_ang hp0 zero_le_one fun z => a1 (t, z)
    have e2 : S2 t (fun y : STV => nuM y.2.2 * d₁ y) ≤ ENNReal.ofReal (nu1 ^ 2) * J2 p t d₁ := S2_ang hp0 hn.le fun z => a2 (t, z)
    rw [one_pow, ENNReal.ofReal_one, one_mul] at e1
    have e3 := S2_cv hφ.meas h2.1 t
    have e4 := S2_cv hT'.1.continuous.measurable h1.1 t
    rw [hφE, one_pow, one_mul] at e3
    rw [hNE] at e4
    have e5 : S2 t Φ ≤ 2 * (2 * (ENNReal.ofReal Cr * J2 p t d₁ + ENNReal.ofReal (nu1 ^ 2) * J2 p t d₁) + ENNReal.ofReal N ^ 2 * J2 p t d₁) := by
      rw [hΦe]
      refine (S2_sub b2.1).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
      · exact e3.trans ((S2_sub hqb.1).trans (mul_le_mul_right (add_le_add (hrd t) e2) _))
      · exact e4.trans (mul_le_mul_right e1 _)
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    calc _ = S2 t fun z => (sM z.2.2)⁻¹ * opR (kS B) Φ z := (S2_eq t _).symm
      _ ≤ ENNReal.ofReal Co * (2 * (2 * (ENNReal.ofReal Cr * J2 p t d₁ + ENNReal.ofReal (nu1 ^ 2) * J2 p t d₁) + ENNReal.ofReal N ^ 2 * J2 p t d₁)) :=
          h4.trans (mul_le_mul_right e5 _)
      _ = ENNReal.ofReal K * J2 p t d₁ := by
          rw [hK, ENNReal.ofReal_mul hCo.le, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add hCr.le (by positivity), ENNReal.ofReal_pow hN0, ← two]
          ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end DiffusionWaves.SplitAux
