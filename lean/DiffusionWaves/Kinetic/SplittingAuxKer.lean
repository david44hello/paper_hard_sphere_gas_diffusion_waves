-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Defs

public import BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase

public import GasFollowsEuler.Steps.CitedRegularityAux

import all BoltzmannRelaxation.Proofs.PartB_Core



import Mathlib.Tactic

@[expose] public section

/-! # Velocity estimates for the splitting: the collision frequency and the kernel of the linearized operator -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Weights -/

/-- The weight `⟨v⟩^{-p}`. -/
noncomputable def wt (p : ℝ) (v : Vec3) : ℝ := ang v ^ (-p)

/-- The weight as an extended number. -/
noncomputable def wE (p : ℝ) (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal (wt p v)

/-- `f` is measurable and `|f| ≤ A ⟨v⟩^{-p}` at every point. -/
def VB (p A : ℝ) (f : Vec3 → ℝ) : Prop := Measurable f ∧ ∀ v, |f v| ≤ A * wt p v

lemma wt_pos (p : ℝ) (v : Vec3) : 0 < wt p v := Real.rpow_pos_of_pos (ang_pos v) _

lemma wt_meas (p : ℝ) : Measurable (wt p) := measurable_ang.pow_const _

lemma wE_meas (p : ℝ) : Measurable (wE p) := (wt_meas p).ennreal_ofReal

lemma wt_cancel (p : ℝ) (v : Vec3) : ang v ^ p * wt p v = 1 := by
  unfold wt; rw [← Real.rpow_add (ang_pos v), add_neg_cancel, Real.rpow_zero]

lemma wt_mul (p q : ℝ) (v : Vec3) : wt p v * wt q v = wt (p + q) v := by
  unfold wt; rw [← Real.rpow_add (ang_pos v)]; congr 1; ring

lemma wt_le_one {p : ℝ} (hp : 0 ≤ p) (v : Vec3) : wt p v ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)

lemma wt_anti {p q : ℝ} (h : p ≤ q) (v : Vec3) : wt q v ≤ wt p v :=
  Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)

lemma vb_near {p A : ℝ} {f : Vec3 → ℝ} (h : VB p A f) : Measurable f ∧ ∀ v, ang v ^ p * |f v| ≤ A := by
  refine ⟨h.1, fun v => ?_⟩
  calc ang v ^ p * |f v| ≤ ang v ^ p * (A * wt p v) :=
        mul_le_mul_of_nonneg_left (h.2 v) (Real.rpow_nonneg (ang_pos v).le _)
    _ = A * (ang v ^ p * wt p v) := by ring
    _ = A := by rw [wt_cancel, mul_one]

lemma vb_of_near {p A : ℝ} {f : Vec3 → ℝ} (h : Measurable f ∧ ∀ v, ang v ^ p * |f v| ≤ A) : VB p A f := by
  refine ⟨h.1, fun v => ?_⟩
  calc |f v| = (ang v ^ p * wt p v) * |f v| := by rw [wt_cancel, one_mul]
    _ = (ang v ^ p * |f v|) * wt p v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.2 v) (wt_pos p v).le

lemma VB.nonneg {p A : ℝ} {f : Vec3 → ℝ} (h : VB p A f) : 0 ≤ A := by
  have h1 := (abs_nonneg _).trans (h.2 0)
  exact nonneg_of_mul_nonneg_left h1 (wt_pos p 0)

lemma VB.mono {p A B : ℝ} {f : Vec3 → ℝ} (h : VB p A f) (hAB : A ≤ B) : VB p B f :=
  ⟨h.1, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hAB (wt_pos p v).le)⟩

lemma VB.add {p A B : ℝ} {f g : Vec3 → ℝ} (hf : VB p A f) (hg : VB p B g) : VB p (A + B) (fun v => f v + g v) :=
  ⟨hf.1.add hg.1, fun v => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hf.2 v) (hg.2 v))⟩

lemma VB.neg {p A : ℝ} {f : Vec3 → ℝ} (hf : VB p A f) : VB p A (fun v => -f v) :=
  ⟨hf.1.neg, fun v => by rw [abs_neg]; exact hf.2 v⟩

lemma VB.sub {p A B : ℝ} {f g : Vec3 → ℝ} (hf : VB p A f) (hg : VB p B g) : VB p (A + B) (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma VB.smul {p A : ℝ} {f : Vec3 → ℝ} (c : ℝ) (hf : VB p A f) : VB p (|c| * A) (fun v => c * f v) :=
  ⟨measurable_const.mul hf.1, fun v => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.2 v) (abs_nonneg c)⟩

lemma VB.abs {p A : ℝ} {f : Vec3 → ℝ} (hf : VB p A f) : VB p A (fun v => |f v|) :=
  ⟨continuous_abs.measurable.comp hf.1, fun v => by rw [abs_abs]; exact hf.2 v⟩

lemma vb_wt (p : ℝ) : VB p 1 (wt p) := ⟨wt_meas p, fun v => by rw [abs_of_pos (wt_pos p v), one_mul]⟩

/-! ### The Maxwellian and the collision frequency -/

lemma std_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma std_cont : Continuous stdGas := by unfold stdGas maxwellian; fun_prop

lemma std_meas : Measurable stdGas := std_cont.measurable

lemma sM_pos (v : Vec3) : 0 < sM v := Real.sqrt_pos.mpr (std_pos v)

lemma sM_cont : Continuous sM := std_cont.sqrt

lemma sM_meas : Measurable sM := sM_cont.measurable

lemma sM_sq (v : Vec3) : sM v * sM v = stdGas v := Real.mul_self_sqrt (std_pos v).le

/-- The constant of the Maxwellian. -/
noncomputable def kA : ℝ := 1 * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2)

lemma kA_pos : 0 < kA := by unfold kA; positivity

lemma std_eq (v : Vec3) : stdGas v = kA * Real.exp (-‖v‖ ^ 2 / 2) := by
  unfold stdGas maxwellian kA; simp

lemma std_le (v : Vec3) : stdGas v ≤ kA := by
  rw [std_eq]
  exact mul_le_of_le_one_right kA_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))

lemma sM_eq (v : Vec3) : sM v = Real.sqrt kA * Real.exp (-‖v‖ ^ 2 / 4) := by
  unfold sM
  rw [std_eq, Real.sqrt_mul kA_pos.le]
  congr 1
  rw [show -‖v‖ ^ 2 / 2 = -‖v‖ ^ 2 / 4 + -‖v‖ ^ 2 / 4 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

lemma sM_le (v : Vec3) : sM v ≤ Real.sqrt kA := by
  rw [sM_eq]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))

/-- The Maxwellian decays faster than every power. -/
lemma std_wt (p : ℝ) : ∃ C : ℝ, 0 < C ∧ VB p C stdGas := by
  obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound (max p 0) 1 1 0 (le_max_right _ _) one_pos one_pos
  refine ⟨K, hK, vb_of_near ⟨std_meas, fun v => ?_⟩⟩
  rw [abs_of_pos (std_pos v)]
  refine le_trans ?_ (h v)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (le_max_left _ _)) (std_pos v).le

lemma sM_wt (p : ℝ) : ∃ C : ℝ, 0 < C ∧ VB p C sM := by
  obtain ⟨K, hK, h⟩ := std_wt (2 * p)
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, sM_meas, fun v => ?_⟩
  have h1 := h.2 v
  rw [abs_of_pos (std_pos v)] at h1
  rw [abs_of_pos (sM_pos v)]
  unfold sM
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hK.le, show 2 * p = p + p by ring, ← wt_mul, Real.sqrt_mul_self (wt_pos p v).le]

lemma std_nu_int (v : Vec3) : Integrable (fun w => ‖v - w‖ * stdGas w) := by
  obtain ⟨C, hC, h⟩ := std_wt 7
  exact near_frequency_integrable (by norm_num : (6 : ℝ) < 7) hC.le (vb_near h) v

lemma std_int : Integrable stdGas := by
  obtain ⟨C, hC, h⟩ := std_wt 4
  refine ((integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 4)).const_mul C).mono' std_meas.aestronglyMeasurable ?_
  filter_upwards with v
  exact h.2 v

lemma std_mass : ∫ v, stdGas v = 1 := integral_maxwellian one_pos 0

lemma nuM_lip (v w : Vec3) : |nuM v - nuM w| ≤ ‖v - w‖ := by
  unfold nuM nu
  rw [← integral_sub (std_nu_int v) (std_nu_int w), ← Real.norm_eq_abs]
  have h : ∀ u, ‖‖v - u‖ * stdGas u - ‖w - u‖ * stdGas u‖ ≤ ‖v - w‖ * stdGas u := fun u => by
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (std_pos u).le]
    refine mul_le_mul_of_nonneg_right ?_ (std_pos u).le
    have := abs_norm_sub_norm_le (v - u) (w - u)
    simpa using this
  refine (norm_integral_le_of_norm_le (std_int.const_mul _) (Eventually.of_forall h)).trans ?_
  rw [integral_const_mul, std_mass, mul_one]

lemma nuM_cont : Continuous nuM := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun v w => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact nuM_lip v w

lemma nuM_meas : Measurable nuM := nuM_cont.measurable

lemma nuM_lower : ∃ c : ℝ, 0 < c ∧ ∀ v : Vec3, c * ang v ≤ nuM v := near_nu_M_ang_lower 1 1 0 one_pos one_pos

/-- A lower bound for `ν_M / ⟨v⟩`, at most one. -/
noncomputable def nu0 : ℝ := min 1 nuM_lower.choose

lemma nu0_pos : 0 < nu0 := lt_min one_pos nuM_lower.choose_spec.1

lemma nu0_le_one : nu0 ≤ 1 := min_le_left _ _

lemma nu0_ang (v : Vec3) : nu0 * ang v ≤ nuM v :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) (ang_pos v).le).trans (nuM_lower.choose_spec.2 v)

lemma nu0_le (v : Vec3) : nu0 ≤ nuM v :=
  (le_mul_of_one_le_right nu0_pos.le (one_le_ang v)).trans (nu0_ang v)

lemma nuM_pos (v : Vec3) : 0 < nuM v := nu0_pos.trans_le (nu0_le v)

/-- An upper bound for `ν_M / ⟨v⟩`. -/
noncomputable def nu1 : ℝ := nuM 0 + 1

lemma nu1_pos : 0 < nu1 := add_pos (nuM_pos 0) one_pos

lemma nuM_le (v : Vec3) : nuM v ≤ nu1 * ang v := by
  have h := (le_abs_self _).trans (nuM_lip v 0)
  rw [sub_zero] at h
  have h1 := norm_le_ang v
  have h2 := one_le_ang v
  have h3 := nuM_pos 0
  unfold nu1
  nlinarith

/-! ### The kernel -/

/-- The kernel of `g ↦ Q⁺(M, g)`. -/
noncomputable def kD (v w : Vec3) : ℝ :=
  2 * 1 * kA / ‖v - w‖ * Real.exp (-(((‖w - 0‖ ^ 2 - ‖v - 0‖ ^ 2) / ‖v - w‖ - ‖v - w‖) / 2) ^ 2 / (2 * 1))

lemma kD_meas : Measurable (Function.uncurry kD) := gradGainDensity_measurable 1 1 0

lemma kD_nonneg (v w : Vec3) : 0 ≤ kD v w := by unfold kD; have := kA_pos; positivity

lemma kD_le (v w : Vec3) : kD v w ≤ 2 * kA * ‖v - w‖⁻¹ := by
  unfold kD
  have := kA_pos
  rw [mul_one, div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    rw [neg_div]; exact neg_nonpos.mpr (by positivity)))

/-- The kernel of `𝒦`, where `𝒦 g = 2 Q⁺(M, g) - M ν_g`. -/
noncomputable def kap (v w : Vec3) : ℝ := 2 * kD v w - stdGas v * ‖v - w‖

/-- The kernel of `g ↦ 2 Q⁺(M, g) + M ν_g`. -/
noncomputable def kbar (v w : Vec3) : ℝ := 2 * kD v w + stdGas v * ‖v - w‖

lemma kap_meas : Measurable (Function.uncurry kap) := by
  have h := kD_meas
  have h1 : Measurable fun q : Vec3 × Vec3 => 2 * Function.uncurry kD q - stdGas q.1 * ‖q.1 - q.2‖ :=
    (h.const_mul 2).sub ((std_meas.comp measurable_fst).mul (measurable_fst.sub measurable_snd).norm)
  exact h1

lemma kbar_meas : Measurable (Function.uncurry kbar) := by
  have h := kD_meas
  have h1 : Measurable fun q : Vec3 × Vec3 => 2 * Function.uncurry kD q + stdGas q.1 * ‖q.1 - q.2‖ :=
    (h.const_mul 2).add ((std_meas.comp measurable_fst).mul (measurable_fst.sub measurable_snd).norm)
  exact h1

lemma kbar_nonneg (v w : Vec3) : 0 ≤ kbar v w := by
  unfold kbar
  exact add_nonneg (mul_nonneg two_pos.le (kD_nonneg v w)) (mul_nonneg (std_pos v).le (norm_nonneg _))

lemma kap_abs (v w : Vec3) : |kap v w| ≤ kbar v w := by
  unfold kap kbar
  have h1 := kD_nonneg v w
  have h2 := mul_nonneg (std_pos v).le (norm_nonneg (v - w))
  rw [abs_le]; constructor <;> linarith

/-- The kernel of `𝓛 + ν`. -/
noncomputable def kG (v w : Vec3) : ℝ := (sM v)⁻¹ * kap v w * sM w

lemma kG_meas : Measurable (Function.uncurry kG) := by
  have h : Measurable fun q : Vec3 × Vec3 => (sM q.1)⁻¹ * Function.uncurry kap q * sM q.2 :=
    (((sM_meas.comp measurable_fst).inv).mul kap_meas).mul (sM_meas.comp measurable_snd)
  exact h

/-- A bound for the kernels of `𝓛 + ν` that depends only on the difference. -/
noncomputable def hh (y : Vec3) : ℝ := 4 * kA * (‖y‖⁻¹ + ‖y‖) * Real.exp (-‖y‖ ^ 2 / 8)

lemma hh_nonneg (y : Vec3) : 0 ≤ hh y := by unfold hh; have := kA_pos; positivity

lemma hh_meas : Measurable hh := by unfold hh; fun_prop

lemma hh_neg (y : Vec3) : hh (-y) = hh y := by unfold hh; rw [norm_neg]

lemma kbar_conj (v w : Vec3) : (sM v)⁻¹ * kbar v w * sM w ≤ hh (v - w) := by
  have hs := gradKernel_scaled 1 1 0 v w one_pos one_pos
  change sM v * gradKernel 1 1 0 v w = 2 * (kD v w * sM w) - stdGas v * (‖v - w‖ * sM w) at hs
  have hg : gradKernel 1 1 0 v w = 4 * 1 * kA / ‖v - w‖ *
      Real.exp (-(‖v - w‖ ^ 2 + ((‖w - 0‖ ^ 2 - ‖v - 0‖ ^ 2) / ‖v - w‖) ^ 2) / (8 * 1)) - sM v * ‖v - w‖ * sM w := rfl
  have hv := sM_pos v
  have hw := sM_pos w
  have hA := kA_pos
  have h1 : (sM v)⁻¹ * kbar v w * sM w = gradKernel 1 1 0 v w + 2 * (sM v * ‖v - w‖ * sM w) := by
    have : gradKernel 1 1 0 v w = (sM v)⁻¹ * (2 * (kD v w * sM w) - stdGas v * (‖v - w‖ * sM w)) := by
      rw [← hs, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
    rw [this, kbar, ← sM_sq v]
    field_simp
    ring
  rw [h1, hg]
  have h2 : Real.exp (-(‖v - w‖ ^ 2 + ((‖w - 0‖ ^ 2 - ‖v - 0‖ ^ 2) / ‖v - w‖) ^ 2) / (8 * 1)) ≤
      Real.exp (-‖v - w‖ ^ 2 / 8) := Real.exp_le_exp.mpr (by
    have := sq_nonneg ((‖w - 0‖ ^ 2 - ‖v - 0‖ ^ 2) / ‖v - w‖)
    linarith)
  have h3 : sM v * sM w ≤ kA * Real.exp (-‖v - w‖ ^ 2 / 8) := by
    rw [sM_eq, sM_eq]
    calc _ = (Real.sqrt kA * Real.sqrt kA) * (Real.exp (-‖v‖ ^ 2 / 4) * Real.exp (-‖w‖ ^ 2 / 4)) := by ring
      _ = kA * Real.exp (-‖v‖ ^ 2 / 4 + -‖w‖ ^ 2 / 4) := by rw [Real.mul_self_sqrt hA.le, Real.exp_add]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
        have := norm_sub_le v w
        nlinarith [norm_nonneg (v - w), norm_nonneg v, norm_nonneg w, sq_nonneg (‖v‖ - ‖w‖)]
  unfold hh
  set d := ‖v - w‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h4 : 4 * 1 * kA / d * Real.exp (-(d ^ 2 + ((‖w - 0‖ ^ 2 - ‖v - 0‖ ^ 2) / d) ^ 2) / (8 * 1)) ≤
      4 * kA * d⁻¹ * Real.exp (-d ^ 2 / 8) := by
    rw [mul_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : sM v * d * sM w ≤ kA * d * Real.exp (-d ^ 2 / 8) := by
    calc sM v * d * sM w = d * (sM v * sM w) := by ring
      _ ≤ d * (kA * Real.exp (-d ^ 2 / 8)) := mul_le_mul_of_nonneg_left h3 hd0
      _ = _ := by ring
  have h6 : 0 ≤ kA * d * Real.exp (-d ^ 2 / 8) := by positivity
  nlinarith

lemma kG_abs (v w : Vec3) : |kG v w| ≤ hh (v - w) := by
  refine le_trans ?_ (kbar_conj v w)
  unfold kG
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (sM_pos v)), abs_of_pos (sM_pos w)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kap_abs v w) (inv_pos.mpr (sM_pos v)).le) (sM_pos w).le

lemma ang_le_shift (v w : Vec3) : ang v ≤ 2 * ang w * (1 + ‖v - w‖) := by
  have h1 : ang v ≤ 1 + ‖v‖ := by nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  have h2 : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
  have h3 := norm_le_ang w
  have h4 := one_le_ang w
  nlinarith [norm_nonneg (v - w)]

/-- `∫ ‖v - w‖⁻¹ dw` over a small ball around `v` is small. -/
lemma ball_inv (v : Vec3) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ w in {w : Vec3 | ‖v - w‖ ≤ r}, (ENNReal.ofReal ‖v - w‖)⁻¹) ≤ ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  have h := lintegral_ball_inv_norm_le (0 : Vec3) hr
  refine le_trans (le_of_eq ?_) h
  have hm : MeasurableSet {w : Vec3 | ‖v - w‖ ≤ r} := measurableSet_le (by fun_prop) measurable_const
  rw [← lintegral_indicator hm, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    ← lintegral_sub_left_eq_self _ v]
  refine lintegral_congr fun w => ?_
  simp [indicator]

/-- All moments of the bound are finite. -/
lemma hh_mom (m : ℕ) : (∫⁻ y, ENNReal.ofReal (hh y * (1 + ‖y‖) ^ m)) < ⊤ := by
  obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound (m + 6 : ℕ) 1 4 0 (by positivity) one_pos (by norm_num)
  set a : ℝ := 1 * (2 * Real.pi * 4) ^ (-(3 : ℝ) / 2) with ha
  have ha0 : 0 < a := by unfold a; positivity
  have h1 : ∀ y : Vec3, ang y ^ (m + 6) * Real.exp (-‖y‖ ^ 2 / 8) ≤ K / a := fun y => by
    have := h y
    rw [Real.rpow_natCast] at this
    unfold maxwellian at this
    rw [sub_zero, ← ha, show (2 * 4 : ℝ) = 8 by norm_num] at this
    rw [le_div_iff₀ ha0]
    linarith
  have h2 : ∀ y : Vec3, 1 + ‖y‖ ≤ 2 * ang y := fun y => by linarith [one_le_ang y, norm_le_ang y]
  set K' := 4 * kA * (2 ^ m * (2 * (K / a))) with hK'
  have hA := kA_pos
  have hKa : 0 < K / a := by positivity
  have h3 : ∀ y : Vec3, hh y * (1 + ‖y‖) ^ m ≤ K' * (‖y‖⁻¹ * ang y ^ (-(4 : ℝ))) := fun y => by
    have hy := ang_pos y
    rcases eq_or_ne y 0 with rfl | hne
    · simp [hh]
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hne
    have e1 : ‖y‖⁻¹ + ‖y‖ ≤ ‖y‖⁻¹ * (2 * ang y ^ 2) := by
      rw [ang_sq]
      have : ‖y‖ = ‖y‖⁻¹ * ‖y‖ ^ 2 := by field_simp
      nlinarith [inv_pos.mpr hn, mul_nonneg (inv_pos.mpr hn).le (sq_nonneg ‖y‖)]
    have e2 : (1 + ‖y‖) ^ m ≤ 2 ^ m * ang y ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (h2 y) m
    have e3 : ang y ^ (-(4 : ℝ)) = (ang y ^ 4)⁻¹ := by
      rw [Real.rpow_neg hy.le]; norm_cast
    have e4 : Real.exp (-‖y‖ ^ 2 / 8) ≤ K / a * (ang y ^ (m + 6))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith [h1 y]
    unfold hh
    rw [e3, hK']
    calc 4 * kA * (‖y‖⁻¹ + ‖y‖) * Real.exp (-‖y‖ ^ 2 / 8) * (1 + ‖y‖) ^ m
        ≤ 4 * kA * (‖y‖⁻¹ * (2 * ang y ^ 2)) * (K / a * (ang y ^ (m + 6))⁻¹) * (2 ^ m * ang y ^ m) := by
          gcongr
      _ = _ := by
          have : ang y ^ (m + 6) = ang y ^ m * ang y ^ 2 * ang y ^ 4 := by ring
          rw [this]
          field_simp
  have hK0 : 0 ≤ K' := by positivity
  refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h3 y)) ?_
  simp_rw [ENNReal.ofReal_mul hK0]
  rw [lintegral_const_mul _ (by have := measurable_ang; fun_prop)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hb : ∀ y : Vec3, ENNReal.ofReal (‖y‖⁻¹ * ang y ^ (-(4 : ℝ))) ≤
      (Metric.closedBall (0 : Vec3) 1).indicator (fun y => (ENNReal.ofReal ‖(0 : Vec3) - y‖)⁻¹) y +
        ENNReal.ofReal (ang y ^ (-(4 : ℝ))) := fun y => by
    have hw : ang y ^ (-(4 : ℝ)) ≤ 1 := wt_le_one (by norm_num) y
    have hw0 : 0 ≤ ang y ^ (-(4 : ℝ)) := (wt_pos 4 y).le
    by_cases hy : ‖y‖ ≤ 1
    · refine le_add_right ?_
      rw [indicator_of_mem (by simpa using hy), zero_sub, norm_neg]
      rcases eq_or_ne y 0 with rfl | hne
      · simp
      · rw [← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hne)]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hw)
    · refine le_add_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hw0 ?_))
      exact inv_le_one_of_one_le₀ (not_le.mp hy).le
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_add_right _ (by have := measurable_ang; fun_prop),
    lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨(lintegral_ball_inv_norm_le 0 zero_le_one).trans_lt ENNReal.ofReal_lt_top,
    lintegral_ang_rpow_neg_lt_top (by norm_num)⟩

end DiffusionWaves.SplitAux
