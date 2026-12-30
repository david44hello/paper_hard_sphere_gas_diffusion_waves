-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Energy

import BoltzmannRelaxation.Proofs.PartA_Main

import Mathlib.Tactic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 1200000

private def swSmall (p D : ℝ) (u : Vec3 → ℝ) : Prop :=
  (∀ᵐ v : Vec3 ∂volume, ang v ^ p * |sM v * u v| ≤ D) ∨ vsq 0 u ≤ D ^ 2

private lemma sw_ang_bounds (v : Vec3) :
    1 ≤ ang v ∧ ‖v‖ ≤ ang v ∧ ang v ≤ 1 + ‖v‖ := by
  have hn := norm_nonneg v
  have ha := ang_pos v
  unfold ang angR at ha ⊢
  first
  | have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)
    constructor
    · nlinarith
    constructor <;> nlinarith
  | have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ * ‖v‖ by positivity)
    constructor
    · nlinarith
    constructor <;> nlinarith
  | constructor
    · linarith
    constructor <;> linarith

private lemma sw_std_pos (v : Vec3) : 0 < stdGas v :=
  maxwellian_pos one_pos one_pos 0 v

private lemma sw_std_log (v : Vec3) :
    Real.log (stdGas v) = -(3 / 2) * Real.log (2 * Real.pi) - ‖v‖ ^ 2 / 2 := by
  unfold stdGas
  rw [ec_log_max one_pos one_pos]
  simp only [Real.log_one, sub_zero, mul_zero, mul_one]
  ring

private lemma sw_std_meas : Measurable stdGas := by
  have he : stdGas = fun v : Vec3 =>
      Real.exp (-(3 / 2) * Real.log (2 * Real.pi) - ‖v‖ ^ 2 / 2) := by
    funext v
    rw [← sw_std_log, Real.exp_log (sw_std_pos v)]
  rw [he]
  fun_prop

private lemma sw_std_bound (p : ℝ) :
    ∃ J ≥ (1 : ℝ), ∀ v, ang v ^ p * stdGas v ≤ J := by
  let A := -(3 / 2) * Real.log (2 * Real.pi)
  refine ⟨max 1 (Real.exp (A + p ^ 2)), le_max_left _ _, ?_⟩
  intro v
  apply le_trans _ (le_max_right _ _)
  have ha := ang_pos v
  have hm := sw_std_pos v
  have hl₀ : 0 ≤ Real.log (ang v) := Real.log_nonneg (sw_ang_bounds v).1
  have hl : Real.log (ang v) ≤ ‖v‖ := by
    have h := Real.log_le_sub_one_of_pos ha
    linarith [(sw_ang_bounds v).2.2]
  have hp : p * Real.log (ang v) ≤ |p| * ‖v‖ :=
    mul_le_mul (le_abs_self p) hl hl₀ (abs_nonneg _)
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos ha p) hm)
    (Real.exp_pos _)).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos ha p).ne' hm.ne',
    Real.log_rpow ha, sw_std_log, Real.log_exp]
  unfold A
  nlinarith only [hp, sq_nonneg (|p| - ‖v‖), sq_abs p, sq_nonneg p]

private lemma sw_nu_integrable (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * stdGas w) volume := by
  obtain ⟨J, hJ, hb⟩ := sw_std_bound 8
  have hadm : VelAdm 8 J stdGas := by
    refine ⟨sw_std_meas, fun w => (sw_std_pos w).le, ?_⟩
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards with w
    simpa only [abs_of_pos (sw_std_pos w)] using ENNReal.ofReal_le_ofReal (hb w)
  refine ec_g_int (by norm_num : (6 : ℝ) < 8) (by linarith) hadm
    (φ := fun w => ‖v - w‖) (by fun_prop) (C := ‖v‖ + 1) (by positivity) ?_
  intro w
  rw [abs_of_nonneg (norm_nonneg _)]
  obtain ⟨ha, hw, _⟩ := sw_ang_bounds w
  have h₁ : 1 ≤ ang w ^ 2 := by nlinarith
  have h₂ : ‖w‖ ≤ ang w ^ 2 := by nlinarith
  calc
    ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ ‖v‖ * ang w ^ 2 + ang w ^ 2 :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) h₁) h₂
    _ = _ := by ring

private lemma sw_frequency :
    Measurable nuM ∧ ∃ δ > (0 : ℝ), ∀ v, δ ≤ nuM v := by
  let F := fun v w : Vec3 => ‖v - w‖ * stdGas w
  have hi : ∀ v, Integrable (F v) volume := sw_nu_integrable
  have hm : Measurable (fun z : Vec3 × Vec3 => F z.1 z.2) :=
    (measurable_fst.sub measurable_snd).norm.mul (sw_std_meas.comp measurable_snd)
  constructor
  · exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hnonneg : ∀ w, 0 ≤ F 0 w :=
    fun w => mul_nonneg (norm_nonneg _) (sw_std_pos w).le
  have hp : 0 < ∫ w, F 0 w := by
    refine lt_of_le_of_ne (integral_nonneg hnonneg) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg hnonneg (hi 0)).mp he.symm
    have hn : ∀ᵐ w : Vec3 ∂volume, w ≠ 0 := by simp [ae_iff]
    obtain ⟨w, hw, hw'⟩ := (hz.and hn).exists
    change ‖(0 : Vec3) - w‖ * stdGas w = 0 at hw
    have hw₀ := (mul_eq_zero.mp hw).resolve_right (sw_std_pos w).ne'
    exact hw' (by simpa using hw₀)
  refine ⟨∫ w, F 0 w, hp, ?_⟩
  intro v
  have hneg : ∀ w, stdGas (-w) = stdGas w := by
    intro w
    apply (Real.log_injOn_pos (sw_std_pos (-w)) (sw_std_pos w))
    rw [sw_std_log, sw_std_log, norm_neg]
  have he : (∫ w, F (-v) w) = ∫ w, F v w := by
    rw [← integral_neg_eq_self (F v)]
    apply integral_congr_ae
    filter_upwards with w
    unfold F
    rw [hneg, show -v - w = -(v - -w) by abel, norm_neg]
  have hpoint : ∀ w, F 0 w + F 0 w ≤ F v w + F (-v) w := by
    intro w
    have ht := norm_add_le (v - w) (-v - w)
    rw [show v - w + (-v - w) = -(w + w) by abel, norm_neg,
      ← two_smul ℝ w, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
    unfold F
    rw [zero_sub, norm_neg, ← add_mul, ← add_mul, ← two_mul]
    exact mul_le_mul_of_nonneg_right ht (sw_std_pos w).le
  have h := integral_mono ((hi 0).add (hi 0)) ((hi v).add (hi (-v))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (hi 0) (hi 0), integral_add (hi v) (hi (-v)), he] at h
  change (∫ w, F 0 w) ≤ ∫ w, F v w
  linarith only [h]

private lemma sw_gaussian (p : ℝ) :
    ∃ J ≥ (1 : ℝ), ∀ v, ang v ^ p * |sM v| ≤ J * ang v ^ 4 := by
  obtain ⟨J, hJ, hb⟩ := sw_std_bound (2 * p)
  refine ⟨J, hJ, ?_⟩
  intro v
  have ha := ang_pos v
  have hs : (ang v ^ p * |sM v|) ^ 2 ≤ J := by
    rw [mul_pow, sq_abs, show sM v ^ 2 = stdGas v from Real.sq_sqrt (sw_std_pos v).le]
    have he : (ang v ^ p) ^ 2 = ang v ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      congr 1
      push_cast
      ring
    rw [he]
    exact hb v
  have hw : 1 ≤ ang v ^ 4 := one_le_pow₀ (sw_ang_bounds v).1
  have h₁ : J ≤ J * ang v ^ 4 := le_mul_of_one_le_right (by linarith) hw
  have h₂ : ang v ^ p * |sM v| ≤ J := by nlinarith
  exact h₂.trans h₁

private lemma sw_sM_pos (v : Vec3) : 0 < sM v :=
  Real.sqrt_pos.mpr (sw_std_pos v)

private lemma sw_sM_sq (v : Vec3) : sM v ^ 2 = stdGas v :=
  Real.sq_sqrt (sw_std_pos v).le

private lemma sw_sM_meas : Measurable sM := by
  unfold sM
  exact sw_std_meas.sqrt

private lemma sw_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

private lemma sw_sM_weight (p : ℝ) :
    ∃ J ≥ (1 : ℝ), ∀ v, ang v ^ p * |sM v| ≤ J := by
  obtain ⟨J, hJ, hb⟩ := sw_gaussian (p + ((4 : ℕ) : ℝ))
  refine ⟨J, hJ, ?_⟩
  intro v
  have h := hb v
  rw [Real.rpow_add (ang_pos v), Real.rpow_natCast, mul_right_comm] at h
  exact le_of_mul_le_mul_right h (pow_pos (ang_pos v) 4)

private lemma sw_adm {p A : ℝ} {u : Vec3 → ℝ}
    (hm : Measurable u) (hn : ∀ v, 0 ≤ u v)
    (hb : ∀ v, ang v ^ p * u v ≤ A) : VelAdm p A u := by
  refine ⟨hm, hn, ?_⟩
  unfold weightedSupENNVel
  refine essSup_le_of_ae_le _ ?_
  filter_upwards with v
  rw [abs_of_nonneg (hn v)]
  exact ENNReal.ofReal_le_ofReal (hb v)

private lemma sw_ang_int {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {u : Vec3 → ℝ} (hu : VelAdm p A u) :
    Integrable (fun v => ang v * u v) volume := by
  refine ec_g_int hp hA hu sw_ang_meas (C := 1) zero_le_one ?_
  intro v
  rw [abs_of_pos (ang_pos v), one_mul]
  nlinarith [(sw_ang_bounds v).1]

private lemma sw_std_adm :
    ∃ J ≥ (1 : ℝ), VelAdm 8 J stdGas := by
  obtain ⟨J, hJ, hb⟩ := sw_std_bound 8
  exact ⟨J, hJ, sw_adm sw_std_meas (fun v => (sw_std_pos v).le) hb⟩

private lemma sw_abs_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

private lemma sw_sM_moment :
    Integrable (fun w => ang w * |sM w|) volume := by
  obtain ⟨J, hJ, hb⟩ := sw_sM_weight 8
  exact sw_ang_int (by norm_num : (6 : ℝ) < 8) (by linarith : 0 ≤ J)
    (sw_adm (sw_abs_meas sw_sM_meas) (fun _ => abs_nonneg _) hb)

private lemma sw_speed (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := by
  obtain ⟨hv, hv', _⟩ := sw_ang_bounds v
  obtain ⟨hw, hw', _⟩ := sw_ang_bounds w
  have h₁ := le_mul_of_one_le_right (ang_pos v).le hw
  have h₂ := le_mul_of_one_le_left (ang_pos w).le hv
  linarith [norm_sub_le v w]

private lemma sw_frequency_growth :
    ∃ N ≥ (1 : ℝ), ∀ v, 2 * ang v ≤ N * nuM v := by
  obtain ⟨_, δ, hδ, hν⟩ := sw_frequency
  obtain ⟨J, hJ, hadm⟩ := sw_std_adm
  have hi := (ec_moments (by norm_num : (6 : ℝ) < 8)
    (by linarith : 0 ≤ J) hadm).1
  let m := ∫ w, stdGas w
  have hm : 0 < m := by
    refine lt_of_le_of_ne (integral_nonneg fun w => (sw_std_pos w).le) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun w => (sw_std_pos w).le) hi).mp he.symm
    obtain ⟨w, hw⟩ := hz.exists
    exact (sw_std_pos w).ne' hw
  let d := min δ m
  have hd : 0 < d := lt_min hδ hm
  have h₀ : 0 ≤ nuM 0 := hδ.le.trans (hν 0)
  let N := (4 + 2 * nuM 0 / δ) / d
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  intro v
  have hνv := hδ.le.trans (hν v)
  have ht : ‖v‖ * m ≤ nuM v + nuM 0 := by
    have hpoint : ∀ w : Vec3, ‖v‖ * stdGas w ≤
        ‖v - w‖ * stdGas w + ‖(0 : Vec3) - w‖ * stdGas w := by
      intro w
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sw_std_pos w).le
      rw [zero_sub, norm_neg]
      simpa using norm_add_le (v - w) w
    have h := integral_mono (hi.const_mul ‖v‖)
      ((sw_nu_integrable v).add (sw_nu_integrable 0)) hpoint
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add (sw_nu_integrable v)
      (sw_nu_integrable 0)] at h
    exact h
  have h₁ : ‖v‖ * d ≤ nuM v + nuM 0 :=
    (mul_le_mul_of_nonneg_left (min_le_right δ m) (norm_nonneg v)).trans ht
  have h₂ : 2 * nuM 0 ≤ 2 * nuM 0 / δ * nuM v := by
    calc
      _ = 2 * nuM 0 / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hν v) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (sw_ang_bounds v).2.2 hd.le
  have h₄ : d ≤ nuM v := (min_le_left δ m).trans (hν v)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 N) hνv)
  unfold N
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [h₁, h₂, h₃, h₄]

private lemma sw_int_dom {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f F : α → ℝ} (hm : Measurable f) (hi : Integrable F μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ F x) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ ∫ x, F x ∂μ := by
  have hf : Integrable f μ := hi.mono' hm.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hf, ?_⟩
  have hn : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm f (μ := μ))
  exact hn.trans (integral_mono_ae hf.abs hi hb)

private lemma sw_nu_dom {u : Vec3 → ℝ} (hu : Measurable u)
    (hi : Integrable (fun w => ang w * |u w|) volume) (v : Vec3) :
    |nu u v| ≤ 2 * ang v * ∫ w, ang w * |u w| := by
  have hm : Measurable (fun w : Vec3 => ‖v - w‖ * u w) :=
    (measurable_const.sub measurable_id).norm.mul hu
  have h := sw_int_dom hm (hi.const_mul (2 * ang v)) (by
    filter_upwards with w
    rw [abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sw_speed v w) (abs_nonneg _))
  unfold nu
  simpa only [integral_const_mul] using h.2

private lemma sw_small_moment {p : ℝ} (hp : 6 < p) :
    ∃ A ≥ (1 : ℝ), ∀ (u : Vec3 → ℝ) (W D : ℝ), Measurable u → 0 ≤ D →
      (∀ v, ang v ^ 4 * |u v| ≤ W) → swSmall p D u →
      Integrable (fun w => ang w * |sM w * u w|) volume ∧
      (∫ w, ang w * |sM w * u w|) ≤ A * D := by
  obtain ⟨J, hJ, hadm⟩ := sw_std_adm
  let V := fun w : Vec3 => ang w ^ 2 * stdGas w
  have hiV : Integrable V volume := by
    refine ec_g_int (by norm_num : (6 : ℝ) < 8) (by linarith : 0 ≤ J)
      hadm (φ := fun w => ang w ^ 2) (sw_ang_meas.pow_const 2)
      (C := 1) zero_le_one ?_
    intro w
    rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have hV : 0 ≤ ∫ w, V w :=
    integral_nonneg fun w => mul_nonneg (sq_nonneg _) (sw_std_pos w).le
  let P := fun w : Vec3 => ang w ^ (-p)
  have hP : VelAdm p 1 P := by
    refine sw_adm (sw_ang_meas.pow_const (-p))
      (fun w => Real.rpow_nonneg (ang_pos w).le _) ?_
    intro w
    unfold P
    rw [← Real.rpow_add (ang_pos w), add_neg_cancel, Real.rpow_zero]
  let U := fun w : Vec3 => ang w * P w
  have hiU : Integrable U volume := sw_ang_int hp zero_le_one hP
  let A := max (1 + ∫ w, V w) (∫ w, U w)
  have hA : 1 ≤ A := (le_add_of_nonneg_right hV).trans (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  intro u W D hu hD hw hs
  let F := fun w : Vec3 => ang w * |sM w * u w|
  have hm : Measurable F := sw_ang_meas.mul (sw_abs_meas (sw_sM_meas.mul hu))
  have hn : ∀ w, 0 ≤ F w :=
    fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)
  rcases hs with hs | hs
  · have hb : ∀ᵐ w : Vec3 ∂volume, |F w| ≤ D * U w := by
      filter_upwards [hs] with w h
      rw [abs_of_nonneg (hn w)]
      have h' : |sM w * u w| ≤ D * P w := by
        unfold P
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p), mul_comm]
        exact h
      unfold F U
      rw [mul_left_comm D]
      exact mul_le_mul_of_nonneg_left h' (ang_pos w).le
    obtain ⟨hi, h⟩ := sw_int_dom hm (hiU.const_mul D) hb
    refine ⟨hi, (le_abs_self _).trans (h.trans ?_)⟩
    rw [integral_const_mul, mul_comm D]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  · have hu2 : Integrable (fun w => u w ^ 2) volume := by
      have ha : VelAdm ((8 : ℕ) : ℝ) (W ^ 2) (fun w => u w ^ 2) := by
        refine sw_adm (hu.pow_const 2) (fun _ => sq_nonneg _) ?_
        intro w
        rw [Real.rpow_natCast]
        have h := pow_le_pow_left₀
          (show 0 ≤ ang w ^ 4 * |u w| by positivity) (hw w) 2
        rw [mul_pow, sq_abs, ← pow_mul] at h
        exact h
      exact (ec_moments (by norm_num) (sq_nonneg _) ha).1
    have hy : ∀ d : ℝ, ∀ w, 2 * d * F w ≤ d ^ 2 * V w + u w ^ 2 := by
      intro d w
      unfold F V
      rw [abs_mul, abs_of_pos (sw_sM_pos w), ← sw_sM_sq]
      nlinarith only [sq_nonneg (d * ang w * sM w - |u w|), sq_abs (u w)]
    have hi : Integrable F volume := by
      apply (hiV.add hu2).mono' hm.aestronglyMeasurable
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (hn w)]
      change F w ≤ V w + u w ^ 2
      linarith only [hy 1 w, hn w]
    refine ⟨hi, ?_⟩
    have huD : (∫ w, u w ^ 2) ≤ D ^ 2 := by
      simpa only [vsq, pow_zero, one_mul] using hs
    have hest : ∀ d : ℝ, 2 * d * (∫ w, F w) ≤ d ^ 2 * (∫ w, V w) + D ^ 2 := by
      intro d
      have h := integral_mono (hi.const_mul (2 * d))
        ((hiV.const_mul (d ^ 2)).add hu2) (hy d)
      simp only [Pi.add_apply] at h
      rw [integral_const_mul, integral_add (hiV.const_mul (d ^ 2)) hu2,
        integral_const_mul] at h
      linarith only [h, huD]
    let d := (∫ w, F w) / (1 + ∫ w, V w)
    have he : (∫ w, F w) = d * (1 + ∫ w, V w) :=
      (div_mul_cancel₀ _ (by linarith : (1 : ℝ) + (∫ w, V w) ≠ 0)).symm
    have h := hest d
    rw [he] at h
    have hd : d ≤ D := by
      nlinarith only [h, hD, mul_nonneg (sq_nonneg d) hV]
    change (∫ w, F w) ≤ A * D
    rw [he, mul_comm d]
    exact (mul_le_mul_of_nonneg_left hd (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)

private lemma sw_collision (v w : Vec3) (σ : Sphere2) :
    sM (vPost v w σ.1) * sM (wPost v w σ.1) = sM v * sM w ∧
    ang v ^ 4 ≤ ang (vPost v w σ.1) ^ 4 * ang (wPost v w σ.1) ^ 4 := by
  have hpar : ∀ x y : Vec3, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 =
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hσ : ‖σ.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using σ.2
  have he : ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 =
      ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    unfold vPost wPost
    rw [hpar, norm_smul, norm_smul, hσ, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖ / 2)]
    linarith only [hpar v w]
  let z := vPost v w σ.1
  let y := wPost v w σ.1
  change ‖z‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 at he
  constructor
  · have hm : stdGas z * stdGas y = stdGas v * stdGas w := by
      apply Real.log_injOn_pos (mul_pos (sw_std_pos z) (sw_std_pos y))
        (mul_pos (sw_std_pos v) (sw_std_pos w))
      rw [Real.log_mul (sw_std_pos z).ne' (sw_std_pos y).ne',
        Real.log_mul (sw_std_pos v).ne' (sw_std_pos w).ne',
        sw_std_log, sw_std_log, sw_std_log, sw_std_log]
      linarith only [he]
    change sM z * sM y = sM v * sM w
    unfold sM
    rw [← Real.sqrt_mul (sw_std_pos z).le, ← Real.sqrt_mul (sw_std_pos v).le, hm]
  · have hsq : ang v ^ 2 ≤ ang z ^ 2 * ang y ^ 2 := by
      rw [ang_sq, ang_sq, ang_sq]
      nlinarith only [he, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖y‖)]
    have h := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h

private lemma sw_sphere_mass : sphereProb univ ≤ 1 := by
  unfold sphereProb
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases hz : sphereArea univ = 0
  · simp [hz]
  by_cases ht : sphereArea univ = ⊤
  · simp [ht]
  rw [ENNReal.inv_mul_cancel hz ht]

private lemma sw_gain_dom {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    {v : Vec3} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w (σ : Sphere2),
      |f (vPost v w σ.1) * g (wPost v w σ.1)| ≤ B * |sM w|) :
    |Qplus f g v| ≤ B * (2 * ang v) * ∫ w, ang w * |sM w| := by
  haveI : IsFiniteMeasure sphereProb :=
    ⟨sw_sphere_mass.trans_lt ENNReal.one_lt_top⟩
  let F := fun w : Vec3 => fun σ : Sphere2 =>
    ‖v - w‖ * (f (vPost v w σ.1) * g (wPost v w σ.1))
  have hm : Measurable (fun z : Vec3 × Sphere2 => F z.1 z.2) := by
    unfold F vPost wPost
    fun_prop
  have hm' : Measurable (fun w => ∫ σ, F w σ ∂sphereProb) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hinner : ∀ w, |∫ σ, F w σ ∂sphereProb| ≤
      B * (2 * ang v) * (ang w * |sM w|) := by
    intro w
    let A := ‖v - w‖ * (B * |sM w|)
    have hA : 0 ≤ A := by unfold A; positivity
    have hfm : Measurable (F w) := by
      unfold F vPost wPost
      fun_prop
    have h := sw_int_dom hfm (integrable_const (μ := sphereProb) A) (by
      filter_upwards with σ
      unfold F A
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb w σ) (norm_nonneg _))
    have hmass : (sphereProb univ).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top sw_sphere_mass
    calc
      _ ≤ ∫ _σ : Sphere2, A ∂sphereProb := h.2
      _ = (sphereProb univ).toReal * A := by rw [integral_const, smul_eq_mul]; rfl
      _ ≤ A := mul_le_of_le_one_left hA hmass
      _ ≤ (2 * ang v * ang w) * (B * |sM w|) :=
        mul_le_mul_of_nonneg_right (sw_speed v w) (by positivity)
      _ = _ := by ring
  have h := sw_int_dom hm' (sw_sM_moment.const_mul (B * (2 * ang v)))
    (ae_of_all _ hinner)
  unfold Qplus
  simpa only [integral_const_mul, F] using h.2

private noncomputable def swP (z : Vec3) : ℝ :=
  ang z ^ (-((8 : ℕ) : ℝ))

private lemma swP_pos (z : Vec3) : 0 < swP z :=
  Real.rpow_pos_of_pos (ang_pos z) _

private lemma swP_meas : Measurable swP :=
  sw_ang_meas.pow_const _

private lemma swP_int : Integrable swP volume := by
  have h : VelAdm ((8 : ℕ) : ℝ) 1 swP := by
    refine sw_adm swP_meas (fun z => (swP_pos z).le) ?_
    intro z
    unfold swP
    rw [← Real.rpow_add (ang_pos z), add_neg_cancel, Real.rpow_zero]
  exact (ec_moments (by norm_num) zero_le_one h).1

private noncomputable def swWide (z : Vec3) : ℝ := Real.sqrt (sM z)

private lemma swWide_pos (z : Vec3) : 0 < swWide z :=
  Real.sqrt_pos.mpr (sw_sM_pos z)

private lemma sw_wide_weights :
    ∃ J ≥ (1 : ℝ), ∀ z, ang z ^ 8 * sM z ≤ J ∧
      ang z ^ 12 * sM z ≤ J * swWide z := by
  obtain ⟨J, hJ, hj⟩ := sw_sM_weight ((24 : ℕ) : ℝ)
  refine ⟨J, hJ, ?_⟩
  intro z
  have hz : ang z ^ 24 * sM z ≤ J := by
    simpa only [Real.rpow_natCast, abs_of_pos (sw_sM_pos z)] using hj z
  have he : swWide z ^ 2 = sM z := Real.sq_sqrt (sw_sM_pos z).le
  constructor
  · exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (sw_ang_bounds z).1 (by decide : (8 : ℕ) ≤ 24))
      (sw_sM_pos z).le).trans hz
  · have hs : (ang z ^ 12 * swWide z) ^ 2 ≤ J := by
      rw [mul_pow, he, ← pow_mul]
      exact hz
    have hb : ang z ^ 12 * swWide z ≤ J := by nlinarith
    calc
      _ = ang z ^ 12 * swWide z * swWide z := by rw [mul_assoc, ← pow_two, he]
      _ ≤ J * swWide z := mul_le_mul_of_nonneg_right hb (swWide_pos z).le

private lemma sw_post_distance (v w : Vec3) (σ : Sphere2) :
    ang (vPost v w σ.1 - v) ≤ 3 * ang w * ang (wPost v w σ.1) := by
  let y := wPost v w σ.1
  have he : vPost v w σ.1 - v = w - y := by
    unfold y vPost wPost
    module
  rw [he]
  have h₁ := (sw_ang_bounds (w - y)).2.2
  have h₂ := sw_speed w y
  have h₃ : 1 ≤ ang w * ang y :=
    one_le_mul_of_one_le_of_one_le (sw_ang_bounds w).1 (sw_ang_bounds y).1
  change ang (w - y) ≤ 3 * ang w * ang y
  linarith only [h₁, h₂, h₃]

private lemma sw_gain_product :
    ∃ B ≥ (1 : ℝ), ∀ (u : Vec3 → ℝ) (W : ℝ), 0 ≤ W →
      (∀ z, ang z ^ 4 * |u z| ≤ W) →
      ∀ (v w : Vec3) (σ : Sphere2),
        let z := vPost v w σ.1
        let y := wPost v w σ.1
        ang v ^ 4 / sM v * (|sM z * u z| * |stdGas y|) ≤
          min (B * W * swP (z - v))
            (B * (ang v ^ 4 / sM v) * |sM z * u z|) * swWide y := by
  obtain ⟨J, hJ, hj⟩ := sw_wide_weights
  let B := 3 ^ 8 * J * J
  have hJ₀ : 0 ≤ J := by linarith
  have hB : J * J ≤ B := by
    unfold B
    nlinarith only [sq_nonneg J]
  have hB₁ : 1 ≤ B := by nlinarith
  refine ⟨B, hB₁, ?_⟩
  intro u W hW hw v w σ
  let z := vPost v w σ.1
  let y := wPost v w σ.1
  obtain ⟨he, ha⟩ := sw_collision v w σ
  change sM z * sM y = sM v * sM w at he
  change ang v ^ 4 ≤ ang z ^ 4 * ang y ^ 4 at ha
  have hv := sw_sM_pos v
  have hy := sw_sM_pos y
  have hw' := sw_sM_pos w
  have hwide := swWide_pos y
  have hpair : |sM z * u z| * |stdGas y| =
      sM v * (|u z| * sM w * sM y) := by
    rw [abs_mul, abs_of_pos (sw_sM_pos z), abs_of_pos (sw_std_pos y),
      ← sw_sM_sq]
    calc
      _ = (sM z * sM y) * (|u z| * sM y) := by ring
      _ = _ := by rw [he]; ring
  have htail : ang v ^ 4 / sM v * (|sM z * u z| * |stdGas y|) ≤
      B * W * swP (z - v) * swWide y := by
    have hd : ang (z - v) ≤ 3 * ang w * ang y := sw_post_distance v w σ
    have hd₀ := ang_pos (z - v)
    rw [hpair, div_eq_mul_inv, mul_assoc (ang v ^ 4),
      inv_mul_cancel_left₀ hv.ne']
    unfold swP
    rw [Real.rpow_neg hd₀.le, Real.rpow_natCast,
      mul_right_comm (B * W), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hd₀ 8)]
    calc
      _ ≤ (ang z ^ 4 * ang y ^ 4) * (|u z| * sM w * sM y) *
          (3 * ang w * ang y) ^ 8 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right ha (by positivity))
          (pow_le_pow_left₀ hd₀.le hd 8) (by positivity) (by positivity)
      _ = 3 ^ 8 * (ang z ^ 4 * |u z|) * (ang w ^ 8 * sM w) *
          (ang y ^ 12 * sM y) := by ring
      _ ≤ 3 ^ 8 * W * J * (J * swWide y) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (hw z) (by positivity))
            (hj w).1 (by positivity) (by positivity))
          (hj y).2 (by positivity) (by positivity)
      _ = _ := by unfold B; ring
  have hstd : |stdGas y| ≤ B * swWide y := by
    have h₁ : sM y ≤ J :=
      (le_mul_of_one_le_left hy.le (one_le_pow₀ (sw_ang_bounds y).1)).trans (hj y).1
    have h₂ : sM y ≤ J * swWide y :=
      (le_mul_of_one_le_left hy.le (one_le_pow₀ (sw_ang_bounds y).1)).trans (hj y).2
    rw [abs_of_pos (sw_std_pos y), ← sw_sM_sq, pow_two]
    calc
      _ ≤ J * (J * swWide y) := mul_le_mul h₁ h₂ hy.le hJ₀
      _ = J * J * swWide y := by ring
      _ ≤ B * swWide y := mul_le_mul_of_nonneg_right hB hwide.le
  have hlocal : ang v ^ 4 / sM v * (|sM z * u z| * |stdGas y|) ≤
      B * (ang v ^ 4 / sM v) * |sM z * u z| * swWide y := by
    calc
      _ ≤ ang v ^ 4 / sM v * (|sM z * u z| * (B * swWide y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstd (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  change ang v ^ 4 / sM v * (|sM z * u z| * |stdGas y|) ≤
    min (B * W * swP (z - v))
      (B * (ang v ^ 4 / sM v) * |sM z * u z|) * swWide y
  rw [min_mul_of_nonneg _ _ hwide.le]
  exact le_min htail hlocal

private noncomputable def swPot (F : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ z : Vec3, ENNReal.ofReal (F z) / ENNReal.ofReal ‖v - z‖

private lemma sw_wide_maxwellian :
    ∃ lam : ℝ, swWide = sqrtMaxw 1 2 lam := by
  let d := Real.sqrt ((1 : ℝ) * (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2))
  have hd : 0 < d := by unfold d; positivity
  let lam := Real.log (swWide 0 / d)
  have hcoef : Real.exp lam * d = swWide 0 := by
    unfold lam
    rw [Real.exp_log (div_pos (swWide_pos 0) hd), div_mul_cancel₀ _ hd.ne']
  refine ⟨lam, ?_⟩
  funext v
  have he : stdGas v = stdGas 0 * Real.exp (-‖v‖ ^ 2 / 2) := by
    apply Real.log_injOn_pos (sw_std_pos v)
      (mul_pos (sw_std_pos 0) (Real.exp_pos _))
    rw [Real.log_mul (sw_std_pos 0).ne' (Real.exp_pos _).ne',
      Real.log_exp, sw_std_log, sw_std_log, norm_zero]
    ring
  rw [sqrtMaxw_eq_const_exp one_pos (by norm_num : (0 : ℝ) < 2)]
  change swWide v = Real.exp lam * d * Real.exp (-‖v‖ ^ 2 / (4 * 2))
  rw [hcoef]
  unfold swWide sM
  rw [he, Real.sqrt_mul (sw_std_pos 0).le,
    Real.sqrt_mul (Real.sqrt_nonneg (stdGas 0)), ← Real.exp_half, ← Real.exp_half]
  ring_nf

private lemma sw_plane (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ F : Vec3 → ℝ, Measurable F → (∀ z, 0 ≤ F z) →
      ∀ v, QplusENN F swWide v ≤ ENNReal.ofReal C * swPot F v := by
  obtain ⟨lam, he⟩ := sw_wide_maxwellian
  let C : ℝ := 4 * 2 * Real.exp lam *
    Real.sqrt (1 * (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2))
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro F hm hn v
  rw [he]
  have h : QplusENN F (sqrtMaxw 1 2 lam) v ≤ ENNReal.ofReal C * swPot F v :=
    carleman_FG_bound H.carleman (lam := lam) one_pos
      (by norm_num : (0 : ℝ) < 2) hm hn v
  exact h.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) (swPot F v))

private lemma sw_lintegral_translate (F : Vec3 → ℝ≥0∞) (v : Vec3) :
    (∫⁻ z : Vec3, F (z + v)) = ∫⁻ z : Vec3, F z := by
  first
  | exact lintegral_add_right_eq_self F v
  | exact lintegral_add_right_eq_self F v volume
  | exact lintegral_add_right_eq_self v F
  | exact lintegral_add_right_eq_self v F volume

private lemma sw_pot_bound {θ W D : ℝ} (hθ : 0 < θ) (hW : 0 ≤ W)
    {F : Vec3 → ℝ} (v : Vec3) (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hi : Integrable F volume) (hd : (∫ z, F z) ≤ D)
    (hw : ∀ z, F z ≤ W * swP (z - v)) :
    swPot F v ≤ ENNReal.ofReal (W * (6 * Real.pi * θ) + D / θ) := by
  let S := {z : Vec3 | |z 0 - (0 : Vec3) 0| < θ}
  let R := fun z : Vec3 =>
    ENNReal.ofReal (swP z) / ENNReal.ofReal ‖(0 : Vec3) - z‖
  let L := fun z : Vec3 => ENNReal.ofReal (F (z + v) / θ)
  have hS : MeasurableSet S := by
    unfold S
    exact (isOpen_lt (by fun_prop : Continuous fun z : Vec3 =>
      |z 0 - (0 : Vec3) 0|) continuous_const).measurableSet
  have hL : Measurable L := by
    unfold L
    exact ENNReal.measurable_ofReal.comp ((hm.comp
      (measurable_id.add measurable_const)).div_const θ)
  have hslab : (∫⁻ z in S, R z) ≤ ENNReal.ofReal (6 * Real.pi * θ) :=
    inv_norm_slab_bound (by norm_num : (6 : ℝ) < ((8 : ℕ) : ℝ)) hθ 0
  have hfar : (∫⁻ z, L z) ≤ ENNReal.ofReal (D / θ) := by
    have he := sw_lintegral_translate (fun z => ENNReal.ofReal (F z / θ)) v
    change (∫⁻ z, L z) = (∫⁻ z, ENNReal.ofReal (F z / θ)) at he
    rw [he, ← ofReal_integral_eq_lintegral_ofReal (hi.div_const θ)
      (ae_of_all _ (fun z => div_nonneg (hn z) hθ.le))]
    simp only [div_eq_mul_inv, integral_mul_const]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hθ.le))
  have hpoint : ∀ z : Vec3,
      ENNReal.ofReal (F (z + v)) / ENNReal.ofReal ‖v - (z + v)‖ ≤
        ENNReal.ofReal W * S.indicator R z + L z := by
    intro z
    rw [show v - (z + v) = -z by abel, norm_neg]
    by_cases hz : z ∈ S
    · apply le_add_right
      rw [Set.indicator_of_mem hz]
      unfold R
      rw [zero_sub, norm_neg, ← mul_div_assoc, ← ENNReal.ofReal_mul hW]
      have h := hw (z + v)
      rw [add_sub_cancel_right] at h
      exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal h) _
    · rw [Set.indicator_of_notMem hz, mul_zero, zero_add]
      have hcoord : |z 0| ≤ ‖z‖ := by
        have he := norm_sq_vec3 z
        nlinarith only [he, sq_nonneg (z 1), sq_nonneg (z 2),
          sq_abs (z 0), norm_nonneg z, abs_nonneg (z 0)]
      have hnorm : θ ≤ ‖z‖ := by
        have hnot : ¬ |z 0 - (0 : Vec3) 0| < θ := hz
        simp only [PiLp.zero_apply, sub_zero] at hnot
        exact (le_of_not_gt hnot).trans hcoord
      unfold L
      rw [ENNReal.ofReal_div_of_pos hθ]
      exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hnorm) _
  have hD : 0 ≤ D := (integral_nonneg hn).trans hd
  unfold swPot
  rw [← sw_lintegral_translate
    (fun z => ENNReal.ofReal (F z) / ENNReal.ofReal ‖v - z‖) v]
  calc
    _ ≤ ∫⁻ z : Vec3, ENNReal.ofReal W * S.indicator R z + L z :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal W * (∫⁻ z in S, R z) + ∫⁻ z, L z := by
      rw [lintegral_add_right _ hL, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator hS]
    _ ≤ ENNReal.ofReal W * ENNReal.ofReal (6 * Real.pi * θ) +
        ENNReal.ofReal (D / θ) := by
      exact add_le_add (mul_le_mul_right hslab _) hfar
    _ = _ := by
      rw [← ENNReal.ofReal_mul hW, ENNReal.ofReal_add (by positivity) (by positivity)]

private noncomputable def swGainMajorant (B W : ℝ) (u : Vec3 → ℝ) (v z : Vec3) : ℝ :=
  min (B * W * swP (z - v)) (B * (ang v ^ 4 / sM v) * |sM z * u z|)

private lemma sw_majorant_meas {u : Vec3 → ℝ} (hu : Measurable u)
    (B W : ℝ) (v : Vec3) : Measurable (swGainMajorant B W u v) := by
  unfold swGainMajorant
  exact (measurable_const.mul (swP_meas.comp (measurable_id.sub measurable_const))).min
    (measurable_const.mul (sw_abs_meas (sw_sM_meas.mul hu)))

private lemma sw_majorant_nonneg {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W)
    (u : Vec3 → ℝ) (v z : Vec3) : 0 ≤ swGainMajorant B W u v z := by
  have hv := sw_sM_pos v
  have hp := swP_pos (z - v)
  unfold swGainMajorant
  exact le_min (by positivity) (by positivity)

private lemma sw_majorant_int {B W A D : ℝ} {u : Vec3 → ℝ}
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hu : Measurable u)
    (hi : Integrable (fun z => ang z * |sM z * u z|) volume)
    (hd : (∫ z, ang z * |sM z * u z|) ≤ A * D) (v : Vec3) :
    Integrable (swGainMajorant B W u v) volume ∧
    (∫ z, swGainMajorant B W u v z) ≤ B * W * (∫ z, swP z) ∧
    (∫ z, swGainMajorant B W u v z) ≤ B * (ang v ^ 4 / sM v) * (A * D) := by
  let F := swGainMajorant B W u v
  have hm : Measurable F := sw_majorant_meas hu B W v
  have hn : ∀ z, 0 ≤ F z := sw_majorant_nonneg hB hW u v
  have hp : Integrable (fun z => swP (z - v)) volume := by
    simpa only [sub_eq_add_neg] using swP_int.comp_add_right (-v)
  have h₁ := sw_int_dom hm (hp.const_mul (B * W)) (by
    filter_upwards with z
    rw [abs_of_nonneg (hn z)]
    exact min_le_left _ _)
  have hv := sw_sM_pos v
  have hc : 0 ≤ B * (ang v ^ 4 / sM v) := by positivity
  have h₂ := sw_int_dom hm (hi.const_mul (B * (ang v ^ 4 / sM v))) (by
    filter_upwards with z
    rw [abs_of_nonneg (hn z)]
    apply (min_le_right _ _).trans
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) (sw_ang_bounds z).1) hc)
  refine ⟨h₁.1, ?_, ?_⟩
  · apply (le_abs_self _).trans (h₁.2.trans ?_)
    rw [integral_const_mul]
    have he : (∫ z, swP (z - v)) = ∫ z, swP z := by
      simp only [sub_eq_add_neg]
      exact integral_add_right_eq_self swP (-v)
    rw [he]
  · apply (le_abs_self _).trans (h₂.2.trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd hc

private lemma sw_majorant_bound {p B C : ℝ} (hp : 6 < p) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∃ K ≥ (1 : ℝ), ∀ (u : Vec3 → ℝ) (W D : ℝ), Measurable u → 0 ≤ W → 0 ≤ D →
      (∀ z, ang z ^ 4 * |u z| ≤ W) → swSmall p D u →
      ∀ v, ENNReal.ofReal C * swPot (swGainMajorant B W u v) v ≤
        ENNReal.ofReal (nuM v * (W / 16 + K * D)) := by
  obtain ⟨A, hA, hm⟩ := sw_small_moment hp
  obtain ⟨_, δ, hδ, hν⟩ := sw_frequency
  obtain ⟨N, hN, hn⟩ := sw_frequency_growth
  have hB₀ : 0 < B := by linarith
  have hC₀ : 0 < C := by linarith
  have hA₀ : 0 < A := by linarith
  have hN₀ : 0 < N := by linarith
  let M := ∫ z, swP z
  have hM : 0 ≤ M := integral_nonneg fun z => (swP_pos z).le
  let θ := δ / (32 * C * B * (6 * Real.pi))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθeq : C * B * (6 * Real.pi * θ) = δ / 32 := by
    unfold θ
    field_simp
    <;> ring
  let T := 32 * (C * B * M / θ) * N
  have hT : 0 ≤ T := by unfold T; positivity
  let V := fun v : Vec3 => ang v ^ 4 / sM v
  have hV : Continuous V := by
    have hs : Continuous sM := by
      have he : sM = fun v : Vec3 =>
          Real.sqrt (Real.exp (-(3 / 2) * Real.log (2 * Real.pi) - ‖v‖ ^ 2 / 2)) := by
        funext v
        rw [← sw_std_log, Real.exp_log (sw_std_pos v)]
        rfl
      rw [he]
      fun_prop
    have ha : Continuous ang := by unfold ang angR; fun_prop
    exact (ha.pow 4).div hs (fun v => (sw_sM_pos v).ne')
  obtain ⟨v₀, _, hv₀⟩ := (isCompact_closedBall (0 : Vec3) T).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hT⟩ hV.continuousOn
  have hvp : 0 ≤ V v₀ := div_nonneg (by positivity) (sw_sM_pos _).le
  let K := max 1 (C * B * V v₀ * A / θ / δ)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := by linarith
  refine ⟨K, hK, ?_⟩
  intro u W D hu hW hD hw hs v
  let F := swGainMajorant B W u v
  obtain ⟨hi, hd⟩ := hm u W D hu hD hw hs
  obtain ⟨hFi, hFM, hFD⟩ := sw_majorant_int hB₀.le hW hu hi hd v
  have hFn : ∀ z, 0 ≤ F z := sw_majorant_nonneg hB₀.le hW u v
  have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
  have hpot := sw_pot_bound hθ (mul_nonneg hB₀.le hW) v
    (sw_majorant_meas hu B W v) hFn hFi (le_refl (∫ z, F z))
    (fun z => min_le_left _ _)
  have hnear : C * (B * W * (6 * Real.pi * θ)) ≤ nuM v * W / 32 := by
    calc
      _ = (C * B * (6 * Real.pi * θ)) * W := by ring
      _ = δ / 32 * W := by rw [hθeq]
      _ ≤ nuM v * W / 32 := by
        linarith only [mul_le_mul_of_nonneg_right (hν v) hW]
  have hfar : C * ((∫ z, F z) / θ) ≤ nuM v * W / 32 + nuM v * (K * D) := by
    by_cases ht : T ≤ ‖v‖
    · have ht' : 32 * (C * B * M / θ) ≤ nuM v := by
        apply le_of_mul_le_mul_right _ hN₀
        change T ≤ nuM v * N
        rw [mul_comm]
        exact ht.trans ((sw_ang_bounds v).2.1.trans
          ((by linarith [(ang_pos v)] : ang v ≤ 2 * ang v).trans (hn v)))
      apply le_add_of_le_of_nonneg _ (by positivity)
      calc
        _ ≤ C * (B * W * M / θ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hFM hθ.le) hC₀.le
        _ = (32 * (C * B * M / θ)) * W / 32 := by ring
        _ ≤ nuM v * W / 32 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht' hW) (by norm_num)
    · have hmem : v ∈ Metric.closedBall (0 : Vec3) T := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge ht)
      have hv : V v ≤ V v₀ := hv₀ hmem
      have hcoef : C * B * V v₀ * A / θ ≤ δ * K := by
        rw [mul_comm δ]
        exact (div_le_iff₀ hδ).mp (le_max_right _ _)
      apply le_add_of_nonneg_of_le (by positivity)
      calc
        _ ≤ C * (B * V v * (A * D) / θ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hFD hθ.le) hC₀.le
        _ ≤ C * (B * V v₀ * (A * D) / θ) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hB₀.le)
              (by positivity)) hθ.le) hC₀.le
        _ = (C * B * V v₀ * A / θ) * D := by ring
        _ ≤ δ * K * D := mul_le_mul_of_nonneg_right hcoef hD
        _ = δ * (K * D) := by ring
        _ ≤ nuM v * (K * D) := mul_le_mul_of_nonneg_right (hν v) (by positivity)
  apply (mul_le_mul_right hpot (ENNReal.ofReal C)).trans
  rw [← ENNReal.ofReal_mul hC₀.le]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hnear, hfar]

private lemma sw_abs_integral_enn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ENNReal.ofReal (A * |∫ x, f x ∂μ|) ≤
      ∫⁻ x, ENNReal.ofReal (A * |f x|) ∂μ := by
  by_cases hi : Integrable f μ
  · have h : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f (μ := μ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.abs.const_mul A)
      (ae_of_all _ (fun x => mul_nonneg hA (abs_nonneg _))), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hA)
  · rw [integral_undef hi, abs_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

private lemma sw_gain_enn {f g F G : Vec3 → ℝ} {v : Vec3} {A : ℝ}
    (hA : 0 ≤ A) (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (hb : ∀ w (σ : Sphere2),
      A * (|f (vPost v w σ.1)| * |g (wPost v w σ.1)|) ≤
        F (vPost v w σ.1) * G (wPost v w σ.1)) :
    ENNReal.ofReal (A * |Qplus f g v|) ≤ QplusENN F G v := by
  unfold Qplus QplusENN
  apply (sw_abs_integral_enn _ hA).trans
  refine lintegral_mono fun w => ?_
  apply (sw_abs_integral_enn _ hA).trans
  refine lintegral_mono fun σ => ?_
  have h := mul_le_mul_of_nonneg_left (hb w σ) (norm_nonneg (v - w))
  rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul, mul_left_comm A]
  first
  | exact ENNReal.ofReal_le_ofReal h
  | simpa only [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul (hF _), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_mul (abs_nonneg _)] using ENNReal.ofReal_le_ofReal h

private lemma sw_linear_gain (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ K ≥ (1 : ℝ), ∀ (u : Vec3 → ℝ) (W D : ℝ), Measurable u → 0 ≤ W → 0 ≤ D →
      (∀ v, ang v ^ 4 * |u v| ≤ W) → swSmall p D u →
      ∀ v, ang v ^ 4 *
        (|Qplus stdGas (fun w => sM w * u w) v| +
         |Qplus (fun w => sM w * u w) stdGas v|) ≤
        sM v * (nuM v * (W / 8 + K * D)) := by
  obtain ⟨B, hB, hb⟩ := sw_gain_product
  obtain ⟨C, hC, hc⟩ := sw_plane H
  obtain ⟨K, hK, hk⟩ := sw_majorant_bound hp hB hC
  obtain ⟨_, δ, hδ, hν⟩ := sw_frequency
  refine ⟨2 * K, by linarith, ?_⟩
  intro u W D hu hW hD hw hs v
  let F := swGainMajorant B W u v
  let G := fun z => sM z * u z
  let a := ang v ^ 4 / sM v
  have hv := sw_sM_pos v
  have ha : 0 ≤ a := div_nonneg (by positivity) hv.le
  have hF : ∀ z, 0 ≤ F z := sw_majorant_nonneg (by linarith) hW u v
  have hwide : ∀ z, 0 ≤ swWide z := fun z => (swWide_pos z).le
  have hbound : QplusENN F swWide v ≤
      ENNReal.ofReal (nuM v * (W / 16 + K * D)) :=
    (hc F (sw_majorant_meas hu B W v) hF v).trans (hk u W D hu hW hD hw hs v)
  have h₁ : ENNReal.ofReal (a * |Qplus G stdGas v|) ≤ QplusENN F swWide v := by
    apply sw_gain_enn ha hF hwide
    intro w σ
    exact hb u W hW hw v w σ
  have h₂ : ENNReal.ofReal (a * |Qplus stdGas G v|) ≤ QplusENN swWide F v := by
    apply sw_gain_enn ha hwide hF
    intro w σ
    let τ : Sphere2 := ⟨-σ.1, by
      simpa [Metric.mem_sphere, dist_zero_right] using σ.2⟩
    have hz : vPost v w τ.1 = wPost v w σ.1 := by
      change vPost v w (-σ.1) = _
      unfold vPost wPost
      simp only [smul_neg, sub_eq_add_neg]
    have hy : wPost v w τ.1 = vPost v w σ.1 := by
      change wPost v w (-σ.1) = _
      unfold vPost wPost
      rw [smul_neg, sub_neg_eq_add]
    have h := hb u W hW hw v w τ
    dsimp only at h
    rw [hz, hy] at h
    rw [mul_comm |stdGas _|, mul_comm (swWide _)]
    exact h
  have hK₀ : 0 ≤ K := by linarith
  have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
  have hn : 0 ≤ nuM v * (W / 16 + K * D) := by positivity
  have h₁' := (ENNReal.ofReal_le_ofReal_iff hn).mp (h₁.trans hbound)
  rw [← QplusENN_symm swWide F v] at h₂
  have h₂' := (ENNReal.ofReal_le_ofReal_iff hn).mp (h₂.trans hbound)
  have hsum : a * (|Qplus stdGas G v| + |Qplus G stdGas v|) ≤
      nuM v * (W / 8 + 2 * K * D) := by
    linarith only [h₁', h₂']
  calc
    _ = sM v * (a * (|Qplus stdGas G v| + |Qplus G stdGas v|)) := by
      unfold a G
      rw [← mul_assoc, mul_comm (sM v), div_mul_cancel₀ _ hv.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hv.le

private lemma sw_linear (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ K ≥ (1 : ℝ), ∀ (u : Vec3 → ℝ) (W D : ℝ), Measurable u → 0 ≤ W → 0 ≤ D →
      (∀ v, ang v ^ 4 * |u v| ≤ W) → swSmall p D u →
      ∀ v, ang v ^ 4 * |Lop u v + nuM v * u v| ≤ nuM v * (W / 8 + K * D) := by
  obtain ⟨K, hK, hg⟩ := sw_linear_gain H hp
  obtain ⟨A, hA, hm⟩ := sw_small_moment hp
  obtain ⟨N, hN, hn⟩ := sw_frequency_growth
  obtain ⟨J, hJ, hj⟩ := sw_sM_weight ((4 : ℕ) : ℝ)
  obtain ⟨_, δ, hδ, hν⟩ := sw_frequency
  have hA₀ : 0 ≤ A := by linarith
  have hN₀ : 0 ≤ N := by linarith
  have hJ₀ : 0 ≤ J := by linarith
  refine ⟨K + J * N * A, le_add_of_le_of_nonneg hK (by positivity), ?_⟩
  intro u W D hu hW hD hw hs v
  let G := fun w => sM w * u w
  have hv := sw_sM_pos v
  have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
  obtain ⟨hi, hb⟩ := hm u W D hu hD hw hs
  have hnu : |nu G v| ≤ N * nuM v * (A * D) := by
    apply (sw_nu_dom (sw_sM_meas.mul hu) hi v).trans
    exact mul_le_mul (hn v) hb
      (integral_nonneg fun w => mul_nonneg (ang_pos w).le (abs_nonneg _))
      (mul_nonneg hN₀ hνv)
  have hjv : ang v ^ 4 * sM v ≤ J := by
    simpa only [Real.rpow_natCast, abs_of_pos hv] using hj v
  have hloss : ang v ^ 4 * |stdGas v * nu G v| ≤
      sM v * (nuM v * (J * N * A * D)) := by
    rw [abs_mul, abs_of_pos (sw_std_pos v), ← sw_sM_sq]
    calc
      _ = sM v * ((ang v ^ 4 * sM v) * |nu G v|) := by ring
      _ ≤ sM v * (J * (N * nuM v * (A * D))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hjv hnu (abs_nonneg _) hJ₀) hv.le
      _ = _ := by ring
  have he : sM v * (Lop u v + nuM v * u v) =
      Qplus stdGas G v + Qplus G stdGas v - stdGas v * nu G v := by
    unfold Lop
    rw [mul_add, mul_inv_cancel_left₀ hv.ne']
    unfold Qbilin nuM G
    ring
  have ht : sM v * |Lop u v + nuM v * u v| ≤
      |Qplus stdGas G v| + |Qplus G stdGas v| + |stdGas v * nu G v| := by
    calc
      _ = |sM v * (Lop u v + nuM v * u v)| := by rw [abs_mul, abs_of_pos hv]
      _ = _ := by rw [he]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  apply le_of_mul_le_mul_left _ hv
  rw [mul_left_comm (sM v)]
  calc
    _ ≤ ang v ^ 4 * (|Qplus stdGas G v| + |Qplus G stdGas v| +
        |stdGas v * nu G v|) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ang v ^ 4 * (|Qplus stdGas G v| + |Qplus G stdGas v|) +
        ang v ^ 4 * |stdGas v * nu G v| := by ring
    _ ≤ sM v * (nuM v * (W / 8 + K * D)) +
        sM v * (nuM v * (J * N * A * D)) :=
      add_le_add (hg u W D hu hW hD hw hs v) hloss
    _ = _ := by ring

private lemma sw_quadratic (H : CitedInputs) :
    ∃ η > (0 : ℝ), ∀ (u : Vec3 → ℝ) (W : ℝ), Measurable u → 0 ≤ W →
      (∀ v, ang v ^ 4 * |u v| ≤ η) → (∀ v, ang v ^ 4 * |u v| ≤ W) →
      ∀ v, ang v ^ 4 * |Gam u u v| ≤ nuM v * (W / 8) := by
  obtain ⟨N, hN, hn⟩ := sw_frequency_growth
  obtain ⟨_, δ, hδ, hν⟩ := sw_frequency
  let M := ∫ w, ang w * |sM w|
  have hM : 0 ≤ M :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)
  have hN₀ : 0 < N := by linarith
  let η := 1 / (16 * N * (M + 1))
  have hη : 0 < η := by unfold η; positivity
  have hc : 2 * η * N * M ≤ 1 / 8 := by
    have h : η * (16 * N * (M + 1)) = 1 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [h, mul_nonneg hη.le hN₀.le]
  refine ⟨η, hη, ?_⟩
  intro u W hu hW hsmall hw v
  let G := fun w => sM w * u w
  have hm : Measurable G := sw_sM_meas.mul hu
  have hv := sw_sM_pos v
  have ha := pow_pos (ang_pos v) 4
  have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
  have hub : ∀ w, |u w| ≤ η := by
    intro w
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (sw_ang_bounds w).1)).trans
      (hsmall w)
  have hGb : ∀ w, |G w| ≤ η * |sM w| := by
    intro w
    unfold G
    rw [abs_mul, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hub w) (abs_nonneg _)
  have hGi : Integrable (fun w => ang w * |G w|) volume ∧
      |(∫ w, ang w * |G w|)| ≤ η * M := by
    have h := sw_int_dom (f := fun w => ang w * |G w|)
      (sw_ang_meas.mul (sw_abs_meas hm))
      (sw_sM_moment.const_mul η) (by
        filter_upwards with w
        rw [abs_of_nonneg (mul_nonneg (ang_pos w).le (abs_nonneg _)), mul_left_comm η]
        exact mul_le_mul_of_nonneg_left (hGb w) (ang_pos w).le)
    simpa only [integral_const_mul, M] using h
  have hnu : |nu G v| ≤ 2 * ang v * (η * M) :=
    (sw_nu_dom hm hGi.1 v).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hGi.2)
        (mul_nonneg (by norm_num) (ang_pos v).le))
  let B := sM v * (η * W) / ang v ^ 4
  have hB : 0 ≤ B := by unfold B; positivity
  have hpair : ∀ w (σ : Sphere2),
      |G (vPost v w σ.1) * G (wPost v w σ.1)| ≤ B * |sM w| := by
    intro w σ
    let z := vPost v w σ.1
    let y := wPost v w σ.1
    obtain ⟨he, hang⟩ := sw_collision v w σ
    have hprod : ang v ^ 4 * (|u z| * |u y|) ≤ η * W := by
      calc
        _ ≤ (ang z ^ 4 * ang y ^ 4) * (|u z| * |u y|) :=
          mul_le_mul_of_nonneg_right hang (by positivity)
        _ = (ang z ^ 4 * |u z|) * (ang y ^ 4 * |u y|) := by ring
        _ ≤ η * W := mul_le_mul (hsmall z) (hw y) (by positivity) hη.le
    change |G z * G y| ≤ B * |sM w|
    change sM z * sM y = sM v * sM w at he
    have hp : |u z| * |u y| ≤ η * W / ang v ^ 4 :=
      (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hprod)
    unfold G B
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sw_sM_pos z),
      abs_of_pos (sw_sM_pos y), abs_of_pos (sw_sM_pos w)]
    calc
      _ = (sM z * sM y) * (|u z| * |u y|) := by ring
      _ ≤ (sM v * sM w) * (η * W / ang v ^ 4) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left hp (mul_nonneg hv.le (sw_sM_pos w).le)
      _ = _ := by ring
  have hg : ang v ^ 4 * |Qplus G G v| ≤ sM v * (η * W * (2 * ang v) * M) := by
    calc
      _ ≤ ang v ^ 4 * (B * (2 * ang v) * M) :=
        mul_le_mul_of_nonneg_left (sw_gain_dom hm hm hB hpair) ha.le
      _ = _ := by
        unfold B
        field_simp
        <;> ring
  have hl : ang v ^ 4 * |G v * nu G v| ≤ sM v * (η * W * (2 * ang v) * M) := by
    unfold G at *
    rw [abs_mul, abs_mul, abs_of_pos hv]
    calc
      _ = sM v * ((ang v ^ 4 * |u v|) * |nu (fun w => sM w * u w) v|) := by ring
      _ ≤ sM v * (W * (2 * ang v * (η * M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hw v) hnu (abs_nonneg _) hW) hv.le
      _ = _ := by ring
  have he : sM v * Gam u u v = Qplus G G v - G v * nu G v := by
    unfold Gam
    rw [mul_inv_cancel_left₀ hv.ne']
    unfold Qbilin G
    ring
  have hab : sM v * |Gam u u v| ≤ |Qplus G G v| + |G v * nu G v| := by
    calc
      _ = |sM v * Gam u u v| := by rw [abs_mul, abs_of_pos hv]
      _ = |Qplus G G v - G v * nu G v| := by rw [he]
      _ ≤ _ := abs_sub _ _
  apply le_of_mul_le_mul_left _ hv
  rw [mul_left_comm (sM v)]
  calc
    _ ≤ ang v ^ 4 * (|Qplus G G v| + |G v * nu G v|) :=
      mul_le_mul_of_nonneg_left hab ha.le
    _ = ang v ^ 4 * |Qplus G G v| + ang v ^ 4 * |G v * nu G v| := by ring
    _ ≤ sM v * (η * W * (2 * ang v) * M) +
        sM v * (η * W * (2 * ang v) * M) := add_le_add hg hl
    _ = (sM v * (2 * η * W * M)) * (2 * ang v) := by ring
    _ ≤ (sM v * (2 * η * W * M)) * (N * nuM v) :=
      mul_le_mul_of_nonneg_left (hn v) (by positivity)
    _ = (sM v * nuM v * W) * (2 * η * N * M) := by ring
    _ ≤ (sM v * nuM v * W) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

private lemma sw_source {C₀ δ : ℝ} (hC₀ : 1 ≤ C₀) (hδ : 0 < δ)
    (hν : ∀ v, δ ≤ nuM v) :
    ∃ L ≥ (1 : ℝ), ∀ (v : Vec3) (S D : ℝ), 0 ≤ D → |S| ≤ C₀ * D →
      (C₀ ≤ ‖v‖ → S = 0) → ang v ^ 4 * |S| ≤ nuM v * (L * D) := by
  have hc : Continuous (fun v : Vec3 => ang v ^ 4) := by
    unfold ang angR
    fun_prop
  have hne : (Metric.closedBall (0 : Vec3) C₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨w, hw, hm⟩ := (isCompact_closedBall (0 : Vec3) C₀).exists_isMaxOn
    hne hc.continuousOn
  let L := max 1 (ang w ^ 4 * C₀ / δ)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, ?_⟩
  intro v S D hD hS hs
  have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
  have hL₀ : 0 ≤ L := by linarith
  by_cases hv : C₀ ≤ ‖v‖
  · rw [hs hv, abs_zero, mul_zero]
    exact mul_nonneg hνv (mul_nonneg hL₀ hD)
  have hmem : v ∈ Metric.closedBall (0 : Vec3) C₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge hv)
  have hwv : ang v ^ 4 ≤ ang w ^ 4 := hm hmem
  have hcoef : ang w ^ 4 * C₀ ≤ δ * L := by
    have h : ang w ^ 4 * C₀ / δ ≤ L := le_max_right _ _
    rw [mul_comm δ L]
    exact (div_le_iff₀ hδ).mp h
  calc
    ang v ^ 4 * |S| ≤ ang w ^ 4 * (C₀ * D) :=
      mul_le_mul hwv hS (abs_nonneg _) (by positivity)
    _ = (ang w ^ 4 * C₀) * D := by ring
    _ ≤ (δ * L) * D := mul_le_mul_of_nonneg_right hcoef hD
    _ = δ * (L * D) := by ring
    _ ≤ nuM v * (L * D) := mul_le_mul_of_nonneg_right (hν v) (mul_nonneg hL₀ hD)

private def swVelocity (p C₀ ε K : ℝ) : Prop :=
  ∀ (u : Vec3 → ℝ) (W D : ℝ), Measurable u → 0 ≤ W → 0 ≤ D →
    (∀ v, ang v ^ 4 * |u v| ≤ C₀ * ε) →
    (∀ v, ang v ^ 4 * |u v| ≤ W) → swSmall p D u →
    ∀ (v : Vec3) (S : ℝ), |S| ≤ C₀ * D → (C₀ ≤ ‖v‖ → S = 0) →
      ang v ^ 4 * |Lop u v + Gam u u v + S + nuM v * u v| ≤
        nuM v * (W / 4 + K * D)

private lemma sw_velocity (H : CitedInputs) {p C₀ δ : ℝ} (hp : 6 < p)
    (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) (hν : ∀ v, δ ≤ nuM v) :
    ∃ K ≥ (1 : ℝ), ∃ η > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) η, swVelocity p C₀ ε K := by
  obtain ⟨K, hK, hlin⟩ := sw_linear H hp
  obtain ⟨η, hη, hquad⟩ := sw_quadratic H
  obtain ⟨L, hL, hsrc⟩ := sw_source hC₀ hδ hν
  have hC : 0 < C₀ := by linarith
  refine ⟨K + L, by linarith, η / C₀, div_pos hη hC, ?_⟩
  intro ε hε u W D hu hW hD hb hw hd v S hS hs
  have he : C₀ * ε ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hε.2
  have h₁ := hlin u W D hu hW hD hw hd v
  have h₂ := hquad u W hu hW (fun z => (hb z).trans he) hw v
  have h₃ := hsrc v S D hD hS hs
  have ht :
      |Lop u v + Gam u u v + S + nuM v * u v| ≤
        |Lop u v + nuM v * u v| + |Gam u u v| + |S| := by
    rw [show Lop u v + Gam u u v + S + nuM v * u v =
      (Lop u v + nuM v * u v) + Gam u u v + S by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  calc
    _ ≤ ang v ^ 4 * (|Lop u v + nuM v * u v| + |Gam u u v| + |S|) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ang v ^ 4 * |Lop u v + nuM v * u v| +
        ang v ^ 4 * |Gam u u v| + ang v ^ 4 * |S| := by ring
    _ ≤ nuM v * (W / 8 + K * D) + nuM v * (W / 8) + nuM v * (L * D) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

private lemma sw_phase_ae {p A : ℝ} {u : Phase → ℝ} (hA : 0 ≤ A)
    (hu : phaseNorm p u ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |u z| ≤ A := by
  have h : ∀ᵐ z : Phase ∂volume,
      ENNReal.ofReal (ang z.2 ^ p * |u z|) ≤ phaseNorm p u := by
    unfold phaseNorm
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [h] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans hu)

private lemma sw_phase_bound {p A : ℝ} {u : Phase → ℝ}
    (hu : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |u z| ≤ A) :
    phaseNorm p u ≤ ENNReal.ofReal A := by
  unfold phaseNorm
  exact essSup_le_of_ae_le _ (hu.mono fun z hz => ENNReal.ofReal_le_ofReal hz)

private lemma sw_rough {p γ C₀ ε a b : ℝ} {f d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ} (hε : ε ≤ 1) (hab : a < b)
    (hne : ∀ r ∈ Ico a b, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε)
    (hs : Split p γ C₀ ε a b f d₁ g s) {r : ℝ} (hr : r ∈ Ico a b) :
    phaseNorm p (d₁ r) ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * (r - a)))) := by
  have ha := hne a ⟨le_rfl, hab⟩
  have h₁ : phaseNorm p (fun z => f a z - eqGas 1 0 1 z) ≤ 1 := by
    simpa using ha.trans (ENNReal.ofReal_le_ofReal hε)
  exact (hs.rough_sup r hr).trans (by
    simpa using mul_le_mul_right h₁ (ENNReal.ofReal (C₀ * Real.exp (-(γ * (r - a))))))

private lemma sw_all_x {p D : ℝ} {u : ℝ → Vec3 → ℝ}
    (hc : ∀ v, Continuous (fun x => u x v))
    (hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |sM z.2 * u z.1 z.2| ≤ D) :
    ∀ x, ∀ᵐ v : Vec3 ∂volume, ang v ^ p * |sM v * u x v| ≤ D := by
  have hswap : ∀ᵐ z ∂((volume : Measure Vec3).prod (volume : Measure ℝ)),
      ang z.1 ^ p * |sM z.1 * u z.2 z.1| ≤ D := by
    exact (Measure.measurePreserving_swap
      (μ := (volume : Measure Vec3)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hb
  have hv : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ x : ℝ ∂volume,
      ang v ^ p * |sM v * u x v| ≤ D := by
    exact Measure.ae_ae_of_ae_prod hswap
  intro x
  filter_upwards [hv] with v hv
  have hd : Dense {y : ℝ | ang v ^ p * |sM v * u y v| ≤ D} := by
    first
    | exact Measure.dense_of_ae hv
    | exact Measure.IsOpenPosMeasure.dense_of_ae hv
  have hclosed : IsClosed {y : ℝ | ang v ^ p * |sM v * u y v| ≤ D} :=
    isClosed_le (continuous_const.mul (continuous_const.mul (hc v)).abs) continuous_const
  have hx := hd x
  rw [hclosed.closure_eq] at hx
  exact hx

private lemma sw_small_of_phase {p γ C₀ ε a b A B D r : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hs : Split p γ C₀ ε a b f d₁ g s) (hr : r ∈ Ico a b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : B + A ≤ D)
    (hrough : phaseNorm p (d₁ r) ≤ ENNReal.ofReal A)
    (hphase : phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B) :
    ∀ x, swSmall p D (g r x) := by
  have hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |sM z.2 * g r z.1 z.2| ≤ D := by
    filter_upwards [hs.decomp r hr, sw_phase_ae hA hrough, sw_phase_ae hB hphase]
      with z hz h₁ h₂
    have he : sM z.2 * g r z.1 z.2 = (f r z - eqGas 1 0 1 z) - d₁ r z := by
      rw [hz]
      ring
    rw [he]
    calc
      _ ≤ ang z.2 ^ p * (|f r z - eqGas 1 0 1 z| + |d₁ r z|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg (ang_pos _).le _)
      _ = ang z.2 ^ p * |f r z - eqGas 1 0 1 z| + ang z.2 ^ p * |d₁ r z| := by ring
      _ ≤ B + A := add_le_add h₂ h₁
      _ ≤ D := hD
  intro x
  exact Or.inl (sw_all_x (u := g r) (fun v => (hs.g_smooth r hr v).continuous) hb x)

private lemma sw_recombine {p γ C₀ ε a b A J W r : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hs : Split p γ C₀ ε a b f d₁ g s) (hr : r ∈ Ico a b)
    (hA : 0 ≤ A) (hJ : 1 ≤ J) (hM : ∀ v, ang v ^ p * |sM v| ≤ J * ang v ^ 4)
    (hrough : phaseNorm p (d₁ r) ≤ ENNReal.ofReal A)
    (hw : ∀ x v, ang v ^ 4 * |g r x v| ≤ W) :
    phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A + J * W) := by
  apply sw_phase_bound
  filter_upwards [hs.decomp r hr, sw_phase_ae hA hrough] with z hz h₁
  rw [hz]
  have h₂ : ang z.2 ^ p * |sM z.2 * g r z.1 z.2| ≤ J * W := by
    rw [abs_mul, ← mul_assoc]
    calc
      _ ≤ J * ang z.2 ^ 4 * |g r z.1 z.2| :=
        mul_le_mul_of_nonneg_right (hM z.2) (abs_nonneg _)
      _ = J * (ang z.2 ^ 4 * |g r z.1 z.2|) := by ring
      _ ≤ J * W := mul_le_mul_of_nonneg_left (hw _ _) (by linarith)
  calc
    _ ≤ ang z.2 ^ p * (|d₁ r z| + |sM z.2 * g r z.1 z.2|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (ang_pos _).le _)
    _ = _ := by rw [mul_add]
    _ ≤ A + J * W := add_le_add h₁ h₂

private lemma sw_barrier {a l t T c A : ℝ} {q : ℝ → ℝ}
    (hal : a ≤ l) (hlt : l ≤ t) (hq : IntervalIntegrable q volume a t)
    (hi : (∫ r in a..l, q r) ≤ A * Real.exp (c * (T - l)))
    (hstep : ∀ r ∈ Icc l t, A * Real.exp (c * (T - r)) < (∫ y in a..r, q y) →
      q r ≤ -c * (A * Real.exp (c * (T - r)))) :
    (∫ r in a..t, q r) ≤ A * Real.exp (c * (T - t)) := by
  let Y := fun r : ℝ => A * Real.exp (c * (T - r))
  let F := fun r : ℝ => ∫ y in a..r, q y
  have hY : ∀ r, HasDerivAt Y (-c * Y r) r := by
    intro r
    have hd := ((((hasDerivAt_const r T).sub (hasDerivAt_id' r)).const_mul c).exp).const_mul A
    change HasDerivAt Y (A * (Real.exp (c * (T - r)) * (c * (0 - 1)))) r at hd
    rw [show -c * Y r = A * (Real.exp (c * (T - r)) * (c * (0 - 1))) by
      unfold Y
      ring]
    exact hd
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun r => (hY r).continuousAt
  have hFc : ContinuousOn F (Icc l t) := by
    have hp : ContinuousOn F (uIcc a t) := by
      first
      | exact intervalIntegral.continuousOn_primitive_interval' hq left_mem_uIcc
      | exact intervalIntegral.continuousOn_primitive_interval' hq
      | exact intervalIntegral.continuousOn_primitive_interval hq.integrableOn_uIcc
    rw [uIcc_of_le (hal.trans hlt)] at hp
    exact hp.mono (Icc_subset_Icc hal le_rfl)
  let S := Icc l t ∩ (fun r => F r - Y r) ⁻¹' Iic 0
  have hSc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro r hr
    have hsub : S ⊆ Icc l t := inter_subset_left
    have hr' : r ∈ Icc l t := closure_minimal hsub isClosed_Icc hr
    haveI : NeBot (𝓝[S] r) := mem_closure_iff_nhdsWithin_neBot.mp hr
    have hc : ContinuousWithinAt (fun y => F y - Y y) S r :=
      ((hFc.sub hYc.continuousOn) r hr').mono hsub
    refine ⟨hr', ?_⟩
    change F r - Y r ≤ 0
    apply le_of_tendsto hc
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hy.2
  have hSk : IsCompact S := isCompact_Icc.of_isClosed_subset hSc inter_subset_left
  have hlS : l ∈ S := ⟨⟨le_rfl, hlt⟩, sub_nonpos.mpr hi⟩
  obtain ⟨u, hu, hmax⟩ := hSk.exists_isMaxOn ⟨l, hlS⟩ continuous_id.continuousOn
  have hlu : l ≤ u := hu.1.1
  have hut : u ≤ t := hu.1.2
  have hFu : F u ≤ Y u := sub_nonpos.mp hu.2
  have hqu : IntervalIntegrable q volume a u := by
    apply hq.mono_set
    rw [uIcc_of_le (hal.trans hlu), uIcc_of_le (hal.trans hlt)]
    exact Icc_subset_Icc le_rfl hut
  have hqt : IntervalIntegrable q volume u t := hqu.symm.trans hq
  have hdy : IntervalIntegrable (fun r => -c * Y r) volume u t :=
    (continuous_const.mul hYc).intervalIntegrable _ _
  have hcomp : (∫ r in u..t, q r) ≤ ∫ r in u..t, -c * Y r := by
    rw [intervalIntegral.integral_of_le hut, intervalIntegral.integral_of_le hut]
    apply setIntegral_mono_on hqt.1 hdy.1 measurableSet_Ioc
    intro r hr
    have hr' : r ∈ Icc l t := ⟨hlu.trans hr.1.le, hr.2⟩
    apply hstep r hr'
    by_contra! h
    have hrS : r ∈ S := ⟨hr', sub_nonpos.mpr h⟩
    have hru : r ≤ u := hmax hrS
    exact (not_lt_of_ge hru) hr.1
  have hyint : (∫ r in u..t, -c * Y r) = Y t - Y u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hY r) hdy
  have hadd : F u + (∫ r in u..t, q r) = F t :=
    intervalIntegral.integral_add_adjacent_intervals hqu hqt
  change F t ≤ Y t
  linarith only [hFu, hcomp, hyint, hadd]

private lemma sw_path {a l t T c ν w A : ℝ} {F q : ℝ → ℝ}
    (hal : a ≤ l) (hlt : l ≤ t) (hν : 0 ≤ ν) (hw : 0 ≤ w)
    (hq : IntervalIntegrable q volume a t)
    (he : ∀ r ∈ Icc l t, F r = ∫ y in a..r, q y)
    (hi : w * |F l| ≤ A * Real.exp (c * (T - l)))
    (hb : ∀ r ∈ Icc l t, w * |q r + ν * F r| ≤
      (ν - c) * (A * Real.exp (c * (T - r)))) :
    w * |F t| ≤ A * Real.exp (c * (T - t)) := by
  have signed : ∀ k : ℝ, |k| = w → k * F t ≤ A * Real.exp (c * (T - t)) := by
    intro k hk
    have hq' : IntervalIntegrable (fun y => k * q y) volume a t := hq.const_mul k
    have he' : ∀ r ∈ Icc l t, (∫ y in a..r, k * q y) = k * F r := by
      intro r hr
      rw [intervalIntegral.integral_const_mul, he r hr]
    have hi' : (∫ y in a..l, k * q y) ≤ A * Real.exp (c * (T - l)) := by
      rw [he' l ⟨le_rfl, hlt⟩]
      calc
        _ ≤ |k * F l| := le_abs_self _
        _ = w * |F l| := by rw [abs_mul, hk]
        _ ≤ _ := hi
    rw [← he' t ⟨hlt, le_rfl⟩]
    apply sw_barrier hal hlt hq' hi'
    intro r hr hlt'
    rw [he' r hr] at hlt'
    have h₁ : k * (q r + ν * F r) ≤ (ν - c) * (A * Real.exp (c * (T - r))) := by
      calc
        _ ≤ |k * (q r + ν * F r)| := le_abs_self _
        _ = w * |q r + ν * F r| := by rw [abs_mul, hk]
        _ ≤ _ := hb r hr
    have h₂ := mul_le_mul_of_nonneg_left hlt'.le hν
    linarith only [h₁, h₂]
  rw [← abs_of_nonneg hw, ← abs_mul, abs_le]
  constructor
  · have hn := signed (-w) (by rw [abs_neg, abs_of_nonneg hw])
    linarith only [hn]
  · exact signed w (abs_of_nonneg hw)

private lemma sw_meas_slice {p γ C₀ ε a b : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hs : Split p γ C₀ ε a b f d₁ g s) (r x : ℝ) :
    Measurable (g r x) := by
  have hm : Measurable (fun v : Vec3 => (r, (x, v))) := by fun_prop
  exact hs.meas_g.comp hm

private lemma sw_window {p γ C₀ ε a b l t c δ K B₁ D : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) (hs : Split p γ C₀ ε a b f d₁ g s)
    (hδ : 0 < δ) (hν : ∀ v, δ ≤ nuM v) (hK : 1 ≤ K)
    (hvel : swVelocity p C₀ ε K) (hc : 0 ≤ c) (hcδ : c ≤ δ / 2)
    (hl : l ∈ Ico a b) (ht : t ∈ Ico l b)
    (hB₁ : 0 ≤ B₁) (hD : 0 ≤ D)
    (hinit : ∀ x v, ang v ^ 4 * |g l x v| ≤ B₁)
    (hsmall : ∀ r ∈ Icc l t, ∀ x, swSmall p (D * Real.exp (c * (t - r))) (g r x))
    (hsrc : ∀ r ∈ Icc l t, Real.exp (-(γ * (r - a))) ≤ D * Real.exp (c * (t - r))) :
    ∀ x v, ang v ^ 4 * |g t x v| ≤ 2 * B₁ + 4 * K * D := by
  let E := fun r : ℝ => Real.exp (c * (t - r))
  have hEp : ∀ r, 0 < E r := fun r => Real.exp_pos _
  have hE : ∀ r ≤ t, 1 ≤ E r := by
    intro r hr
    exact Real.one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr hr))
  have hI : ∀ r ∈ Icc l t, r ∈ Ico a b :=
    fun r hr => ⟨hl.1.trans hr.1, hr.2.trans_lt ht.2⟩
  let S : Set ℝ := {y | ∃ r ∈ Icc l t, ∃ x v, y = ang v ^ 4 * |g r x v| / E r}
  have hne : S.Nonempty :=
    ⟨ang (0 : Vec3) ^ 4 * |g t 0 0| / E t, t, ⟨ht.1, le_rfl⟩, 0, 0, rfl⟩
  have hC : 0 ≤ C₀ := by linarith
  have hbd : BddAbove S := by
    refine ⟨C₀ * ε, ?_⟩
    rintro y ⟨r, hr, x, v, rfl⟩
    apply (div_le_iff₀ (hEp r)).mpr
    exact (hs.g_sup r (hI r hr) x v).trans
      (le_mul_of_one_le_right (mul_nonneg hC hε.le) (hE r hr.2))
  let W := sSup S
  have hw : ∀ r ∈ Icc l t, ∀ x v, ang v ^ 4 * |g r x v| ≤ W * E r := by
    intro r hr x v
    apply (div_le_iff₀ (hEp r)).mp
    exact le_csSup hbd ⟨r, hr, x, v, rfl⟩
  have hW : 0 ≤ W := by
    have h := hw t ⟨ht.1, le_rfl⟩ 0 0
    have h₀ : 0 ≤ ang (0 : Vec3) ^ 4 * |g t 0 0| := by positivity
    simpa [E] using h₀.trans h
  let A := B₁ + W / 2 + 2 * K * D
  have hK₀ : 0 ≤ K := by linarith
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hBA : B₁ ≤ A := by
    unfold A
    linarith [mul_nonneg hK₀ hD]
  have hnew : ∀ r ∈ Icc l t, ∀ x v, ang v ^ 4 * |g r x v| ≤ A * E r := by
    intro r hr x v
    let x₀ := x - (r - a) * v 0
    let X := fun y : ℝ => x₀ + (y - a) * v 0
    let F := fun y : ℝ => g y (X y) v
    let q := fun y : ℝ =>
      Lop (g y (X y)) v + Gam (g y (X y)) (g y (X y)) v + s y (X y) v
    have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
    have hq : IntervalIntegrable q volume a r := (hs.eq x₀ v r (hI r hr)).1
    have he : ∀ y ∈ Icc l r, F y = ∫ z in a..y, q z := by
      intro y hy
      exact (hs.eq x₀ v y (hI y ⟨hy.1, hy.2.trans hr.2⟩)).2
    have hi : ang v ^ 4 * |F l| ≤ A * Real.exp (c * (t - l)) :=
      (hinit (X l) v).trans (hBA.trans (le_mul_of_one_le_right hA (hE l ht.1)))
    have hb : ∀ y ∈ Icc l r, ang v ^ 4 * |q y + nuM v * F y| ≤
        (nuM v - c) * (A * Real.exp (c * (t - y))) := by
      intro y hy
      have hy' : y ∈ Icc l t := ⟨hy.1, hy.2.trans hr.2⟩
      have hyI := hI y hy'
      have hS : |s y (X y) v| ≤ C₀ * (D * E y) :=
        (hs.s_sup y hyI (X y) v).trans
          (mul_le_mul_of_nonneg_left (hsrc y hy') hC)
      have hforce := hvel (g y (X y)) (W * E y) (D * E y)
        (sw_meas_slice hs y (X y)) (mul_nonneg hW (hEp y).le)
        (mul_nonneg hD (hEp y).le) (hs.g_sup y hyI (X y))
        (hw y hy' (X y)) (hsmall y hy' (X y)) v (s y (X y) v) hS (hs.s_supp y (X y) v)
      have hcoef : nuM v / 2 ≤ nuM v - c := by linarith [hν v]
      calc
        _ ≤ nuM v * (W * E y / 4 + K * (D * E y)) := hforce
        _ = nuM v / 2 * ((W / 2 + 2 * K * D) * E y) := by ring
        _ ≤ nuM v / 2 * (A * E y) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply mul_le_mul_of_nonneg_right _ (hEp y).le
          unfold A
          linarith
        _ ≤ (nuM v - c) * (A * E y) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hA (hEp y).le)
    have h := sw_path hl.1 hr.1 hνv (show 0 ≤ ang v ^ 4 by positivity) hq he hi hb
    have hx : X r = x := by unfold X x₀; ring
    change ang v ^ 4 * |g r (X r) v| ≤ A * E r at h
    rwa [hx] at h
  have hWA : W ≤ A := by
    apply csSup_le hne
    rintro y ⟨r, hr, x, v, rfl⟩
    exact (div_le_iff₀ (hEp r)).mpr (hnew r hr x v)
  have hfinal : W ≤ 2 * B₁ + 4 * K * D := by
    unfold A at hWA
    linarith only [hWA]
  intro x v
  have h := hw t ⟨ht.1, le_rfl⟩ x v
  simpa [E] using h.trans (mul_le_mul_of_nonneg_right hfinal (hEp t).le)

private lemma sw_psq_nonneg (u : ℝ → Vec3 → ℝ) : 0 ≤ psq 0 u := by
  unfold psq
  apply integral_nonneg
  intro z
  simp only [pow_zero, one_mul]
  positivity

private lemma sw_dx_energy {g s : ℝ → ℝ → Vec3 → ℝ} {r M : ℝ}
    (he : E1 g s r + E2 g r ≤ M) : psq 0 (dX (g r)) ≤ M := by
  unfold E1 E2 at he
  linarith only [he, sw_psq_nonneg (dX^[2] (g r)), sw_psq_nonneg (dX^[3] (g r)),
    sw_psq_nonneg (gT g s r)]

private lemma sw_del_nonneg (hν : ∀ v, 0 ≤ nuM v) (g : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) :
    0 ≤ Del g r := by
  unfold Del psq
  apply integral_nonneg
  intro z
  exact mul_nonneg (pow_nonneg (hν _) _) (sq_nonneg _)

private lemma sw_mbase {a r c : ℝ} {g : ℝ → ℝ → Vec3 → ℝ}
    (hν : ∀ v, 0 ≤ nuM v) (har : a ≤ r) :
    Real.exp (-(c * (r - a))) ≤ mBar c a g r := by
  unfold mBar
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg har
  intro y _
  exact mul_nonneg (Real.exp_pos _).le (sw_del_nonneg hν g y)

private lemma sw_mback {a r t c : ℝ} {g : ℝ → ℝ → Vec3 → ℝ}
    (hν : ∀ v, 0 ≤ nuM v) (har : a ≤ r) (hrt : r ≤ t)
    (hi : IntervalIntegrable (Del g) volume a t) :
    Real.exp (-(c * (t - r))) * mBar c a g r ≤ mBar c a g t := by
  let F := fun y : ℝ => Real.exp (-(c * (t - y))) * Del g y
  have hf : IntervalIntegrable F volume a t := by
    have h : IntervalIntegrable (fun y => Del g y * Real.exp (-(c * (t - y)))) volume a t :=
      hi.mul_continuousOn (by fun_prop)
    simpa only [F, mul_comm] using h
  have hfr : IntervalIntegrable F volume a r := by
    apply hf.mono_set
    rw [uIcc_of_le har, uIcc_of_le (har.trans hrt)]
    exact Icc_subset_Icc le_rfl hrt
  have hft : IntervalIntegrable F volume r t := hfr.symm.trans hf
  have hadd := intervalIntegral.integral_add_adjacent_intervals hfr hft
  have hpos : 0 ≤ ∫ y in r..t, F y := by
    apply intervalIntegral.integral_nonneg hrt
    intro y _
    exact mul_nonneg (Real.exp_pos _).le (sw_del_nonneg hν g y)
  have he₁ : Real.exp (-(c * (t - r))) * Real.exp (-(c * (r - a))) =
      Real.exp (-(c * (t - a))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp (-(c * (t - r))) *
      (∫ y in a..r, Real.exp (-(c * (r - y))) * Del g y) = ∫ y in a..r, F y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  unfold mBar
  rw [mul_add, he₁, he₂]
  change _ ≤ Real.exp (-(c * (t - a))) + ∫ y in a..t, F y
  linarith only [hadd, hpos]

private lemma sw_profile {a r t c γ : ℝ} {g : ℝ → ℝ → Vec3 → ℝ}
    (hν : ∀ v, 0 ≤ nuM v) (har : a ≤ r) (hrt : r ≤ t)
    (hγ : 0 < γ) (hc : c ≤ γ) (hi : IntervalIntegrable (Del g) volume a t) :
    let R := mBar c a g t ^ (1 / 4 : ℝ) * Real.exp (c / 4 * (t - r))
    0 < R ∧ Real.exp (-(γ * (r - a))) ≤ R ∧ mBar c a g r ≤ R ^ 4 := by
  let R := mBar c a g t ^ (1 / 4 : ℝ) * Real.exp (c / 4 * (t - r))
  have hm : 0 < mBar c a g t :=
    (Real.exp_pos _).trans_le (sw_mbase hν (har.trans hrt))
  have hR : 0 < R := by
    unfold R
    positivity
  have hpow : (mBar c a g t ^ (1 / 4 : ℝ)) ^ 4 = mBar c a g t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  have hback := sw_mback (c := c) hν har hrt hi
  have h₁ : mBar c a g r ≤ Real.exp (c * (t - r)) * mBar c a g t := by
    have h := mul_le_mul_of_nonneg_left hback (Real.exp_pos (c * (t - r))).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  have h₂ : mBar c a g r ≤ R ^ 4 := by
    unfold R
    rw [mul_pow, hpow, ← Real.exp_nat_mul, mul_comm]
    convert h₁ using 2
    congr 1
    push_cast
    ring
  have h₃ : Real.exp (-(γ * (r - a))) ^ 4 ≤ R ^ 4 := by
    apply le_trans _ ((sw_mbase hν har).trans h₂)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have hprod := mul_le_mul_of_nonneg_right (show c ≤ 4 * γ by linarith) (sub_nonneg.mpr har)
    linarith only [hprod]
  have h₄ : Real.exp (-(γ * (r - a))) ≤ R := by
    by_contra! h
    exact (not_lt_of_ge h₃) (pow_lt_pow_left₀ h hR.le (by decide : (4 : ℕ) ≠ 0))
  exact ⟨hR, h₄, h₂⟩

private lemma sw_sq_integrable {δ : ℝ} (hδ : 0 < δ) (hνm : Measurable nuM)
    (hν : ∀ v, δ ≤ nuM v) {u : ℝ → Vec3 → ℝ}
    (hi : Integrable (fun z : Phase => nuM z.2 ^ 2 * u z.1 z.2 ^ 2) volume) :
    Integrable (fun z : Phase => u z.1 z.2 ^ 2) volume := by
  have hm : Measurable (fun z : Phase => (nuM z.2 ^ 2)⁻¹) :=
    ((hνm.comp measurable_snd).pow_const 2).inv
  have he : (fun z : Phase => u z.1 z.2 ^ 2) =
      (fun z : Phase => (nuM z.2 ^ 2)⁻¹ * (nuM z.2 ^ 2 * u z.1 z.2 ^ 2)) := by
    funext z
    have hv : 0 < nuM z.2 := hδ.trans_le (hν _)
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hv.ne')]
  have hmeas : AEStronglyMeasurable (fun z : Phase => u z.1 z.2 ^ 2) volume := by
    rw [he]
    exact hm.aestronglyMeasurable.mul hi.aestronglyMeasurable
  apply (hi.const_mul ((δ ^ 2)⁻¹)).mono' hmeas
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
  have hsq : δ ^ 2 ≤ nuM z.2 ^ 2 := by
    nlinarith [hν z.2]
  have hcoef : 1 ≤ (δ ^ 2)⁻¹ * nuM z.2 ^ 2 := by
    rw [← div_eq_inv_mul]
    exact (one_le_div (by positivity : 0 < δ ^ 2)).mpr hsq
  exact le_mul_of_one_le_left (sq_nonneg _) hcoef

private lemma sw_line {u : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hi : Integrable (fun y => k * u y ^ 2 + k⁻¹ * deriv u y ^ 2) volume)
    (x : ℝ) :
    u x ^ 2 ≤ 2 * ∫ y : ℝ, k * u y ^ 2 + k⁻¹ * deriv u y ^ 2 := by
  let F := fun y => k * u y ^ 2 + k⁻¹ * deriv u y ^ 2
  let S := ∫ y : ℝ, F y
  have hf : ∀ y, 0 ≤ F y := by
    intro y
    unfold F
    positivity
  have hfi : ∀ a b, IntervalIntegrable F volume a b :=
    fun _ _ => ⟨hi.integrableOn, hi.integrableOn⟩
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hdc : Continuous (deriv u) := hu.continuous_deriv (by simp)
  have hstep : ∀ y ≤ x, u x ^ 2 - u y ^ 2 ≤ S := by
    intro y hy
    have hder : ∀ z, HasDerivAt (fun r => u r ^ 2) (2 * u z * deriv u z) z := by
      intro z
      convert (hd z).hasDerivAt.pow 2 using 1 <;> norm_num <;> ring
    have hdi : IntervalIntegrable (fun z => 2 * u z * deriv u z) volume y x :=
      ((continuous_const.mul hu.continuous).mul hdc).intervalIntegrable _ _
    have hint : (∫ z in y..x, 2 * u z * deriv u z) = u x ^ 2 - u y ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hder z) hdi
    rw [← hint]
    calc
      _ ≤ ∫ z in y..x, F z := by
        apply intervalIntegral.integral_mono_on hy hdi (hfi y x)
        intro z _
        change 2 * u z * deriv u z ≤ k * u z ^ 2 + k⁻¹ * deriv u z ^ 2
        apply le_of_mul_le_mul_left _ hk
        have he : k * (k * u z ^ 2 + k⁻¹ * deriv u z ^ 2) =
            (k * u z) ^ 2 + deriv u z ^ 2 := by
          rw [mul_add, mul_inv_cancel_left₀ hk.ne']
          ring
        rw [he]
        nlinarith only [sq_nonneg (k * u z - deriv u z)]
      _ ≤ S := by
        rw [intervalIntegral.integral_of_le hy]
        exact setIntegral_le_integral hi (ae_of_all _ hf)
  let l := x - k⁻¹
  have hl : l ≤ x := sub_le_self _ (by positivity)
  have havg : (∫ _y in l..x, k * (u x ^ 2 - S)) ≤ ∫ y in l..x, F y := by
    apply intervalIntegral.integral_mono_on hl intervalIntegrable_const (hfi l x)
    intro y hy
    have h := hstep y hy.2
    calc
      _ ≤ k * u y ^ 2 := mul_le_mul_of_nonneg_left (by linarith only [h]) hk.le
      _ ≤ F y := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hk.le) (sq_nonneg _))
  have hval : (∫ _y in l..x, k * (u x ^ 2 - S)) = u x ^ 2 - S := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    unfold l
    rw [sub_sub_cancel, inv_mul_cancel_left₀ hk.ne']
  have hsub : (∫ y in l..x, F y) ≤ S := by
    rw [intervalIntegral.integral_of_le hl]
    exact setIntegral_le_integral hi (ae_of_all _ hf)
  change u x ^ 2 ≤ 2 * S
  linarith only [havg, hval, hsub]

private lemma sw_sobolev {u : ℝ → Vec3 → ℝ} {k : ℝ} (hk : 0 < k)
    (hu : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun x => u x v))
    (hi : Integrable (fun z : Phase => u z.1 z.2 ^ 2) volume)
    (hd : Integrable (fun z : Phase => dX u z.1 z.2 ^ 2) volume) (x : ℝ) :
    vsq 0 (u x) ≤ 2 * (k * psq 0 u + k⁻¹ * psq 0 (dX u)) := by
  let F := fun z : Phase => k * u z.1 z.2 ^ 2 + k⁻¹ * dX u z.1 z.2 ^ 2
  have hf : Integrable F ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
    (hi.const_mul k).add (hd.const_mul k⁻¹)
  have hslice : ∀ᵐ v : Vec3 ∂volume, Integrable (fun y : ℝ => F (y, v)) volume := by
    first | exact hf.prod_left_ae | exact hf.prod_right_ae
  have houter : Integrable (fun v : Vec3 => ∫ y : ℝ, F (y, v)) volume := by
    first | exact hf.integral_prod_right | exact hf.integral_prod_left
  have hpoint : ∀ᵐ v : Vec3 ∂volume, u x v ^ 2 ≤ 2 * ∫ y : ℝ, F (y, v) := by
    filter_upwards [hslice] with v hv
    exact sw_line hk (hu v) hv x
  have htotal : (∫ v : Vec3, ∫ y : ℝ, F (y, v)) =
      k * psq 0 u + k⁻¹ * psq 0 (dX u) := by
    rw [← integral_prod_symm F hf]
    change (∫ z : Phase, F z) = _
    unfold F psq
    simp only [pow_zero, one_mul]
    rw [integral_add (hi.const_mul k) (hd.const_mul k⁻¹),
      integral_const_mul, integral_const_mul]
  unfold vsq
  simp only [pow_zero, one_mul]
  by_cases hx : Integrable (fun v => u x v ^ 2) volume
  · calc
      _ ≤ ∫ v : Vec3, 2 * ∫ y : ℝ, F (y, v) :=
        integral_mono_ae hx (houter.const_mul 2) hpoint
      _ = _ := by rw [integral_const_mul, htotal]
  · rw [integral_undef hx]
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg hk.le (sw_psq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hk.le) (sw_psq_nonneg _)))

private lemma sw_energy_slice {p γ C₀ ε a b E δ c r R : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hC₀ : 1 ≤ C₀) (hE : 1 ≤ E) (hδ : 0 < δ)
    (hνm : Measurable nuM) (hν : ∀ v, δ ≤ nuM v)
    (hs : Split p γ C₀ ε a b f d₁ g s) (hr : r ∈ Ico a b)
    (he : E1 g s r + E2 g r ≤ E * mBar c a g r)
    (hR : 0 < R) (hm : mBar c a g r ≤ R ^ 4) :
    ∀ x, vsq 0 (g r x) ≤ ((C₀ + E + 1) * R) ^ 2 := by
  obtain ⟨B₀, hb₀, _⟩ := hs.g_tame 0 r hr
  obtain ⟨B₁, hb₁, _⟩ := hs.g_tame 1 r hr
  have hi : Integrable (fun z : Phase => g r z.1 z.2 ^ 2) volume :=
    sw_sq_integrable hδ hνm hν (u := g r) (hb₀ r ⟨hr.1, le_rfl⟩).2.1
  have hd : Integrable (fun z : Phase => dX (g r) z.1 z.2 ^ 2) volume :=
    sw_sq_integrable hδ hνm hν (u := dX (g r)) (hb₁ r ⟨hr.1, le_rfl⟩).2.1
  have hdx : psq 0 (dX (g r)) ≤ E * R ^ 4 :=
    (sw_dx_energy he).trans (mul_le_mul_of_nonneg_left hm (by linarith))
  have hscale : (R ^ 2)⁻¹ * (E * R ^ 4) = E * R ^ 2 := by
    field_simp
    <;> ring
  have hcoef : 2 * (C₀ + E) ≤ (C₀ + E + 1) ^ 2 := by
    nlinarith [sq_nonneg (C₀ + E)]
  intro x
  calc
    _ ≤ 2 * (R ^ 2 * psq 0 (g r) + (R ^ 2)⁻¹ * psq 0 (dX (g r))) :=
      sw_sobolev (by positivity) (hs.g_smooth r hr) hi hd x
    _ ≤ 2 * (R ^ 2 * C₀ + (R ^ 2)⁻¹ * (E * R ^ 4)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hs.g_sq r hr) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hdx (by positivity))) (by norm_num)
    _ = 2 * (C₀ + E) * R ^ 2 := by rw [hscale]; ring
    _ ≤ (C₀ + E + 1) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = _ := by ring

private lemma sw_first {p γ C₀ ε a b E δ c K J C : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hγ : 0 < γ) (hC₀ : 1 ≤ C₀) (hE : 1 ≤ E)
    (hδ : 0 < δ) (hνm : Measurable nuM) (hν : ∀ v, δ ≤ nuM v)
    (hc : 0 < c) (hcγ : c ≤ γ) (hcδ : c ≤ δ)
    (hK : 1 ≤ K) (hvel : swVelocity p C₀ ε K)
    (hJ : 1 ≤ J) (hM : ∀ v, ang v ^ p * |sM v| ≤ J * ang v ^ 4)
    (hC : C₀ + J * (4 * K * (C₀ + E + 1)) ≤ C)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hab : a < b)
    (hne : ∀ r ∈ Ico a b, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε)
    (hs : Split p γ C₀ ε a b f d₁ g s)
    (hi : ∀ r ∈ Ico a b, IntervalIntegrable (Del g) volume a r)
    (he : ∀ r ∈ Ico a b, E1 g s r + E2 g r ≤ E * mBar c a g r) :
    ∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤
      ENNReal.ofReal (C * mBar c a g t ^ (1 / 4 : ℝ)) ∧
      ∀ x v, ang v ^ 4 * |g t x v| ≤ C * mBar c a g t ^ (1 / 4 : ℝ) := by
  intro t ht
  have hν₀ : ∀ v, 0 ≤ nuM v := fun v => hδ.le.trans (hν v)
  let R := mBar c a g t ^ (1 / 4 : ℝ)
  let L := C₀ + E + 1
  have hL : 1 ≤ L := by unfold L; linarith
  have hL₀ : 0 ≤ L := by linarith
  have hm : 0 < mBar c a g t := (Real.exp_pos _).trans_le (sw_mbase hν₀ ht.1)
  have hR : 0 < R := by unfold R; positivity
  have hI : ∀ r ∈ Icc a t, r ∈ Ico a b :=
    fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hprof : ∀ r ∈ Icc a t,
      0 < R * Real.exp (c / 4 * (t - r)) ∧
      Real.exp (-(γ * (r - a))) ≤ R * Real.exp (c / 4 * (t - r)) ∧
      mBar c a g r ≤ (R * Real.exp (c / 4 * (t - r))) ^ 4 := by
    intro r hr
    exact sw_profile hν₀ hr.1 hr.2 hγ hcγ (hi t ht)
  have hsmall : ∀ r ∈ Icc a t, ∀ x,
      swSmall p (L * R * Real.exp (c / 4 * (t - r))) (g r x) := by
    intro r hr x
    obtain ⟨hpos, _, hback⟩ := hprof r hr
    right
    rw [mul_assoc]
    exact sw_energy_slice hC₀ hE hδ hνm hν hs (hI r hr) (he r (hI r hr)) hpos hback x
  have hsrc : ∀ r ∈ Icc a t,
      Real.exp (-(γ * (r - a))) ≤ L * R * Real.exp (c / 4 * (t - r)) := by
    intro r hr
    rw [mul_assoc]
    exact (hprof r hr).2.1.trans (le_mul_of_one_le_left (hprof r hr).1.le hL)
  have hinit : ∀ x v, ang v ^ 4 * |g a x v| ≤ 0 := by
    intro x v
    simp [hs.g_zero x v]
  have hw := sw_window hC₀ hε.1 hs hδ hν hK hvel
    (show 0 ≤ c / 4 by linarith) (by linarith)
    (show a ∈ Ico a b from ⟨le_rfl, hab⟩) ht
    (le_refl (0 : ℝ)) (mul_nonneg hL₀ hR.le) hinit hsmall hsrc
  have hw' : ∀ x v, ang v ^ 4 * |g t x v| ≤ 4 * K * L * R := by
    intro x v
    exact (hw x v).trans (by ring_nf; exact le_rfl)
  have hexp : Real.exp (-(γ * (t - a))) ≤ R := by
    simpa using (hprof t ⟨ht.1, le_rfl⟩).2.1
  have hC₀' : 0 ≤ C₀ := by linarith
  have hrough : phaseNorm p (d₁ t) ≤ ENNReal.ofReal (C₀ * R) :=
    (sw_rough hε.2 hab hne hs ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hC₀'))
  have hC' : C₀ + J * (4 * K * L) ≤ C := hC
  constructor
  · apply (sw_recombine hs ht (mul_nonneg hC₀' hR.le) hJ hM hrough hw').trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (C₀ + J * (4 * K * L)) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right hC' hR.le
  · have hcoef : 4 * K * L ≤ C := by
      have hK₀ : 0 ≤ K := by linarith
      have hmul : 4 * K * L ≤ J * (4 * K * L) :=
        le_mul_of_one_le_left (by positivity) hJ
      linarith only [hmul, hC₀', hC']
    intro x v
    exact (hw' x v).trans (mul_le_mul_of_nonneg_right hcoef hR.le)

private lemma sw_second {p γ C₀ ε a b δ K C : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hγ : 0 < γ) (hC₀ : 1 ≤ C₀)
    (hδ : 0 < δ) (hν : ∀ v, δ ≤ nuM v)
    (hK : 1 ≤ K) (hvel : swVelocity p C₀ ε K)
    (hC : 2 + 4 * K * C₀ ≤ C)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hab : a < b)
    (hne : ∀ r ∈ Ico a b, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε)
    (hs : Split p γ C₀ ε a b f d₁ g s) :
    ∀ l ∈ Ico a b, ∀ t ∈ Ico l b, ∀ B₁ B : ℝ, 0 ≤ B₁ → 0 ≤ B →
      (∀ x v, ang v ^ 4 * |g l x v| ≤ B₁) →
      (∀ r ∈ Icc l t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B ∨
        ∀ x, vsq 0 (g r x) ≤ B ^ 2) →
      ∀ x v, ang v ^ 4 * |g t x v| ≤ C * (B₁ + B + Real.exp (-(γ * (l - a)))) := by
  intro l hl t ht B₁ B hB₁ hB hinit hbound
  let e := Real.exp (-(γ * (l - a)))
  let D := B + C₀ * e
  have he : 0 < e := Real.exp_pos _
  have hC₀' : 0 ≤ C₀ := by linarith
  have hD : 0 ≤ D := add_nonneg hB (mul_nonneg hC₀' he.le)
  have hBD : B ≤ D := le_add_of_nonneg_right (mul_nonneg hC₀' he.le)
  have hed : e ≤ D := by
    have h : e ≤ C₀ * e := le_mul_of_one_le_left he.le hC₀
    unfold D
    linarith only [h, hB]
  have hdec : ∀ r ∈ Icc l t, Real.exp (-(γ * (r - a))) ≤ e := by
    intro r hr
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hr.1] : l - a ≤ r - a) hγ.le)
  have hI : ∀ r ∈ Icc l t, r ∈ Ico a b :=
    fun r hr => ⟨hl.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hsmall : ∀ r ∈ Icc l t, ∀ x,
      swSmall p (D * Real.exp (0 * (t - r))) (g r x) := by
    intro r hr x
    simp only [zero_mul, Real.exp_zero, mul_one]
    rcases hbound r hr with hb | hb
    · have hrough : phaseNorm p (d₁ r) ≤ ENNReal.ofReal (C₀ * e) :=
        (sw_rough hε.2 hab hne hs (hI r hr)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdec r hr) hC₀'))
      exact sw_small_of_phase hs (hI r hr) (mul_nonneg hC₀' he.le) hB
        (le_refl D) hrough hb x
    · right
      exact (hb x).trans (by nlinarith only [hBD, hB, hD])
  have hsrc : ∀ r ∈ Icc l t, Real.exp (-(γ * (r - a))) ≤ D * Real.exp (0 * (t - r)) := by
    intro r hr
    simpa using (hdec r hr).trans hed
  have hw := sw_window hC₀ hε.1 hs hδ hν hK hvel
    (le_refl (0 : ℝ)) (by linarith) hl ht hB₁ hD hinit hsmall hsrc
  have hK₀ : 0 ≤ K := by linarith
  have hcoef : 4 * K ≤ 4 * K * C₀ :=
    le_mul_of_one_le_right (by positivity) hC₀
  have h₁ : 2 ≤ C := by
    linarith [mul_nonneg (show 0 ≤ 4 * K by positivity) hC₀']
  have h₂ : 4 * K ≤ C := by linarith
  have h₃ : 4 * K * C₀ ≤ C := by linarith
  intro x v
  calc
    _ ≤ 2 * B₁ + 4 * K * D := hw x v
    _ = 2 * B₁ + 4 * K * B + 4 * K * C₀ * e := by unfold D; ring
    _ ≤ C * B₁ + C * B + C * e :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hB₁)
        (mul_le_mul_of_nonneg_right h₂ hB)) (mul_le_mul_of_nonneg_right h₃ he.le)
    _ = C * (B₁ + B + Real.exp (-(γ * (l - a)))) := by unfold e; ring

/-- **Lemma 5.4:** the supremum norm of the gas is controlled by the mean dissipation in the near past. -/
theorem sup_bounds (H : CitedInputs) {p P h γ C₀ : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hC₀ : 1 ≤ C₀) :
    ∃ cm ∈ Ioo (0 : ℝ) γ, ∀ c₂ ∈ Ioc (0 : ℝ) cm, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ εs ∈ Ioc (0 : ℝ) ε₀,
      ∀ (a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ), 0 ≤ a → a < b →
      IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
      (∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal εs) → Split p γ C₀ εs a b f d₁ g s →
        (∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (C * mBar c₂ a g t ^ (1 / 4 : ℝ)) ∧
          ∀ x v, ang v ^ 4 * |g t x v| ≤ C * mBar c₂ a g t ^ (1 / 4 : ℝ)) ∧
        ∀ t₁ ∈ Ico a b, ∀ t ∈ Ico t₁ b, ∀ B₁ B : ℝ, 0 ≤ B₁ → 0 ≤ B → (∀ x v, ang v ^ 4 * |g t₁ x v| ≤ B₁) →
          (∀ r ∈ Icc t₁ t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B ∨ ∀ x, vsq 0 (g r x) ≤ B ^ 2) →
            ∀ x v, ang v ^ 4 * |g t x v| ≤ C * (B₁ + B + Real.exp (-(γ * (t₁ - a)))) := by
  obtain ⟨cm, hcm, henergy⟩ := energy_bounds H hp hP hh hγ hC₀
  obtain ⟨hνm, δ, hδ, hν⟩ := sw_frequency
  obtain ⟨J, hJ, hM⟩ := sw_gaussian p
  obtain ⟨K, hK, η, hη, hv⟩ := sw_velocity H hp hC₀ hδ hν
  refine ⟨min cm δ, ⟨lt_min hcm.1 hδ, (min_le_left _ _).trans_lt hcm.2⟩, ?_⟩
  intro c₂ hc₂
  have hcc : c₂ ≤ cm := hc₂.2.trans (min_le_left _ _)
  have hcd : c₂ ≤ δ := hc₂.2.trans (min_le_right _ _)
  have hcg : c₂ ≤ γ := hcc.trans hcm.2.le
  obtain ⟨E, hE, ε₁, hε₁, hest⟩ := henergy c₂ ⟨hc₂.1, hcc⟩
  let C := max 1 (max (C₀ + J * (4 * K * (C₀ + E + 1))) (2 + 4 * K * C₀))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : C₀ + J * (4 * K * (C₀ + E + 1)) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 2 + 4 * K * C₀ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, min ε₁ η, ⟨lt_min hε₁.1 hη, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro εs hεs a b f f₀ d₁ g s ha hab hf hP₀ hh₀ hne hs
  have hεe : εs ∈ Ioc (0 : ℝ) ε₁ := ⟨hεs.1, hεs.2.trans (min_le_left _ _)⟩
  have hεv : εs ∈ Ioc (0 : ℝ) η := ⟨hεs.1, hεs.2.trans (min_le_right _ _)⟩
  have hε : εs ∈ Ioc (0 : ℝ) 1 := ⟨hεs.1, hεe.2.trans hε₁.2.le⟩
  obtain ⟨hi, he, _⟩ := hest εs hεe a b f f₀ d₁ g s ha hab hf hP₀ hh₀ hne hs
  have hvel := hv εs hεv
  constructor
  · exact sw_first hγ.1 hC₀ hE hδ hνm hν hc₂.1 hcg hcd hK hvel hJ hM hC₁
      hε hab hne hs (fun r hr => (hi r hr).1) he
  · exact sw_second hγ.1 hC₀ hδ hν hK hvel hC₂ hε hab hne hs

end DiffusionWaves
