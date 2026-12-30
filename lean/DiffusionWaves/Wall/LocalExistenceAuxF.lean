-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxB

public import GasFollowsEuler.Steps.EntropyCutoffAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# The weighted difference of the gain of the upper and of the lower function at one point
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-- `⟨v⟩² + κ` for the particles that move to the wall, and `⟨v⟩²` for the others. -/
noncomputable def wlW (κ : ℝ) (v : Vec3) : ℝ := ang v ^ 2 + if v 0 < 0 then κ else 0

lemma wl_W_meas (κ : ℝ) : Measurable (wlW κ) := by
  have h : Measurable fun v : Vec3 => v 0 := by fun_prop
  exact (wl_ang_meas.pow_const 2).add (Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const)

lemma wl_W_low {κ : ℝ} (hκ : 0 ≤ κ) (v : Vec3) : ang v ^ 2 ≤ wlW κ v := by
  unfold wlW
  split_ifs <;> linarith

lemma wl_W_pos {κ : ℝ} (hκ : 0 ≤ κ) (v : Vec3) : 0 < wlW κ v :=
  lt_of_lt_of_le (pow_pos (ang_pos v) 2) (wl_W_low hκ v)

lemma wl_W_high {κ : ℝ} (hκ : 0 ≤ κ) (v : Vec3) : wlW κ v ≤ (1 + κ) * ang v ^ 2 := by
  have h : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
  have h2 : κ ≤ κ * ang v ^ 2 := le_mul_of_one_le_right hκ h
  unfold wlW
  split_ifs <;> linarith [mul_nonneg hκ (sq_nonneg (ang v))]

/-- `⟨v⟩^{3-p}`, an integrable function. -/
lemma wl_cube (p : ℝ) (v : Vec3) : ang v ^ (-(p - 3)) = ang v ^ 3 / ang v ^ p := by
  rw [show -(p - 3) = 3 - p by ring, Real.rpow_sub (ang_pos v)]
  norm_num

lemma wl_vel_cube {p a : ℝ} {g : Vec3 → ℝ} (hg : WLVel p a g) (v : Vec3) : ang v ^ 3 * g v ≤ a * ang v ^ (-(p - 3)) := by
  rw [wl_cube, ← mul_div_assoc, le_div_iff₀ (wl_pow_pos p v)]
  calc ang v ^ 3 * g v * ang v ^ p = ang v ^ 3 * (ang v ^ p * g v) := by ring
    _ ≤ ang v ^ 3 * a := mul_le_mul_of_nonneg_left (hg.2 v).2 (pow_nonneg (ang_pos v).le 3)
    _ = _ := mul_comm _ _

lemma wl_int_cube {p a : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : WLVel p a g) : Integrable fun v : Vec3 => ang v ^ 3 * g v := by
  refine ((integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul a).mono' ((wl_ang_meas.pow_const 3).mul hg.1).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le 3) (hg.2 v).1)]
  exact wl_vel_cube hg v

lemma wl_int_low {p a : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : WLVel p a g) {k : Vec3 → ℝ} (hk : Measurable k) {A : ℝ}
    (hb : ∀ v, 0 ≤ k v ∧ k v ≤ A * ang v ^ 3) : Integrable fun v : Vec3 => k v * g v := by
  refine ((wl_int_cube hp hg).const_mul A).mono' (hk.mul hg.1).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hb v).1 (hg.2 v).1), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb v).2 (hg.2 v).1

/-- The difference of two ordered functions has the same bound. -/
lemma wl_vel_sub {p a : ℝ} {g h : Vec3 → ℝ} (hg : WLVel p a g) (hh : WLVel p a h) (hgh : g ≤ h) : WLVel p a (fun v => h v - g v) := by
  refine ⟨hh.1.sub hg.1, fun v => ⟨sub_nonneg.mpr (hgh v), ?_⟩⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (wl_pow_pos p v).le) (hh.2 v).2
  linarith [(hg.2 v).1]

/-- The frequency is at most linear in the mean of `⟨v⟩ g`. -/
lemma wl_nu_le {p a : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : WLVel p a g) (v : Vec3) :
    nu g v ≤ 2 * ang v * ∫ w : Vec3, ang w * g w := by
  have h1 : Integrable fun w : Vec3 => ang w * g w := wl_int_low hp hg wl_ang_meas (A := 1) fun w =>
    ⟨(ang_pos w).le, by rw [one_mul]; exact le_self_pow₀ (one_le_ang w) (by norm_num)⟩
  have h2 : ∀ w : Vec3, ‖v - w‖ * g w ≤ 2 * ang v * (ang w * g w) := fun w => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul v w) (hg.2 w).1
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hg.2 w).1) (h1.const_mul _)
    (Eventually.of_forall h2)

lemma wl_mean_le {p a : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : WLVel p a g) :
    (∫ w : Vec3, ang w * g w) ≤ a * ∫ v : Vec3, ang v ^ (-(p - 3)) := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (ang_pos w).le (hg.2 w).1)
    ((integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul a) (Eventually.of_forall fun w => ?_)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hg.2 w).1) (wl_vel_cube hg w)
  exact le_self_pow₀ (one_le_ang w) (by norm_num)

/-- Mass and energy are conserved. -/
lemma wl_conserve {p a κ : ℝ} (hp : 6 < p) (ha : 0 ≤ a) {g : Vec3 → ℝ} (hg : WLVel p a g) :
    Integrable (fun v : Vec3 => (ang v ^ 2 + κ) * Q g v) ∧ (∫ v : Vec3, (ang v ^ 2 + κ) * Q g v) = 0 := by
  have h := wl_adm hg
  have he : (fun v : Vec3 => (ang v ^ 2 + κ) * Q g v) = fun v => ((1 + κ) + 0 * v 0 + 1 * ‖v‖ ^ 2) * Q g v := by
    funext v
    rw [ang_sq]
    ring
  rw [he]
  exact ec_invariant hp ha h (1 + κ) 0 1

/-- The weighted integral of the difference of the sources. The terms with the third moment of `h - g` cancel. -/
lemma wl_slice_gain {p b C κ : ℝ} (hp : 6 < p) (hb : 1 ≤ b) (hC : 1 ≤ C) (hκ : 0 ≤ κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ Icc (0 : ℝ) (2 * b), ∀ g h : Vec3 → ℝ, WLVel p a g → WLVel p a h → g ≤ h → ∀ s : Vec3 → ℝ, Measurable s →
      (∀ v, 0 ≤ s v ∧ s v ≤ wlRaw b C h g v - wlRaw b C g h v) →
        (∫⁻ v, ENNReal.ofReal (wlW κ v * s v)) ≤ (∫⁻ v, ENNReal.ofReal (wlW κ v * (wlRate b C v * (h v - g v)))) +
          ENNReal.ofReal K * ∫⁻ v, ENNReal.ofReal (wlW κ v * (h v - g v)) := by
  obtain ⟨η, C₀, c, hc⟩ := LocalAux.exists_consts hp
  set I := ∫ v : Vec3, ang v ^ (-(p - 3)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hIi : Integrable fun v : Vec3 => ang v ^ (-(p - 3)) := integrable_ang_rpow_neg (by linarith)
  refine ⟨(1 + κ) * (4 * (2 * b)) * I + κ * (2 * (2 * b * I)), by positivity, ?_⟩
  intro a ha g h hg hh hgh s hsm hs
  have hd := wl_vel_sub hg hh hgh
  set d : Vec3 → ℝ := fun v => h v - g v with hdd
  set D := ∫ w : Vec3, ang w * d w with hD
  have hD0 : 0 ≤ D := integral_nonneg fun w => mul_nonneg (ang_pos w).le (hd.2 w).1
  have hWd : Integrable fun v : Vec3 => wlW κ v * d v := wl_int_low hp hd (wl_W_meas κ) (A := 1 + κ) fun v =>
    ⟨(wl_W_pos hκ v).le, (wl_W_high hκ v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_ang v) (by norm_num)) (by linarith))⟩
  have hDW : D ≤ ∫ v, wlW κ v * d v := by
    refine integral_mono (wl_int_low hp hd wl_ang_meas (A := 1) fun w =>
      ⟨(ang_pos w).le, by rw [one_mul]; exact le_self_pow₀ (one_le_ang w) (by norm_num)⟩) hWd fun v => ?_
    exact mul_le_mul_of_nonneg_right ((le_self_pow₀ (one_le_ang v) (by norm_num)).trans (wl_W_low hκ v)) (hd.2 v).1
  have hWr : Integrable fun v : Vec3 => wlW κ v * (wlRate b C v * d v) := by
    have h1 := wl_int_low hp hd ((wl_W_meas κ).mul (wl_rate_meas b C)) (A := (1 + κ) * (C * (2 * b))) fun v => by
      refine ⟨mul_nonneg (wl_W_pos hκ v).le (wl_rate_nonneg hb hC v), ?_⟩
      calc wlW κ v * wlRate b C v ≤ ((1 + κ) * ang v ^ 2) * (C * (2 * b) * ang v) :=
            mul_le_mul_of_nonneg_right (wl_W_high hκ v) (wl_rate_nonneg hb hC v)
        _ = _ := by ring
    refine h1.congr (Eventually.of_forall fun v => ?_)
    show wlW κ v * wlRate b C v * d v = _
    ring
  have hνd : ∀ v, nu h v - nu g v = nu d v := fun v => by
    unfold nu
    rw [← integral_sub (hc.loss a ha.1 h (wl_adm hh) v).1 (hc.loss a ha.1 g (wl_adm hg) v).1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hdd]
    ring
  have hνd0 : ∀ v, 0 ≤ nu d v := fun v => LocalAux.nu_nonneg (fun w => (hd.2 w).1) v
  have hνdl : ∀ v, nu d v ≤ 2 * ang v * D := fun v => wl_nu_le hp hd v
  have hνg : ∀ v, nu g v ≤ 2 * ang v * (2 * b * I) := fun v => (wl_nu_le hp hg v).trans
    (mul_le_mul_of_nonneg_left ((wl_mean_le hp hg).trans (mul_le_mul_of_nonneg_right ha.2 hI0)) (by linarith [ang_pos v]))
  obtain ⟨hQh, hQh0⟩ := wl_conserve (κ := κ) hp ha.1 hh
  obtain ⟨hQg, hQg0⟩ := wl_conserve (κ := κ) hp ha.1 hg
  have hAd : Integrable fun v : Vec3 => ang v * d v := wl_int_low hp hd wl_ang_meas (A := 1) fun w =>
    ⟨(ang_pos w).le, by rw [one_mul]; exact le_self_pow₀ (one_le_ang w) (by norm_num)⟩
  have hpt : ∀ v, wlW κ v * s v ≤ (wlW κ v * (wlRate b C v * d v) + ((ang v ^ 2 + κ) * Q h v - (ang v ^ 2 + κ) * Q g v)) +
      ((1 + κ) * (2 * D) * (2 * (2 * b)) * ang v ^ (-(p - 3)) + κ * (2 * (2 * b * I)) * (ang v * d v)) := by
    intro v
    have ha1 := one_le_ang v
    have hW := (wl_W_pos hκ v).le
    have hgain := wl_gain_mono hc ha.1 hg hh hgh v
    have hg0 := (hg.2 v).1
    have hh0 := (hh.2 v).1
    have hd0 : 0 ≤ d v := (hd.2 v).1
    have hdv : h v = g v + d v := by simp only [hdd]; ring
    have hνh : nu h v = nu g v + nu d v := by linarith [hνd v]
    have hνg0 : 0 ≤ nu g v := LocalAux.nu_nonneg (fun w => (hg.2 w).1) v
    have h1 : wlRaw b C h g v - wlRaw b C g h v =
        (Qplus h h v - Qplus g g v) + wlRate b C v * d v + (nu d v * g v - nu g v * d v) := by
      rw [wl_raw_eq, wl_raw_eq, hνh, hdv]
      ring
    have h2 : Qplus h h v = Q h v + h v * nu h v := by unfold Q; ring
    have h3 : Qplus g g v = Q g v + g v * nu g v := by unfold Q; ring
    have h4 : wlW κ v * s v ≤ wlW κ v * (wlRate b C v * d v) + ang v ^ 2 * ((Qplus h h v - Qplus g g v) + (nu d v * g v - nu g v * d v)) +
        κ * ((Qplus h h v - Qplus g g v) + nu d v * g v) := by
      have h5 := mul_le_mul_of_nonneg_left (hs v).2 hW
      rw [h1] at h5
      have h6 : (if v 0 < 0 then κ else 0) * ((Qplus h h v - Qplus g g v) + (nu d v * g v - nu g v * d v)) ≤
          κ * ((Qplus h h v - Qplus g g v) + nu d v * g v) := by
        have h7 : 0 ≤ (Qplus h h v - Qplus g g v) + nu d v * g v := add_nonneg (sub_nonneg.mpr hgain) (mul_nonneg (hνd0 v) hg0)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hνg0 hd0]) hκ
        · rw [zero_mul]; exact mul_nonneg hκ h7
      have h8 : wlW κ v * ((Qplus h h v - Qplus g g v) + wlRate b C v * d v + (nu d v * g v - nu g v * d v)) =
          wlW κ v * (wlRate b C v * d v) + ang v ^ 2 * ((Qplus h h v - Qplus g g v) + (nu d v * g v - nu g v * d v)) +
            (if v 0 < 0 then κ else 0) * ((Qplus h h v - Qplus g g v) + (nu d v * g v - nu g v * d v)) := by
        unfold wlW
        ring
      linarith
    have h9 : ang v ^ 2 * ((Qplus h h v - Qplus g g v) + (nu d v * g v - nu g v * d v)) + κ * ((Qplus h h v - Qplus g g v) + nu d v * g v) =
        ((ang v ^ 2 + κ) * Q h v - (ang v ^ 2 + κ) * Q g v) + (ang v ^ 2 + κ) * (nu d v * (h v + g v)) + κ * (nu g v * d v) := by
      rw [h2, h3, hνh, hdv]
      ring
    have h10 : (ang v ^ 2 + κ) * (nu d v * (h v + g v)) ≤ (1 + κ) * (2 * D) * (2 * (2 * b)) * ang v ^ (-(p - 3)) := by
      have h11 : ang v ^ 3 * (h v + g v) ≤ 2 * (2 * b) * ang v ^ (-(p - 3)) := by
        have h12 := wl_vel_cube hh v
        have h13 := wl_vel_cube hg v
        have h14 := mul_le_mul_of_nonneg_right ha.2 (Real.rpow_nonneg (ang_pos v).le (-(p - 3)))
        linarith
      calc (ang v ^ 2 + κ) * (nu d v * (h v + g v)) ≤ ((1 + κ) * ang v ^ 2) * ((2 * ang v * D) * (h v + g v)) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right (hνdl v) (by linarith)) (mul_nonneg (hνd0 v) (by linarith)) (by positivity)
            have : κ ≤ κ * ang v ^ 2 := le_mul_of_one_le_right hκ (one_le_pow₀ ha1)
            linarith
        _ = (1 + κ) * (2 * D) * (ang v ^ 3 * (h v + g v)) := by ring
        _ ≤ (1 + κ) * (2 * D) * (2 * (2 * b) * ang v ^ (-(p - 3))) := mul_le_mul_of_nonneg_left h11 (by positivity)
        _ = _ := by ring
    have h15 : κ * (nu g v * d v) ≤ κ * (2 * (2 * b * I)) * (ang v * d v) := by
      calc κ * (nu g v * d v) ≤ κ * ((2 * ang v * (2 * b * I)) * d v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hνg v) hd0) hκ
        _ = _ := by ring
    linarith
  have hR1 : Integrable fun v => wlW κ v * (wlRate b C v * d v) + ((ang v ^ 2 + κ) * Q h v - (ang v ^ 2 + κ) * Q g v) := hWr.add (hQh.sub hQg)
  have hR2 : Integrable fun v => (1 + κ) * (2 * D) * (2 * (2 * b)) * ang v ^ (-(p - 3)) + κ * (2 * (2 * b * I)) * (ang v * d v) :=
    (hIi.const_mul _).add (hAd.const_mul _)
  have hWs0 : ∀ v, 0 ≤ wlW κ v * s v := fun v => mul_nonneg (wl_W_pos hκ v).le (hs v).1
  have hWs : Integrable fun v => wlW κ v * s v := by
    refine (hR1.add hR2).mono' ((wl_W_meas κ).mul hsm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hWs0 v)]
    exact hpt v
  have hint : (∫ v, wlW κ v * s v) ≤ (∫ v, wlW κ v * (wlRate b C v * d v)) +
      ((1 + κ) * (4 * (2 * b)) * I + κ * (2 * (2 * b * I))) * ∫ v, wlW κ v * d v := by
    have h1 := integral_mono hWs (hR1.add hR2) hpt
    have h2 : (∫ v, ((wlW κ v * (wlRate b C v * d v) + ((ang v ^ 2 + κ) * Q h v - (ang v ^ 2 + κ) * Q g v)) +
        ((1 + κ) * (2 * D) * (2 * (2 * b)) * ang v ^ (-(p - 3)) + κ * (2 * (2 * b * I)) * (ang v * d v)))) =
        (∫ v, wlW κ v * (wlRate b C v * d v)) + ((1 + κ) * (2 * D) * (2 * (2 * b)) * I + κ * (2 * (2 * b * I)) * D) := by
      have hQs : Integrable fun v => (ang v ^ 2 + κ) * Q h v - (ang v ^ 2 + κ) * Q g v := hQh.sub hQg
      rw [integral_add hR1 hR2, integral_add hWr hQs, integral_sub hQh hQg, hQh0, hQg0,
        integral_add (hIi.const_mul _) (hAd.const_mul _), integral_const_mul, integral_const_mul]
      ring
    have h3 : (1 + κ) * (2 * D) * (2 * (2 * b)) * I + κ * (2 * (2 * b * I)) * D =
        ((1 + κ) * (4 * (2 * b)) * I + κ * (2 * (2 * b * I))) * D := by ring
    have h4 := mul_le_mul_of_nonneg_left hDW (show 0 ≤ (1 + κ) * (4 * (2 * b)) * I + κ * (2 * (2 * b * I)) by positivity)
    have h5 := h1.trans (le_of_eq h2)
    linarith
  have hr0 : ∀ v, 0 ≤ wlW κ v * (wlRate b C v * d v) := fun v =>
    mul_nonneg (wl_W_pos hκ v).le (mul_nonneg (wl_rate_nonneg hb hC v) (hd.2 v).1)
  have hd0 : ∀ v, 0 ≤ wlW κ v * d v := fun v => mul_nonneg (wl_W_pos hκ v).le (hd.2 v).1
  rw [← ofReal_integral_eq_lintegral_ofReal hWs (Eventually.of_forall hWs0),
    ← ofReal_integral_eq_lintegral_ofReal hWr (Eventually.of_forall hr0),
    ← ofReal_integral_eq_lintegral_ofReal hWd (Eventually.of_forall hd0), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (integral_nonneg hr0) (mul_nonneg (by positivity) (integral_nonneg hd0))]
  exact ENNReal.ofReal_le_ofReal hint

end DiffusionWaves
