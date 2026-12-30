-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitTimeAuxA

import Mathlib.Tactic

@[expose] public section

/-! # The right side of the equation of the rough part in square mean, at one time -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The square mean with the weight `⟨v⟩^{p+3}`. -/
noncomputable def J2 (p t : ℝ) (G : STV → ℝ) : ℝ≥0∞ := ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * G (t, z) ^ 2)

lemma one_le_rh' {p : ℝ} (hp : 0 ≤ p) (v : Vec3) : 1 ≤ ENNReal.ofReal nu1 * rh' p v := by
  have hn := nu1_pos
  have ha := one_le_ang v
  have ha0 := ang_pos v
  have hv := nuM_pos v
  unfold rh'
  rw [← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ang v ^ (1 : ℝ) ≤ ang v ^ (p + 2) := Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  rw [Real.rpow_one] at h1
  have h2 := nuM_le v
  rw [← mul_assoc, mul_comm nu1, mul_assoc, inv_mul_eq_div, le_div_iff₀ hv, one_mul]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hn.le)

lemma rh_le (p : ℝ) (v : Vec3) : rh p v ≤ ENNReal.ofReal (nu1 * ang v ^ (p + 3)) := by
  have hn := nu1_pos
  have ha0 := ang_pos v
  unfold rh
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ang v ^ (p + 3) = ang v * ang v ^ (p + 2) := by
    rw [show p + 3 = 1 + (p + 2) by ring, Real.rpow_add ha0, Real.rpow_one]
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (nuM_le v) (Real.rpow_nonneg ha0.le _)

lemma rh_J2 (p t : ℝ) (G : STV → ℝ) : (∫⁻ z : Phase, rh p z.2 * aE G (t, z) ^ 2) ≤ ENNReal.ofReal nu1 * J2 p t G := by
  have hn := nu1_pos
  unfold J2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have ha0 := Real.rpow_nonneg (ang_pos z.2).le (p + 3)
  rw [aE_two,ENNReal.ofReal_mul ha0, ← mul_assoc, ← ENNReal.ofReal_mul hn.le]
  exact mul_le_mul_left (rh_le p z.2) _

/-- A velocity operator that is bounded in square mean with weights. -/
lemma S2_lift {T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞} (hT : ∀ {G : STV → ℝ≥0∞}, Measurable G → Measurable (lft T G)) {p C : ℝ} (hp : 0 ≤ p)
    (h : ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, rh' p v * T G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rh p w * G w ^ 2)
    {F G : STV → ℝ} (hG : Measurable G) {t : ℝ} (hF : ∀ z : Phase, aE F (t, z) ≤ lft T (aE G) (t, z)) :
    S2 t F ≤ ENNReal.ofReal (nu1 * (max C 0 * nu1)) * J2 p t G := by
  have hn := nu1_pos
  have h1 := sq_lift hT h (aE_meas hG) t
  calc S2 t F ≤ ∫⁻ z : Phase, ENNReal.ofReal nu1 * (rh' p z.2 * lft T (aE G) (t, z) ^ 2) := lintegral_mono fun z => by
        calc aE F (t, z) ^ 2 ≤ 1 * lft T (aE G) (t, z) ^ 2 := by rw [one_mul]; exact pow_le_pow_left' (hF z) 2
          _ ≤ ENNReal.ofReal nu1 * rh' p z.2 * lft T (aE G) (t, z) ^ 2 := mul_le_mul_left (one_le_rh' hp z.2) _
          _ = _ := mul_assoc _ _ _
    _ = ENNReal.ofReal nu1 * ∫⁻ z : Phase, rh' p z.2 * lft T (aE G) (t, z) ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal nu1 * (ENNReal.ofReal (max C 0) * (ENNReal.ofReal nu1 * J2 p t G)) := by
        refine mul_le_mul_right (h1.trans ?_) _
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (rh_J2 p t G)
    _ = _ := by rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_mul (le_max_right _ _)]; ring

/-- Factors that grow at most like `⟨v⟩`. -/
lemma S2_ang {p t κ : ℝ} (hp : 0 ≤ p) (hκ : 0 ≤ κ) {F G : STV → ℝ} (h : ∀ z : Phase, |F (t, z)| ≤ κ * ang z.2 * |G (t, z)|) :
    S2 t F ≤ ENNReal.ofReal (κ ^ 2) * J2 p t G := by
  unfold J2
  rw [S2_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have ha := one_le_ang z.2
  have ha0 := ang_pos z.2
  rw [← ENNReal.ofReal_mul (sq_nonneg κ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ang z.2 ^ (2 : ℝ) ≤ ang z.2 ^ (p + 3) := Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  rw [Real.rpow_two] at h1
  calc F (t, z) ^ 2 = |F (t, z)| ^ 2 := (sq_abs _).symm
    _ ≤ (κ * ang z.2 * |G (t, z)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h z) 2
    _ = κ ^ 2 * (ang z.2 ^ 2 * G (t, z) ^ 2) := by rw [mul_pow, mul_pow, sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (sq_nonneg κ)

/-- The right side of the linear equation with the quadratic term. -/
lemma S2_rhs (H : CitedInputs) {p B ε₁ : ℝ} (hp : 6 < p) {φ : ℝ → ℝ} (hφ : Mol ε₁ φ) : ∃ C : ℝ, 0 < C ∧
    ∀ {A : ℝ} {d Y : STV → ℝ}, PB p A d → PB p 3 Y → ∀ t, S2 t (linR B φ d (Qb d Y)) ≤ ENNReal.ofReal C * J2 p t d := by
  have hp0 : 0 ≤ p := by linarith
  have hn := nu1_pos
  obtain ⟨C₁, h₁⟩ := kbE_sq H hp
  obtain ⟨C₂, hC₂, h₂⟩ := QT_sq H hp
  set K₁ := nu1 * (max C₁ 0 * nu1) with hK₁
  set K₂ := nu1 * (max (9 * C₂) 0 * nu1) with hK₂
  have hK₁0 : 0 ≤ K₁ := by have := le_max_right C₁ 0; positivity
  have hK₂0 : 0 ≤ K₂ := by have := le_max_right (9 * C₂) 0; positivity
  refine ⟨2 * (2 * (K₁ + K₁) + K₂) + 1, by positivity, fun {A d Y} hd hY t => ?_⟩
  have e1 : S2 t (opR kap d) ≤ ENNReal.ofReal K₁ * J2 p t d :=
    S2_lift (fun hG => lft_kop_meas kbE_meas hG) hp0 h₁ hd.1 fun z => opR_abs (l := kbE) (fun v w => ENNReal.ofReal_le_ofReal (kap_abs v w)) d (t, z)
  have e2 : S2 t (opR (kS B) d) ≤ ENNReal.ofReal K₁ * J2 p t d :=
    S2_lift (fun hG => lft_kop_meas kbE_meas hG) hp0 h₁ hd.1 fun z => opR_abs (l := kbE) (fun v w => ENNReal.ofReal_le_ofReal (kS_abs B v w)) d (t, z)
  have e3 : S2 t (cvR φ (opR (kS B) d)) ≤ ENNReal.ofReal K₁ * J2 p t d := by
    refine (S2_cv hφ.meas (opR_meas (kS_meas B) hd.1) t).trans ?_
    have : (∫⁻ y, ENNReal.ofReal |φ y|) = 1 := by
      rw [← hφ.mass]; exact lintegral_congr fun y => by rw [abs_of_nonneg (hφ.nonneg y)]
    rw [this, one_pow, one_mul]; exact e2
  have e4 : S2 t (Qb d Y) ≤ ENNReal.ofReal K₂ * J2 p t d := by
    refine S2_lift (T := fun G v => ENNReal.ofReal 3 * QT p G v) (fun hG => (lft_QT_meas p hG).const_mul _) hp0 (fun G hG => ?_) hd.1 fun z => Qb_abs hd.1 hY (t, z)
    have e9 : ENNReal.ofReal 3 ^ 2 = ENNReal.ofReal 9 := by rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
    calc _ = ENNReal.ofReal 9 * ∫⁻ v, rh' p v * QT p G v ^ 2 := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← e9]
          exact lintegral_congr fun v => by ring
      _ ≤ ENNReal.ofReal 9 * (ENNReal.ofReal C₂ * ∫⁻ w, rh p w * G w ^ 2) := mul_le_mul_right (h₂ G hG) _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  have hm1 := opR_meas kap_meas hd.1
  have hm2 := cvR_meas hφ.meas (opR_meas (kS_meas B) hd.1)
  have h5 : S2 t (linR B φ d (Qb d Y)) ≤ 2 * (S2 t (fun z => opR kap d z - cvR φ (opR (kS B) d) z) + S2 t (Qb d Y)) := S2_add (hm1.sub hm2)
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  calc _ ≤ 2 * (2 * (ENNReal.ofReal K₁ * J2 p t d + ENNReal.ofReal K₁ * J2 p t d) + ENNReal.ofReal K₂ * J2 p t d) := by
        refine h5.trans ?_
        gcongr
        refine (S2_sub hm1).trans ?_
        gcongr
    _ = ENNReal.ofReal (2 * (2 * (K₁ + K₁) + K₂)) * J2 p t d := by
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add (by positivity) hK₂0, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add hK₁0 hK₁0, ← two]
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end DiffusionWaves.SplitAux
