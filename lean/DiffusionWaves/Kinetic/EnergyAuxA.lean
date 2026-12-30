-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxP

import Mathlib.Tactic

@[expose] public section

/-!
# The collision operator on functions of polynomial growth

Bilinearity of `Γ`, its bound in weighted `L²` spaces, the conservation laws, and the coercivity of `𝓛`.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### `Γ` on functions of polynomial growth -/

lemma pg_bd {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : ∃ K, 0 ≤ K ∧ ∀ v, |h v| ≤ K * ang v ^ k := by
  obtain ⟨-, K, hK⟩ := H
  refine ⟨|K|, abs_nonneg _, fun v => (hK v).trans ?_⟩
  have := (pow_pos (ang_pos v) k).le
  gcongr
  exact le_abs_self K

lemma ker_meas (v : Vec3) : Measurable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * sM p.1) :=
  (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul (measurable_sM.comp measurable_fst)

/-- The integrand of the gain part. -/
noncomputable def gI (h₁ h₂ : Vec3 → ℝ) (v : Vec3) (p : Vec3 × Sphere2) : ℝ :=
  ‖v - p.1‖ * sM p.1 * (h₁ (vPost v p.1 p.2.1) * h₂ (wPost v p.1 p.2.1))

lemma gI_meas {h₁ h₂ : Vec3 → ℝ} (m₁ : Measurable h₁) (m₂ : Measurable h₂) (v : Vec3) : Measurable (gI h₁ h₂ v) :=
  (ker_meas v).mul ((m₁.comp (meas_vP v)).mul (m₂.comp (meas_wP v)))

lemma gI_le {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (b₁ : ∀ v, |h₁ v| ≤ K₁ * ang v ^ k)
    (b₂ : ∀ v, |h₂ v| ≤ K₂ * ang v ^ l) (v : Vec3) (p : Vec3 × Sphere2) :
    |gI h₁ h₂ v p| ≤ 2 * (K₁ * K₂) * ang v ^ (k + l + 1) * (ang p.1 ^ (k + l + 1) * sM p.1) := by
  have hs := sM_pos p.1
  have hv := ang_pos v
  have hw := ang_pos p.1
  have c₁ : |h₁ (vPost v p.1 p.2.1)| ≤ K₁ * (ang v * ang p.1) ^ k := (b₁ _).trans (by
    have h1 := CorrAux.ang_vPost_le v p.1 p.2
    have h2 := ang_pos (vPost v p.1 p.2.1)
    gcongr)
  have c₂ : |h₂ (wPost v p.1 p.2.1)| ≤ K₂ * (ang v * ang p.1) ^ l := (b₂ _).trans (by
    have h1 := CorrAux.ang_wPost_le v p.1 p.2
    have h2 := ang_pos (wPost v p.1 p.2.1)
    gcongr)
  unfold gI
  rw [abs_mul, abs_mul (h₁ _), abs_of_nonneg (by positivity : 0 ≤ ‖v - p.1‖ * sM p.1)]
  calc _ ≤ 2 * ang v * ang p.1 * sM p.1 * (K₁ * (ang v * ang p.1) ^ k * (K₂ * (ang v * ang p.1) ^ l)) := by
        gcongr; exact dist_le v p.1
    _ = _ := by simp only [pow_add, mul_pow, pow_one]; ring

lemma gI_int {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (v : Vec3) :
    Integrable (gI h₁ h₂ v) (volume.prod sphereProb) := by
  obtain ⟨K₁, hK₁, b₁⟩ := pg_bd H₁
  obtain ⟨K₂, hK₂, b₂⟩ := pg_bd H₂
  exact (((sM_int (k + l + 1)).const_mul (2 * (K₁ * K₂) * ang v ^ (k + l + 1))).comp_fst sphereProb).mono'
    (gI_meas H₁.1 H₂.1 v).aestronglyMeasurable (Eventually.of_forall fun p => gI_le hK₁ hK₂ b₁ b₂ v p)

lemma gp_gI {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (v : Vec3) :
    gp h₁ h₂ v = ∫ p, gI h₁ h₂ v p ∂(volume.prod sphereProb) := by
  rw [integral_prod _ (gI_int H₁ H₂ v)]
  rfl

lemma lI_int {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Integrable (fun w => ‖v - w‖ * sM w * h w) := by
  obtain ⟨K, hK, b⟩ := pg_bd H
  refine ((sM_int (k + 1)).const_mul (2 * ang v * K)).mono' (((by fun_prop : Measurable fun w => ‖v - w‖).mul
    measurable_sM).mul H.1).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have hs := sM_pos w
  have hv := ang_pos v
  have hw := ang_pos w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖ * sM w)]
  calc _ ≤ 2 * ang v * ang w * sM w * (K * ang w ^ k) := by gcongr; exacts [dist_le v w, b w]
    _ = _ := by rw [pow_succ]; ring

lemma meas_gp {h₁ h₂ : Vec3 → ℝ} (H₁ : Measurable h₁) (m₂ : Measurable h₂) : Measurable (gp h₁ h₂) := by
  have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * sM q.1.2 *
      (h₁ (vPost q.1.1 q.1.2 q.2.1) * h₂ (wPost q.1.1 q.1.2 q.2.1))) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      (measurable_sM.comp (by fun_prop))).mul ((H₁.comp CorrAux.continuous_vPost.measurable).mul
        (m₂.comp CorrAux.continuous_wPost.measurable))
  exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

lemma meas_ls {h : Vec3 → ℝ} (H : Measurable h) : Measurable (ls h) := by
  have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * sM q.2 * h q.2) :=
    ((by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (measurable_sM.comp measurable_snd)).mul
      (H.comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma pg_gp {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) : Pg (k + l + 1) (gp h₁ h₂) := by
  obtain ⟨K₁, hK₁, b₁⟩ := pg_bd H₁
  obtain ⟨K₂, hK₂, b₂⟩ := pg_bd H₂
  refine ⟨meas_gp H₁.1 H₂.1, 2 * (K₁ * K₂) * ∫ w, ang w ^ (k + l + 1) * sM w, fun v => ?_⟩
  rw [gp_gI H₁ H₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((sM_int (k + l + 1)).const_mul (2 * (K₁ * K₂) * ang v ^ (k + l + 1))).comp_fst sphereProb)
    (Eventually.of_forall fun p => gI_le hK₁ hK₂ b₁ b₂ v p)).trans (le_of_eq ?_)
  rw [integral_fun_fst (μ := volume) (ν := sphereProb) (fun w : Vec3 => 2 * (K₁ * K₂) * ang v ^ (k + l + 1) *
    (ang w ^ (k + l + 1) * sM w)), probReal_univ, one_smul, integral_const_mul]
  ring

lemma pg_ls {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Pg 1 (ls h) := by
  obtain ⟨K, hK, b⟩ := pg_bd H
  refine ⟨meas_ls H.1, 2 * K * ∫ w, ang w ^ (k + 1) * sM w, fun v => ?_⟩
  unfold ls
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((sM_int (k + 1)).const_mul (2 * ang v * K)) (Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
  · have hs := sM_pos w
    have hv := ang_pos v
    have hw := ang_pos w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖ * sM w)]
    calc _ ≤ 2 * ang v * ang w * sM w * (K * ang w ^ k) := by gcongr; exacts [dist_le v w, b w]
      _ = _ := by rw [pow_succ]; ring
  · rw [integral_const_mul]
    ring

lemma pg_Gam {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) : Pg (k + l + 1) (Gam h₁ h₂) := by
  have e : Gam h₁ h₂ = fun v => gp h₁ h₂ v - (1 / 2) * (h₁ v * ls h₂ v + h₂ v * ls h₁ v) := by
    funext v; rw [Gam_eq]; ring
  rw [e]
  exact (pg_gp H₁ H₂).sub ((((H₁.mul (pg_ls H₂)).up (by omega)).add ((H₂.mul (pg_ls H₁)).up (by omega))).smul _)

lemma pg_Lop {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Pg (k + 1) (Lop h) := by
  rw [show Lop h = fun v => 2 * Gam sM h v from funext (Lop_eq h)]
  simpa using (pg_Gam pg_sM H).smul 2

lemma Gam_add_left' {k l m : ℕ} {h₁ h₂ h : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (H : Pg m h) (v : Vec3) :
    Gam (fun w => h₁ w + h₂ w) h v = Gam h₁ h v + Gam h₂ h v := by
  have H12 : Pg (k + l) fun w => h₁ w + h₂ w := (H₁.up (by omega)).add (H₂.up (by omega))
  have e1 : gp (fun w => h₁ w + h₂ w) h v = gp h₁ h v + gp h₂ h v := by
    rw [gp_gI H12 H, gp_gI H₁ H, gp_gI H₂ H, ← integral_add (gI_int H₁ H v) (gI_int H₂ H v)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [gI]
    ring
  have e2 : ls (fun w => h₁ w + h₂ w) v = ls h₁ v + ls h₂ v := by
    unfold ls
    rw [← integral_add (lI_int H₁ v) (lI_int H₂ v)]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  rw [Gam_eq, Gam_eq, Gam_eq, e1, e2]
  ring

lemma Gam_smul_left (c : ℝ) (h₁ h₂ : Vec3 → ℝ) (v : Vec3) : Gam (fun w => c * h₁ w) h₂ v = c * Gam h₁ h₂ v := by
  have e1 : gp (fun w => c * h₁ w) h₂ v = c * gp h₁ h₂ v := by
    unfold gp
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  have e2 : ls (fun w => c * h₁ w) v = c * ls h₁ v := by
    unfold ls
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  rw [Gam_eq, Gam_eq, e1, e2]
  ring

lemma Gam_add_right' {k l m : ℕ} {h₁ h₂ h : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (H : Pg m h) (v : Vec3) :
    Gam h (fun w => h₁ w + h₂ w) v = Gam h h₁ v + Gam h h₂ v := by
  rw [Gam_symm (fun w => h₁ w + h₂ w) h, Gam_add_left' H₁ H₂ H, Gam_symm h h₁, Gam_symm h h₂]

lemma Gam_smul_right (c : ℝ) (h₁ h₂ : Vec3 → ℝ) (v : Vec3) : Gam h₁ (fun w => c * h₂ w) v = c * Gam h₁ h₂ v := by
  rw [Gam_symm (fun w => c * h₂ w) h₁, Gam_smul_left, Gam_symm h₁ h₂]

lemma Lop_sub {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (v : Vec3) :
    Lop (fun w => h₁ w - h₂ w) v = Lop h₁ v - Lop h₂ v := by
  have e : (fun w => h₁ w - h₂ w) = fun w => h₁ w + (-1) * h₂ w := by funext w; ring
  rw [Lop_eq, Lop_eq, Lop_eq, e, Gam_add_right' H₁ (H₂.smul (-1)) pg_sM, Gam_smul_right]
  ring

/-! ### The bound of `Γ` in `L²` -/

lemma gp_nn : ∃ C > (0 : ℝ), ∀ (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
    (∫⁻ v, ENNReal.ofReal (ang v ^ 1 * (gp h₁ h₂ v / ang v) ^ 2)) ≤ ENNReal.ofReal C * (nn 1 h₁ * nn 1 h₂) := by
  obtain ⟨C, hC, hp⟩ := gp_point
  obtain ⟨K, hK, hsK⟩ := sM_bd 0
  simp only [pow_zero, one_mul] at hsK
  refine ⟨C * (2 * K), by positivity, fun h₁ h₂ m₁ m₂ => ?_⟩
  set F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ w v' w' => ENNReal.ofReal (sM w * (h₁ v' * h₂ w') ^ 2) with hF
  have hFm : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) := by
    refine Measurable.ennreal_ofReal ?_
    exact (measurable_sM.comp (measurable_snd.comp measurable_fst)).mul
        (((m₁.comp (measurable_fst.comp measurable_snd)).mul (m₂.comp (measurable_snd.comp measurable_snd))).pow_const 2)
  have s1 : (∫⁻ v, ENNReal.ofReal (ang v ^ 1 * (gp h₁ h₂ v / ang v) ^ 2)) ≤ ENNReal.ofReal C *
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have hv := ang_pos v
    have e1 : ang v ^ 1 * (gp h₁ h₂ v / ang v) ^ 2 = (ang v)⁻¹ * gp h₁ h₂ v ^ 2 := by
      field_simp
    rw [e1, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (hp h₁ h₂ m₁ m₂ v) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show (ang v)⁻¹ * (C * ang v) = C by field_simp]
  rw [collision_exchange_lintegral F hFm] at s1
  refine s1.trans ?_
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have s2 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (2 * K) * ENNReal.ofReal (ang v ^ 1 * h₁ v ^ 2) *
        ENNReal.ofReal (ang w ^ 1 * h₂ w ^ 2) := by
    refine lintegral_mono fun v => lintegral_mono fun w => ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * K) * ENNReal.ofReal (ang v ^ 1 * h₁ v ^ 2) *
        ENNReal.ofReal (ang w ^ 1 * h₂ w ^ 2)) fun σ => ?_).trans (by simp)
    have hv := ang_pos v
    have hw := ang_pos w
    simp only [hF]
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 := dist_le v w
    have b4 := hsK (wPost v w σ.1)
    have b5 := sM_pos (wPost v w σ.1)
    calc _ ≤ 2 * ang v * ang w * (K * (h₁ v * h₂ w) ^ 2) := by gcongr
      _ = _ := by ring
  refine s2.trans (le_of_eq ?_)
  have h3 : ∀ v, (∫⁻ w : Vec3, ENNReal.ofReal (2 * K) * ENNReal.ofReal (ang v ^ 1 * h₁ v ^ 2) * ENNReal.ofReal (ang w ^ 1 * h₂ w ^ 2)) =
      ENNReal.ofReal (2 * K) * (ENNReal.ofReal (ang v ^ 1 * h₁ v ^ 2) * nn 1 h₂) := fun v => by
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc]
    rfl
  rw [lintegral_congr h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ (nn_meas m₁)]
  rfl

/-- `Γ` is bounded: `∫ ⟨v⟩^{-1} Γ(h₁, h₂)² ≤ C ∫ ⟨v⟩ h₁² ∫ ⟨v⟩ h₂²`. -/
lemma Gam_nn : ∃ C > (0 : ℝ), ∀ (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
    ni (Gam h₁ h₂) ≤ ENNReal.ofReal C * (nn 1 h₁ * nn 1 h₂) := by
  obtain ⟨C₁, hC₁, k1⟩ := gp_nn
  obtain ⟨C₃, hC₃, k3⟩ := ls_point
  refine ⟨2 * C₁ + 2 * C₃, by positivity, fun h₁ h₂ m₁ m₂ => ?_⟩
  have hma := measurable_ang
  have mg1 := meas_gp m₁ m₂
  have part : ∀ {f h : Vec3 → ℝ}, Measurable f → Measurable h →
      (∫⁻ v, ENNReal.ofReal (ang v ^ 1 * (f v / ang v) ^ 2 * ls h v ^ 2)) ≤ ENNReal.ofReal C₃ * (nn 1 f * nn 1 h) := by
    intro f h mf mh
    calc _ ≤ ∫⁻ v, ENNReal.ofReal C₃ * nn 1 h * ENNReal.ofReal (ang v ^ 1 * f v ^ 2) := by
          refine lintegral_mono fun v => ?_
          have hv := ang_pos v
          rw [ENNReal.ofReal_mul (by positivity)]
          refine (mul_le_mul_right (k3 1 h mh v) _).trans (le_of_eq ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show ang v ^ 1 * (f v / ang v) ^ 2 * (C₃ * ang v ^ 2) = C₃ * (ang v ^ 1 * f v ^ 2) by field_simp,
            ENNReal.ofReal_mul hC₃.le]
          ring
      _ = _ := by
          rw [lintegral_const_mul _ (nn_meas mf)]
          unfold nn
          ring
  have p1 : ∀ v, ENNReal.ofReal (ang v ^ 1 * (Gam h₁ h₂ v / ang v) ^ 2) ≤
      2 * ENNReal.ofReal (ang v ^ 1 * (gp h₁ h₂ v / ang v) ^ 2) +
        (ENNReal.ofReal (ang v ^ 1 * (h₁ v / ang v) ^ 2 * ls h₂ v ^ 2) + ENNReal.ofReal (ang v ^ 1 * (h₂ v / ang v) ^ 2 * ls h₁ v ^ 2)) := by
    intro v
    have hv := ang_pos v
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Gam_eq]
    set x := gp h₁ h₂ v / ang v
    set y := h₁ v / ang v * ls h₂ v
    set z := h₂ v / ang v * ls h₁ v
    have e : (gp h₁ h₂ v - (h₁ v * ls h₂ v + h₂ v * ls h₁ v) / 2) / ang v = x - (y + z) / 2 := by
      simp only [x, y, z]
      field_simp
    have h2 : (x - (y + z) / 2) ^ 2 ≤ 2 * x ^ 2 + (y ^ 2 + z ^ 2) := by
      nlinarith [sq_nonneg (x + (y + z) / 2), sq_nonneg (y - z)]
    rw [e]
    calc _ ≤ ang v ^ 1 * (2 * x ^ 2 + (y ^ 2 + z ^ 2)) := by gcongr
      _ = _ := by simp only [y, z]; ring
  unfold ni
  refine (lintegral_mono p1).trans ?_
  have m1 : Measurable (fun v => ENNReal.ofReal (ang v ^ 1 * (gp h₁ h₂ v / ang v) ^ 2)) := by fun_prop
  have ml := meas_ls m₂
  have m2 : Measurable (fun v => ENNReal.ofReal (ang v ^ 1 * (h₁ v / ang v) ^ 2 * ls h₂ v ^ 2)) := by fun_prop
  rw [lintegral_add_left (m1.const_mul 2), lintegral_add_left m2, lintegral_const_mul _ m1]
  calc _ ≤ 2 * (ENNReal.ofReal C₁ * (nn 1 h₁ * nn 1 h₂)) + (ENNReal.ofReal C₃ * (nn 1 h₁ * nn 1 h₂) +
        ENNReal.ofReal C₃ * (nn 1 h₂ * nn 1 h₁)) := by gcongr; exacts [k1 h₁ h₂ m₁ m₂, part m₁ m₂, part m₂ m₁]
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ring

/-! ### The conservation laws -/

lemma sMh_pbd' (q : ℕ) {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : ∃ K, PBd (q : ℝ) K fun v => sM v * h v := by
  obtain ⟨B, hB0, hB⟩ := pg_bd H
  obtain ⟨S, hS, hs⟩ := sM_bd (q + k)
  refine ⟨S * B, measurable_sM.mul H.1, Eventually.of_forall fun v => ?_⟩
  have h2 := sM_pos v
  have h0 := ang_pos v
  have h3 := pow_pos (ang_pos v) q
  rw [abs_mul, abs_of_pos h2, Real.rpow_neg (ang_pos v).le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h3]
  calc _ ≤ sM v * (B * ang v ^ k) * ang v ^ q := by gcongr; exact hB v
    _ = ang v ^ (q + k) * sM v * B := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact hs v

/-- `Γ(h₁, h₂)` is orthogonal to the invariants. -/
lemma inv_Gam {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) :
    ∫ v, sM v * (LinInv.inv a b d v * Gam h₁ h₂ v) = 0 := by
  have diag : ∀ {k : ℕ} {h : Vec3 → ℝ}, Pg k h → ∫ v, sM v * (LinInv.inv a b d v * Gam h h v) = 0 := by
    intro k h H
    obtain ⟨K, hK⟩ := sMh_pbd' 7 H
    rw [← inv_orth hK (by norm_num) a b d]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hs := (sM_pos v).ne'
    have e : Qbilin (fun w => sM w * h w) (fun w => sM w * h w) v = Q (fun w => sM w * h w) v := by unfold Qbilin Q; ring
    simp only [Gam, e]
    field_simp
  have H12 : Pg (k + l) fun w => h₁ w + h₂ w := (H₁.up (by omega)).add (H₂.up (by omega))
  have e : ∀ v, Gam h₁ h₂ v = 1 / 2 * (Gam (fun w => h₁ w + h₂ w) (fun w => h₁ w + h₂ w) v - Gam h₁ h₁ v - Gam h₂ h₂ v) := fun v => by
    rw [Gam_add_left' H₁ H₂ H12, Gam_add_right' H₁ H₂ H₁, Gam_add_right' H₁ H₂ H₂, Gam_symm h₁ h₂]
    ring
  have i1 := ((pg_inv a b d).mul (pg_Gam H12 H12)).int
  have i2 := ((pg_inv a b d).mul (pg_Gam H₁ H₁)).int
  have i3 := ((pg_inv a b d).mul (pg_Gam H₂ H₂)).int
  have e2 : (fun v => sM v * (LinInv.inv a b d v * Gam h₁ h₂ v)) = fun v => 1 / 2 *
      (sM v * (LinInv.inv a b d v * Gam (fun w => h₁ w + h₂ w) (fun w => h₁ w + h₂ w) v) -
        sM v * (LinInv.inv a b d v * Gam h₁ h₁ v) - sM v * (LinInv.inv a b d v * Gam h₂ h₂ v)) := by
    funext v; rw [e]; ring
  have i12 : Integrable fun v => sM v * (LinInv.inv a b d v * Gam (fun w => h₁ w + h₂ w) (fun w => h₁ w + h₂ w) v) -
        sM v * (LinInv.inv a b d v * Gam h₁ h₁ v) := i1.sub i2
  rw [e2, integral_const_mul, integral_sub i12 i3, integral_sub i1 i2, diag H12, diag H₁, diag H₂]
  simp

lemma phi_inv (j : Fin 9) (hj : j ≤ 4) : ∃ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ), ∀ v, phi j v = LinInv.inv a b d v := by
  rcases five j hj with h | h | h | h | h <;> subst h
  · exact ⟨1, 0, 0, fun v => by simp [(phi_vals v).1, LinInv.inv]⟩
  · exact ⟨0, ![1, 0, 0], 0, fun v => by simp [(phi_vals v).2.1, LinInv.inv]⟩
  · exact ⟨0, ![0, 1, 0], 0, fun v => by simp [(phi_vals v).2.2.1, LinInv.inv]⟩
  · exact ⟨0, ![0, 0, 1], 0, fun v => by simp [(phi_vals v).2.2.2.1, LinInv.inv]⟩
  · exact ⟨0, 0, 1, fun v => by simp [(phi_vals v).2.2.2.2.1, LinInv.inv]⟩

lemma mg_Gam {k l : ℕ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Pg k h₁) (H₂ : Pg l h₂) (j : Fin 9) (hj : j ≤ 4) : mg (Gam h₁ h₂) j = 0 := by
  obtain ⟨a, b, d, h⟩ := phi_inv j hj
  unfold mg
  simp only [h]
  exact inv_Gam H₁ H₂ a b d

lemma mg_smul (c : ℝ) (h : Vec3 → ℝ) (j : Fin 9) : mg (fun v => c * h v) j = c * mg h j := by
  unfold mg
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma mg_add {k l : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg l g) (j : Fin 9) : mg (fun v => f v + g v) j = mg f j + mg g j := by
  unfold mg
  rw [← integral_add ((pg_phi j).mul hf).int ((pg_phi j).mul hg).int]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma mg_sub {k l : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg l g) (j : Fin 9) : mg (fun v => f v - g v) j = mg f j - mg g j := by
  unfold mg
  rw [← integral_sub ((pg_phi j).mul hf).int ((pg_phi j).mul hg).int]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma mg_Lop {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (Lop h) j = 0 := by
  rw [show Lop h = fun v => 2 * Gam sM h v from funext (Lop_eq h), mg_smul, mg_Gam pg_sM H j hj, mul_zero]

/-! ### The projection -/

/-- The moments of a function of the null space. -/
lemma mg_inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) : mg (fun v => sM v * LinInv.inv a b d v) 0 = a + 3 * d ∧
    mg (fun v => sM v * LinInv.inv a b d v) 1 = b 0 ∧ mg (fun v => sM v * LinInv.inv a b d v) 2 = b 1 ∧
    mg (fun v => sM v * LinInv.inv a b d v) 3 = b 2 ∧ mg (fun v => sM v * LinInv.inv a b d v) 4 = 3 * a + 15 * d := by
  have e : ∀ (j : Fin 9) (f : Vec3 → ℝ), (∀ v, LinInv.inv a b d v * phi j v = f v) →
      mg (fun v => sM v * LinInv.inv a b d v) j = avg f := by
    intro j f hf
    unfold mg avg
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [← hf, ← sM_sq]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (LinInv.inv a b d) fun v => by rw [(phi_vals v).1, mul_one], avg_inv]
  · rw [e 1 (fun v => LinInv.inv a b d v * v 0) fun v => by rw [(phi_vals v).2.1], avg_inv_coord]
  · rw [e 2 (fun v => LinInv.inv a b d v * v 1) fun v => by rw [(phi_vals v).2.2.1], avg_inv_coord]
  · rw [e 3 (fun v => LinInv.inv a b d v * v 2) fun v => by rw [(phi_vals v).2.2.2.1], avg_inv_coord]
  · rw [e 4 (fun v => LinInv.inv a b d v * ‖v‖ ^ 2) fun v => by rw [(phi_vals v).2.2.2.2.1], avg_inv_sq]

lemma mg_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (Proj h) j = mg h j := by
  rw [show Proj h = fun v => sM v * LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v from funext (Proj_eq H)]
  obtain ⟨h0, h1, h2, h3, h4⟩ := mg_inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h)
  rcases five j hj with e | e | e | e | e <;> subst e
  · rw [h0]; ring
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp
  · rw [h4]; unfold pd; ring

lemma mg_perp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (fun v => h v - Proj h v) j = 0 := by
  rw [mg_sub H (pg_Proj H), mg_Proj H j hj, sub_self]

lemma pg_perp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Pg (k + 2) fun v => h v - Proj h v :=
  (H.up (by omega)).sub ((pg_Proj H).up (by omega))

/-- A function without moments is orthogonal to the null space. -/
lemma proj_orth {k l : ℕ} {h f : Vec3 → ℝ} (H : Pg k h) (F : Pg l f) (h0 : ∀ j : Fin 9, j ≤ 4 → mg f j = 0) : ∫ v, Proj h v * f v = 0 := by
  have i := fun j => ((pg_phi j).mul F).int
  set A := mg h 0 - 3 * pd h
  set d := pd h
  have e : (fun v => Proj h v * f v) = fun v => A * (sM v * (phi 0 v * f v)) + (mg h 1 * (sM v * (phi 1 v * f v)) +
      (mg h 2 * (sM v * (phi 2 v * f v)) + (mg h 3 * (sM v * (phi 3 v * f v)) + d * (sM v * (phi 4 v * f v))))) := by
    funext v
    obtain ⟨p0, p1, p2, p3, p4, -⟩ := phi_vals v
    rw [Proj_eq H, p0, p1, p2, p3, p4]
    simp only [LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have i3 := ((i 3).const_mul (mg h 3)).add ((i 4).const_mul d)
  have i2 := ((i 2).const_mul (mg h 2)).add i3
  have i1 := ((i 1).const_mul (mg h 1)).add i2
  have z := fun j hj => h0 j hj
  unfold mg at z
  rw [e]
  erw [integral_add ((i 0).const_mul A) i1, integral_add ((i 1).const_mul (mg h 1)) i2, integral_add ((i 2).const_mul (mg h 2)) i3,
    integral_add ((i 3).const_mul (mg h 3)) ((i 4).const_mul d)]
  simp only [integral_const_mul]
  rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide)]
  simp

lemma Lop_linOp (h : Vec3 → ℝ) (v : Vec3) : sM v * Lop h v = linOpL stdGas (fun w => sM w * h w) v := by
  have h4 := (sM_pos v).ne'
  have h5 := LinInv.Qplus_symm stdGas (fun v => sM v * h v) v
  unfold linOpL linOpK Lop Qbilin
  rw [h5]
  field_simp
  ring

/-- `𝓛` vanishes on the null space. -/
lemma Lop_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Lop (Proj h) v = 0 := by
  refine mul_left_cancel₀ (sM_pos v).ne' ?_
  rw [Lop_linOp, mul_zero]
  have e : (fun w => sM w * Proj h w) = fun w => stdGas w * LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) w := by
    funext w; rw [Proj_eq H, ← sM_sq]; ring
  rw [e, linOp_eq (by norm_num) (gr_inv _ _ _), linL_inv]
  simp

lemma Lop_perp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Lop (fun v => h v - Proj h v) = Lop h := by
  funext v
  rw [Lop_sub H (pg_Proj H), Lop_Proj H, sub_zero]

/-! ### Coercivity -/

lemma nn_int {m : ℕ} {h : Vec3 → ℝ} (hm : Measurable h) (hf : nn m h < ⊤) : Integrable fun v => ang v ^ m * h v ^ 2 := by
  refine ⟨((measurable_ang.pow_const m).mul (hm.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
  exact hf

lemma nn_real {m : ℕ} {h : Vec3 → ℝ} (hm : Measurable h) : (nn m h).toReal = ∫ v, ang v ^ m * h v ^ 2 := by
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := (volume : Measure Vec3)) (f := fun v => ang v ^ m * h v ^ 2)
    (Eventually.of_forall fun v => by have := ang_pos v; positivity) ((measurable_ang.pow_const m).mul (hm.pow_const 2)).aestronglyMeasurable
  rw [h1]
  rfl

lemma pg_nn_proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (m : ℕ) : nn m (Proj h) < ⊤ := by
  rw [show Proj h = fun v => sM v * LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v from funext (Proj_eq H)]
  exact (pg_inv _ _ _).nn m

lemma nn_perp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) {m : ℕ} (hf : nn m h < ⊤) : nn m (fun v => h v - Proj h v) < ⊤ := by
  have e : (fun v => h v - Proj h v) = fun v => h v + (-1) * Proj h v := by funext v; ring
  rw [e]
  refine (nn_add m H.1 ((pg_Proj H).1.const_mul _)).trans_lt ?_
  rw [nn_smul]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hf, ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (pg_nn_proj H m))⟩

/-- The product of a function in the space with the weight `⟨v⟩` and one with the weight `⟨v⟩^{-1}` is integrable. -/
lemma mul_int {f g : Vec3 → ℝ} (mf : Measurable f) (mg : Measurable g) (hf : nn 1 f < ⊤) (hg : ni g < ⊤) : Integrable fun v => f v * g v := by
  have i1 := nn_int mf hf
  have i2 := nn_int (m := 1) (h := fun v => g v / ang v) (mg.div measurable_ang) hg
  refine (i1.add i2).mono' (mf.mul mg).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have hv := ang_pos v
  simp only [Pi.add_apply, pow_one]
  rw [Real.norm_eq_abs, abs_le]
  have e : f v * g v = ang v * (f v * (g v / ang v)) := by field_simp
  rw [e]
  constructor <;> nlinarith [mul_nonneg hv.le (sq_nonneg (f v + g v / ang v)), mul_nonneg hv.le (sq_nonneg (f v - g v / ang v)),
    mul_nonneg hv.le (sq_nonneg (f v)), mul_nonneg hv.le (sq_nonneg (g v / ang v))]

lemma nn_sM : nn 1 sM < ⊤ := by
  have := (Pg.const 1).nn 1
  simpa using this

/-- `𝓛` is bounded by the part that is orthogonal to the null space. -/
lemma Lop_ni : ∃ C > (0 : ℝ), ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → ni (Lop h) ≤ ENNReal.ofReal C * nn 1 fun v => h v - Proj h v := by
  obtain ⟨C, hC, hG⟩ := Gam_nn
  refine ⟨4 * C * (nn 1 sM).toReal + 1, by positivity, fun k h H => ?_⟩
  rw [← Lop_perp H]
  set u := fun v => h v - Proj h v
  rw [show Lop u = fun v => 2 * Gam sM u v from funext (Lop_eq u), ni_smul]
  refine (mul_le_mul_right (hG sM u measurable_sM (pg_perp H).1) _).trans ?_
  rw [← ENNReal.ofReal_toReal nn_sM.ne, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  linarith

lemma momentum_int {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Integrable fun v => (sM v * h v) • v := by
  refine ((H.mul (pg_co 0)).int.norm.add ((H.mul (pg_co 1)).int.norm.add (H.mul (pg_co 2)).int.norm)).mono'
    ((measurable_sM.mul H.1).smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  have hle : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_sq_vec3]
    have a0 := abs_nonneg (v 0)
    have a1 := abs_nonneg (v 1)
    have a2 := abs_nonneg (v 2)
    rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
    nlinarith [mul_nonneg a0 a1, mul_nonneg a0 a2, mul_nonneg a1 a2]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  calc _ ≤ |sM v| * |h v| * (|v 0| + |v 1| + |v 2|) := by gcongr
    _ = _ := by ring

/-- **Coercivity of `𝓛`.** -/
theorem coercive (H : CitedInputs) : ∃ c > (0 : ℝ), ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → nn 1 h < ⊤ →
    Integrable (fun v => h v * Lop h v) ∧ ∫ v, h v * Lop h v ≤ -(c * (nn 1 fun v => h v - Proj h v).toReal) := by
  obtain ⟨c, hc, hg⟩ := (lem_grad H.carleman H.maxwellians 1 1 0 one_pos one_pos).2
  obtain ⟨cn, hcn, hn⟩ := nu_lower
  obtain ⟨Cn, hCn, hnu⟩ := nu_upper
  obtain ⟨CL, hCL, hL⟩ := Lop_ni
  refine ⟨c * cn, by positivity, fun l h Hh hf => ?_⟩
  set k := fun v => h v - Proj h v with hk
  have Hk : Pg (l + 2) k := pg_perp Hh
  have fk : nn 1 k < ⊤ := nn_perp Hh hf
  have hLk : Lop k = Lop h := Lop_perp Hh
  have fL : ni (Lop h) < ⊤ := (hL l h Hh).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fk)
  have mL : Measurable (Lop h) := measurable_Lop Hh.1
  have iA : Integrable fun v => h v * Lop h v := mul_int Hh.1 mL hf fL
  have iB : Integrable fun v => k v * Lop h v := mul_int Hk.1 mL fk fL
  have iC : Integrable fun v => Proj h v * Lop h v := mul_int (pg_Proj Hh).1 mL (pg_nn_proj Hh 1) fL
  have e0 : ∫ v, h v * Lop h v = ∫ v, k v * Lop k v := by
    have h1 := proj_orth Hh (pg_Lop Hh) (mg_Lop Hh)
    rw [hLk, ← add_zero (∫ v, k v * Lop h v), ← h1, ← integral_add iB iC]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [hk]; ring)
  refine ⟨iA, ?_⟩
  have i1 := nn_int Hk.1 fk
  simp only [pow_one] at i1
  have e1 : ∀ v, nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v = nu stdGas v * k v ^ 2 := by
    intro v
    have h3 := sM_sq v
    have h4 := (sM_pos v).ne'
    change nu stdGas v * (sM v * k v) ^ 2 / stdGas v = _
    rw [← h3]
    field_simp
  have i2 : Integrable fun v => nu stdGas v * k v ^ 2 := by
    refine (i1.const_mul Cn).mono' (LinInv.measurable_nu.mul (Hk.1.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have := LinInv.nu_pos v
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    exact hnu v
  have mom := fun j hj => mg_perp Hh j hj
  have h0 : ∫ v, sM v * k v = 0 := by
    rw [← mom 0 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).1, one_mul, hk])
  have h1 : ∀ i : Fin 3, ∫ v, sM v * k v * v i = 0 := by
    intro i
    fin_cases i
    · rw [← mom 1 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.1, hk]; ring_nf; rfl)
    · rw [← mom 2 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.1, hk]; ring_nf; rfl)
    · rw [← mom 3 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.1, hk]; ring_nf; rfl)
  have h2 : ∫ v, ‖v‖ ^ 2 * (sM v * k v) = 0 := by
    rw [← mom 4 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.2.1, hk]; ring)
  have hG := hg (fun v => sM v * k v) (measurable_sM.mul Hk.1) (by
      change Integrable fun v => nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v
      simp only [e1]; exact i2) h0 (momentum_zero (momentum_int Hk) h1) h2
  have e2 : ∀ v, linOpL (maxwellian 1 0 1) (fun v => sM v * k v) v * (sM v * k v) / maxwellian 1 0 1 v = k v * Lop k v := by
    intro v
    have h3 := sM_sq v
    have h4 := (sM_pos v).ne'
    change linOpL stdGas (fun v => sM v * k v) v * (sM v * k v) / stdGas v = _
    rw [← Lop_linOp, ← h3]
    field_simp
  change c * (∫ v, nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v) ≤
    -(∫ v, linOpL (maxwellian 1 0 1) (fun v => sM v * k v) v * (sM v * k v) / maxwellian 1 0 1 v) at hG
  simp only [e1, e2] at hG
  have g1 : cn * ∫ v, ang v * k v ^ 2 ≤ ∫ v, nu stdGas v * k v ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (i1.const_mul cn) i2 fun v => ?_
    simp only
    rw [← mul_assoc]
    gcongr
    exact hn v
  rw [e0, nn_real Hk.1]
  simp only [pow_one]
  have := mul_le_mul_of_nonneg_left g1 hc.le
  linarith

end DiffusionWaves.FB.EN
