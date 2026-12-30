-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRow

public import BoltzmannRelaxation.Proofs.PartG

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Columns of the kernels -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma triple_swap (Φ : Vec3 → Vec3 → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ)) :
    (∫⁻ v, ∫⁻ w, Φ v w) = ∫⁻ w, ∫⁻ v, Φ v w := lintegral_lintegral_swap hΦ.aemeasurable

lemma mul_QE {c : ℝ≥0∞} (hc : c ≠ ⊤) (F G : Vec3 → ℝ≥0∞) (v : Vec3) : c * QE F G v = ∫⁻ w, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * (c * (F (vPost v w σ.1) * G (wPost v w σ.1))) ∂sphereProb := by
  unfold QE
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun σ => by ring

lemma weak_one {G φ : Vec3 → ℝ≥0∞} (hG : Measurable G) (hφ : Measurable φ) (hφt : ∀ v, φ v ≠ ⊤) :
    (∫⁻ v, φ v * QE ME G v) = ∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (φ (vPost v w σ.1) * (ME v * G w)) ∂sphereProb := by
  have hF : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => φ q.1.1 * (ME q.2.1 * G q.2.2) :=
    (hφ.comp measurable_fst.fst).mul ((ME_meas.comp measurable_snd.fst).mul (hG.comp measurable_snd.snd))
  have h := collision_exchange_lintegral (fun v _ v' w' => φ v * (ME v' * G w')) hF
  rw [← h]
  exact lintegral_congr fun v => mul_QE (hφt v) ME G v

lemma weak_two {G φ : Vec3 → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (φ (vPost v w σ.1) * (ME v * G w)) ∂sphereProb) =
    ∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (φ (wPost v w σ.1) * (ME v * G w)) ∂sphereProb := by
  refine lintegral_congr fun v => lintegral_congr fun w => ?_
  have h1 : Measurable fun σ : Vec3 => vPost v w σ := by unfold vPost; fun_prop
  have hm : Measurable fun σ : Vec3 => ENNReal.ofReal ‖v - w‖ * (φ (vPost v w σ) * (ME v * G w)) :=
    ((hφ.comp h1).mul_const _).const_mul _
  rw [← sphere_neg hm]
  exact lintegral_congr fun σ => by rw [vPost_neg]

lemma triple_add {A B : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb) + (∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2, B ((v, w), σ) ∂sphereProb) =
      ∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2, (A ((v, w), σ) + B ((v, w), σ)) ∂sphereProb := by
  have h1 : Measurable fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, A (q, σ) ∂sphereProb := Measurable.lintegral_prod_right' hA
  have h2 : Measurable fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb := Measurable.lintegral_prod_right' h1
  rw [← lintegral_add_left h2]
  refine lintegral_congr fun v => ?_
  have h3 : Measurable fun w : Vec3 => ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb := h1.comp measurable_prodMk_left
  rw [← lintegral_add_left h3]
  refine lintegral_congr fun w => ?_
  have h4 : Measurable fun σ : Sphere2 => A ((v, w), σ) := hA.comp measurable_prodMk_left
  rw [← lintegral_add_left h4]

/-- The integrand of the weak form. -/
noncomputable def wkInt (G φ : Vec3 → ℝ≥0∞) (q : (Vec3 × Vec3) × Sphere2) : ℝ≥0∞ :=
  ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (φ (vPost q.1.1 q.1.2 q.2.1) * (ME q.1.1 * G q.1.2))

lemma wkInt_meas {G φ : Vec3 → ℝ≥0∞} (hG : Measurable G) (hφ : Measurable φ) : Measurable (wkInt G φ) :=
  (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
    ((hφ.comp post_meas).mul ((ME_meas.comp measurable_fst.fst).mul (hG.comp measurable_fst.snd)))

lemma two_QE {G φ : Vec3 → ℝ≥0∞} (hG : Measurable G) (hφ : Measurable φ) :
    (∫⁻ v, φ v * (2 * QE ME G v)) = (∫⁻ v, φ v * QE ME G v) + ∫⁻ v, φ v * QE ME G v := by
  have hQ := QE_meas ME_meas hG
  have hm : Measurable fun v => φ v * QE ME G v := hφ.mul hQ
  rw [← two_mul, ← lintegral_const_mul _ hm]
  exact lintegral_congr fun v => mul_left_comm _ _ _

/-- The weak form of the gain term with the Maxwellian. -/
lemma gain_weak {G φ : Vec3 → ℝ≥0∞} (hG : Measurable G) (hφ : Measurable φ) (hφt : ∀ v, φ v ≠ ⊤) :
    (∫⁻ v, φ v * (2 * QE ME G v)) = ∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (ME v * G w * (φ (vPost v w σ.1) + φ (wPost v w σ.1))) ∂sphereProb := by
  have h1 := weak_one hG hφ hφt
  have h2 := triple_add (A := wkInt G φ)
    (B := fun q => ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (φ (wPost q.1.1 q.1.2 q.2.1) * (ME q.1.1 * G q.1.2))) (wkInt_meas hG hφ)
  have h3 : ∀ x y m g f : ℝ≥0∞, f * (x * (m * g)) + f * (y * (m * g)) = f * (m * g * (x + y)) := fun x y m g f => by ring
  refine (two_QE hG hφ).trans ?_
  refine (congrArg₂ (· + ·) h1 (h1.trans (weak_two hφ))).trans (h2.trans ?_)
  exact lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => h3 _ _ _ _ _

lemma ang_post (v w : Vec3) (σ : Sphere2) :
    ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 = ang v ^ 2 + ang w ^ 2 := by
  rw [ang_sq, ang_sq, ang_sq, ang_sq]; linarith [norm_sq_vPost_add_wPost v w σ]

lemma norm_sub_le_ang (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := by
  have hv := ang_pos v
  have hw := ang_pos w
  have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hv.le
  have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw.le
  nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]

/-- The fifth moment of the Maxwellian. -/
lemma std_mom (m : ℕ) : ∃ C : ℝ, 0 < C ∧ (∫⁻ v, ENNReal.ofReal (ang v ^ m * stdGas v)) ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK, h⟩ := std_wt (m + 4 : ℕ)
  have hlt := lintegral_ang_rpow_neg_lt_top (by norm_num : (3 : ℝ) < 4)
  refine ⟨K * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(4 : ℝ)))).toReal + 1, by positivity, ?_⟩
  calc _ ≤ ∫⁻ v, ENNReal.ofReal K * ENNReal.ofReal (ang v ^ (-(4 : ℝ))) := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_mul hK.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (le_abs_self _).trans (h.2 v)
        have h2 : ang v ^ m * wt (m + 4 : ℕ) v = ang v ^ (-(4 : ℝ)) := by
          unfold wt
          rw [← Real.rpow_natCast, ← Real.rpow_add (ang_pos v)]; congr 1; push_cast; ring
        calc ang v ^ m * stdGas v ≤ ang v ^ m * (K * wt (m + 4 : ℕ) v) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (ang_pos v).le _)
          _ = K * (ang v ^ m * wt (m + 4 : ℕ) v) := by ring
          _ = _ := by rw [h2]
    _ = ENNReal.ofReal K * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(4 : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hlt.ne]
        exact le_add_right le_rfl

set_option maxHeartbeats 2000000 in
/-- The columns of `kbar`, with a sharp constant for large velocities. -/
lemma column (hZ5 : ZhuCarlemanZ5) : ∃ C : ℝ, 0 < C ∧ ∀ (c : ℝ) (S : Set Vec3), 0 ≤ c → MeasurableSet S → (∀ v ∈ S, 1 ≤ c * ang v ^ 2) →
    ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v in S, ENNReal.ofReal (ang v ^ 2) * kop kbE G v) ≤
      ENNReal.ofReal (1 + C * c) * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G w := by
  obtain ⟨m5, hm5, hm⟩ := std_mom 5
  have hn := nu0_pos
  refine ⟨6 * m5 / nu0, by positivity, fun c S hc hS hcS G hG => ?_⟩
  -- the potential of the weighted Maxwellian
  have hpot : ∀ w, (∫⁻ v, ENNReal.ofReal ‖v - w‖ * (ME v * ENNReal.ofReal (ang v ^ 4))) ≤ ENNReal.ofReal (2 * m5 * ang w) := fun w => by
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (2 * ang w) * ENNReal.ofReal (ang v ^ 5 * stdGas v) := by
          refine lintegral_mono fun v => ?_
          unfold ME
          have hw := ang_pos w
          have hv := ang_pos v
          have hs := std_pos v
          rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ (2 * ang v * ang w) * (stdGas v * ang v ^ 4) :=
                mul_le_mul_of_nonneg_right (norm_sub_le_ang v w) (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (2 * ang w) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * ang w) * ENNReal.ofReal m5 := mul_le_mul_right hm _
      _ = _ := by rw [← ENNReal.ofReal_mul (by have := ang_pos w; positivity)]; congr 1; ring
  have hfreq : ∀ w, (∫⁻ v, ENNReal.ofReal ‖v - w‖ * ME v) = ENNReal.ofReal (nuM w) := fun w => by
    unfold nuM nu ME
    rw [ofReal_integral_eq_lintegral_ofReal (std_nu_int w) (Eventually.of_forall fun v => mul_nonneg (norm_nonneg _) (std_pos v).le)]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _), norm_sub_rev]
  have hang := measurable_ang
  have hME := ME_meas
  -- reduction to finite functions
  by_cases hfin : (∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G w) = ⊤
  · rw [hfin, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]; exact le_top
  have hae : ∀ᵐ w, G w ≠ ⊤ := by
    have h1 := ae_lt_top (by have := nuM_meas; fun_prop) hfin
    filter_upwards [h1] with w hw hG'
    have hpos := mul_pos (nuM_pos w) (pow_pos (ang_pos w) 2)
    rw [hG', ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpos)] at hw
    exact lt_irrefl _ hw
  let G' : Vec3 → ℝ≥0∞ := fun w => ENNReal.ofReal (G w).toReal
  have hG'm : Measurable G' := hG.ennreal_toReal.ennreal_ofReal
  have hGG' : G =ᵐ[volume] G' := hae.mono fun w hw => (ENNReal.ofReal_toReal hw).symm
  have hk : ∀ v, kop kbE G v = kop kbE G' v := fun v =>
    lintegral_congr_ae (hGG'.mono fun w hw => by simp only [hw])
  have hr : (∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G w) = ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G' w :=
    lintegral_congr_ae (hGG'.mono fun w hw => by simp only [hw])
  simp_rw [hk]
  rw [hr]
  have hG't : ∀ w, G' w ≠ ⊤ := fun w => ENNReal.ofReal_ne_top
  let φ : Vec3 → ℝ≥0∞ := S.indicator fun v => ENNReal.ofReal (ang v ^ 2)
  have hφ : Measurable φ := (by fun_prop : Measurable fun v => ENNReal.ofReal (ang v ^ 2)).indicator hS
  have hφ1 : ∀ v, φ v ≤ ENNReal.ofReal (ang v ^ 2) := fun v => indicator_le_self' (fun _ _ => bot_le) v
  have hφ2 : ∀ v, φ v ≤ ENNReal.ofReal (c * ang v ^ 4) := fun v => by
    by_cases hv : v ∈ S
    · simp only [φ, indicator_of_mem hv]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [hcS v hv, sq_nonneg (ang v)]
    · simp only [φ, indicator_of_notMem hv, zero_le]
  have hφp : ∀ v w (σ : Sphere2), φ (vPost v w σ.1) + φ (wPost v w σ.1) ≤
      ENNReal.ofReal (ang w ^ 2) + ENNReal.ofReal (2 * c * ang w ^ 2) * ENNReal.ofReal (ang v ^ 4) := fun v w σ => by
    set x := vPost v w σ.1
    set y := wPost v w σ.1
    have hs := ang_post v w σ
    have hsum : φ x + φ y ≤ ENNReal.ofReal (ang v ^ 2 + ang w ^ 2) := by
      rw [← hs, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact add_le_add (hφ1 x) (hφ1 y)
    by_cases hz : x ∉ S ∧ y ∉ S
    · have h1 : φ x = 0 := indicator_of_notMem hz.1 _
      have h2 : φ y = 0 := indicator_of_notMem hz.2 _
      rw [h1, h2, add_zero]; exact bot_le
    · refine hsum.trans ?_
      have hv := one_le_ang v
      have hw := one_le_ang w
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ c * (ang v ^ 2 + ang w ^ 2) := by
        rw [← hs]
        by_cases hx : x ∈ S
        · have := hcS x hx
          nlinarith [mul_nonneg hc (sq_nonneg (ang y))]
        · have hy : y ∈ S := by by_contra hy; exact hz ⟨hx, hy⟩
          have := hcS y hy
          nlinarith [mul_nonneg hc (sq_nonneg (ang x))]
      have hv2 : 1 ≤ ang v ^ 2 := one_le_pow₀ hv
      have hw2 : 1 ≤ ang w ^ 2 := one_le_pow₀ hw
      have h2 : ang v ^ 2 + ang w ^ 2 ≤ 2 * (ang v ^ 2 * ang w ^ 2) := by nlinarith
      have h3 : 1 ≤ 2 * c * (ang v ^ 2 * ang w ^ 2) := by nlinarith
      nlinarith
  have hstart : (∫⁻ v in S, ENNReal.ofReal (ang v ^ 2) * kop kbE G' v) =
      (∫⁻ v, φ v * (2 * QE ME G' v)) + ∫⁻ v, φ v * (ME v * nE G' v) := by
    rw [← lintegral_add_left (show Measurable fun v => φ v * (2 * QE ME G' v) from hφ.mul ((QE_meas hME hG'm).const_mul 2)),
      ← lintegral_indicator hS]
    refine lintegral_congr fun v => ?_
    rw [← mul_add, ← kop_kbar hZ5 hG'm hG't v]
    by_cases hv : v ∈ S
    · simp only [φ, indicator_of_mem hv]
    · simp only [φ, indicator_of_notMem hv, zero_mul]
  rw [hstart, gain_weak hG'm hφ fun v => ((hφ1 v).trans_lt ENNReal.ofReal_lt_top).ne]
  have hgain : (∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (ME v * G' w * (φ (vPost v w σ.1) + φ (wPost v w σ.1))) ∂sphereProb) ≤
      ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2 + 4 * m5 * c * ang w ^ 3) * G' w := by
    calc _ ≤ ∫⁻ v, ∫⁻ w, ENNReal.ofReal ‖v - w‖ * (ME v * G' w *
          (ENNReal.ofReal (ang w ^ 2) + ENNReal.ofReal (2 * c * ang w ^ 2) * ENNReal.ofReal (ang v ^ 4))) := by
          refine lintegral_mono fun v => lintegral_mono fun w => ?_
          refine (lintegral_mono fun σ => mul_le_mul_right (mul_le_mul_right (hφp v w σ) _) _).trans (le_of_eq ?_)
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ w, ∫⁻ v, ENNReal.ofReal ‖v - w‖ * (ME v * G' w *
          (ENNReal.ofReal (ang w ^ 2) + ENNReal.ofReal (2 * c * ang w ^ 2) * ENNReal.ofReal (ang v ^ 4))) :=
          triple_swap _ (by unfold Function.uncurry; fun_prop)
      _ ≤ _ := by
          refine lintegral_mono fun w => ?_
          have hpt : ∀ v, ENNReal.ofReal ‖v - w‖ * (ME v * G' w *
              (ENNReal.ofReal (ang w ^ 2) + ENNReal.ofReal (2 * c * ang w ^ 2) * ENNReal.ofReal (ang v ^ 4))) =
              G' w * ENNReal.ofReal (ang w ^ 2) * (ENNReal.ofReal ‖v - w‖ * ME v) +
              G' w * ENNReal.ofReal (2 * c * ang w ^ 2) * (ENNReal.ofReal ‖v - w‖ * (ME v * ENNReal.ofReal (ang v ^ 4))) := fun v => by ring
          simp_rw [hpt]
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), hfreq]
          have hw := ang_pos w
          have hnw := nuM_pos w
          calc _ ≤ G' w * ENNReal.ofReal (ang w ^ 2) * ENNReal.ofReal (nuM w) +
                G' w * ENNReal.ofReal (2 * c * ang w ^ 2) * ENNReal.ofReal (2 * m5 * ang w) := by gcongr; exact hpot w
            _ = _ := by
                rw [mul_assoc, mul_assoc, ← mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm]
                congr 2; ring
  have hloss : (∫⁻ v, φ v * (ME v * nE G' v)) ≤ ∫⁻ w, ENNReal.ofReal (2 * m5 * c * ang w ^ 3) * G' w := by
    calc _ ≤ ∫⁻ v, ∫⁻ w, ENNReal.ofReal c * (G' w * (ENNReal.ofReal ‖v - w‖ * (ME v * ENNReal.ofReal (ang v ^ 4)))) := by
          refine lintegral_mono fun v => ?_
          unfold nE
          rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_mono fun w => ?_
          have h1 := hφ2 v
          rw [ENNReal.ofReal_mul hc] at h1
          calc _ ≤ (ENNReal.ofReal c * ENNReal.ofReal (ang v ^ 4)) * (ME v * (ENNReal.ofReal ‖v - w‖ * G' w)) := by gcongr
            _ = _ := by ring
      _ = ∫⁻ w, ∫⁻ v, ENNReal.ofReal c * (G' w * (ENNReal.ofReal ‖v - w‖ * (ME v * ENNReal.ofReal (ang v ^ 4)))) :=
          triple_swap _ (by unfold Function.uncurry; fun_prop)
      _ ≤ _ := by
          refine lintegral_mono fun w => ?_
          rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
          have hw := one_le_ang w
          calc _ ≤ ENNReal.ofReal c * (G' w * ENNReal.ofReal (2 * m5 * ang w)) := by gcongr; exact hpot w
            _ = ENNReal.ofReal (2 * m5 * c * ang w) * G' w := by
                rw [mul_comm (G' w), ← mul_assoc, ← ENNReal.ofReal_mul hc]; congr 2; ring
            _ ≤ _ := by
                refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))) _
                calc ang w = ang w ^ 1 := (pow_one _).symm
                  _ ≤ _ := pow_le_pow_right₀ hw (by norm_num)
  refine (add_le_add hgain hloss).trans ?_
  rw [← lintegral_add_left (by have := nuM_meas; fun_prop), ← lintegral_const_mul _ (by have := nuM_meas; fun_prop)]
  refine lintegral_mono fun w => ?_
  have hw := ang_pos w
  have hnw := nuM_pos w
  rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : 6 * m5 * c * ang w ^ 3 ≤ 6 * m5 / nu0 * c * (nuM w * ang w ^ 2) := by
    calc 6 * m5 * c * ang w ^ 3 = 6 * m5 / nu0 * c * ((nu0 * ang w) * ang w ^ 2) := by field_simp
      _ ≤ _ := by gcongr; exact nu0_ang w
  nlinarith

end DiffusionWaves.SplitAux
