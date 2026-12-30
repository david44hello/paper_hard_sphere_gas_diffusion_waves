-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxOps

import Mathlib.Tactic

@[expose] public section

/-! # The square mean of the smooth part, uniformly in time -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The integral along the paths with a growing weight in time. -/
lemma N2_duKb {a b : ℝ} {q : STV → ℝ≥0∞} (hq : Measurable q) :
    N2 a b (nu0 / 4) (rn 3) (duK expK a q) ≤ ENNReal.ofReal (4 / 3) * N2 a b (nu0 / 4) (rn 1) q := by
  have hn := nuM_meas
  have hn0 := nu0_pos
  have hm : ∀ v, (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (nu0 / 4 * s))) ≤ ENNReal.ofReal (4 / 3 * (nuM v)⁻¹) := fun v => by
    have hv := nuM_pos v
    have hv0 := nu0_le v
    rw [expK_mass (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (4 / 3 * (nuM v)⁻¹) = (3 / 4 * nuM v)⁻¹ := by rw [mul_inv]; norm_num
    rw [this]
    exact inv_anti₀ (by positivity) (by linarith)
  refine half_le ?_
  rw [← I2_const (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine (duK_L2 expK_meas a b (nu0 / 4) hq (rn_meas 3) (by fun_prop) hm).trans (I2_mono fun z _ => le_of_eq ?_)
  have hv := nuM_pos z.2.2
  have h1 : rn 3 z.2.2 * ENNReal.ofReal (4 / 3 * (nuM z.2.2)⁻¹) ^ 2 = ENNReal.ofReal (4 / 3) ^ 2 * rn 1 z.2.2 := by
    unfold rn
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [h1]; ring

/-- Bounds for the weighted norm from bounds of the integrals without the weight in time. -/
lemma N2_of_I2 {a t β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) {ρ : Vec3 → ℝ≥0∞} {H : STV → ℝ≥0∞} (h : I2 a t (fun z => ρ z.2.2 * H z ^ 2) ≤ ENNReal.ofReal M) :
    N2 a t β ρ H ≤ ENNReal.ofReal (Real.exp (β * (t - a)) * (1 + M)) := by
  have he := Real.exp_pos (β * (t - a))
  unfold N2
  refine (half_mono (y := ENNReal.ofReal (Real.exp (β * (t - a)) * (1 + M)) ^ 2) ?_).trans (le_of_eq (sq_half _))
  calc _ ≤ I2 a t (fun z => ENNReal.ofReal (Real.exp (β * (t - a)) ^ 2) * (ρ z.2.2 * H z ^ 2)) := I2_mono fun z hz => by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have := mul_le_mul_of_nonneg_left hz.2.le hβ
        nlinarith
    _ = ENNReal.ofReal (Real.exp (β * (t - a)) ^ 2) * I2 a t (fun z => ρ z.2.2 * H z ^ 2) := I2_const ENNReal.ofReal_ne_top _
    _ ≤ ENNReal.ofReal (Real.exp (β * (t - a)) ^ 2) * ENNReal.ofReal M := mul_le_mul_right h _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Bounds for the weighted norm from bounds at each time. -/
lemma N2_of_sup {a t β M : ℝ} (hβ : 0 < β) (hat : a ≤ t) (hM : 0 ≤ M) {ρ : Vec3 → ℝ≥0∞} {H : STV → ℝ≥0∞}
    (h : ∀ r ∈ Ico a t, (∫⁻ z : Phase, ρ z.2 * H (r, z) ^ 2) ≤ ENNReal.ofReal M) :
    N2 a t β ρ H ≤ ENNReal.ofReal (Real.exp (β * (t - a)) * (1 + M / β)) := by
  have he := Real.exp_pos (β * (t - a))
  have hMβ : 0 ≤ M / β := by positivity
  unfold N2
  refine (half_mono (y := ENNReal.ofReal (Real.exp (β * (t - a)) * (1 + M / β)) ^ 2) ?_).trans (le_of_eq (sq_half _))
  calc _ ≤ ∫⁻ r in Ico a t, ENNReal.ofReal (Real.exp (2 * β * (r - a))) * ENNReal.ofReal M := setLIntegral_mono' measurableSet_Ico fun r hr => by
        change (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (2 * β * (r - a))) * (ρ z.2 * H (r, z) ^ 2)) ≤ _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (h r hr) _
    _ = (∫⁻ r in Ioc a t, ENNReal.ofReal (Real.exp (2 * β * (t - a))) * ENNReal.ofReal (Real.exp (-(2 * β) * (t - r)))) * ENNReal.ofReal M := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ico_ae_eq_Ioc]
        congr 1
        refine lintegral_congr fun r => ?_
        rw [ofReal_exp_mul]; congr 2; ring
    _ ≤ (ENNReal.ofReal (Real.exp (2 * β * (t - a))) * ENNReal.ofReal (2 * β)⁻¹) * ENNReal.ofReal M := by
        refine mul_le_mul_left ?_ _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← exp_mass (by positivity : 0 < 2 * β)]
        exact mul_le_mul_right (time_A (g := fun s => ENNReal.ofReal (Real.exp (-(2 * β) * s))) a t) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, ← Real.exp_nat_mul]
        have e1 : Real.exp (2 * β * (t - a)) = Real.exp (((2 : ℕ) : ℝ) * (β * (t - a))) := by congr 1; push_cast; ring
        rw [e1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have e2 : (2 * β)⁻¹ * M = (M / β) / 2 := by field_simp
        rw [e2]; nlinarith

lemma I2_sub {a t b : ℝ} (h : t ≤ b) (W : STV → ℝ≥0∞) : I2 a t W ≤ I2 a b W :=
  lintegral_mono_set (Ico_subset_Ico_right h)

set_option maxHeartbeats 1000000 in
/-- **The square mean of the smooth part** is bounded, with a constant that does not depend on the time. -/
theorem smooth_sq : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ M₁ : ℝ, 0 ≤ M₁ → ∃ C : ℝ, 0 < C ∧ ∀ {a b l δ : ℝ} {c d₁ u S : STV → ℝ}, 0 < l → 0 ≤ δ → δ ≤ δ₂ →
    Measurable c → Measurable d₁ → Measurable S → PB 4 δ u → (∀ z : STV, z.1 ∈ Ico a b → u z = duh a (fun y => Kt u y + Gm u u y + S y) z) →
    (∀ t ∈ Ico a b, ∀ᵐ z : Phase, c (t, z) = d₁ (t, z) + sM z.2 * u (t, z)) → N2 a b (-l) (rn 3) (aE u) ≠ ⊤ →
    (∀ t ∈ Ico a b, (∫⁻ z : Phase, aE c (t, z) ^ 2) ≤ ENNReal.ofReal M₁) → I2 a b (fun z => aE d₁ z ^ 2) ≤ ENNReal.ofReal M₁ →
    I2 a b (fun z => rn 1 z.2.2 * aE S z ^ 2) ≤ ENNReal.ofReal M₁ → ∀ t ∈ Ico a b, (∫⁻ z : Phase, aE u (t, z) ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨CK, hCK, hKe⟩ := est_K
  obtain ⟨CG, hCG, hGe⟩ := est_G
  have hn := nu0_pos
  have hn1 := nu1_pos
  have hsA := Real.sqrt_pos.mpr kA_pos
  set β := nu0 / 4 with hβ
  have hβ0 : 0 < β := by positivity
  set R := 6 * CK / nu0 with hR
  have hR0 : 0 < R := by positivity
  set σ := (Real.sqrt kA * Real.exp (-R ^ 2 / 4))⁻¹ with hσ
  have hσ0 : 0 < σ := by positivity
  have hsinv : ∀ v : Vec3, ‖v‖ ≤ R → (sM v)⁻¹ ≤ σ := fun v hv => by
    refine inv_anti₀ (by positivity) ?_
    rw [sM_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hsA.le
    have := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith
  set ν' := nu1 * (1 + R) with hν'
  have hν'0 : 0 < ν' := by positivity
  refine ⟨1 / (6 * CG), by positivity, fun M₁ hM₁ => ?_⟩
  -- the constants
  set ML := ν' * σ ^ 2 with hML
  have hML0 : 0 < ML := by positivity
  set c₁ := (1 + ML) * (1 + M₁ / β) with hc₁
  set c₂ := (1 + ML) * (1 + M₁) with hc₂
  have hMβ : 0 ≤ M₁ / β := by positivity
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  set A := CK * (c₁ + c₂) + (1 + M₁) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨(nu0⁻¹ * (4 * A)) ^ 2, by positivity, fun {a b l δ c d₁ u S} hl hδ hδδ hcm hdm hSm hu hueq hident hfin hcM hdM hSM t ht => ?_⟩
  have hδG : δ * CG ≤ 1 / 6 := by rw [le_div_iff₀ (by positivity)] at hδδ; linarith
  have hat : a ≤ t := ht.1
  have hum := aE_meas hu.1
  have hcE := aE_meas hcm
  have hdE := aE_meas hdm
  have hSE := aE_meas hSm
  have hr1 := rn_meas 1
  have hr3 := rn_meas 3
  have hb := bx_meas R
  have hEp := Real.exp_pos (β * (t - a))
  set E := Real.exp (β * (t - a)) with hEe
  set X := N2 a t β (rn 3) (aE u) with hX
  have hXfin : X ≠ ⊤ := by
    have h1 : N2 a t (-l) (rn 3) (aE u) ≤ N2 a b (-l) (rn 3) (aE u) := half_mono (I2_sub ht.2.le _)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hfin h1)) (N2_time (γ' := -l) (by linarith) _)
  -- low and high velocities
  let lo : STV → ℝ≥0∞ := fun z => bx R z.2.2 * aE u z
  let hi : STV → ℝ≥0∞ := fun z => (1 - bx R z.2.2) * aE u z
  have hbz : Measurable fun z : STV => bx R z.2.2 := hb.comp (by fun_prop)
  have mlo : Measurable lo := hbz.mul hum
  have mhi : Measurable hi := (measurable_const.sub hbz).mul hum
  have hsplit : ∀ z, aE u z = lo z + hi z := fun z => by
    simp only [lo, hi]
    rw [← add_mul, add_tsub_cancel_of_le (bx_le R _), one_mul]
  have hhi : N2 a t β (rn 1) hi ≤ ENNReal.ofReal (1 / (nu0 * R)) * X := by
    refine N2_le ENNReal.ofReal_ne_top fun r _ => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun z => ?_
    by_cases hz : ‖z.2‖ ≤ R
    · simp only [hi, bx_one hz, tsub_self, zero_mul]; simp
    · simp only [hi, bx_zero hz, tsub_zero, one_mul]
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      have hv := nuM_pos z.2
      unfold rn
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : nu0 * R ≤ nuM z.2 := (mul_le_mul_of_nonneg_left ((not_le.mp hz).le.trans (norm_le_ang _)) hn.le).trans (nu0_ang _)
      have h2 : 1 ≤ 1 / (nu0 * R) * nuM z.2 := by rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact h1
      calc nuM z.2 ^ 1 = 1 ^ 2 * nuM z.2 := by ring
        _ ≤ (1 / (nu0 * R) * nuM z.2) ^ 2 * nuM z.2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h2 2) hv.le
        _ = _ := by ring
  have hlo : N2 a t β (rn 1) lo ≤ ENNReal.ofReal (E * (c₁ + c₂)) := by
    have h1 : N2 a t β (rn 1) lo ≤ N2 a t β (fun _ => ENNReal.ofReal ML) (fun z => aE c z + aE d₁ z) := by
      refine half_mono (setLIntegral_mono' measurableSet_Ico fun r hr => ?_)
      have hrb : r ∈ Ico a b := ⟨hr.1, hr.2.trans ht.2⟩
      refine lintegral_mono_ae ((hident r hrb).mono fun z hz => ?_)
      refine mul_le_mul_right ?_ _
      dsimp only
      by_cases hv : ‖z.2‖ ≤ R
      · simp only [lo, bx_one hv, one_mul]
        have hs := sM_pos z.2
        have hnv := nuM_pos z.2
        have h2 : |u (r, z)| ≤ σ * (|c (r, z)| + |d₁ (r, z)|) := by
          have h3 : u (r, z) = (sM z.2)⁻¹ * (c (r, z) - d₁ (r, z)) := by rw [hz, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
          rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hs)]
          exact mul_le_mul (hsinv _ hv) (abs_sub _ _) (abs_nonneg _) hσ0.le
        have h4 : aE u (r, z) ≤ ENNReal.ofReal σ * (aE c (r, z) + aE d₁ (r, z)) := by
          unfold aE
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul hσ0.le]
          exact ENNReal.ofReal_le_ofReal h2
        calc _ ≤ ENNReal.ofReal ν' * (ENNReal.ofReal σ * (aE c (r, z) + aE d₁ (r, z))) ^ 2 := by
              gcongr
              unfold rn
              refine ENNReal.ofReal_le_ofReal ?_
              rw [pow_one]
              exact (nuM_le _).trans (mul_le_mul_of_nonneg_left (ang_le_box hv) hn1.le)
          _ = _ := by rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow hσ0.le, ← ENNReal.ofReal_mul hν'0.le]
      · simp only [lo, bx_zero hv, zero_mul]; simp
    have hMsq : ML ≤ (1 + ML) ^ 2 := by nlinarith
    have h2 : ∀ {H : STV → ℝ≥0∞}, N2 a t β (fun _ => ENNReal.ofReal ML) H ≤ ENNReal.ofReal (1 + ML) * N2 a t β (fun _ => 1) H := fun {H} =>
      N2_le ENNReal.ofReal_ne_top fun r _ => by
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun z => ?_
        rw [one_mul, ← ENNReal.ofReal_pow (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hMsq) _
    have h3 : N2 a t β (fun _ => 1) (aE c) ≤ ENNReal.ofReal (E * (1 + M₁ / β)) := N2_of_sup hβ0 hat hM₁ fun r hr => by
      simp only [one_mul]; exact hcM r ⟨hr.1, hr.2.trans ht.2⟩
    have h4 : N2 a t β (fun _ => 1) (aE d₁) ≤ ENNReal.ofReal (E * (1 + M₁)) := N2_of_I2 hβ0.le hM₁ (by
      simp only [one_mul]; exact (I2_sub ht.2.le _).trans hdM)
    calc _ ≤ _ := h1
      _ ≤ N2 a t β (fun _ => ENNReal.ofReal ML) (aE c) + N2 a t β (fun _ => ENNReal.ofReal ML) (aE d₁) := N2_add measurable_const hcE hdE
      _ ≤ ENNReal.ofReal (1 + ML) * ENNReal.ofReal (E * (1 + M₁ / β)) + ENNReal.ofReal (1 + ML) * ENNReal.ofReal (E * (1 + M₁)) :=
          add_le_add (h2.trans (mul_le_mul_right h3 _)) (h2.trans (mul_le_mul_right h4 _))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; rw [hc₁, hc₂]; ring
  -- the sources
  let F : STV → ℝ≥0∞ := fun y => (aE (Kt u) y + aE (Gm u u) y) + aE S y
  have mK : Measurable (aE (Kt u)) := aE_meas (Kt_meas hu.1)
  have mG : Measurable (aE (Gm u u)) := aE_meas (Gm_meas hu.1 hu.1)
  have mF : Measurable F := (mK.add mG).add hSE
  have hnK : N2 a t β (rn 1) (aE (Kt u)) ≤ ENNReal.ofReal (CK * (E * (c₁ + c₂))) + ENNReal.ofReal (1 / 6) * X := by
    have h1 : ∀ z, aE (Kt u) z ≤ lft (kop hE) lo z + lft (kop hE) hi z := fun z => by
      refine (Kt_abs u z).trans (le_of_eq ?_)
      unfold lft kop
      have hm : Measurable fun w => hE z.2.2 w * lo (z.1, z.2.1, w) := (slice_meas hE_meas z.2.2).mul (slice_G mlo z.1 z.2.1)
      rw [← lintegral_add_left hm]
      refine lintegral_congr fun w => ?_
      change hE z.2.2 w * aE u (z.1, z.2.1, w) = hE z.2.2 w * lo (z.1, z.2.1, w) + hE z.2.2 w * hi (z.1, z.2.1, w)
      rw [hsplit, mul_add]
    calc _ ≤ N2 a t β (rn 1) (fun z => lft (kop hE) lo z + lft (kop hE) hi z) := N2_mono fun z _ => h1 z
      _ ≤ _ := N2_add hr1 (lft_kop_meas hE_meas mlo) (lft_kop_meas hE_meas mhi)
      _ ≤ ENNReal.ofReal CK * ENNReal.ofReal (E * (c₁ + c₂)) + ENNReal.ofReal CK * (ENNReal.ofReal (1 / (nu0 * R)) * X) :=
          add_le_add (((hKe a t β lo mlo).2.2).trans (mul_le_mul_right hlo _)) (((hKe a t β hi mhi).2.2).trans (mul_le_mul_right hhi _))
      _ = _ := by
          have e6 : nu0 * R = 6 * CK := by rw [hR]; field_simp
          congr 1
          · rw [← ENNReal.ofReal_mul hCK.le]
          · rw [← mul_assoc, ← ENNReal.ofReal_mul hCK.le, e6]
            congr 2; field_simp
  have hnG : N2 a t β (rn 1) (aE (Gm u u)) ≤ ENNReal.ofReal (1 / 6) * X := by
    calc _ ≤ N2 a t β (rn 1) (fun z => ENNReal.ofReal δ * lft gT (aE u) z) := N2_mono fun z _ => Gm_abs hu.1 hu z
      _ ≤ ENNReal.ofReal δ * N2 a t β (rn 1) (lft gT (aE u)) := N2_le ENNReal.ofReal_ne_top fun r _ => by
          rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
          exact lintegral_mono fun z => le_of_eq (by ring)
      _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal CG * X) := mul_le_mul_right (hGe a t β _ hum).2 _
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hδ]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hδG) _
  have hnS : N2 a t β (rn 1) (aE S) ≤ ENNReal.ofReal (E * (1 + M₁)) := N2_of_I2 hβ0.le hM₁ ((I2_sub ht.2.le _).trans hSM)
  have hnF : N2 a t β (rn 1) F ≤ ENNReal.ofReal (E * A) + ENNReal.ofReal (1 / 3) * X := by
    calc _ ≤ (N2 a t β (rn 1) (aE (Kt u)) + N2 a t β (rn 1) (aE (Gm u u))) + N2 a t β (rn 1) (aE S) :=
          (N2_add hr1 (mK.add mG) hSE).trans (add_le_add (N2_add hr1 mK mG) le_rfl)
      _ ≤ ((ENNReal.ofReal (CK * (E * (c₁ + c₂))) + ENNReal.ofReal (1 / 6) * X) + ENNReal.ofReal (1 / 6) * X) + ENNReal.ofReal (E * (1 + M₁)) :=
          add_le_add (add_le_add hnK hnG) hnS
      _ = (ENNReal.ofReal (CK * (E * (c₁ + c₂))) + ENNReal.ofReal (E * (1 + M₁))) + (ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6)) * X := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          congr 2
          · rw [hA]; ring_nf
          · norm_num
  have hpath : ∀ z : STV, z.1 ∈ Ico a b → aE u z ≤ duK expK a F z := fun z hz => by
    have h1 : aE u z = ENNReal.ofReal |duh a (fun y => Kt u y + Gm u u y + S y) z| := by unfold aE; rw [hueq z hz]
    rw [h1]
    refine (duh_abs a _ z).trans (duK_mono fun r _ => ?_)
    exact (aE_add (fun y => Kt u y + Gm u u y) S _).trans (add_le_add (aE_add (Kt u) (Gm u u) _) le_rfl)
  have hXle : X ≤ ENNReal.ofReal (4 / 3 * (E * A)) + ENNReal.ofReal (4 / 9) * X := by
    calc X ≤ N2 a t β (rn 3) (duK expK a F) := N2_mono fun z hz => hpath z ⟨hz.1, hz.2.trans ht.2⟩
      _ ≤ ENNReal.ofReal (4 / 3) * N2 a t β (rn 1) F := N2_duKb mF
      _ ≤ ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (E * A) + ENNReal.ofReal (1 / 3) * X) := mul_le_mul_right hnF _
      _ = _ := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 3; norm_num
  have hX2 : X ≤ ENNReal.ofReal (3 * (E * A)) := by
    refine (absorb hXfin (by norm_num) (by norm_num) hXle).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ E * A := by positivity
    norm_num
    linarith
  have hnF2 : N2 a t β (rn 1) F ≤ ENNReal.ofReal (E * (4 * A)) := by
    refine hnF.trans ((add_le_add le_rfl (mul_le_mul_right hX2 _)).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ E * A := by positivity
    linarith
  -- back to one time
  have hslice := duK_slice expK_meas a t mF (ρ := fun _ => 1) measurable_const (m := fun v => ENNReal.ofReal (nuM v)⁻¹)
    (by have := nuM_meas; fun_prop) (fun v => by simpa using mass_nu (le_refl (0 : ℝ)) v)
  calc (∫⁻ z : Phase, aE u (t, z) ^ 2) ≤ ∫⁻ z : Phase, 1 * duK expK a F (t, z) ^ 2 := lintegral_mono fun z => by
        rw [one_mul]; gcongr; exact hpath (t, z) ht
    _ ≤ _ := hslice
    _ ≤ ∫⁻ r in Ioc a t, ∫⁻ z : Phase, ENNReal.ofReal (nu0⁻¹ ^ 2 * E⁻¹ ^ 2) * (ENNReal.ofReal (Real.exp (2 * β * (r - a))) * (rn 1 z.2 * F (r, z) ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => lintegral_mono fun z => ?_
        have hv := nuM_pos z.2
        have hv0 := nu0_le z.2
        have hrt : 0 ≤ t - r := sub_nonneg.mpr hr.2
        unfold expK rn
        rw [one_mul, ← ENNReal.ofReal_mul (inv_pos.mpr hv).le, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 : Real.exp (-(nuM z.2 * (t - r))) ≤ E⁻¹ ^ 2 * Real.exp (2 * β * (r - a)) := by
          rw [hEe, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have h2 : nu0 * (t - r) ≤ nuM z.2 * (t - r) := mul_le_mul_of_nonneg_right hv0 hrt
          rw [hβ]
          have h3 : 0 ≤ nu0 * (t - r) := mul_nonneg hn.le hrt
          nlinarith
        have h4 : (nuM z.2)⁻¹ ≤ nu0⁻¹ ^ 2 * nuM z.2 := by
          rw [inv_le_iff_one_le_mul₀ hv]
          have h5 : 1 ≤ nu0⁻¹ * nuM z.2 := by rw [inv_mul_eq_div, one_le_div hn]; exact hv0
          nlinarith
        calc (nuM z.2)⁻¹ * Real.exp (-(nuM z.2 * (t - r))) ≤ (nu0⁻¹ ^ 2 * nuM z.2) * (E⁻¹ ^ 2 * Real.exp (2 * β * (r - a))) :=
              mul_le_mul h4 h1 (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
    _ = ENNReal.ofReal (nu0⁻¹ ^ 2 * E⁻¹ ^ 2) * (N2 a t β (rn 1) F) ^ 2 := by
        unfold N2
        rw [half_sq, ← I2_const ENNReal.ofReal_ne_top]
        unfold I2
        exact setLIntegral_congr Ico_ae_eq_Ioc.symm
    _ ≤ ENNReal.ofReal (nu0⁻¹ ^ 2 * E⁻¹ ^ 2) * ENNReal.ofReal (E * (4 * A)) ^ 2 := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

end DiffusionWaves.SplitAux
