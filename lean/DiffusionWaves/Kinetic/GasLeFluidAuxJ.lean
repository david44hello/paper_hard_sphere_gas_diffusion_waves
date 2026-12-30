-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxF

public import DiffusionWaves.Kinetic.GasLeFluidAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# The orthogonal part is small after some time
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

/-- The supremum of the derivative in `x`. -/
lemma grad_sup (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) {r l P1 P2 : ℝ} (hr : r ∈ Icc a T) (hl : 0 < l)
    (h1 : psq 0 (dX (g r)) ≤ P1) (h2 : psq 0 (dX^[2] (g r)) ≤ P2) (q : ℝ) :
    nn 0 (Dg a T g 1 r q) ≤ ENNReal.ofReal (2 * l * P1 + l⁻¹ * P2) := by
  have hrb : r ∈ Ico a b := ⟨hr.1, hr.2.trans_lt hT.2⟩
  have e : ∀ j, Dg a T g j r = dX^[j] (g r) := fun j => funext fun x => Dg_mem hr j x
  have i1 := (psq_zero_le hS hrb 1).1
  have i2 := (psq_zero_le hS hrb 2).1
  rw [← e] at i1 i2
  have h3 := sobV (h := Dg a T g 1 r) (h' := Dg a T g 2 r) (fun x v => Dg_deriv hS hT 1 r x v) (fun v => (Dg_smooth hS hT 2 r v).continuous) i1 i2 hl q
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [e, e]
  have hl' : 0 < l⁻¹ := inv_pos.mpr hl
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 hl'.le)

set_option maxHeartbeats 1000000 in
/-- **The orthogonal part at a point.** -/
theorem orth_small (H : CitedInputs) : ∃ K ≥ (1 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → ∀ {T : ℝ}, T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ {s₀ t A d σ E : ℝ}, a ≤ s₀ → s₀ ≤ t → t ≤ T → 0 ≤ d →
      (∀ r ∈ Icc s₀ t, ∀ x, Dc A (Dg a T g 0 r x)) → (∀ r ∈ Icc s₀ t, ∀ x, nn 0 (Dg a T g 1 r x) ≤ ENNReal.ofReal (d ^ 2)) →
        (∀ r ∈ Icc s₀ t, ∀ x, Dc σ (Dg a T s 0 r x)) → 0 < E → K * (A ^ 3 + A * d + A * σ) ≤ E → K * A ^ 2 ≤ E * (t - s₀) →
          ∀ᵐ x : ℝ, nn 0 (fun v => Dg a T g 0 t x v - Proj (Dg a T g 0 t x) v) ≤ ENNReal.ofReal (K * E) := by
  obtain ⟨Co, hCo, c, hc, hpt⟩ := orth_point H
  obtain ⟨I, hI, hdc⟩ := dc_nn
  refine ⟨2 * Co + I * Co ^ 2 + c⁻¹ + 1, by have : 0 < I * Co ^ 2 + c⁻¹ := by positivity
                                            linarith, ?_⟩
  intro p γ C ε a b f d₁ g s hS T hT hγ hC s₀ t A d σ E has hst htT hd hA hD hs hE hKE hKA
  have hKc : 0 < c⁻¹ := inv_pos.mpr hc
  have hIC : 0 < I * Co ^ 2 := by positivity
  have hA0 : 0 ≤ A := (hA t ⟨hst, le_rfl⟩ 0).nonneg
  have hσ0 : 0 ≤ σ := (hs t ⟨hst, le_rfl⟩ 0).nonneg
  obtain ⟨Kh, hKh, hb⟩ := HH_le H hS hT hγ hC
  obtain ⟨B1, hB1⟩ := Dg_dc hS hT 1
  have hh : Jm (ot (Tc a T g s)) := ot_jm (Tc_jm hS hT)
  have q0 : 0 ≤ A ^ 3 + A * d + A * σ := by positivity
  have E1 : 2 * (Co * (A ^ 3 + A * d + A * σ)) ≤ E := by
    refine le_trans ?_ hKE
    nlinarith
  have hsT : s₀ ∈ Icc a T := ⟨has, hst.trans htT⟩
  have htT' : t ∈ Icc a T := ⟨has.trans hst, htT⟩
  filter_upwards [ot_time_ae H hS hT hγ hC, ot_time H hS hT hγ hC hsT, ot_time H hS hT hγ hC htT'] with x hx hx0 hxt
  obtain ⟨i2, iI, eI⟩ := II_sq (a := a) (T := T) hh hKh hb x
  set u : ℝ → ℝ := fun r => ∫ v, II a (ot (Tc a T g s)) r x v ^ 2 with hu
  have sub : ∀ {y z : ℝ}, a ≤ y → y ≤ z → z ≤ T → IntervalIntegrable (fun r => ∫ v, 2 * (II a (ot (Tc a T g s)) r x v * ot (Tc a T g s) r x v)) volume y z :=
    fun h1 h2 h3 => iI.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]; exact Icc_subset_Icc h1 h3)
  have cu : ContinuousOn u (Icc s₀ t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (sub has hst htT) (left_mem_uIcc (a := s₀) (b := t))
    rw [uIcc_of_le hst] at h1
    refine (h1.const_add (u s₀)).congr fun r hr => ?_
    have := eI s₀ r has hr.1 (hr.2.trans htT)
    simp only [hu]
    linarith
  have ae1 : ∀ᵐ r : ℝ, r ∈ Icc s₀ t → (∫ v, 2 * (II a (ot (Tc a T g s)) r x v * ot (Tc a T g s) r x v)) ≤ E - 2 * c * u r := by
    filter_upwards [hx] with r hr hrs
    have h1 := hr ⟨has.trans hrs.1, hrs.2.trans htT⟩
    have h2 := (hpt A d σ (Dg a T g 0 r x) (Dg a T g 1 r x) (Dg a T s 0 r x) (hA r hrs x) hd (hs r hrs x) ⟨B1, hB1 r x⟩ (hD r hrs x)).2
    have e1 : (∫ v, 2 * (II a (ot (Tc a T g s)) r x v * ot (Tc a T g s) r x v)) =
        2 * ∫ v, (Dg a T g 0 r x v - Proj (Dg a T g 0 r x) v) * (TT (Dg a T g 0 r x) (Dg a T g 1 r x) (Dg a T s 0 r x) v -
          Proj (TT (Dg a T g 0 r x) (Dg a T g 1 r x) (Dg a T s 0 r x)) v) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h1] with v hv
      rw [← hv]
      rfl
    have e2 : u r = ∫ v, (Dg a T g 0 r x v - Proj (Dg a T g 0 r x) v) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with v hv
      rw [← hv]
      rfl
    rw [e1, e2]
    linarith
  have hinc : ∀ y ∈ Icc s₀ t, ∀ z ∈ Icc y t, u z - u y ≤ ∫ r in y..z, (E - 2 * c * u r) := by
    intro y hy z hz
    have h1 := eI y z (has.trans hy.1) hz.1 (hz.2.trans htT)
    change u z - u y = _ at h1
    rw [h1]
    have iu : IntervalIntegrable u volume y z := (cu.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc hy.1 hz.2)).intervalIntegrable
    refine intervalIntegral.integral_mono_ae_restrict hz.1 (sub (has.trans hy.1) hz.1 (hz.2.trans htT)) (intervalIntegrable_const.sub (iu.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae ae1, ae_restrict_mem measurableSet_Icc] with r h2 h3
    exact h2 ⟨hy.1.trans h3.1, h3.2.trans hz.2⟩
  have hU : u s₀ ≤ I * Co ^ 2 * A ^ 2 := by
    have h1 := (hpt A d σ (Dg a T g 0 s₀ x) (Dg a T g 1 s₀ x) (Dg a T s 0 s₀ x) (hA s₀ ⟨le_rfl, hst⟩ x) hd (hs s₀ ⟨le_rfl, hst⟩ x) ⟨B1, hB1 s₀ x⟩ (hD s₀ ⟨le_rfl, hst⟩ x)).1
    have h2 := hdc 0 (by norm_num) _ _ h1
    have e2 : nn 0 (fun v => Dg a T g 0 s₀ x v - Proj (Dg a T g 0 s₀ x) v) = ENNReal.ofReal (u s₀) := by
      rw [hu, ofReal_integral_eq_lintegral_ofReal (i2 s₀ hsT) (Eventually.of_forall fun v => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hx0] with v hv
      rw [II_eq _ has, ← hv, pow_zero, one_mul]
      rfl
    rw [e2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hfin := damped_small (u := u) (c := 2 * c) (E := E) (U := I * Co ^ 2 * A ^ 2) (by positivity) hE hst cu hinc hU (by
    refine le_trans ?_ hKA
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith)
  have e2 : nn 0 (fun v => Dg a T g 0 t x v - Proj (Dg a T g 0 t x) v) = ENNReal.ofReal (u t) := by
    rw [hu, ofReal_integral_eq_lintegral_ofReal (i2 t htT') (Eventually.of_forall fun v => sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hxt] with v hv
    rw [II_eq _ (has.trans hst), ← hv, pow_zero, one_mul]
    rfl
  rw [e2]
  refine ENNReal.ofReal_le_ofReal (hfin.trans ?_)
  have e3 : 2 * E / (2 * c) = c⁻¹ * E := by field_simp
  rw [e3]
  exact mul_le_mul_of_nonneg_right (by linarith) hE.le

end Kin

/-- The integral over a ball in terms of the moments and of the orthogonal part. -/
lemma ball_split (R : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {k : ℕ} {h : Vec3 → ℝ} {M e : ℝ}, Pg k h → 0 ≤ M → 0 ≤ e → (∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ M) →
    nn 0 (fun v => h v - Proj h v) ≤ ENNReal.ofReal (e ^ 2) → ∫ w in bll R, |h w| ≤ K * (M + e) := by
  obtain ⟨C1, hC1, h1⟩ := nn_Proj
  set c := C1.toReal with hc
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg
  have eC : C1 = ENNReal.ofReal c := (ENNReal.ofReal_toReal hC1).symm
  set V := (volume (bll R)).toReal with hV
  have V0 : 0 ≤ V := ENNReal.toReal_nonneg
  have eV : volume (bll R) = ENNReal.ofReal V := (ENNReal.ofReal_toReal (bll_fin R).ne).symm
  have q0 : 0 ≤ V * (10 * c + 2) := by positivity
  refine ⟨V * (10 * c + 2) + 1, by linarith, fun {k h M e} hh hM he hm ho => ?_⟩
  have mh := hh.1
  have mP := (pg_Proj hh).1
  have h2 : m5 h ≤ 5 * M ^ 2 := by
    have sq : ∀ j : Fin 9, j ≤ 4 → mg h j ^ 2 ≤ M ^ 2 := fun j hj => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm j hj) 2
    unfold m5
    linarith [sq 0 (by decide), sq 1 (by decide), sq 2 (by decide), sq 3 (by decide), sq 4 (by decide)]
  have h3 : nn 0 h ≤ ENNReal.ofReal (10 * c * M ^ 2 + 2 * e ^ 2) := by
    have h4 := nn_add 0 mP (mh.sub mP)
    have e1 : (fun v => Proj h v + (h - Proj h) v) = h := by funext v; simp
    rw [e1] at h4
    refine h4.trans ?_
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [ENNReal.ofReal_add (by positivity) (by positivity), two, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine add_le_add ?_ (mul_le_mul_right ho _)
    refine (mul_le_mul_right ((h1 k h hh).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _)) _).trans (le_of_eq ?_)
    rw [eC, ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have h5 := csL (φ := (bll R).indicator fun _ => (1 : ℝ)) (ψ := fun v => |h v|) (measurable_const.indicator (bll_meas R)) (continuous_abs.measurable.comp mh)
  have e2 : (∫ v, (bll R).indicator (fun _ => (1 : ℝ)) v * |h v|) = ∫ w in bll R, |h w| := by
    rw [← integral_indicator (bll_meas R)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ bll R
    · simp [hv]
    · simp [hv]
  have e3 : nn 0 ((bll R).indicator fun _ => (1 : ℝ)) = volume (bll R) := by
    unfold nn
    rw [← lintegral_indicator_one (bll_meas R)]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ bll R
    · simp [hv]
    · simp [hv]
  have e4 : nn 0 (fun v => |h v|) = nn 0 h := by unfold nn; simp only [sq_abs]
  rw [e2, e3, e4, eV] at h5
  have h6 := h5.trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul V0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  refine (abs_le_of_sq_le_sq' (h6.trans ?_) (by positivity)).2
  have h7 : 10 * c * M ^ 2 + 2 * e ^ 2 ≤ (10 * c + 2) * (M + e) ^ 2 := by
    have : 0 ≤ M * e := by positivity
    nlinarith [mul_nonneg c0 this, mul_nonneg c0 (sq_nonneg e), sq_nonneg M]
  calc V * (10 * c * M ^ 2 + 2 * e ^ 2) ≤ V * ((10 * c + 2) * (M + e) ^ 2) := by gcongr
    _ = V * (10 * c + 2) * (M + e) ^ 2 := by ring
    _ ≤ (V * (10 * c + 2) + 1) ^ 2 * (M + e) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith
    _ = _ := by ring

end DiffusionWaves.GF
