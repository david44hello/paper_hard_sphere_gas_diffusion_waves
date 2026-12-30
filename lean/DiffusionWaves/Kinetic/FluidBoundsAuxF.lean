-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxL

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes as functions of the moments

The parameters of the local Maxwellian and the dissipative fluxes in terms of nine moments, and the orthogonality of `Q(F, F)` to the
collision invariants.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The nine weights `1, v₁, v₂, v₃, |v|²` and the four fluxes. -/
noncomputable def phi : Fin 9 → Vec3 → ℝ :=
  ![fun _ => 1, fun v => v 0, fun v => v 1, fun v => v 2, fun v => ‖v‖ ^ 2, zz 0, zz 1, zz 2, zz 3]

lemma zz_meas (i : Fin 4) : Measurable (zz i) := by
  fin_cases i
  · change Measurable zeta₁; unfold zeta₁; fun_prop
  · change Measurable fun v : Vec3 => v 0 * v 1; fun_prop
  · change Measurable fun v : Vec3 => v 0 * v 2; fun_prop
  · change Measurable zeta₄; unfold zeta₄; fun_prop

lemma co_le (v : Vec3) (i : Fin 3) : |v i| ≤ ang v := (coord_le v i).trans (norm_le_ang v)

lemma nsq_le (v : Vec3) : ‖v‖ ^ 2 ≤ ang v ^ 2 := pow_le_pow_left₀ (norm_nonneg v) (norm_le_ang v) 2

lemma co2_le (v : Vec3) (i j : Fin 3) : |v i * v j| ≤ ang v ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (co_le v i) (co_le v j) (abs_nonneg _) (ang_pos v).le

lemma zz_bd (i : Fin 4) (v : Vec3) : |zz i v| ≤ 3 * ang v ^ 3 := by
  have h1 := one_le_ang v
  have h0 := ang_pos v
  have h23 : ang v ^ 2 ≤ ang v ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have h13 : ang v ≤ ang v ^ 3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by norm_num)
  have hn := nsq_le v
  have hn0 := sq_nonneg ‖v‖
  have h3 : 0 < ang v ^ 3 := by positivity
  fin_cases i
  · change |zeta₁ v| ≤ _
    have := co2_le v 0 0
    unfold zeta₁
    rw [abs_le] at this ⊢
    constructor <;> nlinarith
  · change |v 0 * v 1| ≤ _
    linarith [co2_le v 0 1]
  · change |v 0 * v 2| ≤ _
    linarith [co2_le v 0 2]
  · change |zeta₄ v| ≤ _
    unfold zeta₄
    rw [abs_div, abs_mul, abs_two]
    have h5 : |‖v‖ ^ 2 - 5| ≤ 5 * ang v ^ 2 := by
      have : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
      rw [abs_le]
      constructor <;> nlinarith
    have := mul_le_mul (co_le v 0) h5 (abs_nonneg _) h0.le
    rw [div_le_iff₀ two_pos]
    nlinarith

lemma phi_meas (k : Fin 9) : Measurable (phi k) := by
  fin_cases k
  · exact measurable_const
  · exact measurable_coord 0
  · exact measurable_coord 1
  · exact measurable_coord 2
  · change Measurable fun v : Vec3 => ‖v‖ ^ 2; fun_prop
  · exact zz_meas 0
  · exact zz_meas 1
  · exact zz_meas 2
  · exact zz_meas 3

lemma phi_bd (k : Fin 9) (v : Vec3) : |phi k v| ≤ 3 * ang v ^ 3 := by
  have h1 := one_le_ang v
  have h23 : ang v ^ 2 ≤ ang v ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have h13 : ang v ≤ ang v ^ 3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by norm_num)
  have h3 : 1 ≤ ang v ^ 3 := one_le_pow₀ h1
  fin_cases k
  · change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith
  · change |v 0| ≤ _; linarith [co_le v 0]
  · change |v 1| ≤ _; linarith [co_le v 1]
  · change |v 2| ≤ _; linarith [co_le v 2]
  · change |‖v‖ ^ 2| ≤ _; rw [abs_of_nonneg (sq_nonneg _)]; linarith [nsq_le v]
  · exact zz_bd 0 v
  · exact zz_bd 1 v
  · exact zz_bd 2 v
  · exact zz_bd 3 v

/-- The moments of `F`. -/
noncomputable def mF (F : Vec3 → ℝ) (k : Fin 9) : ℝ := ∫ v, F v * phi k v

variable {p K : ℝ} {F : Vec3 → ℝ}

lemma mF_int (hF : PBd p K F) (hp : 6 < p) (k : Fin 9) : Integrable fun v => F v * phi k v :=
  hF.integrable_mul (k := 3) (Φ := 3) (by linarith) (phi_meas k) fun v => by rw [rp3]; exact phi_bd k v

lemma mF_dens (F : Vec3 → ℝ) : mF F 0 = dens F := by
  unfold mF dens
  exact integral_congr_ae (Eventually.of_forall fun v => mul_one _)

lemma mF_vel (hF : PBd p K F) (hp : 6 < p) (hd : dens F ≠ 0) :
    mF F 1 = dens F * meanV F 0 ∧ mF F 2 = dens F * meanV F 1 ∧ mF F 3 = dens F * meanV F 2 :=
  ⟨integral_apply_eq hF hp hd 0, integral_apply_eq hF hp hd 1, integral_apply_eq hF hp hd 2⟩

/-- A polynomial in terms of the moments. -/
lemma poly_int (hF : PBd p K F) (hp : 6 < p) (c : Fin 9 → ℝ) {P : Vec3 → ℝ} (h : ∀ v, P v = ∑ k, c k * phi k v) :
    Integrable (fun v => F v * P v) ∧ ∫ v, F v * P v = ∑ k, c k * mF F k := by
  have e : (fun v => F v * P v) = fun v => ∑ k, c k * (F v * phi k v) := by
    funext v
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hi : ∀ k ∈ (Finset.univ : Finset (Fin 9)), Integrable fun v => c k * (F v * phi k v) :=
    fun k _ => (mF_int hF hp k).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

lemma phi_vals (v : Vec3) : phi 0 v = 1 ∧ phi 1 v = v 0 ∧ phi 2 v = v 1 ∧ phi 3 v = v 2 ∧ phi 4 v = ‖v‖ ^ 2 ∧
    phi 5 v = v 0 ^ 2 - ‖v‖ ^ 2 / 3 ∧ phi 6 v = v 0 * v 1 ∧ phi 7 v = v 0 * v 2 ∧ phi 8 v = v 0 * (‖v‖ ^ 2 - 5) / 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sum9 (f : Fin 9 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero]
  have e : ∀ a b c d e f g h i : ℝ, a + (b + (c + (d + (e + (f + (g + (h + i))))))) = a + b + c + d + e + f + g + h + i := by
    intros; ring
  exact e _ _ _ _ _ _ _ _ _

lemma nsq3 (v U : Vec3) : ‖v - U‖ ^ 2 = ‖v‖ ^ 2 - 2 * (U 0 * v 0 + U 1 * v 1 + U 2 * v 2) + (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) := by
  rw [norm_sq_vec3, norm_sq_vec3]
  simp only [PiLp.sub_apply]
  ring

/-- The temperature. -/
lemma mF_temp (hF : PBd p K F) (hp : 6 < p) (hd : dens F ≠ 0) :
    3 * dens F * tempV F = mF F 4 - dens F * (meanV F 0 ^ 2 + meanV F 1 ^ 2 + meanV F 2 ^ 2) := by
  rw [← integral_sub_sq_eq hd]
  set U := meanV F
  obtain ⟨h1, h2, h3⟩ := mF_vel hF hp hd
  have h := (poly_int hF hp ![U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2, -2 * U 0, -2 * U 1, -2 * U 2, 1, 0, 0, 0, 0]
    (P := fun v => ‖v - U‖ ^ 2) fun v => by
      obtain ⟨p0, p1, p2, p3, p4, -⟩ := phi_vals v
      rw [sum9, nsq3]
      simp [p0, p1, p2, p3, p4]
      ring).2
  rw [h, sum9]
  simp
  rw [h1, h2, h3, mF_dens]
  ring

/-- The moments of the local Maxwellian that occur in the fluxes. -/
lemma max_flux {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U : Vec3) (i : Fin 3) :
    ∫ v, ((v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0)) * maxwellian ρ U θ v = 0 := by
  have hs := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
    (fun v : Vec3 => (v 0 * v i - (if i = 0 then ‖v‖ ^ 2 / 3 else 0)) * maxwellian ρ 0 θ v) U
  have e : ∀ v, maxwellian ρ 0 θ (v - U) = maxwellian ρ U θ v := fun v => by unfold maxwellian; rw [sub_zero]
  simp only [e] at hs
  rw [hs]
  have hb : ∃ K, PBd 7 K (maxwellian ρ 0 θ) := by
    obtain ⟨K, -, h⟩ := maxwellian_weighted_bound 7 ρ θ 0 (by norm_num) hρ hθ
    refine ⟨K, measurable_maxwellian _ _ _, Eventually.of_forall fun v => ?_⟩
    rw [abs_of_pos (maxwellian_pos hρ hθ 0 v), Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) _), mul_comm]
    exact h v
  obtain ⟨K, hK⟩ := hb
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true]
    have h1 := integral_maxwellian_coord_sq hρ hθ 0
    have h2 := integral_maxwellian_norm_sub_sq (ρ := ρ) hθ 0
    simp only [PiLp.zero_apply, sub_zero] at h1 h2
    have i1 : Integrable fun v : Vec3 => maxwellian ρ 0 θ v * v 0 ^ 2 :=
      hK.integrable_mul (k := 2) (Φ := 1) (by norm_num) (by fun_prop) fun v => by
        rw [Real.rpow_two, one_mul, pow_two (v 0)]; exact co2_le v 0 0
    have i2 : Integrable fun v : Vec3 => ‖v‖ ^ 2 * maxwellian ρ 0 θ v :=
      (hK.integrable_norm_sq (by norm_num)).congr (Eventually.of_forall fun v => mul_comm _ _)
    have : (fun v : Vec3 => (v 0 * v 0 - ‖v‖ ^ 2 / 3) * maxwellian ρ 0 θ v) =
        fun v => maxwellian ρ 0 θ v * v 0 ^ 2 - 3⁻¹ * (‖v‖ ^ 2 * maxwellian ρ 0 θ v) := by funext v; ring
    rw [this, integral_sub i1 (i2.const_mul _), integral_const_mul, h1, h2]
    ring
  · simp only [hi, ite_false, sub_zero]
    have h1 := int_iso (refl i) (fun v : Vec3 => v 0 * v i * maxwellian ρ 0 θ v)
    have e2 : ∀ v, maxwellian ρ 0 θ (refl i v) = maxwellian ρ 0 θ v := fun v => by
      unfold maxwellian; rw [sub_zero, sub_zero, (refl i).norm_map]
    have h0 : (0 : Fin 3) ≠ i := fun h => hi h.symm
    simp only [e2, refl_apply, h0, ite_false, ite_true] at h1
    have e3 : (fun v : Vec3 => v 0 * -v i * maxwellian ρ 0 θ v) = fun v => -(v 0 * v i * maxwellian ρ 0 θ v) := by funext v; ring
    rw [e3, integral_neg] at h1
    linarith

/-- The local Maxwellian belongs to the class. -/
lemma locMax_pbd (hd : 0 < dens F) (ht : 0 < tempV F) : ∃ K', PBd 7 K' (locMax F) := by
  obtain ⟨K, -, h⟩ := maxwellian_weighted_bound 7 (dens F) (tempV F) (meanV F) (by norm_num) hd ht
  refine ⟨K, measurable_maxwellian _ _ _, Eventually.of_forall fun v => ?_⟩
  unfold locMax
  rw [abs_of_pos (maxwellian_pos hd ht _ v), Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) _), mul_comm]
  exact h v

/-- The fluxes of the momentum. -/
lemma flux_mom (hF : PBd p K F) (hp : 6 < p) (hd : 0 < dens F) (ht : 0 < tempV F) :
    fluxPhi F 0 = -mF F 5 + dens F * meanV F 0 ^ 2 - dens F * (meanV F 0 ^ 2 + meanV F 1 ^ 2 + meanV F 2 ^ 2) / 3 ∧
    fluxPhi F 1 = -mF F 6 + dens F * meanV F 0 * meanV F 1 ∧
    fluxPhi F 2 = -mF F 7 + dens F * meanV F 0 * meanV F 2 := by
  obtain ⟨K', hM⟩ := locMax_pbd hd ht
  obtain ⟨h1, h2, h3⟩ := mF_vel hF hp hd.ne'
  set U := meanV F
  have key : ∀ (i : Fin 3) (c : Fin 9 → ℝ), (∀ v : Vec3, (v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0) =
      ∑ k, c k * phi k v) → fluxPhi F i = -∑ k, c k * mF F k := by
    intro i c h
    obtain ⟨i1, e1⟩ := poly_int hF hp c (P := fun v : Vec3 => (v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0)) h
    obtain ⟨i2, -⟩ := poly_int hM (by norm_num) c (P := fun v : Vec3 => (v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0)) h
    unfold fluxPhi
    congr 1
    rw [← e1]
    have e : (fun v => ((v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0)) * (F v - locMax F v)) =
        fun v => F v * ((v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0)) -
          locMax F v * ((v - U) 0 * (v - U) i - (if i = 0 then ‖v - U‖ ^ 2 / 3 else 0)) := by funext v; ring
    rw [e, integral_sub i1 i2]
    have := max_flux hd ht U i
    simp_rw [mul_comm (locMax F _)]
    unfold locMax
    rw [this, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0 ![U 0 ^ 2 - (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) / 3, -2 * U 0 + 2 / 3 * U 0, 2 / 3 * U 1, 2 / 3 * U 2, 0, 1, 0, 0, 0] fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, -⟩ := phi_vals v
      rw [sum9, nsq3]
      simp [p0, p1, p2, p3, p5]
      ring, sum9]
    simp
    rw [h1, h2, h3, mF_dens]
    ring
  · rw [key 1 ![U 0 * U 1, -U 1, -U 0, 0, 0, 0, 1, 0, 0] fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, -⟩ := phi_vals v
      rw [sum9]
      simp [p0, p1, p2, p6]
      ring, sum9]
    simp
    rw [h1, h2, mF_dens]
    ring
  · rw [key 2 ![U 0 * U 2, -U 2, 0, -U 0, 0, 0, 0, 1, 0] fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, -⟩ := phi_vals v
      rw [sum9]
      simp [p0, p1, p3, p7]
      ring, sum9]
    simp
    rw [h1, h3, mF_dens]
    ring

/-- An odd function of `v - U` has the mean zero. -/
lemma max_odd (ρ θ : ℝ) (U : Vec3) {G : Vec3 → ℝ} (hG : ∀ w, G (-w) = -G w) : ∫ v, G (v - U) * maxwellian ρ U θ v = 0 := by
  have hs := integral_sub_right_eq_self (μ := (volume : Measure Vec3)) (fun v : Vec3 => G v * maxwellian ρ 0 θ v) U
  have e : ∀ v, maxwellian ρ 0 θ (v - U) = maxwellian ρ U θ v := fun v => by unfold maxwellian; rw [sub_zero]
  simp only [e] at hs
  rw [hs]
  have h1 := int_iso (LinearIsometryEquiv.neg ℝ) (fun v : Vec3 => G v * maxwellian ρ 0 θ v)
  have e2 : ∀ v, G (LinearIsometryEquiv.neg ℝ v) * maxwellian ρ 0 θ (LinearIsometryEquiv.neg ℝ v) = -(G v * maxwellian ρ 0 θ v) := by
    intro v
    rw [LinearIsometryEquiv.coe_neg]
    simp only [hG]
    unfold maxwellian
    rw [sub_zero, sub_zero, norm_neg]
    ring
  simp only [e2] at h1
  rw [integral_neg] at h1
  linarith

/-- The flux of the heat. -/
lemma flux_heat (hF : PBd p K F) (hp : 6 < p) (hd : 0 < dens F) (ht : 0 < tempV F) :
    fluxHeat F = -mF F 8 + (meanV F 0 * mF F 5 + meanV F 1 * mF F 6 + meanV F 2 * mF F 7) + 5 / 6 * meanV F 0 * mF F 4 -
      5 / 2 * (dens F * meanV F 0) - dens F * meanV F 0 * (meanV F 0 ^ 2 + meanV F 1 ^ 2 + meanV F 2 ^ 2) := by
  obtain ⟨K', hM⟩ := locMax_pbd hd ht
  obtain ⟨h1, h2, h3⟩ := mF_vel hF hp hd.ne'
  set U := meanV F with hU
  set θ := tempV F with hθ
  set N := U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 with hN
  set c : Fin 9 → ℝ := ![-(U 0 * (N - 5 * θ) / 2), 5 / 2 + (N - 5 * θ) / 2 + U 0 ^ 2, U 0 * U 1, U 0 * U 2, -(5 / 6 * U 0),
    -U 0, -U 1, -U 2, 1] with hc
  have h : ∀ v : Vec3, (v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2 = ∑ k, c k * phi k v := by
    intro v
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_vals v
    rw [sum9, nsq3]
    simp only [hc, p0, p1, p2, p3, p4, p5, p6, p7, p8, PiLp.sub_apply]
    simp
    ring
  obtain ⟨i1, e1⟩ := poly_int hF hp c h
  obtain ⟨i2, -⟩ := poly_int hM (by norm_num) c h
  have e : (fun v => (v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2 * (F v - locMax F v)) =
      fun v => F v * ((v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2) - locMax F v * ((v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2) := by
    funext v; ring
  have h0 := max_odd (dens F) θ U (G := fun w => w 0 * (‖w‖ ^ 2 - 5 * θ) / 2) fun w => by
    simp only [PiLp.neg_apply, norm_neg]; ring
  unfold fluxHeat
  rw [← hU, ← hθ, e, integral_sub i1 i2, e1]
  simp_rw [mul_comm (locMax F _)]
  unfold locMax
  rw [h0, sub_zero, sum9]
  simp [hc]
  rw [h1, h2, h3, mF_dens]
  ring

/-! ### The collision invariants -/

/-- `∫ ψ Q(F, F) dv = 0` for a collision invariant `ψ`. The function `F` may change its sign. -/
lemma inv_orth (hF : PBd p K F) (hp : 6 < p) (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) :
    ∫ v, Q F v * LinInv.inv a b d v = 0 := by
  have hψ := gr_inv a b d
  set ψ := LinInv.inv a b d with hψd
  have h2 : (2 : ℝ) + 1 < p - 3 := by linarith
  have hG := (gainI_integrable hF hF (by norm_num) h2 hψ.nonneg hψ.meas hψ.bd).1
  have hL := (lossI_integrable hF hF (by norm_num) h2 hψ.nonneg hψ.meas hψ.bd).1
  obtain ⟨f1, f2, f3, f4⟩ := CorrAux.meas4_comp hF.meas
  obtain ⟨q1, q2, q3, q4⟩ := CorrAux.meas4_comp hψ.meas
  -- the gain
  have mG : CorrAux.Meas4 (fun v w v' w' => F v' * F w' * ψ v) := (f3.mul f4).mul q1
  have hG' : Integrable (CorrAux.collI (fun v w v' w' => F v' * F w' * ψ v)) collMeasure :=
    hG.congr (Eventually.of_forall fun q => by simp only [gainI, CorrAux.collI]; ring)
  obtain ⟨iG1, eG1⟩ := CorrAux.coll_exchange mG hG'
  have mG1 : CorrAux.Meas4 (fun v w v' w' => F v * F w * ψ v') := (f1.mul f2).mul q3
  obtain ⟨iG2, eG2⟩ := CorrAux.coll_swap mG1 iG1
  -- the loss
  have mL : CorrAux.Meas4 (fun v w v' w' => F v * F w * ψ v) := (f1.mul f2).mul q1
  have hL' : Integrable (CorrAux.collI (fun v w v' w' => F v * F w * ψ v)) collMeasure :=
    hL.congr (Eventually.of_forall fun q => by simp only [lossI, CorrAux.collI]; ring)
  obtain ⟨iL1, eL1⟩ := CorrAux.coll_swap mL hL'
  have e0 : (∫ q, gainI ψ F F q ∂collMeasure) = ∫ q, CorrAux.collI (fun v w v' w' => F v' * F w' * ψ v) q ∂collMeasure :=
    integral_congr_ae (Eventually.of_forall fun q => by simp only [gainI, CorrAux.collI]; ring)
  have e1 : (∫ q, lossI ψ F F q ∂collMeasure) = ∫ q, CorrAux.collI (fun v w v' w' => F v * F w * ψ v) q ∂collMeasure :=
    integral_congr_ae (Eventually.of_forall fun q => by simp only [lossI, CorrAux.collI]; ring)
  have key : (∫ q, CorrAux.collI (fun v w v' w' => F v * F w * ψ v') q ∂collMeasure) +
      (∫ q, CorrAux.collI (fun v w v' w' => F w * F v * ψ w') q ∂collMeasure) =
      (∫ q, CorrAux.collI (fun v w v' w' => F v * F w * ψ v) q ∂collMeasure) +
      ∫ q, CorrAux.collI (fun v w v' w' => F w * F v * ψ w) q ∂collMeasure := by
    rw [← integral_add iG1 iG2, ← integral_add hL' iL1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have := inv_coll a b d q.1.1 q.1.2 q.2
    rw [← hψd] at this
    simp only [collDiff] at this
    simp only [CorrAux.collI]
    linear_combination ‖q.1.1 - q.1.2‖ * F q.1.1 * F q.1.2 * this
  rw [collB_self, collB_eq hF hF (by norm_num) h2 hψ.nonneg hψ.meas hψ.bd, e0, e1]
  linarith

end DiffusionWaves.FB
