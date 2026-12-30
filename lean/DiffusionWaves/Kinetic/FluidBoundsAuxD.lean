-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes in terms of the derivatives

At a point `(t, x)` let `h = g(t, x, ·)`, let `D` be its derivative in `x`, `s` the source and `T` the derivative in `t`. The fluxes of
`M + M^{1/2} h` are linear functions of the moments of `D`, up to errors that are bounded by the parts of `T` and `D` that are orthogonal to
the null space.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The weights of the fluxes -/

/-- The four weights in the fluxes, for the mean velocity `U` and the temperature `θ`. -/
noncomputable def Wf (U : Vec3) (θ : ℝ) : Fin 4 → Vec3 → ℝ :=
  ![fun v => (v - U) 0 * (v - U) 0 - ‖v - U‖ ^ 2 / 3, fun v => (v - U) 0 * (v - U) 1, fun v => (v - U) 0 * (v - U) 2,
    fun v => (v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2]

/-- The four fluxes. -/
noncomputable def Fl (F : Vec3 → ℝ) (i : Fin 4) : ℝ := -∫ v, Wf (meanV F) (tempV F) i v * (F v - locMax F v)

lemma Fl_eq (F : Vec3 → ℝ) : Fl F 0 = fluxPhi F 0 ∧ Fl F 1 = fluxPhi F 1 ∧ Fl F 2 = fluxPhi F 2 ∧ Fl F 3 = fluxHeat F := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp [Fl, fluxPhi, Wf]

lemma Wf_meas (U : Vec3) (θ : ℝ) (i : Fin 4) : Measurable (Wf U θ i) := by
  fin_cases i
  · change Measurable fun v : Vec3 => (v - U) 0 * (v - U) 0 - ‖v - U‖ ^ 2 / 3; fun_prop
  · change Measurable fun v : Vec3 => (v - U) 0 * (v - U) 1; fun_prop
  · change Measurable fun v : Vec3 => (v - U) 0 * (v - U) 2; fun_prop
  · change Measurable fun v : Vec3 => (v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2; fun_prop

lemma abs_mul_le' {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma Wf_close {U : Vec3} {θ δ : ℝ} (hδ : δ ≤ 1) (hU : ∀ i, |U i| ≤ δ) (hθ : |θ - 1| ≤ δ) (i : Fin 4) (v : Vec3) :
    |Wf U θ i v - zz i v| ≤ 20 * δ * ang v ^ 3 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hθ
  have h1 := one_le_ang v
  set a := ang v with ha
  have h0 : 0 < a := by linarith
  have a1 : δ ≤ δ * a ^ 3 := le_mul_of_one_le_right hδ0 (one_le_pow₀ h1)
  have a2 : δ * a ≤ δ * a ^ 3 := by have := pow_le_pow_right₀ h1 (show 1 ≤ 3 by norm_num); rw [pow_one] at this; gcongr
  have a3 : δ * a ^ 2 ≤ δ * a ^ 3 := by have := pow_le_pow_right₀ h1 (show 2 ≤ 3 by norm_num); gcongr
  have hv : ∀ i, |v i| ≤ a := co_le v
  have uv : ∀ i j, |U i * v j| ≤ δ * a := fun i j => abs_mul_le' (hU i) (hv j)
  have uu : ∀ i j, |U i * U j| ≤ δ := fun i j => (abs_mul_le' (hU i) (hU j)).trans (by nlinarith)
  have b00 := abs_le.mp (uv 0 0)
  have b11 := abs_le.mp (uv 1 1)
  have b22 := abs_le.mp (uv 2 2)
  have c00 := abs_le.mp (uu 0 0)
  have c11 := abs_le.mp (uu 1 1)
  have c22 := abs_le.mp (uu 2 2)
  fin_cases i
  · change |((v - U) 0 * (v - U) 0 - ‖v - U‖ ^ 2 / 3) - (v 0 ^ 2 - ‖v‖ ^ 2 / 3)| ≤ _
    rw [nsq3]
    simp only [PiLp.sub_apply]
    rw [abs_le]
    constructor <;> nlinarith
  · change |(v - U) 0 * (v - U) 1 - v 0 * v 1| ≤ _
    simp only [PiLp.sub_apply]
    have b01 := abs_le.mp (uv 0 1)
    have b10 := abs_le.mp (uv 1 0)
    have c01 := abs_le.mp (uu 0 1)
    rw [abs_le]
    constructor <;> nlinarith
  · change |(v - U) 0 * (v - U) 2 - v 0 * v 2| ≤ _
    simp only [PiLp.sub_apply]
    have b01 := abs_le.mp (uv 0 2)
    have b10 := abs_le.mp (uv 2 0)
    have c01 := abs_le.mp (uu 0 2)
    rw [abs_le]
    constructor <;> nlinarith
  · change |(v - U) 0 * (‖v - U‖ ^ 2 - 5 * θ) / 2 - v 0 * (‖v‖ ^ 2 - 5) / 2| ≤ _
    rw [nsq3]
    simp only [PiLp.sub_apply]
    have t0 : ∀ i, |U i * v i * v 0| ≤ δ * a * a := fun i => abs_mul_le' (uv i i) (hv 0)
    have t1 : ∀ i, |U i * U i * v 0| ≤ δ * a := fun i => abs_mul_le' (uu i i) (hv 0)
    have t2 : |(θ - 1) * v 0| ≤ δ * a := abs_mul_le' hθ (hv 0)
    have t3 : |U 0 * ‖v‖ ^ 2| ≤ δ * a ^ 2 := abs_mul_le' (hU 0) (by rw [abs_of_nonneg (sq_nonneg _)]; exact nsq_le v)
    have t4 : ∀ i, |U 0 * (U i * v i)| ≤ δ * a := fun i => (abs_mul_le' (hU 0) (uv i i)).trans (by
      have : 0 ≤ δ * a := by positivity
      nlinarith)
    have t5 : ∀ i, |U 0 * (U i * U i)| ≤ δ := fun i => (abs_mul_le' (hU 0) (uu i i)).trans (by nlinarith)
    have t6 : |U 0 * θ| ≤ δ * 2 := abs_mul_le' (hU 0) (by have := abs_le.mp hθ; rw [abs_le]; constructor <;> linarith)
    have d0 := abs_le.mp (t0 0)
    have d1 := abs_le.mp (t0 1)
    have d2 := abs_le.mp (t0 2)
    have e0 := abs_le.mp (t1 0)
    have e1 := abs_le.mp (t1 1)
    have e2 := abs_le.mp (t1 2)
    have f0 := abs_le.mp t2
    have f1 := abs_le.mp t3
    have g0 := abs_le.mp (t4 0)
    have g1 := abs_le.mp (t4 1)
    have g2 := abs_le.mp (t4 2)
    have i0 := abs_le.mp (t5 0)
    have i1 := abs_le.mp (t5 1)
    have i2 := abs_le.mp (t5 2)
    have j0 := abs_le.mp t6
    have e : (v 0 - U 0) * (‖v‖ ^ 2 - 2 * (U 0 * v 0 + U 1 * v 1 + U 2 * v 2) + (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) - 5 * θ) / 2 -
        v 0 * (‖v‖ ^ 2 - 5) / 2 = (-2 * (U 0 * v 0 * v 0 + U 1 * v 1 * v 0 + U 2 * v 2 * v 0) +
        (U 0 * U 0 * v 0 + U 1 * U 1 * v 0 + U 2 * U 2 * v 0) - 5 * ((θ - 1) * v 0) - U 0 * ‖v‖ ^ 2 +
        2 * (U 0 * (U 0 * v 0) + U 0 * (U 1 * v 1) + U 0 * (U 2 * v 2)) - (U 0 * (U 0 * U 0) + U 0 * (U 1 * U 1) + U 0 * (U 2 * U 2)) +
        5 * (U 0 * θ)) / 2 := by ring
    rw [e, abs_le]
    have ea : δ * a * a = δ * a ^ 2 := by ring
    rw [ea] at d0 d1 d2
    constructor <;> linarith [d0.1, d0.2, d1.1, d1.2, d2.1, d2.2, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, f0.1, f0.2, f1.1, f1.2, g0.1, g0.2,
      g1.1, g1.2, g2.1, g2.2, i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, j0.1, j0.2]

/-! ### The projection -/

/-- The coefficient of `|v|²` in the projection. -/
noncomputable def pd (h : Vec3 → ℝ) : ℝ := (mg h 4 - 3 * mg h 0) / 6

lemma Proj_eq {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) :
    Proj h v = sM v * LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v := by
  have e0 : ∫ w, sM w * h w = mg h 0 := integral_congr_ae (Eventually.of_forall fun w => by simp only [(phi_vals w).1]; ring)
  have e1 : ∫ w, sM w * w 0 * h w = mg h 1 := integral_congr_ae (Eventually.of_forall fun w => by simp only [(phi_vals w).2.1]; ring)
  have e2 : ∫ w, sM w * w 1 * h w = mg h 2 := integral_congr_ae (Eventually.of_forall fun w => by simp only [(phi_vals w).2.2.1]; ring)
  have e3 : ∫ w, sM w * w 2 * h w = mg h 3 := integral_congr_ae (Eventually.of_forall fun w => by simp only [(phi_vals w).2.2.2.1]; ring)
  have e4 : ∫ w, sM w * (‖w‖ ^ 2 - 3) * h w = mg h 4 - 3 * mg h 0 := by
    unfold mg
    rw [← integral_const_mul, ← integral_sub (((pg_phi 4).mul H).int) (((pg_phi 0).mul H).int.const_mul 3)]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [(phi_vals w).1, (phi_vals w).2.2.2.2.1]; ring)
  unfold Proj
  rw [Fin.sum_univ_three, e0, e1, e2, e3, e4]
  congr 1
  simp [LinInv.inv, pd]
  ring

/-- The sum of the squares of the first five moments. -/
noncomputable def m5 (h : Vec3 → ℝ) : ℝ := mg h 0 ^ 2 + mg h 1 ^ 2 + mg h 2 ^ 2 + mg h 3 ^ 2 + mg h 4 ^ 2

lemma m5_nonneg (h : Vec3 → ℝ) : 0 ≤ m5 h := by unfold m5; positivity

lemma pg_inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) : Pg 2 (LinInv.inv a b d) := by
  have h := gr_inv a b d
  refine ⟨h.meas, |a| + (|b 0| + |b 1| + |b 2|) + |d|, fun v => ?_⟩
  have := h.bd v
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this

lemma pg_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Pg 2 (Proj h) := by
  rw [show Proj h = fun v => sM v * LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v from funext (Proj_eq H)]
  simpa using pg_sM.mul (pg_inv _ _ _)

lemma nn_Proj : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → nn 0 (Proj h) ≤ C * ENNReal.ofReal (m5 h) := by
  have hf : nn 0 (fun v => sM v * ang v ^ 2) < ⊤ := Pg.nn (k := 2) ⟨measurable_ang.pow_const 2, 1, fun v => by
    rw [one_mul, abs_of_pos (pow_pos (ang_pos v) 2)]⟩ 0
  refine ⟨80 * nn 0 fun v => sM v * ang v ^ 2, ENNReal.mul_ne_top (by norm_num) hf.ne, fun k h H => ?_⟩
  have h80 : (80 : ℝ≥0∞) = ENNReal.ofReal 80 := by norm_num
  have hs : nn 0 (Proj h) ≤ nn 0 fun v => Real.sqrt (80 * m5 h) * (sM v * ang v ^ 2) := by
    refine nn_le fun v => ?_
    have h1 := one_le_ang v
    have hsv := sM_pos v
    have hav := ang_pos v
    have hp : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
    have hp1 : ang v ≤ ang v ^ 2 := by nlinarith
    set s := |mg h 0| + |mg h 1| + |mg h 2| + |mg h 3| + |mg h 4| with hsd
    have hss : (4 * s) ^ 2 ≤ 80 * m5 h := by
      unfold m5
      rw [← sq_abs (mg h 0), ← sq_abs (mg h 1), ← sq_abs (mg h 2), ← sq_abs (mg h 3), ← sq_abs (mg h 4), hsd]
      nlinarith [sq_nonneg (|mg h 0| - |mg h 1|), sq_nonneg (|mg h 0| - |mg h 2|), sq_nonneg (|mg h 0| - |mg h 3|),
        sq_nonneg (|mg h 0| - |mg h 4|), sq_nonneg (|mg h 1| - |mg h 2|), sq_nonneg (|mg h 1| - |mg h 3|),
        sq_nonneg (|mg h 1| - |mg h 4|), sq_nonneg (|mg h 2| - |mg h 3|), sq_nonneg (|mg h 2| - |mg h 4|),
        sq_nonneg (|mg h 3| - |mg h 4|)]
    have h0 := abs_nonneg (mg h 0)
    have hm1 := abs_nonneg (mg h 1)
    have hm2 := abs_nonneg (mg h 2)
    have hm3 := abs_nonneg (mg h 3)
    have hm4 := abs_nonneg (mg h 4)
    have hs0 : 0 ≤ s := by positivity
    have h4s : 4 * s ≤ Real.sqrt (80 * m5 h) := Real.le_sqrt_of_sq_le hss
    rw [Proj_eq H, abs_mul, abs_of_pos hsv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (mul_pos hsv (pow_pos hav 2))]
    have hb : |LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v| ≤ 4 * s * ang v ^ 2 := by
      have e : LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v =
          mg h 0 * (5 / 2) - mg h 4 * (1 / 2) + (mg h 1 * v 0 + mg h 2 * v 1 + mg h 3 * v 2) +
            (mg h 4 * (1 / 6) - mg h 0 * (1 / 2)) * ‖v‖ ^ 2 := by simp [LinInv.inv, pd]; ring
      rw [e]
      have c1 := abs_le.mp (abs_mul_le' (le_refl |mg h 1|) (co_le v 0))
      have c2 := abs_le.mp (abs_mul_le' (le_refl |mg h 2|) (co_le v 1))
      have c3 := abs_le.mp (abs_mul_le' (le_refl |mg h 3|) (co_le v 2))
      have hq : |‖v‖ ^ 2| ≤ ang v ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; exact nsq_le v
      have c4 := abs_le.mp (abs_mul_le' (le_refl |mg h 4|) hq)
      have c5 := abs_le.mp (abs_mul_le' (le_refl |mg h 0|) hq)
      have d0 := abs_le.mp (le_refl |mg h 0|)
      have d4 := abs_le.mp (le_refl |mg h 4|)
      have p0 := mul_le_mul_of_nonneg_left hp h0
      have p4 := mul_le_mul_of_nonneg_left hp hm4
      have p1 := mul_le_mul_of_nonneg_left hp1 hm1
      have p2 := mul_le_mul_of_nonneg_left hp1 hm2
      have p3 := mul_le_mul_of_nonneg_left hp1 hm3
      have q1 : 0 ≤ |mg h 1| * ang v ^ 2 := by positivity
      have q2 : 0 ≤ |mg h 2| * ang v ^ 2 := by positivity
      have q3 : 0 ≤ |mg h 3| * ang v ^ 2 := by positivity
      have q4 : 0 ≤ |mg h 4| * ang v ^ 2 := by positivity
      have q0 : 0 ≤ |mg h 0| * ang v ^ 2 := by positivity
      rw [hsd, abs_le]
      constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, d0.1, d0.2, d4.1, d4.2]
    calc _ ≤ sM v * (4 * s * ang v ^ 2) := by gcongr
      _ = 4 * s * (sM v * ang v ^ 2) := by ring
      _ ≤ _ := by gcongr
  refine hs.trans (le_of_eq ?_)
  rw [nn_smul, Real.sq_sqrt (by have := m5_nonneg h; positivity), ENNReal.ofReal_mul (by norm_num), ← h80]
  ring

/-! ### The equation -/

lemma pg_ee {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) : Pg 1 (ee h) := by
  obtain ⟨C, hC, hk⟩ := lop_le
  obtain ⟨C', hC', hk'⟩ := gam_le
  have p1 : Pg 1 (Lop h) := ⟨measurable_Lop H.meas, C * A, fun v => by rw [pow_one]; exact hk A h H v⟩
  have p2 : Pg 1 (Gam h h) := ⟨measurable_Gam H.meas H.meas, C' * A * A, fun v => by rw [pow_one]; exact hk' A A h h H H v⟩
  exact p1.add p2

lemma five (j : Fin 9) (hj : j ≤ 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  revert j; decide

/-- The derivative in the time that belongs to `h`, `D` and `s`. -/
noncomputable def TT (h D s : Vec3 → ℝ) (v : Vec3) : ℝ := ee h v + s v - v 0 * D v

/-- `𝓛 h + Γ(h, h)` is orthogonal to the invariants. -/
lemma ee_orth {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (j : Fin 9) (hj : j ≤ 4) : mg (ee h) j = 0 := by
  obtain ⟨K, hK⟩ := gg_pbd 7 H.pg
  obtain ⟨Ks, hKs, hsd⟩ := dc_sM
  have z1 : ∀ v, Gam sM sM v = 0 := fun v => by
    unfold Gam
    have e : (fun w => sM w * sM w) = stdGas := funext sM_sq
    rw [e, show Qbilin stdGas stdGas v = Q stdGas v by unfold Qbilin Q; ring]
    unfold stdGas
    rw [Q_maxwellian_eq_zero, mul_zero]
  have e1 : ∀ v, sM v * ee h v = Q (gg h) v := fun v => by
    have a1 := Gam_square hsd H v
    rw [z1] at a1
    have e : (fun w => sM w * (sM w + h w)) = gg h := by funext w; rw [mul_add, sM_sq]; rfl
    have a2 : sM v * Gam (fun w => sM w + h w) (fun w => sM w + h w) v = Q (gg h) v := by
      unfold Gam
      rw [e, ← mul_assoc, mul_inv_cancel₀ (sM_pos v).ne', one_mul]
      unfold Qbilin Q; ring
    rw [← a2, a1]
    unfold ee
    rw [Lop_eq]
    ring
  have e2 : ∀ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ), (∀ v, phi j v = LinInv.inv a b d v) → mg (ee h) j = 0 := by
    intro a b d hp
    rw [← inv_orth hK (by norm_num) a b d]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← e1, hp]
    ring
  rcases five j hj with h | h | h | h | h <;> subst h
  · exact e2 1 0 0 fun v => by simp [(phi_vals v).1, LinInv.inv]
  · exact e2 0 ![1, 0, 0] 0 fun v => by simp [(phi_vals v).2.1, LinInv.inv]
  · exact e2 0 ![0, 1, 0] 0 fun v => by simp [(phi_vals v).2.2.1, LinInv.inv]
  · exact e2 0 ![0, 0, 1] 0 fun v => by simp [(phi_vals v).2.2.2.1, LinInv.inv]
  · exact e2 0 0 1 fun v => by simp [(phi_vals v).2.2.2.2.1, LinInv.inv]

/-- The moments of the derivative in the time. -/
lemma mg_TT {A : ℝ} {h D s : Vec3 → ℝ} (H : Dc A h) (HD : Pg 0 D) (Hs : Pg 0 s) (j : Fin 9) (hj : j ≤ 4) :
    mg (TT h D s) j = mg s j - ∫ v, sM v * (phi j v * v 0 * D v) := by
  have i1 := ((pg_phi j).mul (pg_ee H)).int
  have i2 := ((pg_phi j).mul Hs).int
  have i3 := (((pg_phi j).mul (pg_co 0)).mul HD).int
  have i12 : Integrable fun v => sM v * (phi j v * ee h v) + sM v * (phi j v * s v) := i1.add i2
  have h0 := ee_orth H j hj
  unfold mg at h0 ⊢
  rw [← zero_add (∫ v, sM v * (phi j v * s v)), ← h0, ← integral_add i1 i2, ← integral_sub i12 i3]
  exact integral_congr_ae (Eventually.of_forall fun v => by simp only [TT]; ring)

/-- The linear function of the moments of `D` that is the main part of a flux. -/
noncomputable def tgt (V : FluidPar) (D : Vec3 → ℝ) : Fin 4 → ℝ :=
  ![V.μ₁ * mg D 1, V.μ₂ * mg D 2, V.μ₂ * mg D 3, 5 / 2 * V.α * ((mg D 4 - 3 * mg D 0) / 3)]

lemma sq5 (a b c d e : ℝ) : ENNReal.ofReal ((a + b + c + d + e) ^ 2) ≤ 5 * (ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (b ^ 2) +
    ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (d ^ 2) + ENNReal.ofReal (e ^ 2)) := by
  have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
  rw [h5, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e), sq_nonneg (b - c), sq_nonneg (b - d),
    sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

/-- The moments of the derivative in the time are bounded by the ones of `D` and `s`, and so is `T` itself up to its orthogonal part. -/
lemma TT_nn : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : ℝ) (h D s : Vec3 → ℝ), Dc A h → Pg 0 D → Pg 0 s →
    (∀ j : Fin 9, j ≤ 4 → ENNReal.ofReal (mg (TT h D s) j ^ 2) ≤ C * (nn 0 D + nn 0 s)) ∧
    nn 0 (TT h D s) ≤ C * (nn 0 (fun v => TT h D s v - Proj (TT h D s) v) + nn 0 D + nn 0 s) := by
  obtain ⟨P, hP, hPr⟩ := nn_Proj
  set c₁ : ℝ≥0∞ := ∑ j : Fin 9, (nn 0 (fun v => sM v * phi j v) + nn 0 (fun v => sM v * (phi j v * v 0))) with hc₁
  have hc : c₁ ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.add_lt_top.mpr ⟨(pg_phi j).nn 0, ((pg_phi j).mul (pg_co 0)).nn 0⟩).ne
  have hle : ∀ j : Fin 9, nn 0 (fun v => sM v * phi j v) ≤ c₁ ∧ nn 0 (fun v => sM v * (phi j v * v 0)) ≤ c₁ := fun j => by
    have := Finset.single_le_sum (f := fun j : Fin 9 => nn 0 (fun v => sM v * phi j v) + nn 0 (fun v => sM v * (phi j v * v 0)))
      (fun _ _ => zero_le) (Finset.mem_univ j)
    exact ⟨le_self_add.trans this, le_add_self.trans this⟩
  refine ⟨2 * c₁ + 2 + 2 * (P * (5 * (2 * c₁))), ?_, fun A h D s H HD Hs => ?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hc, by norm_num⟩,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hP (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hc)))⟩
  have hm : ∀ j : Fin 9, j ≤ 4 → ENNReal.ofReal (mg (TT h D s) j ^ 2) ≤ 2 * c₁ * (nn 0 D + nn 0 s) := by
    intro j hj
    rw [mg_TT H HD Hs j hj, sub_eq_add_neg]
    refine (ofReal_add_sq _ _).trans ?_
    rw [neg_sq]
    have e1 : ENNReal.ofReal (mg s j ^ 2) ≤ c₁ * nn 0 s := by
      have := csL (measurable_sM.mul (phi_meas j)) Hs.1
      simp only [Pi.mul_apply, mul_assoc] at this
      exact this.trans (mul_le_mul_left (hle j).1 _)
    have e2 : ENNReal.ofReal ((∫ v, sM v * (phi j v * v 0 * D v)) ^ 2) ≤ c₁ * nn 0 D := by
      have := csL (φ := fun v => sM v * (phi j v * v 0)) (measurable_sM.mul ((phi_meas j).mul (measurable_coord 0))) HD.1
      simp only [mul_assoc] at this ⊢
      exact this.trans (mul_le_mul_left (by simpa only [mul_assoc] using (hle j).2) _)
    calc _ ≤ 2 * (c₁ * nn 0 s) + 2 * (c₁ * nn 0 D) := by gcongr
      _ = _ := by ring
  have hT : Pg 1 (TT h D s) := ((pg_ee H).add (Hs.up (by norm_num))).sub (by simpa using (pg_co 0).mul HD)
  refine ⟨fun j hj => (hm j hj).trans (mul_le_mul_left ?_ _), ?_⟩
  · rw [add_assoc]; exact le_self_add
  · set T := TT h D s with hTd
    have e1 := nn_add 0 (f := fun v => T v - Proj T v) (g := Proj T) (hT.1.sub (pg_Proj hT).1) (pg_Proj hT).1
    simp only [sub_add_cancel] at e1
    have e2 : ENNReal.ofReal (m5 T) ≤ 5 * (2 * c₁ * (nn 0 D + nn 0 s)) := by
      unfold m5
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      calc _ ≤ 2 * c₁ * (nn 0 D + nn 0 s) + 2 * c₁ * (nn 0 D + nn 0 s) + 2 * c₁ * (nn 0 D + nn 0 s) + 2 * c₁ * (nn 0 D + nn 0 s) +
            2 * c₁ * (nn 0 D + nn 0 s) := by
            gcongr
            · exact hm 0 (by decide)
            · exact hm 1 (by decide)
            · exact hm 2 (by decide)
            · exact hm 3 (by decide)
            · exact hm 4 (by decide)
        _ = _ := by ring
    calc nn 0 T ≤ 2 * nn 0 (fun v => T v - Proj T v) + 2 * nn 0 (Proj T) := e1
      _ ≤ 2 * nn 0 (fun v => T v - Proj T v) + 2 * (P * (5 * (2 * c₁ * (nn 0 D + nn 0 s)))) := by
          gcongr; exact (hPr 1 T hT).trans (mul_le_mul_right e2 _)
      _ ≤ (2 * c₁ + 2 + 2 * (P * (5 * (2 * c₁)))) * nn 0 (fun v => T v - Proj T v) +
          (2 * c₁ + 2 + 2 * (P * (5 * (2 * c₁)))) * (nn 0 D + nn 0 s) := by
          refine add_le_add (mul_le_mul_left ?_ _) ?_
          · exact le_add_self.trans le_self_add
          · calc _ = 2 * (P * (5 * (2 * c₁))) * (nn 0 D + nn 0 s) := by ring
              _ ≤ _ := mul_le_mul_left le_add_self _
      _ = _ := by ring

end DiffusionWaves.FB
