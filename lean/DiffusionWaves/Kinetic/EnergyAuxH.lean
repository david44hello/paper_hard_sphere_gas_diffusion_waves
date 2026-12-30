-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxG

import Mathlib.Tactic

import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# The estimates at a fixed time

The derivatives in `x` of the smooth part and of its derivative in the time, at one time, and the inequalities between their norms.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The smooth part `z 0` and the source `σ 0` at a fixed time with their derivatives in `x`, and the derivative `σ'` of the source in the
time. -/
structure Snap (C₀ S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ) : Prop where
  fam : Fam z
  hC : 1 ≤ C₀
  hS : 0 ≤ S
  f3 : ∀ j, NN 3 (z j) < ⊤
  ms : ∀ j, Pm (σ j)
  ms' : Pm σ'
  ds : ∀ j x v, HasDerivAt (fun x => σ j x v) (σ (j + 1) x v) x
  supp : ∀ j x v, C₀ ≤ ‖v‖ → σ j x v = 0
  s0 : ∀ x v, |σ 0 x v| ≤ C₀
  sq : ∀ j ≤ 4, NN 0 (σ j) ≤ ENNReal.ofReal (C₀ * S)
  sq' : NN 0 σ' ≤ ENNReal.ofReal (C₀ * S)

/-- The derivative in the time of `z j`. -/
noncomputable def Tz (z σ : ℕ → ℝ → Vec3 → ℝ) (j : ℕ) (x : ℝ) (v : Vec3) : ℝ :=
  Lop (z j x) v + Nf z j x v + σ j x v - v 0 * z (j + 1) x v

/-- The derivative in the time of `Tz z σ 0`. -/
noncomputable def Uz (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ) (x : ℝ) (v : Vec3) : ℝ :=
  Lop (Tz z σ 0 x) v + 2 * Gam (z 0 x) (Tz z σ 0 x) v + σ' x v - v 0 * Tz z σ 1 x v

/-- `∫∫ u v₁ ∂_x u dv dx = 0`. -/
lemma v_zero {u u' : ℝ → Vec3 → ℝ} (mu : Pm u) (mu' : Pm u') (du : ∀ x v, HasDerivAt (fun x => u x v) (u' x v) x) (f : NN 1 u < ⊤)
    (f' : NN 1 u' < ⊤) : ∫ y : Phase, u y.1 y.2 * (y.2 0 * u' y.1 y.2) = 0 := by
  have c0 := measurable_coord 0
  have h := x_parts (u := u) (u' := u') (w := fun x v => v 0 * u x v) (w' := fun x v => v 0 * u' x v) (Eventually.of_forall fun v x => du x v)
    (Eventually.of_forall fun v x => (du x v).const_mul (v 0)) (pmul_int mu' (mu.wt c0) f' ((NI_v u).trans_lt f))
    (pmul_int mu (mu'.wt c0) f ((NI_v u').trans_lt f')) (pmul_int mu (mu.wt c0) f ((NI_v u).trans_lt f))
  have e : ∫ y : Phase, u' y.1 y.2 * (y.2 0 * u y.1 y.2) = ∫ y : Phase, u y.1 y.2 * (y.2 0 * u' y.1 y.2) :=
    integral_congr_ae (Eventually.of_forall fun y => by ring)
  simp only at h
  linarith

/-! ### The operator of the form on functions of `(x, v)` -/

/-- The coefficients of the operator of the form. -/
noncomputable def coS (ε : ℝ) (v : Vec3) : Fin 9 → ℝ :=
  ![-(ε * pp 1 v), ε * pp 0 v - pp 5 v, -pp 6 v, -pp 7 v, -pp 8 v, pp 1 v, pp 2 v, pp 3 v, pp 4 v]

lemma Sop_lin (ε : ℝ) (m : Fin 9 → ℝ) (v : Vec3) : Sop ε m v = ∑ j, m j * (sM v * coS ε v j) := by
  have h : coS ε v 0 = -(ε * pp 1 v) ∧ coS ε v 1 = ε * pp 0 v - pp 5 v ∧ coS ε v 2 = -pp 6 v ∧ coS ε v 3 = -pp 7 v ∧ coS ε v 4 = -pp 8 v ∧
      coS ε v 5 = pp 1 v ∧ coS ε v 6 = pp 2 v ∧ coS ε v 7 = pp 3 v ∧ coS ε v 8 = pp 4 v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [sum9, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  unfold Sop
  ring

/-- The operator of the form for functions of `(x, v)`. -/
noncomputable def SX (ε : ℝ) (u : ℝ → Vec3 → ℝ) (x : ℝ) (v : Vec3) : ℝ := Sop ε (ml (u x)) v

lemma SX_meas (ε : ℝ) {u : ℝ → Vec3 → ℝ} (h : Pm u) : Pm (SX ε u) := by
  have hm : ∀ j, Measurable fun y : Phase => ml (u y.1) j := fun j => (ml_meas h j).comp measurable_fst
  have hp : ∀ j, Measurable fun y : Phase => pp j y.2 := fun j => (pg_pp j).1.comp measurable_snd
  have hs : Measurable fun y : Phase => sM y.2 := measurable_sM.comp measurable_snd
  have t := fun i j => (hm i).mul (hp j)
  unfold Pm SX Sop
  exact hs.mul (((((((t 1 0).sub (t 0 1)).const_mul ε).add ((t 5 1).sub (t 1 5))).add ((t 6 2).sub (t 2 6))).add ((t 7 3).sub (t 3 7))).add
    ((t 8 4).sub (t 4 8)))

lemma SX_nn (ε : ℝ) : ∃ C > (0 : ℝ), ∀ u : ℝ → Vec3 → ℝ, Pm u → NN 0 u < ⊤ → NN 0 (SX ε u) ≤ ENNReal.ofReal C * NN 0 u := by
  obtain ⟨C₁, hC₁, h1⟩ := Sop_le ε
  obtain ⟨C₂, hC₂, h2⟩ := ml_bd
  have p3 : Pg 3 fun v => ang v ^ 3 := ⟨measurable_ang.pow_const 3, 1, fun v => by rw [one_mul, abs_of_pos (pow_pos (ang_pos v) 3)]⟩
  have hG := p3.nn 0
  set G := (nn 0 fun v => sM v * ang v ^ 3).toReal with hGd
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  refine ⟨C₁ ^ 2 * (81 * C₂) * G + 1, by positivity, fun u hu hf => ?_⟩
  unfold NN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [NN_ae hu hf] with x hx
  set m := ml (u x) with hm
  set M := ∑ j, |m j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have b := fun j => (((h2 (u x) (hu.slice x)).1 hx) j).1
  have hM2 : M ^ 2 ≤ 81 * C₂ * (nn 0 (u x)).toReal := by
    have h3 : M ^ 2 ≤ (Finset.univ : Finset (Fin 9)).card * ∑ j, |m j| ^ 2 := sq_sum_le_card_mul_sum_sq
    have h4 : ∑ j, |m j| ^ 2 ≤ ∑ _j : Fin 9, C₂ * (nn 0 (u x)).toReal := Finset.sum_le_sum fun j _ => by rw [sq_abs]; exact b j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    rw [Finset.card_univ, Fintype.card_fin] at h3
    push_cast at h3 h4
    linarith
  have h5 : nn 0 (SX ε u x) ≤ nn 0 fun v => (C₁ * M) * (sM v * ang v ^ 3) := nn_le fun v => by
    have h6 := sM_pos v
    have h7 := ang_pos v
    rw [abs_of_nonneg (by positivity : 0 ≤ C₁ * M * (sM v * ang v ^ 3))]
    exact h1 m v
  refine h5.trans ?_
  rw [nn_smul, ← ENNReal.ofReal_toReal hG.ne, ← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have n0 : 0 ≤ (nn 0 (u x)).toReal := ENNReal.toReal_nonneg
  calc (C₁ * M) ^ 2 * G = C₁ ^ 2 * M ^ 2 * G := by ring
    _ ≤ C₁ ^ 2 * (81 * C₂ * (nn 0 (u x)).toReal) * G := by gcongr
    _ ≤ _ := by nlinarith

lemma ml_deriv {u u' : ℝ → Vec3 → ℝ} (bu : Db u) (bu' : Db u') (du : ∀ x v, HasDerivAt (fun x => u x v) (u' x v) x) (j : Fin 9) (x : ℝ) :
    HasDerivAt (fun x => ml (u x) j) (ml (u' x) j) x := by
  obtain ⟨B', h', k'⟩ := db_bd bu'
  obtain ⟨K, hK, hb⟩ := pg_bd (pg_pp j)
  have hm : ∀ {f : Vec3 → ℝ}, Measurable f → AEStronglyMeasurable (fun v => sM v * (pp j v * f v)) volume := fun hf =>
    (measurable_sM.mul ((pg_pp j).1.mul hf)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := fun x v => sM v * (pp j v * u x v))
    (F' := fun x v => sM v * (pp j v * u' x v)) (bound := fun v => K * B' * (ang v ^ 3 * sM v)) univ_mem
    (Eventually.of_forall fun x => hm (bu.pg x).1) (((pg_pp j).mul (bu.pg x)).int) (hm (bu'.pg x).1) ?_ ((sM_int 3).const_mul _) ?_).2
  · refine Eventually.of_forall fun v y _ => ?_
    have h1 := sM_pos v
    have h3 := ang_pos v
    have h4 := k' y v
    rw [pow_zero, mul_one] at h4
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM v * (K * ang v ^ 3 * B') := by gcongr; exact hb v
      _ = _ := by ring
  · exact Eventually.of_forall fun v y _ => ((du y v).const_mul (pp j v)).const_mul (sM v)

lemma SX_deriv (ε : ℝ) {u u' : ℝ → Vec3 → ℝ} (bu : Db u) (bu' : Db u') (du : ∀ x v, HasDerivAt (fun x => u x v) (u' x v) x) (x : ℝ) (v : Vec3) :
    HasDerivAt (fun x => SX ε u x v) (SX ε u' x v) x := by
  have h : HasDerivAt (fun x => ∑ j, ml (u x) j * (sM v * coS ε v j)) (∑ j, ml (u' x) j * (sM v * coS ε v j)) x :=
    HasDerivAt.fun_sum fun j _ => (ml_deriv bu bu' du j x).mul_const _
  unfold SX
  simp only [Sop_lin]
  exact h

/-! ### The functions at a fixed time -/

section Snap

variable {C₀ S : ℝ} {z σ : ℕ → ℝ → Vec3 → ℝ} {σ' : ℝ → Vec3 → ℝ} (Y : Snap C₀ S z σ σ')

include Y

lemma Snap.fs (j : ℕ) (hj : j ≤ 4) (m : ℕ) : NN m (σ j) < ⊤ :=
  (NN_supp (by linarith [Y.hC]) (Y.supp j) m).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Y.sq j hj).trans_lt ENNReal.ofReal_lt_top))

lemma Snap.fs' : NN 0 σ' < ⊤ := Y.sq'.trans_lt ENNReal.ofReal_lt_top

lemma Snap.mq (j : ℕ) : Pm fun x v => Lop (z j x) v + Nf z j x v + σ j x v := ((pm_Lop (Y.fam.mz j)).add (Y.fam.mN j)).add (Y.ms j)

lemma Snap.mT (j : ℕ) : Pm (Tz z σ j) := (Y.mq j).sub ((Y.fam.mz (j + 1)).wt (measurable_coord 0))

lemma Snap.fT (n : ℕ) (hn : n ≤ 1) (j : ℕ) (hj : j ≤ 4) : NN n (Tz z σ j) < ⊤ := by
  have f : ∀ i, NN (n + 2) (z i) < ⊤ := fun i => (NN_mono (by omega) _).trans_lt (Y.f3 i)
  have mL := pm_Lop (Y.fam.mz j)
  have a1 := NN_add_lt mL (Y.fam.mN j) (NN_Lop_lt hn (Y.fam.mz j) (f j)) (Y.fam.fN j hn fun i _ => f i)
  exact NN_sub_lt (Y.mq j) ((Y.fam.mz (j + 1)).wt (measurable_coord 0)) (NN_add_lt (mL.add (Y.fam.mN j)) (Y.ms j) a1 (Y.fs j hj n))
    ((NN_v n _).trans_lt (f (j + 1)))

lemma Snap.gT (x : ℝ) : Pg 1 (Tz z σ 0 x) := by
  have g := fun j => (Y.fam.bz j).pg x
  have h1 : Pg 1 (Lop (z 0 x)) := by simpa using pg_Lop (g 0)
  have h2 : Pg 0 (σ 0 x) := ⟨(Y.ms 0).slice x, C₀, fun v => by simpa using Y.s0 x v⟩
  exact ((h1.add (Y.fam.gN 0 x)).add (h2.up (by norm_num))).sub (by simpa using (pg_co 0).mul (g 1))

lemma Snap.dT (j : ℕ) (hj : j ≤ 2) (x : ℝ) (v : Vec3) : HasDerivAt (fun x => Tz z σ j x v) (Tz z σ (j + 1) x v) x :=
  (((Lop_deriv (Y.fam.bz j) (Y.fam.bz (j + 1)) (Y.fam.dz j) x v).add (Y.fam.dN j hj x v)).add (Y.ds j x v)).sub ((Y.fam.dz (j + 1) x v).const_mul (v 0))

/-- The square of the moments of the right side without transport. -/
lemma Snap.iq (j : ℕ) (hj : j ≤ 4) : (∀ᵐ x, Ax fun v => Lop (z j x) v + Nf z j x v + σ j x v) ∧
    Integrable fun x => ∑ i, ml (fun v => Lop (z j x) v + Nf z j x v + σ j x v) i ^ 2 := by
  have mL := pm_Lop (Y.fam.mz j)
  have f0 : NN 0 (fun x v => Lop (z j x) v + Nf z j x v + σ j x v) < ⊤ :=
    NN_add_lt (mL.add (Y.fam.mN j)) (Y.ms j) (NN_add_lt mL (Y.fam.mN j) (NN_Lop_lt (by norm_num) (Y.fam.mz j) (Y.fam.f2 j))
      (Y.fam.fN j (by norm_num) fun i _ => Y.fam.f2 i)) (Y.fs j hj 0)
  constructor
  · filter_upwards [NN_ae (Y.mq j) f0] with x hx
    exact ax_nn ((Y.mq j).slice x) hx
  · obtain ⟨C, -, h, -⟩ := ml_sq_int
    exact integrable_finsetSum _ fun i _ => (h _ (Y.mq j) f0 i).1

end Snap

/-- **The part without fluid** for the derivatives in `x`. -/
theorem snapM (H : CitedInputs) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (C₀ S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' →
    ∀ A > (0 : ℝ), (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) → ∀ j, 1 ≤ j → j ≤ 3 →
      2 * ∫ y : Phase, z j y.1 y.2 * Tz z σ j y.1 y.2 ≤ -(c * (NN 1 (pr (z j))).toReal) + C * A ^ 2 * (NN 1 (z j)).toReal +
        2 * ∫ y : Phase, z j y.1 y.2 * σ j y.1 y.2 := by
  obtain ⟨c, hc, C, hC, h⟩ := micro_x H
  obtain ⟨D, hD, h'⟩ := NI_Nf
  refine ⟨c, hc, C * D, by positivity, fun C₀ S z σ σ' Y A hA hz j h1 h3 => ?_⟩
  have Z := Y.fam
  have b := h' z Z A hA hz j h1 h3
  have fN : NI (Nf z j) < ⊤ := b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Z.f1 j))
  have k := (h 0 1 (z j) (Nf z j) (σ j) (z (j + 1)) (Tz z σ j) (Z.mz j) (Z.mN j) (Y.ms j) (Z.mz (j + 1)) (Z.bz j).pg (Z.gN j) (Z.oN j) (Z.f1 j) fN
    (Y.fs j (by omega) 0) (Z.f1 (j + 1)) (v_zero (Z.mz j) (Z.mz (j + 1)) (Z.dz j) (Z.f1 j) (Z.f1 (j + 1))) fun x v => rfl).2
  have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Z.f1 j).ne) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at b2
  have b3 := mul_le_mul_of_nonneg_left b2 hC.le
  have e : C * D * A ^ 2 * (NN 1 (z j)).toReal = C * (D * A ^ 2 * (NN 1 (z j)).toReal) := by ring
  rw [e]
  linarith

/-- The part without fluid for the derivative in the time. -/
theorem snapT (H : CitedInputs) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (C₀ S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' →
    ∀ A > (0 : ℝ), (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) →
      2 * ∫ y : Phase, Tz z σ 0 y.1 y.2 * Uz z σ σ' y.1 y.2 ≤ -(c * (NN 1 (pr (Tz z σ 0))).toReal) + C * A ^ 2 * (NN 1 (Tz z σ 0)).toReal +
        2 * ∫ y : Phase, Tz z σ 0 y.1 y.2 * σ' y.1 y.2 := by
  obtain ⟨c, hc, C, hC, h⟩ := micro_x H
  obtain ⟨D, hD, h'⟩ := NI_Gam_small
  refine ⟨c, hc, C * (4 * D), by positivity, fun C₀ S z σ σ' Y A hA hz => ?_⟩
  have Z := Y.fam
  have f1 := Y.fT 1 le_rfl 0 (by norm_num)
  have b0 := h' A (z 0) (Tz z σ 0) (Z.mz 0) (Y.mT 0) hz
  have b : NI (fun x v => 2 * Gam (z 0 x) (Tz z σ 0 x) v) ≤ ENNReal.ofReal (4 * D * A ^ 2) * NN 1 (Tz z σ 0) := by
    rw [NI_smul]
    refine (mul_le_mul_right b0 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have fN := b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f1)
  have g := fun x => pg_Gam ((Z.bz 0).pg x) (Y.gT x)
  have k := (h 1 (0 + 1 + 1) (Tz z σ 0) (fun x v => 2 * Gam (z 0 x) (Tz z σ 0 x) v) σ' (Tz z σ 1) (Uz z σ σ') (Y.mT 0) ((pm_Gam (Z.mz 0) (Y.mT 0)).smul 2)
    Y.ms' (Y.mT 1) Y.gT (fun x => (g x).smul 2) (fun x j hj => by rw [mg_smul, mg_Gam ((Z.bz 0).pg x) (Y.gT x) j hj, mul_zero]) f1 fN Y.fs'
    (Y.fT 1 le_rfl 1 (by norm_num)) (v_zero (Y.mT 0) (Y.mT 1) (Y.dT 0 (by norm_num)) f1 (Y.fT 1 le_rfl 1 (by norm_num))) fun x v => rfl).2
  have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f1.ne) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at b2
  have b3 := mul_le_mul_of_nonneg_left b2 hC.le
  have e : C * (4 * D) * A ^ 2 * (NN 1 (Tz z σ 0)).toReal = C * (4 * D * A ^ 2 * (NN 1 (Tz z σ 0)).toReal) := by ring
  rw [e]
  linarith

/-- **The part in the null space.** -/
theorem snapK : ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (C₀ S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' →
    ∀ j ≤ 2, Integrable (fun y : Phase => SX ε (Tz z σ j) y.1 y.2 * z (j + 1) y.1 y.2) volume ∧
      Integrable (fun y : Phase => SX ε (z j) y.1 y.2 * Tz z σ (j + 1) y.1 y.2) volume ∧
      (∫ y : Phase, SX ε (Tz z σ j) y.1 y.2 * z (j + 1) y.1 y.2) + (∫ y : Phase, SX ε (z j) y.1 y.2 * Tz z σ (j + 1) y.1 y.2) ≤
        -(c * F5 (z (j + 1))) + C * ((NN 1 (pr (z (j + 1)))).toReal + ∫ x, ∑ i, ml (fun v => Lop (z j x) v + Nf z j x v + σ j x v) i ^ 2) := by
  obtain ⟨ε, hε, c, hc, C, hC, h⟩ := macro_x
  obtain ⟨D, hD, hS⟩ := SX_nn ε
  refine ⟨ε, hε, 2 * c, by positivity, 2 * C, by positivity, fun C₀ S z σ σ' Y j hj => ?_⟩
  have Z := Y.fam
  have ft : ∀ i ≤ 4, NN 0 (Tz z σ i) < ⊤ := Y.fT 0 (by norm_num)
  have mS := fun {u : ℝ → Vec3 → ℝ} (hu : Pm u) => SX_meas ε hu
  have fS : ∀ {u : ℝ → Vec3 → ℝ}, Pm u → NN 0 u < ⊤ → NN 0 (SX ε u) < ⊤ := fun hu hf =>
    (hS _ hu hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have i1 := pmul_int0 (mS (Y.mT j)) (Z.mz (j + 1)) (fS (Y.mT j) (ft j (by omega))) (Z.f0 (j + 1))
  have i2 := pmul_int0 (mS (Z.mz j)) (Y.mT (j + 1)) (fS (Z.mz j) (Z.f0 j)) (ft (j + 1) (by omega))
  have i3 := pmul_int0 (mS (Z.mz (j + 1))) (Y.mT j) (fS (Z.mz (j + 1)) (Z.f0 (j + 1))) (ft j (by omega))
  have i4 := pmul_int0 (mS (Z.mz j)) (Y.mT j) (fS (Z.mz j) (Z.f0 j)) (ft j (by omega))
  refine ⟨i1, i2, ?_⟩
  obtain ⟨j1, e1⟩ := phase_fub i1
  obtain ⟨j3, e3⟩ := phase_fub i3
  have b1 : ∀ x, ∫ v, SX ε (Tz z σ j) x v * z (j + 1) x v = BB ε (ml (Tz z σ j x)) (ml (z (j + 1) x)) := fun x =>
    Sop_int ε _ (pg_ax ((Z.bz (j + 1)).pg x))
  have b3 : ∀ᵐ x, ∫ v, SX ε (z (j + 1)) x v * Tz z σ j x v = -BB ε (ml (Tz z σ j x)) (ml (z (j + 1) x)) := by
    filter_upwards [NN_ae (Y.mT j) (ft j (by omega))] with x hx
    have := Sop_int ε (ml (z (j + 1) x)) (ax_nn ((Y.mT j).slice x) hx)
    rw [BB_skew] at this
    exact this
  have p := x_parts (u := SX ε (z j)) (u' := SX ε (z (j + 1))) (w := Tz z σ j) (w' := Tz z σ (j + 1))
    (Eventually.of_forall fun v x => SX_deriv ε (Z.bz j) (Z.bz (j + 1)) (Z.dz j) x v) (Eventually.of_forall fun v x => Y.dT j hj x v) i3 i2 i4
  have e4 : ∫ y : Phase, SX ε (z (j + 1)) y.1 y.2 * Tz z σ j y.1 y.2 = -∫ x, BB ε (ml (Tz z σ j x)) (ml (z (j + 1) x)) := by
    rw [e3, integral_congr_ae b3, integral_neg]
  have e5 : ∫ y : Phase, SX ε (Tz z σ j) y.1 y.2 * z (j + 1) y.1 y.2 = ∫ x, BB ε (ml (Tz z σ j x)) (ml (z (j + 1) x)) := by
    rw [e1]; exact integral_congr_ae (Eventually.of_forall b1)
  have iB : Integrable fun x => BB ε (ml (Tz z σ j x)) (ml (z (j + 1) x)) := j1.congr (Eventually.of_forall b1)
  obtain ⟨aq, iq⟩ := Y.iq j (by omega)
  have k := h 0 (z (j + 1)) (fun x v => Lop (z j x) v + Nf z j x v + σ j x v) (Tz z σ j) (Z.mz (j + 1)) (Z.bz (j + 1)).pg aq (Z.f1 (j + 1)) iq
    (fun x v => rfl) iB
  have e6 : ∫ y : Phase, SX ε (z j) y.1 y.2 * Tz z σ (j + 1) y.1 y.2 = ∫ x, BB ε (ml (Tz z σ j x)) (ml (z (j + 1) x)) := by
    rw [e4] at p; linarith
  rw [e5, e6]
  linarith

/-- The moments of the right side for `j = 1, 2`. -/
theorem snapQ : ∃ C > (0 : ℝ), ∀ (C₀ S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' →
    (∀ A > (0 : ℝ), (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) → ∀ j, 1 ≤ j → j ≤ 3 →
      ∫ x, ∑ i, ml (fun v => Lop (z j x) v + Nf z j x v + σ j x v) i ^ 2 ≤
        C * ((NN 1 (pr (z j))).toReal + A ^ 2 * (NN 1 (z j)).toReal + C₀ * S)) ∧
    ∫ x, ∑ i, ml (fun v => Lop (z 0 x) v + Nf z 0 x v + σ 0 x v) i ^ 2 ≤
      2 * (∫ x, ∑ i, ml (ee (z 0 x)) i ^ 2) + C * (C₀ * S) := by
  obtain ⟨C₁, hC₁, h0, h1⟩ := ml_sq_int
  obtain ⟨D, hD, hN⟩ := NI_Nf
  obtain ⟨L, hL, hLop⟩ := NI_Lop
  have sum3 : ∀ {f g : ℝ → Vec3 → ℝ}, Pm f → Pm g → NN 0 f < ⊤ → NN 0 g < ⊤ →
      ∫ x, ∑ i, ml (fun v => f x v + g x v) i ^ 2 ≤ 2 * (∫ x, ∑ i, ml (f x) i ^ 2) + 2 * ∫ x, ∑ i, ml (g x) i ^ 2 := by
    intro f g mf mg ff fg
    have i1 := integrable_finsetSum (Finset.univ : Finset (Fin 9)) fun i _ => (h0 f mf ff i).1
    have i2 := integrable_finsetSum (Finset.univ : Finset (Fin 9)) fun i _ => (h0 g mg fg i).1
    have i3 := integrable_finsetSum (Finset.univ : Finset (Fin 9)) fun i _ => (h0 _ (mf.add mg) (NN_add_lt mf mg ff fg) i).1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_ae i3 ((i1.const_mul 2).add (i2.const_mul 2)) ?_
    filter_upwards [NN_ae mf ff, NN_ae mg fg] with x hx hx'
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ml_add (ax_nn (mf.slice x) hx) (ax_nn (mg.slice x) hx')]
    nlinarith [sq_nonneg (ml (f x) i - ml (g x) i)]
  have s0 : ∀ u : ℝ → Vec3 → ℝ, Pm u → NN 0 u < ⊤ → ∫ x, ∑ i, ml (u x) i ^ 2 ≤ 9 * (C₁ * (NN 0 u).toReal) := by
    intro u mu fu
    rw [integral_finsetSum _ fun i _ => (h0 u mu fu i).1]
    refine (Finset.sum_le_sum fun i _ => (h0 u mu fu i).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have s1 : ∀ u : ℝ → Vec3 → ℝ, Pm u → NI u < ⊤ → ∫ x, ∑ i, ml (u x) i ^ 2 ≤ 9 * (C₁ * (NI u).toReal) := by
    intro u mu fu
    rw [integral_finsetSum _ fun i _ => (h1 u mu fu i).1]
    refine (Finset.sum_le_sum fun i _ => (h1 u mu fu i).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  obtain ⟨Cs, hCs, hsp⟩ := NN_split
  refine ⟨36 * C₁ * L + 36 * C₁ * D + 18 * C₁, by positivity, fun C₀ S z σ σ' Y => ?_⟩
  have Z := Y.fam
  have hCS : 0 ≤ C₀ * S := mul_nonneg (by linarith [Y.hC]) Y.hS
  have eσ : ∀ j ≤ 4, ∫ x, ∑ i, ml (σ j x) i ^ 2 ≤ 9 * (C₁ * (C₀ * S)) := fun j hj => by
    refine (s0 (σ j) (Y.ms j) (Y.fs j hj 0)).trans ?_
    have := ENNReal.toReal_le_of_le_ofReal hCS (Y.sq j hj)
    gcongr
  have mL := fun j => pm_Lop (Z.mz j)
  have fL : ∀ j, NN 0 (fun x => Lop (z j x)) < ⊤ := fun j => NN_Lop_lt (by norm_num) (Z.mz j) (Z.f2 j)
  have fN : ∀ j, NN 0 (Nf z j) < ⊤ := fun j => Z.fN j (by norm_num) fun i _ => Z.f2 i
  constructor
  · intro A hA hz j h1' h3
    have t1 := sum3 ((mL j).add (Z.mN j)) (Y.ms j) (NN_add_lt (mL j) (Z.mN j) (fL j) (fN j)) (Y.fs j (by omega) 0)
    have t2 := sum3 (mL j) (Z.mN j) (fL j) (fN j)
    obtain ⟨fr, -, -⟩ := hsp 0 (z j) (Z.mz j) (Z.bz j).pg (Z.f1 j)
    have b1 := hLop 0 (z j) (Z.bz j).pg
    have b2 := hN z Z A hA hz j h1' h3
    have t3 := s1 _ (mL j) (b1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fr))
    have t4 := s1 _ (Z.mN j) (b2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Z.f1 j)))
    have b3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fr.ne) b1
    have b4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Z.f1 j).ne) b2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at b3 b4
    have t5 := eσ j (by omega)
    set R := (NN 1 (pr (z j))).toReal
    set E := (NN 1 (z j)).toReal
    have R0 : 0 ≤ R := ENNReal.toReal_nonneg
    have E0 : 0 ≤ E := ENNReal.toReal_nonneg
    have c3 := mul_le_mul_of_nonneg_left b3 hC₁.le
    have c4 := mul_le_mul_of_nonneg_left b4 hC₁.le
    have e : (36 * C₁ * L + 36 * C₁ * D + 18 * C₁) * (R + A ^ 2 * E + C₀ * S) = 36 * (C₁ * (L * R)) + 36 * (C₁ * (D * A ^ 2 * E)) + 18 * (C₁ * (C₀ * S)) +
        (36 * C₁ * D + 18 * C₁) * R + (36 * C₁ * L + 18 * C₁) * (A ^ 2 * E) + (36 * C₁ * L + 36 * C₁ * D) * (C₀ * S) := by ring
    have n1 : 0 ≤ (36 * C₁ * D + 18 * C₁) * R := by positivity
    have n2 : 0 ≤ (36 * C₁ * L + 18 * C₁) * (A ^ 2 * E) := by positivity
    have n3 : 0 ≤ (36 * C₁ * L + 36 * C₁ * D) * (C₀ * S) := by positivity
    rw [e]
    linarith
  · have t1 := sum3 ((mL 0).add (Z.mN 0)) (Y.ms 0) (NN_add_lt (mL 0) (Z.mN 0) (fL 0) (fN 0)) (Y.fs 0 (by omega) 0)
    have t5 := eσ 0 (by omega)
    have e : (36 * C₁ * L + 36 * C₁ * D + 18 * C₁) * (C₀ * S) = 18 * (C₁ * (C₀ * S)) + (36 * C₁ * L + 36 * C₁ * D) * (C₀ * S) := by ring
    have n3 : 0 ≤ (36 * C₁ * L + 36 * C₁ * D) * (C₀ * S) := by positivity
    rw [e]
    have e2 : (∫ x, ∑ i, ml (fun v => Lop (z 0 x) v + Nf z 0 x v) i ^ 2) = ∫ x, ∑ i, ml (ee (z 0 x)) i ^ 2 := rfl
    rw [e2] at t1
    linarith

end DiffusionWaves.FB.EN
