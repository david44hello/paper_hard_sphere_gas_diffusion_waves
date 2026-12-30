-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxM

public import DiffusionWaves.Kinetic.FluidBoundsAuxZB

import Mathlib.Tactic

@[expose] public section

/-!
# The errors of the fluid and the fluxes

In the mass coordinate the errors of the fluid are the fluxes minus their main parts, up to products of the conserved moments with first derivatives.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-! ### A calculus of bounds -/

/-- `K` is bounded by the weight `w`. -/
def Bq (w K : MomT → ℝ → ℝ) : Prop := ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w o x

lemma Bq.add {w K L : MomT → ℝ → ℝ} (h : Bq w K) (h' : Bq w L) : Bq w fun o x => K o x + L o x := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, by positivity, fun o x => (abs_add_le _ _).trans (by linarith [h o x, h' o x])⟩

lemma Bq.smul {w K : MomT → ℝ → ℝ} (h : Bq w K) (c : ℝ) : Bq w fun o x => c * K o x := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨|c| * A, by positivity, fun o x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h o x) (abs_nonneg c)

lemma Bq.sub {w K L : MomT → ℝ → ℝ} (h : Bq w K) (h' : Bq w L) : Bq w fun o x => K o x - L o x := by
  obtain ⟨A, hA, h⟩ := h.add (h'.smul (-1))
  refine ⟨A, hA, fun o x => ?_⟩
  have h1 : |K o x + -1 * L o x| ≤ A * w o x := h o x
  rwa [show K o x + -1 * L o x = K o x - L o x by ring] at h1

lemma Bq.mul {w v K L : MomT → ℝ → ℝ} (h : Bq w K) (h' : Bq v L) : Bq (fun o x => w o x * v o x) fun o x => K o x * L o x := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  refine ⟨A * B, by positivity, fun o x => ?_⟩
  rw [abs_mul]
  calc _ ≤ (A * w o x) * (B * v o x) := mul_le_mul (h o x) (h' o x) (abs_nonneg _) ((abs_nonneg _).trans (h o x))
    _ = _ := by ring

lemma Bq.congr {w v K L : MomT → ℝ → ℝ} (h : Bq w K) (e : ∀ o x, L o x = K o x) (e' : ∀ o x, w o x = v o x) : Bq v L := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun o x => by rw [e, ← e']; exact h o x⟩

lemma Bq.mul1 {w K L : MomT → ℝ → ℝ} (h : Bq (fun _ _ => 1) K) (h' : Bq w L) : Bq w fun o x => K o x * L o x :=
  (h.mul h').congr (fun _ _ => rfl) fun o x => one_mul _

lemma Bq.up {w v K : MomT → ℝ → ℝ} (h : Bq w K) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ o x, w o x ≤ c * v o x) : Bq v K := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A * c, by positivity, fun o x => (h o x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw o x) hA)⟩

/-! ### The conserved moments -/

/-- The size of the conserved moments. -/
noncomputable def s5 (o : MomT) (x : ℝ) : ℝ := |o.m 0 x| + |o.m 1 x| + |o.m 2 x| + |o.m 3 x| + |o.m 4 x|

lemma s5_nonneg (o : MomT) (x : ℝ) : 0 ≤ s5 o x := by unfold s5; positivity

lemma s5_le (o : MomT) (x : ℝ) : s5 o x ≤ 1 := by
  have h := fun k => (o.le k x).trans o.η1
  unfold s5; linarith [h 0, h 1, h 2, h 3, h 4]

lemma bq_m (k : Fin 9) (hk : k ≤ 4) : Bq s5 fun o x => o.m k x := by
  refine ⟨1, zero_le_one, fun o x => ?_⟩
  rw [one_mul]
  unfold s5
  have h0 := abs_nonneg (o.m 0 x)
  have h1 := abs_nonneg (o.m 1 x)
  have h2 := abs_nonneg (o.m 2 x)
  have h3 := abs_nonneg (o.m 3 x)
  have h4 := abs_nonneg (o.m 4 x)
  rcases five k hk with h | h | h | h | h <;> rw [h] <;> linarith

lemma bq_d (k : Fin 9) : Bq (fun o x => o.s 1 x) fun o x => deriv (o.m k) x :=
  ⟨1, zero_le_one, fun o x => by rw [one_mul]; simpa using o.le_s 1 k x⟩

lemma bq_one {K : MomT → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ o x, |K o x| ≤ c) : Bq (fun _ _ => 1) K :=
  ⟨c, hc, fun o x => by rw [mul_one]; exact h o x⟩

noncomputable def ri (o : MomT) (x : ℝ) : ℝ := (rhx (mt o) 0 x)⁻¹

noncomputable def ti (o : MomT) (x : ℝ) : ℝ := (thx (mt o) 0 x)⁻¹

lemma inv_two {r : ℝ} (h : 1 / 2 ≤ r) : |r⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr (by linarith))]
  simpa using inv_anti₀ (by norm_num) h

lemma bq_ri : Bq (fun _ _ => 1) ri := bq_one two_pos.le fun o x => inv_two (rhx_lo o x).1

lemma bq_ti : Bq (fun _ _ => 1) ti := bq_one two_pos.le fun o x => inv_two (thx_lo o x).1

lemma ri_mul (o : MomT) (x : ℝ) : ri o x * (1 + o.m 0 x) = 1 := by
  have h := (rhx_lo o x).1
  exact inv_mul_cancel₀ (show rhx (mt o) 0 x ≠ 0 by linarith)

lemma ti_mul (o : MomT) (x : ℝ) : ti o x * thx (mt o) 0 x = 1 := by
  have h := (thx_lo o x).1
  exact inv_mul_cancel₀ (by linarith)

/-- `ρ⁻¹ - 1` is small. -/
lemma bq_ri1 : Bq s5 fun o x => ri o x - 1 :=
  ((bq_ri.mul1 (bq_m 0 (by decide))).smul (-1)).congr (fun o x => by linear_combination ri_mul o x) fun _ _ => rfl

lemma ux_ri (o : MomT) (x : ℝ) : ux (mt o) 0 0 x = ri o x * o.m 1 x ∧ ux (mt o) 1 0 x = ri o x * o.m 2 x ∧ ux (mt o) 2 0 x = ri o x * o.m 3 x :=
  ⟨rfl, rfl, rfl⟩

lemma bq_u (i : Fin 3) : Bq s5 fun o x => ux (mt o) i 0 x := by
  fin_cases i
  · exact bq_ri.mul1 (bq_m 1 (by decide))
  · exact bq_ri.mul1 (bq_m 2 (by decide))
  · exact bq_ri.mul1 (bq_m 3 (by decide))

lemma bq_u1 (i : Fin 3) : Bq (fun _ _ => 1) fun o x => ux (mt o) i 0 x :=
  (bq_u i).up zero_le_one fun o x => by linarith [s5_le o x]

lemma bq_nU : Bq s5 fun o x => nU (ux (mt o)) 0 x :=
  ((bq_u1 0).mul1 (bq_u 0)).add (((bq_u1 1).mul1 (bq_u 1)).add ((bq_u1 2).mul1 (bq_u 2)))

lemma bq_th1 : Bq s5 fun o x => thx (mt o) 0 x - 1 :=
  ((((bq_ri1.smul 3).add (bq_ri.mul1 (bq_m 4 (by decide)))).sub bq_nU).smul (1 / 3)).congr (fun o x => by
    unfold thx
    change 1 / 3 * (ri o x * (3 + o.m 4 x) - nU (ux (mt o)) 0 x) - 1 = _
    ring) fun _ _ => rfl

lemma bq_ti1 : Bq s5 fun o x => ti o x - 1 :=
  ((bq_ti.mul1 bq_th1).smul (-1)).congr (fun o x => by linear_combination ti_mul o x) fun _ _ => rfl

/-! ### The first derivatives -/

lemma md (o : MomT) (k : Fin 9) (x : ℝ) : HasDerivAt (o.m k) (deriv (o.m k) x) x := ((o.smooth k).differentiable (by simp) x).hasDerivAt

lemma ri_d (o : MomT) (x : ℝ) : HasDerivAt (ri o) (-(ri o x ^ 2 * deriv (o.m 0) x)) x := by
  have h := (rhx_lo o x).1
  have h1 : HasDerivAt (fun x => rhx (mt o) 0 x) (deriv (o.m 0) x) x := (md o 0 x).const_add 1
  have h2 := h1.inv (show rhx (mt o) 0 x ≠ 0 by linarith)
  refine h2.congr_deriv ?_
  unfold ri
  rw [div_eq_mul_inv, inv_pow]; ring

noncomputable def ud (o : MomT) (k : Fin 9) (x : ℝ) : ℝ := -(ri o x ^ 2 * deriv (o.m 0) x) * o.m k x + ri o x * deriv (o.m k) x

lemma u_d (o : MomT) (x : ℝ) : HasDerivAt (fun x => ux (mt o) 0 0 x) (ud o 1 x) x ∧ HasDerivAt (fun x => ux (mt o) 1 0 x) (ud o 2 x) x ∧
    HasDerivAt (fun x => ux (mt o) 2 0 x) (ud o 3 x) x :=
  ⟨(ri_d o x).mul (md o 1 x), (ri_d o x).mul (md o 2 x), (ri_d o x).mul (md o 3 x)⟩

lemma bq_ri2 : Bq (fun _ _ => 1) fun o x => ri o x ^ 2 := (bq_ri.mul1 bq_ri).congr (fun o x => by ring) fun _ _ => rfl

/-- The derivative of a velocity is the derivative of its moment, up to a product. -/
lemma bq_ud (k : Fin 9) (hk : k ≤ 4) : Bq (fun o x => s5 o x * o.s 1 x) fun o x => ud o k x - deriv (o.m k) x :=
  (((bq_ri2.mul1 (bq_m k hk)).mul (bq_d 0)).smul (-1)).add (bq_ri1.mul (bq_d k)) |>.congr (fun o x => by unfold ud; ring) fun _ _ => rfl

lemma s1_nonneg (o : MomT) (x : ℝ) : 0 ≤ o.s 1 x := o.s_nonneg 1 x

lemma up1 {K : MomT → ℝ → ℝ} (h : Bq (fun o x => s5 o x * o.s 1 x) K) : Bq (fun o x => o.s 1 x) K :=
  h.up zero_le_one fun o x => by rw [one_mul]; exact mul_le_of_le_one_left (s1_nonneg o x) (s5_le o x)

lemma bq_ud1 (k : Fin 9) (hk : k ≤ 4) : Bq (fun o x => o.s 1 x) fun o x => ud o k x :=
  ((up1 (bq_ud k hk)).add (bq_d k)).congr (fun o x => by ring) fun _ _ => rfl

noncomputable def thd (o : MomT) (x : ℝ) : ℝ :=
  1 / 3 * (-(ri o x ^ 2 * deriv (o.m 0) x) * (3 + o.m 4 x) + ri o x * deriv (o.m 4) x -
    2 * (ux (mt o) 0 0 x * ud o 1 x + (ux (mt o) 1 0 x * ud o 2 x + ux (mt o) 2 0 x * ud o 3 x)))

lemma th_d (o : MomT) (x : ℝ) : HasDerivAt (fun x => thx (mt o) 0 x) (thd o x) x := by
  obtain ⟨u0, u1, u2⟩ := u_d o x
  have h1 := (((ri_d o x).mul ((md o 4 x).const_add 3)).sub ((u0.mul u0).add ((u1.mul u1).add (u2.mul u2)))).const_mul (1 / 3)
  refine h1.congr_deriv ?_
  unfold thd; ring

lemma bq_thd : Bq (fun o x => s5 o x * o.s 1 x) fun o x => thd o x - (deriv (o.m 4) x - 3 * deriv (o.m 0) x) / 3 := by
  have r2 : Bq s5 fun o x => ri o x ^ 2 - 1 :=
    ((bq_ri.add (bq_one zero_le_one fun _ _ => by rw [abs_one])).mul1 bq_ri1).congr (fun o x => by ring) fun _ _ => rfl
  have a1 := (r2.mul (bq_d 0)).smul (-1)
  have a2 := ((bq_ri2.mul1 (bq_m 4 (by decide))).mul (bq_d 0)).smul (-(1 / 3))
  have a3 := (bq_ri1.mul (bq_d 4)).smul (1 / 3)
  have a4 := (((bq_u 0).mul (bq_ud1 1 (by decide))).add (((bq_u 1).mul (bq_ud1 2 (by decide))).add ((bq_u 2).mul (bq_ud1 3 (by decide))))).smul (-(2 / 3))
  exact ((a1.add a2).add (a3.add a4)).congr (fun o x => by unfold thd; ring) fun _ _ => rfl

/-! ### The errors -/

/-- The main part of a flux. -/
noncomputable def tg (V : FluidPar) (i : Fin 4) (o : MomT) (x : ℝ) : ℝ :=
  (vc V i).2.2.1 * deriv (o.m (vc V i).1) x + (vc V i).2.2.2 * deriv (o.m (vc V i).2.1) x

lemma tg_bd (V : FluidPar) (i : Fin 4) : Bq (fun o x => o.s 1 x) (tg V i) := ((bq_d _).smul _).add ((bq_d _).smul _)

/-- The derivatives in the errors. -/
lemma Do_KS (o : MomT) (x : ℝ) : Do KS o x + ri o x * (ti o x * Do Kp o x) = 5 / 2 * (ri o x * (ti o x * thd o x)) := by
  have hr := (rhx_lo o x).1
  have ht := (thx_lo o x).1
  have hr0 : rhx (mt o) 0 x ≠ 0 := by linarith
  have ht0 : thx (mt o) 0 x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x => rhx (mt o) 0 x) (deriv (o.m 0) x) x := (md o 0 x).const_add 1
  have h2 := th_d o x
  have d1 : deriv (KS o) x = 3 / 2 * (thd o x / thx (mt o) 0 x) - deriv (o.m 0) x / rhx (mt o) 0 x :=
    (((h2.log ht0).const_mul (3 / 2)).sub (h1.log hr0)).deriv
  have d2 : deriv (Kp o) x = deriv (o.m 0) x * thx (mt o) 0 x + rhx (mt o) 0 x * thd o x := ((h1.mul h2).sub_const 1).deriv
  unfold Do
  rw [d1, d2]
  unfold ri ti
  field_simp
  ring

/-- The error of the fluid is the flux minus its main part, up to products. -/
lemma KR_main (V : FluidPar) (i : Fin 4) : Bq (fun o x => s5 o x * (o.s 1 x + |Phx (mt o) i 0 x|)) fun o x =>
    KR V i o x - (Phx (mt o) i 0 x - tg V i o x) := by
  have up2 : ∀ {K : MomT → ℝ → ℝ}, Bq (fun o x => s5 o x * o.s 1 x) K → Bq (fun o x => s5 o x * (o.s 1 x + |Phx (mt o) i 0 x|)) K := fun h =>
    h.up zero_le_one fun o x => by
      rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Phx (mt o) i 0 x)]) (s5_nonneg o x)
  have mom : ∀ (c : ℝ) (k : Fin 9), k ≤ 4 → Bq (fun o x => s5 o x * o.s 1 x) fun o x => c * deriv (o.m k) x - c * (ri o x * ud o k x) := fun c k hk =>
    (((bq_ri1.mul (bq_ud1 k hk)).add (bq_ud k hk)).smul (-c)).congr (fun o x => by ring) fun _ _ => rfl
  fin_cases i
  · refine up2 ((mom V.μ₁ 1 (by decide)).congr (fun o x => ?_) fun _ _ => rfl)
    change Phx (mt o) 0 0 x - V.μ₁ * Do (Ku 0) o x - (Phx (mt o) 0 0 x - tg V 0 o x) = _
    have : Do (Ku 0) o x = ri o x * ud o 1 x := by unfold Do; rw [show deriv (Ku 0 o) x = ud o 1 x from (u_d o x).1.deriv]; rfl
    rw [this]; simp only [tg, vc, Matrix.cons_val_zero]; ring
  · refine up2 ((mom V.μ₂ 2 (by decide)).congr (fun o x => ?_) fun _ _ => rfl)
    change Phx (mt o) 1 0 x - V.μ₂ * Do (Ku 1) o x - (Phx (mt o) 1 0 x - tg V 1 o x) = _
    have : Do (Ku 1) o x = ri o x * ud o 2 x := by unfold Do; rw [show deriv (Ku 1 o) x = ud o 2 x from (u_d o x).2.1.deriv]; rfl
    rw [this]; simp only [tg, vc, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · refine up2 ((mom V.μ₂ 3 (by decide)).congr (fun o x => ?_) fun _ _ => rfl)
    change Phx (mt o) 2 0 x - V.μ₂ * Do (Ku 2) o x - (Phx (mt o) 2 0 x - tg V 2 o x) = _
    have : Do (Ku 2) o x = ri o x * ud o 3 x := by unfold Do; rw [show deriv (Ku 2 o) x = ud o 3 x from (u_d o x).2.2.deriv]; rfl
    rw [this]; simp only [tg, vc, Matrix.cons_val]; ring
  · have r1 : Bq s5 fun o x => ri o x * ti o x - 1 := ((bq_ti.mul1 bq_ri1).add bq_ti1).congr (fun o x => by ring) fun _ _ => rfl
    have q1 : Bq (fun o x => s5 o x * o.s 1 x) fun o x => ri o x * (ti o x * thd o x) - (deriv (o.m 4) x - 3 * deriv (o.m 0) x) / 3 :=
      ((bq_ri.mul1 (bq_ti.mul1 bq_thd)).add ((r1.mul ((bq_d 4).sub ((bq_d 0).smul 3))).smul (1 / 3))).congr (fun o x => by ring) fun _ _ => rfl
    have q2 : Bq (fun o x => s5 o x * (o.s 1 x + |Phx (mt o) 3 0 x|)) fun o x => (ti o x - 1) * Phx (mt o) 3 0 x := by
      have h1 : Bq (fun o x => |Phx (mt o) 3 0 x|) fun o x => Phx (mt o) 3 0 x := ⟨1, zero_le_one, fun o x => by rw [one_mul]⟩
      refine (bq_ti1.mul h1).up zero_le_one fun o x => ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [s1_nonneg o x]) (s5_nonneg o x)
    refine (q2.add ((up2 q1).smul (-(5 / 2 * V.α)))).congr (fun o x => ?_) fun _ _ => rfl
    change (thx (mt o) 0 x)⁻¹ * Phx (mt o) 3 0 x - V.α * (Do KS o x + (rhx (mt o) 0 x)⁻¹ * ((thx (mt o) 0 x)⁻¹ * Do Kp o x)) -
      (Phx (mt o) 3 0 x - tg V 3 o x) = _
    have e := Do_KS o x
    change Do KS o x + (rhx (mt o) 0 x)⁻¹ * ((thx (mt o) 0 x)⁻¹ * Do Kp o x) = _ at e
    rw [e]
    simp only [tg, vc, Matrix.cons_val]
    unfold ti
    ring

/-! ### The conserved moments and the fluid -/

lemma log_le {r : ℝ} (h1 : 0 < r) (h2 : r ≤ 2) : |r - 1| ≤ 2 * |Real.log r| := by
  have a1 := Real.log_le_sub_one_of_pos h1
  have a2 := Real.one_sub_inv_le_log_of_pos h1
  have a3 : r - 1 ≤ r * Real.log r := by
    have := mul_le_mul_of_nonneg_left a2 h1.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ h1.ne'] at this
  have a4 : r * Real.log r ≤ 2 * |Real.log r| := by
    calc r * Real.log r ≤ r * |Real.log r| := mul_le_mul_of_nonneg_left (le_abs_self _) h1.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log r)
    linarith [abs_nonneg (Real.log r)]
  · linarith

lemma le_log {r : ℝ} (h1 : 1 / 4 ≤ r) : |Real.log r| ≤ 4 * |r - 1| := by
  have h0 : 0 < r := by linarith
  have a1 := Real.log_le_sub_one_of_pos h0
  have a2 := Real.one_sub_inv_le_log_of_pos h0
  have a3 : r⁻¹ ≤ 4 := by simpa using inv_anti₀ (by norm_num) h1
  have a4 : 1 - r⁻¹ = r⁻¹ * (r - 1) := by rw [mul_sub, inv_mul_cancel₀ h0.ne', mul_one]
  have a5 : -(4 * |r - 1|) ≤ r⁻¹ * (r - 1) := by
    have h3 : |r⁻¹ * (r - 1)| ≤ 4 * |r - 1| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr h0)]; exact mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
    exact (abs_le.mp h3).1
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (r - 1), abs_nonneg (r - 1)]

/-- The five components of the fluid as functions of the moments. -/
noncomputable def aU (o : MomT) (x : ℝ) : ℝ := |Kp o x| + |Ku 0 o x| + |Ku 1 o x| + |Ku 2 o x| + |KS o x|

lemma aU_le : ∃ A > (0 : ℝ), ∀ o x, aU o x ≤ A * s5 o x := by
  have lg : ∀ {R : MomT → ℝ → ℝ}, Bq s5 (fun o x => R o x - 1) → (∀ o x, 1 / 4 ≤ R o x) → Bq s5 fun o x => Real.log (R o x) := by
    rintro R ⟨A, hA, h⟩ h1
    exact ⟨4 * A, by positivity, fun o x => (le_log (h1 o x)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h o x) (by norm_num))⟩
  have b0 : Bq s5 Kp := (((bq_m 0 (by decide)).add bq_th1).add (((bq_m 0 (by decide)).up zero_le_one fun o x => by linarith [s5_le o x] :
    Bq (fun _ _ => 1) fun o x => o.m 0 x).mul1 bq_th1)).congr (fun o x => by
      unfold Kp; change (1 + o.m 0 x) * thx (mt o) 0 x - 1 = _; ring) fun _ _ => rfl
  have b4 : Bq s5 KS := ((lg bq_th1 fun o x => by linarith [(thx_lo o x).1]).smul (3 / 2)).sub
    (lg (R := fun o x => rhx (mt o) 0 x) ((bq_m 0 (by decide)).congr (fun o x => by change (1 + o.m 0 x) - 1 = _; ring) fun _ _ => rfl)
      fun o x => by linarith [(rhx_lo o x).1])
  obtain ⟨A0, h0, a0⟩ := b0
  obtain ⟨A1, h1, a1⟩ := bq_u 0
  obtain ⟨A2, h2, a2⟩ := bq_u 1
  obtain ⟨A3, h3, a3⟩ := bq_u 2
  obtain ⟨A4, h4, a4⟩ := b4
  refine ⟨A0 + A1 + A2 + A3 + A4 + 1, by positivity, fun o x => ?_⟩
  unfold aU
  have := s5_nonneg o x
  have e1 : |Ku 0 o x| ≤ A1 * s5 o x := a1 o x
  have e2 : |Ku 1 o x| ≤ A2 * s5 o x := a2 o x
  have e3 : |Ku 2 o x| ≤ A3 * s5 o x := a3 o x
  linarith [a0 o x, a4 o x]

lemma s5_aU (o : MomT) (x : ℝ) : s5 o x ≤ 100 * aU o x := by
  obtain ⟨r1, r2⟩ := rhx_lo o x
  obtain ⟨t1, t2⟩ := thx_lo o x
  set ρ := rhx (mt o) 0 x with hρ
  set θ := thx (mt o) 0 x with hθ
  have r0 : 0 < ρ := by linarith
  have t0 : 0 < θ := by linarith
  set P := |Kp o x| with hP
  set S := |KS o x| with hS
  have hP0 : 0 ≤ P := abs_nonneg _
  have hS0 : 0 ≤ S := abs_nonneg _
  have eP : Kp o x = ρ * θ - 1 := rfl
  have eS : KS o x = 3 / 2 * Real.log θ - Real.log ρ := rfl
  have lP : |Real.log ρ + Real.log θ| ≤ 4 * P := by
    rw [← Real.log_mul r0.ne' t0.ne', hP, eP]
    exact le_log (by nlinarith)
  have lr : |Real.log ρ| ≤ 3 * P + S := by
    have e : Real.log ρ = 3 / 5 * (Real.log ρ + Real.log θ) - 2 / 5 * KS o x := by rw [eS]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith
  have dr : |o.m 0 x| ≤ 6 * P + 2 * S := by
    have h := log_le r0 r2
    have e : ρ - 1 = o.m 0 x := by rw [hρ]; change (1 + o.m 0 x) - 1 = _; ring
    rw [e] at h; linarith
  have mu : ∀ (i : Fin 3) (k : Fin 9), ux (mt o) i 0 x = ri o x * o.m k x → |o.m k x| ≤ 2 * |Ku i o x| := by
    intro i k h
    have e : o.m k x = ρ * Ku i o x := by
      have h1 := ri_mul o x
      have h2 : ρ = 1 + o.m 0 x := rfl
      unfold Ku; rw [h, h2]; linear_combination -(o.m k x) * h1
    rw [e, abs_mul, abs_of_pos r0]
    exact mul_le_mul_of_nonneg_right r2 (abs_nonneg _)
  obtain ⟨u1, u2, u3⟩ := ux_ri o x
  have m1 := mu 0 1 u1
  have m2 := mu 1 2 u2
  have m3 := mu 2 3 u3
  have ul : ∀ i, |Ku i o x| ≤ 1 := fun i => (u_le o i x).trans (by linarith [o.η1])
  have m4 : |o.m 4 x| ≤ 3 * P + 2 * (|Ku 0 o x| + |Ku 1 o x| + |Ku 2 o x|) := by
    have e : o.m 4 x = 3 * Kp o x + ρ * (Ku 0 o x * Ku 0 o x + (Ku 1 o x * Ku 1 o x + Ku 2 o x * Ku 2 o x)) := by
      have h1 := ri_mul o x
      have h2 : θ = 1 / 3 * (ri o x * (3 + o.m 4 x) - (Ku 0 o x * Ku 0 o x + (Ku 1 o x * Ku 1 o x + Ku 2 o x * Ku 2 o x))) := rfl
      have h3 : ρ = 1 + o.m 0 x := rfl
      rw [eP, h2, h3]; linear_combination -(3 + o.m 4 x) * h1
    have sqle : ∀ i, |Ku i o x * Ku i o x| ≤ |Ku i o x| := fun i => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ul i)
    have h4 : |Ku 0 o x * Ku 0 o x + (Ku 1 o x * Ku 1 o x + Ku 2 o x * Ku 2 o x)| ≤ |Ku 0 o x| + |Ku 1 o x| + |Ku 2 o x| := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (Ku 1 o x * Ku 1 o x) (Ku 2 o x * Ku 2 o x), sqle 0, sqle 1, sqle 2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos r0, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h5 : ρ * |Ku 0 o x * Ku 0 o x + (Ku 1 o x * Ku 1 o x + Ku 2 o x * Ku 2 o x)| ≤ 2 * (|Ku 0 o x| + |Ku 1 o x| + |Ku 2 o x|) :=
      mul_le_mul r2 h4 (abs_nonneg _) two_pos.le
    linarith
  unfold s5 aU
  linarith [abs_nonneg (Ku 0 o x), abs_nonneg (Ku 1 o x), abs_nonneg (Ku 2 o x)]

/-! ### The fields of the fluid -/

/-- **The fluid in the mass coordinate.** -/
theorem flow_conv (V : FluidPar) : ∃ A ≥ (1 : ℝ), ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT},
    FD J V Y m F t o → ∀ y,
      s5 o (Xi Y t y) ≤ A * F.absU t y ∧ F.absU t y ≤ A * s5 o (Xi Y t y) ∧
      F.absDU 1 t y + F.absDU 2 t y + F.absDR 0 t y + F.absDR 1 t y ≤ A * (o.s 1 (Xi Y t y) + o.s 2 (Xi Y t y) + o.s 1 (Xi Y t y) ^ 2 +
        ∑ i, |Phx m i t (Xi Y t y)|) ∧
      ∀ i (N N' : ℝ → ℝ → ℝ), Sm J N → Sm J N' → |Rr F i t y - dt (cy Y N) t y - dy (cy Y N') t y| ≤
        |Phx m i t (Xi Y t y) - tgm V m i t (Xi Y t y) - dt N t (Xi Y t y) - dy N' t (Xi Y t y)| +
          A * (F.absU t y * (o.s 1 (Xi Y t y) + |Phx m i t (Xi Y t y)| + |dy N t (Xi Y t y)| + |dy N' t (Xi Y t y)|)) := by
  obtain ⟨A1, hA1, h1⟩ := aU_le
  obtain ⟨A2, hA2, h2⟩ := flow_ders V
  have kr := KR_main V
  choose A3 hA3 h3 using kr
  have tb := tg_bd V
  choose A4 hA4 h4 using tb
  obtain ⟨A5, hA5, h5⟩ := bq_u 0
  obtain ⟨A6, hA6, h6⟩ := bq_ri1
  set B3 := ∑ i, A3 i with hB3
  set B4 := ∑ i, A4 i with hB4
  have hB30 : 0 ≤ B3 := Finset.sum_nonneg fun i _ => hA3 i
  have hB40 : 0 ≤ B4 := Finset.sum_nonneg fun i _ => hA4 i
  have le3 : ∀ i, A3 i ≤ B3 := fun i => Finset.single_le_sum (f := A3) (fun i _ => hA3 i) (Finset.mem_univ i)
  have le4 : ∀ i, A4 i ≤ B4 := fun i => Finset.single_le_sum (f := A4) (fun i _ => hA4 i) (Finset.mem_univ i)
  set A := 100 + A1 + (12 * A2 + 4 * (1 + B3 + B4)) + 100 * (B3 + A5 + A6) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, by rw [hA]; linarith, fun {J Y m F t o} h y => ?_⟩
  obtain ⟨gp, sp, ep, sS, eS, hu⟩ := h.U
  have p0 := (h.ders gp sp ep y).1
  have S0 := (h.ders h.rep.S sS eS y).1
  have u0 := (h.ders h.rep.u (hu 0).1 (hu 0).2 y).1
  have v0 := (h.ders h.rep.w₁ (hu 1).1 (hu 1).2 y).1
  have w0 := (h.ders h.rep.w₂ (hu 2).1 (hu 2).2 y).1
  obtain ⟨f1, f2, -, f3, -⟩ := h2 h y
  set x := Xi Y t y with hx
  have eU : F.absU t y = aU o x := by unfold Flow.absU aU; rw [p0, S0, u0, v0, w0]
  have hU0 : 0 ≤ aU o x := by unfold aU; positivity
  have hs5 := s5_nonneg o x
  have hs1 := s1_nonneg o x
  have hs2 := o.s_nonneg 2 x
  have hR : ∀ i, Rr F i t y = KR V i o x := fun i => by
    obtain ⟨K, g0, s0, e0⟩ := h.R i
    exact (h.ders g0 s0 e0 y).1
  have hP : ∀ i, Phx m i t x = Phx (mt o) i 0 x := (h.x x).2.2.2.2
  have sum0 : 0 ≤ ∑ i, |Phx m i t x| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have sumle : ∀ i, |Phx m i t x| ≤ ∑ i, |Phx m i t x| := fun i =>
    Finset.single_le_sum (f := fun i => |Phx m i t x|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eU]
    exact (s5_aU o x).trans (mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hU0)
  · rw [eU]
    exact (h1 o x).trans (mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hs5)
  · set W := o.s 1 x + o.s 2 x + o.s 1 x ^ 2 + ∑ i, |Phx m i t x| with hW
    have hW0 : 0 ≤ W := by positivity
    have g1 : wM 1 o x ≤ W := by change o.s 1 x ≤ W; rw [hW]; linarith [sq_nonneg (o.s 1 x)]
    have g2 : wM 2 o x ≤ W := by change o.s 2 x + o.s 1 x ^ 2 ≤ W; rw [hW]; linarith
    have g3 : wF 1 o x ≤ 5 * W := by
      change o.f 1 x + o.η * o.s 1 x ≤ 5 * W
      have a1 := o.f_le 1 x
      have a2 : o.η * o.s 1 x ≤ 1 * o.s 1 x := mul_le_mul_of_nonneg_right (by linarith [o.η1]) hs1
      have a3 : o.s 1 x ≤ W := g1
      linarith
    have r0 : ∀ i, |Rr F i t y| ≤ (1 + B3 + B4) * W := fun i => by
      rw [hR i]
      have a1 := h3 i o x
      have a2 := h4 i o x
      have a3 : |KR V i o x| ≤ |KR V i o x - (Phx (mt o) i 0 x - tg V i o x)| + (|Phx (mt o) i 0 x| + |tg V i o x|) := by
        have e : KR V i o x = (KR V i o x - (Phx (mt o) i 0 x - tg V i o x)) + (Phx (mt o) i 0 x - tg V i o x) := by ring
        calc _ = |(KR V i o x - (Phx (mt o) i 0 x - tg V i o x)) + (Phx (mt o) i 0 x - tg V i o x)| := by rw [← e]
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      have a4 : o.s 1 x + |Phx (mt o) i 0 x| ≤ W := by rw [← hP i, hW]; linarith [sumle i, sq_nonneg (o.s 1 x)]
      have a5 : |KR V i o x - (Phx (mt o) i 0 x - tg V i o x)| ≤ B3 * W := by
        refine a1.trans (mul_le_mul (le3 i) ?_ (by positivity) hB30)
        calc _ ≤ 1 * (o.s 1 x + |Phx (mt o) i 0 x|) := mul_le_mul_of_nonneg_right (s5_le o x) (by positivity)
          _ ≤ _ := by linarith
      have a6 : |tg V i o x| ≤ B4 * W := a2.trans (mul_le_mul (le4 i) g1 hs1 hB40)
      have a7 : |Phx (mt o) i 0 x| ≤ W := by linarith
      linarith
    have r1 : F.absDR 0 t y ≤ 4 * (1 + B3 + B4) * W := by
      have a0 : |F.Ru t y| ≤ _ := r0 0
      have a1 : |F.R₁ t y| ≤ _ := r0 1
      have a2 : |F.R₂ t y| ≤ _ := r0 2
      have a3 : |F.RS t y| ≤ _ := r0 3
      unfold Flow.absDR
      simp only [Function.iterate_zero, id]
      linarith
    have b1 : F.absDU 1 t y ≤ A2 * W := f1.trans (mul_le_mul_of_nonneg_left g1 hA2)
    have b2 : F.absDU 2 t y ≤ A2 * W := f2.trans (mul_le_mul_of_nonneg_left g2 hA2)
    have b3 : F.absDR 1 t y ≤ A2 * (6 * W) := f3.trans (mul_le_mul_of_nonneg_left (by linarith) hA2)
    have b4 : (12 * A2 + 4 * (1 + B3 + B4)) * W ≤ A * W := mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hW0
    nlinarith [mul_nonneg hA2 hW0]
  · intro i N N' sN sN'
    have hJ := h.fs.isOpen
    rw [h.mc.dt_cy sN t h.ht, h.mc.dy_cy sN' t h.ht, hR i]
    change |KR V i o x - (dt N t x + ux m 0 t x * dy N t x) - (rhx m t x)⁻¹ * dy N' t x| ≤ _
    rw [(h.x x).1, (h.x x).2.1 0]
    have et : tgm V m i t x = tg V i o x := by
      rw [tgm_vc]; unfold tg dy
      have em : ∀ k, m k t = o.m k := fun k => funext fun x => h.ho k x
      rw [em, em]
    rw [et]
    have a1 := h3 i o x
    have a2 := h5 o x
    have a3 := h6 o x
    set Φ := Phx (mt o) i 0 x with hΦ
    rw [hP i, eU]
    set n1 := dy N t x
    set n2 := dy N' t x
    have e : KR V i o x - (dt N t x + ux (mt o) 0 0 x * n1) - (rhx (mt o) 0 x)⁻¹ * n2 = (Φ - tg V i o x - dt N t x - n2) +
        ((KR V i o x - (Φ - tg V i o x)) + (-(ux (mt o) 0 0 x * n1) + -((ri o x - 1) * n2))) := by unfold ri; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (abs_add_le _ _).trans ?_
    have b1 : |-(ux (mt o) 0 0 x * n1)| ≤ A5 * s5 o x * |n1| := by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right a2 (abs_nonneg _)
    have b2 : |-((ri o x - 1) * n2)| ≤ A6 * s5 o x * |n2| := by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
    have b3 := abs_add_le (-(ux (mt o) 0 0 x * n1)) (-((ri o x - 1) * n2))
    have b4 : A3 i * (s5 o x * (o.s 1 x + |Φ|)) ≤ B3 * (s5 o x * (o.s 1 x + |Φ|)) := mul_le_mul_of_nonneg_right (le3 i) (by positivity)
    set Q := o.s 1 x + |Φ| + |n1| + |n2| with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have c1 : B3 * (s5 o x * (o.s 1 x + |Φ|)) ≤ B3 * (s5 o x * Q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith [abs_nonneg n1, abs_nonneg n2]) hs5) hB30
    have c2 : A5 * s5 o x * |n1| ≤ A5 * (s5 o x * Q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith [abs_nonneg Φ, abs_nonneg n2]) hs5) hA5
    have c3 : A6 * s5 o x * |n2| ≤ A6 * (s5 o x * Q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith [abs_nonneg Φ, abs_nonneg n1]) hs5) hA6
    have c4 : (B3 + A5 + A6) * (s5 o x * Q) ≤ (B3 + A5 + A6) * (100 * aU o x * Q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (s5_aU o x) hQ0) (by positivity)
    have c5 : 100 * (B3 + A5 + A6) * (aU o x * Q) ≤ A * (aU o x * Q) :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith) (by positivity)
    linarith

end DiffusionWaves.FB.GL
