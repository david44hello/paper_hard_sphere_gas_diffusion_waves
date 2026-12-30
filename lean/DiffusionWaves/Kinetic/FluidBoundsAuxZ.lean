-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxW

import Mathlib.Tactic

@[expose] public section

/-!
# Bounds for the fluid and its derivatives in the mass coordinate, in terms of the moments
-/

namespace DiffusionWaves.FB

open Set Filter

/-- The moments as functions of `(t, x)` that do not depend on `t`. -/
def mt (o : MomT) : Fin 9 → ℝ → ℝ → ℝ := fun k _ x => o.m k x

lemma rhx_lo (o : MomT) (x : ℝ) : 1 / 2 ≤ rhx (mt o) 0 x ∧ rhx (mt o) 0 x ≤ 2 := by
  have h := abs_le.mp (o.le 0 x)
  have := o.η1
  change 1 / 2 ≤ 1 + o.m 0 x ∧ 1 + o.m 0 x ≤ 2
  constructor <;> linarith

lemma u_le (o : MomT) (i : Fin 3) (x : ℝ) : |ux (mt o) i 0 x| ≤ 2 * o.η := by
  have h := (rhx_lo o x).1
  have h0 : 0 < rhx (mt o) 0 x := by linarith
  have hi : |(rhx (mt o) 0 x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr h0)]
    simpa using inv_anti₀ (by norm_num) h
  have key : ∀ k, |(rhx (mt o) 0 x)⁻¹ * o.m k x| ≤ 2 * o.η := fun k => by
    rw [abs_mul]; exact mul_le_mul hi (o.le k x) (abs_nonneg _) two_pos.le
  fin_cases i
  · exact key 1
  · exact key 2
  · exact key 3

lemma nU_le (o : MomT) (x : ℝ) : 0 ≤ nU (ux (mt o)) 0 x ∧ nU (ux (mt o)) 0 x ≤ 12 * o.η ^ 2 := by
  have h : ∀ i, ux (mt o) i 0 x * ux (mt o) i 0 x ≤ 4 * o.η ^ 2 := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (u_le o i x) 2
    rw [sq_abs] at this
    nlinarith
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold nU
  constructor
  · nlinarith [mul_self_nonneg (ux (mt o) 0 0 x), mul_self_nonneg (ux (mt o) 1 0 x), mul_self_nonneg (ux (mt o) 2 0 x)]
  · linarith

lemma thx_lo (o : MomT) (x : ℝ) : 1 / 2 ≤ thx (mt o) 0 x ∧ thx (mt o) 0 x ≤ 2 := by
  have h0 := abs_le.mp (o.le 0 x)
  have h4 := abs_le.mp (o.le 4 x)
  have he := o.η1
  have he0 := o.η0
  obtain ⟨n0, n1⟩ := nU_le o x
  have n2 : nU (ux (mt o)) 0 x ≤ 1 / 100 := by nlinarith
  have hr : rhx (mt o) 0 x = 1 + o.m 0 x := rfl
  have hp : 0 < 1 + o.m 0 x := by linarith
  have a1 : (1 + o.m 0 x)⁻¹ * (3 + o.m 4 x) ≤ 4 := by
    rw [inv_mul_le_iff₀ hp]; linarith
  have a2 : 2 ≤ (1 + o.m 0 x)⁻¹ * (3 + o.m 4 x) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hp]; linarith
  unfold thx
  rw [hr]
  change 1 / 2 ≤ 1 / 3 * ((1 + o.m 0 x)⁻¹ * (3 + o.m 4 x) - _) ∧ 1 / 3 * ((1 + o.m 0 x)⁻¹ * (3 + o.m 4 x) - _) ≤ 2
  constructor <;> linarith

/-! ### The fluid in the classes -/

lemma j_rho : JW 3 wM fun o => rhx (mt o) 0 := (JW.const wM_wt 1).add (mom_JW 0) wM_nonneg

lemma j_ri : JW 3 wM fun o x => (rhx (mt o) 0 x)⁻¹ := j_rho.inv wM_wt fun o x => (rhx_lo o x).1

lemma j_u (i : Fin 3) : JW 3 wM fun o => ux (mt o) i 0 := by
  fin_cases i
  · exact JW.mulW wM_wt j_ri (mom_JW 1)
  · exact JW.mulW wM_wt j_ri (mom_JW 2)
  · exact JW.mulW wM_wt j_ri (mom_JW 3)

lemma j_nU : JW 3 wM fun o => nU (ux (mt o)) 0 :=
  ((j_u 0).mulW wM_wt (j_u 0)).add (((j_u 1).mulW wM_wt (j_u 1)).add ((j_u 2).mulW wM_wt (j_u 2)) wM_nonneg) wM_nonneg

lemma j_th : JW 3 wM fun o => thx (mt o) 0 :=
  (((j_ri.mulW wM_wt ((JW.const wM_wt 3).add (mom_JW 4) wM_nonneg)).add (j_nU.smul wM_nonneg (-1)) wM_nonneg).smul wM_nonneg (1 / 3)).congr
    fun o x => by unfold thx mt; ring

lemma j_ti : JW 3 wM fun o x => (thx (mt o) 0 x)⁻¹ := j_th.inv wM_wt fun o x => (thx_lo o x).1

lemma j_p : JW 3 wM fun o x => rhx (mt o) 0 x * thx (mt o) 0 x := j_rho.mulW wM_wt j_th

lemma j_S : JW 3 wM fun o x => 3 / 2 * Real.log (thx (mt o) 0 x) - Real.log (rhx (mt o) 0 x) :=
  (((j_th.log wM_wt (fun o x => (thx_lo o x).1) (fun o x => (thx_lo o x).2)).smul wM_nonneg (3 / 2)).add
    ((j_rho.log wM_wt (fun o x => (rhx_lo o x).1) (fun o x => (rhx_lo o x).2)).smul wM_nonneg (-1)) wM_nonneg).congr fun o x => by ring

/-- The derivative in the mass coordinate, as an operation on families. -/
noncomputable def Do (K : MomT → ℝ → ℝ) (o : MomT) (x : ℝ) : ℝ := (rhx (mt o) 0 x)⁻¹ * deriv (K o) x

lemma j_Do2 {K : MomT → ℝ → ℝ} (h : JW 3 wM K) : JW 2 (fun i => wM (i + 1)) (Do K) := JW.mulS wM_wt j_ri.down h.2

lemma wM1 : ∃ C ≥ (0 : ℝ), ∀ i j, i + j ≤ 1 → ∀ (o : MomT) x, wM i o x * wM (j + 2) o x ≤ C * wM (i + j + 2) o x := by
  obtain ⟨C, hC, h⟩ := wM_wt.mul
  exact ⟨C, hC, fun i j hij o x => by have := h i (j + 2) (by omega) o x; rwa [show i + (j + 2) = i + j + 2 by omega] at this⟩

lemma j_Do3 {K : MomT → ℝ → ℝ} (h : JW 3 wM K) : JW 1 (fun i => wM (i + 2)) (Do (Do K)) :=
  JW.mul (u := wM) (v := fun i => wM (i + 2)) j_ri.down.down (j_Do2 h).2 wM_nonneg (fun i => wM_nonneg (i + 2)) (fun i => wM_nonneg (i + 2)) wM1

lemma j_Do4 {K : MomT → ℝ → ℝ} (h : JW 3 wM K) : JW 0 (fun i => wM (i + 3)) (Do (Do (Do K))) := by
  refine JW.mul (u := wM) (v := fun i => wM (i + 3)) j_ri.down.down.down (j_Do3 h).2 wM_nonneg (fun i => wM_nonneg (i + 3)) (fun i => wM_nonneg (i + 3))
    ⟨1, zero_le_one, fun i j hij o x => ?_⟩
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst hi hj
  simp [wM]

/-! ### The fluxes in the classes -/

/-- The sums of the derivatives of the last four moments. -/
noncomputable def MomT.f (o : MomT) (j : ℕ) (x : ℝ) : ℝ :=
  |(deriv^[j] (o.m 5)) x| + |(deriv^[j] (o.m 6)) x| + |(deriv^[j] (o.m 7)) x| + |(deriv^[j] (o.m 8)) x|

lemma MomT.f_nonneg (o : MomT) (j : ℕ) (x : ℝ) : 0 ≤ o.f j x := by unfold MomT.f; positivity

lemma MomT.f_le (o : MomT) (j : ℕ) (x : ℝ) : o.f j x ≤ 4 * o.s j x := by
  unfold MomT.f
  linarith [o.le_s j 5 x, o.le_s j 6 x, o.le_s j 7 x, o.le_s j 8 x]

/-- The weights for the fluxes. -/
noncomputable def wF : ℕ → MomT → ℝ → ℝ
  | 0, o, _ => o.η
  | 1, o, x => o.f 1 x + o.η * o.s 1 x
  | 2, o, x => o.f 2 x + o.η * o.s 2 x + o.s 1 x ^ 2
  | _ + 3, _, _ => 0

lemma wF_nonneg : ∀ i o x, 0 ≤ wF i o x := by
  intro i o x
  have h0 := o.η0
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  have h3 := o.f_nonneg 1 x
  have h4 := o.f_nonneg 2 x
  match i with
  | 0 => exact h0
  | 1 => simp only [wF]; positivity
  | 2 => simp only [wF]; positivity
  | _ + 3 => exact le_rfl

lemma wF_mod : ∃ C ≥ (0 : ℝ), ∀ i j, i + j ≤ 2 → ∀ (o : MomT) x, wM i o x * wF j o x ≤ C * wF (i + j) o x := by
  refine ⟨5, by norm_num, fun i j hij o x => ?_⟩
  have h0 := o.η0
  have he := o.η1
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  have h3 := o.f_nonneg 1 x
  have h4 := o.f_nonneg 2 x
  have h5 := o.f_le 1 x
  have p1 : 0 ≤ o.η * o.s 1 x := by positivity
  have p2 : 0 ≤ o.η * o.s 2 x := by positivity
  have p3 : 0 ≤ o.s 1 x ^ 2 := by positivity
  rcases idx2 i j hij with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h h' <;> simp only [wM, wF, zero_add, add_zero, one_mul]
  · linarith
  · linarith
  · nlinarith
  · linarith
  · nlinarith
  · have a1 : o.s 1 x * o.f 1 x ≤ 4 * o.s 1 x ^ 2 := by nlinarith
    have a2 : o.s 1 x * (o.η * o.s 1 x) ≤ o.s 1 x ^ 2 := by nlinarith
    nlinarith

/-- A smooth function times a flux. -/
lemma JW.mulF {K L : MomT → ℝ → ℝ} (h : JW 2 wM K) (h' : JW 2 wF L) : JW 2 wF fun o x => K o x * L o x :=
  h.mul h' wM_nonneg wF_nonneg wF_nonneg wF_mod

lemma mom_JF (i : Fin 4) : JW 2 wF fun o => o.m (![5, 6, 7, 8] i) := by
  have h := (mom_JW (![5, 6, 7, 8] i)).down
  obtain ⟨⟨h0, -⟩, ⟨h1, -⟩, h2, -⟩ := h
  have fl : ∀ (o : MomT) j x, |(deriv^[j] (o.m (![5, 6, 7, 8] i))) x| ≤ o.f j x := by
    intro o j x
    have a5 := abs_nonneg ((deriv^[j] (o.m 5)) x)
    have a6 := abs_nonneg ((deriv^[j] (o.m 6)) x)
    have a7 := abs_nonneg ((deriv^[j] (o.m 7)) x)
    have a8 := abs_nonneg ((deriv^[j] (o.m 8)) x)
    unfold MomT.f
    fin_cases i
    · change |(deriv^[j] (o.m 5)) x| ≤ _; linarith
    · change |(deriv^[j] (o.m 6)) x| ≤ _; linarith
    · change |(deriv^[j] (o.m 7)) x| ≤ _; linarith
    · change |(deriv^[j] (o.m 8)) x| ≤ _; linarith
  refine ⟨⟨h0, 1, zero_le_one, fun o x => by simp only [wF, one_mul]; exact o.le _ x⟩, ⟨h1, 1, zero_le_one, fun o x => ?_⟩, h2, 1, zero_le_one, fun o x => ?_⟩
  · have h0 := o.η0
    have h1 := o.s_nonneg 1 x
    simp only [wF, one_mul, zero_add]
    exact (fl o 1 x).trans (le_add_of_nonneg_right (by positivity))
  · have h0 := o.η0
    have h1 := o.s_nonneg 1 x
    have h2 := o.s_nonneg 2 x
    simp only [wF, one_mul, zero_add]
    refine (fl o 2 x).trans ?_
    have : 0 ≤ o.η * o.s 2 x := by positivity
    nlinarith [sq_nonneg (o.s 1 x)]

lemma JW.QF {K : MomT → ℝ → ℝ} (h : JW 2 wQ K) : JW 2 wF K := by
  refine h.mono ⟨1, zero_le_one, fun i hi o x => ?_⟩
  have h3 := o.f_nonneg 1 x
  have h4 := o.f_nonneg 2 x
  rw [one_mul]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with h | h | h <;> subst h <;> simp only [wQ, wF, le_refl] <;> linarith

lemma JW.QP {K : MomT → ℝ → ℝ} (h : JW 2 wQ K) : JW 2 wP K := by
  refine h.mono ⟨1, zero_le_one, fun i hi o x => ?_⟩
  have h0 := o.η0
  have he := o.η1
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  rw [one_mul]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with h | h | h <;> subst h <;> simp only [wQ, wP, le_refl] <;> nlinarith

lemma p_u (i : Fin 3) : JW 2 wP fun o => ux (mt o) i 0 := by
  fin_cases i
  · exact JW.mulP j_ri.down (mom_JP 1)
  · exact JW.mulP j_ri.down (mom_JP 2)
  · exact JW.mulP j_ri.down (mom_JP 3)

lemma q_nU : JW 2 wQ fun o => nU (ux (mt o)) 0 :=
  ((p_u 0).mulQ (p_u 0)).add (((p_u 1).mulQ (p_u 1)).add ((p_u 2).mulQ (p_u 2)) wQ_nonneg) wQ_nonneg

lemma f_Ph (i : Fin 4) : JW 2 wF fun o => Phx (mt o) i 0 := by
  have ρP : ∀ {K : MomT → ℝ → ℝ}, JW 2 wP K → JW 2 wP fun o x => rhx (mt o) 0 x * K o x := fun h => j_rho.down.mulP h
  have q0 : ∀ i j, JW 2 wQ fun o x => rhx (mt o) 0 x * ux (mt o) i 0 x * ux (mt o) j 0 x := fun i j => (ρP (p_u i)).mulQ (p_u j)
  have ρN : JW 2 wF fun o x => rhx (mt o) 0 x * nU (ux (mt o)) 0 x := j_rho.down.mulF q_nU.QF
  fin_cases i
  · refine ((((q0 0 0).QF).add (ρN.smul wF_nonneg (-(1 / 3))) wF_nonneg).add ((mom_JF 0).smul wF_nonneg (-1)) wF_nonneg).congr fun o x => ?_
    change rhx (mt o) 0 x * (ux (mt o) 0 0 x * ux (mt o) 0 0 x) - 1 / 3 * (rhx (mt o) 0 x * nU (ux (mt o)) 0 x) - o.m 5 x =
      rhx (mt o) 0 x * ux (mt o) 0 0 x * ux (mt o) 0 0 x + -(1 / 3) * (rhx (mt o) 0 x * nU (ux (mt o)) 0 x) + -1 * o.m 5 x
    ring
  · refine (((q0 0 1).QF).add ((mom_JF 1).smul wF_nonneg (-1)) wF_nonneg).congr fun o x => ?_
    change rhx (mt o) 0 x * (ux (mt o) 0 0 x * ux (mt o) 1 0 x) - o.m 6 x = rhx (mt o) 0 x * ux (mt o) 0 0 x * ux (mt o) 1 0 x + -1 * o.m 6 x
    ring
  · refine (((q0 0 2).QF).add ((mom_JF 2).smul wF_nonneg (-1)) wF_nonneg).congr fun o x => ?_
    change rhx (mt o) 0 x * (ux (mt o) 0 0 x * ux (mt o) 2 0 x) - o.m 7 x = rhx (mt o) 0 x * ux (mt o) 0 0 x * ux (mt o) 2 0 x + -1 * o.m 7 x
    ring
  · have a := ((p_u 0).mulQ (mom_JP 5)).add (((p_u 1).mulQ (mom_JP 6)).add ((p_u 2).mulQ (mom_JP 7)) wQ_nonneg) wQ_nonneg
    have b := (p_u 0).mulQ (((mom_JP 4).smul wP_nonneg (5 / 6)).add ((mom_JP 0).smul wP_nonneg (-(5 / 2))) wP_nonneg)
    have c := (ρP q_nU.QP).mulQ (p_u 0)
    refine (((a.QF.add b.QF wF_nonneg).add (c.QF.smul wF_nonneg (-1)) wF_nonneg).add ((mom_JF 3).smul wF_nonneg (-1)) wF_nonneg).congr fun o x => ?_
    change (ux (mt o) 0 0 x * o.m 5 x + (ux (mt o) 1 0 x * o.m 6 x + ux (mt o) 2 0 x * o.m 7 x)) + 5 / 6 * ((3 + o.m 4 x) * ux (mt o) 0 0 x) -
      5 / 2 * ((1 + o.m 0 x) * ux (mt o) 0 0 x) - rhx (mt o) 0 x * nU (ux (mt o)) 0 x * ux (mt o) 0 0 x - o.m 8 x =
      ux (mt o) 0 0 x * o.m 5 x + (ux (mt o) 1 0 x * o.m 6 x + ux (mt o) 2 0 x * o.m 7 x) +
        ux (mt o) 0 0 x * (5 / 6 * o.m 4 x + -(5 / 2) * o.m 0 x) + -1 * (rhx (mt o) 0 x * nU (ux (mt o)) 0 x * ux (mt o) 0 0 x) + -1 * o.m 8 x
    ring

/-- The first and the second derivative of a flux in the mass coordinate. -/
lemma f_Do {K : MomT → ℝ → ℝ} (h : JW 2 wF K) : JW 1 (fun i => wF (i + 1)) (Do K) := by
  obtain ⟨C, hC, hm⟩ := wF_mod
  exact JW.mul (u := wM) (v := fun i => wF (i + 1)) j_ri.down.down h.2 wM_nonneg (fun i => wF_nonneg (i + 1)) (fun i => wF_nonneg (i + 1))
    ⟨C, hC, fun i j hij o x => by have := hm i (j + 1) (by omega) o x; rwa [show i + (j + 1) = i + j + 1 by omega] at this⟩

lemma f_Do2 {K : MomT → ℝ → ℝ} (h : JW 2 wF K) : JW 0 (fun i => wF (i + 2)) (Do (Do K)) := by
  obtain ⟨C, hC, hm⟩ := wF_mod
  exact JW.mul (u := wM) (v := fun i => wF (i + 2)) j_ri.down.down.down (f_Do h).2 wM_nonneg (fun i => wF_nonneg (i + 2)) (fun i => wF_nonneg (i + 2))
    ⟨C, hC, fun i j hij o x => by have := hm i (j + 2) (by omega) o x; rwa [show i + (j + 2) = i + j + 2 by omega] at this⟩

end DiffusionWaves.FB
