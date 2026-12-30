-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# Bounds for the derivatives of functions of the moments

For a family of functions of `x` the derivatives of the order `i` are bounded by a multiple of a weight `w i`. The multiple does not depend
on the member of the family.
-/

namespace DiffusionWaves.FB

open Set Filter

variable {Ω : Type*}

/-- The derivatives of `K` up to the order `n` are bounded by the weights `w 0, …, w n`. -/
def JW : ℕ → (ℕ → Ω → ℝ → ℝ) → (Ω → ℝ → ℝ) → Prop
  | 0, w, K => (∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w 0 o x
  | n + 1, w, K => ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w 0 o x) ∧
      JW n (fun i => w (i + 1)) fun o => deriv (K o)

variable {u v w z : ℕ → Ω → ℝ → ℝ} {K L : Ω → ℝ → ℝ} {n : ℕ}

lemma JW.base (h : JW n w K) : (∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w 0 o x := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma JW.down (h : JW (n + 1) w K) : JW n w K := by
  induction n generalizing w K with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, ih h.2⟩

lemma JW.der (h : JW (n + 1) w K) : JW n (fun i => w (i + 1)) fun o => deriv (K o) := h.2

/-- Larger weights. -/
lemma JW.mono (h : JW n w K) (hw : ∃ C ≥ (0 : ℝ), ∀ i ≤ n, ∀ o x, w i o x ≤ C * z i o x) : JW n z K := by
  obtain ⟨C, hC, hw⟩ := hw
  have b : ∀ {w z : ℕ → Ω → ℝ → ℝ} {K : Ω → ℝ → ℝ}, (∀ o x, w 0 o x ≤ C * z 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * z 0 o x) := by
    rintro w z K h0 ⟨hs, A, hA, hb⟩
    refine ⟨hs, A * C, by positivity, fun o x => (hb o x).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h0 o x) hA
  induction n generalizing w z K with
  | zero => exact b (hw 0 le_rfl) h
  | succ n ih => exact ⟨b (hw 0 (Nat.zero_le _)) h.1, ih h.2 fun i hi => hw (i + 1) (by omega)⟩

lemma JW.add (h : JW n w K) (h' : JW n w L) (hw : ∀ i o x, 0 ≤ w i o x) : JW n w fun o x => K o x + L o x := by
  have b : ∀ {w : ℕ → Ω → ℝ → ℝ} {K L : Ω → ℝ → ℝ},
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (L o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |L o x| ≤ A * w 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) fun x => K o x + L o x) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x + L o x| ≤ A * w 0 o x) := by
    rintro w K L ⟨hs, A, hA, hb⟩ ⟨hs', A', hA', hb'⟩
    refine ⟨fun o => (hs o).add (hs' o), A + A', by positivity, fun o x => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb o x) (hb' o x))
  induction n generalizing w K L with
  | zero => exact b h h'
  | succ n ih =>
    refine ⟨b h.1 h'.1, ?_⟩
    have e : (fun o => deriv fun x => K o x + L o x) = fun o x => deriv (K o) x + deriv (L o) x := by
      funext o x
      exact deriv_fun_add (((h.1.1 o).differentiable (by simp)) x) (((h'.1.1 o).differentiable (by simp)) x)
    rw [e]
    exact ih h.2 h'.2 fun i => hw (i + 1)

lemma JW.mul (h : JW n u K) (h' : JW n v L) (hu : ∀ i o x, 0 ≤ u i o x) (hv : ∀ i o x, 0 ≤ v i o x) (hz : ∀ i o x, 0 ≤ z i o x)
    (hw : ∃ C ≥ (0 : ℝ), ∀ i j, i + j ≤ n → ∀ o x, u i o x * v j o x ≤ C * z (i + j) o x) : JW n z fun o x => K o x * L o x := by
  obtain ⟨C, hC, hw⟩ := hw
  have b : ∀ {u v z : ℕ → Ω → ℝ → ℝ} {K L : Ω → ℝ → ℝ}, (∀ o x, u 0 o x * v 0 o x ≤ C * z 0 o x) → (∀ o x, 0 ≤ u 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * u 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (L o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |L o x| ≤ A * v 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) fun x => K o x * L o x) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x * L o x| ≤ A * z 0 o x) := by
    rintro u v z K L h0 hu ⟨hs, A, hA, hb⟩ ⟨hs', A', hA', hb'⟩
    refine ⟨fun o => (hs o).mul (hs' o), A * A' * C, by positivity, fun o x => ?_⟩
    rw [abs_mul]
    have := hu o x
    calc _ ≤ (A * u 0 o x) * (A' * v 0 o x) := mul_le_mul (hb o x) (hb' o x) (abs_nonneg _) (by positivity)
      _ = A * A' * (u 0 o x * v 0 o x) := by ring
      _ ≤ A * A' * (C * z 0 o x) := mul_le_mul_of_nonneg_left (h0 o x) (by positivity)
      _ = _ := by ring
  induction n generalizing u v z K L with
  | zero => exact b (hw 0 0 le_rfl) (hu 0) h h'
  | succ n ih =>
    refine ⟨b (hw 0 0 (Nat.zero_le _)) (hu 0) h.1 h'.1, ?_⟩
    have e : (fun o => deriv fun x => K o x * L o x) = fun o x => deriv (K o) x * L o x + K o x * deriv (L o) x := by
      funext o x
      exact deriv_fun_mul (((h.1.1 o).differentiable (by simp)) x) (((h'.1.1 o).differentiable (by simp)) x)
    rw [e]
    refine JW.add (ih h.2 h'.down (fun i => hu (i + 1)) hv (fun i => hz (i + 1)) fun i j hij o x => ?_)
      (ih h.down h'.2 hu (fun i => hv (i + 1)) (fun i => hz (i + 1)) fun i j hij o x => ?_) fun i => hz (i + 1)
    · have := hw (i + 1) j (by omega) o x
      rwa [show i + 1 + j = i + j + 1 by omega] at this
    · have := hw i (j + 1) (by omega) o x
      rwa [show i + (j + 1) = i + j + 1 by omega] at this

/-- A multiplicative system of weights. -/
structure Wt (n : ℕ) (w : ℕ → Ω → ℝ → ℝ) : Prop where
  nonneg : ∀ i o x, 0 ≤ w i o x
  one : ∀ o x, w 0 o x = 1
  mul : ∃ C ≥ (0 : ℝ), ∀ i j, i + j ≤ n → ∀ o x, w i o x * w j o x ≤ C * w (i + j) o x

lemma Wt.down (h : Wt (n + 1) w) : Wt n w := by
  obtain ⟨C, hC, hw⟩ := h.mul
  exact ⟨h.nonneg, h.one, C, hC, fun i j hij => hw i j (by omega)⟩

lemma JW.const (hw : Wt n w) (c : ℝ) : JW n w fun _ _ => c := by
  have gen : ∀ (n : ℕ) (w : ℕ → Ω → ℝ → ℝ), (∀ i o x, 0 ≤ w i o x) → JW n w fun _ _ => (0 : ℝ) := by
    intro n
    induction n with
    | zero => exact fun w hw => ⟨fun _ => contDiff_const, 0, le_rfl, fun o x => by simp⟩
    | succ n ih =>
      intro w hw
      refine ⟨⟨fun _ => contDiff_const, 0, le_rfl, fun o x => by simp⟩, ?_⟩
      simp only [deriv_const']
      exact ih _ fun i => hw (i + 1)
  have b : (∀ o : Ω, ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => c) ∧ ∃ A ≥ (0 : ℝ), ∀ (o : Ω) (x : ℝ), |c| ≤ A * w 0 o x :=
    ⟨fun _ => contDiff_const, |c|, abs_nonneg _, fun o x => by rw [hw.one, mul_one]⟩
  cases n with
  | zero => exact b
  | succ n =>
    refine ⟨b, ?_⟩
    simp only [deriv_const']
    exact gen n _ fun i => hw.nonneg (i + 1)

/-- Products with a function of the multiplicative system. -/
lemma JW.mulW (hw : Wt n w) (h : JW n w K) (h' : JW n w L) : JW n w fun o x => K o x * L o x :=
  h.mul h' hw.nonneg hw.nonneg hw.nonneg hw.mul

lemma JW.mulS (hw : Wt (n + 1) w) (h : JW n w K) (h' : JW n (fun i => w (i + 1)) L) : JW n (fun i => w (i + 1)) fun o x => K o x * L o x := by
  obtain ⟨C, hC, hm⟩ := hw.mul
  exact h.mul h' hw.nonneg (fun i => hw.nonneg (i + 1)) (fun i => hw.nonneg (i + 1)) ⟨C, hC, fun i j hij => hm i (j + 1) (by omega)⟩

lemma JW.smul (hz : ∀ i o x, 0 ≤ w i o x) (c : ℝ) (h : JW n w K) : JW n w fun o x => c * K o x := by
  have b : ∀ {w : ℕ → Ω → ℝ → ℝ} {K : Ω → ℝ → ℝ},
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) (K o)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |K o x| ≤ A * w 0 o x) →
      ((∀ o, ContDiff ℝ (⊤ : ℕ∞) fun x => c * K o x) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |c * K o x| ≤ A * w 0 o x) := by
    rintro w K ⟨hs, A, hA, hb⟩
    refine ⟨fun o => contDiff_const.mul (hs o), |c| * A, by positivity, fun o x => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb o x) (abs_nonneg c)
  induction n generalizing w K with
  | zero => exact b h
  | succ n ih =>
    refine ⟨b h.1, ?_⟩
    have e : (fun o => deriv fun x => c * K o x) = fun o x => c * deriv (K o) x := by
      funext o x
      exact deriv_const_mul c (((h.1.1 o).differentiable (by simp)) x)
    rw [e]
    exact ih (fun i => hz (i + 1)) h.2

lemma JW.congr (h : JW n w K) (e : ∀ o x, L o x = K o x) : JW n w L := by
  have : L = K := by funext o x; exact e o x
  rwa [this]

lemma JW.inv (hw : Wt n w) (h : JW n w K) (hK : ∀ o x, 1 / 2 ≤ K o x) : JW n w fun o x => (K o x)⁻¹ := by
  have ne : ∀ o x, K o x ≠ 0 := fun o x => by linarith [hK o x]
  have b : (∀ o, ContDiff ℝ (⊤ : ℕ∞) fun x => (K o x)⁻¹) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |(K o x)⁻¹| ≤ A * w 0 o x := by
    refine ⟨fun o => (h.base.1 o).inv (ne o), 2, by norm_num, fun o x => ?_⟩
    rw [hw.one, mul_one, abs_of_pos (inv_pos.mpr (by linarith [hK o x]))]
    simpa using inv_anti₀ (by norm_num) (hK o x)
  induction n with
  | zero => exact b
  | succ n ih =>
    refine ⟨b, ?_⟩
    have i := ih hw.down h.down
    refine (JW.mulS hw (i.mulW hw.down i) (h.2.smul (fun i => hw.nonneg (i + 1)) (-1))).congr fun o x => ?_
    refine ((((h.1.1 o).differentiable (by simp)) x).hasDerivAt.fun_inv (ne o x)).deriv.trans ?_
    have := ne o x
    field_simp

lemma JW.log (hw : Wt n w) (h : JW n w K) (hK : ∀ o x, 1 / 2 ≤ K o x) (hK2 : ∀ o x, K o x ≤ 2) : JW n w fun o x => Real.log (K o x) := by
  have ne : ∀ o x, K o x ≠ 0 := fun o x => by linarith [hK o x]
  have b : (∀ o, ContDiff ℝ (⊤ : ℕ∞) fun x => Real.log (K o x)) ∧ ∃ A ≥ (0 : ℝ), ∀ o x, |Real.log (K o x)| ≤ A * w 0 o x := by
    refine ⟨fun o => (h.base.1 o).log (ne o), 1, zero_le_one, fun o x => ?_⟩
    have p : 0 < K o x := by linarith [hK o x]
    have u1 := Real.log_le_sub_one_of_pos p
    have l1 := Real.one_sub_inv_le_log_of_pos p
    have i1 : (K o x)⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num) (hK o x)
    rw [hw.one, mul_one, abs_le]
    constructor <;> linarith [hK2 o x]
  cases n with
  | zero => exact b
  | succ n =>
    refine ⟨b, ?_⟩
    have i := h.down.inv hw.down hK
    refine (JW.mulS hw i h.2).congr fun o x => ?_
    refine ((((h.1.1 o).differentiable (by simp)) x).hasDerivAt.log (ne o x)).deriv.trans ?_
    have := ne o x
    field_simp

/-! ### The families of moments -/

/-- Smooth moments of the size `η`. -/
structure MomT where
  m : Fin 9 → ℝ → ℝ
  η : ℝ
  η0 : 0 ≤ η
  η1 : η ≤ 1 / 50
  smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (m k)
  le : ∀ k x, |m k x| ≤ η

/-- The sum of the absolute values of the derivatives of the order `j`. -/
noncomputable def MomT.s (o : MomT) (j : ℕ) (x : ℝ) : ℝ := ∑ k, |(deriv^[j] (o.m k)) x|

lemma MomT.s_nonneg (o : MomT) (j : ℕ) (x : ℝ) : 0 ≤ o.s j x := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma MomT.le_s (o : MomT) (j : ℕ) (k : Fin 9) (x : ℝ) : |(deriv^[j] (o.m k)) x| ≤ o.s j x :=
  Finset.single_le_sum (f := fun k => |(deriv^[j] (o.m k)) x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

/-- The weights `1, s₁, s₂ + s₁², s₃ + s₂ s₁ + s₁³`. -/
noncomputable def wM : ℕ → MomT → ℝ → ℝ
  | 0, _, _ => 1
  | 1, o, x => o.s 1 x
  | 2, o, x => o.s 2 x + o.s 1 x ^ 2
  | 3, o, x => o.s 3 x + o.s 2 x * o.s 1 x + o.s 1 x ^ 3
  | _ + 4, _, _ => 0

lemma wM_nonneg : ∀ i o x, 0 ≤ wM i o x := by
  intro i o x
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  have h3 := o.s_nonneg 3 x
  match i with
  | 0 => exact zero_le_one
  | 1 => exact h1
  | 2 => simp only [wM]; positivity
  | 3 => simp only [wM]; positivity
  | _ + 4 => exact le_rfl

lemma wM_wt : Wt 3 wM := by
  refine ⟨wM_nonneg, fun _ _ => rfl, 1, zero_le_one, fun i j hij o x => ?_⟩
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  have h3 := o.s_nonneg 3 x
  rw [one_mul]
  have key : ∀ i j : ℕ, i + j ≤ 3 → (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
    intro i j h; omega
  rcases key i j hij with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · subst h; rw [zero_add]; simp only [wM, one_mul, le_refl]
  · subst h; rw [add_zero]; simp only [wM, mul_one, le_refl]
  · subst h h'; simp only [wM]; nlinarith
  · subst h h'; simp only [wM]; nlinarith
  · subst h h'; simp only [wM]; nlinarith

/-- The moments themselves. -/
lemma mom_JW (k : Fin 9) : JW 3 wM fun o => o.m k := by
  have sm : ∀ (j : ℕ) (o : MomT), ContDiff ℝ (⊤ : ℕ∞) (deriv^[j] (o.m k)) := by
    intro j o
    induction j with
    | zero => exact o.smooth k
    | succ j ih => rw [Function.iterate_succ_apply']; exact (contDiff_infty_iff_deriv.mp ih).2
  refine ⟨⟨sm 0, 1, zero_le_one, fun o x => ?_⟩, ⟨sm 1, 1, zero_le_one, fun o x => ?_⟩, ⟨sm 2, 1, zero_le_one, fun o x => ?_⟩,
    sm 3, 1, zero_le_one, fun o x => ?_⟩
  · simp only [wM, mul_one]; linarith [o.le k x, o.η1]
  · simp only [wM, one_mul]; exact o.le_s 1 k x
  · simp only [wM, one_mul]; have := o.le_s 2 k x; have := sq_nonneg (o.s 1 x); exact le_trans (o.le_s 2 k x) (by linarith)
  · simp only [wM, one_mul]
    have h1 := o.s_nonneg 1 x
    have h2 := o.s_nonneg 2 x
    exact le_trans (o.le_s 3 k x) (by nlinarith [mul_nonneg h2 h1, pow_nonneg h1 3])

/-- The weights `η, s₁, s₂ + s₁²` for the moments, which are small themselves. -/
noncomputable def wP : ℕ → MomT → ℝ → ℝ
  | 0, o, _ => o.η
  | 1, o, x => o.s 1 x
  | 2, o, x => o.s 2 x + o.s 1 x ^ 2
  | _ + 3, _, _ => 0

/-- The weights `η, η s₁, η s₂ + s₁²` for products of two moments. -/
noncomputable def wQ : ℕ → MomT → ℝ → ℝ
  | 0, o, _ => o.η
  | 1, o, x => o.η * o.s 1 x
  | 2, o, x => o.η * o.s 2 x + o.s 1 x ^ 2
  | _ + 3, _, _ => 0

lemma wP_nonneg : ∀ i o x, 0 ≤ wP i o x := by
  intro i o x
  have h0 := o.η0
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => simp only [wP]; positivity
  | _ + 3 => exact le_rfl

lemma wQ_nonneg : ∀ i o x, 0 ≤ wQ i o x := by
  intro i o x
  have h0 := o.η0
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  match i with
  | 0 => exact h0
  | 1 => simp only [wQ]; positivity
  | 2 => simp only [wQ]; positivity
  | _ + 3 => exact le_rfl

lemma mom_JP (k : Fin 9) : JW 2 wP fun o => o.m k := by
  have h := (mom_JW k).down
  obtain ⟨⟨h0, -⟩, h1, h2⟩ := h
  exact ⟨⟨h0, 1, zero_le_one, fun o x => by simp only [wP, one_mul]; exact o.le k x⟩, h1, h2⟩

lemma idx2 : ∀ i j : ℕ, i + j ≤ 2 → (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by
  intro i j h; omega

/-- A smooth function times a moment. -/
lemma JW.mulP {K L : MomT → ℝ → ℝ} (h : JW 2 wM K) (h' : JW 2 wP L) : JW 2 wP fun o x => K o x * L o x := by
  refine h.mul h' wM_nonneg wP_nonneg wP_nonneg ⟨1, zero_le_one, fun i j hij o x => ?_⟩
  have h0 := o.η0
  have he := o.η1
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  rw [one_mul]
  rcases idx2 i j hij with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h h' <;> simp only [wM, wP, zero_add, add_zero, one_mul, le_refl]
  · nlinarith
  · nlinarith [sq_nonneg (o.s 1 x)]
  · nlinarith

/-- The product of two such functions. -/
lemma JW.mulQ {K L : MomT → ℝ → ℝ} (h : JW 2 wP K) (h' : JW 2 wP L) : JW 2 wQ fun o x => K o x * L o x := by
  refine h.mul h' wP_nonneg wP_nonneg wQ_nonneg ⟨1, zero_le_one, fun i j hij o x => ?_⟩
  have h0 := o.η0
  have he := o.η1
  have h1 := o.s_nonneg 1 x
  have h2 := o.s_nonneg 2 x
  rw [one_mul]
  rcases idx2 i j hij with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h h' <;> simp only [wQ, wP, zero_add, add_zero, le_refl]
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (o.s 1 x)]
  · nlinarith [sq_nonneg (o.s 1 x)]
  · nlinarith

end DiffusionWaves.FB
