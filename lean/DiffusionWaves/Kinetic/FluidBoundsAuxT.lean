-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Defs

import Mathlib.Tactic

@[expose] public section

/-!
# Smooth functions of `(t, x)` with bounds for all derivatives

Two classes of functions on `J × ℝ`: all derivatives are bounded, and all derivatives are also in `L²`, uniformly on compact sets of
times. They are closed under sums, products, inverses and logarithms, and under the change to the mass coordinate.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter

open scoped Topology

/-- `K` is smooth on `J × ℝ`. -/
def Sm (J : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry K) (J ×ˢ univ)

/-- `K` is bounded, uniformly on compact sets of times. -/
def Bd (J : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ S : Set ℝ, S ⊆ J → IsCompact S → ∃ C : ℝ, ∀ t ∈ S, ∀ x, |K t x| ≤ C

/-- `K` is in `L²`, uniformly on compact sets of times. -/
def Sq (J : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ S : Set ℝ, S ⊆ J → IsCompact S → ∃ C : ℝ, ∀ t ∈ S, Integrable (fun x => K t x ^ 2) volume ∧ ∫ x, K t x ^ 2 ≤ C

/-- `K` and its derivatives up to the order `n` are bounded. -/
def BC (J : Set ℝ) : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, K => Sm J K ∧ Bd J K
  | n + 1, K => (Sm J K ∧ Bd J K) ∧ BC J n (dt K) ∧ BC J n (dy K)

/-- `K` and its derivatives up to the order `n` are bounded and in `L²`. -/
def LC (J : Set ℝ) : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, K => Sm J K ∧ Bd J K ∧ Sq J K
  | n + 1, K => (Sm J K ∧ Bd J K ∧ Sq J K) ∧ LC J n (dt K) ∧ LC J n (dy K)

variable {J : Set ℝ} {K L : ℝ → ℝ → ℝ} {n : ℕ}

lemma BC.base (h : BC J n K) : Sm J K ∧ Bd J K := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma LC.base (h : LC J n K) : Sm J K ∧ Bd J K ∧ Sq J K := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma BC.down (h : BC J (n + 1) K) : BC J n K := by
  induction n generalizing K with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, ih h.2.1, ih h.2.2⟩

lemma LC.down (h : LC J (n + 1) K) : LC J n K := by
  induction n generalizing K with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, ih h.2.1, ih h.2.2⟩

lemma LC.toBC (h : LC J n K) : BC J n K := by
  induction n generalizing K with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ n ih => exact ⟨⟨h.1.1, h.1.2.1⟩, ih h.2.1, ih h.2.2⟩

/-! ### Derivatives of smooth functions -/

lemma Sm.at (hJ : IsOpen J) (h : Sm J K) {t : ℝ} (ht : t ∈ J) (x : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry K) (t, x) :=
  (h (t, x) ⟨ht, mem_univ x⟩).contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)

lemma Sm.diffAt (hJ : IsOpen J) (h : Sm J K) {t : ℝ} (ht : t ∈ J) (x : ℝ) : DifferentiableAt ℝ (Function.uncurry K) (t, x) :=
  (h.at hJ ht x).differentiableAt (by simp)

lemma Sm.hasDt (hJ : IsOpen J) (h : Sm J K) {t : ℝ} (ht : t ∈ J) (x : ℝ) :
    HasDerivAt (fun s => K s x) (dt K t x) t ∧ dt K t x = fderiv ℝ (Function.uncurry K) (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s => K s x) (fderiv ℝ (Function.uncurry K) (t, x) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t (h.diffAt hJ ht x).hasFDerivAt
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have h2 : dt K t x = _ := h1.deriv
  exact ⟨by rw [h2]; exact h1, h2⟩

lemma Sm.hasDy (hJ : IsOpen J) (h : Sm J K) {t : ℝ} (ht : t ∈ J) (x : ℝ) :
    HasDerivAt (K t) (dy K t x) x ∧ dy K t x = fderiv ℝ (Function.uncurry K) (t, x) (0, 1) := by
  have h1 : HasDerivAt (K t) (fderiv ℝ (Function.uncurry K) (t, x) (0, 1)) x :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) x (h.diffAt hJ ht x).hasFDerivAt
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  have h2 : dy K t x = _ := h1.deriv
  exact ⟨by rw [h2]; exact h1, h2⟩

lemma Sm.congr (h : Sm J K) (e : ∀ t ∈ J, ∀ x, L t x = K t x) : Sm J L :=
  ContDiffOn.congr h fun q hq => e q.1 hq.1 q.2

lemma Sm.fd (hJ : IsOpen J) (h : Sm J K) (w : ℝ × ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (Function.uncurry K) q w) (J ×ˢ univ) :=
  (h.fderiv_of_isOpen (hJ.prod isOpen_univ) (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiffOn_const

lemma Sm.dt (hJ : IsOpen J) (h : Sm J K) : Sm J (dt K) :=
  (h.fd hJ (1, 0)).congr fun q hq => (h.hasDt hJ hq.1 q.2).2

lemma Sm.dy (hJ : IsOpen J) (h : Sm J K) : Sm J (dy K) :=
  (h.fd hJ (0, 1)).congr fun q hq => (h.hasDy hJ hq.1 q.2).2

lemma dt_congr (hJ : IsOpen J) (e : ∀ t ∈ J, ∀ x, L t x = K t x) : ∀ t ∈ J, ∀ x, dt L t x = dt K t x := by
  intro t ht x
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hJ.mem_nhds ht] with s hs
  exact e s hs x

lemma dy_congr (e : ∀ t ∈ J, ∀ x, L t x = K t x) : ∀ t ∈ J, ∀ x, dy L t x = dy K t x := by
  intro t ht x
  unfold DiffusionWaves.dy
  rw [show L t = K t from funext (e t ht)]

lemma Bd.congr (h : Bd J K) (e : ∀ t ∈ J, ∀ x, L t x = K t x) : Bd J L := by
  intro S hS hc
  obtain ⟨C, hC⟩ := h S hS hc
  exact ⟨C, fun t ht x => by rw [e t (hS ht)]; exact hC t ht x⟩

lemma Sq.congr (h : Sq J K) (e : ∀ t ∈ J, ∀ x, L t x = K t x) : Sq J L := by
  intro S hS hc
  obtain ⟨C, hC⟩ := h S hS hc
  refine ⟨C, fun t ht => ?_⟩
  rw [show L t = K t from funext (e t (hS ht))]
  exact hC t ht

lemma BC.congr (hJ : IsOpen J) (h : BC J n K) (e : ∀ t ∈ J, ∀ x, L t x = K t x) : BC J n L := by
  induction n generalizing K L with
  | zero => exact ⟨h.1.congr e, h.2.congr e⟩
  | succ n ih => exact ⟨⟨h.1.1.congr e, h.1.2.congr e⟩, ih h.2.1 (dt_congr hJ e), ih h.2.2 (dy_congr e)⟩

lemma LC.congr (hJ : IsOpen J) (h : LC J n K) (e : ∀ t ∈ J, ∀ x, L t x = K t x) : LC J n L := by
  induction n generalizing K L with
  | zero => exact ⟨h.1.congr e, h.2.1.congr e, h.2.2.congr e⟩
  | succ n ih => exact ⟨⟨h.1.1.congr e, h.1.2.1.congr e, h.1.2.2.congr e⟩, ih h.2.1 (dt_congr hJ e), ih h.2.2 (dy_congr e)⟩

lemma Sm.mono {J' : Set ℝ} (h : Sm J K) (hJ : J' ⊆ J) : Sm J' K := ContDiffOn.mono h (prod_mono hJ le_rfl)

lemma LC.mono {J' : Set ℝ} (h : LC J n K) (hJ : J' ⊆ J) : LC J' n K := by
  induction n generalizing K with
  | zero => exact ⟨h.1.mono hJ, fun S hS hc => h.2.1 S (hS.trans hJ) hc, fun S hS hc => h.2.2 S (hS.trans hJ) hc⟩
  | succ n ih =>
    exact ⟨⟨h.1.1.mono hJ, fun S hS hc => h.1.2.1 S (hS.trans hJ) hc, fun S hS hc => h.1.2.2 S (hS.trans hJ) hc⟩,
      ih h.2.1, ih h.2.2⟩

/-! ### Sums and products -/

lemma Sm.add (h : Sm J K) (h' : Sm J L) : Sm J (fun t x => K t x + L t x) := ContDiffOn.add h h'

lemma Sm.mul (h : Sm J K) (h' : Sm J L) : Sm J (fun t x => K t x * L t x) := ContDiffOn.mul h h'

lemma Bd.add (h : Bd J K) (h' : Bd J L) : Bd J (fun t x => K t x + L t x) := by
  intro S hS hc
  obtain ⟨C, hC⟩ := h S hS hc
  obtain ⟨D, hD⟩ := h' S hS hc
  exact ⟨C + D, fun t ht x => (abs_add_le _ _).trans (add_le_add (hC t ht x) (hD t ht x))⟩

lemma Bd.mul (h : Bd J K) (h' : Bd J L) : Bd J (fun t x => K t x * L t x) := by
  intro S hS hc
  obtain ⟨C, hC⟩ := h S hS hc
  obtain ⟨D, hD⟩ := h' S hS hc
  refine ⟨C * D, fun t ht x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC t ht x) (hD t ht x) (abs_nonneg _) ((abs_nonneg _).trans (hC t ht x))

lemma sm_slice (hJ : IsOpen J) (h : Sm J K) {t : ℝ} (ht : t ∈ J) : Continuous (K t) :=
  continuous_iff_continuousAt.mpr fun x => (h.hasDy hJ ht x).1.continuousAt

lemma Sq.add (hJ : IsOpen J) (s : Sm J K) (s' : Sm J L) (h : Sq J K) (h' : Sq J L) : Sq J (fun t x => K t x + L t x) := by
  intro S hS hc
  obtain ⟨C, hC⟩ := h S hS hc
  obtain ⟨D, hD⟩ := h' S hS hc
  refine ⟨2 * C + 2 * D, fun t ht => ?_⟩
  obtain ⟨i1, b1⟩ := hC t ht
  obtain ⟨i2, b2⟩ := hD t ht
  have hd := (i1.const_mul 2).add (i2.const_mul 2)
  have hle : ∀ x, (K t x + L t x) ^ 2 ≤ 2 * K t x ^ 2 + 2 * L t x ^ 2 := fun x => by
    nlinarith [sq_nonneg (K t x - L t x)]
  have hc1 := sm_slice hJ s (hS ht)
  have hc2 := sm_slice hJ s' (hS ht)
  have hi : Integrable (fun x => (K t x + L t x) ^ 2) volume :=
    hd.mono' ((hc1.add hc2).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨hi, (integral_mono hi hd hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
  linarith

lemma Sq.mul (hJ : IsOpen J) (s : Sm J K) (s' : Sm J L) (h : Bd J K) (h' : Sq J L) : Sq J (fun t x => K t x * L t x) := by
  intro S hS hc
  obtain ⟨C, hC⟩ := h S hS hc
  obtain ⟨D, hD⟩ := h' S hS hc
  refine ⟨C ^ 2 * D, fun t ht => ?_⟩
  obtain ⟨i2, b2⟩ := hD t ht
  have hd := i2.const_mul (C ^ 2)
  have hle : ∀ x, (K t x * L t x) ^ 2 ≤ C ^ 2 * L t x ^ 2 := fun x => by
    rw [mul_pow, ← sq_abs (K t x)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hC t ht x) 2
    gcongr
  have hc1 := sm_slice hJ s (hS ht)
  have hc2 := sm_slice hJ s' (hS ht)
  have hi : Integrable (fun x => (K t x * L t x) ^ 2) volume :=
    hd.mono' ((hc1.mul hc2).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨hi, (integral_mono hi hd hle).trans ?_⟩
  rw [integral_const_mul]
  gcongr

lemma dt_add (hJ : IsOpen J) (h : Sm J K) (h' : Sm J L) : ∀ t ∈ J, ∀ x, dt (fun t x => K t x + L t x) t x = dt K t x + dt L t x :=
  fun _ ht x => ((h.hasDt hJ ht x).1.add (h'.hasDt hJ ht x).1).deriv

lemma dy_add (hJ : IsOpen J) (h : Sm J K) (h' : Sm J L) : ∀ t ∈ J, ∀ x, dy (fun t x => K t x + L t x) t x = dy K t x + dy L t x :=
  fun _ ht x => ((h.hasDy hJ ht x).1.add (h'.hasDy hJ ht x).1).deriv

lemma dt_mul (hJ : IsOpen J) (h : Sm J K) (h' : Sm J L) :
    ∀ t ∈ J, ∀ x, dt (fun t x => K t x * L t x) t x = dt K t x * L t x + K t x * dt L t x :=
  fun _ ht x => ((h.hasDt hJ ht x).1.mul (h'.hasDt hJ ht x).1).deriv

lemma dy_mul (hJ : IsOpen J) (h : Sm J K) (h' : Sm J L) :
    ∀ t ∈ J, ∀ x, dy (fun t x => K t x * L t x) t x = dy K t x * L t x + K t x * dy L t x :=
  fun _ ht x => ((h.hasDy hJ ht x).1.mul (h'.hasDy hJ ht x).1).deriv

lemma BC.add (hJ : IsOpen J) (h : BC J n K) (h' : BC J n L) : BC J n (fun t x => K t x + L t x) := by
  induction n generalizing K L with
  | zero => exact ⟨h.1.add h'.1, h.2.add h'.2⟩
  | succ n ih =>
    exact ⟨⟨h.1.1.add h'.1.1, h.1.2.add h'.1.2⟩, (ih h.2.1 h'.2.1).congr hJ (dt_add hJ h.1.1 h'.1.1),
      (ih h.2.2 h'.2.2).congr hJ (dy_add hJ h.1.1 h'.1.1)⟩

lemma LC.add (hJ : IsOpen J) (h : LC J n K) (h' : LC J n L) : LC J n (fun t x => K t x + L t x) := by
  induction n generalizing K L with
  | zero => exact ⟨h.1.add h'.1, h.2.1.add h'.2.1, h.2.2.add hJ h.1 h'.1 h'.2.2⟩
  | succ n ih =>
    exact ⟨⟨h.1.1.add h'.1.1, h.1.2.1.add h'.1.2.1, h.1.2.2.add hJ h.1.1 h'.1.1 h'.1.2.2⟩,
      (ih h.2.1 h'.2.1).congr hJ (dt_add hJ h.1.1 h'.1.1), (ih h.2.2 h'.2.2).congr hJ (dy_add hJ h.1.1 h'.1.1)⟩

lemma BC.mul (hJ : IsOpen J) (h : BC J n K) (h' : BC J n L) : BC J n (fun t x => K t x * L t x) := by
  induction n generalizing K L with
  | zero => exact ⟨h.1.mul h'.1, h.2.mul h'.2⟩
  | succ n ih =>
    exact ⟨⟨h.1.1.mul h'.1.1, h.1.2.mul h'.1.2⟩,
      ((ih h.2.1 h'.down).add hJ (ih h.down h'.2.1)).congr hJ (dt_mul hJ h.1.1 h'.1.1),
      ((ih h.2.2 h'.down).add hJ (ih h.down h'.2.2)).congr hJ (dy_mul hJ h.1.1 h'.1.1)⟩

lemma LC.mul (hJ : IsOpen J) (h : BC J n K) (h' : LC J n L) : LC J n (fun t x => K t x * L t x) := by
  induction n generalizing K L with
  | zero => exact ⟨h.1.mul h'.1, h.2.mul h'.2.1, h'.2.2.mul hJ h.1 h'.1 h.2⟩
  | succ n ih =>
    exact ⟨⟨h.1.1.mul h'.1.1, h.1.2.mul h'.1.2.1, h'.1.2.2.mul hJ h.1.1 h'.1.1 h.1.2⟩,
      ((ih h.2.1 h'.down).add hJ (ih h.down h'.2.1)).congr hJ (dt_mul hJ h.1.1 h'.1.1),
      ((ih h.2.2 h'.down).add hJ (ih h.down h'.2.2)).congr hJ (dy_mul hJ h.1.1 h'.1.1)⟩

lemma BC.const (c : ℝ) : BC J n (fun _ _ => c) := by
  have h0 : ∀ c : ℝ, Sm J (fun _ _ => c) ∧ Bd J (fun _ _ => c) := fun c =>
    ⟨contDiffOn_const, fun S _ _ => ⟨|c|, fun _ _ _ => le_rfl⟩⟩
  induction n generalizing c with
  | zero => exact h0 c
  | succ n ih =>
    refine ⟨h0 c, ?_, ?_⟩
    · have : dt (fun _ _ => c) = fun _ _ => (0 : ℝ) := by funext t x; simp [dt]
      rw [this]; exact ih 0
    · have : dy (fun _ _ => c) = fun _ _ => (0 : ℝ) := by funext t x; simp [dy]
      rw [this]; exact ih 0

lemma LC.smul (hJ : IsOpen J) (c : ℝ) (h : LC J n K) : LC J n (fun t x => c * K t x) := LC.mul hJ (BC.const c) h

lemma BC.smul (hJ : IsOpen J) (c : ℝ) (h : BC J n K) : BC J n (fun t x => c * K t x) := BC.mul hJ (BC.const c) h

lemma LC.sub (hJ : IsOpen J) (h : LC J n K) (h' : LC J n L) : LC J n (fun t x => K t x - L t x) :=
  (h.add hJ (h'.smul hJ (-1))).congr hJ fun t _ x => by ring

lemma BC.sub (hJ : IsOpen J) (h : BC J n K) (h' : BC J n L) : BC J n (fun t x => K t x - L t x) :=
  (h.add hJ (h'.smul hJ (-1))).congr hJ fun t _ x => by ring

/-! ### Inverses and logarithms -/

lemma BC.inv (hJ : IsOpen J) {c : ℝ} (hc : 0 < c) (h : BC J n K) (hK : ∀ t ∈ J, ∀ x, c ≤ K t x) : BC J n (fun t x => (K t x)⁻¹) := by
  have h0 : Sm J (fun t x => (K t x)⁻¹) ∧ Bd J (fun t x => (K t x)⁻¹) := by
    refine ⟨ContDiffOn.inv h.base.1 fun q hq => (hc.trans_le (hK q.1 hq.1 q.2)).ne', fun S hS _ => ⟨c⁻¹, fun t ht x => ?_⟩⟩
    have := hK t (hS ht) x
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le this))]
    exact inv_anti₀ hc this
  induction n with
  | zero => exact h0
  | succ n ih =>
    have i := ih h.down
    have i2 := (i.mul hJ i).smul hJ (-1)
    refine ⟨h0, (i2.mul hJ h.2.1).congr hJ fun t ht x => ?_, (i2.mul hJ h.2.2).congr hJ fun t ht x => ?_⟩
    · refine ((h.1.1.hasDt hJ ht x).1.fun_inv (hc.trans_le (hK t ht x)).ne').deriv.trans ?_
      field_simp
    · refine ((h.1.1.hasDy hJ ht x).1.fun_inv (hc.trans_le (hK t ht x)).ne').deriv.trans ?_
      field_simp

/-- The logarithm of `1 + K`. -/
lemma LC.log (hJ : IsOpen J) {c : ℝ} (hc : 0 < c) (h : LC J n K) (hK : ∀ t ∈ J, ∀ x, c ≤ 1 + K t x) :
    LC J n (fun t x => Real.log (1 + K t x)) := by
  have hb : BC J n (fun t x => 1 + K t x) := (BC.const 1).add hJ h.toBC
  have hle : ∀ t ∈ J, ∀ x, |Real.log (1 + K t x)| ≤ (1 + c⁻¹) * |K t x| := by
    intro t ht x
    have h1 := hK t ht x
    have hp := hc.trans_le h1
    have u := Real.log_le_sub_one_of_pos hp
    have l := Real.one_sub_inv_le_log_of_pos hp
    have hi : (1 + K t x)⁻¹ ≤ c⁻¹ := inv_anti₀ hc h1
    have hci := inv_pos.mpr hc
    have hpi := inv_pos.mpr hp
    have e : 1 - (1 + K t x)⁻¹ = (1 + K t x)⁻¹ * K t x := by field_simp; ring
    rw [e] at l
    have a0 := abs_nonneg (K t x)
    have a1 : (1 + K t x)⁻¹ * |K t x| ≤ c⁻¹ * |K t x| := by gcongr
    have a2 : -((1 + K t x)⁻¹ * |K t x|) ≤ (1 + K t x)⁻¹ * K t x := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hpi.le
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [le_abs_self (K t x), mul_nonneg hci.le a0]
  have s0 : Sm J (fun t x => Real.log (1 + K t x)) :=
    ContDiffOn.log hb.base.1 fun q hq => (hc.trans_le (hK q.1 hq.1 q.2)).ne'
  have h0 : Sm J (fun t x => Real.log (1 + K t x)) ∧ Bd J (fun t x => Real.log (1 + K t x)) ∧
      Sq J (fun t x => Real.log (1 + K t x)) := by
    have hci : 0 < 1 + c⁻¹ := by positivity
    refine ⟨s0, fun S hS hc' => ?_, fun S hS hc' => ?_⟩
    · obtain ⟨C, hC⟩ := h.base.2.1 S hS hc'
      exact ⟨(1 + c⁻¹) * C, fun t ht x => (hle t (hS ht) x).trans (by gcongr; exact hC t ht x)⟩
    · obtain ⟨C, hC⟩ := h.base.2.2 S hS hc'
      refine ⟨(1 + c⁻¹) ^ 2 * C, fun t ht => ?_⟩
      obtain ⟨i, b⟩ := hC t ht
      have hd := i.const_mul ((1 + c⁻¹) ^ 2)
      have hl : ∀ x, Real.log (1 + K t x) ^ 2 ≤ (1 + c⁻¹) ^ 2 * K t x ^ 2 := fun x => by
        rw [← sq_abs, ← sq_abs (K t x), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hle t (hS ht) x) 2
      have hi : Integrable (fun x => Real.log (1 + K t x) ^ 2) volume :=
        hd.mono' ((sm_slice hJ s0 (hS ht)).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hl x)
      refine ⟨hi, (integral_mono hi hd hl).trans ?_⟩
      rw [integral_const_mul]
      gcongr
  cases n with
  | zero => exact h0
  | succ n =>
    have i := (hb.down).inv hJ hc hK
    refine ⟨h0, (LC.mul hJ i h.2.1).congr hJ fun t ht x => ?_, (LC.mul hJ i h.2.2).congr hJ fun t ht x => ?_⟩
    · refine (((h.1.1.hasDt hJ ht x).1.const_add 1).log (hc.trans_le (hK t ht x)).ne').deriv.trans ?_
      field_simp
    · refine (((h.1.1.hasDy hJ ht x).1.const_add 1).log (hc.trans_le (hK t ht x)).ne').deriv.trans ?_
      field_simp

/-! ### The link with `Tame` -/

lemma LC.iter {m j : ℕ} (h : LC J (m + j) K) : LC J 0 (dt^[m] (dy^[j] K)) := by
  have h1 : ∀ (j m : ℕ) (K : ℝ → ℝ → ℝ), LC J (m + j) K → LC J m (dy^[j] K) := by
    intro j
    induction j with
    | zero => exact fun m K h => h
    | succ j ih => exact fun m K h => ih m (dy K) h.2.2
  have h2 : ∀ (m : ℕ) (K : ℝ → ℝ → ℝ), LC J m K → LC J 0 (dt^[m] K) := by
    intro m
    induction m with
    | zero => exact fun K h => h
    | succ m ih => exact fun K h => ih (dt K) h.2.1
  exact h2 m _ (h1 j m K h)

lemma tame_of_LC (h : ∀ n, LC J n K) : Tame J K :=
  ⟨(h 0).1, fun m j S hS hc => (h (m + j)).iter.2.2 S hS hc⟩

end DiffusionWaves.FB
