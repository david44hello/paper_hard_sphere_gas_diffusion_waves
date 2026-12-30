-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Smooth

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

abbrev MeetField := ℝ → ℝ → ℝ

noncomputable def meetSq (v : MeetField) : MeetField :=
  fun t y => v t y ^ 2

noncomputable def meetIntegral (a b : ℝ) (v : MeetField) : ℝ :=
  ∫ t in a..b, ∫ y, v t y

def MeetFinite (a b : ℝ) (v : MeetField) : Prop :=
  (∀ t ∈ Icc a b, Integrable (v t) volume) ∧
    IntervalIntegrable (fun t => ∫ y, v t y) volume a b

def MeetMass (a b : ℝ) (v : MeetField) (M : ℝ) : Prop :=
  ∀ t ∈ Icc a b, Integrable (v t) volume ∧ (∫ y, v t y) ≤ M

def MeetBudget (a b : ℝ) (v : MeetField) (M : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧
    (∫ t in a..b, g t) ≤ M ∧
    ∀ t ∈ Icc a b, Integrable (v t) volume ∧ (∫ y, v t y) ≤ g t

lemma meetBudget_add {a b A B : ℝ} {v w : MeetField}
    (hv : MeetBudget a b v A) (hw : MeetBudget a b w B) :
    MeetBudget a b (v + w) (A + B) := by
  obtain ⟨g, hg, hgA, hvg⟩ := hv
  obtain ⟨k, hk, hkB, hwk⟩ := hw
  refine ⟨fun t => g t + k t, hg.add hk, ?_, ?_⟩
  · rw [intervalIntegral.integral_add hg hk]
    exact add_le_add hgA hkB
  · intro t ht
    obtain ⟨hi, hgi⟩ := hvg t ht
    obtain ⟨hj, hki⟩ := hwk t ht
    refine ⟨hi.add hj, ?_⟩
    change (∫ y, (v t y + w t y)) ≤ g t + k t
    rw [integral_add hi hj]
    exact add_le_add hgi hki

lemma meetBudget_scale {a b A : ℝ} {v : MeetField}
    (c : ℝ) (hc : 0 ≤ c) (hv : MeetBudget a b v A) :
    MeetBudget a b (fun t y => c * v t y) (c * A) := by
  obtain ⟨g, hg, hgA, hvg⟩ := hv
  refine ⟨fun t => c * g t, hg.const_mul c, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgA hc
  · intro t ht
    obtain ⟨hi, hgi⟩ := hvg t ht
    refine ⟨hi.const_mul c, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgi hc

lemma meetBudget_time {a b A M : ℝ} {v : MeetField} {g : ℝ → ℝ}
    (hM : 0 ≤ M) (hv : MeetMass a b v M)
    (hg : IntervalIntegrable g volume a b)
    (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hgA : (∫ t in a..b, g t) ≤ A) :
    MeetBudget a b (fun t y => g t * v t y) (M * A) := by
  refine ⟨fun t => M * g t, hg.const_mul M, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgA hM
  · intro t ht
    obtain ⟨hi, hmi⟩ := hv t ht
    refine ⟨hi.const_mul (g t), ?_⟩
    rw [integral_const_mul]
    change g t * (∫ y, v t y) ≤ M * g t
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hmi (hg₀ t ht)

lemma meetBudget_weight {a b A M : ℝ} {v w : MeetField}
    (hM : 0 ≤ M) (hw : MeetMass a b w M)
    (hw₀ : ∀ t ∈ Icc a b, ∀ y, 0 ≤ w t y)
    (hwM : ∀ t ∈ Icc a b, ∀ y, w t y ≤ M)
    (hv₀ : ∀ t ∈ Icc a b, ∀ y, 0 ≤ v t y)
    (hv : MeetBudget a b v A) :
    MeetBudget a b (w * v) (M * A) := by
  obtain ⟨g, hg, hgA, hvg⟩ := hv
  refine ⟨fun t => M * g t, hg.const_mul M, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgA hM
  · intro t ht
    obtain ⟨hi, hgi⟩ := hvg t ht
    have hj := (hw t ht).1
    have hle : ∀ y, w t y * v t y ≤ M * v t y :=
      fun y => mul_le_mul_of_nonneg_right (hwM t ht y) (hv₀ t ht y)
    have hwi : Integrable (fun y => w t y * v t y) volume := by
      refine (hi.const_mul M).mono'
        (hj.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
      exact Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw₀ t ht y) (hv₀ t ht y))]
        exact hle y
    refine ⟨hwi, ?_⟩
    change (∫ y, w t y * v t y) ≤ M * g t
    calc
      _ ≤ ∫ y, M * v t y := integral_mono hwi (hi.const_mul M) hle
      _ = M * ∫ y, v t y := integral_const_mul _ _
      _ ≤ M * g t := mul_le_mul_of_nonneg_left hgi hM

lemma meetBudget_finish {a b A : ℝ} {v w : MeetField}
    (hab : a ≤ b) (hv : MeetFinite a b v) (hw : MeetBudget a b w A)
    (hle : ∀ t ∈ Icc a b, ∀ y, v t y ≤ w t y) :
    meetIntegral a b v ≤ A := by
  obtain ⟨g, hg, hgA, hwg⟩ := hw
  unfold meetIntegral
  refine le_trans (intervalIntegral.integral_mono_on hab hv.2 hg ?_) hgA
  intro t ht
  exact (integral_mono (hv.1 t ht) (hwg t ht).1 (hle t ht)).trans (hwg t ht).2

lemma meetBudget_enlarge {a b A B : ℝ} {v : MeetField}
    (hv : MeetBudget a b v A) (h : A ≤ B) :
    MeetBudget a b v B := by
  obtain ⟨g, hg, hgA, hvg⟩ := hv
  exact ⟨g, hg, hgA.trans h, hvg⟩

lemma meetBudget_of_finite {a b : ℝ} {v : MeetField}
    (hv : MeetFinite a b v) :
    MeetBudget a b v (meetIntegral a b v) := by
  exact ⟨fun t => ∫ y, v t y, hv.2, le_rfl,
    fun t ht => ⟨hv.1 t ht, le_rfl⟩⟩

lemma meetBudget_mono {a b A : ℝ} {v w : MeetField}
    (hw : MeetBudget a b w A)
    (hi : ∀ t ∈ Icc a b, Integrable (v t) volume)
    (hle : ∀ t ∈ Icc a b, ∀ y, v t y ≤ w t y) :
    MeetBudget a b v A := by
  obtain ⟨g, hg, hgA, hwg⟩ := hw
  refine ⟨g, hg, hgA, ?_⟩
  intro t ht
  exact ⟨hi t ht, (integral_mono (hi t ht) (hwg t ht).1
    (hle t ht)).trans (hwg t ht).2⟩

noncomputable def meetCross (d f e g : MeetField) : MeetField :=
  fun t y => d t y * g t y - e t y * f t y

/-- A conservation law with an integrable source and bounded mass. -/
structure MeetCurrent (a b : ℝ) (d f : MeetField) (M R : ℝ) : Prop where
  smooth_d : ∀ t ∈ Icc a b, ∀ y,
    ContDiffAt ℝ 1 (Function.uncurry d) (t, y)
  smooth_f : ∀ t ∈ Icc a b, ∀ y,
    ContDiffAt ℝ 1 (Function.uncurry f) (t, y)
  nonneg : ∀ t ∈ Icc a b, ∀ y, 0 ≤ d t y
  mass : MeetMass a b d M
  bounded : ∃ D : ℝ, ∀ t ∈ Icc a b, ∀ y, d t y ≤ D
  flux_int : ∃ D : ℝ, MeetBudget a b (fun t y => |f t y|) D
  source : MeetBudget a b (fun t y => |dt d t y + dy f t y|) R

noncomputable def meetLeft (d : MeetField) : MeetField :=
  fun t y => ∫ x in Iic y, d t x

noncomputable def meetRight (e : MeetField) : MeetField :=
  fun t y => ∫ x in Ioi y, e t x

noncomputable def meetPair (d e : MeetField) (t : ℝ) : ℝ :=
  ∫ y, meetLeft d t y * e t y

noncomputable def meetBalance (d f e g : MeetField) : MeetField :=
  fun t y => meetCross d f e g t y +
    meetLeft d t y * (dt e t y + dy g t y) +
    meetRight e t y * (dt d t y + dy f t y)

lemma meet_primitive_bounds {a b M R : ℝ} {d f : MeetField}
    (hd : MeetCurrent a b d f M R) {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ) :
    (0 ≤ meetLeft d t y ∧ meetLeft d t y ≤ M) ∧
    (0 ≤ meetRight d t y ∧ meetRight d t y ≤ M) := by
  obtain ⟨hi, hm⟩ := hd.mass t ht
  have hn : 0 ≤ᵐ[volume] d t :=
    Eventually.of_forall (hd.nonneg t ht)
  constructor
  · exact ⟨integral_nonneg (hd.nonneg t ht),
      (setIntegral_le_integral hi hn).trans hm⟩
  · exact ⟨integral_nonneg (hd.nonneg t ht),
      (setIntegral_le_integral hi hn).trans hm⟩

lemma meet_pair_bounds {a b M N R S : ℝ} {d f e g : MeetField}
    (hM : 0 ≤ M)
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hi : Integrable (fun y => meetLeft d t y * e t y) volume) :
    0 ≤ meetPair d e t ∧ meetPair d e t ≤ M * N := by
  obtain ⟨hie, hme⟩ := he.mass t ht
  constructor
  · exact integral_nonneg fun y =>
      mul_nonneg (meet_primitive_bounds hd ht y).1.1 (he.nonneg t ht y)
  · unfold meetPair
    calc
      _ ≤ ∫ y, M * e t y := by
        refine integral_mono hi (hie.const_mul M) ?_
        intro y
        exact mul_le_mul_of_nonneg_right
          (meet_primitive_bounds hd ht y).1.2 (he.nonneg t ht y)
      _ = M * ∫ y, e t y := integral_const_mul _ _
      _ ≤ M * N := mul_le_mul_of_nonneg_left hme hM

end MeetWork

end DiffusionWaves
