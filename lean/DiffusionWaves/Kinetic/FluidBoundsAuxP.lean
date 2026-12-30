-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxN

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Tactic

@[expose] public section

/-!
# The derivative in the time of the smooth part

A function that is given by an integral along the free paths is, for fixed `x`, the integral of its derivative in the time.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The identity for one characteristic velocity `c`. -/
lemma transport_id {S h h' : ℝ → ℝ → ℝ} {a t c K : ℝ} (hat : a ≤ t) (mS : Measurable (Function.uncurry S)) (mh' : Measurable (Function.uncurry h'))
    (bS : ∀ r ∈ Icc a t, ∀ x, |S r x| ≤ K) (bh' : ∀ r ∈ Icc a t, ∀ x, |h' r x| ≤ K)
    (hh : ∀ r ∈ Icc a t, ∀ x, h r x = ∫ q in a..r, S q (x - (r - q) * c)) (hd : ∀ r ∈ Icc a t, ∀ x, HasDerivAt (h r) (h' r x) x)
    (hc : ∀ r ∈ Icc a t, Continuous (h' r)) : ∀ᵐ x, h t x = ∫ r in a..t, (S r x - c * h' r x) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (bS a ⟨le_rfl, hat⟩ 0)
  have tt : t ∈ Icc a t := ⟨hat, le_rfl⟩
  have fin : ∀ x y : ℝ, volume (Ioc x y) < ⊤ := fun x y => measure_Ioc_lt_top
  have mSr : ∀ r, Measurable (S r) := fun r => mS.comp measurable_prodMk_left
  have iS : ∀ r ∈ Icc a t, ∀ x y : ℝ, IntervalIntegrable (S r) volume x y := by
    intro r hr x y
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (g := fun _ => K) (integrableOn_const (by simp [uIoc])) (mSr r).aestronglyMeasurable (Eventually.of_forall fun q => bS r hr q)
  set P : ℝ → ℝ → ℝ := fun r y => ∫ q in (0 : ℝ)..y, S r q with hP
  have dP : ∀ r ∈ Icc a t, ∀ x y : ℝ, (∫ q in x..y, S r q) = P r y - P r x := fun r hr x y => by
    simp only [hP]
    rw [intervalIntegral.integral_interval_sub_left (iS r hr 0 y) (iS r hr 0 x)]
  -- the time integral of `h` at a fixed point
  have key : ∀ X : ℝ, c * (∫ r in a..t, h r X) = ∫ q in a..t, (P q X - P q (X - (t - q) * c)) := by
    intro X
    have e1 : ∀ r ∈ Ioc a t, h r X = ∫ q in Ioc a t, (if q ≤ r then S q (X - (r - q) * c) else 0) := by
      intro r hr
      rw [hh r ⟨hr.1.le, hr.2⟩, intervalIntegral.integral_of_le hr.1.le, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [indicator, mem_Ioc]
      by_cases h1 : a < q
      · by_cases h2 : q ≤ r
        · simp [h1, h2, h2.trans hr.2]
        · simp [h1, h2]
      · simp [h1]
    have mF : Measurable fun z : ℝ × ℝ => if z.2 ≤ z.1 then S z.2 (X - (z.1 - z.2) * c) else 0 :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (mS.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (z.2, X - (z.1 - z.2) * c))) measurable_const
    have iF : Integrable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then S z.2 (X - (z.1 - z.2) * c) else 0)
        ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
      have h1 : IntegrableOn (fun _ : ℝ × ℝ => K) (Ioc a t ×ˢ Ioc a t) (volume.prod volume) :=
        integrableOn_const (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (fin _ _) (fin _ _)).ne)
      rw [Measure.prod_restrict]
      refine Integrable.mono' h1 mF.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      rw [Real.norm_eq_abs]
      split_ifs
      · exact bS q.2 ⟨hq.2.1.le, hq.2.2⟩ _
      · rw [abs_zero]; exact hK
    rw [intervalIntegral.integral_of_le hat, setIntegral_congr_fun measurableSet_Ioc e1, integral_integral_swap iF, ← integral_const_mul,
      intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    have hqI : q ∈ Icc a t := ⟨hq.1.le, hq.2⟩
    have e2 : (∫ r in Ioc a t, (if q ≤ r then S q (X - (r - q) * c) else 0)) = ∫ r in q..t, S q (X - (r - q) * c) := by
      rw [intervalIntegral.integral_of_le hq.2, ← integral_Icc_eq_integral_Ioc (x := q), ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [indicator, mem_Ioc, mem_Icc]
      by_cases h2 : q ≤ r
      · by_cases h3 : r ≤ t
        · simp [h2, h3, hq.1.trans_le h2]
        · simp [h3]
      · simp [h2]
    rw [e2, ← dP q hqI]
    have e3 : ∀ r, X - (r - q) * c = (X + q * c) - c * r := fun r => by ring
    simp only [e3]
    have h1 := intervalIntegral.smul_integral_comp_sub_mul (a := q) (b := t) (f := S q) c (X + q * c)
    rw [smul_eq_mul] at h1
    rw [h1]
    congr 1 <;> ring
  -- the integral over an interval of `x`
  have mh : ∀ r ∈ Icc a t, Continuous (h r) := fun r hr => continuous_iff_continuousAt.mpr fun x => (hd r hr x).continuousAt
  have mR : Measurable fun z : ℝ × ℝ => S z.1 z.2 - c * h' z.1 z.2 := mS.sub (mh'.const_mul c)
  set R : ℝ → ℝ := fun x => ∫ r in a..t, (S r x - c * h' r x) with hR
  have mRx : Measurable R := by
    have : R = fun x => ∫ r in Ioc a t, (S r x - c * h' r x) := by funext x; simp only [hR]; rw [intervalIntegral.integral_of_le hat]
    rw [this]
    exact ((mR.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a t))).measurable
  have bRz : ∀ r ∈ Icc a t, ∀ x, |S r x - c * h' r x| ≤ K + |c| * K := fun r hr x => by
    refine (abs_sub _ _).trans (add_le_add (bS r hr x) ?_)
    rw [abs_mul]
    gcongr
    exact bh' r hr x
  have bR : ∀ x, |R x| ≤ (K + |c| * K) * |t - a| := fun x => by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [uIoc_of_le hat] at hr
    exact bRz r ⟨hr.1.le, hr.2⟩ x
  have iR : ∀ x y : ℝ, IntervalIntegrable R volume x y := fun x y => by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (g := fun _ => (K + |c| * K) * |t - a|) (integrableOn_const (by simp [uIoc])) mRx.aestronglyMeasurable (Eventually.of_forall bR)
  have eq0 : ∀ x₀ y : ℝ, x₀ ≤ y → (∫ x in x₀..y, (h t x - R x)) = 0 := by
    intro x₀ y hy
    have f1 : (∫ x in x₀..y, h t x) = ∫ q in a..t, (P q (y - (t - q) * c) - P q (x₀ - (t - q) * c)) := by
      simp only [hh t tt]
      have mF : Measurable fun z : ℝ × ℝ => S z.2 (z.1 - (t - z.2) * c) :=
        mS.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (z.2, z.1 - (t - z.2) * c))
      have iF : Integrable (fun z : ℝ × ℝ => S z.2 (z.1 - (t - z.2) * c)) ((volume.restrict (Ioc x₀ y)).prod (volume.restrict (Ioc a t))) := by
        have h1 : IntegrableOn (fun _ : ℝ × ℝ => K) (Ioc x₀ y ×ˢ Ioc a t) (volume.prod volume) :=
          integrableOn_const (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (fin _ _) (fin _ _)).ne)
        rw [Measure.prod_restrict]
        refine Integrable.mono' h1 mF.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
        exact bS q.2 ⟨hq.2.1.le, hq.2.2⟩ _
      simp only [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hy]
      rw [integral_integral_swap iF]
      refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
      rw [← intervalIntegral.integral_of_le hy, intervalIntegral.integral_comp_sub_right (S q) ((t - q) * c), dP q ⟨hq.1.le, hq.2⟩]
    have f2 : (∫ x in x₀..y, R x) = ∫ q in a..t, ((P q y - P q x₀) - c * (h q y - h q x₀)) := by
      simp only [hR, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hy]
      have iF : Integrable (fun z : ℝ × ℝ => S z.2 z.1 - c * h' z.2 z.1) ((volume.restrict (Ioc x₀ y)).prod (volume.restrict (Ioc a t))) := by
        have h1 : IntegrableOn (fun _ : ℝ × ℝ => K + |c| * K) (Ioc x₀ y ×ˢ Ioc a t) (volume.prod volume) :=
          integrableOn_const (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (fin _ _) (fin _ _)).ne)
        rw [Measure.prod_restrict]
        refine Integrable.mono' h1 (mR.comp measurable_swap).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
        exact bRz q.2 ⟨hq.2.1.le, hq.2.2⟩ _
      rw [integral_integral_swap iF]
      refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
      have hqI : q ∈ Icc a t := ⟨hq.1.le, hq.2⟩
      have j2 : IntervalIntegrable (h' q) volume x₀ y := (hc q hqI).intervalIntegrable _ _
      rw [← intervalIntegral.integral_of_le hy, intervalIntegral.integral_sub (iS q hqI x₀ y) (j2.const_mul c), dP q hqI,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd q hqI x) j2]
    -- integrability in the time
    have mP : ∀ w : ℝ → ℝ, Measurable w → ∀ W : ℝ, (∀ q ∈ Icc a t, |w q| ≤ W) → IntervalIntegrable (fun q => P q (w q)) volume a t := by
      intro w hw W hW
      have m1 : Measurable fun q => P q (w q) := by
        have e : (fun q => P q (w q)) = fun q => (∫ z, (if 0 < z ∧ z ≤ w q then S q z else 0)) - ∫ z, (if w q < z ∧ z ≤ 0 then S q z else 0) := by
          funext q
          simp only [hP, intervalIntegral]
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          simp only [indicator, mem_Ioc]
        rw [e]
        refine Measurable.sub ?_ ?_
        · have : Measurable fun z : ℝ × ℝ => if 0 < z.2 ∧ z.2 ≤ w z.1 then S z.1 z.2 else 0 :=
            Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (hw.comp measurable_fst)))
              mS measurable_const
          exact this.stronglyMeasurable.integral_prod_right'.measurable
        · have : Measurable fun z : ℝ × ℝ => if w z.1 < z.2 ∧ z.2 ≤ 0 then S z.1 z.2 else 0 :=
            Measurable.ite ((measurableSet_lt (hw.comp measurable_fst) measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
              mS measurable_const
          exact this.stronglyMeasurable.integral_prod_right'.measurable
      rw [intervalIntegrable_iff, uIoc_of_le hat]
      refine Integrable.mono' (g := fun _ => K * W) (integrableOn_const (fin _ _).ne) m1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      have hqI : q ∈ Icc a t := ⟨hq.1.le, hq.2⟩
      simp only [hP]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => bS q hqI z).trans ?_
      rw [sub_zero]
      gcongr
      exact hW q hqI
    have bw : ∀ X : ℝ, ∀ q ∈ Icc a t, |X - (t - q) * c| ≤ |X| + (t - a) * |c| := fun X q hq => by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by linarith [hq.2])]
      gcongr
      exact hq.1
    have p1 := mP (fun q => y - (t - q) * c) (by fun_prop) _ (bw y)
    have p2 := mP (fun q => x₀ - (t - q) * c) (by fun_prop) _ (bw x₀)
    have p3 := mP (fun _ => y) measurable_const |y| fun _ _ => le_rfl
    have p4 := mP (fun _ => x₀) measurable_const |x₀| fun _ _ => le_rfl
    have ih : ∀ X : ℝ, IntervalIntegrable (fun q => c * h q X) volume a t := by
      intro X
      have e1 : ∀ r ∈ Ioc a t, h r X = ∫ q in Ioc a t, (if q ≤ r then S q (X - (r - q) * c) else 0) := by
        intro r hr
        rw [hh r ⟨hr.1.le, hr.2⟩, intervalIntegral.integral_of_le hr.1.le, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [indicator, mem_Ioc]
        by_cases h1 : a < q
        · by_cases h2 : q ≤ r
          · simp [h1, h2, h2.trans hr.2]
          · simp [h1, h2]
        · simp [h1]
      have mF : Measurable fun z : ℝ × ℝ => if z.2 ≤ z.1 then S z.2 (X - (z.1 - z.2) * c) else 0 :=
        Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          (mS.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (z.2, X - (z.1 - z.2) * c))) measurable_const
      have m2 := (mF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a t))).measurable
      refine IntervalIntegrable.const_mul ?_ c
      rw [intervalIntegrable_iff, uIoc_of_le hat]
      refine Integrable.mono' (g := fun _ => K * (t - a)) (integrableOn_const (fin _ _).ne) ?_ ?_
      · refine m2.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (e1 r hr).symm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [hh r ⟨hr.1.le, hr.2⟩]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun z hz => ?_).trans ?_
        · rw [uIoc_of_le hr.1.le] at hz
          exact bS z ⟨hz.1.le, hz.2.trans hr.2⟩ _
        · rw [abs_of_pos (by linarith [hr.1])]
          gcongr
          exact hr.2
    have k1 := key y
    have k0 := key x₀
    rw [intervalIntegral.integral_sub ((mh t tt).intervalIntegrable _ _) (iR x₀ y), f1, f2]
    rw [← intervalIntegral.integral_const_mul] at k1 k0
    rw [intervalIntegral.integral_sub p3 p1] at k1
    rw [intervalIntegral.integral_sub p4 p2] at k0
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub p1 p2, intervalIntegral.integral_sub (p3.sub p4) ((ih y).sub (ih x₀)), intervalIntegral.integral_sub p3 p4,
      intervalIntegral.integral_sub (ih y) (ih x₀)]
    linarith
  have mD : Measurable fun x => h t x - R x := (mh t tt).measurable.sub mRx
  have lD : LocallyIntegrable (fun x => h t x - R x) volume :=
    (mh t tt).locallyIntegrable.sub ((locallyIntegrable_const ((K + |c| * K) * |t - a|)).mono mRx.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (bR x).trans (le_abs_self _)))
  have zero : (fun y : ℝ => ∫ x in (0 : ℝ)..y, (h t x - R x)) = fun _ => 0 := by
    funext y
    rcases le_total 0 y with hy | hy
    · exact eq0 0 y hy
    · rw [intervalIntegral.integral_symm, eq0 y 0 hy, neg_zero]
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral lD] with x hx
  have h1 := hx 0
  rw [zero] at h1
  have := h1.unique (hasDerivAt_const x (0 : ℝ))
  exact sub_eq_zero.mp this

/-! ### The smooth part -/

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

lemma Ds_jm : Jm (Dg a T s 0) := jm_cut hS.meas_s a T

lemma Ds_le (hγ : 0 < γ) (hC : 0 ≤ C) (t x : ℝ) (v : Vec3) : |Dg a T s 0 t x v| ≤ C := by
  by_cases ht : t ∈ Icc a T
  · rw [Dg_mem ht]
    refine (hS.s_sup t ⟨ht.1, ht.2.trans_lt hT.2⟩ x v).trans (mul_le_of_le_one_right hC ?_)
    rw [Real.exp_le_one_iff]
    nlinarith [ht.1]
  · rw [Dg_notMem ht, abs_zero]; exact hC

lemma Ds_pg (hγ : 0 < γ) (hC : 0 ≤ C) (t x : ℝ) : Pg 0 (Dg a T s 0 t x) :=
  ⟨(Ds_jm hS hT).slice t x, C, fun v => by rw [pow_zero, mul_one]; exact Ds_le hS hT hγ hC t x v⟩

lemma Tc_jm : Jm (Tc a T g s) := jm_TT (Dg_jm hS hT 0) (Dg_jm hS hT 1) (Ds_jm hS hT)

lemma Tc_le (hγ : 0 < γ) (hC : 0 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ t x v, |Tc a T g s t x v| ≤ K * ang v ∧ |ee (Dg a T g 0 t x) v + Dg a T s 0 t x v| ≤ K * ang v ∧
    |Dg a T g 1 t x v| ≤ K * ang v := by
  obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
  obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
  obtain ⟨CL, hCL, hL⟩ := lop_le
  obtain ⟨CG, hCG, hGm⟩ := gam_le
  have p0 := (h0 0 0).nonneg
  have p1 := (h1 0 0).nonneg
  refine ⟨CL * B₀ + CG * B₀ * B₀ + C + B₁, by positivity, fun t x v => ?_⟩
  have hv := one_le_ang v
  have a1 := hL B₀ _ (h0 t x) v
  have a2 := hGm B₀ B₀ _ _ (h0 t x) (h0 t x) v
  have a3 := Ds_le hS hT hγ hC t x v
  have a4 := (h1 t x).le v
  have a5 : |v 0 * Dg a T g 1 t x v| ≤ ang v * B₁ := abs_mul_le' (co_le v 0) a4
  have a6 : C ≤ C * ang v := le_mul_of_one_le_right hC hv
  have a7 : B₁ ≤ B₁ * ang v := le_mul_of_one_le_right p1 hv
  have hv0 := ang_pos v
  have e1 : |ee (Dg a T g 0 t x) v + Dg a T s 0 t x v| ≤ (CL * B₀ + CG * B₀ * B₀ + C) * ang v := by
    unfold ee
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have q1 : 0 ≤ CL * B₀ * ang v := by positivity
  have q2 : 0 ≤ CG * B₀ * B₀ * ang v := by positivity
  refine ⟨?_, by linarith, by linarith⟩
  unfold Tc TT
  exact (abs_sub _ _).trans (by linarith)

/-- For almost every `x` the smooth part is the integral of its derivative in the time. -/
lemma g_time (hγ : 0 < γ) (hC : 0 ≤ C) {t : ℝ} (ht : t ∈ Icc a T) (v : Vec3) :
    ∀ᵐ x : ℝ, Dg a T g 0 t x v = ∫ r in a..t, Tc a T g s r x v := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  have mee : Jm fun t x => ee (Dg a T g 0 t x) := by
    have hsM : Jm fun _ _ => sM := measurable_sM.comp (by fun_prop)
    have h1 := jm_Gam hsM (Dg_jm hS hT 0)
    have h2 := jm_Gam (Dg_jm hS hT 0) (Dg_jm hS hT 0)
    unfold Jm at *
    unfold ee
    simp only [Lop_eq]
    exact (h1.const_mul 2).add h2
  have sl : ∀ {h : ℝ → ℝ → Vec3 → ℝ}, Jm h → Measurable (Function.uncurry fun t x => h t x v) := fun hh =>
    hh.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, ((q.2, v) : Phase)))
  have mem : ∀ r ∈ Icc a t, r ∈ Icc a T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have key := transport_id (S := fun r x => ee (Dg a T g 0 r x) v + Dg a T s 0 r x v) (h := fun r x => Dg a T g 0 r x v)
    (h' := fun r x => Dg a T g 1 r x v) (c := v 0) (K := K * ang v) ht.1 ((sl mee).add (sl (Ds_jm hS hT))) (sl (Dg_jm hS hT 1))
    (fun r _ x => (hb r x v).2.1) (fun r _ x => (hb r x v).2.2) (fun r hr x => ?_) (fun r _ x => Dg_deriv hS hT 0 r x v)
    (fun r _ => (Dg_smooth hS hT 1 r v).continuous)
  · filter_upwards [key] with x hx
    rw [hx]
    rfl
  · have hrb : r ∈ Ico a b := ⟨hr.1, (mem r hr).2.trans_lt hT.2⟩
    have h1 := (hS.eq (x - (r - a) * v 0) v r hrb).2
    rw [sub_add_cancel] at h1
    rw [Dg_mem (mem r hr)]
    simp only [Function.iterate_zero, id]
    rw [h1]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le hr.1] at hq
    have hq' : q ∈ Icc a T := mem q ⟨hq.1, hq.2.trans hr.2⟩
    have e : x - (r - a) * v 0 + (q - a) * v 0 = x - (r - q) * v 0 := by ring
    simp only [e, Dg_mem hq', Function.iterate_zero, id, ee]

end Kin

end DiffusionWaves.FB
