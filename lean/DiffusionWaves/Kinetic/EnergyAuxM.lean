-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxL

import Mathlib.Tactic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# The derivatives in the time of the norms
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

lemma ae_snd {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) : ∀ᵐ z : Phase, P z.2 := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae h

lemma ae_fst {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) : ∀ᵐ z : Phase, P z.1 := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae h

lemma jm_r {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (x : ℝ) (v : Vec3) : Measurable fun r => h r x v :=
  Measurable.comp (g := fun q : ℝ × Phase => h q.1 q.2.1 q.2.2) hh (by fun_prop : Measurable fun r : ℝ => (r, ((x, v) : Phase)))

lemma jm_rv {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (x : ℝ) : Measurable fun q : ℝ × Vec3 => h q.1 x q.2 :=
  Measurable.comp (g := fun q : ℝ × Phase => h q.1 q.2.1 q.2.2) hh (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1, ((x, q.2) : Phase)))

/-- The moments of a function that is an integral in the time. -/
lemma ml_time {a T : ℝ} {u u' : ℝ → ℝ → Vec3 → ℝ} (tT : TN a T 0 u') (rep : ∀ᵐ v : Vec3, ∀ x, ∀ t ∈ Icc a T, u t x v = ∫ r in a..t, u' r x v) :
    ∀ᵐ x : ℝ, ∀ i, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => ml (u' r x) i) volume a t ∧ ml (u t x) i = ∫ r in a..t, ml (u' r x) i := by
  have mT := tT.1
  have hfin : ∀ᵐ x : ℝ, ∫⁻ r in Ioc a T, nn 0 (u' r x) < ⊤ := by
    have mn := jm_nn mT 0
    have h1 : ∫⁻ x : ℝ, ∫⁻ r in Ioc a T, nn 0 (u' r x) < ⊤ := by
      rw [lintegral_lintegral_swap (f := fun x r => nn 0 (u' r x)) (mn.comp measurable_swap).aemeasurable]
      exact tT.2
    exact ae_lt_top (mn.comp measurable_swap).lintegral_prod_right' h1.ne
  filter_upwards [hfin] with x hx i t ht
  have hsub : Ioc a t ⊆ Ioc a T := Ioc_subset_Ioc_right ht.2
  have m1 : Measurable fun q : ℝ × Vec3 => u' q.1 x q.2 :=
    jm_rv mT x
  have m2 : Measurable fun q : ℝ × Vec3 => sM q.2 * pp i q.2 := (measurable_sM.mul (pg_pp i).1).comp measurable_snd
  have i1 : Integrable (fun q : ℝ × Vec3 => u' q.1 x q.2 ^ 2) ((volume.restrict (Ioc a T)).prod volume) := by
    refine ⟨(m1.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => sq_nonneg _), lintegral_prod _ (m1.pow_const 2).ennreal_ofReal.aemeasurable]
    unfold nn at hx
    simpa only [pow_zero, one_mul] using hx
  have i2 : Integrable (fun q : ℝ × Vec3 => (1 : ℝ) * (sM q.2 * pp i q.2) ^ 2) ((volume.restrict (Ioc a T)).prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc a T)) := integrable_const _
    have h2 : Integrable (fun v : Vec3 => (sM v * pp i v) ^ 2) volume := by
      have := nn_int (measurable_sM.mul (pg_pp i).1) ((pg_pp i).nn 0)
      simpa only [pow_zero, one_mul, Pi.mul_apply] using this
    exact h1.mul_prod h2
  have i3 : Integrable (fun q : ℝ × Vec3 => sM q.2 * (pp i q.2 * u' q.1 x q.2)) ((volume.restrict (Ioc a T)).prod volume) := by
    refine (i1.add i2).mono' ?_ (Eventually.of_forall fun q => ?_)
    · have := (m2.mul m1).aestronglyMeasurable (μ := (volume.restrict (Ioc a T)).prod (volume : Measure Vec3))
      refine this.congr (Eventually.of_forall fun q => ?_)
      simp only [Pi.mul_apply]; ring
    · simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, ← mul_assoc, abs_le]
      constructor <;> nlinarith [sq_nonneg (sM q.2 * pp i q.2 + u' q.1 x q.2), sq_nonneg (sM q.2 * pp i q.2 - u' q.1 x q.2),
        sq_nonneg (sM q.2 * pp i q.2), sq_nonneg (u' q.1 x q.2)]
  have i4 : Integrable (fun q : ℝ × Vec3 => sM q.2 * (pp i q.2 * u' q.1 x q.2)) ((volume.restrict (Ioc a t)).prod volume) :=
    i3.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  constructor
  · rw [intervalIntegrable_iff, uIoc_of_le ht.1]
    exact i4.integral_prod_left
  · rw [intervalIntegral.integral_of_le ht.1]
    unfold ml
    rw [integral_integral_swap (f := fun r v => sM v * (pp i v * u' r x v)) i4]
    refine integral_congr_ae ?_
    filter_upwards [rep] with v hv
    rw [hv x t ht, intervalIntegral.integral_of_le ht.1, ← integral_const_mul, ← integral_const_mul]

/-- The derivative in the time of the derivative in the time. -/
noncomputable def Ut (a T : ℝ) (g s s' : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : ℝ → Vec3 → ℝ := Uz (zg a T g r) (zg a T s r) (s' r)

/-- At the velocity `v` the function `z_j` is the integral of its derivative in the time. -/
def Rp (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (j : ℕ) (v : Vec3) : Prop :=
  ∀ x, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => Tt a T g s j r x v) volume a t ∧ Dg a T g j t x v = ∫ r in a..t, Tt a T g s j r x v

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

lemma T_meas (j : ℕ) (x : ℝ) (v : Vec3) : Measurable fun r => Tt a T g s j r x v :=
  jm_r (T_jm hS hT j) x v

lemma rep_zero (hγ : 0 < γ) (hC : 1 ≤ C) (v : Vec3) : Rp a T g s 0 v := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ (by linarith)
  intro x t ht
  have hi : ∀ x, IntervalIntegrable (fun r => Tt a T g s 0 r x v) volume a t := fun x => by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (g := fun _ => K * ang v) (integrableOn_const (by simp [uIoc])) (T_meas hS hT 0 x v).aestronglyMeasurable
      (Eventually.of_forall fun r => (hb r x v).1)
  refine ⟨hi x, ?_⟩
  have h1 := g_time hS hT hγ (by linarith) ht v
  have c1 : Continuous fun x => Dg a T g 0 t x v := (Dg_smooth hS hT 0 t v).continuous
  have c2 : Continuous fun x => ∫ r in a..t, Tt a T g s 0 r x v :=
    intervalIntegral.continuous_of_dominated_interval (bound := fun _ => K * ang v) (fun x => (T_meas hS hT 0 x v).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun r _ => (hb r x v).1) intervalIntegrable_const
      (Eventually.of_forall fun r _ => continuous_iff_continuousAt.mpr fun x => (T_deriv hS hT 0 (by norm_num) r x v).continuousAt)
  exact congrFun ((Continuous.ae_eq_iff_eq volume c1 c2).mp h1) x

lemma rep_step (j : ℕ) (hj : j ≤ 2) {v : Vec3} (h : Rp a T g s j v) (hβ : ∃ β : ℝ → ℝ, IntegrableOn β (Ioc a T) volume ∧
    ∀ᵐ r ∂(volume.restrict (Ioc a T)), ∀ x, |Dg a T s (j + 1) r x v| ≤ β r) : Rp a T g s (j + 1) v := by
  obtain ⟨β, iβ, bβ⟩ := hβ
  obtain ⟨K, hK, hb⟩ := T_bd hS hT (j + 1)
  intro x t ht
  have hsub : Ioc a t ⊆ Ioc a T := Ioc_subset_Ioc_right ht.2
  have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := t) (s := univ) (x₀ := x)
    (F := fun x r => Tt a T g s j r x v) (F' := fun x r => Tt a T g s (j + 1) r x v) (bound := fun r => K * ang v + β r) univ_mem
    (Eventually.of_forall fun y => (T_meas hS hT j y v).aestronglyMeasurable) (h x t ht).1 (T_meas hS hT (j + 1) x v).aestronglyMeasurable ?_ ?_
    (Eventually.of_forall fun r _ y _ => T_deriv hS hT j hj r y v)
  · refine ⟨h1.1, ?_⟩
    have e : (fun x => Dg a T g j t x v) = fun x => ∫ r in a..t, Tt a T g s j r x v := funext fun y => (h y t ht).2
    have h2 := Dg_deriv hS hT j t x v
    rw [e] at h2
    exact h2.unique h1.2
  · rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) bβ] with r hr y _
    exact (hb r y v).trans (by linarith [hr y])
  · rw [intervalIntegrable_iff, uIoc_of_le ht.1]
    exact (integrableOn_const (by simp)).add (iβ.mono_set hsub)

lemma rep_ae (hγ : 0 < γ) (hC : 1 ≤ C) : ∀ᵐ v : Vec3, ∀ j ≤ 3, Rp a T g s j v := by
  filter_upwards [s_sup_ae hS hT hγ hC 1 (by norm_num), s_sup_ae hS hT hγ hC 2 (by norm_num), s_sup_ae hS hT hγ hC 3 le_rfl] with v h1 h2 h3
  have r0 := rep_zero hS hT hγ hC v
  have r1 := rep_step hS hT 0 (by norm_num) r0 h1
  have r2 := rep_step hS hT 1 (by norm_num) r1 h2
  have r3 := rep_step hS hT 2 (by norm_num) r2 h3
  intro j hj
  interval_cases j
  exacts [r0, r1, r2, r3]

/-- The moments are integrals in the time. -/
lemma ml_rep (hγ : 0 < γ) (hC : 1 ≤ C) (j : ℕ) (hj : j ≤ 3) : ∀ᵐ x : ℝ, ∀ i, ∀ t ∈ Icc a T,
    IntervalIntegrable (fun r => ml (Tt a T g s j r x) i) volume a t ∧ ml (Dg a T g j t x) i = ∫ r in a..t, ml (Tt a T g s j r x) i := by
  refine ml_time (T_tn hS hT hγ hC (n := 0) (by norm_num) j (by omega)) ?_
  filter_upwards [rep_ae hS hT hγ hC] with v hv x t ht
  exact (hv j hj x t ht).2

lemma SX_rep (hγ : 0 < γ) (hC : 1 ≤ C) (κ : ℝ) (j : ℕ) (hj : j ≤ 3) : ∀ᵐ x : ℝ, ∀ v, ∀ t ∈ Icc a T,
    IntervalIntegrable (fun r => SX κ (Tt a T g s j r) x v) volume a t ∧
      SX κ (zg a T g t j) x v = SX κ (zg a T g a j) x v + ∫ r in a..t, SX κ (Tt a T g s j r) x v := by
  filter_upwards [ml_rep hS hT hγ hC j hj] with x hx v t ht
  have ha : ∀ i, ml (zg a T g a j x) i = 0 := fun i => by
    have := (hx i a (left_mem_Icc.mpr (ht.1.trans ht.2))).2
    rw [intervalIntegral.integral_same] at this
    exact this
  unfold SX
  simp only [Sop_lin, ha, zero_mul, Finset.sum_const_zero, zero_add]
  have i1 : ∀ i ∈ (Finset.univ : Finset (Fin 9)), IntervalIntegrable (fun r => ml (Tt a T g s j r x) i * (sM v * coS κ v i)) volume a t :=
    fun i _ => (hx i t ht).1.mul_const _
  have i2 := IntervalIntegrable.sum (Finset.univ : Finset (Fin 9)) i1
  refine ⟨i2.congr fun r _ => by simp only [Finset.sum_apply], ?_⟩
  rw [intervalIntegral.integral_finsetSum i1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_mul_const]
  congr 1
  exact (hx i t ht).2

/-- The derivative in the time is an integral in the time. -/
lemma T_rep (hγ : 0 < γ) (hC : 1 ≤ C) {s' : ℝ → ℝ → Vec3 → ℝ}
    (hs' : ∀ t ∈ Ico a b, ∀ x v, IntervalIntegrable (fun r => s' r x v) volume a t ∧ s t x v = s a x v + ∫ r in a..t, s' r x v) {v : Vec3}
    (h1 : Rp a T g s 1 v) (x t : ℝ) (ht : t ∈ Icc a T) : IntervalIntegrable (fun r => Ut a T g s s' r x v) volume a t ∧
      Tt a T g s 0 t x v = s a x v + ∫ r in a..t, Ut a T g s s' r x v := by
  obtain ⟨K₁, hK₁, k₁⟩ := Tc_le hS hT hγ (by linarith)
  obtain ⟨B, hB⟩ := Dg_dc hS hT 0
  obtain ⟨Ks, hKs, hs⟩ := dc_sM
  have B0 : 0 ≤ B := (hB 0 0).nonneg
  set K := K₁ + B + Ks with hK
  have K0 : 0 ≤ K := by positivity
  have a1 := one_le_ang
  have sl : ∀ {h : ℝ → ℝ → Vec3 → ℝ}, Jm h → Measurable (Function.uncurry fun r => h r x) := fun hh => jm_rv hh x
  have bT : ∀ r w, |Tt a T g s 0 r x w| ≤ K * ang w := fun r w => (k₁ r x w).1.trans (by
    have := ang_pos w
    gcongr; linarith)
  have bD : ∀ r w, |Dg a T g 0 r x w| ≤ K * ang w := fun r w => ((hB r x).le w).trans (by nlinarith [a1 w])
  have bs : ∀ (r : ℝ) (w : Vec3), |sM w| ≤ K * ang w := fun r w => (hs.le w).trans (by nlinarith [a1 w])
  have b0 : ∀ (r : ℝ) (w : Vec3), |(0 : ℝ)| ≤ K * ang w := fun r w => by have := ang_pos w; rw [abs_zero]; positivity
  have eD : ∀ w, ∀ r ∈ Icc a t, Dg a T g 0 r x w = Dg a T g 0 a x w + ∫ q in a..r, Tt a T g s 0 q x w := fun w r hr => by
    rw [g_a hS (hr.1.trans (hr.2.trans ht.2)), zero_add]
    exact (rep_zero hS hT hγ hC w x r ⟨hr.1, hr.2.trans ht.2⟩).2
  obtain ⟨g1, g2⟩ := Gam_time ht.1 K0 (h₁ := fun _ => sM) (h₁' := fun _ _ => 0) (h₂ := fun r => Dg a T g 0 r x) (h₂' := fun r => Tt a T g s 0 r x)
    (measurable_sM.comp measurable_snd) measurable_const (sl (Dg_jm hS hT 0)) (sl (T_jm hS hT 0)) bs b0 bD bT (fun w r hr => by simp) eD v
  obtain ⟨g3, g4⟩ := Gam_time ht.1 K0 (h₁ := fun r => Dg a T g 0 r x) (h₁' := fun r => Tt a T g s 0 r x) (h₂ := fun r => Dg a T g 0 r x)
    (h₂' := fun r => Tt a T g s 0 r x) (sl (Dg_jm hS hT 0)) (sl (T_jm hS hT 0)) (sl (Dg_jm hS hT 0)) (sl (T_jm hS hT 0)) bD bT bD bT eD eD v
  obtain ⟨g5, g6⟩ := hs' t ⟨ht.1, ht.2.trans_lt hT.2⟩ x v
  obtain ⟨g7, g8⟩ := h1 x t ht
  have ea : Dg a T g 0 a x = fun _ => 0 := funext fun w => g_a hS (ht.1.trans ht.2) 0 x w
  have z1 : Gam sM (Dg a T g 0 a x) v = 0 := by rw [ea, Gam_symm (fun _ => 0) sM, Gam_zero_left]
  have z2 : Gam (Dg a T g 0 a x) (Dg a T g 0 a x) v = 0 := by rw [ea, Gam_zero_left]
  simp only [z1, z2, zero_add] at g2 g4
  have e : ∀ r, 2 * (Gam (fun _ => 0) (Dg a T g 0 r x) v + Gam sM (Tt a T g s 0 r x) v) +
      (Gam (Tt a T g s 0 r x) (Dg a T g 0 r x) v + Gam (Dg a T g 0 r x) (Tt a T g s 0 r x) v) + s' r x v - v 0 * Tt a T g s 1 r x v =
      Ut a T g s s' r x v := fun r => by
    rw [Gam_zero_left, Gam_symm (Dg a T g 0 r x) (Tt a T g s 0 r x)]
    change _ = Lop (Tt a T g s 0 r x) v + 2 * Gam (Dg a T g 0 r x) (Tt a T g s 0 r x) v + s' r x v - v 0 * Tt a T g s 1 r x v
    rw [Lop_eq]; ring
  have j12 := (g1.const_mul 2).add g3
  have j123 := j12.add g5
  have j4 := g7.const_mul (v 0)
  refine ⟨(j123.sub j4).congr fun r _ => e r, ?_⟩
  rw [← intervalIntegral.integral_congr fun r _ => e r, intervalIntegral.integral_sub j123 j4, intervalIntegral.integral_add j12 g5,
    intervalIntegral.integral_add (g1.const_mul 2) g3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← g2, ← g4, ← g8]
  change Lop (Dg a T g 0 t x) v + Gam (Dg a T g 0 t x) (Dg a T g 0 t x) v + Dg a T s 0 t x v - v 0 * Dg a T g 1 t x v = _
  have : Dg a T s 0 t x v = s t x v := by rw [Dg_mem ht]; rfl
  rw [this, g6, Lop_eq]; ring

lemma U_ti (hγ : 0 < γ) (hC : 1 ≤ C) {s' : ℝ → ℝ → Vec3 → ℝ} (ms' : Jm s')
    (hs' : ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (s' t z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C * roughSq p d₁ t) :
    TI a T (Ut a T g s s') := by
  have t0 := T_tn hS hT hγ hC (n := 1) le_rfl 0 (by norm_num)
  have t1 := T_tn hS hT hγ hC (n := 1) le_rfl 1 (by norm_num)
  have hs : TN a T 0 s' := by
    refine ⟨ms', lt_of_le_of_lt (setLIntegral_mono_ae' (g := fun r => ENNReal.ofReal C * roughSq p d₁ r) measurableSet_Ioc
      (Eventually.of_forall fun r hr => ?_)) ?_⟩
    · rw [NN_phase (pm_of_jm ms' r)]
      simp only [pow_zero, one_mul]
      exact hs' r ⟨hr.1.le, hr.2.trans_lt hT.2⟩
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rough_lt hS hT hγ)
  exact ti_sub (ti_add (ti_add (ti_Lop t0) (ti_smul (ti_Gam (Dg_jm hS hT 0) (Dg_dc hS hT 0) t0) 2)) (ti_of hs)) (ti_v t1)

/-- **The derivatives in the time of the norms and of the compensating terms.** -/
theorem time_id (hγ : 0 < γ) (hC : 1 ≤ C) {s' : ℝ → ℝ → Vec3 → ℝ} (ms' : Jm s')
    (hs1 : ∀ t ∈ Ico a b, ∀ x v, IntervalIntegrable (fun r => s' r x v) volume a t ∧ s t x v = s a x v + ∫ r in a..t, s' r x v)
    (hs2 : ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (s' t z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C * roughSq p d₁ t) (κ : ℝ) :
    (∀ j ≤ 3, IntervalIntegrable (fun r => 2 * ∫ y : Phase, zg a T g r j y.1 y.2 * Tt a T g s j r y.1 y.2) volume a T ∧
      ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, nX (zg a T g t₁ j) = nX (zg a T g t₀ j) +
        ∫ r in t₀..t₁, 2 * ∫ y : Phase, zg a T g r j y.1 y.2 * Tt a T g s j r y.1 y.2) ∧
    (∀ j ≤ 2, IntervalIntegrable (fun r => KT κ (zg a T g r) (zg a T s r) j) volume a T ∧
      ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, KK κ (zg a T g t₁) j = KK κ (zg a T g t₀) j + ∫ r in t₀..t₁, KT κ (zg a T g r) (zg a T s r) j) ∧
    (∀ t ∈ Icc a T, NN 0 (Tt a T g s 0 t) < ⊤) ∧ nX (Tt a T g s 0 a) ≤ C ∧
    IntervalIntegrable (fun r => 2 * ∫ y : Phase, Tt a T g s 0 r y.1 y.2 * Ut a T g s s' r y.1 y.2) volume a T ∧
    ∀ t₀ ∈ Icc a T, ∀ t₁ ∈ Icc t₀ T, nX (Tt a T g s 0 t₁) = nX (Tt a T g s 0 t₀) +
        ∫ r in t₀..t₁, 2 * ∫ y : Phase, Tt a T g s 0 r y.1 y.2 * Ut a T g s s' r y.1 y.2 := by
  have haT := hT.1
  have aa : a ∈ Icc a T := left_mem_Icc.mpr haT
  have hR := ae_snd (rep_ae hS hT hγ hC)
  have sqr : ∀ {u : ℝ → Vec3 → ℝ}, Pm u → ∫ y : Phase, u y.1 y.2 * u y.1 y.2 = nX u := fun hu => by
    unfold nX
    rw [← phase_real0 hu]
    exact integral_congr_ae (Eventually.of_forall fun y => (pow_two _).symm)
  have rz : ∀ j ≤ 3, ∀ᵐ z : Phase, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => Tt a T g s j r z.1 z.2) volume a t ∧
      zg a T g t j z.1 z.2 = zg a T g a j z.1 z.2 + ∫ r in a..t, Tt a T g s j r z.1 z.2 := fun j hj => by
    filter_upwards [hR] with z hz t ht
    refine ⟨(hz j hj z.1 t ht).1, ?_⟩
    have : zg a T g a j z.1 z.2 = 0 := g_a hS haT j z.1 z.2
    rw [this, zero_add]
    exact (hz j hj z.1 t ht).2
  have gt : ∀ j, TN a T 0 (Dg a T g j) := fun j => tn_mono (by norm_num) (g_tn2 hS hT j)
  have Tt0 : ∀ j ≤ 4, TN a T 0 (Tt a T g s j) := fun j hj => T_tn hS hT hγ hC (by norm_num) j hj
  have two : ∀ F : ℝ → Phase → ℝ, (fun r => ∫ y, (F r y + F r y)) = fun r => 2 * ∫ y, F r y := fun F => by
    funext r
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => (two_mul _).symm)
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have i1 := tn_mul (Tt0 j (by omega)) (gt j)
    have i2 := tn_mul (gt j) (Tt0 j (by omega))
    have key := ac_bilin (μ := (volume : Measure Phase)) haT (u := fun r z => zg a T g r j z.1 z.2) (u' := fun r z => Tt a T g s j r z.1 z.2)
      (w := fun r z => zg a T g r j z.1 z.2) (w' := fun r z => Tt a T g s j r z.1 z.2) (rz j hj) (rz j hj) (i1.add i2) (by
        have : (fun z : Phase => zg a T g a j z.1 z.2 * zg a T g a j z.1 z.2) = fun _ => 0 := by
          funext z
          have : zg a T g a j z.1 z.2 = 0 := g_a hS haT j z.1 z.2
          rw [this, zero_mul]
        rw [this]; exact integrable_zero _ _ _)
    obtain ⟨-, k2, k3⟩ := key
    have e : (fun r => ∫ z : Phase, (Tt a T g s j r z.1 z.2 * zg a T g r j z.1 z.2 + zg a T g r j z.1 z.2 * Tt a T g s j r z.1 z.2)) =
        fun r => 2 * ∫ y : Phase, zg a T g r j y.1 y.2 * Tt a T g s j r y.1 y.2 := by
      rw [← two fun r y => zg a T g r j y.1 y.2 * Tt a T g s j r y.1 y.2]
      funext r
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e] at k2
    refine ⟨k2, fun t₀ h₀ t₁ h₁ => ?_⟩
    have k4 := k3 t₀ h₀ t₁ h₁
    rw [sqr (u := zg a T g t₁ j) (pm_of_jm (Dg_jm hS hT j) t₁), sqr (u := zg a T g t₀ j) (pm_of_jm (Dg_jm hS hT j) t₀)] at k4
    rw [k4]
    congr 1
    exact intervalIntegral.integral_congr fun r _ => congrFun e r
  · have sz := tn_SX κ (gt j)
    have sT := tn_SX κ (Tt0 j (by omega))
    have i1 := tn_mul sT (gt (j + 1))
    have i2 := tn_mul sz (Tt0 (j + 1) (by omega))
    have rS : ∀ᵐ z : Phase, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => SX κ (Tt a T g s j r) z.1 z.2) volume a t ∧
        SX κ (zg a T g t j) z.1 z.2 = SX κ (zg a T g a j) z.1 z.2 + ∫ r in a..t, SX κ (Tt a T g s j r) z.1 z.2 := by
      filter_upwards [ae_fst (SX_rep hS hT hγ hC κ j (by omega))] with z hz t ht
      exact hz z.2 t ht
    have key := ac_bilin (μ := (volume : Measure Phase)) haT (u := fun r z => SX κ (zg a T g r j) z.1 z.2)
      (u' := fun r z => SX κ (Tt a T g s j r) z.1 z.2) (w := fun r z => zg a T g r (j + 1) z.1 z.2) (w' := fun r z => Tt a T g s (j + 1) r z.1 z.2)
      rS (rz (j + 1) (by omega)) (i1.add i2) (by
        have : (fun z : Phase => SX κ (zg a T g a j) z.1 z.2 * zg a T g a (j + 1) z.1 z.2) = fun _ => 0 := by
          funext z
          have : zg a T g a (j + 1) z.1 z.2 = 0 := g_a hS haT (j + 1) z.1 z.2
          rw [this, mul_zero]
        rw [this]; exact integrable_zero _ _ _)
    obtain ⟨-, k2, k3⟩ := key
    have e : ∀ᵐ r ∂(volume.restrict (Ioc a T)), ∫ z : Phase, (SX κ (Tt a T g s j r) z.1 z.2 * zg a T g r (j + 1) z.1 z.2 +
        SX κ (zg a T g r j) z.1 z.2 * Tt a T g s (j + 1) r z.1 z.2) = KT κ (zg a T g r) (zg a T s r) j := by
      filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with r h1 h2
      exact integral_add h1 h2
    refine ⟨k2.congr_ae (by rw [uIoc_of_le haT]; exact e), fun t₀ h₀ t₁ h₁ => ?_⟩
    have k4 := k3 t₀ h₀ t₁ h₁
    change KK κ (zg a T g t₁) j = KK κ (zg a T g t₀) j + _ at k4
    rw [k4]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le h₁.1]
    have h2 := (ae_restrict_iff' measurableSet_Ioc).mp e
    filter_upwards [h2] with r hr hr'
    exact hr ⟨h₀.1.trans_lt hr'.1, hr'.2.trans h₁.2⟩
  · have tU := U_ti hS hT hγ hC ms' hs2
    have t0 := T_tn hS hT hγ hC (n := 1) le_rfl 0 (by norm_num)
    have i1 := tn_mul1 t0 tU
    have i2 : Integrable (fun q : ℝ × Phase => Ut a T g s s' q.1 q.2.1 q.2.2 * Tt a T g s 0 q.1 q.2.1 q.2.2) ((volume.restrict (Ioc a T)).prod volume) :=
      i1.congr (Eventually.of_forall fun q => mul_comm _ _)
    have rT : ∀ᵐ z : Phase, ∀ t ∈ Icc a T, IntervalIntegrable (fun r => Ut a T g s s' r z.1 z.2) volume a t ∧
        Tt a T g s 0 t z.1 z.2 = Tt a T g s 0 a z.1 z.2 + ∫ r in a..t, Ut a T g s s' r z.1 z.2 := by
      filter_upwards [hR] with z hz t ht
      have h1 := T_rep hS hT hγ hC hs1 (hz 1 (by norm_num)) z.1
      obtain ⟨h2, h3⟩ := h1 t ht
      have h4 := (h1 a aa).2
      rw [intervalIntegral.integral_same, add_zero] at h4
      exact ⟨h2, by rw [h4]; exact h3⟩
    have mT := fun t => pm_of_jm (T_jm hS hT 0) t
    have ea : ∀ᵐ z : Phase, Tt a T g s 0 a z.1 z.2 = s a z.1 z.2 := by
      filter_upwards [hR] with z hz
      have h4 := (T_rep hS hT hγ hC hs1 (hz 1 (by norm_num)) z.1 a aa).2
      rwa [intervalIntegral.integral_same, add_zero] at h4
    have na : NN 0 (Tt a T g s 0 a) ≤ ENNReal.ofReal C := by
      rw [NN_phase (mT a)]
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hS.s_start
      filter_upwards [ea] with z hz
      rw [hz, pow_zero, one_mul]
    have fa := na.trans_lt ENNReal.ofReal_lt_top
    have key := ac_bilin (μ := (volume : Measure Phase)) haT (u := fun r z => Tt a T g s 0 r z.1 z.2) (u' := fun r z => Ut a T g s s' r z.1 z.2)
      (w := fun r z => Tt a T g s 0 r z.1 z.2) (w' := fun r z => Ut a T g s s' r z.1 z.2) rT rT (i2.add i1) (pmul_int0 (mT a) (mT a) fa fa)
    obtain ⟨k1, k2, k3⟩ := key
    have e : (fun r => ∫ z : Phase, (Ut a T g s s' r z.1 z.2 * Tt a T g s 0 r z.1 z.2 + Tt a T g s 0 r z.1 z.2 * Ut a T g s s' r z.1 z.2)) =
        fun r => 2 * ∫ y : Phase, Tt a T g s 0 r y.1 y.2 * Ut a T g s s' r y.1 y.2 := by
      rw [← two fun r y => Tt a T g s 0 r y.1 y.2 * Ut a T g s s' r y.1 y.2]
      funext r
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e] at k2
    refine ⟨fun t ht => ?_, ENNReal.toReal_le_of_le_ofReal (by linarith) na, k2, fun t₀ h₀ t₁ h₁ => ?_⟩
    · have h1 := (k1 t ht).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => mul_self_nonneg _)] at h1
      rw [NN_phase (mT t)]
      refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h1
      rw [pow_zero, one_mul, pow_two]
    · have k4 := k3 t₀ h₀ t₁ h₁
      rw [sqr (u := Tt a T g s 0 t₁) (mT t₁), sqr (u := Tt a T g s 0 t₀) (mT t₀)] at k4
      rw [k4]
      congr 1
      exact intervalIntegral.integral_congr fun r _ => congrFun e r

end Kin

end DiffusionWaves.FB.EN
