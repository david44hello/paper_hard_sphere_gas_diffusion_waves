-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxA

public import GasFollowsEuler.Steps.EntropyCutoffAux

public import GasFollowsEuler.Steps.LocalExistenceAuxE

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

lemma wl_coord_meas : Measurable (fun v : Vec3 => v 0) := by
  have h : (fun v : Vec3 => v 0) = fun v => inner ℝ (stdBasis 0) v := by
    funext v
    exact (inner_stdBasis_left 0 v).symm
  rw [h]
  fun_prop

lemma wl_mirror_zero (v : Vec3) : mirrorV v 0 = -v 0 := by
  simp only [mirrorV, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e1,
    stdBasis_apply, if_true]
  ring

lemma wl_mirror_one (v : Vec3) : mirrorV v 1 = v 1 := by
  simp [mirrorV, e1, stdBasis_apply]

lemma wl_mirror_two (v : Vec3) : mirrorV v 2 = v 2 := by
  simp [mirrorV, e1, stdBasis_apply]

lemma wl_mirror_ang (v : Vec3) : ang (mirrorV v) = ang v := by
  have h : ang (mirrorV v) ^ 2 = ang v ^ 2 := by
    rw [ang_sq, ang_sq, norm_sq_vec3, norm_sq_vec3, wl_mirror_zero,
      wl_mirror_one, wl_mirror_two, neg_sq]
  nlinarith [ang_pos (mirrorV v), ang_pos v]

lemma wl_mirror_meas : Measurable mirrorV := by
  have h : Measurable (fun v : Vec3 => 2 * v 0) :=
    measurable_const.mul wl_coord_meas
  exact measurable_id.sub (h.smul measurable_const)

/-- The position at time zero on the line containing a free segment. -/
noncomputable def wlBack (t : ℝ) (q : Phase) : Phase :=
  (q.1 - t * q.2 0, q.2)

noncomputable def wlPoint (z : Phase) (t : ℝ) : Phase :=
  (z.1 + t * z.2 0, z.2)

lemma wl_back_point (z : Phase) (t : ℝ) :
    wlBack t (wlPoint z t) = z := by
  simp [wlBack, wlPoint]

lemma wl_back_meas :
    Measurable (fun q : ℝ × Phase => wlBack q.1 q.2) := by
  have hv : Measurable (fun q : ℝ × Phase => q.2.2 0) :=
    wl_coord_meas.comp measurable_snd.snd
  exact (measurable_snd.fst.sub (measurable_fst.mul hv)).prodMk measurable_snd.snd

lemma wl_point_meas (z : Phase) : Measurable (wlPoint z) := by
  unfold wlPoint
  fun_prop

/-- The first time on the half line. -/
noncomputable def wlStart (z : Phase) : ℝ :=
  if 0 ≤ z.1 then 0 else -z.1 / z.2 0

lemma wl_start_meas : Measurable wlStart := by
  have hv : Measurable (fun z : Phase => z.2 0) :=
    wl_coord_meas.comp measurable_snd
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    measurable_const (measurable_fst.neg.div hv)

lemma wl_start_le {z : Phase} {t : ℝ} (ht : 0 ≤ t)
    (hx : 0 ≤ z.1 + t * z.2 0) :
    0 ≤ wlStart z ∧ wlStart z ≤ t := by
  unfold wlStart
  split_ifs with hz
  · exact ⟨le_rfl, ht⟩
  · have hv : 0 < z.2 0 := by
      by_contra! hv
      linarith [mul_nonpos_of_nonneg_of_nonpos ht hv]
    exact ⟨div_nonneg (by linarith) hv.le, (div_le_iff₀ hv).mpr (by linarith)⟩

lemma wl_start_mem {z : Phase} {t τ : ℝ} (ht : t ∈ Icc (0 : ℝ) τ)
    (hx : 0 ≤ z.1 + t * z.2 0) :
    wlStart z ∈ Icc (0 : ℝ) τ ∧ wlStart z ≤ t := by
  obtain ⟨h₁, h₂⟩ := wl_start_le ht.1 hx
  exact ⟨⟨h₁, h₂.trans ht.2⟩, h₂⟩

lemma wl_start_out {t : ℝ} {v : Vec3} (ht : 0 < t) (hv : 0 < v 0) :
    wlStart (wlBack t (0, v)) = t := by
  have h : ¬ 0 ≤ (0 : ℝ) - t * v 0 := by
    linarith [mul_pos ht hv]
  show (if 0 ≤ (0 : ℝ) - t * v 0 then 0 else -((0 : ℝ) - t * v 0) / v 0) = t
  rw [ite_eq_right h, zero_sub, neg_neg]
  exact mul_div_cancel_right₀ t hv.ne'

/-- The source after multiplication by the integrating factor. -/
noncomputable def wlIntegrand (b C : ℝ) (S : WLField)
    (z : Phase) (r : ℝ) : ℝ :=
  Real.exp (wlRate b C z.2 * r) * S r (wlPoint z r)

noncomputable def wlRun (b C : ℝ) (S : WLField) (z : Phase)
    (a t y : ℝ) : ℝ :=
  Real.exp (-(wlRate b C z.2 * t)) *
    (Real.exp (wlRate b C z.2 * a) * y +
      ∫ r in Ioc a t, wlIntegrand b C S z r)

lemma wl_run_self (b C : ℝ) (S : WLField) (z : Phase) (a y : ℝ) :
    wlRun b C S z a a y = y := by
  simp only [wlRun, Ioc_self, Measure.restrict_empty, integral_zero_measure,
    add_zero, Real.exp_neg]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

lemma wl_integrand_meas {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) :
    Measurable (wlIntegrand b C S z) := by
  have hm : Measurable (fun r : ℝ => S r (wlPoint z r)) :=
    hS.meas.comp (measurable_id.prodMk (wl_point_meas z))
  exact (measurable_const.mul measurable_id).exp.mul hm

lemma wl_integrand_nonneg {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) (r : ℝ) :
    0 ≤ wlIntegrand b C S z r :=
  mul_nonneg (Real.exp_pos _).le (hS.bound r (wlPoint z r)).1

lemma wl_integrand_dom {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) (r : ℝ) :
    ‖wlIntegrand b C S z r‖ ≤ wlIntegrand b C (wlCap p b C τ) z r := by
  rw [Real.norm_eq_abs, abs_of_nonneg (wl_integrand_nonneg hS z r)]
  exact mul_le_mul_of_nonneg_left (hS.bound r (wlPoint z r)).2
    (Real.exp_pos _).le

lemma wl_cap_integrable (p b C τ : ℝ) (z : Phase) (a t : ℝ) :
    IntegrableOn (wlIntegrand b C (wlCap p b C τ) z) (Ioc a t) volume := by
  have hc : Continuous (wlIntegrand b C (wlCap p b C τ) z) := by
    change Continuous (fun r : ℝ => Real.exp (wlRate b C z.2 * r) *
      ((wlRate b C z.2 * wlHeight b C τ r + wlK b C) / ang z.2 ^ p))
    unfold wlHeight
    fun_prop
  exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma wl_integrand_integrable {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) (a t : ℝ) :
    IntegrableOn (wlIntegrand b C S z) (Ioc a t) volume := by
  apply (wl_cap_integrable p b C τ z a t).mono'
    (wl_integrand_meas hS z).aestronglyMeasurable
  exact Eventually.of_forall (wl_integrand_dom hS z)

lemma wl_run_nonneg {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) (a t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ wlRun b C S z a t y := by
  unfold wlRun
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg (mul_nonneg (Real.exp_pos _).le hy)
  exact integral_nonneg (wl_integrand_nonneg hS z)

lemma wl_run_order {p b C τ : ℝ} {S S' : WLField}
    (hS : WLSrcBox p b C τ S) (hS' : WLSrcBox p b C τ S')
    (h : S ≤ S') (z : Phase) (a t : ℝ) {y y' : ℝ} (hy : y ≤ y') :
    wlRun b C S z a t y ≤ wlRun b C S' z a t y' := by
  unfold wlRun
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)
  apply integral_mono (wl_integrand_integrable hS z a t)
    (wl_integrand_integrable hS' z a t)
  intro r
  exact mul_le_mul_of_nonneg_left (h r (wlPoint z r)) (Real.exp_pos _).le

lemma wl_run_limit {p b C τ : ℝ} {S : ℕ → WLField} {S' : WLField}
    (hS : ∀ n, WLSrcBox p b C τ (S n)) (h : WLSeq S S')
    (z : Phase) (a t : ℝ) {y : ℕ → ℝ} {y' : ℝ}
    (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => wlRun b C (S n) z a t (y n)) atTop
      (𝓝 (wlRun b C S' z a t y')) := by
  have hi : Tendsto (fun n => ∫ r in Ioc a t, wlIntegrand b C (S n) z r)
      atTop (𝓝 (∫ r in Ioc a t, wlIntegrand b C S' z r)) := by
    apply tendsto_integral_of_dominated_convergence
      (wlIntegrand b C (wlCap p b C τ) z)
    · intro n
      exact (wl_integrand_meas (hS n) z).aestronglyMeasurable
    · exact wl_cap_integrable p b C τ z a t
    · intro n
      exact Eventually.of_forall (wl_integrand_dom (hS n) z)
    · apply Eventually.of_forall
      intro r
      exact tendsto_const_nhds.mul (h r (wlPoint z r))
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hy).add hi)

/-- A linear upper barrier for the damped equation. -/
lemma wl_run_barrier {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) {a t y A L w : ℝ}
    (hat : a ≤ t) (hy : w * y ≤ A + L * a)
    (hq : ∀ r ∈ Icc a t, w * S r (wlPoint z r) ≤
      wlRate b C z.2 * (A + L * r) + L) :
    w * wlRun b C S z a t y ≤ A + L * t := by
  let d := wlRate b C z.2
  let u : ℝ → ℝ := fun r => Real.exp (d * r) * (A + L * r)
  let du : ℝ → ℝ := fun r => Real.exp (d * r) * (d * (A + L * r) + L)
  have hd : ∀ r, HasDerivAt u (du r) r := by
    intro r
    have he := ((hasDerivAt_id' r).const_mul d).exp
    have hl := ((hasDerivAt_id' r).const_mul L).const_add A
    refine (he.mul hl).congr_deriv ?_
    unfold du
    ring
  have hc : Continuous du := by
    unfold du
    fun_prop
  have hdu : (∫ r in Ioc a t, du r) = u t - u a := by
    rw [← intervalIntegral.integral_of_le hat]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hd r) (hc.intervalIntegrable _ _)
  have hle : w * (∫ r in Ioc a t, wlIntegrand b C S z r) ≤ u t - u a := by
    rw [← hdu, ← integral_const_mul]
    apply integral_mono_ae ((wl_integrand_integrable hS z a t).const_mul w)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change w * (Real.exp (d * r) * S r (wlPoint z r)) ≤
      Real.exp (d * r) * (d * (A + L * r) + L)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hq r ⟨hr.1.le, hr.2⟩) (Real.exp_pos _).le
  change w * (Real.exp (-(d * t)) * (Real.exp (d * a) * y +
    ∫ r in Ioc a t, wlIntegrand b C S z r)) ≤ A + L * t
  rw [mul_left_comm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have hya := mul_le_mul_of_nonneg_left hy (Real.exp_pos (d * a)).le
  unfold u at hle
  linarith only [hle, hya]

lemma wl_src_weight {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (r : ℝ) (z : Phase) :
    ang z.2 ^ p * S r z ≤ wlRate b C z.2 * wlHeight b C τ r + wlK b C := by
  rw [mul_comm]
  exact (le_div_iff₀ (wl_pow_pos p z.2)).mp (hS.bound r z).2

lemma wl_run_height {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) {a t y : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ τ)
    (hy : ang z.2 ^ p * y ≤ wlHeight b C τ a) :
    ang z.2 ^ p * wlRun b C S z a t y ≤ wlHeight b C τ t := by
  rw [wl_height_eq (show a ∈ Icc (0 : ℝ) τ from ⟨ha, hat.trans ht⟩)] at hy
  rw [wl_height_eq (show t ∈ Icc (0 : ℝ) τ from ⟨ha.trans hat, ht⟩)]
  apply wl_run_barrier hS z hat hy
  intro r hr
  have h := wl_src_weight hS r (wlPoint z r)
  rw [wl_height_eq (show r ∈ Icc (0 : ℝ) τ from
    ⟨ha.trans hr.1, hr.2.trans ht⟩)] at h
  exact h

/-- A bound for the trace that is independent of the height of the box. -/
noncomputable def wlTraceDom (p P : ℝ) (v : Vec3) : ℝ :=
  P * (2 + ang v) / ang v ^ p

lemma wl_run_coarse {p P b C τ : ℝ} (hP : 0 < P)
    (hb : 1 ≤ b) (hC : 1 ≤ C)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    (hsmall : wlK b C * τ ≤ P) {S : WLField} (hS : WLSrcBox p b C τ S)
    (z : Phase) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) τ)
    (hy : ang z.2 ^ p * y ≤ P) :
    wlRun b C S z 0 t y ≤ wlTraceDom p P z.2 := by
  let L := wlK b C * (ang z.2 + 1)
  have hk : 0 ≤ wlK b C := wl_K_nonneg hC
  have hL : 0 ≤ L := mul_nonneg hk (by linarith [ang_pos z.2])
  have hq : ∀ r ∈ Icc (0 : ℝ) t, ang z.2 ^ p * S r (wlPoint z r) ≤
      wlRate b C z.2 * (P + L * r) + L := by
    intro r hr
    have hd := wl_rate_nonneg hb hC z.2
    have h₁ := wl_src_weight hS r (wlPoint z r)
    have h₂ := mul_le_mul_of_nonneg_left (ha r).2 hd
    have h₃ := mul_nonneg hd (add_nonneg hP.le (mul_nonneg hL hr.1))
    have h₄ : wlRate b C z.2 * (2 * b) + wlK b C = L := by
      unfold L wlRate wlK
      ring
    change ang z.2 ^ p * S r (wlPoint z r) ≤
      wlRate b C z.2 * wlHeight b C τ r + wlK b C at h₁
    linarith only [h₁, h₂, h₃, h₄]
  have h₀ : ang z.2 ^ p * y ≤ P + L * 0 := by simpa using hy
  have h := wl_run_barrier hS z ht.1 h₀ hq
  have htk := (mul_le_mul_of_nonneg_left ht.2 hk).trans hsmall
  have h' := mul_le_mul_of_nonneg_right htk
    (show 0 ≤ ang z.2 + 1 by linarith [ang_pos z.2])
  unfold wlTraceDom
  apply (le_div_iff₀ (wl_pow_pos p z.2)).mpr
  rw [mul_comm]
  apply h.trans
  unfold L
  linarith only [h']

/-- Measurability of the integrating-factor formula with variable endpoints. -/
lemma wl_run_meas {X : Type*} [MeasurableSpace X]
    {p b C τ : ℝ} {S : WLField} (hS : WLSrcBox p b C τ S)
    {z : X → Phase} {a t y : X → ℝ}
    (hz : Measurable z) (ha : Measurable a) (ht : Measurable t)
    (hy : Measurable y) :
    Measurable (fun x => wlRun b C S (z x) (a x) (t x) (y x)) := by
  let E : Set (X × ℝ) := {q | a q.1 < q.2 ∧ q.2 ≤ t q.1}
  have hE : MeasurableSet E :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (ht.comp measurable_fst))
  let F : X × ℝ → ℝ := fun q => wlIntegrand b C S (z q.1) q.2
  have hz' : Measurable (fun q : X × ℝ => z q.1) := hz.comp measurable_fst
  have hv : Measurable (fun q : X × ℝ => (z q.1).2 0) :=
    wl_coord_meas.comp hz'.snd
  have hx : Measurable (fun q : X × ℝ => wlPoint (z q.1) q.2) :=
    (hz'.fst.add (measurable_snd.mul hv)).prodMk hz'.snd
  have hd : Measurable (fun x => wlRate b C (z x).2) :=
    (wl_rate_meas b C).comp hz.snd
  have hF : Measurable F := by
    have hs : Measurable (fun q : X × ℝ => S q.2 (wlPoint (z q.1) q.2)) :=
      hS.meas.comp (measurable_snd.prodMk hx)
    exact ((hd.comp measurable_fst).mul measurable_snd).exp.mul hs
  have hi : Measurable (fun x => ∫ r : ℝ, E.indicator F (x, r)) := by
    exact ((hF.indicator hE).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
  have heq : (fun x => ∫ r : ℝ, E.indicator F (x, r)) =
      (fun x => ∫ r in Ioc (a x) (t x), wlIntegrand b C S (z x) r) := by
    funext x
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    show E.indicator F (x, r) = (Ioc (a x) (t x)).indicator (wlIntegrand b C S (z x)) r
    by_cases hr : r ∈ Ioc (a x) (t x)
    · have hmem : (x, r) ∈ E := hr
      rw [indicator_of_mem hmem, indicator_of_mem hr]
    · have hmem : (x, r) ∉ E := hr
      rw [indicator_of_notMem hmem, indicator_of_notMem hr]
  rw [heq] at hi
  exact (hd.mul ht).neg.exp.mul (((hd.mul ha).exp.mul hy).add hi)

/-- The fundamental theorem for the integrating-factor formula. -/
lemma wl_run_mild {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (z : Phase) (y : ℝ)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    IntervalIntegrable
      (fun r => S r (wlPoint z r) - wlRate b C z.2 * wlRun b C S z a r y)
      volume s t ∧
    wlRun b C S z a t y = wlRun b C S z a s y +
      ∫ r in s..t, S r (wlPoint z r) - wlRate b C z.2 * wlRun b C S z a r y := by
  set d := wlRate b C z.2 with hd
  let G : ℝ → ℝ := fun r => Real.exp (d * a) * y + ∫ q in Ioc a r, wlIntegrand b C S z q
  have hint : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → IntervalIntegrable (wlIntegrand b C S z) volume r₁ r₂ := fun r₁ r₂ h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (wl_integrand_integrable hS z r₁ r₂)
  have hc : Continuous fun r => -d * Real.exp (-(d * r)) := by fun_prop
  have h1 : ∀ r ∈ Icc s t, Real.exp (-(d * r)) = Real.exp (-(d * s)) + ∫ q in s..r, -d * Real.exp (-(d * q)) := by
    intro r _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => Real.exp (-(d * q)))
      (fun q _ => ?_) (hc.intervalIntegrable _ _)]
    · ring
    · have h := ((hasDerivAt_id' q).const_mul d).neg.exp
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
  have h2 : ∀ r ∈ Icc s t, G r = G s + ∫ q in s..r, wlIntegrand b C S z q := by
    intro r hr
    simp only [G]
    rw [← intervalIntegral.integral_of_le (has.trans hr.1), ← intervalIntegral.integral_of_le has, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hint a s has) (hint s r hr.1)]
  obtain ⟨h3, h4⟩ := ec_prod_ac hst (hc.intervalIntegrable s t) (hint s t hst) h1 h2
  have he : (fun r => -d * Real.exp (-(d * r)) * G r + Real.exp (-(d * r)) * wlIntegrand b C S z r) =
      fun r => S r (wlPoint z r) - d * wlRun b C S z a r y := by
    funext r
    have hx : Real.exp (-(d * r)) * Real.exp (d * r) = 1 := by rw [← Real.exp_add]; simp
    have hG : wlRun b C S z a r y = Real.exp (-(d * r)) * G r := rfl
    rw [hG]
    unfold wlIntegrand
    rw [← hd, ← mul_assoc (Real.exp (-(d * r))), hx]
    ring
  rw [he] at h3 h4
  exact ⟨h3, h4⟩

abbrev WLTrace := ℝ → Vec3 → ℝ

/-- The free segment ending at the wall. -/
noncomputable def wlIncoming (b C : ℝ) (f₀ : Phase → ℝ)
    (S : WLField) : WLTrace :=
  fun t v => wlRun b C S (wlBack t (0, v)) 0 t (f₀ (wlBack t (0, v)))

lemma wl_incoming_meas {p b C τ : ℝ} {f₀ : Phase → ℝ}
    (hm : Measurable f₀) {S : WLField} (hS : WLSrcBox p b C τ S) :
    Measurable (Function.uncurry (wlIncoming b C f₀ S)) := by
  have hz : Measurable (fun q : ℝ × Vec3 => wlBack q.1 (0, q.2)) :=
    wl_back_meas.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))
  exact wl_run_meas hS hz measurable_const measurable_fst (hm.comp hz)

structure WLTraceBound (p P b C τ : ℝ) (A : WLTrace) : Prop where
  meas : Measurable (Function.uncurry A)
  nonneg : ∀ t v, 0 ≤ A t v
  height : ∀ t ∈ Icc (0 : ℝ) τ, ∀ v, ang v ^ p * A t v ≤ wlHeight b C τ t
  dom : ∀ t ∈ Icc (0 : ℝ) τ, ∀ v, A t v ≤ wlTraceDom p P v

lemma wl_incoming_bound {p P b C τ : ℝ}
    (hP : 0 < P) (hb : 1 ≤ b) (hPb : P ≤ b) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hsmall : wlK b C * τ ≤ P)
    {f₀ : Phase → ℝ} (hm : Measurable f₀)
    (hf : ∀ z, 0 ≤ f₀ z ∧ ang z.2 ^ p * f₀ z ≤ P)
    {S : WLField} (hS : WLSrcBox p b C τ S) :
    WLTraceBound p P b C τ (wlIncoming b C f₀ S) := by
  have ha := wl_height_mem hb hC hτ (hsmall.trans hPb)
  refine ⟨wl_incoming_meas hm hS, ?_, ?_, ?_⟩
  · intro t v
    exact wl_run_nonneg hS _ _ _ (hf (wlBack t (0, v))).1
  · intro t ht v
    let z := wlBack t (0, v)
    have hy : ang z.2 ^ p * f₀ z ≤ wlHeight b C τ 0 := by
      rw [wl_height_eq (show (0 : ℝ) ∈ Icc 0 τ from ⟨le_rfl, hτ.le⟩)]
      simpa using (hf z).2.trans hPb
    exact wl_run_height hS z le_rfl ht.1 ht.2 hy
  · intro t ht v
    exact wl_run_coarse hP hb hC ha hsmall hS (wlBack t (0, v)) ht
      (hf (wlBack t (0, v))).2

lemma wl_incoming_order {p b C τ : ℝ} (f₀ : Phase → ℝ)
    {S S' : WLField} (hS : WLSrcBox p b C τ S)
    (hS' : WLSrcBox p b C τ S') (h : S ≤ S') :
    wlIncoming b C f₀ S ≤ wlIncoming b C f₀ S' := by
  intro t v
  exact wl_run_order hS hS' h _ _ _ le_rfl

lemma wl_incoming_limit {p b C τ : ℝ} (f₀ : Phase → ℝ)
    {S : ℕ → WLField} {S' : WLField} (hS : ∀ n, WLSrcBox p b C τ (S n))
    (h : WLSeq S S') (t : ℝ) (v : Vec3) :
    Tendsto (fun n => wlIncoming b C f₀ (S n) t v) atTop
      (𝓝 (wlIncoming b C f₀ S' t v)) := by
  exact wl_run_limit hS h (wlBack t (0, v)) 0 t tendsto_const_nhds

noncomputable def wlWallM (ρ θ : ℝ) (v : Vec3) : ℝ :=
  maxwellian ρ 0 θ v / wallFlux ρ θ

lemma wl_wallM_meas (ρ θ : ℝ) : Measurable (wlWallM ρ θ) := by
  unfold wlWallM maxwellian
  fun_prop

lemma wl_wallM_nonneg {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (v : Vec3) : 0 ≤ wlWallM ρ θ v := by
  apply div_nonneg (maxwellian_pos hρ hθ 0 v).le
  unfold wallFlux
  apply integral_nonneg_of_ae
  have hs : MeasurableSet {w : Vec3 | 0 < w 0} :=
    measurableSet_lt measurable_const wl_coord_meas
  filter_upwards [ae_restrict_mem hs] with w hw
  exact mul_nonneg (show 0 < w 0 from hw).le (maxwellian_pos hρ hθ 0 w).le

noncomputable def wlHitMeasure : Measure Vec3 :=
  volume.restrict {v : Vec3 | v 0 < 0}

lemma wl_hit_meas {A : WLTrace} (hm : Measurable (Function.uncurry A)) :
    Measurable (fun t => hitFlux (A t)) := by
  have h : Measurable (fun q : ℝ × Vec3 => |q.2 0| * A q.1 q.2) :=
    (wl_coord_meas.comp measurable_snd).abs.mul hm
  unfold hitFlux
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict {v : Vec3 | v 0 < 0})).measurable

lemma wl_hit_nonneg {A : Vec3 → ℝ} (ha : ∀ v, 0 ≤ A v) :
    0 ≤ hitFlux A := by
  unfold hitFlux
  exact integral_nonneg (fun v => mul_nonneg (abs_nonneg _) (ha v))

lemma wl_hit_integrable {p P b C τ : ℝ} {A : WLTrace}
    (hA : WLTraceBound p P b C τ A)
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    Integrable (fun v : Vec3 => |v 0| * A t v) wlHitMeasure := by
  have hm : Measurable (A t) :=
    hA.meas.comp (measurable_const.prodMk measurable_id)
  apply hi.mono' (wl_coord_meas.abs.mul hm).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  show ‖|v 0| * A t v‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hA.nonneg t v))]
  exact mul_le_mul_of_nonneg_left (hA.dom t ht v) (abs_nonneg _)

lemma wl_hit_le {p P b C τ : ℝ} {A : WLTrace}
    (hA : WLTraceBound p P b C τ A)
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    hitFlux (A t) ≤ hitFlux (wlTraceDom p P) := by
  apply integral_mono (wl_hit_integrable hA hi ht) hi
  intro v
  exact mul_le_mul_of_nonneg_left (hA.dom t ht v) (abs_nonneg _)

lemma wl_hit_order {p P b C τ : ℝ} {A A' : WLTrace}
    (hA : WLTraceBound p P b C τ A) (hA' : WLTraceBound p P b C τ A')
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    (h : A ≤ A') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    hitFlux (A t) ≤ hitFlux (A' t) := by
  apply integral_mono (wl_hit_integrable hA hi ht) (wl_hit_integrable hA' hi ht)
  intro v
  exact mul_le_mul_of_nonneg_left (h t v) (abs_nonneg _)

lemma wl_hit_limit {p P b C τ : ℝ} {A : ℕ → WLTrace} {A' : WLTrace}
    (hA : ∀ n, WLTraceBound p P b C τ (A n))
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    (h : ∀ t v, Tendsto (fun n => A n t v) atTop (𝓝 (A' t v)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    Tendsto (fun n => hitFlux (A n t)) atTop (𝓝 (hitFlux (A' t))) := by
  change Tendsto (fun n => ∫ v : Vec3, |v 0| * A n t v ∂wlHitMeasure) atTop
    (𝓝 (∫ v : Vec3, |v 0| * A' t v ∂wlHitMeasure))
  apply tendsto_integral_of_dominated_convergence
    (fun v : Vec3 => |v 0| * wlTraceDom p P v)
  · intro n
    exact (wl_hit_integrable (hA n) hi ht).aestronglyMeasurable
  · exact hi
  · intro n
    apply Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) ((hA n).nonneg t v))]
    exact mul_le_mul_of_nonneg_left ((hA n).dom t ht v) (abs_nonneg _)
  · apply Eventually.of_forall
    intro v
    exact tendsto_const_nhds.mul (h t v)

/-- The polynomial trace envelope and the normalized wall Maxwellian. -/
lemma wl_wall_weights {p ρ θ P : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hP : 0 < P) :
    Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure ∧
    ∃ M ≥ (0 : ℝ), ∀ v, ang v ^ p * wlWallM ρ θ v ≤ M := by
  constructor
  · have h3 : Integrable (fun v : Vec3 => 3 * P * ang v ^ (-(p - 2))) volume :=
      (integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul _
    have hm : Measurable fun v : Vec3 => |v 0| * wlTraceDom p P v := by
      have h1 := wl_ang_meas
      have h2 := wl_pow_meas p
      have h4 := wl_coord_meas
      unfold wlTraceDom
      exact h4.abs.mul ((measurable_const.mul (measurable_const.add h1)).div h2)
    refine (h3.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)).restrict
    have ha := ang_pos v
    have h1 := one_le_ang v
    have hv : |v 0| ≤ ang v := by
      refine le_trans ?_ (norm_le_ang v)
      have := PiLp.norm_apply_le v 0
      rwa [Real.norm_eq_abs] at this
    have hq := wl_pow_pos p v
    have h5 : ang v ^ (-(p - 2)) = ang v ^ 2 / ang v ^ p := by
      rw [show -(p - 2) = 2 - p by ring, Real.rpow_sub ha]
      norm_num
    unfold wlTraceDom
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h5, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hq.le
    calc |v 0| * (P * (2 + ang v)) ≤ ang v * (P * (3 * ang v)) := by gcongr; linarith
      _ = 3 * P * ang v ^ 2 := by ring
  · obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
    have hj : 0 ≤ wallFlux ρ θ := by
      unfold wallFlux
      refine setIntegral_nonneg (measurableSet_lt measurable_const wl_coord_meas) fun w hw => ?_
      exact mul_nonneg (show 0 < w 0 from hw).le (maxwellian_pos hρ hθ 0 w).le
    refine ⟨K / wallFlux ρ θ, div_nonneg hK.le hj, fun v => ?_⟩
    unfold wlWallM
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h v) hj

/-- The outgoing value at a wall contact. -/
noncomputable def wlScatter (α ρ θ : ℝ) (A : WLTrace) (t : ℝ)
    (v : Vec3) : ℝ :=
  (1 - α) * A t (mirrorV v) + α * wlWallM ρ θ v * hitFlux (A t)

lemma wl_scatter_meas (α ρ θ : ℝ) {A : WLTrace}
    (hm : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (wlScatter α ρ θ A)) := by
  have h₁ : Measurable (fun q : ℝ × Vec3 => A q.1 (mirrorV q.2)) :=
    hm.comp (measurable_fst.prodMk (wl_mirror_meas.comp measurable_snd))
  have h₂ : Measurable (fun q : ℝ × Vec3 => wlWallM ρ θ q.2) :=
    (wl_wallM_meas ρ θ).comp measurable_snd
  have h₃ : Measurable (fun q : ℝ × Vec3 => hitFlux (A q.1)) :=
    (wl_hit_meas hm).comp measurable_fst
  exact (measurable_const.mul h₁).add ((measurable_const.mul h₂).mul h₃)

lemma wl_scatter_bound {p P b C τ α ρ θ M : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hC : 1 ≤ C) (hM : ∀ v, ang v ^ p * wlWallM ρ θ v ≤ M)
    (hb : M * hitFlux (wlTraceDom p P) ≤ b)
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    {A : WLTrace} (hA : WLTraceBound p P b C τ A)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) (v : Vec3) :
    0 ≤ wlScatter α ρ θ A t v ∧
      ang v ^ p * wlScatter α ρ θ A t v ≤ wlHeight b C τ t := by
  have h₁ : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hj := wl_hit_nonneg (hA.nonneg t)
  have hj' := wl_hit_le hA hi ht
  have hm := wl_wallM_nonneg hρ hθ v
  have ha := hA.height t ht (mirrorV v)
  rw [wl_mirror_ang] at ha
  have hbm : b ≤ wlHeight b C τ t := by
    rw [wl_height_eq ht]
    exact le_add_of_nonneg_right (mul_nonneg (wl_K_nonneg hC) ht.1)
  have hd : ang v ^ p * wlWallM ρ θ v * hitFlux (A t) ≤ wlHeight b C τ t := by
    calc
      _ ≤ ang v ^ p * wlWallM ρ θ v * hitFlux (wlTraceDom p P) :=
        mul_le_mul_of_nonneg_left hj' (mul_nonneg (wl_pow_pos p v).le hm)
      _ ≤ M * hitFlux (wlTraceDom p P) :=
        mul_le_mul_of_nonneg_right (hM v) (hj.trans hj')
      _ ≤ _ := hb.trans hbm
  unfold wlScatter
  constructor
  · exact add_nonneg (mul_nonneg h₁ (hA.nonneg t (mirrorV v)))
      (mul_nonneg (mul_nonneg hα.1 hm) hj)
  · calc
      _ = (1 - α) * (ang v ^ p * A t (mirrorV v)) +
          α * (ang v ^ p * wlWallM ρ θ v * hitFlux (A t)) := by ring
      _ ≤ (1 - α) * wlHeight b C τ t + α * wlHeight b C τ t :=
        add_le_add (mul_le_mul_of_nonneg_left ha h₁)
          (mul_le_mul_of_nonneg_left hd hα.1)
      _ = _ := by ring

lemma wl_scatter_order {p P b C τ α ρ θ : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    {A A' : WLTrace} (hA : WLTraceBound p P b C τ A)
    (hA' : WLTraceBound p P b C τ A') (h : A ≤ A')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) (v : Vec3) :
    wlScatter α ρ θ A t v ≤ wlScatter α ρ θ A' t v := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h t (mirrorV v)) (sub_nonneg.mpr hα.2)
  · exact mul_le_mul_of_nonneg_left (wl_hit_order hA hA' hi h ht)
      (mul_nonneg hα.1 (wl_wallM_nonneg hρ hθ v))

lemma wl_scatter_limit {p P b C τ : ℝ} (α ρ θ : ℝ)
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    {A : ℕ → WLTrace} {A' : WLTrace}
    (hA : ∀ n, WLTraceBound p P b C τ (A n))
    (h : ∀ t v, Tendsto (fun n => A n t v) atTop (𝓝 (A' t v)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) (v : Vec3) :
    Tendsto (fun n => wlScatter α ρ θ (A n) t v) atTop
      (𝓝 (wlScatter α ρ θ A' t v)) := by
  exact (tendsto_const_nhds.mul (h t (mirrorV v))).add
    (tendsto_const_nhds.mul (wl_hit_limit hA hi h ht))

/-- The value at the first point of a free segment. -/
noncomputable def wlBase (α ρ θ : ℝ) (f₀ : Phase → ℝ)
    (A : WLTrace) (z : Phase) : ℝ :=
  if 0 ≤ z.1 then f₀ z else wlScatter α ρ θ A (wlStart z) z.2

lemma wl_base_meas (α ρ θ : ℝ) {f₀ : Phase → ℝ} (hm : Measurable f₀)
    {A : WLTrace} (hA : Measurable (Function.uncurry A)) :
    Measurable (wlBase α ρ θ f₀ A) := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hm
    ((wl_scatter_meas α ρ θ hA).comp (wl_start_meas.prodMk measurable_snd))

lemma wl_base_bound {p P b C τ α ρ θ M : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hC : 1 ≤ C) (hPb : P ≤ b) (hM : ∀ v, ang v ^ p * wlWallM ρ θ v ≤ M)
    (hb : M * hitFlux (wlTraceDom p P) ≤ b)
    (hi : Integrable (fun v : Vec3 => |v 0| * wlTraceDom p P v) wlHitMeasure)
    {f₀ : Phase → ℝ} (hf : ∀ z, 0 ≤ f₀ z ∧ ang z.2 ^ p * f₀ z ≤ P)
    {A : WLTrace} (hA : WLTraceBound p P b C τ A)
    (z : Phase) (hz : wlStart z ∈ Icc (0 : ℝ) τ) :
    0 ≤ wlBase α ρ θ f₀ A z ∧
      ang z.2 ^ p * wlBase α ρ θ f₀ A z ≤ wlHeight b C τ (wlStart z) := by
  unfold wlBase
  split_ifs with hx
  · refine ⟨(hf z).1, (hf z).2.trans (hPb.trans ?_)⟩
    rw [wl_height_eq hz]
    exact le_add_of_nonneg_right (mul_nonneg (wl_K_nonneg hC) hz.1)
  · exact wl_scatter_bound hα hρ hθ hC hM hb hi hA hz z.2

noncomputable def wlFlow (b C τ : ℝ) (S : WLField)
    (Y : Phase → ℝ) : WLField :=
  fun t q =>
    if t ∈ Icc (0 : ℝ) τ ∧ 0 ≤ q.1 then
      wlRun b C S (wlBack t q) (wlStart (wlBack t q)) t (Y (wlBack t q))
    else 0

lemma wl_flow_eval {b C τ : ℝ} {S : WLField} {Y : Phase → ℝ}
    (z : Phase) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ)
    (hx : 0 ≤ z.1 + t * z.2 0) :
    wlFlow b C τ S Y t (wlPoint z t) =
      wlRun b C S z (wlStart z) t (Y z) := by
  have h : t ∈ Icc (0 : ℝ) τ ∧ 0 ≤ (wlPoint z t).1 := ⟨ht, hx⟩
  simp only [wlFlow, ite_eq_left h, wl_back_point]

lemma wl_flow_meas {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) {Y : Phase → ℝ} (hY : Measurable Y) :
    Measurable (Function.uncurry (wlFlow b C τ S Y)) := by
  have he : MeasurableSet {q : ℝ × Phase | q.1 ∈ Icc (0 : ℝ) τ ∧ 0 ≤ q.2.1} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd.fst)
  exact Measurable.ite he
    (wl_run_meas hS wl_back_meas (wl_start_meas.comp wl_back_meas)
      measurable_fst (hY.comp wl_back_meas)) measurable_const

lemma wl_flow_box {p b C τ : ℝ}
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    {S : WLField} (hS : WLSrcBox p b C τ S) {Y : Phase → ℝ}
    (hm : Measurable Y)
    (hY : ∀ z, wlStart z ∈ Icc (0 : ℝ) τ →
      0 ≤ Y z ∧ ang z.2 ^ p * Y z ≤ wlHeight b C τ (wlStart z)) :
    WLBox p b C τ (wlFlow b C τ S Y) := by
  refine ⟨wl_flow_meas hS hm, ?_⟩
  intro t q
  by_cases h : t ∈ Icc (0 : ℝ) τ ∧ 0 ≤ q.1
  · let z := wlBack t q
    have hx : 0 ≤ z.1 + t * z.2 0 := by
      change 0 ≤ q.1 - t * q.2 0 + t * q.2 0
      simpa using h.2
    obtain ⟨hz, hzt⟩ := wl_start_mem h.1 hx
    obtain ⟨hy, hy'⟩ := hY z hz
    rw [wlFlow, ite_eq_left h]
    exact ⟨wl_run_nonneg hS z _ _ hy, wl_run_height hS z hz.1 hzt h.1.2 hy'⟩
  · rw [wlFlow, ite_eq_right h, mul_zero]
    exact ⟨le_rfl, (ha t).1⟩

lemma wl_flow_init {b C τ α ρ θ : ℝ} (hτ : 0 < τ)
    (S : WLField) (f₀ : Phase → ℝ) (A : WLTrace) :
    wlFlow b C τ S (wlBase α ρ θ f₀ A) 0 =ᵐ[volume.restrict aboveMirror] f₀ := by
  have he : MeasurableSet aboveMirror :=
    measurableSet_lt measurable_const measurable_fst
  filter_upwards [ae_restrict_mem he] with z hz
  have hx : 0 ≤ z.1 := (show 0 < z.1 from hz).le
  have h : (0 : ℝ) ∈ Icc 0 τ ∧ 0 ≤ z.1 := ⟨⟨le_rfl, hτ.le⟩, hx⟩
  have hb : wlBack 0 z = z := by simp [wlBack]
  have hs : wlStart z = 0 := by simp [wlStart, hx]
  rw [wlFlow, ite_eq_left h, hb, hs, wl_run_self, wlBase, ite_eq_left hx]

lemma wl_flow_order {p b C τ : ℝ} {S S' : WLField}
    (hS : WLSrcBox p b C τ S) (hS' : WLSrcBox p b C τ S') (h : S ≤ S')
    {Y Y' : Phase → ℝ}
    (hY : ∀ z, wlStart z ∈ Icc (0 : ℝ) τ → Y z ≤ Y' z) :
    wlFlow b C τ S Y ≤ wlFlow b C τ S' Y' := by
  intro t q
  unfold wlFlow
  split_ifs with ht
  · have hx : 0 ≤ (wlBack t q).1 + t * (wlBack t q).2 0 := by
      simpa [wlBack] using ht.2
    exact wl_run_order hS hS' h _ _ _ (hY _ (wl_start_mem ht.1 hx).1)
  · exact le_rfl

lemma wl_flow_limit {p b C τ : ℝ} {S : ℕ → WLField} {S' : WLField}
    (hS : ∀ n, WLSrcBox p b C τ (S n)) (h : WLSeq S S')
    {Y : ℕ → Phase → ℝ} {Y' : Phase → ℝ}
    (hY : ∀ z, wlStart z ∈ Icc (0 : ℝ) τ →
      Tendsto (fun n => Y n z) atTop (𝓝 (Y' z))) :
    WLSeq (fun n => wlFlow b C τ (S n) (Y n)) (wlFlow b C τ S' Y') := by
  intro t q
  by_cases ht : t ∈ Icc (0 : ℝ) τ ∧ 0 ≤ q.1
  · have hx : 0 ≤ (wlBack t q).1 + t * (wlBack t q).2 0 := by
      simpa [wlBack] using ht.2
    simp only [wlFlow, ite_eq_left ht]
    exact wl_run_limit hS h _ _ _ (hY _ (wl_start_mem ht.1 hx).1)
  · simp only [wlFlow, ite_eq_right ht]
    exact tendsto_const_nhds

lemma wl_flow_mild {p b C τ : ℝ} {S : WLField}
    (hS : WLSrcBox p b C τ S) (Y : Phase → ℝ) :
    WLMild τ (wlFlow b C τ S Y) (wlForce b C S (wlFlow b C τ S Y)) := by
  apply Eventually.of_forall
  intro z s hs t ht hst hx hxs hxt
  have has := (wl_start_le hs.1 hxs).2
  obtain ⟨hi, he⟩ := wl_run_mild hS z (Y z) has hst
  have hcongr :
      (fun r => S r (wlPoint z r) -
        wlRate b C z.2 * wlRun b C S z (wlStart z) r (Y z))
        =ᵐ[volume.restrict (Ioc s t)]
      (fun r => wlForce b C S (wlFlow b C τ S Y) r (wlPoint z r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrτ : r ∈ Icc (0 : ℝ) τ := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hxr : 0 ≤ z.1 + r * z.2 0 := by
      rcases hr.2.eq_or_lt with hrt | hrt
      · simpa [hrt] using hxt
      · exact (hx r ⟨hr.1, hrt⟩).le
    unfold wlForce
    rw [wl_flow_eval z hrτ hxr]
    rfl
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hi ⊢
    exact hi.congr hcongr
  · change wlFlow b C τ S Y t (wlPoint z t) =
      wlFlow b C τ S Y s (wlPoint z s) +
        ∫ r in s..t, wlForce b C S (wlFlow b C τ S Y) r (wlPoint z r)
    rw [wl_flow_eval z ht hxt, wl_flow_eval z hs hxs]
    rw [intervalIntegral.integral_of_le hst] at he ⊢
    rw [he, integral_congr_ae hcongr]

noncomputable def wlResponse (b C τ α ρ θ : ℝ) (f₀ : Phase → ℝ)
    (S : WLField) : WLField :=
  wlFlow b C τ S (wlBase α ρ θ f₀ (wlIncoming b C f₀ S))

lemma wl_response_in {b C τ α ρ θ : ℝ} {f₀ : Phase → ℝ}
    {S : WLField} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ)
    (v : Vec3) (hv : v 0 ≤ 0) :
    wlResponse b C τ α ρ θ f₀ S t (0, v) = wlIncoming b C f₀ S t v := by
  have hx : 0 ≤ (wlBack t (0, v)).1 := by
    change 0 ≤ (0 : ℝ) - t * v 0
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hv)
  have hs : wlStart (wlBack t (0, v)) = 0 := by
    rw [wlStart, ite_eq_left hx]
  have h : t ∈ Icc (0 : ℝ) τ ∧ 0 ≤ ((0, v) : Phase).1 := ⟨ht, le_rfl⟩
  unfold wlResponse wlFlow
  rw [ite_eq_left h, hs, wlBase, ite_eq_left hx]
  rfl

lemma wl_response_hit {b C τ α ρ θ : ℝ} {f₀ : Phase → ℝ}
    {S : WLField} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    hitFlux (fun w => wlResponse b C τ α ρ θ f₀ S t (0, w)) =
      hitFlux (wlIncoming b C f₀ S t) := by
  have hs : MeasurableSet {v : Vec3 | v 0 < 0} :=
    measurableSet_lt wl_coord_meas measurable_const
  unfold hitFlux
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with v hv
  rw [wl_response_in ht v (show v 0 < 0 from hv).le]

lemma wl_response_wall (b C τ α ρ θ : ℝ) (f₀ : Phase → ℝ)
    (S : WLField) :
    WLWall α ρ θ τ (wlResponse b C τ α ρ θ f₀ S) := by
  apply Eventually.of_forall
  intro t ht ht0
  apply Eventually.of_forall
  intro v hv
  have hx : ¬ 0 ≤ (wlBack t (0, v)).1 := by
    change ¬ 0 ≤ (0 : ℝ) - t * v 0
    linarith [mul_pos ht0 hv]
  have h : t ∈ Icc (0 : ℝ) τ ∧ 0 ≤ ((0, v) : Phase).1 := ⟨ht, le_rfl⟩
  have hm : mirrorV v 0 ≤ 0 := by
    rw [wl_mirror_zero]
    exact neg_nonpos.mpr hv.le
  rw [wl_response_hit ht, wl_response_in ht (mirrorV v) hm]
  change wlFlow b C τ S (wlBase α ρ θ f₀ (wlIncoming b C f₀ S)) t (0, v) = _
  rw [wlFlow, ite_eq_left h, wl_start_out ht0 hv, wl_run_self,
    wlBase, ite_eq_right hx, wl_start_out ht0 hv]
  rfl

/-- Damped free transport, with the incoming trace computed before the outgoing trace. -/
lemma wl_linear {p ρ θ P : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hP : 0 < P) :
    ∃ b ≥ max 1 P, ∀ C ≥ (1 : ℝ), ∀ τ > (0 : ℝ), wlK b C * τ ≤ P →
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ →
        (∀ z, 0 ≤ f₀ z ∧ ang z.2 ^ p * f₀ z ≤ P) →
        ∃ R : WLField → WLField, WLLinear p b C α ρ θ τ f₀ R := by
  obtain ⟨hi, M, _, hM⟩ := wl_wall_weights hp hρ hθ hP
  let b := max (max 1 P) (M * hitFlux (wlTraceDom p P))
  have hb : max 1 P ≤ b := le_max_left _ _
  have hb' : M * hitFlux (wlTraceDom p P) ≤ b := le_max_right _ _
  have hb₁ : 1 ≤ b := (le_max_left _ _).trans hb
  have hPb : P ≤ b := (le_max_right _ _).trans hb
  refine ⟨b, hb, ?_⟩
  intro C hC τ hτ hsmall α hα f₀ hm hf
  have ha := wl_height_mem hb₁ hC hτ (hsmall.trans hPb)
  have hA : ∀ S, WLSrcBox p b C τ S →
      WLTraceBound p P b C τ (wlIncoming b C f₀ S) :=
    fun _ hS => wl_incoming_bound hP hb₁ hPb hC hτ hsmall hm hf hS
  let R := wlResponse b C τ α ρ θ f₀
  refine ⟨R, ?_⟩
  constructor
  · intro S hS
    exact wl_flow_box ha hS
      (wl_base_meas α ρ θ hm (hA S hS).meas)
      (wl_base_bound hα hρ hθ hC hPb hM hb' hi hf (hA S hS))
  · intro S _
    exact wl_flow_init hτ S f₀ (wlIncoming b C f₀ S)
  · intro S hS
    exact wl_flow_mild hS (wlBase α ρ θ f₀ (wlIncoming b C f₀ S))
  · intro S _
    exact wl_response_wall b C τ α ρ θ f₀ S
  · intro S S' hS hS' h
    apply wl_flow_order hS hS' h
    intro z hz
    unfold wlBase
    split_ifs with hx
    · exact le_rfl
    · exact wl_scatter_order hα hρ hθ hi (hA S hS) (hA S' hS')
        (wl_incoming_order f₀ hS hS' h) hz z.2
  · intro S S' hS _ h
    apply wl_flow_limit hS h
    intro z hz
    by_cases hx : 0 ≤ z.1
    · simp only [wlBase, ite_eq_left hx]
      exact tendsto_const_nhds
    · simp only [wlBase, ite_eq_right hx]
      exact wl_scatter_limit α ρ θ hi (fun n => hA (S n) (hS n))
        (wl_incoming_limit f₀ hS h) hz z.2

end DiffusionWaves
