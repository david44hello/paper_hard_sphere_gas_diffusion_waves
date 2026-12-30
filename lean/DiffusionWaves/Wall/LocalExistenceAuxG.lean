-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxC

public import GasFollowsEuler.Steps.FluxAux

import Mathlib.Tactic

@[expose] public section

/-!
# The balance of a weighted integral above the wall

A function solves `∂_t d + v₁ ∂_x d = s - λ(v) d` along the free paths above the wall, and it is zero at the time zero. The weight is
`w(v) e^{-x/R}`.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-- The balance on one segment of a free path. -/
lemma wl_segment {R σ e x c lam w : ℝ} (hR : 0 < R) (hσe : σ ≤ e) (hlam : 0 ≤ lam) (hw : 0 ≤ w) {D s : ℝ → ℝ}
    (hD0 : ∀ r, 0 ≤ D r) (hs0 : ∀ r, 0 ≤ s r) (hs : IntervalIntegrable s volume σ e) (hDi : IntervalIntegrable D volume σ e)
    (hD : ∀ r ∈ Icc σ e, D r = D σ + ∫ q in σ..r, (s q - lam * D q)) :
    ENNReal.ofReal (w * Real.exp (-(x + e * c) / R) * D e) +
        (∫⁻ r in Ioc σ e, ENNReal.ofReal (w * Real.exp (-(x + r * c) / R) * (lam * D r))) ≤
      ENNReal.ofReal (w * Real.exp (-(x + σ * c) / R) * D σ) +
        ∫⁻ r in Ioc σ e, ENNReal.ofReal (w * Real.exp (-(x + r * c) / R) * (s r + |c| / R * D r)) := by
  let B : ℝ → ℝ := fun r => w * Real.exp (-(x + r * c) / R)
  let β : ℝ → ℝ := fun r => -(c / R) * B r
  have hBc : Continuous B := by unfold B; fun_prop
  have hβc : Continuous β := by unfold β; fun_prop
  have hB0 : ∀ r, 0 ≤ B r := fun r => mul_nonneg hw (Real.exp_pos _).le
  have hBd : ∀ r, HasDerivAt B (β r) r := by
    intro r
    have h1 : HasDerivAt (fun q : ℝ => -(x + q * c) / R) (-(1 * c) / R) r :=
      ((((hasDerivAt_id' r).mul_const c).const_add x).neg).div_const R
    refine (h1.exp.const_mul w).congr_deriv ?_
    simp only [β, B]
    ring
  have hB : ∀ r ∈ Icc σ e, B r = B σ + ∫ q in σ..r, β q := by
    intro r _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hBd q) (hβc.intervalIntegrable _ _)]
    ring
  have hα : IntervalIntegrable (fun q => s q - lam * D q) volume σ e := hs.sub (hDi.const_mul lam)
  obtain ⟨_, h⟩ := ec_prod_ac hσe hα (hβc.intervalIntegrable σ e) hD hB
  have hi1 : IntervalIntegrable (fun r => B r * (lam * D r)) volume σ e :=
    (hDi.const_mul lam).continuousOn_mul hBc.continuousOn
  have hi2 : IntervalIntegrable (fun r => B r * (s r + |c| / R * D r)) volume σ e :=
    (hs.add (hDi.const_mul _)).continuousOn_mul hBc.continuousOn
  have hi3 : IntervalIntegrable (fun r => (s r - lam * D r) * B r + D r * β r) volume σ e :=
    (hα.mul_continuousOn hBc.continuousOn).add (hDi.mul_continuousOn hβc.continuousOn)
  have hreal : B e * D e + (∫ r in σ..e, B r * (lam * D r)) ≤ B σ * D σ + ∫ r in σ..e, B r * (s r + |c| / R * D r) := by
    have h1 : (∫ r in σ..e, ((s r - lam * D r) * B r + D r * β r)) + (∫ r in σ..e, B r * (lam * D r)) ≤
        ∫ r in σ..e, B r * (s r + |c| / R * D r) := by
      rw [← intervalIntegral.integral_add hi3 hi1]
      refine intervalIntegral.integral_mono_on hσe (hi3.add hi1) hi2 fun r _ => ?_
      have h2 : -(c / R) ≤ |c| / R := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_le_abs c) hR.le
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hB0 r) (hD0 r))
      simp only [β]
      linarith
    linarith
  have hL0 : ∀ r, 0 ≤ B r * (lam * D r) := fun r => mul_nonneg (hB0 r) (mul_nonneg hlam (hD0 r))
  have hR0 : ∀ r, 0 ≤ B r * (s r + |c| / R * D r) := fun r =>
    mul_nonneg (hB0 r) (add_nonneg (hs0 r) (mul_nonneg (div_nonneg (abs_nonneg c) hR.le) (hD0 r)))
  rw [intervalIntegral.integral_of_le hσe, intervalIntegral.integral_of_le hσe] at hreal
  have e1 : (∫⁻ r in Ioc σ e, ENNReal.ofReal (B r * (lam * D r))) = ENNReal.ofReal (∫ r in Ioc σ e, B r * (lam * D r)) :=
    (ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hσe).mp hi1) (Eventually.of_forall hL0)).symm
  have e2 : (∫⁻ r in Ioc σ e, ENNReal.ofReal (B r * (s r + |c| / R * D r))) =
      ENNReal.ofReal (∫ r in Ioc σ e, B r * (s r + |c| / R * D r)) :=
    (ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hσe).mp hi2) (Eventually.of_forall hR0)).symm
  show ENNReal.ofReal (B e * D e) + (∫⁻ r in Ioc σ e, ENNReal.ofReal (B r * (lam * D r))) ≤
    ENNReal.ofReal (B σ * D σ) + ∫⁻ r in Ioc σ e, ENNReal.ofReal (B r * (s r + |c| / R * D r))
  rw [e1, e2, ← ENNReal.ofReal_add (mul_nonneg (hB0 e) (hD0 e)) (integral_nonneg hL0),
    ← ENNReal.ofReal_add (mul_nonneg (hB0 σ) (hD0 σ)) (integral_nonneg hR0)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The integrand of the balance, zero below the wall. -/
noncomputable def wlAbove (R : ℝ) (w : Vec3 → ℝ) (g : Phase → ℝ) (z : Phase) : ℝ≥0∞ :=
  if 0 < z.1 then ENNReal.ofReal (w z.2 * Real.exp (-z.1 / R) * g z) else 0

lemma wl_above_meas {X : Type*} [MeasurableSpace X] (R : ℝ) {w : Vec3 → ℝ} (hw : Measurable w) {g : X → Phase → ℝ}
    (hg : Measurable (Function.uncurry g)) : Measurable fun q : X × Phase => wlAbove R w (g q.1) q.2 := by
  have h1 : Measurable fun q : X × Phase => w q.2.2 := hw.comp measurable_snd.snd
  have h2 : Measurable fun q : X × Phase => Real.exp (-q.2.1 / R) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst) ((h1.mul h2).mul hg).ennreal_ofReal measurable_const

/-- The value at the time of the contact with the wall, for the velocities in `P`. -/
noncomputable def wlContact (P : Set Vec3) (t : ℝ) (H : ℝ × Vec3 → ℝ≥0∞) (z : Phase) : ℝ≥0∞ :=
  open Classical in if z.2 ∈ P ∧ -z.1 / z.2 0 ∈ Ioc 0 t then H (-z.1 / z.2 0, z.2) else 0

lemma wl_contact_meas {P : Set Vec3} (hP : MeasurableSet P) (t : ℝ) {H : ℝ × Vec3 → ℝ≥0∞} (hH : Measurable H) :
    Measurable (wlContact P t H) := by
  classical
  have h1 : Measurable fun z : Phase => -z.1 / z.2 0 := by
    have := wl_coord_meas
    fun_prop
  unfold wlContact
  exact Measurable.ite ((hP.preimage measurable_snd).inter (measurableSet_Ioc.preimage h1)) (hH.comp (h1.prodMk measurable_snd)) measurable_const

/-- The substitution `x = -r v₁`. -/
lemma wl_contact_integral {P : Set Vec3} (hP : MeasurableSet P) (h0 : ∀ v ∈ P, v 0 ≠ 0) (t : ℝ) {H : ℝ × Vec3 → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z : Phase, wlContact P t H z) = ∫⁻ r in Ioc 0 t, ∫⁻ v in P, ENNReal.ofReal |v 0| * H (r, v) := by
  classical
  have hc := wl_coord_meas
  have h1 : (∫⁻ z : Phase, wlContact P t H z) = ∫⁻ v : Vec3, ∫⁻ x : ℝ, wlContact P t H (x, v) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (wl_contact_meas hP t hH).aemeasurable]
  have h2 : ∀ v : Vec3, (∫⁻ x : ℝ, wlContact P t H (x, v)) = P.indicator (fun v => ∫⁻ r in Ioc 0 t, ENNReal.ofReal |v 0| * H (r, v)) v := by
    intro v
    by_cases hv : v ∈ P
    · rw [indicator_of_mem hv]
      have hv0 := h0 v hv
      have hHv : Measurable fun r => H (r, v) := hH.comp (measurable_id.prodMk measurable_const)
      have h3 : Measurable ((Ioc 0 t).indicator fun r => H (r, v)) := hHv.indicator measurableSet_Ioc
      have h4 : (fun x : ℝ => wlContact P t H (x, v)) = fun x => (Ioc 0 t).indicator (fun r => H (r, v)) (-(v 0)⁻¹ * x + 0) := by
        funext x
        have hx : -(v 0)⁻¹ * x + 0 = -x / v 0 := by field_simp; ring
        rw [hx]
        by_cases hr : -x / v 0 ∈ Ioc 0 t
        · rw [indicator_of_mem hr]
          exact ite_eq_left ⟨hv, hr⟩
        · rw [indicator_of_notMem hr]
          exact ite_eq_right fun h => hr h.2
      rw [h4, FluxTools.lintegral_affine (neg_ne_zero.mpr (inv_ne_zero hv0)) 0 h3, lintegral_indicator measurableSet_Ioc,
        lintegral_const_mul _ hHv]
      congr 2
      rw [inv_neg, inv_inv, abs_neg]
    · rw [indicator_of_notMem hv]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      exact ite_eq_right fun h => hv h.1
  rw [h1, lintegral_congr h2, lintegral_indicator hP]
  refine lintegral_lintegral_swap ?_
  have h5 : Measurable fun q : Vec3 × ℝ => ENNReal.ofReal |q.1 0| * H (q.2, q.1) := by
    have h6 : Measurable fun q : Vec3 × ℝ => H (q.2, q.1) := hH.comp (measurable_snd.prodMk measurable_fst)
    have h7 : Measurable fun q : Vec3 × ℝ => q.1 0 := hc.comp measurable_fst
    exact h7.abs.ennreal_ofReal.mul h6
  exact h5.aemeasurable

/-- The balance along one free path. -/
lemma wl_path {τ R : ℝ} (hR : 0 < R) {d s : WLField} {lam w : Vec3 → ℝ} (hdm : Measurable (Function.uncurry d))
    (hsm : Measurable (Function.uncurry s)) (hlam : ∀ v, 0 ≤ lam v) (hw : ∀ v, 0 ≤ w v) (hd0 : ∀ t z, 0 ≤ d t z) (hs0 : ∀ t z, 0 ≤ s t z)
    (hbd : ∀ v, ∃ M : ℝ, ∀ t x, d t (x, v) ≤ M ∧ s t (x, v) ≤ M) {t : ℝ} (ht : t ∈ Icc 0 τ) {z : Phase} (hv : z.2 0 ≠ 0) (hx : z.1 ≠ 0)
    (hxt : z.1 + t * z.2 0 ≠ 0) (hinit : 0 < z.1 → d 0 z = 0)
    (hmild : ∀ s' ∈ Icc (0 : ℝ) τ, ∀ t' ∈ Icc (0 : ℝ) τ, s' ≤ t' → (∀ r ∈ Ioo s' t', 0 < z.1 + r * z.2 0) →
      0 ≤ z.1 + s' * z.2 0 → 0 ≤ z.1 + t' * z.2 0 →
        IntervalIntegrable (fun r => s r (z.1 + r * z.2 0, z.2) - lam z.2 * d r (z.1 + r * z.2 0, z.2)) volume s' t' ∧
        d t' (z.1 + t' * z.2 0, z.2) = d s' (z.1 + s' * z.2 0, z.2) +
          ∫ r in s'..t', (s r (z.1 + r * z.2 0, z.2) - lam z.2 * d r (z.1 + r * z.2 0, z.2))) :
    wlAbove R w (d t) (z.1 + t * z.2 0, z.2) + wlContact {v | v 0 < 0} t (fun k => ENNReal.ofReal (w k.2 * d k.1 (0, k.2))) z +
        (∫⁻ r in Ioc 0 t, wlAbove R w (fun y => lam y.2 * d r y) (z.1 + r * z.2 0, z.2)) ≤
      wlContact {v | 0 < v 0} t (fun k => ENNReal.ofReal (w k.2 * d k.1 (0, k.2))) z +
        ∫⁻ r in Ioc 0 t, wlAbove R w (fun y => s r y + |y.2 0| / R * d r y) (z.1 + r * z.2 0, z.2) := by
  obtain ⟨M, hM⟩ := hbd z.2
  set v := z.2 with hvdef
  set c := v 0 with hc
  have hpath : Measurable fun r : ℝ => ((r, (z.1 + r * c, v)) : ℝ × Phase) := by fun_prop
  have hDm : Measurable fun r => d r (z.1 + r * c, v) := hdm.comp hpath
  have hSm : Measurable fun r => s r (z.1 + r * c, v) := hsm.comp hpath
  -- the balance on a segment, with the integrals over all times
  have hseg : ∀ σ e : ℝ, 0 ≤ σ → σ ≤ e → e ≤ t → (∀ r ∈ Ioo σ e, 0 < z.1 + r * c) → 0 ≤ z.1 + σ * c → 0 ≤ z.1 + e * c →
      (∀ r ∈ Ioc 0 t, 0 < z.1 + r * c → r ∈ Icc σ e) →
      ENNReal.ofReal (w v * Real.exp (-(z.1 + e * c) / R) * d e (z.1 + e * c, v)) +
          (∫⁻ r in Ioc 0 t, wlAbove R w (fun y => lam y.2 * d r y) (z.1 + r * c, v)) ≤
        ENNReal.ofReal (w v * Real.exp (-(z.1 + σ * c) / R) * d σ (z.1 + σ * c, v)) +
          ∫⁻ r in Ioc 0 t, wlAbove R w (fun y => s r y + |y.2 0| / R * d r y) (z.1 + r * c, v) := by
    intro σ e hσ hσe het hpos hxσ hxe hsub
    have hD : ∀ r ∈ Icc σ e, d r (z.1 + r * c, v) = d σ (z.1 + σ * c, v) +
        ∫ q in σ..r, (s q (z.1 + q * c, v) - lam v * d q (z.1 + q * c, v)) := by
      intro r hr
      refine (hmild σ ⟨hσ, hσe.trans (het.trans ht.2)⟩ r ⟨hσ.trans hr.1, hr.2.trans (het.trans ht.2)⟩ hr.1
        (fun q hq => hpos q ⟨hq.1, hq.2.trans_le hr.2⟩) hxσ ?_).2
      rcases hr.1.eq_or_lt with h | h
      · rw [← h]; exact hxσ
      · rcases hr.2.eq_or_lt with h' | h'
        · rw [h']; exact hxe
        · exact (hpos r ⟨h, h'⟩).le
    have hI : ∀ {F : ℝ → ℝ}, Measurable F → (∀ r, 0 ≤ F r ∧ F r ≤ M) → IntervalIntegrable F volume σ e := fun hF hb =>
      LocalAux.uniq_ii hF hσe (C := M) fun r _ => by rw [abs_of_nonneg (hb r).1]; exact (hb r).2
    have h1 := wl_segment (x := z.1) (c := c) hR hσe (hlam v) (hw v) (D := fun r => d r (z.1 + r * c, v)) (s := fun r => s r (z.1 + r * c, v))
      (fun r => hd0 _ _) (fun r => hs0 _ _) (hI hSm fun r => ⟨hs0 _ _, (hM r _).2⟩) (hI hDm fun r => ⟨hd0 _ _, (hM r _).1⟩) hD
    refine le_trans (add_le_add le_rfl ?_) (h1.trans (add_le_add le_rfl ?_))
    · -- the times with the path above the wall lie in the segment
      calc (∫⁻ r in Ioc 0 t, wlAbove R w (fun y => lam y.2 * d r y) (z.1 + r * c, v))
          ≤ ∫⁻ r in Ioc 0 t, (Icc σ e).indicator (fun r => ENNReal.ofReal (w v * Real.exp (-(z.1 + r * c) / R) * (lam v * d r (z.1 + r * c, v)))) r := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
            unfold wlAbove
            split_ifs with h
            · rw [indicator_of_mem (hsub r hr h)]
            · exact bot_le
        _ ≤ ∫⁻ r, (Icc σ e).indicator (fun r => ENNReal.ofReal (w v * Real.exp (-(z.1 + r * c) / R) * (lam v * d r (z.1 + r * c, v)))) r :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ r in Ioc σ e, ENNReal.ofReal (w v * Real.exp (-(z.1 + r * c) / R) * (lam v * d r (z.1 + r * c, v))) := by
            rw [lintegral_indicator measurableSet_Icc]
            exact (setLIntegral_congr Ioc_ae_eq_Icc).symm
    · calc (∫⁻ r in Ioc σ e, ENNReal.ofReal (w v * Real.exp (-(z.1 + r * c) / R) * (s r (z.1 + r * c, v) + |c| / R * d r (z.1 + r * c, v))))
          = ∫⁻ r in Ioo σ e, ENNReal.ofReal (w v * Real.exp (-(z.1 + r * c) / R) * (s r (z.1 + r * c, v) + |c| / R * d r (z.1 + r * c, v))) :=
            (setLIntegral_congr Ioo_ae_eq_Ioc).symm
        _ = ∫⁻ r in Ioo σ e, wlAbove R w (fun y => s r y + |y.2 0| / R * d r y) (z.1 + r * c, v) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
            exact (ite_eq_left (hpos r hr)).symm
        _ ≤ _ := lintegral_mono_set (show Ioo σ e ⊆ Ioc 0 t from fun r hr => ⟨hσ.trans_lt hr.1, hr.2.le.trans het⟩)
  have habs : ∀ r (g : Phase → ℝ), 0 < z.1 + r * c → wlAbove R w g (z.1 + r * c, v) =
      ENNReal.ofReal (w v * Real.exp (-(z.1 + r * c) / R) * g (z.1 + r * c, v)) := fun r g h => ite_eq_left h
  have hbel : ∀ r (g : Phase → ℝ), z.1 + r * c ≤ 0 → wlAbove R w g (z.1 + r * c, v) = 0 := fun r g h => ite_eq_right (not_lt.mpr h)
  have hcontact : ∀ P : Set Vec3, v ∈ P → -z.1 / c ∈ Ioc 0 t → wlContact P t (fun k => ENNReal.ofReal (w k.2 * d k.1 (0, k.2))) z =
      ENNReal.ofReal (w v * d (-z.1 / c) (0, v)) := fun P h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hfree : ∀ P : Set Vec3, ¬ (v ∈ P ∧ -z.1 / c ∈ Ioc 0 t) → wlContact P t (fun k => ENNReal.ofReal (w k.2 * d k.1 (0, k.2))) z = 0 :=
    fun P h => ite_eq_right h
  have hzero : z.1 + -z.1 / c * c = 0 := by field_simp; ring
  have hstart : 0 < z.1 → ENNReal.ofReal (w v * Real.exp (-(z.1 + 0 * c) / R) * d 0 (z.1 + 0 * c, v)) = 0 := fun h => by
    have h1 : d 0 (z.1 + 0 * c, v) = 0 := by rw [zero_mul, add_zero]; exact hinit h
    rw [h1, mul_zero, ENNReal.ofReal_zero]
  have hall : (∀ r ∈ Ioc 0 t, z.1 + r * c ≤ 0) → (∫⁻ r in Ioc 0 t, wlAbove R w (fun y => lam y.2 * d r y) (z.1 + r * c, v)) = 0 := fun h => by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun r hr => hbel r _ (h r hr), lintegral_zero]
  rcases ht.1.eq_or_lt with ht0 | ht0
  · -- the time zero
    have hI0 : Ioc (0 : ℝ) t = ∅ := by rw [← ht0]; exact Ioc_self 0
    have h1 : ∀ P : Set Vec3, wlContact P t (fun k => ENNReal.ofReal (w k.2 * d k.1 (0, k.2))) z = 0 := fun P =>
      hfree P fun h => by have := h.2; rw [hI0] at this; exact this
    rw [h1, hI0]
    simp only [Measure.restrict_empty, lintegral_zero_measure, add_zero]
    refine le_of_eq_of_le ?_ bot_le
    rcases lt_or_gt_of_ne hx with h | h
    · exact hbel t _ (by rw [← ht0]; linarith)
    · rw [habs t _ (by rw [← ht0]; linarith), ← ht0]
      exact hstart h
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hnotin : v ∉ {v : Vec3 | 0 < v 0} := fun h => absurd (show 0 < v 0 from h) (not_lt.mpr hneg.le)
    rw [hfree {v | 0 < v 0} fun h => hnotin h.1, zero_add]
    rcases lt_or_gt_of_ne hx with hx0 | hx0
    · -- always below the wall
      have h1 : ∀ r, 0 ≤ r → z.1 + r * c ≤ 0 := fun r hr => by linarith [mul_nonpos_of_nonneg_of_nonpos hr hneg.le]
      rw [hbel t _ (h1 t ht.1), hall fun r hr => h1 r hr.1.le, hfree _ fun h => ?_]
      · simp
      · have := div_neg_of_pos_of_neg (neg_pos.mpr hx0) hneg
        exact absurd h.2.1 (not_lt.mpr this.le)
    · rcases lt_or_gt_of_ne hxt with hxt0 | hxt0
      · -- it hits the wall
        have h1 : 0 < -z.1 / c := div_pos_of_neg_of_neg (neg_neg_of_pos hx0) hneg
        have hmono : ∀ r, 0 < z.1 + r * c ↔ r < -z.1 / c := fun r => by
          rw [lt_div_iff_of_neg hneg]
          constructor <;> intro h <;> linarith
        have h2 : -z.1 / c < t := by
          by_contra h
          rcases (not_lt.mp h).eq_or_lt with h' | h'
          · rw [h', hzero] at hxt0; exact lt_irrefl _ hxt0
          · exact absurd ((hmono t).mpr h') (not_lt.mpr hxt0.le)
        have h3 := hseg 0 (-z.1 / c) le_rfl h1.le h2.le (fun r hr => (hmono r).mpr hr.2) (by linarith) hzero.symm.le
          (fun r hr h => ⟨hr.1.le, ((hmono r).mp h).le⟩)
        rw [hstart hx0, zero_add, hzero, neg_zero, zero_div, Real.exp_zero, mul_one] at h3
        rw [hbel t _ hxt0.le, zero_add, hcontact {v | v 0 < 0} hneg ⟨h1, h2.le⟩]
        exact h3
      · -- it stays above the wall
        have h1 : ∀ r ∈ Icc 0 t, 0 < z.1 + r * c := fun r hr => by
          have := mul_le_mul_of_nonpos_right hr.2 hneg.le
          linarith
        have h3 := hseg 0 t le_rfl ht.1 le_rfl (fun r hr => h1 r ⟨hr.1.le, hr.2.le⟩) (by linarith) hxt0.le (fun r hr _ => ⟨hr.1.le, hr.2⟩)
        rw [hstart hx0, zero_add] at h3
        rw [habs t _ hxt0, hfree _ fun h => ?_, add_zero]
        · exact h3
        · have h4 := h1 _ ⟨h.2.1.le, h.2.2⟩
          rw [hzero] at h4
          exact lt_irrefl _ h4
  · have hnotin : v ∉ {v : Vec3 | v 0 < 0} := fun h => absurd (show v 0 < 0 from h) (not_lt.mpr hpos.le)
    rw [hfree {v | v 0 < 0} fun h => hnotin h.1, add_zero]
    rcases lt_or_gt_of_ne hx with hx0 | hx0
    · have h1 : 0 < -z.1 / c := div_pos (neg_pos.mpr hx0) hpos
      have hmono : ∀ r, 0 < z.1 + r * c ↔ -z.1 / c < r := fun r => by
        rw [div_lt_iff₀ hpos]
        constructor <;> intro h <;> linarith
      rcases lt_or_gt_of_ne hxt with hxt0 | hxt0
      · -- it does not reach the wall
        have h2 : ∀ r ∈ Ioc 0 t, z.1 + r * c ≤ 0 := fun r hr => by
          have := mul_le_mul_of_nonneg_right hr.2 hpos.le
          linarith
        rw [hbel t _ hxt0.le, hall h2]
        simp
      · -- it leaves the wall
        have h2 := (hmono t).mp hxt0
        have h3 := hseg (-z.1 / c) t h1.le h2.le le_rfl (fun r hr => (hmono r).mpr hr.1) hzero.symm.le hxt0.le
          (fun r hr h => ⟨((hmono r).mp h).le, hr.2⟩)
        rw [hzero, neg_zero, zero_div, Real.exp_zero, mul_one] at h3
        rw [habs t _ hxt0, hcontact {v | 0 < v 0} hpos ⟨h1, h2.le⟩]
        exact h3
    · have h1 : ∀ r, 0 ≤ r → 0 < z.1 + r * c := fun r hr => by linarith [mul_nonneg hr hpos.le]
      have h3 := hseg 0 t le_rfl ht.1 le_rfl (fun r hr => h1 r hr.1.le) (by linarith) (h1 t ht.1).le (fun r hr _ => ⟨hr.1.le, hr.2⟩)
      rw [hstart hx0, zero_add] at h3
      rw [habs t _ (h1 t ht.1)]
      exact h3.trans le_add_self

end DiffusionWaves
