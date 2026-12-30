-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxH

import Mathlib.MeasureTheory.Integral.ExpDecay

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Tactic

@[expose] public section

/-!
# The weighted gap between the upper and the lower function is zero
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

lemma wl_exp_int {R : ℝ} (hR : 0 < R) : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x / R))) = ENNReal.ofReal R := by
  have he : (fun x : ℝ => Real.exp (-x / R)) = fun x => Real.exp (-R⁻¹ * x) := by
    funext x
    congr 1
    rw [neg_div, neg_mul, div_eq_inv_mul]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x / R)) (Ioi 0) := by
    rw [he]
    exact exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hR)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (Real.exp_pos _).le), he,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hR)) 0]
  congr 1
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, inv_inv]

/-- The integral over the half line, first over the velocities. -/
lemma wl_above_split (R : ℝ) {w : Vec3 → ℝ} (hw : Measurable w) {g : Phase → ℝ} (hg : Measurable g) :
    (∫⁻ z : Phase, wlAbove R w g z) = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x / R)) * ∫⁻ v : Vec3, ENNReal.ofReal (w v * g (x, v)) := by
  have hm : Measurable (wlAbove R w g) := (wl_above_meas R hw (X := Unit) (g := fun _ => g) (hg.comp measurable_snd)).comp
    (measurable_const.prodMk measurable_id : Measurable fun z : Phase => ((), z))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (ite_eq_left hx).trans ?_
    congr 1
    ring
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    refine (lintegral_congr fun v => ?_).trans lintegral_zero
    exact ite_eq_right hx

/-- The mean of `⟨v⟩^{3-p}`. -/
noncomputable def wlI (p : ℝ) : ℝ := ∫ v : Vec3, ang v ^ (-(p - 3))

lemma wl_I_nonneg (p : ℝ) : 0 ≤ wlI p := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _

lemma wl_I_lint {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {k : Vec3 → ℝ} (hk : ∀ v, k v ≤ A * ang v ^ (-(p - 3))) :
    (∫⁻ v : Vec3, ENNReal.ofReal (k v)) ≤ ENNReal.ofReal (A * wlI p) := by
  unfold wlI
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul A)
    (Eventually.of_forall fun v => mul_nonneg hA (Real.rpow_nonneg (ang_pos v).le _))]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hk v)

lemma wl_above_le {p A R : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hR : 0 < R) {w : Vec3 → ℝ} (hw : Measurable w) {g : Phase → ℝ} (hg : Measurable g)
    (hb : ∀ x v, w v * g (x, v) ≤ A * ang v ^ (-(p - 3))) : (∫⁻ z : Phase, wlAbove R w g z) ≤ ENNReal.ofReal (R * (A * wlI p)) := by
  rw [wl_above_split R hw hg]
  calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x / R)) * ENNReal.ofReal (A * wlI p) :=
        lintegral_mono fun x => mul_le_mul' le_rfl (wl_I_lint hp hA (hb x))
    _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, wl_exp_int hR, ← ENNReal.ofReal_mul hR.le]

lemma wl_first_le (v : Vec3) : |v 0| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v 0
  rwa [Real.norm_eq_abs] at h

lemma wl_W_cube {p a κ : ℝ} (hκ : 0 ≤ κ) {g : Vec3 → ℝ} (hg : WLVel p a g) (v : Vec3) :
    ang v * (wlW κ v * g v) ≤ (1 + κ) * a * ang v ^ (-(p - 3)) := by
  calc ang v * (wlW κ v * g v) ≤ ang v * ((1 + κ) * ang v ^ 2 * g v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (wl_W_high hκ v) (hg.2 v).1) (ang_pos v).le
    _ = (1 + κ) * (ang v ^ 3 * g v) := by ring
    _ ≤ (1 + κ) * (a * ang v ^ (-(p - 3))) := mul_le_mul_of_nonneg_left (wl_vel_cube hg v) (by linarith)
    _ = _ := by ring

lemma wl_W_cube' {p a κ : ℝ} (hκ : 0 ≤ κ) {g : Vec3 → ℝ} (hg : WLVel p a g) (v : Vec3) :
    wlW κ v * g v ≤ (1 + κ) * a * ang v ^ (-(p - 3)) :=
  (le_mul_of_one_le_left (mul_nonneg (wl_W_pos hκ v).le (hg.2 v).1) (one_le_ang v)).trans (wl_W_cube hκ hg v)

/-- The source and the derivative of the weight at one time. -/
lemma wl_gap_step {p b C K κ R : ℝ} (hp : 6 < p) (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hR : 0 < R) {d s : Phase → ℝ}
    (hdm : Measurable d) (hsm : Measurable s) (hd : ∀ x, WLVel p (2 * b) (fun v => d (x, v))) (hs : ∀ z, 0 ≤ s z)
    (hgain : ∀ x, (∫⁻ v, ENNReal.ofReal (wlW κ v * s (x, v))) ≤ (∫⁻ v, ENNReal.ofReal (wlW κ v * (wlRate b C v * d (x, v)))) +
      ENNReal.ofReal K * ∫⁻ v, ENNReal.ofReal (wlW κ v * d (x, v))) :
    (∫⁻ z : Phase, wlAbove R (wlW κ) (fun y => s y + |y.2 0| / R * d y) z) ≤
      (∫⁻ z : Phase, wlAbove R (wlW κ) (fun y => wlRate b C y.2 * d y) z) +
        (ENNReal.ofReal (K + 1) * (∫⁻ z : Phase, wlAbove R (wlW κ) d z) + ENNReal.ofReal ((1 + κ) * (2 * b) * LocalAux.uTail p R)) := by
  have hc := wl_coord_meas
  have hW := wl_W_meas κ
  have hv2 : Measurable fun y : Phase => y.2 0 := hc.comp measurable_snd
  have m1 : Measurable fun y : Phase => s y + |y.2 0| / R * d y := hsm.add ((hv2.abs.div_const R).mul hdm)
  have m2 : Measurable fun y : Phase => wlRate b C y.2 * d y := ((wl_rate_meas b C).comp measurable_snd).mul hdm
  have hN : 0 ≤ (1 + κ) * (2 * b) := by positivity
  set A := (1 + κ) * (2 * b) with hA
  have hpr : ∀ {g : Phase → ℝ}, Measurable g → Measurable fun x : ℝ => ∫⁻ v : Vec3, ENNReal.ofReal (wlW κ v * g (x, v)) := fun hg =>
    ((hW.comp measurable_snd).mul hg).ennreal_ofReal.lintegral_prod_right'
  have he : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x / R)) := by fun_prop
  have hslice : ∀ {g : Phase → ℝ} (x : ℝ), Measurable g → Measurable fun v : Vec3 => g (x, v) := fun x hg =>
    hg.comp (measurable_const.prodMk measurable_id)
  -- the large velocities
  have hTm : MeasurableSet {v : Vec3 | R < ‖v‖} := measurableSet_lt measurable_const measurable_norm
  have hT : (∫⁻ v : Vec3, {v : Vec3 | R < ‖v‖}.indicator (fun v => ENNReal.ofReal (A / R * ang v ^ (-(p - 3)))) v) =
      ENNReal.ofReal (A / R * LocalAux.uTail p R) := by
    unfold LocalAux.uTail
    rw [lintegral_indicator hTm, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul _).restrict
      (Eventually.of_forall fun v => mul_nonneg (div_nonneg hN hR.le) (Real.rpow_nonneg (ang_pos v).le _))]
  have hin : ∀ x, (∫⁻ v : Vec3, ENNReal.ofReal (wlW κ v * (s (x, v) + |v 0| / R * d (x, v)))) ≤
      (∫⁻ v, ENNReal.ofReal (wlW κ v * (wlRate b C v * d (x, v)))) +
        (ENNReal.ofReal (K + 1) * (∫⁻ v, ENNReal.ofReal (wlW κ v * d (x, v))) + ENNReal.ofReal (A / R * LocalAux.uTail p R)) := by
    intro x
    have hpt : ∀ v, ENNReal.ofReal (wlW κ v * (s (x, v) + |v 0| / R * d (x, v))) ≤ ENNReal.ofReal (wlW κ v * s (x, v)) +
        (ENNReal.ofReal (wlW κ v * d (x, v)) + {v : Vec3 | R < ‖v‖}.indicator (fun v => ENNReal.ofReal (A / R * ang v ^ (-(p - 3)))) v) := by
      intro v
      have hw0 := (wl_W_pos hκ v).le
      have hd0 : 0 ≤ d (x, v) := ((hd x).2 v).1
      have hwd := mul_nonneg hw0 hd0
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hw0 (hs _)) (mul_nonneg hw0 (mul_nonneg (div_nonneg (abs_nonneg _) hR.le) hd0))]
      refine add_le_add le_rfl ?_
      have h1 : wlW κ v * (|v 0| / R * d (x, v)) = |v 0| / R * (wlW κ v * d (x, v)) := by ring
      rw [h1]
      by_cases hv : R < ‖v‖
      · rw [indicator_of_mem (show v ∈ {v : Vec3 | R < ‖v‖} from hv)]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
        calc |v 0| / R * (wlW κ v * d (x, v)) ≤ ang v / R * (wlW κ v * d (x, v)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((wl_first_le v).trans (norm_le_ang v)) hR.le) hwd
          _ = (ang v * (wlW κ v * d (x, v))) / R := by ring
          _ ≤ (A * ang v ^ (-(p - 3))) / R := div_le_div_of_nonneg_right (wl_W_cube hκ (hd x) v) hR.le
          _ = _ := by ring
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
        exact mul_le_of_le_one_left hwd ((div_le_one hR).mpr ((wl_first_le v).trans (not_lt.mp hv)))
    refine (lintegral_mono hpt).trans ?_
    have n1 : Measurable fun v : Vec3 => ENNReal.ofReal (wlW κ v * s (x, v)) := (hW.mul (hslice x hsm)).ennreal_ofReal
    have n2 : Measurable fun v : Vec3 => ENNReal.ofReal (wlW κ v * d (x, v)) := (hW.mul (hslice x hdm)).ennreal_ofReal
    rw [lintegral_add_left n1, lintegral_add_left n2, hT, ENNReal.ofReal_add hK zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    refine (add_le_add (hgain x) le_rfl).trans (le_of_eq ?_)
    ring
  rw [wl_above_split R hW m1, wl_above_split R hW m2, wl_above_split R hW hdm]
  calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (Real.exp (-x / R)) * (∫⁻ v, ENNReal.ofReal (wlW κ v * (wlRate b C v * d (x, v)))) +
        (ENNReal.ofReal (K + 1) * (ENNReal.ofReal (Real.exp (-x / R)) * ∫⁻ v, ENNReal.ofReal (wlW κ v * d (x, v))) +
          ENNReal.ofReal (Real.exp (-x / R)) * ENNReal.ofReal (A / R * LocalAux.uTail p R))) := by
        refine lintegral_mono fun x => (mul_le_mul' le_rfl (hin x)).trans (le_of_eq ?_)
        ring
    _ = _ := by
        have q1 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x / R)) * ∫⁻ v, ENNReal.ofReal (wlW κ v * (wlRate b C v * d (x, v))) :=
          he.mul (hpr m2)
        have q2 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x / R)) * ∫⁻ v, ENNReal.ofReal (wlW κ v * d (x, v)) := he.mul (hpr hdm)
        rw [lintegral_add_left q1, lintegral_add_left (q2.const_mul _), lintegral_const_mul _ q2,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, wl_exp_int hR, ← ENNReal.ofReal_mul hR.le]
        have q3 : R * (A / R * LocalAux.uTail p R) = A * LocalAux.uTail p R := by
          rw [← mul_assoc, mul_div_cancel₀ _ hR.ne']
        refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
        rw [q3]

/-- **The gap is zero.** -/
lemma wl_gap_zero {p b C K κ τ : ℝ} (hp : 6 < p) (hb : 1 ≤ b) (hC : 1 ≤ C) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hτ : 0 < τ) {d s : WLField}
    (hdm : Measurable (Function.uncurry d)) (hsm : Measurable (Function.uncurry s))
    (hd : ∀ t x, WLVel p (2 * b) (fun v => d t (x, v))) (hs : ∀ t z, 0 ≤ s t z) (hsb : ∀ v, ∃ M : ℝ, ∀ t x, s t (x, v) ≤ M)
    (hgain : ∀ t x, (∫⁻ v, ENNReal.ofReal (wlW κ v * s t (x, v))) ≤ (∫⁻ v, ENNReal.ofReal (wlW κ v * (wlRate b C v * d t (x, v)))) +
      ENNReal.ofReal K * ∫⁻ v, ENNReal.ofReal (wlW κ v * d t (x, v)))
    (hinit : ∀ᵐ z : Phase ∂volume, 0 < z.1 → d 0 z = 0) (hmild : WLMild τ d (fun r z => s r z - wlRate b C z.2 * d r z))
    (hwall : ∀ᵐ r : ℝ ∂volume, r ∈ Icc (0 : ℝ) τ → 0 < r →
      (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * d r (0, v))) ≤
        ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * d r (0, v))) :
    ∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ z : Phase ∂volume, 0 < z.1 → d t z = 0 := by
  have hW := wl_W_meas κ
  have hslice : ∀ {g : WLField} (t : ℝ), Measurable (Function.uncurry g) → Measurable (g t) := fun t hg =>
    hg.comp (measurable_const.prodMk measurable_id)
  have hd0 : ∀ t z, 0 ≤ d t z := fun t z => ((hd t z.1).2 z.2).1
  set A := (1 + κ) * (2 * b) with hA
  have hA0 : 0 ≤ A := by positivity
  have hI := wl_I_nonneg p
  have hbd : ∀ v, ∃ M : ℝ, ∀ t x, d t (x, v) ≤ M ∧ s t (x, v) ≤ M := by
    intro v
    obtain ⟨M, hM⟩ := hsb v
    exact ⟨max (wlCeil p (2 * b) v) M, fun t x => ⟨(wl_le_ceil (hd t x) v).trans (le_max_left _ _), (hM t x).trans (le_max_right _ _)⟩⟩
  -- the integral inequality
  have hmain : ∀ R : ℝ, 0 < R → ∀ t ∈ Icc (0 : ℝ) τ, (∫⁻ z : Phase, wlAbove R (wlW κ) (d t) z) ≤
      ∫⁻ r in Ioc 0 t, (ENNReal.ofReal (K + 1) * (∫⁻ z : Phase, wlAbove R (wlW κ) (d r) z) + ENNReal.ofReal (A * LocalAux.uTail p R)) := by
    intro R hR t ht
    have h1 := wl_balance hR hdm hsm (wl_rate_meas b C) hW (wl_rate_nonneg hb hC) (fun v => (wl_W_pos hκ v).le) hd0 hs hbd ht hinit hmild
    have mL : Measurable fun r => ∫⁻ z : Phase, wlAbove R (wlW κ) (fun y => wlRate b C y.2 * d r y) z :=
      (wl_above_meas R hW (g := fun r y => wlRate b C y.2 * d r y)
        (((wl_rate_meas b C).comp measurable_snd.snd).mul hdm)).lintegral_prod_right'
    set Hit := ∫⁻ r in Ioc 0 t, ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * d r (0, v)) with hHit
    set L := ∫⁻ r in Ioc 0 t, ∫⁻ z : Phase, wlAbove R (wlW κ) (fun y => wlRate b C y.2 * d r y) z with hL
    have h2 : (∫⁻ r in Ioc 0 t, ∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * d r (0, v))) ≤ Hit := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hwall, ae_restrict_mem measurableSet_Ioc] with r hr hrt
      exact hr ⟨hrt.1.le, hrt.2.trans ht.2⟩ hrt.1
    have h3 : (∫⁻ r in Ioc 0 t, ∫⁻ z : Phase, wlAbove R (wlW κ) (fun y => s r y + |y.2 0| / R * d r y) z) ≤ L +
        ∫⁻ r in Ioc 0 t, (ENNReal.ofReal (K + 1) * (∫⁻ z : Phase, wlAbove R (wlW κ) (d r) z) + ENNReal.ofReal (A * LocalAux.uTail p R)) := by
      rw [hL, ← lintegral_add_left mL]
      exact lintegral_mono fun r => wl_gap_step hp hb hκ hK hR (hslice r hdm) (hslice r hsm) (hd r) (hs r) (hgain r)
    have h4 : Hit ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ r in Ioc 0 t, ENNReal.ofReal (A * wlI p)) ?_ (lintegral_mono fun r => ?_)
      · rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      · refine (setLIntegral_le_lintegral _ _).trans ?_
        refine le_trans (lintegral_mono fun v => ?_) (wl_I_lint hp hA0 (wl_W_cube hκ (hd r 0)))
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((wl_first_le v).trans (norm_le_ang v))
          (mul_nonneg (wl_W_pos hκ v).le (hd0 _ _)))
    have h5 : L ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ r in Ioc 0 t, ENNReal.ofReal (R * ((C * (2 * b)) * A * wlI p))) ?_ (lintegral_mono fun r => ?_)
      · rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      · refine wl_above_le hp (by positivity) hR hW (((wl_rate_meas b C).comp measurable_snd).mul (hslice r hdm)) fun x v => ?_
        calc wlW κ v * (wlRate b C v * d r (x, v)) = (C * (2 * b)) * (ang v * (wlW κ v * d r (x, v))) := by unfold wlRate; ring
          _ ≤ (C * (2 * b)) * (A * ang v ^ (-(p - 3))) := mul_le_mul_of_nonneg_left (wl_W_cube hκ (hd r x) v) (by positivity)
          _ = _ := by ring
    refine (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.mpr ⟨h4, h5⟩)).mp ?_
    calc Hit + L + _ = _ + Hit + L := by ring
      _ ≤ _ := h1
      _ ≤ Hit + (L + _) := add_le_add h2 h3
      _ = _ := by ring
  -- Gronwall's inequality
  have hfin : ∀ R : ℝ, 0 < R → ∀ t, (∫⁻ z : Phase, wlAbove R (wlW κ) (d t) z) ≤ ENNReal.ofReal (R * (A * wlI p)) := fun R hR t =>
    wl_above_le hp hA0 hR hW (hslice t hdm) fun x v => wl_W_cube' hκ (hd t x) v
  have hgr : ∀ R : ℝ, 0 < R → ∀ t ∈ Icc (0 : ℝ) τ, (∫⁻ z : Phase, wlAbove R (wlW κ) (d t) z) ≤
      ENNReal.ofReal (τ * (A * LocalAux.uTail p R) * Real.exp ((K + 1) * τ)) := by
    intro R hR
    set X : ℝ → ℝ≥0∞ := fun t => ∫⁻ z : Phase, wlAbove R (wlW κ) (d t) z with hX
    have mX : Measurable X := (wl_above_meas R hW hdm).lintegral_prod_right'
    have hXe : ∀ r, X r = ENNReal.ofReal (X r).toReal := fun r => (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin R hR r))).symm
    have hN : 0 ≤ R * (A * wlI p) := by positivity
    have hXb : ∀ r, (X r).toReal ≤ R * (A * wlI p) := fun r => ENNReal.toReal_le_of_le_ofReal hN (hfin R hR r)
    have hu : 0 ≤ A * LocalAux.uTail p R := mul_nonneg hA0 (LocalAux.uTail_nonneg p R)
    have h1 : ∀ t ∈ Icc (0 : ℝ) τ, (X t).toReal ≤ τ * (A * LocalAux.uTail p R) + (K + 1) * ∫ r in (0 : ℝ)..t, (X r).toReal := by
      intro t ht
      have hi : IntervalIntegrable (fun r => (X r).toReal) volume 0 t := LocalAux.uniq_ii mX.ennreal_toReal ht.1 (C := R * (A * wlI p))
        fun r _ => by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hXb r
      have hi2 : IntervalIntegrable (fun r => (K + 1) * (X r).toReal + A * LocalAux.uTail p R) volume 0 t := (hi.const_mul _).add intervalIntegrable_const
      have h2 : X t ≤ ENNReal.ofReal (∫ r in (0 : ℝ)..t, ((K + 1) * (X r).toReal + A * LocalAux.uTail p R)) := by
        rw [intervalIntegral.integral_of_le ht.1, ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi2)
          (Eventually.of_forall fun r => add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) hu)]
        refine (hmain R hR t ht).trans (lintegral_mono fun r => ?_)
        rw [ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg) hu, ENNReal.ofReal_mul (show 0 ≤ K + 1 by linarith), ← hXe r]
      have h3 : 0 ≤ ∫ r in (0 : ℝ)..t, ((K + 1) * (X r).toReal + A * LocalAux.uTail p R) :=
        intervalIntegral.integral_nonneg ht.1 fun r _ => add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) hu
      refine (ENNReal.toReal_le_of_le_ofReal h3 h2).trans ?_
      rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]
      have h4 := mul_le_mul_of_nonneg_right ht.2 hu
      linarith
    intro t ht
    have h2 := LocalAux.uniq_gronwall hτ.le hN (by linarith : 0 ≤ K + 1) (mul_nonneg hτ.le hu) mX.ennreal_toReal
      (fun r _ => ⟨ENNReal.toReal_nonneg, hXb r⟩) h1 t ht
    show X t ≤ _
    rw [hXe t]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hτ.le hu)
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
  -- the limit of large `R`
  intro t ht
  have hzero : (∫⁻ z : Phase, wlAbove 1 (wlW κ) (d t) z) = 0 := by
    refine le_antisymm ?_ bot_le
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (τ * (A * LocalAux.uTail p n) * Real.exp ((K + 1) * τ))) atTop (𝓝 0) := by
      have h1 := (((LocalAux.uTail_tendsto hp).const_mul A).const_mul τ).mul_const (Real.exp ((K + 1) * τ))
      rw [mul_zero, mul_zero, zero_mul] at h1
      have h2 := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at h2
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans (lintegral_mono fun z => ?_) (hgr n (by linarith) t ht)
    unfold wlAbove
    split_ifs with hz
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (wl_W_pos hκ _).le) (hd0 _ _))
      rw [neg_div, neg_div, div_one]
      exact neg_le_neg (div_le_self hz.le hn1)
    · exact le_rfl
  have hm : Measurable fun z : Phase => wlAbove 1 (wlW κ) (d t) z :=
    (wl_above_meas 1 hW hdm).comp (measurable_const.prodMk measurable_id : Measurable fun z : Phase => (t, z))
  filter_upwards [(lintegral_eq_zero_iff hm).mp hzero] with z hz h0
  have h1 : ENNReal.ofReal (wlW κ z.2 * Real.exp (-z.1 / 1) * d t z) = 0 := (ite_eq_left h0).symm.trans hz
  have h2 := ENNReal.ofReal_eq_zero.mp h1
  have h3 : 0 < wlW κ z.2 * Real.exp (-z.1 / 1) := mul_pos (wl_W_pos hκ _) (Real.exp_pos _)
  exact le_antisymm (nonpos_of_mul_nonpos_right h2 h3) (hd0 t z)

end DiffusionWaves
