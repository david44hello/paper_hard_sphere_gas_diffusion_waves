-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasQuietAuxB

public import DiffusionWaves.Kinetic.GasQuietAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The equation for the means of the smooth part

A mean of the smooth part satisfies the averaged equation, and its orthogonal part belongs to the class for which the decay is known.
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-- Integration by parts in the time, for one function that is an integral. -/
lemma time_parts {α : ℝ → ℝ} (hα : Ts α) {k : ℝ → ℝ} {C a T t : ℝ} (hk : Measurable k) (hb : ∀ r, |k r| ≤ C) :
    ∫ r, deriv α (t - r) * (∫ w in Ioc a T, if w ≤ r then k w else 0) = ∫ r, α (t - r) * (Ioc a T).indicator k r := by
  have dα : ∀ r, HasDerivAt (fun r => -α (t - r)) (deriv α (t - r)) r := fun r => by
    have h1 := (HasDerivAt.comp_const_sub t r ((hα.smooth.differentiable (by simp)) (t - r)).hasDerivAt).neg
    rw [neg_neg] at h1
    exact h1
  have iα : Integrable fun r => deriv α (t - r) :=
    (hα.deriv.smooth.continuous.integrable_of_hasCompactSupport hα.deriv.compact).comp_sub_left t
  have mk2 : Measurable fun z : ℝ × ℝ => deriv α (t - z.1) * (if z.2 ≤ z.1 then k z.2 else 0) := by
    have h1 : Measurable fun z : ℝ × ℝ => deriv α (t - z.1) := hα.deriv.smooth.continuous.measurable.comp (by fun_prop)
    exact h1.mul (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hk.comp measurable_snd) measurable_const)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have iF : Integrable (Function.uncurry fun r w => deriv α (t - r) * (if w ≤ r then k w else 0)) (volume.prod (volume.restrict (Ioc a T))) := by
    refine (iα.norm.mul_prod (integrable_const C)).mono' mk2.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    split_ifs
    · exact hb _
    · rw [norm_zero]; exact hC
  have e1 : ∀ r, deriv α (t - r) * (∫ w in Ioc a T, if w ≤ r then k w else 0) = ∫ w in Ioc a T, deriv α (t - r) * (if w ≤ r then k w else 0) :=
    fun r => (integral_const_mul _ _).symm
  simp only [e1]
  rw [integral_integral_swap iF]
  have e2 : (fun r => α (t - r) * (Ioc a T).indicator k r) = (Ioc a T).indicator fun r => α (t - r) * k r := by
    funext r
    by_cases h : r ∈ Ioc a T
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [e2, integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  have e3 : (fun r => deriv α (t - r) * (if w ≤ r then k w else 0)) = (Ici w).indicator fun r => deriv α (t - r) * k w := by
    funext r
    by_cases h : w ≤ r
    · rw [indicator_of_mem (show r ∈ Ici w from h), ite_eq_left h]
    · rw [indicator_of_notMem (show r ∉ Ici w from h), ite_eq_right h, mul_zero]
  rw [e3, integral_indicator measurableSet_Ici, integral_mul_const, integral_Ici_eq_integral_Ioi]
  congr 1
  have lim : Tendsto (fun r => -α (t - r)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop t] with r hr
    rw [hα.supp _ (fun h => by linarith [h.1]), neg_zero]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => dα r) iα.integrableOn lim]
  ring

/-- A mean of a function that is an integral in the time. -/
lemma mol_time {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {Q K : ℝ → ℝ → ℝ} {C C' a T : ℝ} (hQ : Av C Q) (hK : Measurable (Function.uncurry K))
    (hb : ∀ r x, |K r x| ≤ C') (haT : a ≤ T) (e : ∀ r ∈ Icc a T, ∀ᵐ x, Q r x = ∫ w in a..r, K w x) {t : ℝ} (ht : t ∈ Icc (a + 1) T) (x : ℝ) :
    Mol (deriv α) β Q t x = Mol α β K t x := by
  have hC : 0 ≤ C' := (abs_nonneg _).trans (hb 0 0)
  set Φ : ℝ → ℝ → ℝ := fun r y => ∫ w in Ioc a T, if w ≤ r then K w y else 0 with hΦ
  have mΦ : Measurable (Function.uncurry Φ) := by
    have : Measurable fun z : (ℝ × ℝ) × ℝ => if z.2 ≤ z.1.1 then K z.2 z.1.2 else 0 :=
      Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) (hK.comp (by fun_prop : Measurable fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.2))) measurable_const
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a T))).measurable
  have bΦ : ∀ r y, |Φ r y| ≤ C' * (T - a) := by
    intro r y
    rw [← Real.norm_eq_abs]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := Ioc a T) (C := C') (f := fun w => if w ≤ r then K w y else 0)
      measure_Ioc_lt_top (fun w _ => by
        split_ifs
        · exact hb _ _
        · rw [norm_zero]; exact hC)
    rwa [Real.volume_real_Ioc_of_le haT] at h1
  have aΦ : Av (C' * (T - a)) Φ := ⟨mΦ, Eventually.of_forall fun z => bΦ z.1 z.2⟩
  have aK : Av C' K := ⟨hK, Eventually.of_forall fun z => hb z.1 z.2⟩
  have h1 : Mol (deriv α) β Q t x = Mol (deriv α) β Φ t x := by
    refine mol_congr hα.deriv hβ hQ aΦ (fun r hr => ?_) x
    have hr' : r ∈ Icc a T := ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩
    filter_upwards [e r hr'] with y hy
    rw [hy, intervalIntegral.integral_of_le hr'.1]
    simp only [hΦ]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [indicator, mem_Ioc]
    by_cases h1 : a < w
    · by_cases h2 : w ≤ r
      · simp [h1, h2, h2.trans hr'.2]
      · simp [h2]
    · simp [h1]
  rw [h1, mol_prod hα.deriv hβ aΦ, mol_prod hα hβ aK]
  have i1 := molI_int hα.deriv hβ aΦ t x
  have i2 := molI_int hα hβ aK t x
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  have h2 := time_parts hα (k := fun w => K w y) (a := a) (T := T) (t := t) (hK.comp measurable_prodMk_right) fun r => hb r y
  have e1 : ∫ r, deriv α (t - r) * β (x - y) * Φ r y = β (x - y) * ∫ r, deriv α (t - r) * Φ r y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r => by simp only; ring)
  have e2 : ∫ r, α (t - r) * β (x - y) * K r y = β (x - y) * ∫ r, α (t - r) * (Ioc a T).indicator (fun w => K w y) r := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only
    by_cases hr : r ∈ Ioc a T
    · rw [indicator_of_mem hr]; ring
    · have : α (t - r) = 0 := hα.supp _ fun h => hr ⟨by linarith [h.2, ht.1], by linarith [h.1, ht.2]⟩
      rw [this]; ring
  rw [e1, e2, h2]

/-! ### The norms of the orthogonal part -/

lemma m5_nn : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ h : Vec3 → ℝ, Measurable h → ENNReal.ofReal (m5 h) ≤ M * nn 0 h := by
  obtain ⟨M, hM, hmg⟩ := mg_sq
  refine ⟨5 * M, ENNReal.mul_ne_top (by norm_num) hM, fun h hh => ?_⟩
  unfold m5
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  calc _ ≤ M * nn 0 h + M * nn 0 h + M * nn 0 h + M * nn 0 h + M * nn 0 h := by gcongr <;> exact hmg h hh _
    _ = _ := by ring

lemma nn_Pp : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (m : ℕ), m ≤ 4 → ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → nn m (Pp h) ≤ M * nn m h := by
  obtain ⟨CP, hCP, hP⟩ := dc_Proj
  obtain ⟨I, hI, hnn⟩ := dc_nn
  obtain ⟨M, hM, h5⟩ := m5_nn
  refine ⟨2 + 2 * (ENNReal.ofReal (I * CP ^ 2) * M), ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)⟩, fun m hm k h H => ?_⟩
  have e := nn_add m (f := h) (g := fun v => (-1) * Proj h v) H.1 ((pg_Proj H).1.const_mul _)
  rw [nn_smul] at e
  have e2 : (fun v => h v + -1 * Proj h v) = Pp h := by funext v; unfold Pp; ring
  rw [e2] at e
  have e3 : nn m (Proj h) ≤ ENNReal.ofReal (I * CP ^ 2) * (M * nn m h) := by
    refine (hnn m hm _ _ (hP k h H)).trans ?_
    rw [mul_pow, Real.sq_sqrt (m5_nonneg h), ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ((h5 h H.1).trans (mul_le_mul_right (nn_mono (Nat.zero_le _) h) _)) _
  calc _ ≤ _ := e
    _ ≤ 2 * nn m h + 2 * (1 * (ENNReal.ofReal (I * CP ^ 2) * (M * nn m h))) := by
        gcongr
        simp
    _ = _ := by ring

/-! ### The means of the smooth part -/

/-- The products and the source. -/
noncomputable def N0 (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) (v : Vec3) : ℝ :=
  Gam (Dg a T g 0 t x) (Dg a T g 0 t x) v + Dg a T s 0 t x v

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C)

include hS hT

lemma N0_jm : Jm (N0 a T g s) := (jm_Gam (Dg_jm hS hT 0) (Dg_jm hS hT 0)).add (Ds_jm hS hT)

lemma D0_le (j : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (k : ℕ) t x v, |Dg a T g j t x v| ≤ K * ang v ^ k := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT j
  refine ⟨B, (hB 0 0).nonneg, fun k t x v => ((hB t x).le v).trans ?_⟩
  exact le_mul_of_one_le_right (hB 0 0).nonneg (one_le_pow₀ (one_le_ang v))

/-- The weighted norm of the smooth part is bounded on `[a, T]`. -/
lemma g_l2 : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ r, (∫⁻ x, nn 2 (Dg a T g 0 r x)) ≤ L := by
  obtain ⟨B, hB, -⟩ := hS.g_tame 0 T hT
  obtain ⟨cn, hcn, hn⟩ := LinInv.nu_lower
  refine ⟨ENNReal.ofReal (1 / cn ^ 2) * ENNReal.ofReal B, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun r => ?_⟩
  rw [nn_phase (Dg_jm hS hT 0)]
  by_cases hr : r ∈ Icc a T
  · obtain ⟨-, h2, h3⟩ := hB r hr
    have h4 := ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun z => by
      have := sq_nonneg (nuM z.2); positivity)
    unfold psq at h3
    calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (1 / cn ^ 2) * ENNReal.ofReal (nuM z.2 ^ 2 * (dX^[0] (g r)) z.1 z.2 ^ 2) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity), Dg_mem hr]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : cn * ang z.2 ≤ nuM z.2 := hn z.2
          have h6 := ang_pos z.2
          have h7 : ang z.2 ^ 2 ≤ 1 / cn ^ 2 * nuM z.2 ^ 2 := by
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
            exact pow_le_pow_left₀ (by positivity) h5 2
          calc _ ≤ 1 / cn ^ 2 * nuM z.2 ^ 2 * (dX^[0] (g r)) z.1 z.2 ^ 2 := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (1 / cn ^ 2) * ENNReal.ofReal (∫ z : Phase, nuM z.2 ^ 2 * (dX^[0] (g r)) z.1 z.2 ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h4]
      _ ≤ _ := by gcongr
  · simp only [Dg_notMem hr]
    simp

include hγ hC

lemma N0_le : ∃ K, 0 ≤ K ∧ ∀ t x v, |N0 a T g s t x v| ≤ K * ang v ^ 1 := by
  obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
  obtain ⟨CG, hCG, hGm⟩ := gam_le
  have p0 := (h0 0 0).nonneg
  refine ⟨CG * B₀ * B₀ + C, by positivity, fun t x v => ?_⟩
  have a2 := hGm B₀ B₀ _ _ (h0 t x) (h0 t x) v
  have a3 := Ds_le hS hT hγ hC t x v
  have a6 : C ≤ C * ang v := le_mul_of_one_le_right hC (one_le_ang v)
  unfold N0
  rw [pow_one]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **The averaged equation.** -/
lemma mv_eq {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {t : ℝ} (ht : t ∈ Icc (a + 1) T) (x : ℝ) (v : Vec3) :
    MV (deriv α) β (Dg a T g 0) t x v = Lop (MV α β (Dg a T g 0) t x) v - v 0 * MV α (deriv β) (Dg a T g 0) t x v + MV α β (N0 a T g s) t x v := by
  obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
  obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  obtain ⟨KN, hKN, hN⟩ := N0_le hS hT hγ hC
  have aG := (jm_bw_dc (Dg_jm hS hT 0) h0).av v
  have aD := (jm_bw_dc (Dg_jm hS hT 1) h1).av v
  have aN := (jm_bw_pg (N0_jm hS hT) hN).av v
  have aT : Av (K * ang v) fun r q => Tc a T g s r q v := ⟨jm_fix (Tc_jm hS hT) v, Eventually.of_forall fun z => (hb z.1 z.2 v).1⟩
  have e1 : MV (deriv α) β (Dg a T g 0) t x v = MV α β (Tc a T g s) t x v :=
    mol_time hα hβ aG (jm_fix (Tc_jm hS hT) v) (fun r y => (hb r y v).1) hT.1 (fun r hr => g_time hS hT hγ hC hr v) ht x
  have e2 : MV α (deriv β) (Dg a T g 0) t x v = MV α β (Dg a T g 1) t x v :=
    mol_parts hα hβ aG aD (fun r y => Dg_deriv hS hT 0 r y v) (fun r => (Dg_smooth hS hT 1 r v).continuous) t x
  have eT : ∀ r q, Tc a T g s r q v = Lop (Dg a T g 0 r q) v + N0 a T g s r q v - v 0 * Dg a T g 1 r q v := fun r q => by
    unfold Tc TT ee N0; ring
  have aL : Av (K * ang v + (KN * ang v ^ 1 + |v 0| * (B₁ * (ang v ^ 4)⁻¹))) fun r q => Lop (Dg a T g 0 r q) v := by
    have e : ∀ r q, Lop (Dg a T g 0 r q) v = Tc a T g s r q v - (N0 a T g s r q v - v 0 * Dg a T g 1 r q v) := fun r q => by rw [eT]; ring
    refine ⟨?_, ?_⟩
    · simp only [e]
      exact aT.meas.sub (aN.meas.sub (aD.meas.const_mul _))
    · filter_upwards [aT.bd, aN.bd, aD.bd] with z z1 z2 z3
      rw [e]
      refine (abs_sub _ _).trans (add_le_add z1 ((abs_sub _ _).trans (add_le_add z2 ?_)))
      rw [abs_mul]
      gcongr
  have aX : Av (KN * ang v ^ 1 + |v 0| * (B₁ * (ang v ^ 4)⁻¹)) fun r q => N0 a T g s r q v - v 0 * Dg a T g 1 r q v := by
    refine ⟨aN.meas.sub (aD.meas.const_mul _), ?_⟩
    filter_upwards [aN.bd, aD.bd] with z z2 z3
    refine (abs_sub _ _).trans (add_le_add z2 ?_)
    rw [abs_mul]
    gcongr
  rw [e1, e2, mv_Lop hα hβ (Dg_jm hS hT 0) h0]
  unfold MV
  rw [mol_lin hα hβ aT aL aX 1 1 (Eventually.of_forall fun z => by rw [eT]; ring),
    mol_lin hα hβ aX aN aD 1 (-(v 0)) (Eventually.of_forall fun z => by ring)]
  ring

/-- The means of the smooth part belong to the class for which the decay is known. -/
lemma ev_mk {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) : ∃ (B K : ℝ) (L : ℝ≥0∞), Ev B K L (a + 1) T (MV α β (Dg a T g 0)) (MV (deriv α) β (Dg a T g 0))
    (MV α (deriv β) (Dg a T g 0)) (MV α β (N0 a T g s)) := by
  obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
  have hB0 := (h0 0 0).nonneg
  have j0 := Dg_jm hS hT 0
  obtain ⟨A₁, hA₁, c1⟩ := mv_dc hα hβ
  obtain ⟨A₂, hA₂, c2⟩ := mv_dc hα.deriv hβ
  obtain ⟨A₃, hA₃, c3⟩ := mv_dc hα hβ.deriv
  obtain ⟨KN, hKN, hN⟩ := N0_le hS hT hγ hC
  obtain ⟨K, hK⟩ := mv_pg hα hβ (N0_jm hS hT) hN
  obtain ⟨L, hL, l2⟩ := g_l2 hS hT
  obtain ⟨M, hM, hMp⟩ := nn_Pp
  obtain ⟨CP, -, hCP⟩ := dc_Pp
  have jP : Jm fun r q => Pp (Dg a T g 0 r q) := jm_Pp j0
  have bP := jm_bw_dc jP fun r q => hCP B₀ _ (h0 r q)
  have up : ∀ {α' β' : ℝ → ℝ}, Ts α' → Ts β' → ∃ L' : ℝ≥0∞, L' < ⊤ ∧ ∀ t, (∫⁻ x, nn 2 (Pp (MV α' β' (Dg a T g 0) t x))) ≤ L' := by
    intro α' β' hα' hβ'
    obtain ⟨A, hA, hnn⟩ := mv_nn hα' hβ'
    refine ⟨ENNReal.ofReal A * (M * L), ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hM) (lt_top_iff_ne_top.mpr hL)),
      fun t => ?_⟩
    have e : ∀ x, Pp (MV α' β' (Dg a T g 0) t x) = MV α' β' (fun r q => Pp (Dg a T g 0 r q)) t x := fun x => funext fun v => (mv_Pp hα' hβ' j0 h0 t x v).symm
    simp only [e]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal A * bx (fun r q => nn 2 (Pp (Dg a T g 0 r q))) t x := lintegral_mono fun x => hnn _ _ bP 2 t x
      _ = ENNReal.ofReal A * ∫⁻ r in Icc (t - 1) t, ∫⁻ x, nn 2 (Pp (Dg a T g 0 r x)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, bx_int (jm_nn jP 2)]
      _ ≤ ENNReal.ofReal A * ∫⁻ r in Icc (t - 1) t, M * L := by
          refine mul_le_mul_right (lintegral_mono fun r => ?_) _
          calc _ ≤ ∫⁻ x, M * nn 2 (Dg a T g 0 r x) := lintegral_mono fun x => hMp 2 (by norm_num) 0 _ (h0 r x).pg
            _ = M * ∫⁻ x, nn 2 (Dg a T g 0 r x) := lintegral_const_mul' _ _ hM
            _ ≤ _ := mul_le_mul_right (l2 r) _
      _ = _ := by
          have hv : volume (Icc (t - 1) t) = 1 := by rw [Real.volume_Icc]; norm_num
          rw [setLIntegral_const, hv, mul_one]
  obtain ⟨L₁, hL₁, u1⟩ := up hα hβ
  obtain ⟨L₂, hL₂, u2⟩ := up hα.deriv hβ
  obtain ⟨L₃, hL₃, u3⟩ := up hα hβ.deriv
  have sb : ∀ {A : ℝ}, A ≤ A₁ + A₂ + A₃ → A * B₀ ≤ (A₁ + A₂ + A₃) * B₀ := fun h => mul_le_mul_of_nonneg_right h hB0
  refine ⟨(A₁ + A₂ + A₃) * B₀, K, L₁ + L₂ + L₃, ⟨mv_jm hα hβ j0, mv_jm hα.deriv hβ j0, mv_jm hα hβ.deriv j0, mv_jm hα hβ (N0_jm hS hT),
    fun t x => (c1 B₀ _ j0 h0 t x).mono (sb (by linarith)), fun t x => (c2 B₀ _ j0 h0 t x).mono (sb (by linarith)),
    fun t x => (c3 B₀ _ j0 h0 t x).mono (sb (by linarith)), hK, fun t x v => ?_, fun t x v => ?_, ?_, fun t _ => ⟨?_, ?_, ?_⟩, fun t ht x v => ?_⟩⟩
  · have := mv_dt hα hβ bP t x v
    simp only [mv_Pp hα hβ j0 h0, mv_Pp hα.deriv hβ j0 h0] at this
    exact this
  · have := mv_dx hα hβ bP t x v
    simp only [mv_Pp hα hβ j0 h0, mv_Pp hα hβ.deriv j0 h0] at this
    exact this
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hL₁, hL₂⟩, hL₃⟩
  · exact (u1 t).trans (le_self_add.trans le_self_add)
  · exact (u2 t).trans (le_add_self.trans le_self_add)
  · exact (u3 t).trans le_add_self
  · exact mv_eq hS hT hγ hC hα hβ ht x v

end Kin

end DiffusionWaves.GQ
