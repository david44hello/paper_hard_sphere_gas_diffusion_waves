-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxX

public import DiffusionWaves.Kinetic.FluidBoundsAuxZD

public import DiffusionWaves.Kinetic.GasLeFluidAuxF

import Mathlib.Tactic

@[expose] public section

/-!
# Integrals over the phase space and over the time

The norms of the smooth part and of the rough part as integrals with values in `[0, ∞]`.
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-! ### Integrals with values in `[0, ∞]` -/

lemma int_le_of_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} (h0 : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B) : ∫ x, F x ∂μ ≤ B := by
  by_cases hi : Integrable F μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hi.1]
    exact ENNReal.toReal_le_of_le_ofReal hB h
  · rw [integral_undef hi]; exact hB

lemma ofReal_int_le' {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} (h0 : ∀ x, 0 ≤ F x) :
    ENNReal.ofReal (∫ x, F x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
  by_cases hi : Integrable F μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)]
  · rw [integral_undef hi]; simp

/-- An integral over an interval of the time. -/
lemma ivl_le {F : ℝ → ℝ} (h0 : ∀ s, 0 ≤ F s) {P : ℝ → ℝ≥0∞} {t₁ t₂ B : ℝ} (h12 : t₁ ≤ t₂) (hB : 0 ≤ B)
    (hP : ∀ s ∈ Icc t₁ t₂, ENNReal.ofReal (F s) ≤ P s) (h : (∫⁻ s in Icc t₁ t₂, P s) ≤ ENNReal.ofReal B) : ∫ s in t₁..t₂, F s ≤ B := by
  rw [intervalIntegral.integral_of_le h12]
  refine int_le_of_lint h0 hB (le_trans ?_ h)
  exact (setLIntegral_mono' measurableSet_Ioc fun s hs => hP s ⟨hs.1.le, hs.2⟩).trans (lintegral_mono_set Ioc_subset_Icc_self)

lemma ofReal_sq_le (k : ℝ → ℝ → ℝ) (t : ℝ) : ENNReal.ofReal (sq k t) ≤ ∫⁻ y, ENNReal.ofReal (k t y ^ 2) :=
  ofReal_int_le' fun _ => sq_nonneg _

lemma ofReal_ivl {F : ℝ → ℝ} (h0 : ∀ s, 0 ≤ F s) {s t : ℝ} (hst : s ≤ t) (hi : IntervalIntegrable F volume s t) :
    (∫⁻ r in Icc s t, ENNReal.ofReal (F r)) = ENNReal.ofReal (∫ r in s..t, F r) := by
  rw [intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hi)
    (Eventually.of_forall h0)]
  exact setLIntegral_congr Ioc_ae_eq_Icc.symm

/-! ### The norms in the phase space -/

/-- The weights `ν` and `⟨v⟩` are comparable. -/
lemma phase_lo {h : ℝ → Vec3 → ℝ} (hm : Measurable fun z : Phase => h z.1 z.2) (hf : (∫⁻ x, nn 1 (h x)) < ⊤) :
    (∫⁻ x, nn 1 (h x)) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ * ENNReal.ofReal (psq 1 h) := by
  have hn := SplitAux.nu0_pos
  have hnm := SplitAux.nuM_meas
  have mF : Measurable fun z : Phase => nuM z.2 ^ 1 * h z.1 z.2 ^ 2 := ((hnm.comp measurable_snd).pow_const 1).mul (hm.pow_const 2)
  have F0 : ∀ z : Phase, 0 ≤ nuM z.2 ^ 1 * h z.1 z.2 ^ 2 := fun z => by have := SplitAux.nuM_pos z.2; positivity
  have e : (∫⁻ z : Phase, ENNReal.ofReal (nuM z.2 ^ 1 * h z.1 z.2 ^ 2)) = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (nuM v ^ 1 * h x v ^ 2) := by
    change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (nuM z.2 ^ 1 * h z.1 z.2 ^ 2) ∂(volume.prod volume)) = _
    rw [lintegral_prod _ mF.ennreal_ofReal.aemeasurable]
  have up : (∫⁻ x, ∫⁻ v, ENNReal.ofReal (nuM v ^ 1 * h x v ^ 2)) ≤ ENNReal.ofReal SplitAux.nu1 * ∫⁻ x, nn 1 (h x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    unfold nn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul SplitAux.nu1_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := SplitAux.nuM_le v
    rw [pow_one, pow_one, ← mul_assoc]
    gcongr
  have iF : Integrable fun z : Phase => nuM z.2 ^ 1 * h z.1 z.2 ^ 2 := by
    refine ⟨mF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall F0), e]
    exact up.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  unfold psq
  rw [ofReal_integral_eq_lintegral_ofReal iF (Eventually.of_forall F0), e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hn).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := SplitAux.nu0_ang v
  rw [pow_one, pow_one, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [inv_mul_eq_div, le_div_iff₀ hn, mul_comm]
  exact this

lemma phase_hi {h : ℝ → Vec3 → ℝ} (hm : Measurable fun z : Phase => h z.1 z.2) :
    ENNReal.ofReal (psq 1 h) ≤ ENNReal.ofReal SplitAux.nu1 * ∫⁻ x, nn 1 (h x) := by
  have hnm := SplitAux.nuM_meas
  have mF : Measurable fun z : Phase => nuM z.2 ^ 1 * h z.1 z.2 ^ 2 := ((hnm.comp measurable_snd).pow_const 1).mul (hm.pow_const 2)
  have F0 : ∀ z : Phase, 0 ≤ nuM z.2 ^ 1 * h z.1 z.2 ^ 2 := fun z => by have := SplitAux.nuM_pos z.2; positivity
  refine (ofReal_int_le' F0).trans ?_
  change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (nuM z.2 ^ 1 * h z.1 z.2 ^ 2) ∂(volume.prod volume)) ≤ _
  rw [lintegral_prod _ mF.ennreal_ofReal.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul SplitAux.nu1_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := SplitAux.nuM_le v
  rw [pow_one, pow_one, ← mul_assoc]
  gcongr

/-- An integral over the time and over the phase space. -/
lemma time_conv {a T : ℝ} (haT : a ≤ T) {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (hf : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (h r x)) < ⊤) {s t : ℝ}
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫⁻ r in Icc s t, ∫⁻ x, nn 1 (h r x)) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ * ENNReal.ofReal (∫ r in s..t, psq 1 (h r)) := by
  have hI := time_psq haT hh hf
  have hI' : IntervalIntegrable (fun r => psq 1 (h r)) volume s t := hI.mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le haT]; exact Icc_subset_Icc hs ht)
  have hf' : (∫⁻ r in Icc s t, ∫⁻ x, nn 1 (h r x)) < ⊤ := (lintegral_mono_set (Icc_subset_Icc hs ht)).trans_lt hf
  have m2 : Measurable fun r => ∫⁻ x, nn 1 (h r x) := (jm_nn hh 1).lintegral_prod_right'
  rw [← ofReal_ivl (fun r => psq_nonneg _ _) hst hI', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_lt_top m2 hf'.ne] with r hr
  exact phase_lo (hh.comp measurable_prodMk_left) hr

section Sp

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma Dg_eq {T r : ℝ} (hr : r ∈ Icc a T) (j : ℕ) : Dg a T g j r = dX^[j] (g r) := by funext x; exact Dg_mem hr j x

lemma Tc_eq {T r : ℝ} (hr : r ∈ Icc a T) : Tc a T g s r = gT g s r := by
  funext x v
  unfold Tc TT ee gT
  rw [Dg_mem hr, Dg_mem hr, Dg_mem hr]
  rfl

lemma ivl_congr {F G : ℝ → ℝ} {u v T : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ T) (e : ∀ r ∈ Icc a T, F r = G r) :
    ∫ r in u..v, F r = ∫ r in u..v, G r := intervalIntegral.integral_congr fun r hr => by
  rw [uIcc_of_le huv] at hr
  exact e r ⟨hu.trans hr.1, hr.2.trans hv⟩

/-- The norms without a weight at a fixed time. -/
lemma cE (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) {r : ℝ} (hr : r ∈ Icc a T) (j : ℕ) :
    (∫⁻ x, nn 0 (Dg a T g j r x)) ≤ ENNReal.ofReal (psq 0 (dX^[j] (g r))) := by
  have hrb : r ∈ Ico a b := ⟨hr.1, hr.2.trans_lt hT.2⟩
  have i := (psq_zero_le hS hrb j).1
  have hm : Measurable fun z : Phase => Dg a T g j r z.1 z.2 := (Dg_jm hS hT j).comp measurable_prodMk_left
  have e : psq 0 (dX^[j] (g r)) = ∫ z : Phase, (dX^[j] (g r)) z.1 z.2 ^ 2 := by unfold psq; simp only [pow_zero, one_mul]
  rw [e, ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun z => sq_nonneg _), ← Dg_eq hr j]
  change _ ≤ ∫⁻ z : ℝ × Vec3, ENNReal.ofReal (Dg a T g j r z.1 z.2 ^ 2) ∂(volume.prod volume)
  rw [lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  refine le_of_eq (lintegral_congr fun x => ?_)
  unfold nn
  simp only [pow_zero, one_mul]

lemma fin1 (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (j : ℕ) : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (Dg a T g j r x)) < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _ => lintegral_mono fun _ => nn_mono (by norm_num) _) (tame_fin hS hT j)

lemma jm_orth {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) : Jm fun r x v => h r x v - Proj (h r x) v := Measurable.sub hh (jm_Proj hh)

/-- The derivatives of the smooth part. -/
lemma cG (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (j : ℕ) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    (∫⁻ r in Icc u v, ∫⁻ x, pG a T g j r x) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ * ENNReal.ofReal (∫ r in u..v, psq 1 (dX^[j] (g r))) := by
  refine (time_conv hT.1 (Dg_jm hS hT j) (fin1 hS hT j) hu huv hv).trans (le_of_eq ?_)
  rw [ivl_congr hu huv hv fun r hr => by rw [Dg_eq hr j]]

/-- Their parts that are orthogonal to the null space. -/
lemma cW (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (j : ℕ) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    (∫⁻ r in Icc u v, ∫⁻ x, pW a T g j r x) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ *
      ENNReal.ofReal (∫ r in u..v, psq 1 (fun x v => (dX^[j] (g r)) x v - Proj ((dX^[j] (g r)) x) v)) := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT j
  refine (lintegral_mono fun r => lintegral_mono fun x => nn_mono (n := 1) (by norm_num) _).trans ?_
  refine (time_conv hT.1 (jm_orth (Dg_jm hS hT j)) (orth_fin (Dg_jm hS hT j) (k := 0) (fun r x => (hB r x).pg) (fin1 hS hT j)) hu huv hv).trans
    (le_of_eq ?_)
  rw [ivl_congr hu huv hv fun r hr => by rw [Dg_eq hr j]]

/-- The orthogonal part of the derivative in the time. -/
lemma cT (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    (∫⁻ r in Icc u v, ∫⁻ x, pT a T g s r x) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ *
      ENNReal.ofReal (∫ r in u..v, psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) := by
  refine (lintegral_mono fun r => lintegral_mono fun x => nn_mono (n := 1) (by norm_num) _).trans ?_
  refine (time_conv hT.1 (jm_orth (Tc_jm hS hT)) (orth_fin (Tc_jm hS hT) (fun r x => Tc_pg hS hT hγ hC r x) (T_fin hS hT hγ hC)) hu huv hv).trans
    (le_of_eq ?_)
  rw [ivl_congr hu huv hv fun r hr => by rw [Tc_eq hr]]

/-- The rough part at a fixed time. -/
lemma pR_x (hS : Split p γ C ε a b f d₁ g s) {T r : ℝ} (hr : r ∈ Icc a T) : (∫⁻ x, pR p a T d₁ r x) = roughSq p d₁ r := by
  have hm : Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ r z ^ 2) :=
    (((BoltzmannRelaxation.measurable_ang.comp measurable_snd).pow_const (p + 3)).mul ((hS.meas_d₁.comp measurable_prodMk_left).pow_const 2)).ennreal_ofReal
  unfold roughSq
  change _ = ∫⁻ z : ℝ × Vec3, ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ r z ^ 2) ∂(volume.prod volume)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold pR
  refine lintegral_congr fun v => ?_
  unfold dc
  rw [indicator_of_mem hr]

/-- The rough part dies out. -/
lemma cR (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ T) :
    (∫⁻ r in Icc u v, ∫⁻ x, pR p a T d₁ r x) ≤ ENNReal.ofReal (C * Real.exp (-(γ * (u - a)))) := by
  have h1 : (∫⁻ r in Icc u v, ∫⁻ x, pR p a T d₁ r x) ≤
      ENNReal.ofReal (Real.exp (-(γ * (u - a)))) * ∫⁻ r in Icc u v, ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * roughSq p d₁ r := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    rw [pR_x hS ⟨hu.trans hr.1, hr.2.trans hv⟩, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hr.1), mul_nonneg hγ.le (sub_nonneg.mpr hu)]
  refine h1.trans ?_
  rw [mul_comm C, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  have hsub : Icc u v ⊆ Ico a b := fun r hr => ⟨hu.trans hr.1, (hr.2.trans hv).trans_lt hT.2⟩
  exact (lintegral_mono_set hsub).trans hS.rough_sq

/-- The source. -/
lemma cS (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ T) :
    (∫⁻ r in Icc u v, ∫⁻ x, pS a T s r x) ≤ ENNReal.ofReal C * ∫⁻ r in Icc u v, ∫⁻ x, pR p a T d₁ r x := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  have hr' : r ∈ Icc a T := ⟨hu.trans hr.1, hr.2.trans hv⟩
  rw [pR_x hS hr']
  refine le_trans (le_of_eq ?_) (hS.s_sq 0 (by norm_num) r ⟨hr'.1, hr'.2.trans_lt hT.2⟩)
  have hm : Measurable fun z : Phase => ENNReal.ofReal ((dX^[0] (s r)) z.1 z.2 ^ 2) :=
    ((hS.meas_s.comp (by fun_prop : Measurable fun z : Phase => (r, z))).pow_const 2).ennreal_ofReal
  change _ = ∫⁻ z : ℝ × Vec3, ENNReal.ofReal ((dX^[0] (s r)) z.1 z.2 ^ 2) ∂(volume.prod volume)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold pS nn
  rw [Dg_mem hr']
  simp only [pow_zero, one_mul]

/-- The norm with the weight is finite at every time. -/
lemma fin_x1 (hS : Split p γ C ε a b f d₁ g s) {r : ℝ} (hr : r ∈ Ico a b) : (∫⁻ x, nn 1 (Dg a r g 1 r x)) < ⊤ := by
  have hrT : r ∈ Icc a r := ⟨hr.1, le_rfl⟩
  have hn0 := SplitAux.nu0_pos
  have mD : Measurable fun z : Phase => Dg a r g 1 r z.1 z.2 := (Dg_jm hS hr 1).comp measurable_prodMk_left
  obtain ⟨B', hB', -⟩ := hS.g_tame 1 r hr
  have h3 := (hB' r hrT).2.1.2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by positivity), ← Dg_eq hrT 1] at h3
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (SplitAux.nu0 ^ 2)⁻¹)) h3)
  have mF : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal (nuM z.2 ^ 2 * Dg a r g 1 r z.1 z.2 ^ 2) :=
    (((SplitAux.nuM_meas.comp measurable_snd).pow_const 2).mul (mD.pow_const 2)).ennreal_ofReal
  have e : (∫⁻ z : Phase, ENNReal.ofReal (nuM z.2 ^ 2 * Dg a r g 1 r z.1 z.2 ^ 2)) = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (nuM v ^ 2 * Dg a r g 1 r x v ^ 2) := by
    change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (nuM z.2 ^ 2 * Dg a r g 1 r z.1 z.2 ^ 2) ∂(volume.prod volume)) = _
    rw [lintegral_prod _ mF.aemeasurable]
  rw [e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), pow_one]
  have h4 := pow_le_pow_left₀ (by have := ang_pos v; positivity) (SplitAux.nu0_ang v) 2
  have h5 : ang v ≤ ang v ^ 2 := by have := one_le_ang v; nlinarith
  calc ang v * SplitAux.nu0 ^ 2 ≤ ang v ^ 2 * SplitAux.nu0 ^ 2 := by gcongr
    _ = (SplitAux.nu0 * ang v) ^ 2 := by ring
    _ ≤ _ := h4

end Sp

/-- The norm with the weight is bounded by the one of the orthogonal part and by the norm without a weight. -/
lemma orth_split : ∃ K ≥ (1 : ℝ), ∀ (D : ℝ → Vec3 → ℝ) (B : ℝ), (Measurable fun z : Phase => D z.1 z.2) → (∀ x, Dc B (D x)) →
    (Measurable fun z : Phase => D z.1 z.2 - Proj (D z.1) z.2) → (∫⁻ x, nn 1 (D x)) < ⊤ → (∫⁻ x, nn 0 (D x)) ≤ ENNReal.ofReal (psq 0 D) →
      Measurable (fun x => nn 1 fun v => D x v - Proj (D x) v) → psq 1 D ≤ K * (psq 1 (fun x v => D x v - Proj (D x) v) + psq 0 D) := by
  obtain ⟨M, hM, hP⟩ := nn1_Proj
  have hn0 := SplitAux.nu0_pos
  have hn1 := SplitAux.nu1_pos
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ M = ENNReal.ofReal m := ⟨M.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hM).symm⟩
  have hK0 : 0 ≤ SplitAux.nu1 * (2 * SplitAux.nu0⁻¹ + 2 * m) := by positivity
  refine ⟨SplitAux.nu1 * (2 * SplitAux.nu0⁻¹ + 2 * m) + 1, by linarith, ?_⟩
  intro D B mD hB mW f1 a3 m1
  have h1 : ∀ x, nn 1 (D x) ≤ 2 * nn 1 (fun v => D x v - Proj (D x) v) + 2 * M * nn 0 (D x) := fun x => by
    have m2 : Measurable fun v => D x v - Proj (D x) v := (hB x).pg.1.sub (pg_Proj (hB x).pg).1
    have h2 := nn_add 1 m2 (pg_Proj (hB x).pg).1
    have e3 : (fun v => D x v - Proj (D x) v + Proj (D x) v) = D x := by funext v; ring
    rw [e3] at h2
    refine h2.trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (hP 0 _ (hB x).pg)
  have hc : 2 + 2 * M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hM⟩
  have h2 : ∀ x, nn 1 (fun v => D x v - Proj (D x) v) ≤ (2 + 2 * M) * nn 1 (D x) := fun x => by
    refine (nn_sub 1 (hB x).pg.1 (pg_Proj (hB x).pg).1).trans ?_
    rw [add_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul' le_rfl ((hP 0 _ (hB x).pg).trans (mul_le_mul' le_rfl (nn_mono (by norm_num) _))))
  have f2 : (∫⁻ x, nn 1 (fun v => D x v - Proj (D x) v)) < ⊤ := by
    refine (lintegral_mono h2).trans_lt ?_
    rw [lintegral_const_mul' _ _ hc]
    exact ENNReal.mul_lt_top hc.lt_top f1
  have a1 := phase_hi mD
  have a2 := phase_lo mW f2
  have a4 : (∫⁻ x, nn 1 (D x)) ≤ 2 * (∫⁻ x, nn 1 (fun v => D x v - Proj (D x) v)) + 2 * M * ∫⁻ x, nn 0 (D x) := by
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hM)]
  have p0 := psq_nonneg 0 D
  have p1 := psq_nonneg 1 (fun x v => D x v - Proj (D x) v)
  generalize psq 0 D = P0 at a3 p0 ⊢
  generalize psq 1 (fun x v => D x v - Proj (D x) v) = P1 at a2 p1 ⊢
  generalize psq 1 D = P at a1 ⊢
  have hi : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr hn0
  have a5 : ENNReal.ofReal P ≤ ENNReal.ofReal (SplitAux.nu1 * (2 * (SplitAux.nu0⁻¹ * P1) + 2 * m * P0)) := by
    refine a1.trans ?_
    rw [ENNReal.ofReal_mul hn1.le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hi.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * m), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ← hm]
    exact mul_le_mul' le_rfl (a4.trans (add_le_add (mul_le_mul' le_rfl a2) (mul_le_mul' le_rfl a3)))
  have a6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 a5
  refine a6.trans ?_
  have q1 : 0 ≤ SplitAux.nu1 * SplitAux.nu0⁻¹ * P0 := by positivity
  have q2 : 0 ≤ SplitAux.nu1 * m * P1 := by positivity
  linarith

section Sp2

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma del_facts (hS : Split p γ C ε a b f d₁ g s) {r : ℝ} (hr : r ∈ Ico a b) :
    (Measurable fun z : Phase => dX (g r) z.1 z.2) ∧ (∃ B, ∀ x, Dc B (dX (g r) x)) ∧
    (Measurable fun z : Phase => dX (g r) z.1 z.2 - Proj (dX (g r) z.1) z.2) ∧ (∫⁻ x, nn 1 (dX (g r) x)) < ⊤ ∧
    (∫⁻ x, nn 0 (dX (g r) x)) ≤ ENNReal.ofReal (psq 0 (dX (g r))) ∧
      Measurable (fun x => nn 1 fun v => dX (g r) x v - Proj (dX (g r) x) v) := by
  have hrT : r ∈ Icc a r := ⟨hr.1, le_rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Dg a r g 1 := ⟨_, rfl⟩
  have e : dX (g r) = D r := by rw [hD]; exact (Dg_eq hrT 1).symm
  have jD : Jm D := by rw [hD]; exact Dg_jm hS hr 1
  have jW := jm_orth jD
  obtain ⟨B, hB⟩ := Dg_dc hS hr 1
  have a3 := cE hS hr hrT 1
  have a4 := fin_x1 hS hr
  rw [← hD] at a3 a4 hB
  change _ ≤ ENNReal.ofReal (psq 0 (dX (g r))) at a3
  rw [e] at a3 ⊢
  exact ⟨jD.comp measurable_prodMk_left, ⟨B, hB r⟩, jW.comp measurable_prodMk_left, a4, a3, (jm_nn jW 1).comp measurable_prodMk_left⟩

end Sp2

/-- The dissipation is bounded by the orthogonal part and by the norm without a weight. -/
lemma del_le : ∃ K ≥ (1 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → ∀ r ∈ Ico a b, Del g r ≤ K * (psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) + psq 0 (dX (g r))) := by
  obtain ⟨K, hK, h⟩ := orth_split
  refine ⟨K, hK, ?_⟩
  intro p γ C ε a b f d₁ g s hS r hr
  obtain ⟨f1, ⟨B, f2⟩, f3, f4, f5, f6⟩ := del_facts hS hr
  exact h (dX (g r)) B f1 f2 f3 f4 f5 f6

end DiffusionWaves.FT
