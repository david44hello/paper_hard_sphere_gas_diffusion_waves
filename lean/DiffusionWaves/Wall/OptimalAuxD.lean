-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.OptimalAuxDef

public import DiffusionWaves.Wall.EntropyAuxC

public import DiffusionWaves.Line.ShearBalance

import Mathlib.Tactic

@[expose] public section

/-!
# The balance of the mass above the wall

The gas above the wall is continued by the Maxwellian `M` of the wall to `x ≤ 0`. The wall conserves the mass, so the
continued gas has the balance of the mass on the whole line.
-/

namespace DiffusionWaves.WallOpt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.MassCoordAux DiffusionWaves.WallEnt

open scoped ENNReal Topology

/-! ### Integrals against test functions -/

/-- A bounded measurable gas. -/
structure Pre (p W a b : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hp : 6 < p
  hW : 0 ≤ W
  hab : a ≤ b
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ Icc a b, ∀ z, 0 ≤ f t z
  bd : ∀ t ∈ Icc a b, phaseNorm p (f t) ≤ ENNReal.ofReal W

variable {p W a b : ℝ} {f : ℝ → Phase → ℝ}

lemma Pre.slice (h : Pre p W a b f) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ x : ℝ ∂volume, VelAdm p W (fun v => f t (x, v)) :=
  velAdm_slice (measurable_time h.meas t) (h.bd t ht) (h.nonneg t ht)

lemma Pre.bounds (h : Pre p W a b f) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ x : ℝ ∂volume, |rho f t x| ≤ momC p W ∧ |flux f t x| ≤ momC p W := by
  filter_upwards [h.slice ht] with x hx
  obtain ⟨_, _, hd, hj⟩ := velAdm_moments h.hp h.hW hx
  exact ⟨(norm_integral_le_integral_norm _).trans hd, (norm_integral_le_integral_norm _).trans hj⟩

lemma Pre.lintegral_rate (h : Pre p W a b f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {s : ℝ} (hs : s ∈ Icc a b) :
    (∫⁻ z : Phase, ‖rate φ f s z‖ₑ) ≤ rateC p W φ := by
  have hm : Measurable (rate φ f s) := measurable_time (measurable_rate hφ h.meas) s
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.eNorm.aemeasurable]
  have h1 : Measurable (fun x => ‖deriv φ x‖ₑ) := (measurable_deriv φ).eNorm
  have h2 : Measurable (fun x => ‖φ x‖ₑ) := hφ.continuous.measurable.eNorm
  have he : rateC p W φ = ∫⁻ x, (‖deriv φ x‖ₑ * momC p W + ‖φ x‖ₑ * collC p W) := by
    rw [lintegral_add_left (h1.mul_const _), lintegral_mul_const _ h1, lintegral_mul_const _ h2]; rfl
  rw [he]
  refine lintegral_mono_ae ?_
  filter_upwards [h.slice hs] with x hx
  have h3 : Measurable (fun v : Vec3 => ‖v 0 * f s (x, v)‖ₑ) := (measurable_v0.mul hx.meas).eNorm
  calc (∫⁻ v : Vec3, ‖rate φ f s (x, v)‖ₑ)
      ≤ ∫⁻ v : Vec3, (‖deriv φ x‖ₑ * ‖v 0 * f s (x, v)‖ₑ + ‖φ x‖ₑ * ‖Q (fun w => f s (x, w)) v‖ₑ) := by
        refine lintegral_mono fun v => ?_
        rw [← eNorm_mul, ← eNorm_mul]
        exact eNorm_add_le _ _
    _ = ‖deriv φ x‖ₑ * (∫⁻ v : Vec3, ‖v 0 * f s (x, v)‖ₑ) + ‖φ x‖ₑ * ∫⁻ v : Vec3, ‖Q (fun w => f s (x, w)) v‖ₑ := by
        rw [lintegral_add_left (h3.const_mul _), lintegral_const_mul _ h3, lintegral_const_mul' _ _ eNorm_ne_top]
    _ ≤ _ := add_le_add (mul_le_mul_right (lintegral_v0_le h.hp h.hW hx).2 _)
        (mul_le_mul_right (lintegral_Q_le h.hp h.hW hx) _)

lemma Pre.integral_rate (h : Pre p W a b f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {s : ℝ} (hs : s ∈ Icc a b) : (∫ z : Phase, rate φ f s z) = ∫ x, deriv φ x * flux f s x := by
  have hm : Measurable (rate φ f s) := measurable_time (measurable_rate hφ h.meas) s
  have hi : Integrable (rate φ f s) ((volume : Measure ℝ).prod (volume : Measure Vec3)) := by
    rw [← Measure.volume_eq_prod]
    exact ⟨hm.aestronglyMeasurable, (h.lintegral_rate hφ hs).trans_lt (rateC_lt_top h.hp hφ hφs)⟩
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [h.slice hs] with x hx
  obtain ⟨_, h2, _, _⟩ := velAdm_moments h.hp h.hW hx
  obtain ⟨h3, h4⟩ := integral_Q_zero h.hp h.hW hx
  unfold rate
  simp only
  rw [integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul, h4, mul_zero, add_zero]
  rfl

lemma Pre.integral_test (h : Pre p W a b f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {s : ℝ} (hs : s ∈ Icc a b) : Integrable (fun z : Phase => φ z.1 * f s z) volume ∧
      (∫ z : Phase, φ z.1 * f s z) = ∫ x, φ x * rho f s x := by
  have hm : Measurable (fun z : Phase => φ z.1 * f s z) :=
    (hφ.continuous.measurable.comp measurable_fst).mul (measurable_time h.meas s)
  have hi : Integrable (fun z : Phase => φ z.1 * f s z) volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have h2 : Measurable (fun x => ‖φ x‖ₑ) := hφ.continuous.measurable.eNorm
    refine lt_of_le_of_lt (b := (∫⁻ x, ‖φ x‖ₑ) * momC p W) ?_
      (ENNReal.mul_lt_top (test_integrable hφ hφs).1.2 ENNReal.coe_lt_top)
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.eNorm.aemeasurable, ← lintegral_mul_const _ h2]
    refine lintegral_mono_ae ?_
    filter_upwards [h.slice hs] with x hx
    simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact mul_le_mul_right (lintegral_v0_le h.hp h.hW hx).1 _
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [integral_const_mul]
  rfl

lemma Pre.flux_integrable (h : Pre p W a b f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun q : ℝ × ℝ => deriv φ q.2 * flux f q.1 q.2) ((volume.restrict (Ioc a t)).prod volume) := by
  have h1 : Measurable (fun x => ‖deriv φ x‖ₑ) := (measurable_deriv φ).eNorm
  refine integrable_of_slices (((measurable_deriv φ).comp measurable_snd).mul (measurable_flux h.meas))
    (C := (∫⁻ x, ‖deriv φ x‖ₑ) * momC p W)
    (ENNReal.mul_lt_top (test_integrable hφ hφs).2.2 ENNReal.coe_lt_top) fun s hs => ?_
  rw [← lintegral_mul_const _ h1]
  refine lintegral_mono_ae ?_
  filter_upwards [h.bounds ⟨hs.1.le, hs.2.trans ht.2⟩] with x hx
  change ‖deriv φ x * flux f s x‖ₑ ≤ _
  rw [eNorm_mul]
  refine mul_le_mul_right ?_ _
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hx.2

/-! ### The flux of mass at the wall -/

lemma out_meas : MeasurableSet {v : Vec3 | 0 < v 0} := measurableSet_lt measurable_const (by fun_prop)

lemma out_flux (g : Vec3 → ℝ) : (∫ v in {v : Vec3 | 0 < v 0}, v 0 * g (mirrorV v)) = hitFlux g := by
  unfold hitFlux
  rw [← integral_indicator incoming_meas, ← integral_indicator out_meas,
    ← flip_mp.integral_comp flip_emb ({v : Vec3 | v 0 < 0}.indicator (fun v => |v 0| * g v))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Set.indicator, mem_setOf_eq, flip_zero, Left.neg_neg_iff]
  split_ifs with hv
  · rw [abs_neg, abs_of_pos hv]
  · rfl

/-- The wall conserves the mass. -/
lemma wall_massFlux {ρ θ α : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g)
    (hw : ∀ᵐ v : Vec3 ∂volume, 0 < v 0 →
      g v = (1 - α) * g (mirrorV v) + α * (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux g) :
    (∫ v, v 0 * g v) = 0 := by
  obtain ⟨_, hi, _, _⟩ := velAdm_moments hp hW hg
  obtain ⟨K, hK, hKa⟩ := gas_adm hp hρ hθ
  obtain ⟨_, hiM, _, _⟩ := velAdm_moments hp hK hKa
  have hJ : 0 < wallFlux ρ θ := wall_flux_pos hρ hθ
  have him : Integrable (fun v : Vec3 => v 0 * g (mirrorV v)) volume := by
    have h1 := (flip_mp.integrable_comp_emb flip_emb).mpr hi.neg
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply, Pi.neg_apply, flip_zero]
    ring
  have h1 : (∫ v in {v : Vec3 | 0 < v 0}, v 0 * g v) = hitFlux g := by
    have h2 : (∫ v in {v : Vec3 | 0 < v 0}, v 0 * g v) = ∫ v in {v : Vec3 | 0 < v 0},
        ((1 - α) * (v 0 * g (mirrorV v)) + α * hitFlux g / wallFlux ρ θ * (v 0 * maxwellian ρ 0 θ v)) := by
      refine setIntegral_congr_ae out_meas ?_
      filter_upwards [hw] with v hv hv0
      rw [hv hv0]
      ring
    rw [h2, integral_add (him.integrableOn.const_mul _) (hiM.integrableOn.const_mul _), integral_const_mul,
      integral_const_mul, out_flux]
    change (1 - α) * hitFlux g + α * hitFlux g / wallFlux ρ θ * wallFlux ρ θ = hitFlux g
    rw [div_mul_cancel₀ _ hJ.ne']
    ring
  have h3 : (∫ v in {v : Vec3 | 0 < v 0}ᶜ, v 0 * g v) = -hitFlux g := by
    have h4 : (∫ v in {v : Vec3 | 0 < v 0}ᶜ, v 0 * g v) = ∫ v in {v : Vec3 | v 0 < 0}, v 0 * g v := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero out_meas.compl ?_ ?_
      · intro v hv
        have hv' : v 0 < 0 := hv
        exact fun h => lt_asymm hv' h
      · intro v hv
        have h5 : ¬ 0 < v 0 := hv.1
        have h6 : ¬ v 0 < 0 := hv.2
        rw [le_antisymm (not_lt.1 h5) (not_lt.1 h6), zero_mul]
    rw [h4]
    unfold hitFlux
    rw [← integral_neg]
    refine setIntegral_congr_fun incoming_meas fun v hv => ?_
    have hv' : v 0 < 0 := hv
    simp only [abs_of_neg hv']
    ring
  rw [← integral_add_compl out_meas hi, h1, h3, add_neg_cancel]

/-! ### The balance above the wall -/

variable {α ρ θ T : ℝ} {f₀ : Phase → ℝ}

lemma above_meas : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst

lemma mirror_ae {g : Phase → ℝ} (hb : mirrorNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ z : Phase ∂volume, 0 < z.1 → ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ ENNReal.ofReal W := by
  have h := (ae_restrict_iff' above_meas).mp (ae_le_essSup (μ := (volume : Measure Phase).restrict aboveMirror)
    (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)))
  filter_upwards [h] with z hz hz0
  exact (hz hz0).trans hb

lemma inside_pre (hp : 6 < p) (hW : 0 ≤ W) (hT : 0 ≤ T) (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) : Pre p W 0 T (wallInside f) := by
  refine ⟨hp, hW, hT, ?_, fun t ht z => ?_, fun t ht => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) hf.meas measurable_const
  · unfold wallInside
    split_ifs
    · exact hf.nonneg t ht z
    · exact le_rfl
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [mirror_ae (hb t ht)] with z hz
    unfold wallInside
    split_ifs with h
    · exact hz h
    · simp

lemma rate_inside (φ : ℝ → ℝ) (s : ℝ) (z : Phase) : wallInside (rate φ f) s z = rate φ (wallInside f) s z := by
  unfold wallInside rate
  by_cases h : 0 < z.1
  · simp only [if_pos h]
  · simp [if_neg h, Q, Qplus, nu]

lemma wall_path (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z : Phase ∂volume, WallPath 0 t (fun s z => φ z.1 * f s z) (rate φ f) z := by
  filter_upwards [hf.mild] with z hz l r hl hlr hr hpos hxl hxr
  simp only [ecShift] at hpos hxl hxr ⊢
  have hlT : l ∈ Icc 0 T := ⟨hl, hlr.le.trans (hr.trans ht.2)⟩
  have hsub : ∀ s ∈ Icc l r, s ∈ Icc 0 T ∧ (∀ u ∈ Ioo l s, 0 < z.1 + u * z.2 0) ∧ 0 ≤ z.1 + s * z.2 0 := by
    intro s hs
    refine ⟨⟨hl.trans hs.1, hs.2.trans (hr.trans ht.2)⟩, fun u hu => hpos u ⟨hu.1, hu.2.trans_le hs.2⟩, ?_⟩
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; exact hxl
    rcases hs.2.eq_or_lt with h' | h'
    · rw [h']; exact hxr
    exact (hpos s ⟨h, h'⟩).le
  let w' : ℝ → ℝ := fun s => deriv φ (z.1 + s * z.2 0) * z.2 0
  have hw'c : Continuous w' := ((hφ.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const
  have hw : ∀ s ∈ Icc l r, φ (z.1 + s * z.2 0) = φ (z.1 + l * z.2 0) + ∫ τ in l..s, w' τ := by
    intro s _
    have hd : ∀ τ ∈ uIcc l s, HasDerivAt (fun τ => φ (z.1 + τ * z.2 0)) (w' τ) τ := by
      intro τ _
      have h1 : HasDerivAt (fun τ : ℝ => z.1 + τ * z.2 0) (z.2 0) τ := by
        simpa using ((hasDerivAt_id τ).mul_const (z.2 0)).const_add z.1
      exact ((hφ.differentiable one_ne_zero _).hasDerivAt).comp τ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw'c.intervalIntegrable _ _)]
    ring
  have hrT := hsub r ⟨hlr.le, le_rfl⟩
  have hmain := ac_prod_sub_eq_integral hlr.le (y := fun s => f s (z.1 + s * z.2 0, z.2))
    (y' := fun s => Q (fun w => f s (z.1 + s * z.2 0, w)) z.2)
    (w := fun s => φ (z.1 + s * z.2 0)) (w' := w') (hz l hlT r hrT.1 hlr.le hpos hxl hxr).1 (hw'c.intervalIntegrable _ _)
    (fun s hs => (hz l hlT s (hsub s hs).1 hs.1 (hsub s hs).2.1 hxl (hsub s hs).2.2).2) hw
  calc _ = f r (z.1 + r * z.2 0, z.2) * φ (z.1 + r * z.2 0) - f l (z.1 + l * z.2 0, z.2) * φ (z.1 + l * z.2 0) := by ring
    _ = _ := by
        rw [hmain]
        congr 1; ext s
        simp only [rate, w']
        ring

lemma trace_adm (hp : 6 < p) (hW : 0 ≤ W) (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Ioo 0 T → VelAdm p W (fun v => f s (0, v)) := by
  filter_upwards [wall_trace_bound hf hW hb] with s hs hsT
  have hsT' := Ioo_subset_Icc_self hsT
  refine ⟨hf.meas.comp (by fun_prop : Measurable fun v : Vec3 => (s, ((0 : ℝ), v))), fun v => hf.nonneg s hsT' _, ?_⟩
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hs hsT] with v hv
  rw [abs_of_nonneg (hf.nonneg s hsT' _)]
  exact ENNReal.ofReal_le_ofReal hv

lemma trace_current (hp : 6 < p) (hW : 0 ≤ W) (hρ : 0 < ρ) (hθ : 0 < θ) (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) (c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun q : ℝ × Vec3 => q.2 0 * (c * f q.1 (0, q.2))) ((volume.restrict (Icc 0 t)).prod (volume : Measure Vec3)) ∧
      (∫ q : ℝ × Vec3, q.2 0 * (c * f q.1 (0, q.2)) ∂((volume.restrict (Icc 0 t)).prod (volume : Measure Vec3))) = 0 := by
  have hm : Measurable (fun q : ℝ × Vec3 => q.2 0 * (c * f q.1 (0, q.2))) := by
    have h1 : Measurable (fun q : ℝ × Vec3 => f q.1 (0, q.2)) :=
      hf.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2)))
    exact (by fun_prop : Measurable fun q : ℝ × Vec3 => q.2 0).mul (h1.const_mul c)
  have hgood : ∀ᵐ s ∂volume.restrict (Icc 0 t), VelAdm p W (fun v => f s (0, v)) ∧ (∫ v : Vec3, v 0 * f s (0, v)) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [trace_adm hp hW hf hb, hf.wall, show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by simp [ae_iff],
      show ∀ᵐ s : ℝ ∂volume, s ≠ T by simp [ae_iff]] with s h1 h2 h3 h4 hs
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h3)
    have hsT : s ∈ Ioo 0 T := ⟨hs0, lt_of_le_of_ne (hs.2.trans ht.2) h4⟩
    exact ⟨h1 hsT, wall_massFlux hρ hθ hp hW (h1 hsT) (h2 (Ioo_subset_Icc_self hsT) hs0)⟩
  have he : ∀ (s : ℝ) (v : Vec3), v 0 * (c * f s (0, v)) = c * (v 0 * f s (0, v)) := fun s v => by ring
  have hi : Integrable (fun q : ℝ × Vec3 => q.2 0 * (c * f q.1 (0, q.2)))
      ((volume.restrict (Icc 0 t)).prod (volume : Measure Vec3)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_le_of_lt (b := ∫⁻ _ in Icc 0 t, ‖c‖ₑ * (momC p W : ℝ≥0∞)) (lintegral_mono_ae ?_) ?_
    · filter_upwards [hgood] with s hs
      simp only [he, enorm_mul c]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul_right (lintegral_v0_le hp hW hs.1).2 _
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.coe_lt_top) measure_Icc_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hgood] with s hs
  simp only [he, integral_const_mul, hs.2, mul_zero, Pi.zero_apply]

/-- The balance of the mass of the gas above the wall. -/
lemma inside_weak (hp : 6 < p) (hW : 0 ≤ W) (hρ : 0 < ρ) (hθ : 0 < θ) (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, φ x * rho (wallInside f) t x) - (∫ x, φ x * rho (wallInside f) 0 x) =
      ∫ x, deriv φ x * ∫ s in (0 : ℝ)..t, flux (wallInside f) s x := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have h := inside_pre hp hW (ht.1.trans ht.2) hf hb
  have ha : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨hit, het⟩ := h.integral_test hφ hφs ht
  obtain ⟨hia, hea⟩ := h.integral_test hφ hφs ha
  have heH : ∀ s, wallInside (fun s z => φ z.1 * f s z) s = fun z : Phase => φ z.1 * wallInside f s z := fun s => by
    funext z; unfold wallInside; split_ifs <;> simp
  obtain ⟨hJ, hJ0⟩ := trace_current hp hW hρ hθ hf hb (φ 0) ht
  have hSi : Integrable (Function.uncurry (wallInside (rate φ f))) (wallSlab 0 t) := by
    have he : Function.uncurry (wallInside (rate φ f)) = Function.uncurry (rate φ (wallInside f)) := by
      funext q; exact rate_inside φ q.1 q.2
    rw [he]
    exact integrable_of_slices (measurable_rate hφ h.meas) (rateC_lt_top hp hφ hφs)
      fun s hs => h.lintegral_rate hφ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hF := h.flux_integrable hφ hφs ht
  have key := wall_transport h0 (H := fun s z => φ z.1 * f s z) (S := rate φ f)
    (J := fun q => q.2 0 * (φ 0 * f q.1 (0, q.2))) hJ (fun _ _ => rfl) (by rw [heH]; exact hia) (by rw [heH]; exact hit)
    hSi (wall_path hf hφ ht)
  rw [heH, heH, het, hea, hJ0, add_zero] at key
  rw [key]
  calc (∫ q, wallInside (rate φ f) q.1 q.2 ∂wallSlab 0 t) = ∫ s in Ioc 0 t, ∫ z : Phase, rate φ (wallInside f) s z := by
        simp only [rate_inside] at hSi ⊢
        unfold wallSlab at hSi ⊢
        have he : Function.uncurry (wallInside (rate φ f)) = fun q : ℝ × Phase => rate φ (wallInside f) q.1 q.2 := by
          funext q; exact rate_inside φ q.1 q.2
        rw [he] at hSi
        exact integral_prod _ hSi
    _ = ∫ s in Ioc 0 t, ∫ x, deriv φ x * flux (wallInside f) s x :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => h.integral_rate hφ hφs ⟨hs.1.le, hs.2.trans ht.2⟩
    _ = ∫ x, ∫ s in Ioc 0 t, deriv φ x * flux (wallInside f) s x := by
        rw [← integral_prod_symm _ hF, integral_prod _ hF]
    _ = _ := by
        simp only [integral_const_mul, intervalIntegral.integral_of_le ht.1]

/-! ### The gas on the whole line -/

/-- The gas above the wall, continued by the Maxwellian of the wall. -/
noncomputable def wallExt (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  if 0 < z.1 then f t z else maxwellian ρ 0 θ z.2

lemma ext_slice (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun v => wallExt ρ θ f t (x, v)) = fun v => f t (x, v) := by
  funext v; exact if_pos hx

lemma ext_slice' (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {x : ℝ} (hx : ¬ 0 < x) :
    (fun v => wallExt ρ θ f t (x, v)) = maxwellian ρ 0 θ := by
  funext v; exact if_neg hx

lemma ext_flux (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : flux (wallExt ρ θ f) t x = flux (wallInside f) t x := by
  unfold flux
  by_cases hx : 0 < x
  · rw [ext_slice ρ θ f t hx]
    congr 1; funext v; exact (if_pos hx).symm
  · rw [ext_slice' ρ θ f t hx]
    have h : (fun v => wallInside f t (x, v)) = fun _ => 0 := by funext v; exact if_neg hx
    rw [h]
    unfold massFlux
    rw [gas_coord_zero]
    simp

lemma ext_rho (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) :
    rho (wallExt ρ θ f) t x = rho (wallInside f) t x + (Iic (0 : ℝ)).indicator (fun _ => dens (maxwellian ρ 0 θ)) x := by
  unfold rho
  by_cases hx : 0 < x
  · rw [ext_slice ρ θ f t hx, indicator_of_notMem (by simpa using hx), add_zero]
    congr 1; funext v; exact (if_pos hx).symm
  · have h : (fun v => wallInside f t (x, v)) = fun _ => 0 := by funext v; exact if_neg hx
    rw [ext_slice' ρ θ f t hx, indicator_of_mem (by simpa using hx), h]
    simp [dens]

theorem ext_half (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hT : 0 ≤ T) (hM : ∀ v, ang v ^ p * maxwellian ρ 0 θ v ≤ W)
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W) :
    HalfGas p W 0 T (wallExt ρ θ f) := by
  have hpos := fun v => maxwellian_pos hρ hθ (0 : Vec3) v
  have hW : 0 ≤ W := (mul_nonneg (Real.rpow_nonneg (ang_pos 0).le p) (hpos 0).le).trans (hM 0)
  have hpre := inside_pre hp hW hT hf hb
  refine ⟨hp, hW, hT, ?_, fun t ht z => ?_, fun t ht => ?_, fun φ hφ hφs t ht => ?_, ?_⟩
  · refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) hf.meas ?_
    unfold maxwellian
    fun_prop
  · unfold wallExt
    split_ifs
    · exact hf.nonneg t ht z
    · exact (hpos _).le
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [mirror_ae (hb t ht)] with z hz
    unfold wallExt
    split_ifs with h
    · exact hz h
    · rw [abs_of_pos (hpos _)]
      exact ENNReal.ofReal_le_ofReal (hM _)
  · have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    simp only [ext_flux]
    rw [← inside_weak hp hW hρ hθ hf hb hφ hφs ht]
    have hφi := hφ.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) hφs
    have hi2 : Integrable (fun x => φ x * (Iic (0 : ℝ)).indicator (fun _ => dens (maxwellian ρ 0 θ)) x) volume := by
      have h1 := (hφi.mul_const (dens (maxwellian ρ 0 θ))).indicator (measurableSet_Iic (a := (0 : ℝ)))
      refine h1.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Iic (0 : ℝ)
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, mul_zero]
    have hi1 : ∀ s ∈ Icc 0 T, Integrable (fun x => φ x * rho (wallInside f) s x) volume := fun s hs => by
      refine Integrable.mono' (hφi.norm.mul_const (momC p W : ℝ)) (hφ.continuous.measurable.mul
        ((measurable_rho hpre.meas).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
      filter_upwards [hpre.bounds hs] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)
    simp only [ext_rho, mul_add]
    rw [integral_add (hi1 t ht) hi2, integral_add (hi1 0 h0) hi2]
    ring
  · filter_upwards [hf.mild] with z hz s hs t ht hst hpos'
    obtain ⟨h1, h2⟩ := hz s hs t ht hst (fun r hr => hpos' r (Ioo_subset_Icc_self hr)) (hpos' s ⟨le_rfl, hst⟩).le
      (hpos' t ⟨hst, le_rfl⟩).le
    have he : EqOn (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2)
        (fun r => Q (fun w => wallExt ρ θ f r (z.1 + r * z.2 0, w)) z.2) (uIcc s t) := fun r hr => by
      rw [uIcc_of_le hst] at hr
      simp only [ext_slice ρ θ f r (hpos' r hr)]
    refine ⟨h1.congr (fun r hr => he (uIoc_subset_uIcc hr)), ?_⟩
    rw [← intervalIntegral.integral_congr he]
    have e1 : wallExt ρ θ f t (z.1 + t * z.2 0, z.2) = f t (z.1 + t * z.2 0, z.2) := if_pos (hpos' t ⟨hst, le_rfl⟩)
    have e2 : wallExt ρ θ f s (z.1 + s * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) := if_pos (hpos' s ⟨le_rfl, hst⟩)
    rw [e1, e2, h2]

/-! ### Entropy and norm of the continued gas -/

lemma entProd_gas (ρ θ : ℝ) : entProd (maxwellian ρ 0 θ) = 0 := by
  unfold entProd
  have h : ∀ (v w : Vec3) (σ : Sphere2), dissipTerm (maxwellian ρ 0 θ v * maxwellian ρ 0 θ w)
      (maxwellian ρ 0 θ (vPost v w σ.1) * maxwellian ρ 0 θ (wPost v w σ.1)) = 0 := fun v w σ => by
    rw [maxwellian_mul_post]
    unfold dissipTerm
    split_ifs with h1 h2
    · rfl
    · exfalso
      have h3 : 0 ≤ maxwellian ρ 0 θ v * maxwellian ρ 0 θ w := by
        unfold maxwellian
        have : ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - 0‖ ^ 2 / (2 * θ)) *
            (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w - 0‖ ^ 2 / (2 * θ))) =
          (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) ^ 2 * (Real.exp (-‖v - 0‖ ^ 2 / (2 * θ)) *
            Real.exp (-‖w - 0‖ ^ 2 / (2 * θ))) := by ring
        rw [this]
        positivity
      have h4 : maxwellian ρ 0 θ v * maxwellian ρ 0 θ w ≤ 0 := by tauto
      exact h1 ⟨le_antisymm h4 h3, le_antisymm h4 h3⟩
    · simp
  simp only [h, mul_zero, lintegral_zero]

lemma ext_prod (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) : totalProd (wallExt ρ θ f) s t = wallProd f s t := by
  unfold totalProd wallProd
  refine lintegral_congr fun r => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ext_slice ρ θ f r hx]
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx), ext_slice' ρ θ f r hx, entProd_gas]

lemma ext_ent (hρ : 0 < ρ) (hθ : 0 < θ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    relEnt (wallExt ρ θ f t) (eqGas ρ 0 θ) = mirrorEnt (f t) (eqGas ρ 0 θ) := by
  unfold relEnt mirrorEnt
  rw [← lintegral_indicator above_meas]
  refine lintegral_congr fun z => ?_
  by_cases hz : 0 < z.1
  · rw [indicator_of_mem (show z ∈ aboveMirror from hz)]
    unfold wallExt
    rw [if_pos hz]
  · rw [indicator_of_notMem (show z ∉ aboveMirror from hz)]
    unfold wallExt
    rw [if_neg hz]
    have hm := maxwellian_pos hρ hθ (0 : Vec3) z.2
    simp [relDensity, eqGas, div_self hm.ne']

lemma ext_norm (f : ℝ → Phase → ℝ) (t : ℝ) :
    phaseNorm p (fun z => wallExt ρ θ f t z - eqGas ρ 0 θ z) ≤ mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z) := by
  unfold phaseNorm
  refine essSup_le_of_ae_le _ ?_
  have h := (ae_restrict_iff' above_meas).mp (ae_le_essSup (μ := (volume : Measure Phase).restrict aboveMirror)
    (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f t z - eqGas ρ 0 θ z|)))
  filter_upwards [h] with z hz
  unfold wallExt
  split_ifs with h
  · exact hz h
  · simp [eqGas]

end DiffusionWaves.WallOpt
