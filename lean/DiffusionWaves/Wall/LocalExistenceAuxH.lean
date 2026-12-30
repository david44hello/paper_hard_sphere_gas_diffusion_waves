-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxF

public import DiffusionWaves.Wall.LocalExistenceAuxG

public import DiffusionWaves.Wall.GrowthAuxNull

import Mathlib.Tactic

@[expose] public section

/-!
# The balance over the half line, and the terms at the wall
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

lemma wl_shift_int (a : ℝ) {h : Phase → ℝ≥0∞} (hh : Measurable h) : (∫⁻ z : Phase, h (z.1 + a * z.2 0, z.2)) = ∫⁻ z : Phase, h z :=
  FluxTools.lintegral_shift a hh

lemma wl_shift_ae (a : ℝ) {A : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, A z) : ∀ᵐ z : Phase ∂volume, A (z.1 + a * z.2 0, z.2) :=
  (FluxTools.shift_mp a).quasiMeasurePreserving.ae h

lemma wl_first_ne : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))

/-- A time integral along the free paths is the integral over the phase space. -/
lemma wl_time_int (t : ℝ) {G : ℝ → Phase → ℝ≥0∞} (hG : Measurable fun q : ℝ × Phase => G q.1 q.2) :
    (∫⁻ z : Phase, ∫⁻ r in Ioc 0 t, G r (z.1 + r * z.2 0, z.2)) = ∫⁻ r in Ioc 0 t, ∫⁻ z : Phase, G r z := by
  have hc := wl_coord_meas
  have h1 : Measurable fun q : Phase × ℝ => G q.2 (q.1.1 + q.2 * q.1.2 0, q.1.2) := by
    have h2 : Measurable fun q : Phase × ℝ => ((q.2, (q.1.1 + q.2 * q.1.2 0, q.1.2)) : ℝ × Phase) := by fun_prop
    exact hG.comp h2
  rw [lintegral_lintegral_swap h1.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact wl_shift_int r (hG.comp (measurable_const.prodMk measurable_id))

/-- **The balance over the half line.** -/
lemma wl_balance {τ R : ℝ} (hR : 0 < R) {d s : WLField} {lam w : Vec3 → ℝ} (hdm : Measurable (Function.uncurry d))
    (hsm : Measurable (Function.uncurry s)) (hlm : Measurable lam) (hwm : Measurable w) (hlam : ∀ v, 0 ≤ lam v) (hw : ∀ v, 0 ≤ w v)
    (hd0 : ∀ t z, 0 ≤ d t z) (hs0 : ∀ t z, 0 ≤ s t z)
    (hbd : ∀ v, ∃ M : ℝ, ∀ t x, d t (x, v) ≤ M ∧ s t (x, v) ≤ M) {t : ℝ} (ht : t ∈ Icc 0 τ) (hinit : ∀ᵐ z : Phase ∂volume, 0 < z.1 → d 0 z = 0)
    (hmild : WLMild τ d (fun r z => s r z - lam z.2 * d r z)) :
    (∫⁻ z : Phase, wlAbove R w (d t) z) + (∫⁻ r in Ioc 0 t, ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (w v * d r (0, v))) +
        (∫⁻ r in Ioc 0 t, ∫⁻ z : Phase, wlAbove R w (fun y => lam y.2 * d r y) z) ≤
      (∫⁻ r in Ioc 0 t, ∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (w v * d r (0, v))) +
        ∫⁻ r in Ioc 0 t, ∫⁻ z : Phase, wlAbove R w (fun y => s r y + |y.2 0| / R * d r y) z := by
  have hc := wl_coord_meas
  have hv2 : Measurable fun q : ℝ × Phase => q.2.2 0 := hc.comp measurable_snd.snd
  have mT : Measurable fun z : Phase => wlAbove R w (d t) z :=
    (wl_above_meas R hwm hdm).comp (measurable_const.prodMk measurable_id : Measurable fun z : Phase => (t, z))
  have mL : Measurable fun q : ℝ × Phase => wlAbove R w (fun y => lam y.2 * d q.1 y) q.2 :=
    wl_above_meas R hwm (g := fun r y => lam y.2 * d r y) ((hlm.comp measurable_snd.snd).mul hdm)
  have mS : Measurable fun q : ℝ × Phase => wlAbove R w (fun y => s q.1 y + |y.2 0| / R * d q.1 y) q.2 :=
    wl_above_meas R hwm (g := fun r y => s r y + |y.2 0| / R * d r y) (hsm.add ((hv2.abs.div_const R).mul hdm))
  have mH : Measurable fun k : ℝ × Vec3 => ENNReal.ofReal (w k.2 * d k.1 (0, k.2)) := by
    have h1 : Measurable fun k : ℝ × Vec3 => ((k.1, ((0 : ℝ), k.2)) : ℝ × Phase) := by fun_prop
    exact ((hwm.comp measurable_snd).mul (hdm.comp h1)).ennreal_ofReal
  have mN : MeasurableSet {v : Vec3 | v 0 < 0} := measurableSet_lt hc measurable_const
  have mP : MeasurableSet {v : Vec3 | 0 < v 0} := measurableSet_lt measurable_const hc
  rw [← wl_shift_int t mT, ← wl_time_int t mL, ← wl_time_int t mS,
    ← wl_contact_integral mN (fun v hv => ne_of_lt hv) t mH, ← wl_contact_integral mP (fun v hv => ne_of_gt hv) t mH]
  have mT' : Measurable fun z : Phase => wlAbove R w (d t) (z.1 + t * z.2 0, z.2) := by
    have h1 : Measurable fun z : Phase => ((z.1 + t * z.2 0, z.2) : Phase) := by fun_prop
    exact mT.comp h1
  have mTN : Measurable fun z : Phase => wlAbove R w (d t) (z.1 + t * z.2 0, z.2) +
      wlContact {v : Vec3 | v 0 < 0} t (fun k => ENNReal.ofReal (w k.2 * d k.1 (0, k.2))) z := mT'.add (wl_contact_meas mN t mH)
  rw [← lintegral_add_left mT', ← lintegral_add_left mTN, ← lintegral_add_left (wl_contact_meas mP t mH)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_phase_first_ne, wl_first_ne, wl_shift_ae t wl_first_ne, hinit, hmild] with z h1 h2 h3 h4 h5
  exact wl_path hR hdm hsm hlam hw hd0 hs0 hbd ht h1 h2 h3 h4 h5

/-- The mean of `v₁ ⟨v⟩²` over the particles that the wall emits. -/
noncomputable def wlKap (ρ θ : ℝ) : ℝ := ∫ v in {v : Vec3 | 0 < v 0}, v 0 * (ang v ^ 2 * wlWallM ρ θ v)

lemma wl_kap {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    0 ≤ wlKap ρ θ ∧ (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * wlWallM ρ θ v)) = ENNReal.ofReal (wlKap ρ θ) := by
  have hc := wl_coord_meas
  have mP : MeasurableSet {v : Vec3 | 0 < v 0} := measurableSet_lt measurable_const hc
  obtain ⟨-, M, hM, hb⟩ := wl_wall_weights (p := 7) (P := 1) (by norm_num) hρ hθ one_pos
  have hn : ∀ v, 0 ≤ ang v ^ 2 * wlWallM ρ θ v := fun v => mul_nonneg (sq_nonneg _) (wl_wallM_nonneg hρ hθ v)
  have hvel : WLVel 7 M (wlWallM ρ θ) := ⟨wl_wallM_meas ρ θ, fun v => ⟨wl_wallM_nonneg hρ hθ v, hb v⟩⟩
  have hi : Integrable (fun v : Vec3 => |v 0| * (ang v ^ 2 * wlWallM ρ θ v)) volume := by
    have h1 := wl_int_low (p := 7) (by norm_num) hvel (hc.abs.mul (wl_ang_meas.pow_const 2)) (A := 1) fun v => by
      refine ⟨mul_nonneg (abs_nonneg _) (sq_nonneg _), ?_⟩
      have h2 : |v 0| ≤ ang v := by
        have h3 := PiLp.norm_apply_le v 0
        rw [Real.norm_eq_abs] at h3
        exact h3.trans (norm_le_ang v)
      calc |v 0| * ang v ^ 2 ≤ ang v * ang v ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = 1 * ang v ^ 3 := by ring
    refine h1.congr (Eventually.of_forall fun v => ?_)
    show |v 0| * ang v ^ 2 * wlWallM ρ θ v = _
    ring
  have he : wlKap ρ θ = ∫ v in {v : Vec3 | 0 < v 0}, |v 0| * (ang v ^ 2 * wlWallM ρ θ v) :=
    setIntegral_congr_fun mP fun v hv => by
      show v 0 * _ = |v 0| * _
      rw [abs_of_pos (show 0 < v 0 from hv)]
  refine ⟨?_, ?_⟩
  · rw [he]; exact integral_nonneg fun v => mul_nonneg (abs_nonneg _) (hn v)
  · rw [he, ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall fun v => mul_nonneg (abs_nonneg _) (hn v))]
    exact lintegral_congr fun v => (ENNReal.ofReal_mul (abs_nonneg _)).symm

/-- **The wall does not create** weighted mass. -/
lemma wl_wall_flux {p a α ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) {g : Vec3 → ℝ} (hg : WLVel p a g)
    (hwall : ∀ᵐ v : Vec3 ∂volume, 0 < v 0 → g v = (1 - α) * g (mirrorV v) + α * wlWallM ρ θ v * hitFlux g) :
    (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW (wlKap ρ θ) v * g v)) ≤
      ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW (wlKap ρ θ) v * g v) := by
  obtain ⟨hκ, hκe⟩ := wl_kap hρ hθ
  set κ := wlKap ρ θ with hκd
  have hc := wl_coord_meas
  have hgm := hg.1
  have mN : MeasurableSet {v : Vec3 | v 0 < 0} := measurableSet_lt hc measurable_const
  have mP : MeasurableSet {v : Vec3 | 0 < v 0} := measurableSet_lt measurable_const hc
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hJ0 : 0 ≤ hitFlux g := wl_hit_nonneg fun v => (hg.2 v).1
  have ma : Measurable fun v : Vec3 => ENNReal.ofReal |v 0| := hc.abs.ennreal_ofReal
  have m2 : Measurable fun v : Vec3 => ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g v) :=
    ma.mul ((wl_ang_meas.pow_const 2).mul hgm).ennreal_ofReal
  have mg : Measurable fun v : Vec3 => ENNReal.ofReal |v 0| * ENNReal.ofReal (g v) := ma.mul hgm.ennreal_ofReal
  have hJ : ENNReal.ofReal (hitFlux g) = ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (g v) := by
    have hi : Integrable (fun v : Vec3 => |v 0| * g v) volume := wl_int_low hp hg hc.abs (A := 1) fun v => by
      refine ⟨abs_nonneg _, ?_⟩
      have h3 := PiLp.norm_apply_le v 0
      rw [Real.norm_eq_abs] at h3
      rw [one_mul]
      exact (h3.trans (norm_le_ang v)).trans (le_self_pow₀ (one_le_ang v) (by norm_num))
    unfold hitFlux
    rw [ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall fun v => mul_nonneg (abs_nonneg _) (hg.2 v).1)]
    exact lintegral_congr fun v => ENNReal.ofReal_mul (abs_nonneg _)
  have hmir : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g (mirrorV v))) =
      ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g v) := by
    rw [← lintegral_indicator mP, ← lintegral_indicator mN, ← reflect_mp.lintegral_comp (m2.indicator mN)]
    refine lintegral_congr fun v => ?_
    by_cases hv : 0 < v 0
    · have hv' : mirrorV v ∈ {v : Vec3 | v 0 < 0} := by
        show mirrorV v 0 < 0
        rw [reflect_first]; linarith
      rw [indicator_of_mem (show v ∈ {v : Vec3 | 0 < v 0} from hv), indicator_of_mem hv', reflect_first, reflect_ang, abs_neg]
    · have hv' : mirrorV v ∉ {v : Vec3 | v 0 < 0} := by
        show ¬ mirrorV v 0 < 0
        rw [reflect_first]; linarith
      rw [indicator_of_notMem (show v ∉ {v : Vec3 | 0 < v 0} from hv), indicator_of_notMem hv']
  have mM : Measurable fun v : Vec3 => ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * wlWallM ρ θ v) :=
    ma.mul ((wl_ang_meas.pow_const 2).mul (wl_wallM_meas ρ θ)).ennreal_ofReal
  have mR : Measurable fun v : Vec3 => ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g (mirrorV v)) :=
    ma.mul ((wl_ang_meas.pow_const 2).mul (hgm.comp wl_mirror_meas)).ennreal_ofReal
  set I2 := ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g v) with hI2
  set I0 := ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (g v) with hI0
  have hright : (∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * g v)) = I2 + ENNReal.ofReal κ * I0 := by
    rw [hI2, hI0, ← lintegral_const_mul _ mg, ← lintegral_add_left m2]
    refine setLIntegral_congr_fun mN fun v hv => ?_
    have hv' : v 0 < 0 := hv
    have hgv := (hg.2 v).1
    show ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * g v) = ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g v) +
      ENNReal.ofReal κ * (ENNReal.ofReal |v 0| * ENNReal.ofReal (g v))
    unfold wlW
    rw [ite_eq_left hv', add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hκ]
    ring
  have hleft : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * g v)) =
      ENNReal.ofReal (1 - α) * I2 + ENNReal.ofReal α * (ENNReal.ofReal κ * I0) := by
    have h1 : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal |v 0| * ENNReal.ofReal (wlW κ v * g v)) =
        ∫⁻ v in {v : Vec3 | 0 < v 0}, (ENNReal.ofReal (1 - α) * (ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * g (mirrorV v))) +
          (ENNReal.ofReal α * ENNReal.ofReal (hitFlux g)) * (ENNReal.ofReal |v 0| * ENNReal.ofReal (ang v ^ 2 * wlWallM ρ θ v))) := by
      refine setLIntegral_congr_fun_ae mP ?_
      filter_upwards [hwall] with v hv hv0
      have hv' : ¬ v 0 < 0 := not_lt.mpr (show 0 < v 0 from hv0).le
      have h2 : wlW κ v * g v = (1 - α) * (ang v ^ 2 * g (mirrorV v)) + (α * hitFlux g) * (ang v ^ 2 * wlWallM ρ θ v) := by
        rw [hv hv0]
        unfold wlW
        rw [ite_eq_right hv']
        ring
      have h3 : 0 ≤ ang v ^ 2 * g (mirrorV v) := mul_nonneg (sq_nonneg _) (hg.2 _).1
      have h4 : 0 ≤ ang v ^ 2 * wlWallM ρ θ v := mul_nonneg (sq_nonneg _) (wl_wallM_nonneg hρ hθ v)
      rw [h2, ENNReal.ofReal_add (mul_nonneg hα1 h3) (mul_nonneg (mul_nonneg hα.1 hJ0) h4), ENNReal.ofReal_mul hα1,
        ENNReal.ofReal_mul (mul_nonneg hα.1 hJ0), ENNReal.ofReal_mul hα.1]
      ring
    rw [h1, lintegral_add_left (mR.const_mul _), lintegral_const_mul _ mR, lintegral_const_mul _ mM, hmir, hκe, hJ]
    ring
  rw [hleft, hright]
  refine add_le_add ?_ ?_
  · exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith [hα.1]))
  · exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hα.2)

end DiffusionWaves
