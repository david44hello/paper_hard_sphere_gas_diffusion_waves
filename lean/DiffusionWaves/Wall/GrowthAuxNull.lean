-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

import Mathlib.Tactic

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # Null sets of free paths, and the reflection -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem ae_first_ne : ∀ᵐ v : Vec3 ∂volume, v 0 ≠ 0 := by
  have h : ∀ᵐ x : Fin 3 → ℝ ∂volume, x 0 ≠ 0 := Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae h

theorem ae_phase_first_ne : ∀ᵐ z : Phase ∂volume, z.2 0 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae ae_first_ne

/-- Scaling a line by `c ≠ 0` keeps null sets. -/
theorem ae_scale {c : ℝ} (hc : c ≠ 0) {A : ℝ → Prop} (h : ∀ᵐ x : ℝ ∂volume, A x) : ∀ᵐ x : ℝ ∂volume, A (x * c) := by
  rw [ae_iff] at h ⊢
  have h1 := Real.volume_preimage_mul_right hc {x | ¬ A x}
  rw [h, mul_zero] at h1
  exact h1

/-- What holds for almost all free paths holds for almost all times `t` and velocities `v` on the path that is at the wall at the time `t`. -/
theorem ae_time_of_path {A : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, A z) :
    ∀ᵐ k : ℝ × Vec3 ∂volume, A (-(k.1 * k.2 0), k.2) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : Measurable fun k : ℝ × Vec3 => ((-(k.1 * k.2 0), k.2) : Phase) := by fun_prop
  suffices hs : ∀ᵐ k : ℝ × Vec3 ∂volume, ((-(k.1 * k.2 0), k.2) : Phase) ∉ N by
    filter_upwards [hs] with k hk
    by_contra h'
    exact hk (hN h')
  have h1 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ x : ℝ ∂volume, (x, v) ∉ N := by
    have h2 : ∀ᵐ k : Vec3 × ℝ ∂volume, (k.2, k.1) ∉ N := by
      have h3 : ∀ᵐ z : Phase ∂volume, z ∉ N := by rw [ae_iff]; simpa using hN0
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3
    exact Measure.ae_ae_of_ae_prod h2
  have h4 : ∀ᵐ k : Vec3 × ℝ ∂volume, ((-(k.2 * k.1 0), k.1) : Phase) ∉ N := by
    have hms : MeasurableSet {k : Vec3 × ℝ | ((-(k.2 * k.1 0), k.1) : Phase) ∉ N} :=
      (hNm.preimage (show Measurable fun k : Vec3 × ℝ => ((-(k.2 * k.1 0), k.1) : Phase) by fun_prop)).compl
    refine (Measure.ae_prod_iff_ae_ae hms).2 ?_
    filter_upwards [h1, ae_first_ne] with v hv hv0
    have h5 := ae_scale (neg_ne_zero.2 hv0) hv
    filter_upwards [h5] with t ht
    rwa [show -(t * v 0) = t * -v 0 by ring]
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h4

/-- What holds for almost all times and velocities holds at the time at which almost every path meets the wall. -/
theorem ae_path_of_time {A : ℝ → Vec3 → Prop} (h : ∀ᵐ k : ℝ × Vec3 ∂volume, A k.1 k.2) :
    ∀ᵐ z : Phase ∂volume, A (-z.1 / z.2 0) z.2 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  suffices hs : ∀ᵐ z : Phase ∂volume, ((-z.1 / z.2 0, z.2) : ℝ × Vec3) ∉ N by
    filter_upwards [hs] with z hz
    by_contra h'
    exact hz (hN h')
  have h1 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ t : ℝ ∂volume, (t, v) ∉ N := by
    have h2 : ∀ᵐ k : Vec3 × ℝ ∂volume, (k.2, k.1) ∉ N := by
      have h3 : ∀ᵐ z : ℝ × Vec3 ∂volume, z ∉ N := by rw [ae_iff]; simpa using hN0
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3
    exact Measure.ae_ae_of_ae_prod h2
  have h4 : ∀ᵐ k : Vec3 × ℝ ∂volume, ((-k.2 / k.1 0, k.1) : ℝ × Vec3) ∉ N := by
    have hm : Measurable fun k : Vec3 × ℝ => ((-k.2 / k.1 0, k.1) : ℝ × Vec3) :=
      (measurable_snd.neg.div (show Measurable fun k : Vec3 × ℝ => k.1 0 by fun_prop)).prodMk measurable_fst
    have hms : MeasurableSet {k : Vec3 × ℝ | ((-k.2 / k.1 0, k.1) : ℝ × Vec3) ∉ N} := (hNm.preimage hm).compl
    refine (Measure.ae_prod_iff_ae_ae hms).2 ?_
    filter_upwards [h1, ae_first_ne] with v hv hv0
    have h5 := ae_scale (neg_ne_zero.2 (inv_ne_zero hv0)) hv
    filter_upwards [h5] with x hx
    rwa [show -x / v 0 = x * -(v 0)⁻¹ by rw [div_eq_mul_inv]; ring]
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h4

/-! ### The reflection -/

theorem reflect_apply (v : Vec3) (i : Fin 3) : mirrorV v i = v i - 2 * v 0 * e1 i := by
  simp only [mirrorV, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

theorem reflect_first (v : Vec3) : mirrorV v 0 = -v 0 := by
  rw [reflect_apply]; simp [e1, stdBasis_apply]; ring

theorem reflect_twice (v : Vec3) : mirrorV (mirrorV v) = v := by
  ext i; rw [reflect_apply, reflect_first, reflect_apply]; ring

theorem reflect_norm (v : Vec3) : ‖mirrorV v‖ = ‖v‖ := by
  have h1 : mirrorV v 1 = v 1 := by simp [reflect_apply, e1, stdBasis_apply]
  have h2 : mirrorV v 2 = v 2 := by simp [reflect_apply, e1, stdBasis_apply]
  have h : ‖mirrorV v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec3, norm_sq_vec3, reflect_first, h1, h2]; ring
  nlinarith [norm_nonneg (mirrorV v), norm_nonneg v]

theorem reflect_ang (v : Vec3) : ang (mirrorV v) = ang v := by unfold ang; rw [reflect_norm]

/-- The reflection as a linear isometry. -/
noncomputable def reflectIso : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := mirrorV
      map_add' := fun v w => by
        ext i; simp only [reflect_apply, PiLp.add_apply]; ring
      map_smul' := fun c v => by
        ext i; simp only [reflect_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } reflect_twice
  norm_map' := reflect_norm

theorem reflect_mp : MeasurePreserving mirrorV (volume : Measure Vec3) volume := reflectIso.measurePreserving

/-- What holds for almost all paths holds for almost all reflected paths. -/
theorem ae_reflect {A : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, A z) : ∀ᵐ z : Phase ∂volume, A (-z.1, mirrorV z.2) :=
  ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod reflect_mp).quasiMeasurePreserving.ae h

/-! ### Slices -/

theorem above_meas : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst

/-- The bound by the norm for almost every point above the wall. -/
theorem norm_ae {p A : ℝ} {g : Phase → ℝ} (hA : 0 ≤ A) (hg : mirrorNorm p g ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Phase ∂volume, 0 < z.1 → ang z.2 ^ p * |g z| ≤ A := by
  refine (ae_restrict_iff' above_meas).1 ?_
  filter_upwards [ae_le_essSup (μ := (volume : Measure Phase).restrict aboveMirror) (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 (hz.trans hg)

theorem norm_le_of_ae {p A : ℝ} {g : Phase → ℝ} (h : ∀ᵐ z : Phase ∂volume, 0 < z.1 → ang z.2 ^ p * |g z| ≤ A) :
    mirrorNorm p g ≤ ENNReal.ofReal A := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [(ae_restrict_iff' above_meas).2 h] with z hz using ENNReal.ofReal_le_ofReal hz

theorem wall_slices {p A : ℝ} {g : Phase → ℝ} (hA : 0 ≤ A) (hg : mirrorNorm p g ≤ ENNReal.ofReal A) :
    ∀ᵐ x : ℝ ∂volume, 0 < x → weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal A := by
  filter_upwards [Measure.ae_ae_of_ae_prod (norm_ae hA hg)] with x hx h0
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hx] with v hv using ENNReal.ofReal_le_ofReal (hv h0)

/-! ### Integrals -/

theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hi : Integrable g μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

theorem hitting_meas : MeasurableSet {v : Vec3 | v 0 < 0} := measurableSet_lt (by fun_prop) measurable_const

theorem hitFlux_nonneg {g : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v) : 0 ≤ hitFlux g :=
  integral_nonneg fun v => mul_nonneg (abs_nonneg _) (hg v)

theorem hitFlux_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable fun t => hitFlux (fun w => f t (0, w)) := by
  unfold hitFlux
  refine (StronglyMeasurable.integral_prod_right' (f := fun k : ℝ × Vec3 => |k.2 0| * f k.1 (0, k.2)) (Measurable.stronglyMeasurable ?_)).measurable
  exact (show Measurable fun k : ℝ × Vec3 => |k.2 0| by fun_prop).mul
    (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

end DiffusionWaves
