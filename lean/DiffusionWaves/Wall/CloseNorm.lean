-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Growth
public import DiffusionWaves.Wall.UniformBound
public import DiffusionWaves.Wall.Global

public import DiffusionWaves.Wall.CloseMean

import DiffusionWaves.Wall.CloseNormAuxE

import GasFollowsEuler.Steps.ConvergeAux

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology Pointwise

set_option maxHeartbeats 800000

private noncomputable def wcVal (r ρ θ : ℝ) (v : Vec3) (y : ℝ) : ℝ :=
  ang v ^ r * |y - maxwellian ρ 0 θ v|

private def wcNorm (r ρ θ B : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : Prop :=
  mirrorNorm r (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal B

private def wcMean (ρ θ m : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : Prop :=
  ∀ x₀ ≥ (0 : ℝ),
    (∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |f t z - eqGas ρ 0 θ z|)) ≤ ENNReal.ofReal m

private def wcReady (p ρ θ P h : ℝ) (A : (ℝ → Phase → ℝ) → ℝ → Prop) : Prop :=
  ∃ Λ ≥ (1 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1,
    ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ t ≥ Λ, wallProd f (t - Λ) t ≤ ENNReal.ofReal δ → A f t

private lemma wc_prod_mono (f : ℝ → Phase → ℝ) {a b s t : ℝ}
    (has : a ≤ s) (htb : t ≤ b) :
    wallProd f s t ≤ wallProd f a b := by
  unfold wallProd
  exact lintegral_mono_set (Icc_subset_Icc has htb)

private lemma wc_ready_and {p ρ θ P h : ℝ}
    {A B : (ℝ → Phase → ℝ) → ℝ → Prop}
    (hA : wcReady p ρ θ P h A) (hB : wcReady p ρ θ P h B) :
    wcReady p ρ θ P h (fun f t => A f t ∧ B f t) := by
  obtain ⟨L₁, hL₁, δ₁, hδ₁, H₁⟩ := hA
  obtain ⟨L₂, hL₂, δ₂, hδ₂, H₂⟩ := hB
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), min δ₁ δ₂,
    ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans_lt hδ₁.2⟩, ?_⟩
  intro α f f₀ hα hf t ht hd
  have h₁ : L₁ ≤ max L₁ L₂ := le_max_left _ _
  have h₂ : L₂ ≤ max L₁ L₂ := le_max_right _ _
  constructor
  · apply H₁ α f f₀ hα hf t (h₁.trans ht)
    exact (wc_prod_mono f (sub_le_sub_left h₁ t) le_rfl).trans
      (hd.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  · apply H₂ α f f₀ hα hf t (h₂.trans ht)
    exact (wc_prod_mono f (sub_le_sub_left h₂ t) le_rfl).trans
      (hd.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

private lemma wc_ready_window {p ρ θ P h T : ℝ}
    {A B : (ℝ → Phase → ℝ) → ℝ → Prop}
    (hA : wcReady p ρ θ P h A) (hT : 0 ≤ T)
    (hstep : ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ t ≥ T, (∀ s ∈ Icc (t - T) t, A f s) → B f t) :
    wcReady p ρ θ P h B := by
  obtain ⟨L, hL, δ, hδ, H⟩ := hA
  refine ⟨L + T, by linarith, δ, hδ, ?_⟩
  intro α f f₀ hα hf t ht hd
  apply hstep α f f₀ hα hf t (by linarith)
  intro s hs
  apply H α f f₀ hα hf s (by linarith [hs.1])
  exact (wc_prod_mono f (by linarith [hs.1] : t - (L + T) ≤ s - L) hs.2).trans hd

private lemma wc_mean_ready {p ρ θ P h m : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hP : 0 < P) (hh : 0 ≤ h) (hm : 0 < m) :
    wcReady p ρ θ P h (wcMean ρ θ m) := by
  exact wall_close_mean hp hρ hθ hP hh (le_refl (1 : ℝ)) hm

private lemma wc_val_mono {p q ρ θ : ℝ} (hqp : q ≤ p) (v : Vec3) (y : ℝ) :
    wcVal q ρ θ v y ≤ wcVal p ρ θ v y := by
  unfold wcVal
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hqp) (abs_nonneg _)

private lemma wc_norm_mono {r ρ θ B D : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (h : wcNorm r ρ θ B f t) (hBD : B ≤ D) : wcNorm r ρ θ D f t := by
  exact h.trans (ENNReal.ofReal_le_ofReal hBD)

private lemma wc_norm_of_ae {r ρ θ B : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (h : ∀ᵐ z : Phase ∂volume.restrict aboveMirror,
      wcVal r ρ θ z.2 (f t z) ≤ B) : wcNorm r ρ θ B f t := by
  unfold wcNorm mirrorNorm
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h] with z hz
  exact ENNReal.ofReal_le_ofReal hz

private lemma wc_norm_sub {p ρ θ D A : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (hD : 0 ≤ D) (hf : mirrorNorm p (f t) ≤ ENNReal.ofReal D)
    (hM : ∀ v, ang v ^ p * |maxwellian ρ 0 θ v| ≤ A) :
    wcNorm p ρ θ (D + A) f t := by
  apply wc_norm_of_ae
  have he : ∀ᵐ z : Phase ∂volume.restrict aboveMirror,
      ENNReal.ofReal (ang z.2 ^ p * |f t z|) ≤ mirrorNorm p (f t) := by
    unfold mirrorNorm
    exact ENNReal.ae_le_essSup _
  filter_upwards [he] with z hz
  have h₁ : ang z.2 ^ p * |f t z| ≤ D :=
    (ENNReal.ofReal_le_ofReal_iff hD).mp (hz.trans hf)
  have h₂ : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  unfold wcVal
  calc
    _ ≤ ang z.2 ^ p * (|f t z| + |maxwellian ρ 0 θ z.2|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) h₂
    _ ≤ D + A := by
      rw [mul_add]
      exact add_le_add h₁ (hM _)

private lemma wc_uniform {p ρ θ P h A : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h)
    (hA : 1 ≤ A) (hM : ∀ v, ang v ^ p * |maxwellian ρ 0 θ v| ≤ A) :
    ∃ W ≥ (1 : ℝ), ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
        ∀ t ≥ 0, wcNorm p ρ θ W f t := by
  obtain ⟨C, hC, Cinf, _, H⟩ := wall_bound hp hρ hθ hh
  have hC₀ : 0 ≤ C := by linarith
  have hP₀ : 0 ≤ max 1 P := le_trans zero_le_one (le_max_left _ _)
  have hD : 0 ≤ C * max 1 P := mul_nonneg hC₀ hP₀
  refine ⟨C * max 1 P + A, by linarith, ?_⟩
  intro α f f₀ hα hf t ht
  apply wc_norm_sub hD _ hM
  refine ((H α P f f₀ hα hf).1 t ht).trans ?_
  rw [ENNReal.ofReal_mul hC₀]
  apply mul_le_mul_right
  refine max_le ?_ (hf.norm.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  simp

private def wcDiffuse (p q ρ θ K : ℝ) : Prop :=
  ∀ (g : Vec3 → ℝ) (u : ℝ), Measurable g → 0 ≤ u →
    (∀ᵐ v : Vec3 ∂volume, v 0 < 0 → wcVal q ρ θ v (g v) ≤ u) →
    ∀ v, wcVal p ρ θ v
      ((maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux g) ≤ K * u

private lemma wc_mirror_apply (v : Vec3) (i : Fin 3) :
    mirrorV v i = v i - 2 * v 0 * e1 i := by
  rfl

private lemma wc_mirror_zero (v : Vec3) : mirrorV v 0 = -v 0 := by
  rw [wc_mirror_apply]
  simp [e1, stdBasis_apply]
  ring

private lemma wc_mirror_invol (v : Vec3) : mirrorV (mirrorV v) = v := by
  ext i
  rw [wc_mirror_apply, wc_mirror_zero, wc_mirror_apply]
  ring

private lemma wc_mirror_norm (v : Vec3) : ‖mirrorV v‖ = ‖v‖ := by
  have hs : ‖mirrorV v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec3, norm_sq_vec3, wc_mirror_zero,
      wc_mirror_apply, wc_mirror_apply]
    simp [e1, stdBasis_apply]
  nlinarith [norm_nonneg (mirrorV v), norm_nonneg v]

private noncomputable def wcMirrorEquiv : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := mirrorV
      map_add' := fun v w => by
        ext i
        simp only [wc_mirror_apply, PiLp.add_apply]
        ring
      map_smul' := fun c v => by
        ext i
        simp only [wc_mirror_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring } wc_mirror_invol
  norm_map' := wc_mirror_norm

private lemma wc_mirror_ae {R : Vec3 → Prop}
    (h : ∀ᵐ v : Vec3 ∂volume, R v) :
    ∀ᵐ v : Vec3 ∂volume, R (mirrorV v) := by
  exact wcMirrorEquiv.measurePreserving.quasiMeasurePreserving.ae h

private lemma wc_val_mirror (r ρ θ : ℝ) (v : Vec3) (y : ℝ) :
    wcVal r ρ θ (mirrorV v) y = wcVal r ρ θ v y := by
  simp [wcVal, ang, maxwellian, wc_mirror_norm]

private lemma wc_maxwellian_bound {p ρ θ : ℝ}
    (hp : 0 ≤ p) (hθ : 0 < θ) :
    ∃ A ≥ (1 : ℝ), ∀ v, ang v ^ p * |maxwellian ρ 0 θ v| ≤ A := by
  let d := Real.sqrt θ
  have hd : 0 < d := Real.sqrt_pos.2 hθ
  have hd₂ : d ^ 2 = θ := Real.sq_sqrt hθ.le
  let L := max 1 d
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let A := ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) /
    (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2)
  have hA₀ : (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) ≠ 0 := by
    positivity
  obtain ⟨M, hM, hunit⟩ := unitMaxwellian_weighted_bound p hp
  refine ⟨max 1 (L ^ p * |A| * M), le_max_left _ _, ?_⟩
  intro v
  let w := d⁻¹ • v
  have hw : ‖w‖ = d⁻¹ * ‖v‖ := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  have hvw : ‖v‖ ≤ L * ‖w‖ := by
    calc
      ‖v‖ = d * ‖w‖ := by
        rw [hw, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      _ ≤ L * ‖w‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hang : ang v ≤ L * ang w := by
    have hsq : ang v ^ 2 ≤ (L * ang w) ^ 2 := by
      rw [ang_sq, mul_pow, ang_sq]
      have h₁ := pow_le_pow_left₀ (norm_nonneg v) hvw 2
      rw [mul_pow] at h₁
      nlinarith [one_le_pow₀ hL (n := 2)]
    nlinarith [ang_pos v, mul_pos hL₀ (ang_pos w)]
  have hexp : -‖w‖ ^ 2 / (2 * 1) = -‖v‖ ^ 2 / (2 * θ) := by
    rw [hw, mul_pow, inv_pow, hd₂]
    field_simp
  have heq : maxwellian ρ 0 θ v = A * unitMaxwellian w := by
    unfold unitMaxwellian maxwellian
    simp only [sub_zero, hexp, one_mul]
    unfold A
    field_simp
  rw [heq, abs_mul]
  refine le_trans ?_ (le_max_right _ _)
  calc
    _ ≤ (L * ang w) ^ p * (|A| * |unitMaxwellian w|) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (ang_pos v).le hang hp) (by positivity)
    _ = L ^ p * |A| * (ang w ^ p * |unitMaxwellian w|) := by
      rw [Real.mul_rpow hL₀.le (ang_pos w).le]
      ring
    _ ≤ L ^ p * |A| * M :=
      mul_le_mul_of_nonneg_left (hunit w) (by positivity)

private lemma wc_flux_weight {q B x : ℝ} (v : Vec3)
    (hx : ang v ^ q * |x| ≤ B) :
    |v 0| * |x| ≤ B * ang v ^ (-(q - 1)) := by
  have hv : |v 0| ≤ ‖v‖ := by
    have hs := norm_sq_vec3 v
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_abs (v 0),
      abs_nonneg (v 0), norm_nonneg v]
  calc
    _ ≤ ang v * |x| :=
      mul_le_mul_of_nonneg_right (hv.trans (norm_le_ang v)) (abs_nonneg _)
    _ = ang v ^ q * |x| * ang v ^ (-(q - 1)) := by
      rw [mul_right_comm, ← Real.rpow_add (ang_pos v),
        show q + -(q - 1) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (ang_pos v).le _)

private lemma wc_hit_equilibrium (ρ θ : ℝ) :
    hitFlux (maxwellian ρ 0 θ) = wallFlux ρ θ := by
  let S := {v : Vec3 | v 0 < 0}
  let T := {v : Vec3 | 0 < v 0}
  have hS : MeasurableSet S :=
    measurableSet_lt (show Measurable (fun v : Vec3 => v 0) by fun_prop)
      measurable_const
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const
      (show Measurable (fun v : Vec3 => v 0) by fun_prop)
  let F := S.indicator (fun v : Vec3 => |v 0| * maxwellian ρ 0 θ v)
  have he : (∫ v : Vec3, F (wcMirrorEquiv v)) = ∫ v : Vec3, F v :=
    wcMirrorEquiv.measurePreserving.integral_comp
      wcMirrorEquiv.toHomeomorph.measurableEmbedding F
  unfold hitFlux wallFlux
  rw [← integral_indicator hS, ← integral_indicator hT]
  change (∫ v : Vec3, F v) = _
  rw [← he]
  apply integral_congr_ae
  filter_upwards with v
  change S.indicator _ (mirrorV v) = T.indicator _ v
  by_cases hv : 0 < v 0
  · have hmv : mirrorV v ∈ S := by
      change mirrorV v 0 < 0
      rw [wc_mirror_zero]
      exact neg_neg_of_pos hv
    rw [indicator_of_mem hmv, indicator_of_mem (show v ∈ T from hv)]
    simp [wc_mirror_zero, maxwellian, wc_mirror_norm, abs_of_pos hv]
  · have hmv : mirrorV v ∉ S := by
      change ¬mirrorV v 0 < 0
      rw [wc_mirror_zero]
      simpa using hv
    rw [indicator_of_notMem hmv, indicator_of_notMem (show v ∉ T from hv)]

private lemma wc_flux_difference {q ρ θ A : ℝ}
    (hq : 6 < q) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hM : ∀ v, ang v ^ q * |maxwellian ρ 0 θ v| ≤ A) :
    0 < wallFlux ρ θ ∧ ∃ C ≥ (0 : ℝ),
      ∀ (g : Vec3 → ℝ) (u : ℝ), Measurable g → 0 ≤ u →
        (∀ᵐ v : Vec3 ∂volume, v 0 < 0 → wcVal q ρ θ v (g v) ≤ u) →
        |hitFlux g - wallFlux ρ θ| ≤ C * u := by
  let S := {v : Vec3 | v 0 < 0}
  let μ := (volume : Measure Vec3).restrict S
  let J := fun v : Vec3 => ang v ^ (-(q - 1))
  let M := maxwellian ρ 0 θ
  let F := fun g : Vec3 → ℝ => fun v : Vec3 => |v 0| * g v
  have hJ : Integrable J μ := by
    exact (integrable_ang_rpow_neg (α := q - 1) (by linarith)).integrableOn
  have hMmes : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hIM : Integrable (F M) μ := by
    refine (hJ.const_mul A).mono' ?_ ?_
    · exact (show Measurable (F M) by unfold F; fun_prop).aestronglyMeasurable
    · filter_upwards with v
      change ‖|v 0| * M v‖ ≤ A * J v
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact wc_flux_weight v (hM v)
  have hS : IsOpen S := by
    exact isOpen_lt (show Continuous (fun v : Vec3 => v 0) by fun_prop)
      continuous_const
  have hSne : S.Nonempty := by
    refine ⟨-e1, ?_⟩
    simp [S, e1, stdBasis_apply]
  have hpos : 0 < hitFlux M := by
    change 0 < ∫ v, F M v ∂μ
    have hnonneg : 0 ≤ᵐ[μ] F M := by
      filter_upwards with v
      exact mul_nonneg (abs_nonneg _) (maxwellian_pos hρ hθ 0 v).le
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg hIM).2
    have hsub : S ⊆ Function.support (F M) := by
      intro v hv
      change |v 0| * M v ≠ 0
      exact mul_ne_zero (abs_ne_zero.mpr (show v 0 < 0 from hv).ne)
        (maxwellian_pos hρ hθ 0 v).ne'
    have hμ : 0 < μ S := by
      unfold μ
      rw [Measure.restrict_apply hS.measurableSet, inter_self]
      exact hS.measure_pos volume hSne
    exact hμ.trans_le (measure_mono hsub)
  have heq : hitFlux M = wallFlux ρ θ := wc_hit_equilibrium ρ θ
  refine ⟨heq ▸ hpos, ∫ v, J v ∂μ, ?_, ?_⟩
  · apply integral_nonneg
    intro v
    exact Real.rpow_nonneg (ang_pos v).le _
  intro g u hg hu hgu
  let D := fun v : Vec3 => |v 0| * (g v - M v)
  have hdom : ∀ᵐ v ∂μ, ‖D v‖ ≤ u * J v := by
    filter_upwards [ae_restrict_of_ae hgu, ae_restrict_mem hS.measurableSet]
      with v hv hs
    change ‖|v 0| * (g v - M v)‖ ≤ u * J v
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact wc_flux_weight v (hv hs)
  have hID : Integrable D μ := by
    refine (hJ.const_mul u).mono' ?_ hdom
    exact (show Measurable D by unfold D; fun_prop).aestronglyMeasurable
  have hfg : F g = D + F M := by
    funext v
    simp only [F, D, Pi.add_apply]
    ring
  have hdiff : hitFlux g - wallFlux ρ θ = ∫ v, D v ∂μ := by
    rw [← heq]
    change (∫ v, F g v ∂μ) - (∫ v, F M v ∂μ) = _
    have hadd : (∫ v, F g v ∂μ) = (∫ v, D v ∂μ) + ∫ v, F M v ∂μ := by
      rw [hfg]
      exact integral_add hID hIM
    rw [hadd, add_sub_cancel_right]
  rw [hdiff, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v, ‖D v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, u * J v ∂μ :=
      integral_mono_ae hID.norm (hJ.const_mul u) hdom
    _ = (∫ v, J v ∂μ) * u := by
      rw [integral_const_mul, mul_comm]

private lemma wc_equilibrium {p q ρ θ : ℝ}
    (_hp : 6 < p) (hq : 6 < q) (hqp : q < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ A ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ),
      (∀ v, ang v ^ p * |maxwellian ρ 0 θ v| ≤ A) ∧
      wcDiffuse p q ρ θ K := by
  obtain ⟨A, hA, hM⟩ := wc_maxwellian_bound (ρ := ρ) (p := p)
    (by linarith) hθ
  have hMq : ∀ v, ang v ^ q * |maxwellian ρ 0 θ v| ≤ A := by
    intro v
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hqp.le)
      (abs_nonneg _)).trans (hM v)
  obtain ⟨hj, C, hC, hflux⟩ := wc_flux_difference hq hρ hθ hMq
  let K := A / wallFlux ρ θ * C
  refine ⟨A, hA, max 1 K, le_max_left _ _, hM, ?_⟩
  intro g u hg hu hgu v
  have hd := hflux g u hg hu hgu
  have hA₀ : 0 ≤ A := by linarith
  have hrew :
      maxwellian ρ 0 θ v / wallFlux ρ θ * hitFlux g -
        maxwellian ρ 0 θ v =
      maxwellian ρ 0 θ v / wallFlux ρ θ *
        (hitFlux g - wallFlux ρ θ) := by
    field_simp
  unfold wcVal
  rw [hrew, abs_mul, abs_div, abs_of_pos hj]
  calc
    _ = (ang v ^ p * |maxwellian ρ 0 θ v| / wallFlux ρ θ) *
        |hitFlux g - wallFlux ρ θ| := by ring
    _ ≤ A / wallFlux ρ θ * (C * u) :=
      mul_le_mul (div_le_div_of_nonneg_right (hM v) hj.le) hd
        (abs_nonneg _) (div_nonneg hA₀ hj.le)
    _ = K * u := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hu

private lemma wc_convex {r ρ θ α V : ℝ} {v : Vec3} {x y : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1)
    (hx : wcVal r ρ θ v x ≤ V) (hy : wcVal r ρ θ v y ≤ V) :
    wcVal r ρ θ v ((1 - α) * x + α * y) ≤ V := by
  have ha : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hb : 0 ≤ α := hα.1
  have hw : 0 ≤ ang v ^ r := Real.rpow_nonneg (ang_pos _).le _
  let M := maxwellian ρ 0 θ v
  change ang v ^ r * |(1 - α) * x + α * y - M| ≤ V
  have he : (1 - α) * x + α * y - M =
      (1 - α) * (x - M) + α * (y - M) := by ring
  rw [he]
  calc
    _ ≤ ang v ^ r * (|(1 - α) * (x - M)| + |α * (y - M)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ = (1 - α) * wcVal r ρ θ v x + α * wcVal r ρ θ v y := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      unfold wcVal M
      ring
    _ ≤ (1 - α) * V + α * V :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = V := by ring

private def wcIncoming (r ρ θ a t U : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ s : ℝ ∂volume, s ∈ Icc a t →
    ∀ᵐ v : Vec3 ∂volume, v 0 < 0 → wcVal r ρ θ v (f s (0, v)) ≤ U

private def wcOutgoing (r ρ θ a t V : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, z.1 ∈ Icc a t → 0 < z.2 0 →
    wcVal r ρ θ z.2 (f z.1 (0, z.2)) ≤ V

private lemma wc_outgoing {p q r ρ θ α a t u V K : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀)
    (ha : 0 < a) (hr : r ≤ p) (hu : 0 ≤ u) (hKu : K * u ≤ V)
    (hd : wcDiffuse p q ρ θ K)
    (hq : wcIncoming q ρ θ a t u f)
    (hi : wcIncoming r ρ θ a t V f) :
    wcOutgoing r ρ θ a t V f := by
  have hm : Measurable (fun z : Phase => f z.1 (0, z.2)) := by
    exact hf.meas.comp
      (show Measurable (fun z : Phase => (z.1, ((0 : ℝ), z.2))) by fun_prop)
  have hv : Measurable (fun z : Phase =>
      wcVal r ρ θ z.2 (f z.1 (0, z.2))) := by
    have hw : Measurable (fun z : Phase => ang z.2 ^ r) := by
      unfold ang angR
      fun_prop
    have hM : Measurable (fun z : Phase => maxwellian ρ 0 θ z.2) := by
      unfold maxwellian
      fun_prop
    exact hw.mul (continuous_abs.measurable.comp (hm.sub hM))
  have hcoord : Measurable (fun z : Phase => z.2 0) := by fun_prop
  have hset : MeasurableSet {z : Phase | z.1 ∈ Icc a t → 0 < z.2 0 →
      wcVal r ρ θ z.2 (f z.1 (0, z.2)) ≤ V} := by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact ((measurable_fst measurableSet_Icc).compl).union
      ((measurableSet_lt measurable_const hcoord).compl.union
        (measurableSet_le hv measurable_const))
  unfold wcOutgoing
  change ∀ᵐ z : Phase ∂(volume : Measure ℝ).prod (volume : Measure Vec3),
    z.1 ∈ Icc a t → 0 < z.2 0 → wcVal r ρ θ z.2 (f z.1 (0, z.2)) ≤ V
  apply (Measure.ae_prod_iff_ae_ae hset).2
  unfold wcIncoming at hq hi
  filter_upwards [hf.wall, hq, hi] with s hw hqs his
  by_cases hs : s ∈ Icc a t
  · have hs₀ : 0 < s := ha.trans_le hs.1
    have hg : Measurable (fun v : Vec3 => f s (0, v)) := by
      exact hf.meas.comp
        (show Measurable (fun v : Vec3 => (s, ((0 : ℝ), v))) by fun_prop)
    have hd' := hd (fun v => f s (0, v)) u hg hu (hqs hs)
    filter_upwards [hw hs₀.le hs₀, wc_mirror_ae (his hs)] with v hwv hiv
    intro _ hv₀
    have hm₀ : mirrorV v 0 < 0 := by rw [wc_mirror_zero]; linarith
    have hmv := hiv hm₀
    rw [wc_val_mirror] at hmv
    have hdv := (wc_val_mono (ρ := ρ) (θ := θ) hr v
      ((maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux (fun w => f s (0, w)))).trans
        ((hd' v).trans hKu)
    change wcVal r ρ θ v (f s (0, v)) ≤ V
    rw [hwv hv₀, mul_assoc α]
    exact wc_convex hα hmv hdv
  · exact Filter.Eventually.of_forall fun _ h => (hs h).elim

private lemma wc_affine_real {R : ℝ → Prop}
    (h : ∀ᵐ x : ℝ ∂volume, R x) {d : ℝ} (hd : d ≠ 0) (c : ℝ) :
    ∀ᵐ x : ℝ ∂volume, R (d * x + c) := by
  have h₁ : ∀ᵐ x : ℝ ∂volume, R (x + c) :=
    (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae h
  rw [ae_iff] at h₁ ⊢
  have hsub : {x : ℝ | ¬ R (d * x + c)} ⊆
      d⁻¹ • {x : ℝ | ¬ R (x + c)} := by
    intro x hx
    refine ⟨d * x, hx, ?_⟩
    change d⁻¹ * (d * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  refine measure_mono_null hsub ?_
  rw [Measure.addHaar_smul, h₁, mul_zero]

/-- Affine changes of the space coordinate along free paths. -/
private lemma wc_affine {R : Phase → Prop}
    (h : ∀ᵐ z : Phase ∂volume, R z)
    (b c : Vec3 → ℝ) (hb : Measurable b) (hc : Measurable c) :
    ∀ᵐ z : Phase ∂volume, b z.2 ≠ 0 →
      R (b z.2 * z.1 + c z.2, z.2) := by
  let N := toMeasurable (volume : Measure Phase) {z | ¬ R z}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN₀ : volume N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hgood : ∀ᵐ z : Phase ∂volume, z ∉ N := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hN₀
  have hswap : MeasurePreserving (@Prod.swap Vec3 ℝ)
      ((volume : Measure Vec3).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
    Measure.measurePreserving_swap
  have hsec : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ x : ℝ ∂volume, (x, v) ∉ N :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hgood)
  have hmap : Measurable (fun z : Vec3 × ℝ =>
      ((b z.1 * z.2 + c z.1, z.1) : Phase)) := by
    fun_prop
  have hset : MeasurableSet {z : Vec3 × ℝ | b z.1 = 0 ∨
      (b z.1 * z.2 + c z.1, z.1) ∉ N} := by
    rw [Set.ofPred_or]
    exact (measurableSet_eq_fun (hb.comp measurable_fst) measurable_const).union
      (hmap hN).compl
  have hprod : ∀ᵐ z : Vec3 × ℝ ∂(volume : Measure Vec3).prod (volume : Measure ℝ),
      b z.1 = 0 ∨ (b z.1 * z.2 + c z.1, z.1) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hsec] with v hv
    by_cases hzero : b v = 0
    · exact Filter.Eventually.of_forall fun _ => Or.inl hzero
    · filter_upwards [wc_affine_real hv hzero (c v)] with x hx
      exact Or.inr hx
  have hswap' : MeasurePreserving (@Prod.swap ℝ Vec3)
      ((volume : Measure ℝ).prod (volume : Measure Vec3))
      ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  filter_upwards [hswap'.quasiMeasurePreserving.ae hprod] with z hz
  intro hne
  have hout := hz.resolve_left hne
  by_contra hbad
  exact hout (subset_toMeasurable (volume : Measure Phase) {z | ¬ R z} hbad)

/-- Damping over a full flight and the estimate on a shorter flight. -/
private def wcDecay (r ρ θ a t S W c D e : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, ∀ s b : ℝ, a ≤ s → s < b → b ≤ t → b ≤ s + S →
    0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
    (s + S = b →
      wcVal r ρ θ z.2 (f b (z.1 + b * z.2 0, z.2)) ≤
        D + Real.exp (-(c * S)) * W + e) ∧
    wcVal r ρ θ z.2 (f b (z.1 + b * z.2 0, z.2)) ≤
      max D (wcVal r ρ θ z.2 (f s (z.1 + s * z.2 0, z.2))) + e

private lemma wc_incoming {r ρ θ a t S W c D e U : ℝ}
    {f : ℝ → Phase → ℝ}
    (hS : 0 < S) (hU : D + Real.exp (-(c * S)) * W + e ≤ U)
    (h : wcDecay r ρ θ a t S W c D e f) :
    wcIncoming r ρ θ (a + S) t U f := by
  unfold wcDecay at h
  have h' := wc_affine h (fun v => -(v 0)) (fun _ => 0)
    (by fun_prop) measurable_const
  have h'' := Measure.ae_ae_of_ae_prod
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3)) h'
  unfold wcIncoming
  filter_upwards [h''] with b hb
  intro hbt
  filter_upwards [hb] with v hv
  intro hv₀
  have hx : 0 ≤ -(v 0) * b + 0 + (b - S) * v 0 := by
    nlinarith [mul_neg_of_pos_of_neg hS hv₀]
  have hy : -(v 0) * b + 0 + b * v 0 = 0 := by ring
  have H := (hv (by linarith : -(v 0) ≠ 0) (b - S) b
    (by linarith [hbt.1]) (by linarith) hbt.2 (by linarith)
    hx (le_of_eq hy.symm)).1 (by ring)
  change wcVal r ρ θ v (f b (-(v 0) * b + 0 + b * v 0, v)) ≤ _ at H
  rw [hy] at H
  exact H.trans hU

private lemma wc_end {r ρ θ a t b S W c D e V B : ℝ}
    {f : ℝ → Phase → ℝ}
    (hS : 0 < S) (hab : a + 2 * S ≤ b) (hbt : b ≤ t)
    (hfull : D + Real.exp (-(c * S)) * W + e ≤ B)
    (hshort : max D V + e ≤ B)
    (h : wcDecay r ρ θ a t S W c D e f)
    (hw : wcOutgoing r ρ θ (a + S) t V f) :
    wcNorm r ρ θ B f b := by
  unfold wcDecay at h
  unfold wcOutgoing at hw
  have h₁ := wc_affine h (fun _ => 1) (fun v => -(b * v 0))
    measurable_const (by fun_prop)
  have h₂ := wc_affine hw (fun v => -(v 0)⁻¹) (fun _ => b)
    (by fun_prop) measurable_const
  have hmeas : MeasurableSet aboveMirror :=
    measurableSet_lt measurable_const measurable_fst
  apply wc_norm_of_ae
  filter_upwards [ae_restrict_of_ae h₁, ae_restrict_of_ae h₂,
    ae_restrict_mem hmeas] with z hz hwz hx
  change 0 < z.1 at hx
  let x := 1 * z.1 + -(b * z.2 0)
  have hxb : x + b * z.2 0 = z.1 := by unfold x; ring
  have hxb₀ : 0 ≤ x + b * z.2 0 := by rw [hxb]; exact hx.le
  have H := hz (by norm_num : (1 : ℝ) ≠ 0)
  by_cases hs : 0 ≤ x + (b - S) * z.2 0
  · have H₁ := (H (b - S) b (by linarith) (by linarith) hbt
      (by linarith) hs hxb₀).1 (by ring)
    change wcVal r ρ θ z.2 (f b (x + b * z.2 0, z.2)) ≤ _ at H₁
    rw [hxb] at H₁
    exact H₁.trans hfull
  · have hv : (0 : ℝ) < z.2 0 := by
      by_contra! hv
      have hv' := mul_nonpos_of_nonneg_of_nonpos hS.le hv
      apply hs
      nlinarith
    let s := -(z.2 0)⁻¹ * z.1 + b
    have hxs : x + s * z.2 0 = 0 := by
      unfold x s
      have hv' : (z.2 0 : ℝ) ≠ 0 := hv.ne'
      field_simp
      ring
    have hsb : s < b := by
      by_contra! hbs
      have hmul : b * z.2 0 ≤ s * z.2 0 :=
        mul_le_mul_of_nonneg_right hbs hv.le
      linarith
    have hbs : b - S < s := by
      by_contra! hsb'
      have hmul : s * z.2 0 ≤ (b - S) * z.2 0 :=
        mul_le_mul_of_nonneg_right hsb' hv.le
      linarith
    have hs₁ : s ∈ Icc (a + S) t := ⟨by linarith, by linarith⟩
    have Hs : wcVal r ρ θ z.2 (f s (0, z.2)) ≤ V :=
      hwz (neg_ne_zero.mpr (inv_ne_zero hv.ne')) hs₁ hv
    have H₂ := (H s b (by linarith) hsb hbt (by linarith)
      (le_of_eq hxs.symm) hxb₀).2
    change wcVal r ρ θ z.2 (f b (x + b * z.2 0, z.2)) ≤
      max D (wcVal r ρ θ z.2 (f s (x + s * z.2 0, z.2))) + e at H₂
    rw [hxb, hxs] at H₂
    exact H₂.trans ((add_le_add_left (max_le_max le_rfl Hs) e).trans hshort)

private noncomputable def wcPath (z : Phase) (s : ℝ) : Phase :=
  (z.1 + s * z.2 0, z.2)

private noncomputable def wcY (r ρ θ : ℝ) (f : ℝ → Phase → ℝ)
    (z : Phase) (s : ℝ) : ℝ :=
  ang z.2 ^ r * (f s (wcPath z s) - maxwellian ρ 0 θ z.2)

private noncomputable def wcD (r : ℝ) (f : ℝ → Phase → ℝ)
    (z : Phase) (s : ℝ) : ℝ :=
  ang z.2 ^ r * Q (fun w => f s (z.1 + s * z.2 0, w)) z.2

private lemma wc_abs_y (r ρ θ : ℝ) (f : ℝ → Phase → ℝ) (z : Phase) (s : ℝ) :
    |wcY r ρ θ f z s| = wcVal r ρ θ z.2 (f s (z.1 + s * z.2 0, z.2)) := by
  unfold wcY wcPath wcVal
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (ang_pos z.2).le r)]

private lemma wc_path_pos {z : Phase} {s b : ℝ}
    (hz : z.1 ≠ 0)
    (hs : 0 ≤ z.1 + s * z.2 0) (hb : 0 ≤ z.1 + b * z.2 0)
    (u : ℝ) (hu : u ∈ Ioo s b) :
    0 < z.1 + u * z.2 0 := by
  rcases lt_trichotomy (z.2 0 : ℝ) 0 with hv | hv | hv
  · have hmul : b * z.2 0 < u * z.2 0 :=
      mul_lt_mul_of_neg_right hu.2 hv
    linarith
  · rw [hv, mul_zero, add_zero] at hs ⊢
    exact lt_of_le_of_ne hs (Ne.symm hz)
  · have hmul : s * z.2 0 < u * z.2 0 :=
      mul_lt_mul_of_pos_right hu.1 hv
    linarith

private lemma wc_ae_ne_wall : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 := by
  have hset : MeasurableSet {z : Phase | z.1 ≠ 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  change ∀ᵐ z : Phase ∂(volume : Measure ℝ).prod (volume : Measure Vec3), z.1 ≠ 0
  apply (Measure.ae_prod_iff_ae_ae hset).2
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h] with x hx
  exact Filter.Eventually.of_forall fun _ => hx

private lemma wc_mild_y {p α ρ θ : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (r : ℝ) :
    ∀ᵐ z : Phase ∂volume, ∀ s b : ℝ, 0 ≤ s → s < b →
      0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
      IntervalIntegrable (wcD r f z) volume s b ∧
        ∀ u ∈ Icc s b, wcY r ρ θ f z u =
          wcY r ρ θ f z s + ∫ v in s..u, wcD r f z v := by
  filter_upwards [hf.mild, wc_ae_ne_wall] with z hm hz
  intro s b hs hsb hx hy
  have hseg := wc_path_pos hz hx hy
  have hpart : ∀ u ∈ Icc s b,
      0 ≤ z.1 + u * z.2 0 := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      exact hx
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h']
      exact hy
    exact (hseg u ⟨h, h'⟩).le
  constructor
  · have hQ := (hm s hs b (hs.trans hsb.le) hsb.le hseg hx hy).1
    exact hQ.const_mul (ang z.2 ^ r)
  intro u hu
  have hsu : ∀ v ∈ Ioo s u, 0 < z.1 + v * z.2 0 := by
    intro v hv
    exact hseg v ⟨hv.1, hv.2.trans_le hu.2⟩
  have he := (hm s hs u (hs.trans hu.1) hu.1 hsu hx (hpart u hu)).2
  unfold wcY wcPath wcD
  rw [he, intervalIntegral.integral_const_mul]
  ring

private lemma wc_damped_short {y d H : ℝ → ℝ} {s b c k D e : ℝ}
    (hsb : s ≤ b) (hc : 0 < c) (hk : c ≤ k)
    (_hD : 0 ≤ D)
    (hd : IntervalIntegrable d volume s b)
    (he : ∀ u ∈ Icc s b, y u = y s + ∫ v in s..u, d v)
    (hH : IntervalIntegrable H volume s b)
    (hH₀ : ∀ᵐ u ∂volume.restrict (Ioc s b), 0 ≤ H u)
    (hsrc : ∀ᵐ u ∂volume.restrict (Ioc s b),
      |d u + k * y u| ≤ k * D + H u)
    (hint : (∫ v in s..b, H v) ≤ e) :
    |y b| ≤ max D |y s| + e := by
  exact wcn_damped_short hsb hc hk hd he hH hH₀ hsrc hint

private lemma wc_damped_full {y d H : ℝ → ℝ} {s b c k W D e : ℝ}
    (hsb : s ≤ b) (hc : 0 < c) (hk : c ≤ k)
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hy : |y s| ≤ W)
    (hd : IntervalIntegrable d volume s b)
    (he : ∀ u ∈ Icc s b, y u = y s + ∫ v in s..u, d v)
    (hH : IntervalIntegrable H volume s b)
    (hH₀ : ∀ᵐ u ∂volume.restrict (Ioc s b), 0 ≤ H u)
    (hsrc : ∀ᵐ u ∂volume.restrict (Ioc s b),
      |d u + k * y u| ≤ k * D + H u)
    (hint : (∫ v in s..b, H v) ≤ e) :
    |y b| ≤ D + Real.exp (-(c * (b - s))) * W + e := by
  have h₁ := ConvergeAux.damped_path
    (y := y) (D := d) (r := fun _ => k) (H := H)
    hsb hc hW hD hy hd he hH
    (by
      filter_upwards [hH₀, hsrc] with u hu hu'
      exact ⟨hk, hu, hu'⟩)
  linarith

private lemma wc_tail {p q W e : ℝ} (hqp : q < p) (he : 0 < e) :
    ∃ R ≥ (1 : ℝ), ∀ v : Vec3, R < ‖v‖ →
      ∀ (ρ θ y : ℝ), wcVal p ρ θ v y ≤ W → wcVal q ρ θ v y ≤ e := by
  let R := max 1 ((max 0 (W / e)) ^ ((p - q)⁻¹))
  have hpq : 0 < p - q := sub_pos.mpr hqp
  refine ⟨R, le_max_left _ _, ?_⟩
  intro v hv ρ θ y hy
  have hbase : (max 0 (W / e)) ^ ((p - q)⁻¹) ≤ ang v :=
    (le_max_right _ _).trans (hv.le.trans (norm_le_ang v))
  have hpow : W / e ≤ ang v ^ (p - q) := by
    have h₁ := Real.rpow_le_rpow
      (Real.rpow_nonneg (le_max_left (0 : ℝ) (W / e)) ((p - q)⁻¹))
      hbase hpq.le
    rw [← Real.rpow_mul (le_max_left (0 : ℝ) (W / e)),
      inv_mul_cancel₀ hpq.ne', Real.rpow_one] at h₁
    exact (le_max_right _ _).trans h₁
  have hmul := (div_le_iff₀ he).mp hpow
  have heq : wcVal p ρ θ v y = ang v ^ (p - q) * wcVal q ρ θ v y := by
    unfold wcVal
    rw [← mul_assoc, ← Real.rpow_add (ang_pos v), sub_add_cancel]
  rw [heq] at hy
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (ang_pos v) (p - q))).mp
    (hy.trans hmul)

/-- The norm bound extends to the endpoints of almost every interior flight. -/
private lemma wc_path_bound {p α ρ θ a t W : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀)
    (ha : 0 ≤ a) (hW : 0 ≤ W)
    (hbound : ∀ u ∈ Icc a t, wcNorm p ρ θ W f u) :
    ∀ᵐ z : Phase ∂volume, ∀ s b : ℝ, a ≤ s → s < b → b ≤ t →
      0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
      ∀ u ∈ Icc s b, wcVal p ρ θ z.2 (f u (wcPath z u)) ≤ W := by
  have hm : MeasurableSet {q : ℝ × Phase | 0 < q.2.1 → wcVal p ρ θ q.2.2 (f q.1 q.2) ≤ W} := by
    have h1 : MeasurableSet {q : ℝ × Phase | 0 < q.2.1} := measurableSet_lt measurable_const measurable_snd.fst
    have h2 : Measurable fun q : ℝ × Phase => wcVal p ρ θ q.2.2 (f q.1 q.2) :=
      ((wcn_ang_meas.comp measurable_snd.snd).pow_const p).mul
        (continuous_abs.measurable.comp (hf.meas.sub ((wcn_maxwellian_meas ρ θ).comp measurable_snd.snd)))
    exact h1.imp (measurableSet_le h2 measurable_const)
  have hpt : ∀ u ∈ Icc a t, ∀ᵐ z : Phase ∂volume, 0 < z.1 → wcVal p ρ θ z.2 (f u z) ≤ W :=
    fun u hu => norm_ae hW (hbound u hu)
  filter_upwards [wcn_path_lift (P := fun q => 0 < q.2.1 → wcVal p ρ θ q.2.2 (f q.1 q.2) ≤ W) hm hpt, wc_mild_y hf p,
    wc_ae_ne_wall] with z hz hy hz0
  intro s b has hsb hbt hs hb u hu
  obtain ⟨hd, he⟩ := hy s b (ha.trans has) hsb hs hb
  have h := wcn_bound_of_ae hsb hd he (W := W) (by
    filter_upwards [hz] with r hr hrI
    rw [wc_abs_y]
    exact hr ⟨has.trans hrI.1.le, hrI.2.le.trans hbt⟩ (wc_path_pos hz0 hs hb r hrI)) u hu
  rw [wc_abs_y] at h
  exact h

private def wcSource (r ρ θ a t S c D e : ℝ)
    (f : ℝ → Phase → ℝ) (z : Phase) : Prop :=
  ∀ s b : ℝ, a ≤ s → s < b → b ≤ t → b ≤ s + S →
    0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
    ∃ k ≥ c, ∃ H : ℝ → ℝ, IntervalIntegrable H volume s b ∧
      (∀ᵐ u ∂volume.restrict (Ioc s b), 0 ≤ H u) ∧
      (∀ᵐ u ∂volume.restrict (Ioc s b),
        |wcD r f z u + k * wcY r ρ θ f z u| ≤ k * D + H u) ∧
      (∫ u in s..b, H u) ≤ e

private lemma wc_decay_of_source {p r α ρ θ a t S W c D e : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀)
    (ha : 0 ≤ a) (hr : r ≤ p) (hW : 0 ≤ W)
    (hc : 0 < c) (hD : 0 ≤ D)
    (hbound : ∀ u ∈ Icc a t, wcNorm p ρ θ W f u)
    (hsource : ∀ᵐ z : Phase ∂volume,
      (∀ y : ℝ, wcVal p ρ θ z.2 y ≤ W → wcVal r ρ θ z.2 y ≤ e) ∨
        wcSource r ρ θ a t S c D e f z) :
    wcDecay r ρ θ a t S W c D e f := by
  unfold wcDecay
  filter_upwards [wc_path_bound hf ha hW hbound, wc_mild_y hf r, hsource]
    with z hz hm hsrc
  intro s b has hsb hbt hbS hx hy
  have hval := hz s b has hsb hbt hx hy
  have hstart : |wcY r ρ θ f z s| ≤ W := by
    rw [wc_abs_y]
    exact (wc_val_mono hr _ _).trans (hval s ⟨le_rfl, hsb.le⟩)
  rcases hsrc with htail | hsrc
  · have hend := htail _ (hval b ⟨hsb.le, le_rfl⟩)
    change wcVal r ρ θ z.2 (f b (z.1 + b * z.2 0, z.2)) ≤ e at hend
    constructor
    · intro _
      have hnonneg := mul_nonneg (Real.exp_pos (-(c * S))).le hW
      linarith
    · exact hend.trans (le_add_of_nonneg_left (hD.trans (le_max_left _ _)))
  obtain ⟨k, hk, H, hH, hH₀, hsrc', hint⟩ :=
    hsrc s b has hsb hbt hbS hx hy
  obtain ⟨hd, he⟩ := hm s b (ha.trans has) hsb hx hy
  constructor
  · intro hfull
    have h := wc_damped_full hsb.le hc hk hW hD hstart hd he hH hH₀ hsrc' hint
    rw [wc_abs_y, show b - s = S by linarith] at h
    exact h
  · have h := wc_damped_short hsb.le hc hk hD hd he hH hH₀ hsrc' hint
    rw [wc_abs_y, wc_abs_y] at h
    exact h

/-- On a bounded velocity ball the integrated source is small on every interior flight. -/
private lemma wc_low_source {p q ρ θ W : ℝ}
    (hp : 6 < p) (hq : 6 < q) (_hqp : q < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 1 ≤ W) :
    ∃ c > (0 : ℝ), ∀ S ≥ (1 : ℝ), ∀ e > (0 : ℝ), ∀ R ≥ (1 : ℝ),
      ∃ m > (0 : ℝ),
      ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → IsWallSolution p α ρ θ (Ici 0) f f₀ →
        ∀ a t, 0 ≤ a → a + S ≤ t →
          (∀ s ∈ Icc a t, wcNorm p ρ θ W f s) →
          (∀ s ∈ Icc a t, wcMean ρ θ m f s) →
          ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → wcSource q ρ θ a t S c 0 e f z := by
  obtain ⟨c, hc, hν⟩ := wcn_nu_lower hρ hθ
  refine ⟨c, hc, ?_⟩
  intro S hS e he R hR
  obtain ⟨m, hm, H⟩ := wcn_low (q := q) (ρ := ρ) (θ := θ) (W := W) hp (by linarith) hρ hθ (by linarith) hS he hR
  refine ⟨m, hm, ?_⟩
  intro α f f₀ _ hf a t ha _ hbound hmean
  filter_upwards [H α f f₀ hf a t ha hbound hmean] with z hz hzR
  intro s b has hsb hbt hbS hs hb
  obtain ⟨G, hG, hG₀, hsrc, hint⟩ := hz hzR s b has hsb hbt hbS hs hb
  refine ⟨nu (maxwellian ρ 0 θ) z.2, hν z.2, G, hG, hG₀, ?_, hint⟩
  filter_upwards [hsrc] with u hu
  rw [mul_zero, zero_add]
  exact hu

/-- At large velocities the gain is smaller than the equilibrium loss. -/
private lemma wc_high_source {p q ρ θ W ε : ℝ}
    (hp : 6 < p) (hq : 6 < q) (_hqp : q < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 1 ≤ W) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ η ∈ Ioo (0 : ℝ) 1, ∃ ξ > (0 : ℝ),
      ∀ S ≥ (1 : ℝ), ∀ N ≥ ε,
      ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → IsWallSolution p α ρ θ (Ici 0) f f₀ →
        ∀ a t, 0 ≤ a → a + S ≤ t →
          (∀ s ∈ Icc a t, wcNorm p ρ θ W f s) →
          (∀ s ∈ Icc a t, wcNorm p ρ θ N f s) →
          (∀ s ∈ Icc a t, wcNorm q ρ θ ξ f s) →
          ∀ᵐ z : Phase ∂volume,
            wcSource p ρ θ a t S c ((1 - η) * N) 0 f z := by
  obtain ⟨c, hc, hν⟩ := wcn_nu_lower hρ hθ
  obtain ⟨η, hη, ξ, hξ, H⟩ := wcn_high (W := W) hp hq hρ hθ (by linarith) hε
  refine ⟨c, hc, η, hη, ξ, hξ, ?_⟩
  intro S _ N hN α f f₀ _ hf a t ha _ hbound hNbound hqbound
  filter_upwards [H N hN α f f₀ hf a t ha hbound hNbound hqbound] with z hz
  intro s b has _ hbt _ hs hb
  refine ⟨nu (maxwellian ρ 0 θ) z.2, hν z.2, fun _ => 0, intervalIntegrable_const,
    Eventually.of_forall fun _ => le_rfl, ?_, by simp⟩
  filter_upwards [hz s b has hbt hs hb] with u hu
  rw [add_zero]
  exact hu

private lemma wc_low_decay {p q ρ θ W : ℝ}
    (hp : 6 < p) (hq : 6 < q) (hqp : q < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 1 ≤ W) :
    ∃ c > (0 : ℝ), ∀ S ≥ (1 : ℝ), ∀ e > (0 : ℝ), ∃ m > (0 : ℝ),
      ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → IsWallSolution p α ρ θ (Ici 0) f f₀ →
        ∀ a t, 0 ≤ a → a + S ≤ t →
          (∀ s ∈ Icc a t, wcNorm p ρ θ W f s) →
          (∀ s ∈ Icc a t, wcMean ρ θ m f s) →
          wcDecay q ρ θ a t S W c 0 e f := by
  obtain ⟨c, hc, H⟩ := wc_low_source hp hq hqp hρ hθ hW
  refine ⟨c, hc, ?_⟩
  intro S hS e he
  obtain ⟨R, hR, htail⟩ := wc_tail (W := W) hqp he
  obtain ⟨m, hm, Hm⟩ := H S hS e he R hR
  refine ⟨m, hm, ?_⟩
  intro α f f₀ hα hf a t ha hat hbound hmean
  apply wc_decay_of_source hf ha hqp.le (by linarith) hc le_rfl hbound
  filter_upwards [Hm α f f₀ hα hf a t ha hat hbound hmean] with z hz
  rcases le_or_gt ‖z.2‖ R with hv | hv
  · exact Or.inr (hz hv)
  · exact Or.inl (fun y hy => htail z.2 hv ρ θ y hy)

private lemma wc_high_decay {p q ρ θ W ε : ℝ}
    (hp : 6 < p) (hq : 6 < q) (hqp : q < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 1 ≤ W) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ η ∈ Ioo (0 : ℝ) 1, ∃ ξ > (0 : ℝ),
      ∀ S ≥ (1 : ℝ), ∀ N ≥ ε,
      ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → IsWallSolution p α ρ θ (Ici 0) f f₀ →
        ∀ a t, 0 ≤ a → a + S ≤ t →
          (∀ s ∈ Icc a t, wcNorm p ρ θ W f s) →
          (∀ s ∈ Icc a t, wcNorm p ρ θ N f s) →
          (∀ s ∈ Icc a t, wcNorm q ρ θ ξ f s) →
          wcDecay p ρ θ a t S W c ((1 - η) * N) 0 f := by
  obtain ⟨c, hc, η, hη, ξ, hξ, H⟩ :=
    wc_high_source hp hq hqp hρ hθ hW hε
  refine ⟨c, hc, η, hη, ξ, hξ, ?_⟩
  intro S hS N hN α f f₀ hα hf a t ha hat hbound hNbound hqbound
  have hD : 0 ≤ (1 - η) * N :=
    mul_nonneg (sub_nonneg.mpr hη.2.le) (hε.le.trans hN)
  apply wc_decay_of_source hf ha le_rfl (by linarith) hc hD hbound
  filter_upwards [H S hS N hN α f f₀ hα hf a t ha hat hbound hNbound hqbound]
    with z hz
  exact Or.inr hz

private lemma wc_choose_time {c W d : ℝ}
    (hc : 0 < c) (_hW : 0 ≤ W) (hd : 0 < d) :
    ∃ S ≥ (1 : ℝ), ∀ T ≥ S, Real.exp (-(c * T)) * W ≤ d := by
  refine ⟨max 1 (W / d / c), le_max_left _ _, ?_⟩
  intro T hT
  have h₁ : W / d / c ≤ T := (le_max_right _ _).trans hT
  have h₂ : W / d ≤ c * T := by
    have := (div_le_iff₀ hc).mp h₁
    linarith
  have h₃ : W / d ≤ Real.exp (c * T) := by
    linarith [Real.add_one_le_exp (c * T)]
  have h₄ := (div_le_iff₀ hd).mp h₃
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith

private lemma wc_incoming_mono {r ρ θ a b t U V : ℝ}
    {f : ℝ → Phase → ℝ} (h : wcIncoming r ρ θ a t U f)
    (hab : a ≤ b) (hUV : U ≤ V) :
    wcIncoming r ρ θ b t V f := by
  unfold wcIncoming at *
  filter_upwards [h] with s hs
  intro hst
  filter_upwards [hs ⟨hab.trans hst.1, hst.2⟩] with v hv
  intro hv₀
  exact (hv hv₀).trans hUV

private lemma wc_improve {p q ρ θ P h W ε K : ℝ}
    (hp : 6 < p) (hq : 6 < q) (hqp : q < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 ≤ h)
    (hW : 1 ≤ W) (hε : 0 < ε) (hK : 1 ≤ K)
    (hd : wcDiffuse p q ρ θ K)
    (hbound : ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
        ∀ t ≥ 0, wcNorm p ρ θ W f t) :
    ∃ d > (0 : ℝ), ∀ B ≥ ε,
      wcReady p ρ θ P h (wcNorm p ρ θ (B + d)) →
      wcReady p ρ θ P h (wcNorm p ρ θ B) := by
  obtain ⟨c₁, hc₁, H₁⟩ := wc_low_decay hp hq hqp hρ hθ hW
  obtain ⟨c₂, hc₂, η, hη, ξ, hξ, H₂⟩ :=
    wc_high_decay hp hq hqp hρ hθ hW hε
  have hK₀ : 0 < K := by linarith
  have hW₀ : 0 ≤ W := by linarith
  let d := η * ε / 2
  have hd₀ : 0 < d := half_pos (mul_pos hη.1 hε)
  let u := min (ξ / 2) ε / K
  have hu : 0 < u := div_pos (lt_min (half_pos hξ) hε) hK₀
  have hKu : K * u = min (ξ / 2) ε := by
    unfold u
    field_simp
  have hKu₁ : K * u ≤ ξ / 2 := hKu.le.trans (min_le_left _ _)
  have hKu₂ : K * u ≤ ε := hKu.le.trans (min_le_right _ _)
  have hu₁ : u ≤ ξ / 2 := by
    have := mul_le_mul_of_nonneg_right hK hu.le
    linarith
  obtain ⟨S₁, hS₁, htime₁⟩ := wc_choose_time hc₁ hW₀ (half_pos hu)
  obtain ⟨S₂, hS₂, htime₂⟩ := wc_choose_time hc₂ hW₀ hd₀
  let S := max S₁ S₂
  have hS : 1 ≤ S := hS₁.trans (le_max_left _ _)
  have hS₀ : 0 < S := by linarith
  have he₁ : Real.exp (-(c₁ * S)) * W ≤ u / 2 :=
    htime₁ S (le_max_left _ _)
  have he₂ : Real.exp (-(c₂ * S)) * W ≤ d :=
    htime₂ S (le_max_right _ _)
  obtain ⟨m, hm, Hm⟩ := H₁ S hS (u / 2) (half_pos hu)
  have hmean := wc_mean_ready hp hρ hθ hP hh hm
  refine ⟨d, hd₀, ?_⟩
  intro B hB hprev
  have hB₀ : 0 < B := hε.trans_le hB
  have hN : ε ≤ B + d := by linarith
  let D := (1 - η) * (B + d)
  have hD : D + d ≤ B := by
    have hmul := mul_le_mul_of_nonneg_left hN hη.1.le
    unfold D
    unfold d at *
    nlinarith
  have hlong₁ : 0 + Real.exp (-(c₁ * S)) * W + u / 2 ≤ u := by
    linarith
  have hlong₂ : D + Real.exp (-(c₂ * S)) * W + 0 ≤ B := by
    linarith
  apply wc_ready_window (T := 4 * S) (wc_ready_and hmean hprev)
    (by positivity)
  intro α f f₀ hα hf t ht hwin
  have hglobal := hbound α f f₀ hα hf
  have hall : ∀ s ∈ Icc (t - 4 * S) t, wcNorm p ρ θ W f s := by
    intro s hs
    exact hglobal s (by linarith [hs.1])
  have hlow := Hm α f f₀ hα hf.sol (t - 4 * S) t
    (by linarith) (by linarith) hall (fun s hs => (hwin s hs).1)
  have hin₁ := wc_incoming hS₀ hlong₁ hlow
  have hout₁ := wc_outgoing hα hf.sol
    (by linarith : 0 < t - 4 * S + S) hqp.le hu.le hKu₁ hd hin₁
    (wc_incoming_mono hin₁ le_rfl hu₁)
  have hqsmall : ∀ s ∈ Icc (t - 2 * S) t, wcNorm q ρ θ ξ f s := by
    intro s hs
    apply wc_end hS₀ (by linarith [hs.1] : t - 4 * S + 2 * S ≤ s) hs.2
      (hlong₁.trans (by linarith : u ≤ ξ)) _ hlow hout₁
    rw [max_eq_right (half_pos hξ).le]
    linarith
  have hsub : Icc (t - 2 * S) t ⊆ Icc (t - 4 * S) t :=
    Icc_subset_Icc (by linarith) le_rfl
  have hhigh := H₂ S hS (B + d) hN α f f₀ hα hf.sol (t - 2 * S) t
    (by linarith) (by linarith)
    (fun s hs => hall s (hsub hs))
    (fun s hs => (hwin s (hsub hs)).2) hqsmall
  have hin₂ := wc_incoming hS₀ hlong₂ hhigh
  have hin₁' : wcIncoming q ρ θ (t - 2 * S + S) t u f :=
    wc_incoming_mono hin₁ (by linarith) le_rfl
  have hout₂ := wc_outgoing hα hf.sol
    (by linarith : 0 < t - 2 * S + S) (le_refl p) hu.le
    (hKu₂.trans hB) hd hin₁' hin₂
  apply wc_end hS₀ (by linarith : t - 2 * S + 2 * S ≤ t) le_rfl
    hlong₂ _ hhigh hout₂
  rw [max_eq_right (by linarith : D ≤ B), add_zero]

private lemma wc_iterate {p ρ θ P h W ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hbound : ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
        ∀ t ≥ 0, wcNorm p ρ θ W f t)
    (hstep : ∀ B ≥ ε,
      wcReady p ρ θ P h (wcNorm p ρ θ (B + d)) →
      wcReady p ρ θ P h (wcNorm p ρ θ B)) :
    wcReady p ρ θ P h (wcNorm p ρ θ ε) := by
  have H : ∀ n : ℕ, ∀ B ≥ ε, W ≤ B + (n : ℝ) * d →
      wcReady p ρ θ P h (wcNorm p ρ θ B) := by
    intro n
    induction n with
    | zero =>
      intro B hB hWB
      simp only [Nat.cast_zero, zero_mul, add_zero] at hWB
      refine ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro α f f₀ hα hf t ht _
      exact wc_norm_mono (hbound α f f₀ hα hf t (by linarith)) hWB
    | succ n ih =>
      intro B hB hWB
      apply hstep B hB
      apply ih (B + d) (by linarith)
      rw [Nat.cast_succ, add_mul, one_mul] at hWB
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (W / d)
  have hn' := (div_lt_iff₀ hd).mp hn
  exact H n ε le_rfl (by linarith)

theorem wall_close {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {P h ε : ℝ} (hP : 0 < P) (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ t ≥ Λ, wallProd f (t - Λ) t ≤ ENNReal.ofReal δ → mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ε := by
  let q := (6 + p) / 2
  have hq : 6 < q := by unfold q; linarith
  have hqp : q < p := by unfold q; linarith
  obtain ⟨A, hA, K, hK, hM, hd⟩ := wc_equilibrium hp hq hqp hρ hθ
  obtain ⟨W, hW, hbound⟩ := wc_uniform (P := P) hp hρ hθ hh hA hM
  obtain ⟨d, hd₀, hstep⟩ :=
    wc_improve hp hq hqp hρ hθ hP hh hW hε hK hd hbound
  exact wc_iterate hε hd₀ hbound hstep

end DiffusionWaves
