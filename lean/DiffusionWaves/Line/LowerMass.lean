-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.Shift

public import DiffusionWaves.Line.Bound

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.TestBalance

public import DiffusionWaves.Line.LowerClass

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma lm_restrict {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    IsSolution 1 p 0 (Icc 0 T) f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t ht.1
  bounded := fun t ht => hf.bounded t ht.1
  init := hf.init
  mild := by
    filter_upwards [hf.mild] with z hz
    exact fun t ht => hz t ht.1

private lemma lm_initial_entropy {f : ℝ → Phase → ℝ} {f₀ M : Phase → ℝ}
    (hi : f 0 =ᵐ[volume] f₀) :
    relEnt (f 0) M = relEnt f₀ M := by
  unfold relEnt
  apply lintegral_congr_ae
  filter_upwards [hi] with z hz
  rw [hz]

private lemma lm_gas_meas (ρ θ : ℝ) (U : Vec3) :
    Measurable (eqGas ρ U θ) := by
  unfold eqGas maxwellian
  fun_prop

private lemma lm_gas_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (v : Vec3) :
    0 < maxwellian ρ 0 θ v := by
  unfold maxwellian
  positivity

private lemma lm_gas_even (ρ θ : ℝ) (v : Vec3) :
    maxwellian ρ 0 θ (-v) = maxwellian ρ 0 θ v := by
  simp [maxwellian]

private lemma lm_integral_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {S : α → β}
    (hS : MeasurePreserving S μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    (∫ x, g (S x) ∂μ) = ∫ y, g y ∂ν := by
  have hg' : Integrable g (Measure.map S μ) := by
    rw [hS.map_eq]
    exact hg
  rw [← integral_map hS.measurable.aemeasurable hg'.aestronglyMeasurable, hS.map_eq]

private lemma lm_integrable_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {S : α → β}
    (hS : MeasurePreserving S μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun x => g (S x)) μ := by
  have hg' : Integrable g (Measure.map S μ) := by
    rw [hS.map_eq]
    exact hg
  first
  | exact (hS.integrable_comp hg.aestronglyMeasurable).mpr hg
  | exact (integrable_map_measure hg'.aestronglyMeasurable
      hS.measurable.aemeasurable).mp hg'
  | exact hg'.comp_measurable hS.measurable

private lemma lm_uniform (H : CitedInputs) {p ρ θ : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f (f 0))
    (he : relEnt (f 0) (eqGas ρ 0 θ) < ⊤) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  let h := (relEnt (f 0) (eqGas ρ 0 θ)).toReal
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have he' : relEnt (f 0) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    simp [h, ENNReal.ofReal_toReal he.ne]
  obtain ⟨C, _, D, _, hC⟩ := theorem_2_2 H hp hρ hθ hh
  obtain ⟨W₀, hW₀⟩ := hf.bounded 0 (by simp)
  have hfin : phaseNorm p (f 0) < ⊤ :=
    lt_of_le_of_lt (hW₀ 0 ⟨le_rfl, le_rfl⟩) ENNReal.ofReal_lt_top
  let B := ENNReal.ofReal C * max 1 (phaseNorm p (f 0))
  have hB : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact (max_lt (by simp) hfin).ne
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
  rw [ENNReal.ofReal_toReal hB]
  exact (hC f (f 0) hf he').1 t ht

private lemma lm_entropy_bound {p ρ θ T : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f (f 0))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    relEnt (f s) (eqGas ρ 0 θ) ≤ relEnt (f 0) (eqGas ρ 0 θ) := by
  exact le_trans (le_add_right le_rfl)
    (entropy_line hp hρ hθ hf (a := 0) le_rfl hs.1 hs.2)

/- The square of the difference of the square roots is controlled by entropy. -/

private lemma lm_hellinger {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ relDensity a b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [relDensity, Real.sq_sqrt hb.le]
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hsb hsa)) ha.le
  have hx : a * (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
    rw [← mul_div_assoc, div_eq_iff hsa.ne']
    nlinarith only [congrArg (fun x : ℝ => x * Real.sqrt b) (Real.sq_sqrt ha.le)]
  rw [mul_sub, mul_one, hx, Real.log_div hsb.ne' hsa.ne',
    Real.log_sqrt ha.le, Real.log_sqrt hb.le] at h
  unfold relDensity
  rw [Real.log_div ha.ne' hb.ne']
  nlinarith only [h, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

private lemma lm_rel_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ relDensity a b :=
  (sq_nonneg _).trans (lm_hellinger ha hb)

/- Reflection in velocity removes the equilibrium flux. -/

private lemma lm_diff_sq {a b c B : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (haB : a ≤ B) (hcB : c ≤ B) :
    (a - c) ^ 2 ≤ 8 * B * (relDensity a b + relDensity c b) := by
  have h₁ := lm_hellinger ha hb
  have h₂ := lm_hellinger hc hb
  have h₃ : (Real.sqrt a - Real.sqrt c) ^ 2 ≤
      2 * (relDensity a b + relDensity c b) := by
    nlinarith only [h₁, h₂, sq_nonneg (Real.sqrt a + Real.sqrt c - 2 * Real.sqrt b)]
  have h₄ : (Real.sqrt a + Real.sqrt c) ^ 2 ≤ 4 * B := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hc, haB, hcB,
      sq_nonneg (Real.sqrt a - Real.sqrt c)]
  have h₅ : a - c = (Real.sqrt a - Real.sqrt c) * (Real.sqrt a + Real.sqrt c) := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hc]
  calc
    (a - c) ^ 2 =
        (Real.sqrt a - Real.sqrt c) ^ 2 * (Real.sqrt a + Real.sqrt c) ^ 2 := by
          rw [h₅, mul_pow]
    _ ≤ 2 * (relDensity a b + relDensity c b) * (4 * B) :=
      mul_le_mul h₃ h₄ (sq_nonneg _) ((sq_nonneg _).trans h₃)
    _ = _ := by ring

private lemma lm_young {a b c B D v L : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (haB : a ≤ B) (hcB : c ≤ B) (hD : v ^ 2 * B ≤ D) (hL : 0 < L) :
    |v * (a - c)| ≤ L * (relDensity a b + relDensity c b) + 2 * D / L := by
  let E := relDensity a b + relDensity c b
  have hE : 0 ≤ E := add_nonneg (lm_rel_nonneg ha hb) (lm_rel_nonneg hc hb)
  have hB : 0 ≤ B := ha.trans haB
  have hD₀ : 0 ≤ D := (mul_nonneg (sq_nonneg _) hB).trans hD
  have hsq := lm_diff_sq ha hb hc haB hcB
  have hx : (v * (a - c)) ^ 2 ≤ 8 * D * E := by
    calc
      (v * (a - c)) ^ 2 = v ^ 2 * (a - c) ^ 2 := by ring
      _ ≤ v ^ 2 * (8 * B * E) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 8 * (v ^ 2 * B) * E := by ring
      _ ≤ 8 * D * E := by gcongr
  have hy : (L * |v * (a - c)|) ^ 2 ≤ (L ^ 2 * E + 2 * D) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg L),
      sq_nonneg (L ^ 2 * E - 2 * D)]
  have hz : L * |v * (a - c)| ≤ L ^ 2 * E + 2 * D := by
    have hn : 0 ≤ L ^ 2 * E + 2 * D := by positivity
    nlinarith only [hy, hn, mul_nonneg hL.le (abs_nonneg (v * (a - c)))]
  change |v * (a - c)| ≤ L * E + 2 * D / L
  rw [add_comm (L * E), ← sub_le_iff_le_add, le_div_iff₀ hL]
  nlinarith only [hz]

private noncomputable def lmWeight (p : ℝ) (v : Vec3) : ℝ :=
  ang v ^ (-(p - 3))

private lemma lm_weight_nonneg (p : ℝ) (v : Vec3) : 0 ≤ lmWeight p v :=
  Real.rpow_nonneg (ang_pos v).le _

private lemma lm_weight_integrable {p : ℝ} (hp : 6 < p) :
    Integrable (lmWeight p) volume := by
  have hmeas : Measurable (lmWeight p) := by
    unfold lmWeight
    exact measurable_ang.pow measurable_const
  have hfin : (∫⁻ v : Vec3, ENNReal.ofReal (lmWeight p v)) < ⊤ := by
    by_contra h
    have ht : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) = ⊤ :=
      top_unique (le_of_not_gt h)
    have hc := MassCoordAux.collC_lt_top (W := 1) hp
    unfold MassCoordAux.collC at hc
    rw [ht] at hc
    norm_num [ENNReal.mul_top] at hc
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (lm_weight_nonneg p _)] using hfin

private lemma lm_decay {p W : ℝ} (hW : 0 ≤ W) {g : Vec3 → ℝ}
    (hg : VelAdm p W g) :
    ∀ᵐ v : Vec3 ∂volume, g v ≤ W * ang v ^ (-p) := by
  have hsup : ∀ᵐ v : Vec3 ∂volume,
      ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g := by
    unfold weightedSupENNVel
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [hsup] with v hv
  have hv' := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
  rw [abs_of_nonneg (hg.nonneg v)] at hv'
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p), mul_comm]
  exact hv'

private lemma lm_weight_bound {p W : ℝ} (hW : 0 ≤ W) (v : Vec3) :
    v 0 ^ 2 * (W * ang v ^ (-p)) ≤ W * lmWeight p v := by
  have ha : 1 ≤ ang v := by
    nlinarith [ang_sq v, ang_pos v, sq_nonneg ‖v‖]
  have hv : v 0 ^ 2 ≤ ang v ^ 2 := by
    have h := MassCoordAux.abs_v0_le v
    nlinarith [sq_abs (v 0), abs_nonneg (v 0), ang_pos v]
  have hv' : v 0 ^ 2 ≤ ang v ^ 3 := by
    nlinarith only [hv, mul_le_mul_of_nonneg_left ha (sq_nonneg (ang v))]
  have hw : lmWeight p v = ang v ^ 3 * ang v ^ (-p) := by
    unfold lmWeight
    rw [show -(p - 3) = ((3 : ℕ) : ℝ) + -p by norm_num <;> ring,
      Real.rpow_add (ang_pos v), Real.rpow_natCast]
  rw [hw]
  calc
    _ ≤ ang v ^ 3 * (W * ang v ^ (-p)) :=
      mul_le_mul_of_nonneg_right hv'
        (mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))
    _ = _ := by ring

private lemma lm_neg_mp :
    MeasurePreserving (fun v : Vec3 => -v) volume volume := by
  first
  | exact Measure.measurePreserving_neg volume
  | exact measurePreserving_neg volume
  | exact (LinearIsometryEquiv.neg ℝ (E := Vec3)).measurePreserving

private lemma lm_ang_neg (v : Vec3) : ang (-v) = ang v := by
  have h₁ := ang_sq (-v)
  rw [norm_neg] at h₁
  nlinarith [ang_sq v, ang_pos v, ang_pos (-v)]

set_option maxHeartbeats 800000 in
private lemma lm_flux_slice {p ρ θ W L : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) (hL : 0 < L)
    {g : Vec3 → ℝ} (hg : VelAdm p W g)
    (he : Integrable (fun v => relDensity (g v) (maxwellian ρ 0 θ v)) volume) :
    |massFlux g| ≤ L * (∫ v, relDensity (g v) (maxwellian ρ 0 θ v)) +
      W / L * (∫ v, lmWeight p v) := by
  let F : Vec3 → ℝ := fun v => v 0 * g v
  let E : Vec3 → ℝ := fun v => relDensity (g v) (maxwellian ρ 0 θ v)
  have hF : Integrable F volume := (MassCoordAux.velAdm_moments hp hW hg).2.1
  have hE : Integrable E volume := he
  have hFn : Integrable (fun v : Vec3 => F (-v)) volume :=
    lm_integrable_mp lm_neg_mp hF
  have hEn : Integrable (fun v : Vec3 => E (-v)) volume :=
    lm_integrable_mp lm_neg_mp hE
  have hI := lm_weight_integrable hp
  have hLE : Integrable (fun v : Vec3 => L * (E v + E (-v))) volume :=
    (hE.add hEn).const_mul L
  have hmajor : Integrable (fun v : Vec3 =>
      L * (E v + E (-v)) + (2 * W / L) * lmWeight p v) volume :=
    hLE.add (hI.const_mul (2 * W / L))
  have hdec := lm_decay hW hg
  have hdecn := lm_neg_mp.quasiMeasurePreserving.ae hdec
  have hpt : ∀ᵐ v : Vec3 ∂volume,
      ‖F v + F (-v)‖ ≤ L * (E v + E (-v)) + (2 * W / L) * lmWeight p v := by
    filter_upwards [hdec, hdecn] with v hv hvn
    change g (-v) ≤ W * ang (-v) ^ (-p) at hvn
    rw [lm_ang_neg] at hvn
    have hy := lm_young (hg.nonneg v) (lm_gas_pos hρ hθ v) (hg.nonneg (-v))
      hv hvn (lm_weight_bound (p := p) hW v) hL
    have hneg : (-v) 0 = -(v 0) := by simp
    simp only [F, E, Real.norm_eq_abs, hneg, lm_gas_even]
    rw [show v 0 * g v + -(v 0) * g (-v) = v 0 * (g v - g (-v)) by ring,
      show 2 * W / L * lmWeight p v = 2 * (W * lmWeight p v) / L by ring]
    exact hy
  have hbound := norm_integral_le_of_norm_le hmajor hpt
  have hFn' : (∫ v : Vec3, F (-v)) = ∫ v, F v := lm_integral_mp lm_neg_mp hF
  have hEn' : (∫ v : Vec3, E (-v)) = ∫ v, E v := lm_integral_mp lm_neg_mp hE
  rw [integral_add hF hFn, hFn', Real.norm_eq_abs, ← two_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    integral_add hLE (hI.const_mul (2 * W / L)),
    integral_const_mul, integral_add hE hEn, hEn', integral_const_mul] at hbound
  change |∫ v, F v| ≤ L * (∫ v, E v) + W / L * (∫ v, lmWeight p v)
  simp only [div_eq_mul_inv] at hbound ⊢
  linarith only [hbound]

private lemma lm_entropy_integrable {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {g : Phase → ℝ} (hg : Measurable g) (hg₀ : ∀ z, 0 ≤ g z)
    (he : relEnt g (eqGas ρ 0 θ) < ⊤) :
    Integrable (fun z => relDensity (g z) (eqGas ρ 0 θ z)) volume ∧
      (∫ z, relDensity (g z) (eqGas ρ 0 θ z)) =
        (relEnt g (eqGas ρ 0 θ)).toReal := by
  let E : Phase → ℝ := fun z => relDensity (g z) (eqGas ρ 0 θ z)
  have hE₀ : ∀ z, 0 ≤ E z :=
    fun z => lm_rel_nonneg (hg₀ z) (lm_gas_pos hρ hθ z.2)
  have hEm : Measurable E := by
    have hM := lm_gas_meas ρ θ 0
    unfold E relDensity
    fun_prop
  have hEi : Integrable E volume := by
    refine ⟨hEm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ z, ‖E z‖ₑ) = relEnt g (eqGas ρ 0 θ) := by
      unfold relEnt
      apply lintegral_congr
      intro z
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hE₀ z)]
    rw [heq]
    exact he
  refine ⟨hEi, ?_⟩
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hE₀)
    hEm.aestronglyMeasurable

/- A bound on a compact interval, with an integrable error on the whole line. -/

private lemma lm_dom {F E : ℝ → ℝ} {S B : ℝ}
    (hS : 0 ≤ S) (hE : Integrable E volume) (hE₀ : ∀ x, 0 ≤ E x)
    (hout : ∀ x, S < |x| → F x = 0)
    (hb : ∀ᵐ x : ℝ ∂volume, |F x| ≤ E x + B) :
    |∫ x, F x| ≤ (∫ x, E x) + 2 * S * B := by
  let J := Icc (-S) S
  have hJ : MeasurableSet J := measurableSet_Icc
  have hconst : IntegrableOn (fun _ : ℝ => B) J volume := by
    apply integrableOn_const
    · simp [J]
    · change ‖B‖ₑ ≠ ⊤
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_ne_top
  have hi : Integrable (J.indicator (fun _ : ℝ => B)) volume :=
    hconst.integrable_indicator hJ
  have hpt : ∀ᵐ x : ℝ ∂volume, ‖F x‖ ≤ E x + J.indicator (fun _ => B) x := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem hxJ]
      exact hx
    · have hx' : S < |x| := lt_of_not_ge (fun h => hxJ (abs_le.mp h))
      rw [indicator_of_notMem hxJ, hout x hx', abs_zero, add_zero]
      exact hE₀ x
  have hsum : Integrable (fun x => E x + J.indicator (fun _ => B) x) volume :=
    hE.add hi
  have h := norm_integral_le_of_norm_le hsum hpt
  rw [Real.norm_eq_abs, integral_add hE hi, integral_indicator hJ, setIntegral_const,
    smul_eq_mul] at h
  have hvol : volume.real J = 2 * S := by
    rw [Measure.real, show J = Icc (-S) S from rfl, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol] at h
  exact h

private lemma lm_bump :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ ψ 0 = 1 ∧ (∀ x, |ψ x| ≤ 1) ∧
      (∀ x, 2 < |x| → ψ x = 0) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ x, |deriv ψ x| ≤ D := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hzero : ∀ x : ℝ, 2 < |x| → b x = 0 := by
    intro x hx
    apply b.zero_of_le_dist
    simpa [b, Real.dist_eq] using hx.le
  have hder : ∀ x : ℝ, 2 < |x| → deriv (b : ℝ → ℝ) x = 0 := by
    intro x hx
    have he : (b : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)]
        with y hy
      exact hzero y hy
    rw [he.deriv_eq]
    simp
  have hd : Continuous (deriv (b : ℝ → ℝ)) := hb.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨b, hb, ?_, ?_, hzero, |D| + 1, by positivity, ?_⟩
  · apply b.one_of_mem_closedBall
    simp [b]
  · intro x
    rw [abs_of_nonneg (show 0 ≤ b x from b.nonneg)]
    apply b.le_one
  · intro x
    by_cases hx : |x| ≤ 2
    · have h := hD x (abs_le.mp hx)
      rw [Real.norm_eq_abs] at h
      linarith [le_abs_self D]
    · rw [hder x (lt_of_not_ge hx), abs_zero]
      positivity

private noncomputable def lmCut (ψ : ℝ → ℝ) (R x : ℝ) : ℝ := ψ (x / R)

private lemma lm_cut_out {ψ : ℝ → ℝ} (hz : ∀ x, 2 < |x| → ψ x = 0)
    {R : ℝ} (hR : 0 < R) (x : ℝ) (hx : 2 * R < |x|) :
    lmCut ψ R x = 0 := by
  apply hz
  rw [abs_div, abs_of_pos hR]
  exact (lt_div_iff₀ hR).mpr hx

private lemma lm_cut_deriv_out {ψ : ℝ → ℝ} (hz : ∀ x, 2 < |x| → ψ x = 0)
    {R : ℝ} (hR : 0 < R) (x : ℝ) (hx : 2 * R < |x|) :
    deriv (lmCut ψ R) x = 0 := by
  have he : lmCut ψ R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)]
      with y hy
    exact lm_cut_out hz hR y hy
  rw [he.deriv_eq]
  simp

private lemma lm_cut_smooth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (R : ℝ) : ContDiff ℝ 1 (lmCut ψ R) := by
  unfold lmCut
  exact hψ.comp (contDiff_id.div_const R)

private lemma lm_cut_compact {ψ : ℝ → ℝ} (hz : ∀ x, 2 < |x| → ψ x = 0)
    {R : ℝ} (hR : 0 < R) : HasCompactSupport (lmCut ψ R) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
  intro x hx
  exact lm_cut_out hz hR x (lt_of_not_ge fun h => hx (abs_le.mp h))

private lemma lm_cut_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {D : ℝ} (hD : ∀ x, |deriv ψ x| ≤ D)
    {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |deriv (lmCut ψ R) x| ≤ D / R := by
  have h₁ := (hψ.differentiable one_ne_zero (x / R)).hasDerivAt
  have h₂ := (hasDerivAt_id' x).div_const R
  have h₃ : HasDerivAt (lmCut ψ R) (deriv ψ (x / R) * (1 / R)) x :=
    h₁.comp x h₂
  rw [h₃.deriv, abs_mul, abs_div, abs_one, abs_of_pos hR]
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right (hD (x / R)) (inv_nonneg.mpr hR.le)

private noncomputable def lmMass (φ : ℝ → ℝ) (g : Phase → ℝ) : ℝ :=
  ∫ z : Phase, φ z.1 * g z

private lemma lm_cut_integrable {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∀ x, |φ x| ≤ 1) {g : Phase → ℝ} (hg : Integrable g volume) :
    Integrable (fun z : Phase => φ z.1 * g z) volume := by
  apply hg.norm.mono' ((hφ.comp measurable_fst).aestronglyMeasurable.mul
    hg.aestronglyMeasurable)
  filter_upwards with z
  change ‖φ z.1 * g z‖ ≤ ‖g z‖
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb z.1)

private lemma lm_mass_limit {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ₀ : ψ 0 = 1) (hb : ∀ x, |ψ x| ≤ 1)
    {g : Phase → ℝ} (hg : Integrable g volume) :
    Tendsto (fun R : ℝ => lmMass (lmCut ψ R) g) atTop (𝓝 (∫ z, g z)) := by
  unfold lmMass
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
  · exact Eventually.of_forall fun R =>
      (lm_cut_integrable (lm_cut_smooth hψ R).continuous.measurable
        (fun x => hb (x / R)) hg).aestronglyMeasurable
  · refine Eventually.of_forall fun R => Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb (z.1 / R))
  · exact hg.norm
  · refine Eventually.of_forall fun z => ?_
    have hx : Tendsto (fun R : ℝ => z.1 / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := (hψ.continuous.continuousAt.tendsto.comp hx).mul
      (tendsto_const_nhds (x := g z))
    simpa [Function.comp_def, lmCut, hψ₀] using h

private lemma lm_mom_scale (p : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    (MassCoordAux.momC p N : ℝ) = N * (MassCoordAux.momC p 1 : ℝ) := by
  change (∫ v : Vec3, |N| * ang v ^ (-(p - 1))) =
    N * (∫ v : Vec3, |(1 : ℝ)| * ang v ^ (-(p - 1)))
  simp only [abs_of_nonneg hN, abs_one, one_mul, integral_const_mul]

private lemma lm_mass_upper {p N R : ℝ} (hp : 6 < p) (hN : 0 ≤ N) (hR : 0 < R)
    {ψ : ℝ → ℝ} (hb : ∀ x, |ψ x| ≤ 1) (hz : ∀ x, 2 < |x| → ψ x = 0)
    {g : Phase → ℝ} (hgm : Measurable g)
    (hgi : Integrable (fun z : Phase => lmCut ψ R z.1 * g z) volume)
    (hgn : phaseNorm p g ≤ ENNReal.ofReal N) :
    |lmMass (lmCut ψ R) g| ≤ 4 * R * (N * (MassCoordAux.momC p 1 : ℝ)) := by
  have hga : phaseNorm p (fun z => |g z|) ≤ ENNReal.ofReal N := by
    simpa [phaseNorm] using hgn
  have hs := MassCoordAux.velAdm_slice hgm.abs hga (fun z => abs_nonneg (g z))
  let F : ℝ → ℝ := fun x => ∫ v : Vec3, lmCut ψ R x * g (x, v)
  have hout : ∀ x, 2 * R < |x| → F x = 0 := by
    intro x hx
    simp [F, lm_cut_out hz hR x hx]
  have hpt : ∀ᵐ x : ℝ ∂volume,
      |F x| ≤ (fun _ : ℝ => (0 : ℝ)) x + (MassCoordAux.momC p N : ℝ) := by
    filter_upwards [hs] with x hx
    have hm := (MassCoordAux.velAdm_moments hp hN hx).2.2.1
    have hm' : (∫ v : Vec3, ‖g (x, v)‖) ≤ (MassCoordAux.momC p N : ℝ) := by
      simpa [Real.norm_eq_abs] using hm
    dsimp [F]
    rw [zero_add, integral_const_mul, abs_mul]
    calc
      _ ≤ |∫ v : Vec3, g (x, v)| :=
        mul_le_of_le_one_left (abs_nonneg _) (hb (x / R))
      _ ≤ (∫ v : Vec3, ‖g (x, v)‖) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ _ := hm'
  have h := lm_dom (F := F) (E := fun _ : ℝ => (0 : ℝ))
    (S := 2 * R) (B := (MassCoordAux.momC p N : ℝ))
    (by positivity) (integrable_zero ℝ ℝ volume) (fun _ => le_rfl) hout hpt
  have hprod : Integrable (fun z : ℝ × Vec3 => lmCut ψ R z.1 * g z)
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) := hgi
  have heq : lmMass (lmCut ψ R) g = ∫ x, F x := by
    exact integral_prod _ hprod
  rw [heq]
  simp only [integral_zero, zero_add, lm_mom_scale p hN] at h
  convert h using 1
  ring

private lemma lm_mass_integrable {p W T : ℝ} {f : ℝ → Phase → ℝ}
    (h : MassCoordAux.Bdd p W 0 T f (f 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hb : ∀ x, |φ x| ≤ 1) {M : Phase → ℝ}
    (hi : Integrable (fun z => f 0 z - M z) volume)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Integrable (fun z : Phase => φ z.1 * (f s z - M z)) volume := by
  have h₀ := (h.integral_test hφ hφs (s := 0) ⟨le_rfl, h.hab⟩).1
  have ht := (h.integral_test hφ hφs hs).1
  have hd := lm_cut_integrable hφ.continuous.measurable hb hi
  apply (ht.sub (h₀.sub hd)).congr
  filter_upwards with z
  dsimp
  ring

private lemma lm_mass_balance {p W T : ℝ} {f : ℝ → Phase → ℝ}
    (h : MassCoordAux.Bdd p W 0 T f (f 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hb : ∀ x, |φ x| ≤ 1) {M : Phase → ℝ}
    (hi : Integrable (fun z => f 0 z - M z) volume) :
    lmMass φ (fun z => f T z - M z) - lmMass φ (fun z => f 0 z - M z) =
      ∫ s in Ioc 0 T, ∫ x, deriv φ x * MassCoordAux.flux f s x := by
  have h₀ := h.integral_test hφ hφs (s := 0) ⟨le_rfl, h.hab⟩
  have ht := h.integral_test hφ hφs (s := T) ⟨h.hab, le_rfl⟩
  have hd := lm_cut_integrable hφ.continuous.measurable hb hi
  have hM : Integrable (fun z : Phase => φ z.1 * M z) volume := by
    apply (h₀.1.sub hd).congr
    filter_upwards with z
    dsimp
    ring
  have heq (s : ℝ) (hs : s ∈ Icc 0 T) :
      lmMass φ (fun z => f s z - M z) =
        (∫ x, φ x * MassCoordAux.rho f s x) - ∫ z : Phase, φ z.1 * M z := by
    have hs' := h.integral_test hφ hφs hs
    unfold lmMass
    simp only [mul_sub]
    rw [integral_sub hs'.1 hM, hs'.2]
  rw [heq T ⟨h.hab, le_rfl⟩, heq 0 ⟨le_rfl, h.hab⟩, sub_sub_sub_cancel_right,
    h.weak hφ hφs (t := T) ⟨h.hab, le_rfl⟩]
  have hfi := h.flux_integrable hφ hφs (t := T) ⟨h.hab, le_rfl⟩
  calc
    _ = ∫ x, ∫ s in Ioc 0 T, deriv φ x * MassCoordAux.flux f s x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [intervalIntegral.integral_of_le h.hab, integral_const_mul]
    _ = ∫ q : ℝ × ℝ, deriv φ q.2 * MassCoordAux.flux f q.1 q.2
        ∂((volume.restrict (Ioc 0 T)).prod volume) :=
      (integral_prod_symm _ hfi).symm
    _ = _ := integral_prod _ hfi

set_option maxHeartbeats 800000 in
private lemma lm_flux_space {p ρ θ W L D A : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    (hL : 0 < L) (hD : 0 < D)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hz : ∀ x, 2 < |x| → ψ x = 0)
    (hd : ∀ x, |deriv ψ x| ≤ D)
    {g : Phase → ℝ} (hgm : Measurable g) (hg₀ : ∀ z, 0 ≤ g z)
    (hgn : phaseNorm p g ≤ ENNReal.ofReal W)
    (he : relEnt g (eqGas ρ 0 θ) < ⊤)
    (heA : (relEnt g (eqGas ρ 0 θ)).toReal ≤ A) :
    |∫ x, deriv (lmCut ψ (L ^ 2)) x * massFlux (fun v => g (x, v))| ≤
      D * (A + 4 * W * (∫ v, lmWeight p v)) / L := by
  let E : Phase → ℝ := fun z => relDensity (g z) (eqGas ρ 0 θ z)
  let e : ℝ → ℝ := fun x => ∫ v : Vec3, E (x, v)
  let I := ∫ v, lmWeight p v
  let F : ℝ → ℝ := fun x =>
    deriv (lmCut ψ (L ^ 2)) x * massFlux (fun v => g (x, v))
  obtain ⟨hEi, hEeq⟩ := lm_entropy_integrable hρ hθ hgm hg₀ he
  have hEp : Integrable E ((volume : Measure ℝ).prod (volume : Measure Vec3)) := hEi
  have hei : Integrable e volume := by
    first
    | exact hEp.integral_prod_left
    | exact hEp.integral_prod_right
  have hes : ∀ᵐ x : ℝ ∂volume, Integrable (fun v : Vec3 => E (x, v)) volume := by
    first
    | exact hEp.prod_right_ae
    | exact hEp.prod_left_ae
  have he₀ : ∀ x, 0 ≤ e x := by
    intro x
    apply integral_nonneg
    intro v
    exact lm_rel_nonneg (hg₀ (x, v)) (lm_gas_pos hρ hθ v)
  have heint : (∫ x, e x) ≤ A := by
    calc
      (∫ x, e x) = ∫ z : Phase, E z := (integral_prod _ hEp).symm
      _ = _ := hEeq
      _ ≤ _ := heA
  have hR : 0 < L ^ 2 := sq_pos_of_pos hL
  have hI : 0 ≤ I := integral_nonneg (lm_weight_nonneg p)
  have hs := MassCoordAux.velAdm_slice hgm hgn hg₀
  have hout : ∀ x, 2 * L ^ 2 < |x| → F x = 0 := by
    intro x hx
    simp [F, lm_cut_deriv_out hz hR x hx]
  have hpt : ∀ᵐ x : ℝ ∂volume,
      |F x| ≤ D / L ^ 2 * (L * e x) + D / L ^ 2 * (W / L * I) := by
    filter_upwards [hs, hes] with x hx hxe
    have hf := lm_flux_slice hp hρ hθ hW hL hx hxe
    dsimp only [F]
    rw [abs_mul, ← mul_add]
    exact mul_le_mul (lm_cut_deriv hψ hd hR x) hf (abs_nonneg _) (by positivity)
  have h := lm_dom (F := F) (E := fun x => D / L ^ 2 * (L * e x))
    (S := 2 * L ^ 2) (B := D / L ^ 2 * (W / L * I))
    (by positivity) ((hei.const_mul L).const_mul (D / L ^ 2))
    (fun x => mul_nonneg (by positivity) (mul_nonneg hL.le (he₀ x))) hout hpt
  rw [integral_const_mul, integral_const_mul] at h
  change |∫ x, F x| ≤ D * (A + 4 * W * I) / L
  calc
    _ ≤ _ := h
    _ ≤ D / L ^ 2 * (L * A) + 2 * (2 * L ^ 2) * (D / L ^ 2 * (W / L * I)) := by
      gcongr
    _ = _ := by
      field_simp
      ring

private lemma lm_time_bound {G : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hG : ∀ s ∈ Ioc 0 T, |G s| ≤ C) :
    |∫ s in Ioc 0 T, G s| ≤ T * C := by
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc 0 T) volume := by
    apply integrableOn_const
    · simp
    · change ‖C‖ₑ ≠ ⊤
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖G s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hG s hs
  have h := norm_integral_le_of_norm_le hi hpt
  rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT] at h
  exact h

private lemma lm_mass_change {p ρ θ W L D T : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    (hL : 0 < L) (hD : 0 < D) (hT : 0 ≤ T)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : ∀ x, |ψ x| ≤ 1)
    (hz : ∀ x, 2 < |x| → ψ x = 0) (hd : ∀ x, |deriv ψ x| ≤ D)
    {f : ℝ → Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f (f 0))
    (hbd : ∀ s ≥ 0, phaseNorm p (f s) ≤ ENNReal.ofReal W)
    (he : relEnt (f 0) (eqGas ρ 0 θ) < ⊤)
    (hi : Integrable (fun z => f 0 z - eqGas ρ 0 θ z) volume) :
    |lmMass (lmCut ψ (L ^ 2)) (fun z => f T z - eqGas ρ 0 θ z) -
      lmMass (lmCut ψ (L ^ 2)) (fun z => f 0 z - eqGas ρ 0 θ z)| ≤
      T * (D * ((relEnt (f 0) (eqGas ρ 0 θ)).toReal +
        4 * W * (∫ v, lmWeight p v)) / L) := by
  have hf' : IsSolution 1 p 0 (Icc 0 T) f (f 0) := lm_restrict hf
  have h : MassCoordAux.Bdd p W 0 T f (f 0) :=
    ⟨hp, hW, hT, hf', fun s hs => hbd s hs.1⟩
  have hR := sq_pos_of_pos hL
  rw [lm_mass_balance h (lm_cut_smooth hψ _) (lm_cut_compact hz hR)
    (fun x => hb (x / L ^ 2)) hi]
  apply lm_time_bound hT
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
  have hse := lm_entropy_bound hp hρ hθ hf' hs'
  exact lm_flux_space hp hρ hθ hW hL hD hψ hz hd
    (MassCoordAux.measurable_time hf.meas s) (hf.nonneg s hs.1.le)
    (hbd s hs.1.le) (hse.trans_lt he) (ENNReal.toReal_mono he.ne hse)

private lemma lm_mass_triangle {m a b : ℝ}
    (ha : |a - m| < |m| / 4) (hb : |b - a| ≤ |m| / 4) :
    |m| / 2 ≤ |b| := by
  have h₁ : |m| ≤ |m - a| + |a| := by
    simpa using abs_add_le (m - a) a
  have h₂ : |a| ≤ |a - b| + |b| := by
    simpa using abs_add_le (a - b) b
  rw [abs_sub_comm m a] at h₁
  rw [abs_sub_comm a b] at h₂
  linarith

private lemma lm_choose_scale {m A : ℝ} (hm : 0 < |m|) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → t * (A / (K * t)) ≤ |m| / 4 := by
  let K := 4 * (A + 1) / |m|
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun t ht => ?_⟩
  have heq : t * (A / (K * t)) = A / K := by
    field_simp
  rw [heq, div_le_iff₀ hK]
  have hmul : |m| / 4 * K = A + 1 := by
    unfold K
    field_simp
  rw [hmul]
  linarith

private lemma lm_choose_norm {m K P : ℝ} (hm : 0 < |m|) (hK : 0 < K)
    (hP : 0 ≤ P) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t →
      4 * (K * t) ^ 2 * (c * t ^ (-2 : ℝ) * P) < |m| / 2 := by
  let c := |m| / (8 * K ^ 2 * (P + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, fun t ht => ?_⟩
  have heq : 4 * (K * t) ^ 2 * (c * t ^ (-2 : ℝ) * P) =
      4 * K ^ 2 * c * P := by
    rw [Real.rpow_neg ht.le, Real.rpow_two]
    field_simp
    <;> ring
  have hc' : 8 * K ^ 2 * c * (P + 1) = |m| := by
    unfold c
    field_simp
    <;> ring
  rw [heq]
  nlinarith only [hc', mul_pos (sq_pos_of_pos hK) hc]

private lemma lm_large_radius {K : ℝ} (hK : 0 < K) (R₀ : ℝ) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ R₀ ≤ (K * t) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((|R₀| + 1) / K)] with t ht ht'
  have h := (div_le_iff₀ hK).mp ht'
  have h₁ : 1 ≤ K * t := by linarith [abs_nonneg R₀]
  have h₂ : R₀ ≤ K * t := by linarith [le_abs_self R₀]
  exact ⟨by linarith, by nlinarith⟩

set_option maxHeartbeats 1000000 in
private lemma lm_centered (H : CitedInputs) {p ρ θ : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f (f 0))
    (he : relEnt (f 0) (eqGas ρ 0 θ) < ⊤)
    (hi : Integrable (fun z => f 0 z - eqGas ρ 0 θ z) volume)
    (hm : ∫ z, (f 0 z - eqGas ρ 0 θ z) ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop,
      ENNReal.ofReal (c * t ^ (-2 : ℝ)) ≤
        phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) := by
  obtain ⟨W, hW, hbd⟩ := lm_uniform H hp hρ hθ hf he
  obtain ⟨ψ, hψ, hψ₀, hb, hz, D, hD, hd⟩ := lm_bump
  let m := ∫ z, (f 0 z - eqGas ρ 0 θ z)
  let A := D * ((relEnt (f 0) (eqGas ρ 0 θ)).toReal +
    4 * W * (∫ v, lmWeight p v))
  let P := (MassCoordAux.momC p 1 : ℝ)
  have hm' : 0 < |m| := abs_pos.mpr hm
  have hI : 0 ≤ ∫ v, lmWeight p v := integral_nonneg (lm_weight_nonneg p)
  have hA : 0 ≤ A := by unfold A; positivity
  have hP : 0 ≤ P := (MassCoordAux.momC p 1).property
  obtain ⟨K, hK, hscale⟩ := lm_choose_scale hm' hA
  obtain ⟨c, hc, hsmall⟩ := lm_choose_norm hm' hK hP
  have hlim : Tendsto (fun R : ℝ =>
      lmMass (lmCut ψ R) (fun z => f 0 z - eqGas ρ 0 θ z)) atTop (𝓝 m) :=
    lm_mass_limit hψ hψ₀ hb hi
  have hev : ∀ᶠ R : ℝ in atTop,
      |lmMass (lmCut ψ R) (fun z => f 0 z - eqGas ρ 0 θ z) - m| < |m| / 4 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp hlim (|m| / 4) (by positivity))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
  refine ⟨c, hc, ?_⟩
  filter_upwards [lm_large_radius hK R₀] with t ht
  have ht₀ := ht.1
  have hL : 0 < K * t := mul_pos hK ht₀
  have hR : 0 < (K * t) ^ 2 := sq_pos_of_pos hL
  have hchange := lm_mass_change hp hρ hθ hW hL hD ht₀.le
    hψ hb hz hd hf hbd he hi
  have hchange' :
      |lmMass (lmCut ψ ((K * t) ^ 2)) (fun z => f t z - eqGas ρ 0 θ z) -
        lmMass (lmCut ψ ((K * t) ^ 2)) (fun z => f 0 z - eqGas ρ 0 θ z)| ≤
          |m| / 4 :=
    hchange.trans (hscale t ht₀)
  have hlower := lm_mass_triangle (hR₀ _ ht.2) hchange'
  by_contra hnot
  have hnorm : phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤
      ENNReal.ofReal (c * t ^ (-2 : ℝ)) := (lt_of_not_ge hnot).le
  have hsol : IsSolution 1 p 0 (Icc 0 t) f (f 0) := lm_restrict hf
  have hB : MassCoordAux.Bdd p W 0 t f (f 0) :=
    ⟨hp, hW, ht₀.le, hsol, fun s hs => hbd s hs.1⟩
  have hgi := lm_mass_integrable hB (lm_cut_smooth hψ _) (lm_cut_compact hz hR)
    (fun x => hb (x / (K * t) ^ 2)) hi (s := t) ⟨ht₀.le, le_rfl⟩
  have hgm : Measurable (fun z => f t z - eqGas ρ 0 θ z) :=
    (MassCoordAux.measurable_time hf.meas t).sub (lm_gas_meas ρ θ 0)
  have hupper := lm_mass_upper hp (by positivity : 0 ≤ c * t ^ (-2 : ℝ))
    hR hb hz hgm hgi hnorm
  exact (not_lt_of_ge (hlower.trans hupper)) (hsmall t ht₀)

private lemma lm_transfer {p ρ θ : ℝ} {U : Vec3}
    (hp : 0 ≤ p) {f : ℝ → Phase → ℝ}
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, ENNReal.ofReal (c * t ^ (-2 : ℝ)) ≤
      phaseNorm p (fun z : Phase =>
        f t (z.1 + (t - 0) * U 0, z.2 + U) - eqGas ρ 0 θ z)) :
    ∃ c' > (0 : ℝ), ∀ᶠ t in atTop,
      ENNReal.ofReal (c' * t ^ (-2 : ℝ)) ≤
        phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
  let D := (Real.sqrt 2 * ang U) ^ p
  have hD : 0 < D :=
    Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (ang_pos U)) p
  refine ⟨D⁻¹ * c, by positivity, ?_⟩
  filter_upwards [h] with t ht
  have hs := phaseNorm_shift_le hp (fun z => f t z - eqGas ρ U θ z)
    ((t - 0) * U 0) U
  simp only [eqGas, maxwellian_shift] at hs
  have ht' : ENNReal.ofReal (c * t ^ (-2 : ℝ)) ≤
      ENNReal.ofReal D * phaseNorm p (fun z => f t z - eqGas ρ U θ z) :=
    ht.trans hs
  calc
    ENNReal.ofReal (D⁻¹ * c * t ^ (-2 : ℝ)) =
        ENNReal.ofReal D⁻¹ * ENNReal.ofReal (c * t ^ (-2 : ℝ)) := by
      rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
    _ ≤ ENNReal.ofReal D⁻¹ *
        (ENNReal.ofReal D * phaseNorm p (fun z => f t z - eqGas ρ U θ z)) :=
      mul_le_mul_of_nonneg_left ht' bot_le
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le),
        inv_mul_cancel₀ hD.ne', ENNReal.ofReal_one, one_mul]

/-- **Proposition 4.1, (ii):** if the disturbance has a mass different from zero, the convergence is not faster than `t⁻²`. -/
theorem lower_rate_mass (H : CitedInputs) {p ρ θ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (he : relEnt f₀ (eqGas ρ U θ) < ⊤)
    (hi : Integrable (fun z => f₀ z - eqGas ρ U θ z) volume) (hm : ∫ z, (f₀ z - eqGas ρ U θ z) ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop, ENNReal.ofReal (c * t ^ (-2 : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
  have hp₀ : 0 ≤ p := by linarith
  have hf' : IsSolution 1 p 0 (Ici 0) f (f 0) := { hf with init := EventuallyEq.rfl }
  have he' : relEnt (f 0) (eqGas ρ U θ) < ⊤ := by
    rw [lm_initial_entropy hf.init]
    exact he
  let F : Phase → ℝ := fun z => f 0 z - eqGas ρ U θ z
  have hF : F =ᵐ[volume] fun z => f₀ z - eqGas ρ U θ z := by
    filter_upwards [hf.init] with z hz
    simp only [F, hz]
  have hFi : Integrable F volume := hi.congr hF.symm
  have hFm : (∫ z, F z) ≠ 0 := by
    rw [integral_congr_ae hF]
    exact hm
  let g : ℝ → Phase → ℝ := fun t z => f t (z.1 + (t - 0) * U 0, z.2 + U)
  have hg : IsSolution 1 p 0 (Ici 0) g (g 0) := by
    simpa [g] using solution_shift hp₀ hf' U
  have hge : relEnt (g 0) (eqGas ρ 0 θ) < ⊤ := by
    have hshift := relEnt_shift (f 0) (eqGas ρ U θ)
      (MassCoordAux.measurable_time hf.meas 0) (lm_gas_meas ρ θ U) 0 U
    simp only [eqGas, maxwellian_shift, add_zero] at hshift
    change relEnt (g 0) (fun z : Phase => maxwellian ρ 0 θ z.2) < ⊤
    simpa only [g, sub_self, zero_mul, add_zero] using
      (hshift.trans_lt he')
  let S : Phase → Phase := fun z => (z.1 + 0, z.2 + U)
  have hS : MeasurePreserving S volume volume := shift_mp 0 U
  have hG : (fun z => g 0 z - eqGas ρ 0 θ z) = fun z => F (S z) := by
    funext z
    simp [g, F, S, eqGas, maxwellian_shift]
  have hgi : Integrable (fun z => g 0 z - eqGas ρ 0 θ z) volume := by
    rw [hG]
    exact lm_integrable_mp hS hFi
  have hgm : (∫ z, (g 0 z - eqGas ρ 0 θ z)) ≠ 0 := by
    rw [hG, lm_integral_mp hS hFi]
    exact hFm
  obtain ⟨c, hc, hrate⟩ := lm_centered H hp hρ hθ hg hge hgi hgm
  exact lm_transfer (U := U) (f := f) hp₀ hc hrate

end DiffusionWaves
