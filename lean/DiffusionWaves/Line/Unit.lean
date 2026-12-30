-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.LinStability

import all GasFollowsEuler.Steps.Uniqueness

import all GasFollowsEuler.Steps.LinStability

import all GasFollowsEuler.Steps.LinStabilityAux

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 2000000

/-! ### Bounds for the equilibrium -/

private lemma unit_max_bound {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ B ≥ (1 : ℝ), ∀ v : Vec3, ang v ^ p * maxwellian ρ 0 θ v ≤ B := by
  let c := ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  let r := (2 * θ)⁻¹
  have hc : 0 < c := by
    unfold c
    positivity
  have hr : 0 < r := by
    unfold r
    positivity
  obtain ⟨C, _, hC⟩ := gaussian_weighted_bound (p := p) (by linarith) hc hr
  refine ⟨max 1 C, le_max_left _ _, fun v => ?_⟩
  have he : maxwellian ρ 0 θ v = c * Real.exp (-r * ‖v‖ ^ 2) := by
    unfold maxwellian c r
    rw [sub_zero]
    congr 2 <;> ring
  rw [he]
  exact (hC v).trans (le_max_right _ _)

private lemma unit_integral_pos {g : Vec3 → ℝ} (hg : Continuous g)
    (hn : ∀ w, 0 ≤ g w) (hi : Integrable g) {w : Vec3} (hw : 0 < g w) :
    0 < ∫ v, g v := by
  have hzero : Continuous (fun _ : Vec3 => (0 : ℝ)) := continuous_const
  have ho : IsOpen (Function.support g) := (isClosed_eq hg hzero).isOpen_compl
  exact (integral_pos_iff_support_of_nonneg hn hi).2
    (ho.measure_pos volume ⟨w, hw.ne'⟩)

private lemma unit_norm_triangle (v w : Vec3) :
    ‖v‖ + ‖w‖ ≤ ‖v - w‖ + ‖-v - w‖ := by
  have h₁ := norm_sub_le (v - w) (-v - w)
  have h₂ := norm_add_le (v - w) (-v - w)
  have e₁ : v - w - (-v - w) = (2 : ℝ) • v := by
    rw [two_smul]
    abel
  have e₂ : v - w + (-v - w) = -((2 : ℝ) • w) := by
    rw [two_smul]
    abel
  rw [e₁, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₁
  rw [e₂, norm_neg, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₂
  linarith

private lemma unit_nu_lower {p B : ℝ} (hp : 6 < p) {M : Vec3 → ℝ}
    (hm : Continuous M) (hn : ∀ v, 0 < M v) (he : ∀ v, M (-v) = M v)
    (hb : ∀ v, ang v ^ p * M v ≤ B) :
    ∃ ν > (0 : ℝ), ∀ v : Vec3, ν * ang v ≤ nu M v / 2 := by
  have hnn : ∀ v, 0 ≤ M v := fun v => (hn v).le
  have hd : ∀ᵐ w : Vec3, M w ≤ B * ang w ^ (-p) :=
    Eventually.of_forall fun w => GasFollowsEuler.unweight (hb w)
  have hi := linS_int_ang hp hm.measurable hnn hd
  have hM : Integrable M := by
    refine hi.mono' hm.measurable.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]
    exact le_mul_of_one_le_left (hnn w) (one_le_ang w)
  have hν := linS_int_nu hp hm.measurable hnn hd
  have hR : Integrable (fun w => ‖w‖ * M w) := by
    simpa only [zero_sub, norm_neg] using hν 0
  have hmass : 0 < ∫ w, M w :=
    unit_integral_pos hm hnn hM (hn 0)
  have hmom : 0 < ∫ w, ‖w‖ * M w := by
    apply unit_integral_pos (g := fun w => ‖w‖ * M w)
      (continuous_id.norm.mul hm)
      (fun w => mul_nonneg (norm_nonneg _) (hnn w)) hR (w := stdBasis 0)
    change 0 < ‖stdBasis 0‖ * M (stdBasis 0)
    rw [stdBasis_norm, one_mul]
    exact hn _
  let m := min (∫ w, M w) (∫ w, ‖w‖ * M w)
  have hmpos : 0 < m := lt_min hmass hmom
  refine ⟨m / 4, by positivity, fun v => ?_⟩
  have hsym : nu M (-v) = nu M v := by
    unfold nu
    calc
      _ = ∫ w : Vec3, ‖-v - -w‖ * M (-w) :=
        (integral_neg_eq_self (fun w : Vec3 => ‖-v - w‖ * M w) volume).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with w
        rw [he, neg_sub_neg, norm_sub_rev]
  have hsum :
      ‖v‖ * (∫ w, M w) + (∫ w, ‖w‖ * M w) ≤ nu M v + nu M (-v) := by
    unfold nu
    rw [← integral_const_mul, ← integral_add (hM.const_mul ‖v‖) hR,
      ← integral_add (hν v) (hν (-v))]
    apply integral_mono ((hM.const_mul ‖v‖).add hR) ((hν v).add (hν (-v)))
    intro w
    change ‖v‖ * M w + ‖w‖ * M w ≤ ‖v - w‖ * M w + ‖-v - w‖ * M w
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (unit_norm_triangle v w) (hnn w)
  rw [hsym] at hsum
  have hav : ang v ≤ ‖v‖ + 1 := by
    nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  have h₁ : m ≤ ∫ w, M w := min_le_left _ _
  have h₂ : m ≤ ∫ w, ‖w‖ * M w := min_le_right _ _
  have h₃ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg v)
  have h₄ := mul_le_mul_of_nonneg_left hav hmpos.le
  linarith

/-! ### Polarization at the midpoint of two distributions -/

private lemma unit_abs_meas {α : Type*} [MeasurableSpace α] {F : α → ℝ}
    (hF : Measurable F) : Measurable (fun x => |F x|) := by
  simp only [← Real.norm_eq_abs]
  exact hF.norm

private noncomputable def unitKernel (F G : Vec3 → ℝ) (v : Vec3)
    (q : Vec3 × Sphere2) : ℝ :=
  ‖v - q.1‖ * (F (vPost v q.1 q.2.1) * G (wPost v q.1 q.2.1))

private lemma unit_kernel_integrable (H : CitedInputs) {p W : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W) {F G : Vec3 → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hnF : ∀ w, 0 ≤ F w) (hnG : ∀ w, 0 ≤ G w)
    (hbF : ∀ᵐ w : Vec3, F w ≤ W * ang w ^ (-p))
    (hbG : ∀ᵐ w : Vec3, G w ≤ W * ang w ^ (-p)) (v : Vec3) :
    Integrable (unitKernel F G v) (volume.prod sphereProb) := by
  have hi := GasFollowsEuler.linS_kernel_int H hp hW hF hG hnF hnG hbF hbG v
  refine hi.congr ?_
  filter_upwards with q
  rcases q with ⟨w, σ⟩
  simp only [core_kernel, unitKernel, Function.uncurry] <;> ring

private lemma unit_gain_integral {F G : Vec3 → ℝ} {v : Vec3}
    (hi : Integrable (unitKernel F G v) (volume.prod sphereProb)) :
    Qplus F G v = ∫ q, unitKernel F G v q ∂(volume.prod sphereProb) := by
  exact (integral_prod _ hi).symm

private lemma unit_nu_avg {p W : ℝ} (hp : 6 < p) {F M : Vec3 → ℝ}
    (hF : Measurable F) (hM : Measurable M)
    (hnF : ∀ w, 0 ≤ F w) (hnM : ∀ w, 0 ≤ M w)
    (hbF : ∀ᵐ w : Vec3, F w ≤ W * ang w ^ (-p))
    (hbM : ∀ᵐ w : Vec3, M w ≤ W * ang w ^ (-p)) (v : Vec3) :
    nu (fun w => (|F w| + M w) / 2) v = (nu F v + nu M v) / 2 := by
  have hiF := linS_int_nu hp hF hnF hbF v
  have hiM := linS_int_nu hp hM hnM hbM v
  unfold nu
  rw [← integral_add hiF hiM, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  rw [abs_of_nonneg (hnF w)]
  ring

private lemma unit_polarization (H : CitedInputs) {p W : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W) {F M : Vec3 → ℝ}
    (hF : Measurable F) (hM : Measurable M)
    (hnF : ∀ w, 0 ≤ F w) (hnM : ∀ w, 0 ≤ M w)
    (hbF : ∀ᵐ w : Vec3, F w ≤ W * ang w ^ (-p))
    (hbM : ∀ᵐ w : Vec3, M w ≤ W * ang w ^ (-p))
    (hQ : ∀ v, Q M v = 0) (v : Vec3) :
    Q F v = 2 * Qbilin (fun w => (|F w| + M w) / 2) (fun w => F w - M w) v := by
  let G : Vec3 → ℝ := fun w => (|F w| + M w) / 2
  let D : Vec3 → ℝ := fun w => F w - M w
  have habs : ∀ w, |F w| = F w := fun w => abs_of_nonneg (hnF w)
  have hG : Measurable G := ((unit_abs_meas hF).add hM).div_const 2
  have hnG : ∀ w, 0 ≤ G w := by
    intro w
    exact div_nonneg (add_nonneg (abs_nonneg _) (hnM w)) (by norm_num)
  have hbG : ∀ᵐ w : Vec3, G w ≤ W * ang w ^ (-p) := by
    filter_upwards [hbF, hbM] with w hw hw'
    dsimp only [G]
    rw [habs]
    linarith
  have hFF := unit_kernel_integrable H hp hW hF hF hnF hnF hbF hbF v
  have hMM := unit_kernel_integrable H hp hW hM hM hnM hnM hbM hbM v
  have hGF := unit_kernel_integrable H hp hW hG hF hnG hnF hbG hbF v
  have hGM := unit_kernel_integrable H hp hW hG hM hnG hnM hbG hbM v
  have hFG := unit_kernel_integrable H hp hW hF hG hnF hnG hbF hbG v
  have hMG := unit_kernel_integrable H hp hW hM hG hnM hnG hbM hbG v
  have hGD : Integrable (unitKernel G D v) (volume.prod sphereProb) := by
    refine (hGF.sub hGM).congr ?_
    filter_upwards with q
    simp only [Pi.sub_apply, unitKernel, D]
    ring
  have hDG : Integrable (unitKernel D G v) (volume.prod sphereProb) := by
    refine (hFG.sub hMG).congr ?_
    filter_upwards with q
    simp only [Pi.sub_apply, unitKernel, D]
    ring
  have hplus : Qplus G D v + Qplus D G v = Qplus F F v - Qplus M M v := by
    rw [unit_gain_integral hGD, unit_gain_integral hDG,
      unit_gain_integral hFF, unit_gain_integral hMM,
      ← integral_add hGD hDG, ← integral_sub hFF hMM]
    apply integral_congr_ae
    filter_upwards with q
    simp only [unitKernel, G, D, habs]
    ring
  have hνG : nu G v = (nu F v + nu M v) / 2 :=
    unit_nu_avg hp hF hM hnF hnM hbF hbM v
  have hνD : nu D v = nu F v - nu M v := by
    unfold nu
    rw [← integral_sub (linS_int_nu hp hF hnF hbF v) (linS_int_nu hp hM hnM hbM v)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [D, mul_sub]
  have he := hQ v
  unfold Q at he
  change Q F v = 2 * Qbilin G D v
  unfold Q Qbilin
  rw [hplus, hνD, hνG]
  simp only [G, D, habs]
  linarith only [he]

/-! ### The equation for the difference along free paths -/

private noncomputable def unitAvg (M : Vec3 → ℝ) (f : ℝ → Phase → ℝ)
    (s : ℝ) (z : Phase) : ℝ := (|f s z| + M z.2) / 2

private noncomputable def unitDiff (M : Vec3 → ℝ) (f : ℝ → Phase → ℝ)
    (s : ℝ) (z : Phase) : ℝ := f s z - M z.2

private lemma unit_slice_meas {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (s x : ℝ) :
    Measurable (fun w : Vec3 => f s (x, w)) := by
  exact hf.comp (show Measurable (fun w : Vec3 => (s, x, w)) by fun_prop)

private lemma unit_slice_bound {p W : ℝ} (hW : 0 ≤ W) {F : Phase → ℝ}
    (hb : phaseNorm p F ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ, ∀ᵐ w : Vec3, F (x, w) ≤ W * ang w ^ (-p) := by
  have h := (GasFollowsEuler.phaseNorm_iff hW F).1 hb
  apply GasFollowsEuler.ae_slices
    (P := fun z => F z ≤ W * ang z.2 ^ (-p))
  filter_upwards [h] with z hz
  exact (le_abs_self _).trans (GasFollowsEuler.unweight hz)

private lemma unit_solves_linear (H : CitedInputs) {p W a b : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W) {M : Vec3 → ℝ}
    (hM : Measurable M) (hnM : ∀ w, 0 ≤ M w)
    (hbM : ∀ v, ang v ^ p * M v ≤ W) (hQ : ∀ v, Q M v = 0)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a b) f f₀)
    (hb : ∀ s ∈ Icc a b, phaseNorm p (f s) ≤ ENNReal.ofReal W) :
    SolvesLinear a b (unitAvg M f) (unitDiff M f) (fun _ _ => 0) := by
  let G := unitAvg M f
  let g := unitDiff M f
  let q : ℝ → Phase → ℝ := fun _ _ => 0
  have hm : Measurable (fun y : ℝ × Phase => M y.2.2) :=
    hM.comp measurable_snd.snd
  have mG : Measurable (Function.uncurry G) :=
    ((unit_abs_meas hf.meas).add hm).div_const 2
  have mg : Measurable (Function.uncurry g) := hf.meas.sub hm
  have mq : Measurable (Function.uncurry q) := measurable_const
  let P : ℝ × Phase → Prop := fun y =>
    Q (fun w => f y.1 (y.2.1, w)) y.2.2 = GasFollowsEuler.pathR G g q y
  have hP : MeasurableSet {y | P y} :=
    measurableSet_eq_fun (GasFollowsEuler.uniq_measurable_Q hf.meas)
      (GasFollowsEuler.pathR_meas mG mg mq)
  have hMb : ∀ᵐ w : Vec3, M w ≤ W * ang w ^ (-p) :=
    Eventually.of_forall fun w => GasFollowsEuler.unweight (hbM w)
  have hpoint : ∀ s ∈ Icc a b, ∀ᵐ z : Phase, P (s, z) := by
    intro s hs
    have hslice := unit_slice_bound hW (hb s hs)
    have hx := GasFollowsEuler.ae_of_slices
      (P := fun x => ∀ᵐ w : Vec3, f s (x, w) ≤ W * ang w ^ (-p)) hslice
    filter_upwards [hx] with z hz
    simp only [P, GasFollowsEuler.pathR, q, add_zero]
    exact unit_polarization H hp hW (unit_slice_meas hf.meas s z.1) hM
      (fun w => hf.nonneg s hs (z.1, w)) hnM hz hMb hQ z.2
  have hpath := GasFollowsEuler.ae_path (a := a) (P := P) hP hpoint
  filter_upwards [hf.mild, hpath] with z hz hzp
  intro t ht
  let D : ℝ → ℝ := fun s => Q (fun w => f s (z.1 + (s - a) * z.2 0, w)) z.2
  let R : ℝ → ℝ := fun s =>
    GasFollowsEuler.pathR G g q (s, GasFollowsEuler.shiftP (s - a) z)
  have hsub : Ioc a t ⊆ Icc a b := fun _ hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  have heq : D =ᵐ[volume.restrict (Ioc a t)] R :=
    ae_restrict_of_ae_restrict_of_subset hsub hzp
  obtain ⟨hi, he⟩ := hz t ht
  change IntervalIntegrable D volume a t at hi
  change f t (z.1 + (t - a) * z.2 0, z.2) =
    f a z + (1 : ℝ)⁻¹ * ∫ s in a..t, D s at he
  change IntervalIntegrable R volume a t ∧
    f t (z.1 + (t - a) * z.2 0, z.2) - M z.2 =
      f a z - M z.2 + ∫ s in a..t, R s
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
    exact (show Integrable D (volume.restrict (Ioc a t)) from hi).congr heq
  · rw [he, inv_one, one_mul, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, integral_congr_ae heq]
    ring

/-! ### Stability on an interval with a uniform bound -/

private lemma unit_avg_nu {p W ν a b : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {M : Vec3 → ℝ} (hM : Measurable M) (hnM : ∀ w, 0 ≤ M w)
    (hbM : ∀ v, ang v ^ p * M v ≤ W)
    (hν : ∀ v, ν * ang v ≤ nu M v / 2)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a b) f f₀)
    (hb : ∀ s ∈ Icc a b, phaseNorm p (f s) ≤ ENNReal.ofReal W) :
    ∀ s ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v,
      ν * ang v ≤ nu (fun w => unitAvg M f s (x, w)) v := by
  have hMb : ∀ᵐ w : Vec3, M w ≤ W * ang w ^ (-p) :=
    Eventually.of_forall fun w => GasFollowsEuler.unweight (hbM w)
  intro s hs
  filter_upwards [unit_slice_bound hW (hb s hs)] with x hx
  intro v
  have hn : ∀ w, 0 ≤ f s (x, w) := fun w => hf.nonneg s hs _
  have hνF : 0 ≤ nu (fun w => f s (x, w)) v := by
    exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hn w)
  change ν * ang v ≤ nu (fun w => (|f s (x, w)| + M w) / 2) v
  rw [unit_nu_avg hp (unit_slice_meas hf.meas s x) hM hn hnM hx hMb v]
  linarith [hν v]

private lemma unit_pair_bounds {p W : ℝ} (hW : 0 ≤ W)
    {M : Vec3 → ℝ} (hnM : ∀ w, 0 ≤ M w)
    (hbM : ∀ v, ang v ^ p * M v ≤ W)
    {f : ℝ → Phase → ℝ} {s : ℝ}
    (hb : phaseNorm p (f s) ≤ ENNReal.ofReal W) :
    phaseNorm p (unitAvg M f s) ≤ ENNReal.ofReal W ∧
    phaseNorm p (unitDiff M f s) ≤ ENNReal.ofReal (2 * W) := by
  have hpnt := (GasFollowsEuler.phaseNorm_iff hW (f s)).1 hb
  constructor
  · apply (GasFollowsEuler.phaseNorm_iff hW _).2
    filter_upwards [hpnt] with z hz
    have hn : 0 ≤ unitAvg M f s z :=
      div_nonneg (add_nonneg (abs_nonneg _) (hnM _)) (by norm_num)
    rw [abs_of_nonneg hn]
    unfold unitAvg
    linarith [hbM z.2]
  · apply (GasFollowsEuler.phaseNorm_iff (by linarith : 0 ≤ 2 * W) _).2
    filter_upwards [hpnt] with z hz
    have hpos : 0 ≤ ang z.2 ^ p := (Real.rpow_pos_of_pos (ang_pos _) _).le
    have htri := abs_sub (f s z) (M z.2)
    rw [abs_of_nonneg (hnM _)] at htri
    unfold unitDiff
    exact (mul_le_mul_of_nonneg_left htri hpos).trans (by
      rw [mul_add]
      linarith [hbM z.2])

private lemma unit_linear_bound (H : CitedInputs) {p W ν : ℝ}
    (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν)
    {M : Vec3 → ℝ} (hM : Measurable M) (hnM : ∀ w, 0 ≤ M w)
    (hbM : ∀ v, ang v ^ p * M v ≤ W)
    (hl : ∀ v, ν * ang v ≤ nu M v / 2) (hQ : ∀ v, Q M v = 0) :
    ∃ K ≥ (1 : ℝ), ∀ (a b : ℝ), a ≤ b → b ≤ a + 1 →
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p a (Icc a b) f f₀ →
      (∀ s ∈ Icc a b, phaseNorm p (f s) ≤ ENNReal.ofReal W) →
      ∀ A : ℝ, 0 ≤ A → phaseNorm p (unitDiff M f a) ≤ ENNReal.ofReal A →
      ∀ t ∈ Icc a b, phaseNorm p (unitDiff M f t) ≤ ENNReal.ofReal (K * A) := by
  obtain ⟨ℓ, hℓ, C, hC, hlin⟩ := linear_stability hp hW hν H
  have hC0 : 0 ≤ C := by linarith
  have he : 1 ≤ Real.exp C := Real.one_le_exp_iff.2 hC0
  refine ⟨C * Real.exp C, one_le_mul_of_one_le_of_one_le hC he, ?_⟩
  intro a b hab hb f f₀ hf hfb A hA hinit t ht
  let G := unitAvg M f
  let g := unitDiff M f
  let q : ℝ → Phase → ℝ := fun _ _ => 0
  have hm : Measurable (fun y : ℝ × Phase => M y.2.2) :=
    hM.comp measurable_snd.snd
  have mG : Measurable (Function.uncurry G) :=
    ((unit_abs_meas hf.meas).add hm).div_const 2
  have mg : Measurable (Function.uncurry g) := hf.meas.sub hm
  have mq : Measurable (Function.uncurry q) := measurable_const
  have nG : ∀ s z, 0 ≤ G s z := by
    intro s z
    exact div_nonneg (add_nonneg (abs_nonneg _) (hnM _)) (by norm_num)
  have bG : ∀ s ∈ Icc a b, phaseNorm p (G s) ≤ ENNReal.ofReal W :=
    fun s hs => (unit_pair_bounds hW.le hnM hbM (hfb s hs)).1
  have bg : ∃ B : ℝ, ∀ s ∈ Icc a b, phaseNorm p (g s) ≤ ENNReal.ofReal B :=
    ⟨2 * W, fun s hs => (unit_pair_bounds hW.le hnM hbM (hfb s hs)).2⟩
  have lG := unit_avg_nu hp hW.le hM hnM hbM hl hf hfb
  have hsol := unit_solves_linear H hp hW.le hM hnM hbM hQ hf hfb
  have hw : ∀ x y : ℝ, (1 : ℝ) ≤ 1 * Real.exp (|x - y| / ℓ) := by
    intro x y
    rw [one_mul, Real.one_le_exp_iff]
    exact div_nonneg (abs_nonneg _) (by linarith)
  have hq : ∀ s ∈ Icc a t,
      phaseNorm p (fun z => (1 : ℝ) * (ang z.2)⁻¹ * q s z) ≤ ENNReal.ofReal 0 := by
    intro s hs
    apply (GasFollowsEuler.phaseNorm_iff (le_refl (0 : ℝ)) _).2
    filter_upwards with z
    simp [q]
  have hi : phaseNorm p (fun z => (1 : ℝ) * g a z) ≤ ENNReal.ofReal A := by
    simpa only [one_mul] using hinit
  have hr := hlin a b G g q (fun _ => 1) hab mG mg mq nG bG lG
    (fun _ => ⟨zero_lt_one, le_rfl⟩) hw bg hsol t ht A 0 hA le_rfl hi hq
  simp only [one_mul, add_zero] at hr
  have htime : C * (t - a) ≤ C := by
    have hu : t - a ≤ 1 := by linarith [ht.2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hC0
  exact hr.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 htime) hC0) hA))

/-! ### Uniform short intervals by local existence and uniqueness -/

private lemma unit_restart {p a b : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    IsSolution 1 p a (Icc a b) f (f a) := by
  have hrestrict : IsSolution 1 p 0 (Icc 0 b) f f₀ := by
    refine ⟨hf.meas, ?_, ?_, hf.init, ?_⟩
    · intro s hs
      exact hf.nonneg s hs.1
    · intro T hT
      exact hf.bounded T hT.1
    · filter_upwards [hf.mild] with z hz
      intro s hs
      exact hz s hs.1
  exact solution_restart hp ha hab hrestrict

private lemma unit_initial_bound {p B A : ℝ} (hB : 1 ≤ B) (hA : 0 ≤ A) (hA' : A ≤ 1)
    {M : Vec3 → ℝ} (hnM : ∀ w, 0 ≤ M w)
    (hbM : ∀ v, ang v ^ p * M v ≤ B)
    {F : Phase → ℝ}
    (hinit : phaseNorm p (fun z => F z - M z.2) ≤ ENNReal.ofReal A) :
    phaseNorm p F ≤ ENNReal.ofReal (B + 1) := by
  apply (GasFollowsEuler.phaseNorm_iff (by linarith : 0 ≤ B + 1) F).2
  have h := (GasFollowsEuler.phaseNorm_iff hA _).1 hinit
  filter_upwards [h] with z hz
  have hpos : 0 ≤ ang z.2 ^ p := (Real.rpow_pos_of_pos (ang_pos _) _).le
  have htri : |F z| ≤ |F z - M z.2| + M z.2 := by
    have ht := abs_add_le (F z - M z.2) (M z.2)
    rw [sub_add_cancel, abs_of_nonneg (hnM _)] at ht
    exact ht
  exact (mul_le_mul_of_nonneg_left htri hpos).trans (by
    rw [mul_add]
    linarith [hbM z.2])

private lemma unit_short (H : CitedInputs) {p B ν : ℝ} (hp : 6 < p)
    (hB : 1 ≤ B) (hν : 0 < ν) {M : Vec3 → ℝ}
    (hM : Measurable M) (hnM : ∀ v, 0 ≤ M v)
    (hbM : ∀ v, ang v ^ p * M v ≤ B)
    (hl : ∀ v, ν * ang v ≤ nu M v / 2) (hQ : ∀ v, Q M v = 0) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ),
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ →
      ∀ a ≥ (0 : ℝ), ∀ A : ℝ, 0 ≤ A → A ≤ 1 →
      phaseNorm p (unitDiff M f a) ≤ ENNReal.ofReal A →
      ∀ t ∈ Icc a (a + δ), phaseNorm p (unitDiff M f t) ≤ ENNReal.ofReal (K * A) := by
  obtain ⟨C, hC, hlocal⟩ := local_existence hp
  obtain ⟨d, hd, hex⟩ := hlocal (B + 1) (by linarith)
  let W := C * (B + 1)
  have hBW : B ≤ W := by
    unfold W
    have h := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ B + 1)
    linarith
  have hW : 0 < W := by linarith
  have hMW : ∀ v, ang v ^ p * M v ≤ W := fun v => (hbM v).trans hBW
  obtain ⟨K, hK, hlin⟩ := unit_linear_bound H hp hW hν hM hnM hMW hl hQ
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd zero_lt_one
  have hδd : δ ≤ d := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨δ, hδ, K, hK, ?_⟩
  intro f f₀ hf a ha A hA hA' hinit
  have hfa : Measurable (f a) :=
    hf.meas.comp (show Measurable (fun z : Phase => (a, z)) by fun_prop)
  have hdatum : phaseNorm p (f a) ≤ ENNReal.ofReal (B + 1) :=
    unit_initial_bound hB hA hA' hnM hbM hinit
  obtain ⟨u, hu, hub⟩ := hex a (f a) hfa (hf.nonneg a ha) hdatum
  have hfull := unit_restart hp ha (by linarith : a ≤ a + d) hf
  have heq := solution_unique hp (by linarith : a ≤ a + d) hfull hu
  have hsmall := unit_restart hp ha (by linarith : a ≤ a + δ) hf
  have hfb : ∀ s ∈ Icc a (a + δ), phaseNorm p (f s) ≤ ENNReal.ofReal W := by
    intro s hs
    have hs' : s ∈ Icc a (a + d) := ⟨hs.1, by linarith [hs.2]⟩
    have hpnt := (GasFollowsEuler.phaseNorm_iff hW.le (u s)).1 (hub s hs')
    apply (GasFollowsEuler.phaseNorm_iff hW.le (f s)).2
    filter_upwards [heq s hs', hpnt] with z hz hz'
    rw [hz]
    exact hz'
  exact hlin a (a + δ) (by linarith) (by linarith) f (f a) hsmall hfb A hA hinit

/-! ### Iteration over a unit interval -/

private lemma unit_iterate {E : ℝ → ℝ≥0∞} {K δ a ε : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hinit : E a ≤ ENNReal.ofReal ε)
    (hstep : ∀ s ≥ (0 : ℝ), ∀ A : ℝ, 0 ≤ A → A ≤ 1 →
      E s ≤ ENNReal.ofReal A →
      ∀ t ∈ Icc s (s + δ), E t ≤ ENNReal.ofReal (K * A)) :
    ∀ n : ℕ, K ^ n * ε ≤ 1 →
      ∀ t ∈ Icc a (a + n * δ), E t ≤ ENNReal.ofReal (K ^ n * ε) := by
  have hK0 : 0 ≤ K := by linarith
  intro n
  induction n with
  | zero =>
    intro _ t ht
    have ht' : t = a := by
      have hh := ht.2
      simp only [Nat.cast_zero, zero_mul, add_zero] at hh
      exact le_antisymm hh ht.1
    simpa only [ht', pow_zero, one_mul] using hinit
  | succ n ih =>
    intro hn t ht
    have hA : 0 ≤ K ^ n * ε := mul_nonneg (pow_nonneg hK0 _) hε
    have hmul : K ^ (n + 1) * ε = K * (K ^ n * ε) := by
      rw [pow_succ]
      ring
    have hA' : K ^ n * ε ≤ 1 := by
      have hh := le_mul_of_one_le_left hA hK
      rw [hmul] at hn
      exact hh.trans hn
    let s := min t (a + (n : ℝ) * δ)
    have hs : a ≤ s := le_min ht.1 (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) hδ.le))
    have hs' : s ≤ a + (n : ℝ) * δ := min_le_right _ _
    have hst : s ≤ t := min_le_left _ _
    have ht' : t ≤ s + δ := by
      have hu := ht.2
      rw [Nat.cast_succ, add_mul, one_mul] at hu
      unfold s
      rcases le_total t (a + (n : ℝ) * δ) with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    rw [hmul]
    exact hstep s (ha.trans hs) (K ^ n * ε) hA hA'
      (ih hA' s ⟨hs, hs'⟩) t ⟨hst, ht'⟩

/-- **Lemma 5.1:** a gas that is near `M` stays near `M` for a time of the length one. -/
theorem stays_near (H : CitedInputs) {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ K₁ ≥ (1 : ℝ), ∃ ε₂ ∈ Ioo (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ →
      ∀ a ≥ (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₂ → phaseNorm p (fun z => f a z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ε →
        ∀ t ∈ Icc a (a + 1), phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal (K₁ * ε) := by
  let M := maxwellian ρ (0 : Vec3) θ
  have hm : Continuous M := by
    unfold M maxwellian
    fun_prop
  have hn : ∀ v, 0 < M v := fun v => maxwellian_pos hρ hθ 0 v
  have he : ∀ v, M (-v) = M v := by
    intro v
    simp only [M, maxwellian, sub_zero, norm_neg]
  have hQ : ∀ v, Q M v = 0 := fun v => Q_maxwellian_eq_zero ρ θ 0 v
  obtain ⟨B, hB, hb⟩ := unit_max_bound hp hρ hθ
  obtain ⟨ν, hν, hl⟩ := unit_nu_lower hp hm hn he hb
  obtain ⟨δ, hδ, K, hK, hstep⟩ :=
    unit_short H hp hB hν hm.measurable (fun v => (hn v).le) hb hl hQ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hcover : 1 ≤ (N : ℝ) * δ := ((div_lt_iff₀ hδ).1 hN).le
  have hKN : 1 ≤ K ^ N := one_le_pow₀ hK
  have hden : 0 < 2 * K ^ N := by linarith
  let ε₂ := 1 / (2 * K ^ N)
  have hε₂ : ε₂ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos zero_lt_one hden
    · exact (div_lt_iff₀ hden).2 (by linarith)
  refine ⟨K ^ N, hKN, ε₂, hε₂, ?_⟩
  intro f f₀ hf a ha ε hε hε' hinit t ht
  have hsmall : K ^ N * ε ≤ 1 := by
    have h := (le_div_iff₀ hden).1 hε'
    have hnn := mul_nonneg (show 0 ≤ K ^ N by linarith) hε
    linarith
  have htime : t ∈ Icc a (a + (N : ℝ) * δ) :=
    ⟨ht.1, ht.2.trans (add_le_add_right hcover a)⟩
  exact unit_iterate (E := fun s => phaseNorm p (unitDiff M f s))
    hK hδ ha hε hinit (hstep f f₀ hf) N hsmall t htime

end DiffusionWaves
