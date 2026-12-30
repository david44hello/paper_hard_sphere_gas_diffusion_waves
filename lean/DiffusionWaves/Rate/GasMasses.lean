-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Rate.IntegrableEntropy

public import DiffusionWaves.Fluid.EnergyZero

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasLateSize

public import DiffusionWaves.Kinetic.GasQuiet

public import DiffusionWaves.Kinetic.GasLeFluid

public import DiffusionWaves.Rate.LocalNormalized
public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Rate.GasMassesAuxA

public import DiffusionWaves.Rate.GasMassesAuxB

public import DiffusionWaves.Rate.GasMassesAuxC

import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def gmWeight (g : Phase → ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.2‖ ^ 2) * (g z - eqGas 1 0 1 z)

private noncomputable def gmTest (g : Phase → ℝ) (i : Fin 5) (z : Phase) : ℝ :=
  let d := g z - eqGas 1 0 1 z
  match i with
  | 0 => d * z.2 0 + Real.sqrt (5 / 3) / 5 * (d * ‖z.2‖ ^ 2)
  | 1 => d * z.2 0 - Real.sqrt (5 / 3) / 5 * (d * ‖z.2‖ ^ 2)
  | 2 => (1 / 2) * (d * ‖z.2‖ ^ 2) - (5 / 2) * d
  | 3 => d * z.2 1
  | 4 => d * z.2 2

private lemma gm_test_mass (g : Phase → ℝ) (i : Fin 5) :
    (∫ z, gmTest g i z) = fiveMasses g i := by
  unfold fiveMasses
  fin_cases i <;> apply integral_congr_ae <;> filter_upwards with z <;>
    norm_num [gmTest] <;> ring

private lemma gm_coord_bound (v : Vec3) (i : Fin 3) :
    |v i| ≤ 1 + ‖v‖ ^ 2 := by
  have h : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => (v j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (|v i| - 1), sq_abs (v i), sq_nonneg ‖v‖]

private lemma gm_integrable_weight {g : Phase → ℝ}
    (hi : Integrable (gmWeight g) volume)
    {k : Vec3 → ℝ} (hk : Measurable k)
    (hb : ∀ v, |k v| ≤ 1 + ‖v‖ ^ 2) :
    Integrable (fun z : Phase => (g z - eqGas 1 0 1 z) * k z.2) volume := by
  have hw : Measurable (fun z : Phase => 1 + ‖z.2‖ ^ 2) := by
    fun_prop
  have hd : AEMeasurable (fun z : Phase => g z - eqGas 1 0 1 z) volume := by
    have he :
        (fun z : Phase => g z - eqGas 1 0 1 z) =
        (fun z => gmWeight g z / (1 + ‖z.2‖ ^ 2)) := by
      funext z
      have ha : 0 < 1 + ‖z.2‖ ^ 2 := by positivity
      unfold gmWeight
      field_simp
    rw [he]
    exact hi.aestronglyMeasurable.aemeasurable.div hw.aemeasurable
  refine hi.mono
    (hd.mul (hk.comp measurable_snd).aemeasurable).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [gmWeight, Real.norm_eq_abs, abs_mul]
  rw [abs_of_nonneg (show 0 ≤ 1 + ‖z.2‖ ^ 2 by positivity)]
  exact (mul_le_mul_of_nonneg_left (hb z.2) (abs_nonneg _)).trans_eq
    (mul_comm _ _)

private lemma gm_basic_integrable {g : Phase → ℝ}
    (hi : Integrable (gmWeight g) volume) :
    Integrable (fun z : Phase => g z - eqGas 1 0 1 z) volume ∧
    (∀ i : Fin 3, Integrable
      (fun z : Phase => (g z - eqGas 1 0 1 z) * z.2 i) volume) ∧
    Integrable (fun z : Phase => (g z - eqGas 1 0 1 z) * ‖z.2‖ ^ 2) volume := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one] using
      (gm_integrable_weight hi (k := fun _ => 1) measurable_const
        (fun v => by simp only [abs_one]; linarith [sq_nonneg ‖v‖]))
  · intro i
    exact gm_integrable_weight hi (quad_coord i).1 (fun v => gm_coord_bound v i)
  · exact gm_integrable_weight hi quad_sq.1
      (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; linarith)

private lemma gm_test_integrable {g : Phase → ℝ}
    (hi : Integrable (gmWeight g) volume) (i : Fin 5) :
    Integrable (gmTest g i) volume := by
  obtain ⟨hm, hc, he⟩ := gm_basic_integrable hi
  fin_cases i
  · exact (hc 0).add (he.const_mul (Real.sqrt (5 / 3) / 5))
  · exact (hc 0).sub (he.const_mul (Real.sqrt (5 / 3) / 5))
  · exact (he.const_mul (1 / 2 : ℝ)).sub (hm.const_mul (5 / 2 : ℝ))
  · exact hc 1
  · exact hc 2

private lemma gm_project {D : Phase → ℝ} (hD : Integrable D volume) :
    Integrable (fun x : ℝ => ∫ v : Vec3, D (x, v)) volume := by
  change Integrable D ((volume : Measure ℝ).prod (volume : Measure Vec3)) at hD
  first
  | exact hD.integral_prod_left
  | exact hD.integral_prod_right

private lemma gm_interval {g : ℝ → ℝ} (hg : Integrable g volume)
    {a b : ℝ} (hab : a < b) :
    |∫ x in a..b, g x| ≤ ∫ x, ‖g x‖ := by
  rw [intervalIntegral.integral_of_le hab.le, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral hg.norm
    (Eventually.of_forall fun x => norm_nonneg _)

private lemma gm_excess {g : Phase → ℝ}
    (hi : Integrable (gmWeight g) volume) :
    ∃ K > (0 : ℝ), ExcessBound K g (eqGas 1 0 1) := by
  obtain ⟨hm, hc, he⟩ := gm_basic_integrable hi
  let m : ℝ → ℝ := fun x => ∫ v : Vec3, g (x, v) - eqGas 1 0 1 (x, v)
  let c : Fin 3 → ℝ → ℝ := fun i x =>
    ∫ v : Vec3, (g (x, v) - eqGas 1 0 1 (x, v)) * v i
  let e : ℝ → ℝ := fun x =>
    ∫ v : Vec3, (g (x, v) - eqGas 1 0 1 (x, v)) * ‖v‖ ^ 2
  have hm' : Integrable m volume := gm_project hm
  have hc' : ∀ i, Integrable (c i) volume := fun i => gm_project (hc i)
  have he' : Integrable e volume := gm_project he
  obtain ⟨B, hB⟩ :=
    (Set.finite_range (fun i : Fin 3 => ∫ x, ‖c i x‖)).bddAbove
  let K := max 1 (max (∫ x, ‖m x‖) (max B (∫ x, ‖e x‖)))
  have hKm : (∫ x, ‖m x‖) ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hKB : B ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKe : (∫ x, ‖e x‖) ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a b hab
  refine ⟨(gm_interval hm' hab).trans hKm, ?_, (gm_interval he' hab).trans hKe⟩
  intro i
  exact (gm_interval (hc' i) hab).trans ((hB ⟨i, rfl⟩).trans hKB)

private lemma gm_real_bound {a : ℝ≥0∞} (ha : a < ⊤) :
    ∃ A > (0 : ℝ), a ≤ ENNReal.ofReal A := by
  refine ⟨a.toReal + 1, by positivity, ?_⟩
  calc
    a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha.ne).symm
    _ ≤ ENNReal.ofReal (a.toReal + 1) :=
      ENNReal.ofReal_le_ofReal (by linarith)

private lemma gm_rate (H : CitedInputs) {p P h : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 < h)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hn : phaseNorm p f₀ ≤ ENNReal.ofReal P)
    (he : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h)
    (hi : Integrable (gmWeight f₀) volume) :
    ∃ A ≥ (1 : ℝ), ∀ t ≥ (1 : ℝ),
      phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤
        ENNReal.ofReal (A * t ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨K, hK, hex⟩ := gm_excess hi
  obtain ⟨A, _, hA⟩ := local_normalized H hp hP hh hK
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro t ht
  refine (hA f f₀ hf hn he hex t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have ht' : 0 < t := by linarith
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg ht'.le _)

private lemma gm_late_energy (H : CitedInputs) {V : FluidPar}
    (hV : IsGasPar V) {p : ℝ} (hp : 6 < p)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (hi : Integrable (gmWeight f₀) volume) :
    ∃ a ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ T : ℝ, ∃ Jst : ℝ → ℝ → ℝ,
      LateFlow V C T (gasFlow V a f) Jst ∧
      Tendsto (fun t => sq (gasFlow V a f).absU t) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ∀ y, (gasFlow V a f).absU t y ≤ 1 / 4 := by
  obtain ⟨P, hP, hPn⟩ := gm_real_bound hn
  obtain ⟨h, hh, hhe⟩ :=
    gm_real_bound (entropy_of_integrable hp hm h0 hn hi)
  obtain ⟨A, hA, hr⟩ := gm_rate H hp hP hh hf hPn hhe hi
  obtain ⟨a, ha, C, hC, T, _, hlate⟩ := gas_late_size H hp hP hh hV
  obtain ⟨Jst, hF, hs⟩ := hlate f f₀ hf hPn hhe T le_rfl
  have hC' : C ≤ C * A := by
    nlinarith [mul_nonneg (show 0 ≤ C by linarith)
      (show 0 ≤ A - 1 by linarith)]
  have hF' := hF.mono hC'
  have hs' := hs A hA hr
  refine ⟨a, ha, C * A, hC.trans hC', T, Jst, hF',
    energy_zero hF' hs', ?_⟩
  have hlim : Tendsto (fun t : ℝ => C * A * t ^ (-(1 / 2) : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C * A)
  filter_upwards [eventually_ge_atTop T,
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht hsmall
  intro y
  have hJ : 0 ≤ Jst t y :=
    le_trans (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _)
      (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _)) (hF.J_le t ht y)
  exact (le_add_of_nonneg_right hJ).trans
    ((hs' t ht y).trans (le_of_lt hsmall))

/- The weighted excess on bounded time intervals and the conserved numbers. -/

private lemma gm_inv_mass (i : Fin 5) :
    ∃ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ), ∀ g : Phase → ℝ,
      fiveMasses g i = ∫ z : Phase, (g z - eqGas 1 0 1 z) * LinInv.inv a b d z.2 := by
  fin_cases i
  · refine ⟨0, ![1, 0, 0], Real.sqrt (5 / 3) / 5, fun g => integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
    simp [LinInv.inv]; ring
  · refine ⟨0, ![1, 0, 0], -(Real.sqrt (5 / 3) / 5), fun g => integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
    simp [LinInv.inv]; ring
  · refine ⟨-(5 / 2), ![0, 0, 0], 1 / 2, fun g => integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
    simp [LinInv.inv]; ring
  · refine ⟨0, ![0, 1, 0], 0, fun g => integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
    simp [LinInv.inv]; ring
  · refine ⟨0, ![0, 0, 1], 0, fun g => integral_congr_ae (Eventually.of_forall fun z => ?_)⟩
    simp [LinInv.inv]; ring

private lemma gm_conservation {p : ℝ} (hp : 6 < p)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hi : Integrable (gmWeight f₀) volume)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 T,
      Integrable (gmWeight (f t)) volume ∧
      (∫⁻ z, ‖gmWeight (f t) z‖ₑ) ≤ ENNReal.ofReal B ∧
      ∀ i, fiveMasses (f t) i = fiveMasses f₀ i := by
  obtain ⟨B, hB, hb⟩ := GM.excess_bound hp hf hi T hT
  refine ⟨B, hB, fun t ht => ⟨(hb t ht).1, (hb t ht).2, fun i => ?_⟩⟩
  obtain ⟨a, b, d, h⟩ := gm_inv_mass i
  rw [h, h]
  exact GM.excess_conserved hp hf hi a b d ht.1

/- The conserved moments per unit mass. -/

private noncomputable def gmKinetic (F : Flow) (t y : ℝ) : ℝ :=
  F.u t y ^ 2 + F.w₁ t y ^ 2 + F.w₂ t y ^ 2

private noncomputable def gmEnergy (V : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  3 * (F.p t y - 1) * F.τ V t y + gmKinetic F t y

private noncomputable def gmMoment (V : FluidPar) (F : Flow)
    (i : Fin 5) (t y : ℝ) : ℝ :=
  match i with
  | 0 => F.u t y + Real.sqrt (5 / 3) / 5 * gmEnergy V F t y
  | 1 => F.u t y - Real.sqrt (5 / 3) / 5 * gmEnergy V F t y
  | 2 => (gmEnergy V F t y - 5 * (1 - F.τ V t y)) / 2
  | 3 => F.w₁ t y
  | 4 => F.w₂ t y

private noncomputable def gmDefect (V : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  gmMoment V F 2 t y - F.S t y

private noncomputable def gmCoeff (i : Fin 5) : ℝ :=
  match i with
  | 0 => -(2 * Real.sqrt (5 / 3) / 5)
  | 1 => 2 * Real.sqrt (5 / 3) / 5
  | 2 => -1
  | 3 => 0
  | 4 => 0

private noncomputable def gmDerivCoeff (V : FluidPar) (i : Fin 5) : ℝ :=
  if i = 2 then V.α else 0

private lemma gm_z_identity {V : FluidPar} (hV : IsGasPar V)
    (F : Flow) (i : Fin 5) (t : ℝ) :
    F.z V i t = fun y =>
      (gmMoment V F i t y + gmCoeff i * gmDefect V F t y) +
        gmDerivCoeff V i * dy F.u t y := by
  funext y
  fin_cases i <;>
    norm_num [Flow.z, Flow.St, FluidPar.cp, hV.γ_eq, gmMoment,
      gmCoeff, gmDefect, gmDerivCoeff] <;> ring

/- Quadratic error in the entropy. -/

private lemma gm_abs_sq {x R : ℝ} (hx : |x| ≤ R) : x ^ 2 ≤ R ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2

private lemma gm_exp_error {x R : ℝ} (hx : |x| ≤ 2 * R) (hR : R ≤ 1 / 4) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ 8 * R ^ 2 := by
  have h0 : 0 ≤ Real.exp x - 1 - x := by
    linarith [Real.add_one_le_exp x]
  have h1 : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x))
      (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have h2 : (1 - x) * (Real.exp x - 1 - x) ≤ x ^ 2 := by
    nlinarith only [h1]
  have h3 : 1 / 2 ≤ 1 - x := by
    linarith [(abs_le.mp hx).2]
  have h4 := mul_le_mul_of_nonneg_right h3 h0
  refine ⟨h0, ?_⟩
  nlinarith only [h2, h4, gm_abs_sq hx]

private lemma gm_log_bound {p R : ℝ} (hp : 0 < p)
    (h : |p - 1| ≤ R) (hR : R ≤ 1 / 4) :
    |Real.log p| ≤ 2 * R := by
  have hr : 0 ≤ R := (abs_nonneg _).trans h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hp' : 1 / 2 ≤ p := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hi' : p⁻¹ - 1 ≤ 2 * R := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hp' hr]
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp]⟩

set_option maxHeartbeats 800000 in
private lemma gm_thermo_error {p s R : ℝ}
    (hp : 0 < p) (hp' : |p - 1| ≤ R) (hs : |s| ≤ R)
    (hR : R ≤ 1 / 4) :
    let r := -3 / 5 * Real.log p + 2 / 5 * s
    let q := Real.log p + r
    0 ≤ Real.exp r - 1 - r ∧ Real.exp r - 1 - r ≤ 8 * R ^ 2 ∧
    0 ≤ Real.exp q - 1 - q ∧ Real.exp q - 1 - q ≤ 8 * R ^ 2 := by
  dsimp only
  have hl := gm_log_bound hp hp' hR
  have hr : 0 ≤ R := (abs_nonneg _).trans hs
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have ha : |-3 / 5 * Real.log p + 2 / 5 * s| ≤ 2 * R := by
    rw [abs_le]
    constructor <;> linarith
  have hb : |Real.log p + (-3 / 5 * Real.log p + 2 / 5 * s)| ≤ 2 * R := by
    rw [abs_le]
    constructor <;> linarith
  exact ⟨(gm_exp_error ha hR).1, (gm_exp_error ha hR).2, gm_exp_error hb hR⟩

private lemma gm_components (F : Flow) (t y : ℝ) :
    |F.p t y - 1| ≤ F.absU t y ∧ |F.S t y| ≤ F.absU t y ∧
    |F.u t y| ≤ F.absU t y ∧ |F.w₁ t y| ≤ F.absU t y ∧
    |F.w₂ t y| ≤ F.absU t y := by
  unfold Flow.absU Flow.p'
  have h₀ := abs_nonneg (F.p t y - 1)
  have h₁ := abs_nonneg (F.u t y)
  have h₂ := abs_nonneg (F.w₁ t y)
  have h₃ := abs_nonneg (F.w₂ t y)
  have h₄ := abs_nonneg (F.S t y)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma gm_kinetic_bound (F : Flow) (t y : ℝ) :
    0 ≤ gmKinetic F t y ∧ gmKinetic F t y ≤ 3 * F.absU t y ^ 2 := by
  obtain ⟨_, _, hu, hw₁, hw₂⟩ := gm_components F t y
  unfold gmKinetic
  exact ⟨by positivity, by linarith [gm_abs_sq hu, gm_abs_sq hw₁, gm_abs_sq hw₂]⟩

private lemma gm_tau_exp {V : FluidPar} (hV : IsGasPar V)
    (F : Flow) (t y : ℝ) (hp : 0 < F.p t y) :
    F.τ V t y = Real.exp (-3 / 5 * Real.log (F.p t y) + 2 / 5 * F.S t y) := by
  rw [Flow.τ, Real.rpow_def_of_pos hp, ← Real.exp_add, FluidPar.cp, hV.γ_eq]
  congr 1
  ring

set_option maxHeartbeats 800000 in
private lemma gm_defect_identity {V : FluidPar} (hV : IsGasPar V)
    (F : Flow) (t y : ℝ) (hp : 0 < F.p t y) :
    let r := -3 / 5 * Real.log (F.p t y) + 2 / 5 * F.S t y
    let q := Real.log (F.p t y) + r
    gmDefect V F t y =
      (Real.exp r - 1 - r) + 3 / 2 * (Real.exp q - 1 - q) +
        gmKinetic F t y / 2 := by
  dsimp only
  change (gmEnergy V F t y - 5 * (1 - F.τ V t y)) / 2 - F.S t y = _
  rw [gmEnergy, gm_tau_exp hV F t y hp,
    Real.exp_add (Real.log (F.p t y)), Real.exp_log hp]
  ring

private lemma gm_defect_bound {V : FluidPar} (hV : IsGasPar V)
    (F : Flow) (t y : ℝ) (hp : 0 < F.p t y)
    (hsmall : F.absU t y ≤ 1 / 4) :
    |gmDefect V F t y| ≤ 22 * F.absU t y ^ 2 := by
  obtain ⟨hp', hs, _, _, _⟩ := gm_components F t y
  obtain ⟨ha, ha', hb, hb'⟩ := gm_thermo_error hp hp' hs hsmall
  obtain ⟨hk, hk'⟩ := gm_kinetic_bound F t y
  rw [gm_defect_identity hV F t y hp]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (F.absU t y)]

/- Integrability of the quadratic majorant. -/

private lemma gm_tame_slice {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hI : IsOpen I) (hk : Tame I k) {t : ℝ} (ht : t ∈ I) :
    Differentiable ℝ (k t) ∧ Integrable (fun y => k t y ^ 2) volume := by
  constructor
  · intro y
    have ho : I ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, y) :=
      (hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
    have hd := (hk.1.differentiableOn (by simp)).differentiableAt ho
    exact hd.comp y (show DifferentiableAt ℝ (fun x : ℝ => (t, x)) y by fun_prop)
  · obtain ⟨C, hC⟩ := hk.2 0 0 {t} (singleton_subset_iff.mpr ht) isCompact_singleton
    simpa using (hC t (mem_singleton t)).1

private lemma gm_tame_abs {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hI : IsOpen I) (hk : Tame I k) {t : ℝ} (ht : t ∈ I) :
    Continuous (fun y => |k t y|) ∧
      Integrable (fun y => |k t y| ^ 2) volume := by
  obtain ⟨hd, hi⟩ := gm_tame_slice hI hk ht
  exact ⟨hd.continuous.abs, by simpa only [sq_abs] using hi⟩

private lemma gm_add_sq {g h : ℝ → ℝ}
    (hg : Continuous g ∧ Integrable (fun y => g y ^ 2) volume)
    (hh : Continuous h ∧ Integrable (fun y => h y ^ 2) volume) :
    Continuous (fun y => g y + h y) ∧
      Integrable (fun y => (g y + h y) ^ 2) volume := by
  refine ⟨hg.1.add hh.1, ?_⟩
  refine ((hg.2.add hh.2).const_mul (2 : ℝ)).mono'
    (((hg.1.add hh.1).pow 2).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg (g y + h y))]
  nlinarith [sq_nonneg (g y - h y)]

private lemma gm_sq_integrable {V : FluidPar} {F : Flow} {I : Set ℝ}
    (hF : F.Solves V I) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun y => F.absU t y ^ 2) volume := by
  have hp := gm_tame_abs hF.isOpen hF.tame_p ht
  have hu := gm_tame_abs hF.isOpen hF.tame_u ht
  have hw₁ := gm_tame_abs hF.isOpen hF.tame_w₁ ht
  have hw₂ := gm_tame_abs hF.isOpen hF.tame_w₂ ht
  have hs := gm_tame_abs hF.isOpen hF.tame_S ht
  exact (gm_add_sq (gm_add_sq (gm_add_sq (gm_add_sq hp hu) hw₁) hw₂) hs).2

private lemma gm_defect_integral {V : FluidPar} (hV : IsGasPar V)
    {F : Flow} {I : Set ℝ} (hF : F.Solves V I) {t : ℝ} (ht : t ∈ I)
    (hsmall : ∀ y, F.absU t y ≤ 1 / 4)
    (hm : Integrable (gmMoment V F 2 t) volume) :
    Integrable (gmDefect V F t) volume ∧
      |∫ y, gmDefect V F t y| ≤ 22 * sq F.absU t := by
  have hs := (gm_tame_slice hF.isOpen hF.tame_S ht).1.continuous
  have hq := gm_sq_integrable hF ht
  have hb : ∀ y, ‖gmDefect V F t y‖ ≤ 22 * F.absU t y ^ 2 := by
    intro y
    rw [Real.norm_eq_abs]
    exact gm_defect_bound hV F t y (hF.p_pos t ht y) (hsmall y)
  have hd : Integrable (gmDefect V F t) volume :=
    (hq.const_mul (22 : ℝ)).mono'
      (hm.aestronglyMeasurable.sub hs.aestronglyMeasurable)
      (Eventually.of_forall hb)
  refine ⟨hd, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ y, ‖gmDefect V F t y‖) ≤ ∫ y, 22 * F.absU t y ^ 2 :=
      integral_mono hd.norm (hq.const_mul (22 : ℝ)) hb
    _ = 22 * sq F.absU t := by rw [integral_const_mul, sq]

/- The integral of a spatial derivative vanishes. -/

private lemma gm_translate_integrable {g : ℝ → ℝ} (hg : Integrable g volume)
    (a : ℝ) : Integrable (fun y => g (a + y)) volume := by
  exact (measurePreserving_add_left (volume : Measure ℝ) a).integrable_comp_of_integrable hg

private lemma gm_deriv_zero {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hi : Integrable u volume) (hd : Integrable (deriv u) volume) :
    (∫ y, deriv u y) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hprod : Integrable (fun z : ℝ × ℝ => deriv u (z.1 + z.2))
      (μ.prod volume) := by
    have hmeas : Measurable (fun z : ℝ × ℝ => deriv u (z.1 + z.2)) :=
      (measurable_deriv u).comp (measurable_fst.add measurable_snd)
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun s => gm_translate_integrable hd s
    · have heq : (fun s : ℝ => ∫ y : ℝ, ‖deriv u (s + y)‖) =
          (fun _ : ℝ => ∫ y : ℝ, ‖deriv u y‖) := by
        funext s
        exact integral_add_left_eq_self (fun y => ‖deriv u y‖) s
      rw [heq]
      unfold μ
      exact integrable_const _
  have hinner : ∀ y : ℝ, (∫ s in Ioc (0 : ℝ) 1, deriv u (s + y)) =
      u (1 + y) - u y := by
    intro y
    have hder : ∀ s, HasDerivAt (fun r => u (r + y)) (deriv u (s + y)) s := by
      intro s
      have hc := (hu (s + y)).hasDerivAt.comp s ((hasDerivAt_id' s).add_const y)
      simp only [Function.comp_def, mul_one, one_mul] at hc
      exact hc
    have hint : Integrable (fun s => deriv u (s + y)) volume := by
      simpa only [add_comm y] using gm_translate_integrable hd y
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => u (r + y)) (f' := fun s => deriv u (s + y))
      (a := (0 : ℝ)) (b := 1) (fun s _ => hder s) hint.intervalIntegrable
  have hswap : (∫ s in Ioc (0 : ℝ) 1, ∫ y : ℝ, deriv u (s + y)) =
      ∫ y : ℝ, ∫ s in Ioc (0 : ℝ) 1, deriv u (s + y) :=
    integral_integral_swap hprod
  have hleft : (∫ s in Ioc (0 : ℝ) 1, ∫ y : ℝ, deriv u (s + y)) =
      ∫ y, deriv u y := by
    simp [integral_add_left_eq_self, setIntegral_const, Measure.real, Real.volume_Ioc]
  rw [← hleft, hswap]
  simp_rw [hinner]
  rw [integral_sub (gm_translate_integrable hi 1) hi, integral_add_left_eq_self,
    sub_self]

/- Averaging preserves the moments. The Jacobian of the mass coordinate is ρ. -/

private noncomputable def gmMultiplier (i : Fin 5) (v : Vec3) : ℝ :=
  match i with
  | 0 => v 0 + Real.sqrt (5 / 3) / 5 * ‖v‖ ^ 2
  | 1 => v 0 - Real.sqrt (5 / 3) / 5 * ‖v‖ ^ 2
  | 2 => (‖v‖ ^ 2 - 5) / 2
  | 3 => v 1
  | 4 => v 2

private noncomputable def gmObs (k : Vec3 → ℝ) (g : Phase → ℝ) (z : Phase) : ℝ :=
  k z.2 * (g z - eqGas 1 0 1 z)

private lemma gm_test_obs (g : Phase → ℝ) (i : Fin 5) :
    gmTest g i = gmObs (gmMultiplier i) g := by
  funext z
  fin_cases i <;> norm_num [gmTest, gmObs, gmMultiplier] <;> ring

private lemma gm_multiplier_meas (i : Fin 5) : Measurable (gmMultiplier i) := by
  have hc := fun j : Fin 3 => (quad_coord j).1
  have he := quad_sq.1
  fin_cases i
  · exact (hc 0).add (measurable_const.mul he)
  · exact (hc 0).sub (measurable_const.mul he)
  · exact (he.sub measurable_const).div_const _
  · exact hc 1
  · exact hc 2

private lemma gm_multiplier_bound (i : Fin 5) (v : Vec3) :
    |gmMultiplier i v| ≤ 4 * (1 + ‖v‖ ^ 2) := by
  have hq := sq_nonneg ‖v‖
  have hs : Real.sqrt (5 / 3) / 5 ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  have hterm : |Real.sqrt (5 / 3) / 5 * ‖v‖ ^ 2| ≤ ‖v‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (5 / 3) / 5 * ‖v‖ ^ 2)]
    exact (mul_le_mul_of_nonneg_right hs hq).trans_eq (one_mul _)
  fin_cases i
  · change |v 0 + Real.sqrt (5 / 3) / 5 * ‖v‖ ^ 2| ≤ _
    exact (abs_add_le _ _).trans (by linarith [gm_coord_bound v 0])
  · change |v 0 - Real.sqrt (5 / 3) / 5 * ‖v‖ ^ 2| ≤ _
    exact (abs_sub _ _).trans (by linarith [gm_coord_bound v 0])
  · change |(‖v‖ ^ 2 - 5) / 2| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · change |v 1| ≤ _
    linarith [gm_coord_bound v 1]
  · change |v 2| ≤ _
    linarith [gm_coord_bound v 2]

private def gmSummary (D : Phase → ℝ) (B m : ℝ) : Prop :=
  Integrable D volume ∧ (∫ z, ‖D z‖) ≤ B ∧ (∫ z, D z) = m

private lemma gm_test_summary {g : Phase → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hi : Integrable (gmWeight g) volume)
    (hb : (∫⁻ z, ‖gmWeight g z‖ₑ) ≤ ENNReal.ofReal B) (i : Fin 5) :
    gmSummary (gmObs (gmMultiplier i) g) (4 * B) (fiveMasses g i) := by
  have hnorm : (∫ z, ‖gmWeight g z‖) ≤ B := by
    rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have ht := gm_test_integrable hi i
  have hm := gm_test_mass g i
  rw [gm_test_obs] at ht hm
  refine ⟨ht, ?_, hm⟩
  calc
    (∫ z, ‖gmObs (gmMultiplier i) g z‖) ≤ ∫ z, 4 * ‖gmWeight g z‖ := by
      refine integral_mono ht.norm (hi.norm.const_mul (4 : ℝ)) ?_
      intro z
      simp only [gmObs, gmWeight, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (show 0 ≤ 1 + ‖z.2‖ ^ 2 by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gm_multiplier_bound i z.2) (abs_nonneg _)
    _ = 4 * ∫ z, ‖gmWeight g z‖ := integral_const_mul _ _
    _ ≤ 4 * B := mul_le_mul_of_nonneg_left hnorm (by norm_num)

private lemma gm_chi_mass : (∫ r, chi r) = 1 := by
  unfold chi
  apply ContDiffBump.integral_normed

private lemma gm_chi_integrable : Integrable chi volume := by
  by_contra h
  have hz := integral_undef h
  rw [gm_chi_mass] at hz
  exact one_ne_zero hz

private lemma gm_chi_nonneg (r : ℝ) : 0 ≤ chi r := by
  unfold chi ContDiffBump.normed
  exact div_nonneg (by apply ContDiffBump.nonneg)
    (integral_nonneg fun _ => by apply ContDiffBump.nonneg)

private lemma gm_chi_meas : Measurable chi := by
  have hc : Measurable (fun r : ℝ => chiB r) := chiB.continuous.measurable
  unfold chi ContDiffBump.normed
  fun_prop

private lemma gm_chi_support {r : ℝ} (hr : chi r ≠ 0) :
    r ∈ Icc (0 : ℝ) 1 := by
  have h : chiB r ≠ 0 := by
    intro hz
    apply hr
    simp [chi, ContDiffBump.normed, hz]
  have hs : r ∈ Function.support (fun x => chiB x) := h
  rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq] at hs
  change |r - 1 / 2| < (1 / 4 : ℝ) at hs
  obtain ⟨hl, hu⟩ := abs_lt.mp hs
  exact ⟨by linarith, by linarith⟩

private noncomputable def gmAverage (G : ℝ → Phase → ℝ) (z : Phase) : ℝ :=
  ∫ r, chi r * G r z

private lemma gm_param_meas {X Y : Type*} [MeasurableSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure Y)] {D : X × Y → ℝ} (hD : Measurable D) :
    Measurable (fun x => ∫ y, D (x, y)) := by
  exact hD.stronglyMeasurable.integral_prod_right'.measurable

private lemma gm_avg_affine {G : ℝ → Phase → ℝ} {k : Vec3 → ℝ}
    (z : Phase)
    (hi : Integrable (fun r => chi r * gmObs k (G r) z) volume) :
    (∫ r, chi r * gmObs k (G r) z) = gmObs k (gmAverage G) z := by
  let b := k z.2 * eqGas 1 0 1 z
  have heq :
      (fun r => chi r * gmObs k (G r) z + chi r * b) =
      (fun r => k z.2 * (chi r * G r z)) := by
    funext r
    unfold gmObs b
    ring
  have he := integral_add hi (gm_chi_integrable.mul_const b)
  rw [heq, integral_const_mul, integral_mul_const, gm_chi_mass, one_mul] at he
  change (∫ r, chi r * gmObs k (G r) z) =
    k z.2 * ((∫ r, chi r * G r z) - eqGas 1 0 1 z)
  unfold b at he
  linarith

set_option maxHeartbeats 800000 in
private lemma gm_average_summary {G : ℝ → Phase → ℝ} {k : Vec3 → ℝ}
    {B m : ℝ} (hk : Measurable k) (hG : Measurable (Function.uncurry G))
    (hs : ∀ r, chi r ≠ 0 → gmSummary (gmObs k (G r)) B m) :
    gmSummary (gmObs k (gmAverage G)) B m := by
  let D : ℝ × Phase → ℝ := fun w => chi w.1 * gmObs k (G w.1) w.2
  have hM : Measurable (eqGas 1 0 1) := by
    unfold eqGas maxwellian
    fun_prop
  have hDm : Measurable D := by
    exact (gm_chi_meas.comp measurable_fst).mul
      ((hk.comp (measurable_snd.comp measurable_snd)).mul
        (hG.sub (hM.comp measurable_snd)))
  have hsec : ∀ r : ℝ, Integrable (fun z => D (r, z)) volume := by
    intro r
    by_cases hr : chi r = 0
    · simp [D, hr]
    · exact (hs r hr).1.const_mul (chi r)
  have hb : ∀ r : ℝ, (∫ z, ‖D (r, z)‖) ≤ chi r * B := by
    intro r
    by_cases hr : chi r = 0
    · simp [D, hr]
    · simp only [D, norm_mul, Real.norm_eq_abs (chi r),
        abs_of_nonneg (gm_chi_nonneg r), integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hs r hr).2.1 (gm_chi_nonneg r)
  have hn : Integrable (fun r : ℝ => ∫ z, ‖D (r, z)‖) volume := by
    refine (gm_chi_integrable.mul_const B).mono'
      (gm_param_meas hDm.norm).aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    exact hb r
  have hD : Integrable D ((volume : Measure ℝ).prod (volume : Measure Phase)) :=
    (integrable_prod_iff hDm.aestronglyMeasurable).2
      ⟨Eventually.of_forall hsec, hn⟩
  have hz : ∀ᵐ z : Phase ∂volume, Integrable (fun r => D (r, z)) volume := by
    first
    | exact hD.prod_left_ae
    | exact hD.prod_right_ae
  have hi : Integrable (fun z : Phase => ∫ r, D (r, z)) volume := by
    first
    | exact hD.integral_prod_left
    | exact hD.integral_prod_right
  have hin : Integrable (fun z : Phase => ∫ r, ‖D (r, z)‖) volume := by
    first
    | exact hD.norm.integral_prod_left
    | exact hD.norm.integral_prod_right
  have he : (fun z : Phase => ∫ r, D (r, z)) =ᵐ[volume] gmObs k (gmAverage G) := by
    filter_upwards [hz] with z hz'
    exact gm_avg_affine (G := G) (k := k) z hz'
  refine ⟨hi.congr he, ?_, ?_⟩
  · have he' : (fun z : Phase => ‖∫ r, D (r, z)‖) =ᵐ[volume]
        (fun z => ‖gmObs k (gmAverage G) z‖) := by
      filter_upwards [he] with z hz'
      exact congrArg (fun x : ℝ => ‖x‖) hz'
    rw [← integral_congr_ae he']
    calc
      (∫ z : Phase, ‖∫ r, D (r, z)‖) ≤ ∫ z : Phase, ∫ r, ‖D (r, z)‖ :=
        integral_mono hi.norm hin (fun z => norm_integral_le_integral_norm _)
      _ = ∫ r, ∫ z, ‖D (r, z)‖ := (integral_integral_swap hD.norm).symm
      _ ≤ ∫ r, chi r * B := integral_mono hn (gm_chi_integrable.mul_const B) hb
      _ = B := by rw [integral_mul_const, gm_chi_mass, one_mul]
  · rw [← integral_congr_ae he, ← integral_integral_swap hD]
    have he' : ∀ r : ℝ, (∫ z, D (r, z)) = chi r * m := by
      intro r
      by_cases hr : chi r = 0
      · simp [D, hr]
      · simp only [D, integral_const_mul, (hs r hr).2.2]
    simp_rw [he']
    rw [integral_mul_const, gm_chi_mass, one_mul]

private lemma gm_shift_summary {k : Vec3 → ℝ} {g : Phase → ℝ} {B m : ℝ}
    (hs : gmSummary (gmObs k g) B m) (q : ℝ) :
    gmSummary (gmObs k (fun z => g (z.1 - q, z.2))) B m := by
  let σ : Phase → Phase := fun z => (z.1 + -q, z.2 + 0)
  have hσ : MeasurePreserving σ volume volume := shift_mp (-q) 0
  have heq : gmObs k (fun z => g (z.1 - q, z.2)) =
      fun z => gmObs k g (σ z) := by
    funext z
    simp [gmObs, eqGas, σ, sub_eq_add_neg]
  have hshift : ∀ D : Phase → ℝ, Integrable D volume →
      (∫ z, D (σ z)) = ∫ z, D z := by
    intro D hD
    have hD' : Integrable (fun z => D (σ z)) volume :=
      hσ.integrable_comp_of_integrable hD
    change Integrable D ((volume : Measure ℝ).prod (volume : Measure Vec3)) at hD
    change Integrable (fun z => D (σ z))
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) at hD'
    change (∫ z, D (σ z) ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) =
      ∫ z, D z ∂((volume : Measure ℝ).prod (volume : Measure Vec3))
    rw [integral_prod _ hD', integral_prod _ hD]
    simpa only [σ, add_zero] using
      integral_add_right_eq_self (fun x : ℝ => ∫ v : Vec3, D (x, v)) (-q)
  rw [heq]
  refine ⟨hσ.integrable_comp_of_integrable hs.1, ?_, ?_⟩
  · exact (hshift (fun z => ‖gmObs k g z‖) hs.1.norm).le.trans hs.2.1
  · exact (hshift (gmObs k g) hs.1).trans hs.2.2

set_option maxHeartbeats 800000 in
private lemma gm_moll_test {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) {t B : ℝ} (ht : 1 ≤ t) (hB : 0 ≤ B)
    (hc : ∀ s ∈ Icc 0 t,
      Integrable (gmWeight (f s)) volume ∧
      (∫⁻ z, ‖gmWeight (f s) z‖ₑ) ≤ ENNReal.ofReal B ∧
      ∀ i, fiveMasses (f s) i = fiveMasses f₀ i)
    (i : Fin 5) :
    Integrable (gmTest (moll f t) i) volume ∧
      (∫ z, gmTest (moll f t) i z) = fiveMasses f₀ i := by
  let G : ℝ → Phase → ℝ := fun r z =>
    ∫ q : ℝ, chi q * f (t - r) (z.1 - q, z.2)
  have hG : Measurable (Function.uncurry G) := by
    let D : (ℝ × Phase) × ℝ → ℝ := fun w =>
      chi w.2 * f (t - w.1.1) (w.1.2.1 - w.2, w.1.2.2)
    have hD : Measurable D := by
      have harg : Measurable (fun w : (ℝ × Phase) × ℝ =>
          (t - w.1.1, ((w.1.2.1 - w.2, w.1.2.2) : Phase))) := by
        fun_prop
      exact (gm_chi_meas.comp measurable_snd).mul (hf.comp harg)
    exact gm_param_meas hD
  have hs : ∀ r, chi r ≠ 0 →
      gmSummary (gmObs (gmMultiplier i) (G r)) (4 * B) (fiveMasses f₀ i) := by
    intro r hr
    obtain ⟨hr₀, hr₁⟩ := gm_chi_support hr
    obtain ⟨hi, hb, hm⟩ := hc (t - r) ⟨by linarith, by linarith⟩
    have hs' := gm_test_summary hB hi hb i
    rw [hm i] at hs'
    let U : ℝ → Phase → ℝ := fun q z => f (t - r) (z.1 - q, z.2)
    have hU : Measurable (Function.uncurry U) := by
      refine hf.comp (show Measurable
        (fun w : ℝ × Phase => (t - r, (w.2.1 - w.1, w.2.2))) by fun_prop)
    exact gm_average_summary (G := U) (gm_multiplier_meas i) hU
      (fun q _ => gm_shift_summary hs' q)
  have hsum := gm_average_summary (gm_multiplier_meas i) hG hs
  have he : moll f t = gmAverage G := by
    funext z
    unfold moll gmAverage G
    apply integral_congr_ae
    filter_upwards with r
    simp only [mul_assoc, integral_const_mul]
  rw [gm_test_obs, he]
  exact ⟨hsum.1, hsum.2.2⟩

/- The mass coordinate is an increasing bijection. -/

private lemma gm_coordinate_bijective {Y ρ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hρ : ∀ x, c ≤ ρ x)
    (hY : ∀ x, HasDerivAt Y (ρ x) x) :
    Function.Bijective Y := by
  have hd : ∀ x, HasDerivAt (fun s => Y s - c * s) (ρ x - c) x := by
    intro x
    simpa only [mul_one] using
      (hY x).fun_sub ((hasDerivAt_id' x).const_mul c)
  have hmono : Monotone (fun s => Y s - c * s) := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hd x).differentiableAt
    · intro x
      rw [(hd x).deriv]
      exact sub_nonneg.mpr (hρ x)
  have hle : ∀ x y, x ≤ y → c * (y - x) ≤ Y y - Y x := by
    intro x y hxy
    have h := hmono hxy
    dsimp only at h
    linarith
  have hstrict : StrictMono Y := by
    intro x y hxy
    have hpos := mul_pos hc (sub_pos.mpr hxy)
    linarith [hle x y hxy.le]
  refine ⟨hstrict.injective, ?_⟩
  intro y
  let R := |y - Y 0| / c
  have hR : 0 ≤ R := div_nonneg (abs_nonneg _) hc.le
  have he : c * R = |y - Y 0| := by
    unfold R
    field_simp
  have hl : Y (-R) ≤ y := by
    have h := hle (-R) 0 (neg_nonpos.mpr hR)
    linarith [neg_le_abs (y - Y 0)]
  have hr : y ≤ Y R := by
    have h := hle 0 R hR
    linarith [le_abs_self (y - Y 0)]
  have hcont : Continuous Y := continuous_iff_continuousAt.mpr
    (fun x => (hY x).continuousAt)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    (show -R ≤ R by linarith) hcont.continuousOn
    (show y ∈ Icc (Y (-R)) (Y R) from ⟨hl, hr⟩)
  exact ⟨x, hx⟩

private lemma gm_coordinate_integral {Y ρ : ℝ → ℝ}
    (hρ : ∀ x, 0 < ρ x)
    (hY : ∀ x, HasDerivAt Y (ρ x) x)
    (hb : Function.Bijective Y) (g : ℝ → ℝ)
    (hi : Integrable (fun x => ρ x * g (Y x)) volume) :
    Integrable g volume ∧ (∫ y, g y) = ∫ x, ρ x * g (Y x) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Y (ρ x) univ x :=
    fun x _ => (hY x).hasDerivWithinAt
  have hinj : InjOn Y univ := hb.1.injOn
  have him : Y '' univ = univ := by
    rw [image_univ, hb.2.range_eq]
  have habs : ∀ x, |ρ x| = ρ x := fun x => abs_of_pos (hρ x)
  have hint : IntegrableOn g (Y '' univ) volume ↔
      IntegrableOn (fun x => |ρ x| • g (Y x)) univ volume := by
    exact integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj g
  have he : (∫ y in Y '' univ, g y) =
      ∫ x in (univ : Set ℝ), |ρ x| • g (Y x) := by
    exact integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj g
  simp only [him, integrableOn_univ, setIntegral_univ, habs, smul_eq_mul] at hint he
  exact ⟨hint.mpr hi, he⟩

/- The derivative of the mean velocity in mass coordinates. -/

private lemma gm_velocity_derivative {Y ρ j u : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hρ : ∀ x, c ≤ ρ x)
    (hY : ∀ x, HasDerivAt Y (ρ x) x)
    (hb : Function.Bijective Y)
    (hr : Differentiable ℝ ρ) (hj : Differentiable ℝ j)
    (hir : Integrable (deriv ρ) volume)
    (hij : Integrable (deriv j) volume)
    (hu : Differentiable ℝ u) (hM : ∀ y, |u y| ≤ M)
    (he : ∀ x, j x = ρ x * u (Y x)) :
    Integrable (deriv u) volume := by
  have hp : ∀ x, 0 < ρ x := fun x => hc.trans_le (hρ x)
  have hcont : Continuous Y := continuous_iff_continuousAt.mpr
    (fun x => (hY x).continuousAt)
  have hprod : ∀ x, deriv j x =
      deriv ρ x * u (Y x) + ρ x * (deriv u (Y x) * ρ x) := by
    intro x
    have hd := (hr x).hasDerivAt.mul ((hu (Y x)).hasDerivAt.comp x (hY x))
    rw [show j = (fun s => ρ s * u (Y s)) from funext he]
    exact hd.deriv
  have hbound : ∀ x, ‖ρ x * deriv u (Y x)‖ ≤
      (‖deriv j x‖ + ‖deriv ρ x‖ * M) * c⁻¹ := by
    intro x
    have hid : ρ x * deriv u (Y x) =
        (deriv j x - deriv ρ x * u (Y x)) / ρ x := by
      rw [eq_div_iff (hp x).ne', hprod x]
      ring
    have hnum : |deriv j x - deriv ρ x * u (Y x)| ≤
        |deriv j x| + |deriv ρ x| * M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (hM (Y x)) (abs_nonneg _)) _
    simp only [Real.norm_eq_abs]
    rw [hid, abs_div, abs_of_pos (hp x), div_eq_mul_inv]
    have hinv : (ρ x)⁻¹ ≤ c⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hc (hρ x)
    exact mul_le_mul hnum hinv
      (inv_nonneg.mpr (hp x).le) ((abs_nonneg _).trans hnum)
  have hi : Integrable (fun x => ρ x * deriv u (Y x)) volume := by
    refine ((hij.norm.add (hir.norm.mul_const M)).mul_const c⁻¹).mono'
      (hr.continuous.measurable.mul
        ((measurable_deriv u).comp hcont.measurable)).aestronglyMeasurable ?_
    exact Eventually.of_forall hbound
  exact (gm_coordinate_integral hp hY hb (deriv u) hi).1

/- The thermodynamic specific volume is the reciprocal density. -/

private lemma gm_tau_density {V : FluidPar} (hV : IsGasPar V)
    {F : Flow} {t y ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ)
    (hp : F.p t y = ρ * θ)
    (hs : F.S t y = 3 / 2 * Real.log θ - Real.log ρ) :
    F.τ V t y = ρ⁻¹ := by
  have hp' : 0 < F.p t y := hp.symm ▸ mul_pos hρ hθ
  rw [gm_tau_exp hV F t y hp', hp, hs, Real.log_mul hρ.ne' hθ.ne']
  rw [show -3 / 5 * (Real.log ρ + Real.log θ) +
      2 / 5 * (3 / 2 * Real.log θ - Real.log ρ) = -Real.log ρ by ring]
  rw [Real.exp_neg, Real.exp_log hρ]

private lemma gm_mass_fiber {a t : ℝ} {f : ℝ → Phase → ℝ}
    (hinj : Function.Injective (massY a f t)) (x : ℝ) :
    gasAt a f t (massY a f t x) = fun v => moll f t (x, v) := by
  have hx : posX a f t (massY a f t x) = x := by
    unfold posX
    exact Function.leftInverse_invFun hinj x
  unfold gasAt
  rw [hx]

private noncomputable def gmDensity (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  dens (fun v => moll f t (x, v))

private noncomputable def gmMomentum (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  gmDensity f t x * meanV (fun v => moll f t (x, v)) 0

private def gmCell (g : Vec3 → ℝ) : Prop :=
  let D := fun v => g v - stdGas v
  Integrable D volume ∧
  (∀ j : Fin 3, Integrable (fun v => D v * v j) volume) ∧
  Integrable (fun v => D v * ‖v‖ ^ 2) volume ∧
  (∫ v, D v) = dens g - 1 ∧
  (∀ j : Fin 3, (∫ v, D v * v j) = dens g * meanV g j) ∧
  (∫ v, D v * ‖v‖ ^ 2) =
    3 * (dens g * tempV g - 1) + dens g * ‖meanV g‖ ^ 2

private lemma gm_energy_cell {V : FluidPar} {F : Flow} {t y : ℝ}
    {g : Vec3 → ℝ} (hρ : 0 < dens g)
    (hu : F.u t y = meanV g 0)
    (hw₁ : F.w₁ t y = meanV g 1)
    (hw₂ : F.w₂ t y = meanV g 2)
    (hp : F.p t y = dens g * tempV g)
    (hτ : F.τ V t y = (dens g)⁻¹) :
    dens g * gmEnergy V F t y =
      3 * (dens g * tempV g - 1) + dens g * ‖meanV g‖ ^ 2 := by
  have hk : gmKinetic F t y = ‖meanV g‖ ^ 2 := by
    simp only [gmKinetic, hu, hw₁, hw₂, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  rw [gmEnergy, hk, hp, hτ]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
private lemma gm_cell_moment {V : FluidPar} (hV : IsGasPar V)
    {a t : ℝ} {f : ℝ → Phase → ℝ}
    (hinj : Function.Injective (massY a f t)) (x : ℝ)
    (hρ : 0 < gmDensity f t x)
    (hθ : 0 < tempV (fun v => moll f t (x, v)))
    (hcell : gmCell (fun v => moll f t (x, v))) (i : Fin 5) :
    gmDensity f t x * gmMoment V (gasFlow V a f) i t (massY a f t x) =
      ∫ v : Vec3, gmTest (moll f t) i (x, v) := by
  let g : Vec3 → ℝ := fun v => moll f t (x, v)
  let F := gasFlow V a f
  let y := massY a f t x
  let D := fun v => g v - stdGas v
  have hg : gasAt a f t y = g := gm_mass_fiber hinj x
  have hr : 0 < dens g := hρ
  have ht : 0 < tempV g := hθ
  have hu : F.u t y = meanV g 0 := by
    change meanV (gasAt a f t y) 0 = _
    rw [hg]
  have hw₁ : F.w₁ t y = meanV g 1 := by
    change meanV (gasAt a f t y) 1 = _
    rw [hg]
  have hw₂ : F.w₂ t y = meanV g 2 := by
    change meanV (gasAt a f t y) 2 = _
    rw [hg]
  have hp : F.p t y = dens g * tempV g := by
    change dens (gasAt a f t y) * tempV (gasAt a f t y) = _
    rw [hg]
  have hs : F.S t y = 3 / 2 * Real.log (tempV g) - Real.log (dens g) := by
    change 3 / 2 * Real.log (tempV (gasAt a f t y)) -
      Real.log (dens (gasAt a f t y)) = _
    rw [hg]
  have hτ := gm_tau_density hV hr ht hp hs
  have henergy := gm_energy_cell hr hu hw₁ hw₂ hp hτ
  obtain ⟨hd, hj, he, hd', hj', he'⟩ := hcell
  have hd₀ : (∫ v, D v) = dens g - 1 := hd'
  have hj₀ : ∀ j : Fin 3, (∫ v, D v * v j) = dens g * meanV g j := hj'
  have he₀ : (∫ v, D v * ‖v‖ ^ 2) = dens g * gmEnergy V F t y :=
    he'.trans henergy.symm
  have hmass : dens g * (1 - F.τ V t y) = dens g - 1 := by
    rw [hτ, mul_sub, mul_one, mul_inv_cancel₀ hr.ne']
  change dens g * gmMoment V F i t y = _
  fin_cases i
  · change dens g * (F.u t y + Real.sqrt (5 / 3) / 5 * gmEnergy V F t y) =
      ∫ v, D v * v 0 + Real.sqrt (5 / 3) / 5 * (D v * ‖v‖ ^ 2)
    rw [integral_add (hj 0) (he.const_mul _), integral_const_mul, hj₀, he₀, hu]
    ring
  · change dens g * (F.u t y - Real.sqrt (5 / 3) / 5 * gmEnergy V F t y) =
      ∫ v, D v * v 0 - Real.sqrt (5 / 3) / 5 * (D v * ‖v‖ ^ 2)
    rw [integral_sub (hj 0) (he.const_mul _), integral_const_mul, hj₀, he₀, hu]
    ring
  · change dens g * ((gmEnergy V F t y - 5 * (1 - F.τ V t y)) / 2) =
      ∫ v, (1 / 2) * (D v * ‖v‖ ^ 2) - (5 / 2) * D v
    rw [integral_sub (he.const_mul _) (hd.const_mul _),
      integral_const_mul, integral_const_mul, he₀, hd₀]
    linarith only [hmass]
  · change dens g * F.w₁ t y = ∫ v, D v * v 1
    rw [hw₁, hj₀]
  · change dens g * F.w₂ t y = ∫ v, D v * v 2
    rw [hw₂, hj₀]

/- Spatial regularity of the two mollified conserved densities. -/

private lemma gm_moll_regular (H : CitedInputs) {p a : ℝ}
    (hp : 6 < p) (ha : 1 ≤ a)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (hi : Integrable (gmWeight f₀) volume)
    (hc : ∀ b ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 b,
      Integrable (gmWeight (f s)) volume ∧
      (∫⁻ z, ‖gmWeight (f s) z‖ₑ) ≤ ENNReal.ofReal B) :
    ∀ᶠ t in atTop, ∃ c > (0 : ℝ),
      (∀ x, c ≤ gmDensity f t x) ∧
      (∀ x, HasDerivAt (massY a f t) (gmDensity f t x) x) ∧
      Differentiable ℝ (gmDensity f t) ∧
      Differentiable ℝ (gmMomentum f t) ∧
      Integrable (deriv (gmDensity f t)) volume ∧
      Integrable (deriv (gmMomentum f t)) volume ∧
      ∀ x, 0 < tempV (fun v => moll f t (x, v)) ∧
        gmCell (fun v => moll f t (x, v)) := by
  obtain ⟨P, hP, hPn⟩ := gm_real_bound hn
  obtain ⟨h, hh, hhe⟩ :=
    gm_real_bound (entropy_of_integrable hp hm h0 hn hi)
  obtain ⟨A, _, hr⟩ := gm_rate H hp hP hh hf hPn hhe hi
  have hc' : ∀ b ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 b,
      (∫⁻ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * (f s z - eqGas 1 0 1 z)‖ₑ) ≤ ENNReal.ofReal B := by
    intro b hb
    obtain ⟨B, hB, hs⟩ := hc b hb
    exact ⟨B, hB, fun s hs' => (hs s hs').2⟩
  filter_upwards [GM.moll_regular hp hf hr hc' a] with t ht
  exact ⟨1 / 2, by norm_num, ht⟩

private lemma gm_mass_change (H : CitedInputs) {V : FluidPar}
    (hV : IsGasPar V) {p a C T : ℝ} (hp : 6 < p) (ha : 1 ≤ a)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (hi : Integrable (gmWeight f₀) volume)
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow V C T (gasFlow V a f) Jst)
    (hc : ∀ b ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 b,
      Integrable (gmWeight (f s)) volume ∧
      (∫⁻ z, ‖gmWeight (f s) z‖ₑ) ≤ ENNReal.ofReal B) :
    ∀ᶠ t in atTop,
      Integrable (dy (gasFlow V a f).u t) volume ∧
      ∀ i, Integrable (gmTest (moll f t) i) volume →
        Integrable (gmMoment V (gasFlow V a f) i t) volume ∧
        (∫ y, gmMoment V (gasFlow V a f) i t y) =
          ∫ x : ℝ, ∫ v : Vec3, gmTest (moll f t) i (x, v) := by
  have hreg := gm_moll_regular H hp ha hf hm h0 hn hi hc
  filter_upwards [hreg, eventually_ge_atTop T] with t ht htT
  obtain ⟨c, hc₀, hr, hY, hdr, hdj, hir, hij, hcell⟩ := ht
  let F := gasFlow V a f
  let Y := massY a f t
  let ρ := gmDensity f t
  have hpos : ∀ x, 0 < ρ x := fun x => hc₀.trans_le (hr x)
  have hb : Function.Bijective Y := gm_coordinate_bijective hc₀ hr hY
  have ht' : t ∈ Ioi (T - 1) := mem_Ioi.mpr (by linarith)
  have hu : Differentiable ℝ (F.u t) :=
    (gm_tame_slice hF.solves.isOpen hF.solves.tame_u ht').1
  have hsize : ∀ y, |F.u t y| ≤ C * t ^ (-(1 / 4) : ℝ) := by
    intro y
    have hJ : 0 ≤ Jst t y :=
      le_trans (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _)
        (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _)) (hF.J_le t htT y)
    exact (gm_components F t y).2.2.1.trans
      ((le_add_of_nonneg_right hJ).trans (hF.size t htT y))
  have he : ∀ x, gmMomentum f t x = ρ x * F.u t (Y x) := by
    intro x
    change gmDensity f t x * meanV (fun v => moll f t (x, v)) 0 =
      gmDensity f t x * meanV (gasAt a f t (massY a f t x)) 0
    rw [gm_mass_fiber hb.1 x]
  refine ⟨gm_velocity_derivative hc₀ hr hY hb hdr hdj hir hij hu hsize he, ?_⟩
  intro i hi'
  have heq : (fun x => ρ x * gmMoment V F i t (Y x)) =
      (fun x : ℝ => ∫ v : Vec3, gmTest (moll f t) i (x, v)) := by
    funext x
    exact gm_cell_moment hV hb.1 x (hpos x) (hcell x).1 (hcell x).2 i
  have hint : Integrable (fun x => ρ x * gmMoment V F i t (Y x)) volume := by
    rw [heq]
    exact gm_project hi'
  obtain ⟨hint', hval⟩ := gm_coordinate_integral hpos hY hb
    (gmMoment V F i t) hint
  exact ⟨hint', hval.trans (congrArg (fun g : ℝ → ℝ => ∫ x, g x) heq)⟩

private lemma gm_mean_moments (H : CitedInputs) {V : FluidPar}
    (hV : IsGasPar V) {p a C T : ℝ} (hp : 6 < p) (ha : 1 ≤ a)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (hi : Integrable (gmWeight f₀) volume)
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow V C T (gasFlow V a f) Jst)
    (hc : ∀ b ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 b,
      Integrable (gmWeight (f s)) volume ∧
      (∫⁻ z, ‖gmWeight (f s) z‖ₑ) ≤ ENNReal.ofReal B ∧
      ∀ i, fiveMasses (f s) i = fiveMasses f₀ i) :
    ∀ᶠ t in atTop,
      Integrable ((gasFlow V a f).u t) volume ∧
      Integrable (dy (gasFlow V a f).u t) volume ∧
      ∀ i, Integrable (gmMoment V (gasFlow V a f) i t) volume ∧
        (∫ y, gmMoment V (gasFlow V a f) i t y) = fiveMasses f₀ i := by
  have hc' : ∀ b ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc 0 b,
      Integrable (gmWeight (f s)) volume ∧
      (∫⁻ z, ‖gmWeight (f s) z‖ₑ) ≤ ENNReal.ofReal B := by
    intro b hb
    obtain ⟨B, hB, h⟩ := hc b hb
    exact ⟨B, hB, fun s hs => ⟨(h s hs).1, (h s hs).2.1⟩⟩
  have hchange := gm_mass_change H hV hp ha hf hm h0 hn hi hF hc'
  filter_upwards [hchange, eventually_ge_atTop (1 : ℝ)] with t ht ht₁
  obtain ⟨B, hB, hb⟩ := hc t (by linarith)
  have hmoment : ∀ i, Integrable (gmMoment V (gasFlow V a f) i t) volume ∧
      (∫ y, gmMoment V (gasFlow V a f) i t y) = fiveMasses f₀ i := by
    intro i
    obtain ⟨hi', hm'⟩ := gm_moll_test hf.meas ht₁ hB hb i
    obtain ⟨hint, heq⟩ := ht.2 i hi'
    refine ⟨hint, heq.trans ?_⟩
    change Integrable (gmTest (moll f t) i)
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) at hi'
    exact (integral_prod _ hi').symm.trans hm'
  refine ⟨?_, ht.1, hmoment⟩
  have hu := ((hmoment 0).1.add (hmoment 1).1).const_mul (1 / 2 : ℝ)
  refine hu.congr ?_
  filter_upwards with y
  change (1 / 2 : ℝ) * (gmMoment V (gasFlow V a f) 0 t y +
    gmMoment V (gasFlow V a f) 1 t y) = (gasFlow V a f).u t y
  norm_num [gmMoment]
  <;> ring

/- Changing the origin of the mass coordinate translates the waves. -/

private lemma gm_invFun_fiber {g h : ℝ → ℝ} {x y : ℝ}
    (he : ∀ z, g z = x ↔ h z = y) :
    Function.invFun g x = Function.invFun h y := by
  classical
  have hp : (fun z => g z = x) = (fun z => h z = y) :=
    funext fun z => propext (he z)
  let pick (p : ℝ → Prop) : ℝ :=
    if h : ∃ z, p z then Classical.choose h else Classical.arbitrary ℝ
  exact congrArg pick hp

private lemma gm_deriv_translate (u : ℝ → ℝ) (b y : ℝ) :
    deriv (fun x => u (b + x)) y = deriv u (b + y) := by
  by_cases hd : DifferentiableAt ℝ u (b + y)
  · have h := hd.hasDerivAt.comp y ((hasDerivAt_id' y).const_add b)
    simp only [Function.comp_def, mul_one, one_mul] at h
    exact h.deriv
  · have hn : ¬ DifferentiableAt ℝ (fun x => u (b + x)) y := by
      intro hx
      apply hd
      have hx' : DifferentiableAt ℝ (fun x => u (b + x)) (-b + (b + y)) := by
        rwa [neg_add_cancel_left]
      have hc := hx'.comp (b + y)
        (show DifferentiableAt ℝ (fun x : ℝ => -b + x) (b + y) by fun_prop)
      simp only [Function.comp_def, add_neg_cancel_left] at hc
      exact hc
    rw [deriv_zero_of_not_differentiableAt hn, deriv_zero_of_not_differentiableAt hd]

private lemma gm_gas_origin (f : ℝ → Phase → ℝ) (a ts t : ℝ) :
    ∃ b : ℝ, ∀ y, gasAt ts f t y = gasAt a f t (b + y) := by
  let b := massY a f t 0 - massY ts f t 0
  have he : ∀ x, massY a f t x = b + massY ts f t x := by
    intro x
    unfold b massY
    ring
  refine ⟨b, ?_⟩
  intro y
  have hx : posX ts f t y = posX a f t (b + y) := by
    unfold posX
    apply gm_invFun_fiber
    intro x
    rw [he x, add_right_inj]
  unfold gasAt
  rw [hx]

private lemma gm_origin (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V)
    {p a ts : ℝ} (hp : 6 < p) (ha : 1 ≤ a) (hts : 1 ≤ ts)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (hi : Integrable (gmWeight f₀) volume) :
    ∀ᶠ t in atTop, ∃ b : ℝ, ∀ i y,
      (gasFlow V ts f).z V i t y = (gasFlow V a f).z V i t (b + y) := by
  apply Eventually.of_forall
  intro t
  obtain ⟨b, hb⟩ := gm_gas_origin f a ts t
  have hu : (gasFlow V ts f).u t = fun y => (gasFlow V a f).u t (b + y) := by
    funext y
    change meanV (gasAt ts f t y) 0 = meanV (gasAt a f t (b + y)) 0
    rw [hb y]
  have hdu : ∀ y, dy (gasFlow V ts f).u t y = dy (gasFlow V a f).u t (b + y) := by
    intro y
    unfold dy
    rw [hu]
    exact gm_deriv_translate _ _ _
  refine ⟨b, ?_⟩
  intro i y
  fin_cases i <;> simp only [Flow.z, Flow.St, hdu] <;>
    simp [Flow.τ, gasFlow, hb]

private lemma gm_wave_estimate {V : FluidPar} (hV : IsGasPar V)
    {F : Flow} {I : Set ℝ} (hF : F.Solves V I) {t : ℝ} (ht : t ∈ I)
    (hsmall : ∀ y, F.absU t y ≤ 1 / 4)
    (hu : Integrable (F.u t) volume)
    (hdu : Integrable (dy F.u t) volume)
    {m : Fin 5 → ℝ}
    (hm : ∀ i, Integrable (gmMoment V F i t) volume ∧
      (∫ y, gmMoment V F i t y) = m i)
    (i : Fin 5) :
    Integrable (F.z V i t) volume ∧
      |(∫ y, F.z V i t y) - m i| ≤ |gmCoeff i| * (22 * sq F.absU t) := by
  obtain ⟨hd, hbound⟩ := gm_defect_integral hV hF ht hsmall (hm 2).1
  have hzero : (∫ y, dy F.u t y) = 0 :=
    gm_deriv_zero (gm_tame_slice hF.isOpen hF.tame_u ht).1 hu hdu
  have hi := (hm i).1
  have hc := hd.const_mul (gmCoeff i)
  have hv := hdu.const_mul (gmDerivCoeff V i)
  rw [gm_z_identity hV F i t]
  refine ⟨(hi.add hc).add hv, ?_⟩
  have hi' : Integrable (fun y => gmMoment V F i t y +
      gmCoeff i * gmDefect V F t y) volume := hi.add hc
  change |(∫ y, (gmMoment V F i t y + gmCoeff i * gmDefect V F t y) +
    gmDerivCoeff V i * dy F.u t y) - m i| ≤ _
  rw [integral_add hi' hv, integral_add hi hc,
    integral_const_mul, integral_const_mul, (hm i).2, hzero, mul_zero,
    add_zero, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

private lemma gm_limit {F : Flow} {V : FluidPar} {m : Fin 5 → ℝ}
    (he : Tendsto (fun t => sq F.absU t) atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, ∀ i,
      |(∫ y, F.z V i t y) - m i| ≤ |gmCoeff i| * (22 * sq F.absU t)) :
    ∀ i, Tendsto (fun t => ∫ y, F.z V i t y) atTop (𝓝 (m i)) := by
  intro i
  have hl : Tendsto (fun t => |gmCoeff i| * (22 * sq F.absU t)) atTop (𝓝 0) := by
    simpa using (he.const_mul 22).const_mul |gmCoeff i|
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hb, hl.eventually (Iio_mem_nhds hε)] with t ht hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (ht i) hlt

private lemma gm_transfer {F G : Flow} {V : FluidPar} {m : Fin 5 → ℝ}
    (hi : ∀ᶠ t in atTop, ∀ i, Integrable (F.z V i t) volume)
    (hl : ∀ i, Tendsto (fun t => ∫ y, F.z V i t y) atTop (𝓝 (m i)))
    (hshift : ∀ᶠ t in atTop, ∃ b : ℝ, ∀ i y,
      G.z V i t y = F.z V i t (b + y)) :
    (∀ᶠ t in atTop, ∀ i, Integrable (G.z V i t) volume) ∧
      ∀ i, Tendsto (fun t => ∫ y, G.z V i t y) atTop (𝓝 (m i)) := by
  constructor
  · filter_upwards [hi, hshift] with t ht hs
    obtain ⟨b, hb⟩ := hs
    intro i
    have heq : G.z V i t = fun y => F.z V i t (b + y) := funext (hb i)
    rw [heq]
    exact gm_translate_integrable (ht i) b
  · intro i
    refine (hl i).congr' ?_
    filter_upwards [hshift] with t hs
    obtain ⟨b, hb⟩ := hs
    have heq : G.z V i t = fun y => F.z V i t (b + y) := funext (hb i)
    rw [heq]
    exact (integral_add_left_eq_self (F.z V i t) b).symm

/-- **The five numbers (7.6):** for integrable data the five waves of the fluid are integrable at late times, and their integrals converge to the five numbers of the datum. -/
theorem gas_masses (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p ts : ℝ} (hp : 6 < p) (hts : 1 ≤ ts) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) :
    (∀ᶠ t in atTop, ∀ i, Integrable ((gasFlow V ts f).z V i t) volume) ∧
      ∀ i, Tendsto (fun t => ∫ y, (gasFlow V ts f).z V i t y) atTop (𝓝 (fiveMasses f₀ i)) := by
  obtain ⟨a, ha, C, _, T, Jst, hF, he, hsmall⟩ :=
    gm_late_energy H hV hp hf hm h0 hn hi
  have hc := gm_conservation hp hf hi
  have hmean := gm_mean_moments H hV hp ha hf hm h0 hn hi hF hc
  have hest : ∀ᶠ t in atTop, ∀ i,
      Integrable ((gasFlow V a f).z V i t) volume ∧
      |(∫ y, (gasFlow V a f).z V i t y) - fiveMasses f₀ i| ≤
        |gmCoeff i| * (22 * sq (gasFlow V a f).absU t) := by
    filter_upwards [eventually_ge_atTop T, hsmall, hmean] with t ht hs hmom
    have ht' : t ∈ Ioi (T - 1) := by
      exact mem_Ioi.mpr (by linarith)
    exact gm_wave_estimate hV hF.solves ht' hs hmom.1 hmom.2.1 hmom.2.2
  have hint : ∀ᶠ t in atTop, ∀ i, Integrable ((gasFlow V a f).z V i t) volume :=
    hest.mono fun _ ht i => (ht i).1
  have hlim := gm_limit (V := V) (m := fiveMasses f₀) he
    (hest.mono fun _ ht i => (ht i).2)
  exact gm_transfer hint hlim (gm_origin H hV hp ha hts hf hm h0 hn hi)

end DiffusionWaves
