-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLate
public import DiffusionWaves.Kinetic.GasQuiet
public import DiffusionWaves.Kinetic.GasLeFluid

public import DiffusionWaves.Kinetic.ExcessAuxA

import GasFollowsEuler.Steps.EntropyCutoffAuxB

import GasFollowsEuler.Steps.TestBalance

import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.MeasureTheory.Group.Integral

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The excess of mass, momentum and energy in every interval of `x` is at most `K₀`, the hypothesis (6.1). -/
def ExcessBound (K₀ : ℝ) (f₀ M : Phase → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ < x₂ → |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v))| ≤ K₀ ∧
    (∀ i : Fin 3, |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v)) * v i| ≤ K₀) ∧
    |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v)) * ‖v‖ ^ 2| ≤ K₀

private def exBound (g : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ a b : ℝ, |∫ x in a..b, g x| ≤ B

private noncomputable def exRho (G : Phase → ℝ) (x : ℝ) : ℝ :=
  dens (fun v => G (x, v))

private noncomputable def exMom (G : Phase → ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  exRho G x * meanV (fun v => G (x, v)) i

private noncomputable def exEnergy (G : Phase → ℝ) (x : ℝ) : ℝ :=
  ∫ v : Vec3, (G (x, v) - stdGas v) * ‖v‖ ^ 2

private noncomputable def exEntropy (G : Phase → ℝ) (x : ℝ) : ℝ :=
  exRho G x * gasEnt (fun v => G (x, v))

private noncomputable def exDefect (G : Phase → ℝ) (x : ℝ) : ℝ :=
  exEnergy G x - 5 * (exRho G x - 1) - 2 * exEntropy G x

private lemma ex_ordered {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a b : ℝ, a < b → |∫ x in a..b, g x| ≤ B) :
    exBound g B := by
  intro a b
  rcases lt_trichotomy a b with hab | hab | hab
  · exact h a b hab
  · subst b
    simpa using hB
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact h b a hab

private lemma ex_neg {g : ℝ → ℝ} {B : ℝ} (h : exBound g B) :
    exBound (fun x => -g x) B := by
  intro a b
  rw [intervalIntegral.integral_neg, abs_neg]
  exact h a b

private lemma ex_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private lemma ex_uniform (H : CitedInputs) {p P h : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) :
    ∃ W ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
      ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  obtain ⟨D, hD, D', _, hnorm⟩ :=
    theorem_2_2 H (ρ := 1) (θ := 1) hp zero_lt_one zero_lt_one hh.le
  refine ⟨D * max 1 P, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hD (le_max_left _ _)
  intro f f₀ hf hf₀ he t ht
  refine ((hnorm f f₀ hf he).1 t ht).trans ?_
  rw [ENNReal.ofReal_mul (by linarith : 0 ≤ D)]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 P) := by
    simpa using ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) P)
  exact mul_le_mul_of_nonneg_left
    (max_le h1 (hf₀.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))) bot_le

private lemma ex_restrict {p T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    IsSolution 1 p 0 (Icc 0 T) f f₀ ∧
      relEnt (f 0) (eqGas 1 0 1) = relEnt f₀ (eqGas 1 0 1) := by
  constructor
  · refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1,
      fun t ht => hf.bounded t ht.1, hf.init, ?_⟩
    filter_upwards [hf.mild] with z hz
    intro t ht
    exact hz t ht.1
  · unfold relEnt
    apply lintegral_congr_ae
    filter_upwards [hf.init] with z hz
    rw [hz]

private lemma ex_entropy_time {p T h : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h) :
    ∀ t ∈ Icc (0 : ℝ) T, relEnt (f t) (eqGas 1 0 1) ≤ ENNReal.ofReal h := by
  obtain ⟨hf', hinit⟩ := ex_restrict hT hf
  intro t ht
  have hl := entropy_line (ρ := 1) (θ := 1) hp zero_lt_one zero_lt_one
    hf' (a := 0) le_rfl ht.1 ht.2
  rw [hinit] at hl
  exact (le_add_right le_rfl).trans (hl.trans he)

private def exTest (φ : Vec3 → ℝ) : Prop :=
  φ = (fun _ => 1) ∨ (∃ i : Fin 3, φ = (fun v => v i)) ∨
    φ = (fun v => ‖v‖ ^ 2)

private noncomputable def exDiff (G : Phase → ℝ) (φ : Vec3 → ℝ) (x : ℝ) : ℝ :=
  ∫ v, (G (x, v) - stdGas v) * φ v

private lemma ex_test_growth {φ : Vec3 → ℝ} (hφ : exTest φ) :
    Measurable φ ∧ ∀ v, |φ v| ≤ ang v ^ 2 ∧ |φ v| ≤ 1 + ‖v‖ ^ 2 := by
  rcases hφ with rfl | ⟨i, rfl⟩ | rfl
  · refine ⟨measurable_const, fun v => ?_⟩
    rw [abs_one]
    constructor
    · nlinarith [one_le_ang v]
    · nlinarith [sq_nonneg ‖v‖]
  · refine ⟨by fun_prop, fun v => ?_⟩
    have hi : |v i| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    constructor
    · exact (ec_coord_le v i).trans (by nlinarith [one_le_ang v])
    · nlinarith [sq_nonneg (‖v‖ - 1)]
  · refine ⟨by fun_prop, fun v => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    constructor
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_ang v) _
    · linarith

private noncomputable def exRaw (G : Phase → ℝ) (φ : Vec3 → ℝ) (x : ℝ) : ℝ :=
  ∫ v, G (x, v) * φ v

/-- The weak conservation law for a spatial test of total variation at most two. -/
private lemma ex_weak (H : CitedInputs) {p W : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ L ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      ∀ φ, exTest φ → ∀ t ≥ 0, ∀ χ : ℝ → ℝ,
        ContDiff ℝ 1 χ → HasCompactSupport χ → (∫ x, |deriv χ x|) ≤ 2 →
        |(∫ x, χ x * exRaw (f t) φ x) -
          (∫ x, χ x * exRaw (f 0) φ x)| ≤ L * t := by
  have hw₀ : 0 ≤ W := zero_le_one.trans hW
  refine ⟨2 * ∫ v : Vec3, W * ang v ^ (-(p - 3)), ?_, ?_⟩
  · exact mul_nonneg zero_le_two
      (integral_nonneg fun v => mul_nonneg hw₀ (ec_rpow_nonneg _ v))
  intro f f₀ hf hw φ hφ t ht χ hc hs hv
  have hi : ExcessAux.Inv φ := by
    rcases hφ with rfl | ⟨i, rfl⟩ | rfl
    · exact ExcessAux.inv_one
    · exact ExcessAux.inv_coord i
    · exact ExcessAux.inv_sq
  exact hi.weak hp hw₀ hf hw ht hc hs hv

private lemma ex_diff_init {p : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (φ : Vec3 → ℝ)
    {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, exDiff (f 0) φ x) =
      ∫ x in a..b, exDiff f₀ φ x := by
  have hinit : ∀ᵐ z : Phase ∂volume.prod volume, f 0 z = f₀ z := by
    rw [← Measure.volume_eq_prod]
    exact hf.init
  rw [intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hinit] with x hx
  unfold exDiff
  apply integral_congr_ae
  filter_upwards [hx] with v hv
  rw [hv]

private lemma ex_chi :
    Measurable chi ∧ Integrable chi volume ∧
    (∀ x, 0 ≤ chi x) ∧ (∫ x, chi x) = 1 ∧
    (∀ x, chi x ≠ 0 → x ∈ Icc (0 : ℝ) 1) := by
  have hm : Measurable chi := by
    unfold chi ContDiffBump.normed
    exact chiB.continuous.measurable.div measurable_const
  have hi : (∫ x, chi x) = 1 := by
    exact chiB.integral_normed (μ := volume)
  have hnonneg : ∀ x, 0 ≤ chi x := by
    intro x
    unfold chi ContDiffBump.normed
    apply div_nonneg
    · exact chiB.nonneg
    · apply integral_nonneg
      intro y
      exact chiB.nonneg
  refine ⟨hm, chiB.integrable_normed, hnonneg, hi, ?_⟩
  intro x hx
  have hs : x ∈ Function.support (fun y => chiB y) := by
    intro hz
    apply hx
    unfold chi ContDiffBump.normed
    change chiB x = 0 at hz
    rw [hz, zero_div]
  rw [chiB.support_eq, Metric.mem_ball, Real.dist_eq] at hs
  change |x - 1 / 2| < 1 / 4 at hs
  obtain ⟨ha, hb⟩ := abs_lt.mp hs
  constructor <;> linarith

private lemma ex_chi_time {T : ℝ} (hT : 1 ≤ T) {r : ℝ}
    (hr : chi r ≠ 0) : T - r ∈ Icc (0 : ℝ) T := by
  obtain ⟨ha, hb⟩ := ex_chi.2.2.2.2 r hr
  constructor <;> linarith

private lemma ex_chi_mass :
    (∫⁻ x, ENNReal.ofReal (chi x)) = 1 := by
  obtain ⟨_, hi, hn, hm, _⟩ := ex_chi
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall hn), hm, ENNReal.ofReal_one]

private lemma ex_chi_average {B : ℝ} {g : ℝ → ℝ}
    (hg : ∀ r, chi r ≠ 0 → |g r| ≤ B) :
    |∫ r, chi r * g r| ≤ B := by
  obtain ⟨_, hi, hn, hm, _⟩ := ex_chi
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ r, chi r * B := by
      refine norm_integral_le_of_norm_le (hi.mul_const B) ?_
      apply Eventually.of_forall
      intro r
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn r)]
      by_cases hr : chi r = 0
      · simp [hr]
      · exact mul_le_mul_of_nonneg_left (hg r hr) (hn r)
    _ = B := by rw [integral_mul_const, hm, one_mul]

private def exAverages (T : ℝ) (k : ℝ → ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    (∫ x in a..b, k x) =
      ∫ r, chi r * ∫ q, chi q * ∫ x in (a - q)..(b - q), g (T - r) x

private lemma ex_average_bound {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    {k : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (ha : exAverages T k g)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, ∀ a b : ℝ, a < b →
      |∫ x in a..b, g t x| ≤ B) :
    exBound k B := by
  apply ex_ordered hB
  intro a b hab
  rw [ha a b hab]
  apply ex_chi_average
  intro r hr
  apply ex_chi_average
  intro q _
  exact hg (T - r) (ex_chi_time hT hr) (a - q) (b - q)
    (sub_lt_sub_right hab q)

private lemma ex_moll_nonneg {p T : ℝ} (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    ∀ z, 0 ≤ moll f T z := by
  have hn := ex_chi.2.2.1
  intro z
  unfold moll
  apply integral_nonneg
  intro r
  apply integral_nonneg
  intro q
  by_cases hr : chi r = 0
  · simp [hr]
  · exact mul_nonneg (mul_nonneg (hn r) (hn q))
      (hf.nonneg (T - r) (ex_chi_time hT hr).1 _)

private lemma ex_moll_rho_nonneg {p T : ℝ} (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    ∀ x, 0 ≤ exRho (moll f T) x := by
  intro x
  unfold exRho dens
  exact integral_nonneg (fun v => ex_moll_nonneg hT hf (x, v))

private lemma ex_param_int {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure β} [SFinite μ]
    {g : α × β → ℝ} (hg : Measurable g) :
    Measurable (fun x => ∫ y, g (x, y) ∂μ) := by
  exact (hg.stronglyMeasurable.integral_prod_right').measurable

private lemma ex_average_meas {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z => ∫ r, chi r * g z r) := by
  have hm : Measurable (fun p : α × ℝ => chi p.2 * g p.1 p.2) :=
    (ex_chi.1.comp measurable_snd).mul hg
  exact ex_param_int hm

private lemma ex_ae_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {P : α × β → Prop} (hm : MeasurableSet {z | P z})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P (x, y)) :
    ∀ᵐ z ∂μ.prod ν, P z := by
  rw [ae_iff, Measure.prod_apply
    (show MeasurableSet {z | ¬ P z} from hm.compl)]
  calc
    _ = ∫⁻ _x : α, (0 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h] with x hx
      exact ae_iff.mp hx
    _ = 0 := by simp

/-- Fubini for a probability average with a common integrable majorant. -/
private lemma ex_swap {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {g : ℝ → α → ℝ} {D : α → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hm : Measurable D) (hi : Integrable D μ)
    (hb : ∀ r, chi r ≠ 0 → ∀ᵐ x ∂μ, |g r x| ≤ D x) :
    (∫ x, (∫ r, chi r * g r x) ∂μ) =
      ∫ r, chi r * ∫ x, g r x ∂μ ∧
    ∀ᵐ x ∂μ, Integrable (fun r => chi r * g r x) volume ∧
      |∫ r, chi r * g r x| ≤ D x := by
  obtain ⟨hcm, hci, hcn, hmass, _⟩ := ex_chi
  let F := fun p : ℝ × α => chi p.1 * g p.1 p.2
  let M := fun p : ℝ × α => chi p.1 * D p.2
  have hFm : Measurable F := (hcm.comp measurable_fst).mul hg
  have hMm : Measurable M :=
    (hcm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hMi : Integrable M (volume.prod μ) := hci.mul_prod hi
  have hle : ∀ᵐ p ∂volume.prod μ, ‖F p‖ ≤ M p := by
    apply ex_ae_prod (measurableSet_le hFm.norm hMm)
    apply Eventually.of_forall
    intro r
    by_cases hr : chi r = 0
    · exact Eventually.of_forall fun x => by simp [F, M, hr]
    · filter_upwards [hb r hr] with x hx
      change ‖chi r * g r x‖ ≤ chi r * D x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcn r)]
      exact mul_le_mul_of_nonneg_left hx (hcn r)
  have hFi : Integrable F (volume.prod μ) :=
    hMi.mono' hFm.aestronglyMeasurable hle
  constructor
  · calc
      _ = ∫ r, ∫ x, chi r * g r x ∂μ :=
        (integral_integral_swap (f := fun r x => chi r * g r x) hFi).symm
      _ = _ := by simp_rw [integral_const_mul]
  · have hmp : MeasurePreserving (@Prod.swap α ℝ)
        (μ.prod volume) (volume.prod μ) := by
      exact Measure.measurePreserving_swap
    have hs : ∀ᵐ p ∂μ.prod volume, ‖F p.swap‖ ≤ M p.swap :=
      hmp.quasiMeasurePreserving.ae hle
    filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
    have hx' : ∀ᵐ r ∂volume, ‖chi r * g r x‖ ≤ chi r * D x := hx
    have hmx : Measurable (fun r => chi r * g r x) :=
      hcm.mul (hg.comp (measurable_id.prodMk measurable_const))
    refine ⟨(hci.mul_const _).mono' hmx.aestronglyMeasurable hx', ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ r, chi r * D x :=
        norm_integral_le_of_norm_le (hci.mul_const _) hx'
      _ = D x := by rw [integral_mul_const, hmass, one_mul]

private lemma ex_swap_center {g : ℝ → Vec3 → ℝ} {D m : Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hm : Measurable m) (hmi : Integrable m volume)
    (hD : Measurable D) (hDi : Integrable D volume)
    (hb : ∀ r, chi r ≠ 0 → ∀ᵐ v ∂volume, |g r v| ≤ D v) :
    (∫ v, ((∫ r, chi r * g r v) - m v)) =
      ∫ r, chi r * ∫ v, (g r v - m v) ∧
    (∀ᵐ v ∂volume, |∫ r, chi r * g r v| ≤ D v) := by
  have hs := (ex_swap hg hD hDi hb).2
  let k := fun r v => g r v - m v
  have hk : Measurable (Function.uncurry k) :=
    hg.sub (hm.comp measurable_snd)
  have hb' : ∀ r, chi r ≠ 0 → ∀ᵐ v ∂volume, |k r v| ≤ D v + |m v| := by
    intro r hr
    filter_upwards [hb r hr] with v hv
    exact (ex_abs_sub _ _).trans (add_le_add_left hv _)
  have hma : Measurable (fun v => |m v|) := by
    simpa only [Real.norm_eq_abs] using hm.norm
  have hc := (ex_swap hk (hD.add hma) (hDi.add hmi.abs) hb').1
  refine ⟨?_, hs.mono fun _ hv => hv.2⟩
  refine Eq.trans ?_ hc
  apply integral_congr_ae
  filter_upwards [hs] with v hv
  change (∫ r, chi r * g r v) - m v =
    ∫ r, chi r * (g r v - m v)
  simp only [mul_sub]
  rw [integral_sub hv.1 (ex_chi.2.1.mul_const _),
    integral_mul_const, ex_chi.2.2.2.1, one_mul]

private lemma ex_reflect_ae {P : ℝ → Prop} (x : ℝ)
    (h : ∀ᵐ u ∂volume, P u) : ∀ᵐ q ∂volume, P (x - q) := by
  have hn : MeasurePreserving (fun q : ℝ => -q) volume volume := by
    exact Measure.measurePreserving_neg volume
  have ha : MeasurePreserving (fun q : ℝ => x + q) volume volume := by
    exact measurePreserving_add_left volume x
  have hmp : MeasurePreserving (fun q : ℝ => x - q) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using ha.comp hn
  exact hmp.quasiMeasurePreserving.ae h

private noncomputable def exSmooth (g : ℝ → ℝ → ℝ) (T x : ℝ) : ℝ :=
  ∫ r, chi r * ∫ q, chi q * g (T - r) (x - q)

private lemma ex_space_bound {g : ℝ → ℝ} {A : ℝ}
    (hb : ∀ᵐ x ∂volume, |g x| ≤ A) (x : ℝ) :
    |∫ q, chi q * g (x - q)| ≤ A := by
  obtain ⟨_, hi, hn, hm, _⟩ := ex_chi
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ q, chi q * A := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      filter_upwards [ex_reflect_ae x hb] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn q)]
      exact mul_le_mul_of_nonneg_left hq (hn q)
    _ = A := by rw [integral_mul_const, hm, one_mul]

/-- Continuity follows by translating the smooth kernel. -/
private lemma ex_space_cont {g : ℝ → ℝ} {A : ℝ}
    (hg : Measurable g) (hb : ∀ᵐ x ∂volume, |g x| ≤ A) :
    Continuous (fun x => ∫ q, chi q * g (x - q)) := by
  have he : ∀ x : ℝ, (∫ q, chi q * g (x - q)) =
      ∫ u, chi (x - u) * g u := by
    intro x
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun q : ℝ => chi q * g (x - q)) volume x).symm
  simp_rw [he]
  have hc : Continuous chi := chiB.continuous_normed
  let B := 1 / ∫ u : ℝ, chiB u
  have hB : 0 ≤ B :=
    div_nonneg zero_le_one (integral_nonneg chiB.nonneg')
  have hchi : ∀ q, chi q ≤ B := by
    intro q
    exact div_le_div_of_nonneg_right chiB.le_one
      (integral_nonneg chiB.nonneg')
  apply continuous_iff_continuousAt.mpr
  intro x
  let s := Icc (x - 2) (x + 1)
  let d := s.indicator (fun _ => B * A)
  have hd : Integrable d volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const (by simp [s])
  change Tendsto (fun y => ∫ u, chi (y - u) * g u) (𝓝 x)
    (𝓝 (∫ u, chi (x - u) * g u))
  refine tendsto_integral_filter_of_dominated_convergence d ?_ ?_ hd ?_
  · exact Eventually.of_forall fun y =>
      ((hc.comp (continuous_const.sub continuous_id)).measurable.mul hg).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (show x - 1 < x by linarith)
      (show x < x + 1 by linarith)] with y hy
    filter_upwards [hb] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ex_chi.2.2.1 _)]
    by_cases hs : u ∈ s
    · rw [show d u = B * A from Set.indicator_of_mem hs _]
      exact mul_le_mul (hchi _) hu (abs_nonneg _) hB
    · have hz : chi (y - u) = 0 := by
        by_contra hn
        obtain ⟨h₁, h₂⟩ := ex_chi.2.2.2.2 _ hn
        apply hs
        change x - 2 ≤ u ∧ u ≤ x + 1
        constructor <;> linarith [hy.1, hy.2]
      simp [d, hs, hz]
  · apply Eventually.of_forall
    intro u
    exact ((hc.comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousAt

private lemma ex_smooth_scalar {T A : ℝ} (hT : 1 ≤ T)
    {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ t ≥ 0, ∀ᵐ x ∂volume, |g t x| ≤ A) :
    Continuous (exSmooth g T) ∧ exAverages T (exSmooth g T) g := by
  let k := fun r x => ∫ q, chi q * g (T - r) (x - q)
  have hkm : Measurable (Function.uncurry k) := by
    apply ex_average_meas
    exact hg.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
      (T - p.1.1, p.1.2 - p.2)) by fun_prop)
  have hkb : ∀ r, chi r ≠ 0 → ∀ x, |k r x| ≤ A := by
    intro r hr x
    exact ex_space_bound (hb _ (ex_chi_time hT hr).1) x
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    change Tendsto (fun y => ∫ r, chi r * k r y) (𝓝 x)
      (𝓝 (∫ r, chi r * k r x))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => chi r * A) ?_ ?_ (ex_chi.2.1.mul_const _) ?_
    · exact Eventually.of_forall fun y =>
        (ex_chi.1.mul
          (hkm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro y
      apply Eventually.of_forall
      intro r
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ex_chi.2.2.1 _)]
      by_cases hr : chi r = 0
      · simp [hr]
      · exact mul_le_mul_of_nonneg_left (hkb r hr y) (ex_chi.2.2.1 _)
    · apply Eventually.of_forall
      intro r
      by_cases hr : chi r = 0
      · simp [hr]
      · have hgr : Measurable (g (T - r)) :=
          hg.comp (measurable_const.prodMk measurable_id)
        have hc : Continuous (k r) :=
          ex_space_cont hgr (hb _ (ex_chi_time hT hr).1)
        exact (continuous_const.mul hc).continuousAt
  · intro a b hab
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    have hi : Integrable (fun _ : ℝ => A) μ := by
      exact integrableOn_const (by simp)
    have hs := (ex_swap (μ := μ) hkm measurable_const hi
      (fun r hr => Eventually.of_forall (hkb r hr))).1
    rw [intervalIntegral.integral_of_le hab.le]
    refine hs.trans ?_
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    dsimp only
    by_cases hr : chi r = 0
    · simp [hr]
    congr 1
    let j := fun q x => g (T - r) (x - q)
    have hj : Measurable (Function.uncurry j) :=
      hg.comp (show Measurable (fun p : ℝ × ℝ =>
        (T - r, p.2 - p.1)) by fun_prop)
    have hjb : ∀ q, chi q ≠ 0 → ∀ᵐ x ∂μ, |j q x| ≤ A := by
      intro q _
      apply ae_restrict_of_ae
      have hmp : MeasurePreserving (fun x : ℝ => x - q) volume volume := by
        exact measurePreserving_sub_right volume q
      exact hmp.quasiMeasurePreserving.ae (hb _ (ex_chi_time hT hr).1)
    refine (ex_swap hj measurable_const hi hjb).1.trans ?_
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    dsimp only
    congr 1
    change (∫ x in Ioc a b, g (T - r) (x - q)) = _
    rw [← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_comp_sub_right (g (T - r)) q

private lemma ex_std_moments :
    (∫ v, stdGas v) = 1 ∧
    (∀ i : Fin 3, (∫ v, stdGas v * v i) = 0) ∧
    (∫ v, stdGas v * ‖v‖ ^ 2) = 3 ∧
    ∀ (ρ θ : ℝ) (u : Vec3), 0 < ρ → 0 < θ →
      (∫ v, maxwellian ρ u θ v) = ρ := by
  refine ⟨integral_maxwellian zero_lt_one _, ?_, ?_, ?_⟩
  · intro i
    let k : Vec3 → ℝ := fun v => stdGas v * v i
    have hneg : (fun v : Vec3 => k (0 - v)) = fun v => -k v := by
      funext v
      have he : stdGas (0 - v) = stdGas v := by
        simp [stdGas, maxwellian]
      dsimp only [k]
      rw [he, zero_sub]
      change stdGas v * (-v i) = -(stdGas v * v i)
      ring
    have hi : (∫ v, k (0 - v)) = ∫ v, k v :=
      integral_sub_left_eq_self k volume (0 : Vec3)
    rw [hneg, integral_neg] at hi
    change (∫ v, k v) = 0
    linarith
  · simpa [stdGas, mul_comm] using
      (integral_maxwellian_norm_sub_sq (ρ := 1) (temp := 1)
        zero_lt_one (0 : Vec3))
  · intro ρ θ u _ hθ
    exact integral_maxwellian hθ u

private lemma ex_std_test_int {φ : Vec3 → ℝ} (hφ : exTest φ) :
    Integrable (fun v => stdGas v * φ v) volume := by
  obtain ⟨hm, _, he, _⟩ := ex_std_moments
  have hi : Integrable stdGas volume := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  have hei : Integrable (fun v => stdGas v * ‖v‖ ^ 2) volume := by
    by_contra h
    rw [integral_undef h] at he
    norm_num at he
  have hsm : Measurable stdGas := by
    unfold stdGas maxwellian
    fun_prop
  obtain ⟨hφm, hφb⟩ := ex_test_growth hφ
  refine (hi.add hei).mono' (hsm.mul hφm).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro v
  have hn : 0 ≤ stdGas v := by
    unfold stdGas maxwellian
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
  change stdGas v * |φ v| ≤ stdGas v + stdGas v * ‖v‖ ^ 2
  calc
    _ ≤ stdGas v * (1 + ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hφb v).2 hn
    _ = _ := by ring

private lemma ex_weight_test {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {φ : Vec3 → ℝ} (hφ : exTest φ) (v : Vec3) {a : ℝ}
    (ha : |a| ≤ W * ang v ^ (-p)) :
    |a * φ v| ≤ W * ang v ^ (-4 : ℝ) := by
  rw [abs_mul]
  calc
    _ ≤ (W * ang v ^ (-p)) * ang v ^ 2 :=
      mul_le_mul ha ((ex_test_growth hφ).2 v).1 (abs_nonneg _)
        (mul_nonneg hW (ec_rpow_nonneg _ _))
    _ = W * ang v ^ (-p + 2) := by
      rw [Real.rpow_add (ang_pos v), Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ec_rpow_mono (by linarith) v) hW

/-- A common velocity majorant for the conserved moments. -/
private lemma ex_velocity_majorant {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ D : Vec3 → ℝ, Measurable D ∧ Integrable D volume ∧
      ∀ φ : Vec3 → ℝ, exTest φ →
        Measurable φ ∧ Integrable (fun v => stdGas v * φ v) volume ∧
        ∀ G : Phase → ℝ, phaseNorm p G ≤ ENNReal.ofReal W →
          ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, |G (x, v) * φ v| ≤ D v := by
  have hw : 0 ≤ W := zero_le_one.trans hW
  refine ⟨fun v => W * ang v ^ (-4 : ℝ),
    measurable_const.mul (ec_ang_rpow_meas _), ec_int4.const_mul W, ?_⟩
  intro φ hφ
  refine ⟨(ex_test_growth hφ).1, ex_std_test_int hφ, ?_⟩
  intro G hG
  filter_upwards [ec_ae_slice hG] with x hx
  filter_upwards [ec_ae_vel hw hx] with v hv
  exact ex_weight_test hp hw hφ v hv

/-- A smooth increasing step whose transition has width `δ`. -/
private lemma ex_step (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
      Integrable (deriv F) volume ∧ (∫ x, deriv F x) = 1 ∧
      (∀ x, 0 ≤ deriv F x) ∧
      (∀ x, x ≤ a → F x = 0) ∧
      (∀ x, a + δ ≤ x → F x = 1) ∧
      (∀ x, F x ∈ Icc (0 : ℝ) 1) := by
  let b : ContDiffBump (a + δ / 2) :=
    ⟨δ / 8, δ / 4, by linarith, by linarith⟩
  let κ : ℝ → ℝ := b.normed volume
  have hc : Continuous κ := b.continuous_normed
  have hi : Integrable κ volume := b.integrable_normed
  have hm : (∫ x, κ x) = 1 := b.integral_normed (μ := volume)
  have hn : ∀ x, 0 ≤ κ x := by
    intro x
    unfold κ ContDiffBump.normed
    exact div_nonneg b.nonneg (integral_nonneg b.nonneg')
  have hs : ∀ x, κ x ≠ 0 → a < x ∧ x < a + δ := by
    intro x hx
    have hmem : x ∈ Function.support (fun y => b y) := by
      intro hz
      apply hx
      unfold κ ContDiffBump.normed
      change b x = 0 at hz
      rw [hz, zero_div]
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
    change |x - (a + δ / 2)| < δ / 4 at hmem
    obtain ⟨hl, hr⟩ := abs_lt.mp hmem
    constructor <;> linarith
  let F := fun x => ∫ r in a..x, κ r
  have hd : ∀ x, HasDerivAt F (κ x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable a x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : deriv F = κ := funext fun x => (hd x).deriv
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun x => (hd x).differentiableAt, he.symm ▸ hc⟩
  have hleft : ∀ x, x ≤ a → F x = 0 := by
    intro x hx
    have hz : (Ioc x a).indicator κ = fun _ => 0 := by
      funext r
      by_cases hr : r ∈ Ioc x a
      · rw [Set.indicator_of_mem hr]
        by_contra h
        exact (not_lt.mpr hr.2) (hs r h).1
      · exact Set.indicator_of_notMem hr _
    unfold F
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
      ← integral_indicator measurableSet_Ioc, hz, integral_zero, neg_zero]
  have hright : ∀ x, a + δ ≤ x → F x = 1 := by
    intro x hx
    have hz : (Ioc a x).indicator κ = κ := by
      funext r
      by_cases hr : r ∈ Ioc a x
      · exact Set.indicator_of_mem hr _
      · rw [Set.indicator_of_notMem hr]
        symm
        by_contra h
        exact hr ⟨(hs r h).1, (hs r h).2.le.trans hx⟩
    unfold F
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ x),
      ← integral_indicator measurableSet_Ioc, hz, hm]
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [he]
    exact hn x
  refine ⟨F, hF, he.symm ▸ hi, ?_, ?_, hleft, hright, ?_⟩
  · rw [he, hm]
  · rw [he]
    exact hn
  · intro x
    constructor
    · rcases le_total x a with hx | hx
      · exact (hleft x hx).ge
      · exact (hleft a le_rfl).symm.trans_le (hmono hx)
    · rcases le_total x (a + δ) with hx | hx
      · exact (hmono hx).trans_eq (hright _ le_rfl)
      · exact (hright x hx).le

private lemma ex_step_error {a δ : ℝ} {F : ℝ → ℝ}
    (hl : ∀ x, x ≤ a → F x = 0)
    (hr : ∀ x, a + δ ≤ x → F x = 1)
    (hb : ∀ x, F x ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |(Ioi a).indicator (fun _ => (1 : ℝ)) x - F x| ≤
      (Ioc a (a + δ)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : a < x
  · rw [Set.indicator_of_mem (mem_Ioi.mpr hx)]
    by_cases hy : x ≤ a + δ
    · rw [Set.indicator_of_mem (show x ∈ Ioc a (a + δ) from ⟨hx, hy⟩)]
      exact abs_le.mpr ⟨by linarith [(hb x).2], by linarith [(hb x).1]⟩
    · rw [Set.indicator_of_notMem
        (show x ∉ Ioc a (a + δ) from fun h => hy h.2),
        hr x (le_of_not_ge hy)]
      simp
  · rw [Set.indicator_of_notMem (show x ∉ Ioi a from hx),
      Set.indicator_of_notMem (show x ∉ Ioc a (a + δ) from fun h => hx h.1),
      hl x (le_of_not_gt hx)]
    simp

private lemma ex_cut {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      (∫ x, |deriv χ x|) ≤ 2 ∧
      ∀ x, |(Ioc a b).indicator (fun _ => (1 : ℝ)) x - χ x| ≤
        (Ioc a (a + δ)).indicator (fun _ => (1 : ℝ)) x +
        (Ioc b (b + δ)).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨F, hF, hFi, hFm, hFn, hFl, hFr, hFb⟩ := ex_step a hδ
  obtain ⟨G, hG, hGi, hGm, hGn, hGl, hGr, hGb⟩ := ex_step b hδ
  let χ := fun x => F x - G x
  have hc : ContDiff ℝ 1 χ := hF.sub hG
  have hd : ∀ x, deriv χ x = deriv F x - deriv G x := by
    intro x
    exact ((hF.differentiable one_ne_zero x).hasDerivAt.sub
      (hG.differentiable one_ne_zero x).hasDerivAt).deriv
  refine ⟨χ, hc, ?_, ?_, ?_⟩
  · have hs : Function.support χ ⊆ Icc a (b + δ) := by
      intro x hx
      change F x - G x ≠ 0 at hx
      constructor
      · by_contra! h
        exact hx (by rw [hFl x h.le, hGl x (h.le.trans hab.le), sub_self])
      · by_contra! h
        exact hx (by rw [hFr x (by linarith), hGr x h.le, sub_self])
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ)
      (closure_minimal hs isClosed_Icc)
  · have hle : ∀ x, ‖deriv χ x‖ ≤ deriv F x + deriv G x := by
      intro x
      rw [Real.norm_eq_abs, hd]
      simpa only [abs_of_nonneg (hFn x), abs_of_nonneg (hGn x)] using
        ex_abs_sub (deriv F x) (deriv G x)
    have hi : Integrable (deriv χ) volume :=
      (hFi.add hGi).mono' (hc.continuous_deriv le_rfl).aestronglyMeasurable
        (Eventually.of_forall hle)
    calc
      _ ≤ ∫ x, (deriv F x + deriv G x) := by
        refine integral_mono (g := fun x => deriv F x + deriv G x) hi.abs (hFi.add hGi) fun x => ?_
        change |deriv χ x| ≤ deriv F x + deriv G x
        rw [← Real.norm_eq_abs]
        exact hle x
      _ = 2 := by rw [integral_add hFi hGi, hFm, hGm]; norm_num
  · intro x
    have he : (Ioc a b).indicator (fun _ => (1 : ℝ)) x =
        (Ioi a).indicator (fun _ => (1 : ℝ)) x -
          (Ioi b).indicator (fun _ => (1 : ℝ)) x := by
      simp only [Set.indicator, mem_Ioi, mem_Ioc]
      split_ifs <;> grind
    rw [he]
    unfold χ
    rw [sub_sub_sub_comm]
    exact (ex_abs_sub _ _).trans
      (add_le_add (ex_step_error hFl hFr hFb x) (ex_step_error hGl hGr hGb x))

private lemma ex_cut_error {a b δ B : ℝ} (hδ : 0 < δ)
    {χ g : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hcut : ∀ x, |(Ioc a b).indicator (fun _ => (1 : ℝ)) x - χ x| ≤
      (Ioc a (a + δ)).indicator (fun _ => (1 : ℝ)) x +
      (Ioc b (b + δ)).indicator (fun _ => (1 : ℝ)) x)
    (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volume, |g x| ≤ B) :
    |(∫ x in Ioc a b, g x) - ∫ x, χ x * g x| ≤ 2 * δ * B := by
  let w := fun c : ℝ => (Ioc c (c + δ)).indicator (fun _ => (1 : ℝ))
  have hwi : ∀ c, Integrable (w c) volume := by
    intro c
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact integrableOn_const (by simp)
  have hwm : ∀ c, (∫ x, w c x) = δ := by
    intro c
    unfold w
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : c ≤ c + δ),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hgi : IntegrableOn g (Ioc a b) volume := by
    have hi : IntegrableOn (fun _ : ℝ => B) (Ioc a b) volume :=
      integrableOn_const (by simp)
    refine hi.mono' hg.aestronglyMeasurable ?_
    apply ae_restrict_of_ae
    simpa only [Real.norm_eq_abs] using hb
  have hχi : Integrable χ volume :=
    hc.continuous.integrable_of_hasCompactSupport hs
  have hprod : Integrable (fun x => χ x * g x) volume := by
    refine (hχi.abs.mul_const B).mono'
      (hc.continuous.measurable.mul hg).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hit : Integrable ((Ioc a b).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 hgi
  rw [← integral_indicator measurableSet_Ioc, ← integral_sub hit hprod,
    ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, (w a x + w b x) * B := by
      refine norm_integral_le_of_norm_le
        (((hwi a).add (hwi b)).mul_const B) ?_
      filter_upwards [hb] with x hx
      have he : (Ioc a b).indicator g x =
          (Ioc a b).indicator (fun _ => (1 : ℝ)) x * g x := by
        by_cases h : x ∈ Ioc a b <;> simp [h]
      rw [Real.norm_eq_abs, he, ← sub_mul, abs_mul]
      exact mul_le_mul (hcut x) hx (abs_nonneg _)
        ((abs_nonneg _).trans (hcut x))
    _ = 2 * δ * B := by
      rw [integral_mul_const, integral_add (hwi a) (hwi b), hwm, hwm]
      ring

private lemma ex_endpoint {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hcut : ∀ x, |(Ioc a b).indicator (fun _ => (1 : ℝ)) x - χ x| ≤
      (Ioc a (a + δ)).indicator (fun _ => (1 : ℝ)) x +
      (Ioc b (b + δ)).indicator (fun _ => (1 : ℝ)) x)
    {G : Phase → ℝ} (hG : Measurable G)
    {φ D : Vec3 → ℝ} (hφ : Measurable φ)
    (hmi : Integrable (fun v => stdGas v * φ v) volume)
    (hDi : Integrable D volume)
    (hb : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, |G (x, v) * φ v| ≤ D v) :
    |(∫ x in a..b, exDiff G φ x) +
      (∫ _x in Ioc a b, ∫ v, stdGas v * φ v) -
      (∫ x, χ x * exRaw G φ x)| ≤ 2 * δ * |∫ v, D v| := by
  let B := |∫ v, D v|
  have hm : Measurable (exRaw G φ) :=
    ex_param_int (hG.mul (hφ.comp measurable_snd))
  have hbound : ∀ᵐ x ∂volume, |exRaw G φ x| ≤ B := by
    filter_upwards [hb] with x hx
    unfold exRaw
    rw [← Real.norm_eq_abs]
    apply le_trans _ (le_abs_self (∫ v, D v))
    apply norm_integral_le_of_norm_le hDi
    simpa only [Real.norm_eq_abs] using hx
  have hi : IntegrableOn (exRaw G φ) (Ioc a b) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => B) (Ioc a b) volume :=
      integrableOn_const (by simp)
    refine hconst.mono' hm.aestronglyMeasurable ?_
    apply ae_restrict_of_ae
    simpa only [Real.norm_eq_abs] using hbound
  have hconst : IntegrableOn (fun _ : ℝ => ∫ v, stdGas v * φ v)
      (Ioc a b) volume := integrableOn_const (by simp)
  have he : (∫ x in a..b, exDiff G φ x) =
      (∫ x in Ioc a b, exRaw G φ x) -
      (∫ _x in Ioc a b, ∫ v, stdGas v * φ v) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_sub hi hconst]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [hb] with x hx
    have hgm : Measurable (fun v => G (x, v) * φ v) :=
      (hG.comp (measurable_const.prodMk measurable_id)).mul hφ
    have hgi : Integrable (fun v => G (x, v) * φ v) volume := by
      apply hDi.mono' hgm.aestronglyMeasurable
      simpa only [Real.norm_eq_abs] using hx
    simp only [exDiff, exRaw, sub_mul, integral_sub hgi hmi]
  rw [he, sub_add_cancel]
  exact ex_cut_error hδ hc hs hcut hm (abs_nonneg _) hbound

private lemma ex_balance_test (H : CitedInputs) {p W : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ L ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      ∀ φ, exTest φ → ∀ t ≥ 0, ∀ a b : ℝ, a < b →
        |(∫ x in a..b, exDiff (f t) φ x) -
          (∫ x in a..b, exDiff (f 0) φ x)| ≤ L * t := by
  obtain ⟨L, hL, hweak⟩ := ex_weak H hp hW
  obtain ⟨D, _, hDi, hD⟩ := ex_velocity_majorant hp hW
  refine ⟨L + 4 * |∫ v, D v|, by positivity, ?_⟩
  intro f f₀ hf hw φ hφ t ht a b hab
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp
  obtain ⟨χ, hc, hs, hv, hcut⟩ := ex_cut hab ht
  obtain ⟨hφm, hmi, hb⟩ := hD φ hφ
  have hm : ∀ s, Measurable (f s) :=
    fun s => hf.meas.comp (measurable_const.prodMk measurable_id)
  have h₁ := abs_le.mp (ex_endpoint hab ht hc hs hcut (hm t)
    hφm hmi hDi (hb _ (hw t ht.le)))
  have h₂ := abs_le.mp (ex_endpoint hab ht hc hs hcut (hm 0)
    hφm hmi hDi (hb _ (hw 0 le_rfl)))
  have h₃ := abs_le.mp (hweak f f₀ hf hw φ hφ t ht.le χ hc hs hv)
  apply abs_le.mpr
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- The integrated conservation laws with uniformly bounded fluxes. -/
private lemma ex_balance (H : CitedInputs) {p W : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ L ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      ∀ K₀ ≥ (0 : ℝ), ExcessBound K₀ f₀ (eqGas 1 0 1) →
      ∀ t ≥ 0, ExcessBound (K₀ + L * t) (f t) (eqGas 1 0 1) := by
  obtain ⟨L, hL, htest⟩ := ex_balance_test H hp hW
  refine ⟨L, hL, ?_⟩
  intro f f₀ hf hw K₀ _ hk t ht a b hab
  obtain ⟨hm, hv, he⟩ := hk a b hab
  have hbound : ∀ φ, exTest φ →
      |∫ x in a..b, exDiff f₀ φ x| ≤ K₀ →
      |∫ x in a..b, exDiff (f t) φ x| ≤ K₀ + L * t := by
    intro φ hφ h₀
    have hd := htest f f₀ hf hw φ hφ t ht a b hab
    rw [ex_diff_init hf φ hab] at hd
    have h₁ := abs_le.mp h₀
    have h₂ := abs_le.mp hd
    apply abs_le.mpr
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  refine ⟨?_, ?_, hbound _ (Or.inr (Or.inr rfl)) he⟩
  · have h₀ : |∫ x in a..b, exDiff f₀ (fun _ => 1) x| ≤ K₀ := by
      simpa only [exDiff, mul_one, eqGas, stdGas] using hm
    simpa only [exDiff, mul_one, eqGas, stdGas] using
      hbound _ (Or.inl rfl) h₀
  · intro i
    exact hbound _ (Or.inr (Or.inl ⟨i, rfl⟩)) (hv i)

private lemma ex_balance_window (H : CitedInputs) {p W T K₀ : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hT : 0 ≤ T) (hK : 0 ≤ K₀) :
    ∃ B ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      ExcessBound K₀ f₀ (eqGas 1 0 1) →
      ∀ t ∈ Icc (0 : ℝ) T, ExcessBound B (f t) (eqGas 1 0 1) := by
  obtain ⟨L, hL, hbal⟩ := ex_balance H hp hW
  refine ⟨K₀ + L * T, add_nonneg hK (mul_nonneg hL hT), ?_⟩
  intro f f₀ hf hw hk t ht a b hab
  obtain ⟨hm, hv, he⟩ := hbal f f₀ hf hw K₀ hK hk t ht.1 a b hab
  have hle : K₀ + L * t ≤ K₀ + L * T :=
    add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hL) _
  exact ⟨hm.trans hle, fun i => (hv i).trans hle, he.trans hle⟩

private lemma ex_vec_int {g : Vec3 → ℝ} (hn : ∀ v, 0 ≤ g v)
    (hi : Integrable g volume)
    (he : Integrable (fun v => g v * ‖v‖ ^ 2) volume) :
    Integrable (fun v => g v • v) volume := by
  have hm : AEStronglyMeasurable (fun v => g v • v) volume :=
    hi.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable
  refine (hi.add he).mono' hm ?_
  apply Eventually.of_forall
  intro v
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn v)]
  change g v * ‖v‖ ≤ g v + g v * ‖v‖ ^ 2
  calc
    _ ≤ g v * (1 + ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖ - 1)]) (hn v)
    _ = _ := by ring

private lemma ex_vec_coord {g : Vec3 → ℝ}
    (hi : Integrable (fun v => g v • v) volume) (i : Fin 3) :
    (∫ v, g v * v i) = (∫ v, g v • v) i := by
  let L : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
  calc
    _ = ∫ v, L (g v • v) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      change g v * v i = L (g v • v)
      rw [map_smul, smul_eq_mul] <;> rfl
    _ = L (∫ v, g v • v) := L.integral_comp_comm hi
    _ = _ := rfl

private lemma ex_centered_formula {g : Vec3 → ℝ}
    (hi : Integrable g volume)
    (he : Integrable (fun v => g v * ‖v‖ ^ 2) volume)
    (hv : Integrable (fun v => g v • v) volume)
    (hm : (∫ v, g v • v) = dens g • meanV g) :
    Integrable (fun v => g v * ‖v - meanV g‖ ^ 2) volume ∧
    (∫ v, g v * ‖v - meanV g‖ ^ 2) =
      (∫ v, g v * ‖v‖ ^ 2) - dens g * ‖meanV g‖ ^ 2 := by
  let u := meanV g
  let L : Vec3 →L[ℝ] ℝ := innerSL ℝ u
  have hL : Integrable (fun v => L (g v • v)) volume := by
    refine (hv.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun v => L.le_opNorm (g v • v)
  have hLI : (∫ v, L (g v • v)) = dens g * ‖u‖ ^ 2 := by
    rw [L.integral_comp_comm hv, hm, map_smul, smul_eq_mul]
    change dens g * inner ℝ u u = _
    rw [real_inner_self_eq_norm_sq]
  have hfun : (fun v => g v * ‖v - u‖ ^ 2) =
      fun v => g v * ‖v‖ ^ 2 - 2 * L (g v • v) + g v * ‖u‖ ^ 2 := by
    funext v
    rw [map_smul, smul_eq_mul]
    change g v * ‖v - u‖ ^ 2 =
      g v * ‖v‖ ^ 2 - 2 * (g v * inner ℝ u v) + g v * ‖u‖ ^ 2
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  have hsub : Integrable (fun v => g v * ‖v‖ ^ 2 - 2 * L (g v • v)) volume :=
    he.sub (hL.const_mul 2)
  change Integrable (fun v => g v * ‖v - u‖ ^ 2) volume ∧
    (∫ v, g v * ‖v - u‖ ^ 2) = (∫ v, g v * ‖v‖ ^ 2) - dens g * ‖u‖ ^ 2
  rw [hfun]
  refine ⟨hsub.add (hi.mul_const _), ?_⟩
  rw [integral_add hsub (hi.mul_const _), integral_sub he (hL.const_mul 2),
    integral_const_mul, integral_mul_const, hLI]
  unfold dens
  ring

private lemma ex_centered_pos {g : Vec3 → ℝ} (hn : ∀ v, 0 ≤ g v)
    (hρ : 0 < dens g)
    (hi : Integrable (fun v => g v * ‖v - meanV g‖ ^ 2) volume) :
    0 < ∫ v, g v * ‖v - meanV g‖ ^ 2 := by
  have hnn : ∀ v, 0 ≤ g v * ‖v - meanV g‖ ^ 2 :=
    fun v => mul_nonneg (hn v) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hnn) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hnn) hi).mp hz.symm
  have hne : ∀ᵐ v : Vec3 ∂volume, v ≠ meanV g := by
    rw [ae_iff]
    simp
  have hg : g =ᵐ[volume] 0 := by
    filter_upwards [hzero, hne] with v hv hnv
    change g v * ‖v - meanV g‖ ^ 2 = 0 at hv
    exact (mul_eq_zero.mp hv).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hnv)))
  have hd : dens g = 0 := by
    unfold dens
    rw [integral_congr_ae hg]
    simp
  exact hρ.ne' hd

/-- The centered second moment and the vacuum alternative. -/
private lemma ex_velocity_identities {g : Vec3 → ℝ}
    (hn : ∀ v, 0 ≤ g v)
    (hi : ∀ φ, exTest φ → Integrable (fun v => g v * φ v) volume) :
    (∀ i : Fin 3, (∫ v, g v * v i) = dens g * meanV g i) ∧
    ((dens g = 0 ∧ g =ᵐ[volume] 0) ∨
      (0 < dens g ∧ 0 < tempV g ∧
        Integrable (fun v => g v * ‖v - meanV g‖ ^ 2) volume ∧
        (∫ v, g v * ‖v - meanV g‖ ^ 2) = 3 * dens g * tempV g ∧
        3 * dens g * tempV g ≤ ∫ v, g v * ‖v‖ ^ 2)) := by
  have hgi : Integrable g volume := by
    simpa only [mul_one] using hi (fun _ => 1) (Or.inl rfl)
  have hei : Integrable (fun v => g v * ‖v‖ ^ 2) volume :=
    hi _ (Or.inr (Or.inr rfl))
  have hvi := ex_vec_int hn hgi hei
  have hr : 0 ≤ dens g := integral_nonneg hn
  rcases hr.eq_or_lt with hr | hr
  · have hz : g =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall hn) hgi).mp hr.symm
    refine ⟨?_, Or.inl ⟨hr.symm, hz⟩⟩
    intro i
    have heq : (fun v => g v * v i) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
      filter_upwards [hz] with v hv
      change g v = 0 at hv
      simp [hv]
    rw [integral_congr_ae heq, integral_zero, ← hr, zero_mul]
  · have hm : (∫ v, g v • v) = dens g • meanV g := by
      unfold meanV
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hcoord : ∀ i : Fin 3, (∫ v, g v * v i) = dens g * meanV g i := by
      intro i
      rw [ex_vec_coord hvi i, hm]
      rfl
    obtain ⟨hci, hce⟩ := ex_centered_formula hgi hei hvi hm
    have hcp := ex_centered_pos hn hr hci
    have h3 : 0 < 3 * dens g := by positivity
    have hc : (∫ v, g v * ‖v - meanV g‖ ^ 2) =
        3 * dens g * tempV g := by
      unfold tempV
      rw [← mul_assoc, mul_inv_cancel₀ h3.ne', one_mul]
      exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
    have ht : 0 < tempV g := by
      rw [hc] at hcp
      exact pos_of_mul_pos_right hcp h3.le
    refine ⟨hcoord, Or.inr ⟨hr, ht, hci, hc, ?_⟩⟩
    rw [← hc, hce]
    exact sub_le_self _ (mul_nonneg hr.le (sq_nonneg _))

private lemma ex_test_average {p W T : ℝ} (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W)
    {D φ : Vec3 → ℝ} (hDm : Measurable D) (hDi : Integrable D volume)
    (hφ : Measurable φ) (hmi : Integrable (fun v => stdGas v * φ v) volume)
    (hb : ∀ G : Phase → ℝ, phaseNorm p G ≤ ENNReal.ofReal W →
      ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, |G (x, v) * φ v| ≤ D v) :
    (∀ x : ℝ, Integrable (fun v => moll f T (x, v) * φ v) volume) ∧
    Continuous (exDiff (moll f T) φ) ∧
    exAverages T (exDiff (moll f T) φ) (fun t => exDiff (f t) φ) := by
  let F := fun t x v => f t (x, v) * φ v
  let m := fun v => stdGas v * φ v
  let G := fun t x v => ∫ q, chi q * F t (x - q) v
  let d := fun t x => ∫ v, (F t x v - m v)
  have hsm : Measurable stdGas := by
    unfold stdGas maxwellian
    fun_prop
  have hmm : Measurable m := hsm.mul hφ
  have hFm : Measurable (fun z : (ℝ × ℝ) × Vec3 =>
      F z.1.1 z.1.2 z.2) :=
    (hf.meas.comp (show Measurable (fun z : (ℝ × ℝ) × Vec3 =>
      (z.1.1, (z.1.2, z.2))) by fun_prop)).mul (hφ.comp measurable_snd)
  have hGm : Measurable (fun z : (ℝ × ℝ) × Vec3 =>
      G z.1.1 z.1.2 z.2) := by
    apply ex_average_meas
    exact hFm.comp (show Measurable (fun z : ((ℝ × ℝ) × Vec3) × ℝ =>
      ((z.1.1.1, z.1.1.2 - z.2), z.1.2)) by fun_prop)
  have hdm : Measurable (Function.uncurry d) :=
    ex_param_int (hFm.sub (hmm.comp measurable_snd))
  have hfb : ∀ t ≥ 0, ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume,
      |F t x v| ≤ D v := fun t ht => hb _ (hw t ht)
  have hdb : ∀ t ≥ 0, ∀ᵐ x : ℝ ∂volume,
      |d t x| ≤ ∫ v, (D v + |m v|) := by
    intro t ht
    filter_upwards [hfb t ht] with x hx
    unfold d
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hDi.add hmi.abs)
    filter_upwards [hx] with v hv
    rw [Real.norm_eq_abs]
    exact (ex_abs_sub _ _).trans (add_le_add_left hv _)
  have hspace : ∀ t ≥ 0, ∀ x,
      (∫ v, (G t x v - m v)) = (∫ q, chi q * d t (x - q)) ∧
      (∀ᵐ v ∂volume, |G t x v| ≤ D v) := by
    intro t ht x
    let k := fun q v => F t (x - q) v
    have hk : Measurable (Function.uncurry k) :=
      hFm.comp (show Measurable (fun z : ℝ × Vec3 =>
        ((t, x - z.1), z.2)) by fun_prop)
    have hq := ex_reflect_ae x (hfb t ht)
    have hqa : ∀ᵐ z : ℝ × Vec3 ∂volume.prod volume,
        |k z.1 z.2| ≤ D z.2 := by
      have hka : Measurable (fun z : ℝ × Vec3 => |k z.1 z.2|) := by
        simpa only [Real.norm_eq_abs, Function.uncurry] using hk.norm
      exact ex_ae_prod
        (measurableSet_le hka (hDm.comp measurable_snd)) hq
    have hmp : MeasurePreserving (@Prod.swap Vec3 ℝ)
        (volume.prod volume) (volume.prod volume) := by
      exact Measure.measurePreserving_swap
    have hrev := Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hqa)
    have hci : Integrable (fun z : ℝ × Vec3 =>
        chi z.1 * (D z.2 + |m z.2|)) (volume.prod volume) :=
      ex_chi.2.1.mul_prod (hDi.add hmi.abs)
    have hki : Integrable (fun z : ℝ × Vec3 =>
        chi z.1 * (k z.1 z.2 - m z.2)) (volume.prod volume) := by
      refine hci.mono' ((ex_chi.1.comp measurable_fst).mul
        (hk.sub (hmm.comp measurable_snd))).aestronglyMeasurable ?_
      filter_upwards [hqa] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ex_chi.2.2.1 _)]
      exact mul_le_mul_of_nonneg_left
        ((ex_abs_sub _ _).trans (add_le_add_left hz _)) (ex_chi.2.2.1 _)
    have hsec : ∀ᵐ v ∂volume,
        Integrable (fun q => chi q * k q v) volume ∧ |G t x v| ≤ D v := by
      filter_upwards [hrev] with v hv
      have hle : ∀ᵐ q ∂volume, ‖chi q * k q v‖ ≤ chi q * D v := by
        filter_upwards [hv] with q hq'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ex_chi.2.2.1 _)]
        exact mul_le_mul_of_nonneg_left hq' (ex_chi.2.2.1 _)
      refine ⟨(ex_chi.2.1.mul_const _).mono'
        (ex_chi.1.mul (hk.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable hle, ?_⟩
      change |∫ q, chi q * k q v| ≤ D v
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (ex_chi.2.1.mul_const _) hle).trans_eq ?_
      rw [integral_mul_const, ex_chi.2.2.2.1, one_mul]
    refine ⟨?_, hsec.mono fun _ hv => hv.2⟩
    calc
      _ = ∫ v, ∫ q, chi q * (k q v - m v) := by
        apply integral_congr_ae
        filter_upwards [hsec] with v hv
        change (∫ q, chi q * k q v) - m v =
          ∫ q, chi q * (k q v - m v)
        simp only [mul_sub]
        rw [integral_sub hv.1 (ex_chi.2.1.mul_const _),
          integral_mul_const, ex_chi.2.2.2.1, one_mul]
      _ = ∫ q, ∫ v, chi q * (k q v - m v) :=
        (integral_integral_swap (f := fun q v => chi q * (k q v - m v)) hki).symm
      _ = _ := by simp_rw [integral_const_mul]; rfl
  have htime : ∀ x,
      (∫ v, ((∫ r, chi r * G (T - r) x v) - m v)) =
        exSmooth d T x ∧
      (∀ᵐ v ∂volume, |∫ r, chi r * G (T - r) x v| ≤ D v) := by
    intro x
    let k := fun r v => G (T - r) x v
    have hk : Measurable (Function.uncurry k) :=
      hGm.comp (show Measurable (fun z : ℝ × Vec3 =>
        ((T - z.1, x), z.2)) by fun_prop)
    obtain ⟨he, hl⟩ := ex_swap_center hk hmm hmi hDm hDi
      (fun r hr => (hspace _ (ex_chi_time hT hr).1 x).2)
    refine ⟨he.trans ?_, hl⟩
    unfold exSmooth
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    dsimp only
    by_cases hr : chi r = 0
    · simp [hr]
    · exact congrArg (fun a => chi r * a)
        (hspace _ (ex_chi_time hT hr).1 x).1
  have heq : ∀ x v, moll f T (x, v) * φ v =
      ∫ r, chi r * G (T - r) x v := by
    intro x v
    unfold moll G F
    simp_rw [← integral_mul_const]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    dsimp only
    ring
  have hd : (fun t => exDiff (f t) φ) = d := by
    funext t x
    simp only [exDiff, d, F, m, sub_mul]
  have hs : exDiff (moll f T) φ = exSmooth d T := by
    funext x
    unfold exDiff
    simp_rw [sub_mul, heq]
    exact (htime x).1
  refine ⟨?_, ?_⟩
  · intro x
    simp_rw [heq]
    have hm : Measurable (fun v => ∫ r, chi r * G (T - r) x v) := by
      apply ex_average_meas
      exact hGm.comp (show Measurable (fun z : Vec3 × ℝ =>
        ((T - z.2, x), z.1)) by fun_prop)
    apply hDi.mono' hm.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using (htime x).2
  · rw [hs, hd]
    exact ex_smooth_scalar hT hdm hdb

private lemma ex_test_all {p W T : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) :
    ∀ φ, exTest φ →
      (∀ x : ℝ, Integrable (fun v => moll f T (x, v) * φ v) volume) ∧
      Continuous (exDiff (moll f T) φ) ∧
      exAverages T (exDiff (moll f T) φ) (fun t => exDiff (f t) φ) := by
  obtain ⟨D, hm, hi, hd⟩ := ex_velocity_majorant hp hW
  intro φ hφ
  obtain ⟨ha, hb, hc⟩ := hd φ hφ
  exact ex_test_average hT hf hw hm hi ha hb hc

/-- Interchanging the moment integrals with the two averages. -/
private lemma ex_moll_commute {p W T : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) :
    Continuous (exRho (moll f T)) ∧
    Continuous (exEnergy (moll f T)) ∧
    exAverages T (fun x => exRho (moll f T) x - 1)
      (fun t x => ∫ v : Vec3, (f t (x, v) - stdGas v)) ∧
    (∀ i : Fin 3, exAverages T (exMom (moll f T) i)
      (fun t x => ∫ v : Vec3, (f t (x, v) - stdGas v) * v i)) ∧
    exAverages T (exEnergy (moll f T))
      (fun t x => ∫ v : Vec3, (f t (x, v) - stdGas v) * ‖v‖ ^ 2) := by
  let G := moll f T
  have ht := ex_test_all hp hW hT hf hw
  have hi : ∀ x : ℝ, ∀ φ, exTest φ →
      Integrable (fun v => G (x, v) * φ v) volume :=
    fun x φ hφ => (ht φ hφ).1 x
  have hn : ∀ x v, 0 ≤ G (x, v) :=
    fun x v => ex_moll_nonneg hT hf (x, v)
  obtain ⟨D, _, _, hD⟩ := ex_velocity_majorant hp hW
  obtain ⟨hM, hV, _, _⟩ := ex_std_moments
  have h1 : exTest (fun _ => 1) := Or.inl rfl
  have hv : ∀ i : Fin 3, exTest (fun v => v i) :=
    fun i => Or.inr (Or.inl ⟨i, rfl⟩)
  have hE : exTest (fun v => ‖v‖ ^ 2) := Or.inr (Or.inr rfl)
  have hmi : Integrable stdGas volume := by
    simpa only [mul_one] using (hD _ h1).2.1
  have hr : exDiff G (fun _ => 1) = fun x => exRho G x - 1 := by
    funext x
    have hg : Integrable (fun v => G (x, v)) volume := by
      simpa only [mul_one] using hi x _ h1
    simp only [exDiff, mul_one, integral_sub hg hmi, hM, exRho, dens]
  have hmom : ∀ i : Fin 3, exDiff G (fun v => v i) = exMom G i := by
    intro i
    funext x
    have hid := (ex_velocity_identities (hn x) (hi x)).1 i
    unfold exDiff exMom exRho
    simp only [sub_mul]
    rw [integral_sub (hi x _ (hv i)) (hD _ (hv i)).2.1, hV, sub_zero]
    exact hid
  have hc : Continuous (exDiff G (fun _ => 1)) := (ht _ h1).2.1
  rw [hr] at hc
  have hrc : Continuous (exRho G) := by
    have h : Continuous (fun x => exRho G x - 1 + 1) :=
      hc.add (continuous_const (y := (1 : ℝ)))
    simpa only [sub_add_cancel] using h
  refine ⟨hrc, (ht _ hE).2.1, ?_, ?_, (ht _ hE).2.2⟩
  · have ha : exAverages T (exDiff G (fun _ => 1))
        (fun t => exDiff (f t) (fun _ => 1)) := (ht _ h1).2.2
    rw [hr] at ha
    have hfun : (fun t => exDiff (f t) (fun _ => 1)) =
        (fun t x => ∫ v : Vec3, (f t (x, v) - stdGas v)) := by
      funext t x
      simp only [exDiff, mul_one]
    rw [hfun] at ha
    exact ha
  · intro i
    have ha : exAverages T (exDiff G (fun v => v i))
        (fun t => exDiff (f t) (fun v => v i)) := (ht _ (hv i)).2.2
    rw [hmom] at ha
    exact ha

/-- Averaging of the three conserved moments against the probability kernel. -/
private lemma ex_moll_moments {p W T B : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hT : 1 ≤ T) (hB : 0 ≤ B)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ExcessBound B (f t) (eqGas 1 0 1)) :
    Continuous (exRho (moll f T)) ∧
      (∀ x, 0 ≤ exRho (moll f T) x) ∧
      Continuous (exEnergy (moll f T)) ∧
      exBound (fun x => exRho (moll f T) x - 1) B ∧
      (∀ i, exBound (exMom (moll f T) i) B) ∧
      exBound (exEnergy (moll f T)) B := by
  obtain ⟨hr, he, hm, hv, hE⟩ := ex_moll_commute hp hW hT hf hw
  refine ⟨hr, ex_moll_rho_nonneg hT hf, he,
    ex_average_bound hT hB hm ?_, ?_, ex_average_bound hT hB hE ?_⟩
  · intro t ht a b hab
    exact (hb t ht a b hab).1
  · intro i
    apply ex_average_bound hT hB (hv i)
    intro t ht a b hab
    exact (hb t ht a b hab).2.1 i
  · intro t ht a b hab
    exact (hb t ht a b hab).2.2

private lemma ex_rel_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ relDensity a b := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simpa [relDensity] using hb.le
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    have he : a * (b / a) = b := by field_simp
    rw [mul_sub, he, Real.log_div hb.ne' ha.ne'] at h
    unfold relDensity
    rw [Real.log_div ha.ne' hb.ne']
    linarith

/-- The supporting line to the relative entropy at `c`. -/
private lemma ex_rel_tangent {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a * Real.log (c / b) - c + b ≤ relDensity a b := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [relDensity, zero_mul, sub_zero, zero_add]
    linarith
  · have h := ex_rel_nonneg ha.le hc
    unfold relDensity at h ⊢
    rw [Real.log_div ha.ne' hc.ne'] at h
    rw [Real.log_div hc.ne' hb.ne', Real.log_div ha.ne' hb.ne']
    linarith

private lemma ex_rel_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a ≤ relDensity a b + Real.exp 1 * b := by
  have h := ex_rel_tangent ha hb (mul_pos (Real.exp_pos 1) hb)
  rw [mul_div_cancel_right₀ _ hb.ne', Real.log_exp, mul_one] at h
  linarith

private lemma ex_meas_rel {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => relDensity (a x) (b x)) := by
  unfold relDensity
  exact ((ha.mul (Real.measurable_log.comp (ha.div hb))).sub ha).add hb

private lemma ex_integrable_nonneg {α : Type*} [MeasureSpace α]
    {g : α → ℝ}
    (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (h : (∫⁻ x, ENNReal.ofReal (g x)) ≠ ⊤) :
    Integrable g volume := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ x, ‖g x‖ₑ) < ⊤
  have he : (fun x => ‖g x‖ₑ) = (fun x => ENNReal.ofReal (g x)) := by
    funext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn x)]
  rw [he]
  exact lt_top_iff_ne_top.mpr h

/-- Jensen's inequality for one of the two probability averages. -/
private lemma ex_rel_average {g : ℝ → ℝ} {b : ℝ}
    (hg : Measurable g) (hn : ∀ r, chi r ≠ 0 → 0 ≤ g r)
    (hb : 0 < b) :
    ENNReal.ofReal (relDensity (∫ r, chi r * g r) b) ≤
      ∫⁻ r, ENNReal.ofReal (chi r) * ENNReal.ofReal (relDensity (g r) b) := by
  obtain ⟨hcm, hci, hcn, hcmass, _⟩ := ex_chi
  let R := fun r => chi r * relDensity (g r) b
  have hRm : Measurable R :=
    hcm.mul (ex_meas_rel hg measurable_const)
  have hRn : ∀ r, 0 ≤ R r := by
    intro r
    by_cases hr : chi r = 0
    · simp [R, hr]
    · exact mul_nonneg (hcn r) (ex_rel_nonneg (hn r hr) hb)
  have hreq :
      (∫⁻ r, ENNReal.ofReal (chi r) * ENNReal.ofReal (relDensity (g r) b)) =
        ∫⁻ r, ENNReal.ofReal (R r) := by
    apply lintegral_congr_ae
    apply Eventually.of_forall
    intro r
    exact (ENNReal.ofReal_mul (hcn r)).symm
  rw [hreq]
  by_cases htop : (∫⁻ r, ENNReal.ofReal (R r)) = ⊤
  · rw [htop]
    exact le_top
  have hRi := ex_integrable_nonneg hRm hRn htop
  have hgn : ∀ r, 0 ≤ chi r * g r := by
    intro r
    by_cases hr : chi r = 0
    · simp [hr]
    · exact mul_nonneg (hcn r) (hn r hr)
  have hgi : Integrable (fun r => chi r * g r) volume := by
    refine (hRi.add (hci.mul_const (Real.exp 1 * b))).mono'
      (hcm.mul hg).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn r)]
    change chi r * g r ≤ R r + chi r * (Real.exp 1 * b)
    by_cases hr : chi r = 0
    · simp [R, hr]
    · have h := mul_le_mul_of_nonneg_left
        (ex_rel_linear (hn r hr) hb) (hcn r)
      rw [mul_add] at h
      exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hRi
    (Eventually.of_forall hRn)]
  apply ENNReal.ofReal_le_ofReal
  let a := ∫ r, chi r * g r
  have ha : 0 ≤ a := integral_nonneg hgn
  change relDensity a b ≤ ∫ r, R r
  rcases ha.eq_or_lt with ha | ha
  · have hz : (fun r => chi r * g r) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall hgn) hgi).mp ha.symm
    have he : R =ᵐ[volume] (fun r => chi r * relDensity 0 b) := by
      filter_upwards [hz] with r hr
      change chi r * g r = 0 at hr
      rcases mul_eq_zero.mp hr with hc | hg'
      · simp [R, hc]
      · simp [R, hg']
    rw [← ha, integral_congr_ae he, integral_mul_const, hcmass, one_mul]
  · let D := Real.log (a / b)
    have hle : ∀ r, chi r * g r * D + chi r * (b - a) ≤ R r := by
      intro r
      by_cases hr : chi r = 0
      · simp [R, hr]
      · have h := mul_le_mul_of_nonneg_left
          (ex_rel_tangent (hn r hr) hb ha) (hcn r)
        dsimp [R, D]
        linarith
    have hi := integral_mono
      ((hgi.mul_const D).add (hci.mul_const (b - a))) hRi hle
    change (∫ r, (chi r * g r * D + chi r * (b - a))) ≤ ∫ r, R r at hi
    rw [integral_add (hgi.mul_const D) (hci.mul_const (b - a)),
      integral_mul_const, integral_mul_const, hcmass, one_mul] at hi
    change a * D + (b - a) ≤ ∫ r, R r at hi
    unfold relDensity
    dsimp [D] at hi
    linarith

private lemma ex_std_meas : Measurable (eqGas 1 0 1) := by
  unfold eqGas maxwellian
  fun_prop

private lemma ex_std_pos (z : Phase) : 0 < eqGas 1 0 1 z := by
  unfold eqGas maxwellian
  positivity

private lemma ex_kernel_entropy {g : ℝ → Phase → ℝ} {B : ℝ≥0∞}
    (hg : Measurable (Function.uncurry g))
    (hn : ∀ r, chi r ≠ 0 → ∀ z, 0 ≤ g r z)
    (he : ∀ r, chi r ≠ 0 → relEnt (g r) (eqGas 1 0 1) ≤ B) :
    relEnt (fun z => ∫ r, chi r * g r z) (eqGas 1 0 1) ≤ B := by
  let F := fun z : Phase => fun r : ℝ =>
    ENNReal.ofReal (chi r) *
      ENNReal.ofReal (relDensity (g r z) (eqGas 1 0 1 z))
  have hgm : Measurable (fun p : Phase × ℝ => g p.2 p.1) :=
    hg.comp (measurable_snd.prodMk measurable_fst)
  have hFm : Measurable (Function.uncurry F) :=
    (ex_chi.1.comp measurable_snd).ennreal_ofReal.mul
      (ex_meas_rel hgm (ex_std_meas.comp measurable_fst)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z : Phase, ∫⁻ r : ℝ, F z r := by
      unfold relEnt
      apply lintegral_mono
      intro z
      exact ex_rel_average
        (hg.comp (measurable_id.prodMk measurable_const))
        (fun r hr => hn r hr z) (ex_std_pos z)
    _ = ∫⁻ r : ℝ, ∫⁻ z : Phase, F z r :=
      lintegral_lintegral_swap hFm.aemeasurable
    _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (chi r) * B := by
      apply lintegral_mono
      intro r
      have hgr : Measurable (g r) :=
        hg.comp (measurable_const.prodMk measurable_id)
      dsimp only [F]
      rw [lintegral_const_mul _
        (ex_meas_rel hgr ex_std_meas).ennreal_ofReal]
      by_cases hr : chi r = 0
      · simp [hr]
      · exact mul_le_mul_of_nonneg_left (he r hr) bot_le
    _ = B := by
      rw [lintegral_mul_const _ ex_chi.1.ennreal_ofReal, ex_chi_mass, one_mul]

private lemma ex_entropy_translate (g : Phase → ℝ) (hg : Measurable g) (q : ℝ) :
    relEnt (fun z => g (z.1 - q, z.2)) (eqGas 1 0 1) =
      relEnt g (eqGas 1 0 1) := by
  let F := fun z : Phase =>
    ENNReal.ofReal (relDensity (g z) (eqGas 1 0 1 z))
  have hm : Measurable F := (ex_meas_rel hg ex_std_meas).ennreal_ofReal
  have hs : Measurable (fun z : Phase => F (z.1 - q, z.2)) :=
    hm.comp (show Measurable (fun z : Phase => (z.1 - q, z.2)) by fun_prop)
  change (∫⁻ z : Phase, F (z.1 - q, z.2)) = ∫⁻ z : Phase, F z
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ v : Vec3, F (x - q, v) :=
      lintegral_prod _ hs.aemeasurable
    _ = ∫⁻ x : ℝ, ∫⁻ v : Vec3, F (x, v) := by
      simp only [sub_eq_add_neg]
      exact lintegral_add_right_eq_self (fun x : ℝ => ∫⁻ v : Vec3, F (x, v)) (-q)
    _ = _ := (lintegral_prod _ hm.aemeasurable).symm

private noncomputable def exSpace (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  ∫ q, chi q * f t (z.1 - q, z.2)

private lemma ex_space_meas {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (exSpace f)) := by
  let g := fun p : ℝ × Phase => fun q : ℝ =>
    f p.1 (p.2.1 - q, p.2.2)
  have hg : Measurable (Function.uncurry g) := by
    exact hf.comp
      (show Measurable (fun p : (ℝ × Phase) × ℝ =>
        (p.1.1, (p.1.2.1 - p.2, p.1.2.2))) by fun_prop)
  exact ex_average_meas hg

private lemma ex_space_nonneg {p t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    ∀ z, 0 ≤ exSpace f t z := by
  intro z
  unfold exSpace
  exact integral_nonneg (fun q =>
    mul_nonneg (ex_chi.2.2.1 q) (hf.nonneg t ht _))

private lemma ex_space_entropy {p t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    relEnt (exSpace f t) (eqGas 1 0 1) ≤ relEnt (f t) (eqGas 1 0 1) := by
  let g := fun q : ℝ => fun z : Phase => f t (z.1 - q, z.2)
  have hgm : Measurable (Function.uncurry g) := by
    exact hf.meas.comp
      (show Measurable (fun p : ℝ × Phase =>
        (t, (p.2.1 - p.1, p.2.2))) by fun_prop)
  apply ex_kernel_entropy hgm
  · intro q _ z
    exact hf.nonneg t ht _
  · intro q _
    have hm : Measurable (f t) :=
      hf.meas.comp (measurable_const.prodMk measurable_id)
    exact (ex_entropy_translate (f t) hm q).le

private lemma ex_moll_eq (f : ℝ → Phase → ℝ) (T : ℝ) :
    moll f T = fun z => ∫ r, chi r * exSpace f (T - r) z := by
  funext z
  unfold moll exSpace
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  exact mul_assoc _ _ _

private lemma ex_moll_meas {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (T : ℝ) :
    Measurable (moll f T) := by
  rw [ex_moll_eq]
  apply ex_average_meas
  exact (ex_space_meas hf).comp
    (show Measurable (fun p : Phase × ℝ => (T - p.2, p.1)) by fun_prop)

private lemma ex_moll_relEnt {p T h : ℝ} (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : ∀ t ∈ Icc (0 : ℝ) T,
      relEnt (f t) (eqGas 1 0 1) ≤ ENNReal.ofReal h) :
    relEnt (moll f T) (eqGas 1 0 1) ≤ ENNReal.ofReal h := by
  let g := fun r : ℝ => exSpace f (T - r)
  have hgm : Measurable (Function.uncurry g) := by
    exact (ex_space_meas hf.meas).comp
      (show Measurable (fun p : ℝ × Phase => (T - p.1, p.2)) by fun_prop)
  rw [ex_moll_eq]
  apply ex_kernel_entropy hgm
  · intro r hr
    exact ex_space_nonneg (ex_chi_time hT hr).1 hf
  · intro r hr
    have ht := ex_chi_time hT hr
    exact (ex_space_entropy ht.1 hf).trans (he _ ht)

private lemma ex_rel_lower_integral {g k : Vec3 → ℝ}
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hi : Integrable k volume)
    (hle : ∀ v, k v ≤ relDensity (g v) (stdGas v)) :
    ENNReal.ofReal (∫ v, k v) ≤
      ∫⁻ v, ENNReal.ofReal (relDensity (g v) (stdGas v)) := by
  let R := fun v => relDensity (g v) (stdGas v)
  have hm : Measurable stdGas := by
    unfold stdGas maxwellian
    fun_prop
  have hr : Measurable R := ex_meas_rel hg hm
  have hnn : ∀ v, 0 ≤ R v :=
    fun v => ex_rel_nonneg (hn v) (ex_std_pos (0, v))
  by_cases ht : (∫⁻ v, ENNReal.ofReal (R v)) = ⊤
  · exact le_top.trans_eq ht.symm
  have hRi := ex_integrable_nonneg hr hnn ht
  change ENNReal.ofReal (∫ v, k v) ≤ ∫⁻ v, ENNReal.ofReal (R v)
  rw [← ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal (integral_mono hi hRi hle)

private lemma ex_log_ratio {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (u v : Vec3) :
    Real.log (maxwellian ρ u θ v / stdGas v) =
      -(-Real.log ρ + 3 / 2 * Real.log θ) + ‖v‖ ^ 2 / 2 -
        ‖v - u‖ ^ 2 / (2 * θ) := by
  have hstd : 0 < stdGas v := ex_std_pos (0, v)
  rw [Real.log_div (maxwellian_pos hρ hθ u v).ne' hstd.ne']
  unfold stdGas maxwellian
  simp (disch := positivity) only [sub_zero, mul_one, one_mul,
    Real.log_mul, Real.log_rpow, Real.log_exp, Real.log_one]
  ring

private lemma ex_defect_nonneg {ρ θ E : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (he : 3 * ρ * θ ≤ E) :
    0 ≤ E - 3 - 5 * (ρ - 1) -
      2 * (ρ * (-Real.log ρ + 3 / 2 * Real.log θ)) := by
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos hθ) hρ.le
  have hr := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hρ)) hρ.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hρ.ne'] at hr
  linarith

private lemma ex_positive_defect {g : Vec3 → ℝ}
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hi : Integrable g volume)
    (hei : Integrable (fun v => g v * ‖v‖ ^ 2) volume)
    (hmi : Integrable stdGas volume)
    (hρ : 0 < dens g) (hθ : 0 < tempV g)
    (hci : Integrable (fun v => g v * ‖v - meanV g‖ ^ 2) volume)
    (hc : (∫ v, g v * ‖v - meanV g‖ ^ 2) = 3 * dens g * tempV g)
    (he : 3 * dens g * tempV g ≤ ∫ v, g v * ‖v‖ ^ 2) :
    ENNReal.ofReal |(∫ v, g v * ‖v‖ ^ 2) - 3 -
      5 * (dens g - 1) - 2 * (dens g * gasEnt g)| ≤
      2 * ∫⁻ v, ENNReal.ofReal (relDensity (g v) (stdGas v)) := by
  let ρ := dens g
  let θ := tempV g
  let u := meanV g
  let M := maxwellian ρ u θ
  let E := ∫ v, g v * ‖v‖ ^ 2
  let k := fun v => g v * (-gasEnt g) + (g v * ‖v‖ ^ 2) / 2 -
    (g v * ‖v - u‖ ^ 2) / (2 * θ) - M v + stdGas v
  obtain ⟨hstd, _, _, hmass⟩ := ex_std_moments
  have hM : (∫ v, M v) = ρ := hmass ρ θ u hρ hθ
  have hMi : Integrable M volume := by
    by_contra hn'
    rw [integral_undef hn'] at hM
    exact hρ.ne hM
  have h₁ := hi.mul_const (-gasEnt g)
  have h₂ := hei.div_const 2
  have h₃ : Integrable (fun v => g v * ‖v - u‖ ^ 2 / (2 * θ)) volume :=
    hci.div_const (2 * θ)
  have h₁₂ : Integrable (fun v =>
      g v * (-gasEnt g) + g v * ‖v‖ ^ 2 / 2) volume :=
    h₁.add h₂
  have h₁₂₃ : Integrable (fun v =>
      g v * (-gasEnt g) + g v * ‖v‖ ^ 2 / 2 -
        g v * ‖v - u‖ ^ 2 / (2 * θ)) volume :=
    h₁₂.sub h₃
  have h₁₂₃M : Integrable (fun v =>
      g v * (-gasEnt g) + g v * ‖v‖ ^ 2 / 2 -
        g v * ‖v - u‖ ^ 2 / (2 * θ) - M v) volume :=
    h₁₂₃.sub hMi
  have hki : Integrable k volume := h₁₂₃M.add hmi
  have hle : ∀ v, k v ≤ relDensity (g v) (stdGas v) := by
    intro v
    have hstdv : 0 < stdGas v := ex_std_pos (0, v)
    have h := ex_rel_tangent (hn v) hstdv (maxwellian_pos hρ hθ u v)
    change g v * Real.log (maxwellian ρ u θ v / stdGas v) -
      M v + stdGas v ≤ _ at h
    rw [ex_log_ratio hρ hθ] at h
    unfold k
    unfold gasEnt
    dsimp only [ρ, θ, u] at h ⊢
    convert h using 1
    ring
  have hk := ex_rel_lower_integral hg hn hki hle
  have hval : 2 * (∫ v, k v) =
      E - 3 - 5 * (ρ - 1) - 2 * (ρ * gasEnt g) := by
    unfold k
    rw [integral_add h₁₂₃M hmi, integral_sub h₁₂₃ hMi,
      integral_sub h₁₂ h₃, integral_add h₁ h₂,
      integral_mul_const, integral_div, integral_div, hM, hstd]
    have hc' : (∫ v, g v * ‖v - u‖ ^ 2) = 3 * ρ * θ := hc
    rw [hc']
    change 2 * (ρ * (-gasEnt g) + E / 2 -
      3 * ρ * θ / (2 * θ) - ρ + 1) = _
    have ht : θ ≠ 0 := hθ.ne'
    field_simp
    <;> ring
  have hnn : 0 ≤ E - 3 - 5 * (ρ - 1) - 2 * (ρ * gasEnt g) :=
    ex_defect_nonneg hρ hθ he
  change ENNReal.ofReal |E - 3 - 5 * (ρ - 1) - 2 * (ρ * gasEnt g)| ≤ _
  rw [abs_of_nonneg hnn, ← hval,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  rw [htwo]
  exact mul_le_mul_of_nonneg_left hk bot_le

/-- The local Maxwellian minimizes the entropy at fixed moments. -/
private lemma ex_moll_defect {p W T : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hT : 1 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) :
    ∀ x : ℝ, ENNReal.ofReal |exDefect (moll f T) x| ≤
      2 * ∫⁻ v : Vec3,
        ENNReal.ofReal (relDensity (moll f T (x, v)) (stdGas v)) := by
  intro x
  let g := fun v : Vec3 => moll f T (x, v)
  have hg : Measurable g :=
    (ex_moll_meas hf.meas T).comp (measurable_const.prodMk measurable_id)
  have hn : ∀ v, 0 ≤ g v := fun v => ex_moll_nonneg hT hf (x, v)
  have hi : ∀ φ, exTest φ → Integrable (fun v => g v * φ v) volume :=
    fun φ hφ => (ex_test_all hp hW hT hf hw φ hφ).1 x
  have h1 : exTest (fun _ => 1) := Or.inl rfl
  have hE : exTest (fun v => ‖v‖ ^ 2) := Or.inr (Or.inr rfl)
  obtain ⟨D, _, _, hD⟩ := ex_velocity_majorant hp hW
  have hgi : Integrable g volume := by
    simpa only [mul_one] using hi _ h1
  have hmi : Integrable stdGas volume := by
    simpa only [mul_one] using (hD _ h1).2.1
  have hei := hi _ hE
  have hEnergy : exEnergy (moll f T) x = (∫ v, g v * ‖v‖ ^ 2) - 3 := by
    change (∫ v, (g v - stdGas v) * ‖v‖ ^ 2) = _
    simp only [sub_mul]
    rw [integral_sub hei (hD _ hE).2.1, ex_std_moments.2.2.1]
  unfold exDefect
  rw [hEnergy]
  change ENNReal.ofReal |(∫ v, g v * ‖v‖ ^ 2) - 3 -
    5 * (dens g - 1) - 2 * (dens g * gasEnt g)| ≤
      2 * ∫⁻ v, ENNReal.ofReal (relDensity (g v) (stdGas v))
  rcases (ex_velocity_identities hn hi).2 with ⟨hρ, hz⟩ |
    ⟨hρ, hθ, hci, hc, he⟩
  · have hzero : (∫ v, g v * ‖v‖ ^ 2) = 0 := by
      have heq : (fun v => g v * ‖v‖ ^ 2) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with v hv
        change g v = 0 at hv
        simp [hv]
      rw [integral_congr_ae heq, integral_zero]
    have hr : (∫⁻ v, ENNReal.ofReal (relDensity (g v) (stdGas v))) = 1 := by
      calc
        _ = ∫⁻ v, ENNReal.ofReal (stdGas v) := by
          apply lintegral_congr_ae
          filter_upwards [hz] with v hv
          change g v = 0 at hv
          simp [hv, relDensity]
        _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hmi
            (Eventually.of_forall (fun v => (ex_std_pos (0, v)).le)),
            ex_std_moments.1, ENNReal.ofReal_one]
    rw [hzero, hρ, hr]
    norm_num
  · exact ex_positive_defect hg hn hgi hei hmi hρ hθ hci hc he

/-- The thermodynamic entropy defect is bounded by twice the relative entropy. -/
private lemma ex_moll_entropy {p W T h : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hT : 1 ≤ T) (hh : 0 ≤ h)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W)
    (he : ∀ t ∈ Icc (0 : ℝ) T, relEnt (f t) (eqGas 1 0 1) ≤ ENNReal.ofReal h) :
    (∫⁻ x : ℝ, ENNReal.ofReal |exDefect (moll f T) x|) ≤
      ENNReal.ofReal (2 * h) := by
  have hm := ex_moll_meas hf.meas T
  have hrel := (ex_meas_rel hm ex_std_meas).ennreal_ofReal
  have hs := ex_moll_relEnt hT hf he
  have hd := ex_moll_defect hp hW hT hf hw
  calc
    _ ≤ ∫⁻ x : ℝ, (2 : ℝ≥0∞) * ∫⁻ v : Vec3,
        ENNReal.ofReal (relDensity (moll f T (x, v)) (stdGas v)) :=
      lintegral_mono hd
    _ = 2 * relEnt (moll f T) (eqGas 1 0 1) := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      unfold relEnt
      congr 1
      exact (lintegral_prod _ hrel.aemeasurable).symm
    _ ≤ 2 * ENNReal.ofReal h := mul_le_mul_of_nonneg_left hs bot_le
    _ = ENNReal.ofReal (2 * h) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

private lemma ex_of_lintegral {g : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc : Continuous g)
    (h : (∫⁻ x : ℝ, ENNReal.ofReal |g x|) ≤ ENNReal.ofReal B) :
    exBound g B := by
  apply ex_ordered hB
  intro a b hab
  rw [intervalIntegral.integral_of_le hab.le, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm g).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x => norm_nonneg (g x)))
    hc.norm.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]
  have hle : (∫⁻ x in Ioc a b, ENNReal.ofReal |g x|) ≤ ENNReal.ofReal B :=
    (setLIntegral_le_lintegral _ _).trans h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hB)

private lemma ex_entropy_bound {G : Phase → ℝ} {B h : ℝ} (hh : 0 ≤ h)
    (hr : Continuous (exRho G)) (he : Continuous (exEnergy G))
    (hs : Continuous (exEntropy G))
    (hm : exBound (fun x => exRho G x - 1) B)
    (hE : exBound (exEnergy G) B)
    (hd : (∫⁻ x : ℝ, ENNReal.ofReal |exDefect G x|) ≤ ENNReal.ofReal (2 * h)) :
    exBound (exEntropy G) (3 * B + h) := by
  have hmc : Continuous (fun x => exRho G x - 1) :=
    hr.sub continuous_const
  have h5 : Continuous (fun x => 5 * (exRho G x - 1)) :=
    continuous_const.mul hmc
  have h2 : Continuous (fun x => 2 * exEntropy G x) :=
    continuous_const.mul hs
  have h15 : Continuous (fun x => exEnergy G x - 5 * (exRho G x - 1)) :=
    he.sub h5
  have hdc : Continuous (exDefect G) := h15.sub h2
  have hdb := ex_of_lintegral (by positivity : 0 ≤ 2 * h) hdc hd
  intro a b
  have h₁ := hdb a b
  unfold exDefect at h₁
  rw [intervalIntegral.integral_sub
      (h15.intervalIntegrable a b) (h2.intervalIntegrable a b),
    intervalIntegral.integral_sub
      (he.intervalIntegrable a b) (h5.intervalIntegrable a b),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h₁
  have h₂ := abs_le.mp (hm a b)
  have h₃ := abs_le.mp (hE a b)
  have h₄ := abs_le.mp h₁
  apply abs_le.mpr
  constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

private lemma ex_ftc {g : ℝ → ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun u => ∫ r in a..u, g r) (g x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable a x) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- A bounded excess of density makes the mass coordinate onto. -/
private lemma ex_onto {Y ρ : ℝ → ℝ} {d B : ℝ}
    (hρ : Continuous ρ) (hB : 0 ≤ B)
    (hform : ∀ x, Y x = (∫ r in (0 : ℝ)..x, ρ r) - d)
    (hm : exBound (fun x => ρ x - 1) B) :
    (∀ x, HasDerivAt Y (ρ x) x) ∧ Function.Surjective Y := by
  have hY : ∀ x, HasDerivAt Y (ρ x) x := by
    intro x
    rw [show Y = fun u => (∫ r in (0 : ℝ)..u, ρ r) - d from funext hform]
    exact (ex_ftc hρ 0 x).sub_const d
  refine ⟨hY, ?_⟩
  have hc : Continuous Y := continuous_iff_continuousAt.mpr
    (fun x => (hY x).continuousAt)
  have hnear : ∀ x, |Y x - (x - d)| ≤ B := by
    intro x
    have hx := hm 0 x
    rw [intervalIntegral.integral_sub (hρ.intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hx
    rw [hform]
    convert hx using 2
    ring
  intro y
  let a := y + d - B
  let b := y + d + B
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith
  have ha : Y a ≤ y := by
    have h := (abs_le.mp (hnear a)).2
    dsimp [a] at h ⊢
    linarith
  have hb : y ≤ Y b := by
    have h := (abs_le.mp (hnear b)).1
    dsimp [b] at h ⊢
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hc.continuousOn
    (show y ∈ Icc (Y a) (Y b) from ⟨ha, hb⟩)
  exact ⟨x, hx⟩

/-- A nonconstant level interval would have zero density at its chosen inverse. -/
private lemma ex_inverse {Y ρ : ℝ → ℝ}
    (hY : ∀ x, HasDerivAt Y (ρ x) x)
    (hρ : ∀ x, 0 ≤ ρ x)
    (hn : ∀ y, ρ (Function.invFun Y y) ≠ 0) :
    ∀ x, Function.invFun Y (Y x) = x := by
  have hmono : Monotone Y := by
    apply monotone_of_deriv_nonneg (fun x => (hY x).differentiableAt)
    intro x
    rw [(hY x).deriv]
    exact hρ x
  intro x
  let z := Function.invFun Y (Y x)
  have hz : Y z = Y x := Function.invFun_eq ⟨x, rfl⟩
  change z = x
  by_contra hne
  have hlt : min z x < max z x := by
    rcases lt_or_gt_of_ne hne with h | h
    · rwa [min_eq_left h.le, max_eq_right h.le]
    · rwa [min_eq_right h.le, max_eq_left h.le]
  have hmin : Y (min z x) = Y z := by
    rcases le_total z x with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hz]
  have hmax : Y (max z x) = Y z := by
    rcases le_total z x with h | h
    · rw [max_eq_right h, hz]
    · rw [max_eq_left h]
  have hflat : ∀ u ∈ Icc (min z x) (max z x), Y u = Y z := by
    intro u hu
    exact le_antisymm ((hmono hu.2).trans_eq hmax)
      (hmin.symm.trans_le (hmono hu.1))
  have hmem : z ∈ Icc (min z x) (max z x) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hzero : HasDerivWithinAt Y 0 (Icc (min z x) (max z x)) z := by
    exact (hasDerivAt_const z (Y z)).hasDerivWithinAt.congr hflat rfl
  have hud : UniqueDiffWithinAt ℝ (Icc (min z x) (max z x)) z :=
    uniqueDiffOn_Icc hlt z hmem
  have heq : ρ z = 0 :=
    ((hY z).hasDerivWithinAt.derivWithin hud).symm.trans
      (hzero.derivWithin hud)
  exact hn (Y x) heq

/-- Change of the interval of integration by the mass coordinate. -/
private lemma ex_transfer {Y ρ g k : ℝ → ℝ} {B : ℝ}
    (hρ : Continuous ρ) (hY : ∀ x, HasDerivAt Y (ρ x) x)
    (honto : Function.Surjective Y) (hg : Continuous g)
    (hlink : ∀ x, g (Y x) * ρ x = k x) (hk : exBound k B) :
    exBound g B := by
  have hc : Continuous Y :=
    continuous_iff_continuousAt.mpr (fun x => (hY x).continuousAt)
  have hkc : Continuous k := by
    rw [show k = fun x => g (Y x) * ρ x from funext (fun x => (hlink x).symm)]
    exact (hg.comp hc).mul hρ
  intro y₁ y₂
  obtain ⟨a, rfl⟩ := honto y₁
  obtain ⟨b, rfl⟩ := honto y₂
  have hd : ∀ x, HasDerivAt (fun u => ∫ y in Y a..Y u, g y) (k x) x := by
    intro x
    rw [← hlink x]
    exact (ex_ftc hg (Y a) (Y x)).comp x (hY x)
  have hi : (∫ x in a..b, k x) = ∫ y in Y a..Y b, g y := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hkc.intervalIntegrable a b)
  rw [← hi]
  exact hk a b

private lemma ex_slice {I : Set ℝ} {k : ℝ → ℝ → ℝ} {t : ℝ}
    (hk : Tame I k) (ht : t ∈ I) :
    ContDiff ℝ 1 (k t) := by
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (t, y)) :=
    contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ (⊤ : ℕ∞) (k t) := by
    apply contDiffOn_univ.mp
    exact hk.1.comp hmap.contDiffOn (fun y _ => ⟨ht, mem_univ y⟩)
  exact hs.of_le (by simp)

private lemma ex_tau_cont {V : FluidPar} {F : Flow} {I : Set ℝ} {t : ℝ}
    (hs : F.Solves V I) (ht : t ∈ I) :
    Continuous (F.τ V t) := by
  have hp' := (ex_slice hs.tame_p ht).continuous
  have hp : Continuous (F.p t) := by
    have hc : Continuous (fun y => F.p t y - 1 + 1) :=
      hp'.add continuous_const
    simpa only [sub_add_cancel] using hc
  have he := (ex_slice hs.tame_S ht).continuous
  unfold Flow.τ
  exact (hp.rpow_const (fun y => Or.inl (hs.p_pos t ht y).ne')).mul
    (he.div_const V.cp).rexp

/-- For the monatomic gas the specific volume is the inverse density. -/
private lemma ex_tau_identity {V : FluidPar} (hV : IsGasPar V)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ((ρ * θ) ^ (-(1 / V.γ)) *
      Real.exp ((3 / 2 * Real.log θ - Real.log ρ) / V.cp) - 1) * ρ =
      -(ρ - 1) := by
  rw [Real.rpow_def_of_pos (mul_pos hρ hθ), ← Real.exp_add,
    Real.log_mul hρ.ne' hθ.ne']
  have he : (Real.log ρ + Real.log θ) * (-(1 / V.γ)) +
      (3 / 2 * Real.log θ - Real.log ρ) / V.cp = -Real.log ρ := by
    rw [FluidPar.cp, hV.γ_eq]
    ring
  rw [he, Real.exp_neg, Real.exp_log hρ, sub_mul, inv_mul_cancel₀ hρ.ne']
  ring

private lemma ex_gas_bounds {V : FluidPar} (hV : IsGasPar V)
    {ts T B h : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    {f : ℝ → Phase → ℝ}
    (hs : (gasFlow V ts f).Solves V (Ioi (T - 1)))
    (hr : Continuous (exRho (moll f T)))
    (hr₀ : ∀ x, 0 ≤ exRho (moll f T) x)
    (he : Continuous (exEnergy (moll f T)))
    (hm : exBound (fun x => exRho (moll f T) x - 1) B)
    (hv : ∀ i, exBound (exMom (moll f T) i) B)
    (hE : exBound (exEnergy (moll f T)) B)
    (hd : (∫⁻ x : ℝ, ENNReal.ofReal |exDefect (moll f T) x|) ≤
      ENNReal.ofReal (2 * h)) :
    exBound (fun y => (gasFlow V ts f).τ V T y - 1) B ∧
    exBound ((gasFlow V ts f).u T) B ∧
    exBound ((gasFlow V ts f).w₁ T) B ∧
    exBound ((gasFlow V ts f).w₂ T) B ∧
    exBound ((gasFlow V ts f).S T) (3 * B + h) := by
  let G := moll f T
  let F := gasFlow V ts f
  let Y := massY ts f T
  let d := ∫ r in ts..T, massFlux (fun v => moll f r (0, v))
  have ht : T ∈ Ioi (T - 1) := mem_Ioi.mpr (by linarith)
  have hform : ∀ x, Y x = (∫ r in (0 : ℝ)..x, exRho G r) - d :=
    fun _ => rfl
  obtain ⟨hY, honto⟩ := ex_onto hr hB hform hm
  have hp : ∀ y, 0 < dens (gasAt ts f T y) * tempV (gasAt ts f T y) :=
    hs.p_pos T ht
  have hn : ∀ y, exRho G (Function.invFun Y y) ≠ 0 := by
    intro y hy
    have hy' := hp y
    change 0 < exRho G (Function.invFun Y y) * tempV (gasAt ts f T y) at hy'
    rw [hy, zero_mul] at hy'
    exact (lt_irrefl _ hy')
  have hinv := ex_inverse hY hr₀ hn
  have hgas : ∀ x, gasAt ts f T (Y x) = fun v => G (x, v) := by
    intro x
    change (fun v => G (Function.invFun Y (Y x), v)) = _
    rw [hinv x]
  have hrpos : ∀ x, 0 < exRho G x := by
    intro x
    have hx := hn (Y x)
    rw [hinv x] at hx
    exact lt_of_le_of_ne (hr₀ x) (Ne.symm hx)
  have htpos : ∀ x, 0 < tempV (fun v => G (x, v)) := by
    intro x
    have hx := hp (Y x)
    rw [hgas x] at hx
    change 0 < exRho G x * tempV (fun v => G (x, v)) at hx
    by_contra! h
    exact (not_le.mpr hx) (mul_nonpos_of_nonneg_of_nonpos (hr₀ x) h)
  have hτ : exBound (fun y => F.τ V T y - 1) B := by
    refine ex_transfer hr hY honto
      ((ex_tau_cont hs ht).sub continuous_const) ?_ (ex_neg hm)
    intro x
    change ((dens (gasAt ts f T (Y x)) * tempV (gasAt ts f T (Y x))) ^
      (-(1 / V.γ)) *
      Real.exp ((3 / 2 * Real.log (tempV (gasAt ts f T (Y x))) -
        Real.log (dens (gasAt ts f T (Y x)))) / V.cp) - 1) * exRho G x =
          -(exRho G x - 1)
    rw [hgas x]
    exact ex_tau_identity hV (hrpos x) (htpos x)
  have hvel : ∀ i : Fin 3,
      Continuous (fun y => meanV (gasAt ts f T y) i) →
      exBound (fun y => meanV (gasAt ts f T y) i) B := by
    intro i hc
    refine ex_transfer hr hY honto hc ?_ (hv i)
    intro x
    rw [hgas x]
    exact mul_comm _ _
  have hSc : Continuous (F.S T) := (ex_slice hs.tame_S ht).continuous
  have hlink : ∀ x, F.S T (Y x) * exRho G x = exEntropy G x := by
    intro x
    change (3 / 2 * Real.log (tempV (gasAt ts f T (Y x))) -
      Real.log (dens (gasAt ts f T (Y x)))) * exRho G x = exEntropy G x
    rw [hgas x]
    unfold exEntropy gasEnt
    ring
  have hYc : Continuous Y :=
    continuous_iff_continuousAt.mpr (fun x => (hY x).continuousAt)
  have hEc : Continuous (exEntropy G) := by
    rw [show exEntropy G = fun x => F.S T (Y x) * exRho G x from
      funext (fun x => (hlink x).symm)]
    exact (hSc.comp hYc).mul hr
  have hSb := ex_entropy_bound hh hr he hEc hm hE hd
  exact ⟨hτ, hvel 0 (ex_slice hs.tame_u ht).continuous,
    hvel 1 (ex_slice hs.tame_w₁ ht).continuous,
    hvel 2 (ex_slice hs.tame_w₂ ht).continuous,
    ex_transfer hr hY honto hSc hlink hSb⟩

private lemma ex_u_size {V : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hl : LateFlow V C T F Jst) (y : ℝ) :
    |F.u T y| ≤ C * T ^ (-(1 / 4) : ℝ) := by
  have hj := hl.J_le T le_rfl y
  have hj₀ : 0 ≤ Jst T y := by
    refine le_trans ?_ hj
    unfold Flow.absDU Flow.absDR
    positivity
  have hu := hl.size T le_rfl y
  unfold Flow.absU at hu
  linarith [abs_nonneg (F.p' T y), abs_nonneg (F.w₁ T y),
    abs_nonneg (F.w₂ T y), abs_nonneg (F.S T y)]

private lemma ex_st_bound {V : FluidPar} {C T A : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hl : LateFlow V C T F Jst)
    (hS : exBound (F.S T) A) :
    exBound (F.St V T)
      (A + |V.α| * (C * T ^ (-(1 / 4) : ℝ) + C * T ^ (-(1 / 4) : ℝ))) := by
  have ht : T ∈ Ioi (T - 1) := mem_Ioi.mpr (by linarith)
  have hu := ex_slice hl.solves.tame_u ht
  have hdu : Continuous (deriv (F.u T)) := hu.continuous_deriv le_rfl
  have hs := (ex_slice hl.solves.tame_S ht).continuous
  have hc : Continuous (fun y => V.α * deriv (F.u T) y) :=
    continuous_const.mul hdu
  intro a b
  change |∫ y in a..b, (F.S T y + V.α * deriv (F.u T) y)| ≤ _
  rw [intervalIntegral.integral_add
    (hs.intervalIntegrable a b) (hc.intervalIntegrable a b),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hu.differentiable one_ne_zero x) (hdu.intervalIntegrable a b)]
  refine (abs_add_le _ _).trans (add_le_add (hS a b) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((ex_abs_sub _ _).trans (add_le_add (ex_u_size hl b) (ex_u_size hl a)))
    (abs_nonneg _)

private lemma ex_sound_bound {V : FluidPar} {T A B : ℝ} {F : Flow}
    (hs : F.Solves V (Ioi (T - 1)))
    (hτ : exBound (fun y => F.τ V T y - 1) B)
    (hS : exBound (F.S T) A) :
    exBound (fun y => Real.sqrt V.γ * (F.S T y / V.cp - (F.τ V T y - 1)))
      (|Real.sqrt V.γ| * (A / |V.cp| + B)) := by
  have ht : T ∈ Ioi (T - 1) := mem_Ioi.mpr (by linarith)
  have hc := (ex_slice hs.tame_S ht).continuous
  have htc : Continuous (fun y => F.τ V T y - 1) :=
    (ex_tau_cont hs ht).sub continuous_const
  intro a b
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((hc.div_const V.cp).intervalIntegrable a b) (htc.intervalIntegrable a b),
    intervalIntegral.integral_div, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (ex_abs_sub _ _).trans (add_le_add ?_ (hτ a b))
  rw [abs_div]
  exact div_le_div_of_nonneg_right (hS a b) (abs_nonneg _)

private lemma ex_waves (V : FluidPar) (C T A B : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (F : Flow) (Jst : ℝ → ℝ → ℝ),
      LateFlow V C T F Jst →
      exBound (fun y => F.τ V T y - 1) B →
      exBound (F.u T) B → exBound (F.w₁ T) B → exBound (F.w₂ T) B →
      exBound (F.S T) A →
      ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z V i T y| ≤ K := by
  let R := C * T ^ (-(1 / 4) : ℝ)
  let D := |Real.sqrt V.γ| * (A / |V.cp| + B)
  let E := A + |V.α| * (R + R)
  let K := max 1 (max B (max (B + D) E))
  have hKB : B ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hKD : B + D ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKE : E ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro F Jst hl hτ hu hw₁ hw₂ hS i a b
  have ht : T ∈ Ioi (T - 1) := mem_Ioi.mpr (by linarith)
  let q : ℝ → ℝ := fun y =>
    Real.sqrt V.γ * (F.S T y / V.cp - (F.τ V T y - 1))
  have hq : exBound q D := ex_sound_bound hl.solves hτ hS
  have huc := (ex_slice hl.solves.tame_u ht).continuous
  have hsc := (ex_slice hl.solves.tame_S ht).continuous
  have htc : Continuous (fun y => F.τ V T y - 1) :=
    (ex_tau_cont hl.solves ht).sub continuous_const
  have hqc : Continuous q :=
    continuous_const.mul ((hsc.div_const V.cp).sub htc)
  fin_cases i
  · change |∫ y in a..b, (F.u T y + q y)| ≤ K
    rw [intervalIntegral.integral_add
      (huc.intervalIntegrable a b) (hqc.intervalIntegrable a b)]
    exact (abs_add_le _ _).trans ((add_le_add (hu a b) (hq a b)).trans hKD)
  · change |∫ y in a..b, (F.u T y - q y)| ≤ K
    rw [intervalIntegral.integral_sub
      (huc.intervalIntegrable a b) (hqc.intervalIntegrable a b)]
    exact (ex_abs_sub _ _).trans ((add_le_add (hu a b) (hq a b)).trans hKD)
  · change |∫ y in a..b, F.St V T y| ≤ K
    exact (ex_st_bound hl hS a b).trans hKE
  · change |∫ y in a..b, F.w₁ T y| ≤ K
    exact (hw₁ a b).trans hKB
  · change |∫ y in a..b, F.w₂ T y| ≤ K
    exact (hw₂ a b).trans hKB

/-- The first step in the proof of Proposition 6.7: at a fixed time the integrals of the five waves over all intervals are bounded. -/
theorem gas_primitives (H : CitedInputs) {p P h ts T K₀ : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hts : 1 ≤ ts) (hT : ts + 1 ≤ T) (hK : 0 < K₀)
    {V : FluidPar} (hV : IsGasPar V) {C : ℝ} (hC : 1 ≤ C) : ∃ K₁ ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
      ExcessBound K₀ f₀ (eqGas 1 0 1) → ∀ Jst : ℝ → ℝ → ℝ, LateFlow V C T (gasFlow V ts f) Jst →
        ∀ i y₁ y₂, |∫ y in y₁..y₂, (gasFlow V ts f).z V i T y| ≤ K₁ := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 ≤ T := by linarith
  obtain ⟨W, hW, hnorm⟩ := ex_uniform H hp hP hh
  obtain ⟨B, hB, hbal⟩ := ex_balance_window H hp hW hT₀ hK.le
  obtain ⟨K₁, hK₁, hwave⟩ := ex_waves V C T (3 * B + h) B
  refine ⟨K₁, hK₁, ?_⟩
  intro f f₀ hf hf₀ he hk Jst hl
  have hw := hnorm f f₀ hf hf₀ he
  have hb := hbal f f₀ hf hw hk
  have het := ex_entropy_time hp hT₀ hf he
  obtain ⟨hr, hr₀, hec, hm, hv, hE⟩ :=
    ex_moll_moments hp hW hT₁ hB hf hw hb
  have hd := ex_moll_entropy hp hW hT₁ hh.le hf hw het
  obtain ⟨hτ, hu, hw₁, hw₂, hS⟩ :=
    ex_gas_bounds hV hB hh.le hl.solves hr hr₀ hec hm hv hE hd
  exact hwave (gasFlow V ts f) Jst hl hτ hu hw₁ hw₂ hS

end DiffusionWaves
