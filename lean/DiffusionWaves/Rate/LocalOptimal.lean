-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs
public import DiffusionWaves.Rate.IntegrableEntropy
public import DiffusionWaves.Rate.TheoremFive
public import DiffusionWaves.Rate.CorollaryLimit

public import DiffusionWaves.Line.LowerClass
public import DiffusionWaves.Line.LowerMass
public import DiffusionWaves.Line.LowerMomentum

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma lo_cont (ρ : ℝ) (U : Vec3) (θ : ℝ) :
    Continuous (fun v => maxwellian ρ U θ v) := by
  unfold maxwellian
  fun_prop

private lemma lo_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U v : Vec3) :
    0 < maxwellian ρ U θ v := by
  unfold maxwellian
  positivity

-- Remove the gas from a bounded cylinder in phase space.

private noncomputable def loHole (a : ℝ) (S : Set Vec3) (M : Phase → ℝ) : Phase → ℝ :=
  ((Icc (0 : ℝ) a ×ˢ S)ᶜ).indicator M

private lemma lo_inside {a : ℝ} {S : Set Vec3} {M : Phase → ℝ} {z : Phase}
    (hz : z ∈ Icc (0 : ℝ) a ×ˢ S) : loHole a S M z = 0 := by
  unfold loHole
  apply Set.indicator_of_notMem
  exact fun h => h hz

private lemma lo_outside {a : ℝ} {S : Set Vec3} {M : Phase → ℝ} {z : Phase}
    (hz : z ∉ Icc (0 : ℝ) a ×ˢ S) : loHole a S M z = M z := by
  unfold loHole
  apply Set.indicator_of_mem
  exact hz

private lemma lo_meas {a ρ θ : ℝ} {U : Vec3} {S : Set Vec3} (hS : MeasurableSet S) :
    Measurable (loHole a S (eqGas ρ U θ)) := by
  exact ((lo_cont ρ U θ).measurable.comp measurable_snd).indicator
    (measurableSet_Icc.prod hS).compl

private lemma lo_nonneg {a ρ θ : ℝ} {U : Vec3} {S : Set Vec3}
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∀ z, 0 ≤ loHole a S (eqGas ρ U θ) z := by
  intro z
  by_cases hz : z ∈ Icc (0 : ℝ) a ×ˢ S
  · rw [lo_inside hz]
  · rw [lo_outside hz]
    exact (lo_pos hρ hθ U z.2).le

private lemma lo_norm (p a : ℝ) (S : Set Vec3) (M : Phase → ℝ) :
    phaseNorm p (loHole a S M) ≤ phaseNorm p M := by
  unfold phaseNorm
  refine essSup_mono_ae ?_
  filter_upwards with z
  by_cases hz : z ∈ Icc (0 : ℝ) a ×ˢ S
  · simp [lo_inside hz]
  · simp [lo_outside hz]

private lemma lo_norm_congr {g g' : Phase → ℝ} (p : ℝ) (M : Phase → ℝ)
    (he : g =ᵐ[volume] g') :
    phaseNorm p (fun z => g z - M z) = phaseNorm p (fun z => g' z - M z) := by
  unfold phaseNorm
  apply essSup_congr_ae
  filter_upwards [he] with z hz
  simp only [hz]

private lemma lo_interval {a x y : ℝ} (ha : 0 < a) (hxy : x < y) (b : ℝ) :
    |∫ r in x..y, (Icc (0 : ℝ) a).indicator (fun _ => b) r| ≤ a * |b| := by
  rw [intervalIntegral.integral_of_le hxy.le, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, abs_mul]
  have hm : volume (Ioc x y ∩ Icc (0 : ℝ) a) ≤ volume (Icc (0 : ℝ) a) :=
    measure_mono inter_subset_right
  have hle := ENNReal.toReal_mono (by simp) hm
  rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha.le] at hle
  change |(volume (Ioc x y ∩ Icc (0 : ℝ) a)).toReal| * |b| ≤ _
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private noncomputable def loMoment (S : Set Vec3) (m w : Vec3 → ℝ) : ℝ :=
  ∫ v, ((Sᶜ).indicator m v - m v) * w v

private lemma lo_moment_interval {a x y ρ θ : ℝ} {U : Vec3} {S : Set Vec3}
    (ha : 0 < a) (hxy : x < y) (w : Vec3 → ℝ) :
    |∫ r in x..y, ∫ v : Vec3,
      (loHole a S (eqGas ρ U θ) (r, v) - eqGas ρ U θ (r, v)) * w v| ≤
        a * |loMoment S (maxwellian ρ U θ) w| := by
  have he : (fun r : ℝ => ∫ v : Vec3,
      (loHole a S (eqGas ρ U θ) (r, v) - eqGas ρ U θ (r, v)) * w v) =
      (Icc (0 : ℝ) a).indicator (fun _ => loMoment S (maxwellian ρ U θ) w) := by
    funext r
    by_cases hr : r ∈ Icc (0 : ℝ) a
    · rw [Set.indicator_of_mem hr]
      have hs : ∀ v : Vec3, loHole a S (eqGas ρ U θ) (r, v) =
          (Sᶜ).indicator (maxwellian ρ U θ) v := by
        intro v
        by_cases hv : v ∈ S
        · have hz : (r, v) ∈ Icc (0 : ℝ) a ×ˢ S := ⟨hr, hv⟩
          have hvc : v ∉ Sᶜ := fun h => h hv
          rw [lo_inside hz, Set.indicator_of_notMem hvc]
        · have hz : (r, v) ∉ Icc (0 : ℝ) a ×ˢ S := fun h => hv h.2
          have hvc : v ∈ Sᶜ := hv
          rw [lo_outside hz, Set.indicator_of_mem hvc]
          <;> rfl
      simp only [hs, loMoment] <;> rfl
    · rw [Set.indicator_of_notMem hr]
      simp [loHole, eqGas, Set.indicator, hr]
  rw [he]
  exact lo_interval ha hxy _

private lemma lo_excess (ρ θ : ℝ) (U : Vec3) (S : Set Vec3) :
    ∃ L > (0 : ℝ), ∀ a > (0 : ℝ), ∀ K : ℝ, a * L ≤ K →
      ExcessBound K (loHole a S (eqGas ρ U θ)) (eqGas ρ U θ) := by
  let b := loMoment S (maxwellian ρ U θ)
  let q : Fin 3 → ℝ := fun i => |b (fun v => v i)|
  let m := |b (fun _ => 1)|
  let e := |b (fun v => ‖v‖ ^ 2)|
  let L := 1 + m + (∑ i, q i) + e
  have hm : 0 ≤ m := abs_nonneg _
  have he : 0 ≤ e := abs_nonneg _
  have hq : ∀ i, 0 ≤ q i := fun _ => abs_nonneg _
  have hsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq i)
  have hL : 0 < L := by
    dsimp [L]
    linarith
  refine ⟨L, hL, ?_⟩
  intro a ha K hK x y hxy
  have hb := lo_moment_interval (ρ := ρ) (θ := θ) (U := U) (S := S) ha hxy
  have hml : m ≤ L := by
    dsimp [L]
    linarith
  have hel : e ≤ L := by
    dsimp [L]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := (hb (fun _ => 1)).trans
      ((mul_le_mul_of_nonneg_left hml ha.le).trans hK)
    simpa only [mul_one] using h
  · intro i
    have hi : q i ≤ ∑ j, q j :=
      Finset.single_le_sum (f := q) (fun j _ => hq j) (Finset.mem_univ i)
    have hil : q i ≤ L := by
      dsimp [L]
      linarith
    exact (hb (fun v => v i)).trans
      ((mul_le_mul_of_nonneg_left hil ha.le).trans hK)
  · exact (hb (fun v => ‖v‖ ^ 2)).trans
      ((mul_le_mul_of_nonneg_left hel ha.le).trans hK)

private lemma lo_entropy {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U : Vec3) (S : Set Vec3) (hS : IsCompact S) :
    ∃ B > (0 : ℝ), ∀ a > (0 : ℝ),
      relEnt (loHole a S (eqGas ρ U θ)) (eqGas ρ U θ) ≤ ENNReal.ofReal (a * B) := by
  obtain ⟨b, hb⟩ := hS.bddAbove_image (lo_cont ρ U θ).continuousOn
  have hv : volume S ≠ ⊤ := hS.measure_lt_top.ne
  refine ⟨1 + |b| * (volume S).toReal, by positivity, ?_⟩
  intro a ha
  let D := Icc (0 : ℝ) a ×ˢ S
  have hD : MeasurableSet D := measurableSet_Icc.prod hS.isClosed.measurableSet
  calc
    relEnt (loHole a S (eqGas ρ U θ)) (eqGas ρ U θ) ≤
        ∫⁻ z : Phase, D.indicator (fun _ => ENNReal.ofReal |b|) z := by
      unfold relEnt
      apply lintegral_mono
      intro z
      change ENNReal.ofReal
        (relDensity (loHole a S (eqGas ρ U θ) z) (eqGas ρ U θ z)) ≤
          D.indicator (fun _ => ENNReal.ofReal |b|) z
      have hM : 0 < eqGas ρ U θ z := lo_pos hρ hθ U z.2
      by_cases hz : z ∈ D
      · have hzb : eqGas ρ U θ z ≤ |b| :=
          (show eqGas ρ U θ z ≤ b from hb ⟨z.2, hz.2, rfl⟩).trans (le_abs_self _)
        have hzero : relDensity 0 (eqGas ρ U θ z) = eqGas ρ U θ z := by
          simp [relDensity, hM, hM.ne', hM.le]
        rw [lo_inside hz, hzero, Set.indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal hzb
      · have hself : relDensity (eqGas ρ U θ z) (eqGas ρ U θ z) = 0 := by
          simp [relDensity, hM, hM.ne', hM.le]
        rw [lo_outside hz, hself, Set.indicator_of_notMem hz]
        simp
    _ = ENNReal.ofReal (a * (|b| * (volume S).toReal)) := by
      rw [lintegral_indicator hD, setLIntegral_const]
      change ENNReal.ofReal |b| *
        ((volume : Measure ℝ).prod (volume : Measure Vec3)) (Icc (0 : ℝ) a ×ˢ S) = _
      rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_mul ha.le,
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal hv]
      ac_rfl
    _ ≤ ENNReal.ofReal (a * (1 + |b| * (volume S).toReal)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le

-- In normalized variables the velocity ball has radius one.

private lemma lo_rescale {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U : Vec3) (a : ℝ) :
    rescale₀ ρ θ (fun z : Phase =>
      loHole a (Metric.closedBall U (θ ^ (1 / 2 : ℝ))) (eqGas ρ U θ)
        (z.1, z.2 + U)) =
      loHole (ρ * a) (Metric.closedBall (0 : Vec3) 1) (eqGas 1 0 1) := by
  funext z
  have hs : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hx : ρ⁻¹ * z.1 ∈ Icc (0 : ℝ) a ↔ z.1 ∈ Icc (0 : ℝ) (ρ * a) := by
    rw [mem_Icc, mem_Icc, ← div_eq_inv_mul, le_div_iff₀ hρ, div_le_iff₀ hρ,
      zero_mul, mul_comm a ρ]
  have hv : θ ^ (1 / 2 : ℝ) • z.2 + U ∈
      Metric.closedBall U (θ ^ (1 / 2 : ℝ)) ↔
      z.2 ∈ Metric.closedBall (0 : Vec3) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      by_contra! hn
      have h' := mul_lt_mul_of_pos_left hn hs
      linarith
    · intro h
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hs.le
  have he : ((ρ⁻¹ * z.1, θ ^ (1 / 2 : ℝ) • z.2 + U) : Phase) ∈
      Icc (0 : ℝ) a ×ˢ Metric.closedBall U (θ ^ (1 / 2 : ℝ)) ↔
      z ∈ Icc (0 : ℝ) (ρ * a) ×ˢ Metric.closedBall (0 : Vec3) 1 :=
    and_congr hx hv
  change ρ⁻¹ * θ ^ (3 / 2 : ℝ) *
      loHole a (Metric.closedBall U (θ ^ (1 / 2 : ℝ))) (eqGas ρ U θ)
        (ρ⁻¹ * z.1, θ ^ (1 / 2 : ℝ) • z.2 + U) =
    loHole (ρ * a) (Metric.closedBall (0 : Vec3) 1) (eqGas 1 0 1) z
  by_cases hz : z ∈ Icc (0 : ℝ) (ρ * a) ×ˢ Metric.closedBall (0 : Vec3) 1
  · rw [lo_inside (he.mpr hz), lo_inside hz, mul_zero]
  · rw [lo_outside (mt he.mp hz), lo_outside hz]
    change ρ⁻¹ * θ ^ (3 / 2 : ℝ) *
      maxwellian ρ U θ (θ ^ (1 / 2 : ℝ) • z.2 + U) = eqGas 1 0 1 z
    rw [maxwellian_shift]
    exact rescale_eqGas hρ hθ z

private noncomputable def loDatum (a : ℝ) : Phase → ℝ :=
  loHole a (Metric.closedBall (0 : Vec3) 1) (eqGas 1 0 1)

private lemma lo_integrable (a : ℝ) {w : Vec3 → ℝ} (hw : Continuous w) :
    Integrable (fun z : Phase => w z.2 * (loDatum a z - eqGas 1 0 1 z)) volume := by
  let D := Icc (0 : ℝ) a ×ˢ Metric.closedBall (0 : Vec3) 1
  let g := fun z : Phase => w z.2 * (0 - eqGas 1 0 1 z)
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hg : Continuous g :=
    (hw.comp continuous_snd).mul
      (continuous_const.sub ((lo_cont 1 0 1).comp continuous_snd))
  have hi : IntegrableOn g D volume := hg.continuousOn.integrableOn_compact hD
  have he : (fun z : Phase => w z.2 * (loDatum a z - eqGas 1 0 1 z)) =
      D.indicator g := by
    funext z
    unfold loDatum
    by_cases hz : z ∈ D
    · rw [lo_inside hz, Set.indicator_of_mem hz]
    · rw [lo_outside hz, Set.indicator_of_notMem hz, sub_self, mul_zero]
  rw [he]
  exact hi.integrable_indicator hD.isClosed.measurableSet

-- The heat component of the excess is strictly positive.

private lemma lo_masses {a : ℝ} (ha : 0 < a) : fiveMasses (loDatum a) ≠ 0 := by
  let D := Icc (0 : ℝ) a ×ˢ Metric.closedBall (0 : Vec3) 1
  let w := fun v : Vec3 => (‖v‖ ^ 2 - 5) / 2
  let g := fun z : Phase => w z.2 * (loDatum a z - eqGas 1 0 1 z)
  have hw : Continuous w := by
    unfold w
    fun_prop
  have hi : Integrable g volume := lo_integrable a hw
  have hpos : ∀ z ∈ D, 0 < g z := by
    intro z hz
    have hv : ‖z.2‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
    have hw' : w z.2 < 0 := by
      dsimp [w]
      nlinarith [norm_nonneg z.2]
    have hM : 0 < eqGas 1 0 1 z := lo_pos one_pos one_pos 0 z.2
    dsimp only [g, loDatum]
    rw [lo_inside hz]
    exact mul_pos_of_neg_of_neg hw' (sub_neg.mpr hM)
  have hn : ∀ z, 0 ≤ g z := by
    intro z
    by_cases hz : z ∈ D
    · exact (hpos z hz).le
    · dsimp only [g, loDatum]
      rw [lo_outside hz, sub_self, mul_zero]
  have ho : IsOpen (Ioo (0 : ℝ) a ×ˢ Metric.ball (0 : Vec3) 1) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hne : (Ioo (0 : ℝ) a ×ˢ Metric.ball (0 : Vec3) 1).Nonempty := by
    refine ⟨(a / 2, 0), ⟨by linarith, by linarith⟩, ?_⟩
    simp
  have hsub : Ioo (0 : ℝ) a ×ˢ Metric.ball (0 : Vec3) 1 ⊆ Function.support g := by
    intro z hz
    exact (hpos z ⟨Ioo_subset_Icc_self hz.1, Metric.ball_subset_closedBall hz.2⟩).ne'
  have hmass : 0 < ∫ z, g z := by
    apply (integral_pos_iff_support_of_nonneg hn hi).2
    exact (ho.measure_pos volume hne).trans_le (measure_mono hsub)
  intro h
  have hzero := congrFun h (2 : Fin 5)
  exact hmass.ne' hzero

private lemma lo_cancel {b d : ℝ} {N : ℝ≥0∞} (hb : 0 < b)
    (h : ENNReal.ofReal d ≤ ENNReal.ofReal b * N) :
    ENNReal.ofReal (b⁻¹ * d) ≤ N := by
  rw [ENNReal.ofReal_mul (inv_pos.mpr hb).le]
  calc
    ENNReal.ofReal b⁻¹ * ENNReal.ofReal d ≤
        ENNReal.ofReal b⁻¹ * (ENNReal.ofReal b * N) :=
      mul_le_mul_of_nonneg_left h bot_le
    _ = N := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hb).le,
        inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_mul]

private lemma lo_normalized_rate (H : CitedInputs) {p a : ℝ} (hp : 6 < p) (ha : 0 < a)
    {f : ℝ → Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f (loDatum a))
    (hn : phaseNorm p (loDatum a) < ⊤) :
    ∃ d > (0 : ℝ), ∀ᶠ t in atTop,
      ENNReal.ofReal (d * t ^ (-(1 / 2) : ℝ)) ≤
        phaseNorm p (fun z => f t z - eqGas 1 0 1 z) := by
  obtain ⟨G, hG, hlim⟩ := corollary_7_2 H hp
  have hm : Measurable (loDatum a) :=
    lo_meas Metric.isClosed_closedBall.measurableSet
  have h0 : ∀ z, 0 ≤ loDatum a z := lo_nonneg one_pos one_pos
  have hi : Integrable (fun z : Phase =>
      (1 + ‖z.2‖ ^ 2) * (loDatum a z - eqGas 1 0 1 z)) volume :=
    lo_integrable a (w := fun v => 1 + ‖v‖ ^ 2) (by fun_prop)
  have hconv := hlim f (loDatum a) hf hm h0 hn hi
  have hpositive : 0 < G (fiveMasses (loDatum a)) := by
    apply bot_lt_iff_ne_bot.mpr
    exact fun he => lo_masses ha ((hG _).2.mp he)
  obtain ⟨b, hb, hb'⟩ := exists_between hpositive
  have hbfin : b < ⊤ := hb'.trans (hG _).1
  refine ⟨b.toReal, ENNReal.toReal_pos hb.ne' hbfin.ne, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hconv.eventually (lt_mem_nhds hb')]
    with t ht h
  rw [mul_comm, Real.rpow_neg ht.le]
  apply lo_cancel (Real.rpow_pos_of_pos ht (1 / 2 : ℝ))
  rw [ENNReal.ofReal_toReal hbfin.ne]
  exact h.le

set_option maxHeartbeats 800000 in
private lemma lo_rate (H : CitedInputs) {p ρ θ a : ℝ} {U : Vec3}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (ha : 0 < a)
    {f : ℝ → Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f
      (loHole a (Metric.closedBall U (θ ^ (1 / 2 : ℝ))) (eqGas ρ U θ)))
    (hn : phaseNorm p
      (loHole a (Metric.closedBall U (θ ^ (1 / 2 : ℝ))) (eqGas ρ U θ)) < ⊤) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop,
      ENNReal.ofReal (c * t ^ (-(1 / 2) : ℝ)) ≤
        phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
  have hp0 : 0 ≤ p := by linarith
  let f₀ := loHole a (Metric.closedBall U (θ ^ (1 / 2 : ℝ))) (eqGas ρ U θ)
  let g₀ := fun z : Phase => f₀ (z.1, z.2 + U)
  let F := fun t (z : Phase) => f t (z.1 + (t - 0) * U 0, z.2 + U)
  have hF : IsSolution 1 p 0 (Ici 0) F g₀ := solution_shift hp0 hf U
  have hg₀ : rescale₀ ρ θ g₀ = loDatum (ρ * a) := lo_rescale hρ hθ U a
  have hg := solution_rescale hp0 hρ hθ hF
  rw [hg₀] at hg
  obtain ⟨C, hC, hres⟩ := phaseNorm_rescale hp0 hρ hθ
  let A := (Real.sqrt 2 * ang U) ^ p
  have hA : 0 < A :=
    Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) (ang_pos U)) _
  have hC0 : 0 < C := by linarith
  have hs₀ : phaseNorm p g₀ ≤ ENNReal.ofReal A * phaseNorm p f₀ := by
    simpa only [g₀, A, add_zero] using phaseNorm_shift_le hp0 f₀ 0 U
  have hgn : phaseNorm p (loDatum (ρ * a)) < ⊤ := by
    rw [← hg₀]
    exact lt_of_le_of_lt (hres g₀).1
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt hs₀ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn)))
  obtain ⟨d, hd, hev⟩ := lo_normalized_rate H hp (mul_pos hρ ha) hg hgn
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  let k := ρ * θ ^ (1 / 2 : ℝ)
  have hk : 0 < k := mul_pos hρ (Real.rpow_pos_of_pos hθ _)
  refine ⟨(C * A)⁻¹ * (d * k ^ (-(1 / 2) : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (T / k), eventually_gt_atTop (0 : ℝ)]
    with t ht ht0
  have ht' : T ≤ k * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp ht
  have htime : ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) * (k * t) = t := by
    have hθ' : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
    dsimp [k]
    rw [Real.rpow_neg hθ.le]
    field_simp
  have hdiff : (fun z => rescale ρ θ F (k * t) z - eqGas 1 0 1 z) =
      rescale₀ ρ θ (fun z => F t z - eqGas ρ 0 θ z) := by
    funext z
    rw [← rescale_eqGas hρ hθ z]
    simp only [rescale, rescale₀, htime, mul_sub]
  have hshift : phaseNorm p (fun z => F t z - eqGas ρ 0 θ z) ≤
      ENNReal.ofReal A * phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
    simpa only [F, A, eqGas, maxwellian_shift] using
      phaseNorm_shift_le hp0 (fun z => f t z - eqGas ρ U θ z) ((t - 0) * U 0) U
  have hscaled : ENNReal.ofReal (d * (k * t) ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal (C * A) * phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
    refine (hT (k * t) ht').trans ?_
    rw [hdiff, ENNReal.ofReal_mul hC0.le, mul_assoc]
    exact (hres _).1.trans (mul_le_mul_of_nonneg_left hshift bot_le)
  have h := lo_cancel (mul_pos hC0 hA) hscaled
  rw [Real.mul_rpow hk.le ht0.le, ← mul_assoc d, ← mul_assoc] at h
  exact h

/-- **Proposition 6.2, (i):** the exponent `1/2` in Theorem 6.1 is the best possible for each class with `P > ‖M‖_p`. -/
theorem local_rate_optimal (H : CitedInputs) {p ρ θ P h K₀ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hP : phaseNorm p (eqGas ρ U θ) < ENNReal.ofReal P) (hh : 0 < h) (hK : 0 < K₀) : ∃ c > (0 : ℝ), ∀ᶠ t in atTop, ∃ f₀ : Phase → ℝ, Measurable f₀ ∧
      (∀ z, 0 ≤ f₀ z) ∧ phaseNorm p f₀ ≤ ENNReal.ofReal P ∧ relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h ∧ ExcessBound K₀ f₀ (eqGas ρ U θ) ∧
        ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ →
          ENNReal.ofReal (c * t ^ (-(1 / 2) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
  let S := Metric.closedBall U (θ ^ (1 / 2 : ℝ))
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨L, hL, hEx⟩ := lo_excess ρ θ U S
  obtain ⟨B, hB, hEnt⟩ := lo_entropy hρ hθ U S hS
  let a := min (K₀ / L) (h / B)
  have ha : 0 < a := lt_min (div_pos hK hL) (div_pos hh hB)
  have haL : a * L ≤ K₀ := (le_div_iff₀ hL).mp (min_le_left _ _)
  have haB : a * B ≤ h := (le_div_iff₀ hB).mp (min_le_right _ _)
  let f₀ := loHole a S (eqGas ρ U θ)
  have hm : Measurable f₀ := lo_meas hS.isClosed.measurableSet
  have h0 : ∀ z, 0 ≤ f₀ z := lo_nonneg hρ hθ
  have hn : phaseNorm p f₀ ≤ ENNReal.ofReal P :=
    (lo_norm p a S (eqGas ρ U θ)).trans hP.le
  have he : relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h :=
    (hEnt a ha).trans (ENNReal.ofReal_le_ofReal haB)
  have hex : ExcessBound K₀ f₀ (eqGas ρ U θ) := hEx a ha K₀ haL
  have hP0 : 0 < P :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hP)
  obtain ⟨W, hW⟩ := theorem_1_1 (U := U) H hp hρ hθ hP0 hh
  obtain ⟨f, hf, hu, _⟩ := hW f₀ hm h0 hn he
  obtain ⟨c, hc, hrate⟩ := lo_rate (U := U) H hp hρ hθ ha hf
    (lt_of_le_of_lt hn ENNReal.ofReal_lt_top)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hrate, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  refine ⟨f₀, hm, h0, hn, he, hex, ?_⟩
  intro g hg
  rw [lo_norm_congr p (eqGas ρ U θ) (hu g hg t ht0)]
  exact ht

end DiffusionWaves
