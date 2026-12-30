-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxGapE

public import DiffusionWaves.Wall.NineAuxGapW

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- The gap on a ball. In a large ball the standard gas gives the estimate on a smaller ball up to a very small error. -/

lemma ngf_mem {s l : ℝ} (hs : 0 < s) (v : Vec3) :
    s • v ∈ Metric.ball (0 : Vec3) (s * l) ↔ v ∈ Metric.ball (0 : Vec3) l := by
  simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_lt_mul_iff_right₀ hs

lemma ngf_affine {s : ℝ} (hs : 0 < s) {F : Vec3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v : Vec3, F (s • v) = ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ v, F v := by
  simpa only [zero_add] using HellingerAux.lintegral_affine hs 0 hF

lemma ngf_ball {s l : ℝ} (hs : 0 < s) {F : Vec3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v in Metric.ball (0 : Vec3) l, F (s • v) =
      ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ v in Metric.ball (0 : Vec3) (s * l), F v := by
  have hm (r : ℝ) : MeasurableSet (Metric.ball (0 : Vec3) r) := Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator (hm _), ← lintegral_indicator (hm _), ← ngf_affine hs (hF.indicator (hm _))]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ Metric.ball (0 : Vec3) l
  · rw [indicator_of_mem hv, indicator_of_mem ((ngf_mem hs v).mpr hv)]
  · rw [indicator_of_notMem hv, indicator_of_notMem (fun h => hv ((ngf_mem hs v).mp h))]

lemma ngf_triple {s : ℝ} (hs : 0 < s) {Φ : Vec3 → Vec3 → Sphere2 → ℝ≥0∞}
    (hΦ : Measurable fun q : (Vec3 × Vec3) × Sphere2 => Φ q.1.1 q.1.2 q.2) :
    ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ (s • v) (s • w) σ ∂sphereProb =
      ENNReal.ofReal ((s ^ 3)⁻¹) * (ENNReal.ofReal ((s ^ 3)⁻¹) *
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ v w σ ∂sphereProb) := by
  have h2 : Measurable (fun q : Vec3 × Vec3 => ∫⁻ σ, Φ q.1 q.2 σ ∂sphereProb) := hΦ.lintegral_prod_right'
  have h1 : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ, Φ v w σ ∂sphereProb) := h2.lintegral_prod_right'
  have hin (x : Vec3) : ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ x (s • w) σ ∂sphereProb =
      ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ x w σ ∂sphereProb :=
    ngf_affine hs (F := fun w => ∫⁻ σ : Sphere2, Φ x w σ ∂sphereProb) (h2.comp (measurable_prodMk_left (x := x)))
  calc _ = ∫⁻ v : Vec3, ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ (s • v) w σ ∂sphereProb :=
        lintegral_congr fun v => hin (s • v)
    _ = ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ (s • v) w σ ∂sphereProb :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        congr 1
        exact ngf_affine hs h1

set_option maxHeartbeats 1000000 in
lemma ngf_scale {s l : ℝ} (hs : 0 < s) {g h : Vec3 → ℝ} (hg : Measurable g)
    (hh : ∀ v ∈ Metric.ball (0 : Vec3) l, h v = g (s • v)) :
    nineForm (Metric.ball 0 l) h ≤
      ENNReal.ofReal (s⁻¹ * ((s ^ 3)⁻¹ * (s ^ 3)⁻¹)) * nineForm (Metric.ball 0 (s * l)) g := by
  classical
  let B := Metric.ball (0 : Vec3) (s * l)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let Φ : Vec3 → Vec3 → Sphere2 → ℝ≥0∞ := fun v w σ => ENNReal.ofReal ‖v - w‖ *
      (if v ∈ B ∧ w ∈ B ∧ vPost v w σ.1 ∈ B ∧ wPost v w σ.1 ∈ B then ENNReal.ofReal (collDiff g v w σ.1 ^ 2) else 0)
  have hpost : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
  have hpost' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
  have hΦ : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => Φ q.1.1 q.1.2 q.2) := by
    have e1 := hg.comp hpost
    have e2 := hg.comp hpost'
    have m1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => q.1.1) := by fun_prop
    have m2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => q.1.2) := by fun_prop
    refine (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
      (Measurable.ite ?_ ?_ measurable_const)
    · exact (m1 hB).inter ((m2 hB).inter ((hpost hB).inter (hpost' hB)))
    · exact (((e1.add e2).sub (hg.comp m1)).sub (hg.comp m2)).pow_const 2 |>.ennreal_ofReal
  have hpt (v w : Vec3) (σ : Sphere2) : ENNReal.ofReal ‖v - w‖ *
      (if v ∈ Metric.ball (0 : Vec3) l ∧ w ∈ Metric.ball (0 : Vec3) l ∧ vPost v w σ.1 ∈ Metric.ball (0 : Vec3) l ∧
        wPost v w σ.1 ∈ Metric.ball (0 : Vec3) l then ENNReal.ofReal (collDiff h v w σ.1 ^ 2) else 0) ≤
      ENNReal.ofReal s⁻¹ * Φ (s • v) (s • w) σ := by
    split_ifs with hb
    · have hv' : vPost (s • v) (s • w) σ.1 = s • vPost v w σ.1 := by
        simpa only [zero_add] using HellingerAux.vPost_affine hs 0 v w σ.1
      have hw' : wPost (s • v) (s • w) σ.1 = s • wPost v w σ.1 := by
        simpa only [zero_add] using HellingerAux.wPost_affine hs 0 v w σ.1
      have hin : s • v ∈ B ∧ s • w ∈ B ∧ vPost (s • v) (s • w) σ.1 ∈ B ∧ wPost (s • v) (s • w) σ.1 ∈ B := by
        rw [hv', hw']
        exact ⟨(ngf_mem hs _).mpr hb.1, (ngf_mem hs _).mpr hb.2.1, (ngf_mem hs _).mpr hb.2.2.1, (ngf_mem hs _).mpr hb.2.2.2⟩
      have hc : collDiff h v w σ.1 = collDiff g (s • v) (s • w) σ.1 := by
        unfold collDiff
        rw [hv', hw', hh _ hb.1, hh _ hb.2.1, hh _ hb.2.2.1, hh _ hb.2.2.2]
      unfold Φ
      rw [if_pos hin, ← hc, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_pos.mpr hs).le, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    · rw [mul_zero]
      exact bot_le
  calc nineForm (Metric.ball 0 l) h ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal s⁻¹ * Φ (s • v) (s • w) σ ∂sphereProb :=
        lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => hpt v w σ
    _ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal ((s ^ 3)⁻¹) * (ENNReal.ofReal ((s ^ 3)⁻¹) *
          ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ v w σ ∂sphereProb)) := by
        rw [← ngf_triple hs hΦ]
        exact ngt_triple_mul (T := fun v w σ => Φ (s • v) (s • w) σ) ENNReal.ofReal_ne_top
    _ = _ := by
        rw [ENNReal.ofReal_mul (inv_pos.mpr hs).le, ENNReal.ofReal_mul (inv_pos.mpr (pow_pos hs 3)).le, mul_assoc, mul_assoc]
        rfl

lemma ngf_small {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) : ∃ l : ℝ, 0 < l ∧ D * Real.exp (-(9 / 200) * l ^ 2) ≤ ε := by
  refine ⟨1 + 200 / 9 * (D / ε), by positivity, ?_⟩
  set x := D / ε with hx
  have hx0 : 0 < x := by positivity
  have h1 : x ≤ 9 / 200 * (1 + 200 / 9 * x) ^ 2 := by nlinarith [mul_pos hx0 hx0]
  have h2 : x ≤ Real.exp (9 / 200 * (1 + 200 / 9 * x) ^ 2) := by
    linarith [Real.add_one_le_exp (9 / 200 * (1 + 200 / 9 * x) ^ 2)]
  rw [show -(9 / 200 : ℝ) * (1 + 200 / 9 * x) ^ 2 = -(9 / 200 * (1 + 200 / 9 * x) ^ 2) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc D = ε * x := by rw [hx]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hε.le

set_option maxHeartbeats 1000000 in
theorem ngf_core {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) : ∃ A ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g →
    IntegrableOn (fun v => g v ^ 2) (Metric.ball (0 : Vec3) R) → ∃ u : Fin 5 → ℝ,
      ∫⁻ v in Metric.ball (0 : Vec3) (9 / 10 * R), ENNReal.ofReal ((g v - nineFluid u v) ^ 2) ≤
        ENNReal.ofReal A * nineForm (Metric.ball 0 R) g +
          ENNReal.ofReal ε * ∫⁻ v in Metric.ball (0 : Vec3) R, ENNReal.ofReal (g v ^ 2) := by
  obtain ⟨c, hc, hW⟩ := nineGapWhole
  obtain ⟨K, hK, hT⟩ := nineGapTail
  let π₀ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hπ : 0 < π₀ := by unfold π₀; positivity
  obtain ⟨l, hl, hsmall⟩ := ngf_small (D := (c * π₀)⁻¹ * K) (by positivity) hε
  let s := R / l
  have hs : 0 < s := div_pos hR hl
  have hsl : s * l = R := div_mul_cancel₀ R hl.ne'
  have hsl' : s * (9 / 10 * l) = 9 / 10 * R := by rw [← hsl]; ring
  let μ := c * (π₀ * Real.exp (-(81 / 200) * l ^ 2)) * (s ^ 3)⁻¹
  have hμ : 0 < μ := by unfold μ; positivity
  refine ⟨μ⁻¹ * (s⁻¹ * ((s ^ 3)⁻¹ * (s ^ 3)⁻¹)), by positivity, fun g hg hi => ?_⟩
  let B := Metric.ball (0 : Vec3) l
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hsm : Measurable (fun v : Vec3 => s • v) := by fun_prop
  let h : Vec3 → ℝ := B.indicator fun v => g (s • v)
  have hh : Measurable h := (hg.comp hsm).indicator hB
  have hin (v : Vec3) (hv : v ∈ B) : h v = g (s • v) := indicator_of_mem hv _
  have hout (v : Vec3) (hv : v ∉ B) : h v = 0 := indicator_of_notMem hv _
  let Y := ∫⁻ v in Metric.ball (0 : Vec3) R, ENNReal.ofReal (g v ^ 2)
  have hsq : ∫⁻ v, ENNReal.ofReal (h v ^ 2) = ENNReal.ofReal ((s ^ 3)⁻¹) * Y := by
    have h1 := ngf_ball (l := l) hs (F := fun v => ENNReal.ofReal (g v ^ 2)) (by fun_prop)
    rw [hsl] at h1
    rw [← h1, ← lintegral_indicator hB]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv, hin v hv]
    · rw [indicator_of_notMem hv, hout v hv]
      simp
  have hY : Y ≠ ⊤ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => sq_nonneg (g v))
    change ENNReal.ofReal _ = Y at h1
    rw [← h1]
    exact ENNReal.ofReal_ne_top
  have hhi : Integrable (fun v => h v ^ 2) := by
    refine ⟨(hh.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => sq_nonneg _), hsq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY.lt_top
  obtain ⟨a, b, d, hgap⟩ := hW h hh hhi
  have htail := hgap.trans (hT l h hh hl hout)
  let u : Fin 5 → ℝ := ![a, b 0 / s, b 1 / s, b 2 / s, d / s ^ 2]
  have hu (v : Vec3) : nineFluid u (s • v) = LinInv.inv a b d v := by
    rw [nineFluid_formula]
    unfold LinInv.inv
    simp only [u, norm_smul, Real.norm_of_nonneg hs.le, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    try ring
  refine ⟨u, ?_⟩
  let F : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal ((g v - nineFluid u v) ^ 2)
  have hfl : Measurable (nineFluid u) := (ninePoly_cont _).measurable
  have hF : Measurable F := by unfold F; fun_prop
  let X := ∫⁻ v in Metric.ball (0 : Vec3) (9 / 10 * R), F v
  have hlow : ENNReal.ofReal (π₀ * Real.exp (-(81 / 200) * l ^ 2)) * (ENNReal.ofReal ((s ^ 3)⁻¹) * X) ≤
      ∫⁻ v : Vec3, ENNReal.ofReal (stdGas v * (h v - LinInv.inv a b d v) ^ 2) := by
    have h1 := ngf_ball (l := 9 / 10 * l) hs hF
    rw [hsl'] at h1
    change _ = ENNReal.ofReal ((s ^ 3)⁻¹) * X at h1
    rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun v hv => ?_) (setLIntegral_le_lintegral _ _)
    have hv1 : ‖v‖ < 9 / 10 * l := by simpa using hv
    have hv2 : v ∈ B := by
      simp only [B, Metric.mem_ball, dist_zero_right]
      linarith
    unfold F
    rw [hin v hv2, ← hu v, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold stdGas maxwellian
    rw [sub_zero, one_mul, mul_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hπ.le
    nlinarith [norm_nonneg v]
  have hform := ngf_scale (l := l) hs hg hin
  rw [hsl] at hform
  let N := nineForm (Metric.ball 0 R) g
  let q := s⁻¹ * ((s ^ 3)⁻¹ * (s ^ 3)⁻¹)
  have hmain : ENNReal.ofReal μ * X ≤ ENNReal.ofReal q * N +
      ENNReal.ofReal (K * Real.exp (-(9 / 20) * l ^ 2) * (s ^ 3)⁻¹) * Y := by
    calc _ = ENNReal.ofReal c * (ENNReal.ofReal (π₀ * Real.exp (-(81 / 200) * l ^ 2)) * (ENNReal.ofReal ((s ^ 3)⁻¹) * X)) := by
          unfold μ
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc.le]
          simp only [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow bot_le
      _ ≤ _ := htail
      _ ≤ _ := by
          refine add_le_add hform (le_of_eq ?_)
          rw [hsq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hfin : X = ENNReal.ofReal μ⁻¹ * (ENNReal.ofReal μ * X) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hμ).le, inv_mul_cancel₀ hμ.ne', ENNReal.ofReal_one, one_mul]
  change X ≤ ENNReal.ofReal (μ⁻¹ * q) * N + ENNReal.ofReal ε * Y
  rw [hfin]
  refine (mul_le_mul_of_nonneg_left hmain bot_le).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hμ).le, ← ENNReal.ofReal_mul (inv_pos.mpr hμ).le]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hsmall)) bot_le)
  have he : Real.exp (-(9 / 20) * l ^ 2) = Real.exp (-(9 / 200) * l ^ 2) * Real.exp (-(81 / 200) * l ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 := (Real.exp_pos (-(81 / 200) * l ^ 2)).ne'
  have h2 := hπ.ne'
  have h3 := hc.ne'
  have h4 := hs.ne'
  unfold μ
  rw [he]
  field_simp

lemma ngf_fluidEnergy (R : ℝ) :
    ∃ V ≥ (0 : ℝ), ∀ u : Fin 5 → ℝ,
      (∫⁻ v, ENNReal.ofReal (nineFluid u v ^ 2) ∂nineBall R) ≤
        ENNReal.ofReal V * ENNReal.ofReal (∑ i, u i ^ 2) := by
  let w : Vec3 → Fin 5 → ℝ := fun v => ![1, v 0, v 1, v 2, ‖v‖ ^ 2]
  let W := fun v : Vec3 => ∑ i, w v i ^ 2
  have hw (i : Fin 5) : Continuous (fun v => w v i) := by
    fin_cases i <;> simp [w] <;> fun_prop
  have hW : Continuous W :=
    continuous_finsetSum _ fun i _ => (hw i).pow 2
  have hW₀ (v : Vec3) : 0 ≤ W v :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hi := nineBallInt R hW
  refine ⟨∫ v, W v ∂nineBall R, integral_nonneg hW₀, ?_⟩
  intro u
  have hsum : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he (v : Vec3) : nineFluid u v = ∑ i, u i * w v i := by
    rw [nineFluid_formula]
    simp [w, Fin.sum_univ_succ] <;> ring
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hW₀),
    mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  change ENNReal.ofReal (nineFluid u v ^ 2) ≤
    ENNReal.ofReal (∑ i, u i ^ 2) * ENNReal.ofReal (W v)
  rw [he, ← ENNReal.ofReal_mul hsum]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (w v))

set_option maxHeartbeats 1000000 in
lemma nineUnitGap {R : ℝ} (hR : 1 ≤ R)
    {ψ : Fin 9 → NineVel} (hψ : ∀ j, Continuous (ψ j)) (hd : NineDual R ψ) :
    ∃ δ > (0 : ℝ), ∀ g : NineVel, Measurable g → MemLp g 2 (nineBall R) →
      nineEnergy R g = 1 →
      (∀ i : Fin 5, (∫ v, ψ (nineIndex i) v * g v ∂nineBall R) = 0) →
      ENNReal.ofReal δ ≤ nineForm (Metric.ball (0 : Vec3) R) g := by
  have hR0 : 0 < R := by linarith
  obtain ⟨E, hE, hext⟩ := nineGapExtend hR0
  obtain ⟨V, hV, hfl⟩ := ngf_fluidEnergy R
  let P := ∑ i : Fin 5, (1 + nineEnergy R (ψ (nineIndex i)))
  have hPi (i : Fin 5) : 0 ≤ 1 + nineEnergy R (ψ (nineIndex i)) := by linarith [nineEnergy_nonneg R (ψ (nineIndex i))]
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => hPi i
  let D := 2 + 2 * (V * P)
  have hD : 0 < D := by unfold D; positivity
  have hE0 : 0 < E := by linarith
  obtain ⟨A, hA, hcore⟩ := ngf_core hR0 (ε := (2 * (D * E))⁻¹) (by positivity)
  refine ⟨(4 * (D * E * (A + 1)))⁻¹, by positivity, fun (g : Vec3 → ℝ) hg hgl hg1 hmo => ?_⟩
  obtain ⟨u, hu⟩ := hcore g hg hgl.integrable_sq
  let N := nineForm (Metric.ball (0 : Vec3) R) g
  let Z := ∫⁻ v, ENNReal.ofReal ((g v - nineFluid u v) ^ 2) ∂nineBall R
  have hone : ∫⁻ v, ENNReal.ofReal (g v ^ 2) ∂nineBall R = 1 := by
    rw [← nineEnergy_eq hgl, hg1, ENNReal.ofReal_one]
  have hfc : Continuous (nineFluid u) := ninePoly_cont _
  have hfm := hfc.measurable
  have hfL := nineBallLp R hfc
  have hdL : MemLp (fun v => g v - nineFluid u v) 2 (nineBall R) := hgl.sub hfL
  -- the coefficients are controlled by the distance
  have hui (i : Fin 5) : ENNReal.ofReal (u i ^ 2) ≤ ENNReal.ofReal (1 + nineEnergy R (ψ (nineIndex i))) * Z := by
    have hp := nineBallLp R (hψ (nineIndex i))
    have h1 := nineCS hp hdL le_rfl
    have h2 : (∫ v, ψ (nineIndex i) v * (g v - nineFluid u v) ∂nineBall R) = -u i := by
      have h3 : (∫ v, ψ (nineIndex i) v * nineFluid u v ∂nineBall R) = u i := by
        have h4 : nineTime u (nineIndex i) = u i := by fin_cases i <;> rfl
        exact (hd (nineIndex i) (nineTime u)).trans h4
      have i1 : Integrable (fun v => ψ (nineIndex i) v * g v) (nineBall R) := hp.integrable_mul hgl
      have i2 : Integrable (fun v => ψ (nineIndex i) v * nineFluid u v) (nineBall R) := hp.integrable_mul hfL
      simp only [mul_sub]
      rw [integral_sub i1 i2, hmo i, h3, zero_sub]
    rw [h2, neg_sq] at h1
    exact h1
  have hus : ENNReal.ofReal (∑ i, u i ^ 2) ≤ ENNReal.ofReal P * Z := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    unfold P
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hPi i, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hui i
  have hZ : 1 ≤ ENNReal.ofReal D * Z := by
    calc (1 : ℝ≥0∞) = ∫⁻ v, ENNReal.ofReal (g v ^ 2) ∂nineBall R := hone.symm
      _ ≤ ∫⁻ v, (2 * ENNReal.ofReal ((g v - nineFluid u v) ^ 2) + 2 * ENNReal.ofReal (nineFluid u v ^ 2)) ∂nineBall R := by
          refine lintegral_mono fun v => ?_
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg (g v - nineFluid u v - nineFluid u v)]
      _ = 2 * Z + 2 * ∫⁻ v, ENNReal.ofReal (nineFluid u v ^ 2) ∂nineBall R := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      _ ≤ 2 * Z + 2 * (ENNReal.ofReal V * (ENNReal.ofReal P * Z)) := by
          gcongr
          exact (hfl u).trans (mul_le_mul_of_nonneg_left hus bot_le)
      _ = _ := by
          unfold D
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hV]
          norm_num
          ring
  have hform : nineForm (Metric.ball (0 : Vec3) R) (fun v => g v - nineFluid u v) = N := by
    have h1 := nineForm_rescale (Metric.ball (0 : Vec3) R) g u 1
    simpa only [one_mul, one_pow, ENNReal.ofReal_one] using h1
  have hZ' : Z ≤ ENNReal.ofReal E * (ENNReal.ofReal (A + 1) * N + ENNReal.ofReal (2 * (D * E))⁻¹) := by
    refine (hext (fun v => g v - nineFluid u v) (hg.sub hfm)).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    rw [hform]
    refine (add_le_add_left hu N).trans (le_of_eq ?_)
    change ENNReal.ofReal A * N + ENNReal.ofReal (2 * (D * E))⁻¹ * (∫⁻ v, ENNReal.ofReal (g v ^ 2) ∂nineBall R) + N = _
    rw [hone, mul_one, ENNReal.ofReal_add hA zero_le_one, ENNReal.ofReal_one]
    ring
  by_contra hlt
  push Not at hlt
  have hN : ENNReal.ofReal (A + 1) * N ≤ ENNReal.ofReal (4 * (D * E))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hlt.le bot_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hcontra : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 4) := by
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal D * Z := hZ
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal E * (ENNReal.ofReal (4 * (D * E))⁻¹ + ENNReal.ofReal (2 * (D * E))⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (hZ'.trans ?_) bot_le
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hE0.le, ← ENNReal.ofReal_mul hD.le]
          congr 1
          field_simp
          norm_num
  rw [ENNReal.one_le_ofReal] at hcontra
  norm_num at hcontra

end DiffusionWaves
