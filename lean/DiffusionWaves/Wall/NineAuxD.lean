-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxC

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- A signed Young inequality can be integrated before optimizing its parameter. -/

def NineYoung (a b c : ℝ) (D : ℝ≥0∞) : Prop :=
  0 ≤ a ∧ a ≤ c ∧ 0 ≤ b ∧ b ≤ c ∧
    ∀ t : ℝ, ENNReal.ofReal (2 * t * (b - a) - t ^ 2 * c) ≤ D

lemma nineYoungPoint {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (ha' : d * a ≤ c) (hb' : d * b ≤ c) :
    NineYoung (d * a) (d * b) c (ENNReal.ofReal d * dissipTerm a b) := by
  refine ⟨mul_nonneg hd ha, ha', mul_nonneg hd hb, hb', ?_⟩
  intro t
  by_cases hd₀ : d = 0
  · subst d
    simp only [zero_mul, sub_self, mul_zero, zero_sub]
    rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr
      (mul_nonneg (sq_nonneg t) hc.le))]
    exact bot_le
  by_cases hz : a = 0 ∧ b = 0
  · rw [hz.1, hz.2, mul_zero, sub_self, mul_zero, zero_sub,
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg t) hc.le))]
    exact bot_le
  unfold dissipTerm
  rw [if_neg hz]
  split_ifs with hzero
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne hd (Ne.symm hd₀))).ne']
    exact le_top
  · have ha₀ : 0 < a := lt_of_not_ge (fun h => hzero (Or.inl h))
    have hb₀ : 0 < b := lt_of_not_ge (fun h => hzero (Or.inr h))
    let e := (a - b) * Real.log (a / b)
    have he : 2 * (a - b) ^ 2 ≤ (a + b) * e :=
      two_mul_sub_sq_le_entropy_prod ha₀ hb₀
    have he₀ : 0 ≤ e := by
      by_contra! hn
      have hu := mul_neg_of_pos_of_neg (add_pos ha₀ hb₀) hn
      nlinarith only [he, hu, sq_nonneg (a - b)]
    have hs : (d * b - d * a) ^ 2 ≤ c * (d * e) := by
      have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg d)
      have h₂ := mul_le_mul_of_nonneg_right (add_le_add ha' hb')
        (mul_nonneg hd he₀)
      nlinarith only [h₁, h₂]
    rw [← ENNReal.ofReal_mul hd]
    apply ENNReal.ofReal_le_ofReal
    change 2 * t * (d * b - d * a) - t ^ 2 * c ≤ d * e
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [hs, sq_nonneg (t * c - (d * b - d * a))]

lemma nineSignedIntegral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  let g := fun x => (2 : ℝ)⁻¹ * (|f x| + f x)
  have hg : Integrable g μ := (hf.abs.add hf).const_mul _
  have hge (x : X) : f x ≤ g x := by
    unfold g
    linarith [le_abs_self (f x)]
  have hg₀ (x : X) : 0 ≤ g x := by
    unfold g
    linarith [neg_le_abs (f x)]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hf hg hge)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg₀)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  rcases le_total 0 (f x) with h | h
  · have he : g x = f x := by
      unfold g
      rw [abs_of_nonneg h]
      ring
    rw [he]
  · have he : g x = 0 := by
      unfold g
      rw [abs_of_nonpos h]
      ring
    rw [he, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]

lemma nineYoungIntegral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → ℝ} {D : X → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Integrable c μ)
    (h : ∀ᵐ x ∂μ, NineYoung (a x) (b x) (c x) (D x)) :
    NineYoung (∫ x, a x ∂μ) (∫ x, b x ∂μ) (∫ x, c x ∂μ)
      (∫⁻ x, D x ∂μ) := by
  have ia : Integrable a μ := by
    apply hc.mono' ha.aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.1
  have ib : Integrable b μ := by
    apply hc.mono' hb.aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.2.2.1]
    exact hx.2.2.2.1
  refine ⟨integral_nonneg_of_ae (h.mono fun x hx => hx.1),
    integral_mono_ae ia hc (h.mono fun x hx => hx.2.1),
    integral_nonneg_of_ae (h.mono fun x hx => hx.2.2.1),
    integral_mono_ae ib hc (h.mono fun x hx => hx.2.2.2.1), ?_⟩
  intro t
  have hi : Integrable (fun x => b x - a x) μ := ib.sub ia
  have hs : Integrable (fun x => 2 * t * (b x - a x) - t ^ 2 * c x) μ :=
    (hi.const_mul (2 * t)).sub (hc.const_mul (t ^ 2))
  have he := nineSignedIntegral hs
  rw [integral_sub (hi.const_mul (2 * t)) (hc.const_mul (t ^ 2)),
    integral_const_mul, integral_const_mul, integral_sub ib ia] at he
  exact he.trans (lintegral_mono_ae (h.mono fun x hx => hx.2.2.2.2 t))

lemma nineYoungOptimize {a b c C m u : ℝ} {D : ℝ≥0∞}
    (h : NineYoung a b c D) (hC : 0 < C) (hc : c ≤ C)
    (hm : 0 < m) (hu : m ≤ u) :
    ENNReal.ofReal (((b - a) / u) ^ 2) ≤ ENNReal.ofReal (C / m ^ 2) * D := by
  let t := (b - a) / C
  have ht : b - a = t * C := (div_mul_cancel₀ _ hC.ne').symm
  have h₁ : t ^ 2 * C ≤ 2 * t * (b - a) - t ^ 2 * c := by
    rw [ht]
    nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  have h₂ : ((b - a) / u) ^ 2 ≤
      (C / m ^ 2) * (2 * t * (b - a) - t ^ 2 * c) := by
    rw [div_pow]
    calc
      _ ≤ (b - a) ^ 2 / m ^ 2 := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm)
          (pow_le_pow_left₀ hm.le hu 2)
      _ = (C / m ^ 2) * (t ^ 2 * C) := by rw [ht]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  refine (ENNReal.ofReal_le_ofReal h₂).trans ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ C / m ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left (h.2.2.2.2 t) bot_le

noncomputable def nineDissipationSlice (F : NineVel) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
    dissipTerm (F v * F w)
      (F (vPost v w σ.1) * F (wPost v w σ.1)) ∂sphereProb

set_option maxHeartbeats 1600000 in
lemma nineYoungSlice {R M : ℝ} (hR : 1 ≤ R) (hM : 0 < M)
    {F : NineVel} (hm : Measurable F) (hF : ∀ v, 0 ≤ F v)
    (h : ∀ᵐ v : Vec3 ∂volume, ang v ^ 6 * F v ≤ M) :
    let W := fun w : Vec3 => ((R + 1) * M ^ 2) * ang w ^ (-(5 : ℝ))
    ∀ᵐ v ∂nineBall R,
      NineYoung (F v * nu F v) (Qplus F F v) (∫ w, W w)
        (nineDissipationSlice F v) := by
  let W := fun w : Vec3 => ((R + 1) * M ^ 2) * ang w ^ (-(5 : ℝ))
  have hR₀ : 0 < R := by linarith
  have hW (w : Vec3) : 0 < W w := by
    unfold W
    have hw := ang_pos w
    positivity
  have hi : Integrable W volume :=
    (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 5)).const_mul _
  have hpre := ninePairBound hF h
  have hpost := ninePostBound hm hpre
  filter_upwards [ae_restrict_of_ae hpre, ae_restrict_of_ae hpost,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hv' hvR
  have hvR' : ‖v‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hvR
  let A := fun w : Vec3 => ‖v - w‖ * (F v * F w)
  let B := fun (w : Vec3) (σ : Sphere2) =>
    ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1))
  let D := fun (w : Vec3) (σ : Sphere2) =>
    ENNReal.ofReal ‖v - w‖ *
      dissipTerm (F v * F w)
        (F (vPost v w σ.1) * F (wPost v w σ.1))
  have hA : Measurable A := by
    have hd : Measurable (fun w : Vec3 => ‖v - w‖) := by fun_prop
    exact hd.mul (hm.const_mul (F v))
  have hB : Measurable (fun z : Vec3 × Sphere2 => B z.1 z.2) := by
    have hd : Measurable (fun z : Vec3 × Sphere2 => ‖v - z.1‖) := by
      fun_prop
    have hvp : Measurable (fun z : Vec3 × Sphere2 => vPost v z.1 z.2.1) := by
      unfold vPost
      fun_prop
    have hwp : Measurable (fun z : Vec3 × Sphere2 => wPost v z.1 z.2.1) := by
      unfold wPost
      fun_prop
    have hvf := hm.comp hvp
    have hwf := hm.comp hwp
    exact hd.mul (hvf.mul hwf)
  have hBm : Measurable (fun w => ∫ σ, B w σ ∂sphereProb) :=
    hB.stronglyMeasurable.integral_prod_right'.measurable
  have hinner : ∀ᵐ w : Vec3 ∂volume,
      NineYoung (A w) (∫ σ, B w σ ∂sphereProb) (W w)
        (∫⁻ σ, D w σ ∂sphereProb) := by
    filter_upwards [hv, hv'] with w hw hw'
    have hBw : Measurable (B w) := by
      have ht := hB.comp
        (show Measurable (fun σ : Sphere2 => (w, σ)) by fun_prop)
      exact ht
    have hiw : Integrable (fun _ : Sphere2 => W w) sphereProb :=
      integrable_const _
    have hall : ∀ᵐ σ : Sphere2 ∂sphereProb,
        NineYoung (A w) (B w σ) (W w) (D w σ) := by
      filter_upwards [hw'] with σ hσ
      refine nineYoungPoint (a := F v * F w)
        (b := F (vPost v w σ.1) * F (wPost v w σ.1))
        (d := ‖v - w‖) (c := W w)
        (mul_nonneg (hF v) (hF w)) (mul_nonneg (hF _) (hF _))
        (hW w) (norm_nonneg _) ?_ ?_
      · exact nineRateBound hF hvR' rfl hw
      · rcases hσ with hd | hσ
        · rw [le_antisymm hd (norm_nonneg _), zero_mul]
          exact (hW w).le
        · exact nineRateBound hF hvR' (norm_sq_vPost_add_wPost v w σ) hσ
    have hy := nineYoungIntegral
      (a := fun _ : Sphere2 => A w) (b := B w)
      (c := fun _ => W w) (D := D w) measurable_const hBw hiw hall
    have hconst (z : ℝ) : (∫ _σ : Sphere2, z ∂sphereProb) = z := by
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
      simp
    rw [hconst, hconst] at hy
    exact hy
  have hout := nineYoungIntegral (a := A)
    (b := fun w => ∫ σ, B w σ ∂sphereProb) (c := W)
    (D := fun w => ∫⁻ σ, D w σ ∂sphereProb) hA hBm hi hinner
  have hloss : (∫ w, A w) = F v * nu F v := by
    unfold nu
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    unfold A
    ring
  rw [hloss] at hout
  exact hout

set_option maxHeartbeats 1000000 in
lemma nineQBall {p ρ θ R : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ G ≥ (1 : ℝ), ∀ F : NineVel, Measurable F → (∀ v, 0 ≤ F v) →
      NineNear p ρ θ R F → entProd F ≠ ⊤ →
        MemLp (fun v => Q F v / F v) 2 (nineBall R) ∧
        (∫⁻ v, ENNReal.ofReal ((Q F v / F v) ^ 2) ∂nineBall R) ≤
          ENNReal.ofReal G * entProd F := by
  obtain ⟨m, hm, hmin⟩ := nineMaxwellianLower hρ hθ hR
  obtain ⟨K, hK, hmax⟩ :=
    maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  let M := K + 1
  let W := fun w : Vec3 => ((R + 1) * M ^ 2) * ang w ^ (-(5 : ℝ))
  let C := 1 + ∫ w, W w
  let B := C / (m / 2) ^ 2
  have hM : 0 < M := by unfold M; positivity
  have hR₀ : 0 < R := by linarith
  have hW (w : Vec3) : 0 ≤ W w := by
    unfold W
    have hw := ang_pos w
    positivity
  have hC : 0 < C := by
    unfold C
    linarith [show 0 ≤ ∫ w, W w from integral_nonneg hW]
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max 1 (B * 4), le_max_left _ _, ?_⟩
  intro F hF hF₀ hn hfin
  have hsix : ∀ᵐ v : Vec3 ∂volume, ang v ^ 6 * F v ≤ M :=
    nineWeightedSix hp hρ hθ hmax hF₀ hn
  have hy := nineYoungSlice hR hM hF hF₀ hsix
  have hpoint : ∀ᵐ v ∂nineBall R,
      ENNReal.ofReal ((Q F v / F v) ^ 2) ≤
        ENNReal.ofReal B * nineDissipationSlice F v := by
    filter_upwards [hy, ae_restrict_of_ae hn,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hv' hball
    have hvR : ‖v‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hball
    have hlow : m / 2 ≤ F v :=
      (div_le_div_of_nonneg_right (hmin v hvR)
        (by norm_num : (0 : ℝ) ≤ 2)).trans (hv'.2 hvR).1
    have hWC : (∫ w, W w) ≤ C := by unfold C; linarith
    exact nineYoungOptimize hv hC hWC (by positivity : 0 < m / 2) hlow
  have hd : (∫⁻ v, nineDissipationSlice F v) =
      ENNReal.ofReal 4 * entProd F := by
    have h4 : ENNReal.ofReal 4 * (1 / 4 : ℝ≥0∞) = 1 := by
      rw [show ENNReal.ofReal 4 = 4 by norm_num]
      change (4 : ℝ≥0∞) * (1 * (4 : ℝ≥0∞)⁻¹) = 1
      rw [one_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    unfold entProd nineDissipationSlice
    rw [← mul_assoc, h4, one_mul]
  have hbound :
      (∫⁻ v, ENNReal.ofReal ((Q F v / F v) ^ 2) ∂nineBall R) ≤
        ENNReal.ofReal (max 1 (B * 4)) * entProd F := by
    have h₁ :
        (∫⁻ v, ENNReal.ofReal ((Q F v / F v) ^ 2) ∂nineBall R) ≤
          ENNReal.ofReal B * (∫⁻ v, nineDissipationSlice F v) := by
      refine (lintegral_mono_ae hpoint).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (nineBall_le R (nineDissipationSlice F)) bot_le
    exact nineChain hB (le_max_right 1 (B * 4)) h₁ hd.le
  have hQ : Measurable (fun v => Q F v) := by
    have hq := measurable_Q_planar_slice
      (g := fun z : Torus1 × Vec3 => F z.2) (hF.comp measurable_snd)
    have ht := hq.comp
      (show Measurable (fun v : Vec3 => ((0 : Torus1), v)) by fun_prop)
    exact ht
  have hquot : Measurable (fun v => Q F v / F v) := hQ.div hF
  refine ⟨(memLp_two_iff_integrable_sq hquot.aestronglyMeasurable).mpr ?_, hbound⟩
  refine ⟨(hquot.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlt := lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin))
  simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hlt

lemma nineFluidEnergy (R : ℝ) :
    ∃ V ≥ (0 : ℝ), ∀ u : Fin 5 → ℝ,
      (∫⁻ v, ENNReal.ofReal (nineFluid u v ^ 2) ∂nineBall R) ≤
        ENNReal.ofReal V * ENNReal.ofReal (∑ i, u i ^ 2) :=
  ngf_fluidEnergy R

lemma nineDensityLog {a m K : ℝ} (hm : 0 < m) (hK : m ≤ K)
    (ha : m / 2 ≤ a) (ha' : a ≤ 2 * m) :
    (a - m) ^ 2 ≤ (2 * K) ^ 2 * Real.log (a / m) ^ 2 := by
  have ha₀ : 0 < a := by linarith
  have hK₀ : 0 < K := hm.trans_le hK
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha₀ hm)
  have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos ha₀ hm))
  rw [Real.log_inv, inv_div] at hlog'
  have hl := mul_le_mul_of_nonneg_left hlog hm.le
  have hu := mul_le_mul_of_nonneg_left hlog' ha₀.le
  rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at hl
  rw [mul_sub, mul_div_cancel₀ _ ha₀.ne', mul_one] at hu
  have habs : |a - m| ≤ 2 * K * |Real.log (a / m)| := by
    apply abs_le.mpr
    constructor
    · have h₁ := mul_le_mul_of_nonneg_left
        (neg_le_abs (Real.log (a / m))) hm.le
      have h₂ := mul_le_mul_of_nonneg_right (show m ≤ 2 * K by linarith)
        (abs_nonneg (Real.log (a / m)))
      linarith
    · have h₁ := mul_le_mul_of_nonneg_left
        (le_abs_self (Real.log (a / m))) ha₀.le
      have h₂ := mul_le_mul_of_nonneg_right (show a ≤ 2 * K by linarith)
        (abs_nonneg (Real.log (a / m)))
      linarith
  have hsq := mul_le_mul habs habs (abs_nonneg _) (by positivity)
  simpa only [← sq, mul_pow, sq_abs] using hsq

lemma nineDensityReconstruction {p ρ θ R K V G : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (hK : 0 < K)
    (hmax : ∀ v, maxwellian ρ 0 θ v ≤ K)
    (hV : 0 ≤ V) (hG : 0 ≤ G)
    (u : Fin 5 → ℝ) {F : NineVel} (hn : NineNear p ρ θ R F)
    (hu : (∫⁻ v, ENNReal.ofReal (nineFluid u v ^ 2) ∂nineBall R) ≤
      ENNReal.ofReal V * ENNReal.ofReal (∑ i, u i ^ 2))
    (hr : (∫⁻ v, ENNReal.ofReal ((ninePhi ρ θ F v -
      nineFluid u v) ^ 2) ∂nineBall R) ≤ ENNReal.ofReal G * entProd F) :
    (∫⁻ v, ENNReal.ofReal ((F v - maxwellian ρ 0 θ v) ^ 2) ∂nineBall R) ≤
      ENNReal.ofReal (8 * K ^ 2 * (V + G)) *
        (ENNReal.ofReal (∑ i, u i ^ 2) + entProd F) := by
  let Z := ENNReal.ofReal (∑ i, u i ^ 2)
  let L := ENNReal.ofReal (V + G)
  have hL₁ : ENNReal.ofReal V ≤ L :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hL₂ : ENNReal.ofReal G ≤ L :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hadd :
      (∫⁻ v, ENNReal.ofReal (nineFluid u v ^ 2) ∂nineBall R) +
        (∫⁻ v, ENNReal.ofReal ((ninePhi ρ θ F v -
          nineFluid u v) ^ 2) ∂nineBall R) ≤ L * (Z + entProd F) := by
    rw [mul_add]
    exact add_le_add
      (hu.trans (mul_le_mul_of_nonneg_right hL₁ bot_le))
      (hr.trans (mul_le_mul_of_nonneg_right hL₂ bot_le))
  have hmeas : Measurable (fun v => ENNReal.ofReal (nineFluid u v ^ 2)) :=
    ((ninePoly_cont (nineTime u)).pow 2).measurable.ennreal_ofReal
  rw [← lintegral_add_left hmeas] at hadd
  have hconst : 0 ≤ 8 * K ^ 2 := by positivity
  rw [ENNReal.ofReal_mul hconst, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hadd bot_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hn,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hball
  have hvR : ‖v‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨hl, hu', _⟩ := hv.2 hvR
  have hd : (F v - maxwellian ρ 0 θ v) ^ 2 ≤
      (2 * K) ^ 2 * ninePhi ρ θ F v ^ 2 :=
    nineDensityLog (maxwellian_pos hρ hθ 0 v) (hmax v) hl hu'
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul hconst]
  apply ENNReal.ofReal_le_ofReal
  have hs : ninePhi ρ θ F v ^ 2 ≤
      2 * (nineFluid u v ^ 2 + (ninePhi ρ θ F v - nineFluid u v) ^ 2) := by
    nlinarith only [sq_nonneg (ninePhi ρ θ F v - 2 * nineFluid u v)]
  nlinarith only [hd, mul_le_mul_of_nonneg_left hs (sq_nonneg (2 * K))]

lemma nineVelocity {p ρ θ R : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ A ≥ (1 : ℝ), ∃ ψ : Fin 9 → NineVel, (∀ j, Continuous (ψ j)) ∧
      ∀ F : NineVel, Measurable F → (∀ v, 0 ≤ F v) → NineNear p ρ θ R F →
        (∀ i, ENNReal.ofReal (nineModes ρ θ R ψ F i ^ 2) ≤
          ENNReal.ofReal A *
            ∫⁻ v, ENNReal.ofReal (relDensity (F v) (maxwellian ρ 0 θ v))) ∧
        (∀ j i, ENNReal.ofReal (nineRhs ρ θ R ψ F j i ^ 2) ≤
          ENNReal.ofReal A * entProd F) ∧
        (∫⁻ v in Metric.ball (0 : Vec3) R,
          ENNReal.ofReal ((F v - maxwellian ρ 0 θ v) ^ 2)) ≤
          ENNReal.ofReal A *
            (ENNReal.ofReal (∑ i, nineModes ρ θ R ψ F i ^ 2) + entProd F) := by
  obtain ⟨ψ, hψ, hd⟩ := nineDual_exists hR
  obtain ⟨B, hB, htest⟩ := nineTestConstant R ψ
  obtain ⟨m, hm, hmin⟩ := nineMaxwellianLower hρ hθ hR
  obtain ⟨K, hK, hmax⟩ :=
    maxwellian_weighted_bound 0 ρ θ 0 le_rfl hρ hθ
  have hmax' (v : Vec3) : maxwellian ρ 0 θ v ≤ K := by
    simpa using hmax v
  obtain ⟨V, hV, hfluid⟩ := nineFluidEnergy R
  obtain ⟨G, hG, hres⟩ := nineResidual hρ hθ hR p hψ hd
  obtain ⟨D, hD, hQ⟩ := nineQBall hp hρ hθ hR
  let A := max 1 (max (B * (m⁻¹ * 32))
    (max (B * G) (max (B * D) (8 * K ^ 2 * (V + G)))))
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hG₀ : 0 ≤ G := by linarith
  have h₁ : B * (m⁻¹ * 32) ≤ A :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : B * G ≤ A :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₃ : B * D ≤ A :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have h₄ : 8 * K ^ 2 * (V + G) ≤ A :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨A, hA, ψ, hψ, ?_⟩
  intro F hF hF₀ hn
  let u := nineModes ρ θ R ψ F
  have hl := ninePhiLp hF hn
  have hr := hres F hF hn
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact nineChain hB₀ h₁
      (nineCS (nineBallLp R (hψ (nineIndex i))) hl (htest (nineIndex i)).1)
      (ninePhiEntropy hρ hθ hm hmin hn)
  · intro j i
    have hflux : Continuous (nineFluxTest (ψ j)) := by
      change Continuous (fun v : Vec3 => v 0 * ψ j v)
      exact (show Continuous (fun v : Vec3 => v 0) by fun_prop).mul (hψ j)
    fin_cases i
    · by_cases htop : entProd F = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA₀).ne']
        exact le_top
      · obtain ⟨hq, hq'⟩ := hQ F hF hF₀ hn htop
        exact nineChain hB₀ h₃
          (nineCS (nineBallLp R (hψ j)) hq (htest j).1) hq'
    · have he : (∫ v, ψ j v * nineFluid u v ∂nineBall R) = nineTime u j :=
        hd j (nineTime u)
      exact nineChain hB₀ h₂
        (nineErrorMoment (hψ j) (htest j).1 hl he) hr
    · exact nineChain hB₀ h₂
        (nineErrorMoment hflux (htest j).2 hl (nineDual_flux hd j u)) hr
  · exact (nineDensityReconstruction hρ hθ hK hmax' hV hG₀ u hn
      (hfluid u) hr).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h₄) bot_le)

end DiffusionWaves
