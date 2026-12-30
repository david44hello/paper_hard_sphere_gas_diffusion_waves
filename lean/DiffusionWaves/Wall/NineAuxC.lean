-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxGap

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma nineBallGap {R : ℝ} (hR : 1 ≤ R)
    {ψ : Fin 9 → NineVel} (hψ : ∀ j, Continuous (ψ j)) (hd : NineDual R ψ) :
    ∃ G ≥ (1 : ℝ), ∀ S : Set Vec3, MeasurableSet S →
      S ⊆ Metric.ball (0 : Vec3) R → (∀ᵐ v ∂nineBall R, v ∈ S) →
      ∀ φ : NineVel, Measurable φ → MemLp φ 2 (nineBall R) →
        let u := fun i => ∫ v, ψ (nineIndex i) v * φ v ∂nineBall R
        (∫⁻ v, ENNReal.ofReal ((φ v - nineFluid u v) ^ 2) ∂nineBall R) ≤
          ENNReal.ofReal G * nineForm S φ := by
  obtain ⟨δ, hδ, hgap⟩ := nineUnitGap hR hψ hd
  refine ⟨max 1 (δ⁻¹ * 1), le_max_left _ _, ?_⟩
  intro S hS _ hae φ hm hl
  let u : Fin 5 → ℝ := fun i => ∫ v, ψ (nineIndex i) v * φ v ∂nineBall R
  let g : NineVel := fun v => φ v - nineFluid u v
  have hfluid : Continuous (nineFluid u) := ninePoly_cont _
  have hfl := nineBallLp R hfluid
  have hg : MemLp g 2 (nineBall R) := hl.sub hfl
  have hgm : Measurable g := hm.sub hfluid.measurable
  have horth (i : Fin 5) : (∫ v, ψ (nineIndex i) v * g v ∂nineBall R) = 0 := by
    have ht := nineBallLp R (hψ (nineIndex i))
    have hi : Integrable (fun v => ψ (nineIndex i) v * φ v) (nineBall R) :=
      ht.integrable_mul hl
    have hj : Integrable (fun v => ψ (nineIndex i) v * nineFluid u v)
        (nineBall R) := ht.integrable_mul hfl
    have he : (∫ v, ψ (nineIndex i) v * nineFluid u v ∂nineBall R) = u i := by
      have he' : nineTime u (nineIndex i) = u i := by
        fin_cases i <;> rfl
      exact (hd (nineIndex i) (nineTime u)).trans he'
    simp only [g, mul_sub]
    rw [integral_sub hi hj, he]
    exact sub_self (u i)
  change (∫⁻ v, ENNReal.ofReal (g v ^ 2) ∂nineBall R) ≤ _
  rw [← nineEnergy_eq hg]
  let e := nineEnergy R g
  have he : 0 ≤ e := nineEnergy_nonneg _ _
  by_cases hz : e = 0
  · change ENNReal.ofReal e ≤ _
    rw [hz, ENNReal.ofReal_zero]
    exact bot_le
  have he' : 0 < e := lt_of_le_of_ne he (Ne.symm hz)
  let c := (Real.sqrt e)⁻¹
  have hc : c ^ 2 * e = 1 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt he, inv_mul_cancel₀ hz]
  let g' : NineVel := fun v => c * g v
  have hgm' : Measurable g' := hgm.const_mul c
  have hg' : MemLp g' 2 (nineBall R) := by
    apply (memLp_two_iff_integrable_sq hgm'.aestronglyMeasurable).mpr
    have hi : Integrable (fun v => c ^ 2 * g v ^ 2) (nineBall R) :=
      hg.integrable_sq.const_mul _
    simpa only [g', mul_pow] using hi
  have hen : nineEnergy R g' = 1 := by
    unfold nineEnergy
    simp only [g', mul_pow, integral_const_mul]
    exact hc
  have horth' (i : Fin 5) :
      (∫ v, ψ (nineIndex i) v * g' v ∂nineBall R) = 0 := by
    have hpoint (v : Vec3) :
        ψ (nineIndex i) v * g' v = c * (ψ (nineIndex i) v * g v) := by
      unfold g'
      ring
    simp only [hpoint, integral_const_mul, horth i, mul_zero]
  have hunit := hgap g' hgm' hg' hen horth'
  have hscale : nineForm (Metric.ball (0 : Vec3) R) g' =
      ENNReal.ofReal (c ^ 2) * nineForm (Metric.ball (0 : Vec3) R) φ :=
    nineForm_rescale _ φ u c
  rw [hscale] at hunit
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_right 1 (δ⁻¹ * 1))) bot_le)
  apply nineCancel hδ
  rw [ENNReal.ofReal_one, one_mul]
  calc
    _ ≤ (ENNReal.ofReal (c ^ 2) * nineForm (Metric.ball (0 : Vec3) R) φ) *
        ENNReal.ofReal e := mul_le_mul_of_nonneg_right hunit bot_le
    _ = nineForm (Metric.ball (0 : Vec3) R) φ := by
      rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg c), hc,
        ENNReal.ofReal_one, one_mul]
    _ ≤ _ := nineForm_full hS hae φ

lemma nineResidual {ρ θ R : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hR : 1 ≤ R) (p : ℝ)
    {ψ : Fin 9 → NineVel} (hψ : ∀ j, Continuous (ψ j)) (hd : NineDual R ψ) :
    ∃ G ≥ (1 : ℝ), ∀ F : NineVel, Measurable F → NineNear p ρ θ R F →
      (∫⁻ v, ENNReal.ofReal ((ninePhi ρ θ F v -
        nineFluid (nineModes ρ θ R ψ F) v) ^ 2) ∂nineBall R) ≤
          ENNReal.ofReal G * entProd F := by
  obtain ⟨m, hm, hmin⟩ := nineMaxwellianLower hρ hθ hR
  obtain ⟨G, hG, hgap⟩ := nineBallGap hR hψ hd
  let D := ((m / 2) ^ 2)⁻¹ * 4
  refine ⟨max 1 (G * D), le_max_left _ _, ?_⟩
  intro F hF hn
  let S := Metric.ball (0 : Vec3) R ∩ {v | m / 2 ≤ F v}
  have hS : MeasurableSet S :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const hF)
  have hae : ∀ᵐ v ∂nineBall R, v ∈ S := by
    filter_upwards [ae_restrict_of_ae hn,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hball
    have hvR : ‖v‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hball
    exact ⟨hball, (div_le_div_of_nonneg_right (hmin v hvR)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (hv.2 hvR).1⟩
  have hφ : Measurable (ninePhi ρ θ F) := by
    unfold ninePhi
    apply Measurable.log
    exact hF.div (by unfold maxwellian; fun_prop)
  have he := hgap S hS inter_subset_left hae (ninePhi ρ θ F) hφ
    (ninePhiLp hF hn)
  have hf : nineForm S (ninePhi ρ θ F) ≤ ENNReal.ofReal D * entProd F :=
    nineForm_le hρ hθ (by positivity : 0 < m / 2) (fun _ hv => hv.2)
  exact nineChain (by linarith : 0 ≤ G) (le_max_right 1 (G * D)) he hf

/- The polynomial majorant is preserved almost everywhere under collisions. -/

lemma nineWeightedSix {p ρ θ R K : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ)
    (hK : ∀ v, ang v ^ p * maxwellian ρ 0 θ v ≤ K)
    {F : NineVel} (hF : ∀ v, 0 ≤ F v) (hn : NineNear p ρ θ R F) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ 6 * F v ≤ K + 1 := by
  filter_upwards [hn] with v hv
  have hpow : ang v ^ (6 : ℕ) ≤ ang v ^ p := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hp.le
    simpa using h
  have hpos := Real.rpow_pos_of_pos (ang_pos v) p
  have hd := mul_le_mul_of_nonneg_left
    (le_abs_self (F v - maxwellian ρ 0 θ v)) hpos.le
  rw [mul_sub] at hd
  exact (mul_le_mul_of_nonneg_right hpow (hF v)).trans
    (by linarith only [hd, hv.1, hK v])

lemma ninePairBound {M : ℝ} {F : NineVel}
    (hF : ∀ v, 0 ≤ F v)
    (h : ∀ᵐ v : Vec3 ∂volume, ang v ^ 6 * F v ≤ M) :
    ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume,
      (ang v * ang w) ^ 6 * (F v * F w) ≤ M ^ 2 := by
  filter_upwards [h] with v hv
  filter_upwards [h] with w hw
  have hv₀ : 0 ≤ ang v ^ 6 * F v :=
    mul_nonneg (pow_nonneg (ang_pos v).le _) (hF v)
  have hw₀ : 0 ≤ ang w ^ 6 * F w :=
    mul_nonneg (pow_nonneg (ang_pos w).le _) (hF w)
  calc
    _ = (ang v ^ 6 * F v) * (ang w ^ 6 * F w) := by ring
    _ ≤ M * M := mul_le_mul hv hw hw₀ (hv₀.trans hv)
    _ = _ := (sq M).symm

lemma ninePostBound {M : ℝ} {F : NineVel} (hm : Measurable F)
    (h : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume,
      (ang v * ang w) ^ 6 * (F v * F w) ≤ M ^ 2) :
    ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, ∀ᵐ σ : Sphere2 ∂sphereProb,
      ‖v - w‖ ≤ 0 ∨
        (ang (vPost v w σ.1) * ang (wPost v w σ.1)) ^ 6 *
          (F (vPost v w σ.1) * F (wPost v w σ.1)) ≤ M ^ 2 := by
  let bad : Vec3 × Vec3 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((ang z.1 * ang z.2) ^ 6 * (F z.1 * F z.2) - M ^ 2)
  have hb : Measurable bad := by
    have h₁ : Measurable (fun z : Vec3 × Vec3 => (ang z.1 * ang z.2) ^ 6) := by
      unfold ang angR
      fun_prop
    have h₂ : Measurable (fun z : Vec3 × Vec3 => F z.1 * F z.2) :=
      (hm.comp measurable_fst).mul (hm.comp measurable_snd)
    exact ((h₁.mul h₂).sub measurable_const).ennreal_ofReal
  have hz : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, bad (v, w) = 0 := by
    filter_upwards [h] with v hv
    filter_upwards [hv] with w hw
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hw)
  filter_upwards [ninePostZero bad hb hz] with v hv
  filter_upwards [hv] with w hw
  filter_upwards [hw] with σ hσ
  rcases hσ with h₁ | h₂
  · exact Or.inl h₁
  · exact Or.inr (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h₂))

lemma nineRateBound {R M : ℝ} {F : NineVel}
    (hF : ∀ v, 0 ≤ F v) {v w a b : Vec3} (hv : ‖v‖ < R)
    (he : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2)
    (h : (ang a * ang b) ^ 6 * (F a * F b) ≤ M ^ 2) :
    ‖v - w‖ * (F a * F b) ≤
      ((R + 1) * M ^ 2) * ang w ^ (-(5 : ℝ)) := by
  have hw := ang_pos w
  have ha := ang_pos a
  have hb := ang_pos b
  have hR : 0 ≤ R := (norm_nonneg v).trans hv.le
  have hang : ang w ≤ ang a * ang b := by
    apply le_of_sq_le_sq _ (mul_nonneg ha.le hb.le)
    rw [mul_pow, ang_sq, ang_sq, ang_sq]
    nlinarith only [he, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)]
  have hpair : ang w ^ 6 * (F a * F b) ≤ M ^ 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hang 6)
      (mul_nonneg (hF a) (hF b))).trans h
  have hd : ‖v - w‖ ≤ (R + 1) * ang w := by
    have h₁ := norm_sub_le v w
    have h₂ := mul_le_mul_of_nonneg_left (one_le_ang w) hR
    linarith [norm_le_ang w]
  have hp : ang w ^ (5 : ℝ) = ang w ^ (5 : ℕ) := by norm_cast
  rw [Real.rpow_neg hw.le, hp, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hw 5)).mpr
  calc
    _ ≤ ((R + 1) * ang w) * (F a * F b) * ang w ^ 5 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (mul_nonneg (hF a) (hF b)))
        (pow_nonneg hw.le _)
    _ = (R + 1) * (ang w ^ 6 * (F a * F b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by linarith)

end DiffusionWaves
