-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Witness

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import Mathlib.MeasureTheory.Function.ContinuousMapDense

public import Mathlib.MeasureTheory.Integral.MeanInequalities

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Conservation laws and the balance of the entropy

- `collision_exchange_lintegral`: the exchange of the velocities before and after a collision preserves `|v - w| dv dw dσ`.
- Lemma 3.1 of the companion paper: conservation of mass, momentum and energy, and the inequality
  `H(f(t) | M) + ∫_a^t 𝔇(s) ds ≤ H(f(a) | M)` for solutions that are periodic in `x`, also with vacuum.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

/-! ### Helper lemmas: measure preservation, weights, and `C¹` chain rule for AC functions -/

lemma volume_torus1_univ : (volume : Measure Torus1) Set.univ = 1 := by
  simp

instance instIsProbabilityMeasureTorus1 : IsProbabilityMeasure (volume : Measure Torus1) :=
  ⟨volume_torus1_univ⟩

instance instIsFiniteMeasureSphereArea : IsFiniteMeasure sphereArea :=
  ⟨lt_of_eq_of_lt sphereArea_univ_eq ENNReal.ofReal_lt_top⟩

/-- Characteristic shift `shift1D s : (x, v) ↦ (x + s v₁, v)` preserves `volume` on `𝕋 × ℝ³`. -/
lemma shift1D_measurePreserving (s : ℝ) :
    MeasurePreserving (shift1D s) (volume : Measure (Torus1 × Vec3)) volume := by
  have hmeas : Measurable (shift1D s) := by
    unfold shift1D
    fun_prop
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hmeas hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  have hpre : (fun x : Torus1 => (x, v)) ⁻¹' (shift1D s ⁻¹' A) =
      (fun x : Torus1 => x + ((s * v 0 : ℝ) : Torus1)) ⁻¹' ((fun x : Torus1 => (x, v)) ⁻¹' A) := by
    ext x; rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure Torus1) ((s * v 0 : ℝ) : Torus1)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

lemma shift1D_add (s t : ℝ) (xv : Torus1 × Vec3) :
    shift1D t (shift1D s xv) = shift1D (s + t) xv := by
  ext <;> simp [shift1D, add_assoc, add_mul]

lemma shift1D_zero (xv : Torus1 × Vec3) : shift1D 0 xv = xv := by
  ext <;> simp [shift1D]

/-- Characteristic shift `shift1D s` packaged as a `MeasurableEquiv`. -/
noncomputable def shift1DEquiv (s : ℝ) : (Torus1 × Vec3) ≃ᵐ (Torus1 × Vec3) where
  toFun := shift1D s
  invFun := shift1D (-s)
  left_inv := fun xv => by rw [shift1D_add, add_neg_cancel, shift1D_zero]
  right_inv := fun xv => by rw [shift1D_add, neg_add_cancel, shift1D_zero]
  measurable_toFun := (shift1D_measurePreserving s).measurable
  measurable_invFun := (shift1D_measurePreserving (-s)).measurable

/-- `ang v ^ (-α)` is integrable on `ℝ³` whenever `α > 3`. -/
lemma lintegral_ang_rpow_neg_lt_top {α : ℝ} (hα : 3 < α) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-α))) < ⊤ := by
  have hmeas : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v ^ (-α) * ‖v‖)) := by
    unfold ang angR; fun_prop
  have hsplit : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-α))) =
      ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-α) * ‖v‖) / ENNReal.ofReal ‖v‖ := by
    have hzero : (volume : Measure Vec3) {v : Vec3 | ¬v ≠ 0} = 0 := by
      simp
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hzero] with v hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hang_nn : 0 ≤ ang v ^ (-α) := Real.rpow_nonneg (le_of_lt (ang_pos v)) _
    rw [ENNReal.ofReal_mul hang_nn, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_ne_zero_iff.mpr hv0) ENNReal.ofReal_ne_top]
  rw [hsplit]
  have hrad := lintegral_div_norm_eq_sphere_radial (0 : Vec3)
    (fun v => ENNReal.ofReal (ang v ^ (-α) * ‖v‖)) hmeas
  simp only [zero_sub, norm_neg, zero_add] at hrad
  rw [hrad]
  have hinner : ∀ ω : Sphere2,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (ang (s • ω.1) ^ (-α) * ‖s • ω.1‖)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * angR s ^ (-α)) := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    have hnorm : ‖s • ω.1‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs0), hω, mul_one]
    have hang : ang (s • ω.1) = angR s := by simp [ang, hnorm]
    rw [hnorm, hang, ← ENNReal.ofReal_mul (le_of_lt hs0)]
    congr 1; ring
  simp_rw [hinner]
  rw [lintegral_const, sphereArea_univ_eq]
  apply ENNReal.mul_lt_top _ ENNReal.ofReal_lt_top
  -- Split `Ioi 0` into `Ioc 0 1` and `Ioi 1`
  have hsplit_s : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * angR s ^ (-α))) ≤
      (∫⁻ s in Ioc (0 : ℝ) 1, 1) +
      ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (2 - α)) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have h2 : angR s ^ (-α) ≤ 1 := by
        calc angR s ^ (-α) ≤ angR s ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_angR s) (by linarith)
          _ = 1 := Real.rpow_zero _
      exact ENNReal.ofReal_le_one.mpr (by nlinarith [Real.rpow_nonneg (le_of_lt (angR_pos s)) (-α)])
    · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      have hs_ang : s ≤ angR s := by
        unfold angR
        calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq (le_of_lt hs0)).symm
          _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hpow : angR s ^ (-α) ≤ s ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hs0 hs_ang (by linarith)
      refine ENNReal.ofReal_le_ofReal ?_
      calc s ^ 2 * angR s ^ (-α) ≤ s ^ 2 * s ^ (-α) := by gcongr
        _ = s ^ ((2 : ℝ) + (-α)) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; norm_num
        _ = s ^ (2 - α) := by ring_nf
  refine lt_of_le_of_lt hsplit_s (ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩)
  have hint : IntegrableOn (fun s : ℝ => s ^ (2 - α)) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ s ^ (2 - α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hs)) _
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral

lemma integrable_ang_rpow_neg {α : ℝ} (hα : 3 < α) :
    Integrable (fun v : Vec3 => ang v ^ (-α)) volume := by
  have hmeas : AEStronglyMeasurable (fun v : Vec3 => ang v ^ (-α)) volume :=
    (by unfold ang angR; fun_prop : Measurable fun v : Vec3 => ang v ^ (-α)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun v => Real.rpow_nonneg (le_of_lt (ang_pos v)) _)]
  exact lintegral_ang_rpow_neg_lt_top hα

lemma integrable_exp_neg_mul_sq_vec3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => Real.exp (-a * ‖v‖ ^ 2)) volume := by
  have hdom : Integrable (fun v : Vec3 => (2 + 4 / a ^ 2) * ang v ^ (-4 : ℝ)) volume :=
    (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 4)).const_mul _
  refine hdom.mono' (by fun_prop : Measurable fun v : Vec3 => Real.exp (-a * ‖v‖ ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ang v ^ (4 : ℝ) = (1 + ‖v‖ ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, ang_sq]
  have h1 : (1 + ‖v‖ ^ 2) ^ 2 ≤ 2 + 2 * ‖v‖ ^ 4 := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 1)]
  have hexp : a ^ 2 * ‖v‖ ^ 4 / 2 ≤ Real.exp (a * ‖v‖ ^ 2) := by
    have h0 := Real.pow_div_factorial_le_exp (a * ‖v‖ ^ 2) (by positivity) 2
    have h0' : a ^ 2 * (‖v‖ ^ 2) ^ 2 / 2 ≤ Real.exp (a * ‖v‖ ^ 2) := by
      simpa [Nat.factorial, mul_pow] using h0
    linarith [show (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 by ring]
  have hexp1 : 1 ≤ Real.exp (a * ‖v‖ ^ 2) := Real.one_le_exp (by positivity)
  have hmul : (1 + ‖v‖ ^ 2) ^ 2 ≤ (2 + 4 / a ^ 2) * Real.exp (a * ‖v‖ ^ 2) := by
    have ha2 : 0 < a ^ 2 := by positivity
    have h2 : 2 * ‖v‖ ^ 4 ≤ (4 / a ^ 2) * Real.exp (a * ‖v‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
      linarith
    nlinarith
  have hneg : Real.exp (-a * ‖v‖ ^ 2) = (Real.exp (a * ‖v‖ ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hrpow : ang v ^ (-4 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt (ang_pos v)), hsq]
  rw [hneg, hrpow]
  have hpos1 : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
  have hpos2 : 0 < Real.exp (a * ‖v‖ ^ 2) := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos2]
  have hdiv : 1 ≤ (2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * Real.exp (a * ‖v‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hpos1))
    rw [inv_mul_cancel₀ (ne_of_gt hpos1)] at this
    linarith [show ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * ((2 + 4 / a ^ 2) * Real.exp (a * ‖v‖ ^ 2)) =
      (2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * Real.exp (a * ‖v‖ ^ 2) by ring]
  linarith [show (2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * Real.exp (a * ‖v‖ ^ 2) =
    Real.exp (a * ‖v‖ ^ 2) * ((2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹) by ring]

/-! ### 1. Velocity-exchange symmetry (`collision_exchange_lintegral`) -/

/-- Center-of-mass + spherical-coordinate velocity-exchange symmetry for the hard-sphere collision
measure: `(v, w, σ) ↦ (v', w', σ')` preserves `|v - w| dv dw dσ`. -/
theorem collision_exchange_lintegral
    (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞)
    (hF : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) := by
  -- Express any integral of this form in center-of-mass `(c, r, ω, σ)` coordinates:
  -- `v = c + (r/2) ω`, `w = c - (r/2) ω`, `v' = c + (r/2) σ`, `w' = c - (r/2) σ`.
  have hrewrite : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
      (sphereArea Set.univ)⁻¹ *
        ∫⁻ c : Vec3, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
          (∫⁻ ω : Sphere2, ∫⁻ σ : Sphere2,
            G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
              (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
            ∂sphereArea ∂sphereArea) := by
    intro G hG
    have hG_meas : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖p.1.1 - p.1.2‖ *
          G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
        fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG.comp h2)
    -- Step 1: For fixed `v`, substitute `u = v - w` (`w = v - u`)
    have hstep1 : ∀ v : Vec3,
        (∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
        ∫⁻ u : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb := by
      intro v
      rw [← lintegral_sub_left_eq_self (fun w : Vec3 => ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) v]
      congr 1; ext u; simp
    simp_rw [hstep1]
    -- Step 2: Swap `v` and `u`
    have hmeas_vu : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖p.2‖ *
          G p.1 (p.1 - p.2) (vPost p.1 (p.1 - p.2) σ.1) (wPost p.1 (p.1 - p.2) σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.2‖ *
            G p.1.1 (p.1.1 - p.1.2)
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1)
              (wPost p.1.1 (p.1.1 - p.1.2) p.2.1)) := by
        have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.2‖) := by fun_prop
        have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
            ((p.1.1, p.1.1 - p.1.2),
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1, wPost p.1.1 (p.1.1 - p.1.2) p.2.1))) := by
          unfold vPost wPost; fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_vu.aemeasurable]
    -- Step 3: For fixed `u`, substitute `v = c + (1/2) • u`
    have hstep3 : ∀ u : Vec3,
        (∫⁻ v : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb) =
        ∫⁻ c : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb := by
      intro u
      rw [← lintegral_add_right_eq_self (fun v : Vec3 => ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb)
          ((1 / 2 : ℝ) • u)]
      congr 1; ext c
      have h1 : c + (1 / 2 : ℝ) • u - u = c - (1 / 2 : ℝ) • u := by ext i; simp; ring
      have hsum : (1 / 2 : ℝ) • (c + (1 / 2 : ℝ) • u + (c - (1 / 2 : ℝ) • u)) = c := by
        ext i; simp; ring
      have hdiff : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by ext i; simp; ring
      have h2 : vPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c + (‖u‖ / 2) • σ := by
        funext σ; unfold vPost; rw [hsum, hdiff]
      have h3 : wPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c - (‖u‖ / 2) • σ := by
        funext σ; unfold wPost; rw [hsum, hdiff]
      simp only [h1, h2, h3]
    simp_rw [hstep3]
    -- Step 4: Swap `u` and `c`, then convert `u` to spherical coordinates `(ω, r)`
    have hmeas_uc : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖p.1‖ *
          G (p.2 + (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)
            (p.2 + (‖p.1‖ / 2) • σ.1) (p.2 - (‖p.1‖ / 2) • σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.1‖ *
            G (p.1.2 + (1 / 2 : ℝ) • p.1.1) (p.1.2 - (1 / 2 : ℝ) • p.1.1)
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1) (p.1.2 - (‖p.1.1‖ / 2) • p.2.1)) := by
        have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1‖) := by fun_prop
        have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
            ((p.1.2 + (1 / 2 : ℝ) • p.1.1, p.1.2 - (1 / 2 : ℝ) • p.1.1),
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1, p.1.2 - (‖p.1.1‖ / 2) • p.2.1))) := by fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_uc.aemeasurable]
    have hsph : ∀ c : Vec3,
        (∫⁻ u : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb) =
        (sphereArea Set.univ)⁻¹ *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
            (∫⁻ ω : Sphere2, ∫⁻ σ : Sphere2,
              G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
              ∂sphereArea ∂sphereArea) := by
      intro c
      have hzero : (volume : Measure Vec3) ({0} : Set Vec3) = 0 := measure_singleton 0
      let Φ : Vec3 → ℝ≥0∞ := fun u =>
        ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb
      have hcompl : (∫⁻ u : Vec3, Φ u) =
          ∫⁻ u : ({(0 : Vec3)}ᶜ : Set Vec3), Φ u.1
            ∂((volume : Measure Vec3).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton 0).compl Φ]
        rw [← lintegral_add_compl _ (measurableSet_singleton (0 : Vec3))]
        simp [hzero]
      rw [hcompl]
      have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
      have hdim : Module.finrank ℝ Vec3 - 1 = 2 := by simp [Vec3]
      rw [hdim] at hmp
      let e := homeomorphUnitSphereProd Vec3
      have heq :
          (∫⁻ u : ({(0 : Vec3)}ᶜ : Set Vec3), Φ u.1
            ∂((volume : Measure Vec3).comap Subtype.val)) =
          ∫⁻ p : Sphere2 × Ioi (0 : ℝ), Φ (p.2.1 • p.1.1)
            ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
        unfold sphereArea
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
        congr 1; ext u
        have hsmul : (e u).2.1 • (e u).1.1 = u.1 := congrArg Subtype.val (e.symm_apply_apply u)
        rw [hsmul]
      rw [heq]
      have hΦ_meas : Measurable Φ := by
        have hm : Measurable (fun p : Vec3 × Sphere2 =>
            ENNReal.ofReal ‖p.1‖ *
              G (c + (1 / 2 : ℝ) • p.1) (c - (1 / 2 : ℝ) • p.1)
                (c + (‖p.1‖ / 2) • p.2.1) (c - (‖p.1‖ / 2) • p.2.1)) := by
          have h1 : Measurable (fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖p.1‖) := by fun_prop
          have h2 : Measurable (fun p : Vec3 × Sphere2 =>
              ((c + (1 / 2 : ℝ) • p.1, c - (1 / 2 : ℝ) • p.1),
                (c + (‖p.1‖ / 2) • p.2.1, c - (‖p.1‖ / 2) • p.2.1))) := by fun_prop
          exact h1.mul (hG.comp h2)
        exact hm.lintegral_prod_right'
      have hcomp_meas : Measurable (fun p : Sphere2 × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) :=
        hΦ_meas.comp (measurable_snd.subtypeVal.smul measurable_fst.subtypeVal)
      rw [lintegral_prod_symm (fun p : Sphere2 × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) hcomp_meas.aemeasurable]
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
      · simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ ω : Sphere2, Φ (r • ω.1) ∂sphereArea)]
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        have hinner : ∀ ω : Sphere2,
            Φ (r • ω.1) = (sphereArea Set.univ)⁻¹ * (ENNReal.ofReal r *
              ∫⁻ σ : Sphere2,
                G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                  (c + (r / 2) • σ.1) (c - (r / 2) • σ.1) ∂sphereArea) := by
          intro ω
          have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
          have hnorm : ‖r • ω.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr0), hω, mul_one]
          have hsmul : (1 / 2 : ℝ) • (r • ω.1) = (r / 2) • ω.1 := by
            rw [smul_smul]; congr 1; ring
          dsimp only [Φ]
          unfold sphereProb
          rw [lintegral_smul_measure]
          simp only [hnorm, hsmul, smul_eq_mul]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hr3 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r = ENNReal.ofReal (r ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2)) (sphereArea Set.univ)⁻¹,
          mul_assoc (sphereArea Set.univ)⁻¹, ← mul_assoc (ENNReal.ofReal (r ^ 2)), hr3]
      · fun_prop
      · exact hcomp_meas.lintegral_prod_left'
    simp_rw [hsph]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
  -- Apply `hrewrite` to both `F` and `F_swap`, then swap `ω` and `σ`!
  let Fswap : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w v' w' => F v' w' v w
  have hFswap : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Fswap p.1.1 p.1.2 p.2.1 p.2.2) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  rw [hrewrite F hF, hrewrite Fswap hFswap]
  congr 1; congr 1; ext c; congr 1; ext r; congr 1
  have hm : Measurable (fun p : Sphere2 × Sphere2 =>
      F (c + (r / 2) • p.1.1) (c - (r / 2) • p.1.1)
        (c + (r / 2) • p.2.1) (c - (r / 2) • p.2.1)) := by
    have h1 : Measurable (fun p : Sphere2 × Sphere2 =>
        ((c + (r / 2) • p.1.1, c - (r / 2) • p.1.1),
          (c + (r / 2) • p.2.1, c - (r / 2) • p.2.1))) := by fun_prop
    exact hF.comp h1
  exact lintegral_lintegral_swap hm.aemeasurable

/-- `v ↔ w` swap symmetry for the hard-sphere collision measure (sending `σ ↦ -σ`). -/
theorem collision_swap_vw_lintegral
    (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞)
    (hF : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F w v (wPost v w σ.1) (vPost v w σ.1) ∂sphereProb) := by
  have hm : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖p.1 - p.2‖ *
        F p.1 p.2 (vPost p.1 p.2 σ.1) (wPost p.1 p.2 σ.1) ∂sphereProb) := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
      fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
      unfold vPost wPost; fun_prop
    exact (h1.mul (hF.comp h2)).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm.aemeasurable]
  congr 1; ext v; congr 1; ext w
  have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
  have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
      sphereProb sphereProb := by
    refine ⟨hmp_area.measurable, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1; exact hmp_area.map_eq
    · exact hmp_area.measurable.aemeasurable
  have hfn : Measurable (fun σ : Sphere2 =>
      ENNReal.ofReal ‖w - v‖ * F w v (vPost w v σ.1) (wPost w v σ.1)) := by
    have h1 : Measurable (fun _ : Sphere2 => ENNReal.ofReal ‖w - v‖) := measurable_const
    have h2 : Measurable (fun σ : Sphere2 => ((w, v), (vPost w v σ.1, wPost w v σ.1))) := by
      unfold vPost wPost; fun_prop
    exact h1.mul (hF.comp h2)
  rw [← hmp_prob.lintegral_comp hfn]
  congr 1; ext σ
  have hnorm : ‖w - v‖ = ‖v - w‖ := norm_sub_rev w v
  have hv : vPost w v (-σ.1) = wPost v w σ.1 := by
    unfold vPost wPost; rw [hnorm, add_comm w v, smul_neg, ← sub_eq_add_neg]
  have hw : wPost w v (-σ.1) = vPost v w σ.1 := by
    unfold vPost wPost; rw [hnorm, add_comm w v, smul_neg, sub_neg_eq_add]
  rw [hnorm, hv, hw]

/-! ### 2. `C¹` chain rule for absolutely continuous primitives `g(s) = g(a) + ∫_a^s q` -/

/-- If `g(s) = g(a) + ∫_a^s q` with `q` integrable on `[a, t]` and `g(s) ∈ [c, B]` on `[a, t]`,
and `Ψ` is `C¹` with derivative `Ψ'` continuous on `[c/2, B + c/2]`, then
`Ψ (g t) - Ψ (g a) = ∫_a^t Ψ' (g s) * q s ds`. -/
theorem ac_comp_sub_eq_integral
    {a t c B : ℝ} (hat : a ≤ t) (hc : 0 < c) (hcB : c ≤ B)
    {g q Ψ Ψ' : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a t)
    (hg : ∀ s ∈ Icc a t, g s = g a + ∫ τ in a..s, q τ)
    (hgb : ∀ s ∈ Icc a t, c ≤ g s ∧ g s ≤ B)
    (hΨ : ∀ y ∈ Icc (c / 2) (B + c / 2), HasDerivAt Ψ (Ψ' y) y)
    (hΨ'_cont : ContinuousOn Ψ' (Icc (c / 2) (B + c / 2))) :
    Ψ (g t) - Ψ (g a) = ∫ s in a..t, Ψ' (g s) * q s := by
  -- Extend `q` by `0` outside `Icc a t` to get a globally integrable function `q0`
  let q0 : ℝ → ℝ := Set.indicator (Icc a t) q
  have hq0_int : Integrable q0 volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hq
  -- For every `n`, pick a continuous compactly supported `qn` with `∫ |q0 - qn| ≤ δ / (n + 1)`
  let δ : ℝ := min (c / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have happrox : ∀ n : ℕ, ∃ qn : ℝ → ℝ, HasCompactSupport qn ∧ Continuous qn ∧
      (∫ τ : ℝ, ‖q0 τ - qn τ‖) ≤ δ / (n + 1 : ℝ) := by
    intro n
    have hε : 0 < δ / (n + 1 : ℝ) := by positivity
    obtain ⟨qn, hcs, hle, hcont, _⟩ := hq0_int.exists_hasCompactSupport_integral_sub_le hε
    exact ⟨qn, hcs, hcont, by simpa [Real.norm_eq_abs, norm_sub_rev] using hle⟩
  choose qn hqn_cs hqn_cont hqn_err using happrox
  let gn : ℕ → ℝ → ℝ := fun n s => g a + ∫ τ in a..s, qn n τ
  -- Uniform bound `|gn n s - g s| ≤ δ / (n + 1)` on `Icc a t`
  have hgn_dist : ∀ n : ℕ, ∀ s ∈ Icc a t, |gn n s - g s| ≤ δ / (n + 1 : ℝ) := by
    intro n s hs
    rw [hg s hs]
    dsimp [gn]
    have hsub : (g a + ∫ τ in a..s, qn n τ) - (g a + ∫ τ in a..s, q τ) =
        ∫ τ in a..s, (qn n τ - q τ) := by
      have hs_u : s ∈ uIcc a t := by rwa [uIcc_of_le hat]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hqn_cont n).intervalIntegrable _ _) (hq.mono_set (uIcc_subset_uIcc_left hs_u))]
    rw [hsub, intervalIntegral.integral_of_le hs.1]
    have hq_int_n : Integrable (qn n) volume := (hqn_cont n).integrable_of_hasCompactSupport (hqn_cs n)
    have hdiff_int : Integrable (fun τ => ‖q0 τ - qn n τ‖) volume := (hq0_int.sub hq_int_n).norm
    have heq_Ioc : ∀ τ ∈ Ioc a s, qn n τ - q τ = -(q0 τ - qn n τ) := by
      intro τ hτ
      have hmem : τ ∈ Icc a t := ⟨le_of_lt hτ.1, le_trans hτ.2 hs.2⟩
      simp [q0, hmem]
    calc |∫ τ in Ioc a s, (qn n τ - q τ)|
        = ‖∫ τ in Ioc a s, (qn n τ - q τ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in Ioc a s, ‖qn n τ - q τ‖ := norm_integral_le_integral_norm _
      _ = ∫ τ in Ioc a s, ‖q0 τ - qn n τ‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
          rw [heq_Ioc τ hτ, norm_neg]
      _ ≤ ∫ τ : ℝ, ‖q0 τ - qn n τ‖ :=
          setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ δ / (n + 1 : ℝ) := hqn_err n
  -- `gn n s ∈ Icc (c/2) (B + c/2)` for all `n` and `s ∈ Icc a t`
  have hgn_mem : ∀ n : ℕ, ∀ s ∈ Icc a t, gn n s ∈ Icc (c / 2) (B + c / 2) := by
    intro n s hs
    have hd := hgn_dist n s hs
    have hδ_le : δ / (n + 1 : ℝ) ≤ c / 2 := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
      calc δ / (n + 1 : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left (le_of_lt hδ) zero_lt_one h1
        _ = δ := div_one _
        _ ≤ c / 2 := min_le_left _ _
    have hdist : |gn n s - g s| ≤ c / 2 := le_trans hd hδ_le
    rw [abs_le] at hdist
    have hgs := hgb s hs
    exact ⟨by linarith, by linarith⟩
  -- FTC for `Ψ ∘ gn n` on `[a, t]`
  have hftc : ∀ n : ℕ, Ψ (gn n t) - Ψ (gn n a) = ∫ s in a..t, Ψ' (gn n s) * qn n s := by
    intro n
    have hgn_cont : Continuous (gn n) := by
      refine continuous_const.add ?_
      exact intervalIntegral.continuous_primitive (fun x y => (hqn_cont n).intervalIntegrable x y) a
    have hderiv : ∀ s ∈ uIcc a t, HasDerivAt (fun τ => Ψ (gn n τ)) (Ψ' (gn n s) * qn n s) s := by
      intro s hs
      rw [uIcc_of_le hat] at hs
      have h1 : HasDerivAt (gn n) (qn n s) s := by
        have hi := intervalIntegral.integral_hasDerivAt_right
          ((hqn_cont n).intervalIntegrable a s)
          ((hqn_cont n).stronglyMeasurableAtFilter volume (𝓝 s))
          (hqn_cont n).continuousAt
        simpa [gn] using hi.const_add (g a)
      exact (hΨ (gn n s) (hgn_mem n s hs)).comp s h1
    have hint : IntervalIntegrable (fun s => Ψ' (gn n s) * qn n s) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hat]
      exact (hΨ'_cont.comp hgn_cont.continuousOn (fun s hs => hgn_mem n s hs)).mul
        (hqn_cont n).continuousOn
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  -- Compactness of `K = Icc (c/2) (B + c/2)` gives bound `M'` and uniform continuity of `Ψ'`
  let K : Set ℝ := Icc (c / 2) (B + c / 2)
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨c, by linarith, by linarith⟩
  obtain ⟨M', hM'⟩ := hK_comp.exists_bound_of_continuousOn hΨ'_cont
  have hM'0 : 0 ≤ max M' 0 := le_max_right _ _
  have hΨ'_uc : UniformContinuousOn Ψ' K := hK_comp.uniformContinuousOn_of_continuous hΨ'_cont
  -- Limit of LHS: `Ψ (gn n t) - Ψ (gn n a) → Ψ (g t) - Ψ (g a)`
  have hlhs : Tendsto (fun n => Ψ (gn n t) - Ψ (gn n a)) atTop (nhds (Ψ (g t) - Ψ (g a))) := by
    have hgna : ∀ n, gn n a = g a := fun n => by simp [gn]
    simp_rw [hgna]
    have hgt : Tendsto (fun n => gn n t) atTop (nhds (g t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (δ / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 : δ / (n + 1 : ℝ) < ε := by
        have hpos : (0 : ℝ) < n + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have hN' : δ / ε < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have := (div_lt_iff₀ hε).mp hN'
        linarith
      exact lt_of_le_of_lt (hgn_dist n t ⟨hat, le_rfl⟩) h1
    have hΨ_cont : ContinuousAt Ψ (g t) :=
      (hΨ (g t) ⟨by linarith [(hgb t ⟨hat, le_rfl⟩).1], by linarith [(hgb t ⟨hat, le_rfl⟩).2]⟩).continuousAt
    exact (hΨ_cont.tendsto.comp hgt).sub tendsto_const_nhds
  -- Limit of RHS: `∫ s in a..t, Ψ' (gn n s) * qn n s → ∫ s in a..t, Ψ' (g s) * q s`
  have hrhs : Tendsto (fun n => ∫ s in a..t, Ψ' (gn n s) * qn n s) atTop
      (nhds (∫ s in a..t, Ψ' (g s) * q s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hq_norm_int : IntegrableOn (fun s => ‖q s‖) (Ioc a t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hq).norm
    let Qnorm : ℝ := ∫ s in Ioc a t, ‖q s‖
    have hQnorm0 : 0 ≤ Qnorm := setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
    -- Uniform continuity of `Ψ'` on `K`
    have hε1 : 0 < ε / (2 * (Qnorm + 1)) := by positivity
    rw [Metric.uniformContinuousOn_iff] at hΨ'_uc
    obtain ⟨η, hη, hΨ'_η⟩ := hΨ'_uc (ε / (2 * (Qnorm + 1))) hε1
    obtain ⟨N1, hN1⟩ := exists_nat_gt (δ / η)
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((max M' 0 + 1) * δ / (ε / 2))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hdist_lt_η : δ / (n + 1 : ℝ) < η := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : δ / η < (n + 1 : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast Nat.le_succ_of_le hn1)
      linarith [(div_lt_iff₀ hη).mp h1]
    have herr_lt : (max M' 0) * (δ / (n + 1 : ℝ)) < ε / 2 := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have h1 : (max M' 0 + 1) * δ / (ε / 2) < (n + 1 : ℝ) :=
        lt_of_lt_of_le hN2 (by exact_mod_cast Nat.le_succ_of_le hn2)
      have h2 := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h1
      have h3 : (max M' 0) * δ < (ε / 2) * (n + 1 : ℝ) := by nlinarith
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      linarith
    have hg_cont_Icc : ContinuousOn g (Icc a t) := by
      have hq_on : IntegrableOn q (uIcc a t) volume := by
        rw [uIcc_of_le hat]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hq
      have hc : ContinuousOn (fun s => g a + ∫ τ in a..s, q τ) (uIcc a t) :=
        continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hq_on)
      rw [uIcc_of_le hat] at hc
      exact hc.congr (fun s hs => hg s hs)
    have hgn_cont : Continuous (gn n) :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun x y => (hqn_cont n).intervalIntegrable x y) a)
    have hint1 : IntegrableOn (fun s => Ψ' (gn n s) * qn n s) (Ioc a t) volume :=
      ((hΨ'_cont.comp hgn_cont.continuousOn (fun s hs => hgn_mem n s hs)).mul
        (hqn_cont n).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s => Ψ' (g s) * q s) (Ioc a t) volume := by
      have hPsi_meas : AEStronglyMeasurable (fun s => Ψ' (g s)) (volume.restrict (Ioc a t)) :=
        ((hΨ'_cont.comp hg_cont_Icc (fun s hs => ⟨by linarith [(hgb s hs).1], by linarith [(hgb s hs).2]⟩)).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hq_int_Ioc : IntegrableOn q (Ioc a t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hq
      refine (hq_int_Ioc.norm.const_mul (max M' 0)).mono' (hPsi_meas.mul hq_int_Ioc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc a t := Ioc_subset_Icc_self hs
      have hgs_mem : g s ∈ K := ⟨by linarith [(hgb s hs').1], by linarith [(hgb s hs').2]⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hM' (g s) hgs_mem) (le_max_left _ _)) (norm_nonneg _)
    rw [Real.dist_eq, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat,
      ← integral_sub hint1 hint2]
    have hq_int_n : Integrable (qn n) volume := (hqn_cont n).integrable_of_hasCompactSupport (hqn_cs n)
    have hdiff_int : Integrable (fun τ => ‖q0 τ - qn n τ‖) volume := (hq0_int.sub hq_int_n).norm
    have hdom_int : IntegrableOn (fun s => max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖)
        (Ioc a t) volume :=
      (hdiff_int.integrableOn.const_mul _).add (hq_norm_int.const_mul _)
    have hpt : ∀ s ∈ Ioc a t,
        ‖Ψ' (gn n s) * qn n s - Ψ' (g s) * q s‖ ≤
          max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖ := by
      intro s hs
      have hs' : s ∈ Icc a t := Ioc_subset_Icc_self hs
      have hgs_mem : g s ∈ K := ⟨by linarith [(hgb s hs').1], by linarith [(hgb s hs').2]⟩
      have hgns_mem : gn n s ∈ K := hgn_mem n s hs'
      have hdecomp : Ψ' (gn n s) * qn n s - Ψ' (g s) * q s =
          Ψ' (gn n s) * (qn n s - q s) + (Ψ' (gn n s) - Ψ' (g s)) * q s := by ring
      rw [hdecomp]
      have h1 : ‖Ψ' (gn n s)‖ ≤ max M' 0 := le_trans (hM' _ hgns_mem) (le_max_left _ _)
      have h2 : ‖qn n s - q s‖ = ‖q0 s - qn n s‖ := by
        simp only [q0, Set.indicator_of_mem hs', norm_sub_rev]
      have h3 : ‖Ψ' (gn n s) - Ψ' (g s)‖ ≤ ε / (2 * (Qnorm + 1)) := by
        rw [← dist_eq_norm]
        refine le_of_lt (hΨ'_η (gn n s) hgns_mem (g s) hgs_mem ?_)
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hgn_dist n s hs') hdist_lt_η
      calc ‖Ψ' (gn n s) * (qn n s - q s) + (Ψ' (gn n s) - Ψ' (g s)) * q s‖
          ≤ ‖Ψ' (gn n s) * (qn n s - q s)‖ + ‖(Ψ' (gn n s) - Ψ' (g s)) * q s‖ := norm_add_le _ _
        _ = ‖Ψ' (gn n s)‖ * ‖qn n s - q s‖ + ‖Ψ' (gn n s) - Ψ' (g s)‖ * ‖q s‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖ := by
            rw [h2]; gcongr
    calc |∫ s in Ioc a t, (Ψ' (gn n s) * qn n s - Ψ' (g s) * q s)|
        = ‖∫ s in Ioc a t, (Ψ' (gn n s) * qn n s - Ψ' (g s) * q s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Ioc a t, ‖Ψ' (gn n s) * qn n s - Ψ' (g s) * q s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc a t, (max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖) :=
          setIntegral_mono_on (hint1.sub hint2).norm hdom_int measurableSet_Ioc hpt
      _ = max M' 0 * (∫ s in Ioc a t, ‖q0 s - qn n s‖) + (ε / (2 * (Qnorm + 1))) * Qnorm := by
          rw [integral_add (hdiff_int.integrableOn.const_mul _) (hq_norm_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ max M' 0 * (∫ s : ℝ, ‖q0 s - qn n s‖) + (ε / (2 * (Qnorm + 1))) * Qnorm := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ => norm_nonneg _)) hM'0)
            le_rfl
      _ ≤ max M' 0 * (δ / (n + 1 : ℝ)) + (ε / (2 * (Qnorm + 1))) * Qnorm := by
          gcongr; exact hqn_err n
      _ < ε / 2 + ε / 2 := by
          have h2 : (ε / (2 * (Qnorm + 1))) * Qnorm < ε / 2 := by
            have hQ1 : 0 < Qnorm + 1 := by linarith
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith
          linarith
      _ = ε := by ring
  have heq : ∀ n, Ψ (gn n t) - Ψ (gn n a) = ∫ s in a..t, Ψ' (gn n s) * qn n s := hftc
  exact tendsto_nhds_unique (hlhs.congr heq) hrhs

/-! ### 3. Galilean shift -/

lemma ang_add_le_mul (v u : Vec3) :
    ang (v + u) ≤ Real.sqrt (2 + 2 * ‖u‖ ^ 2) * ang v := by
  have h1 : 1 + ‖v + u‖ ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
    have htri : ‖v + u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have := norm_add_le v u
      nlinarith [norm_nonneg v, norm_nonneg u, norm_nonneg (v + u), sq_nonneg (‖v‖ - ‖u‖)]
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖u‖]
  unfold ang angR
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h1

/-! ### 4. Symmetrization of Bochner collision integrals & H-theorem (`lem:H`) -/

/-- Nonnegativity of the relative-entropy integrand `y log(y / m) - y + m ≥ 0` for `y ≥ 0, m > 0`. -/
lemma relEntropy_integrand_nonneg {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) :
    0 ≤ y * Real.log (y / m) - y + m := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [le_of_lt hm]
  · have h := Real.log_le_sub_one_of_pos (div_pos hm hypos)
    have hlog : Real.log (m / y) = -Real.log (y / m) := by
      rw [Real.log_div (ne_of_gt hm) (ne_of_gt hypos),
        Real.log_div (ne_of_gt hypos) (ne_of_gt hm)]
      ring
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hypos)
    have hdiv : y * (m / y - 1) = m - y := by field_simp
    linarith

/-- Lower semicontinuity of `dissipTerm` on `[0, ∞)²` along strictly positive sequences. -/
lemma dissipTerm_lsc {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    {yn zn : ℕ → ℝ} (hyn : ∀ n, 0 < yn n) (hzn : ∀ n, 0 < zn n)
    (hy_lim : Tendsto yn atTop (nhds y)) (hz_lim : Tendsto zn atTop (nhds z)) :
    dissipTerm y z ≤ liminf (fun n => dissipTerm (yn n) (zn n)) atTop := by
  have hd_pos : ∀ n, dissipTerm (yn n) (zn n) =
      ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) := by
    intro n
    unfold dissipTerm
    rw [ite_eq_right (by intro h; linarith [hyn n, h.1]),
      ite_eq_right (by intro h; rcases h with h | h <;> linarith [hyn n, hzn n])]
  simp_rw [hd_pos]
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rcases eq_or_lt_of_le hz with rfl | hzpos
    · simp [dissipTerm]
    · -- `y = 0, z > 0`: `dissipTerm 0 z = ⊤` and `(yn - zn) * log(yn / zn) → +∞`
      have htop : dissipTerm 0 z = ⊤ := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.2]), ite_eq_left (Or.inl le_rfl)]
      rw [htop, top_le_iff]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hratio : Tendsto (fun n => yn n / zn n) atTop (nhdsWithin 0 (Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [Pi.div_def] using hy_lim.div hz_lim (ne_of_gt hzpos),
            Eventually.of_forall fun n => div_pos (hyn n) (hzn n)⟩
        have hlog : Tendsto (fun n => Real.log (yn n / zn n)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hratio
        have hdiff : ∀ᶠ n in atTop, zn n - yn n ≥ z / 2 := by
          have hsub : Tendsto (fun n => zn n - yn n) atTop (nhds z) := by
            simpa using hz_lim.sub hy_lim
          exact hsub.eventually (Ici_mem_nhds (by linarith))
        have hlog_big : ∀ᶠ n in atTop, Real.log (yn n / zn n) ≤ -(2 * ((M : ℝ) + 1) / z) :=
          hlog.eventually (eventually_le_atBot _)
        filter_upwards [hdiff, hlog_big] with n h1 h2
        have hprod : (M : ℝ) + 1 ≤ (yn n - zn n) * Real.log (yn n / zn n) := by
          have hneg_log : 2 * ((M : ℝ) + 1) / z ≤ -Real.log (yn n / zn n) := by linarith
          have hmul : (z / 2) * (2 * ((M : ℝ) + 1) / z) ≤ (zn n - yn n) * (-Real.log (yn n / zn n)) := by
            exact mul_le_mul h1 hneg_log (by positivity) (by linarith)
          have hsimp : (z / 2) * (2 * ((M : ℝ) + 1) / z) = (M : ℝ) + 1 := by field_simp
          nlinarith
        calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
          _ < ENNReal.ofReal ((M : ℝ) + 1) :=
              ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
          _ ≤ ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) :=
              ENNReal.ofReal_le_ofReal hprod
      exact htend.liminf_eq
  · rcases eq_or_lt_of_le hz with rfl | hzpos
    · -- `y > 0, z = 0`: symmetric!
      have htop : dissipTerm y 0 = ⊤ := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.1]), ite_eq_left (Or.inr le_rfl)]
      rw [htop, top_le_iff]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hinv : Tendsto (fun n => zn n / yn n) atTop (nhdsWithin 0 (Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [Pi.div_def] using hz_lim.div hy_lim (ne_of_gt hypos),
            Eventually.of_forall fun n => div_pos (hzn n) (hyn n)⟩
        have hlog_neg : Tendsto (fun n => Real.log (zn n / yn n)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hinv
        have hdiff : ∀ᶠ n in atTop, yn n - zn n ≥ y / 2 := by
          have hsub : Tendsto (fun n => yn n - zn n) atTop (nhds y) := by
            simpa using hy_lim.sub hz_lim
          exact hsub.eventually (Ici_mem_nhds (by linarith))
        have hlog_big : ∀ᶠ n in atTop, Real.log (zn n / yn n) ≤ -(2 * ((M : ℝ) + 1) / y) :=
          hlog_neg.eventually (eventually_le_atBot _)
        filter_upwards [hdiff, hlog_big] with n h1 h2
        have hlog_eq : Real.log (yn n / zn n) = -Real.log (zn n / yn n) := by
          rw [Real.log_div (ne_of_gt (hyn n)) (ne_of_gt (hzn n)),
            Real.log_div (ne_of_gt (hzn n)) (ne_of_gt (hyn n))]
          ring
        have hprod : (M : ℝ) + 1 ≤ (yn n - zn n) * Real.log (yn n / zn n) := by
          rw [hlog_eq]
          have hneg_log : 2 * ((M : ℝ) + 1) / y ≤ -Real.log (zn n / yn n) := by linarith
          have hmul : (y / 2) * (2 * ((M : ℝ) + 1) / y) ≤ (yn n - zn n) * (-Real.log (zn n / yn n)) :=
            mul_le_mul h1 hneg_log (by positivity) (by linarith)
          have hsimp : (y / 2) * (2 * ((M : ℝ) + 1) / y) = (M : ℝ) + 1 := by field_simp
          linarith
        calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
          _ < ENNReal.ofReal ((M : ℝ) + 1) :=
              ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
          _ ≤ ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) :=
              ENNReal.ofReal_le_ofReal hprod
      exact htend.liminf_eq
    · -- `y > 0, z > 0`: continuous limit
      have hd : dissipTerm y z = ENNReal.ofReal ((y - z) * Real.log (y / z)) := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.1]),
          ite_eq_right (by intro h; rcases h with h | h <;> linarith)]
      rw [hd]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds (ENNReal.ofReal ((y - z) * Real.log (y / z)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact (hy_lim.sub hz_lim).mul
          ((Real.continuousAt_log (ne_of_gt (div_pos hypos hzpos))).tendsto.comp
            (hy_lim.div hz_lim (ne_of_gt hzpos)))
      rw [htend.liminf_eq]

/-- Product measure `dv dw dσ` on `(ℝ³ × ℝ³) × 𝕊²`. -/
noncomputable abbrev collMeasure : Measure ((Vec3 × Vec3) × Sphere2) :=
  ((volume : Measure Vec3).prod volume).prod sphereProb

/-- Bochner-integral velocity-exchange symmetry on `collMeasure`. -/
lemma collision_exchange_integral
    (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (hH_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H p.1.1 p.1.2 p.2.1 p.2.2))
    (hH_int : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure) :
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) ∂collMeasure) =
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 ∂collMeasure) := by
  -- Helper for nonnegative `G`: `∫ ‖v-w‖ G v w v' w' = ∫ ‖v-w‖ G v' w' v w`
  have hnonneg : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∀ v w v' w', 0 ≤ G v w v' w') →
      (∫ p : (Vec3 × Vec3) × Sphere2,
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) ∂collMeasure) =
      (∫ p : (Vec3 × Vec3) × Sphere2,
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 ∂collMeasure) := by
    intro G hG_meas hG_nn
    have hm1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    have hm2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1), (p.1.1, p.1.2))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))
        hm1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))
        hm2.aestronglyMeasurable]
    congr 1
    unfold collMeasure
    have hm1' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
          G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1))) :=
      ENNReal.measurable_ofReal.comp hm1
    have hm2' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
          G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2)) :=
      ENNReal.measurable_ofReal.comp hm2
    rw [lintegral_prod _ hm1'.aemeasurable, lintegral_prod _ hm2'.aemeasurable,
      lintegral_prod _ hm1'.lintegral_prod_right'.aemeasurable,
      lintegral_prod _ hm2'.lintegral_prod_right'.aemeasurable]
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    exact collision_exchange_lintegral (fun v w v' w' => ENNReal.ofReal (G v w v' w'))
      (ENNReal.measurable_ofReal.comp hG_meas)
  -- Split `H = H_+ - H_-`
  let Hp : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => max (H v w v' w') 0
  let Hm : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => max (-H v w v' w') 0
  have hHp_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Hp p.1.1 p.1.2 p.2.1 p.2.2) :=
    hH_meas.max measurable_const
  have hHm_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Hm p.1.1 p.1.2 p.2.1 p.2.2) :=
    hH_meas.neg.max measurable_const
  have hsplit : ∀ v w v' w', H v w v' w' = Hp v w v' w' - Hm v w v' w' := fun v w v' w' => by
    dsimp [Hp, Hm]; rcases le_total (H v w v' w') 0 with h | h <;> simp [h]
  have hHp_int1 : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * Hp p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
      unfold vPost wPost; fun_prop
    refine hH_int.norm.mono' (h1.mul (hHp_meas.comp h2)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)), norm_mul,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)
  have hHm_int1 : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * Hm p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
      unfold vPost wPost; fun_prop
    refine hH_int.norm.mono' (h1.mul (hHm_meas.comp h2)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)), norm_mul,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (norm_nonneg _)
  -- Integrability of the swapped `Hp` and `Hm` follows from `collision_exchange_lintegral`!
  have hswap_int : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∀ v w v' w', 0 ≤ G v w v' w') →
      Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure →
      Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) collMeasure := by
    intro G hG_meas hG_nn hG_int
    have hm1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    have hm2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1), (p.1.1, p.1.2))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    refine ⟨hm2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))]
    have hfin := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))).mp hG_int.hasFiniteIntegral
    have heq : (∫⁻ p : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) ∂collMeasure) =
      (∫⁻ p : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) ∂collMeasure) := by
      unfold collMeasure
      have hm1' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
            G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1))) :=
        ENNReal.measurable_ofReal.comp hm1
      have hm2' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
            G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2)) :=
        ENNReal.measurable_ofReal.comp hm2
      rw [lintegral_prod _ hm2'.aemeasurable, lintegral_prod _ hm1'.aemeasurable,
        lintegral_prod _ hm2'.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm1'.lintegral_prod_right'.aemeasurable]
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
      exact (collision_exchange_lintegral (fun v w v' w' => ENNReal.ofReal (G v w v' w'))
        (ENNReal.measurable_ofReal.comp hG_meas)).symm
    rwa [heq]
  have hHp_int2 := hswap_int Hp hHp_meas (fun _ _ _ _ => le_max_right _ _) hHp_int1
  have hHm_int2 := hswap_int Hm hHm_meas (fun _ _ _ _ => le_max_right _ _) hHm_int1
  have hrew1 : (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) =
      fun p => ‖p.1.1 - p.1.2‖ * Hp p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) -
        ‖p.1.1 - p.1.2‖ * Hm p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) := by
    ext p; rw [hsplit, mul_sub]
  have hrew2 : (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) =
      fun p => ‖p.1.1 - p.1.2‖ * Hp (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 -
        ‖p.1.1 - p.1.2‖ * Hm (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 := by
    ext p; rw [hsplit, mul_sub]
  rw [hrew1, hrew2, integral_sub hHp_int1 hHm_int1, integral_sub hHp_int2 hHm_int2,
    hnonneg Hp hHp_meas (fun _ _ _ _ => le_max_right _ _),
    hnonneg Hm hHm_meas (fun _ _ _ _ => le_max_right _ _)]

/-- Bochner-integral `v ↔ w` swap symmetry on `collMeasure`. -/
lemma collision_swap_vw_integral
    (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (_hH_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H p.1.1 p.1.2 p.2.1 p.2.2))
    (_hH_int : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure) :
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) ∂collMeasure) =
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H p.1.2 p.1.1 (wPost p.1.1 p.1.2 p.2.1) (vPost p.1.1 p.1.2 p.2.1) ∂collMeasure) := by
  have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
  have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
      sphereProb sphereProb := by
    refine ⟨hmp_area.measurable, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1; exact hmp_area.map_eq
    · exact hmp_area.measurable.aemeasurable
  let negSphere : Sphere2 ≃ᵐ Sphere2 :=
    { toFun := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
      invFun := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
      left_inv := fun σ => by ext i; simp
      right_inv := fun σ => by ext i; simp
      measurable_toFun := hmp_area.measurable
      measurable_invFun := hmp_area.measurable }
  let swapMap : ((Vec3 × Vec3) × Sphere2) ≃ᵐ ((Vec3 × Vec3) × Sphere2) :=
    MeasurableEquiv.prodComm.prodCongr negSphere
  have hmp : MeasurePreserving swapMap collMeasure collMeasure :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))).prod hmp_prob
  rw [← hmp.integral_comp']
  congr 1; ext p
  have hnorm : ‖p.1.2 - p.1.1‖ = ‖p.1.1 - p.1.2‖ := norm_sub_rev _ _
  have hv : vPost p.1.2 p.1.1 (-p.2.1) = wPost p.1.1 p.1.2 p.2.1 := by
    unfold vPost wPost; rw [hnorm, add_comm p.1.2 p.1.1, smul_neg, ← sub_eq_add_neg]
  have hw : wPost p.1.2 p.1.1 (-p.2.1) = vPost p.1.1 p.1.2 p.2.1 := by
    unfold vPost wPost; rw [hnorm, add_comm p.1.2 p.1.1, smul_neg, sub_neg_eq_add]
  change ‖p.1.2 - p.1.1‖ * H p.1.2 p.1.1 (vPost p.1.2 p.1.1 (-p.2.1)) (wPost p.1.2 p.1.1 (-p.2.1)) =
    ‖p.1.1 - p.1.2‖ * H p.1.2 p.1.1 (wPost p.1.1 p.1.2 p.2.1) (vPost p.1.1 p.1.2 p.2.1)
  rw [hnorm, hv, hw]

/-- Pointwise weighted bound for any global Maxwellian `maxwellian m0 u temp`. -/
lemma maxwellian_weighted_bound (p m0 temp : ℝ) (u : Vec3)
    (hp : 0 ≤ p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Vec3, ang v ^ p * maxwellian m0 u temp v ≤ K := by
  set n : ℕ := Nat.ceil (p / 2)
  have hpn : p ≤ 2 * (n : ℝ) := by have := Nat.le_ceil (p / 2); linarith
  let Cu : ℝ := Real.sqrt (2 + 2 * ‖u‖ ^ 2) ^ p
  have hCu : 0 < Cu := by positivity
  let K : ℝ := Cu * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
    (2 * temp) ^ n * (Nat.factorial n : ℝ) * Real.exp (1 / (2 * temp))
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun v => ?_⟩
  have hang_shift : ang v ^ p ≤ Cu * ang (v - u) ^ p := by
    have h := ang_add_le_mul (v - u) u
    simp only [sub_add_cancel] at h
    calc ang v ^ p ≤ (Real.sqrt (2 + 2 * ‖u‖ ^ 2) * ang (v - u)) ^ p :=
          Real.rpow_le_rpow (le_of_lt (ang_pos _)) h hp
      _ = Cu * ang (v - u) ^ p := Real.mul_rpow (by positivity) (le_of_lt (ang_pos _))
  have hang_pow : ang (v - u) ^ p ≤ (1 + ‖v - u‖ ^ 2) ^ n := by
    have hsq : ang (v - u) ^ (2 * (n : ℝ)) = (1 + ‖v - u‖ ^ 2) ^ n := by
      rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, ang_sq]
    calc ang (v - u) ^ p ≤ ang (v - u) ^ (2 * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang _) hpn
      _ = (1 + ‖v - u‖ ^ 2) ^ n := hsq
  have hexp : (1 + ‖v - u‖ ^ 2) ^ n ≤
      (2 * temp) ^ n * (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) := by
    have h0 := Real.pow_div_factorial_le_exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) (by positivity) n
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul : ((1 + ‖v - u‖ ^ 2) / (2 * temp)) ^ n ≤
        (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) :=
      (div_le_iff₀ hfac).mp h0 |>.trans_eq (mul_comm _ _)
    rw [div_pow] at hmul
    have h2 : (0 : ℝ) < (2 * temp) ^ n := by positivity
    have hmul2 := (div_le_iff₀ h2).mp hmul
    linarith [mul_comm ((Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp))) ((2 * temp) ^ n)]
  have hexp2 : Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) =
      Real.exp (1 / (2 * temp)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hMpos : 0 < maxwellian m0 u temp v := maxwellian_pos hm0 htemp u v
  unfold maxwellian
  have h1 : 0 ≤ m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := by positivity
  have h2 : 0 ≤ Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) := by positivity
  calc ang v ^ p * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp)))
      ≤ (Cu * (1 + ‖v - u‖ ^ 2) ^ n) *
          (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by
        gcongr
        exact le_trans hang_shift (mul_le_mul_of_nonneg_left hang_pow (le_of_lt hCu))
    _ ≤ (Cu * ((2 * temp) ^ n * (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)))) *
          (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by
        gcongr
    _ = Cu * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) * (2 * temp) ^ n * (Nat.factorial n : ℝ) *
          (Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by ring
    _ = K := by rw [hexp2]

lemma ang_vPost_sq_le (v w : Vec3) (σ : Sphere2) :
    ang (vPost v w σ.1) ^ 2 ≤ ang v ^ 2 * ang w ^ 2 := by
  rw [ang_sq, ang_sq, ang_sq]
  have h := norm_sq_vPost_add_wPost v w σ
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖wPost v w σ.1‖]

lemma norm_sub_le_two_ang_mul (v w : Vec3) :
    ‖v - w‖ ≤ 2 * ang v * ang w := by
  have h1 : ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
  have hv := norm_le_ang v
  have hw := norm_le_ang w
  have hv1 := one_le_ang v
  have hw1 := one_le_ang w
  nlinarith

/-- Uniform `collMeasure` integrability bound for bilinear hard-sphere collision integrands
`‖v - w‖ * |ψ v| * (g1 v' g2 w' + g1 v g2 w)` when `p > 6`, `‖g1‖_p ≤ M1`, `‖g2‖_p ≤ M2`,
and `|ψ v| ≤ Cψ * ang v ^ 2`. -/
lemma collision_quad_lintegral_le
    {p M1 M2 Cψ : ℝ} (hp : 6 < p) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hCψ : 0 ≤ Cψ)
    {g1 g2 ψ : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2) (hψ_meas : Measurable ψ)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hg1_bd : weightedSupENNVel p g1 ≤ ENNReal.ofReal M1)
    (hg2_bd : weightedSupENNVel p g2 ≤ ENNReal.ofReal M2)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * ang v ^ 2) :
    let Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
    (∫⁻ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) ∂collMeasure) ≤
      ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip ∧
    (∫⁻ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) ≤
      ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip := by
  intro Ip
  have hae1 : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g1 v ≤ M1 := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g1 v|))] with v hv
    have hle := le_trans hv hg1_bd
    have hnn : 0 ≤ ang v ^ p * |g1 v| := mul_nonneg (Real.rpow_nonneg (le_of_lt (ang_pos v)) _) (abs_nonneg _)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM1).mp hle
    rwa [abs_of_nonneg (hg1_nn v)] at hreal
  have hae2 : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g2 w ≤ M2 := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |g2 w|))] with w hw
    have hle := le_trans hw hg2_bd
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM2).mp hle
    rwa [abs_of_nonneg (hg2_nn w)] at hreal
  have hbound_dom : ∀ (Φ : Vec3 → Vec3 → Sphere2 → ℝ),
      Measurable (fun q : (Vec3 × Vec3) × Sphere2 => Φ q.1.1 q.1.2 q.2) →
      (∀ v w σ, 0 ≤ Φ v w σ ∧ Φ v w σ ≤ Cψ * ang v ^ 2 * ang w ^ 2) →
      (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2)) ∂collMeasure) ≤
        ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip := by
    intro Φ hΦ_meas hΦ_bd
    have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => g1 q.1.1 * g2 q.1.2) :=
        (hg1_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg2_meas.comp (measurable_snd.comp measurable_fst))
      exact ENNReal.measurable_ofReal.comp ((h1.mul hΦ_meas).mul h2)
    have hpt_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2)) ≤
          ENNReal.ofReal (2 * Cψ * M1 * M2) *
            (ENNReal.ofReal (ang q.1.1 ^ (-(p - 3))) * ENNReal.ofReal (ang q.1.2 ^ (-(p - 3)))) := by
      have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂(volume.prod volume),
          ang vw.1 ^ p * g1 vw.1 ≤ M1 ∧ ang vw.2 ^ p * g2 vw.2 ≤ M2 :=
        (Measure.quasiMeasurePreserving_fst.ae hae1).and (Measure.quasiMeasurePreserving_snd.ae hae2)
      have hcoll_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
          ang q.1.1 ^ p * g1 q.1.1 ≤ M1 ∧ ang q.1.2 ^ p * g2 q.1.2 ≤ M2 :=
        Measure.quasiMeasurePreserving_fst.ae hprod_ae
      filter_upwards [hcoll_ae] with q ⟨h1, h2⟩
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt (ang_pos _)) _),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hnorm := norm_sub_le_two_ang_mul q.1.1 q.1.2
      have hΦ := (hΦ_bd q.1.1 q.1.2 q.2).2
      have hpow_v : ang q.1.1 ^ (3 : ℝ) * g1 q.1.1 ≤ M1 * ang q.1.1 ^ (-(p - 3)) := by
        have heq : ang q.1.1 ^ (3 : ℝ) * g1 q.1.1 = ang q.1.1 ^ (-(p - 3)) * (ang q.1.1 ^ p * g1 q.1.1) := by
          rw [← mul_assoc, ← Real.rpow_add (ang_pos _)]; congr 2; ring
        rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
      have hpow_w : ang q.1.2 ^ (3 : ℝ) * g2 q.1.2 ≤ M2 * ang q.1.2 ^ (-(p - 3)) := by
        have heq : ang q.1.2 ^ (3 : ℝ) * g2 q.1.2 = ang q.1.2 ^ (-(p - 3)) * (ang q.1.2 ^ p * g2 q.1.2) := by
          rw [← mul_assoc, ← Real.rpow_add (ang_pos _)]; congr 2; ring
        rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
      have h3v : ang q.1.1 * ang q.1.1 ^ 2 = ang q.1.1 ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have h3w : ang q.1.2 * ang q.1.2 ^ 2 = ang q.1.2 ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hav : 0 ≤ ang q.1.1 := le_of_lt (ang_pos _)
      have haw : 0 ≤ ang q.1.2 := le_of_lt (ang_pos _)
      have hrpv : 0 ≤ ang q.1.1 ^ (-(p - 3)) := Real.rpow_nonneg hav _
      calc ‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2)
          ≤ (2 * ang q.1.1 * ang q.1.2) * (Cψ * ang q.1.1 ^ 2 * ang q.1.2 ^ 2) *
              (g1 q.1.1 * g2 q.1.2) := by
            have hΦnn := (hΦ_bd q.1.1 q.1.2 q.2).1
            have hgnn : 0 ≤ g1 q.1.1 * g2 q.1.2 := mul_nonneg (hg1_nn _) (hg2_nn _)
            gcongr
        _ = 2 * Cψ * ((ang q.1.1 * ang q.1.1 ^ 2) * g1 q.1.1) *
              ((ang q.1.2 * ang q.1.2 ^ 2) * g2 q.1.2) := by ring
        _ = 2 * Cψ * (ang q.1.1 ^ (3 : ℝ) * g1 q.1.1) * (ang q.1.2 ^ (3 : ℝ) * g2 q.1.2) := by
            rw [h3v, h3w]
        _ ≤ 2 * Cψ * (M1 * ang q.1.1 ^ (-(p - 3))) * (M2 * ang q.1.2 ^ (-(p - 3))) := by
            have hnn1 : 0 ≤ ang q.1.1 ^ (3 : ℝ) * g1 q.1.1 :=
              mul_nonneg (Real.rpow_nonneg hav _) (hg1_nn _)
            have hnn2 : 0 ≤ ang q.1.2 ^ (3 : ℝ) * g2 q.1.2 :=
              mul_nonneg (Real.rpow_nonneg haw _) (hg2_nn _)
            gcongr
        _ = 2 * Cψ * M1 * M2 * (ang q.1.1 ^ (-(p - 3)) * ang q.1.2 ^ (-(p - 3))) := by ring
    refine (lintegral_mono_ae hpt_ae).trans_eq ?_
    unfold collMeasure
    have hmeas_rhs : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (2 * Cψ * M1 * M2) *
          (ENNReal.ofReal (ang q.1.1 ^ (-(p - 3))) * ENNReal.ofReal (ang q.1.2 ^ (-(p - 3))))) := by
      unfold ang angR; fun_prop
    rw [lintegral_prod _ hmeas_rhs.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hmeas_vw : Measurable (fun vw : Vec3 × Vec3 =>
        ENNReal.ofReal (2 * Cψ * M1 * M2) *
          (ENNReal.ofReal (ang vw.1 ^ (-(p - 3))) * ENNReal.ofReal (ang vw.2 ^ (-(p - 3))))) := by
      unfold ang angR; fun_prop
    rw [lintegral_prod _ hmeas_vw.aemeasurable]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_mul_const' _ _ (lintegral_ang_rpow_neg_lt_top (by linarith)).ne, ← mul_assoc]
  constructor
  · exact hbound_dom (fun v _ _ => |ψ v|)
      (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))
      (fun v w _ => ⟨abs_nonneg _, by
        have h1 : 1 ≤ ang w ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖w‖]
        exact le_trans (hψ_bd v) (le_mul_of_one_le_right (mul_nonneg hCψ (sq_nonneg _)) h1)⟩)
  · -- Exchange `(v, w) ↔ (v', w')` via `collision_exchange_lintegral`, then apply `hbound_dom`!
    have hm_gain : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1)))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * |ψ q.1.1|) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1)) :=
        (hg1_meas.comp (by unfold vPost; fun_prop)).mul (hg2_meas.comp (by unfold wPost; fun_prop))
      exact ENNReal.measurable_ofReal.comp (h1.mul h2)
    have hm_exch : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| * (g1 q.1.1 * g2 q.1.2))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)|) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          (continuous_abs.measurable.comp (hψ_meas.comp (by unfold vPost; fun_prop)))
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => g1 q.1.1 * g2 q.1.2) :=
        (hg1_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg2_meas.comp (measurable_snd.comp measurable_fst))
      exact ENNReal.measurable_ofReal.comp (h1.mul h2)
    have hexch_eq :
        (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) =
        (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
            (g1 q.1.1 * g2 q.1.2)) ∂collMeasure) := by
      unfold collMeasure
      rw [lintegral_prod _ hm_gain.aemeasurable, lintegral_prod _ hm_exch.aemeasurable,
        lintegral_prod _ hm_gain.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm_exch.lintegral_prod_right'.aemeasurable]
      simp_rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
      exact collision_exchange_lintegral
        (fun v _ v' w' => ENNReal.ofReal (|ψ v| * (g1 v' * g2 w')))
        (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
            ((hg1_meas.comp (measurable_fst.comp measurable_snd)).mul
              (hg2_meas.comp (measurable_snd.comp measurable_snd)))))
    rw [hexch_eq]
    exact hbound_dom (fun v w σ => |ψ (vPost v w σ.1)|)
      (continuous_abs.measurable.comp (hψ_meas.comp (by unfold vPost; fun_prop)))
      (fun v w σ => ⟨abs_nonneg _, by
        calc |ψ (vPost v w σ.1)| ≤ Cψ * ang (vPost v w σ.1) ^ 2 := hψ_bd _
          _ ≤ Cψ * (ang v ^ 2 * ang w ^ 2) := mul_le_mul_of_nonneg_left (ang_vPost_sq_le v w σ) hCψ
          _ = Cψ * ang v ^ 2 * ang w ^ 2 := by ring⟩)

/-- Four-way symmetrization identity for `∫ v, ψ v * Q g v` when `p > 6`, `‖g‖_p ≤ M`, and
`|ψ v| ≤ Cψ * ang v ^ 2`. -/
lemma integral_mul_Q_eq_quarter
    {p M Cψ : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hCψ : 0 ≤ Cψ)
    {g ψ : Vec3 → ℝ}
    (hg_meas : Measurable g) (hψ_meas : Measurable ψ)
    (hg_nn : ∀ v, 0 ≤ g v)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * ang v ^ 2) :
    Integrable (fun v : Vec3 => ψ v * Q g v) volume ∧
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2)) collMeasure ∧
    (∫ v : Vec3, ψ v * Q g v) =
      (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Sphere2,
        ‖q.1.1 - q.1.2‖ *
          (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2)
        ∂collMeasure := by
  have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  obtain ⟨hloss_lt, hgain_lt⟩ := collision_quad_lintegral_le hp hM hM hCψ
    hg_meas hg_meas hψ_meas hg_nn hg_nn hg_bd hg_bd hψ_bd
  have hfin_rhs : ENNReal.ofReal (2 * Cψ * M * M) *
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
  have hm_loss : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2)) := by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
    exact (h1.mul (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
      ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hg_meas.comp (measurable_snd.comp measurable_fst)))
  have hm_gain : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) := by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
    exact (h1.mul (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
      ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop)))
  have hint_loss : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2)) collMeasure := by
    refine ⟨hm_loss.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal ‖‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2)‖ =
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g q.1.1 * g q.1.2)) := by
      intro q
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))]
    simp_rw [heq]
    exact lt_of_le_of_lt hloss_lt hfin_rhs
  have hint_gain : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) collMeasure := by
    refine ⟨hm_gain.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal ‖‖q.1.1 - q.1.2‖ * ψ q.1.1 *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))‖ =
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) := by
      intro q
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))]
    simp_rw [heq]
    exact lt_of_le_of_lt hgain_lt hfin_rhs
  -- Relate `∫ v, ψ v * Qplus g g v` and `∫ v, ψ v * (g v * nu g v)` to `collMeasure` integrals
  have hgain_fub : Integrable (fun v : Vec3 => ψ v * Qplus g g v) volume ∧
      (∫ v : Vec3, ψ v * Qplus g g v) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * ψ q.1.1 *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure := by
    have h1 := hint_gain.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
        ‖v - w‖ * ψ v * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) =
        fun v => ψ v * Qplus g g v := by
      ext v
      unfold Qplus
      rw [← integral_const_mul]
      congr 1; ext w
      rw [← integral_const_mul]
      congr 1; ext σ; ring
    rw [hrew] at h2
    refine ⟨h2, ?_⟩
    rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_gain]
  have hloss_fub : Integrable (fun v : Vec3 => ψ v * (g v * nu g v)) volume ∧
      (∫ v : Vec3, ψ v * (g v * nu g v)) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2) ∂collMeasure := by
    have h1 := hint_loss.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
        ‖v - w‖ * ψ v * (g v * g w) ∂sphereProb) =
        fun v => ψ v * (g v * nu g v) := by
      ext v
      unfold nu
      simp only [integral_const, probReal_univ, one_smul]
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1; ext w; ring
    rw [hrew] at h2
    refine ⟨h2, ?_⟩
    rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_loss]
  have hQ_eq : (fun v : Vec3 => ψ v * Q g v) =
      fun v => ψ v * Qplus g g v - ψ v * (g v * nu g v) := by
    ext v; unfold Q; ring
  have hQ_int : Integrable (fun v : Vec3 => ψ v * Q g v) volume := by
    rw [hQ_eq]; exact hgain_fub.1.sub hloss_fub.1
  refine ⟨hQ_int, ?_⟩
  -- Let `I = ∫ ‖v - w‖ * ψ v * (g v' g w' - g v g w)` and symmetrize 4 ways
  let diff : (Vec3 × Vec3) × Sphere2 → ℝ := fun q =>
    g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2
  have hI_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q)) collMeasure := by
    have hrew : (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q)) =
        fun q => ‖q.1.1 - q.1.2‖ * ψ q.1.1 *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) -
          ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2) := by
      ext q; dsimp [diff]; ring
    rw [hrew]; exact hint_gain.sub hint_loss
  have hI_eq : (∫ v : Vec3, ψ v * Q g v) =
      ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure := by
    rw [hQ_eq, integral_sub hgain_fub.1 hloss_fub.1, hgain_fub.2, hloss_fub.2,
      ← integral_sub hint_gain hint_loss]
    congr 1; ext q; dsimp [diff]; ring
  let H1 : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => ψ v * (g v' * g w' - g v * g w)
  have hH1_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H1 p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hψ_meas.comp (measurable_fst.comp measurable_fst)).mul
      (((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hg_meas.comp (measurable_snd.comp measurable_snd))).sub
        ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg_meas.comp (measurable_snd.comp measurable_fst))))
  -- 4 equal integrals!
  have h_w : (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q) ∂collMeasure := by
    have h := collision_swap_vw_integral H1 hH1_meas hI_int
    refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp [H1, diff]; ring
  have h_vp : (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure := by
    have h := collision_exchange_integral H1 hH1_meas hI_int
    refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp [H1, diff]; ring
  -- Also need integrability of the 3 swapped versions to add them with `integral_add`!
  have hI_w_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q)) collMeasure := by
    have hrew : (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q)) =
        fun q => ‖q.1.1 - q.1.2‖ * H1 q.1.2 q.1.1 (wPost q.1.1 q.1.2 q.2.1) (vPost q.1.1 q.1.2 q.2.1) := by
      ext q; dsimp [H1, diff]; ring
    rw [hrew]
    -- Use `hI_int` composed with `swapMap` (measure preserving!)
    have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
    have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
        sphereProb sphereProb := by
      refine ⟨hmp_area.measurable, ?_⟩
      unfold sphereProb; rw [Measure.map_smul]; · congr 1; exact hmp_area.map_eq
      · exact hmp_area.measurable.aemeasurable
    let negS : Sphere2 ≃ᵐ Sphere2 :=
      ⟨⟨fun σ => ⟨-σ.1, by simp [Sphere2]⟩, fun σ => ⟨-σ.1, by simp [Sphere2]⟩,
        fun σ => by ext i; simp, fun σ => by ext i; simp⟩, hmp_area.measurable, hmp_area.measurable⟩
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm.prodCongr negS) collMeasure collMeasure :=
      (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))).prod hmp_prob
    have hcomp := hmp.integrable_comp_emb (MeasurableEquiv.prodComm.prodCongr negS).measurableEmbedding |>.mpr hI_int
    refine hcomp.congr (Eventually.of_forall fun q => ?_)
    have hnorm : ‖q.1.2 - q.1.1‖ = ‖q.1.1 - q.1.2‖ := norm_sub_rev _ _
    have hv : vPost q.1.2 q.1.1 (-q.2.1) = wPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, ← sub_eq_add_neg]
    have hw : wPost q.1.2 q.1.1 (-q.2.1) = vPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, sub_neg_eq_add]
    change ‖q.1.2 - q.1.1‖ * (ψ q.1.2 * (g (vPost q.1.2 q.1.1 (-q.2.1)) * g (wPost q.1.2 q.1.1 (-q.2.1)) - g q.1.2 * g q.1.1)) =
      ‖q.1.1 - q.1.2‖ * H1 q.1.2 q.1.1 (wPost q.1.1 q.1.2 q.2.1) (vPost q.1.1 q.1.2 q.2.1)
    rw [hnorm, hv, hw]
  have hI_vp_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q)) collMeasure := by
    have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q)) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => -ψ (vPost q.1.1 q.1.2 q.2.1)) :=
        (hψ_meas.comp (by unfold vPost; fun_prop)).neg
      have h3 : Measurable diff :=
        ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop))).sub
          ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hg_meas.comp (measurable_snd.comp measurable_fst)))
      exact h1.mul (h2.mul h3)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hpt : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal ‖‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q)‖ ≤
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2)) := by
      intro q
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      have ha : 0 ≤ g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) :=
        mul_nonneg (hg_nn _) (hg_nn _)
      have hb : 0 ≤ g q.1.1 * g q.1.2 := mul_nonneg (hg_nn _) (hg_nn _)
      dsimp [diff]; rw [abs_le]; constructor <;> linarith
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hexch_bound : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2)) ∂collMeasure) =
      (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) := by
      have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2))) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => |ψ (vPost q.1.1 q.1.2 q.2.1)|) :=
          continuous_abs.measurable.comp (hψ_meas.comp (by unfold vPost; fun_prop))
        have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2) :=
          ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop))).add
            ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
              (hg_meas.comp (measurable_snd.comp measurable_fst)))
        exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
      have hm2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => |ψ q.1.1|) :=
          continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst))
        have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) :=
          ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hg_meas.comp (measurable_snd.comp measurable_fst))).add
            ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop)))
        exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
      unfold collMeasure
      rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable,
        lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm2.lintegral_prod_right'.aemeasurable]
      simp_rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
      exact (collision_exchange_lintegral
        (fun v w v' w' => ENNReal.ofReal (|ψ v| * (g v * g w + g v' * g w')))
        (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
            (((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
              (hg_meas.comp (measurable_snd.comp measurable_fst))).add
              ((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
                (hg_meas.comp (measurable_snd.comp measurable_snd))))))).symm
    rw [hexch_bound]
    have hsplit_sum : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) =
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g q.1.1 * g q.1.2)) +
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) := by
      intro q
      rw [mul_add, ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg_nn _) (hg_nn _)))
        (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg_nn _) (hg_nn _)))]
    simp_rw [hsplit_sum]
    have hm_s1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g q.1.1 * g q.1.2))) :=
      ENNReal.measurable_ofReal.comp
        (((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))).mul
          ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hg_meas.comp (measurable_snd.comp measurable_fst))))
    rw [lintegral_add_left hm_s1]
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hloss_lt hfin_rhs, lt_of_le_of_lt hgain_lt hfin_rhs⟩
  -- 4th term `w'` via `v ↔ w` swap on `hI_vp_int`!
  let H2 : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => -ψ v' * (g v' * g w' - g v * g w)
  have hH2_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H2 p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hψ_meas.comp (measurable_fst.comp measurable_snd)).neg.mul
      (((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hg_meas.comp (measurable_snd.comp measurable_snd))).sub
        ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg_meas.comp (measurable_snd.comp measurable_fst))))
  have h_wp : (∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure := by
    have h := collision_swap_vw_integral H2 hH2_meas hI_vp_int
    refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp [H2, diff]; ring
  have hI_wp_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q)) collMeasure := by
    have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
    have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
        sphereProb sphereProb := by
      refine ⟨hmp_area.measurable, ?_⟩
      unfold sphereProb; rw [Measure.map_smul]; · congr 1; exact hmp_area.map_eq
      · exact hmp_area.measurable.aemeasurable
    let negS : Sphere2 ≃ᵐ Sphere2 :=
      ⟨⟨fun σ => ⟨-σ.1, by simp [Sphere2]⟩, fun σ => ⟨-σ.1, by simp [Sphere2]⟩,
        fun σ => by ext i; simp, fun σ => by ext i; simp⟩, hmp_area.measurable, hmp_area.measurable⟩
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm.prodCongr negS) collMeasure collMeasure :=
      (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))).prod hmp_prob
    have hcomp := hmp.integrable_comp_emb (MeasurableEquiv.prodComm.prodCongr negS).measurableEmbedding |>.mpr hI_vp_int
    refine hcomp.congr (Eventually.of_forall fun q => ?_)
    have hnorm : ‖q.1.2 - q.1.1‖ = ‖q.1.1 - q.1.2‖ := norm_sub_rev _ _
    have hv : vPost q.1.2 q.1.1 (-q.2.1) = wPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, ← sub_eq_add_neg]
    have hw : wPost q.1.2 q.1.1 (-q.2.1) = vPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, sub_neg_eq_add]
    change ‖q.1.2 - q.1.1‖ * (-ψ (vPost q.1.2 q.1.1 (-q.2.1)) *
        (g (vPost q.1.2 q.1.1 (-q.2.1)) * g (wPost q.1.2 q.1.1 (-q.2.1)) - g q.1.2 * g q.1.1)) =
      ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q)
    rw [hnorm, hv, hw]; dsimp [diff]; ring
  -- Combine all 4!
  have hsum4 : 4 * (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        diff q ∂collMeasure := by
    have h4 : 4 * (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
        ((∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) +
         (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q) ∂collMeasure)) +
        ((∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure) +
         (∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure)) := by
      linarith [h_w, h_vp, h_wp]
    have h12 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) + ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q)) collMeasure :=
      hI_int.add hI_w_int
    have h34 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) +
        ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q)) collMeasure :=
      hI_vp_int.add hI_wp_int
    rw [h4, ← integral_add hI_int hI_w_int, ← integral_add hI_vp_int hI_wp_int,
      ← integral_add h12 h34]
    congr 1; ext q; ring
  have hsym_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        diff q) collMeasure := by
    have h12 := hI_int.add hI_w_int
    have h34 := hI_vp_int.add hI_wp_int
    refine (h12.add h34).congr (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.add_apply]; ring
  exact ⟨hsym_int, by rw [hI_eq]; linarith [hsum4]⟩

/-- Measurability of `(s, x, v) ↦ Q (f s (x, ·)) v` for any measurable `f`. -/
lemma measurable_Q_planar {f : ℝ → Torus1 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Torus1 × Vec3 => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hm_Qplus : Measurable (fun p : ℝ × Torus1 × Vec3 =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖ *
          (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
           f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
        fun_prop
      have hb : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
          (q.1.1.1, (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
          (q.1.1.1, (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
        unfold wPost; fun_prop
      exact ha.mul ((hf.comp hb).mul (hf.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun p : ℝ × Torus1 × Vec3 =>
      nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : (ℝ × Torus1 × Vec3) × Vec3 =>
        ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
      have ha : Measurable (fun q : (ℝ × Torus1 × Vec3) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × Torus1 × Vec3) × Vec3 => (q.1.1, (q.1.2.1, q.2))) := by fun_prop
      exact ha.mul (hf.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hf.mul hm_nu)

/-- Measurability of `(x, v) ↦ Q (g (x, ·)) v` for any measurable `g : 𝕋 × ℝ³ → ℝ`. -/
lemma measurable_Q_planar_slice {g : Torus1 × Vec3 → ℝ} (hg : Measurable g) :
    Measurable (fun xv : Torus1 × Vec3 => Q (fun w => g (xv.1, w)) xv.2) := by
  have hm_Qplus : Measurable (fun xv : Torus1 × Vec3 =>
      Qplus (fun w => g (xv.1, w)) (fun w => g (xv.1, w)) xv.2) := by
    have h1 : Measurable (fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2 - q.1.2‖ *
          (g (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1) * g (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1))) :=
      (by fun_prop : Measurable fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2 - q.1.2‖).mul
        ((hg.comp (by unfold vPost; fun_prop : Measurable fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
            (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1))).mul
         (hg.comp (by unfold wPost; fun_prop : Measurable fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
            (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1))))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun xv : Torus1 × Vec3 => nu (fun w => g (xv.1, w)) xv.2) := by
    have h1 : Measurable (fun q : (Torus1 × Vec3) × Vec3 => ‖q.1.2 - q.2‖ * g (q.1.1, q.2)) :=
      (by fun_prop : Measurable fun q : (Torus1 × Vec3) × Vec3 => ‖q.1.2 - q.2‖).mul
        (hg.comp (by fun_prop : Measurable fun q : (Torus1 × Vec3) × Vec3 => (q.1.1, q.2)))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hg.mul hm_nu)

/-- Bilinear `L¹` integrability of `ψ v * Qplus g1 g2 v` and `ψ v * (g1 v * nu g2 v)` from
`collision_quad_lintegral_le`. -/
lemma integrable_mul_Qplus_and_loss
    {p M1 M2 Cψ : ℝ} (hp : 6 < p) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hCψ : 0 ≤ Cψ)
    {g1 g2 ψ : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2) (hψ_meas : Measurable ψ)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hg1_bd : weightedSupENNVel p g1 ≤ ENNReal.ofReal M1)
    (hg2_bd : weightedSupENNVel p g2 ≤ ENNReal.ofReal M2)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * ang v ^ 2) :
    let Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) collMeasure ∧
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) collMeasure ∧
    (∫⁻ v : Vec3, ENNReal.ofReal (|ψ v| * Qplus g1 g2 v)) ≤ ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip ∧
    (∫⁻ v : Vec3, ENNReal.ofReal (|ψ v| * (g1 v * nu g2 v))) ≤ ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip := by
  intro Ip
  have hIp : Ip < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  have hfin : ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
  obtain ⟨hloss, hgain⟩ := collision_quad_lintegral_le hp hM1 hM2 hCψ
    hg1_meas hg2_meas hψ_meas hg1_nn hg2_nn hg1_bd hg2_bd hψ_bd
  have hm_g : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))).mul
      ((hg1_meas.comp (by unfold vPost; fun_prop)).mul (hg2_meas.comp (by unfold wPost; fun_prop)))
  have hm_l : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))).mul
      ((hg1_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hg2_meas.comp (measurable_snd.comp measurable_fst)))
  have hint_g : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) collMeasure := by
    refine ⟨hm_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact lt_of_le_of_lt hgain hfin
  have hint_l : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) collMeasure := by
    refine ⟨hm_l.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact lt_of_le_of_lt hloss hfin
  refine ⟨hint_g, hint_l, ?_, ?_⟩
  · have h1 := hint_g.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
        ‖v - w‖ * |ψ v| * (g1 (vPost v w σ.1) * g2 (wPost v w σ.1)) ∂sphereProb) =
        fun v => |ψ v| * Qplus g1 g2 v := by
      ext v; unfold Qplus; rw [← integral_const_mul]; congr 1; ext w; rw [← integral_const_mul]
      congr 1; ext σ; ring
    have hnn_Qplus : ∀ v : Vec3, 0 ≤ |ψ v| * Qplus g1 g2 v := fun v =>
      mul_nonneg (abs_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hg1_nn _) (hg2_nn _)))
    have hInt_eq : (∫ v : Vec3, |ψ v| * Qplus g1 g2 v) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure := by
      rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_g]
    rw [hrew] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hnn_Qplus), hInt_eq,
      ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun q =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact hgain
  · have h1 := hint_l.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
        ‖v - w‖ * |ψ v| * (g1 v * g2 w) ∂sphereProb) =
        fun v => |ψ v| * (g1 v * nu g2 v) := by
      ext v; unfold nu; simp only [integral_const, probReal_univ, one_smul]
      rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
    have hnn_loss : ∀ v : Vec3, 0 ≤ |ψ v| * (g1 v * nu g2 v) := fun v =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (hg1_nn _) (integral_nonneg fun w =>
        mul_nonneg (norm_nonneg _) (hg2_nn _)))
    have hInt_eq : (∫ v : Vec3, |ψ v| * (g1 v * nu g2 v)) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2) ∂collMeasure := by
      rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_l]
    rw [hrew] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hnn_loss), hInt_eq,
      ofReal_integral_eq_lintegral_ofReal hint_l (Eventually.of_forall fun q =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact hloss

/-- Bilinear expansion of `Q(g + ε M)` a.e. in `v` when `M` is a Maxwellian (`Q(M) = 0`). -/
lemma Q_add_eps_maxwellian_ae
    {p M1 m0 temp ε : ℝ} {u : Vec3} (hp : 6 < p) (hM1 : 0 ≤ M1)
    (hm0 : 0 < m0) (htemp : 0 < temp) (_hε : 0 < ε)
    {g : Vec3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M1) :
    let Meq := maxwellian m0 u temp
    ∀ᵐ v : Vec3 ∂volume,
      Q g v = Q (fun w => g w + ε * Meq w) v -
        ε * (Qplus g Meq v + Qplus Meq g v - g v * nu Meq v - Meq v * nu g v) := by
  intro Meq
  obtain ⟨KM, hKM_pos, hKM⟩ := maxwellian_weighted_bound p m0 temp u (by linarith) hm0 htemp
  have hM_meas : Measurable Meq := by unfold Meq maxwellian; fun_prop
  have hM_nn : ∀ v, 0 ≤ Meq v := fun v => le_of_lt (maxwellian_pos hm0 htemp u v)
  have hM_bd : weightedSupENNVel p Meq ≤ ENNReal.ofReal KM := by
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
    dsimp only; rw [abs_of_nonneg (hM_nn v)]; exact ENNReal.ofReal_le_ofReal (hKM v)
  have h1_bd : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := fun v => by
    rw [abs_one, one_mul, ang_sq]; linarith [sq_nonneg ‖v‖]
  have hgg := integrable_mul_Qplus_and_loss hp hM1 hM1 zero_le_one hg_meas hg_meas measurable_const
    hg_nn hg_nn hg_bd hg_bd h1_bd
  have hgM := integrable_mul_Qplus_and_loss hp hM1 (le_of_lt hKM_pos) zero_le_one hg_meas hM_meas measurable_const
    hg_nn hM_nn hg_bd hM_bd h1_bd
  have hMg := integrable_mul_Qplus_and_loss hp (le_of_lt hKM_pos) hM1 zero_le_one hM_meas hg_meas measurable_const
    hM_nn hg_nn hM_bd hg_bd h1_bd
  have hMM := integrable_mul_Qplus_and_loss hp (le_of_lt hKM_pos) (le_of_lt hKM_pos) zero_le_one hM_meas hM_meas measurable_const
    hM_nn hM_nn hM_bd hM_bd h1_bd
  -- Extract a.e.-`v` integrability of the `w`-integrals (and a.e.-`(v, w)` integrability of `σ`-integrals)
  have hslice_gain : ∀ {a b : Vec3 → ℝ},
      Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * |(1 : ℝ)| * (a (vPost q.1.1 q.1.2 q.2.1) * b (wPost q.1.1 q.1.2 q.2.1))) collMeasure →
      ∀ᵐ v : Vec3 ∂volume,
        (∀ᵐ w : Vec3 ∂volume, Integrable (fun σ : Sphere2 =>
          ‖v - w‖ * (a (vPost v w σ.1) * b (wPost v w σ.1))) sphereProb) ∧
        Integrable (fun w : Vec3 => ∫ σ : Sphere2,
          ‖v - w‖ * (a (vPost v w σ.1) * b (wPost v w σ.1)) ∂sphereProb) volume := by
    intro a b hab
    have hab' : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * b (wPost q.1.1 q.1.2 q.2.1))) collMeasure := by
      simpa [abs_one, mul_one] using hab
    have h1 := hab'.prod_right_ae
    have h2 := hab'.integral_prod_left.prod_right_ae
    filter_upwards [Measure.ae_ae_of_ae_prod h1, h2] with v hv1 hv2
    exact ⟨hv1, hv2⟩
  have hnu_int : ∀ {b : Vec3 → ℝ} {Mb : ℝ}, 0 ≤ Mb → Measurable b → (∀ v, 0 ≤ b v) →
      weightedSupENNVel p b ≤ ENNReal.ofReal Mb → ∀ v : Vec3,
      Integrable (fun w : Vec3 => ‖v - w‖ * b w) volume := by
    intro b Mb hMb hb_meas hb_nn hb_bd v
    have hae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * b w ≤ Mb := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
        (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |b w|))] with w hw
      have hreal := (ENNReal.ofReal_le_ofReal_iff hMb).mp (le_trans hw hb_bd)
      rwa [abs_of_nonneg (hb_nn w)] at hreal
    have hdom : Integrable (fun w : Vec3 => (2 * ang v * Mb) * ang w ^ (-(p - 1))) volume :=
      (integrable_ang_rpow_neg (by linarith)).const_mul _
    refine hdom.mono' ((by fun_prop : Measurable fun w : Vec3 => ‖v - w‖).mul hb_meas).aestronglyMeasurable ?_
    filter_upwards [hae] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hb_nn _))]
    have hnorm := norm_sub_le_two_ang_mul v w
    have hpow : ang w * b w ≤ Mb * ang w ^ (-(p - 1)) := by
      have heq : ang w * b w = ang w ^ (-(p - 1)) * (ang w ^ p * b w) := by
        calc ang w * b w = ang w ^ (1 : ℝ) * b w := by rw [Real.rpow_one]
          _ = (ang w ^ (-(p - 1)) * ang w ^ p) * b w := by
              rw [← Real.rpow_add (ang_pos w)]; congr 2; ring
          _ = ang w ^ (-(p - 1)) * (ang w ^ p * b w) := by ring
      rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (le_of_lt (ang_pos w)) _)
    calc ‖v - w‖ * b w ≤ (2 * ang v * ang w) * b w := mul_le_mul_of_nonneg_right hnorm (hb_nn _)
      _ = (2 * ang v) * (ang w * b w) := by ring
      _ ≤ (2 * ang v) * (Mb * ang w ^ (-(p - 1))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two (le_of_lt (ang_pos v)))
      _ = 2 * ang v * Mb * ang w ^ (-(p - 1)) := by ring
  filter_upwards [hslice_gain hgg.1, hslice_gain hgM.1, hslice_gain hMg.1, hslice_gain hMM.1]
    with v ⟨hgg1, hgg2⟩ ⟨hgM1, hgM2⟩ ⟨hMg1, hMg2⟩ ⟨hMM1, hMM2⟩
  have hnu_add : nu (fun w => g w + ε * Meq w) v = nu g v + ε * nu Meq v := by
    unfold nu
    have hg_nu := hnu_int hM1 hg_meas hg_nn hg_bd v
    have hM_nu := hnu_int (le_of_lt hKM_pos) hM_meas hM_nn hM_bd v
    have hrew : (fun w : Vec3 => ‖v - w‖ * (g w + ε * Meq w)) =
        fun w => ‖v - w‖ * g w + ε * (‖v - w‖ * Meq w) := by ext w; ring
    rw [hrew, integral_add hg_nu (hM_nu.const_mul ε), integral_const_mul]
  have hQp_add : Qplus (fun w => g w + ε * Meq w) (fun w => g w + ε * Meq w) v =
      Qplus g g v + ε * Qplus g Meq v + ε * Qplus Meq g v + ε ^ 2 * Qplus Meq Meq v := by
    unfold Qplus
    have hae_w : ∀ᵐ w : Vec3 ∂volume,
        (∫ σ : Sphere2, ‖v - w‖ *
          ((g (vPost v w σ.1) + ε * Meq (vPost v w σ.1)) *
           (g (wPost v w σ.1) + ε * Meq (wPost v w σ.1))) ∂sphereProb) =
        (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε ^ 2 * (∫ σ : Sphere2, ‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb) := by
      filter_upwards [hgg1, hgM1, hMg1, hMM1] with w h1 h2 h3 h4
      have hexp : (fun σ : Sphere2 => ‖v - w‖ *
          ((g (vPost v w σ.1) + ε * Meq (vPost v w σ.1)) *
           (g (wPost v w σ.1) + ε * Meq (wPost v w σ.1)))) =
          fun σ => ((‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) +
            ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) +
            ε * (‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)))) +
            ε ^ 2 * (‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1))) := by ext σ; ring
      have h1' : Integrable (fun σ : Sphere2 => ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) sphereProb := h1
      have h2' : Integrable (fun σ : Sphere2 => ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) sphereProb :=
        h2.const_mul ε
      have h3' : Integrable (fun σ : Sphere2 => ε * (‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)))) sphereProb :=
        h3.const_mul ε
      have h4' : Integrable (fun σ : Sphere2 => ε ^ 2 * (‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1)))) sphereProb :=
        h4.const_mul (ε ^ 2)
      have ha1 : Integrable (fun σ : Sphere2 =>
          ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) +
          ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) sphereProb := h1'.add h2'
      have ha2 : Integrable (fun σ : Sphere2 =>
          (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) +
          ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) +
          ε * (‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)))) sphereProb := ha1.add h3'
      rw [hexp, integral_add ha2 h4', integral_add ha1 h3', integral_add h1' h2',
        integral_const_mul ε, integral_const_mul ε, integral_const_mul (ε ^ 2)]
    rw [integral_congr_ae hae_w]
    have hgM2' : Integrable (fun w : Vec3 => ε * (∫ σ : Sphere2,
        ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) volume := hgM2.const_mul ε
    have hMg2' : Integrable (fun w : Vec3 => ε * (∫ σ : Sphere2,
        ‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb)) volume := hMg2.const_mul ε
    have hMM2' : Integrable (fun w : Vec3 => ε ^ 2 * (∫ σ : Sphere2,
        ‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) volume := hMM2.const_mul (ε ^ 2)
    have hb1 : Integrable (fun w : Vec3 =>
        (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) volume :=
      hgg2.add hgM2'
    have hb2 : Integrable (fun w : Vec3 =>
        ((∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb)) volume :=
      hb1.add hMg2'
    rw [integral_add hb2 hMM2', integral_add hb1 hMg2', integral_add hgg2 hgM2',
      integral_const_mul ε, integral_const_mul ε, integral_const_mul (ε ^ 2)]
  have hQMeq : Q Meq v = 0 := Q_maxwellian_eq_zero m0 temp u v
  unfold Q at hQMeq ⊢
  rw [hQp_add, hnu_add]
  have hzero_eps2 : ε ^ 2 * (Qplus Meq Meq v - Meq v * nu Meq v) = 0 := by
    rw [hQMeq, mul_zero]
  linarith

end BoltzmannRelaxation
