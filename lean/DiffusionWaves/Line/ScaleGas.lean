-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.ScaleDefs

public import DiffusionWaves.Defs

public import GasFollowsEuler.Interface

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem sqrt_sq_eq {θ : ℝ} (hθ : 0 < θ) : (θ ^ (1 / 2 : ℝ)) ^ 2 = θ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]; norm_num

theorem sqrt_cube_eq {θ : ℝ} (hθ : 0 < θ) : (θ ^ (1 / 2 : ℝ)) ^ 3 = θ ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]; norm_num

theorem rescale_eqGas {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (z : Phase) : rescale₀ ρ θ (eqGas ρ 0 θ) z = eqGas 1 0 1 z := by
  have h3 : θ ^ (3 / 2 : ℝ) * θ ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hθ]; norm_num
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have he : -(θ * ‖z.2‖ ^ 2) / (2 * θ) = -‖z.2‖ ^ 2 / 2 := by field_simp
  simp only [rescale₀, eqGas, maxwellian, sub_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sqrt_sq_eq hθ, mul_one, one_mul]
  rw [Real.mul_rpow hpi hθ.le, he]
  calc ρ⁻¹ * θ ^ (3 / 2 : ℝ) * (ρ * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * θ ^ (-(3 : ℝ) / 2)) * Real.exp (-‖z.2‖ ^ 2 / 2))
      = (ρ⁻¹ * ρ) * (θ ^ (3 / 2 : ℝ) * θ ^ (-(3 : ℝ) / 2)) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z.2‖ ^ 2 / 2)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hρ.ne', h3]; ring

/-- The map `(x, v) ↦ (a x, s v)` multiplies the measure by a constant. -/
theorem scale_mp {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    MeasurePreserving (fun z : Phase => ((a * z.1, s • z.2) : Phase)) volume
      (ENNReal.ofReal (a⁻¹ * (s ^ 3)⁻¹) • (volume : Measure Phase)) := by
  have h1 : MeasurePreserving (fun x : ℝ => a * x) volume (ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)) :=
    ⟨by fun_prop, by rw [Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.2 ha)]⟩
  have h2 : MeasurePreserving (fun v : Vec3 => s • v) volume (ENNReal.ofReal (s ^ 3)⁻¹ • (volume : Measure Vec3)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure Vec3) hs.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos hs 3))]
  have he : (ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)).prod (ENNReal.ofReal (s ^ 3)⁻¹ • (volume : Measure Vec3)) =
      ENNReal.ofReal (a⁻¹ * (s ^ 3)⁻¹) • (volume : Measure Phase) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 ha).le]
    rfl
  exact he ▸ h1.prod h2

/-- What holds almost everywhere holds almost everywhere after a change of the units. -/
theorem scale_ae {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {A : Phase → Prop} (hA : ∀ᵐ z : Phase ∂volume, A z) :
    ∀ᵐ z : Phase ∂volume, A (a * z.1, s • z.2) :=
  (scale_mp ha hs).quasiMeasurePreserving.ae (Measure.ae_smul_measure hA _)

theorem ang_le_scale {s : ℝ} (hs : 0 < s) (v : Vec3) : ang v ≤ max 1 s⁻¹ * ang (s • v) := by
  have hm : (0 : ℝ) ≤ max 1 s⁻¹ := zero_le_one.trans (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ max 1 s⁻¹ ^ 2 := one_le_pow₀ (le_max_left _ _)
  have h2 : ‖v‖ ^ 2 ≤ max 1 s⁻¹ ^ 2 * (s * ‖v‖) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg v) ?_ 2
    calc ‖v‖ = s⁻¹ * (s * ‖v‖) := by rw [inv_mul_cancel_left₀ hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  unfold ang angR
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  calc Real.sqrt (1 + ‖v‖ ^ 2) ≤ Real.sqrt (max 1 s⁻¹ ^ 2 * (1 + (s * ‖v‖) ^ 2)) := Real.sqrt_le_sqrt (by rw [mul_add, mul_one]; linarith)
    _ = max 1 s⁻¹ * Real.sqrt (1 + (s * ‖v‖) ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]

/-- The norm after a change of the units. -/
theorem phaseNorm_scale_le {p a s k : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hs : 0 < s) (hk : 0 ≤ k) (g : Phase → ℝ) :
    phaseNorm p (fun z => k * g (a * z.1, s • z.2)) ≤ ENNReal.ofReal (k * max 1 s⁻¹ ^ p) * phaseNorm p g := by
  have hm : (0 : ℝ) ≤ max 1 s⁻¹ := zero_le_one.trans (le_max_left _ _)
  have hb : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := ENNReal.ae_le_essSup _
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [scale_ae ha hs hb] with z hz
  have h1 : ang z.2 ^ p ≤ max 1 s⁻¹ ^ p * ang (s • z.2) ^ p := by
    rw [← Real.mul_rpow hm (ang_pos _).le]
    exact Real.rpow_le_rpow (ang_pos _).le (ang_le_scale hs _) hp
  calc ENNReal.ofReal (ang z.2 ^ p * |k * g (a * z.1, s • z.2)|)
      ≤ ENNReal.ofReal (k * max 1 s⁻¹ ^ p * (ang (s • z.2) ^ p * |g (a * z.1, s • z.2)|)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [abs_mul, abs_of_nonneg hk]
        calc ang z.2 ^ p * (k * |g (a * z.1, s • z.2)|)
            ≤ (max 1 s⁻¹ ^ p * ang (s • z.2) ^ p) * (k * |g (a * z.1, s • z.2)|) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
    _ = ENNReal.ofReal (k * max 1 s⁻¹ ^ p) * ENNReal.ofReal (ang (s • z.2) ^ p * |g (a * z.1, s • z.2)|) :=
        ENNReal.ofReal_mul (mul_nonneg hk (Real.rpow_nonneg hm p))
    _ ≤ _ := by gcongr

end DiffusionWaves
