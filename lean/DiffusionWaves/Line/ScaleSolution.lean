-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.ScaleDefs

public import DiffusionWaves.Defs

public import GasFollowsEuler.Interface

public import DiffusionWaves.Line.ScaleGas

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma vPost_smul (s : ℝ) (hs : 0 < s) (v w σ : Vec3) : s • vPost v w σ = vPost (s • v) (s • w) σ := by
  unfold vPost
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  module

private lemma wPost_smul (s : ℝ) (hs : 0 < s) (v w σ : Vec3) : s • wPost v w σ = wPost (s • v) (s • w) σ := by
  unfold wPost
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  module

private lemma norm_sub_scale (s : ℝ) (hs : 0 < s) (v w : Vec3) : ‖v - w‖ = s⁻¹ * ‖s • v - s • w‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

private lemma integral_scale (s : ℝ) (hs : 0 < s) (F : Vec3 → ℝ) : ∫ w : Vec3, F (s • w) = (s ^ 3)⁻¹ * ∫ w, F w := by
  rw [Measure.integral_comp_smul (volume : Measure Vec3), finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hs 3)), smul_eq_mul]

/-- The collision operator after a change of the units. -/
theorem Q_scale (g : Vec3 → ℝ) (k : ℝ) {s : ℝ} (hs : 0 < s) (v : Vec3) :
    Q (fun w => k * g (s • w)) v = k ^ 2 * (s ^ 4)⁻¹ * Q g (s • v) := by
  have h1 : Qplus (fun w => k * g (s • w)) (fun w => k * g (s • w)) v = k ^ 2 * (s ^ 4)⁻¹ * Qplus g g (s • v) := by
    unfold Qplus
    have hin : ∀ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * (k * g (s • vPost v w σ.1) * (k * g (s • wPost v w σ.1))) ∂sphereProb =
        k ^ 2 * s⁻¹ * ∫ σ : Sphere2, ‖s • v - s • w‖ * (g (vPost (s • v) (s • w) σ.1) * g (wPost (s • v) (s • w) σ.1)) ∂sphereProb :=
      fun w => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        simp only [vPost_smul s hs, wPost_smul s hs]
        rw [norm_sub_scale s hs v w]; ring
    simp only [hin]
    rw [integral_const_mul, integral_scale s hs (fun w => ∫ σ : Sphere2, ‖s • v - w‖ *
      (g (vPost (s • v) w σ.1) * g (wPost (s • v) w σ.1)) ∂sphereProb)]
    field_simp
  have h2 : nu (fun w => k * g (s • w)) v = k * (s ^ 4)⁻¹ * nu g (s • v) := by
    unfold nu
    have hin : ∀ w : Vec3, ‖v - w‖ * (k * g (s • w)) = k * s⁻¹ * (‖s • v - s • w‖ * g (s • w)) := fun w => by
      rw [norm_sub_scale s hs v w]; ring
    simp only [hin]
    rw [integral_const_mul, integral_scale s hs (fun w => ‖s • v - w‖ * g w)]
    field_simp
  unfold Q
  rw [h1, h2]; ring

/-- The rescaled function is a solution. -/
theorem solution_rescale {p ρ θ : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) : IsSolution 1 p 0 (Ici 0) (rescale ρ θ f) (rescale₀ ρ θ f₀) := by
  have hs : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
  have ha : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hk : 0 < ρ⁻¹ * θ ^ (3 / 2 : ℝ) := mul_pos ha (Real.rpow_pos_of_pos hθ _)
  have hc : 0 < ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) := mul_pos ha (Real.rpow_pos_of_pos hθ _)
  have hcs : ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) * θ ^ (1 / 2 : ℝ) = ρ⁻¹ := by
    rw [mul_assoc, ← Real.rpow_add hθ]; norm_num
  have hks : ρ⁻¹ * θ ^ (3 / 2 : ℝ) * ((θ ^ (1 / 2 : ℝ)) ^ 4)⁻¹ = ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le, ← Real.rpow_neg hθ.le, mul_assoc, ← Real.rpow_add hθ]; norm_num
  unfold rescale rescale₀
  set k := ρ⁻¹ * θ ^ (3 / 2 : ℝ)
  set c := ρ⁻¹ * θ ^ (-(1 / 2) : ℝ)
  set s := θ ^ (1 / 2 : ℝ)
  set a := ρ⁻¹
  refine ⟨?_, fun t ht z => mul_nonneg hk.le (hf.nonneg _ (mul_nonneg hc.le ht) _), fun T hT => ?_, ?_, ?_⟩
  · have hm : Measurable fun q : ℝ × Phase => ((c * q.1, (a * q.2.1, s • q.2.2)) : ℝ × Phase) := by fun_prop
    exact (hf.meas.comp hm).const_mul k
  · obtain ⟨W, hW⟩ := hf.bounded (c * T) (mul_nonneg hc.le hT)
    refine ⟨k * max 1 s⁻¹ ^ p * W, fun t ht => (phaseNorm_scale_le hp ha hs hk.le (f (c * t))).trans ?_⟩
    rw [ENNReal.ofReal_mul (mul_nonneg hk.le (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) p))]
    gcongr
    exact hW _ ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  · filter_upwards [scale_ae ha hs hf.init] with z hz
    simp only [mul_zero, hz]
  · filter_upwards [scale_ae ha hs hf.mild] with z hz t ht
    obtain ⟨h1, h2⟩ := hz (c * t) (mul_nonneg hc.le ht)
    simp only [sub_zero, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    have hx : ∀ r : ℝ, a * (z.1 + r * z.2 0) = a * z.1 + c * r * (s * z.2 0) := fun r => by
      rw [← hcs]; ring
    have hq : ∀ r : ℝ, Q (fun w => k * f (c * r) (a * z.1 + c * r * (s * z.2 0), s • w)) z.2 =
        k ^ 2 * (s ^ 4)⁻¹ * Q (fun w => f (c * r) (a * z.1 + c * r * (s * z.2 0), w)) (s • z.2) := fun r =>
      Q_scale (fun w => f (c * r) (a * z.1 + c * r * (s * z.2 0), w)) k hs z.2
    simp only [hx, hq]
    constructor
    · have h3 := h1.comp_mul_left (c := c)
      simp only [zero_div, mul_div_cancel_left₀ _ hc.ne'] at h3
      exact h3.const_mul _
    · rw [h2, mul_zero, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun r => Q (fun w => f r (a * z.1 + r * (s * z.2 0), w)) (s • z.2)) hc.ne', mul_zero,
        smul_eq_mul]
      have : k ^ 2 * (s ^ 4)⁻¹ * c⁻¹ = k := by
        rw [pow_two, mul_assoc k k, hks, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
      rw [← mul_assoc (k ^ 2 * (s ^ 4)⁻¹), this]
      ring

end DiffusionWaves
