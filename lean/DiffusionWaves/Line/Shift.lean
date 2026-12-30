-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- In a frame that moves with the velocity `U` the Maxwellian has the mean velocity zero. -/
theorem maxwellian_shift (ρ θ : ℝ) (U v : Vec3) : maxwellian ρ U θ (v + U) = maxwellian ρ 0 θ v := by
  simp [maxwellian]

private lemma vPost_shift (v w σ U : Vec3) : vPost (v + U) (w + U) σ = vPost v w σ + U := by
  unfold vPost
  rw [add_sub_add_right_eq_sub]
  module

private lemma wPost_shift (v w σ U : Vec3) : wPost (v + U) (w + U) σ = wPost v w σ + U := by
  unfold wPost
  rw [add_sub_add_right_eq_sub]
  module

/-- The collision operator commutes with shifts of the velocity. -/
theorem Q_shift (g : Vec3 → ℝ) (U v : Vec3) : Q (fun w => g (w + U)) v = Q g (v + U) := by
  have h1 : Qplus (fun w => g (w + U)) (fun w => g (w + U)) v = Qplus g g (v + U) := by
    unfold Qplus
    rw [← integral_add_right_eq_self (μ := (volume : Measure Vec3)) (fun w => ∫ σ : Sphere2,
      ‖v + U - w‖ * (g (vPost (v + U) w σ.1) * g (wPost (v + U) w σ.1)) ∂sphereProb) U]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [vPost_shift, wPost_shift, add_sub_add_right_eq_sub]
  have h2 : nu (fun w => g (w + U)) v = nu g (v + U) := by
    unfold nu
    rw [← integral_add_right_eq_self (μ := (volume : Measure Vec3)) (fun w => ‖v + U - w‖ * g w) U]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [add_sub_add_right_eq_sub]
  unfold Q
  rw [h1, h2]

/-- The shift `(x, v) ↦ (x + a, v + U)` preserves the measure. -/
theorem shift_mp (a : ℝ) (U : Vec3) :
    MeasurePreserving (fun z : Phase => ((z.1 + a, z.2 + U) : Phase)) volume volume :=
  (measurePreserving_add_right (volume : Measure ℝ) a).prod (measurePreserving_add_right (volume : Measure Vec3) U)

/-- `⟨v⟩ ≤ √2 ⟨U⟩ ⟨v + U⟩`. -/
theorem ang_le_shift (v U : Vec3) : ang v ≤ Real.sqrt 2 * ang U * ang (v + U) := by
  unfold ang angR
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h : ‖v‖ ≤ ‖v + U‖ + ‖U‖ := by simpa using norm_sub_le (v + U) U
  nlinarith [norm_nonneg v, norm_nonneg (v + U), norm_nonneg U, sq_nonneg (‖v + U‖ - ‖U‖),
    mul_nonneg (sq_nonneg ‖v + U‖) (sq_nonneg ‖U‖), mul_self_le_mul_self (norm_nonneg v) h]

/-- A shift changes the norm at most by a factor. -/
theorem phaseNorm_shift_le {p : ℝ} (hp : 0 ≤ p) (g : Phase → ℝ) (a : ℝ) (U : Vec3) :
    phaseNorm p (fun z => g (z.1 + a, z.2 + U)) ≤ ENNReal.ofReal ((Real.sqrt 2 * ang U) ^ p) * phaseNorm p g := by
  have hA : 0 ≤ Real.sqrt 2 * ang U := mul_nonneg (Real.sqrt_nonneg _) (ang_pos U).le
  unfold phaseNorm
  have hb : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤
      essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume := ENNReal.ae_le_essSup _
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [(shift_mp a U).quasiMeasurePreserving.ae hb] with z hz
  have h1 : ang z.2 ^ p ≤ (Real.sqrt 2 * ang U) ^ p * ang (z.2 + U) ^ p := by
    rw [← Real.mul_rpow hA (ang_pos _).le]
    exact Real.rpow_le_rpow (ang_pos _).le (ang_le_shift _ _) hp
  calc ENNReal.ofReal (ang z.2 ^ p * |g (z.1 + a, z.2 + U)|)
      ≤ ENNReal.ofReal ((Real.sqrt 2 * ang U) ^ p * (ang (z.2 + U) ^ p * |g (z.1 + a, z.2 + U)|)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = ENNReal.ofReal ((Real.sqrt 2 * ang U) ^ p) * ENNReal.ofReal (ang (z.2 + U) ^ p * |g (z.1 + a, z.2 + U)|) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hA p)
    _ ≤ _ := by gcongr

/-- A shift does not change the relative entropy. -/
theorem relEnt_shift (f g : Phase → ℝ) (hf : Measurable f) (hg : Measurable g) (a : ℝ) (U : Vec3) :
    relEnt (fun z => f (z.1 + a, z.2 + U)) (fun z => g (z.1 + a, z.2 + U)) = relEnt f g := by
  unfold relEnt
  have hm : Measurable fun z : Phase => ENNReal.ofReal (relDensity (f z) (g z)) := by
    unfold relDensity
    exact (((hf.mul (Real.measurable_log.comp (hf.div hg))).sub hf).add hg).ennreal_ofReal
  exact (shift_mp a U).lintegral_comp hm

/-- A solution in a frame that moves with the velocity `U`. -/
theorem solution_shift {p t₀ : ℝ} (hp : 0 ≤ p) {I : Set ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ I f f₀) (U : Vec3) :
    IsSolution 1 p t₀ I (fun t z => f t (z.1 + (t - t₀) * U 0, z.2 + U)) (fun z => f₀ (z.1, z.2 + U)) := by
  have h0 : ∀ z : Phase, ((z.1 + 0, z.2 + U) : Phase) = (z.1, z.2 + U) := fun z => by rw [add_zero]
  refine ⟨?_, fun t ht z => hf.nonneg t ht _, fun T hT => ?_, ?_, ?_⟩
  · have hm : Measurable fun q : ℝ × Phase => ((q.1, (q.2.1 + (q.1 - t₀) * U 0, q.2.2 + U)) : ℝ × Phase) := by fun_prop
    exact hf.meas.comp hm
  · obtain ⟨W, hW⟩ := hf.bounded T hT
    refine ⟨(Real.sqrt 2 * ang U) ^ p * W, fun t ht => (phaseNorm_shift_le hp (f t) _ U).trans ?_⟩
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ang_pos U).le) p)]
    gcongr
    exact hW t ht
  · filter_upwards [(shift_mp 0 U).quasiMeasurePreserving.ae hf.init] with z hz
    simpa using hz
  · filter_upwards [(shift_mp 0 U).quasiMeasurePreserving.ae hf.mild] with z hz t ht
    have hx : ∀ s : ℝ, z.1 + (s - t₀) * z.2 0 + (s - t₀) * U 0 = z.1 + (s - t₀) * (z.2 + U) 0 := fun s => by
      simp only [PiLp.add_apply]; ring
    have hQ : ∀ s : ℝ, Q (fun w => f s (z.1 + (s - t₀) * (z.2 + U) 0, w + U)) z.2 =
        Q (fun w => f s (z.1 + (s - t₀) * (z.2 + U) 0, w)) (z.2 + U) := fun s =>
      Q_shift (fun w => f s (z.1 + (s - t₀) * (z.2 + U) 0, w)) U z.2
    simp only [h0, add_zero] at hz
    simp only [hx, hQ, sub_self, zero_mul, add_zero]
    exact hz t ht

end DiffusionWaves
