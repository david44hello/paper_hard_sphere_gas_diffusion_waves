-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

public import DiffusionWaves.Fluid.Goursat

public import DiffusionWaves.Fluid.EnergyZeroAuxC

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- **Lemma 7.3:** if the amplitude is of the order `t^{-1/2}`, then the energy of the fluid tends to zero. -/
theorem energy_zero {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) : Tendsto (fun t => sq F.absU t) atTop (𝓝 0) := by
  obtain ⟨A, hA, hd, hm, hu, q₁, f₁, q₂, f₂, q₃, f₃, B, hB, l₁, l₂, l₃, hle⟩ := exists_wave_laws hF
  obtain ⟨t₁, i₁⟩ := waveLaw_tendsto hF hs hA hd hm hu l₁
  obtain ⟨t₂, i₂⟩ := waveLaw_tendsto hF hs hA hd hm hu l₂
  obtain ⟨t₃, i₃⟩ := waveLaw_tendsto hF hs hA hd hm hu l₃
  have ht : Tendsto (fun t => B * ((∫ y, q₁ t y) + (∫ y, q₂ t y) + ∫ y, q₃ t y)) atTop (𝓝 0) := by
    simpa using ((t₁.add t₂).add t₃).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun t => integral_nonneg fun y => sq_nonneg (F.absU t y)) ?_
  filter_upwards [eventually_ge_atTop A] with t hta
  have j₁ := i₁ t hta
  have j₂ := i₂ t hta
  have j₃ := i₃ t hta
  have j₁₂ : Integrable (fun y => q₁ t y + q₂ t y) volume := j₁.add j₂
  have j₁₂₃ : Integrable (fun y => q₁ t y + q₂ t y + q₃ t y) volume := j₁₂.add j₃
  rw [← integral_add j₁ j₂, ← integral_add j₁₂ j₃, ← integral_const_mul]
  exact integral_mono (absU_sq_integrable hF (hA.trans hta)) (j₁₂₃.const_mul B) (hle t hta)

end DiffusionWaves
