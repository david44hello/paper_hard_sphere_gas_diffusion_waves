-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateSquare

public import DiffusionWaves.Fluid.PrimitiveSoundAuxD

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The primitives of the two sound waves (the first part of the proof of Proposition 6.7). Up to the time `t` all integrals over intervals are at most `K`, and at
the time `T` they are at most `K₁`. -/
theorem primitive_sound (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) : ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ),
    ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → T ≤ t → (∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        ∀ y₁ y₂, |∫ y in y₁..y₂, F.z P 0 t y| ≤ C' * (K₁ + K ^ (3 / 4 : ℝ)) ∧ |∫ y in y₁..y₂, F.z P 1 t y| ≤ C' * (K₁ + K ^ (3 / 4 : ℝ)) := by
  obtain ⟨T₀, hT₀, C', hC', h⟩ := psd_first P hC
  refine ⟨T₀, hT₀, C', hC', ?_⟩
  intro K₁ hK₁ K hK T t F Jst hT hF htt hprim₁ hprim y₁ y₂
  refine ⟨h K₁ hK₁ K hK T t F Jst hT hF htt hprim₁ hprim y₁ y₂, ?_⟩
  have hm := h K₁ hK₁ K hK T t F.mirror (fun s y => Jst s (-y)) hT hF.mirror htt
    (fun i a b => by
      obtain ⟨j, hj⟩ := psd_mirror_integral P F T i
      rw [hj]
      exact hprim₁ j _ _)
    (fun s hs i a b => by
      obtain ⟨j, hj⟩ := psd_mirror_integral P F s i
      rw [hj]
      exact hprim s hs j _ _) (-y₂) (-y₁)
  have he : (∫ y in -y₂..-y₁, F.mirror.z P 0 t y) = -∫ y in y₁..y₂, F.z P 1 t y := by
    rw [show F.mirror.z P 0 t = fun y => -F.z P 1 t (-y) from
      funext fun y => (F.mirror_waves P t y).2.2.1, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
  rwa [he, abs_neg] at hm

end DiffusionWaves
