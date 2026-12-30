-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The equation does not depend on the time: a solution can start at another time. -/
theorem solution_time_shift {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) (a : ℝ) :
    IsSolution 1 p (t₀ + a) (Ici (t₀ + a)) (fun t => f (t - a)) f₀ := by
  have hI : ∀ {t : ℝ}, t ∈ Ici (t₀ + a) → t - a ∈ Ici t₀ := fun {t} ht => by
    simp only [mem_Ici] at ht ⊢; linarith
  refine ⟨?_, fun t ht z => hf.nonneg _ (hI ht) z, fun T hT => ?_, ?_, ?_⟩
  · have hm : Measurable fun q : ℝ × Phase => ((q.1 - a, q.2) : ℝ × Phase) := by fun_prop
    exact hf.meas.comp hm
  · obtain ⟨W, hW⟩ := hf.bounded _ (hI hT)
    exact ⟨W, fun t ht => hW _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · simpa using hf.init
  · filter_upwards [hf.mild] with z hz t ht
    obtain ⟨h1, h2⟩ := hz _ (hI ht)
    have hx : ∀ s : ℝ, z.1 + (s - (t₀ + a)) * z.2 0 = z.1 + (s - a - t₀) * z.2 0 := fun s => by ring
    simp only [hx]
    constructor
    · simpa using h1.comp_sub_right a
    · rw [h2, intervalIntegral.integral_comp_sub_right
        (fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2) a]
      simp

end DiffusionWaves
