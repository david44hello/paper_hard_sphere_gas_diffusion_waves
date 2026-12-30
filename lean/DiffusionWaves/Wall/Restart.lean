-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Unique

public import DiffusionWaves.Wall.LocalExistence

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The free path `(x, v) ↦ (x + r v₁, v)` preserves the measure. -/
theorem path_mp (r : ℝ) : MeasurePreserving (fun z : Phase => ((z.1 + r * z.2 0, z.2) : Phase)) volume volume := by
  have hm : Measurable fun z : Phase => ((z.1 + r * z.2 0, z.2) : Phase) := by fun_prop
  refine ⟨hm, ?_⟩
  have h : MeasurePreserving (fun z : Vec3 × ℝ => ((z.1, z.2 + r * z.1 0) : Vec3 × ℝ)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun (v : Vec3) (x : ℝ) => x + r * v 0) (by fun_prop)
      (Eventually.of_forall fun v => (measurePreserving_add_right volume (r * v 0)).map_eq)
  exact ((Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap).map_eq

/-- A solution on a set of times is one on each smaller set. -/
theorem IsWallSolution.restrict {p α ρ θ : ℝ} {I J : Set ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ I f f₀) (hJ : J ⊆ I) :
    IsWallSolution p α ρ θ J f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t (hJ ht)
  bounded := fun T hT => hf.bounded T (hJ hT)
  init := hf.init
  mild := by filter_upwards [hf.mild] with z hz s hs t ht using hz s (hJ hs) t (hJ ht)
  wall := by filter_upwards [hf.wall] with t ht hJt using ht (hJ hJt)

end DiffusionWaves
