-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Collisions

public import DiffusionWaves.Wall.LocalExistence
public import DiffusionWaves.Wall.Restart
public import DiffusionWaves.Wall.Glue

public import DiffusionWaves.Wall.Growth

@[expose] public section

/-! # The estimates on the free pieces of a path above the wall -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

def ubSmallStrips (ℓ L ε S : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ s t a b : ℝ, S - L ≤ s → s ≤ t → t ≤ S →
    (∀ r ∈ Icc s t, 0 ≤ a + b * r) →
      stripImbalance ℓ 0 f s t a b ≤ ENNReal.ofReal ε

/-- The integrated gain and loss estimates on a free piece. -/
def ubLeg (a b B E : ℝ) (X Y n : ℝ → ℝ) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b → 0 ≤ X s → 0 ≤ X t →
    ContinuousOn Y (Icc s t) ∧
    ∀ u ∈ Icc s t,
      let N := ∫ r in u..t, n r
      0 ≤ N ∧ ((b - a) / 2 ≤ t - u → 1 ≤ N) ∧
      ∀ c ≥ (0 : ℝ), (∀ r ∈ Icc u t, B + c ≤ Y r) →
        Y t + c * N ≤ Y u + E

noncomputable def ubX (b x : ℝ) (v : Vec3) (r : ℝ) : ℝ :=
  x + (r - b) * v 0

noncomputable def ubY (p b x : ℝ) (v : Vec3)
    (f : ℝ → Phase → ℝ) (r : ℝ) : ℝ :=
  ang v ^ p * f r (ubX b x v r, v)

noncomputable def ubNu (b x : ℝ) (v : Vec3)
    (f : ℝ → Phase → ℝ) (r : ℝ) : ℝ :=
  nu (fun w => f r (ubX b x v r, w)) v

noncomputable def ubDiffuse (ρ θ : ℝ) (f : ℝ → Phase → ℝ)
    (r : ℝ) (v : Vec3) : ℝ :=
  (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux (fun w => f r (0, w))

def ubRayEstimates (p α ρ θ a b M η K x : ℝ) (v : Vec3)
    (f : ℝ → Phase → ℝ) : Prop :=
  (0 ≤ ubX b x v a → ubY p b x v f a ≤ M) ∧
  (∀ r ∈ Icc a b, ubX b x v r = 0 → 0 < v 0 →
    f r (0, v) = (1 - α) * f r (0, mirrorV v) + α * ubDiffuse ρ θ f r v ∧
    ang v ^ p * ubDiffuse ρ θ f r v ≤ M / 2 + K) ∧
  ubLeg a b ((1 - η) * M) (η * M / 8 + K)
    (ubX b x v) (ubY p b x v f) (ubNu b x v f)

end DiffusionWaves
