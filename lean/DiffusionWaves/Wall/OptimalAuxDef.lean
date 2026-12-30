-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import GasFollowsEuler.Steps.MassCoord

@[expose] public section

/-!
# A gas on the whole line whose mass is conserved
-/

namespace DiffusionWaves.WallOpt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.MassCoordAux

open scoped ENNReal Topology

/-- A bounded gas on the line with the balance of the mass. It is a solution on `x > 0`. -/
structure HalfGas (p W a b : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hp : 6 < p
  hW : 0 ≤ W
  hab : a ≤ b
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ Icc a b, ∀ z, 0 ≤ f t z
  bd : ∀ t ∈ Icc a b, phaseNorm p (f t) ≤ ENNReal.ofReal W
  weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ t ∈ Icc a b,
    (∫ x, φ x * rho f t x) - (∫ x, φ x * rho f a x) = ∫ x, deriv φ x * ∫ s in a..t, flux f s x
  path : ∀ᵐ z : Phase ∂volume, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
    (∀ r ∈ Icc s t, 0 < z.1 + r * z.2 0) →
      IntervalIntegrable (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) volume s t ∧
      f t (z.1 + t * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) +
        ∫ r in s..t, Q (fun w => f r (z.1 + r * z.2 0, w)) z.2

variable {p W a b : ℝ} {f : ℝ → Phase → ℝ}

lemma HalfGas.slice (h : HalfGas p W a b f) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ x : ℝ ∂volume, VelAdm p W (fun v => f t (x, v)) :=
  velAdm_slice (measurable_time h.meas t) (h.bd t ht) (h.nonneg t ht)

lemma HalfGas.bounds (h : HalfGas p W a b f) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ x : ℝ ∂volume, |rho f t x| ≤ momC p W ∧ |flux f t x| ≤ momC p W := by
  filter_upwards [h.slice ht] with x hx
  obtain ⟨_, _, hd, hj⟩ := velAdm_moments h.hp h.hW hx
  exact ⟨(norm_integral_le_integral_norm _).trans hd, (norm_integral_le_integral_norm _).trans hj⟩

end DiffusionWaves.WallOpt
