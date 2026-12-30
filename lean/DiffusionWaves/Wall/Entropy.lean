-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

import DiffusionWaves.Wall.EntropyAuxD

import DiffusionWaves.Wall.EntropyAuxH

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

open WallEnt

/-- The entropy relative to `M` does not increase above the wall (Darrozès and Guiraud), and it controls the entropy production. -/
theorem wall_entropy {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {α T : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    mirrorEnt (f t) (eqGas ρ 0 θ) + wallProd f a t ≤ mirrorEnt (f a) (eqGas ρ 0 θ) := by
  obtain ⟨K, hK, hcut⟩ := exists_cut
  have hw := boundary_sign hρ hθ hα hf
  have hc : ∀ b ∈ Icc a t, CutoffEstimate K ρ θ f a b := by
    intro b hb
    exact wall_cutoff hK hcut hp hρ hθ hf hw ha hb.1 (hb.2.trans ht)
  obtain ⟨W, hW⟩ := hf.bounded t ⟨ha.trans hat, ht⟩
  let W' := max W 0
  have hW' : 0 ≤ W' := le_max_right _ _
  apply entropy_of_cutoffs hK hf.meas hat hc (envelope_meas p ρ θ W')
    (envelope_finite hp hρ hθ hW')
  intro s hs
  have hs0 := ha.trans hs.1
  have hsT := hs.2.trans ht
  have hb : mirrorNorm p (f s) ≤ ENNReal.ofReal W' :=
    (hW s ⟨hs0, hs.2⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact envelope_ae hp hρ hθ hW' (hf.nonneg s ⟨hs0, hsT⟩) hb

end DiffusionWaves
