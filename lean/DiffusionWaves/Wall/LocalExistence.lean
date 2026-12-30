-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Unique

import DiffusionWaves.Wall.LocalExistenceAuxE

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Local existence** above the wall. The length of the time interval depends only on a bound for the norm of the datum, and not on `α`. -/
theorem wall_local {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {P : ℝ} (hP : 0 < P) :
    ∃ τ > (0 : ℝ), ∃ B : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → mirrorNorm p f₀ ≤ ENNReal.ofReal P →
      ∃ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Icc 0 τ) f f₀ ∧ ∀ t ∈ Icc 0 τ, mirrorNorm p (f t) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, e⟩ := wl_velocity hp
  obtain ⟨b, hb, hlin⟩ := wl_linear hp hρ hθ hP
  have hb₁ : 1 ≤ b := (le_max_left _ _).trans hb
  have hPb : P ≤ b := (le_max_right _ _).trans hb
  have hb₀ : 0 < b := hP.trans_le hPb
  have hC₀ : 0 < C := by linarith
  have hk : 0 < wlK b C := by
    unfold wlK
    positivity
  let τ := P / wlK b C
  have hτ : 0 < τ := div_pos hP hk
  have hsmall : wlK b C * τ ≤ P := by
    unfold τ
    rw [mul_div_cancel₀ _ hk.ne']
  refine ⟨τ, hτ, 2 * b, ?_⟩
  intro α hα f₀ hm hn hnorm
  obtain ⟨g, hgm, hgb, hge⟩ := wl_data hP hm hn hnorm
  obtain ⟨R, hR⟩ := hlin C hC τ hτ hsmall α hα g hgm hgb
  obtain ⟨f, hf, hbound⟩ := wl_solve hp hρ hθ hα hτ hb₁ hC (hsmall.trans hPb) e hR
  exact ⟨f, { hf with init := hf.init.trans hge }, hbound⟩

end DiffusionWaves
