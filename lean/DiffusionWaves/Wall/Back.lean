-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Nine

public import DiffusionWaves.Wall.Theorem81

import DiffusionWaves.Wall.BackAuxCore

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Lemma 8.9:** near `M` the norm contracts, up to the mean distance on unit squares and the entropy production. -/
theorem wall_back {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {P h : ℝ} (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ S ≥ (1 : ℝ), ∃ R ≥ (1 : ℝ), ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ c₁ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ),
      ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ → ∀ t ≥ S, ∀ B E : ℝ, 0 ≤ B → B ≤ ε₁ → 0 ≤ E →
        (∀ s ∈ Icc (t - S) t, mirrorNorm p (fun z => f s z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal B) → wallProd f (t - S) t ≤ ENNReal.ofReal (E ^ 2) →
        (∀ s ∈ Icc (t - S + 1) t, ∀ x₀ ≥ (0 : ℝ), (∫⁻ r in Ioo (s - 1) s, ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R,
          ENNReal.ofReal |f r z - eqGas ρ 0 θ z|) ≤ ENNReal.ofReal E) →
          mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ((1 - c₁) * B + C * E) := by
  obtain ⟨T, hT, R, hR, κ, hκ, c₁, hc₁, hcore⟩ := WallBack.back_core hp hρ hθ
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨T, hT1, R, hR, 1 / 2, ⟨by norm_num, by norm_num⟩, c₁, hc₁, max 1 (1 / κ), le_max_left _ _, ?_⟩
  intro α f f₀ hα hf t ht B E hB0 hB1 hE hn _ hmean
  have hc0 := hc₁.1
  have hc1 := hc₁.2
  have hat : t - T ≤ t := by linarith
  have hCE : 1 / κ * E ≤ max 1 (1 / κ) * E := mul_le_mul_of_nonneg_right (le_max_right _ _) hE
  have hCE0 : 0 ≤ max 1 (1 / κ) * E := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hE
  rcases le_or_gt (κ * B) E with hbig | hsmall
  · -- the mean is not small
    refine (hn t ⟨hat, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : B ≤ 1 / κ * E := by rw [one_div, le_inv_mul_iff₀ hκ]; exact hbig
    have h2 : c₁ * B ≤ B := mul_le_of_le_one_left hB0 hc1.le
    linarith
  · have hB : 0 < B := (pos_iff_pos_of_mul_pos (hE.trans_lt hsmall)).1 hκ
    have hnear : WallBack.Near p α ρ θ (t - T) t B f f₀ := ⟨hf.sol, by linarith, hat, hB, by linarith, hn⟩
    refine (hcore hα hnear (by ring) ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
    intro s hs x₀ hx₀
    have hBi : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
    have e : ∀ r (z : Phase), ENNReal.ofReal (WallBack.dn ρ θ B f r z) = ENNReal.ofReal B⁻¹ * ENNReal.ofReal |f r z - eqGas ρ 0 θ z| := fun r z =>
      ENNReal.ofReal_mul hBi
    simp only [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hmean s hs x₀ hx₀) _).trans ?_
    rw [← ENNReal.ofReal_mul hBi]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hB]
    linarith

end DiffusionWaves
