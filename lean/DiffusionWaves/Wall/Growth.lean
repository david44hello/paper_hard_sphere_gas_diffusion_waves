-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Collisions

public import DiffusionWaves.Wall.LocalExistence
public import DiffusionWaves.Wall.Restart
public import DiffusionWaves.Wall.Glue

public import DiffusionWaves.Wall.GrowthAuxStep

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Theorem 8.1, the bound.** The numbers do not depend on `α`. First the growth in bounded times, then the bound for all times. -/
theorem wall_growth {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {h T : ℝ} (hh : 0 ≤ h) (hT : 0 < T) :
    ∃ Γ ≥ (1 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ →
      ∀ a t, 0 ≤ a → a ≤ t → t ≤ S → t ≤ a + T → mirrorNorm p (f t) ≤ ENNReal.ofReal Γ * (mirrorNorm p (f a) + 1) := by
  obtain ⟨τ, hτ, Γ, hΓ, hs⟩ := wall_growth_short hp hρ hθ hh
  obtain ⟨N, hN⟩ := exists_nat_ge (T / τ)
  have hG : (1 : ℝ) ≤ Γ + 1 := by linarith
  have hτ0 : 0 ≤ τ := hτ.1.le
  refine ⟨(Γ + 1) ^ N, one_le_pow₀ hG, fun α P S f f₀ hα hf => ?_⟩
  have key : ∀ n : ℕ, ∀ a t, 0 ≤ a → a ≤ t → t ≤ S → t ≤ a + n * τ →
      mirrorNorm p (f t) + 1 ≤ ENNReal.ofReal ((Γ + 1) ^ n) * (mirrorNorm p (f a) + 1) := by
    intro n
    induction n with
    | zero =>
      intro a t ha hat _ h
      have he : t = a := le_antisymm (by simpa using h) hat
      rw [he]; simp
    | succ n ih =>
      intro a t ha hat htS h
      have hn : 0 ≤ (n : ℝ) * τ := mul_nonneg n.cast_nonneg hτ0
      rcases le_total t (a + n * τ) with h1 | h1
      · refine (ih a t ha hat htS h1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        exact pow_le_pow_right₀ hG n.le_succ
      · have h2 := ih a (a + n * τ) ha (by linarith) (h1.trans htS) le_rfl
        have h3 := hs α P S f f₀ hα hf (a + n * τ) t (by linarith) h1 htS (by push_cast at h; linarith)
        calc mirrorNorm p (f t) + 1 ≤ ENNReal.ofReal Γ * (mirrorNorm p (f (a + n * τ)) + 1) + (mirrorNorm p (f (a + n * τ)) + 1) :=
              add_le_add h3 le_add_self
          _ = ENNReal.ofReal (Γ + 1) * (mirrorNorm p (f (a + n * τ)) + 1) := by
              rw [ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
          _ ≤ ENNReal.ofReal (Γ + 1) * (ENNReal.ofReal ((Γ + 1) ^ n) * (mirrorNorm p (f a) + 1)) := mul_le_mul_right h2 _
          _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), ← pow_succ']
  intro a t ha hat htS htT
  refine le_self_add.trans (key N a t ha hat htS (htT.trans ?_))
  have := (div_le_iff₀ hτ.1).1 hN
  linarith

end DiffusionWaves
