-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepPart1

public import DiffusionWaves.Fluid.SteepInteractionAuxG

public import DiffusionWaves.Fluid.Meetings

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.MeasureTheory.Integral.Prod

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.FieldSimp

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

theorem steep_interaction_on_regular (P : FluidPar) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) {ρ C : ℝ} {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (hent : IsPlusEntropy P 2 ρ C η ξ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ K > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (t₀ b N₀ : ℝ)
      (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ T ∈ Ico t₀ b, ∀ B : ℝ, 0 < B → B ≤ κ → N T ≤ B →
      SteepRegular P F η ξ t₀ T →
      ∀ L : ℝ, 1 ≤ L →
        ∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume t₀ T ∧
          (∀ t ∈ Icc t₀ T, HasDerivAt ψ (v t) t) ∧
          (∀ t ∈ Icc t₀ T, |ψ t| ≤ K * L) ∧
          ∀ t ∈ Icc t₀ T,
            (∫ y, steepDensity P F η ξ t y) ≤ v t +
              K * (L * steepLoss P F t +
                Real.sqrt (steepQ P F t) * Real.sqrt (steepLoss P F t) +
                (B / L + 1 / L ^ 2)) := by
  obtain ⟨D, hD, κ, hκ, hbalance⟩ :=
    steep_one_balance P hC₀ hρ hent he
  obtain ⟨R, hR, hw⟩ := steep_wave_square P
  have hC : 0 < C₀ := by linarith
  let M := R * C₀
  have hM : 0 < M := mul_pos hR hC
  let K := D ^ 2 * (4 + 3 * M)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨2 * K, by positivity, κ, hκ, ?_⟩
  intro t₀ b N₀ N Δ F h T hT B hB hBκ hN hreg L hL
  have hl : 0 < L := by linarith
  have hside : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume t₀ T ∧
        (∀ t ∈ Icc t₀ T, HasDerivAt ψ (v t) t) ∧
        ∀ t ∈ Icc t₀ T,
          Integrable (steepSide P F η ξ σ t) volume ∧
          |ψ t| ≤ K * L ∧
          (∫ y, steepSide P F η ξ σ t y) ≤ v t +
            K * (L * steepLoss P F t +
              Real.sqrt (steepQ P F t) * Real.sqrt (steepLoss P F t) +
              (B / L + 1 / L ^ 2)) := by
    intro σ hσ
    obtain ⟨ψ, v, hv, hder, htrace⟩ :=
      hbalance t₀ b N₀ N Δ F h T hT B hB hBκ hN hreg L hL σ hσ
    refine ⟨ψ, v, hv, hder, ?_⟩
    intro t ht
    obtain ⟨hd, hdG, u, hu, huM, hmu⟩ :=
      steep_slice_budget P hR hw h hT hreg ht
    obtain ⟨hi, hp, hv'⟩ :=
      steep_trace_estimate P F η ξ hD hB hL hM
        (hreg.fourth t ht) hd hdG hu huM hmu (htrace t ht)
    refine ⟨hi, hp.trans ?_, hv'⟩
    unfold K
    apply mul_le_mul_of_nonneg_right _ hl.le
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
  obtain ⟨ψ₁, v₁, hv₁, hd₁, h₁⟩ := hside 1 (Or.inl rfl)
  obtain ⟨ψ₂, v₂, hv₂, hd₂, h₂⟩ := hside (-1) (Or.inr rfl)
  refine ⟨fun t => ψ₁ t + ψ₂ t, fun t => v₁ t + v₂ t,
    hv₁.add hv₂, ?_, ?_, ?_⟩
  · intro t ht
    exact (hd₁ t ht).add (hd₂ t ht)
  · intro t ht
    refine (abs_add_le _ _).trans ?_
    linarith only [(h₁ t ht).2.1, (h₂ t ht).2.1]
  · intro t ht
    rw [steep_side_sum P F η ξ t, integral_add (h₁ t ht).1 (h₂ t ht).1]
    linarith only [(h₁ t ht).2.2, (h₂ t ht).2.2]

end SteepWork

end DiffusionWaves
