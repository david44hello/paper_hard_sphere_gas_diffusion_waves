-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateCross

public import DiffusionWaves.Fluid.EnergyZero

public import DiffusionWaves.Fluid.CrossZeroAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- **Lemma 7.4 (i):** for late times the other waves do not matter on the way of the wave `r_+`. -/
theorem cross_zero {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) : ∃ κ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ T₁ ≥ T, ∀ T' ≥ T₁, ∀ t > T', ∀ (y₀ : ℝ) (β ψ : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T' t ×ˢ univ) → (∀ s ∈ Icc T' t, ∀ y, |β s y| ≤ κ) →
        BackDensity P.D (Real.sqrt P.γ) T' t y₀ β ψ → (∫⁻ s in Icc T' t, ∫⁻ y, ENNReal.ofReal
          (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤ ENNReal.ofReal η := by
  have hC : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hD : 0 < P.D := by
    have h₁ := P.μ₁_pos
    have h₂ := mul_pos (sub_pos.mpr P.one_lt_γ) P.α_pos
    unfold FluidPar.D
    linarith
  obtain ⟨κ, hκ, T₀, _, A, hA, hmain⟩ := cross_small P hC hD
  refine ⟨κ, hκ, fun η hη => ?_⟩
  have hδ : 0 < η / A := div_pos hη hA
  obtain ⟨T₁, h₁⟩ := eventually_atTop.mp ((energy_zero hF hs).eventually (gt_mem_nhds hδ))
  obtain ⟨T₂, hT₂, h₂⟩ := cz_tail (hF.J_total.trans_lt ENNReal.ofReal_lt_top) hδ
  obtain ⟨T₃, hT₃, h₃⟩ := cz_tail (hF.meet.trans_lt ENNReal.ofReal_lt_top) hδ
  refine ⟨max (max T₀ T₁) (max T₂ T₃), hT₂.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro T' hT' t ht y₀ β ψ hβ hb hψ
  have k₀ : T₀ ≤ T' := (le_max_left _ _).trans ((le_max_left _ _).trans hT')
  have k₁ : T₁ ≤ T' := (le_max_right _ _).trans ((le_max_left _ _).trans hT')
  have k₂ : T₂ ≤ T' := (le_max_left _ _).trans ((le_max_right _ _).trans hT')
  have k₃ : T₃ ≤ T' := (le_max_right _ _).trans ((le_max_right _ _).trans hT')
  have h := hmain T' t y₀ (η / A) F Jst β ψ k₀ ((hF.mono (le_max_right 1 C)).later (hT₂.trans k₂)) ht hδ
    (fun s hs' => (h₁ s (k₁.trans hs')).le) (h₂ T' k₂) (h₃ T' k₃) hβ hb hψ
  rwa [mul_div_cancel₀ _ hA.ne'] at h

end DiffusionWaves
