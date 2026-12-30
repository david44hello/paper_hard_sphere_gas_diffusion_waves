-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxH

public import DiffusionWaves.Fluid.BackExistsAuxP

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

/-- The density exists for a smooth `β` whose derivatives are bounded. -/
theorem exists_density {Ds bs T t y₀ : ℝ} (hD : 0 < Ds) (hT : T < t) {β : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIT : Icc T t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    (hb : ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |(dt^[m] (dy^[j] β)) s y| ≤ B) : ∃ ψ, BackDensity Ds bs T t y₀ β ψ := by
  obtain ⟨B, hB⟩ := hb 0 0
  obtain ⟨B', hB'⟩ := hb 0 1
  have hb₀ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ B := by
    simpa using hB
  have hb₁ : ∀ s ∈ Icc T t, ∀ y, |dy β s y| ≤ B' := by
    simpa using hB'
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hb₀ T ⟨le_rfl, hT.le⟩ 0)
  have hB₁ : 0 ≤ B' := (abs_nonneg _).trans (hb₁ T ⟨le_rfl, hT.le⟩ 0)
  obtain ⟨b, hc, hbound, he⟩ := back_extend (bs := bs) hT hIT hβ hb₀
  obtain ⟨δ, hδ, hsmall⟩ := exists_backStep hD (|bs| + B)
  let A : BackData := {
    D := Ds
    T := T
    t := t
    y₀ := y₀
    B := |bs| + B
    δ := δ
    b := b
    hD := hD
    hT := hT
    hB := add_nonneg (abs_nonneg _) hB₀
    hδ := hδ
    hb := hc
    bound := hbound
    small := hsmall
  }
  have hm : Measurable (backSum A) :=
    Measurable.tsum (backTerm_measurable A)
  have hw := backSum_decay A
  obtain ⟨hsmooth, hdec, heq⟩ :=
    back_mild_regular A (bs := bs) hI hIT hβ hb he (backSum A) hm hw (backSum_mild A)
  obtain ⟨C, hC, hcw⟩ := hw
  obtain ⟨C', hc'⟩ := hdec
  have hfinal : backSolution A t = heatOne y₀ := backSum_final A
  have hbnd : ∀ s ∈ Icc T t, ∀ y, |bs + β s y| ≤ |bs| + B := by
    intro s hs y
    rw [← he s hs y]
    exact hbound _
  have hpos : ∀ s ∈ Icc T t, ∀ y, 0 < backSolution A s y :=
    back_strict_pos hD hT (back_beta_differentiable hI hIT hβ)
      (add_nonneg (abs_nonneg bs) hB₀) hB₁ hC hbnd hb₁
      hsmooth.continuousOn hcw hfinal heq
  refine ⟨backSolution A, hsmooth, hpos, ?_, ?_, ?_, hfinal⟩
  · intro s hs
    exact backSum_mass A s hs
  · refine ⟨C + C', ?_⟩
    intro s hs y
    have h₁ : backSolution A s y ≤ C * Real.exp (-|y|) :=
      (le_abs_self _).trans (hcw s hs y)
    have h₂ : |dy (backSolution A) s y| + |(dy^[2] (backSolution A)) s y| ≤
        C' * Real.exp (-|y|) := hc' s hs y
    rw [add_mul]
    linarith
  · intro s hs y
    exact (heq s hs y).2.2.2

end DiffusionWaves.BackExists
