-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

@[expose] public section

/-!
# An inequality between real numbers
-/

namespace DiffusionWaves.FB.EN

/-- The inequality between products and squares. -/
lemma young {x y t E : ℝ} (ht : 0 < t) (h : y ^ 2 ≤ E) : |x * y| ≤ t * x ^ 2 + E / (4 * t) := by
  have h1 : |x * y| ≤ t * x ^ 2 + y ^ 2 / (4 * t) := by
    have e : t * x ^ 2 + y ^ 2 / (4 * t) - x * y = (2 * t * x - y) ^ 2 / (4 * t) := by field_simp; ring
    have e' : t * x ^ 2 + y ^ 2 / (4 * t) + x * y = (2 * t * x + y) ^ 2 / (4 * t) := by field_simp; ring
    have p1 : 0 ≤ (2 * t * x - y) ^ 2 / (4 * t) := by positivity
    have p2 : 0 ≤ (2 * t * x + y) ^ 2 / (4 * t) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h2 : y ^ 2 / (4 * t) ≤ E / (4 * t) := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
/-- The sign of the form, as an inequality between real numbers. -/
lemma quad_alg {k₅ k₆ k₇ k₈ : ℝ} (h5 : 0 < k₅) (h6 : 0 < k₆) (h7 : 0 < k₇) (h8 : 0 < k₈) : ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (α β₀ β₁ β₂ δ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ s₅ s₆ s₇ s₈ E : ℝ), r₁ ^ 2 ≤ E → r₂ ^ 2 ≤ E → r₃ ^ 2 ≤ E → r₄ ^ 2 ≤ E → r₅ ^ 2 ≤ E → r₆ ^ 2 ≤ E →
      r₇ ^ 2 ≤ E → r₈ ^ 2 ≤ E → s₅ ^ 2 ≤ E → s₆ ^ 2 ≤ E → s₇ ^ 2 ≤ E → s₈ ^ 2 ≤ E →
      c * (α ^ 2 + β₀ ^ 2 + β₁ ^ 2 + β₂ ^ 2 + (6 * δ) ^ 2) - C * E ≤
        ε * ((α + 2 * δ + r₁) * α - β₀ * β₀) + ((k₅ * β₀ + r₅) * β₀ - (α + 2 * δ + r₁) * s₅) + ((k₆ * β₁ + r₆) * β₁ - r₂ * s₆) +
          ((k₇ * β₂ + r₇) * β₂ - r₃ * s₇) + ((k₈ * δ + r₈) * (6 * δ) - (2 * β₀ + r₄) * s₈) := by
  set κ := min (min k₅ k₆) (min k₇ (min k₈ 1)) with hκ
  have k0 : 0 < κ := by positivity
  have a5 : κ ≤ k₅ := (min_le_left _ _).trans (min_le_left _ _)
  have a6 : κ ≤ k₆ := (min_le_left _ _).trans (min_le_right _ _)
  have a7 : κ ≤ k₇ := (min_le_right _ _).trans (min_le_left _ _)
  have a8 : κ ≤ k₈ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a1 : κ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set ε := κ / 8 with hε
  have e0 : 0 < ε := by positivity
  refine ⟨ε, e0, ε / 72, by positivity, 2 * ε + 1 / (4 * (κ / 8)) + 1 / (4 * (ε / 8)) + 4 / (4 * (κ / 8)) + 1 + (1 / (4 * (κ / 8)) + 1) +
    (1 / (4 * (κ / 8)) + 1) + 36 / (4 * (κ / 8)) + 4 / (4 * (κ / 8)) + 1, by positivity, ?_⟩
  intro α β₀ β₁ β₂ δ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ s₅ s₆ s₇ s₈ E h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ g₅ g₆ g₇ g₈
  have hE : 0 ≤ E := (sq_nonneg _).trans h₁
  have t1 := abs_le.mp (young (x := α) (y := r₁) (t := 1 / 8) (by norm_num) h₁)
  rw [show E / (4 * (1 / 8)) = 2 * E by ring] at t1
  have t2 := abs_le.mp (young (x := β₀) (y := r₅) (t := κ / 8) (by positivity) h₅)
  have t3 := abs_le.mp (young (x := α) (y := s₅) (t := ε / 8) (by positivity) g₅)
  have t4 := abs_le.mp (young (x := δ) (y := 2 * s₅) (E := 4 * E) (t := κ / 8) (by positivity) (by rw [mul_pow]; linarith))
  have t5 : |r₁ * s₅| ≤ E := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r₁ + s₅), sq_nonneg (r₁ - s₅)]
  have t6 := abs_le.mp (young (x := β₁) (y := r₆) (t := κ / 8) (by positivity) h₆)
  have t7 : |r₂ * s₆| ≤ E := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r₂ + s₆), sq_nonneg (r₂ - s₆)]
  have t8 := abs_le.mp (young (x := β₂) (y := r₇) (t := κ / 8) (by positivity) h₇)
  have t9 : |r₃ * s₇| ≤ E := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r₃ + s₇), sq_nonneg (r₃ - s₇)]
  have t10 := abs_le.mp (young (x := δ) (y := 6 * r₈) (E := 36 * E) (t := κ / 8) (by positivity) (by rw [mul_pow]; linarith))
  have t11 := abs_le.mp (young (x := β₀) (y := 2 * s₈) (E := 4 * E) (t := κ / 8) (by positivity) (by rw [mul_pow]; linarith))
  have t12 : |r₄ * s₈| ≤ E := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r₄ + s₈), sq_nonneg (r₄ - s₈)]
  have t5 := abs_le.mp t5
  have t7 := abs_le.mp t7
  have t9 := abs_le.mp t9
  have t12 := abs_le.mp t12
  have u1 : ε * (α ^ 2 / 2 - 2 * δ ^ 2) ≤ ε * (α * α + 2 * δ * α) := by gcongr; nlinarith [sq_nonneg (α + 2 * δ)]
  have u2 : ε * (-(1 / 8 * α ^ 2) - 2 * E) ≤ ε * (α * r₁) := by gcongr; linarith [t1.1]
  have u3 : κ * β₀ ^ 2 ≤ k₅ * β₀ ^ 2 := by gcongr
  have u4 : κ * β₁ ^ 2 ≤ k₆ * β₁ ^ 2 := by gcongr
  have u5 : κ * β₂ ^ 2 ≤ k₇ * β₂ ^ 2 := by gcongr
  have u6 : κ * δ ^ 2 ≤ k₈ * δ ^ 2 := by gcongr
  have p1 := mul_nonneg k0.le (sq_nonneg β₀)
  have p2 := mul_nonneg k0.le (sq_nonneg β₁)
  have p3 := mul_nonneg k0.le (sq_nonneg β₂)
  have p4 := mul_nonneg k0.le (sq_nonneg δ)
  have p5 := mul_nonneg e0.le (sq_nonneg α)
  have id : ε * ((α + 2 * δ + r₁) * α - β₀ * β₀) + ((k₅ * β₀ + r₅) * β₀ - (α + 2 * δ + r₁) * s₅) + ((k₆ * β₁ + r₆) * β₁ - r₂ * s₆) +
      ((k₇ * β₂ + r₇) * β₂ - r₃ * s₇) + ((k₈ * δ + r₈) * (6 * δ) - (2 * β₀ + r₄) * s₈) =
      ε * (α * α + 2 * δ * α) + ε * (α * r₁) - ε * β₀ ^ 2 + k₅ * β₀ ^ 2 + β₀ * r₅ - α * s₅ - δ * (2 * s₅) - r₁ * s₅ + k₆ * β₁ ^ 2 + β₁ * r₆ -
      r₂ * s₆ + k₇ * β₂ ^ 2 + β₂ * r₇ - r₃ * s₇ + 6 * (k₈ * δ ^ 2) + δ * (6 * r₈) - β₀ * (2 * s₈) - r₄ * s₈ := by ring
  rw [id]
  have k8 : 0 ≤ k₈ * δ ^ 2 := by positivity
  have v1 : ε * (α ^ 2 / 2 - 2 * δ ^ 2) = 1 / 2 * (ε * α ^ 2) - 2 * (ε * δ ^ 2) := by ring
  have v2 : ε * (-(1 / 8 * α ^ 2) - 2 * E) = -(1 / 8 * (ε * α ^ 2)) - 2 * (ε * E) := by ring
  have v3 : ∀ x : ℝ, κ / 8 * x = ε * x := fun x => rfl
  have v4 : ε / 8 * α ^ 2 = 1 / 8 * (ε * α ^ 2) := by ring
  have v5 : ∀ x : ℝ, κ * x = 8 * (ε * x) := fun x => by rw [hε]; ring
  have v6 : ε / 72 * (α ^ 2 + β₀ ^ 2 + β₁ ^ 2 + β₂ ^ 2 + (6 * δ) ^ 2) =
    1 / 72 * (ε * α ^ 2) + 1 / 72 * (ε * β₀ ^ 2) + 1 / 72 * (ε * β₁ ^ 2) + 1 / 72 * (ε * β₂ ^ 2) + 1 / 2 * (ε * δ ^ 2) := by ring
  rw [v1] at u1
  rw [v2] at u2
  rw [v3] at t2 t4 t6 t8 t10 t11
  rw [v4] at t3
  rw [v5] at u3 u4 u5 u6 p1 p2 p3 p4
  rw [v6]
  have d1 : ∀ m : ℝ, m * E / (4 * ε) = m * (E / (4 * ε)) := fun m => by ring
  rw [show κ / 8 = ε from rfl] at *
  rw [d1] at t4 t10 t11
  set A₁ := E / (4 * ε)
  set A₂ := E / (4 * (ε / 8))
  have eC : (2 * ε + 1 / (4 * ε) + 1 / (4 * (ε / 8)) + 4 / (4 * ε) + 1 + (1 / (4 * ε) + 1) +
    (1 / (4 * ε) + 1) + 36 / (4 * ε) + 4 / (4 * ε) + 1) * E = 2 * (ε * E) + 47 * A₁ + A₂ + 4 * E := by
    simp only [A₁, A₂]; ring
  rw [eC]
  linarith only [t2.1, t3.2, t4.2, t5.2, t6.1, t7.2, t8.1, t9.2, t10.1, t11.2, t12.2, u1, u2, u3, u4, u5, u6, p1, p2, p3, p4, p5, k8]

end DiffusionWaves.FB.EN
