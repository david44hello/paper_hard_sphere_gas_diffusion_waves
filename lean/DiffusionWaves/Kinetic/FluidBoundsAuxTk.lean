-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTj

import Mathlib.Tactic

@[expose] public section

/-!
# The facts about one solution

They follow from the energy estimates and from the bound of the supremum by the mean dissipation.
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

lemma le_ofReal_min {q : ℝ≥0∞} {x y : ℝ} (hx : q ≤ ENNReal.ofReal x) (hy : q ≤ ENNReal.ofReal y) : q ≤ ENNReal.ofReal (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

lemma le_mul_min {q K x y : ℝ} (hx : q ≤ K * x) (hy : q ≤ K * y) : q ≤ K * min x y := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

lemma root_four {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (h : x ≤ y ^ 4) : x ^ (1 / 4 : ℝ) ≤ y := by
  refine (Real.rpow_le_rpow hx h (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num

/-- **The facts about one solution.** The constant `c₄` is `e^{-2} Cs^{-4}`. -/
theorem cx_of {CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hG : Gs p ε a b f f₀) (hS : Split p γ C₀ ε a b f d₁ g s) (hE : EB CE c₂ γ a b g s) (hc₂ : 0 < c₂) (hcγ : c₂ ≤ γ) (hγ1 : γ < 1)
    (hC₀ : 1 ≤ C₀) (hCs : 1 ≤ Cs) (hK₁ : 3 * Cs ≤ K₁) (hK₁' : C₀ ≤ K₁) (hε1 : ε ≤ 1) (ht₀ : t₀ ∈ Ico (a + 2) b) (hN₀ : N₀ ∈ Ioo (0 : ℝ) 1)
    (hm : mBar c₂ a g t₀ ≤ (Real.exp 2 * Cs ^ 4)⁻¹ * N₀ ^ 4)
    (sup1 : ∀ t ∈ Ico a b, dist p f t ≤ ENNReal.ofReal (Cs * mBar c₂ a g t ^ (1 / 4 : ℝ)) ∧
      ∀ x v, ang v ^ 4 * |g t x v| ≤ Cs * mBar c₂ a g t ^ (1 / 4 : ℝ))
    (sup2 : ∀ t₁ ∈ Ico a b, ∀ t ∈ Ico t₁ b, ∀ B₁ B : ℝ, 0 ≤ B₁ → 0 ≤ B → (∀ x v, ang v ^ 4 * |g t₁ x v| ≤ B₁) →
      (∀ r ∈ Icc t₁ t, dist p f r ≤ ENNReal.ofReal B ∨ ∀ x, vsq 0 (g r x) ≤ B ^ 2) →
        ∀ x v, ang v ^ 4 * |g t x v| ≤ Cs * (B₁ + B + Real.exp (-(γ * (t₁ - a))))) :
    Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s (Nf (dist p f) N₀ t₀) := by
  have hN0 := hN₀.1
  have hN1 := hN₀.2
  have hCs0 : 0 < Cs := by linarith
  have hat : a ≤ t₀ - 2 := by linarith [ht₀.1]
  have ht₀a : t₀ ∈ Ico a b := ⟨by linarith, ht₀.2⟩
  have hD0 := (hE.tot t₀ ht₀a).1
  have hq : ∀ t ∈ Ico t₀ b, dist p f t ≤ ENNReal.ofReal ε := fun t ht => hG.near t ⟨by linarith [ht.1], ht.2⟩
  have e4 : (Real.exp 2 * Cs ^ 4)⁻¹ * N₀ ^ 4 = Real.exp (-2) * (N₀ / Cs) ^ 4 := by
    rw [Real.exp_neg, div_pow]
    field_simp
  -- the times before `t₀`
  have mb : ∀ r ∈ Icc (t₀ - 2) t₀, 0 ≤ mBar c₂ a g r ∧ mBar c₂ a g r ≤ (N₀ / Cs) ^ 4 := fun r hr => by
    have har : a ≤ r := hat.trans hr.1
    have m0 : 0 ≤ mBar c₂ a g r := (Real.exp_pos _).le.trans (mbase har)
    refine ⟨m0, ?_⟩
    have h1 := (mback hc₂.le har hr.2 hD0).1.trans hm
    rw [e4] at h1
    have h2 : Real.exp (-2) * mBar c₂ a g r ≤ Real.exp (-(c₂ * (t₀ - r))) * mBar c₂ a g r := by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) m0
      nlinarith [hr.1, hr.2]
    exact le_of_mul_le_mul_left (h2.trans h1) (Real.exp_pos _)
  have back : ∀ r ∈ Icc (t₀ - 2) t₀, dist p f r ≤ ENNReal.ofReal N₀ ∧ ∀ x v, ang v ^ 4 * |g r x v| ≤ N₀ := fun r hr => by
    obtain ⟨m0, m1⟩ := mb r hr
    have h1 : Cs * mBar c₂ a g r ^ (1 / 4 : ℝ) ≤ N₀ := by
      calc Cs * mBar c₂ a g r ^ (1 / 4 : ℝ) ≤ Cs * (N₀ / Cs) := mul_le_mul_of_nonneg_left (root_four (by positivity) m0 m1) hCs0.le
        _ = N₀ := by field_simp
    obtain ⟨s1, s2⟩ := sup1 r ⟨hat.trans hr.1, hr.2.trans_lt ht₀.2⟩
    exact ⟨s1.trans (ENNReal.ofReal_le_ofReal h1), fun x v => (s2 x v).trans h1⟩
  have hge : ∀ t ∈ Ico t₀ b, N₀ ≤ Nf (dist p f) N₀ t₀ t := fun t ht => Nf_ge hq ht
  have hnorm : ∀ t ∈ Ico t₀ b, ∀ r ∈ Icc (t₀ - 2) t, dist p f r ≤ ENNReal.ofReal (Nf (dist p f) N₀ t₀ t) := fun t ht r hr => by
    by_cases h : r ≤ t₀
    · exact (back r ⟨hr.1, h⟩).1.trans (ENNReal.ofReal_le_ofReal (hge t ht))
    · exact Nf_bd hq hN0.le ht ⟨(not_le.mp h).le, hr.2⟩
  have hCs4 : (Real.exp 2 * Cs ^ 4)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hCs))
  have hexp : Real.exp (-(γ * (t₀ - 2 - a))) ≤ N₀ := by
    have h1 : Real.exp (-(γ * (t₀ - 2 - a))) ≤ Real.exp (-(c₂ * (t₀ - 2 - a))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcγ (by linarith)))
    refine h1.trans ((mbase hat).trans ((mb (t₀ - 2) ⟨le_rfl, by linarith⟩).2.trans ?_))
    have h2 : N₀ / Cs ≤ N₀ := div_le_self hN0.le hCs
    calc (N₀ / Cs) ^ 4 ≤ N₀ ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ ≤ N₀ ^ 1 := pow_le_pow_of_le_one hN0.le hN1.le (by norm_num)
      _ = N₀ := pow_one _
  refine ⟨hG, hS, hE, hc₂, hcγ, hγ1, hC₀, by linarith, ht₀, hN₀, ?_, Nf_mono hq, Nf_start hq ht₀.2 (back t₀ ⟨by linarith, le_rfl⟩).1, fun t ht => ?_, hge,
    fun t ht r hr => ?_, fun t ht r hr x => ?_, fun t ht B hB h => Nf_min hB h, sup2⟩
  · exact hm.trans (mul_le_of_le_one_left (by positivity) hCs4)
  · exact (Nf_le hq ht).trans (max_le hN1.le hε1)
  · exact le_ofReal_min (hnorm t ht r hr) (hG.near r ⟨hat.trans hr.1, hr.2.trans_lt ht.2⟩)
  · have hra : r ∈ Ico a b := ⟨hat.trans hr.1, hr.2.trans_lt ht.2⟩
    have hN := hge t ht
    have h1 := sup2 (t₀ - 2) ⟨hat, by linarith [ht₀.2]⟩ r ⟨hr.1, hra.2⟩ N₀ (Nf (dist p f) N₀ t₀ t) hN0.le (hN0.le.trans hN)
      (back (t₀ - 2) ⟨le_rfl, by linarith⟩).2 fun r' hr' => Or.inl (hnorm t ht r' ⟨hr'.1, hr'.2.trans hr.2⟩)
    refine ⟨g_meas hS r x, fun v => ?_⟩
    have h2 : ang v ^ 4 * |g r x v| ≤ K₁ * min (Nf (dist p f) N₀ t₀ t) ε := by
      refine le_mul_min ?_ ?_
      · refine (h1 x v).trans ?_
        calc Cs * (N₀ + Nf (dist p f) N₀ t₀ t + Real.exp (-(γ * (t₀ - 2 - a)))) ≤ Cs * (3 * Nf (dist p f) N₀ t₀ t) :=
              mul_le_mul_of_nonneg_left (by linarith) hCs0.le
          _ = 3 * Cs * Nf (dist p f) N₀ t₀ t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hK₁ (hN0.le.trans hN)
      · exact (hS.g_sup r hra x v).trans (mul_le_mul_of_nonneg_right hK₁' hG.hε)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (ang_pos v) 4), mul_comm]
    exact h2

end DiffusionWaves.FT
