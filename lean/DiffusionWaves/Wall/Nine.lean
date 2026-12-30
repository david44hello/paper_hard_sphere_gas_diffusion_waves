-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseMean
public import DiffusionWaves.Wall.CloseNorm

public import DiffusionWaves.Wall.Korn

import DiffusionWaves.Wall.NineAuxG

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Lemmas 8.6 and 8.8:** at a good time the gas is close to `M` in the mean on unit squares, with the rate `μ^{1/4}`. `μ` bounds all means of the entropy
production over the time before `t`. The bound `R` for the velocities is arbitrary. -/
theorem wall_scales {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {P h R : ℝ} (hP : 0 < P) (hh : 0 ≤ h) (hR : 1 ≤ R) :
    ∃ εR ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 3 * μ ^ (-(1 / 2) : ℝ), (∀ r ∈ Ioc 0 t, wallProd f (t - r) t ≤ ENNReal.ofReal (μ * r)) →
        (∀ t' ∈ Icc (t - 3 * μ ^ (-(1 / 2) : ℝ)) t, mirrorNorm p (fun z => f t' z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal εR) →
          ∀ s ≤ t, t - s ≤ μ ^ (-(1 / 2) : ℝ) → ∀ x₀ ≥ (0 : ℝ),
            (∫⁻ r in Ioo (s - 1) s, ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R, ENNReal.ofReal |f r z - eqGas ρ 0 θ z|) ≤
              ENNReal.ofReal (C * (1 + (t - s)) ^ (1 / 2 : ℝ) * μ ^ (1 / 4 : ℝ)) := by
  obtain ⟨ε, hε, hsmall⟩ := nineSmallNorm hp hρ hθ hR
  obtain ⟨A, hA, U, hU⟩ := nineBallMoments hp hρ hθ hR
  obtain ⟨K, hK, hkorn⟩ := nineKorn
  let J := A * (h + 1) + K * A
  let J' := A * (1 + 5 * (210000 * J))
  let V := (volume (Metric.ball (0 : Vec3) R)).toReal
  let C := max 1 (V + J')
  have hA₀ : 0 < A := by linarith
  have hJ : 0 < J := by unfold J; positivity
  have hJ' : 0 < J' := by unfold J'; positivity
  refine ⟨ε, hε, C, le_max_left _ _, ?_⟩
  intro α f f₀ hα hf μ hμ t ht hgood hnear s hst hts x₀ hx₀
  let L := μ ^ (-(1 / 2) : ℝ)
  let Γ := 1 + (t - s)
  let W := μ * Γ
  let B := Γ ^ (1 / 2 : ℝ) * μ ^ (1 / 4 : ℝ)
  have hΓ : 1 ≤ Γ := by unfold Γ; linarith
  have hμ₀ := hμ.1
  have hΓ₀ : 0 < Γ := by linarith
  have hW : 0 ≤ W := mul_nonneg hμ₀.le hΓ₀.le
  obtain ⟨hL, hB, hWB, hBL⟩ := ninePowers hμ hΓ
  change 1 ≤ L at hL
  change 0 < B at hB
  change W * L = B ^ 2 at hWB
  change 1 ≤ B ^ 2 * L at hBL
  change 3 * L ≤ t at ht
  change t - s ≤ L at hts
  have hadm (r : ℝ) (hr : r ∈ Icc 1 L) :
      (∀ i, MemLp (U f i) 2 (volume.restrict (nineSquare s x₀ r)) ∧
        nineMass (nineSquare s x₀ r) (U f i) ≤ A * (h + 1) * r) ∧
      NineControl (nineSquare s x₀ r) (U f) (A * (W * r)) ∧
      (∫⁻ τ in Ioo (s - r) s,
        ∫⁻ z in Ioo x₀ (x₀ + r) ×ˢ Metric.ball (0 : Vec3) R,
          ENNReal.ofReal ((f τ z - eqGas ρ 0 θ z) ^ 2)) ≤
        ENNReal.ofReal (A * (W * r + ∑ i, nineMass (nineSquare s x₀ r) (U f i))) := by
    have hsr : 0 ≤ s - r := by linarith [hr.2]
    have hr₀ : 0 ≤ r := by linarith [hr.1]
    apply hU α f f₀ hf.sol s x₀ r h (W * r) hsr hx₀ hr.1 hh
      (mul_nonneg hW hr₀)
    · intro τ hτ
      exact nineEntropy hp hρ hθ hα hf τ (by linarith [hτ.1])
    · intro τ hτ
      apply hsmall (f τ)
      apply hnear
      change τ ∈ Icc (t - 3 * L) t
      exact ⟨by linarith [hr.2, hτ.1], by linarith [hτ.2]⟩
    · exact nineProduction hμ₀ hst hr.1 hsr hgood
  have hmass (i : Fin 5) :
      nineMass (nineSquare s x₀ 1) (U f i) ≤ 210000 * (J * B ^ 2) := by
    apply nineScaleMass (k := nineDirection i) hL hW hA hK hh hWB hBL
    · intro r hr
      exact (hadm r hr).1 i
    · intro r hr
      have hr₀ : 0 ≤ r := by linarith [hr.1]
      exact hkorn s x₀ r (A * (W * r)) hr.1
        (mul_nonneg hA₀.le (mul_nonneg hW hr₀)) (U f)
        (fun j => ((hadm r hr).1 j).1) (hadm r hr).2.1 i
  have hsum : (∑ i, nineMass (nineSquare s x₀ 1) (U f i)) ≤
      5 * (210000 * (J * B ^ 2)) := by
    calc
      _ ≤ ∑ _i : Fin 5, 210000 * (J * B ^ 2) :=
        Finset.sum_le_sum fun i _ => hmass i
      _ = _ := by simp
  have hWB' : W ≤ B ^ 2 := by
    calc
      _ ≤ W * L := le_mul_of_one_le_right hW hL
      _ = _ := hWB
  have hquad :
      (∫⁻ τ in Ioo (s - 1) s,
        ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R,
          ENNReal.ofReal ((f τ z - eqGas ρ 0 θ z) ^ 2)) ≤
        ENNReal.ofReal (J' * B ^ 2) := by
    refine (hadm 1 ⟨le_rfl, hL⟩).2.2.trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one]
    calc
      _ ≤ A * (B ^ 2 + 5 * (210000 * (J * B ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hWB' hsum) hA₀.le
      _ = J' * B ^ 2 := by unfold J'; ring
  have hfirst := nineFirstMoment hB hJ'.le (fun τ z => f τ z - eqGas ρ 0 θ z) hquad
  refine hfirst.trans ?_
  apply ENNReal.ofReal_le_ofReal
  change (V + J') * B ≤ C * Γ ^ (1 / 2 : ℝ) * μ ^ (1 / 4 : ℝ)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le

end DiffusionWaves
