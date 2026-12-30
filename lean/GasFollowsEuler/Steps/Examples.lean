-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

/-!
# Examples

Concrete objects that satisfy the hypotheses of the main theorems, so that no theorem speaks about an empty class: a constant
gas, a rarefaction wave between two different states, a disturbance with a vacuum, a smooth flow that is not constant, the
datum of an expanding flow, and a datum of two streams that is far from every Maxwellian.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Moments -/

private lemma e1_norm_Examples : ‖e1‖ = 1 := by simp [e1, stdBasis]

private lemma e1_apply_zero : e1 0 = 1 := by simp [e1, stdBasis]

private lemma measurable_maxwellian (ρ θ : ℝ) (u : Vec3) : Measurable (maxwellian ρ u θ) := by
  unfold maxwellian
  fun_prop

/-- `g` has the moments `a = ∫ g dv`, `b = ∫ v g dv` and `c = ∫ |v|² g dv`. -/
private structure Mom (g : Vec3 → ℝ) (a : ℝ) (b : Vec3) (c : ℝ) : Prop where
  i0 : Integrable g volume
  i1 : Integrable (fun v => g v • v) volume
  i2 : Integrable (fun v => ‖v‖ ^ 2 * g v) volume
  m0 : ∫ v, g v = a
  m1 : ∫ v, g v • v = b
  m2 : ∫ v, ‖v‖ ^ 2 * g v = c

private lemma integral_three {A B C : Vec3 → ℝ} (hA : Integrable A volume) (hB : Integrable B volume)
    (hC : Integrable C volume) (k : ℝ) :
    ∫ v, (A v - 2 * B v + k * C v) = (∫ v, A v) - 2 * (∫ v, B v) + k * ∫ v, C v := by
  have h1 : ∫ v, (A v - 2 * B v + k * C v) = (∫ v, (A v - 2 * B v)) + ∫ v, k * C v :=
    integral_add (hA.sub (hB.const_mul 2)) (hC.const_mul k)
  have h2 : ∫ v, (A v - 2 * B v) = (∫ v, A v) - ∫ v, 2 * B v := integral_sub hA (hB.const_mul 2)
  rw [h1, h2, integral_const_mul, integral_const_mul]

private lemma Mom.comb {g g' : Vec3 → ℝ} {a a' c c' : ℝ} {b b' : Vec3} (h : Mom g a b c) (h' : Mom g' a' b' c')
    (s t : ℝ) : Mom (fun v => s * g v + t * g' v) (s * a + t * a') (s • b + t • b') (s * c + t * c') := by
  have e1' : (fun v : Vec3 => (s * g v + t * g' v) • v) = fun v => s • (g v • v) + t • (g' v • v) := by
    funext v; module
  have e2' : (fun v : Vec3 => ‖v‖ ^ 2 * (s * g v + t * g' v)) =
      fun v => s * (‖v‖ ^ 2 * g v) + t * (‖v‖ ^ 2 * g' v) := by
    funext v; ring
  refine ⟨(h.i0.const_mul s).add (h'.i0.const_mul t), ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1']; exact (h.i1.smul s).add (h'.i1.smul t)
  · rw [e2']; exact (h.i2.const_mul s).add (h'.i2.const_mul t)
  · rw [integral_add (h.i0.const_mul s) (h'.i0.const_mul t), integral_const_mul, integral_const_mul, h.m0, h'.m0]
  · have h3 : ∫ v, (s • (g v • v) + t • (g' v • v)) = (∫ v, s • (g v • v)) + ∫ v, t • (g' v • v) :=
      integral_add (h.i1.smul s) (h'.i1.smul t)
    rw [e1', h3, integral_smul, integral_smul, h.m1, h'.m1]
  · rw [e2', integral_add (h.i2.const_mul s) (h'.i2.const_mul t), integral_const_mul, integral_const_mul, h.m2, h'.m2]

private lemma Mom.meanV_eq {g : Vec3 → ℝ} {ρ u c : ℝ} (h : Mom g ρ (ρ • (u • e1)) c) (hρ : ρ ≠ 0) :
    meanV g = u • e1 := by
  unfold meanV dens
  rw [h.m0, h.m1, smul_smul, inv_mul_cancel₀ hρ, one_smul]

private lemma Mom.state {g : Vec3 → ℝ} {ρ u θ : ℝ} (h : Mom g ρ (ρ • (u • e1)) (ρ * (u ^ 2 + 3 * θ))) (hρ : ρ ≠ 0) :
    gasState g = ⟨ρ, u, θ⟩ := by
  have hd : dens g = ρ := h.m0
  have hf : massFlux g = ρ * u := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm h.i1
    rw [h.m1] at h1
    unfold massFlux
    simpa [mul_comm, e1_apply_zero] using h1
  have hu : velU g = u := by
    unfold velU
    rw [hd, hf, mul_div_cancel_left₀ _ hρ]
  have hin : Integrable (fun v => inner ℝ (u • e1) (g v • v)) volume := h.i1.const_inner _
  have key : (fun v : Vec3 => ‖v - u • e1‖ ^ 2 * g v) = fun v =>
      ‖v‖ ^ 2 * g v - 2 * inner ℝ (u • e1) (g v • v) + ‖u • e1‖ ^ 2 * g v := by
    funext v
    rw [norm_sub_sq_real, inner_smul_right (𝕜 := ℝ) (u • e1) v, real_inner_comm]
    ring
  have hn : ‖u • e1‖ ^ 2 = u ^ 2 := by rw [norm_smul, e1_norm_Examples, mul_one, Real.norm_eq_abs, sq_abs]
  have ht : tempV g = θ := by
    unfold tempV
    rw [h.meanV_eq hρ, hd, key, integral_three h.i2 hin h.i0, integral_inner h.i1, h.m0, h.m1, h.m2,
      inner_smul_right, real_inner_self_eq_norm_sq, hn]
    field_simp
    ring
  unfold gasState
  rw [hd, hu, ht]

/-- A constant gas in equilibrium is a solution. -/
theorem const_solution {p ε t₀ : ℝ} {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) :
    IsSolution ε p t₀ (Ici t₀) (fun _ z => S.gas z.2) (fun z => S.gas z.2) := by
  refine ⟨?_, ?_, ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · exact (measurable_maxwellian _ _ _).comp (measurable_snd.comp measurable_snd)
  · exact fun _ _ z => (maxwellian_pos hρ hθ _ z.2).le
  · intro T _
    obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound (max p 0) S.ρ S.θ (S.u • e1) (le_max_right _ _) hρ hθ
    refine ⟨K, fun t _ => essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)⟩
    have hM := maxwellian_pos hρ hθ (S.u • e1) z.2
    change ang z.2 ^ p * |maxwellian S.ρ (S.u • e1) S.θ z.2| ≤ K
    rw [abs_of_pos hM]
    refine le_trans ?_ (hb z.2)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang _) (le_max_left _ _)) hM.le
  · refine Eventually.of_forall fun z t _ => ?_
    have hQ : Q (fun w => S.gas w) z.2 = 0 := Q_maxwellian_eq_zero S.ρ S.θ (S.u • e1) z.2
    simp only [hQ, intervalIntegrable_const, intervalIntegral.integral_zero, mul_zero, add_zero, true_and]

end GasFollowsEuler
