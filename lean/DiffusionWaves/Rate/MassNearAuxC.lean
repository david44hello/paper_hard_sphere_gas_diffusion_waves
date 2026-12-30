-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Excess

import Mathlib.Tactic

@[expose] public section

/-!
# For integrable data the excess in every interval is bounded
-/

namespace DiffusionWaves.FB.MN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The integral over a strip is at most the norm in `L¹`. -/
lemma strip_le {G : Phase → ℝ} (hG : Integrable G volume) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    |∫ x in x₁..x₂, ∫ v : Vec3, G (x, v)| ≤ ∫ z : Phase, |G z| := by
  have hG' : Integrable G ((volume : Measure ℝ).prod (volume : Measure Vec3)) := hG
  have h1 : Integrable (fun x : ℝ => ∫ v : Vec3, |G (x, v)|) volume := hG'.norm.integral_prod_left
  have h2 : ∫ z : Phase, |G z| = ∫ x : ℝ, ∫ v : Vec3, |G (x, v)| := integral_prod (fun z : Phase => |G z|) hG'.norm
  rw [intervalIntegral.integral_of_le hx, ← Real.norm_eq_abs, h2]
  calc ‖∫ x in Ioc x₁ x₂, ∫ v : Vec3, G (x, v)‖ ≤ ∫ x in Ioc x₁ x₂, ∫ v : Vec3, |G (x, v)| :=
        norm_integral_le_of_norm_le h1.integrableOn (Eventually.of_forall fun x => norm_integral_le_integral_norm _)
    _ ≤ ∫ x : ℝ, ∫ v : Vec3, |G (x, v)| := setIntegral_le_integral h1 (Eventually.of_forall fun x => integral_nonneg fun v => abs_nonneg _)

/-- A weight of the order two keeps the function integrable. -/
lemma weight_int {D : Phase → ℝ} (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * D z) volume) {P : Vec3 → ℝ} (hP : Continuous P)
    (hPb : ∀ v, |P v| ≤ 1 + ‖v‖ ^ 2) : Integrable (fun z : Phase => D z * P z.2) volume ∧
      ∫ z : Phase, |D z * P z.2| ≤ ∫ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * D z‖ := by
  have hpos : ∀ v : Vec3, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hle : ∀ z : Phase, ‖D z * P z.2‖ ≤ ‖(1 + ‖z.2‖ ^ 2) * D z‖ := fun z => by
    rw [norm_mul, norm_mul, mul_comm, Real.norm_eq_abs (1 + ‖z.2‖ ^ 2), abs_of_pos (hpos z.2)]
    exact mul_le_mul_of_nonneg_right (hPb z.2) (norm_nonneg _)
  have hq : Continuous fun v : Vec3 => P v / (1 + ‖v‖ ^ 2) := hP.div (by fun_prop) fun v => (hpos v).ne'
  have hq' : Continuous fun z : Phase => P z.2 / (1 + ‖z.2‖ ^ 2) := hq.comp continuous_snd
  have he : ∀ z : Phase, (1 + ‖z.2‖ ^ 2) * D z * (P z.2 / (1 + ‖z.2‖ ^ 2)) = D z * P z.2 := fun z => by
    have := (hpos z.2).ne'
    field_simp
  have hm : AEStronglyMeasurable (fun z : Phase => D z * P z.2) volume := by
    simp only [← he]
    exact hi.aestronglyMeasurable.mul hq'.aestronglyMeasurable
  have hG : Integrable (fun z : Phase => D z * P z.2) volume := hi.norm.mono' hm (Eventually.of_forall hle)
  exact ⟨hG, integral_mono hG.norm hi.norm hle⟩

/-- For integrable data the excess in every interval is bounded. -/
theorem excess_bound {f₀ : Phase → ℝ} (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) :
    ∃ K₀ > (0 : ℝ), ExcessBound K₀ f₀ (eqGas 1 0 1) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)‖ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun z => norm_nonneg _
  have key : ∀ P : Vec3 → ℝ, Continuous P → (∀ v, |P v| ≤ 1 + ‖v‖ ^ 2) → ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      |∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - eqGas 1 0 1 (x, v)) * P v| ≤ I + 1 := fun P hP hPb x₁ x₂ hx => by
    obtain ⟨h1, h2⟩ := weight_int hi hP hPb
    have h3 := strip_le h1 hx.le
    rw [← hI] at h2
    exact (h3.trans h2).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨I + 1, by linarith, fun x₁ x₂ hx => ⟨?_, fun i => ?_, ?_⟩⟩
  · have := key (fun _ => 1) continuous_const (fun v => by rw [abs_one]; linarith [sq_nonneg ‖v‖]) x₁ x₂ hx
    simpa only [mul_one] using this
  · refine key (fun v => v i) (by fun_prop) (fun v => ?_) x₁ x₂ hx
    have h1 : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
    nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  · exact key (fun v => ‖v‖ ^ 2) (by fun_prop) (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; linarith) x₁ x₂ hx

end DiffusionWaves.FB.MN
