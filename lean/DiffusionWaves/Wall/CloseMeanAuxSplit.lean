-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseMeanAuxGas

import Mathlib.Tactic

@[expose] public section

/-!
# The parts of the integral over a bounded interval

The interval `(x₀, x₀ + L)` is cut at `x₀ + l R`, and the velocities at `|v| = R`.
-/

namespace DiffusionWaves.CloseMean

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.GoodTimesAux

open scoped ENNReal Topology

/-- A short interval contributes little. -/
lemma short_part {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {a b : ℝ} (hab : a ≤ b) {d : Phase → ℝ}
    (hd : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d z| ≤ A) :
    (∫⁻ z in Ioc a b ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |d z|)) ≤
      ENNReal.ofReal ((b - a) * (A * ∫ v : Vec3, ang v ^ (-4 : ℝ))) := by
  have hm4 : Measurable (fun v : Vec3 => ENNReal.ofReal (A * ang v ^ (-4 : ℝ))) :=
    ((measurable_ang'.pow_const _).const_mul _).ennreal_ofReal
  calc (∫⁻ z in Ioc a b ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |d z|))
      ≤ ∫⁻ z in Ioc a b ×ˢ (univ : Set Vec3), ENNReal.ofReal (A * ang z.2 ^ (-4 : ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hd] with z hz
        refine ENNReal.ofReal_le_ofReal ?_
        have ha := ang_pos z.2
        have h2 := core_weight_unwrap hz
        calc ang z.2 ^ 2 * |d z| ≤ ang z.2 ^ 2 * (A * ang z.2 ^ (-p)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = A * ang z.2 ^ (2 - p) := by
              rw [← Real.rpow_two, show ang z.2 ^ (2 : ℝ) * (A * ang z.2 ^ (-p)) = A * (ang z.2 ^ (2 : ℝ) * ang z.2 ^ (-p)) by ring,
                ← Real.rpow_add ha, ← sub_eq_add_neg]
          _ ≤ A * ang z.2 ^ (-4 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_ang _) (by linarith)) hA
    _ = ENNReal.ofReal (b - a) * ∫⁻ v, ENNReal.ofReal (A * ang v ^ (-4 : ℝ)) := by
        have hs := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Ioc a b)) (ν := (volume : Measure Vec3))
          (f := fun _ => 1) aemeasurable_const hm4.aemeasurable
        simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc] at hs
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact hs
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (core_int_four.const_mul _)
          (Eventually.of_forall fun v => mul_nonneg hA (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul,
          ← ENNReal.ofReal_mul (by linarith)]

/-- The main part in the new variables. -/
lemma main_part {p α ρ θ τ l x₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1)
    (hl : 0 < l) (hτ : 1 ≤ τ) {R L : ℝ} (hR : 0 ≤ R) :
    (∫⁻ z in Ioc (x₀ + l * R) (x₀ + L) ×ˢ {v : Vec3 | ‖v‖ ≤ R}, ENNReal.ofReal (ang z.2 ^ 2 * |f τ z - eqGas ρ 0 θ z|)) ≤
      ∫⁻ z in Ioc R (L / l) ×ˢ {v : Vec3 | ‖v‖ ≤ R}, ENNReal.ofReal (ang z.2 ^ 2 * |cut f τ l x₀ 1 z - maxwellian ρ 0 θ z.2|) := by
  let B : Set Phase := Ioc (x₀ + l * R) (x₀ + L) ×ˢ {v : Vec3 | ‖v‖ ≤ R}
  let E : Set Phase := Ioc R (L / l) ×ˢ {v : Vec3 | ‖v‖ ≤ R}
  have hv : MeasurableSet {v : Vec3 | ‖v‖ ≤ R} := measurableSet_le measurable_norm measurable_const
  have hB : MeasurableSet B := measurableSet_Ioc.prod hv
  have hE : MeasurableSet E := measurableSet_Ioc.prod hv
  let F : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (ang z.2 ^ 2 * |f τ z - eqGas ρ 0 θ z|)
  have hF : Measurable F := (((measurable_ang'.comp measurable_snd).pow_const 2).mul
    (core_meas_abs ((meas_f_time hf.meas τ).sub (eqGas_meas ρ θ)))).ennreal_ofReal
  have h1 : (∫⁻ z in B, F z) ≤ ENNReal.ofReal l⁻¹ * ∫⁻ z in B, F z := by
    refine le_mul_of_one_le_left bot_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hl).mpr hl1)
  refine h1.trans ?_
  rw [← lintegral_indicator hB, ← scal_int hl x₀ (hF.indicator hB), ← lintegral_indicator hE]
  refine lintegral_mono fun z => ?_
  by_cases hz : scal x₀ l z ∈ B
  · have hz1 : x₀ + l * R < x₀ + l * z.1 := hz.1.1
    have hz2 : x₀ + l * z.1 ≤ x₀ + L := hz.1.2
    have h2 : R < z.1 := lt_of_mul_lt_mul_left (by linarith) hl.le
    have h3 : z ∈ E := ⟨⟨h2, by rw [le_div_iff₀ hl]; linarith⟩, hz.2⟩
    rw [indicator_of_mem hz, indicator_of_mem h3, cut_eq hf hl1 hl hτ ⟨zero_le_one, le_rfl⟩ (hR.trans_lt h2),
      show τ - l + l * 1 = τ by ring]
    exact le_rfl
  · rw [indicator_of_notMem hz]; exact bot_le

/-- The three parts. -/
lemma three_parts (x₀ L R b : ℝ) (F : Phase → ℝ≥0∞) : (∫⁻ z in Ioo x₀ (x₀ + L) ×ˢ (univ : Set Vec3), F z) ≤
    (∫⁻ z in Ioc x₀ b ×ˢ (univ : Set Vec3), F z) + (∫⁻ z in Icc x₀ (x₀ + L) ×ˢ {v : Vec3 | R < ‖v‖}, F z) +
      ∫⁻ z in Ioc b (x₀ + L) ×ˢ {v : Vec3 | ‖v‖ ≤ R}, F z := by
  have hsub : Ioo x₀ (x₀ + L) ×ˢ (univ : Set Vec3) ⊆ (Ioc x₀ b ×ˢ (univ : Set Vec3) ∪ Icc x₀ (x₀ + L) ×ˢ {v : Vec3 | R < ‖v‖}) ∪
      Ioc b (x₀ + L) ×ˢ {v : Vec3 | ‖v‖ ≤ R} := by
    intro z hz
    rcases le_or_gt z.1 b with h1 | h1
    · exact Or.inl (Or.inl ⟨⟨hz.1.1, h1⟩, mem_univ _⟩)
    · rcases le_or_gt ‖z.2‖ R with h2 | h2
      · exact Or.inr ⟨⟨h1, hz.1.2.le⟩, h2⟩
      · exact Or.inl (Or.inr ⟨⟨hz.1.1.le, hz.1.2.le⟩, h2⟩)
  exact (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl))

end DiffusionWaves.CloseMean
