-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.UniqueAuxB

public import DiffusionWaves.Wall.GrowthAuxNull

import Mathlib.Tactic

@[expose] public section

/-! # The difference of two gases at the wall -/

namespace DiffusionWaves.WallUniq

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma right_meas : MeasurableSet {v : Vec3 | 0 < v 0} := measurableSet_lt measurable_const (by fun_prop)

/-- The difference of the two fluxes is at most the flux of the difference. -/
lemma hitFlux_sub_le {a b : Vec3 → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hfin : (∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * |a v - b v|)) ≠ ⊤) :
    ENNReal.ofReal |hitFlux a - hitFlux b| ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * |a v - b v|) := by
  have hv : Measurable (fun v : Vec3 => |v 0|) := (by fun_prop : Measurable fun v : Vec3 => v 0).abs
  have hd : Integrable (fun v : Vec3 => |v 0| * (a v - b v)) (volume.restrict {v : Vec3 | v 0 < 0}) := by
    refine ⟨(hv.mul (ha.sub hb)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_top_iff_ne_top.2 hfin)
    refine lintegral_congr fun v => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs]
  by_cases hai : Integrable (fun v : Vec3 => |v 0| * a v) (volume.restrict {v : Vec3 | v 0 < 0})
  · have hbi : Integrable (fun v : Vec3 => |v 0| * b v) (volume.restrict {v : Vec3 | v 0 < 0}) := by
      refine (hai.sub hd).congr (Eventually.of_forall fun v => ?_)
      simp only [Pi.sub_apply]; ring
    have he : hitFlux a - hitFlux b = ∫ v in {v : Vec3 | v 0 < 0}, |v 0| * (a v - b v) := by
      unfold hitFlux
      rw [← integral_sub hai hbi]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only; ring
    rw [he, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun v => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs]
  · have hbi : ¬ Integrable (fun v : Vec3 => |v 0| * b v) (volume.restrict {v : Vec3 | v 0 < 0}) := by
      intro hbi
      refine hai ((hbi.add hd).congr (Eventually.of_forall fun v => ?_))
      simp only [Pi.add_apply]; ring
    unfold hitFlux
    rw [integral_undef hai, integral_undef hbi, sub_zero, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- What leaves the wall is at most what hits it. -/
lemma wall_flux_le {α A : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A) {m a b : Vec3 → ℝ} (hm : Measurable m) (hm0 : ∀ v, 0 ≤ m v)
    (hmA : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * m v))) ≤ ENNReal.ofReal A)
    (ha : Measurable a) (hb : Measurable b)
    (hwa : ∀ᵐ v : Vec3 ∂volume, 0 < v 0 → a v = (1 - α) * a (mirrorV v) + α * m v * hitFlux a)
    (hwb : ∀ᵐ v : Vec3 ∂volume, 0 < v 0 → b v = (1 - α) * b (mirrorV v) + α * m v * hitFlux b) :
    (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * |a v - b v|))) ≤
      ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * ((ang v ^ 2 + A) * |a v - b v|)) := by
  have hv : Measurable (fun v : Vec3 => |v 0|) := (by fun_prop : Measurable fun v : Vec3 => v 0).abs
  have hd : Measurable (fun v : Vec3 => |a v - b v|) := (ha.sub hb).abs
  have hs : Measurable (fun v : Vec3 => ang v ^ 2) := measurable_ang.pow_const 2
  have hm1 : Measurable (fun v : Vec3 => ENNReal.ofReal (|v 0| * |a v - b v|)) := (hv.mul hd).ennreal_ofReal
  have hm2 : Measurable (fun v : Vec3 => ENNReal.ofReal (|v 0| * (ang v ^ 2 * |a v - b v|))) :=
    (hv.mul (hs.mul hd)).ennreal_ofReal
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * |a v - b v|) := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * |a v - b v|)) := ⟨_, rfl⟩
  have hrhs : (∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * ((ang v ^ 2 + A) * |a v - b v|))) =
      I₂ + ENNReal.ofReal A * J := by
    rw [hI₂, hJ, ← lintegral_const_mul _ hm1, ← lintegral_add_left hm2]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hrhs]
  by_cases hfin : J = ⊤
  · have h1 : J ≤ I₂ := by
      rw [hJ, hI₂]
      refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [one_le_ang v])
    rw [hfin, top_le_iff] at h1
    rw [h1]; simp
  have hflux := hitFlux_sub_le ha hb (by rw [← hJ]; exact hfin)
  rw [← hJ] at hflux
  have h1α : 0 ≤ 1 - α := by linarith [hα.2]
  have hpt : ∀ᵐ v : Vec3 ∂volume, v ∈ {v : Vec3 | 0 < v 0} → ENNReal.ofReal (|v 0| * (ang v ^ 2 * |a v - b v|)) ≤
      ENNReal.ofReal (|mirrorV v 0| * (ang (mirrorV v) ^ 2 * |a (mirrorV v) - b (mirrorV v)|)) * ENNReal.ofReal (1 - α) +
        ENNReal.ofReal (|v 0| * (ang v ^ 2 * m v)) * (ENNReal.ofReal α * J) := by
    filter_upwards [hwa, hwb] with v hva hvb hv0
    have hmv := hm0 v
    have h1 : |a v - b v| ≤ |a (mirrorV v) - b (mirrorV v)| * (1 - α) + m v * (α * |hitFlux a - hitFlux b|) := by
      rw [hva hv0, hvb hv0]
      calc _ = |(1 - α) * (a (mirrorV v) - b (mirrorV v)) + α * m v * (hitFlux a - hitFlux b)| := by congr 1; ring
        _ ≤ |(1 - α) * (a (mirrorV v) - b (mirrorV v))| + |α * m v * (hitFlux a - hitFlux b)| := abs_add_le _ _
        _ = _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (mul_nonneg hα.1 hmv)]; ring
    have h2 : |v 0| * (ang v ^ 2 * |a v - b v|) ≤
        |mirrorV v 0| * (ang (mirrorV v) ^ 2 * |a (mirrorV v) - b (mirrorV v)|) * (1 - α) +
          |v 0| * (ang v ^ 2 * m v) * (α * |hitFlux a - hitFlux b|) := by
      rw [reflect_first, reflect_ang, abs_neg]
      calc |v 0| * (ang v ^ 2 * |a v - b v|) ≤
          |v 0| * (ang v ^ 2 * (|a (mirrorV v) - b (mirrorV v)| * (1 - α) + m v * (α * |hitFlux a - hitFlux b|))) := by gcongr
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    have hα0 := hα.1
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity) (q := α * |hitFlux a - hitFlux b|), ENNReal.ofReal_mul hα0]
    gcongr
  have hrefl : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|mirrorV v 0| * (ang (mirrorV v) ^ 2 *
      |a (mirrorV v) - b (mirrorV v)|))) = I₂ := by
    rw [hI₂, ← reflect_mp.setLIntegral_comp_preimage left_meas hm2]
    congr 2
    ext v
    simp only [mem_ofPred_eq, mem_preimage, reflect_first, neg_neg_iff_pos]
  calc _ ≤ ∫⁻ v in {v : Vec3 | 0 < v 0}, (ENNReal.ofReal (|mirrorV v 0| * (ang (mirrorV v) ^ 2 *
          |a (mirrorV v) - b (mirrorV v)|)) * ENNReal.ofReal (1 - α) +
        ENNReal.ofReal (|v 0| * (ang v ^ 2 * m v)) * (ENNReal.ofReal α * J)) := setLIntegral_mono_ae' right_meas hpt
    _ = I₂ * ENNReal.ofReal (1 - α) + (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * m v))) *
        (ENNReal.ofReal α * J) := by
      have h3 : Measurable (fun v : Vec3 => ENNReal.ofReal (|v 0| * (ang v ^ 2 * m v))) := (hv.mul (hs.mul hm)).ennreal_ofReal
      have h4 : Measurable (fun v : Vec3 => ENNReal.ofReal (|mirrorV v 0| * (ang (mirrorV v) ^ 2 *
          |a (mirrorV v) - b (mirrorV v)|))) := hm2.comp reflect_mp.measurable
      rw [lintegral_add_left (h4.mul_const _), lintegral_mul_const _ h4, lintegral_mul_const _ h3, hrefl]
    _ ≤ I₂ * 1 + ENNReal.ofReal A * (1 * J) := by
      gcongr
      · exact ENNReal.ofReal_le_one.2 (by linarith [hα.1])
      · exact ENNReal.ofReal_le_one.2 hα.2
    _ = _ := by rw [mul_one, one_mul]

/-- The times at which the paths meet the wall, as a change of variables. -/
lemma lintegral_wall_time {Ψ : ℝ × Vec3 → ℝ≥0∞} (hΨ : Measurable Ψ) :
    (∫⁻ z : Phase, Ψ (-z.1 / z.2 0, z.2)) = ∫⁻ s : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal |v 0| * Ψ (s, v) := by
  have hm : Measurable (fun z : Phase => Ψ (-z.1 / z.2 0, z.2)) :=
    hΨ.comp ((measurable_fst.neg.div (by fun_prop)).prodMk measurable_snd)
  have hm2 : Measurable (fun k : ℝ × Vec3 => ENNReal.ofReal |k.2 0| * Ψ k) :=
    ((by fun_prop : Measurable fun k : ℝ × Vec3 => k.2 0).abs.ennreal_ofReal).mul hΨ
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable,
    lintegral_lintegral_swap (f := fun s v => ENNReal.ofReal |v 0| * Ψ (s, v)) hm2.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_first_ne] with v hv
  have hsl : Measurable (fun s : ℝ => Ψ (s, v)) := hΨ.comp (measurable_id.prodMk measurable_const)
  have hc : -(v 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hv)
  calc (∫⁻ x : ℝ, Ψ (-x / v 0, v)) = ∫⁻ x : ℝ, Ψ (x * -(v 0)⁻¹, v) := by
        refine lintegral_congr fun x => ?_
        congr 2; rw [div_eq_mul_inv]; ring
    _ = ∫⁻ s : ℝ, Ψ (s, v) ∂(Measure.map (· * -(v 0)⁻¹) volume) :=
        (lintegral_map hsl (measurable_id.mul_const _)).symm
    _ = _ := by
        rw [Real.map_volume_mul_right hc, lintegral_smul_measure, lintegral_const_mul _ hsl]
        congr 2
        rw [inv_neg, inv_inv, abs_neg]

/-- The Maxwellian has a finite flux of energy. -/
lemma emit_finite {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 ≤ A ∧ (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * (maxwellian ρ 0 θ v / wallFlux ρ θ)))) ≤
      ENNReal.ofReal A := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound 8 ρ θ 0 (by norm_num) hρ hθ
  have hj : 0 ≤ wallFlux ρ θ := by
    refine setIntegral_nonneg right_meas fun v hv => mul_nonneg (le_of_lt hv) ?_
    unfold maxwellian; positivity
  have hi : Integrable (fun v : Vec3 => K / wallFlux ρ θ * ang v ^ (-(4 : ℝ))) volume :=
    (integrable_ang_rpow_neg (by norm_num)).const_mul _
  have hnn : ∀ v : Vec3, 0 ≤ K / wallFlux ρ θ * ang v ^ (-(4 : ℝ)) := fun v =>
    mul_nonneg (div_nonneg hK.le hj) (Real.rpow_nonneg (ang_pos v).le _)
  refine ⟨∫ v : Vec3, K / wallFlux ρ θ * ang v ^ (-(4 : ℝ)), integral_nonneg hnn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_)
  have ha := ang_pos v
  have h1 := abs_first_le_sq v
  have h2 : maxwellian ρ 0 θ v ≤ K * ang v ^ (-(8 : ℝ)) := by
    rw [Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ha _), mul_comm]; exact hb v
  have h3 : 0 ≤ maxwellian ρ 0 θ v := by unfold maxwellian; positivity
  have h4 : ang v ^ 2 * ang v ^ 2 * ang v ^ (-(8 : ℝ)) = ang v ^ (-(4 : ℝ)) := by
    rw [← pow_add, ← Real.rpow_natCast (ang v), ← Real.rpow_add ha]; norm_num
  calc |v 0| * (ang v ^ 2 * (maxwellian ρ 0 θ v / wallFlux ρ θ))
      ≤ ang v ^ 2 * (ang v ^ 2 * (K * ang v ^ (-(8 : ℝ)) / wallFlux ρ θ)) := by gcongr
    _ = K / wallFlux ρ θ * (ang v ^ 2 * ang v ^ 2 * ang v ^ (-(8 : ℝ))) := by ring
    _ = _ := by rw [h4]

end DiffusionWaves.WallUniq
