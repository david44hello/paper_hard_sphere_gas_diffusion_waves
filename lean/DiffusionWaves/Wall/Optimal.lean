-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Growth
public import DiffusionWaves.Wall.UniformBound
public import DiffusionWaves.Wall.Global

public import DiffusionWaves.Line.LowerClass
public import DiffusionWaves.Line.LowerMass
public import DiffusionWaves.Line.LowerMomentum

public import DiffusionWaves.Wall.OptimalAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The exponent four in **Theorem 8.5** is optimal, for every `α`. -/
theorem theorem_8_5_optimal {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) : ∃ c > (0 : ℝ), ∀ P h : ℝ, mirrorNorm p (eqGas ρ 0 θ) < ENNReal.ofReal P → 0 < h →
    ∃ lam₀ > (0 : ℝ), ∀ lam ∈ Ioo (0 : ℝ) lam₀, ∀ α ∈ Icc (0 : ℝ) 1, ∃ f₀ : Phase → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
      mirrorNorm p f₀ ≤ ENNReal.ofReal P ∧ mirrorEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h ∧
      ∀ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f f₀ →
        ENNReal.ofReal (c * min 1 h ^ 2 * lam ^ (-4 : ℝ)) ≤
          volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam < mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} := by
  obtain ⟨c, hc, C, hC, hclass⟩ := WallOpt.wall_rate_class hp hρ hθ
  refine ⟨(c / 2) ^ 4, by positivity, fun P h hP hh => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = min 1 h := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact lt_min one_pos hh
  have hk1 : k ≤ 1 := by rw [hk]; exact min_le_left _ _
  have hkh : k ≤ h := by rw [hk]; exact min_le_right _ _
  obtain ⟨N, hN⟩ : ∃ N, N = (mirrorNorm p (eqGas ρ 0 θ)).toReal := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact ENNReal.toReal_nonneg
  have hNe : mirrorNorm p (eqGas ρ 0 θ) = ENNReal.ofReal N := by
    rw [hN]; exact (ENNReal.ofReal_toReal (hP.trans ENNReal.ofReal_lt_top).ne).symm
  have hNP : N < P := by
    rw [hNe] at hP
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hN0).1 hP
  obtain ⟨q, hq⟩ : ∃ q, q = k ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hk0 _
  have hq2 : q ^ 2 = k := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    norm_num
  have hd : 0 < P - N := sub_pos.2 hNP
  refine ⟨min (c / 2 * q) ((P - N) * c / (2 * C)), lt_min (by positivity) (by positivity), ?_⟩
  intro lam hlam α hα
  have hl0 : 0 < lam := hlam.1
  have hl1 : lam ≤ c / 2 * q := hlam.2.le.trans (min_le_left _ _)
  have hl2 : lam ≤ (P - N) * c / (2 * C) := hlam.2.le.trans (min_le_right _ _)
  obtain ⟨a, ha⟩ : ∃ a, a = c / 2 * q / lam := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha]; exact (one_le_div hl0).2 hl1
  have ha0 : 0 < a := by linarith
  have ht : (c / 2) ^ 4 * min 1 h ^ 2 * lam ^ (-4 : ℝ) = a ^ 4 := by
    have h1 : lam ^ (-4 : ℝ) = (lam ^ 4)⁻¹ := by
      rw [Real.rpow_neg hl0.le]
      norm_cast
    rw [← hk, h1, ← hq2, ha]
    field_simp
  have hroot : (a ^ 4) ^ (-(1 / 4) : ℝ) = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_neg_one]
    norm_num
  have hval : k ^ (1 / 2 : ℝ) * (a ^ 4) ^ (-(1 / 4) : ℝ) = 2 * lam / c := by
    rw [hroot, ← hq, ha]
    field_simp
  obtain ⟨f₀, hm, h0, hent, hnorm, hlow⟩ := hclass k ⟨hk0, hk1⟩ (a ^ 4) (one_le_pow₀ ha1)
  rw [hval] at hnorm
  simp only [hval] at hlow
  refine ⟨f₀, hm, h0, ?_, hent.trans (ENNReal.ofReal_le_ofReal hkh), fun f hf => ?_⟩
  · refine hnorm.trans ?_
    rw [hNe, ← ENNReal.ofReal_add hN0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : C * (2 * lam / c) ≤ P - N := by
      calc C * (2 * lam / c) = 2 * C / c * lam := by ring
        _ ≤ 2 * C / c * ((P - N) * c / (2 * C)) := mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = P - N := by field_simp
    linarith
  · rw [ht]
    have hsub : Icc 0 (a ^ 4) ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam < mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} := by
      intro s hs
      refine ⟨hs.1, lt_of_lt_of_le ?_ (hlow α hα f hf s hs)⟩
      have h1 : c * (2 * lam / c) = 2 * lam := by field_simp
      rw [h1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [Real.volume_Icc, sub_zero]

end DiffusionWaves
