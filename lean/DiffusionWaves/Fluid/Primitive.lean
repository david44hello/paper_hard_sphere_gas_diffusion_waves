-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs
public import DiffusionWaves.Fluid.BackExists
public import DiffusionWaves.Fluid.BackBounds

public import DiffusionWaves.Fluid.PrimitiveSound

public import DiffusionWaves.Fluid.PrimitiveSlow

public import DiffusionWaves.Fluid.PrimitiveFinite

public import DiffusionWaves.Fluid.Goursat

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private lemma three_quarters {B : ℝ} (hB : 0 < B) : ∃ R ≥ (0 : ℝ), ∀ K ≥ (1 : ℝ), B * K ^ (3 / 4 : ℝ) ≤ K / 4 + R := by
  refine ⟨B * (4 * B) ^ 3, by positivity, fun K hK => ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨u, hu⟩ : ∃ u, u = K ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hK0 _
  have h4 : u ^ 4 = K := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hK0]; norm_num
  have h3 : K ^ (3 / 4 : ℝ) = u ^ 3 := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hK0]; norm_num
  rw [h3, ← h4]
  rcases le_total u (4 * B) with h | h
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 h 3) hB.le
    have : 0 ≤ u ^ 4 := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right h (pow_nonneg hu0 3)
    have : 0 ≤ B * (4 * B) ^ 3 := by positivity
    nlinarith

/-- **Proposition 6.7: the primitives stay bounded.** If at the time `T` the integrals of the five waves over all intervals are at most `K₁`, then they are bounded
at all later times. The time `T` only has to be larger than a number that depends on the class. -/
theorem primitives_bounded (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) : ∃ T₀ ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ),
    ∀ (T : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → (∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) →
      ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K := by
  obtain ⟨Ta, hTa, A, hA, hsound⟩ := primitive_sound P hC
  obtain ⟨Tb, hTb, B, hB, hslow⟩ := primitive_slow P hC
  obtain ⟨M, hM⟩ : ∃ M, M = max A B := ⟨_, rfl⟩
  have hAM : A ≤ M := hM ▸ le_max_left _ _
  have hBM : B ≤ M := hM ▸ le_max_right _ _
  have hM0 : 0 < M := zero_lt_one.trans_le (hA.trans hAM)
  obtain ⟨R, hR, hquart⟩ := three_quarters hM0
  refine ⟨max (max Ta Tb) ((4 * M) ^ 16), hTa.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K₁ hK₁ => ⟨2 * (M * K₁ + R) + 1, ?_, ?_⟩⟩
  · have : 0 ≤ M * K₁ := by positivity
    linarith
  intro T F Jst hT hF h₁ t ht
  have hTa' : Ta ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTb' : Tb ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTM : (4 * M) ^ 16 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hF.one_le
  have hsmall : M * T ^ (-(1 / 16) : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * M ≤ T ^ (1 / 16 : ℝ) := by
      calc 4 * M = ((4 * M) ^ 16) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hTM (by norm_num)
    rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hT0 _)]
    linarith
  have himprove : ∀ K ≥ (1 : ℝ), (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      ∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ M * K₁ + R + K / 2 := by
    intro K hK hw s hs i y₁ y₂
    have hws : ∀ r ∈ Icc T s, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i r y| ≤ K := fun r hr => hw r ⟨hr.1, hr.2.trans hs.2⟩
    have hK34 : 0 ≤ K ^ (3 / 4 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hK) _
    have hT16 : 0 ≤ T ^ (-(1 / 16) : ℝ) * K := by positivity
    have hq := hquart K hK
    have hs16 := mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hK)
    have hsum : M * (K₁ + K ^ (3 / 4 : ℝ) + T ^ (-(1 / 16) : ℝ) * K) ≤ M * K₁ + R + K / 2 := by nlinarith
    have hsum' : M * (K₁ + K ^ (3 / 4 : ℝ)) ≤ M * K₁ + R + K / 2 := by nlinarith
    have hpos : 0 ≤ K₁ + K ^ (3 / 4 : ℝ) := by linarith
    obtain ⟨g0, g1⟩ := hsound K₁ hK₁ K hK T s F Jst hTa' hF hs.1 h₁ hws y₁ y₂
    by_cases hi : 2 ≤ i
    · exact ((hslow K₁ hK₁ K hK T s F Jst hTb' hF hs.1 h₁ hws i hi y₁ y₂).trans
        (mul_le_mul_of_nonneg_right hBM (by linarith))).trans hsum
    · have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact (g0.trans (mul_le_mul_of_nonneg_right hAM hpos)).trans hsum'
      · exact (g1.trans (mul_le_mul_of_nonneg_right hAM hpos)).trans hsum'
  obtain ⟨K, hK⟩ := primitive_finite hF ht h₁
  let E : Set ℝ := {v | v = 1 ∨ ∃ s ∈ Icc T t, ∃ i y₁ y₂, v = |∫ y in y₁..y₂, F.z P i s y|}
  have hbd : BddAbove E := by
    refine ⟨max 1 K, ?_⟩
    rintro v (rfl | ⟨s, hs, i, y₁, y₂, rfl⟩)
    · exact le_max_left _ _
    · exact (hK s hs i y₁ y₂).trans (le_max_right _ _)
  have hsup : 1 ≤ sSup E := le_csSup hbd (Or.inl rfl)
  have hw : ∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ sSup E := fun s hs i y₁ y₂ =>
    le_csSup hbd (Or.inr ⟨s, hs, i, y₁, y₂, rfl⟩)
  have hMK : 0 ≤ M * K₁ := by positivity
  have hle : sSup E ≤ M * K₁ + R + 1 / 2 + sSup E / 2 := by
    refine csSup_le ⟨1, Or.inl rfl⟩ ?_
    rintro v (rfl | ⟨s, hs, i, y₁, y₂, rfl⟩)
    · linarith
    · linarith [himprove _ hsup hw s hs i y₁ y₂]
  intro i y₁ y₂
  have := hw t ⟨ht, le_rfl⟩ i y₁ y₂
  linarith

end DiffusionWaves
