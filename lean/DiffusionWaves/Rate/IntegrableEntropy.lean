-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Rate.LocalNormalized
public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Fluid.WavesDefs
public import DiffusionWaves.Fluid.WaveMass
public import DiffusionWaves.Fluid.WaveEquation
public import DiffusionWaves.Fluid.BecomesWaves

public import DiffusionWaves.Line.Theorem11

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- For integrable data the relative entropy is finite. -/
theorem entropy_of_integrable {p : ℝ} (hp : 6 < p) {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) : relEnt f₀ (eqGas 1 0 1) < ⊤ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hMeq : ∀ v : Vec3, eqGas 1 0 1 (0, v) = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := fun v => by
    simp [eqGas, maxwellian]
  have hMx : ∀ z : Phase, eqGas 1 0 1 z = eqGas 1 0 1 (0, z.2) := fun z => rfl
  have hMpos : ∀ z : Phase, 0 < eqGas 1 0 1 z := fun z => by rw [hMx, hMeq]; positivity
  obtain ⟨W, hW, hfW⟩ : ∃ W ≥ (1 : ℝ), phaseNorm p f₀ ≤ ENNReal.ofReal W :=
    ⟨max 1 (phaseNorm p f₀).toReal, le_max_left _ _, (ENNReal.ofReal_toReal hn.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  have hb : ∀ᵐ z : Phase ∂volume, f₀ z ≤ W := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase)) (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f₀ z|))] with z hz
    have h1 := (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hW)).mp (hz.trans hfW)
    rw [abs_of_nonneg (h0 z)] at h1
    exact (le_mul_of_one_le_left (h0 z) (Real.one_le_rpow (one_le_ang z.2) (by linarith))).trans h1
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + |Real.log W| + |Real.log ((2 * Real.pi) ^ (-(3 : ℝ) / 2))| := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; linarith [abs_nonneg (Real.log W), abs_nonneg (Real.log ((2 * Real.pi) ^ (-(3 : ℝ) / 2)))]
  have hle : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (relDensity (f₀ z) (eqGas 1 0 1 z)) ≤
      ENNReal.ofReal (L * ‖(1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)‖) := by
    filter_upwards [hb] with z hz
    apply ENNReal.ofReal_le_ofReal
    have hM := hMpos z
    have hv : 0 ≤ ‖z.2‖ ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 + ‖z.2‖ ^ 2), ← mul_assoc]
    have hLv : 1 ≤ L * (1 + ‖z.2‖ ^ 2) := by nlinarith
    unfold relDensity
    rcases le_total (eqGas 1 0 1 z) (f₀ z) with h | h
    · have hf : 0 < f₀ z := hM.trans_le h
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      have h1 : eqGas 1 0 1 z * Real.log (f₀ z / eqGas 1 0 1 z) ≤ f₀ z - eqGas 1 0 1 z := by
        have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hf hM)) hM.le
        rwa [mul_sub, mul_div_cancel₀ _ hM.ne', mul_one] at this
      have h2 : Real.log (f₀ z / eqGas 1 0 1 z) ≤ L * (1 + ‖z.2‖ ^ 2) := by
        rw [Real.log_div hf.ne' hM.ne', hMx z, hMeq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        have h3 : Real.log (f₀ z) ≤ |Real.log W| := (Real.log_le_log hf hz).trans (le_abs_self _)
        have h4 := neg_abs_le (Real.log ((2 * Real.pi) ^ (-(3 : ℝ) / 2)))
        nlinarith [abs_nonneg (Real.log W), abs_nonneg (Real.log ((2 * Real.pi) ^ (-(3 : ℝ) / 2)))]
      have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h)
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      have h1 : f₀ z * Real.log (f₀ z / eqGas 1 0 1 z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (h0 z) (Real.log_nonpos (div_nonneg (h0 z) hM.le) ((div_le_one hM).2 h))
      nlinarith [sub_nonneg.2 h]
  have hfin := (hi.norm.const_mul L).lintegral_lt_top
  exact (lintegral_mono_ae hle).trans_lt hfin

end DiffusionWaves
