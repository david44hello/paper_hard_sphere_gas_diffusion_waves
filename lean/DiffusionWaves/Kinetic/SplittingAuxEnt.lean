-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRough

public import DiffusionWaves.Line.Bound

import Mathlib.Tactic

@[expose] public section

/-! # The entropy controls the weighted square mean of the perturbation -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `(√y - √m)² ≤ y log (y / m) - y + m`. -/
lemma rel_sqrt {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) : (Real.sqrt y - Real.sqrt m) ^ 2 ≤ relDensity y m := by
  unfold relDensity
  rcases hy.eq_or_lt with h0 | h0
  · subst h0; simp [Real.sq_sqrt hm.le]
  have hsy := Real.sqrt_pos.mpr h0
  have hsm := Real.sqrt_pos.mpr hm
  have h1 := Real.add_one_le_exp (Real.log (Real.sqrt m / Real.sqrt y))
  rw [Real.exp_log (div_pos hsm hsy), Real.log_div hsm.ne' hsy.ne', Real.log_sqrt hm.le, Real.log_sqrt h0.le] at h1
  have h2 : Real.sqrt m / Real.sqrt y * y = Real.sqrt m * Real.sqrt y := by
    nth_rewrite 2 [← Real.mul_self_sqrt h0.le]; field_simp
  have h3 := mul_le_mul_of_nonneg_right h1 h0.le
  rw [h2] at h3
  rw [Real.log_div h0.ne' hm.ne']
  have h4 := Real.sq_sqrt h0.le
  have h5 := Real.sq_sqrt hm.le
  nlinarith

lemma kA_le_one : kA ≤ 1 := by
  unfold kA
  rw [one_mul, mul_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)

/-- The pointwise inequality. -/
lemma rel_point {p : ℝ} (hp : 0 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ (v : Vec3) (y : ℝ), 0 ≤ y → |y - stdGas v| ≤ wt p v →
    ang v ^ (p + 2) * (y - stdGas v) ^ 2 ≤ C * relDensity y (stdGas v) := by
  obtain ⟨K₁, hK₁, h₁⟩ := std_wt (p + 2)
  obtain ⟨K₂, hK₂, h₂⟩ := sM_wt (p + 2)
  refine ⟨9 * K₁ + 4 * K₂ + 24, by positivity, fun v y hy hd => ?_⟩
  set m := stdGas v with hm
  have hm0 : 0 < m := std_pos v
  have ha := ang_pos v
  have ha1 := one_le_ang v
  set W := ang v ^ (p + 2) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos ha _
  have hWm : W * m ≤ K₁ := by
    have := (vb_near h₁).2 v
    rwa [abs_of_pos (std_pos v)] at this
  have hWs : W * sM v ≤ K₂ := by
    have := (vb_near h₂).2 v
    rwa [abs_of_pos (sM_pos v)] at this
  have hrel := rel_sqrt hy hm0
  have hrel0 : 0 ≤ relDensity y m := (sq_nonneg _).trans hrel
  set ρ := relDensity y m with hρ
  set sy := Real.sqrt y with hsy
  set sm := Real.sqrt m with hsm
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg y
  have hsm0 : 0 < sm := Real.sqrt_pos.mpr hm0
  have hy2 : sy ^ 2 = y := Real.sq_sqrt hy
  have hm2 : sm ^ 2 = m := Real.sq_sqrt hm0.le
  by_cases h4 : y ≤ 4 * m
  · -- values comparable to the Maxwellian
    have h5 : sy ≤ 2 * sm := by nlinarith
    have h6 : (y - m) ^ 2 ≤ 9 * m * ρ := by
      have e : (y - m) ^ 2 = (sy - sm) ^ 2 * (sy + sm) ^ 2 := by rw [← hy2, ← hm2]; ring
      have h7 : (sy + sm) ^ 2 ≤ 9 * m := by rw [← hm2]; nlinarith
      rw [e]
      calc _ ≤ ρ * (9 * m) := mul_le_mul hrel h7 (sq_nonneg _) hrel0
        _ = _ := by ring
    calc W * (y - m) ^ 2 ≤ W * (9 * m * ρ) := mul_le_mul_of_nonneg_left h6 hW0.le
      _ = 9 * (W * m) * ρ := by ring
      _ ≤ 9 * K₁ * ρ := by gcongr
      _ ≤ _ := by nlinarith
  · push Not at h4
    have h5 : 2 * sm ≤ sy := by nlinarith
    have h6 : y ≤ 4 * ρ := by nlinarith
    have hd0 : 0 ≤ y - m := by linarith
    have hdy : y - m ≤ y := by linarith
    rw [abs_of_nonneg hd0] at hd
    by_cases h7 : y - m ≤ sm
    · -- small values
      have h8 : W * (y - m) ^ 2 ≤ K₂ * y := by
        calc W * (y - m) ^ 2 = W * (y - m) * (y - m) := by ring
          _ ≤ W * sm * y := by gcongr
          _ ≤ K₂ * y := mul_le_mul_of_nonneg_right hWs hy
      nlinarith
    · -- large values: the logarithm is large
      push Not at h7
      have hy0 : 0 < y := by linarith
      have h8 : ang v ^ 2 * y ≤ 24 * ρ := by
        have h9 : Real.log (y / m) ≥ ‖v‖ ^ 2 / 4 := by
          have h10 : sm⁻¹ ≤ y / m := by
            rw [le_div_iff₀ hm0, ← hm2]
            have : sm⁻¹ * sm ^ 2 = sm := by field_simp
            rw [this]; linarith
          have h11 := Real.log_le_log (inv_pos.mpr hsm0) h10
          rw [Real.log_inv, hsm, Real.log_sqrt hm0.le, hm, std_eq, Real.log_mul kA_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h11
          have h12 := Real.log_nonpos kA_pos.le kA_le_one
          rw [ge_iff_le, hm, std_eq]
          linarith
        have h13 : y * (‖v‖ ^ 2 / 4) ≤ ρ + y := by
          have : ρ = y * Real.log (y / m) - y + m := rfl
          have h14 := mul_le_mul_of_nonneg_left h9 hy0.le
          linarith
        rw [ang_sq]; nlinarith
      have h9 : W * (y - m) ≤ ang v ^ 2 := by
        have e : W = ang v ^ p * ang v ^ 2 := by rw [hW, Real.rpow_add ha]; norm_cast
        have hap : 0 < ang v ^ p := Real.rpow_pos_of_pos ha _
        rw [e]
        calc _ ≤ ang v ^ p * ang v ^ 2 * wt p v := mul_le_mul_of_nonneg_left hd (by positivity)
          _ = (ang v ^ p * wt p v) * ang v ^ 2 := by ring
          _ = _ := by rw [wt_cancel, one_mul]
      calc W * (y - m) ^ 2 = (W * (y - m)) * (y - m) := by ring
        _ ≤ ang v ^ 2 * y := mul_le_mul h9 hdy hd0 (by positivity)
        _ ≤ 24 * ρ := h8
        _ ≤ _ := by nlinarith

/-- The square mean of the perturbation is bounded by the entropy of the datum. -/
theorem sq_of_ent {p h : ℝ} (hp : 6 < p) (hh : 0 ≤ h) : ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, IsSolution 1 p 0 (Ici 0) f f₀ →
    relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h → ∀ t : ℝ, 0 ≤ t → ∀ e : Phase → ℝ, (∀ᵐ z : Phase, e z = f t z - stdGas z.2) → (∀ z, |e z| ≤ wt p z.2) →
      (∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 2) * e z ^ 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hpt⟩ := rel_point (p := p) (by linarith)
  refine ⟨C * max h 1, by positivity, fun {f f₀} hf hent t ht e he heb => ?_⟩
  have hf' : IsSolution 1 p 0 (Icc 0 t) f f₀ := ⟨hf.meas, fun s hs => hf.nonneg s hs.1, fun T hT => hf.bounded T hT.1, hf.init,
    hf.mild.mono fun z hz s hs => hz s hs.1⟩
  have h1 := (entropyHyp_of_datum hp one_pos one_pos hh (le_refl (0 : ℝ)) hf' ht hent).ent t ⟨ht, le_rfl⟩
  have hgas : ∀ z : Phase, (⟨1, 0, 1⟩ : State).gas z.2 = stdGas z.2 := fun z => by
    unfold State.gas stdGas
    rw [zero_smul]
  unfold relEnt at h1
  calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal C * ENNReal.ofReal (relDensity (f t z) ((⟨1, 0, 1⟩ : State).gas z.2)) := by
        refine lintegral_mono_ae (he.mono fun z hz => ?_)
        rw [← ENNReal.ofReal_mul hC.le, hgas]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hz]
        exact hpt z.2 (f t z) (hf.nonneg t ht z) (by rw [← hz]; exact heb z)
    _ = ENNReal.ofReal C * ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f t z) ((⟨1, 0, 1⟩ : State).gas z.2)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (max h 1) := mul_le_mul_right h1 _
    _ = _ := by rw [← ENNReal.ofReal_mul hC.le]

end DiffusionWaves.SplitAux
