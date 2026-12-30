-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs
public import DiffusionWaves.Rate.IntegrableEntropy
public import DiffusionWaves.Rate.TheoremFive
public import DiffusionWaves.Rate.CorollaryLimit

public import DiffusionWaves.Line.ScaleDefs
public import DiffusionWaves.Line.ScaleGas
public import DiffusionWaves.Line.ScaleSolution
public import DiffusionWaves.Line.ScaleNorm
public import DiffusionWaves.Line.ScaleEntropy

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma le_cancel {b d : ℝ} {N : ℝ≥0∞} (hb : 0 < b) (h : ENNReal.ofReal d ≤ ENNReal.ofReal b * N) :
    ENNReal.ofReal (b⁻¹ * d) ≤ N := by
  rw [ENNReal.ofReal_mul (inv_pos.mpr hb).le]
  calc ENNReal.ofReal b⁻¹ * ENNReal.ofReal d ≤ ENNReal.ofReal b⁻¹ * (ENNReal.ofReal b * N) := mul_le_mul_of_nonneg_left h bot_le
    _ = N := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hb).le, inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_mul]

/-- The lower bound in normalized variables, for a datum with a nonzero mass. -/
private lemma normalized_exact (H : CitedInputs) {p : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) (hne : fiveMasses f₀ ≠ 0) :
    ∃ d > (0 : ℝ), ∀ᶠ t in atTop, ENNReal.ofReal (d * t ^ (-(1 / 2) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas 1 0 1 z) := by
  obtain ⟨G, hG, hlim⟩ := corollary_7_2 H hp
  have hconv := hlim f f₀ hf hm h0 hn hi
  have hpos : 0 < G (fiveMasses f₀) := bot_lt_iff_ne_bot.mpr fun he => hne ((hG _).2.mp he)
  obtain ⟨b, hb, hb'⟩ := exists_between hpos
  have hbfin : b < ⊤ := hb'.trans (hG _).1
  refine ⟨b.toReal, ENNReal.toReal_pos hb.ne' hbfin.ne, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hconv.eventually (lt_mem_nhds hb')] with t ht h
  rw [mul_comm, Real.rpow_neg ht.le]
  apply le_cancel (Real.rpow_pos_of_pos ht (1 / 2 : ℝ))
  rw [ENNReal.ofReal_toReal hbfin.ne]
  exact h.le

/-- An integral over the phase space after a change of the units. -/
private lemma integral_units {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {F : Phase → ℝ} (hF : Measurable F) :
    ∫ z : Phase, F (a * z.1, s • z.2) = a⁻¹ * (s ^ 3)⁻¹ * ∫ z, F z := by
  have h := scale_mp ha hs
  have h1 := integral_map (μ := (volume : Measure Phase)) h.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [h.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
  exact h1.symm

private lemma integrable_units {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {F : Phase → ℝ} (hF : Measurable F) (hi : Integrable F volume) :
    Integrable (fun z : Phase => F (a * z.1, s • z.2)) volume :=
  ((scale_mp ha hs).integrable_comp hF.aestronglyMeasurable).2 (hi.smul_measure ENNReal.ofReal_ne_top)

/-- **Proposition 6.2, (ii):** if the disturbance is integrable and has a momentum parallel to the layers, then the distance to `M` is at least `c t^{-1/2}` for all large `t`. -/
theorem local_rate_exact (H : CitedInputs) {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas ρ 0 θ z)) volume) {i : Fin 3} (hi0 : i ≠ 0)
    (hmom : ∫ z : Phase, z.2 i * (f₀ z - eqGas ρ 0 θ z) ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop, ENNReal.ofReal (c * t ^ (-(1 / 2) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) := by
  have hp0 : 0 ≤ p := by linarith
  set s := θ ^ (1 / 2 : ℝ) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos hθ _
  have ha : 0 < ρ⁻¹ := inv_pos.2 hρ
  set b := ρ⁻¹ * θ ^ (3 / 2 : ℝ) with hb_def
  have hb : 0 < b := mul_pos ha (Real.rpow_pos_of_pos hθ _)
  have hgm : Measurable (eqGas ρ 0 θ) := by unfold eqGas maxwellian; fun_prop
  have hφ : Measurable (fun z : Phase => ((ρ⁻¹ * z.1, s • z.2) : Phase)) := by fun_prop
  have hd : ∀ z : Phase, rescale₀ ρ θ f₀ z - eqGas 1 0 1 z = b * (f₀ (ρ⁻¹ * z.1, s • z.2) - eqGas ρ 0 θ (ρ⁻¹ * z.1, s • z.2)) := fun z => by
    rw [← rescale_eqGas hρ hθ z, mul_sub]; rfl
  have hm' : Measurable (rescale₀ ρ θ f₀) := (hm.comp hφ).const_mul b
  have h0' : ∀ z, 0 ≤ rescale₀ ρ θ f₀ z := fun z => mul_nonneg hb.le (h0 _)
  obtain ⟨C, hC, hres⟩ := phaseNorm_rescale hp0 hρ hθ
  have hC0 : 0 < C := by linarith
  have hn' : phaseNorm p (rescale₀ ρ θ f₀) < ⊤ := (hres f₀).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn)
  have hFm : Measurable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas ρ 0 θ z)) := by fun_prop
  have hM1 : Measurable (eqGas 1 0 1) := by unfold eqGas maxwellian; fun_prop
  have hi' : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (rescale₀ ρ θ f₀ z - eqGas 1 0 1 z)) volume := by
    refine Integrable.mono' (((integrable_units ha hs hFm hi).norm).const_mul (b * (1 + (s ^ 2)⁻¹))) (by fun_prop) (ae_of_all _ fun z => ?_)
    have hw : 1 + ‖z.2‖ ^ 2 ≤ (1 + (s ^ 2)⁻¹) * (1 + ‖s • z.2‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have h2 : (s ^ 2)⁻¹ * (s ^ 2 * ‖z.2‖ ^ 2) = ‖z.2‖ ^ 2 := inv_mul_cancel_left₀ (pow_pos hs 2).ne' _
      have h3 : 0 ≤ (s ^ 2)⁻¹ := by positivity
      have h4 : 0 ≤ s ^ 2 * ‖z.2‖ ^ 2 := by positivity
      nlinarith
    rw [hd z]
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos (show (0 : ℝ) < 1 + ‖z.2‖ ^ 2 by positivity),
      abs_of_pos (show (0 : ℝ) < 1 + ‖s • z.2‖ ^ 2 by positivity)]
    calc (1 + ‖z.2‖ ^ 2) * (b * |f₀ (ρ⁻¹ * z.1, s • z.2) - eqGas ρ 0 θ (ρ⁻¹ * z.1, s • z.2)|)
        ≤ ((1 + (s ^ 2)⁻¹) * (1 + ‖s • z.2‖ ^ 2)) * (b * |f₀ (ρ⁻¹ * z.1, s • z.2) - eqGas ρ 0 θ (ρ⁻¹ * z.1, s • z.2)|) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by ring
  have hmass : ∫ z : Phase, z.2 i * (rescale₀ ρ θ f₀ z - eqGas 1 0 1 z) ≠ 0 := by
    have hGm : Measurable (fun z : Phase => z.2 i * (f₀ z - eqGas ρ 0 θ z)) := by fun_prop
    have he : (fun z : Phase => z.2 i * (rescale₀ ρ θ f₀ z - eqGas 1 0 1 z)) =
        fun z : Phase => (b * s⁻¹) * ((s • z.2) i * (f₀ (ρ⁻¹ * z.1, s • z.2) - eqGas ρ 0 θ (ρ⁻¹ * z.1, s • z.2))) := by
      funext z
      rw [hd z, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [he, integral_const_mul, integral_units ha hs hGm]
    exact mul_ne_zero (by positivity) (mul_ne_zero (by positivity) hmom)
  have hne : fiveMasses (rescale₀ ρ θ f₀) ≠ 0 := by
    intro h
    fin_cases i
    · exact hi0 rfl
    · exact hmass (congrFun h 3)
    · exact hmass (congrFun h 4)
  obtain ⟨d, hd0, hev⟩ := normalized_exact H hp (solution_rescale hp0 hρ hθ hf) hm' h0' hn' hi' hne
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hk : 0 < ρ * s := mul_pos hρ hs
  refine ⟨C⁻¹ * (d * (ρ * s) ^ (-(1 / 2) : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (T / (ρ * s)), eventually_gt_atTop (0 : ℝ)] with t ht ht0
  have ht' : T ≤ ρ * s * t := by rw [mul_comm]; exact (div_le_iff₀ hk).mp ht
  have htime : ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) * (ρ * s * t) = t := by
    rw [Real.rpow_neg hθ.le, ← hs_def]
    field_simp
  have hdiff : (fun z => rescale ρ θ f (ρ * s * t) z - eqGas 1 0 1 z) = rescale₀ ρ θ (fun z => f t z - eqGas ρ 0 θ z) := by
    funext z
    rw [← rescale_eqGas hρ hθ z]
    simp only [rescale, rescale₀, htime, mul_sub]
  have h1 := hT (ρ * s * t) ht'
  rw [hdiff] at h1
  have h := le_cancel hC0 (h1.trans (hres _).1)
  rw [Real.mul_rpow hk.le ht0.le, ← mul_assoc d, ← mul_assoc] at h
  exact h

end DiffusionWaves
