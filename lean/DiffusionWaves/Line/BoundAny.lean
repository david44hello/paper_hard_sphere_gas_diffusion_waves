-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.Bound

public import DiffusionWaves.Line.Shift

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Theorem 2.2** for a Maxwellian with any mean velocity `U`. -/
theorem theorem_2_2_any (H : CitedInputs) {p ρ θ h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ C' ≥ (1 : ℝ), ∃ Cinf ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → Measurable f₀ →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C' * max 1 (phaseNorm p f₀)) ∧
        limsup (fun t => phaseNorm p (f t)) atTop ≤ ENNReal.ofReal Cinf := by
  have hp0 : 0 ≤ p := by linarith
  have hpos : ∀ V : Vec3, 0 < (Real.sqrt 2 * ang V) ^ p := fun V =>
    Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (ang_pos V)) p
  obtain ⟨A, hA⟩ : ∃ A, A = (Real.sqrt 2 * ang U) ^ p := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = (Real.sqrt 2 * ang (-U)) ^ p := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := hA' ▸ (hpos (-U)).le
  obtain ⟨C', hC', Cinf, hCinf, hmain⟩ := theorem_2_2 H (ρ := ρ) (θ := θ) hp hρ hθ hh
  have hC0 : 0 ≤ C' := zero_le_one.trans hC'
  refine ⟨max 1 (A' * C' * max 1 A), le_max_left _ _, max 1 (A' * Cinf), le_max_left _ _, fun f f₀ hf hm he => ?_⟩
  have hgas : ∀ z : Phase, eqGas ρ U θ (z.1, z.2 + U) = eqGas ρ 0 θ z := fun z => maxwellian_shift ρ θ U z.2
  have hgm : Measurable (eqGas ρ U θ) := by unfold eqGas maxwellian; fun_prop
  have heF : relEnt (fun z => f₀ (z.1, z.2 + U)) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    have := relEnt_shift f₀ (eqGas ρ U θ) hm hgm 0 U
    simp only [add_zero, hgas] at this
    exact this.trans_le he
  obtain ⟨hb, hl⟩ := hmain _ _ (solution_shift hp0 hf U) heF
  have hback : ∀ t, phaseNorm p (f t) ≤ ENNReal.ofReal A' * phaseNorm p (fun z => f t (z.1 + (t - 0) * U 0, z.2 + U)) := fun t => by
    have := phaseNorm_shift_le hp0 (fun z : Phase => f t (z.1 + (t - 0) * U 0, z.2 + U)) (-((t - 0) * U 0)) (-U)
    simp only [neg_add_cancel_right] at this
    rwa [← hA'] at this
  have h0 : phaseNorm p (fun z => f₀ (z.1, z.2 + U)) ≤ ENNReal.ofReal A * phaseNorm p f₀ := by
    have := phaseNorm_shift_le hp0 f₀ 0 U
    simp only [add_zero] at this
    rwa [← hA] at this
  constructor
  · intro t ht
    have hmax : max 1 (phaseNorm p (fun z => f₀ (z.1, z.2 + U))) ≤ ENNReal.ofReal (max 1 A) * max 1 (phaseNorm p f₀) := by
      refine max_le ?_ (h0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (le_max_right _ _)))
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 * 1 := by simp
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (le_max_left _ _)
    calc phaseNorm p (f t) ≤ ENNReal.ofReal A' * phaseNorm p (fun z => f t (z.1 + (t - 0) * U 0, z.2 + U)) := hback t
      _ ≤ ENNReal.ofReal A' * (ENNReal.ofReal C' * (ENNReal.ofReal (max 1 A) * max 1 (phaseNorm p f₀))) :=
          mul_le_mul' le_rfl ((hb t ht).trans (mul_le_mul' le_rfl hmax))
      _ = ENNReal.ofReal (A' * C' * max 1 A) * max 1 (phaseNorm p f₀) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hA'0 hC0), ENNReal.ofReal_mul hA'0]; ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
  · calc limsup (fun t => phaseNorm p (f t)) atTop
        ≤ limsup (fun t => ENNReal.ofReal A' * phaseNorm p (fun z => f t (z.1 + (t - 0) * U 0, z.2 + U))) atTop :=
          limsup_le_limsup (Eventually.of_forall hback)
      _ = ENNReal.ofReal A' * limsup (fun t => phaseNorm p (fun z => f t (z.1 + (t - 0) * U 0, z.2 + U))) atTop :=
          ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A' * ENNReal.ofReal Cinf := mul_le_mul' le_rfl hl
      _ = ENNReal.ofReal (A' * Cinf) := (ENNReal.ofReal_mul hA'0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

end DiffusionWaves
