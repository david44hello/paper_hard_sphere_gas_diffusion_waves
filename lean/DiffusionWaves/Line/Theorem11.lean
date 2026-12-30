-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Main

public import DiffusionWaves.Line.Shift

public import DiffusionWaves.Line.TimeShift

public import DiffusionWaves.Line.ConstWave

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- Theorem 1.1 for a gas whose mean velocity is zero. -/
theorem whole_line_rest (H : CitedInputs) {p ρ θ P h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) :
    ∃ W : ℝ, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧ (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
          Tendsto (fun t => phaseNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 0) := by
  set S := restState ρ θ with hS
  have hgas : ∀ t, waveGas S S t = eqGas ρ 0 θ := fun t => by
    ext z; rw [waveGas_self (S := S) hθ, hS, restState_gas]; rfl
  have hbox : S.InBox (min ρ θ) (max ρ θ) :=
    ⟨min_le_left _ _, le_max_left _ _, by simpa [hS, restState] using hρ.le.trans (le_max_left ρ θ), min_le_right _ _, le_max_right _ _⟩
  obtain ⟨ts, hts, W, hW⟩ := rarefaction_survives H hp (lt_min hρ hθ) hP hh (B := max ρ θ)
  refine ⟨W, fun f₀ hm h0 hn he => ?_⟩
  obtain ⟨f, hf, -, hfW, hft⟩ := hW S S (connected_self hρ hθ) hbox hbox (by rwa [midState_self (S := S) hθ]) ts le_rfl f₀ hm h0 hn
    (by rwa [hgas])
  refine ⟨fun t => f (t - -ts), ?_, fun t ht => hfW _ (by simpa using ht), ?_⟩
  · simpa using solution_time_shift hf (-ts)
  · simp only [hgas] at hft
    have hsh : Tendsto (fun t : ℝ => t - -ts) atTop atTop := by
      simpa only [sub_neg_eq_add, id] using tendsto_atTop_add_const_right atTop ts tendsto_id
    exact hft.comp hsh

private lemma restrict_solution {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) (T : ℝ) :
    IsSolution 1 p t₀ (Icc t₀ T) f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t ht.1
  bounded := fun s hs => hf.bounded s hs.1
  init := hf.init
  mild := by
    filter_upwards [hf.mild] with z hz t ht
    exact hz t ht.1

/-- **Theorem 1.1.** Let `M` be a Maxwellian with positive density. If `f₀ ≥ 0` is measurable, `‖f₀‖_p < ∞` with `p > 6` and
`H(f₀ | M) < ∞`, then the solution of the Boltzmann equation for hard spheres with the datum `f₀` exists for all times, it is
the only one, its norm is bounded uniformly in time by a number that depends only on `p`, `M` and bounds for `‖f₀‖_p` and
`H(f₀ | M)`, and it converges to `M` uniformly on the line in the norm `‖·‖_p`. -/
theorem theorem_1_1 (H : CitedInputs) {p ρ θ P h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P)
    (hh : 0 < h) :
    ∃ W : ℝ, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
          (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
          Tendsto (fun t => phaseNorm p (fun z => f t z - eqGas ρ U θ z)) atTop (𝓝 0) := by
  set A := (Real.sqrt 2 * ang U) ^ p with hA
  set A' := (Real.sqrt 2 * ang (-U)) ^ p with hA'
  have hpos : ∀ V : Vec3, 0 < (Real.sqrt 2 * ang V) ^ p := fun V =>
    Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (ang_pos V)) p
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨W, hW⟩ := whole_line_rest H (ρ := ρ) (θ := θ) (P := A * P) hp hρ hθ (mul_pos (hpos U) hP) hh
  refine ⟨A' * W, fun f₀ hm h0 hn he => ?_⟩
  have hgas : ∀ z : Phase, eqGas ρ U θ (z.1 + 0, z.2 + U) = eqGas ρ 0 θ z := fun z => maxwellian_shift ρ θ U z.2
  have hgas' : ∀ (a : ℝ) (z : Phase), eqGas ρ 0 θ (z.1 + a, z.2 + -U) = eqGas ρ U θ z := fun a z => by
    have := maxwellian_shift ρ θ U (z.2 + -U)
    simp only [neg_add_cancel_right] at this
    exact this.symm
  have hgm : Measurable (eqGas ρ U θ) := by unfold eqGas maxwellian; fun_prop
  have hs : Measurable fun z : Phase => ((z.1 + 0, z.2 + U) : Phase) := (shift_mp 0 U).measurable
  obtain ⟨f, hf, hfW, hft⟩ := hW (fun z => f₀ (z.1 + 0, z.2 + U)) (hm.comp hs) (fun z => h0 _)
    ((phaseNorm_shift_le hp0 f₀ 0 U).trans (by
      rw [ENNReal.ofReal_mul (hpos U).le]; gcongr))
    (by
      have := relEnt_shift f₀ (eqGas ρ U θ) hm hgm 0 U
      simp only [hgas] at this
      exact this.trans_le he)
  have hg := solution_shift hp0 hf (-U)
  have hd : (fun z : Phase => f₀ (z.1 + 0, z.2 + -U + U)) = f₀ := by
    ext z; simp
  simp only [hd] at hg
  refine ⟨_, hg, fun g hg' t ht => solution_unique hp ht (restrict_solution hg' t) (restrict_solution hg t) t ⟨ht, le_rfl⟩,
    fun t ht => (phaseNorm_shift_le hp0 (f t) _ (-U)).trans ?_, ?_⟩
  · rw [ENNReal.ofReal_mul (hpos (-U)).le]
    gcongr
    exact hfW t ht
  · have hlim : Tendsto (fun t => ENNReal.ofReal A' * phaseNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hft (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun t => ?_
    have := phaseNorm_shift_le hp0 (fun z => f t z - eqGas ρ 0 θ z) ((t - 0) * (-U) 0) (-U)
    simpa only [hgas'] using this

end DiffusionWaves
