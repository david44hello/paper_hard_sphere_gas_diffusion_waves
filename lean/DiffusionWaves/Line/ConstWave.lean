-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The state of a gas at rest. -/
noncomputable def restState (ρ θ : ℝ) : State := ⟨ρ, 0, θ⟩

theorem restState_gas (ρ θ : ℝ) : (restState ρ θ).gas = maxwellian ρ 0 θ := by
  simp [State.gas, restState]

theorem midSound_self (S : State) : midSound S S = S.sound := by
  unfold midSound; ring

/-- A constant state is connected with itself by a wave of strength zero. -/
theorem connected_self {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) : RarefactionConnected S S where
  ρL := hρ
  θL := hθ
  ρR := hρ
  θR := hθ
  entropy := rfl
  noVacuum := by rw [midSound_self]; exact Real.sqrt_pos.mpr (by positivity)
  first := (midSound_self S).le
  third := (midSound_self S).le

private lemma isentropic_self {S : State} (hθ : 0 < S.θ) : isentropic S S.sound S.u = S := by
  have hs : 0 < S.sound := Real.sqrt_pos.mpr (by positivity)
  have h2 : S.sound ^ 2 = 5 / 3 * S.θ := Real.sq_sqrt (by positivity)
  ext
  · simp [isentropic, div_self hs.ne']
  · rfl
  · simp only [isentropic, h2]; ring

theorem midState_self {S : State} (hθ : 0 < S.θ) : midState S S = S := by
  unfold midState
  rw [midSound_self]
  simpa using isentropic_self hθ

/-- The wave between two equal states is this state. -/
theorem waveGas_self {S : State} (hθ : 0 < S.θ) (t : ℝ) (z : Phase) : waveGas S S t z = S.gas z.2 := by
  have h1 : fanSound₁ S S (z.1 / t) = S.sound := by
    unfold fanSound₁; rw [midSound_self]; exact max_eq_left (min_le_left _ _)
  have h3 : fanSound₃ S S (z.1 / t) = S.sound := by
    unfold fanSound₃; rw [midSound_self]; exact max_eq_left (min_le_left _ _)
  unfold waveGas centeredWave
  rw [h1, h3, midSound_self]
  simp [isentropic_self hθ]

end DiffusionWaves
