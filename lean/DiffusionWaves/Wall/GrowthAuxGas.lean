-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import DiffusionWaves.Wall.Entropy

public import GasFollowsEuler.Steps.GasInterval

import Mathlib.Tactic

@[expose] public section

/-! # The gas above the wall in intervals of a fixed length -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The gas above the wall, together with the gas in equilibrium below it. -/
noncomputable def fill (ρ θ : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ := if 0 < z.1 then g z else eqGas ρ 0 θ z

theorem fill_pos {ρ θ : ℝ} {g : Phase → ℝ} {z : Phase} (hz : 0 < z.1) : fill ρ θ g z = g z := ite_eq_left hz

theorem eqGas_meas (ρ θ : ℝ) : Measurable (eqGas ρ 0 θ) := by unfold eqGas maxwellian; fun_prop

theorem fill_meas {ρ θ : ℝ} {g : Phase → ℝ} (hg : Measurable g) : Measurable (fill ρ θ g) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst) hg (eqGas_meas ρ θ)

theorem fill_nonneg {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) {g : Phase → ℝ} (hg : ∀ z, 0 ≤ g z) (z : Phase) : 0 ≤ fill ρ θ g z := by
  unfold fill
  split_ifs
  · exact hg z
  · exact (maxwellian_pos hρ hθ 0 z.2).le

/-- The bounds for the energy in intervals and for the gas above a large Gaussian. -/
theorem wall_gas {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (h : ℝ) :
    ∃ B ≥ (1 : ℝ), ∃ ℓ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      mirrorEnt g (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        (∀ a, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * fill ρ θ g z)) ≤ ENNReal.ofReal C) ∧
        ∀ lam ≥ C, (∫⁻ z : Phase, ENNReal.ofReal ((lam + ‖z.2‖ ^ 2) * max (fill ρ θ g z - tailGauss B lam z.2) 0)) ≤ ENNReal.ofReal C := by
  have hB : (1 : ℝ) ≤ max 1 (max ρ θ) := le_max_left _ _
  obtain ⟨ℓ, hℓ, C, hC, hc⟩ := gas_in_interval (lt_min hρ hθ) hB (le_max_left 1 h)
  refine ⟨max 1 (max ρ θ), hB, ℓ, hℓ, C, hC, fun g hg hg0 hent => ?_⟩
  obtain ⟨S, hSd⟩ : ∃ S : State, S = ⟨ρ, 0, θ⟩ := ⟨_, rfl⟩
  have hS : S.InBox (min ρ θ) (max 1 (max ρ θ)) := by
    rw [hSd]
    refine ⟨min_le_left _ _, (le_max_left ρ θ).trans (le_max_right _ _), ?_, min_le_right _ _, (le_max_right ρ θ).trans (le_max_right _ _)⟩
    simp only [abs_zero]
    linarith
  have hMe : (fun z : Phase => S.gas z.2) = eqGas ρ 0 θ := by
    funext z; simp [hSd, State.gas, eqGas]
  have hent' : relEnt (fill ρ θ g) (fun z : Phase => S.gas z.2) ≤ ENNReal.ofReal (max 1 h) := by
    refine le_trans (le_of_eq ?_) (hent.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    rw [hMe]
    unfold relEnt mirrorEnt
    have ha : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst
    rw [← lintegral_indicator ha]
    refine lintegral_congr fun z => ?_
    by_cases hz : 0 < z.1
    · rw [indicator_of_mem (show z ∈ aboveMirror from hz), fill_pos hz]
    · rw [indicator_of_notMem (show z ∉ aboveMirror from hz)]
      have hne : eqGas ρ 0 θ z ≠ 0 := (maxwellian_pos hρ hθ 0 z.2).ne'
      simp [fill, hz, relDensity, hne]
  obtain ⟨h1, -, h3⟩ := hc (fill ρ θ g) (fun _ => S) (fill_meas hg) (fill_nonneg hρ hθ hg0) (hMe.symm ▸ eqGas_meas ρ θ) (fun _ => hS) hent'
  exact ⟨h1, h3⟩

/-- The mass in a longer interval. -/
theorem fill_mass {ℓ C : ℝ} {G : Phase → ℝ} (hG : ∀ z, 0 ≤ G z)
    (h : ∀ a, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * G z)) ≤ ENNReal.ofReal C) (n : ℕ) :
    (∫⁻ z in Ioc 0 (2 * ℓ * n) ×ˢ (univ : Set Vec3), ENNReal.ofReal (G z)) ≤ n * ENNReal.ofReal C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : Ioc 0 (2 * ℓ * (n + 1 : ℕ)) ×ˢ (univ : Set Vec3) ⊆
        (Ioc 0 (2 * ℓ * n) ×ˢ (univ : Set Vec3)) ∪ (Icc (2 * ℓ * n) (2 * ℓ * n + 2 * ℓ) ×ˢ (univ : Set Vec3)) := by
      intro z hz
      have h1 := hz.1.2
      push_cast at h1
      rcases le_total z.1 (2 * ℓ * n) with h2 | h2
      · exact Or.inl ⟨⟨hz.1.1, h2⟩, hz.2⟩
      · exact Or.inr ⟨⟨h2, by linarith⟩, hz.2⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    push_cast
    rw [add_mul, one_mul]
    refine add_le_add ih (le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) (h (2 * ℓ * n)))
    have h3 : 1 ≤ ang z.2 ^ 2 := one_le_pow₀ (one_le_ang z.2)
    nlinarith [hG z]

/-- The entropy at each time. -/
theorem wall_entropy_le {p α ρ θ P h T : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Icc 0 T) f f₀) : ∀ r ∈ Icc 0 T, mirrorEnt (f r) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
  intro r hr
  have he : mirrorEnt (f 0) (eqGas ρ 0 θ) = mirrorEnt f₀ (eqGas ρ 0 θ) := by
    unfold mirrorEnt
    refine lintegral_congr_ae ?_
    filter_upwards [hf.sol.init] with z hz
    rw [hz]
  have h1 := wall_entropy hp hρ hθ hα hf.sol (le_refl 0) hr.1 hr.2
  exact (le_add_right le_rfl).trans (h1.trans (he.le.trans hf.ent))

end DiffusionWaves
