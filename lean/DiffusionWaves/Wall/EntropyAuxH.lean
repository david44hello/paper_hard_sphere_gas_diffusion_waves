-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxB

public import DiffusionWaves.Wall.EntropyAuxG

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### The estimate with the cut-off for a solution above the wall -/

lemma regularized_wall_balance {K p ρ θ W : ℝ} (hK : 0 ≤ K) (hcut : ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, IsCut K n χ) (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hbound : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hw : ∀ ε > (0 : ℝ),
      Integrable (wallCurrent ρ θ ε f)
        ((volume.restrict (Icc a b)).prod (volume : Measure Vec3)) ∧
      (∫ q, wallCurrent ρ θ ε f q
        ∂((volume.restrict (Icc a b)).prod (volume : Measure Vec3))) ≤ 0) :
    CutoffEstimate K ρ θ f a b := by
  refine wall_bulk_cutoff hp hρ hθ hW hf hbound ha hab hb ?_ hK hcut
  intro ε hε H S htrace hia hib hiS hpath
  obtain ⟨hJ, hJ0⟩ := hw ε hε
  have he : ∀ s v, wallCurrent ρ θ ε f (s, v) = v 0 * H s (0, v) := by
    intro s v
    rw [htrace]
    rfl
  rw [wall_transport hab hJ he hia hib hiS hpath]
  exact add_le_of_nonpos_right hJ0

lemma cutoff_same (K ρ θ : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ) :
    CutoffEstimate K ρ θ f a a := by
  intro n _
  have hzero : (volume : Measure ℝ).restrict (Icc a a) = 0 := by
    simp
  have hp : prodMeasure a a = 0 := by
    unfold prodMeasure
    rw [hzero]
    simp
  unfold localEntropy window
  rw [hp, lintegral_zero_measure, add_zero]
  apply le_trans _ (le_add_of_nonneg_right (by exact bot_le))
  unfold mirrorEnt
  apply lintegral_mono
  intro z
  by_cases hz : z.1 ≤ (n : ℝ)
  · simp [Set.indicator, hz, entDens]
  · simp [Set.indicator, hz]

lemma transport_cutoff {K p ρ θ : ℝ} (hK : 0 ≤ K) (hcut : ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, IsCut K n χ) (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hw : ∀ᵐ s : ℝ ∂volume, s ∈ Icc 0 T → 0 < s →
      ∀ W ≥ (0 : ℝ), (∀ᵐ v : Vec3 ∂volume, ang v ^ p * f s (0, v) ≤ W) →
      ∀ ε > (0 : ℝ), wallEntropyFlux ρ θ ε (fun v => f s (0, v)) ≤ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    CutoffEstimate K ρ θ f a b := by
  rcases hab.eq_or_lt with he | hlt
  · subst b
    exact cutoff_same K ρ θ f a
  have hT : 0 ≤ T := ha.trans (hlt.le.trans hb)
  obtain ⟨B, hB⟩ := hf.bounded T ⟨hT, le_rfl⟩
  let W := max B 0
  have hW : 0 ≤ W := le_max_right _ _
  have hbound : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W :=
    fun s hs => (hB s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have ht := wall_trace_bound hf hW hbound
  have htrace : ∀ᵐ s ∂volume.restrict (Icc a b),
      (∀ᵐ v : Vec3 ∂volume, ang v ^ p * f s (0, v) ≤ W) ∧
      ∀ ε > (0 : ℝ), wallEntropyFlux ρ θ ε (fun v => f s (0, v)) ≤ 0 := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ht, hw,
      show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by simp [ae_iff],
      show ∀ᵐ s : ℝ ∂volume, s ≠ T by simp [ae_iff]] with s hs hs' hs0 hsT
    intro hsI
    have hs1 : 0 < s := lt_of_le_of_ne (ha.trans hsI.1) (Ne.symm hs0)
    have hs2 : s < T := lt_of_le_of_ne (hsI.2.trans hb) hsT
    have hv := hs ⟨hs1, hs2⟩
    exact ⟨hv, hs' ⟨hs1.le, hs2.le⟩ hs1 W hW hv⟩
  apply regularized_wall_balance hK hcut hp hρ hθ hW hf hbound ha hlt hb
  intro ε hε
  have hi := wallCurrent_integrable (a := a) (b := b) hp hρ hθ hε hW hf.meas
    (fun s hs v => hf.nonneg s ⟨ha.trans hs.1, hs.2.trans hb⟩ (0, v))
    (htrace.mono fun _ hs => hs.1)
  exact ⟨hi, wallCurrent_nonpos hi (htrace.mono fun _ hs => hs.2 ε hε)⟩

/-- The regularized balance with the wall term discarded. -/
lemma wall_cutoff {K p ρ θ : ℝ} (hK : 0 ≤ K) (hcut : ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, IsCut K n χ) (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {α T : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hw : ∀ᵐ s : ℝ ∂volume, s ∈ Icc 0 T → 0 < s →
      BoundarySign ρ θ (fun v => f s (0, v)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    CutoffEstimate K ρ θ f a b := by
  apply transport_cutoff hK hcut hp hρ hθ hf _ ha hab hb
  filter_upwards [hw] with s hs
  intro hsI hs0 W hW hbound ε hε
  have hm : Measurable (fun v : Vec3 => f s (0, v)) :=
    hf.meas.comp (show Measurable (fun v : Vec3 => (s, ((0 : ℝ), v))) by fun_prop)
  exact wall_entropy_flux_nonpos hp hρ hθ hW hε hm
    (fun v => hf.nonneg s hsI (0, v)) hbound (hs hsI hs0)

end DiffusionWaves.WallEnt
