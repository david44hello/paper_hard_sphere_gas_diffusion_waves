-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetAcousticAuxB

public import DiffusionWaves.Fluid.MeetingsPart3

public import DiffusionWaves.Fluid.Smooth

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

open AcousticAux

theorem meet_acoustic_data (P : FluidPar) {C₀ ρ C : ℝ}
    {η ξ : MeetField} (hC₀ : 1 ≤ C₀) (hρ : 0 < ρ)
    (hη : IsPlusEntropy P 2 ρ C η ξ) (hq : MeetQuadratic P ρ C η ξ) :
    ∃ D > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t ∈ Ico t₀ b, N t ≤ κ → MeetDissipation C₀ t₀ t F →
      ∃ err : ℝ → ℝ, MeetAcousticData P F t₀ t ρ C D η ξ err := by
  obtain ⟨L, hL, δ, hδ, hlocal⟩ := meet_acoustic_point P hC₀ hρ hη hq
  obtain ⟨r, hr, hradius⟩ := meet_radius (C := C) hρ
  obtain ⟨κ, hκ, hsmall⟩ := meet_wave_smallness P hC₀ hr hδ
  let M := 2 * meetRConstant P ^ 2 * C₀
  let T := (9 * (|C| * L)) ^ 2 * (2 * meetDissConstant C₀)
  let D := max (max 1 L) (max M T)
  have hD₁ : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDL : L ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDM : M ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDT : T ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, hL.trans_le hDL, κ, hκ, ?_⟩
  intro t₀ b N₀ N Δ F h t ht hn hd
  let I := Ioo (t₀ - 1) b
  let err := meetErr F C L
  let W := meetAcoustic P F η ξ err
  have hi : Icc t₀ t ⊆ I := by
    intro s hs
    exact ⟨by linarith only [hs.1], hs.2.trans_lt ht.2⟩
  have hsm := hsmall t₀ b N₀ N Δ F h t ht hn
  have hreg := meet_stationary_regular h ht
    (fun s hs y => (hsm s hs y).1)
  have hm : MeetMass t₀ t (meetWaveWeight P F) M := meet_wave_mass h ht hreg
  have hpt : ∀ s ∈ Icc t₀ t, ∀ y,
      MeetAcousticPoint P F η ξ L s y := by
    intro s hs y
    exact hlocal I F h.solves s (hi hs) y (hsm s hs y).2.1
      (h.src_le s ⟨hs.1, hs.2.trans_lt ht.2⟩ y)
  have hrad : ∀ s ∈ Icc t₀ t, ∀ y,
      F.rp P s y ∈ Ioo (-ρ) ρ ∧ F.rm P s y ∈ Ioo (-ρ) ρ ∧
      |F.rp P s y| + |F.rm P s y| ≤ 1 ∧
      C * (|F.rp P s y| + |F.rm P s y|) ≤ 1 / 4 ∧
      meetWaveWeight P F s y ≤ 1 := by
    intro s hs y
    exact hradius _ _ (hsm s hs y).2.2
  have hw : ∀ s ∈ Icc t₀ t, ∀ y, meetWaveWeight P F s y ≤ 1 :=
    fun s hs y => (hrad s hs y).2.2.2.2
  obtain ⟨hri, hrn, hrt⟩ := meet_err_int hreg hd C L
  have he : ∀ s ∈ Icc t₀ t, ∀ y,
      |C| * (|meetJp P F s y| + |meetJm P F s y|) ≤
        Real.sqrt (err s) := by
    intro s hs y
    exact meet_err_bound h.solves hi hreg hL.le hs y (hpt s hs y).flux
  have hsep : MeetSeparated t₀ t (meetSq (F.rp P)) (meetSq (F.rm P)) W := by
    intro s hs y
    obtain ⟨hx, hy, h₁, h₂, _⟩ := hrad s hs y
    obtain ⟨hp, hn'⟩ := meet_acoustic_tracks hq hx hy h₁ h₂ (he s hs y)
    exact meet_reflection hq (hrn s hs) hp hn'
  have hdp : ∀ s ∈ Icc t₀ t, ∀ y,
      0 ≤ W.dp s y ∧ W.dp s y ≤ 2 * meetWaveWeight P F s y := by
    intro s hs y
    obtain ⟨hl, hu, _, _, _, _⟩ := hsep s hs y
    change F.rp P s y ^ 2 / 2 ≤ W.dp s y at hl
    change W.dp s y ≤ 2 * F.rp P s y ^ 2 at hu
    change 0 ≤ W.dp s y ∧ W.dp s y ≤
      2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2)
    constructor
    · linarith only [hl, sq_nonneg (F.rp P s y)]
    · linarith only [hu, sq_nonneg (F.rm P s y)]
  have hdm : ∀ s ∈ Icc t₀ t, ∀ y,
      0 ≤ W.dm s y ∧ W.dm s y ≤ 2 * meetWaveWeight P F s y := by
    intro s hs y
    obtain ⟨_, _, hl, hu, _, _⟩ := hsep s hs y
    change F.rm P s y ^ 2 / 2 ≤ W.dm s y at hl
    change W.dm s y ≤ 2 * F.rm P s y ^ 2 at hu
    change 0 ≤ W.dm s y ∧ W.dm s y ≤
      2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2)
    constructor
    · linarith only [hl, sq_nonneg (F.rm P s y)]
    · linarith only [hu, sq_nonneg (F.rp P s y)]
  have hfp : ∀ s ∈ Icc t₀ t, ∀ y,
      |W.fp s y| ≤ (Real.sqrt P.γ + 2) * meetWaveWeight P F s y +
        (|C| * L) ^ 2 * meetDissField F s y := by
    intro s hs y
    obtain ⟨hx, hy, h₁, h₂, _⟩ := hrad s hs y
    have h₃ : F.rp P s y ^ 2 ≤ meetWaveWeight P F s y :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact meet_flux_quadratic hq hx hy h₁ h₂ h₃
      (hpt s hs y).flux (meet_J_square F s y)
  have hfm : ∀ s ∈ Icc t₀ t, ∀ y,
      |W.fm s y| ≤ (Real.sqrt P.γ + 2) * meetWaveWeight P F s y +
        (|C| * L) ^ 2 * meetDissField F s y := by
    intro s hs y
    obtain ⟨hx, hy, h₁, h₂, _⟩ := hrad s hs y
    have hx' : -(F.rm P s y) ∈ Ioo (-ρ) ρ :=
      ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have hy' : -(F.rp P s y) ∈ Ioo (-ρ) ρ :=
      ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
    have h₁' : |-(F.rm P s y)| + |-(F.rp P s y)| ≤ 1 := by
      rw [abs_neg, abs_neg, add_comm]
      exact h₁
    have h₂' : C * (|-(F.rm P s y)| + |-(F.rp P s y)|) ≤ 1 / 4 := by
      rw [abs_neg, abs_neg, add_comm]
      exact h₂
    have h₃ : (-(F.rm P s y)) ^ 2 ≤ meetWaveWeight P F s y := by
      rw [neg_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hj : |meetJm P F s y| + |meetJp P F s y| ≤ L * F.J s y := by
      rw [add_comm]
      exact (hpt s hs y).flux
    have hbound := meet_flux_quadratic hq hx' hy' h₁' h₂' h₃ hj
      (meet_J_square F s y)
    change |-ξ (-(F.rm P s y)) (-(F.rp P s y)) +
      meetCorrection η (-(F.rm P s y)) (-(F.rp P s y))
        (meetJm P F s y) (meetJp P F s y)| ≤ _
    rw [neg_add_eq_sub, abs_sub_comm]
    exact hbound
  have hplus : MeetRegular t₀ t W.dp W.fp :=
    meet_regular_wave hreg hd hm hw
      (fun s hs y => (hpt s hs y).smooth_dp)
      (fun s hs y => (hpt s hs y).smooth_fp)
      hdp hfp hL.le (fun s hs y => (hpt s hs y).source_p)
  have hminus : MeetRegular t₀ t W.dm W.fm :=
    meet_regular_wave hreg hd hm hw
      (fun s hs y => (hpt s hs y).smooth_dm)
      (fun s hs y => (hpt s hs y).smooth_fm)
      hdm hfm hL.le (fun s hs y => (hpt s hs y).source_m)
  have hnonneg : ∀ s y,
      0 ≤ meetDissField F s y + meetWaveSource P F s y := by
    intro s y
    obtain ⟨hu, _, hg⟩ := meet_diss_point F s y
    have hg' := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hg
    unfold meetWaveSource
    exact add_nonneg hg' (by positivity)
  refine ⟨err, hplus, hminus, ?_, ?_, ?_,
    fun s hs y => (hw s hs y).trans hD₁, hri, hrn, hrt.trans hDT,
    meet_wave_product_finite h.solves ht.1 hi hm hw, ?_⟩
  · intro s hs y
    exact (hpt s hs y).source_p.trans
      (mul_le_mul_of_nonneg_right hDL (hnonneg s y))
  · intro s hs y
    exact (hpt s hs y).source_m.trans
      (mul_le_mul_of_nonneg_right hDL (hnonneg s y))
  · intro s hs
    exact ⟨(hm s hs).1, (hm s hs).2.trans hDM⟩
  · intro s hs y
    obtain ⟨hx, hy, h₁, h₂, _⟩ := hrad s hs y
    exact ⟨hx, hy, h₁, h₂, he s hs y⟩

end MeetWork

end DiffusionWaves
