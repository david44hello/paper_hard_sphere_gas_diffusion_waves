-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetAcoustic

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

lemma meet_current_of_regular {a b D K R : ℝ} {d f w : MeetField}
    (hr : MeetRegular a b d f) (hw : MeetMass a b w D)
    (hK : 2 * D ≤ K)
    (hd : ∀ t ∈ Icc a b, ∀ y, 0 ≤ d t y ∧ d t y ≤ 2 * w t y)
    (hs : MeetBudget a b (fun t y => |dt d t y + dy f t y|) R) :
    MeetCurrent a b d f K R := by
  refine ⟨hr.smooth_d, hr.smooth_f, fun t ht y => (hd t ht y).1,
    ?_, hr.bounded, hr.flux_int, hs⟩
  intro t ht
  obtain ⟨hi, hm⟩ := hw t ht
  refine ⟨hr.int_d t ht, ?_⟩
  calc
    _ ≤ ∫ y, 2 * w t y :=
      integral_mono (hr.int_d t ht) (hi.const_mul 2) fun y => (hd t ht y).2
    _ = 2 * ∫ y, w t y := integral_const_mul _ _
    _ ≤ 2 * D := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ K := hK

/-- The corrected acoustic fluxes absorb the spatial derivatives of the errors. -/
lemma meet_acoustic_currents (P : FluidPar) {C₀ ρ C : ℝ}
    {η ξ : MeetField} (hC₀ : 1 ≤ C₀) (hρ : 0 < ρ)
    (hη : IsPlusEntropy P 2 ρ C η ξ) (hq : MeetQuadratic P ρ C η ξ) :
    ∃ K > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t ∈ Ico t₀ b, N t ≤ κ → MeetDissipation C₀ t₀ t F →
      ∃ W : MeetWaves,
        MeetWaveControl t₀ t (meetSq (F.rp P)) (meetSq (F.rm P)) W K
          (meetIntegral t₀ t
            (meetSq F.S * (meetSq (F.rp P) + meetSq (F.rm P)))) ∧
        ∀ s ∈ Icc t₀ t, ∀ y,
          MeetTracks ρ C η ξ (F.rp P s y) (F.rm P s y)
            (W.dp s y) (W.fp s y) (W.err s) ∧
          MeetTracks ρ C η ξ (-(F.rm P s y)) (-(F.rp P s y))
            (W.dm s y) (-(W.fm s y)) (W.err s) := by
  obtain ⟨D, hD, κ, hκ, hdata⟩ := meet_acoustic_data P hC₀ hρ hη hq
  let T := meetDissConstant C₀
  let K := max (2 * D) (D * (2 * T + 1))
  have hc : 0 < C₀ := by linarith
  have hT : 0 ≤ T := by
    unfold T meetDissConstant
    positivity
  have hK₁ : 2 * D ≤ K := le_max_left _ _
  have hK₂ : D * (2 * T + 1) ≤ K := le_max_right _ _
  have hDK : D ≤ K := by linarith only [hD, hK₁]
  have hK : 0 < K := lt_of_lt_of_le hD hDK
  refine ⟨K, hK, min κ (1 / (2 * C₀)),
    ⟨lt_min hκ.1 (by positivity), lt_of_le_of_lt (min_le_left _ _) hκ.2⟩, ?_⟩
  intro t₀ b N₀ N Δ F h t ht hn hd
  have hn₁ : N t ≤ κ := hn.trans (min_le_left _ _)
  have hn₂ : N t ≤ 1 / (2 * C₀) := hn.trans (min_le_right _ _)
  obtain ⟨err, hw⟩ := hdata t₀ b N₀ N Δ F h t ht hn₁ hd
  let W := meetAcoustic P F η ξ err
  have hp : ∀ s ∈ Icc t₀ t, ∀ y, 1 / 2 ≤ F.p s y :=
    fun s hs y => (meet_small_U hC₀ h ht hn₂ hs y).2.1
  have hr := meet_stationary_regular h ht hp
  have hG : MeetBudget t₀ t (meetDissField F) T :=
    meet_diss_budget hd hr.int_U₁ hr.int_U₂ hr.int_R hr.int_R₁
  have hX : MeetFinite t₀ t (meetMixed P F) := hr.entropy.finite
  let X := meetIntegral t₀ t (meetMixed P F)
  have hR : D * (2 * T + 1) * (1 + Real.sqrt X) ≤ K * (1 + Real.sqrt X) :=
    mul_le_mul_of_nonneg_right hK₂ (by positivity)
  have hsp := meetBudget_enlarge
    (meet_source_budget hD.le hT hw.plus hG hX hw.source_p) hR
  have hsm := meetBudget_enlarge
    (meet_source_budget hD.le hT hw.minus hG hX hw.source_m) hR
  have htracks : ∀ s ∈ Icc t₀ t, ∀ y,
      MeetTracks ρ C η ξ (F.rp P s y) (F.rm P s y)
        (W.dp s y) (W.fp s y) (W.err s) ∧
      MeetTracks ρ C η ξ (-(F.rm P s y)) (-(F.rp P s y))
        (W.dm s y) (-(W.fm s y)) (W.err s) := by
    intro s hs y
    obtain ⟨hx, hy, hs₁, hc₁, hJ⟩ := hw.small s hs y
    exact meet_acoustic_tracks hq hx hy hs₁ hc₁ hJ
  have hsep : MeetSeparated t₀ t (meetSq (F.rp P)) (meetSq (F.rm P)) W := by
    intro s hs y
    exact meet_reflection hq (hw.err_nonneg s hs)
      (htracks s hs y).1 (htracks s hs y).2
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
  refine ⟨W, ?_, htracks⟩
  refine ⟨meet_current_of_regular hw.plus hw.mass hK₁ hdp hsp,
    meet_current_of_regular hw.minus hw.mass hK₁ hdm hsm,
    ?_, fun s hs y => (hw.sup s hs y).trans hDK,
    hw.err_int, hw.err_nonneg, hw.err_le.trans hDK, hw.finite⟩
  intro s hs
  exact ⟨(hw.mass s hs).1, (hw.mass s hs).2.trans hDK⟩

end MeetWork

open MeetWork

/-- **Lemma 5.8, meetings:** waves of different speeds meet only for a short time. -/
theorem meetings (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, N t₂ ≤ κ →
        ∫ s in t₀..t₂, ∫ y, F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) ≤ C ∧
        ∫ s in t₀..t₂, ∫ y, F.rp P s y ^ 2 * F.rm P s y ^ 2 ≤ C ∧
        ∫ s in t₀..t₂, ∫ y, dy (F.St P) s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) ≤
          C * Lam2 (N t₁) (N t₂) (∫ s in t₁..t₂, Δ s) := by
  obtain ⟨C₁, hC₁, κ₁, hκ₁, hsm⟩ := entropy_smooth P hC₀
  obtain ⟨ρ, hρ, Cq, η, ξ, hη, hsharp⟩ := exists_quadraticEntropy P
  have hq : MeetQuadratic P ρ Cq η ξ := by
    intro x hx y hy
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hsharp x hx y hy
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨A, hA, κ₂, hκ₂, hidle⟩ :=
    meet_stationary_currents P hC₀ hC₁
  obtain ⟨K, hK, κ₃, hκ₃, hwave⟩ :=
    meet_acoustic_currents P hC₀ hρ hη hq
  let H := max (A * K) (K * K)
  have hH : 0 < H := lt_of_lt_of_le (mul_pos hA hK) (le_max_left _ _)
  refine ⟨96 * H + (8 * H) ^ 2, by positivity, min κ₁ (min κ₂ κ₃),
    ⟨lt_min hκ₁.1 (lt_min hκ₂.1 hκ₃.1),
      lt_of_le_of_lt (min_le_left _ _) hκ₁.2⟩, ?_⟩
  intro t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ hn
  have ht : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have hn₁ : N t₂ ≤ κ₁ := hn.trans (min_le_left _ _)
  have hn₂₃ : N t₂ ≤ min κ₂ κ₃ := hn.trans (min_le_right _ _)
  have hn₂ : N t₂ ≤ κ₂ := hn₂₃.trans (min_le_left _ _)
  have hn₃ : N t₂ ≤ κ₃ := hn₂₃.trans (min_le_right _ _)
  have hd := meet_dissipation hC₀ h ht (hn₁.trans hκ₁.2.le)
  have hL := meet_lam_nonneg h ht₁ ht₂
  obtain ⟨hsup, hint, _⟩ :=
    hsm t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ hn₁
  obtain ⟨hv, hz⟩ :=
    hidle t₀ b N₀ N Δ F h t₂ ht hn₂ hd _ hL hsup hint
  obtain ⟨W, hw, htracks⟩ :=
    hwave t₀ b N₀ N Δ F h t₂ ht hn₃ hd
  have hs : MeetSeparated t₀ t₂ (meetSq (F.rp P)) (meetSq (F.rm P)) W := by
    intro s hst y
    obtain ⟨ha, hb⟩ := htracks s hst y
    exact meet_reflection hq (hw.err_nonneg s hst) ha hb
  have hp : ∀ t y, 0 ≤ meetSq (F.rp P) t y :=
    fun t y => sq_nonneg (F.rp P t y)
  have hm : ∀ t y, 0 ≤ meetSq (F.rm P) t y :=
    fun t y => sq_nonneg (F.rm P t y)
  exact meet_combine ht.1 hA hK hL hp hm hv hz hw hs

end DiffusionWaves
