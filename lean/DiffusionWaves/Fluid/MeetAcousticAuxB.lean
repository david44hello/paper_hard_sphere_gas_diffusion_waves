-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetAcousticAuxA

public import DiffusionWaves.Fluid.MeetAcousticAuxD

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

namespace AcousticAux

noncomputable def restConstant (P : FluidPar) (C₀ : ℝ) : ℝ :=
  4 * Real.sqrt P.γ + 4 * (P.γ - 1) * C₀ + 2 * (P.γ - 1) * (2 * P.α + 1)

noncomputable def fluxConstant (P : FluidPar) : ℝ :=
  P.μ₁ + 1 + 4 * (P.γ - 1) * (2 * P.α + 1)

lemma restConstant_nonneg (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    0 ≤ restConstant P C₀ := by
  have hγ : 0 ≤ P.γ - 1 := by linarith [P.one_lt_γ]
  have ha := P.α_pos
  have hc : 0 ≤ C₀ := by linarith
  unfold restConstant
  positivity

lemma fluxConstant_pos (P : FluidPar) : 0 < fluxConstant P := by
  have hγ : 0 ≤ P.γ - 1 := by linarith [P.one_lt_γ]
  have ha := P.α_pos
  have hm := P.μ₁_pos
  unfold fluxConstant
  positivity

lemma exp_part_bound (P : FluidPar) {s : ℝ} (hs : |s| ≤ 1) :
    |1 - Real.exp (-(s / P.cp))| ≤ 2 * |s| := by
  have hγ : 0 < P.γ - 1 := by linarith [P.one_lt_γ]
  have hcp : 1 ≤ P.cp := by
    unfold FluidPar.cp
    rw [le_div_iff₀ hγ]
    linarith
  have hd : |-(s / P.cp)| ≤ |s| := by
    rw [abs_neg, abs_div, abs_of_pos (by linarith : 0 < P.cp)]
    exact div_le_self (abs_nonneg s) hcp
  rw [abs_sub_comm]
  exact (Real.abs_exp_sub_one_le (hd.trans hs)).trans (by linarith)

/-- The sizes of the terms in the equations of the invariants. -/
structure PointBounds (P : FluidPar) (F : Flow) (K L t y : ℝ) : Prop where
  space_p : |dy (F.rp P) t y| ≤ 3 * F.absDU 1 t y
  space_m : |dy (F.rm P) t y| ≤ 3 * F.absDU 1 t y
  flux_p : |meetJp P F t y| ≤ L * F.J t y
  flux_m : |meetJm P F t y| ≤ L * F.J t y
  rest : |waveRest P F t y| ≤
    K * (|F.S t y| * F.absDU 1 t y + F.absDU 1 t y * F.J t y)

lemma point_bounds {P : FluidPar} {F : Flow} {I : Set ℝ} {C₀ : ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ)
    (hU : F.absU t y ≤ 1 / 2)
    (hsrc : |F.src t y| ≤ C₀ * (F.absDU 1 t y * F.J t y)) :
    PointBounds P F (restConstant P C₀) (fluxConstant P) t y := by
  have hγ : 0 < P.γ - 1 := by linarith [P.one_lt_γ]
  have hγ₀ := gamma_pos P
  have ha := P.α_pos
  have hμ := P.μ₁_pos
  have hp₀ : |F.p t y - 1| ≤ 1 / 2 := by
    refine le_trans ?_ hU
    unfold Flow.absU Flow.p'
    linarith only [abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  have hS : |F.S t y| ≤ 1 := by
    have hS' : |F.S t y| ≤ F.absU t y := by
      unfold Flow.absU
      linarith only [abs_nonneg (F.p' t y), abs_nonneg (F.u t y),
        abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
    linarith only [hS', hU]
  have hp₁ : 1 / 2 ≤ F.p t y := by linarith only [(abs_le.mp hp₀).1]
  have hp₂ : F.p t y ≤ 2 := by linarith only [(abs_le.mp hp₀).2]
  have hp : 0 < F.p t y := by linarith only [hp₁]
  have hc := sound_pos P hp
  obtain ⟨hc₁, hc₂⟩ := sound_bounds P hp₁ hp₂
  have hpress := (meet_pressure_smooth h).2 t ht y
  obtain ⟨bp, bu, _, _, _⟩ := meet_U_components F 1 t y
  have bp' : |dy F.p t y| ≤ F.absDU 1 t y := by
    rw [hpress]
    exact bp
  have bu' : |dy F.u t y| ≤ F.absDU 1 t y := bu
  have br : |F.Ru t y| ≤ F.absDR 0 t y := (meet_R_components F 0 t y).1
  obtain ⟨_, bj⟩ := meet_entropy_flux_bound P F t y hp₁ hpress
  obtain ⟨hU₁, hR₀, _⟩ := meet_diss_point F t y
  have hJ : F.J t y = F.absDU 1 t y + F.absDR 0 t y := rfl
  have hJ₀ : 0 ≤ F.J t y := by rw [hJ]; exact add_nonneg hU₁ hR₀
  have hUJ₀ : 0 ≤ F.absDU 1 t y * F.J t y := mul_nonneg hU₁ hJ₀
  have bq : |dy F.p t y / P.sound (F.p t y)| ≤ 2 * F.absDU 1 t y := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    nlinarith only [bp', hc₁, hU₁, mul_le_mul_of_nonneg_left hc₁ hU₁]
  have hg₀ : 0 ≤ fluxFactor P F t y := by
    unfold fluxFactor
    positivity
  have hg : fluxFactor P F t y ≤ 4 * (P.γ - 1) := by
    unfold fluxFactor
    rw [div_le_iff₀ hc]
    have hpc : F.p t y ≤ 4 * P.sound (F.p t y) := by linarith only [hp₂, hc₁]
    linarith only [mul_le_mul_of_nonneg_left hpc hγ.le]
  have hju : |meetJu P F t y| ≤ (P.μ₁ + 1) * F.J t y := by
    unfold meetJu
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hμ, hJ]
    have i₁ := mul_le_mul_of_nonneg_left bu' hμ.le
    have i₂ := mul_nonneg hμ.le hR₀
    linarith only [i₁, i₂, br, hU₁]
  have hjs : |fluxFactor P F t y * meetEntropyFlux P F t y| ≤
      4 * (P.γ - 1) * (2 * P.α + 1) * F.J t y := by
    rw [abs_mul, abs_of_nonneg hg₀, mul_assoc (4 * (P.γ - 1))]
    exact mul_le_mul hg bj (abs_nonneg _) (by positivity)
  obtain ⟨y₁, y₂⟩ := invariant_space h ht y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [y₁]
    exact (abs_add_le _ _).trans (by linarith only [bu', bq])
  · rw [y₂]
    exact (abs_sub _ _).trans (by linarith only [bu', bq])
  · refine (abs_add_le (meetJu P F t y)
      (fluxFactor P F t y * meetEntropyFlux P F t y)).trans ?_
    unfold fluxConstant
    linarith only [hju, hjs]
  · refine (abs_sub (meetJu P F t y)
      (fluxFactor P F t y * meetEntropyFlux P F t y)).trans ?_
    unfold fluxConstant
    linarith only [hju, hjs]
  · have b₁ : |P.sound (F.p t y) * (1 - Real.exp (-(F.S t y / P.cp))) * dy F.u t y| ≤
        4 * Real.sqrt P.γ * (|F.S t y| * F.absDU 1 t y) := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
      calc
        _ ≤ (2 * Real.sqrt P.γ) * (2 * |F.S t y|) * F.absDU 1 t y :=
          mul_le_mul (mul_le_mul hc₂ (exp_part_bound P hS) (abs_nonneg _)
            (by positivity)) bu' (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have b₂ : |fluxFactor P F t y * F.src t y| ≤
        4 * (P.γ - 1) * C₀ * (F.absDU 1 t y * F.J t y) := by
      rw [abs_mul, abs_of_nonneg hg₀, mul_assoc (4 * (P.γ - 1))]
      exact mul_le_mul hg hsrc (abs_nonneg _) (by positivity)
    have hq : |(P.γ - 1) * (1 - (P.γ + 1) / (2 * P.γ))| ≤ P.γ - 1 := by
      have hq₀ : 0 ≤ (P.γ + 1) / (2 * P.γ) := by positivity
      have hq₁ : (P.γ + 1) / (2 * P.γ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith only [hγ]
      rw [abs_of_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hq₁))]
      exact mul_le_of_le_one_right hγ.le (by linarith only [hq₀])
    have b₃ : |(P.γ - 1) * (1 - (P.γ + 1) / (2 * P.γ)) *
        (dy F.p t y / P.sound (F.p t y)) * meetEntropyFlux P F t y| ≤
        2 * (P.γ - 1) * (2 * P.α + 1) * (F.absDU 1 t y * F.J t y) := by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ ((P.γ - 1) * (2 * F.absDU 1 t y)) * ((2 * P.α + 1) * F.J t y) :=
          mul_le_mul (mul_le_mul hq bq (abs_nonneg _) hγ.le) bj (abs_nonneg _)
            (by positivity)
        _ = _ := by ring
    unfold waveRest
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    have hSU : 0 ≤ |F.S t y| * F.absDU 1 t y := mul_nonneg (abs_nonneg _) hU₁
    have hC₀ : 0 ≤ C₀ * (F.absDU 1 t y * F.J t y) := (abs_nonneg _).trans hsrc
    have n₁ := mul_nonneg (Real.sqrt_nonneg P.γ) hUJ₀
    have n₂ := mul_nonneg hγ.le hC₀
    have n₃ : 0 ≤ (P.γ - 1) * (2 * P.α + 1) * (|F.S t y| * F.absDU 1 t y) := by
      positivity
    have n₄ : 0 ≤ (P.γ - 1) * C₀ * (|F.S t y| * F.absDU 1 t y) := by
      by_cases hz : F.absDU 1 t y * F.J t y = 0
      · have hz' : F.absDU 1 t y = 0 := by
          rcases mul_eq_zero.mp hz with h₀ | h₀
          · exact h₀
          · linarith only [h₀, hJ, hU₁, hR₀]
        rw [hz']
        simp
      · have hC : 0 ≤ C₀ := by
          by_contra hn
          have := mul_neg_of_neg_of_pos (not_le.mp hn)
            (lt_of_le_of_ne hUJ₀ (Ne.symm hz))
          linarith only [this, hC₀]
        positivity
    unfold restConstant
    linarith only [b₁, b₂, b₃, n₁, n₂, n₃, n₄]

section wave

variable {P : FluidPar} {F : Flow} {I : Set ℝ} {ρ C : ℝ} {η ξ : MeetField}

/-- The square on which the entropy is defined. -/
def entropySquare (ρ : ℝ) : Set (ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ

lemma entropySquare_open (ρ : ℝ) : IsOpen (entropySquare ρ) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma entropy_plane (hη : IsPlusEntropy P 2 ρ C η ξ) :
    PlaneSmooth (entropySquare ρ) η ∧ PlaneSmooth (entropySquare ρ) ξ :=
  ⟨fun _ hz => hη.smooth_η.contDiffAt ((entropySquare_open ρ).mem_nhds hz),
    fun _ hz => hη.smooth_ξ.contDiffAt ((entropySquare_open ρ).mem_nhds hz)⟩

/-- Bounds for the first and the second derivatives of the entropy. -/
lemma entropy_derivatives (hη : IsPlusEntropy P 2 ρ C η ξ)
    (hq : MeetQuadratic P ρ C η ξ) {a b : ℝ}
    (ha : a ∈ Ioo (-ρ) ρ) (hb : b ∈ Ioo (-ρ) ρ) (hs : |a| + |b| ≤ 1) :
    |dt η a b| ≤ |C| * |a| ∧ |dy η a b| ≤ |C| * |a| ∧
    |dt (dt η) a b| ≤ 2 + |C| ∧ |dt (dy η) a b| ≤ 2 + |C| ∧
    |dy (dy η) a b| ≤ 2 + |C| := by
  obtain ⟨_, _, hm, hp⟩ := hq a ha b hb
  obtain ⟨h₁, h₂, h₃⟩ := hη.second a ha b hb
  have hn := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hC : C * (|a| + |b|) ^ (2 - 1) ≤ |C| := by
    rw [show 2 - 1 = 1 by norm_num, pow_one]
    calc
      _ ≤ |C| * (|a| + |b|) := mul_le_mul_of_nonneg_right (le_abs_self C) hn
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg C)
      _ = |C| := mul_one _
  have he : (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * a ^ (2 - 2)) = 2 := by norm_num
  rw [he] at h₁
  have ha₁ : |a| ≤ 1 := by linarith only [hs, abs_nonneg b]
  have ha₂ : a ^ 2 ≤ |a| := by
    nlinarith only [mul_le_mul_of_nonneg_left ha₁ (abs_nonneg a), sq_abs a]
  refine ⟨hp.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg a)),
    hm.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg a)).trans
      (mul_le_mul_of_nonneg_left ha₂ (abs_nonneg C))), ?_, ?_, ?_⟩
  · change |dt (dt η) a b - 2| ≤ _ at h₁
    have h := abs_le.mp (h₁.trans hC)
    have hC' := abs_nonneg C
    exact abs_le.mpr ⟨by linarith only [h.1, hC'], by linarith only [h.2]⟩
  · change |dt (dy η) a b| ≤ _ at h₂
    linarith only [h₂.trans hC]
  · change |dy (dy η) a b| ≤ _ at h₃
    linarith only [h₃.trans hC]

/-- The source of one wave is bounded by the dissipation and the mixed term. -/
lemma wave_point (hη : IsPlusEntropy P 2 ρ C η ξ) (hq : MeetQuadratic P ρ C η ξ)
    {X Z A B : MeetField} {t y σ K L : ℝ} (ht : t ∈ I)
    (hσ : |σ| = 1) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hX : MeetSmooth I X) (hZ : MeetSmooth I Z)
    (hA : MeetSmooth I A) (hB : MeetSmooth I B)
    (hx : X t y ∈ Ioo (-ρ) ρ) (hz : Z t y ∈ Ioo (-ρ) ρ)
    (hs : |X t y| + |Z t y| ≤ 1)
    (hc : P.chat (X t y - Z t y) = P.sound (F.p t y))
    (e₁ : dt X t y + σ * (P.sound (F.p t y) * dy X t y - dy A t y) =
      waveRest P F t y)
    (e₂ : dt Z t y - σ * (P.sound (F.p t y) * dy Z t y + dy B t y) =
      -waveRest P F t y)
    (bX : |dy X t y| ≤ 3 * F.absDU 1 t y) (bZ : |dy Z t y| ≤ 3 * F.absDU 1 t y)
    (bA : |A t y| ≤ L * F.J t y) (bB : |B t y| ≤ L * F.J t y)
    (bE : |waveRest P F t y| ≤
      K * (|F.S t y| * F.absDU 1 t y + F.absDU 1 t y * F.J t y)) :
    |dt (fun s x => η (X s x) (Z s x)) t y + dy (waveFlux σ η ξ X Z A B) t y| ≤
      (4 * |C| * K + 24 * (2 + |C|) * L) *
        (meetDissField F t y +
          |F.S t y| * (|X t y| + |Z t y|) * F.absDU 1 t y) := by
  obtain ⟨sη, sξ⟩ := entropy_plane hη
  have hm : (X t y, Z t y) ∈ entropySquare ρ := ⟨hx, hz⟩
  have hf₁ : dt ξ (X t y) (Z t y) =
      P.sound (F.p t y) * dt η (X t y) (Z t y) := by
    rw [← hc]
    exact hη.flux_p _ hx _ hz
  have hf₂ : dy ξ (X t y) (Z t y) =
      -(P.sound (F.p t y) * dy η (X t y) (Z t y)) := by
    rw [← hc]
    exact hη.flux_m _ hx _ hz
  rw [wave_balance (entropySquare_open ρ) sη sξ ht hX hZ hA hB hm hf₁ hf₂ e₁ e₂]
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := entropy_derivatives hη hq hx hz hs
  obtain ⟨hU, hR, _⟩ := meet_diss_point F t y
  have hJ : F.absDU 1 t y ≤ F.J t y := le_add_of_nonneg_right hR
  exact wave_source_scalar hσ (abs_nonneg C) (by positivity) hK hL
    d₁ d₂ d₃ d₄ d₅ bX bZ bA bB bE (le_add_of_nonneg_right (abs_nonneg _)) hs
    (abs_nonneg _) hU hJ (meet_J_square F t y)

lemma plus_flux_eq :
    (meetAcoustic P F η ξ (fun _ => 0)).fp =
      waveFlux 1 η ξ (F.rp P) (F.rm P) (meetJp P F) (meetJm P F) := by
  funext s x
  exact (one_mul _).symm

lemma minus_flux_eq :
    (meetAcoustic P F η ξ (fun _ => 0)).fm =
      waveFlux (-1) η ξ (fun s x => -(F.rm P s x)) (fun s x => -(F.rp P s x))
        (meetJm P F) (meetJp P F) := by
  have h : ∀ a b : ℝ, -a + b = (-1) * (a - b) := fun a b => by ring
  funext s x
  exact h _ _

end wave

lemma meet_acoustic_point (P : FluidPar) {C₀ ρ C : ℝ}
    {η ξ : MeetField} (hC₀ : 1 ≤ C₀) (hρ : 0 < ρ)
    (hη : IsPlusEntropy P 2 ρ C η ξ) (hq : MeetQuadratic P ρ C η ξ) :
    ∃ L > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (I : Set ℝ) (F : Flow), F.Solves P I →
      ∀ t ∈ I, ∀ y, F.absU t y ≤ δ →
      |F.src t y| ≤ C₀ * (F.absDU 1 t y * F.J t y) →
      MeetAcousticPoint P F η ξ L t y := by
  have hR : 0 < meetRConstant P := by
    unfold meetRConstant
    positivity
  have hL₁ := fluxConstant_pos P
  have hK := restConstant_nonneg P hC₀
  set L₁ := fluxConstant P with hL₁'
  set K := restConstant P C₀ with hK'
  let L₀ := 4 * |C| * K + 24 * (2 + |C|) * L₁
  have hL₀ : 0 ≤ L₀ := by positivity
  refine ⟨2 * L₁ + L₀, by positivity,
    min (1 / 2) (min (ρ / (2 * meetRConstant P)) (1 / (2 * meetRConstant P))),
    by positivity, ?_⟩
  intro I F h t ht y hU hsrc
  have hU₁ : F.absU t y ≤ 1 / 2 := hU.trans (min_le_left _ _)
  have hU₂ := hU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU₃ := hU.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hU₂ hU₃
  have hp := h.p_pos t ht y
  obtain ⟨b₁, b₂⟩ := meet_r_bound P F hp
  have hx : F.rp P t y ∈ Ioo (-ρ) ρ :=
    abs_lt.mp (by linarith only [b₁, hU₂, hρ])
  have hz : F.rm P t y ∈ Ioo (-ρ) ρ :=
    abs_lt.mp (by linarith only [b₂, hU₂, hρ])
  have hs : |F.rp P t y| + |F.rm P t y| ≤ 1 := by linarith only [b₁, b₂, hU₃]
  have hx' : -(F.rp P t y) ∈ Ioo (-ρ) ρ :=
    ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have hz' : -(F.rm P t y) ∈ Ioo (-ρ) ρ :=
    ⟨by linarith only [hz.2], by linarith only [hz.1]⟩
  have hb : PointBounds P F K L₁ t y := point_bounds h ht y hU₁ hsrc
  obtain ⟨sη, sξ⟩ := entropy_plane hη
  have sp := rp_smooth h
  have sm := rm_smooth h
  have jp := jp_smooth h
  have jm := jm_smooth h
  have sp' : MeetSmooth I (fun s x => -(F.rp P s x)) := fun s hs x => (sp s hs x).neg
  have sm' : MeetSmooth I (fun s x => -(F.rm P s x)) := fun s hs x => (sm s hs x).neg
  have ho := entropySquare_open ρ
  have hm : (F.rp P t y, F.rm P t y) ∈ entropySquare ρ := ⟨hx, hz⟩
  have hm' : (-(F.rm P t y), -(F.rp P t y)) ∈ entropySquare ρ := ⟨hz', hx'⟩
  obtain ⟨q₁, q₂⟩ := invariant_equations h ht y
  have hchat := chat_invariants P F hp
  have t₁ : dt (fun s x => -(F.rm P s x)) t y = -dt (F.rm P) t y :=
    ((sm.diff_t ht y).hasDerivAt.neg).deriv
  have t₂ : dt (fun s x => -(F.rp P s x)) t y = -dt (F.rp P) t y :=
    ((sp.diff_t ht y).hasDerivAt.neg).deriv
  have y₁ : dy (fun s x => -(F.rm P s x)) t y = -dy (F.rm P) t y :=
    ((sm.diff_y ht y).hasDerivAt.neg).deriv
  have y₂ : dy (fun s x => -(F.rp P s x)) t y = -dy (F.rp P) t y :=
    ((sp.diff_y ht y).hasDerivAt.neg).deriv
  obtain ⟨hU₀, hR₀, hG⟩ := meet_diss_point F t y
  have hG₀ : 0 ≤ meetDissField F t y :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hG
  have hW₀ : 0 ≤ meetDissField F t y + meetWaveSource P F t y := by
    unfold meetWaveSource
    positivity
  have hJ₀ : 0 ≤ F.J t y := add_nonneg hU₀ hR₀
  have hle : L₀ * (meetDissField F t y + meetWaveSource P F t y) ≤
      (2 * L₁ + L₀) * (meetDissField F t y + meetWaveSource P F t y) :=
    mul_le_mul_of_nonneg_right (by linarith only [hL₁]) hW₀
  refine ⟨plane_comp (v := η) (X := F.rp P) (Z := F.rm P)
      (sη _ hm) (sp t ht y) (sm t ht y),
    plane_comp (v := η) (X := fun s x => -(F.rm P s x)) (Z := fun s x => -(F.rp P s x))
      (sη _ hm') (sm' t ht y) (sp' t ht y), ?_, ?_, ?_, ?_, ?_⟩
  · rw [plus_flux_eq]
    exact waveFlux_smooth ho sη sξ 1 hm (sp t ht y) (sm t ht y) (jp t ht y) (jm t ht y)
  · rw [minus_flux_eq]
    exact waveFlux_smooth ho sη sξ (-1) hm' (sm' t ht y) (sp' t ht y)
      (jm t ht y) (jp t ht y)
  · have i := mul_nonneg hL₀ hJ₀
    linarith only [hb.flux_p, hb.flux_m, i]
  · rw [plus_flux_eq]
    refine le_trans ?_ hle
    exact wave_point hη hq ht (abs_one) hK hL₁.le sp sm jp jm hx hz hs hchat
      (by rw [one_mul]; exact q₁) (by rw [one_mul]; exact q₂)
      hb.space_p hb.space_m hb.flux_p hb.flux_m hb.rest
  · rw [minus_flux_eq]
    refine le_trans ?_ hle
    have hw := wave_point (F := F) (K := K) (L := L₁) (σ := -1) (y := y) hη hq ht
      (by rw [abs_neg, abs_one]) hK hL₁.le sm' sp' jm jp hz' hx'
      (by rw [abs_neg, abs_neg, add_comm]; exact hs)
      (by rw [neg_sub_neg]; exact hchat)
      (by rw [t₁, y₁]; linear_combination -q₂)
      (by rw [t₂, y₂]; linear_combination -q₁)
      (by rw [y₁, abs_neg]; exact hb.space_m)
      (by rw [y₂, abs_neg]; exact hb.space_p)
      hb.flux_m hb.flux_p hb.rest
    have he : |F.S t y| * (|-(F.rm P t y)| + |-(F.rp P t y)|) * F.absDU 1 t y =
        meetWaveSource P F t y := by
      rw [abs_neg, abs_neg, add_comm (|F.rm P t y|)]
      rfl
    rw [he] at hw
    exact hw

end AcousticAux

end MeetWork

end DiffusionWaves
