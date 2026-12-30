-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepInteractionAuxD

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

open SteepAcoustic

lemma steep_cost_le (P : FluidPar) (F : Flow) (t y : ℝ) :
    cost P F t y ≤ 3 * steepDrag P F t y := by
  unfold cost diss meeting steepDrag steepMixS steepMixR
  nlinarith only [sq_nonneg (F.absDU 1 t y - F.absDU 2 t y),
    sq_nonneg (F.absDU 2 t y - F.absDR 0 t y),
    sq_nonneg (F.absDU 1 t y - F.absDR 0 t y), sq_nonneg (F.absDR 1 t y),
    sq_nonneg (F.rp P t y * F.rm P t y), sq_nonneg (F.S t y * F.rp P t y),
    sq_nonneg (F.S t y * F.rm P t y)]

lemma steep_grad_le (P : FluidPar) (F : Flow) (t y : ℝ) :
    gradSize P F t y ≤ 2 * Real.sqrt (steepDrag P F t y) := by
  have hd := steep_drag_nonneg P F t y
  unfold gradSize
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hd]
  linarith only [steep_cost_le P F t y, hd]

lemma steep_source_drag (P : FluidPar) (F : Flow) (t y : ℝ) :
    F.absDU 1 t y * F.J t y ≤ 2 * steepDrag P F t y := by
  unfold Flow.J steepDrag steepMixS steepMixR
  nlinarith only [sq_nonneg (F.absDU 1 t y - F.absDR 0 t y),
    sq_nonneg (F.absDU 1 t y), sq_nonneg (F.absDU 2 t y), sq_nonneg (F.absDR 0 t y),
    sq_nonneg (F.absDR 1 t y),
    sq_nonneg (F.rp P t y * F.rm P t y), sq_nonneg (F.S t y * F.rp P t y),
    sq_nonneg (F.S t y * F.rm P t y)]

lemma steep_enlarge {x a K w : ℝ} (h : x ≤ a * w) (hK : a ≤ K) (hw : 0 ≤ w) :
    x ≤ K * w := h.trans (mul_le_mul_of_nonneg_right hK hw)

lemma steep_mass_front (P : FluidPar) (F : Flow) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (t y : ℝ) :
    front P F σ t y ^ 2 + (-front P F (-σ) t y) ^ 2 = steepMass P F t y := by
  rcases hσ with rfl | rfl <;> norm_num [front, steepMass] <;> ring

/-- The bounds for the profiles at one point. -/
structure SteepPoint (P : FluidPar) (F : Flow) (η ξ : ℝ → ℝ → ℝ)
    (σ K t y : ℝ) : Prop where
  ac : ∃ K' : ℝ, AcousticPoint P F η ξ σ K' t y
  z₀ : |(steepProfiles P F η ξ σ).z t y| ≤ K * F.absU t y
  z₁ : |(steepProfiles P F η ξ σ).z t y| * Real.sqrt (steepMass P F t y) ≤
    K * (steepMass P F t y + Real.sqrt (steepDrag P F t y))
  A : |(steepProfiles P F η ξ σ).A t y| ≤ K * F.absU t y ^ 2
  e : |(steepProfiles P F η ξ σ).e t y| ≤ K * steepMass P F t y
  f : |(steepProfiles P F η ξ σ).f t y| ≤ K * (F.absU t y * steepMass P F t y)
  J : |(steepProfiles P F η ξ σ).J t y| ≤ K * Real.sqrt (steepDrag P F t y)
  H : |(steepProfiles P F η ξ σ).H t y| ≤
    K * (Real.sqrt (steepMass P F t y) * Real.sqrt (steepDrag P F t y))
  R : |(steepProfiles P F η ξ σ).R t y| ≤ K * steepDrag P F t y
  src : |(steepProfiles P F η ξ σ).src t y| ≤ K * steepDrag P F t y
  mass : steepMass P F t y ≤ K * F.absU t y ^ 2
  et : |dt (steepProfiles P F η ξ σ).e t y| ≤
    K * (F.absU t y ^ 2 + dt F.u t y ^ 2 + dt F.p' t y ^ 2)
  side : steepSide P F η ξ σ t y =
    (steepProfiles P F η ξ σ).z t y * (steepProfiles P F η ξ σ).f t y -
      (steepProfiles P F η ξ σ).A t y * (steepProfiles P F η ξ σ).e t y

/-- The time derivative of the entropy is quadratic. -/
lemma steep_e_time (P : FluidPar) {ρ C : ℝ} {η ξ : ℝ → ℝ → ℝ}
    (hent : IsPlusEntropy P 2 ρ C η ξ) (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ K > (0 : ℝ), ∀ (F : Flow) (I : Set ℝ) (σ t y : ℝ),
      F.Solves P I → t ∈ I → (σ = 1 ∨ σ = -1) → F.absU t y ≤ 1 / 2 →
      front P F σ t y ∈ Ioo (-ρ) ρ → -front P F (-σ) t y ∈ Ioo (-ρ) ρ →
      |dt (acousticQ P F η σ) t y| ≤
        K * (F.absU t y ^ 2 + dt F.u t y ^ 2 + dt F.p' t y ^ 2) := by
  obtain ⟨M, hM, hcoef⟩ := acoustic_coefficients P
  let Z := |C| * (1 + 2 * |ρ|)
  let Q := 2 + Z
  let N := MeetWork.meetRConstant P
  have hQ : 0 < Q := by unfold Q Z; positivity
  refine ⟨Q * (2 * N ^ 2 + 1 + M ^ 2), by positivity, ?_⟩
  intro F I σ t y h ht hσ hu ha hv
  have hρ : 0 < ρ := by linarith [ha.1, ha.2]
  have hp := h.p_pos t ht y
  have hpI : F.p t y ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    unfold Flow.absU Flow.p' at hu
    constructor <;> linarith [le_abs_self (F.p t y - 1), neg_le_abs (F.p t y - 1),
      abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y),
      abs_nonneg (F.S t y)]
  obtain ⟨hsh, _, hi, _, _, _⟩ := hcoef _ hpI
  have hrp := (pressure_regular h ht y).1
  have hru := (tame_regular h.isOpen h.tame_u ht y).1
  have hrs : Regular (fun r x => soundShift P (F.p r x)) t y := hsh.comp (t, y) hrp
  have hdu : Regular (fun r x => σ * F.u r x) t y := (regular_const σ t y).mul hru
  obtain ⟨hfa, hfv⟩ := oriented_front P F hσ
  have hra : Regular (front P F σ) t y := by
    rw [hfa]
    exact hdu.add hrs
  have hrv : Regular (fun r x => -front P F (-σ) r x) t y := by
    rw [hfv]
    exact hdu.sub hrs
  have hst := (sound_shift_deriv P hp).comp t (regular_time hrp)
  have hut := (regular_time hru).const_mul σ
  have hta : dt (front P F σ) t y =
      σ * dt F.u t y + (P.sound (F.p t y))⁻¹ * dt F.p t y := by
    rw [hfa]
    exact (hut.add hst).deriv
  have htv : dt (fun r x => -front P F (-σ) r x) t y =
      σ * dt F.u t y - (P.sound (F.p t y))⁻¹ * dt F.p t y := by
    rw [hfv]
    exact (hut.sub hst).deriv
  have htp : dt F.p' t y = dt F.p t y := ((regular_time hrp).sub_const 1).deriv
  have hn : Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ∈
      𝓝 (front P F σ t y, -front P F (-σ) t y) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ha, hv⟩
  have hη' : Regular η (front P F σ t y) (-front P F (-σ) t y) :=
    hent.smooth_η.contDiffAt hn
  have hq := (compose_derivs (g := η) (a := front P F σ)
    (v := fun r x => -front P F (-σ) r x) hη' hra hrv).1
  have hb := entropy_partial_bounds hent
    (fun r hr s hs => ⟨(he r hr s hs).2.2.1, (he r hr s hs).2.2.2.1⟩) ha hv
  obtain ⟨hb₁, hb₂, _⟩ := hb
  have hQe : 2 + |C| * (1 + 2 * ρ) = Q := by
    unfold Q Z
    rw [abs_of_pos hρ]
  rw [hQe] at hb₁ hb₂
  have hr : |front P F σ t y| ≤ N * F.absU t y := by
    obtain ⟨h₁, h₂⟩ := MeetWork.meet_r_bound P F hp
    rcases hσ with rfl | rfl
    · simpa [front] using h₁
    · have : front P F (-1) t y = -F.rm P t y := by norm_num [front]
      rw [this, abs_neg]
      exact h₂
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hU : |σ * dt F.u t y| = |dt F.u t y| := by rw [abs_mul, hσ', one_mul]
  have hV : |(P.sound (F.p t y))⁻¹ * dt F.p t y| ≤ M * |dt F.p t y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have h₁ : |dt (front P F σ) t y| ≤ |dt F.u t y| + M * |dt F.p t y| := by
    rw [hta]
    refine (abs_add_le _ _).trans ?_
    rw [hU]
    exact add_le_add le_rfl hV
  have h₂ : |dt (fun r x => -front P F (-σ) r x) t y| ≤
      |dt F.u t y| + M * |dt F.p t y| := by
    rw [htv]
    refine (steep_abs_sub _ _).trans ?_
    rw [hU]
    exact add_le_add le_rfl hV
  have hr₂ : front P F σ t y ^ 2 ≤ N ^ 2 * F.absU t y ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  change |dt (composeWave η (front P F σ) (fun r x => -front P F (-σ) r x)) t y| ≤ _
  rw [hq, htp]
  have h₃ := steep_mul_abs hb₁ h₁
  have h₄ := steep_mul_abs hb₂ h₂
  have hsum := (abs_add_le _ _).trans (add_le_add h₃ h₄)
  refine hsum.trans ?_
  have hx : 2 * (|front P F σ t y| * (|dt F.u t y| + M * |dt F.p t y|)) ≤
      2 * front P F σ t y ^ 2 + dt F.u t y ^ 2 + M ^ 2 * dt F.p t y ^ 2 := by
    nlinarith only [sq_nonneg (|front P F σ t y| - |dt F.u t y|),
      sq_nonneg (|front P F σ t y| - M * |dt F.p t y|),
      sq_abs (front P F σ t y), sq_abs (dt F.u t y), sq_abs (dt F.p t y)]
  have hx' : 2 * front P F σ t y ^ 2 + dt F.u t y ^ 2 + M ^ 2 * dt F.p t y ^ 2 ≤
      (2 * N ^ 2 + 1 + M ^ 2) * (F.absU t y ^ 2 + dt F.u t y ^ 2 + dt F.p t y ^ 2) := by
    have k₁ : 0 ≤ (1 + M ^ 2) * F.absU t y ^ 2 := by positivity
    have k₂ : 0 ≤ (2 * N ^ 2 + M ^ 2) * dt F.u t y ^ 2 := by positivity
    have k₃ : 0 ≤ (2 * N ^ 2 + 1) * dt F.p t y ^ 2 := by positivity
    linarith only [hr₂, k₁, k₂, k₃]
  calc
    _ = Q * (2 * (|front P F σ t y| * (|dt F.u t y| + M * |dt F.p t y|))) := by ring
    _ ≤ Q * ((2 * N ^ 2 + 1 + M ^ 2) *
        (F.absU t y ^ 2 + dt F.u t y ^ 2 + dt F.p t y ^ 2)) :=
      mul_le_mul_of_nonneg_left (hx.trans hx') hQ.le
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
lemma steep_point (P : FluidPar) {C₀ ρ C : ℝ} (hC₀ : 1 ≤ C₀) {η ξ : ℝ → ℝ → ℝ}
    (hρ : 0 < ρ) (hent : IsPlusEntropy P 2 ρ C η ξ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ a > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ (F : Flow) (I : Set ℝ) (σ t y : ℝ),
      F.Solves P I → t ∈ I → (σ = 1 ∨ σ = -1) → F.absU t y ≤ a →
      |F.src t y| ≤ C₀ * (F.absDU 1 t y * F.J t y) →
      SteepPoint P F η ξ σ K t y := by
  obtain ⟨δ, hδ, M₁, hM₁, hsmall⟩ := steep_entropy_small P hρ he
  obtain ⟨a, ha, M₂, hM₂, hth⟩ :=
    steep_thermodynamic P (lt_min hδ (half_pos hρ))
  obtain ⟨Ka, hKa, hac⟩ := acoustic_points P hρ hent
    (fun r hr s hs => ⟨(he r hr s hs).2.2.1, (he r hr s hs).2.2.2.1⟩)
  obtain ⟨Ke, hKe, het⟩ := steep_e_time P hent he
  obtain ⟨Kw, hKw, hwave⟩ := steep_wave_square P
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hcp : 0 < P.cp := div_pos hγ (by linarith [P.one_lt_γ])
  have hg := steepGap_pos P
  let N := MeetWork.meetRConstant P
  let V := viscBound P
  let w := Real.sqrt P.γ / P.cp
  have hN : 0 ≤ N := by unfold N MeetWork.meetRConstant; positivity
  have hV : 0 ≤ V := by unfold V viscBound; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  let k₁ := 2 * N + M₂ * (N + 1)
  let k₂ := 2 + M₂
  let k₃ := steepGap P * (31 / 10 * N ^ 2 + M₂ * (N + 1) ^ 2)
  let k₅ := steepGap P * (5 + M₁) * N
  let k₆ := (1 + w) * (2 * V)
  let k₇ := 4 * (Ka * V)
  let k₈ := 3 * Ka + 2 * (Ka * C₀) + 6 * (Ka * V)
  let k₉ := 2 * (w * C₀)
  have hKa₀ : 0 ≤ Ka := by linarith
  have hC₀' : 0 ≤ C₀ := by linarith
  have q₁ : 0 ≤ k₁ := by unfold k₁; positivity
  have q₂ : 0 ≤ k₂ := by unfold k₂; positivity
  have q₃ : 0 ≤ k₃ := by unfold k₃; positivity
  have q₅ : 0 ≤ k₅ := by unfold k₅; positivity
  have q₆ : 0 ≤ k₆ := by unfold k₆; positivity
  have q₇ : 0 ≤ k₇ := by unfold k₇; positivity
  have q₈ : 0 ≤ k₈ := by unfold k₈; positivity
  have q₉ : 0 ≤ k₉ := by unfold k₉; positivity
  let K := 2 + k₁ + k₂ + k₃ + k₅ + k₆ + k₇ + k₈ + k₉ + Ke + Kw
  have hK : 2 + k₁ + k₂ + k₃ + k₅ + k₆ + k₇ + k₈ + k₉ + Ke + Kw = K := rfl
  refine ⟨min a (1 / 2), lt_min ha (by norm_num), K, by linarith only
    [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw], ?_⟩
  intro F I σ t y h ht hσ hu hsrc
  have hu₁ : F.absU t y ≤ a := hu.trans (min_le_left _ _)
  have hu₂ : F.absU t y ≤ 1 / 2 := hu.trans (min_le_right _ _)
  have hU : 0 ≤ F.absU t y := by unfold Flow.absU; positivity
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hS : |F.S t y| ≤ F.absU t y := by
    unfold Flow.absU
    linarith only [abs_nonneg (F.p' t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.u t y)]
  have hp := h.p_pos t ht y
  obtain ⟨hfa, hfv⟩ := oriented_front P F hσ
  have hra : front P F σ t y = σ * F.u t y + steepJump P (F.p t y) :=
    congrFun (congrFun hfa t) y
  have hrv : -front P F (-σ) t y = σ * F.u t y - steepJump P (F.p t y) :=
    congrFun (congrFun hfv t) y
  have hm := steep_mass_front P F hσ t y
  let r := front P F σ t y
  let s := -front P F (-σ) t y
  have hm' : r ^ 2 + s ^ 2 = steepMass P F t y := hm
  have hpt : |F.p t y - 1| + |σ * F.u t y| + |F.S t y| ≤ a := by
    rw [abs_mul, hσ', one_mul]
    unfold Flow.absU Flow.p' at hu₁
    linarith only [hu₁, abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
  obtain ⟨hrs, hz, hA⟩ := hth (F.p t y) (σ * F.u t y) (F.S t y) r s hpt hra hrv
  have hrs₁ := hrs.trans (min_le_left _ _)
  have hrs₂ := hrs.trans (min_le_right _ _)
  have hrρ : r ∈ Ioo (-ρ) ρ := abs_lt.mp (by linarith [abs_nonneg s])
  have hsρ : s ∈ Ioo (-ρ) ρ := abs_lt.mp (by linarith [abs_nonneg r])
  obtain ⟨hη, hξ⟩ := hsmall r s hrs₁
  have hrN : |r| ≤ N * F.absU t y ∧ |s| ≤ N * F.absU t y := by
    obtain ⟨h₁, h₂⟩ := MeetWork.meet_r_bound P F hp
    rcases hσ with rfl | rfl
    · refine ⟨by simpa [r, front] using h₁, ?_⟩
      have : s = F.rm P t y := by norm_num [s, front]
      rw [this]; exact h₂
    · constructor
      · have : r = -F.rm P t y := by norm_num [r, front]
        rw [this, abs_neg]; exact h₂
      · have : s = -F.rp P t y := by norm_num [s, front]
        rw [this, abs_neg]; exact h₁
  obtain ⟨hrN, hsN⟩ := hrN
  have hac' := hac F I σ t y h ht hσ hu₂ hrρ hsρ (product_le_cost P F t y)
  have hvis := viscous_point h ht y hu₂
  have hm₀ := steep_mass_nonneg P F t y
  have hd₀ := steep_drag_nonneg P F t y
  have hcost := steep_cost_le P F t y
  have hgrad := steep_grad_le P F t y
  have hgr₀ := gradSize_nonneg P F t y
  have hgg := gradSize_sq P F t y
  let m := steepMass P F t y
  let d := steepDrag P F t y
  let G := gradSize P F t y
  have hrm : |r| ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    change _ ≤ steepMass P F t y
    linarith only [hm', sq_nonneg s]
  have hsm : |s| ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    change _ ≤ steepMass P F t y
    linarith only [hm', sq_nonneg r]
  have hqq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm₀
  have hq₀ := Real.sqrt_nonneg m
  have hdq₀ := Real.sqrt_nonneg d
  have hSm : |F.S t y| * Real.sqrt m ≤ Real.sqrt d := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs, Real.sq_sqrt hm₀]
    change F.S t y ^ 2 * steepMass P F t y ≤ steepDrag P F t y
    unfold steepDrag steepMixS steepMixR steepMass
    have := sq_nonneg (F.rp P t y * F.rm P t y)
    rw [mul_pow] at this
    linarith only [this, sq_nonneg (F.absDU 1 t y), sq_nonneg (F.absDU 2 t y),
      sq_nonneg (F.absDR 0 t y), sq_nonneg (F.absDR 1 t y)]
  have hzr : |steepZ P (F.p t y) (σ * F.u t y) (F.S t y)| ≤
      2 * |r| + M₂ * (|s| + |F.S t y|) := by
    have := steep_abs_close (steepZ P (F.p t y) (σ * F.u t y) (F.S t y)) r
    linarith only [this, hz, abs_nonneg r]
  have hju : |uFlux P F t y| ≤ V * G := hvis.bu
  have hjs : |heatFlux P F t y| ≤ V * G := hvis.bs
  have hsrc' : |F.src t y| ≤ C₀ * (2 * d) :=
    hsrc.trans (mul_le_mul_of_nonneg_left (steep_source_drag P F t y) hC₀')
  have hGd : V * G ≤ 2 * V * Real.sqrt d := by
    calc
      V * G ≤ V * (2 * Real.sqrt d) := mul_le_mul_of_nonneg_left hgrad hV
      _ = _ := by ring
  have hX : |coeffU P F η σ t y| ≤ Ka * Real.sqrt m :=
    hac'.bx.trans (mul_le_mul_of_nonneg_left hrm hKa₀)
  have hZ : |coeffS P F η σ t y| ≤ Ka * Real.sqrt m :=
    hac'.bz.trans (mul_le_mul_of_nonneg_left hrm hKa₀)
  refine
    { ac := ⟨Ka, hac'⟩, z₀ := ?_, z₁ := ?_, A := ?_, e := ?_, f := ?_, J := ?_,
      H := ?_, R := ?_, src := ?_, mass := ?_, et := ?_, side := ?_ }
  · refine steep_enlarge (a := k₁) (hzr.trans ?_)
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) hU
    have := mul_le_mul_of_nonneg_left (add_le_add hsN hS) hM₂.le
    unfold k₁
    linarith only [this, hrN]
  · refine steep_enlarge (a := k₂) ?_
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw])
      (add_nonneg hm₀ hdq₀)
    refine (mul_le_mul_of_nonneg_right hzr hq₀).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hrm hq₀
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsm hq₀) hM₂.le
    have h₃ := mul_le_mul_of_nonneg_left hSm hM₂.le
    rw [hqq] at h₁ h₂
    change _ ≤ (2 + M₂) * (m + Real.sqrt d)
    linarith only [h₁, h₂, h₃, hdq₀]
  · refine steep_enlarge (a := k₃) (hA.trans ?_)
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) (sq_nonneg _)
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hrN 2
    have h₂ := pow_le_pow_left₀ (by positivity) (add_le_add hsN hS) 2
    rw [sq_abs, mul_pow] at h₁
    have h₃ := mul_le_mul_of_nonneg_left h₂ hM₂.le
    unfold k₃
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hg.le
    linarith only [h₁, h₃]
  · refine steep_enlarge (a := 2) (hη.trans ?_)
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) hm₀
    linarith only [hm', sq_nonneg r, sq_nonneg s]
  · refine steep_enlarge (a := k₅) ?_
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw])
      (mul_nonneg hU hm₀)
    change |ξ r s - Real.sqrt P.γ * η r s| ≤ _
    refine (steep_abs_close _ (4 * steepGap P * r ^ 3)).trans ?_
    have h₁ : |4 * steepGap P * r ^ 3| = 4 * steepGap P * (|r| * r ^ 2) := by
      rw [abs_mul, abs_of_pos (show 0 < 4 * steepGap P by positivity), abs_pow,
        pow_succ, sq_abs, mul_comm (r ^ 2)]
    rw [h₁]
    have h₂ : r ^ 2 ≤ steepMass P F t y := by linarith only [hm', sq_nonneg s]
    have h₃ : |r| / 100 + M₁ * |s| + 4 * |r| ≤ (5 + M₁) * (N * F.absU t y) := by
      linarith only [hrN, mul_le_mul_of_nonneg_left hsN hM₁.le, abs_nonneg r]
    have h₄ := mul_le_mul h₃ h₂ (sq_nonneg r) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_left h₄ hg.le
    unfold k₅
    linarith only [hξ, h₅]
  · refine steep_enlarge (a := k₆) ?_
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) hdq₀
    change |uFlux P F t y + σ * w * heatFlux P F t y| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hσ', one_mul, abs_of_nonneg hw]
    have h₁ := mul_le_mul_of_nonneg_left (hjs.trans hGd) hw
    have h₂ := hju.trans hGd
    unfold k₆
    linarith only [h₁, h₂]
  · refine steep_enlarge (a := k₇) ?_
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw])
      (mul_nonneg hq₀ hdq₀)
    change |σ * (coeffU P F η σ t y * uFlux P F t y +
      coeffS P F η σ t y * heatFlux P F t y)| ≤ _
    rw [abs_mul, hσ', one_mul]
    have h₁ := steep_mul_abs hX (hju.trans hGd)
    have h₂ := steep_mul_abs hZ (hjs.trans hGd)
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    unfold k₇
    ring
  · refine steep_enlarge (a := k₈) ?_
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) hd₀
    have h₁ := hac'.eq
    have h₂ := steep_mul_abs hac'.bz₀ hsrc'
    have h₃ := steep_mul_abs hac'.dx hju
    have h₄ := steep_mul_abs hac'.dz hjs
    have h₅ : Ka * G * (V * G) = Ka * V * cost P F t y := by
      rw [← hgg]
      change Ka * G * (V * G) = Ka * V * (G * G)
      ring
    change |dy (coeffU P F η σ) t y * uFlux P F t y| ≤ Ka * G * (V * G) at h₃
    change |dy (coeffS P F η σ) t y * heatFlux P F t y| ≤ Ka * G * (V * G) at h₄
    rw [h₅] at h₃ h₄
    have h₆ := mul_le_mul_of_nonneg_left hcost (mul_nonneg hKa₀ hV)
    have h₇ := mul_le_mul_of_nonneg_left hcost hKa₀
    change |_ + coeffS P F η σ t y * F.src t y -
      dy (coeffU P F η σ) t y * uFlux P F t y -
      dy (coeffS P F η σ) t y * heatFlux P F t y| ≤ _
    refine (steep_abs_sub _ _).trans ?_
    refine (add_le_add ((steep_abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_
    unfold k₈
    change _ ≤ _ * d
    change Ka * V * cost P F t y ≤ Ka * V * (3 * d) at h₆
    change Ka * cost P F t y ≤ Ka * (3 * d) at h₇
    linarith only [h₆, h₇]
  · refine steep_enlarge (a := k₉) ?_
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) hd₀
    change |w * F.src t y| ≤ _
    rw [abs_mul, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left hsrc' hw).trans (le_of_eq ?_)
    unfold k₉
    change _ = _ * d
    ring
  · refine steep_enlarge (a := Kw) (hwave F t y hp)
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) (sq_nonneg _)
  · refine steep_enlarge (a := Ke) (het F I σ t y h ht hσ hu₂ hrρ hsρ)
      (by linarith only [hK, q₁, q₂, q₃, q₅, q₆, q₇, q₈, q₉, hKe, hKw]) (by positivity)
  · unfold steepSide steepPair
    rw [← hra, ← hrv]
    rfl

end SteepWork

end DiffusionWaves
