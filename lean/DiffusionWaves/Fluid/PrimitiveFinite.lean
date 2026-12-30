-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

set_option maxHeartbeats 1000000

private lemma pf_subset {T t : ℝ} : Icc T t ⊆ Ioi (T - 1) := by
  intro s hs
  exact lt_of_lt_of_le (sub_lt_self T zero_lt_one) hs.1

private def PFReg (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ K, ∀ y, ContDiffAt ℝ 2 (Function.uncurry f) (s, y)

private lemma pf_reg {T t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) : PFReg (Icc T t) f := by
  intro s hs y
  have hmem : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    ⟨pf_subset hs, mem_univ _⟩
  have h := hf.1.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
  exact h.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

private lemma PFReg.space {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg K f) {s : ℝ} (hs : s ∈ K) :
    ContDiff ℝ 2 (f s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hg : ContDiffAt ℝ 2 (fun x : ℝ => (s, x)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hf s hs y).comp y hg

private lemma PFReg.diff {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg K f) {s : ℝ} (hs : s ∈ K) :
    Differentiable ℝ (f s) :=
  (hf.space hs).differentiable (by norm_num)

private lemma PFReg.diffDy {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg K f) {s : ℝ} (hs : s ∈ K) :
    Differentiable ℝ (dy f s) := by
  have hd : ContDiff ℝ 1 (deriv (f s)) := by
    apply ContDiff.deriv'
    simpa only [one_add_one_eq_two] using hf.space hs
  exact hd.differentiable one_ne_zero

private lemma PFReg.timeDeriv {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg K f) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    HasDerivAt (fun r => f r y) (dt f s y) s := by
  have hg : ContDiffAt ℝ 2 (fun r : ℝ => (r, y)) s :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd := (hf s hs y).comp s hg
  change ContDiffAt ℝ 2 (fun r => f r y) s at hd
  exact (hd.differentiableAt (by norm_num)).hasDerivAt

private lemma PFReg.dt_cont {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg K f) :
    ContinuousOn (Function.uncurry (dt f)) (K ×ˢ (univ : Set ℝ)) := by
  have hc : ContinuousOn
      (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry f) z (1, 0))
      (K ×ˢ (univ : Set ℝ)) := by
    intro z hz
    have hd := (hf z.1 hz.1 z.2).continuousAt_fderiv (by norm_num)
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  apply hc.congr
  rintro ⟨s, y⟩ hs
  have hg : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hd := ((hf s hs.1 y).differentiableAt (by norm_num)).hasFDerivAt
  exact (hd.comp_hasDerivAt s hg).deriv

private lemma PFReg.dt_space {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg K f) {s : ℝ} (hs : s ∈ K) :
    Continuous (dt f s) := by
  have hg : Continuous (fun y : ℝ => (s, y)) :=
    continuous_const.prodMk continuous_id
  have hc : ContinuousOn (dt f s) univ :=
    hf.dt_cont.comp hg.continuousOn (fun y _ => ⟨hs, mem_univ y⟩)
  exact continuousOn_univ.mp hc

private lemma pf_reg_p {P : FluidPar} {T t : ℝ} {F : Flow}
    (h : F.Solves P (Ioi (T - 1))) :
    PFReg (Icc T t) F.p := by
  have hp : PFReg (Icc T t) F.p' := pf_reg h.tame_p
  have he : F.p = fun s y => F.p' s y + 1 := by
    funext s y
    simp [Flow.p']
  rw [he]
  intro s hs y
  exact (hp s hs y).add contDiffAt_const

private lemma pf_reg_tau {P : FluidPar} {T t : ℝ} {F : Flow}
    (h : F.Solves P (Ioi (T - 1))) :
    PFReg (Icc T t) (F.τ P) := by
  have hp : PFReg (Icc T t) F.p := pf_reg_p h
  have hS : PFReg (Icc T t) F.S := pf_reg h.tame_S
  intro s hs y
  have hpos : 0 < Function.uncurry F.p (s, y) :=
    h.p_pos s (pf_subset hs) y
  have hr : ContDiffAt ℝ 2
      (fun z => Function.uncurry F.p z ^ (-(1 / P.γ) : ℝ)) (s, y) :=
    (hp s hs y).rpow contDiffAt_const hpos.ne'
  have he : ContDiffAt ℝ 2
      (fun z => Real.exp (Function.uncurry F.S z / P.cp)) (s, y) :=
    ((hS s hs y).div_const P.cp).exp
  exact hr.mul he

/-- A uniform integrable majorant for the square. -/
private def PFSq (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (B : ℝ) (q : ℝ → ℝ → ℝ), ∀ s ∈ K,
    Integrable (q s) volume ∧ (∫ y, q s y) ≤ B ∧
      ∀ y, f s y ^ 2 ≤ q s y

private lemma pf_sq {T t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (m j : ℕ) :
    PFSq (Icc T t) (dt^[m] (dy^[j] f)) := by
  obtain ⟨B, hB⟩ := hf.2 m j (Icc T t) pf_subset isCompact_Icc
  refine ⟨B, fun s y => (dt^[m] (dy^[j] f)) s y ^ 2, ?_⟩
  intro s hs
  exact ⟨(hB s hs).1, (hB s hs).2, fun _ => le_rfl⟩

private lemma PFSq.abs {K : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFSq K f) : PFSq K (fun s y => |f s y|) := by
  obtain ⟨B, q, hq⟩ := hf
  refine ⟨B, q, ?_⟩
  intro s hs
  obtain ⟨hi, hb, hp⟩ := hq s hs
  refine ⟨hi, hb, ?_⟩
  intro y
  simpa only [sq_abs] using hp y

private lemma PFSq.add {K : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : PFSq K f) (hg : PFSq K g) :
    PFSq K (fun s y => f s y + g s y) := by
  obtain ⟨B, q, hq⟩ := hf
  obtain ⟨D, r, hr⟩ := hg
  refine ⟨2 * (B + D), fun s y => 2 * (q s y + r s y), ?_⟩
  intro s hs
  obtain ⟨hqi, hqb, hqp⟩ := hq s hs
  obtain ⟨hri, hrb, hrp⟩ := hr s hs
  have hi : Integrable (fun y => q s y + r s y) volume := hqi.add hri
  refine ⟨hi.const_mul 2, ?_, ?_⟩
  · rw [integral_const_mul, integral_add hqi hri]
    linarith
  · intro y
    nlinarith [hqp y, hrp y, sq_nonneg (f s y - g s y)]

private lemma pf_sq_J {P : FluidPar} {T t : ℝ} {F : Flow}
    (h : F.Solves P (Ioi (T - 1))) :
    PFSq (Icc T t) F.J := by
  have hp := (pf_sq (t := t) h.tame_p 0 1).abs
  have hu := (pf_sq (t := t) h.tame_u 0 1).abs
  have hw₁ := (pf_sq (t := t) h.tame_w₁ 0 1).abs
  have hw₂ := (pf_sq (t := t) h.tame_w₂ 0 1).abs
  have hS := (pf_sq (t := t) h.tame_S 0 1).abs
  have hRu := (pf_sq (t := t) h.tame_Ru 0 0).abs
  have hR₁ := (pf_sq (t := t) h.tame_R₁ 0 0).abs
  have hR₂ := (pf_sq (t := t) h.tame_R₂ 0 0).abs
  have hRS := (pf_sq (t := t) h.tame_RS 0 0).abs
  have hU := (((hp.add hu).add hw₁).add hw₂).add hS
  have hR := ((hRu.add hR₁).add hR₂).add hRS
  exact hU.add hR

private lemma pf_integral_major {f q : ℝ → ℝ} {c a b : ℝ}
    (hf : Continuous f) (hq : Integrable q volume)
    (hq₀ : ∀ y, 0 ≤ q y) (h : ∀ y, |f y| ≤ c + q y)
    (hab : a ≤ b) :
    |∫ y in a..b, f y| ≤ (b - a) * c + ∫ y, q y := by
  have hi : IntervalIntegrable q volume a b :=
    ⟨hq.integrableOn, hq.integrableOn⟩
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    intervalIntegrable_const
  have hh : IntervalIntegrable (fun y => c + q y) volume a b :=
    hc.add hi
  have hu : (∫ y in a..b, f y) ≤ ∫ y in a..b, c + q y :=
    intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) hh
      (fun y _ => (le_abs_self _).trans (h y))
  have hl : (∫ y in a..b, -f y) ≤ ∫ y in a..b, c + q y :=
    intervalIntegral.integral_mono_on hab (hf.neg.intervalIntegrable _ _) hh
      (fun y _ => (neg_le_abs _).trans (h y))
  rw [intervalIntegral.integral_neg] at hl
  have hb : (∫ y in a..b, c + q y) ≤ (b - a) * c + ∫ y, q y := by
    rw [intervalIntegral.integral_add hc hi, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_of_le hab]
    exact add_le_add le_rfl
      (setIntegral_le_integral hq (Eventually.of_forall hq₀))
  exact abs_le.mpr ⟨by linarith, hu.trans hb⟩

private lemma pf_source {P : FluidPar} {C T t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    ∃ A : ℝ, ∀ s ∈ Icc T t, ∀ a b,
      |∫ y in a..b, F.src s y| ≤ A := by
  obtain ⟨B, q, hq⟩ := pf_sq_J (t := t) hF.solves
  have hr : PFReg (Icc T t) F.src := pf_reg hF.solves.tame_src
  refine ⟨|C| * B, ?_⟩
  intro s hs
  obtain ⟨hi, hb, hp⟩ := hq s hs
  have hq₀ (y : ℝ) : 0 ≤ q s y := (sq_nonneg _).trans (hp y)
  have hmajor (y : ℝ) : |F.src s y| ≤ 0 + |C| * q s y := by
    have hU : 0 ≤ F.absDU 1 s y := by
      unfold Flow.absDU
      positivity
    have hR : 0 ≤ F.absDR 0 s y := by
      unfold Flow.absDR
      positivity
    have hJ : 0 ≤ F.J s y := add_nonneg hU hR
    have hUJ : F.absDU 1 s y ≤ F.J s y := le_add_of_nonneg_right hR
    have hprod : F.absDU 1 s y * F.J s y ≤ q s y := by
      calc
        _ ≤ F.J s y * F.J s y := mul_le_mul_of_nonneg_right hUJ hJ
        _ = F.J s y ^ 2 := (pow_two _).symm
        _ ≤ q s y := hp y
    rw [zero_add]
    exact (hF.src_le s hs.1 y).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hU hJ)).trans
        (mul_le_mul_of_nonneg_left hprod (abs_nonneg C)))
  have haux (a b : ℝ) (hab : a ≤ b) :
      |∫ y in a..b, F.src s y| ≤ |C| * B := by
    have h := pf_integral_major (hr.space hs).continuous (hi.const_mul |C|)
      (fun y => mul_nonneg (abs_nonneg C) (hq₀ y)) hmajor hab
    rw [mul_zero, zero_add, integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg C))
  intro a b
  rcases le_total a b with hab | hba
  · exact haux a b hab
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact haux b a hba

/-- Every sufficiently long interval contains a point of moderate pressure. -/
private lemma pf_good_point {p : ℝ → ℝ} {D : ℝ}
    (hi : Integrable (fun y => (p y - 1) ^ 2) volume)
    (hb : (∫ y, (p y - 1) ^ 2) ≤ D) (a : ℝ) :
    ∃ b ∈ Icc a (a + (4 * |D| + 1)), 1 / 2 ≤ p b := by
  by_contra! h
  let b := a + (4 * |D| + 1)
  have hab : a ≤ b := by
    dsimp [b]
    linarith [abs_nonneg D]
  have hii : IntervalIntegrable (fun y => (p y - 1) ^ 2) volume a b :=
    ⟨hi.integrableOn, hi.integrableOn⟩
  have hl : (∫ _y in a..b, (1 / 4 : ℝ)) ≤
      ∫ y in a..b, (p y - 1) ^ 2 := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hii
    intro y hy
    have hy' : p y < 1 / 2 := h y hy
    nlinarith [sq_nonneg (p y - 1 / 2)]
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_of_le hab] at hl
  have hu : (∫ y in Ioc a b, (p y - 1) ^ 2) ≤
      ∫ y, (p y - 1) ^ 2 :=
    setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  dsimp [b] at hl hu
  linarith [le_abs_self D]

/-- Control a flux at an arbitrary point by its value at a nearby good point. -/
private lemma pf_entropy_integral {p v r q : ℝ → ℝ} {D H A M : ℝ}
    (hpi : Integrable (fun y => (p y - 1) ^ 2) volume)
    (hpb : (∫ y, (p y - 1) ^ 2) ≤ D)
    (hvi : Integrable (fun y => v y ^ 2) volume)
    (hvb : (∫ y, v y ^ 2) ≤ H)
    (hv : Continuous v) (hr : Continuous r)
    (hrb : ∀ a b, |∫ y in a..b, r y| ≤ A)
    (hd : ∀ y, HasDerivAt q (v y - r y) y)
    (hq : ∀ y, 1 / 2 ≤ p y → |q y| ≤ M) (a b : ℝ) :
    |∫ y in a..b, v y| ≤
      2 * (M + (4 * |D| + 1) + H + A) + A := by
  have he (x z : ℝ) :
      (∫ y in x..z, v y) - (∫ y in x..z, r y) = q z - q x := by
    rw [← intervalIntegral.integral_sub
      (hv.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hd y) ((hv.sub hr).intervalIntegrable _ _)
  have hbound (x : ℝ) : |q x| ≤ M + (4 * |D| + 1) + H + A := by
    obtain ⟨z, hz, hpz⟩ := pf_good_point hpi hpb x
    have hmajor (y : ℝ) : |v y| ≤ 1 + v y ^ 2 := by
      nlinarith [sq_nonneg (|v y| - 1), sq_abs (v y)]
    have hlocal := pf_integral_major hv hvi
      (fun y => sq_nonneg (v y)) hmajor hz.1
    have hqz := abs_le.mp (hq z hpz)
    have hrv := abs_le.mp (hrb x z)
    have hvv := abs_le.mp hlocal
    have heq := he x z
    apply abs_le.mpr
    constructor <;> linarith [hz.2]
  have ha := abs_le.mp (hbound a)
  have hb := abs_le.mp (hbound b)
  have hab := abs_le.mp (hrb a b)
  have heq := he a b
  apply abs_le.mpr
  constructor <;> linarith

private structure PFBounds (F : Flow) (s M : ℝ) : Prop where
  p : ∀ y, |F.p' s y| ≤ M
  u : ∀ y, |F.u s y| ≤ M
  dp : ∀ y, |dy F.p' s y| ≤ M
  du : ∀ y, |dy F.u s y| ≤ M
  dw₁ : ∀ y, |dy F.w₁ s y| ≤ M
  dw₂ : ∀ y, |dy F.w₂ s y| ≤ M
  dS : ∀ y, |dy F.S s y| ≤ M
  Ru : ∀ y, |F.Ru s y| ≤ M
  R₁ : ∀ y, |F.R₁ s y| ≤ M
  R₂ : ∀ y, |F.R₂ s y| ≤ M
  RS : ∀ y, |F.RS s y| ≤ M

private lemma pf_bounds {P : FluidPar} {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) :
    PFBounds F s |C| := by
  have hs₁ := hF.one_le.trans hs
  have hs₀ : 0 ≤ s := by linarith
  have hp₀ : 0 ≤ s ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hs₀ _
  have hp₁ : s ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs₁ (by norm_num)
  have hc : C * s ^ (-(1 / 4) : ℝ) ≤ |C| := by
    calc
      _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) hp₁ hp₀ (abs_nonneg C)
      _ = |C| := mul_one _
  have hsum (y : ℝ) :
      |F.p' s y| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| + |F.S s y| +
      (|dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| +
        |dy F.w₂ s y| + |dy F.S s y|) +
      (|F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y|) ≤ |C| := by
    have h₂ : 0 ≤ F.absDU 2 s y := by
      unfold Flow.absDU
      positivity
    change F.absU s y + F.absDU 1 s y + F.absDR 0 s y ≤ |C|
    linarith only [h₂, hF.J_le s hs y, hF.size s hs y, hc]
  constructor <;> intro y <;>
    linarith only [hsum y, abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y),
      abs_nonneg (dy F.p' s y), abs_nonneg (dy F.u s y),
      abs_nonneg (dy F.w₁ s y), abs_nonneg (dy F.w₂ s y),
      abs_nonneg (dy F.S s y), abs_nonneg (F.Ru s y),
      abs_nonneg (F.R₁ s y), abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]

private lemma pf_linear_bound {x y M : ℝ} (c : ℝ)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |c * x + y| ≤ |c| * M + M := by
  calc
    _ ≤ |c * x| + |y| := abs_add_le _ _
    _ ≤ |c| * M + M := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg c)) hy

private lemma pf_entropy_dt {P : FluidPar} {C T t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ a b,
      |∫ y in a..b, dt F.S s y| ≤ B := by
  have h := hF.solves
  have hp : PFReg (Icc T t) F.p := pf_reg_p h
  have hS : PFReg (Icc T t) F.S := pf_reg h.tame_S
  have hRS : PFReg (Icc T t) F.RS := pf_reg h.tame_RS
  have hsrc : PFReg (Icc T t) F.src := pf_reg h.tame_src
  obtain ⟨D, hD⟩ := h.tame_p.2 0 0 (Icc T t) pf_subset isCompact_Icc
  obtain ⟨H, hH⟩ := h.tame_S.2 1 0 (Icc T t) pf_subset isCompact_Icc
  obtain ⟨A, hA⟩ := pf_source (t := t) hF
  let M := |P.α| * (|C| + 2 * |C|) + |C|
  refine ⟨2 * (M + (4 * |D| + 1) + H + A) + A, ?_⟩
  intro s hs a b
  have hb := pf_bounds hF hs.1
  have hpos (y : ℝ) : 0 < F.p s y := h.p_pos s (pf_subset hs) y
  let q : ℝ → ℝ :=
    fun y => P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y
  have hqd : Differentiable ℝ q := by
    exact (((hS.diffDy hs).add
      ((hp.diffDy hs).div (hp.diff hs) (fun y => (hpos y).ne'))).const_mul
        P.α).add (hRS.diff hs)
  have hd (y : ℝ) : HasDerivAt q (dt F.S s y - F.src s y) y := by
    rw [h.eq_S s (pf_subset hs) y, add_sub_cancel_right]
    exact (hqd y).hasDerivAt
  have hdp (y : ℝ) : dy F.p' s y = dy F.p s y := by
    have he := ((hp.diff hs y).hasDerivAt.sub
      (hasDerivAt_const y (1 : ℝ))).deriv
    rw [sub_zero] at he
    exact he
  have hq (y : ℝ) (hy : 1 / 2 ≤ F.p s y) : |q y| ≤ M := by
    have hpy : |dy F.p s y| ≤ |C| := by
      rw [← hdp y]
      exact hb.dp y
    have hf : |dy F.p s y / F.p s y| ≤ 2 * |C| := by
      rw [abs_div, abs_of_pos (hpos y)]
      apply (div_le_iff₀ (hpos y)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg C)]
    have hh : |dy F.S s y + dy F.p s y / F.p s y| ≤ |C| + 2 * |C| :=
      (abs_add_le _ _).trans (add_le_add (hb.dS y) hf)
    dsimp [q, M]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (hb.RS y)
  have hpi : Integrable (fun y => (F.p s y - 1) ^ 2) volume :=
    (hD s hs).1
  have hpb : (∫ y, (F.p s y - 1) ^ 2) ≤ D := (hD s hs).2
  have hvi : Integrable (fun y => dt F.S s y ^ 2) volume :=
    (hH s hs).1
  have hvb : (∫ y, dt F.S s y ^ 2) ≤ H := (hH s hs).2
  exact pf_entropy_integral (p := F.p s) (v := dt F.S s)
    (r := F.src s) (q := q) hpi hpb hvi hvb (hS.dt_space hs)
    (hsrc.space hs).continuous (hA s hs) hd hq a b

/-- A uniform bound on the change of each spatial primitive. -/
private def PFInc (T t : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc T t, Continuous (f s)) ∧
    ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ a b,
      |(∫ y in a..b, f s y) - (∫ y in a..b, f T y)| ≤ B

private lemma PFInc.add {T t : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : PFInc T t f) (hg : PFInc T t g) :
    PFInc T t (fun s y => f s y + g s y) := by
  obtain ⟨hfc, B, hB⟩ := hf
  obtain ⟨hgc, D, hD⟩ := hg
  refine ⟨fun s hs => (hfc s hs).add (hgc s hs), B + D, ?_⟩
  intro s hs a b
  have hT : T ∈ Icc T t := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [intervalIntegral.integral_add
      ((hfc s hs).intervalIntegrable _ _) ((hgc s hs).intervalIntegrable _ _),
    intervalIntegral.integral_add
      ((hfc T hT).intervalIntegrable _ _) ((hgc T hT).intervalIntegrable _ _)]
  have he (x y z w : ℝ) : x + y - (z + w) = (x - z) + (y - w) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hB s hs a b) (hD s hs a b))

private lemma PFInc.scale {T t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFInc T t f) (c : ℝ) :
    PFInc T t (fun s y => c * f s y) := by
  obtain ⟨hfc, B, hB⟩ := hf
  refine ⟨fun s hs => continuous_const.mul (hfc s hs), |c| * B, ?_⟩
  intro s hs a b
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB s hs a b) (abs_nonneg c)

private lemma PFInc.sub {T t : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : PFInc T t f) (hg : PFInc T t g) :
    PFInc T t (fun s y => f s y - g s y) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.scale (-1))

private lemma pf_inc_const (T t c : ℝ) :
    PFInc T t (fun _ _ => c) := by
  refine ⟨fun _ _ => continuous_const, 0, ?_⟩
  intro s hs a b
  simp

/-- Integrate the time derivative over a compact rectangle. -/
private lemma pf_rectangle {T t s a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg (Icc T t) f) (hs : s ∈ Icc T t) (hab : a ≤ b) :
    (∫ y in a..b, f s y) - (∫ y in a..b, f T y) =
      ∫ r in T..s, ∫ y in a..b, dt f r y := by
  have hT : T ∈ Icc T t := ⟨le_rfl, hs.1.trans hs.2⟩
  have hsub : Icc T s ⊆ Icc T t :=
    fun _ hx => ⟨hx.1, hx.2.trans hs.2⟩
  have hc : ContinuousOn (Function.uncurry (dt f)) (Icc T s ×ˢ Icc a b) :=
    hf.dt_cont.mono (fun _ hz => ⟨hsub hz.1, mem_univ _⟩)
  have hfull : IntegrableOn (Function.uncurry (dt f))
      (Icc T s ×ˢ Icc a b) (volume.prod volume) :=
    hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsmall : IntegrableOn (Function.uncurry (dt f))
      (Ioc T s ×ˢ Ioc a b) (volume.prod volume) :=
    hfull.mono_set (fun _ hz =>
      ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)
  have hi : Integrable (Function.uncurry (dt f))
      ((volume.restrict (Ioc T s)).prod (volume.restrict (Ioc a b))) := by
    simpa only [IntegrableOn, Measure.prod_restrict] using hsmall
  have hpoint (y : ℝ) : f s y - f T y = ∫ r in T..s, dt f r y := by
    have hg : Continuous (fun r : ℝ => (r, y)) :=
      continuous_id.prodMk continuous_const
    have hcy : ContinuousOn (fun r => dt f r y) (Icc T s) :=
      hf.dt_cont.comp hg.continuousOn (fun _ hr => ⟨hsub hr, mem_univ _⟩)
    have hcy' : ContinuousOn (fun r => dt f r y) (uIcc T s) := by
      rwa [uIcc_of_le hs.1]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r hr
      rw [uIcc_of_le hs.1] at hr
      exact hf.timeDeriv (hsub hr) y
    · exact hcy'.intervalIntegrable
  rw [← intervalIntegral.integral_sub
    ((hf.space hs).continuous.intervalIntegrable _ _)
    ((hf.space hT).continuous.intervalIntegrable _ _)]
  have he : (fun y => f s y - f T y) =
      fun y => ∫ r in T..s, dt f r y := funext hpoint
  rw [he]
  simp only [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hs.1]
  exact (integral_integral_swap (f := dt f) hi).symm

private lemma pf_inc_dt {T t B : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg (Icc T t) f)
    (hB : ∀ s ∈ Icc T t, ∀ a b, |∫ y in a..b, dt f s y| ≤ B) :
    PFInc T t f := by
  refine ⟨fun _ hs => (hf.space hs).continuous, |B| * (t - T), ?_⟩
  intro s hs
  have haux (a b : ℝ) (hab : a ≤ b) :
      |(∫ y in a..b, f s y) - (∫ y in a..b, f T y)| ≤ |B| * (t - T) := by
    rw [pf_rectangle hf hs hab, ← Real.norm_eq_abs]
    calc
      _ ≤ |B| * |s - T| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro r hr
        simp only [uIcc_of_le hs.1, uIoc_of_le hs.1, mem_Icc, mem_Ioc] at hr
        have hr' : r ∈ Icc T t := ⟨by linarith [hr.1], hr.2.trans hs.2⟩
        rw [Real.norm_eq_abs]
        exact (hB r hr' a b).trans (le_abs_self B)
      _ ≤ |B| * (t - T) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 T) (abs_nonneg B)
  intro a b
  rcases le_total a b with hab | hba
  · exact haux a b hab
  · have he (x y : ℝ) : -x - -y = -(x - y) := by ring
    rw [intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm b a, he, abs_neg]
    exact haux b a hba

private lemma pf_inc_flux {T t B : ℝ} {f q : ℝ → ℝ → ℝ}
    (hf : PFReg (Icc T t) f)
    (hB : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ B)
    (hd : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (q s) (dt f s y) y) :
    PFInc T t f := by
  apply pf_inc_dt (B := B + B) hf
  intro s hs a b
  have he : (∫ y in a..b, dt f s y) = q s b - q s a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hd s hs y) ((hf.dt_space hs).intervalIntegrable _ _)
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (hB s hs b) (hB s hs a))

private lemma pf_inc_dy {T t B : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : PFReg (Icc T t) f)
    (hB : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ B) :
    PFInc T t (dy f) := by
  have haux (s : ℝ) (hs : s ∈ Icc T t) (a b : ℝ) :
      |∫ y in a..b, dy f s y| ≤ B + B := by
    have he : (∫ y in a..b, dy f s y) = f s b - f s a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hf.diff hs y).hasDerivAt)
        ((hf.diffDy hs).continuous.intervalIntegrable _ _)
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (hB s hs b) (hB s hs a))
  refine ⟨fun _ hs => (hf.diffDy hs).continuous, (B + B) + (B + B), ?_⟩
  intro s hs a b
  have hT : T ∈ Icc T t := ⟨le_rfl, hs.1.trans hs.2⟩
  exact (abs_sub _ _).trans (add_le_add (haux s hs a b) (haux T hT a b))

private lemma pf_inc_tau {P : FluidPar} {C T t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    PFInc T t (F.τ P) := by
  have hu : PFReg (Icc T t) F.u := pf_reg hF.solves.tame_u
  apply pf_inc_flux (q := F.u) (B := |C|) (pf_reg_tau hF.solves)
  · intro s hs y
    exact (pf_bounds hF hs.1).u y
  · intro s hs y
    rw [hF.solves.eq_τ s (pf_subset hs) y]
    exact (hu.diff hs y).hasDerivAt

private lemma pf_inc_u {P : FluidPar} {C T t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    PFInc T t F.u := by
  have h := hF.solves
  have hu : PFReg (Icc T t) F.u := pf_reg h.tame_u
  have hp : PFReg (Icc T t) F.p := pf_reg_p h
  have hR : PFReg (Icc T t) F.Ru := pf_reg h.tame_Ru
  let q := fun s y => P.μ₁ * dy F.u s y + F.Ru s y - F.p s y
  apply pf_inc_flux (q := q) (B := (|P.μ₁| * |C| + |C|) + (|C| + 1)) hu
  · intro s hs y
    have hb := pf_bounds hF hs.1
    have hpy : |F.p s y| ≤ |C| + 1 := by
      have hh := (abs_add_le (F.p' s y) (1 : ℝ)).trans
        (add_le_add (hb.p y) (le_refl |(1 : ℝ)|))
      simpa [Flow.p'] using hh
    exact (abs_sub _ _).trans
      (add_le_add (pf_linear_bound P.μ₁ (hb.du y) (hb.Ru y)) hpy)
  · intro s hs y
    have hv : Differentiable ℝ
        (fun x => P.μ₁ * dy F.u s x + F.Ru s x) :=
      ((hu.diffDy hs).const_mul P.μ₁).add (hR.diff hs)
    have he : dt F.u s y =
        dy (fun r x => P.μ₁ * dy F.u r x + F.Ru r x) s y - dy F.p s y := by
      linarith only [h.eq_u s (pf_subset hs) y]
    rw [he]
    exact (hv y).hasDerivAt.sub (hp.diff hs y).hasDerivAt

private lemma pf_inc_shear {T t μ M : ℝ} {w R : ℝ → ℝ → ℝ}
    (hw : PFReg (Icc T t) w) (hR : PFReg (Icc T t) R)
    (hb : ∀ s ∈ Icc T t, ∀ y, |dy w s y| ≤ M ∧ |R s y| ≤ M)
    (he : ∀ s ∈ Icc T t, ∀ y,
      dt w s y = dy (fun r x => μ * dy w r x + R r x) s y) :
    PFInc T t w := by
  apply pf_inc_flux (q := fun r x => μ * dy w r x + R r x)
    (B := |μ| * M + M) hw
  · intro s hs y
    exact pf_linear_bound μ (hb s hs y).1 (hb s hs y).2
  · intro s hs y
    rw [he s hs y]
    have hd : Differentiable ℝ (fun x => μ * dy w s x + R s x) :=
      ((hw.diffDy hs).const_mul μ).add (hR.diff hs)
    exact (hd y).hasDerivAt

private lemma pf_inc_waves {P : FluidPar} {C T t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    ∀ i, PFInc T t (F.z P i) := by
  have h := hF.solves
  have hu : PFInc T t F.u := pf_inc_u hF
  have hτ : PFInc T t (F.τ P) := pf_inc_tau hF
  obtain ⟨B, hB⟩ := pf_entropy_dt (t := t) hF
  have hS : PFInc T t F.S := pf_inc_dt (pf_reg h.tame_S) hB
  have hdu : PFInc T t (dy F.u) := by
    apply pf_inc_dy (B := |C|) (pf_reg h.tame_u)
    intro s hs y
    exact (pf_bounds hF hs.1).u y
  have hw₁ : PFInc T t F.w₁ := by
    apply pf_inc_shear (μ := P.μ₂) (M := |C|) (R := F.R₁)
      (pf_reg h.tame_w₁) (pf_reg h.tame_R₁)
    · intro s hs y
      have hb := pf_bounds hF hs.1
      exact ⟨hb.dw₁ y, hb.R₁ y⟩
    · intro s hs y
      exact h.eq_w₁ s (pf_subset hs) y
  have hw₂ : PFInc T t F.w₂ := by
    apply pf_inc_shear (μ := P.μ₂) (M := |C|) (R := F.R₂)
      (pf_reg h.tame_w₂) (pf_reg h.tame_R₂)
    · intro s hs y
      have hb := pf_bounds hF hs.1
      exact ⟨hb.dw₂ y, hb.R₂ y⟩
    · intro s hs y
      exact h.eq_w₂ s (pf_subset hs) y
  have hSc : PFInc T t (fun s y => F.S s y / P.cp) := by
    simpa only [div_eq_mul_inv, mul_comm P.cp⁻¹] using hS.scale P.cp⁻¹
  have hsnd := (hSc.sub (hτ.sub (pf_inc_const T t 1))).scale (Real.sqrt P.γ)
  intro i
  fin_cases i
  · exact hu.add hsnd
  · exact hu.sub hsnd
  · exact hS.add (hdu.scale P.α)
  · exact hw₁
  · exact hw₂

/-- On a bounded time interval the primitives of the five waves are bounded, because they satisfy equations with bounded right sides. -/
theorem primitive_finite {P : FluidPar} {C T t K₁ : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (ht : T ≤ t)
    (h₁ : ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) :
    ∃ K : ℝ, ∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K := by
  have hw := pf_inc_waves (t := t) hF
  choose B hB using fun i => (hw i).2
  refine ⟨(∑ i : Fin 5, |B i|) + K₁, ?_⟩
  intro s hs i a b
  have hi : B i ≤ ∑ j : Fin 5, |B j| := by
    apply (le_abs_self _).trans
    exact Finset.single_le_sum (f := fun j => |B j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hab := (hB i s hs a b).trans hi
  have hadd := abs_add_le
    ((∫ y in a..b, F.z P i s y) - (∫ y in a..b, F.z P i T y))
    (∫ y in a..b, F.z P i T y)
  rw [sub_add_cancel] at hadd
  exact hadd.trans (add_le_add hab (h₁ i a b))

end DiffusionWaves
