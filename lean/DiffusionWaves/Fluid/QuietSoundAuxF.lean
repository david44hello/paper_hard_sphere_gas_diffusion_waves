-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietSoundAuxB

public import DiffusionWaves.Fluid.QuietSoundAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace QuietSoundAux

noncomputable section

/-! Pointwise bounds for the corrected wave, its flux and its remainder. -/

lemma qsDUbounds (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    |dy F.p s y| ≤ F.absDU 1 s y ∧
    |dy F.u s y| ≤ F.absDU 1 s y ∧
    |dy F.S s y| ≤ F.absDU 1 s y ∧
    |dy (dy F.p) s y| ≤ F.absDU 2 s y ∧
    |dy (dy F.u) s y| ≤ F.absDU 2 s y ∧
    |dy (dy F.S) s y| ≤ F.absDU 2 s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hp := (qsPressureExpr (b := s) hF hs).1.smooth
  have he : dy F.p' s = dy F.p s := by
    funext z
    exact ((qsOpenDeriv hp hs' z).2.sub_const 1).deriv
  have he' : dy (dy F.p') s y = dy (dy F.p) s y := by
    unfold dy
    exact congrArg (fun f : ℝ → ℝ => deriv f y) he
  unfold Flow.absDU
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, he', he]
  have h (a b c d e : ℝ) :
      |a| ≤ |a| + |b| + |c| + |d| + |e| ∧
      |b| ≤ |a| + |b| + |c| + |d| + |e| ∧
      |e| ≤ |a| + |b| + |c| + |d| + |e| := by
    constructor
    · linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d, abs_nonneg e]
    constructor <;> linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c,
      abs_nonneg d, abs_nonneg e]
  exact ⟨(h _ _ _ _ _).1, (h _ _ _ _ _).2.1, (h _ _ _ _ _).2.2, h _ _ _ _ _⟩

def qsDtConst (P : FluidPar) (C M : ℝ) : ℝ :=
  |P.α| * (1 + M + M ^ 2 * C) + 1 + C ^ 2

lemma qsDtBound (P : FluidPar) {C M ε T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (he : 0 < ε) (he1 : ε ≤ 1) (y : ℝ)
    (hd : F.absDU 1 s y ≤ C * ε)
    (hi : |(F.p s y)⁻¹| ≤ M) :
    |dt F.S s y| ≤ qsDtConst P C M *
      (|qsQ F ε s y| + |F.absDR 1 s y|) := by
  let d := F.absDU 1 s y
  let q := F.absDU 2 s y
  let R := F.absDR 0 s y
  let N := |qsQ F ε s y| + |F.absDR 1 s y|
  have hd0 : 0 ≤ d := by unfold d Flow.absDU; positivity
  have hq0 : 0 ≤ q := by unfold q Flow.absDU; positivity
  have hR0 : 0 ≤ R := by unfold R Flow.absDR; positivity
  have hC0 : 0 ≤ C := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN : q + R + ε * d ≤ N := by
    exact (le_abs_self (qsQ F ε s y)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hn : q ≤ N := by linarith [mul_nonneg he.le hd0]
  have hsq : d ^ 2 ≤ C * N := by
    have h₁ : d ≤ C * ε := hd
    have h₂ : ε * d ≤ N := by linarith
    linarith [mul_le_mul_of_nonneg_right h₁ hd0,
      mul_le_mul_of_nonneg_left h₂ hC0]
  have hsrc : |F.src s y| ≤ C ^ 2 * N := by
    have h₁ : d ≤ C * ε := hd
    have h₂ : d ≤ C := h₁.trans (by nlinarith)
    have h₃ : d * (d + R) ≤ C * N := by
      have h₄ : ε * d + R ≤ N := by linarith
      linarith [mul_le_mul_of_nonneg_right h₁ hd0,
        mul_le_mul_of_nonneg_right h₂ hR0,
        mul_le_mul_of_nonneg_left h₄ hC0]
    refine (hF.src_le s hs y).trans ?_
    change C * (d * (d + R)) ≤ C ^ 2 * N
    linarith [mul_le_mul_of_nonneg_left h₃ hC0]
  have hr : |dy F.RS s y| ≤ N := by
    have h : |dy F.RS s y| ≤ F.absDR 1 s y := by
      unfold Flow.absDR
      exact le_add_of_nonneg_left (by positivity)
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨hp, _, _, hpp, _, hss⟩ := qsDUbounds P hF hs y
  have hp2 : |dy (dy F.p) s y / F.p s y| ≤ N * M := by
    rw [div_eq_mul_inv]
    exact qsAbsMul (hpp.trans hn) hi
  have hp1 : |dy F.p s y / F.p s y| ≤ d * M := by
    rw [div_eq_mul_inv]
    exact qsAbsMul hp hi
  have hp11 : |(dy F.p s y / F.p s y) ^ 2| ≤ M ^ 2 * C * N := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hp1 2).trans ?_
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg M)]
  rw [(qsFluidAxes P hF hs y).2]
  refine (qsAbsAdd (qsAbsAdd (qsAbsScale P.α
    (qsAbsSub (qsAbsAdd (hss.trans hn) hp2) hp11)) hr) hsrc).trans ?_
  change _ ≤ qsDtConst P C M * N
  unfold qsDtConst
  exact le_of_eq (by ring)

def qsFluxConst (P : FluidPar) (C M : ℝ) : ℝ :=
  1 + |qsK P| + |qsA P| * (|P.μ₁| + 1) +
    |qsB P| * qsDtConst P C M + M * C + |P.D| * M * C +
    |P.D| * (|qsA P| + |qsB P|)

def qsRemConst (P : FluidPar) (C M : ℝ) : ℝ :=
  M ^ 3 * C + M * C * qsDtConst P C M + |qsK P| +
    M ^ 2 * (1 + C * |P.α|) + M * C * (|qsA P| + |qsB P|)

set_option maxHeartbeats 800000 in
lemma qsErrorBounds (P : FluidPar) {C M ε T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (he : 0 < ε) (he1 : ε ≤ 1) (y : ℝ)
    (hu : F.absU s y ≤ C * ε) (hd : F.absDU 1 s y ≤ C * ε)
    (hc : qsCoef P M (F.absU s y) (F.p s y) (F.S s y)) :
    |qsFlux P F s y| ≤ qsFluxConst P C M *
      (|qsQ F ε s y| + |F.absDR 1 s y|) ∧
    |qsRem P F s y| ≤ qsRemConst P C M *
      (ε * F.absU s y * F.absDU 1 s y + F.absU s y * |dy (F.St P) s y| +
        |F.src s y| + ε * |qsQ F ε s y| + ε * |F.absDR 1 s y|) := by
  let d := F.absDU 1 s y
  let U := F.absU s y
  let N := |qsQ F ε s y| + |F.absDR 1 s y|
  let Z := |dy (F.St P) s y|
  let X := ε * U * d + U * Z + |F.src s y| + ε * N
  have hd0 : 0 ≤ d := by unfold d Flow.absDU; positivity
  have hu0 : 0 ≤ U := by unfold U Flow.absU; positivity
  have hN0 : 0 ≤ N := by unfold N; positivity
  have hZ0 : 0 ≤ Z := abs_nonneg _
  have hC0 : 0 ≤ C := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hdt0 : 0 ≤ qsDtConst P C M := by unfold qsDtConst; positivity
  have hU : U ≤ C * ε := hu
  have hq : F.absDU 2 s y + F.absDR 0 s y + ε * d ≤ N :=
    (le_abs_self (qsQ F ε s y)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hq0 : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have hR0 : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have hqN : F.absDU 2 s y ≤ N := by linarith [mul_nonneg he.le hd0]
  have hRN : F.absDR 0 s y ≤ N := by linarith [mul_nonneg he.le hd0]
  have hed : ε * d ≤ N := by linarith
  have hUd : U * d ≤ C * N := by
    linarith [mul_le_mul_of_nonneg_right hU hd0,
      mul_le_mul_of_nonneg_left hed hC0]
  have hru : |F.Ru s y| ≤ N := by
    refine le_trans ?_ hRN
    unfold Flow.absDR
    simp only [Function.iterate_zero_apply]
    linarith [abs_nonneg (F.R₁ s y), abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]
  have hrs : |F.RS s y| ≤ N := by
    refine le_trans ?_ hRN
    unfold Flow.absDR
    exact le_add_of_nonneg_left (by positivity)
  have hdru : |dy F.Ru s y| ≤ N := by
    have h : |dy F.Ru s y| ≤ F.absDR 1 s y := by
      unfold Flow.absDR
      simp only [Function.iterate_one]
      linarith [abs_nonneg (dy F.R₁ s y), abs_nonneg (dy F.R₂ s y),
        abs_nonneg (dy F.RS s y)]
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨hp, hy, hS, _, hyy, hSS⟩ := qsDUbounds P hF hs y
  have ht : |dt F.S s y| ≤ qsDtConst P C M * N :=
    qsDtBound P hF hs hC hM he he1 y hd hc.inv
  have hcorr := qsAbsAdd (qsAbsScale (qsA P) (hyy.trans hqN))
    (qsAbsScale (qsB P) (hSS.trans hqN))
  have hpc : |qsPC P (F.p s y) (F.S s y) * dy F.p s y| ≤ M * C * N := by
    refine (qsAbsMul hc.pc hp).trans ?_
    change M * U * d ≤ M * C * N
    linarith [mul_le_mul_of_nonneg_left hUd hM0]
  have hv : |P.D * qsV P (F.p s y) (F.S s y) * dy F.S s y| ≤
      |P.D| * M * C * N := by
    refine (qsAbsMul (qsAbsScale P.D hc.v) hS).trans ?_
    change |P.D| * (M * U) * d ≤ _
    linarith [mul_le_mul_of_nonneg_left hUd
      (mul_nonneg (abs_nonneg P.D) hM0)]
  constructor
  · rw [qsFluxEq P hF hs y]
    have h₁ := qsAbsAdd hru (qsAbsScale (qsK P) hrs)
    have h₂ := qsAbsSub h₁ (qsAbsScale (qsA P)
      (qsAbsAdd (qsAbsScale P.μ₁ (hyy.trans hqN)) hdru))
    have h₃ := qsAbsSub h₂ (qsAbsScale (qsB P) ht)
    refine (qsAbsAdd (qsAbsSub (qsAbsAdd h₃ hpc) hv)
      (qsAbsScale P.D hcorr)).trans ?_
    change _ ≤ qsFluxConst P C M * N
    unfold qsFluxConst
    exact le_of_eq (by ring)
  · have hx₁ : ε * U * d ≤ X := by
      unfold X
      linarith [mul_nonneg hu0 hZ0, abs_nonneg (F.src s y), mul_nonneg he.le hN0]
    have hx₂ : U * Z ≤ X := by
      unfold X
      linarith [mul_nonneg (mul_nonneg he.le hu0) hd0,
        abs_nonneg (F.src s y), mul_nonneg he.le hN0]
    have hx₃ : |F.src s y| ≤ X := by
      unfold X
      linarith [mul_nonneg (mul_nonneg he.le hu0) hd0,
        mul_nonneg hu0 hZ0, mul_nonneg he.le hN0]
    have hx₄ : ε * N ≤ X := by
      unfold X
      linarith [mul_nonneg (mul_nonneg he.le hu0) hd0,
        mul_nonneg hu0 hZ0, abs_nonneg (F.src s y)]
    have hUN : U * N ≤ C * X := by
      linarith [mul_le_mul_of_nonneg_right hU hN0,
        mul_le_mul_of_nonneg_left hx₄ hC0]
    have hU2 : U ^ 2 * d ≤ C * X := by
      linarith [mul_le_mul_of_nonneg_right hU (mul_nonneg hu0 hd0),
        mul_le_mul_of_nonneg_left hx₁ hC0]
    have he2 : |(1 - qsE P (F.S s y)) ^ 2| ≤ (M * U) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hc.entropy 2
    have h₁ : |P.sound (F.p s y) * qsH P (F.S s y) / 4 *
        (1 - qsE P (F.S s y)) ^ 2 * dy F.u s y| ≤ M ^ 3 * C * X := by
      refine (qsAbsMul (qsAbsMul hc.quad he2) hy).trans ?_
      change M * (M * U) ^ 2 * d ≤ _
      linarith [mul_le_mul_of_nonneg_left hU2 (pow_nonneg hM0 3)]
    have h₂ : |(qsTC P (F.p s y) (F.S s y) - qsK P) * dt F.S s y| ≤
        M * C * qsDtConst P C M * X := by
      refine (qsAbsMul hc.tc ht).trans ?_
      change M * U * (qsDtConst P C M * N) ≤ _
      linarith [mul_le_mul_of_nonneg_left hUN (mul_nonneg hM0 hdt0)]
    have h₃ := qsAbsScale (qsK P) hx₃
    have h₄ : |qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y) *
        (dy (F.St P) s y - P.α * dy (dy F.u) s y)| ≤
        M ^ 2 * (1 + C * |P.α|) * X := by
      have hz : |dy (F.St P) s y| ≤ Z := le_rfl
      refine (qsAbsMul (qsAbsMul hc.vel hc.v)
        (qsAbsSub hz (qsAbsScale P.α (hyy.trans hqN)))).trans ?_
      change M * (M * U) * (Z + |P.α| * N) ≤ _
      linarith [mul_le_mul_of_nonneg_left hx₂ (sq_nonneg M),
        mul_le_mul_of_nonneg_left hUN (mul_nonneg (sq_nonneg M) (abs_nonneg P.α))]
    have hb : |F.betaW P s y| ≤ M * U := hc.beta
    have h₅ : |F.betaW P s y *
        (qsA P * dy (dy F.u) s y + qsB P * dy (dy F.S) s y)| ≤
        M * C * (|qsA P| + |qsB P|) * X := by
      refine (qsAbsMul hb hcorr).trans ?_
      linarith [mul_le_mul_of_nonneg_left hUN
        (mul_nonneg hM0 (add_nonneg (abs_nonneg (qsA P)) (abs_nonneg (qsB P))))]
    rw [qsRemEq P hF hs y]
    refine (qsAbsSub (qsAbsAdd (qsAbsAdd (qsAbsAdd h₁ h₂) h₃) h₄) h₅).trans ?_
    unfold qsRemConst X Z U d N
    exact le_of_eq (by ring)

lemma qsPointwise (P : FluidPar) {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ L ≥ (1 : ℝ), ∃ ρ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ρ,
      ∀ (T s : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ),
      LateFlow P C T F Jst → T ≤ s →
      (∀ y, F.absU s y ≤ C * ε ∧ F.absDU 1 s y ≤ C * ε ^ (3 / 2 : ℝ)) →
      qsPoint P F L κ ε s := by
  obtain ⟨M, hM, δ, hδ, hcoef⟩ := qsCoefficients P
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < M := by linarith
  let D := (1 + M) * C
  let E := (|qsA P| + |qsB P|) * C
  let L := 1 + M ^ 2 + E + M ^ 2 * C ^ 2 + D +
    |qsFluxConst P C M| + |qsRemConst P C M|
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hL : 1 ≤ L := by
    unfold L
    linarith [sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg C),
      abs_nonneg (qsFluxConst P C M), abs_nonneg (qsRemConst P C M)]
  have hLF : qsFluxConst P C M ≤ L := by
    unfold L
    linarith [sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg C),
      le_abs_self (qsFluxConst P C M), abs_nonneg (qsRemConst P C M)]
  have hLR : qsRemConst P C M ≤ L := by
    unfold L
    linarith [sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg C),
      abs_nonneg (qsFluxConst P C M), le_abs_self (qsRemConst P C M)]
  have hL₁ : 1 + M ^ 2 ≤ L := by
    unfold L
    linarith [mul_nonneg (sq_nonneg M) (sq_nonneg C),
      abs_nonneg (qsFluxConst P C M), abs_nonneg (qsRemConst P C M)]
  have hL₂ : M ^ 2 * C ^ 2 + E ≤ L := by
    unfold L
    linarith [sq_nonneg M, abs_nonneg (qsFluxConst P C M),
      abs_nonneg (qsRemConst P C M)]
  have hLD : D ≤ L := by
    unfold L
    linarith [sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg C),
      abs_nonneg (qsFluxConst P C M), abs_nonneg (qsRemConst P C M)]
  refine ⟨L, hL, min 1 (min (δ / C) (κ / (M * C))), by positivity, ?_⟩
  intro ε hε T s F Jst hF hs hsize
  have he := hε.1
  obtain ⟨he1, heδ, heκ⟩ : ε < 1 ∧ ε < δ / C ∧ ε < κ / (M * C) := by
    simpa only [lt_min_iff] using hε.2
  have heδ' : C * ε < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC0).mp heδ
  have heκ' : M * (C * ε) < κ := by
    have h := (lt_div_iff₀ (mul_pos hM0 hC0)).mp heκ
    linarith
  let e := ε * Real.sqrt ε
  have he0 : 0 ≤ e := by unfold e; positivity
  have hert : Real.sqrt ε ≤ 1 := by
    nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg ε]
  have hert' : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg ε]
  have hee : ε ^ 2 ≤ e := by
    unfold e
    nlinarith
  have hee' : e ≤ ε := by
    unfold e
    nlinarith
  have hepow : ε ^ (3 / 2 : ℝ) = e := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hd (y : ℝ) : F.absDU 1 s y ≤ C * e := by
    simpa only [hepow] using (hsize y).2
  have hd' (y : ℝ) : F.absDU 1 s y ≤ C * ε :=
    (hd y).trans (mul_le_mul_of_nonneg_left hee' hC0.le)
  have hU (y : ℝ) : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
  have hc (y : ℝ) : qsCoef P M (F.absU s y) (F.p s y) (F.S s y) := by
    refine hcoef _ _ _ ?_ ?_ ((hsize y).1.trans_lt heδ')
    · unfold Flow.absU Flow.p'
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    · unfold Flow.absU
      exact le_add_of_nonneg_left (by positivity)
  have herr (y : ℝ) :=
    qsErrorBounds P hF hs hC hM he he1.le y (hsize y).1 (hd' y) (hc y)
  have hcor (y : ℝ) :
      |qsA P * dy F.u s y + qsB P * dy F.S s y| ≤ E * e := by
    obtain ⟨_, hu, hS, _⟩ := qsDUbounds P hF hs y
    refine (qsAbsAdd (qsAbsScale (qsA P) (hu.trans (hd y)))
      (qsAbsScale (qsB P) (hS.trans (hd y)))).trans ?_
    unfold E
    exact le_of_eq (by ring)
  have hw (y : ℝ) : qsW P F s y =
      F.u s y + qsH P (F.S s y) * qsRiem P (F.p s y) -
      (qsA P * dy F.u s y + qsB P * dy F.S s y) := by
    unfold qsW qsH qsE qsRiem Flow.rp
    ring
  have hrp (y : ℝ) :
      |F.rp P s y - qsW P F s y| ≤ L * e := by
    have h₁ : F.rp P s y - qsW P F s y =
        (1 - qsH P (F.S s y)) * qsRiem P (F.p s y) +
        (qsA P * dy F.u s y + qsB P * dy F.S s y) := by
      rw [hw]
      unfold Flow.rp qsRiem
      ring
    rw [h₁]
    have h₂ : M * F.absU s y * (M * F.absU s y) ≤ M ^ 2 * C ^ 2 * e := by
      have h₃ := pow_le_pow_left₀ (hU y) (hsize y).1 2
      linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg M),
        mul_le_mul_of_nonneg_left hee (mul_nonneg (sq_nonneg M) (sq_nonneg C))]
    refine (qsAbsAdd ((qsAbsMul (hc y).hsmall (hc y).riem).trans h₂)
      (hcor y)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hL₂ he0]
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hps := (qsPressureExpr (b := s) hF hs).1.smooth
  let v := fun y => dy F.u s y + dy F.p s y / P.sound (F.p s y)
  have hdr (y : ℝ) : HasDerivAt (F.rp P s) (v y) y :=
    (qsOpenDeriv hF.solves.tame_u.1 hs' y).2.add
      (qsRiemDeriv P (qsOpenDeriv hps hs' y).2 (hF.solves.p_pos s hs' y))
  have hb (y : ℝ) : ‖v y‖ ≤ D * e := by
    obtain ⟨hp, hu, _⟩ := qsDUbounds P hF hs y
    rw [Real.norm_eq_abs]
    unfold v
    rw [div_eq_mul_inv]
    refine (qsAbsAdd (hu.trans (hd y))
      (qsAbsMul (hp.trans (hd y)) (hc y).sound)).trans ?_
    unfold D
    exact le_of_eq (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (hc y).beta.trans ((mul_le_mul_of_nonneg_left (hsize y).1 hM0.le).trans
      heκ'.le)
  · intro y
    have hu : |F.u s y| ≤ F.absU s y := by
      unfold Flow.absU
      linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    rw [hw]
    refine (qsAbsSub (qsAbsAdd hu (qsAbsMul (hc y).h (hc y).riem))
      (hcor y)).trans ?_
    have hEL : E ≤ L := by
      linarith [mul_nonneg (sq_nonneg M) (sq_nonneg C)]
    change _ ≤ L * (F.absU s y + e)
    linarith [mul_le_mul_of_nonneg_right hL₁ (hU y),
      mul_le_mul_of_nonneg_right hEL he0]
  · intro y z
    have hLip : |F.rp P s y - F.rp P s z| ≤ D * e * |z - y| := by
      have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hdr x).hasDerivWithinAt) (fun x _ => hb x)
        (mem_univ z) (mem_univ y)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm y z] at h
      exact h
    rw [show F.rp P s y - qsW P F s z =
      (F.rp P s y - F.rp P s z) + (F.rp P s z - qsW P F s z) by ring]
    refine (qsAbsAdd hLip (hrp z)).trans ?_
    change _ ≤ L * e * (1 + |z - y|)
    linarith [mul_le_mul_of_nonneg_right hLD
      (mul_nonneg he0 (abs_nonneg (z - y)))]
  · intro y
    exact (herr y).1.trans (mul_le_mul_of_nonneg_right hLF (by positivity))
  · intro y
    have hd0 : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
    have hu0 := hU y
    exact (herr y).2.trans (mul_le_mul_of_nonneg_right hLR (by positivity))

end

end QuietSoundAux

end DiffusionWaves
