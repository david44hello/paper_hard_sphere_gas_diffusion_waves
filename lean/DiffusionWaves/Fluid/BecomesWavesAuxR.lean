-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxB

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

def bwK (P : FluidPar) : ℝ := 1 / (4 * P.cp)

/-- The corrected wave. The product with `S̃` removes the term `r_+ ∂_y S̃`. -/
def bwW (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  qsW P F s y * (1 - bwK P * F.St P s y)

def bwFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  qsFlux P F s y * (1 - bwK P * F.St P s y)

def bwFlux' (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  dy (qsFlux P F) s y * (1 - bwK P * F.St P s y) -
    bwK P * (qsFlux P F s y * dy (F.St P) s y)

def bwRem (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  qsRem P F s y - bwK P * (F.St P s y * qsRem P F s y - dy (F.St P) s y * qsFlux P F s y +
    qsW P F s y * (dt (F.St P) s y - P.D * dy (dy (F.St P)) s y) +
    (Real.sqrt P.γ + F.betaW P s y) * qsW P F s y * dy (F.St P) s y -
    2 * P.D * (dy (F.St P) s y * dy (qsW P F) s y))

lemma bwStExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) : qsExpr T a b (F.St P) := by
  have h₁ : qsExpr T a b F.S := .jet hF.solves.tame_S 0 0
  have h₂ : qsExpr T a b (dy F.u) := .jet hF.solves.tame_u 0 1
  exact h₁.add ((qsExpr.const P.α).mul h₂)

lemma bwCutExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    qsExpr T a b (fun s y => 1 - bwK P * F.St P s y) :=
  (qsExpr.const 1).sub ((qsExpr.const (bwK P)).mul (bwStExpr P hF))

lemma bwWExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b (bwW P F) ∧ qsExpr T a b (bwFlux P F) ∧
    qsExpr T a b (bwFlux' P F) ∧ qsExpr T a b (bwRem P F) := by
  obtain ⟨hw, hf⟩ := qsWaveExpr P (b := b) hF hTa
  have hr := qsRemExpr P (b := b) hF hTa
  have hc := bwCutExpr P (a := a) (b := b) hF
  have hS := bwStExpr P (a := a) (b := b) hF
  have hk := qsExpr.const (T := T) (a := a) (b := b) (bwK P)
  have hβ := (qsExpr.const (T := T) (a := a) (b := b) (Real.sqrt P.γ)).add
    (qsBetaExpr P (b := b) hF hTa)
  refine ⟨hw.mul hc, hf.mul hc, (hf.step.2.mul hc).sub (hk.mul (hf.mul hS.step.2)), ?_⟩
  exact hr.sub (hk.mul ((((hS.mul hr).sub (hS.step.2.mul hf)).add
    (hw.mul (hS.step.1.sub ((qsExpr.const P.D).mul hS.step.2.step.2)))).add
    ((hβ.mul hw).mul hS.step.2) |>.sub
    ((qsExpr.const (2 * P.D)).mul (hS.step.2.mul hw.step.2))))

lemma bwFluxDeriv (P : FluidPar) {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    HasDerivAt (bwFlux P F s) (bwFlux' P F s y) y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hf := (qsOpenDeriv (qsWaveExpr P (b := s) hF hs).2.smooth hs' y).2
  have hS := (qsOpenDeriv (bwStExpr P (a := s) (b := s) hF).smooth hs' y).2
  refine (hf.mul ((hS.const_mul (bwK P)).const_sub 1)).congr_deriv ?_
  unfold bwFlux'
  ring

/-- The equation of the corrected wave. -/
lemma bwEquation (P : FluidPar) {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    dt (bwW P F) s y + (Real.sqrt P.γ + F.betaW P s y) * dy (bwW P F) s y -
      P.D * dy (dy (bwW P F)) s y = bwRem P F s y + bwFlux' P F s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hw := (qsWaveExpr P (b := s) hF hs).1
  have hS := bwStExpr P (a := s) (b := s) hF
  have hw₁ := qsOpenDeriv hw.smooth hs' y
  have hS₁ := qsOpenDeriv hS.smooth hs' y
  have hw₂ := (qsOpenDeriv hw.step.2.smooth hs' y).2
  have hS₂ := (qsOpenDeriv hS.step.2.smooth hs' y).2
  have e₁ : dt (bwW P F) s y = dt (qsW P F) s y * (1 - bwK P * F.St P s y) +
      qsW P F s y * -(bwK P * dt (F.St P) s y) :=
    (hw₁.1.mul ((hS₁.1.const_mul (bwK P)).const_sub 1)).deriv
  have e₂ : dy (bwW P F) s = fun z => dy (qsW P F) s z * (1 - bwK P * F.St P s z) +
      qsW P F s z * -(bwK P * dy (F.St P) s z) := by
    funext z
    exact ((qsOpenDeriv hw.smooth hs' z).2.mul
      (((qsOpenDeriv hS.smooth hs' z).2.const_mul (bwK P)).const_sub 1)).deriv
  have e₃ : dy (dy (bwW P F)) s y =
      (dy (dy (qsW P F)) s y * (1 - bwK P * F.St P s y) +
        dy (qsW P F) s y * -(bwK P * dy (F.St P) s y)) +
      (dy (qsW P F) s y * -(bwK P * dy (F.St P) s y) +
        qsW P F s y * -(bwK P * dy (dy (F.St P)) s y)) := by
    change deriv (dy (bwW P F) s) y = _
    rw [e₂]
    exact ((hw₂.mul ((hS₁.2.const_mul (bwK P)).const_sub 1)).add
      (hw₁.2.mul ((hS₂.const_mul (bwK P)).neg))).deriv
  have hr : qsRem P F s y = dt (qsW P F) s y +
      (Real.sqrt P.γ + F.betaW P s y) * dy (qsW P F) s y -
      P.D * dy (dy (qsW P F)) s y - dy (qsFlux P F) s y := rfl
  rw [e₁, e₃, e₂]
  unfold bwRem bwFlux'
  rw [hr]
  ring

/-- The time derivative of `∂_y u`. -/
lemma bwDtDy (P : FluidPar) {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    dt (dy F.u) s y = P.μ₁ * dy (dy (dy F.u)) s y + dy (dy F.Ru) s y - dy (dy F.p) s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hu : qsExpr T s s F.u := .jet hF.solves.tame_u 0 0
  have hR : qsExpr T s s F.Ru := .jet hF.solves.tame_Ru 0 0
  have hp := (qsPressureExpr (b := s) hF hs).1
  rw [← qsCommute hu.smooth hs' y]
  have he : dt F.u s = fun z => P.μ₁ * dy (dy F.u) s z + dy F.Ru s z - dy F.p s z := by
    funext z
    linarith [(qsFluidAxes P hF hs z).1]
  change deriv (dt F.u s) y = _
  rw [he]
  exact ((((qsOpenDeriv hu.step.2.step.2.smooth hs' y).2.const_mul P.μ₁).add
    (qsOpenDeriv hR.step.2.smooth hs' y).2).sub
    (qsOpenDeriv hp.step.2.smooth hs' y).2).deriv

/-- The derivative of the flux of `S̃`. -/
def bwFt' (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.α * (-(dy F.p s y / F.p s y ^ 2) * dy F.p s y + ((F.p s y)⁻¹ - 1) * dy (dy F.p) s y) +
    dy F.RS s y + P.α * (P.μ₁ - P.α) * dy (dy (dy F.u)) s y + P.α * dy (dy F.Ru) s y

lemma bwFtDeriv (P : FluidPar) {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    HasDerivAt (F.Ft P s) (bwFt' P F s y) y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hu : qsExpr T s s F.u := .jet hF.solves.tame_u 0 0
  have hR : qsExpr T s s F.Ru := .jet hF.solves.tame_Ru 0 0
  have hRS : qsExpr T s s F.RS := .jet hF.solves.tame_RS 0 0
  have hp := (qsPressureExpr (b := s) hF hs).1
  have h₁ := (qsOpenDeriv hp.smooth hs' y).2
  have h₂ := (qsOpenDeriv hp.step.2.smooth hs' y).2
  have h₃ := (qsOpenDeriv hRS.smooth hs' y).2
  have h₄ := (qsOpenDeriv hu.step.2.step.2.smooth hs' y).2
  have h₅ := (qsOpenDeriv hR.step.2.smooth hs' y).2
  have h := ((((((h₁.inv (hF.solves.p_pos s hs' y).ne').sub_const 1).const_mul P.α).mul h₂).add
    h₃).add (h₄.const_mul (P.α * (P.μ₁ - P.α)))).add (h₅.const_mul P.α)
  refine h.congr_deriv ?_
  unfold bwFt'
  simp only [Pi.inv_apply]
  ring

/-- The equation of `S̃`. -/
lemma bwEntropy (P : FluidPar) {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    dt (F.St P) s y - P.α * dy (dy (F.St P)) s y = F.src s y + bwFt' P F s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hu : qsExpr T s s F.u := .jet hF.solves.tame_u 0 0
  have hS : qsExpr T s s F.S := .jet hF.solves.tame_S 0 0
  have h₁ : dt (F.St P) s y = dt F.S s y + P.α * dt (dy F.u) s y :=
    ((qsOpenDeriv hS.smooth hs' y).1.add
      ((qsOpenDeriv hu.step.2.smooth hs' y).1.const_mul P.α)).deriv
  have h₂ : dy (F.St P) s = fun z => dy F.S s z + P.α * dy (dy F.u) s z := by
    funext z
    exact ((qsOpenDeriv hS.smooth hs' z).2.add
      ((qsOpenDeriv hu.step.2.smooth hs' z).2.const_mul P.α)).deriv
  have h₃ : dy (dy (F.St P)) s y = dy (dy F.S) s y + P.α * dy (dy (dy F.u)) s y := by
    change deriv (dy (F.St P) s) y = _
    rw [h₂]
    exact ((qsOpenDeriv hS.step.2.smooth hs' y).2.add
      ((qsOpenDeriv hu.step.2.step.2.smooth hs' y).2.const_mul P.α)).deriv
  rw [h₁, h₃, bwDtDy P hF hs y, (qsFluidAxes P hF hs y).2]
  have hp := (hF.solves.p_pos s hs' y).ne'
  unfold bwFt'
  field_simp
  ring

lemma bwFtExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b (F.Ft P) := by
  have hu : qsExpr T a b (dy^[2] F.u) := .jet hF.solves.tame_u 0 2
  have hR : qsExpr T a b (dy F.Ru) := .jet hF.solves.tame_Ru 0 1
  have hRS : qsExpr T a b F.RS := .jet hF.solves.tame_RS 0 0
  have hp := (qsPressureExpr (b := b) hF hTa).1
  have hpi : qsExpr T a b (fun s y => F.p s y ^ (-1 : ℝ)) := (qsPressureExpr (b := b) hF hTa).2 (-1)
  have h := ((((qsExpr.const P.α).mul (hpi.sub (.const 1))).mul hp.step.2).add hRS |>.add
    ((qsExpr.const (P.α * (P.μ₁ - P.α))).mul hu)).add ((qsExpr.const P.α).mul hR)
  refine h.congr ?_
  intro s hs y
  unfold Flow.Ft
  rw [Real.rpow_neg_one]

end

end BecomesWavesAux

end DiffusionWaves
