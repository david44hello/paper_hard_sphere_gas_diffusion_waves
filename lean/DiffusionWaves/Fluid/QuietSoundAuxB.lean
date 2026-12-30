-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietSoundAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace QuietSoundAux

noncomputable section

/-! The equation of the corrected wave: formulas for the flux and for the remainder. -/

lemma qsRiemDeriv (P : FluidPar) {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hp : 0 < f x) :
    HasDerivAt (fun z => qsRiem P (f z)) (d / P.sound (f x)) x := by
  have hγ := qsGamma P
  have hg := sub_pos.mpr P.one_lt_γ
  have hs := Real.sqrt_pos.2 hγ
  have hpw : (P.γ - 1) / (2 * P.γ) - 1 =
      -((P.γ + 1) / (2 * P.γ)) := by
    field_simp
    <;> ring
  have h := ((qsHasPow hf hp ((P.γ - 1) / (2 * P.γ))).sub_const 1).const_mul
    (2 * Real.sqrt P.γ / (P.γ - 1))
  have h' : HasDerivAt (fun z => qsRiem P (f z))
      (2 * Real.sqrt P.γ / (P.γ - 1) * (d * ((P.γ - 1) / (2 * P.γ)) *
        f x ^ ((P.γ - 1) / (2 * P.γ) - 1))) x := h
  refine h'.congr_deriv (Eq.symm ?_)
  unfold FluidPar.sound
  rw [hpw, Real.rpow_neg hp.le]
  have hpow := Real.rpow_pos_of_pos hp ((P.γ + 1) / (2 * P.γ))
  have hq := Real.sq_sqrt hγ.le
  field_simp
  linear_combination (-d) * hq

lemma qsHDeriv (P : FluidPar) {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) :
    HasDerivAt (fun z => qsH P (f z)) (qsH' P (f x) * d) x := by
  have he := ((hf.div_const P.cp).neg).exp
  have hn : 1 + Real.exp (-(f x / P.cp)) ≠ 0 := by positivity
  have h := (hasDerivAt_const x (2 : ℝ)).div (he.const_add 1) hn
  have h' : HasDerivAt (fun z => qsH P (f z))
      ((0 * (1 + Real.exp (-(f x / P.cp))) -
        2 * (Real.exp (-(f x / P.cp)) * -(d / P.cp))) /
          (1 + Real.exp (-(f x / P.cp))) ^ 2) x := h
  refine h'.congr_deriv ?_
  unfold qsH' qsE
  ring

lemma qsPressureDt (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    dt F.p s y = -(P.sound (F.p s y) ^ 2 * qsE P (F.S s y)) * dy F.u s y +
      (P.γ - 1) * F.p s y * dt F.S s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hp := hF.solves.p_pos s hs' y
  have hpE := (qsPressureExpr (b := s) hF hs).1
  have hpt := (qsOpenDeriv hpE.smooth hs' y).1
  have hst := (qsOpenDeriv hF.solves.tame_S.1 hs' y).1
  have ht := (qsHasPow hpt hp (-(1 / P.γ))).mul (hst.div_const P.cp).exp
  have ht' : dt (F.τ P) s y =
      dt F.p s y * -(1 / P.γ) * F.p s y ^ (-(1 / P.γ) - 1) *
        Real.exp (F.S s y / P.cp) +
      F.p s y ^ (-(1 / P.γ)) *
        (Real.exp (F.S s y / P.cp) * (dt F.S s y / P.cp)) :=
    ht.deriv
  have hγ := qsGamma P
  have hg := sub_pos.mpr P.one_lt_γ
  let r := (P.γ + 1) / (2 * P.γ)
  have he : -(1 / P.γ) - 1 = -(r + r) := by
    unfold r
    field_simp
    <;> ring
  have hpow : F.p s y ^ (-(1 / P.γ) - 1) = ((F.p s y ^ r) ^ 2)⁻¹ := by
    rw [he, Real.rpow_neg hp.le, Real.rpow_add hp, pow_two]
  have hpow' : F.p s y ^ (-(1 / P.γ)) =
      ((F.p s y ^ r) ^ 2)⁻¹ * F.p s y := by
    rw [← hpow, ← Real.rpow_add_one hp.ne']
    ring_nf
  have hc : P.sound (F.p s y) ^ 2 = P.γ * (F.p s y ^ r) ^ 2 := by
    unfold FluidPar.sound
    rw [mul_pow, Real.sq_sqrt hγ.le]
  rw [← hF.solves.eq_τ s hs' y, ht', hpow, hpow', hc]
  unfold qsE
  rw [Real.exp_neg]
  have hpr := Real.rpow_pos_of_pos hp r
  have hex := Real.exp_pos (F.S s y / P.cp)
  unfold FluidPar.cp at *
  field_simp
  <;> ring

lemma qsWaveDeriv (P : FluidPar) {u p S U V : ℝ → ℝ}
    {x u' p' S' U' V' : ℝ}
    (hu : HasDerivAt u u' x) (hp : HasDerivAt p p' x)
    (hs : HasDerivAt S S' x) (hU : HasDerivAt U U' x)
    (hV : HasDerivAt V V' x) (hpos : 0 < p x) :
    HasDerivAt (fun z => u z + qsH P (S z) *
      (u z + qsRiem P (p z) - u z) - qsA P * U z - qsB P * V z)
      (u' + qsG P (p x) (S x) * p' + qsV P (p x) (S x) * S' -
        qsA P * U' - qsB P * V') x := by
  have h := ((hu.add ((qsHDeriv P hs).mul
    ((hu.add (qsRiemDeriv P hp hpos)).sub hu))).sub
    (hU.const_mul (qsA P))).sub (hV.const_mul (qsB P))
  convert h using 1
  unfold qsG qsV
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma qsWaveAxes (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    dt (qsW P F) s y =
      dt F.u s y + qsG P (F.p s y) (F.S s y) * dt F.p s y +
      qsV P (F.p s y) (F.S s y) * dt F.S s y -
      qsA P * dt (dy F.u) s y - qsB P * dt (dy F.S) s y ∧
    dy (qsW P F) s y =
      dy F.u s y + qsG P (F.p s y) (F.S s y) * dy F.p s y +
      qsV P (F.p s y) (F.S s y) * dy F.S s y -
      qsA P * dy (dy F.u) s y - qsB P * dy (dy F.S) s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hp := hF.solves.p_pos s hs' y
  have hu := qsOpenDeriv hF.solves.tame_u.1 hs' y
  have hp' := qsOpenDeriv (qsPressureExpr (b := s) hF hs).1.smooth hs' y
  have hS := qsOpenDeriv hF.solves.tame_S.1 hs' y
  have hU := qsOpenDeriv (qsOpenAxes hF.solves.tame_u.1).2 hs' y
  have hV := qsOpenDeriv (qsOpenAxes hF.solves.tame_S.1).2 hs' y
  exact ⟨(qsWaveDeriv P hu.1 hp'.1 hS.1 hU.1 hV.1 hp).deriv,
    (qsWaveDeriv P hu.2 hp'.2 hS.2 hU.2 hV.2 hp).deriv⟩

lemma qsFluidAxes (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    dt F.u s y + dy F.p s y =
      P.μ₁ * dy (dy F.u) s y + dy F.Ru s y ∧
    dt F.S s y =
      P.α * (dy (dy F.S) s y + dy (dy F.p) s y / F.p s y -
        (dy F.p s y / F.p s y) ^ 2) + dy F.RS s y + F.src s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hp := hF.solves.p_pos s hs' y
  have hpE := (qsPressureExpr (b := s) hF hs).1
  have hpy := (qsOpenDeriv hpE.smooth hs' y).2
  have hpyy := (qsOpenDeriv hpE.step.2.smooth hs' y).2
  have huyy := (qsOpenDeriv (qsOpenAxes hF.solves.tame_u.1).2 hs' y).2
  have hsyy := (qsOpenDeriv (qsOpenAxes hF.solves.tame_S.1).2 hs' y).2
  have hru := (qsOpenDeriv hF.solves.tame_Ru.1 hs' y).2
  have hrs := (qsOpenDeriv hF.solves.tame_RS.1 hs' y).2
  constructor
  · exact (hF.solves.eq_u s hs' y).trans
      ((huyy.const_mul P.μ₁).add hru).deriv
  · rw [hF.solves.eq_S s hs' y]
    have h : dy (fun s x => P.α * (dy F.S s x + dy F.p s x / F.p s x) + F.RS s x) s y =
        P.α * (dy (dy F.S) s y + (dy (dy F.p) s y * F.p s y -
          dy F.p s y * dy F.p s y) / F.p s y ^ 2) + dy F.RS s y :=
      (((hsyy.add (hpyy.div hpy hp.ne')).const_mul P.α).add hrs).deriv
    rw [h]
    field_simp
    ring

lemma qsFluxDy (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    dy (qsFlux P F) s y =
      (dt F.u s y + dy F.p s y) + qsK P * (dt F.S s y - F.src s y) -
      qsA P * dt (dy F.u) s y - qsB P * dt (dy F.S) s y -
      Real.sqrt P.γ * (qsA P * dy (dy F.u) s y + qsB P * dy (dy F.S) s y) -
      P.D * (dy^[2] (qsW P F)) s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  let Ju := fun r z => P.μ₁ * dy F.u r z + F.Ru r z
  let Js := fun r z => P.α * (dy F.S r z + dy F.p r z / F.p r z) + F.RS r z
  have hp := hF.solves.p_pos s hs' y
  have hpE := (qsPressureExpr (b := s) hF hs).1
  have hpy := (qsOpenDeriv hpE.smooth hs' y).2
  have hpyy := (qsOpenDeriv hpE.step.2.smooth hs' y).2
  have huyy := (qsOpenDeriv (qsOpenAxes hF.solves.tame_u.1).2 hs' y).2
  have hsyy := (qsOpenDeriv (qsOpenAxes hF.solves.tame_S.1).2 hs' y).2
  have hru := (qsOpenDeriv hF.solves.tame_Ru.1 hs' y).2
  have hrs := (qsOpenDeriv hF.solves.tame_RS.1 hs' y).2
  have hJu : HasDerivAt (Ju s) (dt F.u s y + dy F.p s y) y := by
    rw [hF.solves.eq_u s hs' y]
    exact ((huyy.const_mul P.μ₁).add hru).differentiableAt.hasDerivAt
  have hJs : HasDerivAt (Js s) (dt F.S s y - F.src s y) y := by
    rw [hF.solves.eq_S s hs' y, add_sub_cancel_right]
    exact (((hsyy.add (hpyy.div hpy hp.ne')).const_mul P.α).add
      hrs).differentiableAt.hasDerivAt
  have hut := (qsOpenDeriv (qsOpenAxes hF.solves.tame_u.1).1 hs' y).2
  have hst := (qsOpenDeriv (qsOpenAxes hF.solves.tame_S.1).1 hs' y).2
  rw [qsCommute hF.solves.tame_u.1 hs' y] at hut
  rw [qsCommute hF.solves.tame_S.1 hs' y] at hst
  have hw := (qsWaveExpr P (b := s) hF hs).1
  have hwyy := (qsOpenDeriv hw.step.2.smooth hs' y).2
  exact (((((hJu.add (hJs.const_mul (qsK P))).sub
    (hut.const_mul (qsA P))).sub (hst.const_mul (qsB P))).sub
    (((huyy.const_mul (qsA P)).add (hsyy.const_mul (qsB P))).const_mul
      (Real.sqrt P.γ))).sub (hwyy.const_mul P.D)).deriv

/-- The coefficient of the velocity gradient vanishes to second order. -/
lemma qsCancel (P : FluidPar) {p : ℝ} (hp : 0 < p) (S : ℝ) :
    qsVel P p S * qsG P p S = 1 ∧
    qsVel P p S - qsG P p S * (P.sound p ^ 2 * qsE P S) =
      P.sound p * qsH P S / 4 * (1 - qsE P S) ^ 2 := by
  have hc := qsSoundPos P hp
  have he : 0 < 1 + qsE P S := by unfold qsE; positivity
  unfold qsVel qsG qsH
  constructor <;> field_simp <;> ring

lemma qsRemEq (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    qsRem P F s y =
      P.sound (F.p s y) * qsH P (F.S s y) / 4 *
        (1 - qsE P (F.S s y)) ^ 2 * dy F.u s y +
      (qsTC P (F.p s y) (F.S s y) - qsK P) * dt F.S s y +
      qsK P * F.src s y +
      qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y) *
        (dy (F.St P) s y - P.α * dy (dy F.u) s y) -
      F.betaW P s y *
        (qsA P * dy (dy F.u) s y + qsB P * dy (dy F.S) s y) := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  obtain ⟨h₁, h₂⟩ := qsCancel P (hF.solves.p_pos s hs' y) (F.S s y)
  have hSt : dy (F.St P) s y =
      dy F.S s y + P.α * dy (dy F.u) s y :=
    ((qsOpenDeriv hF.solves.tame_S.1 hs' y).2.add
      ((qsOpenDeriv (qsOpenAxes hF.solves.tame_u.1).2 hs' y).2.const_mul P.α)).deriv
  have hb : Real.sqrt P.γ + F.betaW P s y =
      qsVel P (F.p s y) (F.S s y) := by
    unfold Flow.betaW qsVel qsE
    ring
  obtain ⟨ht, hy⟩ := qsWaveAxes P hF hs y
  unfold qsRem
  rw [ht, hy, qsFluxDy P hF hs y, qsPressureDt P hF hs y, hSt, hb, ← h₂]
  unfold qsTC
  linear_combination
    dy F.p s y * h₁ -
    (qsA P * dy (dy F.u) s y + qsB P * dy (dy F.S) s y) * hb.symm

lemma qsFluxEq (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : T ≤ s) (y : ℝ) :
    qsFlux P F s y =
      F.Ru s y + qsK P * F.RS s y -
      qsA P * (P.μ₁ * dy (dy F.u) s y + dy F.Ru s y) -
      qsB P * dt F.S s y +
      qsPC P (F.p s y) (F.S s y) * dy F.p s y -
      P.D * qsV P (F.p s y) (F.S s y) * dy F.S s y +
      P.D * (qsA P * dy (dy F.u) s y + qsB P * dy (dy F.S) s y) := by
  have hγ := Real.sqrt_pos.2 (qsGamma P)
  have hA : Real.sqrt P.γ * qsA P = P.μ₁ - P.D := by
    unfold qsA
    field_simp
  have hB : Real.sqrt P.γ * qsB P = qsK P * P.α := by
    unfold qsB
    field_simp
  have hu := (qsFluidAxes P hF hs y).1
  unfold qsFlux qsPC
  rw [(qsWaveAxes P hF hs y).2]
  linear_combination
    -qsA P * hu - dy F.u s y * hA - dy F.S s y * hB

end

end QuietSoundAux

end DiffusionWaves
