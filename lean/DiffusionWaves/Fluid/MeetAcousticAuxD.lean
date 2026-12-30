-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetAcousticAuxC

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

namespace AcousticAux

lemma gamma_pos (P : FluidPar) : 0 < P.γ := by linarith [P.one_lt_γ]

lemma sound_pos (P : FluidPar) {p : ℝ} (hp : 0 < p) : 0 < P.sound p :=
  mul_pos (Real.sqrt_pos.mpr (gamma_pos P)) (Real.rpow_pos_of_pos hp _)

lemma sound_sq (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    P.sound p ^ 2 * p ^ (-(1 / P.γ)) = P.γ * p := by
  have hγ := gamma_pos P
  have h : (p ^ ((P.γ + 1) / (2 * P.γ))) ^ 2 * p ^ (-(1 / P.γ)) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    have he : (P.γ + 1) / (2 * P.γ) * ((2 : ℕ) : ℝ) + -(1 / P.γ) = 1 := by
      push_cast
      field_simp
      ring
    rw [he, Real.rpow_one]
  unfold FluidPar.sound
  rw [mul_pow, Real.sq_sqrt hγ.le, mul_assoc, h]

lemma sound_bounds (P : FluidPar) {p : ℝ} (h₁ : 1 / 2 ≤ p) (h₂ : p ≤ 2) :
    1 / 2 ≤ P.sound p ∧ P.sound p ≤ 2 * Real.sqrt P.γ := by
  have hγ := P.one_lt_γ
  have hγ₀ := gamma_pos P
  have hs := meet_sqrt_gamma P
  have hp : 0 < p := by linarith
  let q := (P.γ + 1) / (2 * P.γ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (by positivity : 0 < 2 * P.γ)).mpr
    linarith
  have hl : 1 / 2 ≤ p ^ q := by
    rcases le_total 1 p with h | h
    · linarith [Real.one_le_rpow h hq]
    · have := Real.rpow_le_rpow_of_exponent_ge hp h hq'
      rw [Real.rpow_one] at this
      linarith
  have hu : p ^ q ≤ 2 := by
    rcases le_total 1 p with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h hq'
      rw [Real.rpow_one] at this
      linarith
    · linarith [Real.rpow_le_one hp.le h hq]
  change 1 / 2 ≤ Real.sqrt P.γ * p ^ q ∧ Real.sqrt P.γ * p ^ q ≤ 2 * Real.sqrt P.γ
  constructor
  · nlinarith
  · nlinarith

lemma sound_deriv (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    HasDerivAt P.sound ((P.γ + 1) / (2 * P.γ) * (P.sound p / p)) p := by
  have h := (Real.hasDerivAt_rpow_const (x := p)
    (p := (P.γ + 1) / (2 * P.γ)) (Or.inl hp.ne')).const_mul (Real.sqrt P.γ)
  refine h.congr_deriv ?_
  unfold FluidPar.sound
  rw [Real.rpow_sub_one hp.ne']
  ring

/-- The part of the invariants that depends on the pressure. -/
noncomputable def rootPart (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

lemma rootPart_deriv (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (rootPart P) (1 / P.sound p) p := by
  have hγ₀ := gamma_pos P
  have hγ₁ : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hs : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ₀
  have h := ((Real.hasDerivAt_rpow_const (x := p)
    (p := (P.γ - 1) / (2 * P.γ)) (Or.inl hp.ne')).sub_const 1).const_mul
      (2 * Real.sqrt P.γ / (P.γ - 1))
  refine h.congr_deriv ?_
  have he : (P.γ - 1) / (2 * P.γ) - 1 = -((P.γ + 1) / (2 * P.γ)) := by
    field_simp
    ring
  have hw : 0 < p ^ ((P.γ + 1) / (2 * P.γ)) := Real.rpow_pos_of_pos hp _
  unfold FluidPar.sound
  rw [he, Real.rpow_neg hp.le]
  have hsq := Real.sq_sqrt hγ₀.le
  field_simp
  linear_combination hsq

lemma chat_root (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    P.chat (2 * rootPart P p) = P.sound p := by
  have hγ₀ := gamma_pos P
  have hγ₁ : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hs : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ₀
  have h₁ : 1 + (P.γ - 1) / (4 * Real.sqrt P.γ) * (2 * rootPart P p) =
      p ^ ((P.γ - 1) / (2 * P.γ)) := by
    unfold rootPart
    field_simp
    ring
  unfold FluidPar.chat FluidPar.sound
  rw [h₁, ← Real.rpow_mul hp.le]
  congr 2
  field_simp

lemma rp_eq (P : FluidPar) (F : Flow) (t y : ℝ) :
    F.rp P t y = F.u t y + rootPart P (F.p t y) := rfl

lemma rm_eq (P : FluidPar) (F : Flow) (t y : ℝ) :
    F.rm P t y = F.u t y - rootPart P (F.p t y) := rfl

lemma chat_invariants (P : FluidPar) (F : Flow) {t y : ℝ} (hp : 0 < F.p t y) :
    P.chat (F.rp P t y - F.rm P t y) = P.sound (F.p t y) := by
  rw [← chat_root P hp, rp_eq, rm_eq]
  congr 1
  ring

lemma rpow_field_smooth {v : MeetField} {t y : ℝ}
    (hv : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry v) (t, y))
    (hp : 0 < v t y) (q : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun s x => v s x ^ q)) (t, y) :=
  ContDiffAt.rpow_const_of_ne (f := Function.uncurry v) hv hp.ne'

section fields

variable {P : FluidPar} {F : Flow} {I : Set ℝ}

lemma root_smooth (h : F.Solves P I) :
    MeetSmooth I (fun t y => rootPart P (F.p t y)) := by
  intro t ht y
  exact contDiffAt_const.mul ((rpow_field_smooth
    ((meet_pressure_smooth h).1 t ht y) (h.p_pos t ht y) _).sub contDiffAt_const)

lemma rp_smooth (h : F.Solves P I) : MeetSmooth I (F.rp P) :=
  (h.tame_u.meet_smooth h.isOpen).add (root_smooth h)

lemma rm_smooth (h : F.Solves P I) : MeetSmooth I (F.rm P) :=
  (h.tame_u.meet_smooth h.isOpen).sub (root_smooth h)

/-- The factor of the entropy flux in the equations of the invariants. -/
noncomputable def fluxFactor (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => (P.γ - 1) * F.p t y / P.sound (F.p t y)

lemma fluxFactor_smooth (h : F.Solves P I) : MeetSmooth I (fluxFactor P F) := by
  intro t ht y
  have hp := (meet_pressure_smooth h).1 t ht y
  exact (contDiffAt_const.mul hp).div
    (contDiffAt_const.mul (rpow_field_smooth hp (h.p_pos t ht y) _))
    (sound_pos P (h.p_pos t ht y)).ne'

lemma ju_smooth (h : F.Solves P I) : MeetSmooth I (meetJu P F) :=
  (((h.tame_u.meet_smooth h.isOpen).space h.isOpen).scale P.μ₁).add
    (h.tame_Ru.meet_smooth h.isOpen)

lemma jcorr_smooth (h : F.Solves P I) :
    MeetSmooth I (fun t y => fluxFactor P F t y * meetEntropyFlux P F t y) :=
  fun t ht y => (fluxFactor_smooth h t ht y).mul (meet_entropy_flux_smooth h t ht y)

lemma jp_smooth (h : F.Solves P I) : MeetSmooth I (meetJp P F) :=
  (ju_smooth h).add (jcorr_smooth h)

lemma jm_smooth (h : F.Solves P I) : MeetSmooth I (meetJm P F) :=
  (ju_smooth h).sub (jcorr_smooth h)

/-- The equation of the pressure. -/
lemma pressure_equation (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt F.p t y = -(P.sound (F.p t y) ^ 2 * Real.exp (-(F.S t y / P.cp)) * dy F.u t y) +
      (P.γ - 1) * F.p t y * dt F.S t y := by
  have hγ₀ := gamma_pos P
  have hγ₁ : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hp := h.p_pos t ht y
  have hpt : HasDerivAt (fun s => F.p s y) (dt F.p t y) t :=
    ((meet_pressure_smooth h).1.diff_t ht y).hasDerivAt
  have hSt : HasDerivAt (fun s => F.S s y) (dt F.S t y) t :=
    ((h.tame_S.meet_smooth h.isOpen).diff_t ht y).hasDerivAt
  have hτ := (hpt.rpow_const (p := -(1 / P.γ)) (Or.inl hp.ne')).mul
    (hSt.div_const P.cp).exp
  have he : dt (F.τ P) t y = _ := hτ.deriv
  rw [h.eq_τ t ht y] at he
  have hs := sound_sq P hp
  have hw : 0 < F.p t y ^ (-(1 / P.γ)) := Real.rpow_pos_of_pos hp _
  have hE : Real.exp (-(F.S t y / P.cp)) * Real.exp (F.S t y / P.cp) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.rpow_sub_one hp.ne'] at he
  rw [he]
  have hcp : dt F.S t y / P.cp = dt F.S t y * (P.γ - 1) / P.γ := by
    unfold FluidPar.cp
    field_simp
  rw [hcp]
  set w := F.p t y ^ (-(1 / P.γ))
  set E := Real.exp (F.S t y / P.cp)
  set E' := Real.exp (-(F.S t y / P.cp))
  set c := P.sound (F.p t y)
  have hsplit : c ^ 2 * E' * (dt F.p t y * -(1 / P.γ) * (w / F.p t y) * E +
      w * (E * (dt F.S t y * (P.γ - 1) / P.γ))) =
      (c ^ 2 * w) * (E' * E) * (dt F.p t y * -(1 / P.γ) / F.p t y +
        dt F.S t y * (P.γ - 1) / P.γ) := by
    ring
  rw [hsplit, hs, hE]
  field_simp
  ring

/-- The part of the equations of the invariants that is quadratic. -/
noncomputable def waveRest (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => P.sound (F.p t y) * (1 - Real.exp (-(F.S t y / P.cp))) * dy F.u t y +
    fluxFactor P F t y * F.src t y -
    (P.γ - 1) * (1 - (P.γ + 1) / (2 * P.γ)) * (dy F.p t y / P.sound (F.p t y)) *
      meetEntropyFlux P F t y

lemma invariant_time (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (F.rp P) t y = dt F.u t y + dt F.p t y / P.sound (F.p t y) ∧
    dt (F.rm P) t y = dt F.u t y - dt F.p t y / P.sound (F.p t y) := by
  have hp := h.p_pos t ht y
  have hpt : HasDerivAt (fun s => F.p s y) (dt F.p t y) t :=
    ((meet_pressure_smooth h).1.diff_t ht y).hasDerivAt
  have hut : HasDerivAt (fun s => F.u s y) (dt F.u t y) t :=
    ((h.tame_u.meet_smooth h.isOpen).diff_t ht y).hasDerivAt
  have hr : HasDerivAt (fun s => rootPart P (F.p s y))
      (1 / P.sound (F.p t y) * dt F.p t y) t := by
    have hr₀ : HasDerivAt (rootPart P) (1 / P.sound (F.p t y))
        ((fun s => F.p s y) t) := rootPart_deriv P hp
    have hr₁ := hr₀.comp t hpt
    exact hr₁
  have h₁ : dt (F.rp P) t y = _ := (hut.add hr).deriv
  have h₂ : dt (F.rm P) t y = _ := (hut.sub hr).deriv
  rw [h₁, h₂]
  constructor <;> ring

lemma invariant_space (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dy (F.rp P) t y = dy F.u t y + dy F.p t y / P.sound (F.p t y) ∧
    dy (F.rm P) t y = dy F.u t y - dy F.p t y / P.sound (F.p t y) := by
  have hp := h.p_pos t ht y
  have hpy : HasDerivAt (F.p t) (dy F.p t y) y :=
    ((meet_pressure_smooth h).1.diff_y ht y).hasDerivAt
  have huy : HasDerivAt (F.u t) (dy F.u t y) y :=
    ((h.tame_u.meet_smooth h.isOpen).diff_y ht y).hasDerivAt
  have hr : HasDerivAt (fun x => rootPart P (F.p t x))
      (1 / P.sound (F.p t y) * dy F.p t y) y :=
    (rootPart_deriv P hp).comp y hpy
  have h₁ : dy (F.rp P) t y = _ := (huy.add hr).deriv
  have h₂ : dy (F.rm P) t y = _ := (huy.sub hr).deriv
  rw [h₁, h₂]
  constructor <;> ring

lemma fluxFactor_space (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dy (fluxFactor P F) t y = (P.γ - 1) * (1 - (P.γ + 1) / (2 * P.γ)) *
      (dy F.p t y / P.sound (F.p t y)) := by
  have hp := h.p_pos t ht y
  have hc := sound_pos P hp
  have hpy : HasDerivAt (F.p t) (dy F.p t y) y :=
    ((meet_pressure_smooth h).1.diff_y ht y).hasDerivAt
  have hs : HasDerivAt (fun x => P.sound (F.p t x))
      ((P.γ + 1) / (2 * P.γ) * (P.sound (F.p t y) / F.p t y) * dy F.p t y) y :=
    (sound_deriv P hp).comp y hpy
  have hg : dy (fluxFactor P F) t y = _ :=
    ((hpy.const_mul (P.γ - 1)).div hs hc.ne').deriv
  rw [hg]
  generalize (P.γ + 1) / (2 * P.γ) = q
  field_simp

lemma flux_space (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dy (meetJp P F) t y = dy (meetJu P F) t y +
      (dy (fluxFactor P F) t y * meetEntropyFlux P F t y +
        fluxFactor P F t y * dy (meetEntropyFlux P F) t y) ∧
    dy (meetJm P F) t y = dy (meetJu P F) t y -
      (dy (fluxFactor P F) t y * meetEntropyFlux P F t y +
        fluxFactor P F t y * dy (meetEntropyFlux P F) t y) := by
  have hj : HasDerivAt (meetJu P F t) (dy (meetJu P F) t y) y :=
    ((ju_smooth h).diff_y ht y).hasDerivAt
  have hg : HasDerivAt (fluxFactor P F t) (dy (fluxFactor P F) t y) y :=
    ((fluxFactor_smooth h).diff_y ht y).hasDerivAt
  have hs : HasDerivAt (meetEntropyFlux P F t) (dy (meetEntropyFlux P F) t y) y :=
    ((meet_entropy_flux_smooth h).diff_y ht y).hasDerivAt
  exact ⟨(hj.add (hg.mul hs)).deriv, (hj.sub (hg.mul hs)).deriv⟩

/-- The equations of the two invariants. -/
lemma invariant_equations (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (F.rp P) t y + (P.sound (F.p t y) * dy (F.rp P) t y -
      dy (meetJp P F) t y) = waveRest P F t y ∧
    dt (F.rm P) t y - (P.sound (F.p t y) * dy (F.rm P) t y +
      dy (meetJm P F) t y) = -waveRest P F t y := by
  have hp := h.p_pos t ht y
  have hc := sound_pos P hp
  obtain ⟨t₁, t₂⟩ := invariant_time h ht y
  obtain ⟨y₁, y₂⟩ := invariant_space h ht y
  obtain ⟨j₁, j₂⟩ := flux_space h ht y
  have hg := fluxFactor_space h ht y
  have hP := pressure_equation h ht y
  have hu : dt F.u t y + dy F.p t y = dy (meetJu P F) t y := h.eq_u t ht y
  have hS : dt F.S t y = dy (meetEntropyFlux P F) t y + F.src t y := h.eq_S t ht y
  have hu' : dt F.u t y = dy (meetJu P F) t y - dy F.p t y := by
    linarith only [hu]
  rw [t₁, t₂, y₁, y₂, j₁, j₂, hg, hP, hS, hu']
  unfold waveRest fluxFactor
  generalize (P.γ + 1) / (2 * P.γ) = q
  constructor <;>
  · field_simp
    ring

end fields

end AcousticAux

end MeetWork

end DiffusionWaves
