-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepInteractionAuxA

public import DiffusionWaves.Fluid.SteepInteractionAuxB

public import DiffusionWaves.Fluid.MeetRegularity

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

open SteepAcoustic

/-- The wave of the orientation `σ`, its quadratic entropy, and their fluxes. -/
noncomputable def steepProfiles (P : FluidPar) (F : Flow) (η ξ : ℝ → ℝ → ℝ)
    (σ : ℝ) : SteepProfiles where
  z := fun t y => steepZ P (F.p t y) (σ * F.u t y) (F.S t y)
  A := fun t y => steepA P (F.p t y) (F.S t y)
  e := acousticQ P F η σ
  f := fun t y => acousticQ P F ξ σ t y - Real.sqrt P.γ * acousticQ P F η σ t y
  J := fun t y => uFlux P F t y + σ * (Real.sqrt P.γ / P.cp) * heatFlux P F t y
  H := fun t y => σ * (coeffU P F η σ t y * uFlux P F t y +
    coeffS P F η σ t y * heatFlux P F t y)
  R := fun t y => (dt (acousticQ P F η σ) t y + dy (acousticV P F ξ σ) t y -
      coeffU P F η σ t y * dy (uFlux P F) t y -
      coeffS P F η σ t y * dt F.S t y) + coeffS P F η σ t y * F.src t y -
    dy (coeffU P F η σ) t y * uFlux P F t y -
    dy (coeffS P F η σ) t y * heatFlux P F t y
  src := fun t y => Real.sqrt P.γ / P.cp * F.src t y

lemma steep_flux_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    Regular (uFlux P F) t y ∧ Regular (heatFlux P F) t y := by
  obtain ⟨hp, hpy, _⟩ := pressure_regular h ht y
  obtain ⟨_, huy, _⟩ := tame_regular h.isOpen h.tame_u ht y
  obtain ⟨_, hSy, _⟩ := tame_regular h.isOpen h.tame_S ht y
  have hRu := (tame_regular h.isOpen h.tame_Ru ht y).1
  have hRS := (tame_regular h.isOpen h.tame_RS ht y).1
  exact ⟨((regular_const P.μ₁ t y).mul huy).add hRu,
    ((regular_const P.α t y).mul
      (hSy.add (hpy.div hp (h.p_pos t ht y).ne'))).add hRS⟩

lemma steep_tau_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    Regular (F.τ P) t y := by
  have hp := (pressure_regular h ht y).1
  have hS := (tame_regular h.isOpen h.tame_S ht y).1
  have h₁ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => F.p q.1 q.2 ^ (-(1 / P.γ))) (t, y) :=
    ContDiffAt.rpow_const_of_ne hp (h.p_pos t ht y).ne'
  have h₂ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => Real.exp (F.S q.1 q.2 / P.cp)) (t, y) :=
    (ContDiffAt.div_const hS P.cp).exp
  exact h₁.mul h₂

lemma steep_fields_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) (η ξ : ℝ → ℝ → ℝ) (σ : ℝ) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    let p := steepProfiles P F η ξ σ
    Regular p.z t y ∧ Regular p.A t y ∧ Regular p.J t y ∧ Regular p.src t y ∧
      Regular (p.zFlux P) t y := by
  intro p
  have hp := (pressure_regular h ht y).1
  have hu := (tame_regular h.isOpen h.tame_u ht y).1
  have hS := (tame_regular h.isOpen h.tame_S ht y).1
  have hs := (tame_regular h.isOpen h.tame_src ht y).1
  have hτ := steep_tau_regular h ht y
  obtain ⟨hju, hjs⟩ := steep_flux_regular h ht y
  have hS' : Regular (fun s x => F.S s x / P.cp) t y := ContDiffAt.div_const hS P.cp
  have hz : Regular p.z t y :=
    ((regular_const σ t y).mul hu).add ((regular_const (Real.sqrt P.γ) t y).mul
      (hS'.sub (hτ.sub (regular_const 1 t y))))
  have hA : Regular p.A t y :=
    ((hp.sub (regular_const 1 t y)).add ((regular_const P.γ t y).mul
      (hτ.sub (regular_const 1 t y)))).sub ((regular_const P.γ t y).mul hS')
  have hJ : Regular p.J t y :=
    hju.add ((regular_const (σ * (Real.sqrt P.γ / P.cp)) t y).mul hjs)
  exact ⟨hz, hA, hJ, (regular_const (Real.sqrt P.γ / P.cp) t y).mul hs,
    (((regular_const (Real.sqrt P.γ) t y).mul hz).add hA).sub hJ⟩

lemma steep_z_time {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) (η ξ : ℝ → ℝ → ℝ) (σ : ℝ) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (steepProfiles P F η ξ σ).z t y =
      σ * dt F.u t y + Real.sqrt P.γ * (dt F.S t y / P.cp - dy F.u t y) := by
  have hu := regular_time (tame_regular h.isOpen h.tame_u ht y).1
  have hS := regular_time (tame_regular h.isOpen h.tame_S ht y).1
  have hτ := regular_time (steep_tau_regular h ht y)
  rw [h.eq_τ t ht y] at hτ
  exact ((hu.const_mul σ).add
    (((hS.div_const P.cp).sub (hτ.sub_const 1)).const_mul (Real.sqrt P.γ))).deriv

lemma steep_z_equation {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) (η ξ : ℝ → ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (steepProfiles P F η ξ σ).z t y =
      -σ * dy ((steepProfiles P F η ξ σ).zFlux P) t y +
        (steepProfiles P F η ξ σ).src t y := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hc : Real.sqrt P.γ * Real.sqrt P.γ = P.γ := Real.mul_self_sqrt hγ.le
  have hu := regular_space (tame_regular h.isOpen h.tame_u ht y).1
  have hp := regular_space (pressure_regular h ht y).1
  obtain ⟨hju, hjs⟩ := steep_flux_regular h ht y
  have hq : (steepProfiles P F η ξ σ).zFlux P t = fun x =>
      Real.sqrt P.γ * σ * F.u t x + (F.p t x - 1) -
        (uFlux P F t x + σ * (Real.sqrt P.γ / P.cp) * heatFlux P F t x) := by
    funext x
    simp only [SteepProfiles.zFlux, steepProfiles, steepZ, steepA]
    linear_combination (F.S t x / P.cp -
      (F.p t x ^ (-(1 / P.γ)) * Real.exp (F.S t x / P.cp) - 1)) * hc
  have hd : dy ((steepProfiles P F η ξ σ).zFlux P) t y =
      Real.sqrt P.γ * σ * dy F.u t y + dy F.p t y -
        (dy (uFlux P F) t y + σ * (Real.sqrt P.γ / P.cp) * dy (heatFlux P F) t y) := by
    change deriv ((steepProfiles P F η ξ σ).zFlux P t) y = _
    rw [hq]
    exact (((hu.const_mul (Real.sqrt P.γ * σ)).add (hp.sub_const 1)).sub
      ((regular_space hju).add ((regular_space hjs).const_mul
        (σ * (Real.sqrt P.γ / P.cp))))).deriv
  have h₁ : dt F.u t y + dy F.p t y = dy (uFlux P F) t y := h.eq_u t ht y
  have h₂ : dt F.S t y = dy (heatFlux P F) t y + F.src t y := h.eq_S t ht y
  rw [steep_z_time h η ξ σ ht y, hd, h₂]
  simp only [steepProfiles]
  rcases hσ with rfl | rfl
  · linear_combination h₁
  · linear_combination -h₁

/-- The equation of the entropy, with the regularity of its flux. -/
lemma steep_e_equation {P : FluidPar} {F : Flow} {I : Set ℝ} {η ξ : ℝ → ℝ → ℝ}
    (h : F.Solves P I) {σ K : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ I) (y : ℝ)
    (ha : AcousticPoint P F η ξ σ K t y) :
    HasDerivAt ((steepProfiles P F η ξ σ).eFlux P t)
      (dy ((steepProfiles P F η ξ σ).eFlux P) t y) y ∧
    dt (steepProfiles P F η ξ σ).e t y =
      -σ * dy ((steepProfiles P F η ξ σ).eFlux P) t y +
        (steepProfiles P F η ξ σ).R t y := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hju, hjs⟩ := steep_flux_regular h ht y
  have hq : (steepProfiles P F η ξ σ).eFlux P t = fun x =>
      σ * acousticV P F ξ σ t x - σ * (coeffU P F η σ t x * uFlux P F t x +
        coeffS P F η σ t x * heatFlux P F t x) := by
    funext x
    simp only [SteepProfiles.eFlux, steepProfiles, acousticV]
    linear_combination (-(acousticQ P F ξ σ t x)) * hs
  have hd := ((regular_space ha.v).const_mul σ).sub
    ((((regular_space ha.x).mul (regular_space hju)).add
      ((regular_space ha.z).mul (regular_space hjs))).const_mul σ)
  have hd' : HasDerivAt ((steepProfiles P F η ξ σ).eFlux P t)
      (σ * dy (acousticV P F ξ σ) t y -
        σ * (dy (coeffU P F η σ) t y * uFlux P F t y +
          coeffU P F η σ t y * dy (uFlux P F) t y +
          (dy (coeffS P F η σ) t y * heatFlux P F t y +
          coeffS P F η σ t y * dy (heatFlux P F) t y))) y := by
    rw [hq]
    exact hd
  have he : dy ((steepProfiles P F η ξ σ).eFlux P) t y = _ := hd'.deriv
  refine ⟨by rw [he]; exact hd', ?_⟩
  have h₂ : dt F.S t y = dy (heatFlux P F) t y + F.src t y := h.eq_S t ht y
  rw [he]
  simp only [steepProfiles]
  rw [h₂]
  linear_combination (dy (acousticV P F ξ σ) t y -
        (dy (coeffU P F η σ) t y * uFlux P F t y +
          coeffU P F η σ t y * dy (uFlux P F) t y +
          (dy (coeffS P F η σ) t y * heatFlux P F t y +
          coeffS P F η σ t y * dy (heatFlux P F) t y))) * hs

end SteepWork

end DiffusionWaves
