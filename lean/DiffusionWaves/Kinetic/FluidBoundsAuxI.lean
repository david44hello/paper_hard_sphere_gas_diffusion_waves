-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxS

public import DiffusionWaves.Kinetic.FluidBoundsAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# The fluid of a gas satisfies the equations
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The fluid as a function of the moments -/

/-- The density, the velocity, the temperature and the fluxes as functions of nine moments. -/
noncomputable def rhx (m : Fin 9 → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := 1 + m 0 t x

noncomputable def ux (m : Fin 9 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun t x => (rhx m t x)⁻¹ * m 1 t x, fun t x => (rhx m t x)⁻¹ * m 2 t x, fun t x => (rhx m t x)⁻¹ * m 3 t x]

noncomputable def thx (m : Fin 9 → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := 1 / 3 * ((rhx m t x)⁻¹ * (3 + m 4 t x) - nU (ux m) t x)

noncomputable def Phx (m : Fin 9 → ℝ → ℝ → ℝ) : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun t x => rhx m t x * (ux m 0 t x * ux m 0 t x) - 1 / 3 * (rhx m t x * nU (ux m) t x) - m 5 t x,
    fun t x => rhx m t x * (ux m 0 t x * ux m 1 t x) - m 6 t x, fun t x => rhx m t x * (ux m 0 t x * ux m 2 t x) - m 7 t x,
    fun t x => (ux m 0 t x * m 5 t x + (ux m 1 t x * m 6 t x + ux m 2 t x * m 7 t x)) + 5 / 6 * ((3 + m 4 t x) * ux m 0 t x) -
      5 / 2 * (rhx m t x * ux m 0 t x) - rhx m t x * nU (ux m) t x * ux m 0 t x - m 8 t x]

/-- Two functions that agree almost everywhere have the same fluid. -/
lemma state_congr {F G : Vec3 → ℝ} (h : F =ᵐ[volume] G) : dens F = dens G ∧ meanV F = meanV G ∧ tempV F = tempV G ∧
    (∀ i, fluxPhi F i = fluxPhi G i) ∧ fluxHeat F = fluxHeat G := by
  have h1 : dens F = dens G := integral_congr_ae h
  have h2 : meanV F = meanV G := by
    unfold meanV
    rw [h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h] with v hv
    rw [hv]
  have h3 : tempV F = tempV G := by
    unfold tempV
    rw [h1, h2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h] with v hv
    rw [hv]
  have h4 : locMax F = locMax G := by unfold locMax; rw [h1, h2, h3]
  refine ⟨h1, h2, h3, fun i => ?_, ?_⟩
  · unfold fluxPhi
    rw [h2, h4]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h] with v hv
    simp only [hv]
  · unfold fluxHeat
    rw [h2, h3, h4]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h] with v hv
    simp only [hv]

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma Gs.mm_le (h : Gs p ε a b f f₀) (k : Fin 9) (t x : ℝ) : |mm a b f k t x| ≤ cq p * ε := by
  rw [← h.DM_mom t x k]
  exact mF_le (h.DM_pbd t x) h.hp k

/-- The fluid of a function with known moments. -/
lemma state_mom {K δ : ℝ} {F : Vec3 → ℝ} (hF : PBd p K F) (hp : 6 < p) (hδ : δ ≤ 1 / 50) (m : Fin 9 → ℝ → ℝ → ℝ) (t x : ℝ)
    (hm : ∀ j, mF F j = ![1, 0, 0, 0, 3, 0, 0, 0, 0] j + m j t x) (hb : ∀ j, |m j t x| ≤ δ) :
    dens F = rhx m t x ∧ (∀ i, meanV F i = ux m i t x) ∧ tempV F = thx m t x ∧ fluxPhi F 0 = Phx m 0 t x ∧ fluxPhi F 1 = Phx m 1 t x ∧
      fluxPhi F 2 = Phx m 2 t x ∧ fluxHeat F = Phx m 3 t x ∧ 1 / 2 ≤ rhx m t x ∧ rhx m t x ≤ 2 ∧ 1 / 2 ≤ thx m t x := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := par_general hF hp (by linarith : δ ≤ 1 / 10) (by rw [hm]; simpa using hb 0)
    (by rw [hm]; simpa using hb 1) (by rw [hm]; simpa using hb 2) (by rw [hm]; simpa using hb 3) (by rw [hm]; simpa using hb 4)
  have hd : 0 < dens F := by linarith
  have ht : 0 < tempV F := by linarith
  have e0 : dens F = rhx m t x := by rw [← mF_dens, hm]; simp [rhx]
  obtain ⟨v1, v2, v3⟩ := mF_vel hF hp hd.ne'
  have hr : rhx m t x ≠ 0 := by rw [← e0]; exact hd.ne'
  have u0 : meanV F 0 = ux m 0 t x := by
    have := hm 1; rw [v1, e0] at this; simp at this; simp only [ux, Matrix.cons_val_zero]; field_simp; linarith
  have u1 : meanV F 1 = ux m 1 t x := by
    have := hm 2; rw [v2, e0] at this; simp at this; simp only [ux, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; linarith
  have u2 : meanV F 2 = ux m 2 t x := by
    have := hm 3; rw [v3, e0] at this; simp at this; simp only [ux, Matrix.cons_val]; field_simp; linarith
  have m4 : mF F 4 = 3 + m 4 t x := by rw [hm]; simp
  have m5 : mF F 5 = m 5 t x := by rw [hm]; simp
  have m6 : mF F 6 = m 6 t x := by rw [hm]; simp
  have m7 : mF F 7 = m 7 t x := by rw [hm]; simp
  have m8 : mF F 8 = m 8 t x := by rw [hm]; simp
  have hN : nU (ux m) t x = ux m 0 t x * ux m 0 t x + (ux m 1 t x * ux m 1 t x + ux m 2 t x * ux m 2 t x) := rfl
  have eθ : tempV F = thx m t x := by
    have := mF_temp hF hp hd.ne'
    rw [m4, e0, u0, u1, u2] at this
    unfold thx
    rw [hN]
    field_simp
    linear_combination this
  obtain ⟨f0, f1, f2⟩ := flux_mom hF hp hd ht
  have f3 := flux_heat hF hp hd ht
  rw [m5, e0, u0, u1, u2] at f0
  rw [m6, e0, u0, u1] at f1
  rw [m7, e0, u0, u2] at f2
  rw [m4, m5, m6, m7, m8, e0, u0, u1, u2] at f3
  refine ⟨e0, fun i => by fin_cases i <;> assumption, eθ, ?_, ?_, ?_, ?_, by rw [← e0]; exact p5, by rw [← e0]; exact p6, by rw [← eθ]; exact p7⟩
  · rw [f0]; simp only [Phx, Matrix.cons_val_zero, hN]; ring
  · rw [f1]; simp only [Phx, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · rw [f2]; simp only [Phx, Matrix.cons_val]; ring
  · rw [f3]; simp only [Phx, Matrix.cons_val, hN]; ring

/-- The fluid of the mean of a gas. -/
lemma Gs.state (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (x : ℝ) :
    dens (fun v => moll f t (x, v)) = rhx (mm a b f) t x ∧ (∀ i, meanV (fun v => moll f t (x, v)) i = ux (mm a b f) i t x) ∧
      tempV (fun v => moll f t (x, v)) = thx (mm a b f) t x ∧ fluxPhi (fun v => moll f t (x, v)) 0 = Phx (mm a b f) 0 t x ∧
      fluxPhi (fun v => moll f t (x, v)) 1 = Phx (mm a b f) 1 t x ∧ fluxPhi (fun v => moll f t (x, v)) 2 = Phx (mm a b f) 2 t x ∧
      fluxHeat (fun v => moll f t (x, v)) = Phx (mm a b f) 3 t x ∧ massFlux (fun v => moll f t (x, v)) = mm a b f 1 t x := by
  obtain ⟨Ks, hKs⟩ := std_pbd' (p := p) (by linarith [h.hp])
  have hF := hKs.add (h.DM_pbd t x)
  have hm : ∀ j, mF (fun v => stdGas v + DM a b f t x v) j = ![1, 0, 0, 0, 3, 0, 0, 0, 0] j + mm a b f j t x := by
    intro j
    rw [← std_mom, ← h.DM_mom t x j]
    unfold mF
    rw [← integral_add (mF_int hKs h.hp j) (mF_int (h.DM_pbd t x) h.hp j)]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := state_mom hF h.hp hε (mm a b f) t x hm fun j => h.mm_le j t x
  have hc := h.moll_eq t x ht
  obtain ⟨c1, c2, c3, c4, c5⟩ := state_congr hc
  refine ⟨c1.trans s1, fun i => by rw [c2]; exact s2 i, c3.trans s3, (c4 0).trans s4, (c4 1).trans s5, (c4 2).trans s6, c5.trans s7, ?_⟩
  have e1 : massFlux (fun v => moll f t (x, v)) = mF (fun v => stdGas v + DM a b f t x v) 1 := by
    refine integral_congr_ae ?_
    filter_upwards [hc] with v hv
    rw [hv, (phi_vals v).2.1]
    ring
  rw [e1, hm]
  simp

lemma Gs.rlo (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) (t x : ℝ) : 1 / 2 ≤ rhx (mm a b f) t x ∧ rhx (mm a b f) t x ≤ 2 ∧
    1 / 2 ≤ thx (mm a b f) t x := by
  obtain ⟨Ks, hKs⟩ := std_pbd' (p := p) (by linarith [h.hp])
  have hF := hKs.add (h.DM_pbd t x)
  have hm : ∀ j, mF (fun v => stdGas v + DM a b f t x v) j = ![1, 0, 0, 0, 3, 0, 0, 0, 0] j + mm a b f j t x := by
    intro j
    rw [← std_mom, ← h.DM_mom t x j]
    unfold mF
    rw [← integral_add (mF_int hKs h.hp j) (mF_int (h.DM_pbd t x) h.hp j)]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  exact (state_mom hF h.hp hε (mm a b f) t x hm fun j => h.mm_le j t x).2.2.2.2.2.2.2

/-! ### The conservation laws for the fluid -/

section Fluid

variable (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) (h2 : ∀ k, (∫⁻ r, ∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) < ⊤)
  {J : Set ℝ} (hJ : IsOpen J) (hJa : J ⊆ Ico (a + 1) b)

include h hε h2 hJ hJa

lemma Gs.fs : FS J (rhx (mm a b f)) (thx (mm a b f)) (ux (mm a b f)) (Phx (mm a b f)) := by
  set m := mm a b f with hm
  have lm : ∀ k n, LC J n (m k) := fun k n => (mol_LC (h.qm_av k) (h2 k) n ts_chi ts_chi).mono (subset_univ _)
  have lo : ∀ t ∈ J, ∀ x, 1 / 2 ≤ rhx m t x := fun t _ x => (h.rlo hε t x).1
  have bρ : ∀ n, BC J n (rhx m) := fun n => (BC.const 1).add hJ (lm 0 n).toBC
  have bi : ∀ n, BC J n fun t x => (rhx m t x)⁻¹ := fun n => (bρ n).inv hJ (by norm_num) lo
  have lu : ∀ i n, LC J n (ux m i) := by
    intro i n
    fin_cases i
    · exact LC.mul hJ (bi n) (lm 1 n)
    · exact LC.mul hJ (bi n) (lm 2 n)
    · exact LC.mul hJ (bi n) (lm 3 n)
  have lN : ∀ n, LC J n (nU (ux m)) := fun n => (LC.mul hJ (lu 0 n).toBC (lu 0 n)).add hJ
    ((LC.mul hJ (lu 1 n).toBC (lu 1 n)).add hJ (LC.mul hJ (lu 2 n).toBC (lu 2 n)))
  have hne : ∀ t ∈ J, ∀ x, rhx m t x ≠ 0 := fun t ht x => by linarith [lo t ht x]
  have lρN := fun n => LC.mul hJ (bρ n) (lN n)
  have b3 : ∀ n, BC J n fun t x => 3 + m 4 t x := fun n => (BC.const 3).add hJ (lm 4 n).toBC
  have mρ : ∀ i : Fin 3, ∀ t ∈ J, ∀ x, rhx m t x * ux m i t x = ![m 1, m 2, m 3] i t x := by
    intro i t ht x
    have := hne t ht x
    fin_cases i
    · change rhx m t x * ((rhx m t x)⁻¹ * m 1 t x) = m 1 t x; field_simp
    · change rhx m t x * ((rhx m t x)⁻¹ * m 2 t x) = m 2 t x; field_simp
    · change rhx m t x * ((rhx m t x)⁻¹ * m 3 t x) = m 3 t x; field_simp
  have m1ρ := mρ 0
  have m2ρ := mρ 1
  have m3ρ := mρ 2
  have hN : ∀ t x, nU (ux m) t x = ux m 0 t x * ux m 0 t x + (ux m 1 t x * ux m 1 t x + ux m 2 t x * ux m 2 t x) := fun t x => rfl
  have ρθ : ∀ t ∈ J, ∀ x, 3 * (rhx m t x * thx m t x) = 3 + m 4 t x - rhx m t x * nU (ux m) t x := by
    intro t ht x
    have := hne t ht x
    unfold thx
    field_simp
  have cons := fun t (ht : t ∈ J) x => h.cons (hJa ht) x
  have s := fun k => (lm k 0).1
  refine
    { isOpen := hJ
      lρ := fun n => (lm 0 n).congr hJ fun t _ x => by simp [rhx]
      lθ := fun n => ?_
      lu := lu
      lΦ := fun i n => ?_
      ρlo := lo
      ρhi := fun t _ x => (h.rlo hε t x).2.1
      θlo := fun t _ x => (h.rlo hε t x).2.2
      mass := fun t ht x => ?_
      mom0 := fun t ht x => ?_
      mom1 := fun t ht x => ?_
      mom2 := fun t ht x => ?_
      ener := fun t ht x => ?_ }
  · refine (((LC.mul hJ (bi n) ((lm 4 n).sub hJ ((lm 0 n).smul hJ 3))).sub hJ (lN n)).smul hJ (1 / 3)).congr hJ fun t ht x => ?_
    have := hne t ht x
    unfold thx
    have e : rhx m t x = 1 + m 0 t x := rfl
    have e2 : m 0 t x = rhx m t x - 1 := by rw [e]; ring
    rw [e2]
    field_simp
    ring
  · fin_cases i
    · exact ((LC.mul hJ (bρ n) (LC.mul hJ (lu 0 n).toBC (lu 0 n))).sub hJ ((lρN n).smul hJ (1 / 3))).sub hJ (lm 5 n)
    · exact (LC.mul hJ (bρ n) (LC.mul hJ (lu 0 n).toBC (lu 1 n))).sub hJ (lm 6 n)
    · exact (LC.mul hJ (bρ n) (LC.mul hJ (lu 0 n).toBC (lu 2 n))).sub hJ (lm 7 n)
    · exact (((((LC.mul hJ (lu 0 n).toBC (lm 5 n)).add hJ ((LC.mul hJ (lu 1 n).toBC (lm 6 n)).add hJ (LC.mul hJ (lu 2 n).toBC (lm 7 n)))).add hJ
        ((LC.mul hJ (b3 n) (lu 0 n)).smul hJ (5 / 6))).sub hJ ((LC.mul hJ (bρ n) (lu 0 n)).smul hJ (5 / 2))).sub hJ
        (LC.mul hJ (lρN n).toBC (lu 0 n))).sub hJ (lm 8 n)
  · have e1 : dt (rhx m) t x = dt (m 0) t x := by unfold dt rhx; rw [deriv_const_add]
    rw [e1, dy_congr m1ρ t ht]
    exact (cons t ht x).1
  · have e : ∀ t ∈ J, ∀ x, rhx m t x * ux m 0 t x * ux m 0 t x + (rhx m t x * thx m t x - Phx m 0 t x) = 1 + (m 5 t x + 1 / 3 * m 4 t x) := by
      intro t ht x
      have h1 := ρθ t ht x
      have h2 : Phx m 0 t x = rhx m t x * (ux m 0 t x * ux m 0 t x) - 1 / 3 * (rhx m t x * nU (ux m) t x) - m 5 t x := rfl
      rw [h2]
      linear_combination 1 / 3 * h1
    have e3 : dy (fun t x => 1 + (m 5 t x + 1 / 3 * m 4 t x)) t x = dy (m 5) t x + 1 / 3 * dy (m 4) t x := by
      have := (((s 5).hasDy hJ ht x).1.add (((s 4).hasDy hJ ht x).1.const_mul (1 / 3))).const_add 1
      exact this.deriv
    rw [dt_congr hJ m1ρ t ht, dy_congr e t ht, e3]
    exact (cons t ht x).2.1
  · have e : ∀ t ∈ J, ∀ x, rhx m t x * ux m 0 t x * ux m 1 t x - Phx m 1 t x = m 6 t x := by
      intro t ht x
      have h2 : Phx m 1 t x = rhx m t x * (ux m 0 t x * ux m 1 t x) - m 6 t x := rfl
      rw [h2]; ring
    rw [dt_congr hJ m2ρ t ht, dy_congr e t ht]
    exact (cons t ht x).2.2.1
  · have e : ∀ t ∈ J, ∀ x, rhx m t x * ux m 0 t x * ux m 2 t x - Phx m 2 t x = m 7 t x := by
      intro t ht x
      have h2 : Phx m 2 t x = rhx m t x * (ux m 0 t x * ux m 2 t x) - m 7 t x := rfl
      rw [h2]; ring
    rw [dt_congr hJ m3ρ t ht, dy_congr e t ht]
    exact (cons t ht x).2.2.2.1
  · have e1 : ∀ t ∈ J, ∀ x, 3 * (rhx m t x * thx m t x) + rhx m t x * nU (ux m) t x = 3 + m 4 t x := fun t ht x => by
      linear_combination ρθ t ht x
    have e2 : ∀ t ∈ J, ∀ x, ux m 0 t x * (5 * (rhx m t x * thx m t x) + rhx m t x * nU (ux m) t x) -
        2 * (ux m 0 t x * Phx m 0 t x + (ux m 1 t x * Phx m 1 t x + ux m 2 t x * Phx m 2 t x)) - 2 * Phx m 3 t x = 2 * m 8 t x + 5 * m 1 t x := by
      intro t ht x
      have p0 : Phx m 0 t x = rhx m t x * (ux m 0 t x * ux m 0 t x) - 1 / 3 * (rhx m t x * nU (ux m) t x) - m 5 t x := rfl
      have p1 : Phx m 1 t x = rhx m t x * (ux m 0 t x * ux m 1 t x) - m 6 t x := rfl
      have p2 : Phx m 2 t x = rhx m t x * (ux m 0 t x * ux m 2 t x) - m 7 t x := rfl
      have p3 : Phx m 3 t x = (ux m 0 t x * m 5 t x + (ux m 1 t x * m 6 t x + ux m 2 t x * m 7 t x)) + 5 / 6 * ((3 + m 4 t x) * ux m 0 t x) -
        5 / 2 * (rhx m t x * ux m 0 t x) - rhx m t x * nU (ux m) t x * ux m 0 t x - m 8 t x := rfl
      have h1 := ρθ t ht x
      have h3 : rhx m t x * ux m 0 t x = m 1 t x := m1ρ t ht x
      rw [p0, p1, p2, p3]
      rw [hN] at h1 ⊢
      linear_combination 5 / 3 * ux m 0 t x * h1 + 5 * h3
    have e3 : dt (fun t x => 3 + m 4 t x) t x = dt (m 4) t x := by unfold dt; rw [deriv_const_add]
    have e4 : dy (fun t x => 2 * m 8 t x + 5 * m 1 t x) t x = 2 * dy (m 8) t x + 5 * dy (m 1) t x :=
      ((((s 8).hasDy hJ ht x).1.const_mul 2).add (((s 1).hasDy hJ ht x).1.const_mul 5)).deriv
    rw [dt_congr hJ e1 t ht, dy_congr e2 t ht, e3, e4]
    exact (cons t ht x).2.2.2.2

end Fluid

end DiffusionWaves.FB
