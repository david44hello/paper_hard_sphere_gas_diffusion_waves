-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# The nonlinear part of the fluxes

The fluxes are linear functions of the last four moments plus functions of the first five moments that vanish quadratically.
-/

namespace DiffusionWaves.FB

open Set Filter

/-- The nonlinear part of the fluxes. -/
noncomputable def Nq (c : Fin 9 → ℝ) : Fin 4 → ℝ :=
  ![(1 + c 0)⁻¹ * (c 1 * c 1) - 1 / 3 * ((1 + c 0)⁻¹ * (c 1 * c 1 + (c 2 * c 2 + c 3 * c 3))), (1 + c 0)⁻¹ * (c 1 * c 2), (1 + c 0)⁻¹ * (c 1 * c 3),
    (1 + c 0)⁻¹ * (c 1 * (5 / 6 * c 4 - 5 / 2 * c 0)) -
      1 / 3 * ((1 + c 0)⁻¹ * ((1 + c 0)⁻¹ * (c 1 * (c 1 * c 1 + (c 2 * c 2 + c 3 * c 3)))))]

/-- The fluxes in terms of `Nq`. -/
lemma Phx_Nq (m : Fin 9 → ℝ → ℝ → ℝ) {t x : ℝ} (h : 1 + m 0 t x ≠ 0) :
    Phx m 0 t x = Nq (fun k => m k t x) 0 - m 5 t x ∧ Phx m 1 t x = Nq (fun k => m k t x) 1 - m 6 t x ∧
    Phx m 2 t x = Nq (fun k => m k t x) 2 - m 7 t x ∧ Phx m 3 t x = Nq (fun k => m k t x) 3 - m 8 t x -
      (ux m 0 t x * Phx m 0 t x + (ux m 1 t x * Phx m 1 t x + ux m 2 t x * Phx m 2 t x)) := by
  have u0 : ux m 0 t x = (1 + m 0 t x)⁻¹ * m 1 t x := rfl
  have u1 : ux m 1 t x = (1 + m 0 t x)⁻¹ * m 2 t x := rfl
  have u2 : ux m 2 t x = (1 + m 0 t x)⁻¹ * m 3 t x := rfl
  have hN : nU (ux m) t x = ux m 0 t x * ux m 0 t x + (ux m 1 t x * ux m 1 t x + ux m 2 t x * ux m 2 t x) := rfl
  have hr : rhx m t x = 1 + m 0 t x := rfl
  have p0 : Phx m 0 t x = rhx m t x * (ux m 0 t x * ux m 0 t x) - 1 / 3 * (rhx m t x * nU (ux m) t x) - m 5 t x := rfl
  have p1 : Phx m 1 t x = rhx m t x * (ux m 0 t x * ux m 1 t x) - m 6 t x := rfl
  have p2 : Phx m 2 t x = rhx m t x * (ux m 0 t x * ux m 2 t x) - m 7 t x := rfl
  have p3 : Phx m 3 t x = (ux m 0 t x * m 5 t x + (ux m 1 t x * m 6 t x + ux m 2 t x * m 7 t x)) + 5 / 6 * ((3 + m 4 t x) * ux m 0 t x) -
    5 / 2 * (rhx m t x * ux m 0 t x) - rhx m t x * nU (ux m) t x * ux m 0 t x - m 8 t x := rfl
  have q0 : Nq (fun k => m k t x) 0 = (1 + m 0 t x)⁻¹ * (m 1 t x * m 1 t x) - 1 / 3 * ((1 + m 0 t x)⁻¹ * (m 1 t x * m 1 t x + (m 2 t x * m 2 t x + m 3 t x * m 3 t x))) := rfl
  have q1 : Nq (fun k => m k t x) 1 = (1 + m 0 t x)⁻¹ * (m 1 t x * m 2 t x) := rfl
  have q2 : Nq (fun k => m k t x) 2 = (1 + m 0 t x)⁻¹ * (m 1 t x * m 3 t x) := rfl
  have q3 : Nq (fun k => m k t x) 3 = (1 + m 0 t x)⁻¹ * (m 1 t x * (5 / 6 * m 4 t x - 5 / 2 * m 0 t x)) -
      1 / 3 * ((1 + m 0 t x)⁻¹ * ((1 + m 0 t x)⁻¹ * (m 1 t x * (m 1 t x * m 1 t x + (m 2 t x * m 2 t x + m 3 t x * m 3 t x))))) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p0, q0, hN, hr, u0, u1, u2]; field_simp
  · rw [p1, q1, hr, u0, u1]; field_simp
  · rw [p2, q2, hr, u0, u2]; field_simp
  · rw [p3, q3, p0, p1, p2, hN, hr, u0, u1, u2]; field_simp; ring

/-- The distance of the first five components. -/
noncomputable def d5 (c c' : Fin 9 → ℝ) : ℝ := |c 0 - c' 0| + |c 1 - c' 1| + |c 2 - c' 2| + |c 3 - c' 3| + |c 4 - c' 4|

lemma d5_nonneg (c c' : Fin 9 → ℝ) : 0 ≤ d5 c c' := by unfold d5; positivity

/-- `F` has the size `W` and the Lipschitz constant `L` for arguments of the size `η`. -/
def Lb (η W L : ℝ) (F : (Fin 9 → ℝ) → ℝ) : Prop := ∀ c c' : Fin 9 → ℝ, (∀ j : Fin 9, j ≤ 4 → |c j| ≤ η) → (∀ j : Fin 9, j ≤ 4 → |c' j| ≤ η) →
  |F c| ≤ W ∧ |F c - F c'| ≤ L * d5 c c'

lemma Lb.co {η : ℝ} (j : Fin 9) (hj : j ≤ 4) : Lb η η 1 fun c => c j := by
  intro c c' h _
  refine ⟨h j hj, ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
  rw [one_mul]
  unfold d5
  have h0 := abs_nonneg (c 0 - c' 0)
  have h1 := abs_nonneg (c 1 - c' 1)
  have h2 := abs_nonneg (c 2 - c' 2)
  have h3 := abs_nonneg (c 3 - c' 3)
  have h4 := abs_nonneg (c 4 - c' 4)
  rcases this with h | h | h | h | h <;> subst h <;> linarith

lemma Lb.mul {η W L W' L' : ℝ} {F G : (Fin 9 → ℝ) → ℝ} (hF : Lb η W L F) (hG : Lb η W' L' G) :
    Lb η (W * W') (L * W' + W * L') fun c => F c * G c := by
  intro c c' h h'
  obtain ⟨a1, a2⟩ := hF c c' h h'
  obtain ⟨b1, b2⟩ := hG c c' h h'
  obtain ⟨a3, -⟩ := hF c' c h' h
  refine ⟨by rw [abs_mul]; exact mul_le_mul a1 b1 (abs_nonneg _) ((abs_nonneg _).trans a1), ?_⟩
  have e : F c * G c - F c' * G c' = (F c - F c') * G c + F c' * (G c - G c') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul a2 b1 (abs_nonneg _) ((abs_nonneg _).trans a2)
  have h2 := mul_le_mul a3 b2 (abs_nonneg _) ((abs_nonneg _).trans a3)
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

lemma Lb.add {η W L W' L' : ℝ} {F G : (Fin 9 → ℝ) → ℝ} (hF : Lb η W L F) (hG : Lb η W' L' G) : Lb η (W + W') (L + L') fun c => F c + G c := by
  intro c c' h h'
  obtain ⟨a1, a2⟩ := hF c c' h h'
  obtain ⟨b1, b2⟩ := hG c c' h h'
  refine ⟨(abs_add_le _ _).trans (add_le_add a1 b1), ?_⟩
  have e : F c + G c - (F c' + G c') = (F c - F c') + (G c - G c') := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a2 b2)

lemma Lb.smul {η W L : ℝ} {F : (Fin 9 → ℝ) → ℝ} (hF : Lb η W L F) (k : ℝ) : Lb η (|k| * W) (|k| * L) fun c => k * F c := by
  intro c c' h h'
  obtain ⟨a1, a2⟩ := hF c c' h h'
  refine ⟨by rw [abs_mul]; gcongr, ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  gcongr

lemma Lb.mono {η W L W' L' : ℝ} {F G : (Fin 9 → ℝ) → ℝ} (hF : Lb η W L F) (e : ∀ c, G c = F c) (hW : W ≤ W') (hL : L ≤ L') : Lb η W' L' G := by
  intro c c' h h'
  obtain ⟨a1, a2⟩ := hF c c' h h'
  rw [e, e]
  exact ⟨a1.trans hW, a2.trans (mul_le_mul_of_nonneg_right hL (d5_nonneg _ _))⟩

lemma Lb.inv {η : ℝ} (hη : η ≤ 1 / 2) : Lb η 2 4 fun c => (1 + c 0)⁻¹ := by
  intro c c' h h'
  have h0 := abs_le.mp (h 0 (by decide))
  have h0' := abs_le.mp (h' 0 (by decide))
  have p : 1 / 2 ≤ 1 + c 0 := by linarith
  have p' : 1 / 2 ≤ 1 + c' 0 := by linarith
  have i : (1 + c 0)⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num) p
  have i' : (1 + c' 0)⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num) p'
  have q : 0 < 1 + c 0 := by linarith
  have q' : 0 < 1 + c' 0 := by linarith
  refine ⟨by rw [abs_of_pos (inv_pos.mpr q)]; exact i, ?_⟩
  have e : (1 + c 0)⁻¹ - (1 + c' 0)⁻¹ = (1 + c 0)⁻¹ * (1 + c' 0)⁻¹ * (c' 0 - c 0) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  have h1 : |c 0 - c' 0| ≤ d5 c c' := by have := (Lb.co (η := η) 0 (by decide) c c' h h').2; linarith
  have := inv_pos.mpr q
  have := inv_pos.mpr q'
  calc _ ≤ 2 * 2 * d5 c c' := by gcongr
    _ = _ := by ring

/-- The nonlinear part is Lipschitz with a small constant. -/
lemma Nq_lip {η : ℝ} (h0 : 0 ≤ η) (hη : η ≤ 1 / 50) (i : Fin 4) : Lb η (100 * η) (100 * η) fun c => Nq c i := by
  have r := Lb.inv (η := η) (by linarith)
  have c0 := Lb.co (η := η) 0 (by decide)
  have c1 := Lb.co (η := η) 1 (by decide)
  have c2 := Lb.co (η := η) 2 (by decide)
  have c3 := Lb.co (η := η) 3 (by decide)
  have c4 := Lb.co (η := η) 4 (by decide)
  have n := (c1.mul c1).add ((c2.mul c2).add (c3.mul c3))
  have a13 : |(-(1 / 3) : ℝ)| = 1 / 3 := by norm_num
  have e2 : η * η ≤ η := by nlinarith
  have e3 : 0 ≤ η * η := by positivity
  have e4 : η * (η * η) ≤ η := by nlinarith
  have e5 : 0 ≤ η * (η * η) := by positivity
  fin_cases i
  · refine ((r.mul (c1.mul c1)).add ((r.mul n).smul (-(1 / 3)))).mono (fun c => ?_) ?_ ?_
    · change (1 + c 0)⁻¹ * (c 1 * c 1) - 1 / 3 * ((1 + c 0)⁻¹ * (c 1 * c 1 + (c 2 * c 2 + c 3 * c 3))) = _; ring
    · rw [a13]; nlinarith
    · rw [a13]; nlinarith
  · refine (r.mul (c1.mul c2)).mono (fun c => rfl) ?_ ?_ <;> nlinarith
  · refine (r.mul (c1.mul c3)).mono (fun c => rfl) ?_ ?_ <;> nlinarith
  · have b := (c4.smul (5 / 6)).add (c0.smul (-(5 / 2)))
    have a56 : |(5 / 6 : ℝ)| = 5 / 6 := by norm_num
    have a52 : |(-(5 / 2) : ℝ)| = 5 / 2 := by norm_num
    rw [a56, a52] at b
    refine ((r.mul (c1.mul b)).add ((r.mul (r.mul (c1.mul n))).smul (-(1 / 3)))).mono (fun c => ?_) ?_ ?_
    · change (1 + c 0)⁻¹ * (c 1 * (5 / 6 * c 4 - 5 / 2 * c 0)) -
        1 / 3 * ((1 + c 0)⁻¹ * ((1 + c 0)⁻¹ * (c 1 * (c 1 * c 1 + (c 2 * c 2 + c 3 * c 3))))) = _
      ring
    · rw [a13]; nlinarith
    · rw [a13]; nlinarith

end DiffusionWaves.FB
