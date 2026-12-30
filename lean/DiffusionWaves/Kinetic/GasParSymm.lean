-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.ViscosityDefs

public import DiffusionWaves.Kinetic.Defs

public import GasFollowsEuler.Steps.LinInverse

public import DiffusionWaves.Kinetic.GasParExists

public import DiffusionWaves.Kinetic.GasParUnique

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.LinInv (Gr coord_le)

open scoped ENNReal Topology

/-- The orthogonal map `(v₁, v₂, v₃) ↦ ((v₁ + v₂)/√2, (v₁ - v₂)/√2, v₃)`. -/
private noncomputable def turnL : Vec3 →ₗ[ℝ] Vec3 where
  toFun v := !₂[(v 0 + v 1) / Real.sqrt 2, (v 0 - v 1) / Real.sqrt 2, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

private lemma turnL_apply (v : Vec3) : turnL v 0 = (v 0 + v 1) / Real.sqrt 2 ∧ turnL v 1 = (v 0 - v 1) / Real.sqrt 2 ∧ turnL v 2 = v 2 :=
  ⟨rfl, rfl, rfl⟩

private lemma turnL_invol : Function.Involutive turnL := fun v => by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨a0, a1, a2⟩ := turnL_apply v
  obtain ⟨b0, b1, b2⟩ := turnL_apply (turnL v)
  ext i
  fin_cases i
  · change turnL (turnL v) 0 = v 0
    rw [b0, a0, a1, ← add_div, div_div, h2]; ring
  · change turnL (turnL v) 1 = v 1
    rw [b1, a0, a1, ← sub_div, div_div, h2]; ring
  · change turnL (turnL v) 2 = v 2
    rw [b2, a2]

private noncomputable def turn : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := LinearEquiv.ofInvolutive turnL turnL_invol
  norm_map' v := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    obtain ⟨a0, a1, a2⟩ := turnL_apply v
    have h : ‖turnL v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      rw [a0, a1, a2, div_pow, div_pow, h2]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

private lemma turn_apply (v : Vec3) : turn v 0 = (v 0 + v 1) / Real.sqrt 2 ∧ turn v 1 = (v 0 - v 1) / Real.sqrt 2 := ⟨rfl, rfl⟩

private noncomputable def swp (i j : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private lemma swp_apply (i j k : Fin 3) (v : Vec3) : swp i j v k = v (Equiv.swap i j k) := by
  simp [swp, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

private lemma swp_swp (i j : Fin 3) (v : Vec3) : swp i j (swp i j v) = v := by
  ext k; rw [swp_apply, swp_apply, Equiv.swap_apply_self]

/-- By the symmetry under rotations the same viscosity belongs to `ζ₁ = v₁² - |v|²/3`: if `𝓛_M χ₁ = ζ₁`, then `∫ M ζ₁ χ₁ = 4μ/3`. -/
theorem viscosity_symm (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {χ₁ : Vec3 → ℝ} (h₁ : IsLinSolution 3 zeta₁ χ₁) :
    ∫ v, stdGas v * zeta₁ v * χ₁ v = V.μ₁ := by
  obtain ⟨-, ⟨χ₂, h₂, e₂⟩, hs, -⟩ := hV
  have w₁ := weakSol_of h₁
  have w₂ := weakSol_of h₂
  obtain ⟨C, hC⟩ := w₁.gr
  have z1 : ∀ v, zeta₁ (swp 0 1 v) = v 1 ^ 2 - ‖v‖ ^ 2 / 3 := fun v => by
    unfold zeta₁; rw [swp_apply, LinearIsometryEquiv.norm_map]; simp
  have z2 : ∀ v, zeta₁ (swp 0 1 (swp 1 2 v)) = v 2 ^ 2 - ‖v‖ ^ 2 / 3 := fun v => by
    rw [z1, swp_apply, LinearIsometryEquiv.norm_map]; simp
  have z3 : ∀ v, zeta₁ (swp 1 2 v) = zeta₁ v := fun v => by
    unfold zeta₁; rw [swp_apply, LinearIsometryEquiv.norm_map, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have zt : ∀ v, zeta₂ (turn v) = 1 / 2 * (zeta₁ v - 1 * zeta₁ (swp 0 1 v)) := fun v => by
    rw [z1]; unfold zeta₂ zeta₁
    obtain ⟨a0, a1⟩ := turn_apply v
    rw [a0, a1, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; ring
  -- the solution for the second axis is the same one
  have hq : ∀ v, χ₁ (swp 1 2 v) = χ₁ v := by
    have h := w₁.iso (swp 1 2)
    simp only [z3] at h
    exact fun v => congrFun (h.unique H w₁) v
  have ht : ∀ v, χ₂ (turn v) = 1 / 2 * (χ₁ v - 1 * χ₁ (swp 0 1 v)) := by
    have h := w₂.iso turn
    simp only [zt] at h
    exact fun v => congrFun (h.unique H ((w₁.lin (w₁.iso (swp 0 1)) 1).scale (1 / 2))) v
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ v, stdGas v * zeta₁ v * χ₁ v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ v, stdGas v * zeta₁ (swp 0 1 v) * χ₁ v := ⟨_, rfl⟩
  have hgz : Gr 2 (4 / 3) zeta₁ := by
    refine ⟨by unfold zeta₁; fun_prop, fun v => ?_⟩
    have h1 := (coord_le v 0).trans (norm_le_ang v)
    have h2 := norm_le_ang v
    have h3 : ang v ^ (2 : ℝ) = ang v ^ 2 := Real.rpow_two _
    rw [h3]; unfold zeta₁
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    have h4 : v 0 ^ 2 ≤ ang v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h5 : ‖v‖ ^ 2 ≤ ang v ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  have hang : ∀ v, ang (swp 0 1 v) = ang v := fun v => by unfold ang; rw [LinearIsometryEquiv.norm_map]
  have hgz' : Gr 2 (4 / 3) fun v => zeta₁ (swp 0 1 v) :=
    ⟨hgz.meas.comp (swp 0 1).continuous.measurable, fun v => by rw [← hang]; exact hgz.bd _⟩
  have hC' : Gr 3 C fun v => χ₁ (swp 0 1 v) :=
    ⟨hC.meas.comp (swp 0 1).continuous.measurable, fun v => by rw [← hang]; exact hC.bd _⟩
  have hint : ∀ {ζ χ : Vec3 → ℝ}, Gr 2 (4 / 3) ζ → Gr 3 C χ → Integrable fun v => stdGas v * ζ v * χ v := fun {ζ χ} h h' =>
    ((h.mul h').int (by norm_num)).congr (Eventually.of_forall fun v => by simp only; ring)
  have hA' : ∫ v, stdGas v * zeta₁ (swp 0 1 v) * χ₁ (swp 0 1 v) = A := by
    have h := vec_iso_integral (swp 0 1) (fun v => stdGas v * zeta₁ v * χ₁ v)
    simp only [stdGas_iso] at h
    exact h.trans hA.symm
  have hB' : ∫ v, stdGas v * zeta₁ v * χ₁ (swp 0 1 v) = B := by
    have h := vec_iso_integral (swp 0 1) (fun v => stdGas v * zeta₁ (swp 0 1 v) * χ₁ v)
    simp only [stdGas_iso, swp_swp] at h
    exact h.trans hB.symm
  have hB'' : ∫ v, stdGas v * zeta₁ (swp 0 1 (swp 1 2 v)) * χ₁ v = B := by
    have h := vec_iso_integral (swp 1 2) (fun v => stdGas v * zeta₁ (swp 0 1 v) * χ₁ v)
    simp only [stdGas_iso, hq] at h
    exact h.trans hB.symm
  have hsum : A + B + B = 0 := by
    have i3 : Integrable fun v => stdGas v * zeta₁ (swp 0 1 (swp 1 2 v)) * χ₁ v := by
      have := ((swp 1 2).measurePreserving.integrable_comp_emb (swp 1 2).toHomeomorph.measurableEmbedding).2 (hint hgz' hC)
      refine this.congr (Eventually.of_forall fun v => ?_)
      simp only [Function.comp, stdGas_iso, hq]
    have h1 : Integrable fun v => stdGas v * zeta₁ v * χ₁ v + stdGas v * zeta₁ (swp 0 1 v) * χ₁ v := (hint hgz hC).add (hint hgz' hC)
    have h2 := integral_add h1 i3
    rw [integral_add (hint hgz hC) (hint hgz' hC), hB'', ← hA, ← hB] at h2
    rw [← h2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
    simp only [Pi.zero_apply]
    rw [z2, z1]
    have h5 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    unfold zeta₁
    rw [h5]; ring
  have hmu : V.μ₂ = 1 / 4 * (A - B - B + A) := by
    rw [e₂, ← vec_iso_integral turn]
    simp only [stdGas_iso, zt, ht]
    have h6 : ∀ v, stdGas v * (1 / 2 * (zeta₁ v - 1 * zeta₁ (swp 0 1 v))) * (1 / 2 * (χ₁ v - 1 * χ₁ (swp 0 1 v))) =
        1 / 4 * (stdGas v * zeta₁ v * χ₁ v - stdGas v * zeta₁ (swp 0 1 v) * χ₁ v - stdGas v * zeta₁ v * χ₁ (swp 0 1 v) +
          stdGas v * zeta₁ (swp 0 1 v) * χ₁ (swp 0 1 v)) := fun v => by ring
    simp only [h6]
    have g1 : Integrable fun v => stdGas v * zeta₁ v * χ₁ v - stdGas v * zeta₁ (swp 0 1 v) * χ₁ v := (hint hgz hC).sub (hint hgz' hC)
    have g2 : Integrable fun v => stdGas v * zeta₁ v * χ₁ v - stdGas v * zeta₁ (swp 0 1 v) * χ₁ v - stdGas v * zeta₁ v * χ₁ (swp 0 1 v) :=
      g1.sub (hint hgz hC')
    rw [integral_const_mul, integral_add g2 (hint hgz' hC'), integral_sub g1 (hint hgz hC'), integral_sub (hint hgz hC) (hint hgz' hC),
      hA', hB', ← hA, ← hB]
  rw [← hA, hs, hmu]
  linarith

end DiffusionWaves
