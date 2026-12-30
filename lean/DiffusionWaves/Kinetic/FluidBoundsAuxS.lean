-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxY

public import Mathlib.Analysis.Calculus.FDeriv.Partial

import Mathlib.Tactic

@[expose] public section

/-!
# The equations of a fluid in the mass coordinate

From the conservation laws in the variables `(t, x)` follow the equations of a viscous fluid in the mass coordinate.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-- `|u|²`. -/
noncomputable def nU (u : Fin 3 → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u 0 t x * u 0 t x + (u 1 t x * u 1 t x + u 2 t x * u 2 t x)

/-- Smooth density, velocity, temperature and fluxes that satisfy the conservation laws for the times in `J`. -/
structure FS (J : Set ℝ) (ρ θ : ℝ → ℝ → ℝ) (u : Fin 3 → ℝ → ℝ → ℝ) (Φ : Fin 4 → ℝ → ℝ → ℝ) : Prop where
  isOpen : IsOpen J
  lρ : ∀ n, LC J n fun t x => ρ t x - 1
  lθ : ∀ n, LC J n fun t x => θ t x - 1
  lu : ∀ i n, LC J n (u i)
  lΦ : ∀ i n, LC J n (Φ i)
  ρlo : ∀ t ∈ J, ∀ x, 1 / 2 ≤ ρ t x
  ρhi : ∀ t ∈ J, ∀ x, ρ t x ≤ 2
  θlo : ∀ t ∈ J, ∀ x, 1 / 2 ≤ θ t x
  mass : ∀ t ∈ J, ∀ x, dt ρ t x + dy (fun t x => ρ t x * u 0 t x) t x = 0
  mom0 : ∀ t ∈ J, ∀ x, dt (fun t x => ρ t x * u 0 t x) t x +
    dy (fun t x => ρ t x * u 0 t x * u 0 t x + (ρ t x * θ t x - Φ 0 t x)) t x = 0
  mom1 : ∀ t ∈ J, ∀ x, dt (fun t x => ρ t x * u 1 t x) t x + dy (fun t x => ρ t x * u 0 t x * u 1 t x - Φ 1 t x) t x = 0
  mom2 : ∀ t ∈ J, ∀ x, dt (fun t x => ρ t x * u 2 t x) t x + dy (fun t x => ρ t x * u 0 t x * u 2 t x - Φ 2 t x) t x = 0
  ener : ∀ t ∈ J, ∀ x, dt (fun t x => 3 * (ρ t x * θ t x) + ρ t x * nU u t x) t x +
    dy (fun t x => u 0 t x * (5 * (ρ t x * θ t x) + ρ t x * nU u t x) -
      2 * (u 0 t x * Φ 0 t x + (u 1 t x * Φ 1 t x + u 2 t x * Φ 2 t x)) - 2 * Φ 3 t x) t x = 0

/-- A flow whose fields at the times in `J` are given by the functions of `(t, x)`. -/
structure Rep (J : Set ℝ) (V : FluidPar) (Y ρ θ : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ → ℝ → ℝ) (Φ : Fin 4 → ℝ → ℝ → ℝ) (F : Flow) : Prop where
  u : ∀ t ∈ J, ∀ y, F.u t y = cy Y (U 0) t y
  w₁ : ∀ t ∈ J, ∀ y, F.w₁ t y = cy Y (U 1) t y
  w₂ : ∀ t ∈ J, ∀ y, F.w₂ t y = cy Y (U 2) t y
  p : ∀ t ∈ J, ∀ y, F.p t y = cy Y (fun t x => ρ t x * θ t x) t y
  S : ∀ t ∈ J, ∀ y, F.S t y = cy Y (fun t x => 3 / 2 * Real.log (θ t x) - Real.log (ρ t x)) t y
  Ru : ∀ t ∈ J, ∀ y, F.Ru t y = cy Y (Φ 0) t y - V.μ₁ * dy (cy Y (U 0)) t y
  R₁ : ∀ t ∈ J, ∀ y, F.R₁ t y = cy Y (Φ 1) t y - V.μ₂ * dy (cy Y (U 1)) t y
  R₂ : ∀ t ∈ J, ∀ y, F.R₂ t y = cy Y (Φ 2) t y - V.μ₂ * dy (cy Y (U 2)) t y
  RS : ∀ t ∈ J, ∀ y, F.RS t y = cy Y (Φ 3) t y / cy Y θ t y -
    V.α * (dy (cy Y fun t x => 3 / 2 * Real.log (θ t x) - Real.log (ρ t x)) t y + dy (cy Y fun t x => ρ t x * θ t x) t y / cy Y (fun t x => ρ t x * θ t x) t y)
  src : ∀ t ∈ J, ∀ y, F.src t y = cy Y (Φ 3) t y * dy (cy Y θ) t y / cy Y θ t y ^ 2 +
    (cy Y (Φ 0) t y * dy (cy Y (U 0)) t y + cy Y (Φ 1) t y * dy (cy Y (U 1)) t y + cy Y (Φ 2) t y * dy (cy Y (U 2)) t y) / cy Y θ t y

variable {J : Set ℝ} {ρ θ Y : ℝ → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ} {Φ : Fin 4 → ℝ → ℝ → ℝ} {V : FluidPar} {F : Flow}

lemma Sm.sub {K L : ℝ → ℝ → ℝ} (h : Sm J K) (h' : Sm J L) : Sm J (fun t x => K t x - L t x) := ContDiffOn.sub h h'

section Basic

variable (h : FS J ρ θ u Φ)

include h

lemma FS.bρ (n : ℕ) : BC J n ρ :=
  ((h.lρ n).toBC.add h.isOpen (BC.const 1)).congr h.isOpen fun t _ x => by ring

lemma FS.bθ (n : ℕ) : BC J n θ :=
  ((h.lθ n).toBC.add h.isOpen (BC.const 1)).congr h.isOpen fun t _ x => by ring

lemma FS.bri (n : ℕ) : BC J n fun t x => (ρ t x)⁻¹ := (h.bρ n).inv h.isOpen (by norm_num) h.ρlo

lemma FS.bti (n : ℕ) : BC J n fun t x => (θ t x)⁻¹ := (h.bθ n).inv h.isOpen (by norm_num) h.θlo

lemma FS.lp (n : ℕ) : LC J n fun t x => ρ t x * θ t x - 1 :=
  ((LC.mul h.isOpen (h.bρ n) (h.lθ n)).add h.isOpen (h.lρ n)).congr h.isOpen fun t _ x => by ring

lemma FS.bp (n : ℕ) : BC J n fun t x => ρ t x * θ t x := (h.bρ n).mul h.isOpen (h.bθ n)

lemma FS.lS (n : ℕ) : LC J n fun t x => 3 / 2 * Real.log (θ t x) - Real.log (ρ t x) := by
  have h1 := (h.lθ n).log h.isOpen (c := 1 / 2) (by norm_num) fun t ht x => by linarith [h.θlo t ht x]
  have h2 := (h.lρ n).log h.isOpen (c := 1 / 2) (by norm_num) fun t ht x => by linarith [h.ρlo t ht x]
  refine ((h1.smul h.isOpen (3 / 2)).sub h.isOpen h2).congr h.isOpen fun t _ x => ?_
  simp only [add_sub_cancel]

end Basic

lemma Rep.solves (h : FS J ρ θ u Φ) (hY : MC J ρ (u 0) Y) (hV : V.γ = 5 / 3) (r : Rep J V Y ρ θ u Φ F) : F.Solves V J := by
  have hJ := h.isOpen
  have ρp : ∀ t ∈ J, ∀ x, 0 < ρ t x := fun t ht x => by linarith [h.ρlo t ht x]
  have θp : ∀ t ∈ J, ∀ x, 0 < θ t x := fun t ht x => by linarith [h.θlo t ht x]
  -- the classes in the mass coordinate
  have cu : ∀ i n, LC J n (cy Y (u i)) := fun i n => hY.lc_cy (h.lu i n)
  have cΦ : ∀ i n, LC J n (cy Y (Φ i)) := fun i n => hY.lc_cy (h.lΦ i n)
  have cS : ∀ n, LC J n (cy Y fun t x => 3 / 2 * Real.log (θ t x) - Real.log (ρ t x)) := fun n => hY.lc_cy (h.lS n)
  have cp : ∀ n, LC J n (cy Y fun t x => ρ t x * θ t x - 1) := fun n => hY.lc_cy (h.lp n)
  have cti : ∀ n, BC J n (cy Y fun t x => (θ t x)⁻¹) := fun n => hY.bc_cy (h.bti n)
  have cpi : ∀ n, BC J n (cy Y fun t x => (ρ t x * θ t x)⁻¹) := fun n => hY.bc_cy
    ((h.bp n).inv hJ (by norm_num : (0 : ℝ) < 1 / 4) fun t ht x => by nlinarith [h.ρlo t ht x, h.θlo t ht x])
  have cθ : ∀ n, LC J n (cy Y fun t x => θ t x - 1) := fun n => hY.lc_cy (h.lθ n)
  have dp1 : ∀ t ∈ J, ∀ y, dy (cy Y fun t x => ρ t x * θ t x) t y = dy (cy Y fun t x => ρ t x * θ t x - 1) t y := by
    intro t _ y
    unfold dy cy
    rw [deriv_sub_const]
  have dθ1 : ∀ t ∈ J, ∀ y, dy (cy Y θ) t y = dy (cy Y fun t x => θ t x - 1) t y := by
    intro t _ y
    unfold dy cy
    rw [deriv_sub_const]
  have lRS : ∀ n, LC J n F.RS := by
    intro n
    refine ((LC.mul hJ (cti n) (cΦ 3 n)).sub hJ (((cS (n + 1)).2.2.add hJ (LC.mul hJ (cpi n) (cp (n + 1)).2.2)).smul hJ V.α)).congr hJ
      fun t ht y => ?_
    rw [r.RS t ht y, dp1 t ht y]
    simp only [cy]
    ring
  have lsrc : ∀ n, LC J n F.src := by
    intro n
    have e1 := LC.mul hJ ((cti n).mul hJ (cti n)) (LC.mul hJ (cΦ 3 n).toBC (cθ (n + 1)).2.2)
    have e2 := LC.mul hJ (cti n) (((LC.mul hJ (cΦ 0 n).toBC (cu 0 (n + 1)).2.2).add hJ (LC.mul hJ (cΦ 1 n).toBC (cu 1 (n + 1)).2.2)).add hJ
      (LC.mul hJ (cΦ 2 n).toBC (cu 2 (n + 1)).2.2))
    refine (e1.add hJ e2).congr hJ fun t ht y => ?_
    rw [r.src t ht y, dθ1 t ht y]
    simp only [cy]
    ring
  -- the derivatives of the conserved quantities
  have sρ := (h.bρ 0).1
  have sθ := (h.bθ 0).1
  have su := fun i => (h.lu i 0).1
  have sΦ := fun i => (h.lΦ i 0).1
  have sc : ∀ c : ℝ, Sm J fun _ _ => c := fun c => contDiffOn_const
  have sp := sρ.mul sθ
  have sN : Sm J (nU u) := ((su 0).mul (su 0)).add (((su 1).mul (su 1)).add ((su 2).mul (su 2)))
  have dN : ∀ t ∈ J, ∀ x, dt (nU u) t x = 2 * (u 0 t x * dt (u 0) t x + u 1 t x * dt (u 1) t x + u 2 t x * dt (u 2) t x) ∧
      dy (nU u) t x = 2 * (u 0 t x * dy (u 0) t x + u 1 t x * dy (u 1) t x + u 2 t x * dy (u 2) t x) := by
    intro t ht x
    constructor
    · change dt (fun t x => u 0 t x * u 0 t x + (u 1 t x * u 1 t x + u 2 t x * u 2 t x)) t x = _
      rw [dt_add hJ ((su 0).mul (su 0)) (((su 1).mul (su 1)).add ((su 2).mul (su 2))) t ht, dt_add hJ ((su 1).mul (su 1)) ((su 2).mul (su 2)) t ht,
        dt_mul hJ (su 0) (su 0) t ht, dt_mul hJ (su 1) (su 1) t ht, dt_mul hJ (su 2) (su 2) t ht]
      ring
    · change dy (fun t x => u 0 t x * u 0 t x + (u 1 t x * u 1 t x + u 2 t x * u 2 t x)) t x = _
      rw [dy_add hJ ((su 0).mul (su 0)) (((su 1).mul (su 1)).add ((su 2).mul (su 2))) t ht, dy_add hJ ((su 1).mul (su 1)) ((su 2).mul (su 2)) t ht,
        dy_mul hJ (su 0) (su 0) t ht, dy_mul hJ (su 1) (su 1) t ht, dy_mul hJ (su 2) (su 2) t ht]
      ring
  have dcm : ∀ (c : ℝ) {K : ℝ → ℝ → ℝ}, Sm J K → ∀ t ∈ J, ∀ x, dt (fun t x => c * K t x) t x = c * dt K t x ∧
      dy (fun t x => c * K t x) t x = c * dy K t x := fun c K hK t ht x =>
    ⟨((hK.hasDt hJ ht x).1.const_mul c).deriv, ((hK.hasDy hJ ht x).1.const_mul c).deriv⟩
  have dsub : ∀ {K L : ℝ → ℝ → ℝ}, Sm J K → Sm J L → ∀ t ∈ J, ∀ x, dy (fun t x => K t x - L t x) t x = dy K t x - dy L t x :=
    fun hK hL t ht x => ((hK.hasDy hJ ht x).1.sub (hL.hasDy hJ ht x).1).deriv
  -- the equations in `(t, x)` along the flow
  have E0 : ∀ t ∈ J, ∀ x, dt ρ t x + u 0 t x * dy ρ t x + ρ t x * dy (u 0) t x = 0 := by
    intro t ht x
    have := h.mass t ht x
    rw [dy_mul hJ sρ (su 0) t ht] at this
    linear_combination this
  have E1 : ∀ t ∈ J, ∀ x, ρ t x * (dt (u 0) t x + u 0 t x * dy (u 0) t x) + dy (fun t x => ρ t x * θ t x) t x - dy (Φ 0) t x = 0 := by
    intro t ht x
    have := h.mom0 t ht x
    rw [dt_mul hJ sρ (su 0) t ht, dy_add hJ ((sρ.mul (su 0)).mul (su 0)) (sp.sub (sΦ 0)) t ht,
      dy_mul hJ (sρ.mul (su 0)) (su 0) t ht, dy_mul hJ sρ (su 0) t ht, dsub sp (sΦ 0) t ht] at this
    linear_combination this - u 0 t x * E0 t ht x
  have E2 : ∀ t ∈ J, ∀ x, ρ t x * (dt (u 1) t x + u 0 t x * dy (u 1) t x) - dy (Φ 1) t x = 0 := by
    intro t ht x
    have := h.mom1 t ht x
    rw [dt_mul hJ sρ (su 1) t ht, dsub ((sρ.mul (su 0)).mul (su 1)) (sΦ 1) t ht,
      dy_mul hJ (sρ.mul (su 0)) (su 1) t ht, dy_mul hJ sρ (su 0) t ht] at this
    linear_combination this - u 1 t x * E0 t ht x
  have E3 : ∀ t ∈ J, ∀ x, ρ t x * (dt (u 2) t x + u 0 t x * dy (u 2) t x) - dy (Φ 2) t x = 0 := by
    intro t ht x
    have := h.mom2 t ht x
    rw [dt_mul hJ sρ (su 2) t ht, dsub ((sρ.mul (su 0)).mul (su 2)) (sΦ 2) t ht,
      dy_mul hJ (sρ.mul (su 0)) (su 2) t ht, dy_mul hJ sρ (su 0) t ht] at this
    linear_combination this - u 2 t x * E0 t ht x
  have E4 : ∀ t ∈ J, ∀ x, 3 / 2 * ρ t x * (dt θ t x + u 0 t x * dy θ t x) + ρ t x * θ t x * dy (u 0) t x - dy (Φ 3) t x -
      (Φ 0 t x * dy (u 0) t x + Φ 1 t x * dy (u 1) t x + Φ 2 t x * dy (u 2) t x) = 0 := by
    intro t ht x
    have := h.ener t ht x
    have s3p : Sm J fun t x => 3 * (ρ t x * θ t x) := (sc 3).mul sp
    have s5p : Sm J fun t x => 5 * (ρ t x * θ t x) := (sc 5).mul sp
    have sρN := sρ.mul sN
    have sA := (su 0).mul (s5p.add sρN)
    have sB := ((su 0).mul (sΦ 0)).add (((su 1).mul (sΦ 1)).add ((su 2).mul (sΦ 2)))
    have s2B : Sm J fun t x => 2 * (u 0 t x * Φ 0 t x + (u 1 t x * Φ 1 t x + u 2 t x * Φ 2 t x)) := (sc 2).mul sB
    have s2Φ : Sm J fun t x => 2 * Φ 3 t x := (sc 2).mul (sΦ 3)
    rw [dt_add hJ s3p sρN t ht, (dcm 3 sp t ht x).1, dt_mul hJ sρ sθ t ht, dt_mul hJ sρ sN t ht, (dN t ht x).1,
      dsub (sA.sub s2B) s2Φ t ht, dsub sA s2B t ht, dy_mul hJ (su 0) (s5p.add sρN) t ht, dy_add hJ s5p sρN t ht,
      (dcm 5 sp t ht x).2, dy_mul hJ sρ sN t ht, (dN t ht x).2, (dcm 2 sB t ht x).2, (dcm 2 (sΦ 3) t ht x).2,
      dy_add hJ ((su 0).mul (sΦ 0)) (((su 1).mul (sΦ 1)).add ((su 2).mul (sΦ 2))) t ht, dy_add hJ ((su 1).mul (sΦ 1)) ((su 2).mul (sΦ 2)) t ht,
      dy_mul hJ (su 0) (sΦ 0) t ht, dy_mul hJ (su 1) (sΦ 1) t ht, dy_mul hJ (su 2) (sΦ 2) t ht, dy_mul hJ sρ sθ t ht] at this
    have e1 := E1 t ht x
    rw [dy_mul hJ sρ sθ t ht] at e1
    have hN : nU u t x = u 0 t x * u 0 t x + (u 1 t x * u 1 t x + u 2 t x * u 2 t x) := rfl
    linear_combination 1 / 2 * this - (3 / 2 * θ t x + 1 / 2 * nU u t x) * E0 t ht x - u 0 t x * e1 - u 1 t x * E2 t ht x - u 2 t x * E3 t ht x
  refine
    { isOpen := hJ
      p_pos := fun t ht y => by
        rw [r.p t ht]; exact mul_pos (ρp t ht _) (θp t ht _)
      tame_p := tame_of_LC fun n => (cp n).congr hJ fun t ht y => by simp only [Flow.p', r.p t ht]; rfl
      tame_u := tame_of_LC fun n => (cu 0 n).congr hJ r.u
      tame_w₁ := tame_of_LC fun n => (cu 1 n).congr hJ r.w₁
      tame_w₂ := tame_of_LC fun n => (cu 2 n).congr hJ r.w₂
      tame_S := tame_of_LC fun n => (cS n).congr hJ r.S
      tame_Ru := tame_of_LC fun n => ((cΦ 0 n).sub hJ ((cu 0 (n + 1)).2.2.smul hJ V.μ₁)).congr hJ r.Ru
      tame_R₁ := tame_of_LC fun n => ((cΦ 1 n).sub hJ ((cu 1 (n + 1)).2.2.smul hJ V.μ₂)).congr hJ r.R₁
      tame_R₂ := tame_of_LC fun n => ((cΦ 2 n).sub hJ ((cu 2 (n + 1)).2.2.smul hJ V.μ₂)).congr hJ r.R₂
      tame_RS := tame_of_LC lRS
      tame_src := tame_of_LC lsrc
      eq_τ := ?_
      eq_u := ?_
      eq_w₁ := ?_
      eq_w₂ := ?_
      eq_S := ?_ }
  · -- the specific volume
    have eτ : ∀ t ∈ J, ∀ y, F.τ V t y = cy Y (fun t x => (ρ t x)⁻¹) t y := by
      intro t ht y
      unfold Flow.τ FluidPar.cp
      rw [r.p t ht, r.S t ht, hV]
      simp only [cy]
      set x := Xi Y t y
      have hρ := ρp t ht x
      have hθ := θp t ht x
      rw [Real.rpow_def_of_pos (mul_pos hρ hθ), ← Real.exp_add, Real.log_mul hρ.ne' hθ.ne', ← Real.exp_log (inv_pos.mpr hρ), Real.log_inv]
      congr 1
      norm_num
      ring
    intro t ht y
    rw [dt_congr hJ eτ t ht, dy_congr r.u t ht, hY.dt_cy (h.bri 0).1 t ht, hY.dy_cy (su 0) t ht]
    simp only [cy]
    set x := Xi Y t y
    have hρ := (ρp t ht x).ne'
    have d1 : dt (fun t x => (ρ t x)⁻¹) t x = -dt ρ t x / ρ t x ^ 2 := ((sρ.hasDt hJ ht x).1.fun_inv hρ).deriv
    have d2 : dy (fun t x => (ρ t x)⁻¹) t x = -dy ρ t x / ρ t x ^ 2 := ((sρ.hasDy hJ ht x).1.fun_inv hρ).deriv
    rw [d1, d2]
    field_simp
    linear_combination -E0 t ht x
  · intro t ht y
    have e : ∀ t ∈ J, ∀ y, V.μ₁ * dy F.u t y + F.Ru t y = cy Y (Φ 0) t y := fun t ht y => by
      rw [r.Ru t ht, dy_congr r.u t ht]; ring
    rw [dy_congr e t ht, dt_congr hJ r.u t ht, dy_congr r.p t ht, hY.dt_cy (su 0) t ht, hY.dy_cy sp t ht, hY.dy_cy (sΦ 0) t ht]
    simp only [cy]
    set x := Xi Y t y
    have hρ := (ρp t ht x).ne'
    field_simp
    linear_combination E1 t ht x
  · intro t ht y
    have e : ∀ t ∈ J, ∀ y, V.μ₂ * dy F.w₁ t y + F.R₁ t y = cy Y (Φ 1) t y := fun t ht y => by
      rw [r.R₁ t ht, dy_congr r.w₁ t ht]; ring
    rw [dy_congr e t ht, dt_congr hJ r.w₁ t ht, hY.dt_cy (su 1) t ht, hY.dy_cy (sΦ 1) t ht]
    simp only [cy]
    set x := Xi Y t y
    have hρ := (ρp t ht x).ne'
    field_simp
    linear_combination E2 t ht x
  · intro t ht y
    have e : ∀ t ∈ J, ∀ y, V.μ₂ * dy F.w₂ t y + F.R₂ t y = cy Y (Φ 2) t y := fun t ht y => by
      rw [r.R₂ t ht, dy_congr r.w₂ t ht]; ring
    rw [dy_congr e t ht, dt_congr hJ r.w₂ t ht, hY.dt_cy (su 2) t ht, hY.dy_cy (sΦ 2) t ht]
    simp only [cy]
    set x := Xi Y t y
    have hρ := (ρp t ht x).ne'
    field_simp
    linear_combination E3 t ht x
  · intro t ht y
    have sΦθ : Sm J fun t x => Φ 3 t x * (θ t x)⁻¹ := (sΦ 3).mul (h.bti 0).1
    have e : ∀ t ∈ J, ∀ y, V.α * (dy F.S t y + dy F.p t y / F.p t y) + F.RS t y = cy Y (fun t x => Φ 3 t x * (θ t x)⁻¹) t y := fun t ht y => by
      rw [r.RS t ht, dy_congr r.S t ht, dy_congr r.p t ht, r.p t ht]
      simp only [cy]
      ring
    rw [dy_congr e t ht, dt_congr hJ r.S t ht, r.src t ht, hY.dt_cy (h.lS 0).1 t ht, hY.dy_cy sΦθ t ht, hY.dy_cy sθ t ht, hY.dy_cy (su 0) t ht,
      hY.dy_cy (su 1) t ht, hY.dy_cy (su 2) t ht]
    simp only [cy]
    set x := Xi Y t y
    have hρ := (ρp t ht x).ne'
    have hθ := (θp t ht x).ne'
    have d1 : dt (fun t x => 3 / 2 * Real.log (θ t x) - Real.log (ρ t x)) t x = 3 / 2 * (dt θ t x / θ t x) - dt ρ t x / ρ t x :=
      ((((sθ.hasDt hJ ht x).1.log hθ).const_mul (3 / 2)).sub ((sρ.hasDt hJ ht x).1.log hρ)).deriv
    have d2 : dy (fun t x => 3 / 2 * Real.log (θ t x) - Real.log (ρ t x)) t x = 3 / 2 * (dy θ t x / θ t x) - dy ρ t x / ρ t x :=
      ((((sθ.hasDy hJ ht x).1.log hθ).const_mul (3 / 2)).sub ((sρ.hasDy hJ ht x).1.log hρ)).deriv
    have d3 : dy (fun t x => (θ t x)⁻¹) t x = -dy θ t x / θ t x ^ 2 := ((sθ.hasDy hJ ht x).1.fun_inv hθ).deriv
    rw [d1, d2, dy_mul hJ (sΦ 3) (h.bti 0).1 t ht, d3]
    field_simp
    linear_combination 2 * θ t x * E4 t ht x - 2 * θ t x ^ 2 * E0 t ht x

end DiffusionWaves.FB
