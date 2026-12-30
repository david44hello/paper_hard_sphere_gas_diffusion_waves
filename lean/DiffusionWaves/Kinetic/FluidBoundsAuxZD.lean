-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxZC

import Mathlib.Tactic

@[expose] public section

/-!
# The errors and the source of the flow
-/

namespace DiffusionWaves.FB

open Set Filter

/-- The errors of the flow. -/
lemma flow_R0 (V : FluidPar) : ∃ A ≥ (0 : ℝ), ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT},
    FD J V Y m F t o → ∀ y, F.absDR 0 t y ≤ A * ((∑ i, |Phx m i t (Xi Y t y) - tgm V m i t (Xi Y t y)|) + o.η * o.s 1 (Xi Y t y)) := by
  obtain ⟨A, hA, hK⟩ := KR_zero V
  refine ⟨4 * A, by positivity, fun {J Y m F t o} h y => ?_⟩
  set x := Xi Y t y with hx
  have et : ∀ i, tgm V m i t x = tgm V (mt o) i 0 x := by
    have e : ∀ k, dy (m k) t x = dy (mt o k) 0 x := fun k => by
      unfold dy; rw [show m k t = mt o k 0 from funext fun x => h.ho k x]
    intro i
    rw [tgm_vc, tgm_vc, e, e]
  have val : ∀ i, |(![F.Ru, F.R₁, F.R₂, F.RS] i) t y| ≤ A * ((∑ i, |Phx m i t x - tgm V m i t x|) + o.η * o.s 1 x) := by
    intro i
    obtain ⟨K, g, s, e⟩ := h.R i
    rw [(h.ders g s e y).1]
    refine (hK o x i).trans ?_
    rw [← (h.x x).2.2.2.2 i, ← et i]
    gcongr
    exact Finset.single_le_sum (f := fun i => |Phx m i t x - tgm V m i t x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have v0 := val 0
  have v1 := val 1
  have v2 := val 2
  have v3 := val 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at v0 v1 v2 v3
  change |F.Ru t y| + |F.R₁ t y| + |F.R₂ t y| + |F.RS t y| ≤ _
  linarith

set_option maxHeartbeats 1000000 in
/-- The source is quadratic. -/
lemma flow_src (V : FluidPar) : ∃ A ≥ (0 : ℝ), ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT},
    FD J V Y m F t o → ∀ y, |F.src t y| ≤ A * (F.absDU 1 t y * F.J t y) := by
  refine ⟨20 * (1 + |V.μ₁| + |V.μ₂| + 5 * |V.α|), by positivity, fun {J Y m F t o} h y => ?_⟩
  have hJ := h.fs.isOpen
  have ht := h.ht
  set x := Xi Y t y with hx
  have hρ : 1 / 2 ≤ rhx m t x := h.fs.ρlo t ht x
  have hθ : 1 / 2 ≤ thx m t x := h.fs.θlo t ht x
  have hρ0 : 0 < rhx m t x := by linarith
  have hθ0 : 0 < thx m t x := by linarith
  have sρ := (h.fs.bρ 0).1
  have sθ := (h.fs.bθ 0).1
  -- the derivatives
  have du : dy F.u t y = dy (cy Y (ux m 0)) t y := dy_congr h.rep.u t ht y
  have dw1 : dy F.w₁ t y = dy (cy Y (ux m 1)) t y := dy_congr h.rep.w₁ t ht y
  have dw2 : dy F.w₂ t y = dy (cy Y (ux m 2)) t y := dy_congr h.rep.w₂ t ht y
  have dp : dy F.p t y = dy (cy Y fun t x => rhx m t x * thx m t x) t y := dy_congr h.rep.p t ht y
  have dS : dy F.S t y = dy (cy Y fun t x => 3 / 2 * Real.log (thx m t x) - Real.log (rhx m t x)) t y := dy_congr h.rep.S t ht y
  have dp' : dy F.p' t y = dy F.p t y := by unfold dy Flow.p'; rw [deriv_sub_const]
  have ep : F.p t y = rhx m t x * thx m t x := h.rep.p t ht y
  set P := dy F.p t y / F.p t y with hP
  have hpP : |P| ≤ 4 * |dy F.p t y| := by
    have h4 : 1 / 4 ≤ F.p t y := by rw [ep]; nlinarith
    rw [hP, abs_div, abs_of_pos (by linarith : 0 < F.p t y), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (dy F.p t y)]
  -- the temperature
  have dθ : dy (cy Y (thx m)) t y / thx m t x = 2 / 5 * (dy F.S t y + P) := by
    have d2 : dy (fun t x => 3 / 2 * Real.log (thx m t x) - Real.log (rhx m t x)) t x = 3 / 2 * (dy (thx m) t x / thx m t x) - dy (rhx m) t x / rhx m t x :=
      ((((sθ.hasDy hJ ht x).1.log hθ0.ne').const_mul (3 / 2)).sub ((sρ.hasDy hJ ht x).1.log hρ0.ne')).deriv
    rw [hP, ep, dS, dp, h.mc.dy_cy sθ t ht, h.mc.dy_cy (h.fs.lS 0).1 t ht, h.mc.dy_cy (h.fs.bp 0).1 t ht]
    simp only [cy, ← hx]
    rw [d2, dy_mul hJ sρ sθ t ht]
    have := hρ0.ne'
    have := hθ0.ne'
    field_simp
    ring
  -- the fluxes in terms of the errors
  have f0 : Phx m 0 t x = F.Ru t y + V.μ₁ * dy F.u t y := by rw [h.rep.Ru t ht, du]; simp only [cy, ← hx]; ring
  have f1 : Phx m 1 t x = F.R₁ t y + V.μ₂ * dy F.w₁ t y := by rw [h.rep.R₁ t ht, dw1]; simp only [cy, ← hx]; ring
  have f2 : Phx m 2 t x = F.R₂ t y + V.μ₂ * dy F.w₂ t y := by rw [h.rep.R₂ t ht, dw2]; simp only [cy, ← hx]; ring
  have f3 : Phx m 3 t x / thx m t x = F.RS t y + V.α * (dy F.S t y + P) := by
    rw [h.rep.RS t ht, hP, dS, dp, ep]; simp only [cy, ← hx]; ring
  have es : F.src t y = (Phx m 3 t x / thx m t x) * (dy (cy Y (thx m)) t y / thx m t x) +
      (Phx m 0 t x * dy F.u t y + Phx m 1 t x * dy F.w₁ t y + Phx m 2 t x * dy F.w₂ t y) * (thx m t x)⁻¹ := by
    rw [h.rep.src t ht, du, dw1, dw2]
    simp only [cy, ← hx]
    have := hθ0.ne'
    field_simp
  -- the sizes
  set D := F.absDU 1 t y with hD
  set R := F.absDR 0 t y with hR
  have hDe : D = |dy F.p' t y| + |dy F.u t y| + |dy F.w₁ t y| + |dy F.w₂ t y| + |dy F.S t y| := rfl
  have hRe : R = |F.Ru t y| + |F.R₁ t y| + |F.R₂ t y| + |F.RS t y| := rfl
  rw [dp'] at hDe
  have n1 := abs_nonneg (dy F.p t y)
  have n2 := abs_nonneg (dy F.u t y)
  have n3 := abs_nonneg (dy F.w₁ t y)
  have n4 := abs_nonneg (dy F.w₂ t y)
  have n5 := abs_nonneg (dy F.S t y)
  have k1 := abs_nonneg (F.Ru t y)
  have k2 := abs_nonneg (F.R₁ t y)
  have k3 := abs_nonneg (F.R₂ t y)
  have k4 := abs_nonneg (F.RS t y)
  have hD0 : 0 ≤ D := by rw [hDe]; positivity
  have hR0 : 0 ≤ R := by rw [hRe]; positivity
  have a1 := abs_nonneg V.μ₁
  have a2 := abs_nonneg V.μ₂
  have a3 := abs_nonneg V.α
  set M := 1 + |V.μ₁| + |V.μ₂| + 5 * |V.α| with hM
  have bS : |dy F.S t y + P| ≤ 5 * D := (abs_add_le _ _).trans (by linarith)
  have flux : ∀ (r c d : ℝ), |r| ≤ R → |c| + 1 ≤ M → |d| ≤ D → |r + c * d| ≤ M * (D + R) := by
    intro r c d h1 h2 h3
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |c| * |d| ≤ |c| * D := by gcongr
    have hc := abs_nonneg c
    nlinarith [mul_nonneg hc hR0]
  have g0 : |Phx m 0 t x| ≤ M * (D + R) := by rw [f0]; exact flux _ _ _ (by linarith) (by rw [hM]; linarith) (by linarith)
  have g1 : |Phx m 1 t x| ≤ M * (D + R) := by rw [f1]; exact flux _ _ _ (by linarith) (by rw [hM]; linarith) (by linarith)
  have g2 : |Phx m 2 t x| ≤ M * (D + R) := by rw [f2]; exact flux _ _ _ (by linarith) (by rw [hM]; linarith) (by linarith)
  have g3 : |Phx m 3 t x / thx m t x| ≤ M * (D + R) := by
    rw [f3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |V.α| * |dy F.S t y + P| ≤ |V.α| * (5 * D) := by gcongr
    have h2 : |F.RS t y| ≤ R := by linarith
    have z1 := mul_nonneg a1 hD0
    have z2 := mul_nonneg a2 hD0
    have z3 := mul_nonneg a1 hR0
    have z4 := mul_nonneg a2 hR0
    have z5 := mul_nonneg a3 hR0
    rw [hM]
    linarith
  have hMDR : 0 ≤ M * (D + R) := by positivity
  have i2 : |(thx m t x)⁻¹| ≤ 2 := by rw [abs_of_pos (inv_pos.mpr hθ0)]; simpa using inv_anti₀ (by norm_num) hθ
  have t1 : |dy (cy Y (thx m)) t y / thx m t x| ≤ 2 * D := by
    rw [dθ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith
  have hJe : F.J t y = D + R := rfl
  have c1 := abs_mul_le' g3 t1
  have c2 := abs_mul_le' g0 (show |dy F.u t y| ≤ D by linarith)
  have c3 := abs_mul_le' g1 (show |dy F.w₁ t y| ≤ D by linarith)
  have c4 := abs_mul_le' g2 (show |dy F.w₂ t y| ≤ D by linarith)
  have c5 : |Phx m 0 t x * dy F.u t y + Phx m 1 t x * dy F.w₁ t y + Phx m 2 t x * dy F.w₂ t y| ≤ 3 * (M * (D + R) * D) :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add c2 c3)) c4).trans (by linarith))
  have c6 := abs_mul_le' c5 i2
  rw [es, hJe]
  refine (abs_add_le _ _).trans ((add_le_add c1 c6).trans ?_)
  have : 0 ≤ M * (D + R) * D := by positivity
  linarith

end DiffusionWaves.FB
