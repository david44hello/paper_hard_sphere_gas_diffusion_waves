-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageBudgetAuxB

public import DiffusionWaves.Fluid.StageBudgetAux

public import DiffusionWaves.Fluid.Meetings

public import DiffusionWaves.Fluid.Supremum

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

namespace StageSlab

/-! ### The largest values of `J` and of `z` at one time -/

lemma comp_sup (I : StageSlab P C₀) {f : ℝ → ℝ → ℝ} (hf : Tame (Ioo (I.t₀ - 1) I.b) f) {t : ℝ} (ht : t ∈ I.times) (j : ℕ)
    {G G' : ℝ → ℝ} (hG : StageL2 G) (hG' : StageL2 G') (h1 : ∀ y, |(dy^[j] f) t y| ≤ G y) (h2 : ∀ y, |(dy^[j + 1] f) t y| ≤ G' y)
    {μ : ℝ} (hμ : 0 < μ) (y : ℝ) : (dy^[j] f) t y ^ 2 ≤ 2 * (μ * ∫ x, G x ^ 2) + (∫ x, G' x ^ 2) / μ := by
  have ho := I.h.solves.isOpen
  have hm := I.mem_open ht
  have hs := stage_tame_smooth ho hf hm j 1
  have e1 : deriv ((dy^[j] f) t) = (dy^[j + 1] f) t := by rw [Function.iterate_succ_apply']; rfl
  have i1 := (stage_tame_L2 ho hf hm j).2
  have i2 := (stage_tame_L2 ho hf hm (j + 1)).2
  have h := sobolev_scale (hs.differentiable one_ne_zero) (hs.continuous_deriv le_rfl) i1 (by rw [e1]; exact i2) hμ y
  rw [e1] at h
  have hsq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h3 : (∫ x, (dy^[j] f) t x ^ 2) ≤ ∫ x, G x ^ 2 := integral_mono i1 hG.2 fun x => hsq (h1 x)
  have h4 : (∫ x, (dy^[j + 1] f) t x ^ 2) ≤ ∫ x, G' x ^ 2 := integral_mono i2 hG'.2 fun x => hsq (h2 x)
  refine h.trans ?_
  gcongr

/-- The bound for `J²` at one time. -/
def jj (I : StageSlab P C₀) (t : ℝ) : ℝ :=
  90 * (I.size * sq (I.F.absDU 1) t + sq (I.F.absDU 2) t / I.size + I.size * sq (I.F.absDR 0) t + sq (I.F.absDR 1) t / I.size)

lemma J_sup (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) (y : ℝ) : I.F.J t y ^ 2 ≤ I.jj t := by
  have hs := I.h.solves
  have hμ := I.size_pos
  have hU : ∀ j x, |(dy^[j] I.F.p') t x| ≤ I.F.absDU j t x ∧ |(dy^[j] I.F.u) t x| ≤ I.F.absDU j t x ∧ |(dy^[j] I.F.w₁) t x| ≤ I.F.absDU j t x ∧
      |(dy^[j] I.F.w₂) t x| ≤ I.F.absDU j t x ∧ |(dy^[j] I.F.S) t x| ≤ I.F.absDU j t x := fun j x => by
    unfold Flow.absDU
    have h1 := abs_nonneg ((dy^[j] I.F.p') t x)
    have h2 := abs_nonneg ((dy^[j] I.F.u) t x)
    have h3 := abs_nonneg ((dy^[j] I.F.w₁) t x)
    have h4 := abs_nonneg ((dy^[j] I.F.w₂) t x)
    have h5 := abs_nonneg ((dy^[j] I.F.S) t x)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hR : ∀ j x, |(dy^[j] I.F.Ru) t x| ≤ I.F.absDR j t x ∧ |(dy^[j] I.F.R₁) t x| ≤ I.F.absDR j t x ∧
      |(dy^[j] I.F.R₂) t x| ≤ I.F.absDR j t x ∧ |(dy^[j] I.F.RS) t x| ≤ I.F.absDR j t x := fun j x => by
    unfold Flow.absDR
    have h1 := abs_nonneg ((dy^[j] I.F.Ru) t x)
    have h2 := abs_nonneg ((dy^[j] I.F.R₁) t x)
    have h3 := abs_nonneg ((dy^[j] I.F.R₂) t x)
    have h4 := abs_nonneg ((dy^[j] I.F.RS) t x)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have u1 := I.U_L2 ht 1
  have u2 := I.U_L2 ht 2
  have r0 := I.R_L2 ht 0
  have r1 := I.R_L2 ht 1
  have a1 := I.comp_sup hs.tame_p ht 1 u1 u2 (fun x => (hU 1 x).1) (fun x => (hU 2 x).1) hμ y
  have a2 := I.comp_sup hs.tame_u ht 1 u1 u2 (fun x => (hU 1 x).2.1) (fun x => (hU 2 x).2.1) hμ y
  have a3 := I.comp_sup hs.tame_w₁ ht 1 u1 u2 (fun x => (hU 1 x).2.2.1) (fun x => (hU 2 x).2.2.1) hμ y
  have a4 := I.comp_sup hs.tame_w₂ ht 1 u1 u2 (fun x => (hU 1 x).2.2.2.1) (fun x => (hU 2 x).2.2.2.1) hμ y
  have a5 := I.comp_sup hs.tame_S ht 1 u1 u2 (fun x => (hU 1 x).2.2.2.2) (fun x => (hU 2 x).2.2.2.2) hμ y
  have b1 := I.comp_sup hs.tame_Ru ht 0 r0 r1 (fun x => (hR 0 x).1) (fun x => (hR 1 x).1) hμ y
  have b2 := I.comp_sup hs.tame_R₁ ht 0 r0 r1 (fun x => (hR 0 x).2.1) (fun x => (hR 1 x).2.1) hμ y
  have b3 := I.comp_sup hs.tame_R₂ ht 0 r0 r1 (fun x => (hR 0 x).2.2.1) (fun x => (hR 1 x).2.2.1) hμ y
  have b4 := I.comp_sup hs.tame_RS ht 0 r0 r1 (fun x => (hR 0 x).2.2.2) (fun x => (hR 1 x).2.2.2) hμ y
  have hsum : ∀ c1 c2 c3 c4 c5 d1 d2 d3 d4 : ℝ, (|c1| + |c2| + |c3| + |c4| + |c5| + (|d1| + |d2| + |d3| + |d4|)) ^ 2 ≤
      9 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2 + c5 ^ 2 + (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2)) := fun c1 c2 c3 c4 c5 d1 d2 d3 d4 => by
    have h5 : (|c1| + |c2| + |c3| + |c4| + |c5|) ^ 2 ≤ 5 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2 + c5 ^ 2) := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5))) (f := ![|c1|, |c2|, |c3|, |c4|, |c5|])
      simpa [Fin.sum_univ_succ, add_assoc] using this
    have h4 : (|d1| + |d2| + |d3| + |d4|) ^ 2 ≤ 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := ![|d1|, |d2|, |d3|, |d4|])
      simpa [Fin.sum_univ_succ, add_assoc] using this
    set A := |c1| + |c2| + |c3| + |c4| + |c5|
    set B := |d1| + |d2| + |d3| + |d4|
    nlinarith [sq_nonneg (4 * A - 5 * B)]
  have hJ := hsum ((dy^[1] I.F.p') t y) ((dy^[1] I.F.u) t y) ((dy^[1] I.F.w₁) t y) ((dy^[1] I.F.w₂) t y) ((dy^[1] I.F.S) t y)
    ((dy^[0] I.F.Ru) t y) ((dy^[0] I.F.R₁) t y) ((dy^[0] I.F.R₂) t y) ((dy^[0] I.F.RS) t y)
  have hJe : I.F.J t y = |(dy^[1] I.F.p') t y| + |(dy^[1] I.F.u) t y| + |(dy^[1] I.F.w₁) t y| + |(dy^[1] I.F.w₂) t y| + |(dy^[1] I.F.S) t y| +
      (|(dy^[0] I.F.Ru) t y| + |(dy^[0] I.F.R₁) t y| + |(dy^[0] I.F.R₂) t y| + |(dy^[0] I.F.RS) t y|) := rfl
  rw [← hJe] at hJ
  unfold jj sq
  have n1 : 0 ≤ I.size * ∫ x, I.F.absDU 1 t x ^ 2 := mul_nonneg hμ.le (integral_nonneg fun x => sq_nonneg _)
  have n2 : 0 ≤ (∫ x, I.F.absDU 2 t x ^ 2) / I.size := div_nonneg (integral_nonneg fun x => sq_nonneg _) hμ.le
  have n3 : 0 ≤ I.size * ∫ x, I.F.absDR 0 t x ^ 2 := mul_nonneg hμ.le (integral_nonneg fun x => sq_nonneg _)
  have n4 : 0 ≤ (∫ x, I.F.absDR 1 t x ^ 2) / I.size := div_nonneg (integral_nonneg fun x => sq_nonneg _) hμ.le
  norm_num at a1 a2 a3 a4 a5 b1 b2 b3 b4 hJ ⊢
  linarith

lemma Λ_sq_size (I : StageSlab P C₀) : I.Λ ^ 2 = I.n ^ 2 * I.size := by
  rw [I.Λ_sq]
  unfold Lam2 size
  rw [← Real.sqrt_eq_rpow]

/-- The largest value of `z` at one time. -/
lemma z_sup (I : StageSlab P C₀) (hC : 0 ≤ C₀) (hn : C₀ * I.n ≤ 1 / 2) {Cs : ℝ} (hCs : 0 < Cs) (hs : I.SmoothBound Cs) {t : ℝ} (ht : t ∈ I.times)
    (y : ℝ) : I.n ^ 2 * I.z t y ^ 4 ≤ 8 * Cs * I.smoothDensity t / I.size := by
  have hf := I.h.solves
  have hm := I.mem_open ht
  have hΛ := I.Λ_pos
  have hsz := I.size_pos
  have hnp := I.n_pos
  have he : dy (I.F.St P) t = fun y => (dy^[1] I.F.S) t y + P.α * (dy^[2] I.F.u) t y := funext (I.st_deriv ht)
  have hsm : ContDiff ℝ 1 (dy (I.F.St P) t) := by
    rw [he]
    exact (stage_tame_smooth hf.isOpen hf.tame_S hm 1 1).add (contDiff_const.mul (stage_tame_smooth hf.isOpen hf.tame_u hm 2 1))
  have e1 : deriv (dy (I.F.St P) t) = (dy^[2] (I.F.St P)) t := rfl
  have i1 : Integrable (fun y => dy (I.F.St P) t y ^ 2) volume := by
    rw [he]
    exact ((stage_tame_L2 hf.isOpen hf.tame_S hm 1).add ((stage_tame_L2 hf.isOpen hf.tame_u hm 2).scale P.α)).2
  have i2 := (I.st_second_L2 ht).2
  have h1 : (∫ y, dy (I.F.St P) t y ^ 2) ≤ Cs * I.Λ ^ 2 := by
    rw [I.Λ_sq]; exact hs.1 t ⟨I.ht₁.1.trans ht.1, ht.2⟩
  have h2 : (∫ y, (dy^[2] (I.F.St P)) t y ^ 2) ≤ I.smoothDensity t := by
    unfold smoothDensity sq
    have k1 : 0 ≤ ∫ y, dy (I.F.Ft P) t y ^ 2 := integral_nonneg fun y => sq_nonneg _
    have k2 : 0 ≤ ∫ y, I.F.src t y ^ 2 := integral_nonneg fun y => sq_nonneg _
    linarith
  have h3 : (dy (I.F.St P) t y ^ 2) ^ 2 ≤ 8 * (Cs * I.Λ ^ 2) * I.smoothDensity t := by
    refine opt_scale (sq_nonneg _) (by positivity) (I.smoothDensity_nonneg t) fun μ hμ => ?_
    have h4 := sobolev_scale (hsm.differentiable one_ne_zero) (hsm.continuous_deriv le_rfl) i1 (by rw [e1]; exact i2) hμ y
    rw [e1] at h4
    refine h4.trans ?_
    gcongr
  have h5 : I.z t y ^ 4 = (dy (I.F.St P) t y ^ 2) ^ 2 / I.Λ ^ 4 := by
    unfold z
    rw [div_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, pow_mul I.Λ 2 2]
  have h6 : I.Λ ^ 4 = I.Λ ^ 2 * I.Λ ^ 2 := by ring
  rw [h5]
  calc I.n ^ 2 * ((dy (I.F.St P) t y ^ 2) ^ 2 / I.Λ ^ 4) ≤ I.n ^ 2 * (8 * (Cs * I.Λ ^ 2) * I.smoothDensity t / I.Λ ^ 4) := by gcongr
    _ = 8 * Cs * I.smoothDensity t * (I.n ^ 2 / I.Λ ^ 2) := by rw [h6]; field_simp
    _ = _ := by rw [I.Λ_sq_size]; field_simp

end StageSlab

end StageWork

end

end DiffusionWaves
