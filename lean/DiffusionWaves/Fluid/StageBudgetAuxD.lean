-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageBudgetAuxC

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

/-- The first parameter of the bound for the size. -/
def rho (I : StageSlab P C₀) : ℝ := Real.sqrt I.δ + I.size

lemma rho_pos (I : StageSlab P C₀) : 0 < I.rho := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) I.size_pos

/-- The function of `(t, y)` that bounds all remainders. -/
def major (I : StageSlab P C₀) (Cs t y : ℝ) : ℝ :=
  let p := I.F.rp P t y
  let m := I.F.rm P t y
  let U := I.F.absDU 1 t y
  I.n * U ^ 2 + I.size * U ^ 2 + (I.F.absDU 2 t y ^ 2 + I.F.absDR 0 t y ^ 2) / I.size + I.n * I.rho * (I.F.S t y ^ 2 * (p ^ 2 + m ^ 2)) +
    I.n * U ^ 2 / I.rho + dy (I.F.St P) t y ^ 2 * (p ^ 2 + m ^ 2) / I.n ^ 2 + U ^ 2 * I.F.J t y ^ 2 / I.n ^ 2 + I.z t y ^ 2 * I.jj t +
      I.size * (p ^ 2 * m ^ 2) + I.n ^ 2 * I.g t y ^ 2 + I.z t y ^ 2 * (8 * Cs * I.smoothDensity t / I.size)

/-- The constant of the bound at one point. -/
def pointC (P : FluidPar) (C D S : ℝ) : ℝ :=
  3 * C * S + (2 * D) ^ 18 + 4 * D ^ 16 + 4 * (D ^ 19 * P.α) + 2 * (2 * D) ^ 18 + (2 * D) ^ 18 * (2 * D + 2 * C) ^ 2 + (2 * D) ^ 18 * (2 * C) ^ 2

lemma rem_point (I : StageSlab P C₀) (hC : 1 ≤ C₀) (hn1 : I.n ≤ 1) (hn : C₀ * I.n ≤ 1 / 2) {S : ℝ} (hS1 : 1 ≤ S) (hS : I.size ≤ S)
    {D : ℝ} (hD : 0 < D) (hw : I.Waves D) {Cs : ℝ} (hCs : 0 < Cs) (hs : I.SmoothBound Cs) {t : ℝ} (ht : t ∈ I.times) (y : ℝ) :
    (I.point t y).total.rem ≤ I.n ^ 18 * (pointC P C₀ D S * I.major Cs t y) := by
  have hnp := I.n_pos
  have hsz := I.size_pos
  have hρ := I.rho_pos
  have hC0 : 0 < C₀ := by linarith
  have hα := P.α_pos
  have hsol := I.h.solves
  have hm := I.mem_open ht
  obtain ⟨p, hp⟩ : ∃ p, p = I.F.rp P t y := ⟨_, rfl⟩
  obtain ⟨m, hmm⟩ : ∃ m, m = I.F.rm P t y := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = I.F.absDU 1 t y := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂d⟩ : ∃ U, U = I.F.absDU 2 t y := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ U, U = I.F.absDR 0 t y := ⟨_, rfl⟩
  have hJd : I.F.J t y = U + R := by rw [hUd, hRd]; rfl
  have wp := (hw t ht true).2 y
  have wm := (hw t ht false).2 y
  simp only [wave, if_true, Bool.false_eq_true, if_false] at wp wm
  rw [← hp, ← hUd] at wp
  rw [← hmm, ← hUd] at wm
  have hU0 : 0 ≤ U := by rw [hUd]; unfold Flow.absDU; positivity
  have hU₂0 : 0 ≤ U₂ := by rw [hU₂d]; unfold Flow.absDU; positivity
  have hR0 : 0 ≤ R := by rw [hRd]; unfold Flow.absDR; positivity
  have hsrc : |I.F.src t y| ≤ C₀ * (U * (U + R)) := by
    have h := I.h.src_le t (I.mem_near ht) y
    rwa [hJd, ← hUd] at h
  have hu₂ : |P.α * (dy^[2] I.F.u) t y| ≤ P.α * U₂ := by
    rw [abs_mul, abs_of_pos hα, hU₂d]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    unfold Flow.absDU
    have h1 := abs_nonneg ((dy^[2] I.F.p') t y)
    have h3 := abs_nonneg ((dy^[2] I.F.w₁) t y)
    have h4 := abs_nonneg ((dy^[2] I.F.w₂) t y)
    have h5 := abs_nonneg ((dy^[2] I.F.S) t y)
    linarith
  have hUn : U ≤ C₀ * I.n := by rw [hUd]; exact (I.U_bound hC0.le ht y).2
  have hRn : R ≤ C₀ * I.n := by
    rw [hRd]; exact (I.h.R_le t (I.mem_near ht) y).trans (mul_le_mul_of_nonneg_left (I.N_le ht) hC0.le)
  have hJ0 : 0 ≤ U + R := by positivity
  have hJn : U + R ≤ 2 * C₀ * I.n := by linarith
  have hr0 : 0 ≤ |p| + |m| := by positivity
  have hr : |p| + |m| ≤ 2 * D * I.n := by linarith [wp.2.1, wm.2.1]
  have hz0 : 0 ≤ I.z t y := div_nonneg (abs_nonneg _) I.Λ_pos.le
  have hzΛ : (I.z t y * I.Λ) ^ 2 = dy (I.F.St P) t y ^ 2 := by
    unfold z
    rw [div_mul_cancel₀ _ I.Λ_pos.ne', sq_abs]
  have hjj : (U + R) ^ 2 ≤ I.jj t := by rw [← hJd]; exact I.J_sup ht y
  have tA := rem_a hnp hn1 hsz hS hS1 hC hU0 hU₂0 hR0 hsrc
  have tB := rem_b (Z := I.F.S t y) hnp hρ hD hU0 hr
  have tC1 := rem_c (q := I.z t y * I.Λ) hnp hsz hD hα hU0 hU₂0 wp.2.1 wp.2.2 hu₂
  have tC2 := rem_c (q := I.z t y * I.Λ) hnp hsz hD hα hU0 hU₂0 wm.2.1 wm.2.2 hu₂
  have tD1 := rem_d (U := U) (J := U + R) hnp hD wp.2.1
  have tD2 := rem_d (U := U) (J := U + R) hnp hD wm.2.1
  have tE := rem_e (z := I.z t y) hr0 hr hU0 (le_add_of_nonneg_right hR0) hjj
  have tF1 := rem_f (b := m) hnp hD wp.2.1 I.Λ_sq_size
  have tF2 := rem_f (b := p) hnp hD wm.2.1 I.Λ_sq_size
  have tG := rem_g (g := I.g t y) hnp hD hC0 hr0 hr hJ0 hJn
  have tH := rem_h hnp hD hC0 hr0 hr hJ0 hJn (I.z_sup hC0.le hn hCs hs ht y)
  rw [hzΛ] at tC1 tC2
  have hsd := I.smoothDensity_nonneg t
  have hjj0 : 0 ≤ I.jj t := (sq_nonneg _).trans hjj
  obtain ⟨b, hb⟩ : ∃ b, b = 8 * Cs * I.smoothDensity t / I.size := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  rw [← hb] at tH
  -- the eleven parts of the bound
  obtain ⟨x1, h1⟩ : ∃ x, x = I.n * U ^ 2 := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ x, x = I.size * U ^ 2 := ⟨_, rfl⟩
  obtain ⟨x3, h3⟩ : ∃ x, x = (U₂ ^ 2 + R ^ 2) / I.size := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ x, x = I.n * I.rho * (I.F.S t y ^ 2 * (p ^ 2 + m ^ 2)) := ⟨_, rfl⟩
  obtain ⟨x5, h5⟩ : ∃ x, x = I.n * U ^ 2 / I.rho := ⟨_, rfl⟩
  obtain ⟨x6, h6⟩ : ∃ x, x = dy (I.F.St P) t y ^ 2 * (p ^ 2 + m ^ 2) / I.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨x7, h7⟩ : ∃ x, x = U ^ 2 * (U + R) ^ 2 / I.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨x8, h8⟩ : ∃ x, x = I.z t y ^ 2 * I.jj t := ⟨_, rfl⟩
  obtain ⟨x9, h9⟩ : ∃ x, x = I.size * (p ^ 2 * m ^ 2) := ⟨_, rfl⟩
  obtain ⟨x10, h10⟩ : ∃ x, x = I.n ^ 2 * I.g t y ^ 2 := ⟨_, rfl⟩
  obtain ⟨x11, h11⟩ : ∃ x, x = I.z t y ^ 2 * b := ⟨_, rfl⟩
  have g1 : 0 ≤ x1 := by rw [h1]; positivity
  have g2 : 0 ≤ x2 := by rw [h2]; positivity
  have g3 : 0 ≤ x3 := by rw [h3]; positivity
  have g4 : 0 ≤ x4 := by rw [h4]; positivity
  have g5 : 0 ≤ x5 := by rw [h5]; positivity
  have g6 : 0 ≤ x6 := by rw [h6]; positivity
  have g7 : 0 ≤ x7 := by rw [h7]; positivity
  have g8 : 0 ≤ x8 := by rw [h8]; positivity
  have g9 : 0 ≤ x9 := by rw [h9]; positivity
  have g10 : 0 ≤ x10 := by rw [h10]; positivity
  have g11 : 0 ≤ x11 := by rw [h11]; positivity
  have hU2s : U₂ ^ 2 / I.size ≤ x3 := by
    rw [h3]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg R)) hsz.le
  have hmaj : I.major Cs t y = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 := by
    simp only [major, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hb, hJd, hp, hmm, hUd, hU₂d, hRd]
  have hrem : (I.point t y).total.rem =
      |(I.n ^ 19 * U * (U + R) + I.n ^ 18 * U * R + I.n ^ 18 * U₂ * (U + R) + I.n ^ 19 * (|I.F.src t y|) : ℝ)| +
      |I.n * (|p| + |m|) ^ 19 * |I.F.S t y| * U| +
      (((p ^ 9 * (I.z t y * I.Λ)) ^ 2 + |p ^ 18 * dy (I.F.rp P) t y * (P.α * (dy^[2] I.F.u) t y)|) +
        ((m ^ 9 * (I.z t y * I.Λ)) ^ 2 + |m ^ 18 * dy (I.F.rm P) t y * (P.α * (dy^[2] I.F.u) t y)|)) +
      ((p ^ 8 * U * (U + R)) ^ 2 + (m ^ 8 * U * (U + R)) ^ 2) +
      ((I.z t y * (|p| + |m|) ^ 9 * (U + R)) ^ 2 + |I.z t y ^ 2 * (|p| + |m|) ^ 18 * U * (U + R)|) +
      ((I.Λ * p ^ 9 * m) ^ 2 + (I.Λ * m ^ 9 * p) ^ 2) + (I.g t y * (|p| + |m|) ^ 9 * ((|p| + |m|) + (U + R))) ^ 2 +
      (I.z t y ^ 3 * (|p| + |m|) ^ 9 * (U + R)) ^ 2 := by
    rw [hp, hmm, hU₂d, ← hJd, hUd, hRd]
    simp only [StagePoint.total, StagePoint.termA, StagePoint.termB, StagePoint.termC, StagePoint.termC', StagePoint.termD, StagePoint.termD',
      StagePoint.termE, StagePoint.termF, StagePoint.termF', StagePoint.termG, StagePoint.termH, StagePoint.r, Charge.join, Charge.direct,
      Charge.product, Charge.multiple, point, add_zero]
    ring_nf
  have hn18 : 0 ≤ I.n ^ 18 := by positivity
  have hD16 : 0 ≤ D ^ 16 := by positivity
  have k1 : 0 ≤ D ^ 19 * P.α := by positivity
  have k2 : 0 ≤ (2 * D) ^ 18 := by positivity
  have k3 : 0 ≤ (2 * D) ^ 18 * (2 * D + 2 * C₀) ^ 2 := by positivity
  have k4 : 0 ≤ (2 * D) ^ 18 * (2 * C₀) ^ 2 := by positivity
  have k5 : 0 ≤ 3 * C₀ * S := by positivity
  have hsum : (I.point t y).total.rem ≤ I.n ^ 18 * (3 * C₀ * S * (x1 + x2 + x3) + (2 * D) ^ 18 * (x4 + x5) + D ^ 16 * x6 + 2 * (D ^ 19 * P.α * (x2 + x3)) +
      2 * (D ^ 16 * x7) + (2 * D) ^ 18 * (2 * x8) + 2 * (D ^ 16 * x9) + (2 * D) ^ 18 * (2 * D + 2 * C₀) ^ 2 * x10 + (2 * D) ^ 18 * (2 * C₀) ^ 2 * x11) := by
    have q1 : I.n ^ 18 * (D ^ 19 * P.α * (I.size * U ^ 2 + U₂ ^ 2 / I.size)) ≤ I.n ^ 18 * (D ^ 19 * P.α * (x2 + x3)) := by
      rw [h2]; gcongr
    have q2 : x6 = dy (I.F.St P) t y ^ 2 * p ^ 2 / I.n ^ 2 + dy (I.F.St P) t y ^ 2 * m ^ 2 / I.n ^ 2 := by rw [h6]; ring
    have q3 : x9 = I.size * (m ^ 2 * p ^ 2) := by rw [h9]; ring
    rw [hrem]
    rw [← h1, ← h2, ← h3] at tA
    rw [← h4, ← h5] at tB
    rw [mul_add] at tC1 tC2
    rw [← h7] at tD1 tD2
    rw [← h8, mul_pow (2 * D)] at tE
    rw [← h9] at tF1
    rw [← q3] at tF2
    rw [← h10] at tG
    rw [← h11] at tH
    rw [q2]
    linarith
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hn18)
  rw [hmaj]
  unfold pointC
  obtain ⟨T, hT⟩ : ∃ T, T = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 := ⟨_, rfl⟩
  rw [← hT]
  have e1 : 3 * C₀ * S * (x1 + x2 + x3) ≤ 3 * C₀ * S * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) k5
  have e2 : (2 * D) ^ 18 * (x4 + x5) ≤ (2 * D) ^ 18 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) k2
  have e3 : D ^ 16 * (x6 + 2 * x7 + 2 * x9) ≤ D ^ 16 * (2 * T) := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hD16
  have e4 : D ^ 19 * P.α * (x2 + x3) ≤ D ^ 19 * P.α * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) k1
  have e5 : (2 * D) ^ 18 * x8 ≤ (2 * D) ^ 18 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) k2
  have e6 : (2 * D) ^ 18 * (2 * D + 2 * C₀) ^ 2 * x10 ≤ (2 * D) ^ 18 * (2 * D + 2 * C₀) ^ 2 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) k3
  have e7 : (2 * D) ^ 18 * (2 * C₀) ^ 2 * x11 ≤ (2 * D) ^ 18 * (2 * C₀) ^ 2 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) k4
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have e8 : 0 ≤ D ^ 16 * T := mul_nonneg hD16 hT0
  have e9 : 0 ≤ D ^ 19 * P.α * T := mul_nonneg k1 hT0
  linarith

end StageSlab

end StageWork

end

end DiffusionWaves
