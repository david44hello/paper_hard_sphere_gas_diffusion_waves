-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageBudgetAuxE

public import DiffusionWaves.Fluid.StageBudgetAuxD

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

/-- The same solution from the first time on. -/
def fromStart (I : StageSlab P C₀) : StageSlab P C₀ :=
  { I with
    t₁ := I.t₀
    ht₁ := ⟨le_rfl, I.h.lt⟩
    ht₂ := I.ht₂' }

/-- The integral over the slab is at most the integral from the start. -/
lemma late_le (I : StageSlab P C₀) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc I.t₀ I.t₂)) (h0 : ∀ t, 0 ≤ f t) :
    (∫ t in I.t₁..I.t₂, f t) ≤ ∫ t in I.t₀..I.t₂, f t := by
  have h1 := I.ht₁.1
  have h2 := I.ht₂.1
  have i1 : IntervalIntegrable f volume I.t₀ I.t₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1]
    exact hf.mono (Icc_subset_Icc le_rfl h2)
  have i2 : IntervalIntegrable f volume I.t₁ I.t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h2]
    exact hf.mono (Icc_subset_Icc h1 le_rfl)
  have h3 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h4 : 0 ≤ ∫ t in I.t₀..I.t₁, f t := intervalIntegral.integral_nonneg h1 fun t _ => h0 t
  linarith

lemma δ_le (I : StageSlab P C₀) : I.δ ≤ C₀ := by
  have h1 := I.h.Δ_int I.t₀ ⟨le_rfl, I.h.lt⟩ I.t₁ I.ht₁
  have h2 := I.h.Δ_int I.t₁ I.ht₁ I.t₂ I.ht₂'
  have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h4 : 0 ≤ ∫ t in I.t₀..I.t₁, I.Δ t := intervalIntegral.integral_nonneg I.ht₁.1 fun t _ => I.h.Δ_nonneg t
  have h5 := I.h.Δ_le I.t₂ I.ht₂'
  unfold δ
  linarith

/-- The constant of the bound for the integral in time. -/
def timeC (C S Cs Cm : ℝ) : ℝ :=
  4 * C * S + 4 * C * S ^ 2 + C + 2 * Cm + 2 * C + Cm + Cs + 90 * Cs * (5 * C * S ^ 2 + 2 * C) + Cm + Cs + 8 * Cs ^ 3

/-- The arithmetic of the bound. -/
lemma time_arith {n s q C₀ S Cs Cm A1 A2 B0 B1 MS MT MP MQ SD : ℝ} (hnp : 0 < n) (hsz : 0 < s) (hq0 : 0 ≤ q) (hC : 1 ≤ C₀) (hCs : 0 < Cs)
    (hCm : 0 < Cm) (hn1 : n ≤ 1) (hS1 : 1 ≤ S) (hS : s ≤ S) (hδS : q ≤ S) (hns : n ^ 2 ≤ s ∧ q * n ≤ s) (nA1 : 0 ≤ A1) (nA2 : 0 ≤ A2)
    (nB0 : 0 ≤ B0) (nB1 : 0 ≤ B1) (bA1 : A1 ≤ C₀ * (q ^ 2 + s ^ 2)) (bA2 : A2 + B0 + B1 ≤ C₀ * s ^ 2) (bMS : MS ≤ Cm)
    (bMT : MT ≤ Cm * (n ^ 2 * s)) (bMP : MP ≤ Cm) (bMQ : MQ ≤ Cs * n ^ 4) (bSD : SD ≤ Cs * (n ^ 2 * s)) :
    (n + s + n / (q + s) + 90 * Cs * s) * A1 + (1 / s + 90 * Cs / s) * A2 + (1 / s + 90 * Cs * s) * B0 + 90 * Cs / s * B1 +
      n * (q + s) * MS + 1 / n ^ 2 * MT + 1 / n ^ 2 * MQ + s * MP + (n ^ 2 / (n ^ 2 * s) + 8 * Cs ^ 2 / s) * SD ≤ timeC C₀ S Cs Cm * s := by
  have hC0 : 0 < C₀ := by linarith
  have hρ' : 0 < q + s := by linarith
  have bA1' : A1 ≤ C₀ * (q + s) ^ 2 := bA1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC0.le)
  have hnρ : n * (q + s) ≤ 2 * s := by nlinarith [hns.2]
  have hρS : q + s ≤ 2 * S := by linarith
  have hS0 : 0 < S := by linarith
  have z1 : n * A1 ≤ 4 * C₀ * S * s := by
    calc n * A1 ≤ n * (C₀ * (q + s) ^ 2) := by gcongr
      _ = C₀ * (q + s) * (n * (q + s)) := by ring
      _ ≤ C₀ * (2 * S) * (2 * s) := by gcongr
      _ = _ := by ring
  have z2 : s * A1 ≤ 4 * C₀ * S ^ 2 * s := by
    calc s * A1 ≤ s * (C₀ * (q + s) ^ 2) := by gcongr
      _ ≤ s * (C₀ * (2 * S) ^ 2) := by gcongr
      _ = _ := by ring
  have z3 : n / (q + s) * A1 ≤ 2 * C₀ * s := by
    calc n / (q + s) * A1 ≤ n / (q + s) * (C₀ * (q + s) ^ 2) := by gcongr
      _ = C₀ * (n * (q + s)) := by field_simp
      _ ≤ C₀ * (2 * s) := by gcongr
      _ = _ := by ring
  have z4 : 1 / s * (A2 + B0 + B1) ≤ C₀ * s := by
    calc 1 / s * (A2 + B0 + B1) ≤ 1 / s * (C₀ * s ^ 2) := by gcongr
      _ = _ := by field_simp
  have z5 : s * B0 ≤ C₀ * S ^ 2 * s := by
    have h1 : B0 ≤ C₀ * s ^ 2 := by linarith
    calc s * B0 ≤ s * (C₀ * s ^ 2) := by gcongr
      _ ≤ s * (C₀ * S ^ 2) := by gcongr
      _ = _ := by ring
  have z6 : n * (q + s) * MS ≤ 2 * Cm * s := by
    calc n * (q + s) * MS ≤ n * (q + s) * Cm := by gcongr
      _ ≤ 2 * s * Cm := by gcongr
      _ = _ := by ring
  have z7 : 1 / n ^ 2 * MT ≤ Cm * s := by
    calc 1 / n ^ 2 * MT ≤ 1 / n ^ 2 * (Cm * (n ^ 2 * s)) := by gcongr
      _ = _ := by field_simp
  have z8 : 1 / n ^ 2 * MQ ≤ Cs * s := by
    calc 1 / n ^ 2 * MQ ≤ 1 / n ^ 2 * (Cs * n ^ 4) := by gcongr
      _ = Cs * n ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact hns.1
  have z9 : s * MP ≤ Cm * s := by rw [mul_comm Cm]; gcongr
  have z10 : 1 / s * SD ≤ Cs * s := by
    calc 1 / s * SD ≤ 1 / s * (Cs * (n ^ 2 * s)) := by gcongr
      _ = Cs * n ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact hns.1
  have e0 : n ^ 2 / (n ^ 2 * s) = 1 / s := by field_simp
  rw [e0]
  have nA2' : 0 ≤ 1 / s * A2 := by positivity
  have nB0' : 0 ≤ 1 / s * B0 := by positivity
  have nB1' : 0 ≤ 1 / s * B1 := by positivity
  have f1 : 90 * Cs * (s * A1 + 1 / s * (A2 + B0 + B1) + s * B0) ≤ 90 * Cs * (4 * C₀ * S ^ 2 * s + C₀ * s + C₀ * S ^ 2 * s) := by gcongr
  have f2 : 8 * Cs ^ 2 * (1 / s * SD) ≤ 8 * Cs ^ 2 * (Cs * s) := by gcongr
  have f3 : 0 ≤ 90 * Cs * (1 / s * B0) := by positivity
  have f4 : 0 ≤ Cs * C₀ * s := by positivity
  have g1 : (n + s + n / (q + s) + 90 * Cs * s) * A1 + (1 / s + 90 * Cs / s) * A2 + (1 / s + 90 * Cs * s) * B0 + 90 * Cs / s * B1 +
      n * (q + s) * MS + 1 / n ^ 2 * MT + 1 / n ^ 2 * MQ + s * MP + (1 / s + 8 * Cs ^ 2 / s) * SD =
      n * A1 + s * A1 + n / (q + s) * A1 + (1 / s * (A2 + B0 + B1) - 1 / s * B1) +
        (90 * Cs * (s * A1 + 1 / s * (A2 + B0 + B1) + s * B0) - 90 * Cs * (1 / s * B0)) + n * (q + s) * MS + 1 / n ^ 2 * MT + 1 / n ^ 2 * MQ +
        s * MP + (1 / s * SD + 8 * Cs ^ 2 * (1 / s * SD)) := by ring
  rw [g1]
  unfold timeC
  nlinarith

set_option maxHeartbeats 1600000 in
lemma time_bound (I : StageSlab P C₀) (hC : 1 ≤ C₀) (hn1 : I.n ≤ 1) (hn : C₀ * I.n ≤ 1 / 2) {S : ℝ} (hS1 : 1 ≤ S) (hS : I.size ≤ S)
    (hδS : Real.sqrt I.δ ≤ S) {D : ℝ} (hD : 0 < D) (hw : I.fromStart.Waves D) {Cs Cm : ℝ} (hCs : 0 < Cs) (hs : I.SmoothBound Cs)
    (hCm : 0 < Cm) (hm : I.MeetingBound Cm) :
    IntervalIntegrable (I.timeB Cs) volume I.t₁ I.t₂ ∧ (∫ t in I.t₁..I.t₂, I.timeB Cs t) ≤ timeC C₀ S Cs Cm * I.size := by
  have hnp := I.n_pos
  have hsz := I.size_pos
  have hρ := I.rho_pos
  have hC0 : 0 < C₀ := by linarith
  have hΛ := I.Λ_pos
  have h12 := I.ht₂.1
  have hsub : Icc I.t₁ I.t₂ ⊆ Icc I.t₀ I.t₂ := Icc_subset_Icc I.ht₁.1 le_rfl
  -- continuity from the start
  have cU1 : ContinuousOn (sq (I.F.absDU 1)) (Icc I.t₀ I.t₂) := I.fromStart.sqU_cont 1
  have cU2 : ContinuousOn (sq (I.F.absDU 2)) (Icc I.t₀ I.t₂) := I.fromStart.sqU_cont 2
  have cR0 : ContinuousOn (sq (I.F.absDR 0)) (Icc I.t₀ I.t₂) := I.fromStart.sqR_cont 0
  have cR1 : ContinuousOn (sq (I.F.absDR 1)) (Icc I.t₀ I.t₂) := I.fromStart.sqR_cont 1
  have cS : ContinuousOn I.mS (Icc I.t₀ I.t₂) := I.fromStart.mS_cont hD hw
  have cT : ContinuousOn I.mT (Icc I.t₀ I.t₂) := I.fromStart.mT_cont hD hw
  have cP : ContinuousOn I.mP (Icc I.t₀ I.t₂) := I.fromStart.mP_cont hD hw
  have cQ : ContinuousOn I.mQ (Icc I.t₀ I.t₂) := I.fromStart.mQ_cont
  have cD : ContinuousOn I.smoothDensity (Icc I.t₀ I.t₂) := I.smoothDensity_continuous_from_start hC0.le hn
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc I.t₀ I.t₂) → IntervalIntegrable f volume I.t₁ I.t₂ := fun h => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12]
    exact h.mono hsub
  have p0 : ∀ f : ℝ → ℝ → ℝ, ∀ t, 0 ≤ sq f t := fun f t => integral_nonneg fun y => sq_nonneg _
  obtain ⟨A1, hA1⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, sq (I.F.absDU 1) t := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, sq (I.F.absDU 2) t := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, sq (I.F.absDR 0) t := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, sq (I.F.absDR 1) t := ⟨_, rfl⟩
  obtain ⟨MS, hMS⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, I.mS t := ⟨_, rfl⟩
  obtain ⟨MT, hMT⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, I.mT t := ⟨_, rfl⟩
  obtain ⟨MP, hMP⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, I.mP t := ⟨_, rfl⟩
  obtain ⟨MQ, hMQ⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, I.mQ t := ⟨_, rfl⟩
  obtain ⟨SD, hSD⟩ : ∃ x, x = ∫ t in I.t₁..I.t₂, I.smoothDensity t := ⟨_, rfl⟩
  have hB : I.timeB Cs = fun t => (I.n + I.size + I.n / I.rho + 90 * Cs * I.size) * sq (I.F.absDU 1) t +
      (1 / I.size + 90 * Cs / I.size) * sq (I.F.absDU 2) t + (1 / I.size + 90 * Cs * I.size) * sq (I.F.absDR 0) t +
      (90 * Cs / I.size) * sq (I.F.absDR 1) t + (I.n * I.rho) * I.mS t + (1 / I.n ^ 2) * I.mT t + (1 / I.n ^ 2) * I.mQ t + I.size * I.mP t +
      (I.n ^ 2 / I.Λ ^ 2 + 8 * Cs ^ 2 / I.size) * I.smoothDensity t := by
    funext t
    unfold timeB jj
    ring
  have i1 := (ii cU1).const_mul (I.n + I.size + I.n / I.rho + 90 * Cs * I.size)
  have i2 := (ii cU2).const_mul (1 / I.size + 90 * Cs / I.size)
  have i3 := (ii cR0).const_mul (1 / I.size + 90 * Cs * I.size)
  have i4 := (ii cR1).const_mul (90 * Cs / I.size)
  have i5 := (ii cS).const_mul (I.n * I.rho)
  have i6 := (ii cT).const_mul (1 / I.n ^ 2)
  have i7 := (ii cQ).const_mul (1 / I.n ^ 2)
  have i8 := (ii cP).const_mul I.size
  have i9 := (ii cD).const_mul (I.n ^ 2 / I.Λ ^ 2 + 8 * Cs ^ 2 / I.size)
  have j2 := i1.add i2
  have j3 := j2.add i3
  have j4 := j3.add i4
  have j5 := j4.add i5
  have j6 := j5.add i6
  have j7 := j6.add i7
  have j8 := j7.add i8
  have j9 := j8.add i9
  have hval : (∫ t in I.t₁..I.t₂, I.timeB Cs t) = (I.n + I.size + I.n / I.rho + 90 * Cs * I.size) * A1 +
      (1 / I.size + 90 * Cs / I.size) * A2 + (1 / I.size + 90 * Cs * I.size) * B0 + (90 * Cs / I.size) * B1 + (I.n * I.rho) * MS +
      (1 / I.n ^ 2) * MT + (1 / I.n ^ 2) * MQ + I.size * MP + (I.n ^ 2 / I.Λ ^ 2 + 8 * Cs ^ 2 / I.size) * SD := by
    rw [hB, hA1, hA2, hB0, hB1, hMS, hMT, hMP, hMQ, hSD]
    have e := intervalIntegral.integral_add j8 i9
    have e8 := intervalIntegral.integral_add j7 i8
    have e7 := intervalIntegral.integral_add j6 i7
    have e6 := intervalIntegral.integral_add j5 i6
    have e5 := intervalIntegral.integral_add j4 i5
    have e4 := intervalIntegral.integral_add j3 i4
    have e3 := intervalIntegral.integral_add j2 i3
    have e2 := intervalIntegral.integral_add i1 i2
    rw [e, e8, e7, e6, e5, e4, e3, e2]
    simp only [intervalIntegral.integral_const_mul]
  refine ⟨by rw [hB]; exact j9, ?_⟩
  -- the bounds
  have hXI := I.XI_le_size
  have hδ := I.δ_nonneg
  have r1 := I.h.R1 I.t₁ I.ht₁ I.t₂ I.ht₂
  have r2 := I.h.R2_int I.t₁ I.ht₁ I.t₂ I.ht₂
  have bA1 : A1 ≤ C₀ * (I.δ + I.size ^ 2) := by
    rw [hA1]; exact r1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hXI) hC0.le)
  have bA2 : A2 + B0 + B1 ≤ C₀ * I.size ^ 2 := by
    have h1 := r2.trans (mul_le_mul_of_nonneg_left hXI hC0.le)
    have h2 := intervalIntegral.integral_add (ii cU2) (ii cR0)
    have h3 := intervalIntegral.integral_add ((ii cU2).add (ii cR0)) (ii cR1)
    rw [h3, h2, ← hA2, ← hB0, ← hB1] at h1
    exact h1
  have nn : ∀ {f : ℝ → ℝ}, (∀ t, 0 ≤ f t) → 0 ≤ ∫ t in I.t₁..I.t₂, f t := fun h => intervalIntegral.integral_nonneg h12 fun t _ => h t
  have nA1 : 0 ≤ A1 := hA1 ▸ nn (p0 _)
  have nA2 : 0 ≤ A2 := hA2 ▸ nn (p0 _)
  have nB0 : 0 ≤ B0 := hB0 ▸ nn (p0 _)
  have nB1 : 0 ≤ B1 := hB1 ▸ nn (p0 _)
  have qS : ∀ t, 0 ≤ I.mS t := fun t => integral_nonneg fun y => by positivity
  have qT : ∀ t, 0 ≤ I.mT t := fun t => integral_nonneg fun y => by positivity
  have qP : ∀ t, 0 ≤ I.mP t := fun t => integral_nonneg fun y => by positivity
  have qQ : ∀ t, 0 ≤ I.mQ t := fun t => integral_nonneg fun y => by positivity
  have bMS : MS ≤ Cm := by rw [hMS]; exact (I.late_le cS qS).trans hm.1
  have bMP : MP ≤ Cm := by rw [hMP]; exact (I.late_le cP qP).trans hm.2.1
  have bMT : MT ≤ Cm * (I.n ^ 2 * I.size) := by
    rw [hMT, ← I.Λ_sq_size, I.Λ_sq]; exact (I.late_le cT qT).trans hm.2.2
  have bMQ : MQ ≤ Cs * I.n ^ 4 := by rw [hMQ]; exact (I.late_le cQ qQ).trans hs.2.2
  have bSD : SD ≤ Cs * (I.n ^ 2 * I.size) := by
    rw [hSD, ← I.Λ_sq_size, I.Λ_sq]; exact (I.late_le cD I.smoothDensity_nonneg).trans hs.2.1
  have hq0 : 0 ≤ Real.sqrt I.δ := Real.sqrt_nonneg _
  have hqq : I.δ = Real.sqrt I.δ ^ 2 := (Real.sq_sqrt hδ).symm
  have hns : I.n ^ 2 ≤ I.size ∧ Real.sqrt I.δ * I.n ≤ I.size := by
    have ha := I.a_pos
    have h2 : 0 ≤ Real.sqrt I.δ * I.n := mul_nonneg hq0 hnp.le
    have h3 := sq_nonneg I.n
    unfold size
    constructor <;> linarith
  have bA1' : A1 ≤ C₀ * (Real.sqrt I.δ ^ 2 + I.size ^ 2) := by rw [← hqq]; exact bA1
  rw [hval, I.Λ_sq_size]
  exact time_arith hnp hsz hq0 hC hCs hCm hn1 hS1 hS hδS hns nA1 nA2 nB0 nB1 bA1' bA2 bMS bMT bMP bMQ bSD

end StageSlab

lemma stage_remainder_integral (B : StageSetup P C₀) :
    B.Uniform (fun L I => (∫ s in I.t₁..I.t₂, I.m s) ≤ L * I.X) := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  have hC : 1 ≤ C₀ := B.one
  have hS1 : (1 : ℝ) ≤ 2 + C₀ := by linarith
  unfold StageSetup.Uniform
  filter_upwards [hw, stage_budget_continuity B, eventually_ge_atTop C₀, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (StageSlab.pointC P C₀ D (2 + C₀) * StageSlab.timeC C₀ (2 + C₀) B.Cs B.Cm)] with L hW hc hLC hL hLK
  intro I hn hs
  have hnp := I.n_pos
  have hn1 : I.n ≤ 1 := hn.trans B.κ_mem.2.le
  have hsmall : C₀ * I.n ≤ 1 / 2 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
    have h₂ := mul_le_mul_of_nonneg_right hLC I.n_pos.le
    have h₃ := mul_nonneg hL.le I.n_pos.le
    nlinarith only [h₁, h₂, h₃]
  have hsq : Real.sqrt I.δ ≤ C₀ := by
    rw [Real.sqrt_le_left (by linarith)]
    exact I.δ_le.trans (by nlinarith)
  have hsz : I.size ≤ 2 + C₀ := by
    have h1 := I.a_le_n
    have h2 : Real.sqrt I.δ * I.n ≤ C₀ := (mul_le_mul hsq hn1 hnp.le (by linarith)).trans (by linarith)
    have h3 : I.n ^ 2 ≤ 1 := pow_le_one₀ hnp.le hn1
    unfold StageSlab.size
    linarith
  have hwI := hW I hn hs
  have hwJ := hW I.fromStart hn hs
  obtain ⟨hi, hb⟩ := I.time_bound hC hn1 hsmall hS1 hsz (hsq.trans (by linarith)) hD hwJ B.Cs_pos (B.smooth I hn) B.Cm_pos (B.meet I hn)
  have hK : 0 ≤ StageSlab.pointC P C₀ D (2 + C₀) := by
    have := P.α_pos
    unfold StageSlab.pointC; positivity
  have im : IntervalIntegrable I.m volume I.t₁ I.t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le I.ht₂.1]
    exact (hc I hn hs).2
  have h1 : (∫ s in I.t₁..I.t₂, I.m s) ≤ ∫ s in I.t₁..I.t₂, I.n ^ 18 * (StageSlab.pointC P C₀ D (2 + C₀) * I.timeB B.Cs s) :=
    intervalIntegral.integral_mono_on I.ht₂.1 im ((hi.const_mul _).const_mul _)
      fun t ht => I.m_time hC hn1 hsmall hS1 hsz hD hwI B.Cs_pos (B.smooth I hn) ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  refine h1.trans ?_
  have hXe : I.X = I.n ^ 18 * I.size := rfl
  have hsp := I.size_pos
  calc I.n ^ 18 * (StageSlab.pointC P C₀ D (2 + C₀) * ∫ s in I.t₁..I.t₂, I.timeB B.Cs s)
      ≤ I.n ^ 18 * (StageSlab.pointC P C₀ D (2 + C₀) * (StageSlab.timeC C₀ (2 + C₀) B.Cs B.Cm * I.size)) := by gcongr
    _ = (StageSlab.pointC P C₀ D (2 + C₀) * StageSlab.timeC C₀ (2 + C₀) B.Cs B.Cm) * I.X := by rw [hXe]; ring
    _ ≤ L * I.X := mul_le_mul_of_nonneg_right hLK I.X_nonneg

end StageWork

end

end DiffusionWaves
