-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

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

/-! ### The integrals in `y` -/

/-- `∫ S² (r_+² + r_-²)`. -/
def mS (I : StageSlab P C₀) (t : ℝ) : ℝ := ∫ y, I.F.S t y ^ 2 * (I.F.rp P t y ^ 2 + I.F.rm P t y ^ 2)

/-- `∫ r_+² r_-²`. -/
def mP (I : StageSlab P C₀) (t : ℝ) : ℝ := ∫ y, I.F.rp P t y ^ 2 * I.F.rm P t y ^ 2

/-- `∫ (∂_y S̃)² (r_+² + r_-²)`. -/
def mT (I : StageSlab P C₀) (t : ℝ) : ℝ := ∫ y, dy (I.F.St P) t y ^ 2 * (I.F.rp P t y ^ 2 + I.F.rm P t y ^ 2)

/-- `∫ |∂_y U|² J²`. -/
def mQ (I : StageSlab P C₀) (t : ℝ) : ℝ := ∫ y, I.F.absDU 1 t y ^ 2 * I.F.J t y ^ 2

lemma st_first_envelope (I : StageSlab P C₀) : StageEnvelope I.times (dy (I.F.St P)) := by
  have hs := I.h.solves
  have h := (I.tame_envelope hs.tame_S 1).add ((I.tame_envelope hs.tame_u 2).scale P.α)
  have he : ∀ t ∈ I.times, ∀ y, dy (I.F.St P) t y = (dy^[1] I.F.S) t y + P.α * (dy^[2] I.F.u) t y := fun t ht y => I.st_deriv ht y
  refine h.of_le (fun y => (h.cont y).congr fun t ht => he t ht y) fun t ht y => ?_
  rw [he t ht y]

lemma st_first_L2 (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) : StageL2 (dy (I.F.St P) t) := by
  have hs := I.h.solves
  have hm := I.mem_open ht
  have he : dy (I.F.St P) t = fun y => (dy^[1] I.F.S) t y + P.α * (dy^[2] I.F.u) t y := funext (I.st_deriv ht)
  rw [he]
  exact (stage_tame_L2 hs.isOpen hs.tame_S hm 1).add ((stage_tame_L2 hs.isOpen hs.tame_u hm 2).scale P.α)

lemma st_first_bdd (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) : StageBdd (dy (I.F.St P) t) := by
  obtain ⟨M, hM, h⟩ := I.st_first_envelope.bound
  exact ⟨(I.st_first_L2 ht).1, M, hM, h t ht⟩

lemma pair_sq (I : StageSlab P C₀) {f g : ℝ → ℝ} (hf : StageBdd f) (hg : StageL2 g) : Integrable (fun y => f y ^ 2 * g y ^ 2) volume :=
  (hf.mul_L2 hg).2.congr (Eventually.of_forall fun y => mul_pow _ _ _)

lemma pair_env {K : Set ℝ} {f g : ℝ → ℝ → ℝ} (hf : StageEnvelope K f) (hg : StageEnvelope K g) (hfb : ∀ t ∈ K, StageBdd (f t))
    (hgi : ∀ t ∈ K, StageL2 (g t)) : ContinuousOn (fun t => ∫ y, f t y ^ 2 * g t y ^ 2) K := by
  have h := (hf.mul hg).square.integral_continuous fun t ht => ((hfb t ht).mul_L2 (hgi t ht)).2
  refine h.congr fun t _ => ?_
  exact integral_congr_ae (Eventually.of_forall fun y => (mul_pow _ _ _).symm)

section facts

variable (I : StageSlab P C₀) {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
include hD hw

lemma waves_facts : (∀ t ∈ I.times, StageBdd (I.F.rp P t) ∧ StageBdd (I.F.rm P t) ∧ StageL2 (I.F.rp P t) ∧ StageL2 (I.F.rm P t)) ∧
    StageEnvelope I.times (I.F.rp P) ∧ StageEnvelope I.times (I.F.rm P) :=
  ⟨fun _ ht => ⟨I.wave_bdd hD hw ht true, I.wave_bdd hD hw ht false, I.wave_L2 hw ht true, I.wave_L2 hw ht false⟩,
    I.wave_envelope hw true, I.wave_envelope hw false⟩

lemma split_int {f : ℝ → ℝ} (hf : StageBdd f) {t : ℝ} (ht : t ∈ I.times) :
    Integrable (fun y => f y ^ 2 * (I.F.rp P t y ^ 2 + I.F.rm P t y ^ 2)) volume ∧
      (∫ y, f y ^ 2 * (I.F.rp P t y ^ 2 + I.F.rm P t y ^ 2)) = (∫ y, f y ^ 2 * I.F.rp P t y ^ 2) + ∫ y, f y ^ 2 * I.F.rm P t y ^ 2 := by
  obtain ⟨_, _, h1, h2⟩ := (I.waves_facts hD hw).1 t ht
  have i1 := I.pair_sq hf h1
  have i2 := I.pair_sq hf h2
  have he : (fun y => f y ^ 2 * (I.F.rp P t y ^ 2 + I.F.rm P t y ^ 2)) = fun y => f y ^ 2 * I.F.rp P t y ^ 2 + f y ^ 2 * I.F.rm P t y ^ 2 := by
    funext y; ring
  rw [he]
  exact ⟨i1.add i2, integral_add i1 i2⟩

lemma mS_cont : ContinuousOn I.mS I.times := by
  obtain ⟨h, e1, e2⟩ := I.waves_facts hD hw
  have hs := I.h.solves
  have eS := I.tame_envelope hs.tame_S 0
  have bS : ∀ t ∈ I.times, StageBdd (I.F.S t) := fun t ht => stage_tame_bdd hs.isOpen hs.tame_S (I.mem_open ht) 0
  refine ((pair_env eS e1 bS fun t ht => (h t ht).2.2.1).add (pair_env eS e2 bS fun t ht => (h t ht).2.2.2)).congr fun t ht => ?_
  exact (I.split_int hD hw (bS t ht) ht).2

lemma mT_cont : ContinuousOn I.mT I.times := by
  obtain ⟨h, e1, e2⟩ := I.waves_facts hD hw
  refine ((pair_env I.st_first_envelope e1 (fun t ht => I.st_first_bdd ht) fun t ht => (h t ht).2.2.1).add
    (pair_env I.st_first_envelope e2 (fun t ht => I.st_first_bdd ht) fun t ht => (h t ht).2.2.2)).congr fun t ht => ?_
  exact (I.split_int hD hw (I.st_first_bdd ht) ht).2

lemma mP_cont : ContinuousOn I.mP I.times := by
  obtain ⟨h, e1, e2⟩ := I.waves_facts hD hw
  exact pair_env e1 e2 (fun t ht => (h t ht).1) fun t ht => (h t ht).2.2.2

end facts

lemma mQ_cont (I : StageSlab P C₀) : ContinuousOn I.mQ I.times :=
  pair_env (I.U_envelope 1) I.J_envelope (fun _ ht => I.U_bdd ht 1) fun _ ht => I.J_L2 ht

lemma sqU_cont (I : StageSlab P C₀) (j : ℕ) : ContinuousOn (sq (I.F.absDU j)) I.times :=
  (I.U_envelope j).square.integral_continuous fun _ ht => (I.U_L2 ht j).2

lemma sqR_cont (I : StageSlab P C₀) (j : ℕ) : ContinuousOn (sq (I.F.absDR j)) I.times :=
  (I.R_envelope j).square.integral_continuous fun _ ht => (I.R_L2 ht j).2

/-- The bound for `m` at one time. -/
def timeB (I : StageSlab P C₀) (Cs t : ℝ) : ℝ :=
  I.n * sq (I.F.absDU 1) t + I.size * sq (I.F.absDU 1) t + (sq (I.F.absDU 2) t + sq (I.F.absDR 0) t) / I.size + I.n * I.rho * I.mS t +
    I.n * sq (I.F.absDU 1) t / I.rho + I.mT t / I.n ^ 2 + I.mQ t / I.n ^ 2 + Cs * I.jj t + I.size * I.mP t +
      I.n ^ 2 * (I.smoothDensity t / I.Λ ^ 2) + Cs * (8 * Cs * I.smoothDensity t / I.size)

lemma m_time (I : StageSlab P C₀) (hC : 1 ≤ C₀) (hn1 : I.n ≤ 1) (hn : C₀ * I.n ≤ 1 / 2) {S : ℝ} (hS1 : 1 ≤ S) (hS : I.size ≤ S)
    {D : ℝ} (hD : 0 < D) (hw : I.Waves D) {Cs : ℝ} (hCs : 0 < Cs) (hs : I.SmoothBound Cs) {t : ℝ} (ht : t ∈ I.times) :
    I.m t ≤ I.n ^ 18 * (pointC P C₀ D S * I.timeB Cs t) := by
  have hnp := I.n_pos
  have hsz := I.size_pos
  have hρ := I.rho_pos
  have hC0 : 0 < C₀ := by linarith
  have hα := P.α_pos
  have hsol := I.h.solves
  have hm := I.mem_open ht
  obtain ⟨w1, w2, w3, w4⟩ := (I.waves_facts hD hw).1 t ht
  have iU := (I.U_L2 ht 1).2
  have iU2 := (I.U_L2 ht 2).2
  have iR := (I.R_L2 ht 0).2
  have iS := I.split_int hD hw (stage_tame_bdd hsol.isOpen hsol.tame_S hm 0) ht
  have iT := I.split_int hD hw (I.st_first_bdd ht) ht
  have iQ := I.pair_sq (I.U_bdd ht 1) (I.J_L2 ht)
  have iP := I.pair_sq w1 w4
  have iz := (I.z_L2 ht).2
  obtain ⟨hg, hgk⟩ := I.g_L2_and_mass hC0.le hn ht
  have hzm := I.z_mass hs ht
  have hjj0 : 0 ≤ I.jj t := (sq_nonneg _).trans (I.J_sup ht 0)
  have hsd := I.smoothDensity_nonneg t
  have a1 := iU.const_mul I.n
  have a2 := iU.const_mul I.size
  have a3 := (iU2.add iR).div_const I.size
  have a4 := iS.1.const_mul (I.n * I.rho)
  have a5 := (iU.const_mul I.n).div_const I.rho
  have a6 := iT.1.div_const (I.n ^ 2)
  have a7 := iQ.div_const (I.n ^ 2)
  have a8 := iz.mul_const (I.jj t)
  have a9 := iP.const_mul I.size
  have a10 := hg.2.const_mul (I.n ^ 2)
  have a11 := iz.mul_const (8 * Cs * I.smoothDensity t / I.size)
  have hint : Integrable (I.major Cs t) volume ∧ (∫ y, I.major Cs t y) =
      I.n * sq (I.F.absDU 1) t + I.size * sq (I.F.absDU 1) t + (sq (I.F.absDU 2) t + sq (I.F.absDR 0) t) / I.size + I.n * I.rho * I.mS t +
        I.n * sq (I.F.absDU 1) t / I.rho + I.mT t / I.n ^ 2 + I.mQ t / I.n ^ 2 + (∫ y, I.z t y ^ 2) * I.jj t + I.size * I.mP t +
          I.n ^ 2 * I.k t + (∫ y, I.z t y ^ 2) * (8 * Cs * I.smoothDensity t / I.size) := by
    have b2 := a1.add a2
    have b3 := b2.add a3
    have b4 := b3.add a4
    have b5 := b4.add a5
    have b6 := b5.add a6
    have b7 := b6.add a7
    have b8 := b7.add a8
    have b9 := b8.add a9
    have b10 := b9.add a10
    have b11 := b10.add a11
    refine ⟨b11, ?_⟩
    have e := integral_add' b10 a11
    rw [integral_add' b9 a10, integral_add' b8 a9, integral_add' b7 a8, integral_add' b6 a7, integral_add' b5 a6, integral_add' b4 a5,
      integral_add' b3 a4, integral_add' b2 a3, integral_add' a1 a2] at e
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · have c3 : (∫ y, ((fun y => I.F.absDU 2 t y ^ 2) + fun y => I.F.absDR 0 t y ^ 2) y / I.size) =
          (sq (I.F.absDU 2) t + sq (I.F.absDR 0) t) / I.size := by
        rw [integral_div, integral_add' iU2 iR]; rfl
      rw [c3]
      simp only [integral_const_mul, integral_div, integral_mul_const]
      rfl
  have h1 : I.m t ≤ ∫ y, I.n ^ 18 * (pointC P C₀ D S * I.major Cs t y) :=
    integral_mono (I.space_integrable hC0.le hn hD hw t ht).2.2 ((hint.1.const_mul _).const_mul _)
      fun y => I.rem_point hC hn1 hn hS1 hS hD hw hCs hs ht y
  rw [integral_const_mul, integral_const_mul] at h1
  have hK : 0 ≤ pointC P C₀ D S := by unfold pointC; positivity
  refine h1.trans ?_
  have h2 : (∫ y, I.major Cs t y) ≤ I.timeB Cs t := by
    rw [hint.2, hgk]
    unfold timeB
    have h3 : (∫ y, I.z t y ^ 2) * I.jj t ≤ Cs * I.jj t := mul_le_mul_of_nonneg_right hzm hjj0
    have h4 : (∫ y, I.z t y ^ 2) * (8 * Cs * I.smoothDensity t / I.size) ≤ Cs * (8 * Cs * I.smoothDensity t / I.size) :=
      mul_le_mul_of_nonneg_right hzm (by positivity)
    linarith
  gcongr

end StageSlab

end StageWork

end

end DiffusionWaves
