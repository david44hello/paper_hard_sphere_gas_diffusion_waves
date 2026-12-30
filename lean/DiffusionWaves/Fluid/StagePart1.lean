-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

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

structure StageSlab (P : FluidPar) (C₀ : ℝ) where
  t₀ : ℝ
  b : ℝ
  N₀ : ℝ
  N : ℝ → ℝ
  Δ : ℝ → ℝ
  F : Flow
  h : NearBounds P C₀ t₀ b N₀ N Δ F
  t₁ : ℝ
  t₂ : ℝ
  ht₁ : t₁ ∈ Ico t₀ b
  ht₂ : t₂ ∈ Ico t₁ b

namespace StageSlab

def n (I : StageSlab P C₀) := I.N I.t₂

def a (I : StageSlab P C₀) := I.N I.t₁

def δ (I : StageSlab P C₀) := ∫ s in I.t₁..I.t₂, I.Δ s

def X (I : StageSlab P C₀) :=
  I.n ^ 18 * (I.a + Real.sqrt I.δ * I.n + I.n ^ 2)

def Λ (I : StageSlab P C₀) :=
  Real.sqrt (Lam2 I.a I.n I.δ)

def times (I : StageSlab P C₀) := Icc I.t₁ I.t₂

def Y (I : StageSlab P C₀) := I.F.Y P

lemma ht₂' (I : StageSlab P C₀) : I.t₂ ∈ Ico I.t₀ I.b :=
  ⟨I.ht₁.1.trans I.ht₂.1, I.ht₂.2⟩

lemma a_pos (I : StageSlab P C₀) : 0 < I.a :=
  I.h.N₀_pos.trans_le (I.h.N₀_le _ I.ht₁)

lemma n_pos (I : StageSlab P C₀) : 0 < I.n :=
  I.h.N₀_pos.trans_le (I.h.N₀_le _ I.ht₂')

lemma a_le_n (I : StageSlab P C₀) : I.a ≤ I.n :=
  I.h.N_mono I.ht₁ I.ht₂' I.ht₂.1

lemma δ_nonneg (I : StageSlab P C₀) : 0 ≤ I.δ := by
  exact intervalIntegral.integral_nonneg I.ht₂.1
    (fun s _ => I.h.Δ_nonneg s)

lemma X_nonneg (I : StageSlab P C₀) : 0 ≤ I.X := by
  have ha := I.a_pos
  have hn := I.n_pos
  unfold X
  positivity

lemma Y_nonneg (I : StageSlab P C₀) (t : ℝ) : 0 ≤ I.Y t := by
  unfold Y Flow.Y
  exact integral_nonneg (fun y => by positivity)

lemma Λ_pos (I : StageSlab P C₀) : 0 < I.Λ := by
  have ha := I.a_pos
  have hn := I.n_pos
  have hd := I.δ_nonneg
  unfold Λ Lam2
  rw [← Real.sqrt_eq_rpow]
  positivity

def SmoothBound (I : StageSlab P C₀) (C : ℝ) : Prop :=
  (∀ t ∈ Icc I.t₀ I.t₂,
    sq (dy (I.F.St P)) t ≤ C * Lam2 I.a I.n I.δ) ∧
  (∫ s in I.t₀..I.t₂,
    (sq (dy^[2] (I.F.St P)) s + sq (dy (I.F.Ft P)) s + sq I.F.src s)) ≤
      C * Lam2 I.a I.n I.δ ∧
  (∫ s in I.t₀..I.t₂, ∫ y, I.F.absDU 1 s y ^ 2 * I.F.J s y ^ 2) ≤
    C * I.n ^ 4

def MeetingBound (I : StageSlab P C₀) (C : ℝ) : Prop :=
  (∫ s in I.t₀..I.t₂, ∫ y,
    I.F.S s y ^ 2 * (I.F.rp P s y ^ 2 + I.F.rm P s y ^ 2)) ≤ C ∧
  (∫ s in I.t₀..I.t₂, ∫ y,
    I.F.rp P s y ^ 2 * I.F.rm P s y ^ 2) ≤ C ∧
  (∫ s in I.t₀..I.t₂, ∫ y,
    dy (I.F.St P) s y ^ 2 *
      (I.F.rp P s y ^ 2 + I.F.rm P s y ^ 2)) ≤
        C * Lam2 I.a I.n I.δ

end StageSlab

structure StageSetup (P : FluidPar) (C₀ : ℝ) where
  one : 1 ≤ C₀
  ρ : ℝ
  ρ_pos : 0 < ρ
  G : ℝ
  η : ℝ → ℝ → ℝ
  ξ : ℝ → ℝ → ℝ
  entropy : IsPlusEntropy P 20 ρ G η ξ
  Cs : ℝ
  Cs_pos : 0 < Cs
  Cm : ℝ
  Cm_pos : 0 < Cm
  κ : ℝ
  κ_mem : κ ∈ Ioo (0 : ℝ) 1
  smooth : ∀ I : StageSlab P C₀, I.n ≤ κ → I.SmoothBound Cs
  meet : ∀ I : StageSlab P C₀, I.n ≤ κ → I.MeetingBound Cm

lemma stageSetup_nonempty (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    Nonempty (StageSetup P C₀) := by
  obtain ⟨ρ, hρ, G, η, ξ, hη⟩ :=
    exists_plusEntropy P (q := 20) (by decide) (by decide)
  obtain ⟨Cs, hCs, κs, hκs, hs⟩ := entropy_smooth P hC₀
  obtain ⟨Cm, hCm, κm, hκm, hm⟩ := meetings P hC₀
  refine ⟨{
    one := hC₀
    ρ := ρ
    ρ_pos := hρ
    G := G
    η := η
    ξ := ξ
    entropy := hη
    Cs := Cs
    Cs_pos := hCs
    Cm := Cm
    Cm_pos := hCm
    κ := min κs κm
    κ_mem := ⟨lt_min hκs.1 hκm.1, (min_le_left _ _).trans_lt hκs.2⟩
    smooth := ?_
    meet := ?_
  }⟩
  · intro I hn
    exact hs I.t₀ I.b I.N₀ I.N I.Δ I.F I.h I.t₁ I.ht₁ I.t₂ I.ht₂
      (hn.trans (min_le_left _ _))
  · intro I hn
    exact hm I.t₀ I.b I.N₀ I.N I.Δ I.F I.h I.t₁ I.ht₁ I.t₂ I.ht₂
      (hn.trans (min_le_right _ _))

def StageSetup.Uniform (B : StageSetup P C₀)
    (R : ℝ → StageSlab P C₀ → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ I : StageSlab P C₀,
    I.n ≤ B.κ → I.n ≤ 1 / (7 * L) → R L I

/- Step 1. Small terms. -/

structure Charge where
  err : ℝ
  diss : ℝ
  rem : ℝ

namespace Charge

def join (u v : Charge) : Charge :=
  ⟨u.err + v.err, u.diss + v.diss, u.rem + v.rem⟩

def direct (x : ℝ) : Charge :=
  ⟨|x|, 0, |x|⟩

def product (x y : ℝ) : Charge :=
  ⟨|x * y|, x ^ 2, y ^ 2⟩

def multiple (n x : ℝ) : Charge :=
  ⟨n * x ^ 2, x ^ 2, 0⟩

def Small (u : Charge) (θ : ℝ) : Prop :=
  θ * u.err ≤ θ ^ 2 * u.diss + u.rem

lemma small_join {u v : Charge} {θ : ℝ}
    (hu : u.Small θ) (hv : v.Small θ) : (u.join v).Small θ := by
  unfold Small at *
  simp only [join, mul_add]
  linarith only [hu, hv]

lemma small_direct (x : ℝ) {θ : ℝ} (hθ : θ ≤ 1) :
    (direct x).Small θ := by
  unfold Small direct
  simp only [mul_zero, zero_add]
  exact mul_le_of_le_one_left (abs_nonneg x) hθ

lemma small_product (x y : ℝ) (θ : ℝ) :
    (product x y).Small θ := by
  unfold Small product
  simp only [abs_mul]
  have h := sq_nonneg (θ * |x| - |y|)
  have h' : 0 ≤ θ ^ 2 * |x| ^ 2 + |y| ^ 2 := by positivity
  have h'' : 2 * (θ * (|x| * |y|)) ≤ θ ^ 2 * |x| ^ 2 + |y| ^ 2 := by
    nlinarith only [h]
  rw [sq_abs, sq_abs] at h'' h'
  linarith only [h'', h']

lemma small_multiple (x : ℝ) {n θ : ℝ}
    (hθ : 0 ≤ θ) (hn : n ≤ θ) : (multiple n x).Small θ := by
  unfold Small multiple
  simp only [add_zero]
  have h := mul_le_mul_of_nonneg_left hn hθ
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  nlinarith only [h']

end Charge

structure StagePoint where
  n : ℝ
  Λ : ℝ
  p : ℝ
  m : ℝ
  dp : ℝ
  dm : ℝ
  S : ℝ
  U : ℝ
  U₂ : ℝ
  R : ℝ
  J : ℝ
  src : ℝ
  z : ℝ
  g : ℝ
  u₂ : ℝ

namespace StagePoint

def r (v : StagePoint) := |v.p| + |v.m|

def termA (v : StagePoint) : Charge :=
  Charge.direct
    (v.n ^ 19 * v.U * v.J + v.n ^ 18 * v.U * v.R +
      v.n ^ 18 * v.U₂ * v.J + v.n ^ 19 * |v.src|)

def termB (v : StagePoint) : Charge :=
  Charge.direct (v.n * v.r ^ 19 * |v.S| * v.U)

def termC' (v : StagePoint) (a da : ℝ) : Charge :=
  (Charge.product (a ^ 9 * da) (a ^ 9 * v.z * v.Λ)).join
    (Charge.direct (a ^ 18 * da * v.u₂))

def termC (v : StagePoint) : Charge :=
  (v.termC' v.p v.dp).join (v.termC' v.m v.dm)

def termD' (v : StagePoint) (a da : ℝ) : Charge :=
  Charge.product (a ^ 9 * da) (a ^ 8 * v.U * v.J)

def termD (v : StagePoint) : Charge :=
  (v.termD' v.p v.dp).join (v.termD' v.m v.dm)

def termE (v : StagePoint) : Charge :=
  ((Charge.product (v.z * v.r ^ 10) (v.z * v.r ^ 9 * v.J)).join
    (Charge.direct (v.z ^ 2 * v.r ^ 18 * v.U * v.J))).join
      (Charge.multiple v.n (v.z * v.r ^ 10))

def termF' (v : StagePoint) (a b : ℝ) : Charge :=
  Charge.product (v.z * a ^ 10) (v.Λ * a ^ 9 * b)

def termF (v : StagePoint) : Charge :=
  (v.termF' v.p v.m).join (v.termF' v.m v.p)

def termG (v : StagePoint) : Charge :=
  Charge.product (v.z * v.r ^ 10) (v.g * v.r ^ 9 * (v.r + v.J))

def termH (v : StagePoint) : Charge :=
  Charge.product (v.z * v.r ^ 10) (v.z ^ 3 * v.r ^ 9 * v.J)

def total (v : StagePoint) : Charge :=
  ((((((v.termA.join v.termB).join v.termC).join v.termD).join
    v.termE).join v.termF).join v.termG).join v.termH

lemma small_a (v : StagePoint) {θ : ℝ} (hθ : θ ≤ 1) :
    v.termA.Small θ := by
  exact Charge.small_direct _ hθ

lemma small_b (v : StagePoint) {θ : ℝ} (hθ : θ ≤ 1) :
    v.termB.Small θ := by
  exact Charge.small_direct _ hθ

lemma small_c (v : StagePoint) {θ : ℝ} (hθ : θ ≤ 1) :
    v.termC.Small θ := by
  exact Charge.small_join
    (Charge.small_join (Charge.small_product _ _ _) (Charge.small_direct _ hθ))
    (Charge.small_join (Charge.small_product _ _ _) (Charge.small_direct _ hθ))

lemma small_d (v : StagePoint) (θ : ℝ) :
    v.termD.Small θ := by
  exact Charge.small_join (Charge.small_product _ _ _) (Charge.small_product _ _ _)

lemma small_e (v : StagePoint) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1) (hn : v.n ≤ θ) :
    v.termE.Small θ := by
  exact Charge.small_join
    (Charge.small_join (Charge.small_product _ _ _) (Charge.small_direct _ hθ))
    (Charge.small_multiple _ hθ₀ hn)

lemma small_f (v : StagePoint) (θ : ℝ) :
    v.termF.Small θ := by
  exact Charge.small_join (Charge.small_product _ _ _) (Charge.small_product _ _ _)

lemma small_g (v : StagePoint) (θ : ℝ) :
    v.termG.Small θ := by
  exact Charge.small_product _ _ _

lemma small_h (v : StagePoint) (θ : ℝ) :
    v.termH.Small θ := by
  exact Charge.small_product _ _ _

lemma small_total (v : StagePoint) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1) (hn : v.n ≤ θ) :
    v.total.Small θ := by
  exact Charge.small_join
    (Charge.small_join
      (Charge.small_join
        (Charge.small_join
          (Charge.small_join
            (Charge.small_join
              (Charge.small_join (v.small_a hθ) (v.small_b hθ))
              (v.small_c hθ))
            (v.small_d θ))
          (v.small_e hθ₀ hθ hn))
        (v.small_f θ))
      (v.small_g θ))
    (v.small_h θ)

end StagePoint

namespace StageSlab

def z (I : StageSlab P C₀) (t y : ℝ) :=
  |dy (I.F.St P) t y| / I.Λ

def g (I : StageSlab P C₀) (t y : ℝ) :=
  Real.sqrt
    ((dy^[2] (I.F.St P)) t y ^ 2 +
      dy (I.F.Ft P) t y ^ 2 + I.F.src t y ^ 2) / I.Λ

def point (I : StageSlab P C₀) (t y : ℝ) : StagePoint where
  n := I.n
  Λ := I.Λ
  p := I.F.rp P t y
  m := I.F.rm P t y
  dp := dy (I.F.rp P) t y
  dm := dy (I.F.rm P) t y
  S := I.F.S t y
  U := I.F.absDU 1 t y
  U₂ := I.F.absDU 2 t y
  R := I.F.absDR 0 t y
  J := I.F.J t y
  src := I.F.src t y
  z := I.z t y
  g := I.g t y
  u₂ := P.α * (dy^[2] I.F.u) t y

def e (I : StageSlab P C₀) (t : ℝ) :=
  ∫ y, (I.point t y).total.err

def d (I : StageSlab P C₀) (t : ℝ) :=
  ∫ y, (I.point t y).total.diss

def m (I : StageSlab P C₀) (t : ℝ) :=
  ∫ y, (I.point t y).total.rem

def k (I : StageSlab P C₀) (t : ℝ) :=
  ∫ y, I.g t y ^ 2

def cost (I : StageSlab P C₀) (t : ℝ) :=
  I.e t + I.k t * (I.Y t + I.X)

def SpaceIntegrable (I : StageSlab P C₀) : Prop :=
  ∀ t ∈ I.times,
    Integrable (fun y => (I.point t y).total.err) volume ∧
    Integrable (fun y => (I.point t y).total.diss) volume ∧
    Integrable (fun y => (I.point t y).total.rem) volume

lemma small_integral (I : StageSlab P C₀) (hi : I.SpaceIntegrable)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1) (hn : I.n ≤ θ)
    (t : ℝ) (ht : t ∈ I.times) :
    θ * I.e t ≤ θ ^ 2 * I.d t + I.m t := by
  obtain ⟨he, hd, hm⟩ := hi t ht
  have hp : ∀ y : ℝ,
      θ * (I.point t y).total.err ≤
        θ ^ 2 * (I.point t y).total.diss + (I.point t y).total.rem := by
    intro y
    exact StagePoint.small_total (I.point t y) hθ₀ hθ hn
  have h := integral_mono (he.const_mul θ)
    ((hd.const_mul (θ ^ 2)).add hm) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (hd.const_mul (θ ^ 2)) hm,
    integral_const_mul, integral_const_mul] at h
  exact h

lemma k_nonneg (I : StageSlab P C₀) (t : ℝ) : 0 ≤ I.k t := by
  exact integral_nonneg (fun y => sq_nonneg _)

lemma m_nonneg (I : StageSlab P C₀) (t : ℝ) : 0 ≤ I.m t := by
  apply integral_nonneg
  intro y
  simp only [StagePoint.total, StagePoint.termA, StagePoint.termB,
    StagePoint.termC, StagePoint.termC', StagePoint.termD, StagePoint.termD',
    StagePoint.termE, StagePoint.termF, StagePoint.termF', StagePoint.termG,
    StagePoint.termH, Charge.join, Charge.direct, Charge.product, Charge.multiple]
  positivity

end StageSlab

def StagePrimitive (I : StageSlab P C₀) (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ p : ℝ → ℝ, p I.t₁ = 0 ∧
    ∀ t ∈ I.times, HasDerivAt p (f t) t ∧ 0 ≤ p t ∧ p t ≤ M

def StageBudget (L : ℝ) (I : StageSlab P C₀) : Prop :=
  I.SpaceIntegrable ∧ StagePrimitive I I.k L ∧ StagePrimitive I I.m (L * I.X)

def StageL2 (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ Integrable (fun x => f x ^ 2) volume

namespace StageL2

lemma add {f g : ℝ → ℝ} (hf : StageL2 f) (hg : StageL2 g) :
    StageL2 (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hi := (hf.2.add hg.2).const_mul (2 : ℝ)
  apply hi.mono'
  · exact ((hf.1.add hg.1).pow_const 2).aestronglyMeasurable
  · filter_upwards with x
    change ‖(f x + g x) ^ 2‖ ≤ 2 * (f x ^ 2 + g x ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x + g x))]
    nlinarith only [sq_nonneg (f x - g x)]

lemma abs {f : ℝ → ℝ} (hf : StageL2 f) :
    StageL2 (fun x => |f x|) := by
  refine ⟨hf.1.abs, ?_⟩
  simpa only [sq_abs] using hf.2

lemma scale {f : ℝ → ℝ} (hf : StageL2 f) (c : ℝ) :
    StageL2 (fun x => c * f x) := by
  refine ⟨measurable_const.mul hf.1, ?_⟩
  simpa only [mul_pow] using hf.2.const_mul (c ^ 2)

end StageL2

lemma stage_tame_diff {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hf : Tame J f) {t : ℝ} (ht : t ∈ J) :
    Differentiable ℝ (f t) := by
  intro y
  have hm : (t, y) ∈ J ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  have hd := (hf.1.differentiableOn (by simp)).differentiableAt
    ((hJ.prod isOpen_univ).mem_nhds hm)
  have hp : DifferentiableAt ℝ (fun x : ℝ => (t, x)) y := by
    fun_prop
  exact hd.comp y hp

lemma stage_tame_L2 {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hf : Tame J f) {t : ℝ} (ht : t ∈ J)
    (j : ℕ) : StageL2 ((dy^[j] f) t) := by
  obtain ⟨C, hC⟩ := hf.2 0 j {t} (singleton_subset_iff.mpr ht)
    isCompact_singleton
  refine ⟨?_, ?_⟩
  · cases j with
    | zero =>
      exact (stage_tame_diff hJ hf ht).continuous.measurable
    | succ j =>
      rw [Function.iterate_succ_apply']
      exact measurable_deriv _
  · simpa only [Function.iterate_zero_apply] using
      (hC t (mem_singleton _)).1

namespace StageSlab

lemma mem_near (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    t ∈ Ico I.t₀ I.b :=
  ⟨I.ht₁.1.trans ht.1, ht.2.trans_lt I.ht₂.2⟩

lemma mem_open (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    t ∈ Ioo (I.t₀ - 1) I.b := by
  have h := I.mem_near ht
  exact ⟨by linarith [h.1], h.2⟩

lemma N_le (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    I.N t ≤ I.n :=
  I.h.N_mono (I.mem_near ht) I.ht₂' ht.2

lemma U_bound (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    {t : ℝ} (ht : t ∈ I.times) (y : ℝ) :
    I.F.absU t y ≤ C₀ * I.n ∧ I.F.absDU 1 t y ≤ C₀ * I.n := by
  obtain ⟨hu, hd⟩ := I.h.U_le t (I.mem_near ht) y
  have h := mul_le_mul_of_nonneg_left (I.N_le ht) hC
  exact ⟨hu.trans h, hd.trans h⟩

lemma U_L2 (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (j : ℕ) : StageL2 (I.F.absDU j t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hp := (stage_tame_L2 hs.isOpen hs.tame_p h j).abs
  have hu := (stage_tame_L2 hs.isOpen hs.tame_u h j).abs
  have hw₁ := (stage_tame_L2 hs.isOpen hs.tame_w₁ h j).abs
  have hw₂ := (stage_tame_L2 hs.isOpen hs.tame_w₂ h j).abs
  have hS := (stage_tame_L2 hs.isOpen hs.tame_S h j).abs
  exact (((hp.add hu).add hw₁).add hw₂).add hS

lemma absU_L2 (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    StageL2 (I.F.absU t) := by
  have h : I.F.absU t = I.F.absDU 0 t := by
    funext y
    simp only [Flow.absDU, Function.iterate_zero_apply, Flow.absU]
  rw [h]
  exact I.U_L2 ht 0

lemma st_deriv (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (y : ℝ) :
    dy (I.F.St P) t y =
      dy I.F.S t y + P.α * (dy^[2] I.F.u) t y := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hS := (stage_tame_diff hs.isOpen hs.tame_S h y).hasDerivAt
  have hu' : ContDiff ℝ (⊤ : ℕ∞) (I.F.u t) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hm : (t, x) ∈ Ioo (I.t₀ - 1) I.b ×ˢ (univ : Set ℝ) := ⟨h, mem_univ _⟩
    have hu := hs.tame_u.1.contDiffAt ((hs.isOpen.prod isOpen_univ).mem_nhds hm)
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (t, x)) x := by fun_prop
    exact hu.comp x hp
  have hdu : DifferentiableAt ℝ (deriv (I.F.u t)) y :=
    ((contDiff_infty_iff_deriv.1 hu').2.differentiable (by simp)) y
  exact (hS.add (hdu.hasDerivAt.const_mul P.α)).deriv

lemma z_L2 (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    StageL2 (I.z t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hS := stage_tame_L2 hs.isOpen hs.tame_S h 1
  have hu := stage_tame_L2 hs.isOpen hs.tame_u h 2
  have hz := (hS.add (hu.scale P.α)).abs.scale I.Λ⁻¹
  have heq : I.z t = fun y =>
      I.Λ⁻¹ * |(dy^[1] I.F.S) t y + P.α * (dy^[2] I.F.u) t y| := by
    funext y
    unfold z
    rw [I.st_deriv ht y, div_eq_mul_inv, mul_comm]
    rfl
  rw [heq]
  exact hz

lemma Λ_sq (I : StageSlab P C₀) :
    I.Λ ^ 2 = Lam2 I.a I.n I.δ := by
  have ha := I.a_pos
  have hn := I.n_pos
  have hd := I.δ_nonneg
  apply Real.sq_sqrt
  unfold Lam2
  rw [← Real.sqrt_eq_rpow]
  positivity

lemma z_mass (I : StageSlab P C₀) {C : ℝ}
    (hs : I.SmoothBound C) {t : ℝ} (ht : t ∈ I.times) :
    (∫ y, I.z t y ^ 2) ≤ C := by
  have h := hs.1 t ⟨I.ht₁.1.trans ht.1, ht.2⟩
  have heq : (∫ y, I.z t y ^ 2) =
      sq (dy (I.F.St P)) t / I.Λ ^ 2 := by
    simp only [z, div_pow, sq_abs, sq, integral_div]
  rw [heq, div_le_iff₀ (pow_pos I.Λ_pos 2), I.Λ_sq]
  exact h

def size (I : StageSlab P C₀) :=
  I.a + Real.sqrt I.δ * I.n + I.n ^ 2

lemma size_pos (I : StageSlab P C₀) : 0 < I.size := by
  have ha := I.a_pos
  have hn := I.n_pos
  unfold size
  positivity

lemma XI_le_size (I : StageSlab P C₀) :
    XI I.t₀ I.N₀ I.N I.δ I.t₁ I.t₂ ≤ I.size ^ 2 := by
  have ha := I.a_pos
  have hn := I.n_pos
  have hd := I.δ_nonneg
  have hs := Real.sqrt_nonneg I.δ
  have hδ : (Real.sqrt I.δ * I.n) ^ 2 = I.n ^ 2 * I.δ := by
    rw [mul_pow, Real.sq_sqrt hd, mul_comm]
  have hstart : (if I.t₁ = I.t₀ then I.N₀ ^ 4 else I.N I.t₁ ^ 2) ≤
      I.a ^ 2 := by
    split
    · have h₀ := I.h.N₀_pos
      have h₁ := I.h.N₀_lt
      have h₂ : I.N₀ ^ 2 ≤ I.a := by
        have h₃ : I.N₀ ≤ I.a := I.h.N₀_le _ I.ht₁
        nlinarith
      have h₃ := pow_le_pow_left₀ (sq_nonneg I.N₀) h₂ 2
      nlinarith only [h₃]
    · exact le_rfl
  have h₁ : 0 ≤ I.a * (Real.sqrt I.δ * I.n) := by positivity
  have h₂ : 0 ≤ (I.a + Real.sqrt I.δ * I.n) * I.n ^ 2 := by positivity
  have h₃ : 0 ≤ I.n ^ 4 := by positivity
  unfold XI size
  change (if I.t₁ = I.t₀ then I.N₀ ^ 4 else I.N I.t₁ ^ 2) +
    I.n ^ 2 * I.δ ≤ _
  nlinarith only [hstart, hδ, h₁, h₂, h₃]

lemma DU_sq_bound (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    {t : ℝ} (ht : t ∈ I.times) :
    sq (I.F.absDU 1) t ≤ C₀ * I.size ^ 2 := by
  have h := I.h.R2_sup I.t₁ I.ht₁ I.t₂ I.ht₂ t ht
  have h₂ : 0 ≤ sq (I.F.absDU 2) t :=
    integral_nonneg (fun y => sq_nonneg _)
  have hR : 0 ≤ sq (I.F.absDR 0) t :=
    integral_nonneg (fun y => sq_nonneg _)
  have hx := mul_le_mul_of_nonneg_left I.XI_le_size hC
  change _ ≤ C₀ * XI I.t₀ I.N₀ I.N I.δ I.t₁ I.t₂ at h
  linarith only [h, h₂, hR, hx]

end StageSlab

end StageWork

end

end DiffusionWaves
