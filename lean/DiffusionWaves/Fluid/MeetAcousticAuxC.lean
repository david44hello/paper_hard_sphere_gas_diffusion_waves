-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetingsPart3

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.LinearCombination

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

namespace AcousticAux

/-- Smooth near each point of a set in the plane. -/
def PlaneSmooth (U : Set (ℝ × ℝ)) (v : MeetField) : Prop :=
  ∀ z ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry v) z

lemma PlaneSmooth.first {U : Set (ℝ × ℝ)} {v : MeetField}
    (hv : PlaneSmooth U v) (ho : IsOpen U) : PlaneSmooth U (dt v) := by
  intro z hz
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry v)) z :=
    (hv z hz).fderiv_right (by simp)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => fderiv ℝ (Function.uncurry v) w (1, 0)) z :=
    hf.clm_apply contDiffAt_const
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with w hw
  exact (meet_partial_t (t := w.1) (y := w.2)
    ((hv w hw).differentiableAt (by simp))).deriv

lemma PlaneSmooth.second {U : Set (ℝ × ℝ)} {v : MeetField}
    (hv : PlaneSmooth U v) (ho : IsOpen U) : PlaneSmooth U (dy v) := by
  intro z hz
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry v)) z :=
    (hv z hz).fderiv_right (by simp)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => fderiv ℝ (Function.uncurry v) w (0, 1)) z :=
    hf.clm_apply contDiffAt_const
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with w hw
  exact (meet_partial_y (t := w.1) (y := w.2)
    ((hv w hw).differentiableAt (by simp))).deriv

/-- The mixed second derivatives agree. -/
lemma PlaneSmooth.commute {U : Set (ℝ × ℝ)} {v : MeetField}
    (hv : PlaneSmooth U v) (ho : IsOpen U) {a b : ℝ} (hz : (a, b) ∈ U) :
    dy (dt v) a b = dt (dy v) a b := by
  let B := fderiv ℝ (Function.uncurry v)
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) B (a, b) :=
    (hv _ hz).fderiv_right (by simp)
  have hb := (hf.differentiableAt (by simp)).hasFDerivAt
  have he₁ : HasDerivAt (fun s : ℝ => (s, b)) (1, 0) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  have he₂ : HasDerivAt (fun x : ℝ => (a, x)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have h₁ : HasDerivAt (fun s => B (s, b) (0, 1))
      (fderiv ℝ B (a, b) (1, 0) (0, 1)) a :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      a (hb.comp_hasDerivAt a he₁)
  have h₂ : HasDerivAt (fun x => B (a, x) (1, 0))
      (fderiv ℝ B (a, b) (0, 1) (1, 0)) b :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      b (hb.comp_hasDerivAt b he₂)
  have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b), z ∈ U := ho.mem_nhds hz
  have hy : (fun s => dy v s b) =ᶠ[𝓝 a] fun s => B (s, b) (0, 1) := by
    filter_upwards [he₁.continuousAt.eventually hn] with s hs
    exact (meet_partial_y ((hv _ hs).differentiableAt (by simp))).deriv
  have ht : (fun x => dt v a x) =ᶠ[𝓝 b] fun x => B (a, x) (1, 0) := by
    filter_upwards [he₂.continuousAt.eventually hn] with x hx
    exact (meet_partial_t ((hv _ hx).differentiableAt (by simp))).deriv
  have e₁ : dt (dy v) a b = fderiv ℝ B (a, b) (1, 0) (0, 1) :=
    (h₁.congr_of_eventuallyEq hy).deriv
  have e₂ : dy (dt v) a b = fderiv ℝ B (a, b) (0, 1) (1, 0) :=
    (h₂.congr_of_eventuallyEq ht).deriv
  rw [e₁, e₂]
  exact (hv _ hz).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- The chain rule along a curve in the plane. -/
lemma chain_curve {v : MeetField} {X Z : ℝ → ℝ} {X' Z' s : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (X s, Z s))
    (hX : HasDerivAt X X' s) (hZ : HasDerivAt Z Z' s) :
    HasDerivAt (fun r => v (X r) (Z r))
      (dt v (X s) (Z s) * X' + dy v (X s) (Z s) * Z') s := by
  have h : HasDerivAt (fun r => v (X r) (Z r))
      (fderiv ℝ (Function.uncurry v) (X s, Z s) (X', Z')) s := by
    have hc : HasDerivAt (fun r => (X r, Z r)) (X', Z') s := hX.prodMk hZ
    have hd : HasFDerivAt (Function.uncurry v)
        (fderiv ℝ (Function.uncurry v) (X s, Z s)) ((fun r => (X r, Z r)) s) :=
      hv.hasFDerivAt
    exact hd.comp_hasDerivAt s hc
  have e₁ : dt v (X s) (Z s) =
      fderiv ℝ (Function.uncurry v) (X s, Z s) (1, 0) := (meet_partial_t hv).deriv
  have e₂ : dy v (X s) (Z s) =
      fderiv ℝ (Function.uncurry v) (X s, Z s) (0, 1) := (meet_partial_y hv).deriv
  have e : fderiv ℝ (Function.uncurry v) (X s, Z s) (X', Z') =
      dt v (X s) (Z s) * X' + dy v (X s) (Z s) * Z' := by
    have hs : ((X', Z') : ℝ × ℝ) =
        X' • ((1 : ℝ), (0 : ℝ)) + Z' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hs, map_add, map_smul, map_smul, e₁, e₂, smul_eq_mul, smul_eq_mul]
    ring
  rw [← e]
  exact h

lemma plane_comp {v X Z : MeetField} {t y : ℝ}
    (hv : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry v) (X t y, Z t y))
    (hX : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry X) (t, y))
    (hZ : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Z) (t, y)) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun s x => v (X s x) (Z s x))) (t, y) :=
  ContDiffAt.comp (f := fun z : ℝ × ℝ => (X z.1 z.2, Z z.1 z.2)) (t, y) hv
    (hX.prodMk hZ)

/-- The flux of an entropy after the subtraction of the viscous part. -/
noncomputable def waveFlux (σ : ℝ) (η ξ X Z A B : MeetField) : MeetField :=
  fun s x => σ * (ξ (X s x) (Z s x) -
    (dt η (X s x) (Z s x) * A s x + dy η (X s x) (Z s x) * B s x))

lemma waveFlux_smooth {U : Set (ℝ × ℝ)} (ho : IsOpen U) {η ξ X Z A B : MeetField}
    (hη : PlaneSmooth U η) (hξ : PlaneSmooth U ξ) (σ : ℝ) {t y : ℝ}
    (hm : (X t y, Z t y) ∈ U)
    (hX : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry X) (t, y))
    (hZ : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Z) (t, y))
    (hA : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry A) (t, y))
    (hB : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry B) (t, y)) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (waveFlux σ η ξ X Z A B)) (t, y) :=
  contDiffAt_const.mul ((plane_comp (hξ _ hm) hX hZ).sub
    (((plane_comp (hη.first ho _ hm) hX hZ).mul hA).add
      ((plane_comp (hη.second ho _ hm) hX hZ).mul hB)))

/-- The balance law of an entropy. The number `σ` is the direction of the wave. -/
lemma wave_balance {U : Set (ℝ × ℝ)} (ho : IsOpen U) {I : Set ℝ}
    {η ξ X Z A B : MeetField}
    (hη : PlaneSmooth U η) (hξ : PlaneSmooth U ξ) {t y σ c E : ℝ} (ht : t ∈ I)
    (hX : MeetSmooth I X) (hZ : MeetSmooth I Z)
    (hA : MeetSmooth I A) (hB : MeetSmooth I B)
    (hm : (X t y, Z t y) ∈ U)
    (hf₁ : dt ξ (X t y) (Z t y) = c * dt η (X t y) (Z t y))
    (hf₂ : dy ξ (X t y) (Z t y) = -(c * dy η (X t y) (Z t y)))
    (e₁ : dt X t y + σ * (c * dy X t y - dy A t y) = E)
    (e₂ : dt Z t y - σ * (c * dy Z t y + dy B t y) = -E) :
    dt (fun s x => η (X s x) (Z s x)) t y + dy (waveFlux σ η ξ X Z A B) t y =
      (dt η (X t y) (Z t y) - dy η (X t y) (Z t y)) * E -
      σ * ((dt (dt η) (X t y) (Z t y) * dy X t y +
          dt (dy η) (X t y) (Z t y) * dy Z t y) * A t y +
        (dt (dy η) (X t y) (Z t y) * dy X t y +
          dy (dy η) (X t y) (Z t y) * dy Z t y) * B t y) := by
  have hXt : HasDerivAt (fun s => X s y) (dt X t y) t := (hX.diff_t ht y).hasDerivAt
  have hZt : HasDerivAt (fun s => Z s y) (dt Z t y) t := (hZ.diff_t ht y).hasDerivAt
  have hXy : HasDerivAt (X t) (dy X t y) y := (hX.diff_y ht y).hasDerivAt
  have hZy : HasDerivAt (Z t) (dy Z t y) y := (hZ.diff_y ht y).hasDerivAt
  have hAy : HasDerivAt (A t) (dy A t y) y := (hA.diff_y ht y).hasDerivAt
  have hBy : HasDerivAt (B t) (dy B t y) y := (hB.diff_y ht y).hasDerivAt
  have h₁ := chain_curve (v := η) (X := fun s => X s y) (Z := fun s => Z s y)
    ((hη _ hm).differentiableAt (by simp)) hXt hZt
  have h₂ := chain_curve (v := ξ) (X := X t) (Z := Z t)
    ((hξ _ hm).differentiableAt (by simp)) hXy hZy
  have h₃ := chain_curve (v := dt η) (X := X t) (Z := Z t)
    ((hη.first ho _ hm).differentiableAt (by simp)) hXy hZy
  have h₄ := chain_curve (v := dy η) (X := X t) (Z := Z t)
    ((hη.second ho _ hm).differentiableAt (by simp)) hXy hZy
  have h₅ := (h₂.sub ((h₃.mul hAy).add (h₄.mul hBy))).const_mul σ
  have d₁ : dt (fun s x => η (X s x) (Z s x)) t y = _ := h₁.deriv
  have d₂ : dy (waveFlux σ η ξ X Z A B) t y = _ := h₅.deriv
  rw [d₁, d₂, hη.commute ho hm, hf₁, hf₂]
  linear_combination dt η (X t y) (Z t y) * e₁ + dy η (X t y) (Z t y) * e₂

/-- The size of the terms on the right side of the balance law. -/
lemma wave_source_scalar {e₁ e₂ a₁ a₂ a₃ p q A B E σ X R U J G s M M₂ K L : ℝ}
    (hσ : |σ| = 1) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (he₁ : |e₁| ≤ M * |X|) (he₂ : |e₂| ≤ M * |X|)
    (ha₁ : |a₁| ≤ M₂) (ha₂ : |a₂| ≤ M₂) (ha₃ : |a₃| ≤ M₂)
    (hp : |p| ≤ 3 * U) (hq : |q| ≤ 3 * U)
    (hA : |A| ≤ L * J) (hB : |B| ≤ L * J)
    (hE : |E| ≤ K * (s * U + U * J)) (hX : |X| ≤ R) (hR : R ≤ 1)
    (hs : 0 ≤ s) (hU : 0 ≤ U) (hJ : U ≤ J) (hG : J ^ 2 ≤ 2 * G) :
    |(e₁ - e₂) * E - σ * ((a₁ * p + a₂ * q) * A + (a₂ * p + a₃ * q) * B)| ≤
      (4 * M * K + 24 * M₂ * L) * (G + s * R * U) := by
  have hJ₀ : 0 ≤ J := hU.trans hJ
  have hR₀ : 0 ≤ R := (abs_nonneg X).trans hX
  have hUJ : U * J ≤ 2 * G := by nlinarith only [mul_le_mul_of_nonneg_right hJ hJ₀, hG]
  have hUJ₀ : 0 ≤ U * J := mul_nonneg hU hJ₀
  have hG₀ : 0 ≤ G := by linarith only [hUJ, hUJ₀]
  have hsU : 0 ≤ s * R * U := by positivity
  have h₁ : |(e₁ - e₂) * E| ≤ 2 * M * K * (s * R * U + 2 * G) := by
    rw [abs_mul]
    have h : |e₁ - e₂| ≤ 2 * M * R := by
      have := abs_sub e₁ e₂
      linarith only [this, he₁, he₂, mul_le_mul_of_nonneg_left hX hM]
    calc
      _ ≤ (2 * M * R) * (K * (s * U + U * J)) :=
        mul_le_mul h hE (abs_nonneg _) (by positivity)
      _ = 2 * M * K * (s * R * U + R * (U * J)) := by ring
      _ ≤ 2 * M * K * (s * R * U + 2 * G) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hR hUJ₀, hUJ]
  have hpair : ∀ a b c : ℝ, |a| ≤ M₂ → |b| ≤ M₂ → |c| ≤ L * J →
      |(a * p + b * q) * c| ≤ 12 * M₂ * L * G := by
    intro a b c ha hb hc
    have h : |a * p + b * q| ≤ 6 * M₂ * U := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have i₁ := mul_le_mul ha hp (abs_nonneg _) hM₂
      have i₂ := mul_le_mul hb hq (abs_nonneg _) hM₂
      linarith only [i₁, i₂]
    rw [abs_mul]
    calc
      _ ≤ (6 * M₂ * U) * (L * J) :=
        mul_le_mul h hc (abs_nonneg _) (by positivity)
      _ = 6 * M₂ * L * (U * J) := by ring
      _ ≤ 6 * M₂ * L * (2 * G) := mul_le_mul_of_nonneg_left hUJ (by positivity)
      _ = 12 * M₂ * L * G := by ring
  have h₂ := hpair a₁ a₂ A ha₁ ha₂ hA
  have h₃ := hpair a₂ a₃ B ha₂ ha₃ hB
  have h₄ : |σ * ((a₁ * p + a₂ * q) * A + (a₂ * p + a₃ * q) * B)| ≤
      24 * M₂ * L * G := by
    rw [abs_mul, hσ, one_mul]
    refine (abs_add_le _ _).trans ?_
    linarith only [h₂, h₃]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₄).trans ?_)
  have i₁ : 0 ≤ M * K * (s * R * U) := by positivity
  have i₂ : 0 ≤ M₂ * L * (s * R * U) := by positivity
  linarith only [i₁, i₂]

end AcousticAux

end MeetWork

end DiffusionWaves
