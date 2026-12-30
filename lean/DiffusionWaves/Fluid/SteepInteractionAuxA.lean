-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepPart1

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

lemma steep_components {P : FluidPar} {F : Flow}
    {J : Set ℝ} {a b : ℝ} (h : F.Solves P J) (hsub : Icc a b ⊆ J) :
    (∀ j : ℕ, SteepL2 a b (F.absDU j)) ∧
    (∀ j : ℕ, SteepL2 a b (F.absDR j)) := by
  constructor
  · intro j
    have hp := steep_tame_l2 h.isOpen hsub h.tame_p j
    have hu := steep_tame_l2 h.isOpen hsub h.tame_u j
    have hw₁ := steep_tame_l2 h.isOpen hsub h.tame_w₁ j
    have hw₂ := steep_tame_l2 h.isOpen hsub h.tame_w₂ j
    have hS := steep_tame_l2 h.isOpen hsub h.tame_S j
    exact (((hp.abs.add hu.abs).add hw₁.abs).add hw₂.abs).add hS.abs
  · intro j
    have hu := steep_tame_l2 h.isOpen hsub h.tame_Ru j
    have hw₁ := steep_tame_l2 h.isOpen hsub h.tame_R₁ j
    have hw₂ := steep_tame_l2 h.isOpen hsub h.tame_R₂ j
    have hS := steep_tame_l2 h.isOpen hsub h.tame_RS j
    exact ((hu.abs.add hw₁.abs).add hw₂.abs).add hS.abs

noncomputable def steepMass (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  F.rp P t y ^ 2 + F.rm P t y ^ 2

noncomputable def steepDrag (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  (steepMixS P F t y + 2 * steepMixR P F t y + F.absDU 1 t y ^ 2) +
    (F.absDU 2 t y ^ 2 + F.absDR 0 t y ^ 2 + F.absDR 1 t y ^ 2)

lemma steep_mass_nonneg (P : FluidPar) (F : Flow) (t y : ℝ) :
    0 ≤ steepMass P F t y := by
  unfold steepMass
  positivity

lemma steep_drag_nonneg (P : FluidPar) (F : Flow) (t y : ℝ) :
    0 ≤ steepDrag P F t y := by
  unfold steepDrag steepMixS steepMixR
  positivity

lemma steep_mass_sq (P : FluidPar) (F : Flow) (t y : ℝ) :
    steepMass P F t y ^ 2 ≤ 2 * steepFourth P F t y := by
  unfold steepMass steepFourth
  linarith only [sq_nonneg (F.rp P t y ^ 2 - F.rm P t y ^ 2)]

lemma steep_slice_budget (P : FluidPar) {C₀ t₀ b N₀ T R : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} {η ξ : ℝ → ℝ → ℝ}
    (hR : 0 < R)
    (hw : ∀ (F : Flow) (t y : ℝ), 0 < F.p t y →
      F.rp P t y ^ 2 + F.rm P t y ^ 2 ≤ R * F.absU t y ^ 2)
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    (hT : T ∈ Ico t₀ b) (hreg : SteepRegular P F η ξ t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Integrable (steepDrag P F t) volume ∧
    (∫ y, steepDrag P F t y) ≤ steepLoss P F t ∧
    ∃ u : ℝ → ℝ, Integrable u volume ∧ (∫ y, u y) ≤ R * C₀ ∧
      ∀ y, steepMass P F t y ≤ u y := by
  have hsub : Icc t₀ T ⊆ Ioo (t₀ - 1) b := by
    intro s hs
    exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hT.2⟩
  obtain ⟨hdu, hdr⟩ := steep_components h.solves hsub
  have hU : SteepL2 t₀ T F.absU := hdu 0
  obtain ⟨_, hu⟩ := hU.bound
  obtain ⟨_, hd⟩ := (hdu 1).bound
  obtain ⟨_, hd₂⟩ := (hdu 2).bound
  obtain ⟨_, hr⟩ := (hdr 0).bound
  obtain ⟨_, hr₁⟩ := (hdr 1).bound
  have hi := hreg.mixS t ht
  have hm : Integrable (fun y => 2 * steepMixR P F t y) volume :=
    (hreg.mixR t ht).const_mul 2
  have hj := (hd t ht).1
  have hj₂ := (hd₂ t ht).1
  have hk := (hr t ht).1
  have hk₁ := (hr₁ t ht).1
  have ht' : t ∈ Ico t₀ b := ⟨ht.1, lt_of_le_of_lt ht.2 hT.2⟩
  have hA : Integrable (fun y => steepMixS P F t y + 2 * steepMixR P F t y) volume :=
    hi.add hm
  have hA' : Integrable (fun y => steepMixS P F t y + 2 * steepMixR P F t y +
      F.absDU 1 t y ^ 2) volume := hA.add hj
  have hB : Integrable (fun y => F.absDU 2 t y ^ 2 + F.absDR 0 t y ^ 2) volume :=
    hj₂.add hk
  have hB' : Integrable (fun y => F.absDU 2 t y ^ 2 + F.absDR 0 t y ^ 2 +
      F.absDR 1 t y ^ 2) volume := hB.add hk₁
  refine ⟨hA'.add hB', ?_, fun y => R * F.absU t y ^ 2,
    (hu t ht).1.const_mul R, ?_, ?_⟩
  · unfold steepDrag
    rw [integral_add hA' hB', integral_add hA hj, integral_add hi hm,
      integral_add hB hk₁, integral_add hj₂ hk, integral_const_mul]
    exact le_rfl
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.U_sq t ht') hR.le
  · intro y
    exact hw F t y (h.solves.p_pos t (hsub ht) y)

noncomputable def steepSide (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) (σ t y : ℝ) : ℝ :=
  steepPair P η ξ (F.p t y) (σ * F.u t y) (F.S t y)
    (σ * F.u t y + steepJump P (F.p t y))
    (σ * F.u t y - steepJump P (F.p t y))

lemma steep_side_sum (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) (t : ℝ) :
    steepDensity P F η ξ t = fun y =>
      steepSide P F η ξ 1 t y + steepSide P F η ξ (-1) t y := by
  funext y
  have h₁ : -F.rm P t y = -F.u t y + steepJump P (F.p t y) := by
    unfold Flow.rm steepJump
    ring
  have h₂ : -F.rp P t y = -F.u t y - steepJump P (F.p t y) := by
    unfold Flow.rp steepJump
    ring
  simp only [steepDensity, steepSide, one_mul, neg_one_mul, h₁, h₂]
  <;> rfl

/-- The fluxes and the one-sided primitive at a spatial point. -/
structure SteepTerms where
  z : ℝ
  A : ℝ
  e : ℝ
  f : ℝ
  J : ℝ
  H : ℝ
  R : ℝ
  W : ℝ
  zMean : ℝ
  aMean : ℝ
  jMean : ℝ
  source : ℝ

noncomputable def SteepTerms.potential (x : SteepTerms) : ℝ :=
  x.W * x.e

noncomputable def SteepTerms.density (x : SteepTerms) : ℝ :=
  x.z * x.f - x.A * x.e

noncomputable def SteepTerms.rate (x : SteepTerms) : ℝ :=
  (x.J - x.A + x.aMean - x.jMean + x.source) * x.e +
    (x.z - x.zMean) * (x.f - x.H) + x.W * x.R

structure SteepTermBounds (x : SteepTerms)
    (D B L m d G : ℝ) : Prop where
  z : |x.z| * Real.sqrt m ≤ D * (m + Real.sqrt d)
  e : |x.e| ≤ D * m
  f : |x.f| ≤ D * B * m
  J : |x.J| ≤ D * Real.sqrt d
  H : |x.H| ≤ D * Real.sqrt m * Real.sqrt d
  R : |x.R| ≤ D * d
  W : |x.W| ≤ D * L
  zMean : |x.zMean| ≤ D * L⁻¹
  aMean : |x.aMean| ≤ D * (L⁻¹) ^ 2
  jMean : |x.jMean| ≤ D * Real.sqrt G * L⁻¹
  source : |x.source| ≤ D * G

lemma steep_mul_abs {x y a b : ℝ}
    (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

noncomputable def steepCoeff (B L G : ℝ) : ℝ :=
  2 * G + B * L⁻¹ + 3 * (L⁻¹) ^ 2

lemma steep_term_potential {x : SteepTerms}
    {D B L m d G u : ℝ} (hL : 0 < L) (hmu : m ≤ u)
    (hx : SteepTermBounds x D B L m d G) :
    |x.potential| ≤ D ^ 2 * L * u := by
  unfold SteepTerms.potential
  refine (steep_mul_abs hx.W hx.e).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hmu
    (show 0 ≤ D ^ 2 * L by positivity)]

set_option maxHeartbeats 600000 in
lemma steep_term_error {x : SteepTerms}
    {D B L m d G : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hG : 0 ≤ G)
    (hx : SteepTermBounds x D B L m d G) :
    x.density - x.rate ≤ D ^ 2 *
      ((2 + L) * d + steepCoeff B L G * m + 2 * m * Real.sqrt d) := by
  have hzH : |x.z * x.H| ≤ D ^ 2 * (m + Real.sqrt d) * Real.sqrt d := by
    rw [abs_mul]
    calc
      _ ≤ |x.z| * (D * Real.sqrt m * Real.sqrt d) :=
        mul_le_mul_of_nonneg_left hx.H (abs_nonneg _)
      _ = (|x.z| * Real.sqrt m) * (D * Real.sqrt d) := by ring
      _ ≤ (D * (m + Real.sqrt d)) * (D * Real.sqrt d) :=
        mul_le_mul_of_nonneg_right hx.z (by positivity)
      _ = _ := by ring
  have hzH' : x.z * x.H ≤ D ^ 2 * (m * Real.sqrt d + d) := by
    have he : D ^ 2 * (m + Real.sqrt d) * Real.sqrt d =
        D ^ 2 * (m * Real.sqrt d + d) := by
      rw [mul_assoc, add_mul, ← pow_two, Real.sq_sqrt hd]
    exact (le_abs_self _).trans (hzH.trans he.le)
  have hmean : L⁻¹ * Real.sqrt m * Real.sqrt d ≤
      d + (L⁻¹) ^ 2 * m := by
    have hh := sq_nonneg (L⁻¹ * Real.sqrt m - Real.sqrt d)
    rw [sub_sq, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hd] at hh
    linarith only [hh, hd, show 0 ≤ (L⁻¹) ^ 2 * m by positivity]
  have hmH : |x.zMean * x.H| ≤ D ^ 2 * (d + (L⁻¹) ^ 2 * m) := by
    refine (steep_mul_abs hx.zMean hx.H).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hmean (sq_nonneg D)]
  have hj : Real.sqrt G * L⁻¹ ≤ G + (L⁻¹) ^ 2 := by
    have hh := sq_nonneg (Real.sqrt G - L⁻¹)
    rw [sub_sq, Real.sq_sqrt hG] at hh
    linarith only [hh, hG, sq_nonneg (L⁻¹)]
  have hje : |x.jMean * x.e| ≤ D ^ 2 * (G + (L⁻¹) ^ 2) * m := by
    refine (steep_mul_abs hx.jMean hx.e).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hj
      (show 0 ≤ D ^ 2 * m by positivity)]
  have h₁ := (abs_le.mp (steep_mul_abs hx.zMean hx.f)).2
  have h₂ := (abs_le.mp (steep_mul_abs hx.J hx.e)).1
  have h₃ := (abs_le.mp (steep_mul_abs hx.aMean hx.e)).1
  have h₄ := (abs_le.mp (steep_mul_abs hx.source hx.e)).1
  have h₅ := (abs_le.mp (steep_mul_abs hx.W hx.R)).1
  unfold SteepTerms.density SteepTerms.rate steepCoeff
  linarith only [hzH', (abs_le.mp hmH).1, (abs_le.mp hje).2,
    h₁, h₂, h₃, h₄, h₅]

lemma steep_term_weighted {x : SteepTerms}
    {D B L m d G u q r : ℝ} (hD : 0 < D) (hB : 0 < B)
    (hL : 0 < L) (hm : 0 ≤ m) (hd : 0 ≤ d) (hG : 0 ≤ G)
    (hmu : m ≤ u) (hmq : m ^ 2 ≤ 2 * q) (hr : 0 < r)
    (hx : SteepTermBounds x D B L m d G) :
    r * x.density - r * x.rate ≤
      D ^ 2 * (r * ((2 + L) * d + steepCoeff B L G * u) +
        2 * (q + r ^ 2 * d)) := by
  have hc : 0 ≤ steepCoeff B L G := by
    unfold steepCoeff
    positivity
  have hy := sq_nonneg (m - r * Real.sqrt d)
  rw [sub_sq, mul_pow, Real.sq_sqrt hd] at hy
  have hcross : 2 * r * m * Real.sqrt d ≤ 2 * (q + r ^ 2 * d) := by
    linarith only [hy, hmq, show 0 ≤ r ^ 2 * d by positivity]
  have he := steep_term_error hD hL hm hd hG hx
  have h₁ := mul_le_mul_of_nonneg_left he hr.le
  have h₂ := mul_le_mul_of_nonneg_left hcross (sq_nonneg D)
  have h₃ := mul_le_mul_of_nonneg_left hmu
    (show 0 ≤ D ^ 2 * r * steepCoeff B L G by positivity)
  linarith only [h₁, h₂, h₃]

/-- Optimization of the weighted quadratic estimate, including zero dissipation. -/
lemma steep_optimize {X A Q G : ℝ} (hA : 0 < A)
    (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (h : ∀ r > (0 : ℝ), r * X ≤ A * (Q + r ^ 2 * G)) :
    X ≤ 2 * A * (Real.sqrt Q * Real.sqrt G) := by
  by_contra hn
  have hx := lt_of_not_ge hn
  have hx' : 0 < X := lt_of_le_of_lt (by positivity) hx
  rcases hG.eq_or_lt with hz | hg
  · subst G
    have ht := h ((A * Q + 1) / X) (by positivity)
    rw [div_mul_cancel₀ _ hx'.ne'] at ht
    linarith only [ht]
  · let r := X / (2 * A * G)
    have hr : 0 < r := by unfold r; positivity
    have he : 2 * A * G * r = X := by
      unfold r
      field_simp
    have ht := h r hr
    have hsq : X ^ 2 ≤ 4 * A ^ 2 * Q * G := by
      rw [← he] at ht ⊢
      linarith only [mul_le_mul_of_nonneg_left ht
        (show 0 ≤ 4 * A * G by positivity)]
    have hlt : (2 * A * (Real.sqrt Q * Real.sqrt G)) ^ 2 < X ^ 2 := by
      rw [pow_two, pow_two]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (by positivity))
        (mul_lt_mul_of_pos_right hx hx')
    rw [mul_pow, mul_pow (Real.sqrt Q), Real.sq_sqrt hQ,
      Real.sq_sqrt hG] at hlt
    linarith only [hsq, hlt]

lemma steep_coeff_bound {B L G M : ℝ} (hB : 0 < B)
    (hL : 1 ≤ L) (hG : 0 ≤ G) (hM : 0 < M) :
    (2 + L) * G + steepCoeff B L G * M ≤
      (4 + 3 * M) * (L * G + (B / L + 1 / L ^ 2)) := by
  have hl : 0 < L := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hL hG
  have h₂ := mul_le_mul_of_nonneg_right hL
    (show 0 ≤ M * G by positivity)
  unfold steepCoeff
  rw [div_eq_mul_inv, one_div, ← inv_pow]
  linarith only [h₁, h₂, hG,
    show 0 ≤ M * G by positivity,
    show 0 ≤ B * L⁻¹ by positivity,
    show 0 ≤ M * B * L⁻¹ by positivity,
    sq_nonneg (L⁻¹)]

def SteepTrace (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) (σ D B L t ψ v : ℝ) : Prop :=
  ∃ X : ℝ → SteepTerms,
    Integrable (steepSide P F η ξ σ t) volume ∧
    Integrable (fun y => (X y).potential) volume ∧
    Integrable (fun y => (X y).rate) volume ∧
    ψ = (∫ y, (X y).potential) ∧
    v = (∫ y, (X y).rate) ∧
    ∀ y, steepSide P F η ξ σ t y = (X y).density ∧
      SteepTermBounds (X y) D B L (steepMass P F t y)
        (steepDrag P F t y) (steepLoss P F t)

set_option maxHeartbeats 800000 in
lemma steep_trace_estimate (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) {σ D B L t ψ v M : ℝ}
    (hD : 0 < D) (hB : 0 < B) (hL : 1 ≤ L) (hM : 0 < M)
    (hq : Integrable (steepFourth P F t) volume)
    (hd : Integrable (steepDrag P F t) volume)
    (hdG : (∫ y, steepDrag P F t y) ≤ steepLoss P F t)
    {u : ℝ → ℝ} (hu : Integrable u volume) (huM : (∫ y, u y) ≤ M)
    (hmu : ∀ y, steepMass P F t y ≤ u y)
    (htrace : SteepTrace P F η ξ σ D B L t ψ v) :
    Integrable (steepSide P F η ξ σ t) volume ∧
    |ψ| ≤ D ^ 2 * M * L ∧
    (∫ y, steepSide P F η ξ σ t y) ≤ v +
      D ^ 2 * (4 + 3 * M) *
        (L * steepLoss P F t +
          Real.sqrt (steepQ P F t) * Real.sqrt (steepLoss P F t) +
          (B / L + 1 / L ^ 2)) := by
  obtain ⟨X, hi, hp, hv, hψ, he, hx⟩ := htrace
  have hl : 0 < L := by linarith
  have hG := (steep_loss_bounds P F t).1
  have hQ := steep_q_nonneg P F t
  let c := steepCoeff B L (steepLoss P F t)
  have hc : 0 ≤ c := by unfold c steepCoeff; positivity
  refine ⟨hi, ?_, ?_⟩
  · rw [hψ]
    have hpoint : ∀ y, |(X y).potential| ≤ D ^ 2 * L * u y :=
      fun y => steep_term_potential hl (hmu y) (hx y).2
    have hupper : (∫ y, (X y).potential) ≤ ∫ y, D ^ 2 * L * u y :=
      integral_mono hp (hu.const_mul _) (fun y => (abs_le.mp (hpoint y)).2)
    have hlower : (∫ y, -(D ^ 2 * L * u y)) ≤ ∫ y, (X y).potential :=
      integral_mono (hu.const_mul _).neg hp (fun y => (abs_le.mp (hpoint y)).1)
    rw [integral_const_mul] at hupper
    rw [integral_neg, integral_const_mul] at hlower
    have hm := mul_le_mul_of_nonneg_left huM
      (show 0 ≤ D ^ 2 * L by positivity)
    exact abs_le.mpr ⟨by linarith only [hlower, hm],
      by linarith only [hupper, hm]⟩
  · rw [he]
    have hop :
        (∫ y, steepSide P F η ξ σ t y) - (∫ y, (X y).rate) -
          D ^ 2 * ((2 + L) * steepLoss P F t + c * M) ≤
        2 * (2 * D ^ 2) *
          (Real.sqrt (steepQ P F t) * Real.sqrt (steepLoss P F t)) := by
      apply steep_optimize (by positivity) hQ hG
      intro r hr
      have i₁ : Integrable
          (fun y => (2 + L) * steepDrag P F t y + c * u y) volume :=
        (hd.const_mul (2 + L)).add (hu.const_mul c)
      have i₂ : Integrable
          (fun y => steepFourth P F t y + r ^ 2 * steepDrag P F t y) volume :=
        hq.add (hd.const_mul (r ^ 2))
      have hpoint : ∀ y,
          r * steepSide P F η ξ σ t y - r * (X y).rate ≤
          D ^ 2 * (r * ((2 + L) * steepDrag P F t y + c * u y) +
            2 * (steepFourth P F t y + r ^ 2 * steepDrag P F t y)) := by
        intro y
        rw [(hx y).1]
        exact steep_term_weighted hD hB hl (steep_mass_nonneg P F t y)
          (steep_drag_nonneg P F t y) hG (hmu y)
          (steep_mass_sq P F t y) hr (hx y).2
      have hint :
          (∫ y, (r * steepSide P F η ξ σ t y - r * (X y).rate)) ≤
          ∫ y, D ^ 2 * (r * ((2 + L) * steepDrag P F t y + c * u y) +
            2 * (steepFourth P F t y + r ^ 2 * steepDrag P F t y)) :=
        integral_mono ((hi.const_mul r).sub (hv.const_mul r))
          (((i₁.const_mul r).add (i₂.const_mul 2)).const_mul (D ^ 2)) hpoint
      rw [integral_sub (hi.const_mul r) (hv.const_mul r),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add (i₁.const_mul r) (i₂.const_mul 2),
        integral_const_mul, integral_add (hd.const_mul (2 + L)) (hu.const_mul c),
        integral_const_mul, integral_const_mul,
        integral_const_mul, integral_add hq (hd.const_mul (r ^ 2)),
        integral_const_mul] at hint
      have h₁ := mul_le_mul_of_nonneg_left hdG
        (show 0 ≤ D ^ 2 * (r * (2 + L) + 2 * r ^ 2) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left huM
        (show 0 ≤ D ^ 2 * r * c by positivity)
      unfold steepQ
      linarith only [hint, h₁, h₂]
    have hbase : (2 + L) * steepLoss P F t + c * M ≤
        (4 + 3 * M) * (L * steepLoss P F t + (B / L + 1 / L ^ 2)) :=
      steep_coeff_bound hB hL hG hM
    have hbase' := mul_le_mul_of_nonneg_left hbase (sq_nonneg D)
    have hcross : 0 ≤ D ^ 2 * M *
        (Real.sqrt (steepQ P F t) * Real.sqrt (steepLoss P F t)) := by
      positivity
    linarith only [hop, hbase', hcross]

structure SteepKernel (σ L : ℝ) where
  a : ℝ
  b : ℝ
  w : ℝ → ℝ
  le : a ≤ b
  len : b - a = L ^ 2
  cont : Continuous w
  small : ∀ x ∈ Icc a b, |w x| ≤ 1
  slope : ∀ x, HasDerivAt w (σ * (L⁻¹) ^ 2) x
  edge : ∀ (g : ℝ → ℝ) (y : ℝ),
    w b * g (y + b) - w a * g (y + a) = σ * g y

lemma steep_kernel {σ L : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hL : 0 < L) : Nonempty (SteepKernel σ L) := by
  let w := fun x : ℝ => 1 + σ * (L⁻¹) ^ 2 * x
  have hc : Continuous w :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hd : ∀ x, HasDerivAt w (σ * (L⁻¹) ^ 2) x := by
    intro x
    simpa only [mul_one] using!
      (((hasDerivAt_id' x).const_mul (σ * (L⁻¹) ^ 2)).const_add 1)
  have hz : w 0 = 1 := by simp [w]
  have he : (L⁻¹) ^ 2 * L ^ 2 = 1 := by
    field_simp
  rcases hσ with rfl | rfl
  · refine ⟨⟨-(L ^ 2), 0, w, by linarith [sq_nonneg L],
      by ring, hc, ?_, hd, ?_⟩⟩
    · intro x hx
      have h₁ := mul_le_mul_of_nonneg_left hx.1 (sq_nonneg (L⁻¹))
      have h₂ := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg (L⁻¹))
      unfold w
      exact abs_le.mpr ⟨by linarith only [h₁, he],
        by linarith only [h₂]⟩
    · intro g y
      have hw : w (-(L ^ 2)) = 0 := by
        unfold w
        linarith only [he]
      simp only [hw, hz, add_zero, one_mul, zero_mul, sub_zero]
  · refine ⟨⟨0, L ^ 2, w, sq_nonneg L,
      by ring, hc, ?_, hd, ?_⟩⟩
    · intro x hx
      have h₁ := mul_le_mul_of_nonneg_left hx.1 (sq_nonneg (L⁻¹))
      have h₂ := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg (L⁻¹))
      unfold w
      exact abs_le.mpr ⟨by linarith only [h₂, he],
        by linarith only [h₁]⟩
    · intro g y
      have hw : w (L ^ 2) = 0 := by
        unfold w
        linarith only [he]
      simp only [hw, hz, add_zero, one_mul, zero_mul, zero_sub, neg_one_mul]

lemma steep_segment_dom {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, g x := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hj : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hl : (∫ x in a..b, -g x) ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_mono_on hab hj.neg hi
      (fun x hx => (abs_le.mp (h x hx)).1)
  have hu : (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_mono_on hab hi hj
      (fun x hx => (abs_le.mp (h x hx)).2)
  rw [intervalIntegral.integral_neg] at hl
  exact abs_le.mpr ⟨hl, hu⟩

lemma steep_segment_global {a b : ℝ} (y : ℝ)
    {g : ℝ → ℝ} (hab : a ≤ b) (hi : Integrable g volume)
    (hn : ∀ x, 0 ≤ g x) :
    (∫ x in a..b, g (y + x)) ≤ ∫ x, g x := by
  rw [intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral hi (Eventually.of_forall hn)

lemma steep_segment_L1 {a b : ℝ} {w g : ℝ → ℝ}
    (y : ℝ) (hab : a ≤ b) (hw : Continuous w)
    (hw₁ : ∀ x ∈ Icc a b, |w x| ≤ 1)
    (hg : Continuous g) (hi : Integrable (fun x => |g x|) volume) :
    |∫ x in a..b, w x * g (y + x)| ≤ ∫ x, |g x| := by
  have hc : Continuous (fun x : ℝ => g (y + x)) :=
    hg.comp (continuous_const.add continuous_id)
  refine (steep_segment_dom hab (hw.mul hc) hc.abs ?_).trans
    (steep_segment_global y hab hi (fun x => abs_nonneg _))
  intro x hx
  change |w x * g (y + x)| ≤ |g (y + x)|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw₁ x hx)

lemma steep_segment_L2 {a b L K : ℝ} {w g : ℝ → ℝ}
    (y : ℝ) (hab : a ≤ b) (hlen : b - a = L ^ 2)
    (hL : 0 < L) (hK : 0 ≤ K) (hw : Continuous w)
    (hw₁ : ∀ x ∈ Icc a b, |w x| ≤ 1)
    (hg : Continuous g)
    (hi : Integrable (fun x => g x ^ 2) volume)
    (hbound : (∫ x, g x ^ 2) ≤ K ^ 2) :
    |∫ x in a..b, w x * g (y + x)| ≤ K * L := by
  have hc : Continuous (fun x : ℝ => g (y + x)) :=
    hg.comp (continuous_const.add continuous_id)
  have hs := steep_segment_global y hab hi (fun x => sq_nonneg _)
  have ho : |∫ x in a..b, w x * g (y + x)| ≤
      2 * (1 / 2 : ℝ) * (Real.sqrt (K ^ 2) * Real.sqrt (L ^ 2)) := by
    apply steep_optimize (by norm_num) (sq_nonneg K) (sq_nonneg L)
    intro r hr
    have h₁ : Continuous (fun x => r * (w x * g (y + x))) :=
      continuous_const.mul (hw.mul hc)
    have h₂ : Continuous
        (fun x => (1 / 2 : ℝ) * (g (y + x) ^ 2 + r ^ 2)) :=
      continuous_const.mul ((hc.pow 2).add continuous_const)
    have hp : ∀ x ∈ Icc a b, |r * (w x * g (y + x))| ≤
        (1 / 2 : ℝ) * (g (y + x) ^ 2 + r ^ 2) := by
      intro x hx
      rw [abs_mul, abs_of_pos hr, abs_mul]
      have ht := mul_le_of_le_one_left (abs_nonneg (g (y + x))) (hw₁ x hx)
      have hsq := sq_nonneg (|g (y + x)| - r)
      rw [sub_sq, sq_abs] at hsq
      linarith only [hsq, mul_le_mul_of_nonneg_left ht hr.le]
    have hu := steep_segment_dom hab h₁ h₂ hp
    have hi₁ : IntervalIntegrable
        (fun x => g (y + x) ^ 2) volume a b :=
      (hc.pow 2).intervalIntegrable a b
    have hi₂ : IntervalIntegrable
        (fun _ : ℝ => r ^ 2) volume a b := intervalIntegrable_const
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hr,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi₁ hi₂,
      intervalIntegral.integral_const, smul_eq_mul, hlen] at hu
    linarith only [hu, hs, hbound]
  rw [Real.sqrt_sq hK, Real.sqrt_sq hL.le] at ho
  linarith only [ho]

section

variable {σ L : ℝ}

noncomputable def SteepKernel.prim (k : SteepKernel σ L)
    (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in k.a..k.b, k.w x * g (y + x)

noncomputable def SteepKernel.mean (k : SteepKernel σ L)
    (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (L⁻¹) ^ 2 * (∫ x in k.a..k.b, g (y + x))

lemma SteepKernel.L1 (k : SteepKernel σ L)
    {g : ℝ → ℝ} {K : ℝ} (hg : Continuous g)
    (hi : Integrable (fun x => |g x|) volume)
    (hK : (∫ x, |g x|) ≤ K) (y : ℝ) :
    |k.prim g y| ≤ K ∧ |k.mean g y| ≤ K * (L⁻¹) ^ 2 := by
  have h₁ := steep_segment_L1 y k.le k.cont k.small hg hi
  have h₂ := steep_segment_L1 (w := fun _ => 1) y k.le
    continuous_const (by intro x _; simp) hg hi
  simp only [one_mul] at h₂
  refine ⟨h₁.trans hK, ?_⟩
  unfold SteepKernel.mean
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h₂.trans hK) (sq_nonneg _)

lemma SteepKernel.L2 (k : SteepKernel σ L)
    {g : ℝ → ℝ} {K : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (hg : Continuous g) (hi : Integrable (fun x => g x ^ 2) volume)
    (hb : (∫ x, g x ^ 2) ≤ K ^ 2) (y : ℝ) :
    |k.prim g y| ≤ K * L ∧ |k.mean g y| ≤ K * L⁻¹ := by
  have h₁ := steep_segment_L2 y k.le k.len hL hK k.cont k.small hg hi hb
  have h₂ := steep_segment_L2 (w := fun _ => 1) y k.le k.len hL hK
    continuous_const (by intro x _; simp) hg hi hb
  simp only [one_mul] at h₂
  refine ⟨h₁, ?_⟩
  unfold SteepKernel.mean
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (L⁻¹) ^ 2 * (K * L) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = K * L⁻¹ := by
      field_simp
      <;> ring

lemma SteepKernel.gradient (k : SteepKernel σ L)
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') (y : ℝ) :
    k.prim g' y = σ * (g y - k.mean g y) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun s => g (y + s)) (g' (y + x)) x := by
    intro x
    simpa only [mul_one] using!
      (hg (y + x)).comp x ((hasDerivAt_id' x).const_add y)
  have hv : Continuous (fun x => g (y + x)) :=
    continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hv' : Continuous (fun x => g' (y + x)) :=
    hc.comp (continuous_const.add continuous_id)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := k.a) (b := k.b)
    (u := k.w) (v := fun x => g (y + x))
    (u' := fun _ => σ * (L⁻¹) ^ 2) (v' := fun x => g' (y + x))
    k.cont.continuousOn hv.continuousOn
    (fun x _ => k.slope x) (fun x _ => hd x)
    intervalIntegrable_const (hv'.intervalIntegrable _ _)
  rw [k.edge g y, intervalIntegral.integral_const_mul] at h
  unfold SteepKernel.prim SteepKernel.mean
  rw [h]
  ring

lemma SteepKernel.mean_flux (k : SteepKernel σ L)
    {z A J : ℝ → ℝ} (c y : ℝ)
    (hz : Continuous z) (hA : Continuous A) (hJ : Continuous J) :
    k.mean (fun x => c * z x + A x - J x) y =
      c * k.mean z y + k.mean A y - k.mean J y := by
  have h₁ : Continuous (fun x : ℝ => c * z (y + x)) :=
    continuous_const.mul (hz.comp (continuous_const.add continuous_id))
  have h₂ : Continuous (fun x : ℝ => A (y + x)) :=
    hA.comp (continuous_const.add continuous_id)
  have h₃ : Continuous (fun x : ℝ => J (y + x)) :=
    hJ.comp (continuous_const.add continuous_id)
  have hi₁ : IntervalIntegrable (fun x : ℝ => c * z (y + x)) volume k.a k.b :=
    h₁.intervalIntegrable k.a k.b
  have hi₂ : IntervalIntegrable (fun x : ℝ => A (y + x)) volume k.a k.b :=
    h₂.intervalIntegrable k.a k.b
  have hi₃ : IntervalIntegrable (fun x : ℝ => J (y + x)) volume k.a k.b :=
    h₃.intervalIntegrable k.a k.b
  have hi₄ : IntervalIntegrable
      (fun x => c * z (y + x) + A (y + x)) volume k.a k.b :=
    hi₁.add hi₂
  unfold SteepKernel.mean
  rw [intervalIntegral.integral_sub hi₄ hi₃,
    intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul]
  ring

lemma SteepKernel.prim_balance (k : SteepKernel σ L)
    (hσ : σ = 1 ∨ σ = -1)
    {z A J src q q' zt : ℝ → ℝ} (c y : ℝ)
    (hz : Continuous z) (hA : Continuous A) (hJ : Continuous J)
    (hs : Continuous src) (hq : ∀ x, HasDerivAt q (q' x) x)
    (hc : Continuous q')
    (hflux : q = fun x => c * z x + A x - J x)
    (heq : ∀ x, zt x = -σ * q' x + src x) :
    k.prim zt y = J y - A y + k.mean A y - k.mean J y +
      k.prim src y - c * (z y - k.mean z y) := by
  have h₁ : Continuous
      (fun x : ℝ => -σ * (k.w x * q' (y + x))) :=
    continuous_const.mul
      (k.cont.mul (hc.comp (continuous_const.add continuous_id)))
  have h₂ : Continuous (fun x : ℝ => k.w x * src (y + x)) :=
    k.cont.mul (hs.comp (continuous_const.add continuous_id))
  have hsplit : k.prim zt y = -σ * k.prim q' y + k.prim src y := by
    have he : (fun x => k.w x * zt (y + x)) =
        fun x => -σ * (k.w x * q' (y + x)) + k.w x * src (y + x) := by
      funext x
      rw [heq]
      ring
    unfold SteepKernel.prim
    rw [he, intervalIntegral.integral_add
      (h₁.intervalIntegrable k.a k.b) (h₂.intervalIntegrable k.a k.b),
      intervalIntegral.integral_const_mul]
  rw [hsplit, k.gradient hq hc, hflux, k.mean_flux c y hz hA hJ]
  rcases hσ with rfl | rfl <;> ring

structure SteepProfiles where
  z : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  e : ℝ → ℝ → ℝ
  f : ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ
  H : ℝ → ℝ → ℝ
  R : ℝ → ℝ → ℝ
  src : ℝ → ℝ → ℝ

noncomputable def SteepProfiles.zFlux (p : SteepProfiles)
    (P : FluidPar) (t y : ℝ) : ℝ :=
  Real.sqrt P.γ * p.z t y + p.A t y - p.J t y

noncomputable def SteepProfiles.eFlux (p : SteepProfiles)
    (P : FluidPar) (t y : ℝ) : ℝ :=
  Real.sqrt P.γ * p.e t y + p.f t y - p.H t y

noncomputable def SteepProfiles.terms (p : SteepProfiles)
    (k : SteepKernel σ L) (t y : ℝ) : SteepTerms where
  z := p.z t y
  A := p.A t y
  e := p.e t y
  f := p.f t y
  J := p.J t y
  H := p.H t y
  R := p.R t y
  W := k.prim (p.z t) y
  zMean := k.mean (p.z t) y
  aMean := k.mean (p.A t) y
  jMean := k.mean (p.J t) y
  source := k.prim (p.src t) y

noncomputable def SteepProfiles.raw (p : SteepProfiles)
    (k : SteepKernel σ L) (t y : ℝ) : ℝ :=
  k.prim (dt p.z t) y * p.e t y + k.prim (p.z t) y * dt p.e t y

noncomputable def SteepProfiles.value (p : SteepProfiles)
    (k : SteepKernel σ L) (t : ℝ) : ℝ :=
  ∫ y, k.prim (p.z t) y * p.e t y

noncomputable def SteepProfiles.velocity (p : SteepProfiles)
    (k : SteepKernel σ L) (t : ℝ) : ℝ :=
  ∫ y, p.raw k t y

structure SteepProfileAt (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) (p : SteepProfiles)
    (k : SteepKernel σ L) (D B t : ℝ) : Prop where
  cz : Continuous (p.z t)
  cA : Continuous (p.A t)
  cJ : Continuous (p.J t)
  cs : Continuous (p.src t)
  dz : ∀ y, HasDerivAt (p.z t) (dy p.z t y) y
  cdz : Continuous (dy p.z t)
  dq : ∀ y, HasDerivAt (p.zFlux P t) (dy (p.zFlux P) t y) y
  cdq : Continuous (dy (p.zFlux P) t)
  de : ∀ y, HasDerivAt (p.eFlux P t) (dy (p.eFlux P) t y) y
  eqz : ∀ y, dt p.z t y = -σ * dy (p.zFlux P) t y + p.src t y
  eqe : ∀ y, dt p.e t y = -σ * dy (p.eFlux P) t y + p.R t y
  side : ∀ y, steepSide P F η ξ σ t y =
    p.z t y * p.f t y - p.A t y * p.e t y
  z₂ : Integrable (fun y => p.z t y ^ 2) volume ∧
    (∫ y, p.z t y ^ 2) ≤ D ^ 2
  A₁ : Integrable (fun y => |p.A t y|) volume ∧
    (∫ y, |p.A t y|) ≤ D
  J₂ : Integrable (fun y => p.J t y ^ 2) volume ∧
    (∫ y, p.J t y ^ 2) ≤ (D * Real.sqrt (steepLoss P F t)) ^ 2
  src₁ : Integrable (fun y => |p.src t y|) volume ∧
    (∫ y, |p.src t y|) ≤ D * steepLoss P F t
  z : ∀ y, |p.z t y| * Real.sqrt (steepMass P F t y) ≤
    D * (steepMass P F t y + Real.sqrt (steepDrag P F t y))
  e : ∀ y, |p.e t y| ≤ D * steepMass P F t y
  f : ∀ y, |p.f t y| ≤ D * B * steepMass P F t y
  J : ∀ y, |p.J t y| ≤ D * Real.sqrt (steepDrag P F t y)
  H : ∀ y, |p.H t y| ≤
    D * Real.sqrt (steepMass P F t y) * Real.sqrt (steepDrag P F t y)
  R : ∀ y, |p.R t y| ≤ D * steepDrag P F t y
  dW : ∀ y, HasDerivAt (k.prim (p.z t)) (k.prim (dy p.z t) y) y
  side_int : Integrable (steepSide P F η ξ σ t) volume
  potential_int : Integrable (fun y => k.prim (p.z t) y * p.e t y) volume
  raw_int : Integrable (p.raw k t) volume
  flux_int : Integrable (fun y => k.prim (p.z t) y * p.eFlux P t y) volume
  flux_deriv_int : Integrable
    (fun y => k.prim (p.z t) y * dy (p.eFlux P) t y) volume
  prim_deriv_int : Integrable
    (fun y => k.prim (dy p.z t) y * p.eFlux P t y) volume

lemma steep_profile_bounds {P : FluidPar} {F : Flow}
    {η ξ : ℝ → ℝ → ℝ} {p : SteepProfiles}
    {k : SteepKernel σ L} {D B t : ℝ} (hD : 0 < D) (hL : 0 < L)
    (h : SteepProfileAt P F η ξ p k D B t) (y : ℝ) :
    SteepTermBounds (p.terms k t y) D B L (steepMass P F t y)
      (steepDrag P F t y) (steepLoss P F t) := by
  obtain ⟨hw, hz⟩ := k.L2 hL hD.le h.cz h.z₂.1 h.z₂.2 y
  have ha := (k.L1 h.cA h.A₁.1 h.A₁.2 y).2
  have hj := (k.L2 hL
    (show 0 ≤ D * Real.sqrt (steepLoss P F t) by positivity)
    h.cJ h.J₂.1 h.J₂.2 y).2
  have hs := (k.L1 h.cs h.src₁.1 h.src₁.2 y).1
  exact ⟨h.z y, h.e y, h.f y, h.J y, h.H y, h.R y,
    hw, hz, ha, hj, hs⟩

lemma steep_profile_rate {P : FluidPar} {F : Flow}
    {η ξ : ℝ → ℝ → ℝ} {p : SteepProfiles}
    {k : SteepKernel σ L} {D B t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : SteepProfileAt P F η ξ p k D B t) (y : ℝ) :
    (p.terms k t y).rate = p.raw k t y +
      σ * (k.prim (dy p.z t) y * p.eFlux P t y +
        k.prim (p.z t) y * dy (p.eFlux P) t y) := by
  have ht := k.prim_balance hσ (Real.sqrt P.γ) y
    h.cz h.cA h.cJ h.cs h.dq h.cdq rfl h.eqz
  have hy := k.gradient h.dz h.cdz y
  simp only [SteepTerms.rate, SteepProfiles.terms, SteepProfiles.raw]
  rw [ht, hy, h.eqe y]
  unfold SteepProfiles.eFlux
  rcases hσ with rfl | rfl <;> ring

lemma steep_profile_trace {P : FluidPar} {F : Flow}
    {η ξ : ℝ → ℝ → ℝ} {p : SteepProfiles}
    {k : SteepKernel σ L} {D B t : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1)
    (h : SteepProfileAt P F η ξ p k D B t) :
    SteepTrace P F η ξ σ D B L t (p.value k t) (p.velocity k t) := by
  have hibp :
      (∫ y, k.prim (p.z t) y * dy (p.eFlux P) t y) =
        -(∫ y, k.prim (dy p.z t) y * p.eFlux P t y) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := k.prim (p.z t)) (v := p.eFlux P t)
      (u' := k.prim (dy p.z t)) (v' := dy (p.eFlux P) t)
      (fun y _ => h.dW y) (fun y _ => h.de y)
      h.flux_deriv_int h.prim_deriv_int h.flux_int
  have hi : Integrable
      (fun y => k.prim (dy p.z t) y * p.eFlux P t y +
        k.prim (p.z t) y * dy (p.eFlux P) t y) volume :=
    h.prim_deriv_int.add h.flux_deriv_int
  have he : (fun y => (p.terms k t y).rate) =
      fun y => p.raw k t y +
        σ * (k.prim (dy p.z t) y * p.eFlux P t y +
          k.prim (p.z t) y * dy (p.eFlux P) t y) :=
    funext (steep_profile_rate hσ h)
  refine ⟨p.terms k t, h.side_int, h.potential_int, ?_, rfl, ?_, ?_⟩
  · rw [he]
    exact h.raw_int.add (hi.const_mul σ)
  · unfold SteepProfiles.velocity
    rw [he, integral_add h.raw_int (hi.const_mul σ),
      integral_const_mul, integral_add h.prim_deriv_int h.flux_deriv_int, hibp]
    ring
  · intro y
    exact ⟨h.side y, steep_profile_bounds hD hL h y⟩

end

end SteepWork

end DiffusionWaves
