-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepInteractionAuxC

public import DiffusionWaves.Fluid.SteepInteractionAuxE

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

open SteepAcoustic

lemma steep_regular_cont {S : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ∀ t ∈ S, ∀ y, Regular g t y) :
    ContinuousOn (Function.uncurry g) (S ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dt g)) (S ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dy g)) (S ×ˢ univ) := by
  have hc : ContinuousOn (fderiv ℝ (Function.uncurry g)) (S ×ˢ univ) := by
    intro z hz
    exact ((hg z.1 hz.1 z.2).continuousAt_fderiv (by simp)).continuousWithinAt
  refine ⟨fun z hz => (hg z.1 hz.1 z.2).continuousAt.continuousWithinAt, ?_, ?_⟩
  · have ht : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z (1, 0)) (S ×ˢ univ) :=
      hc.clm_apply continuousOn_const
    exact ht.congr (fun z hz => (regular_axes (hg z.1 hz.1 z.2)).1)
  · have hy : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z (0, 1)) (S ×ˢ univ) :=
      hc.clm_apply continuousOn_const
    exact hy.congr (fun z hz => (regular_axes (hg z.1 hz.1 z.2)).2)

lemma steep_time_regular {J : Set ℝ} {f : ℝ → ℝ → ℝ} (hJ : IsOpen J)
    (hf : Tame J f) (m : ℕ) : ∀ t ∈ J, ∀ y, Regular (dt^[m] f) t y := by
  have ho : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dt^[m] f)) (J ×ˢ univ) := by
    induction m with
    | zero => exact hf.1
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (open_partials ho ih).1
  intro t ht y
  exact hc.contDiffAt (ho.mem_nhds ⟨ht, mem_univ y⟩)

lemma steep_time_l2 {J : Set ℝ} {a b : ℝ} {f : ℝ → ℝ → ℝ} (hJ : IsOpen J)
    (hsub : Icc a b ⊆ J) (hf : Tame J f) (m : ℕ) : SteepL2 a b (dt^[m] f) :=
  ⟨(steep_regular_cont fun t ht y => steep_time_regular hJ hf m t (hsub ht) y).1,
    hf.2 m 0 (Icc a b) hsub isCompact_Icc⟩

/-- Every time derivative of a tame function has a square with an integrable majorant. -/
lemma steep_tame_envelope {J : Set ℝ} {a b : ℝ} {f : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hJ : IsOpen J) (hsub : Icc a b ⊆ J) (hf : Tame J f) (m : ℕ) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧
      ∀ t ∈ Icc a b, ∀ y, (dt^[m] f) t y ^ 2 ≤ G y := by
  apply steep_envelope hab (steep_time_l2 hJ hsub hf m) (steep_time_l2 hJ hsub hf (m + 1))
  intro t ht y
  rw [Function.iterate_succ_apply']
  exact regular_time (steep_time_regular hJ hf m t (hsub ht) y)

lemma steep_fluid_envelope {P : FluidPar} {F : Flow} {J : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : F.Solves P J) (hsub : Icc a b ⊆ J) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ t ∈ Icc a b, ∀ y,
      F.absU t y ^ 2 + dt F.u t y ^ 2 + dt F.p' t y ^ 2 ≤ G y := by
  obtain ⟨G₁, i₁, h₁⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_p 0
  obtain ⟨G₂, i₂, h₂⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_u 0
  obtain ⟨G₃, i₃, h₃⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_w₁ 0
  obtain ⟨G₄, i₄, h₄⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_w₂ 0
  obtain ⟨G₅, i₅, h₅⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_S 0
  obtain ⟨G₆, i₆, h₆⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_u 1
  obtain ⟨G₇, i₇, h₇⟩ := steep_tame_envelope hab h.isOpen hsub h.tame_p 1
  refine ⟨fun y => 5 * (G₁ y + G₂ y + G₃ y + G₄ y + G₅ y) + G₆ y + G₇ y,
    ((((((i₁.add i₂).add i₃).add i₄).add i₅).const_mul 5).add i₆).add i₇, ?_⟩
  intro t ht y
  have e₁ : F.p' t y ^ 2 ≤ G₁ y := h₁ t ht y
  have e₂ : F.u t y ^ 2 ≤ G₂ y := h₂ t ht y
  have e₃ : F.w₁ t y ^ 2 ≤ G₃ y := h₃ t ht y
  have e₄ : F.w₂ t y ^ 2 ≤ G₄ y := h₄ t ht y
  have e₅ : F.S t y ^ 2 ≤ G₅ y := h₅ t ht y
  have e₆ : dt F.u t y ^ 2 ≤ G₆ y := h₆ t ht y
  have e₇ : dt F.p' t y ^ 2 ≤ G₇ y := h₇ t ht y
  have hu : F.absU t y ^ 2 ≤ 5 * (F.p' t y ^ 2 + F.u t y ^ 2 + F.w₁ t y ^ 2 +
      F.w₂ t y ^ 2 + F.S t y ^ 2) := by
    unfold Flow.absU
    rw [← sq_abs (F.p' t y), ← sq_abs (F.u t y), ← sq_abs (F.w₁ t y),
      ← sq_abs (F.w₂ t y), ← sq_abs (F.S t y)]
    generalize |F.p' t y| = x₁
    generalize |F.u t y| = x₂
    generalize |F.w₁ t y| = x₃
    generalize |F.w₂ t y| = x₄
    generalize |F.S t y| = x₅
    linarith only [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
      sq_nonneg (x₁ - x₅), sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄),
      sq_nonneg (x₂ - x₅), sq_nonneg (x₃ - x₄), sq_nonneg (x₃ - x₅),
      sq_nonneg (x₄ - x₅)]
  linarith only [hu, e₁, e₂, e₃, e₄, e₅, e₆, e₇]

lemma steep_z_time_l2 {P : FluidPar} {F : Flow} {J : Set ℝ} {a b : ℝ}
    (h : F.Solves P J) (hsub : Icc a b ⊆ J) (η ξ : ℝ → ℝ → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b,
      Integrable (fun y => dt (steepProfiles P F η ξ σ).z t y ^ 2) volume ∧
      (∫ y, dt (steepProfiles P F η ξ σ).z t y ^ 2) ≤ M ^ 2 := by
  have hu : SteepL2 a b (dt F.u) := steep_time_l2 h.isOpen hsub h.tame_u 1
  have hS : SteepL2 a b (dt F.S) := steep_time_l2 h.isOpen hsub h.tame_S 1
  have hy : SteepL2 a b (dy F.u) := steep_tame_l2 h.isOpen hsub h.tame_u 1
  obtain ⟨M, hM⟩ := ((hu.abs.add hS.abs).add hy.abs).bound
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hcp : 0 < P.cp := div_pos hγ (by linarith [P.one_lt_γ])
  let c := Real.sqrt P.γ
  let A := 1 + c / P.cp + c
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : 0 ≤ c / P.cp := by positivity
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨1 + A ^ 2 * |M|, by positivity, ?_⟩
  intro t ht
  obtain ⟨hi, hb⟩ := hM t ht
  have hcont : Continuous (dt (steepProfiles P F η ξ σ).z t) :=
    steep_slice_cont (steep_regular_cont fun s hs y =>
      (steep_fields_regular h η ξ σ (hsub hs) y).1).2.1 ht
  have hle : ∀ y, dt (steepProfiles P F η ξ σ).z t y ^ 2 ≤
      A ^ 2 * (|dt F.u t y| + |dt F.S t y| + |dy F.u t y|) ^ 2 := by
    intro y
    rw [← mul_pow, ← sq_abs (dt (steepProfiles P F η ξ σ).z t y)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [steep_z_time h η ξ σ (hsub ht) y]
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h₁ : |σ * dt F.u t y| = |dt F.u t y| := by rw [abs_mul, hσ', one_mul]
    have h₂ : |c * (dt F.S t y / P.cp - dy F.u t y)| ≤
        c / P.cp * |dt F.S t y| + c * |dy F.u t y| := by
      rw [abs_mul, abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left (steep_abs_sub _ _) hc).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos hcp]
      ring
    refine (abs_add_le _ _).trans ?_
    rw [h₁]
    refine (add_le_add le_rfl h₂).trans ?_
    unfold A
    have k₁ : 0 ≤ (c / P.cp + c) * |dt F.u t y| := by positivity
    have k₂ : 0 ≤ (1 + c) * |dt F.S t y| := by positivity
    have k₃ : 0 ≤ (1 + c / P.cp) * |dy F.u t y| := by positivity
    linarith only [k₁, k₂, k₃]
  have hj : Integrable (fun y => dt (steepProfiles P F η ξ σ).z t y ^ 2) volume := by
    apply steep_dom (hcont.pow 2) (hi.const_mul (A ^ 2))
    intro y
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hle y
  refine ⟨hj, (integral_mono hj (hi.const_mul (A ^ 2)) hle).trans ?_⟩
  rw [integral_const_mul]
  have h₁ : A ^ 2 * (∫ y, (|dt F.u t y| + |dt F.S t y| + |dy F.u t y|) ^ 2) ≤
      A ^ 2 * |M| :=
    mul_le_mul_of_nonneg_left (hb.trans (le_abs_self M)) (sq_nonneg A)
  have h₂ : 0 ≤ A ^ 2 * |M| := by positivity
  linarith only [h₁, h₂, sq_nonneg (A ^ 2 * |M|)]

section

variable {σ L : ℝ}

/-- The potential is differentiable in time, with a continuous derivative. -/
lemma steep_profile_evolution {P : FluidPar} {F : Flow} {J : Set ℝ} {η ξ : ℝ → ℝ → ℝ}
    {a b K E : ℝ} (hab : a ≤ b) (h : F.Solves P J) (hsub : Icc a b ⊆ J)
    (hσ : σ = 1 ∨ σ = -1) (k : SteepKernel σ L) (hL : 0 < L) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hp : ∀ t ∈ Icc a b, ∀ y, SteepPoint P F η ξ σ K t y)
    (hz₂ : ∀ t ∈ Icc a b,
      Integrable (fun y => (steepProfiles P F η ξ σ).z t y ^ 2) volume ∧
      (∫ y, (steepProfiles P F η ξ σ).z t y ^ 2) ≤ E ^ 2) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧
      (∀ t ∈ Icc a b, ∀ y, |(steepProfiles P F η ξ σ).e t y| ≤ G y ∧
        |dt (steepProfiles P F η ξ σ).e t y| ≤ G y) ∧
      (∀ t ∈ Icc a b, Integrable ((steepProfiles P F η ξ σ).raw k t) volume) ∧
      ∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Icc a b, HasDerivAt ψ (v t) t) ∧
        ∀ t ∈ Icc a b, ψ t = (steepProfiles P F η ξ σ).value k t ∧
          v t = (steepProfiles P F η ξ σ).velocity k t := by
  let p := steepProfiles P F η ξ σ
  obtain ⟨G₀, hG₀, hG⟩ := steep_fluid_envelope hab h hsub
  obtain ⟨M, hM₀, hM⟩ := steep_z_time_l2 h hsub η ξ hσ
  have hzr : ∀ t ∈ J, ∀ y, Regular p.z t y :=
    fun t ht y => (steep_fields_regular h η ξ σ ht y).1
  have her : ∀ t ∈ Icc a b, ∀ y, Regular p.e t y := by
    intro t ht y
    obtain ⟨K', hK'⟩ := (hp t ht y).ac
    exact hK'.q
  obtain ⟨czJ, cztJ, _⟩ := steep_regular_cont hzr
  obtain ⟨cz, czt, _⟩ := steep_regular_cont (fun t ht y => hzr t (hsub ht) y)
  obtain ⟨ce, cet, _⟩ := steep_regular_cont her
  have hG₁ : ∀ t ∈ Icc a b, ∀ y, 0 ≤ G₀ y := fun t ht y =>
    (by positivity : 0 ≤ F.absU t y ^ 2 + dt F.u t y ^ 2 + dt F.p' t y ^ 2).trans
      (hG t ht y)
  have hG₂ : ∀ t ∈ Icc a b, ∀ y, F.absU t y ^ 2 ≤ G₀ y := by
    intro t ht y
    linarith only [hG t ht y, sq_nonneg (dt F.u t y), sq_nonneg (dt F.p' t y)]
  let c := K * K + K
  have hc : 0 ≤ c := by unfold c; positivity
  have heb : ∀ t ∈ Icc a b, ∀ y, |p.e t y| ≤ c * G₀ y ∧ |dt p.e t y| ≤ c * G₀ y := by
    intro t ht y
    have hg := hG₁ t ht y
    constructor
    · have h₁ := (hp t ht y).e.trans (mul_le_mul_of_nonneg_left
        ((hp t ht y).mass.trans (mul_le_mul_of_nonneg_left (hG₂ t ht y) hK)) hK)
      refine h₁.trans ?_
      unfold c
      linarith only [mul_nonneg hK hg]
    · have h₁ := (hp t ht y).et.trans (mul_le_mul_of_nonneg_left (hG t ht y) hK)
      refine h₁.trans ?_
      unfold c
      linarith only [mul_nonneg (mul_nonneg hK hK) hg]
  have hW : ∀ t ∈ Icc a b, ∀ y, |k.prim (p.z t) y| ≤ E * L := fun t ht y =>
    (k.L2 hL hE (steep_slice_cont cz ht) (hz₂ t ht).1 (hz₂ t ht).2 y).1
  have hW' : ∀ t ∈ Icc a b, ∀ y, |k.prim (dt p.z t) y| ≤ M * L := fun t ht y =>
    (k.L2 hL hM₀ (steep_slice_cont czt ht) (hM t ht).1 (hM t ht).2 y).1
  have hrb : ∀ t ∈ Icc a b, ∀ y, |p.raw k t y| ≤ (M * L + E * L) * (c * G₀ y) := by
    intro t ht y
    obtain ⟨h₁, h₂⟩ := heb t ht y
    refine (abs_add_le _ _).trans ((add_le_add (steep_mul_abs (hW' t ht y) h₁)
      (steep_mul_abs (hW t ht y) h₂)).trans (le_of_eq ?_))
    ring
  have hrc : ContinuousOn (Function.uncurry (p.raw k)) (Icc a b ×ˢ univ) :=
    ((k.prim_cont hab czt).mul ce).add ((k.prim_cont hab cz).mul cet)
  have hGi : Integrable (fun y => (M * L + E * L) * (c * G₀ y)) volume :=
    (hG₀.const_mul c).const_mul _
  have hri : ∀ t ∈ Icc a b, Integrable (p.raw k t) volume := fun t ht =>
    steep_dom (steep_slice_cont hrc ht) hGi (hrb t ht)
  have hφ : ∀ t ∈ Icc a b,
      Integrable (fun y => k.prim (p.z t) y * p.e t y) volume := by
    intro t ht
    have hcp : ContinuousOn (Function.uncurry fun t y => k.prim (p.z t) y * p.e t y)
        (Icc a b ×ˢ univ) := (k.prim_cont hab cz).mul ce
    apply steep_dom (steep_slice_cont hcp ht) ((hG₀.const_mul c).const_mul (E * L))
    intro y
    exact steep_mul_abs (hW t ht y) (heb t ht y).1
  refine ⟨fun y => c * G₀ y, hG₀.const_mul c, heb, hri, ?_⟩
  exact steep_evolution (φ := fun t y => k.prim (p.z t) y * p.e t y) (φ' := p.raw k)
    hab hGi hφ (fun t ht y =>
      (k.prim_time h.isOpen czJ cztJ
        (fun s hs x => regular_time (hzr s hs x)) (hsub ht) y).mul
        (regular_time (her t ht y))) hrc hrb

end

end SteepWork

end DiffusionWaves
