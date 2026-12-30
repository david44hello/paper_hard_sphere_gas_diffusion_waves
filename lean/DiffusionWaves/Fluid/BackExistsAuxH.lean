-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxC

public import DiffusionWaves.Fluid.BackExistsAuxF

public import DiffusionWaves.Fluid.BackExistsAuxG

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

lemma backOp_Y' {A : BackData} {u : BackPoint → ℝ} (hu : ∀ k, backJet A k u) :
    backYD A (backOp A u) ∧
      EqOn (backY (backOp A u)) (backOp A (backY u)) (backStrip A) :=
  backOp_Y (hu 0) (hu 1).2.1 (backJet_nice (hu 1).2.2)

lemma backJet_Y {A : BackData} {u : BackPoint → ℝ} (hu : ∀ k, backJet A k u) :
    ∀ k, backJet A k (backY u) := fun k => (hu (k + 1)).2.2

/-- The potential is more regular by one order than its density. -/
lemma backOp_succ {A : BackData} {n : ℕ} (m : ℕ) :
    ∀ u : BackPoint → ℝ, (∀ k, backJet A k u) → (∀ k, backCk A n k u) →
      (∀ k, backCk A n k (backOp A u)) → backCk A (n + 1) m (backOp A u) := by
  have hreg : ∀ u : BackPoint → ℝ, (∀ k, backJet A k u) → (∀ k, backCk A n k u) →
      (∀ k, backCk A n k (backOp A u)) →
      ContDiffOn ℝ (n + 1 : ℕ) (backOp A u) (backStrip A) := by
    intro u hj hc ho
    obtain ⟨hd, he⟩ := backOp_Y' hj
    have he₂ : EqOn (backOp A (backY (backY u))) (backY (backY (backOp A u)))
        (backStrip A) :=
      ((backY_congr A he).trans (backOp_Y' (backJet_Y hj)).2).symm
    have h₂ : ContDiffOn ℝ n (backOp A (backY (backY u))) (backStrip A) :=
      (backCk_reg (ho 2).2.2.2.2).congr he₂
    exact strip_contDiffOn_succ (((hc 1).2.2.add (contDiffOn_const.mul h₂)).neg)
      (ho 1).2.2 (fun p hp => backOp_hasDerivWithinAt (hj 3) hp)
      (fun p hp => (hd p hp).hasDerivAt)
  induction m with
  | zero => exact hreg
  | succ m ih =>
    intro u hj hc ho
    obtain ⟨hd, he⟩ := backOp_Y' hj
    refine ⟨hreg u hj hc ho, hd, ?_⟩
    apply backCk_congr he
    exact ih (backY u) (backJet_Y hj) (fun k => (hc (k + 1)).2.2)
      (fun k => backCk_congr he.symm (ho (k + 1)).2.2)

lemma gaussian_deriv_a {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun b => gaussian b x)
      ((x ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * gaussian a x) a := by
  have hpos : 0 < 4 * Real.pi * a := by positivity
  have hs : 0 < Real.sqrt (4 * Real.pi * a) := Real.sqrt_pos.mpr hpos
  have hss : Real.sqrt (4 * Real.pi * a) ^ 2 = 4 * Real.pi * a := Real.sq_sqrt hpos.le
  have h₁ : HasDerivAt (fun b : ℝ => (Real.sqrt (4 * Real.pi * b))⁻¹)
      (-(1 / (2 * a)) * (Real.sqrt (4 * Real.pi * a))⁻¹) a := by
    have h := ((((hasDerivAt_id' a).const_mul (4 * Real.pi)).sqrt hpos.ne').inv hs.ne')
    refine HasDerivAt.congr_deriv
      (f := fun b : ℝ => (Real.sqrt (4 * Real.pi * b))⁻¹) h ?_
    rw [hss]
    field_simp
  have h₂ : HasDerivAt (fun b : ℝ => Real.exp (-(1 / (4 * b)) * x ^ 2))
      (Real.exp (-(1 / (4 * a)) * x ^ 2) * (x ^ 2 / (4 * a ^ 2))) a := by
    have hi : HasDerivAt (fun b : ℝ => -(1 / (4 * b)) * x ^ 2) (x ^ 2 / (4 * a ^ 2)) a := by
      have h := (((((hasDerivAt_id' a).const_mul 4).inv
        (by positivity : (4 * a : ℝ) ≠ 0)).neg).mul_const (x ^ 2))
      have hf : (fun b : ℝ => -(1 / (4 * b)) * x ^ 2) = fun b => -((4 * b)⁻¹) * x ^ 2 := by
        funext b
        rw [one_div]
      rw [hf]
      refine HasDerivAt.congr_deriv (f := fun b : ℝ => -((4 * b)⁻¹) * x ^ 2) h ?_
      field_simp
    exact hi.exp
  refine HasDerivAt.congr_deriv (f := fun b => gaussian b x) (h₁.mul h₂) ?_
  unfold gaussian
  ring

/-- The Gaussian start solves the heat equation that runs backward. -/
lemma backBase_heat (A : BackData) {p : BackPoint} (hp : p ∈ backStrip A) :
    HasDerivAt (fun s => backBase A (s, p.2)) (-(A.D * backY (backY (backBase A)) p)) p.1 := by
  have hD := A.hD
  obtain ⟨s, y⟩ := p
  have hs : s ∈ Icc A.T A.t := hp.1
  have hr : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
  have ha : 0 < 1 + A.D * (A.t - s) := by positivity
  have hi : HasDerivAt (fun s => 1 + A.D * (A.t - s)) (-A.D) s := by
    simpa using (((hasDerivAt_id' s).const_sub A.t).const_mul A.D).const_add 1
  have h := (gaussian_deriv_a ha (y - A.y₀)).comp s hi
  have hy : (fun x => backY (backBase A) (s, x)) = fun x =>
      -((x - A.y₀) / (2 * (1 + A.D * (A.t - s)))) * backBase A (s, x) := by
    funext x
    exact (backBase_hasDerivAt A hs x).deriv
  have hyy : backY (backY (backBase A)) (s, y) =
      ((y - A.y₀) ^ 2 / (4 * (1 + A.D * (A.t - s)) ^ 2) -
        1 / (2 * (1 + A.D * (A.t - s)))) * backBase A (s, y) := by
    change deriv (fun x => backY (backBase A) (s, x)) y = _
    rw [hy]
    have h' := (((((hasDerivAt_id' y).sub_const A.y₀).div_const
      (2 * (1 + A.D * (A.t - s)))).neg).mul (backBase_hasDerivAt A hs y))
    refine (HasDerivAt.congr_deriv (f := fun x =>
      -((x - A.y₀) / (2 * (1 + A.D * (A.t - s)))) * backBase A (s, x)) h' ?_).deriv
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [hyy]
  refine HasDerivAt.congr_deriv (f := fun s => backBase A (s, y)) h ?_
  change _ * backBase A (s, y) * _ = _
  ring

/-- Time differentiation of the heat potential, followed by mixed derivatives. -/
lemma backSum_time_regular (A : BackData) {bs : ℝ} {β : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc A.T A.t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    (he : ∀ s ∈ Icc A.T A.t, ∀ y, A.b (s, y) = bs + β s y)
    (ha : backMultiplier A A.b)
    (hj : ∀ n : ℕ, backJet A n (backSum A)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (backSolution A))
      (Icc A.T A.t ×ˢ univ) ∧
    (∀ s ∈ Ioo A.T A.t, ∀ y,
      dt (backSolution A) s y +
        dy (fun r x => (bs + β r x) * backSolution A r x) s y +
        A.D * (dy^[2] (backSolution A)) s y = 0) := by
  let f : BackPoint → ℝ := A.b * backSum A
  have hf : ∀ k, backJet A k f := fun k => backJet_mul ha (hj k)
  have hsum : EqOn (backSum A) (backBase A + backOp A f) (backStrip A) := by
    intro p hp
    have h := backSum_mild A p hp.1
    rw [backApply_eq_op] at h
    exact h
  obtain ⟨I', hI', hIT', hbase⟩ := backBase_smooth A
  have hbc : ∀ n k, backCk A n k (backBase A) :=
    fun n k => backCk_of_smooth hI' hIT' n k hbase
  have hb : ∀ n k, backCk A n k A.b := by
    intro n k
    have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : BackPoint => bs + Function.uncurry β p)
        (I ×ˢ univ) := contDiffOn_const.add hβ
    exact backCk_congr (fun p hp => he p.1 hp.1 p.2) (backCk_of_smooth hI hIT n k h)
  have hop : ∀ n k, backCk A n k (backOp A f) := by
    intro n
    induction n with
    | zero => exact fun k => backCk_of_jet (backJet_op (hf k))
    | succ n ih =>
      intro k
      apply backOp_succ k f hf _ ih
      intro k'
      exact backCk_mul (hb n k') (backCk_congr hsum (backCk_add (hbc n k') (ih k')))
  constructor
  · rw [contDiffOn_infty]
    intro n
    exact (backCk_congr hsum (backCk_add (hbc n 0) (hop n 0)) : backCk A n 0 (backSum A))
  · intro s hs y
    have hs' : s ∈ Icc A.T A.t := ⟨hs.1.le, hs.2.le⟩
    have hp : (s, y) ∈ backStrip A := ⟨hs', mem_univ _⟩
    have hnhds := Icc_mem_nhds hs.1 hs.2
    have h₁ := backBase_heat A hp
    have h₂ := (backOp_hasDerivWithinAt (hf 3) hp).hasDerivAt hnhds
    have hdt : dt (backSolution A) s y =
        -(A.D * backY (backY (backBase A)) (s, y)) +
          -(backY f (s, y) + A.D * backOp A (backY (backY f)) (s, y)) := by
      have h := (h₁.add h₂).congr_of_eventuallyEq
        (f₁ := fun r => backSum A (r, y)) (by
          filter_upwards [hnhds] with r hr
          exact hsum (show (r, y) ∈ backStrip A from ⟨hr, mem_univ _⟩))
      exact h.deriv
    have hflux : dy (fun r x => (bs + β r x) * backSolution A r x) s y = backY f (s, y) := by
      change deriv (fun x => (bs + β s x) * backSum A (s, x)) y =
        deriv (fun x => A.b (s, x) * backSum A (s, x)) y
      simp only [he s hs']
    obtain ⟨hd, hy⟩ := backOp_Y' hf
    have hyy := (backY_congr A hy).trans (backOp_Y' (backJet_Y hf)).2
    have hb₂ := backBase_all_jets A 2
    have hs₁ : EqOn (backY (backSum A)) (backY (backBase A) + backY (backOp A f))
        (backStrip A) := by
      intro p hp
      rw [backY_congr A hsum hp]
      exact ((hb₂.2.1 p hp).hasDerivAt.add (hd p hp).hasDerivAt).deriv
    have hd₂ : backYD A (backY (backOp A f)) :=
      backYD_congr A hy (backOp_Y' (backJet_Y hf)).1
    have hs₂ : (dy^[2] (backSolution A)) s y =
        backY (backY (backBase A)) (s, y) + backOp A (backY (backY f)) (s, y) := by
      change backY (backY (backSum A)) (s, y) = _
      rw [backY_congr A hs₁ hp, ← hyy hp]
      exact ((hb₂.2.2.2.1 _ hp).hasDerivAt.add (hd₂ _ hp).hasDerivAt).deriv
    rw [hdt, hflux, hs₂]
    ring

/-- Spatial bootstrap and differentiation in time of the Picard series. -/
lemma backSum_regular (A : BackData) {bs : ℝ} {β : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc A.T A.t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    (hb : ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc A.T A.t, ∀ y,
      |(dt^[m] (dy^[j] β)) s y| ≤ B)
    (he : ∀ s ∈ Icc A.T A.t, ∀ y, A.b (s, y) = bs + β s y) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (backSolution A))
      (Icc A.T A.t ×ˢ univ) ∧
    (∃ C : ℝ, ∀ s ∈ Icc A.T A.t, ∀ y,
      |dy (backSolution A) s y| + |(dy^[2] (backSolution A)) s y| ≤
        C * Real.exp (-|y|)) ∧
    (∀ s ∈ Ioo A.T A.t, ∀ y,
      dt (backSolution A) s y +
        dy (fun r x => (bs + β r x) * backSolution A r x) s y +
        A.D * (dy^[2] (backSolution A)) s y = 0) := by
  have ha := back_multiplier_of_smooth A (bs := bs) hI hIT hβ hb he
  obtain ⟨hc, hpde⟩ := backSum_time_regular A (bs := bs) hI hIT hβ he ha
    (backSum_all_jets A ha)
  exact ⟨hc, backSum_deriv_decay A ha, hpde⟩

/-- Differentiation of the heat potential and the spatial bootstrap. -/
lemma back_mild_regular (A : BackData) {bs : ℝ} {β : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc A.T A.t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    (hb : ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc A.T A.t, ∀ y,
      |(dt^[m] (dy^[j] β)) s y| ≤ B)
    (he : ∀ s ∈ Icc A.T A.t, ∀ y, A.b (s, y) = bs + β s y)
    (u : BackPoint → ℝ)
    (hm : Measurable u)
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc A.T A.t, ∀ y,
      |u (s, y)| ≤ C * Real.exp (-|y|))
    (hu : ∀ p : BackPoint, p.1 ∈ Icc A.T A.t →
      u p = backBase A p + backApply A u p) :
    let ψ := fun s y => u (s, y)
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ) (Icc A.T A.t ×ˢ univ) ∧
    (∃ C : ℝ, ∀ s ∈ Icc A.T A.t, ∀ y,
      |dy ψ s y| + |(dy^[2] ψ) s y| ≤ C * Real.exp (-|y|)) ∧
    (∀ s ∈ Ioo A.T A.t, ∀ y,
      DifferentiableAt ℝ (fun r => ψ r y) s ∧
      DifferentiableAt ℝ (ψ s) y ∧
      DifferentiableAt ℝ (dy ψ s) y ∧
      dt ψ s y + dy (fun r x => (bs + β r x) * ψ r x) s y +
        A.D * (dy^[2] ψ) s y = 0) := by
  intro ψ
  have heq := back_mild_unique A u hm hw hu
  obtain ⟨hsm, hdec, hpde⟩ := backSum_regular A (bs := bs) hI hIT hβ hb he
  have hsame : ∀ s ∈ Icc A.T A.t, ψ s = backSolution A s := by
    intro s hs
    funext y
    exact heq (s, y) hs
  have hdy : ∀ s ∈ Icc A.T A.t, dy ψ s = dy (backSolution A) s := by
    intro s hs
    exact congrArg (fun f : ℝ → ℝ => deriv f) (hsame s hs)
  have hdy₂ : ∀ s ∈ Icc A.T A.t,
      (dy^[2] ψ) s = (dy^[2] (backSolution A)) s := by
    intro s hs
    exact congrArg (fun f : ℝ → ℝ => deriv f) (hdy s hs)
  have hreg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ)
      (Icc A.T A.t ×ˢ univ) := by
    apply hsm.congr
    intro p hp
    exact heq p hp.1
  refine ⟨hreg, ?_, ?_⟩
  · obtain ⟨C, hc⟩ := hdec
    refine ⟨C, ?_⟩
    intro s hs y
    rw [hdy s hs, hdy₂ s hs]
    exact hc s hs y
  · intro s hs y
    have hs' : s ∈ Icc A.T A.t := ⟨hs.1.le, hs.2.le⟩
    have hloc : ∀ z : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry ψ) (s, z) := by
      intro z
      exact hreg.contDiffAt (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem)
    have ht : DifferentiableAt ℝ (fun r => ψ r y) s := by
      have hi : DifferentiableAt ℝ (fun r : ℝ => (r, y)) s := by fun_prop
      exact ((hloc y).differentiableAt (by simp)).comp s hi
    have hsp : ContDiff ℝ (⊤ : ℕ∞) (ψ s) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (s, x)) z := by fun_prop
      exact (hloc z).comp z hi
    have hsp' : ContDiff ℝ (⊤ : ℕ∞) (deriv (ψ s)) :=
      contDiffOn_univ.mp
        (hsp.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
    refine ⟨ht, hsp.differentiable (by simp) y,
      hsp'.differentiable (by simp) y, ?_⟩
    have htime : (fun r => ψ r y) =ᶠ[𝓝 s] (fun r => backSolution A r y) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact congrFun (hsame r hr) y
    have hdt : dt ψ s y = dt (backSolution A) s y := htime.deriv_eq
    have hflux : dy (fun r x => (bs + β r x) * ψ r x) s y =
        dy (fun r x => (bs + β r x) * backSolution A r x) s y := by
      simp only [dy, hsame s hs']
    rw [hdt, hflux, hdy₂ s hs']
    exact hpde s hs y

end

end DiffusionWaves.BackExists
