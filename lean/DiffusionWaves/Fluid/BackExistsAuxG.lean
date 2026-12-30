-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxB

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

/-- Continuous partial derivatives on the strip give the total derivative there. -/
lemma strip_hasFDerivWithinAt {A : BackData} {ρ ρs ρy : BackPoint → ℝ}
    (hc : ContinuousOn ρy (backStrip A))
    (h₁ : ∀ p ∈ backStrip A, HasDerivWithinAt (fun s => ρ (s, p.2)) (ρs p) (Icc A.T A.t) p.1)
    (h₂ : ∀ p ∈ backStrip A, HasDerivAt (fun y => ρ (p.1, y)) (ρy p) p.2)
    {p : BackPoint} (hp : p ∈ backStrip A) :
    HasFDerivWithinAt ρ (ρs p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ρy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (backStrip A) p := by
  have hB : HasFDerivWithinAt (fun q : BackPoint => ρ (q.1, p.2))
      (ρs p • ContinuousLinearMap.fst ℝ ℝ ℝ) (backStrip A) p :=
    (h₁ p hp).comp_hasFDerivWithinAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).hasFDerivWithinAt
      (fun q hq => hq.1)
  have hA : HasFDerivWithinAt (fun q : BackPoint => ρ q - ρ (q.1, p.2))
      (ρy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (backStrip A) p := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc₀
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc p hp) c hc₀
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ)] with q hq hqb
    have hstrip : ∀ ξ : ℝ, (q.1, ξ) ∈ backStrip A := fun ξ => ⟨hq.1, mem_univ _⟩
    have hb : ∀ ξ ∈ uIcc p.2 q.2, ‖ρy (q.1, ξ) - ρy p‖ ≤ c := by
      intro ξ hξ
      have hdist : dist (q.1, ξ) p < δ := by
        refine lt_of_le_of_lt ?_ (Metric.mem_ball.mp hqb)
        rw [Prod.dist_eq, Prod.dist_eq]
        apply max_le_max le_rfl
        rw [Real.dist_eq, Real.dist_eq]
        exact abs_sub_left_of_mem_uIcc hξ
      have h := (hd (hstrip ξ) hdist).le
      rwa [Real.dist_eq] at h
    have hder : ∀ ξ ∈ uIcc p.2 q.2,
        HasDerivWithinAt (fun ξ => ρ (q.1, ξ) - ρy p * ξ) (ρy (q.1, ξ) - ρy p)
          (uIcc p.2 q.2) ξ := by
      intro ξ _
      have h := (h₂ (q.1, ξ) (hstrip ξ)).sub ((hasDerivAt_id' ξ).const_mul (ρy p))
      rw [mul_one] at h
      exact h.hasDerivWithinAt
    have hmv := (convex_uIcc p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
      left_mem_uIcc right_mem_uIcc
    have hn : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
    have he : ρ q - ρ (q.1, p.2) - (ρ p - ρ (p.1, p.2)) -
        (ρy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
        ρ (q.1, q.2) - ρy p * q.2 - (ρ (q.1, p.2) - ρy p * p.2) := by
      have hl : (ρy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) = ρy p * (q.2 - p.2) := rfl
      rw [hl]
      simp only [Prod.mk.eta]
      ring
    rw [he]
    exact hmv.trans (mul_le_mul_of_nonneg_left hn hc₀.le)
  have h := hB.add hA
  apply h.congr (fun q _ => _) _
  · intro q _
    simp
  · simp

lemma strip_uniqueDiffOn (A : BackData) : UniqueDiffOn ℝ (backStrip A) :=
  (uniqueDiffOn_Icc A.hT).prod uniqueDiffOn_univ

lemma strip_contDiffOn_succ {A : BackData} {n : ℕ} {ρ ρs ρy : BackPoint → ℝ}
    (hs : ContDiffOn ℝ n ρs (backStrip A)) (hy : ContDiffOn ℝ n ρy (backStrip A))
    (h₁ : ∀ p ∈ backStrip A, HasDerivWithinAt (fun s => ρ (s, p.2)) (ρs p) (Icc A.T A.t) p.1)
    (h₂ : ∀ p ∈ backStrip A, HasDerivAt (fun y => ρ (p.1, y)) (ρy p) p.2) :
    ContDiffOn ℝ (n + 1 : ℕ) ρ (backStrip A) := by
  have h := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (n : WithTop ℕ∞))
    (f := ρ) (strip_uniqueDiffOn A)).mpr
    ⟨fun h => absurd h (by simp), _, (hs.smul contDiffOn_const).add (hy.smul contDiffOn_const),
      fun p hp => strip_hasFDerivWithinAt hy.continuousOn h₁ h₂ hp⟩
  exact_mod_cast h

/-- The function and `m` derivatives in `y` have the regularity `n` on the strip. -/
def backCk (A : BackData) (n : ℕ) : ℕ → (BackPoint → ℝ) → Prop
  | 0, u => ContDiffOn ℝ n u (backStrip A)
  | m + 1, u => ContDiffOn ℝ n u (backStrip A) ∧ backYD A u ∧ backCk A n m (backY u)

lemma backCk_reg {A : BackData} {n m : ℕ} {u : BackPoint → ℝ} (h : backCk A n m u) :
    ContDiffOn ℝ n u (backStrip A) := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

lemma backCk_congr {A : BackData} {n m : ℕ} {u v : BackPoint → ℝ}
    (he : EqOn u v (backStrip A)) (hv : backCk A n m v) : backCk A n m u := by
  induction m generalizing u v with
  | zero => exact ContDiffOn.congr hv he
  | succ m ih =>
    exact ⟨hv.1.congr he, backYD_congr A he hv.2.1, ih (backY_congr A he) hv.2.2⟩

lemma backCk_drop {A : BackData} {n m : ℕ} {u : BackPoint → ℝ}
    (h : backCk A n (m + 1) u) : backCk A n m u := by
  induction m generalizing u with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

lemma backCk_add {A : BackData} {n m : ℕ} {u v : BackPoint → ℝ}
    (hu : backCk A n m u) (hv : backCk A n m v) : backCk A n m (u + v) := by
  induction m generalizing u v with
  | zero => exact ContDiffOn.add hu hv
  | succ m ih =>
    refine ⟨hu.1.add hv.1, fun p hp => (hu.2.1 p hp).add (hv.2.1 p hp), ?_⟩
    apply backCk_congr _ (ih hu.2.2 hv.2.2)
    intro p hp
    exact ((hu.2.1 p hp).hasDerivAt.add (hv.2.1 p hp).hasDerivAt).deriv

lemma backCk_mul {A : BackData} {n m : ℕ} {u v : BackPoint → ℝ}
    (hu : backCk A n m u) (hv : backCk A n m v) : backCk A n m (u * v) := by
  induction m generalizing u v with
  | zero => exact ContDiffOn.mul hu hv
  | succ m ih =>
    refine ⟨hu.1.mul hv.1, fun p hp => (hu.2.1 p hp).mul (hv.2.1 p hp), ?_⟩
    apply backCk_congr _
      (backCk_add (ih hu.2.2 (backCk_drop hv)) (ih (backCk_drop hu) hv.2.2))
    intro p hp
    exact ((hu.2.1 p hp).hasDerivAt.mul (hv.2.1 p hp).hasDerivAt).deriv

lemma backCk_of_jet {A : BackData} {m : ℕ} {u : BackPoint → ℝ}
    (h : backJet A m u) : backCk A 0 m u := by
  have hz : ∀ v : BackPoint → ℝ, backNice A v → ContDiffOn ℝ ((0 : ℕ)) v (backStrip A) := by
    rintro v ⟨M, hM⟩
    exact_mod_cast contDiffOn_zero.mpr hM.cont
  induction m generalizing u with
  | zero => exact hz u h
  | succ m ih => exact ⟨hz u h.1, h.2.1, ih h.2.2⟩

lemma backCk_of_smooth {A : BackData} {I : Set ℝ} (hI : IsOpen I) (hIT : Icc A.T A.t ⊆ I)
    (n m : ℕ) {f : BackPoint → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (I ×ˢ univ)) :
    backCk A n m f := by
  have ho : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hsub : backStrip A ⊆ I ×ˢ univ := fun _ hp => ⟨hIT hp.1, mem_univ _⟩
  have hreg : ∀ g : BackPoint → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g (I ×ˢ univ) →
      ContDiffOn ℝ n g (backStrip A) :=
    fun g hg => (contDiffOn_infty.mp hg n).mono hsub
  have hdiff : ∀ f : BackPoint → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (I ×ˢ univ) →
      ∀ p ∈ I ×ˢ (univ : Set ℝ), HasDerivAt (fun y => f (p.1, y))
        (fderiv ℝ f p (0, 1)) p.2 := by
    intro f hf p hp
    have hd := (hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have hi : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact hd.hasFDerivAt.comp_hasDerivAt p.2 hi
  induction m generalizing f with
  | zero => exact hreg f hf
  | succ m ih =>
    refine ⟨hreg f hf, fun p hp => (hdiff f hf p (hsub hp)).differentiableAt, ih ?_⟩
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) (I ×ˢ univ) :=
      hf.fderiv_of_isOpen ho (by simp)
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p (0, 1)) (I ×ˢ univ) :=
      hfd.clm_apply contDiffOn_const
    apply hc.congr
    intro p hp
    exact (hdiff f hf p hp).deriv

/-- The set of times where the Gaussian start is smooth. -/
lemma backBase_smooth (A : BackData) :
    ∃ I : Set ℝ, IsOpen I ∧ Icc A.T A.t ⊆ I ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (backBase A) (I ×ˢ univ) := by
  have hD := A.hD
  refine ⟨{s | 0 < 1 + A.D * (A.t - s)}, isOpen_lt continuous_const (by fun_prop), ?_, ?_⟩
  · intro s hs
    have hr : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
    change 0 < 1 + A.D * (A.t - s)
    positivity
  · intro p hp
    have ha : 0 < 1 + A.D * (A.t - p.1) := hp.1
    apply ContDiffAt.contDiffWithinAt
    unfold backBase gaussian
    apply ContDiffAt.mul
    · apply ContDiffAt.inv
      · apply ContDiffAt.sqrt
        · fun_prop
        · positivity
      · positivity
    · apply ContDiffAt.exp
      apply ContDiffAt.mul
      · apply ContDiffAt.neg
        apply ContDiffAt.div
        · fun_prop
        · fun_prop
        · positivity
      · fun_prop

end

end DiffusionWaves.BackExists
