-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxSmooth

import Mathlib.Tactic

@[expose] public section

/-! # Derivatives in `x` of the smooth part -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Translations and derivatives in `x` -/

lemma N2_trans {a b γ x : ℝ} {ρ : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) {f : STV → ℝ} (hf : Measurable f) :
    N2 a b γ ρ (aE fun z => f (z.1, x + z.2.1, z.2.2)) = N2 a b γ ρ (aE f) := by
  unfold N2 I2
  congr 1
  refine lintegral_congr fun t => ?_
  have hm : Measurable fun z : Phase => ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * (ρ z.2 * aE f (t, z) ^ 2) := by
    have h1 : Measurable fun z : Phase => aE f (t, z) := (aE_meas hf).comp measurable_prodMk_left
    fun_prop
  rw [← trans_lint hm (-x)]
  refine lintegral_congr fun z => ?_
  have e : z.1 - -x = x + z.1 := by ring
  dsimp only
  rw [e]
  rfl

/-- The translation of an element. -/
lemma trl {a b γ : ℝ} (u : ZS (wp4 a b γ)) (x : ℝ) : ∃ w : ZS (wp4 a b γ), ∀ z, ev w z = ev u (z.1, x + z.2.1, z.2.2) := by
  have hm : Measurable fun z : STV => ev u (z.1, x + z.2.1, z.2.2) := (ev_meas u).comp (by fun_prop)
  obtain ⟨w, hw, _⟩ := mk4 (γ := γ) hm (fun z hz => ev_off u hz) (norm_nonneg u) (sup_of fun z hz => ev_abs u (z.1, x + z.2.1, z.2.2))
    (by rw [N2_trans (rn_meas 3) (ev_meas u)]; exact ev4_L2 u)
  exact ⟨w, hw⟩

lemma duh_trans (a x : ℝ) (q : STV → ℝ) (z : STV) : duh a (fun y => q (y.1, x + y.2.1, y.2.2)) z = duh a q (z.1, x + z.2.1, z.2.2) := by
  unfold duh
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  congr 3; ring

lemma win_trans {a b : ℝ} (f : STV → ℝ) (x : ℝ) (z : STV) : win a b f (z.1, x + z.2.1, z.2.2) = win a b (fun y => f (y.1, x + y.2.1, y.2.2)) z := by
  by_cases hz : z.1 ∈ Ico a b
  · rw [win_on hz, win_on (z := (z.1, x + z.2.1, z.2.2)) hz]
  · rw [win_off hz, win_off (z := (z.1, x + z.2.1, z.2.2)) hz]

lemma dX_iter (h : ℝ → Vec3 → ℝ) (j : ℕ) : dX^[j] h = fun x v => iteratedDeriv j (fun x' => h x' v) x := by
  induction j with
  | zero => funext x v; simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; funext x v; rw [iteratedDeriv_succ]; rfl

lemma iter_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {c : ℝ → E}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (j : ℕ) : iteratedDeriv j (fun x => L (c x)) = fun x => L (iteratedDeriv j c x) := by
  induction j with
  | zero => funext x; simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have hd : DifferentiableAt ℝ (iteratedDeriv n c) x := (hc.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top n)) x
    exact (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

/-- The translations of the operators. -/
lemma Kt_trans (u w : STV → ℝ) (x : ℝ) (h : ∀ z, w z = u (z.1, x + z.2.1, z.2.2)) (z : STV) : Kt w z = Kt u (z.1, x + z.2.1, z.2.2) := by
  unfold Kt opR
  exact integral_congr_ae (Eventually.of_forall fun v => congrArg (fun y => kG z.2.2 v * y) (h (z.1, z.2.1, v)))

lemma Gm_trans (u w : STV → ℝ) (x : ℝ) (h : ∀ z, w z = u (z.1, x + z.2.1, z.2.2)) (z : STV) : Gm w w z = Gm u u (z.1, x + z.2.1, z.2.2) := by
  have e : (fun v => w (z.1, z.2.1, v)) = fun v => u (z.1, x + z.2.1, v) := funext fun v => h (z.1, z.2.1, v)
  unfold Gm
  rw [e]

/-- The equation for a translation. -/
lemma trl_eq {a b γ x : ℝ} {oL : ZS (wp4' a b γ) →L[ℝ] ZS (wp4 a b γ)} (h1 : ∀ q z, ev (oL q) z = win a b (duh a (ev q)) z)
    {g c : ZS (wp4 a b γ)} {q : ZS (wp4' a b γ)} {G : STV → ℝ} (hc : ∀ z, ev c z = ev g (z.1, x + z.2.1, z.2.2))
    (hg : ∀ z, ev g z = win a b (duh a G) z) (hq : ∀ z : STV, z.1 ∈ Ico a b → ev q z = G (z.1, x + z.2.1, z.2.2)) : c = oL q := by
  refine ev_ext fun z => ?_
  rw [ev_oL h1 (f := fun y => G (y.1, x + y.2.1, y.2.2)) hq z, hc, hg, win_trans]
  exact win_congr fun _ => (duh_trans a x G z).symm

lemma tr_trans {δ : ℝ} {u w : STV → ℝ} {x : ℝ} (h : ∀ z, w z = u (z.1, x + z.2.1, z.2.2)) (z : STV) :
    tr δ 4 w z = tr δ 4 u (z.1, x + z.2.1, z.2.2) := by unfold tr; rw [h]

/-- The smooth part with a truncated nonlinearity is continuous in `x`. -/
lemma TEq.cont {δ l a b : ℝ} {g : ZS (wp4 a b (-l))} {σ : ℝ → ZS (wp4' a b (-l))} (hσ : Continuous σ)
    (hσt : ∀ x z, ev (σ x) z = ev (σ 0) (z.1, x + z.2.1, z.2.2)) (hg : TEq δ (σ 0) g)
    (hlip : ∀ (S S' : ZS (wp4' a b (-l))) (g g' : ZS (wp4 a b (-l))), TEq δ S g → TEq δ S' g' → ‖g - g'‖ ≤ 2 * ‖S - S'‖) (t : ℝ) (v : Vec3) :
    Continuous fun x => ev g (t, x, v) := by
  choose c hc using trl g
  have hT : ∀ x, TEq δ (σ x) (c x) := fun x z => by
    rw [hc x z, hg, win_trans]
    refine win_congr fun _ => ?_
    rw [← duh_trans a x]
    congr 1
    funext y
    rw [Kt_trans _ _ x (hc x) y, Gm_trans _ _ x (tr_trans (hc x)) y, hσt x y]
  have hcc : Continuous c := by
    rw [continuous_iff_continuousAt]
    intro y
    have h1 : Tendsto (fun x => 2 * ‖σ x - σ y‖) (𝓝 y) (𝓝 0) := by
      have h2 : Tendsto (fun x => σ x - σ y) (𝓝 y) (𝓝 (σ y - σ y)) := (hσ.tendsto y).sub tendsto_const_nhds
      rw [sub_self] at h2
      simpa using (h2.norm).const_mul 2
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun x => hlip _ _ _ _ (hT x) (hT y)) h1)
  have hv : (fun x => ev g (t, x, v)) = fun x => evL (t, 0, v) (c x) := funext fun x => by
    rw [evL_apply, hc]
    dsimp only
    rw [add_zero]
  rw [hv]
  exact (evL (P := wp4 a b (-l)) (t, 0, v)).continuous.comp hcc

/-- The abstract form of the smoothness: the solution of the quadratic equation, and its derivatives. -/
theorem abs_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (oL : F →L[ℝ] E) (oK : E →L[ℝ] F) (oG : E →L[ℝ] E →L[ℝ] F) {c : ℝ → E} {σ : ℝ → F} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ)
    (heq : ∀ x, c x = oL (oK (c x) + oG (c x) (c x) + σ x)) (h4 : ∀ u, ‖oL (oK u)‖ ≤ 1 / 4 * ‖u‖)
    (h5 : ∀ x u, ‖oL (oG u (c x))‖ ≤ 1 / 8 * ‖u‖) (h6 : ∀ x u, ‖oL (oG (c x) u)‖ ≤ 1 / 8 * ‖u‖) :
    ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ j : ℕ, ∃ q : F, iteratedDeriv j c 0 = oL q := by
  have hcs : ContDiff ℝ (⊤ : ℕ∞) c := by
    refine smooth_curve (oL.comp oK) ((ContinuousLinearMap.compL ℝ E F E oL).comp oG)
      (s := fun x => oL (σ x)) (oL.contDiff.comp hσ) (fun x => ?_) (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h4)
      (fun x u => h5 x u) fun x u => h6 x u
    change c x = oL (oK (c x)) + oL (oG (c x) (c x)) + oL (σ x)
    nth_rewrite 1 [heq x]
    rw [map_add, map_add]
  refine ⟨hcs, fun j => ?_⟩
  let Q : ℝ → F := fun x => oK (c x) + oG (c x) (c x) + σ x
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := ((oK.contDiff.comp hcs).add ((oG.contDiff.comp hcs).clm_apply hcs)).add hσ
  refine ⟨iteratedDeriv j Q 0, ?_⟩
  have e : c = fun x => oL (Q x) := funext heq
  have h := congrFun (iter_clm oL hQ j) 0
  nth_rewrite 1 [e]; exact h

/-- The derivatives in `x`, from a smooth curve of translations. -/
lemma derivs_of_curve {P : WP} {f : STV → ℝ} {c : ℝ → ZS P} (hc : ∀ x z, ev (c x) z = f (z.1, x + z.2.1, z.2.2)) (hcs : ContDiff ℝ (⊤ : ℕ∞) c) :
    (∀ t v, ContDiff ℝ (⊤ : ℕ∞) fun x => f (t, x, v)) ∧
      ∀ (j : ℕ) (z : STV), (dX^[j] fun x v => f (z.1, x, v)) z.2.1 z.2.2 = ev (iteratedDeriv j c 0) z := by
  have hval : ∀ t x v, (fun y => f (t, y + x, v)) = fun y => evL (t, x, v) (c y) := fun t x v => funext fun y => by
    rw [evL_apply, hc]
  refine ⟨fun t v => ?_, fun j z => ?_⟩
  · have h := hval t 0 v
    simp only [add_zero] at h
    rw [h]; exact (evL (P := P) (t, 0, v)).contDiff.comp hcs
  · rw [dX_iter]
    dsimp only
    have e := congrFun (iter_clm (evL (P := P) (z.1, z.2.1, z.2.2)) hcs j) 0
    rw [← hval z.1 z.2.1 z.2.2] at e
    have e2 : iteratedDeriv j (fun y => f (z.1, y + z.2.1, z.2.2)) 0 = iteratedDeriv j (fun x' => f (z.1, x', z.2.2)) z.2.1 := by
      have h := congrFun (iteratedDeriv_comp_add_const j (fun x' => f (z.1, x', z.2.2)) z.2.1) 0
      rw [zero_add] at h
      exact h
    rw [← e2, e]; rfl

/-- The derivatives of the smooth part. -/
theorem smooth_derivs {l δ a b : ℝ} (oL : ZS (wp4' a b (-l)) →L[ℝ] ZS (wp4 a b (-l)))
    (oK : ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4' a b (-l))) (oG : ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4' a b (-l)))
    (h1 : ∀ q z, ev (oL q) z = win a b (duh a (ev q)) z) (h2 : ∀ u z, ev (oK u) z = win a b (Kt (ev u)) z)
    (h3 : ∀ u w z, ev (oG u w) z = win a b (Gm (ev u) (ev w)) z) (h4 : ∀ u, ‖oL (oK u)‖ ≤ 1 / 4 * ‖u‖)
    (h5 : ∀ (u w : ZS (wp4 a b (-l))), PB 4 δ (ev w) → ‖oL (oG u w)‖ ≤ 1 / 8 * ‖u‖) {g : ZS (wp4 a b (-l))} {σ : ℝ → ZS (wp4' a b (-l))}
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hσt : ∀ x z, ev (σ x) z = ev (σ 0) (z.1, x + z.2.1, z.2.2)) (hgδ : PB 4 δ (ev g))
    (hg : ∀ z, ev g z = win a b (duh a fun y => Kt (ev g) y + Gm (ev g) (ev g) y + ev (σ 0) y) z) :
    (∀ t v, ContDiff ℝ (⊤ : ℕ∞) fun x => ev g (t, x, v)) ∧ ∀ j : ℕ, ∃ (u : ZS (wp4 a b (-l))) (q : ZS (wp4' a b (-l))), u = oL q ∧
      ∀ z : STV, (dX^[j] fun x v => ev g (z.1, x, v)) z.2.1 z.2.2 = ev u z := by
  choose c hc using trl g
  have hcδ : ∀ x, PB 4 δ (ev (c x)) := fun x => ⟨ev_meas _, fun z => by rw [hc]; exact hgδ.2 (z.1, x + z.2.1, z.2.2)⟩
  have heq : ∀ x, c x = oL (oK (c x) + oG (c x) (c x) + σ x) := fun x => trl_eq h1 (hc x) hg fun y hy => by
    rw [ev_add, ev_add, h2, h3, win_on hy, win_on hy, hσt x y, Kt_trans _ _ x (hc x) y, Gm_trans _ _ x (hc x) y]
  have hsym : ∀ x u, oG (c x) u = oG u (c x) := fun x u => ev_ext fun z => by
    rw [h3, h3, show Gm (ev (c x)) (ev u) = Gm (ev u) (ev (c x)) from funext fun z => Gm_symm _ _ z]
  obtain ⟨hcs, hq⟩ := abs_smooth oL oK oG hσ heq h4 (fun x u => h5 u (c x) (hcδ x)) fun x u => by rw [hsym]; exact h5 u (c x) (hcδ x)
  obtain ⟨hs, hd⟩ := derivs_of_curve hc hcs
  refine ⟨hs, fun j => ?_⟩
  obtain ⟨q, hq⟩ := hq j
  exact ⟨iteratedDeriv j c 0, q, hq, fun z => hd j z⟩

end DiffusionWaves.SplitAux
