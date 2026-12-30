-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxI

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

import Mathlib.Tactic

@[expose] public section

/-!
# The mass coordinate of a gas, and the equations of its fluid
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- A function with smooth partial derivatives is smooth. -/
lemma sm_of_partials {J : Set ℝ} (hJ : IsOpen J) {Y A B : ℝ → ℝ → ℝ} (hA : Sm J A) (hB : Sm J B)
    (dA : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => Y s x) (A t x) t) (dB : ∀ t ∈ J, ∀ x, HasDerivAt (Y t) (B t x) x) : Sm J Y := by
  have hO : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
  set f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (A t x) with hf₁
  set f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (B t x) with hf₂
  have hd : ∀ q ∈ J ×ˢ (univ : Set ℝ), HasFDerivAt (Function.uncurry Y) ((f₁ q.1 q.2).coprod (f₂ q.1 q.2)) q := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have hn : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, x), v.1 ∈ J := continuous_fst.continuousAt.eventually_mem (hJ.mem_nhds ht)
    have cA := (hA.at hJ ht x).continuousAt
    have cB := (hB.at hJ ht x).continuousAt
    have L := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)
    refine (hasStrictFDerivAt_uncurry_coprod (f := Y) (f₁ := f₁) (f₂ := f₂) (u := (t, x)) ?_ ?_ ?_ ?_).hasFDerivAt
    · filter_upwards [hn] with v hv
      exact (dA v.1 hv v.2).hasFDerivAt
    · filter_upwards [hn] with v hv
      exact (dB v.1 hv v.2).hasFDerivAt
    · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp cA
    · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp cB
  refine (contDiffOn_infty_iff_fderiv_of_isOpen hO).mpr ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, ?_⟩
  have e : ∀ q ∈ J ×ˢ (univ : Set ℝ), fderiv ℝ (Function.uncurry Y) q =
      Function.uncurry A q • ContinuousLinearMap.fst ℝ ℝ ℝ + Function.uncurry B q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro q hq
    rw [(hd q hq).fderiv]
    ext <;> simp [hf₁, hf₂, Function.uncurry]
  exact ((ContDiffOn.smul hA contDiffOn_const).add (ContDiffOn.smul hB contDiffOn_const)).congr e

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

section Mass

variable (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) (h2 : ∀ k, (∫⁻ r, ∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) < ⊤)
  {J : Set ℝ} (hJ : IsOpen J) (hJa : J ⊆ Ico (a + 1) b)

include h hε h2 hJ hJa

lemma Gs.mc : MC J (rhx (mm a b f)) (ux (mm a b f) 0) (massY (a + 1) f) := by
  have hf := h.fs hε h2 hJ hJa
  set m := mm a b f with hm
  have lm : ∀ k n, LC univ n (m k) := fun k n => mol_LC (h.qm_av k) (h2 k) n ts_chi ts_chi
  have sm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (m k)) := fun k => mol_smooth ts_chi ts_chi (h.qm_av k)
  have cx : ∀ k t, Continuous (m k t) := fun k t => (sm k).continuous.comp (by fun_prop : Continuous fun x : ℝ => (t, x))
  have ct : ∀ k x, Continuous fun t => m k t x := fun k x => (sm k).continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, x))
  have sJ : ∀ k, Sm J (m k) := fun k => (lm k 0).1.mono (subset_univ _)
  set Z : ℝ → ℝ → ℝ := fun t x => (∫ r in (0 : ℝ)..x, (1 + m 0 t r)) - ∫ r in (a + 1)..t, m 1 r 0 with hZ
  have eZ : ∀ t ∈ J, ∀ x, massY (a + 1) f t x = Z t x := by
    intro t ht x
    unfold massY
    simp only [hZ]
    congr 1
    · refine intervalIntegral.integral_congr fun r _ => ?_
      exact (h.state hε (hJa ht) r).1
    · refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (hJa ht).1] at hr
      exact (h.state hε ⟨hr.1, hr.2.trans_lt (hJa ht).2⟩ 0).2.2.2.2.2.2.2
  have dB : ∀ t ∈ J, ∀ x, HasDerivAt (Z t) (1 + m 0 t x) x := by
    intro t _ x
    have hc : Continuous fun r => 1 + m 0 t r := continuous_const.add (cx 0 t)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).sub_const _
  have dA : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => Z s x) (-m 1 t x) t := by
    intro t ht x
    have sd := (lm 0 1).2.1.1
    obtain ⟨C, hC⟩ := (lm 0 1).2.1.2.1 (Icc (t - 1) (t + 1)) (subset_univ _) isCompact_Icc
    have cd : ∀ s, Continuous (dt (m 0) s) := fun s => sm_slice isOpen_univ sd (mem_univ s)
    have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := x) (μ := volume) (x₀ := t)
      (F := fun s r => 1 + m 0 s r) (F' := fun s r => dt (m 0) s r) (bound := fun _ => C) (s := Metric.ball t 1)
      (Metric.ball_mem_nhds t one_pos) (Eventually.of_forall fun s => (continuous_const.add (cx 0 s)).aestronglyMeasurable)
      ((continuous_const.add (cx 0 t)).intervalIntegrable _ _) (cd t).aestronglyMeasurable
      (Eventually.of_forall fun r _ s hs => by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        exact hC s ⟨by linarith [hs.1], by linarith [hs.2]⟩ r)
      intervalIntegrable_const (Eventually.of_forall fun r _ s _ => ((lm 0 0).1.hasDt isOpen_univ (mem_univ s) r).1.const_add 1)).2
    have h2 : HasDerivAt (fun s => ∫ r in (a + 1)..s, m 1 r 0) (m 1 t 0) t :=
      intervalIntegral.integral_hasDerivAt_right ((ct 1 0).intervalIntegrable _ _) ((ct 1 0).stronglyMeasurableAtFilter _ _) (ct 1 0).continuousAt
    have h3 : (∫ r in (0 : ℝ)..x, dt (m 0) t r) = m 1 t 0 - m 1 t x := by
      have e : ∀ r, dt (m 0) t r = -dy (m 1) t r := fun r => by linarith [(h.cons (hJa ht) r).1]
      have h4 : ∀ r ∈ uIcc 0 x, HasDerivAt (m 1 t) (dy (m 1) t r) r := fun r _ => ((lm 1 0).1.hasDy isOpen_univ (mem_univ t) r).1
      have cd1 : Continuous (dy (m 1) t) := sm_slice isOpen_univ (lm 1 1).2.2.1 (mem_univ t)
      simp only [e]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt h4 (cd1.intervalIntegrable _ _)]
      ring
    have h5 := h1.sub h2
    rw [h3] at h5
    refine h5.congr_deriv ?_
    ring
  have sB : Sm J fun t x => 1 + m 0 t x := Sm.add contDiffOn_const (sJ 0)
  have sA : Sm J fun t x => -m 1 t x := ContDiffOn.neg (sJ 1)
  have sZ := sm_of_partials hJ sA sB dA dB
  refine
    { isOpen := hJ
      lo := hf.ρlo
      hi := hf.ρhi
      smY := sZ.congr eZ
      dyY := fun t ht x => by rw [dy_congr eZ t ht]; exact (dB t ht x).deriv
      dtY := fun t ht x => by
        rw [dt_congr hJ eZ t ht]
        refine (dA t ht x).deriv.trans ?_
        have hr : rhx m t x ≠ 0 := by linarith [hf.ρlo t ht x]
        change -m 1 t x = -(rhx m t x * ((rhx m t x)⁻¹ * m 1 t x))
        field_simp
      bcρ := hf.bρ
      bcu := fun n => (hf.lu 0 n).toBC }

lemma Gs.rep (V : FluidPar) : Rep J V (massY (a + 1) f) (rhx (mm a b f)) (thx (mm a b f)) (ux (mm a b f)) (Phx (mm a b f))
    (gasFlow V (a + 1) f) := by
  have st := fun t (ht : t ∈ J) x => h.state hε (hJa ht) x
  have e0 : ∀ t ∈ J, ∀ y, dens (gasAt (a + 1) f t y) = cy (massY (a + 1) f) (rhx (mm a b f)) t y := fun t ht y => (st t ht _).1
  have eu : ∀ (i : Fin 3), ∀ t ∈ J, ∀ y, meanV (gasAt (a + 1) f t y) i = cy (massY (a + 1) f) (ux (mm a b f) i) t y :=
    fun i t ht y => (st t ht _).2.1 i
  have eθ : ∀ t ∈ J, ∀ y, tempV (gasAt (a + 1) f t y) = cy (massY (a + 1) f) (thx (mm a b f)) t y := fun t ht y => (st t ht _).2.2.1
  have f0 : ∀ t ∈ J, ∀ y, fluxPhi (gasAt (a + 1) f t y) 0 = cy (massY (a + 1) f) (Phx (mm a b f) 0) t y := fun t ht y => (st t ht _).2.2.2.1
  have f1 : ∀ t ∈ J, ∀ y, fluxPhi (gasAt (a + 1) f t y) 1 = cy (massY (a + 1) f) (Phx (mm a b f) 1) t y := fun t ht y => (st t ht _).2.2.2.2.1
  have f2 : ∀ t ∈ J, ∀ y, fluxPhi (gasAt (a + 1) f t y) 2 = cy (massY (a + 1) f) (Phx (mm a b f) 2) t y := fun t ht y => (st t ht _).2.2.2.2.2.1
  have f3 : ∀ t ∈ J, ∀ y, fluxHeat (gasAt (a + 1) f t y) = cy (massY (a + 1) f) (Phx (mm a b f) 3) t y := fun t ht y => (st t ht _).2.2.2.2.2.2.1
  have ep : ∀ t ∈ J, ∀ y, dens (gasAt (a + 1) f t y) * tempV (gasAt (a + 1) f t y) =
      cy (massY (a + 1) f) (fun t x => rhx (mm a b f) t x * thx (mm a b f) t x) t y := fun t ht y => by rw [e0 t ht, eθ t ht]; rfl
  have eS : ∀ t ∈ J, ∀ y, 3 / 2 * Real.log (tempV (gasAt (a + 1) f t y)) - Real.log (dens (gasAt (a + 1) f t y)) =
      cy (massY (a + 1) f) (fun t x => 3 / 2 * Real.log (thx (mm a b f) t x) - Real.log (rhx (mm a b f) t x)) t y := fun t ht y => by
    rw [e0 t ht, eθ t ht]; rfl
  refine ⟨eu 0, eu 1, eu 2, ep, eS, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · change fluxPhi (gasAt (a + 1) f t y) 0 - V.μ₁ * dy (fun t y => meanV (gasAt (a + 1) f t y) 0) t y = _
    rw [f0 t ht, dy_congr (eu 0) t ht]
  · change fluxPhi (gasAt (a + 1) f t y) 1 - V.μ₂ * dy (fun t y => meanV (gasAt (a + 1) f t y) 1) t y = _
    rw [f1 t ht, dy_congr (eu 1) t ht]
  · change fluxPhi (gasAt (a + 1) f t y) 2 - V.μ₂ * dy (fun t y => meanV (gasAt (a + 1) f t y) 2) t y = _
    rw [f2 t ht, dy_congr (eu 2) t ht]
  · change fluxHeat (gasAt (a + 1) f t y) / tempV (gasAt (a + 1) f t y) -
      V.α * (dy (fun t y => 3 / 2 * Real.log (tempV (gasAt (a + 1) f t y)) - Real.log (dens (gasAt (a + 1) f t y))) t y +
        dy (fun t y => dens (gasAt (a + 1) f t y) * tempV (gasAt (a + 1) f t y)) t y / (dens (gasAt (a + 1) f t y) * tempV (gasAt (a + 1) f t y))) = _
    rw [f3 t ht, dy_congr eS t ht, dy_congr ep t ht, ep t ht, eθ t ht]
  · change fluxHeat (gasAt (a + 1) f t y) * dy (fun t y => tempV (gasAt (a + 1) f t y)) t y / tempV (gasAt (a + 1) f t y) ^ 2 +
      (fluxPhi (gasAt (a + 1) f t y) 0 * dy (fun t y => meanV (gasAt (a + 1) f t y) 0) t y +
        fluxPhi (gasAt (a + 1) f t y) 1 * dy (fun t y => meanV (gasAt (a + 1) f t y) 1) t y +
        fluxPhi (gasAt (a + 1) f t y) 2 * dy (fun t y => meanV (gasAt (a + 1) f t y) 2) t y) / tempV (gasAt (a + 1) f t y) = _
    rw [f3 t ht, f0 t ht, f1 t ht, f2 t ht, dy_congr eθ t ht, dy_congr (eu 0) t ht, dy_congr (eu 1) t ht, dy_congr (eu 2) t ht, eθ t ht]

/-- The fluid of a gas satisfies the equations. -/
theorem Gs.solves {V : FluidPar} (hV : V.γ = 5 / 3) : (gasFlow V (a + 1) f).Solves V J :=
  (h.rep hε h2 hJ hJa V).solves (h.fs hε h2 hJ hJa) (h.mc hε h2 hJ hJa) hV

end Mass

end DiffusionWaves.FB
