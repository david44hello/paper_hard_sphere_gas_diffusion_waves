-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxE

public import DiffusionWaves.Kinetic.FluidBoundsAuxG

import Mathlib.Tactic

@[expose] public section

/-!
# The smooth part and the rough part

The functions of the splitting, cut off outside of `[a, T]`, their measurability, and the derivatives of their moments.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- Joint measurability of a function of `(t, x, v)`. -/
def Jm (h : ℝ → ℝ → Vec3 → ℝ) : Prop := Measurable fun q : ℝ × Phase => h q.1 q.2.1 q.2.2

/-- The derivative of the order `j` in `x` of the smooth part, cut off outside of `[a, T]`. -/
noncomputable def Dg (a T : ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (j : ℕ) (t x : ℝ) (v : Vec3) : ℝ :=
  (Icc a T).indicator (fun t => (dX^[j] (g t)) x v) t

lemma Dg_mem {a T : ℝ} {g : ℝ → ℝ → Vec3 → ℝ} {t : ℝ} (ht : t ∈ Icc a T) (j : ℕ) (x : ℝ) : Dg a T g j t x = (dX^[j] (g t)) x := by
  funext v; unfold Dg; rw [indicator_of_mem ht]

lemma Dg_notMem {a T : ℝ} {g : ℝ → ℝ → Vec3 → ℝ} {t : ℝ} (ht : t ∉ Icc a T) (j : ℕ) (x : ℝ) : Dg a T g j t x = fun _ => 0 := by
  funext v; unfold Dg; rw [indicator_of_notMem ht]

lemma jm_cut {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (a T : ℝ) : Jm (Dg a T h 0) := by
  have h2 : MeasurableSet {q : ℝ × Phase | q.1 ∈ Icc a T} := measurable_fst measurableSet_Icc
  have e : (fun q : ℝ × Phase => Dg a T h 0 q.1 q.2.1 q.2.2) = {q : ℝ × Phase | q.1 ∈ Icc a T}.indicator fun q => h q.1 q.2.1 q.2.2 := by
    funext q
    by_cases hq : q.1 ∈ Icc a T
    · rw [indicator_of_mem (show q ∈ {q : ℝ × Phase | q.1 ∈ Icc a T} from hq), Dg_mem hq]; rfl
    · rw [indicator_of_notMem (show q ∉ {q : ℝ × Phase | q.1 ∈ Icc a T} from hq), Dg_notMem hq]
  unfold Jm
  rw [e]
  exact Measurable.indicator hh h2

/-- The derivative in `x` of a jointly measurable function is jointly measurable. -/
lemma jm_deriv {h h' : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (hd : ∀ t x v, HasDerivAt (fun x => h t x v) (h' t x v) x) : Jm h' := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (q : ℝ × Phase) => ((1 : ℝ) / (n + 1))⁻¹ *
    (h q.1 (q.2.1 + 1 / (n + 1)) q.2.2 - h q.1 q.2.1 q.2.2)) (fun n => ?_) ?_
  · have h1 : Measurable fun q : ℝ × Phase => h q.1 (q.2.1 + 1 / ((n : ℝ) + 1)) q.2.2 :=
      hh.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, ((q.2.1 + 1 / ((n : ℝ) + 1), q.2.2) : Phase)))
    exact (h1.sub hh).const_mul _
  · rw [tendsto_pi_nhds]
    intro q
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hd q.1 q.2.1 q.2.2)
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
        simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
    exact h1.comp h2

section Smooth

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hS : Split p γ C ε a b f d₁ g s)
  {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

lemma Dg_smooth (j : ℕ) (t : ℝ) (v : Vec3) : ContDiff ℝ (⊤ : ℕ∞) fun x => Dg a T g j t x v := by
  by_cases ht : t ∈ Icc a T
  · simp only [Dg_mem ht]
    have hsm := hS.g_smooth t ⟨ht.1, ht.2.trans_lt hT.2⟩ v
    have : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun x => (dX^[j] (g t)) x v := by
      intro j
      induction j with
      | zero => exact hsm
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        exact (contDiff_infty_iff_deriv.mp ih).2
    exact this j
  · simp only [Dg_notMem ht]
    exact contDiff_const

lemma Dg_deriv (j : ℕ) (t x : ℝ) (v : Vec3) : HasDerivAt (fun x => Dg a T g j t x v) (Dg a T g (j + 1) t x v) x := by
  have h1 := (((Dg_smooth hS hT j t v).differentiable (by simp)) x).hasDerivAt
  have e : deriv (fun x => Dg a T g j t x v) x = Dg a T g (j + 1) t x v := by
    by_cases ht : t ∈ Icc a T
    · rw [Dg_mem ht, Function.iterate_succ_apply']
      simp only [Dg_mem ht]
      rfl
    · rw [Dg_notMem ht]
      simp only [Dg_notMem ht, deriv_const]
  rwa [e] at h1

lemma Dg_jm (j : ℕ) : Jm (Dg a T g j) := by
  induction j with
  | zero => exact jm_cut hS.meas_g a T
  | succ j ih => exact jm_deriv ih (Dg_deriv hS hT j)

lemma Dg_meas (j : ℕ) (t x : ℝ) : Measurable (Dg a T g j t x) :=
  (Dg_jm hS hT j).comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))

/-- The derivatives are bounded on `[a, T]`. -/
lemma Dg_dc (j : ℕ) : ∃ B, ∀ t x, Dc B (Dg a T g j t x) := by
  obtain ⟨B, hB, -⟩ := hS.g_tame j T hT
  refine ⟨|B|, fun t x => ⟨Dg_meas hS hT j t x, fun v => ?_⟩⟩
  have h4 : 0 < ang v ^ 4 := pow_pos (ang_pos v) 4
  by_cases ht : t ∈ Icc a T
  · have := (hB t ht).1 x v
    rw [Dg_mem ht, ← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]
    exact this.trans (le_abs_self B)
  · rw [Dg_notMem ht, abs_zero]
    positivity

/-- The bound for `g` itself. -/
lemma Dg_zero_dc {η t₁ : ℝ} (hη : 0 ≤ η) (hb : ∀ t ∈ Icc t₁ T, ∀ x v, ang v ^ 4 * |g t x v| ≤ η) {t : ℝ} (ht : t₁ ≤ t) (x : ℝ) :
    Dc η (Dg a T g 0 t x) := by
  refine ⟨Dg_meas hS hT 0 t x, fun v => ?_⟩
  have h4 : 0 < ang v ^ 4 := pow_pos (ang_pos v) 4
  by_cases h' : t ∈ Icc a T
  · rw [Dg_mem h', ← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]
    exact hb t ⟨ht, h'.2⟩ x v
  · rw [Dg_notMem h', abs_zero]
    positivity

/-! ### Moments -/

lemma mgD_jm (j : ℕ) (k : Fin 9) : Measurable (Function.uncurry fun t x => mg (Dg a T g j t x) k) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => sM q.2 * (phi k q.2 * Dg a T g j q.1.1 q.1.2 q.2) :=
    (measurable_sM.comp measurable_snd).mul (((phi_meas k).comp measurable_snd).mul
      ((Dg_jm hS hT j).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma mgD_av (j : ℕ) (k : Fin 9) : ∃ C, Av C fun t x => mg (Dg a T g j t x) k := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT j
  obtain ⟨Cg, -, hg⟩ := mg_le
  exact ⟨Cg * B, mgD_jm hS hT j k, Eventually.of_forall fun q => hg B _ (hB q.1 q.2) k⟩

lemma mgD_deriv (j : ℕ) (k : Fin 9) (t x : ℝ) : HasDerivAt (fun x => mg (Dg a T g j t x) k) (mg (Dg a T g (j + 1) t x) k) x := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT (j + 1)
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT j
  have hm : ∀ j x, AEStronglyMeasurable (fun v => sM v * (phi k v * Dg a T g j t x v)) volume := fun j x =>
    (measurable_sM.mul ((phi_meas k).mul (Dg_meas hS hT j t x))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := fun x v => sM v * (phi k v * Dg a T g j t x v))
    (F' := fun x v => sM v * (phi k v * Dg a T g (j + 1) t x v)) (bound := fun v => 3 * B * (ang v ^ 3 * sM v)) univ_mem
    (Eventually.of_forall fun x => hm j x) (((pg_phi k).mul (hB₀ t x).pg).int) (hm (j + 1) x) ?_ ((sM_int 3).const_mul _) ?_).2
  · refine Eventually.of_forall fun v x _ => ?_
    have h1 := sM_pos v
    have h3 := ang_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM v * (3 * ang v ^ 3 * B) := by gcongr; exacts [phi_bd k v, (hB t x).le v]
      _ = _ := by ring
  · exact Eventually.of_forall fun v x _ => ((Dg_deriv hS hT j t x v).const_mul (phi k v)).const_mul (sM v)

end Smooth

/-! ### Means and derivatives -/

/-- Integration by parts in a mean. -/
lemma mol_parts {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {Q Q' : ℝ → ℝ → ℝ} {C C' : ℝ} (h : Av C Q) (h' : Av C' Q')
    (hd : ∀ t x, HasDerivAt (Q t) (Q' t x) x) (hc : ∀ t, Continuous (Q' t)) (t x : ℝ) : Mol α (deriv β) Q t x = Mol α β Q' t x := by
  have i1 := molI_int hα hβ.deriv h t x
  have i2 := molI_int hα hβ h' t x
  rw [mol_prod hα hβ.deriv h, mol_prod hα hβ h', Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at i1 i2
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have dβ : ∀ q, HasDerivAt (fun q => β (x - q)) (-deriv β (x - q)) q := fun q =>
    HasDerivAt.comp_const_sub x q ((hβ.smooth.differentiable (by simp)) (x - q)).hasDerivAt
  have cs : ∀ {φ : ℝ → ℝ}, Ts φ → HasCompactSupport fun q => φ (x - q) := fun {φ} hφ =>
    HasCompactSupport.intro (isCompact_Icc (a := x - 1) (b := x)) fun q hq => hφ.supp _ fun h1 =>
      hq ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have cQ : Continuous (Q r) := continuous_iff_continuousAt.mpr fun q => (hd r q).continuousAt
  have c1 : Continuous fun q => β (x - q) := hβ.smooth.continuous.comp (by fun_prop)
  have c2 : Continuous fun q => deriv β (x - q) := hβ.deriv.smooth.continuous.comp (by fun_prop)
  have j1 : Integrable fun q => β (x - q) * Q' r q := (c1.mul (hc r)).integrable_of_hasCompactSupport (cs hβ).mul_right
  have j2 : Integrable fun q => -deriv β (x - q) * Q r q := (c2.neg.mul cQ).integrable_of_hasCompactSupport (cs hβ.deriv).neg.mul_right
  have j3 : Integrable fun q => β (x - q) * Q r q := (c1.mul cQ).integrable_of_hasCompactSupport (cs hβ).mul_right
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun q _ => dβ q) (fun q _ => hd r q) j1 j2 j3
  rw [this, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun q => by ring)

/-- A mean at the time `t` depends only on the values in `[t - 1, t]`. -/
lemma mol_congr {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {Q Q' : ℝ → ℝ → ℝ} {C C' : ℝ} (h : Av C Q) (h' : Av C' Q') {t : ℝ}
    (e : ∀ r ∈ Icc (t - 3 / 4) (t - 1 / 4), ∀ᵐ x, Q r x = Q' r x) (x : ℝ) : Mol α β Q t x = Mol α β Q' t x := by
  have i1 := molI_int hα hβ h t x
  have i2 := molI_int hα hβ h' t x
  rw [mol_prod hα hβ h, mol_prod hα hβ h', Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at i1 i2
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  by_cases hr : r ∈ Icc (t - 3 / 4) (t - 1 / 4)
  · refine integral_congr_ae ?_
    filter_upwards [e r hr] with q hq
    rw [hq]
  · have : α (t - r) = 0 := hα.supp _ fun h1 => hr ⟨by linarith [h1.2], by linarith [h1.1]⟩
    simp [this]

end DiffusionWaves.FB
