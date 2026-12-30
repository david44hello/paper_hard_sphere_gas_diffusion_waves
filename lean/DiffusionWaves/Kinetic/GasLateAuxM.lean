-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.LateTools

public import DiffusionWaves.Kinetic.GasLateAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The late flow from estimates on bounded time intervals

For each bounded time interval all quantities are bounded by one function `G`. The splitting of the errors is chosen at each point, and it does not
depend on the interval.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-! ### The choice at a point -/

/-- The first alternative: `(A / U)²` is the least cost. -/
def Al (A U t : ℝ) : Prop := 0 < U ∧ (A / U) ^ 2 ≤ A ∧ (A / U) ^ 2 ≤ t ^ 2 * A ^ 2

open Classical in
noncomputable def c1 (A U t : ℝ) : ℝ := if Al A U t then A / U else 0

open Classical in
noncomputable def c2 (A U t : ℝ) : ℝ := if Al A U t then 0 else if A ≤ t ^ 2 * A ^ 2 then A else 0

open Classical in
noncomputable def c3 (A U t : ℝ) : ℝ := if Al A U t then 0 else if A ≤ t ^ 2 * A ^ 2 then 0 else A

lemma c_nonneg {A U t : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) : 0 ≤ c1 A U t ∧ 0 ≤ c2 A U t ∧ 0 ≤ c3 A U t := by
  unfold c1 c2 c3
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> positivity

lemma c_sum {A U t : ℝ} : A = U * c1 A U t + c2 A U t + c3 A U t := by
  unfold c1 c2 c3
  split_ifs with h1 h2
  · have := h1.1.ne'
    field_simp
    ring
  · ring
  · ring

/-- The cost of the choice is the least cost, up to a constant. -/
lemma c_cost {A U t K g : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (ht : 0 < t) (hK : 1 ≤ K) (hg : 0 ≤ g) (h : A ≤ K * (U * g + g ^ 2 + g / t)) :
    c1 A U t ^ 2 + c2 A U t + t ^ 2 * c3 A U t ^ 2 ≤ 9 * K ^ 2 * g ^ 2 := by
  have hK0 : 0 < K := by linarith
  have h3 : (0 < U ∧ (A / U) ^ 2 ≤ 9 * K ^ 2 * g ^ 2) ∨ A ≤ 9 * K ^ 2 * g ^ 2 ∨ t ^ 2 * A ^ 2 ≤ 9 * K ^ 2 * g ^ 2 := by
    have h4 : A ≤ 3 * (K * (U * g)) ∨ A ≤ 3 * (K * g ^ 2) ∨ A ≤ 3 * (K * (g / t)) := by
      by_contra hc
      push Not at hc
      have : K * (U * g + g ^ 2 + g / t) = K * (U * g) + K * g ^ 2 + K * (g / t) := by ring
      linarith [hc.1, hc.2.1, hc.2.2]
    rcases h4 with h4 | h4 | h4
    · rcases hU.eq_or_lt with h5 | h5
      · right; left
        rw [← h5] at h4
        have : 0 ≤ 9 * K ^ 2 * g ^ 2 := by positivity
        linarith
      · left
        refine ⟨h5, ?_⟩
        have h6 : A / U ≤ 3 * K * g := by rw [div_le_iff₀ h5]; linarith
        calc (A / U) ^ 2 ≤ (3 * K * g) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
          _ = _ := by ring
    · right; left
      have h5 : K * g ^ 2 ≤ K ^ 2 * g ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg g)
      have h6 : 0 ≤ K ^ 2 * g ^ 2 := by positivity
      linarith
    · right; right
      have h5 : t * A ≤ 3 * K * g := by
        have := mul_le_mul_of_nonneg_left h4 ht.le
        have e : t * (3 * (K * (g / t))) = 3 * K * g := by field_simp
        linarith
      calc t ^ 2 * A ^ 2 = (t * A) ^ 2 := by ring
        _ ≤ (3 * K * g) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        _ = _ := by ring
  unfold c1 c2 c3
  split_ifs with h1 h2
  · have : (A / U) ^ 2 ≤ 9 * K ^ 2 * g ^ 2 := by
      rcases h3 with h3 | h3 | h3
      · exact h3.2
      · exact h1.2.1.trans h3
      · exact h1.2.2.trans h3
    simpa using this
  · have : A ≤ 9 * K ^ 2 * g ^ 2 := by
      rcases h3 with h3 | h3 | h3
      · by_contra hc
        push Not at hc
        exact h1 ⟨h3.1, h3.2.trans hc.le, (h3.2.trans hc.le).trans h2⟩
      · exact h3
      · exact h2.trans h3
    simpa using this
  · push Not at h2
    have : t ^ 2 * A ^ 2 ≤ 9 * K ^ 2 * g ^ 2 := by
      rcases h3 with h3 | h3 | h3
      · by_contra hc
        push Not at hc
        exact h1 ⟨h3.1, h3.2.trans (hc.le.trans h2.le), h3.2.trans hc.le⟩
      · exact h2.le.trans h3
      · exact h3
    simpa using this

lemma al_meas {A U : ℝ × ℝ → ℝ} (hA : Measurable A) (hU : Measurable U) : MeasurableSet {z : ℝ × ℝ | Al (A z) (U z) z.1} := by
  have h1 : MeasurableSet {z : ℝ × ℝ | 0 < U z} := measurableSet_lt measurable_const hU
  have h2 : MeasurableSet {z : ℝ × ℝ | (A z / U z) ^ 2 ≤ A z} := measurableSet_le ((hA.div hU).pow_const 2) hA
  have h3 : MeasurableSet {z : ℝ × ℝ | (A z / U z) ^ 2 ≤ z.1 ^ 2 * A z ^ 2} :=
    measurableSet_le ((hA.div hU).pow_const 2) ((measurable_fst.pow_const 2).mul (hA.pow_const 2))
  exact h1.inter (h2.inter h3)

lemma c_meas {A U : ℝ × ℝ → ℝ} (hA : Measurable A) (hU : Measurable U) : Measurable (fun z : ℝ × ℝ => c1 (A z) (U z) z.1) ∧
    Measurable (fun z : ℝ × ℝ => c2 (A z) (U z) z.1) ∧ Measurable (fun z : ℝ × ℝ => c3 (A z) (U z) z.1) := by
  have h1 := al_meas hA hU
  have h2 : MeasurableSet {z : ℝ × ℝ | A z ≤ z.1 ^ 2 * A z ^ 2} := measurableSet_le hA ((measurable_fst.pow_const 2).mul (hA.pow_const 2))
  unfold c1 c2 c3
  exact ⟨Measurable.ite h1 (hA.div hU) measurable_const, Measurable.ite h1 measurable_const (Measurable.ite h2 hA measurable_const),
    Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const hA)⟩

/-! ### Functions for late times -/

open Classical in
/-- The function for the times after `T₁ - 1`. -/
noncomputable def ctt (T₁ : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := if T₁ - 1 < t then f t y else 0

lemma ctt_on {T₁ t : ℝ} (h : T₁ - 1 < t) (f : ℝ → ℝ → ℝ) (y : ℝ) : ctt T₁ f t y = f t y := by unfold ctt; rw [if_pos h]

lemma ctt_meas {T₁ : ℝ} {f : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry f) (Ioi (T₁ - 1) ×ˢ univ)) :
    Measurable (Function.uncurry (ctt T₁ f)) := by
  classical
  have hs : IsOpen (Ioi (T₁ - 1) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have h1 := ContinuousOn.measurable_piecewise h (continuousOn_const (c := (0 : ℝ))) hs.measurableSet
  have e : Function.uncurry (ctt T₁ f) = (Ioi (T₁ - 1) ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry f) (fun _ => 0) := by
    funext z
    by_cases hz : T₁ - 1 < z.1
    · rw [Set.piecewise_eq_of_mem _ _ _ (show z ∈ Ioi (T₁ - 1) ×ˢ (univ : Set ℝ) from ⟨hz, mem_univ _⟩)]
      exact ctt_on hz f z.2
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show z ∉ Ioi (T₁ - 1) ×ˢ (univ : Set ℝ) from fun h => hz h.1)]
      simp only [Function.uncurry, ctt]
      rw [if_neg hz]
  rw [e]
  exact h1

lemma lint_Ici {φ : ℝ → ℝ≥0∞} {T₁ : ℝ} {M : ℝ≥0∞} (h : ∀ T ≥ T₁, (∫⁻ t in Icc T₁ T, φ t) ≤ M) : (∫⁻ t in Ici T₁, φ t) ≤ M := by
  have e : Ici T₁ = ⋃ m : ℕ, Icc T₁ (T₁ + m) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    constructor
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_ge (t - T₁)
      exact ⟨m, ht, by linarith⟩
    · rintro ⟨m, h1, -⟩
      exact h1
  have hd : Directed (· ⊆ ·) fun m : ℕ => Icc T₁ (T₁ + m) :=
    (monotone_nat_of_le_succ fun m => Icc_subset_Icc le_rfl (by push_cast; linarith)).directed_le
  rw [e, setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun m => h _ (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)

lemma lint_inv_sq {T₁ : ℝ} (hT : 1 ≤ T₁) : (∫⁻ t in Ici T₁, ENNReal.ofReal t⁻¹ ^ 2) ≤ 1 := by
  have h0 : 0 < T₁ := by linarith
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T₁) := integrableOn_Ioi_rpow_of_lt (by norm_num) h0
  have h2 : ∫ t in Ioi T₁, t ^ (-2 : ℝ) = T₁⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) h0]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have e : (∫⁻ t in Ioi T₁, ENNReal.ofReal t⁻¹ ^ 2) = ∫⁻ t in Ioi T₁, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := h0.trans ht
    rw [← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [Real.rpow_neg ht0.le, inv_pow]
    norm_cast
  rw [e, ← ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
    have ht0 : 0 < t := h0.trans ht
    positivity), h2]
  exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hT)

/-! ### The assembly -/

/-- The errors of a flow. -/
def Rr (F : Flow) : Fin 4 → ℝ → ℝ → ℝ := ![F.Ru, F.R₁, F.R₂, F.RS]

/-- The derivatives of a flow and its errors. -/
noncomputable def J0 (F : Flow) (Jb : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := Jb t y + (F.absDU 1 t y + F.absDU 2 t y + F.absDR 0 t y)

/-- The estimates in a bounded time interval. -/
structure Wn (K T₁ T : ℝ) (F : Flow) (Jb : ℝ → ℝ → ℝ) (n n' : Fin 4 → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ≥0∞) : Prop where
  l1 : ∀ t ∈ Icc T₁ T, (∫⁻ y, G t y) ≤ ENNReal.ofReal (K * t ^ (-(1 / 2) : ℝ))
  sup : ∀ t ∈ Icc T₁ T, ∀ y, G t y ≤ ENNReal.ofReal (K * t ^ (-(1 / 2) : ℝ))
  tot : (∫⁻ t in Icc T₁ T, ∫⁻ y, G t y) ≤ ENNReal.ofReal K
  base : ∀ t ∈ Icc T₁ T, ∀ y, (J0 F Jb t y + F.absDR 1 t y) ^ 2 ≤ K * (G t y).toReal
  err : ∀ i, ∀ t ∈ Icc T₁ T, ∀ y, |Rr F i t y - dt (n i) t y - dy (n' i) t y| ≤ K * (F.absU t y * J0 F Jb t y) +
    K * (F.absU t y * Real.sqrt (G t y).toReal + Real.sqrt (G t y).toReal ^ 2 + Real.sqrt (G t y).toReal / t)

/-- The part of an error that is not bounded by the product. -/
noncomputable def A1 (K T₁ : ℝ) (F : Flow) (Jb : ℝ → ℝ → ℝ) (n n' : Fin 4 → ℝ → ℝ → ℝ) (i : Fin 4) (t y : ℝ) : ℝ :=
  max 0 (|ctt T₁ (Rr F i) t y - ctt T₁ (dt (n i)) t y - ctt T₁ (dy (n' i)) t y| - K * (ctt T₁ F.absU t y * ctt T₁ (J0 F Jb) t y))

/-- The function `J_*`. -/
noncomputable def Js (K T₁ : ℝ) (F : Flow) (Jb : ℝ → ℝ → ℝ) (n n' : Fin 4 → ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  ctt T₁ (J0 F Jb) t y + ∑ i, c1 (A1 K T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t

lemma absU_nonneg (F : Flow) (t y : ℝ) : 0 ≤ F.absU t y := by unfold Flow.absU; positivity

lemma absDU_nonneg (F : Flow) (j : ℕ) (t y : ℝ) : 0 ≤ F.absDU j t y := by unfold Flow.absDU; positivity

lemma absDR_nonneg (F : Flow) (j : ℕ) (t y : ℝ) : 0 ≤ F.absDR j t y := by unfold Flow.absDR; positivity

theorem late_assembly {V : FluidPar} {K T₁ : ℝ} (hK : 1 ≤ K) (hT₁ : 1 ≤ T₁) {F : Flow} {Jb : ℝ → ℝ → ℝ} {n n' : Fin 4 → ℝ → ℝ → ℝ}
    (hs : F.Solves V (Ioi (T₁ - 1))) (tn : ∀ i, Tame (Ioi (T₁ - 1)) (n i)) (tn' : ∀ i, Tame (Ioi (T₁ - 1)) (n' i))
    (cJ : ContinuousOn (Function.uncurry Jb) (Ioi (T₁ - 1) ×ˢ univ)) (Jb0 : ∀ t y, 0 ≤ Jb t y)
    (hn : ∀ i, ∀ t ≥ T₁, ∀ y, |n i t y| + |n' i t y| + |dy (n i) t y| + |dy (n' i) t y| ≤ K * Jb t y)
    (hU : ∀ t ≥ T₁, ∀ y, F.absU t y ≤ K * t ^ (-(1 / 4) : ℝ)) (hU2 : ∀ t ≥ T₁, sq F.absU t ≤ K)
    (hsrc : ∀ t ≥ T₁, ∀ y, |F.src t y| ≤ K * (F.absDU 1 t y * F.J t y))
    (hmeet : (∫⁻ t in Ici T₁, ∫⁻ y, ENNReal.ofReal (F.S t y ^ 2 * (F.rp V t y ^ 2 + F.rm V t y ^ 2) + F.rp V t y ^ 2 * F.rm V t y ^ 2)) ≤
      ENNReal.ofReal K)
    (win : ∀ T ≥ T₁, ∃ G, Wn K T₁ T F Jb n n' G) : LateFlow V (200 * K ^ 4) T₁ F (Js K T₁ F Jb n n') := by
  have hK0 : 0 < K := by linarith
  have k2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have k3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have kk2 : K ≤ K ^ 4 := by calc K = K ^ 1 := (pow_one K).symm
                                 _ ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have kk3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have kk1 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have hKC : K ≤ 200 * K ^ 4 := by linarith [pow_pos hK0 4]
  have hlt : ∀ t ≥ T₁, T₁ - 1 < t := fun t ht => by have : T₁ ≤ t := ht; linarith
  have h00 : ∀ t y, 0 ≤ J0 F Jb t y := fun t y =>
    add_nonneg (Jb0 t y) (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _))
  have hct : ∀ (f : ℝ → ℝ → ℝ), (∀ t y, 0 ≤ f t y) → ∀ t y, 0 ≤ ctt T₁ f t y := fun f hf t y => by
    unfold ctt; split_ifs <;> simp [hf t y]
  have U0 := hct _ (absU_nonneg F)
  have J00 := hct _ h00
  have A0 : ∀ i t y, 0 ≤ A1 K T₁ F Jb n n' i t y := fun i t y => le_max_left _ _
  have cn := fun i t y => c_nonneg (t := t) (A0 i t y) (U0 t y)
  -- measurability
  have hO := hs.isOpen
  have sm : ∀ {k : ℝ → ℝ → ℝ}, Tame (Ioi (T₁ - 1)) k → Sm (Ioi (T₁ - 1)) k := fun h => h.1
  have smj : ∀ {k : ℝ → ℝ → ℝ} (j : ℕ), Sm (Ioi (T₁ - 1)) k → Sm (Ioi (T₁ - 1)) (dy^[j] k) := fun {k} j => by
    induction j generalizing k with
    | zero => exact id
    | succ j ih => intro h; rw [Function.iterate_succ_apply]; exact ih (h.dy hO)
  have ca : ∀ {k : ℝ → ℝ → ℝ}, Sm (Ioi (T₁ - 1)) k → ContinuousOn (fun z : ℝ × ℝ => |k z.1 z.2|) (Ioi (T₁ - 1) ×ˢ univ) := fun h =>
    (ContDiffOn.continuousOn h).abs
  have cU : ContinuousOn (Function.uncurry F.absU) (Ioi (T₁ - 1) ×ˢ univ) :=
    ((((ca (sm hs.tame_p)).add (ca (sm hs.tame_u))).add (ca (sm hs.tame_w₁))).add (ca (sm hs.tame_w₂))).add (ca (sm hs.tame_S))
  have cDU : ∀ j, ContinuousOn (Function.uncurry (F.absDU j)) (Ioi (T₁ - 1) ×ˢ univ) := fun j =>
    ((((ca (smj j (sm hs.tame_p))).add (ca (smj j (sm hs.tame_u)))).add (ca (smj j (sm hs.tame_w₁)))).add
      (ca (smj j (sm hs.tame_w₂)))).add (ca (smj j (sm hs.tame_S)))
  have cDR : ∀ j, ContinuousOn (Function.uncurry (F.absDR j)) (Ioi (T₁ - 1) ×ˢ univ) := fun j =>
    (((ca (smj j (sm hs.tame_Ru))).add (ca (smj j (sm hs.tame_R₁)))).add (ca (smj j (sm hs.tame_R₂)))).add (ca (smj j (sm hs.tame_RS)))
  have cJ0 : ContinuousOn (Function.uncurry (J0 F Jb)) (Ioi (T₁ - 1) ×ˢ univ) := cJ.add (((cDU 1).add (cDU 2)).add (cDR 0))
  have cR : ∀ i, ContinuousOn (Function.uncurry (Rr F i)) (Ioi (T₁ - 1) ×ˢ univ) := fun i => by
    fin_cases i
    · exact (sm hs.tame_Ru).continuousOn
    · exact (sm hs.tame_R₁).continuousOn
    · exact (sm hs.tame_R₂).continuousOn
    · exact (sm hs.tame_RS).continuousOn
  have mU := ctt_meas cU
  have mJ0 := ctt_meas cJ0
  have mA : ∀ i, Measurable fun z : ℝ × ℝ => A1 K T₁ F Jb n n' i z.1 z.2 := fun i => by
    have h1 := ctt_meas (cR i)
    have h2 := ctt_meas (T₁ := T₁) (f := dt (n i)) (ContDiffOn.continuousOn ((sm (tn i)).dt hO))
    have h3 := ctt_meas (T₁ := T₁) (f := dy (n' i)) (ContDiffOn.continuousOn ((sm (tn' i)).dy hO))
    exact measurable_const.max ((((h1.sub h2).sub h3).abs).sub ((mU.mul mJ0).const_mul K))
  have mc := fun i => c_meas (mA i) mU
  have mJs : Measurable (Function.uncurry (Js K T₁ F Jb n n')) := by
    refine mJ0.add ?_
    exact Finset.measurable_fun_sum _ fun i _ => (mc i).1
  -- the costs in an interval
  have hA1 : ∀ i, ∀ t ≥ T₁, ∀ y, A1 K T₁ F Jb n n' i t y =
      max 0 (|Rr F i t y - dt (n i) t y - dy (n' i) t y| - K * (F.absU t y * J0 F Jb t y)) := fun i t ht y => by
    unfold A1; rw [ctt_on (hlt t ht), ctt_on (hlt t ht), ctt_on (hlt t ht), ctt_on (hlt t ht), ctt_on (hlt t ht)]
  have cost : ∀ {T : ℝ} {G : ℝ → ℝ → ℝ≥0∞}, Wn K T₁ T F Jb n n' G → ∀ i, ∀ t ∈ Icc T₁ T, ∀ y,
      c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t ^ 2 + c2 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t +
        t ^ 2 * c3 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t ^ 2 ≤ 9 * K ^ 2 * (G t y).toReal := fun {T G} hw i t ht y => by
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := c_cost (K := K) (g := Real.sqrt (G t y).toReal) (A0 i t y) (absU_nonneg F t y) ht0 hK (Real.sqrt_nonneg _) (by
      rw [hA1 i t ht.1 y]
      refine max_le ?_ (by linarith [hw.err i t ht y])
      have := absU_nonneg F t y
      positivity)
    rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at h1
  have hJs : ∀ t ≥ T₁, ∀ y, Js K T₁ F Jb n n' t y = J0 F Jb t y + ∑ i, c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t := fun t ht y => by
    unfold Js; rw [ctt_on (hlt t ht), ctt_on (hlt t ht)]
  have sqJ : ∀ {T : ℝ} {G : ℝ → ℝ → ℝ≥0∞}, Wn K T₁ T F Jb n n' G → ∀ t ∈ Icc T₁ T, ∀ y,
      Js K T₁ F Jb n n' t y ^ 2 + F.absDR 1 t y ^ 2 ≤ 186 * K ^ 2 * (G t y).toReal := fun {T G} hw t ht y => by
    have h1 := hw.base t ht y
    have h2 := h00 t y
    have h3 := absDR_nonneg F 1 t y
    set e := (G t y).toReal with he
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    have hc : ∀ i, c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t ^ 2 ≤ 9 * K ^ 2 * e := fun i => by
      have h4 := cost hw i t ht y
      obtain ⟨-, h5, -⟩ := c_nonneg (t := t) (A0 i t y) (absU_nonneg F t y)
      nlinarith [sq_nonneg (t * c3 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t)]
    have h6 : (J0 F Jb t y) ^ 2 + F.absDR 1 t y ^ 2 ≤ K * e := by nlinarith
    have hKe : K * e ≤ K ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) he0
    rw [hJs t ht.1 y, Fin.sum_univ_four]
    set x := J0 F Jb t y
    set q0 := c1 (A1 K T₁ F Jb n n' 0 t y) (F.absU t y) t with hq0
    set q1 := c1 (A1 K T₁ F Jb n n' 1 t y) (F.absU t y) t with hq1
    set q2 := c1 (A1 K T₁ F Jb n n' 2 t y) (F.absU t y) t with hq2
    set q3 := c1 (A1 K T₁ F Jb n n' 3 t y) (F.absU t y) t with hq3
    have h7 : (x + (q0 + q1 + q2 + q3)) ^ 2 ≤ 5 * (x ^ 2 + q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by
      nlinarith [sq_nonneg (x - q0), sq_nonneg (x - q1), sq_nonneg (x - q2), sq_nonneg (x - q3), sq_nonneg (q0 - q1), sq_nonneg (q0 - q2),
        sq_nonneg (q0 - q3), sq_nonneg (q1 - q2), sq_nonneg (q1 - q3), sq_nonneg (q2 - q3)]
    have y0 : q0 ^ 2 ≤ 9 * K ^ 2 * e := hc 0
    have y1 : q1 ^ 2 ≤ 9 * K ^ 2 * e := hc 1
    have y2 : q2 ^ 2 ≤ 9 * K ^ 2 * e := hc 2
    have y3 : q3 ^ 2 ≤ 9 * K ^ 2 * e := hc 3
    have h8 := sq_nonneg (F.absDR 1 t y)
    have h9 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  have Js0 : ∀ t y, 0 ≤ Js K T₁ F Jb n n' t y := fun t y => add_nonneg (J00 t y) (Finset.sum_nonneg fun i _ => (cn i t y).1)
  have Gf : ∀ {T : ℝ} {G : ℝ → ℝ → ℝ≥0∞}, Wn K T₁ T F Jb n n' G → ∀ t ∈ Icc T₁ T, ∀ y, G t y ≠ ⊤ := fun hw t ht y =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hw.sup t ht y)
  -- a bound by the cost gives a bound of the integrals
  have toG : ∀ {c x : ℝ} {q : ℝ≥0∞}, 0 ≤ c → q ≠ ⊤ → x ≤ c * q.toReal → ENNReal.ofReal x ≤ ENNReal.ofReal c * q := fun {c x q} hc hq h => by
    calc ENNReal.ofReal x ≤ ENNReal.ofReal (c * q.toReal) := ENNReal.ofReal_le_ofReal h
      _ = _ := by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hq]
  have total : ∀ {c : ℝ} (φ : ℝ → ℝ → ℝ), 0 ≤ c → c * K ≤ 200 * K ^ 4 → (∀ {T : ℝ} {G : ℝ → ℝ → ℝ≥0∞}, Wn K T₁ T F Jb n n' G → ∀ t ∈ Icc T₁ T, ∀ y,
      φ t y ≤ c * (G t y).toReal) → (∫⁻ t in Ici T₁, ∫⁻ y, ENNReal.ofReal (φ t y)) ≤ ENNReal.ofReal (c * K) := fun {c} φ hc hcK h => by
    refine lint_Ici fun T hT => ?_
    obtain ⟨G, hw⟩ := win T hT
    calc _ ≤ ∫⁻ t in Icc T₁ T, ENNReal.ofReal c * ∫⁻ y, G t y := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun y => toG hc (Gf hw t ht y) (h hw t ht y)
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal K := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right hw.tot _
      _ = _ := (ENNReal.ofReal_mul hc).symm
  have err : ∀ i, ErrorForm V (200 * K ^ 4) T₁ F (Js K T₁ F Jb n n') (Rr F i) := by
    intro i
    refine ⟨n i, n' i, fun t y => c2 (A1 K T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t, fun t y => c3 (A1 K T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t,
      tn i, tn' i, (mc i).2.1, (mc i).2.2, fun t ht y => ⟨(cn i t y).2.1, (cn i t y).2.2, ?_, ?_⟩, ?_, ?_⟩
    · refine (hn i t ht y).trans ?_
      have h1 : Jb t y ≤ Js K T₁ F Jb n n' t y := by
        rw [hJs t ht y]
        have h2 : 0 ≤ ∑ i, c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t := Finset.sum_nonneg fun i _ => (c_nonneg (A0 i t y) (absU_nonneg F t y)).1
        have h3 : 0 ≤ F.absDU 1 t y + F.absDU 2 t y + F.absDR 0 t y :=
          add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _)
        unfold J0; linarith
      exact mul_le_mul hKC h1 (Jb0 t y) (by positivity)
    · beta_reduce
      rw [ctt_on (hlt t ht)]
      set A := A1 K T₁ F Jb n n' i t y with hA
      have h1 : |Rr F i t y - dt (n i) t y - dy (n' i) t y| ≤ K * (F.absU t y * J0 F Jb t y) + A := by
        rw [hA, hA1 i t ht y]
        linarith [le_max_right (0 : ℝ) (|Rr F i t y - dt (n i) t y - dy (n' i) t y| - K * (F.absU t y * J0 F Jb t y))]
      have h2 := c_sum (A := A) (U := F.absU t y) (t := t)
      have h3 : c1 A (F.absU t y) t ≤ ∑ i, c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t :=
        Finset.single_le_sum (f := fun i => c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t) (fun i _ => (c_nonneg (A0 i t y) (absU_nonneg F t y)).1)
          (Finset.mem_univ i)
      have hu := absU_nonneg F t y
      have h4 : 0 ≤ c1 A (F.absU t y) t := (c_nonneg (A0 i t y) hu).1
      rw [hJs t ht y]
      set S := ∑ i, c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t
      have h5 : F.absU t y * c1 A (F.absU t y) t ≤ K * (F.absU t y * S) := by
        have h6 : F.absU t y * c1 A (F.absU t y) t ≤ F.absU t y * S := mul_le_mul_of_nonneg_left h3 hu
        have h7 : 0 ≤ F.absU t y * S := mul_nonneg hu (h4.trans h3)
        nlinarith
      have h8 : K * (F.absU t y * (J0 F Jb t y + S)) ≤ 200 * K ^ 4 * (F.absU t y * (J0 F Jb t y + S)) :=
        mul_le_mul_of_nonneg_right hKC (mul_nonneg hu (add_nonneg (h00 t y) (h4.trans h3)))
      have h9 : K * (F.absU t y * (J0 F Jb t y + S)) = K * (F.absU t y * J0 F Jb t y) + K * (F.absU t y * S) := by ring
      linarith
    · refine (total (c := 9 * K ^ 2) _ (by positivity) (by nlinarith) fun {T G} hw t ht y => ?_).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
      have h1 := cost hw i t ht y
      rw [ctt_on (hlt t ht.1)]
      nlinarith [sq_nonneg (c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t), sq_nonneg (t * c3 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t)]
    · have h1 : (∫⁻ t in Ici T₁, ∫⁻ y, ENNReal.ofReal (t ^ 2 * c3 (A1 K T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t ^ 2)) ≤
          ENNReal.ofReal (9 * K ^ 2 * K) := by
        refine total (c := 9 * K ^ 2) _ (by positivity) (by nlinarith) fun {T G} hw t ht y => ?_
        have h1 := cost hw i t ht y
        obtain ⟨-, h5, -⟩ := c_nonneg (t := t) (A0 i t y) (absU_nonneg F t y)
        rw [ctt_on (hlt t ht.1)]
        nlinarith [sq_nonneg (c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t)]
      set Q : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ENNReal.ofReal (c3 (A1 K T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t ^ 2) with hQ
      have mQ : Measurable Q := by
        have : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (c3 (A1 K T₁ F Jb n n' i z.1 z.2) (ctt T₁ F.absU z.1 z.2) z.1 ^ 2) :=
          ((mc i).2.2.pow_const 2).ennreal_ofReal
        exact this.lintegral_prod_right'
      have h2 : (∫⁻ t in Ici T₁, Q t ^ (1 / 2 : ℝ)) ≤ ∫⁻ t in Ici T₁, ENNReal.ofReal t⁻¹ * rt (ENNReal.ofReal (t ^ 2) * Q t) := by
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le (by linarith) (show T₁ ≤ t from ht)
        rw [rt_mul, ENNReal.ofReal_pow ht0.le, sq_rt, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ht0.ne', ENNReal.ofReal_one,
          one_mul]
        exact le_rfl
      refine h2.trans ((cs_rt (ν := volume.restrict (Ici T₁)) (measurable_inv.ennreal_ofReal.aemeasurable) ?_).trans ?_)
      · unfold rt
        exact (((measurable_id.pow_const 2).ennreal_ofReal.mul mQ).pow_const _).aemeasurable
      · have h3 : (∫⁻ t in Ici T₁, rt (ENNReal.ofReal (t ^ 2) * Q t) ^ 2) ≤ ENNReal.ofReal (9 * K ^ 2 * K) := by
          refine le_trans (le_of_eq ?_) h1
          refine lintegral_congr fun t => ?_
          rw [rt_sq, hQ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun y => by rw [ENNReal.ofReal_mul (sq_nonneg t)]
        calc _ ≤ rt 1 * rt (ENNReal.ofReal ((3 * K ^ 2) ^ 2)) := by
              refine mul_le_mul' (rt_mono (lint_inv_sq hT₁)) (rt_mono (h3.trans (ENNReal.ofReal_le_ofReal ?_)))
              have : (3 * K ^ 2) ^ 2 = 9 * K ^ 4 := by ring
              rw [this]; nlinarith
          _ = ENNReal.ofReal (3 * K ^ 2) := by
              rw [ENNReal.ofReal_pow (by positivity), sq_rt]; unfold rt; rw [ENNReal.one_rpow, one_mul]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  have rpw : ∀ {s : ℝ}, 0 < s → (s ^ (-(1 / 4) : ℝ)) ^ 2 = s ^ (-(1 / 2) : ℝ) := fun {s} h => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  refine
  { one_le := hT₁
    solves := hs
    meas_J := mJs
    J_le := fun t ht y => ?_
    size := fun t ht y => ?_
    U_sq := fun t ht => (hU2 t ht).trans hKC
    src_le := fun t ht y => (hsrc t ht y).trans (mul_le_mul_of_nonneg_right hKC (mul_nonneg (absDU_nonneg _ _ _ _)
      (add_nonneg (absDU_nonneg _ _ _ _) (absDR_nonneg _ _ _ _))))
    J_total := ?_
    J_split := fun t ht => ?_
    meet := hmeet.trans (ENNReal.ofReal_le_ofReal hKC)
    err_u := err 0
    err_S := err 3
    err_1 := err 1
    err_2 := err 2 }
  · rw [hJs t ht y]
    have h2 : 0 ≤ ∑ i, c1 (A1 K T₁ F Jb n n' i t y) (F.absU t y) t := Finset.sum_nonneg fun i _ => (c_nonneg (A0 i t y) (absU_nonneg F t y)).1
    unfold J0
    linarith [Jb0 t y]
  · have ht0 : 0 < t := lt_of_lt_of_le (by linarith) (show T₁ ≤ t from ht)
    obtain ⟨G, hw⟩ := win t ht
    have h1 := sqJ hw t ⟨ht, le_rfl⟩ y
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hw.sup t ⟨ht, le_rfl⟩ y)
    have hq : 0 < t ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos ht0 _
    have h3 : Js K T₁ F Jb n n' t y ≤ 14 * K ^ 2 * t ^ (-(1 / 4) : ℝ) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have e : (14 * K ^ 2 * t ^ (-(1 / 4) : ℝ)) ^ 2 = 196 * K ^ 4 * t ^ (-(1 / 2) : ℝ) := by rw [mul_pow, rpw ht0]; ring
      rw [e]
      have h4 : 186 * K ^ 2 * (G t y).toReal ≤ 186 * K ^ 2 * (K * t ^ (-(1 / 2) : ℝ)) := by gcongr
      have hq2 : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
      have h5 : 186 * K ^ 2 * (K * t ^ (-(1 / 2) : ℝ)) ≤ 196 * K ^ 4 * t ^ (-(1 / 2) : ℝ) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hq2.le
        nlinarith
      nlinarith [sq_nonneg (F.absDR 1 t y)]
    calc _ ≤ K * t ^ (-(1 / 4) : ℝ) + 14 * K ^ 2 * t ^ (-(1 / 4) : ℝ) := add_le_add (hU t ht y) h3
      _ = (K + 14 * K ^ 2) * t ^ (-(1 / 4) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hq.le
  · exact (total (c := 186 * K ^ 2) _ (by positivity) (by nlinarith) fun hw t ht y => sqJ hw t ht y).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · have hT1 : T₁ ≤ t := ht
    have ht0 : 0 < t := by linarith
    obtain ⟨G, hw⟩ := win (2 * t) (show T₁ ≤ 2 * t by linarith)
    refine ⟨Js K T₁ F Jb n n', fun _ _ => 0, mJs, measurable_const, fun s _ y => ⟨Js0 s y, le_rfl, by simp⟩, fun s hs' => ?_, by simp⟩
    have hs1 : s ∈ Icc T₁ (2 * t) := ⟨hT1.trans hs'.1, hs'.2⟩
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (186 * K ^ 2) * G s y := lintegral_mono fun y => toG (by positivity) (Gf hw s hs1 y)
            (by nlinarith [sqJ hw s hs1 y, sq_nonneg (F.absDR 1 s y)])
      _ ≤ ENNReal.ofReal (186 * K ^ 2) * ENNReal.ofReal (K * s ^ (-(1 / 2) : ℝ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hw.l1 s hs1) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : s ^ (-(1 / 2) : ℝ) ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos ht0 hs'.1 (by norm_num)
          have hq2 : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
          calc _ ≤ 186 * K ^ 2 * (K * t ^ (-(1 / 2) : ℝ)) := by gcongr
            _ = 186 * K ^ 3 * t ^ (-(1 / 2) : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hq2.le

end DiffusionWaves.FB.GL
