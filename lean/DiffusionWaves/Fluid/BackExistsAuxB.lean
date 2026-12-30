-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxA

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

def backStrip (A : BackData) : Set BackPoint :=
  Icc A.T A.t ×ˢ univ

def backAux (A : BackData) : BackData :=
  { A with t := A.t + 1, hT := by linarith [A.hT] }

def backEnv (A : BackData) (p : BackPoint) : ℝ :=
  backW (backAux A) p

def backTop (A : BackData) : ℝ :=
  Real.exp ((A.t + 1 - A.T) / A.δ ^ 2)

lemma backAux_mem (A : BackData) {p : BackPoint}
    (hp : p ∈ backStrip A) :
    p.1 ∈ Icc (backAux A).T (backAux A).t := by
  exact ⟨hp.1.1, hp.1.2.trans (le_add_of_nonneg_right zero_le_one)⟩

lemma backEnv_pos (A : BackData) (p : BackPoint) :
    0 < backEnv A p :=
  backW_pos (backAux A) p

lemma backEnv_le (A : BackData) {p : BackPoint}
    (hp : p ∈ backStrip A) :
    backEnv A p ≤ backTop A := by
  apply (backW_le_flat (backAux A) p (backAux_mem A hp)).trans
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (sub_le_sub_left hp.1.1 _) (sq_nonneg _)

lemma backEnv_decay (A : BackData) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ backStrip A,
      backEnv A p ≤ C * Real.exp (-|p.2|) := by
  obtain ⟨C, hC, hc⟩ := backWeight_decay (backAux A)
  exact ⟨C, hC, fun p hp => hc p.1 (backAux_mem A hp) p.2⟩

lemma backW_le_env (A : BackData) {p : BackPoint}
    (hp : p ∈ backStrip A) :
    backW A p ≤ backEnv A p := by
  have hD := A.hD
  have hr := sub_nonneg.mpr hp.1.2
  unfold backEnv backW backWeight
  simp only [backAux]
  apply Real.exp_le_exp.mpr
  apply sub_le_sub
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith

def backY (u : BackPoint → ℝ) (p : BackPoint) : ℝ :=
  deriv (fun y => u (p.1, y)) p.2

def backYD (A : BackData) (u : BackPoint → ℝ) : Prop :=
  ∀ p ∈ backStrip A, DifferentiableAt ℝ (fun y => u (p.1, y)) p.2

lemma backY_congr (A : BackData) {u v : BackPoint → ℝ}
    (he : EqOn u v (backStrip A)) :
    EqOn (backY u) (backY v) (backStrip A) := by
  intro p hp
  have h : (fun y => u (p.1, y)) = (fun y => v (p.1, y)) := by
    funext y
    exact he (show (p.1, y) ∈ backStrip A from ⟨hp.1, mem_univ _⟩)
  unfold backY
  rw [h]

lemma backYD_congr (A : BackData) {u v : BackPoint → ℝ}
    (he : EqOn u v (backStrip A)) (hv : backYD A v) :
    backYD A u := by
  intro p hp
  have h : (fun y => u (p.1, y)) = (fun y => v (p.1, y)) := by
    funext y
    exact he (show (p.1, y) ∈ backStrip A from ⟨hp.1, mem_univ _⟩)
  rw [h]
  exact hv p hp

structure BackEst (A : BackData) (u : BackPoint → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  cont : ContinuousOn u (backStrip A)
  bound : ∀ p ∈ backStrip A, |u p| ≤ M * backEnv A p

def backNice (A : BackData) (u : BackPoint → ℝ) : Prop :=
  ∃ M : ℝ, BackEst A u M

lemma BackEst.weaken {A : BackData} {u : BackPoint → ℝ} {M N : ℝ}
    (hu : BackEst A u M) (h : M ≤ N) :
    BackEst A u N := by
  refine ⟨hu.nonneg.trans h, hu.cont, ?_⟩
  intro p hp
  exact (hu.bound p hp).trans
    (mul_le_mul_of_nonneg_right h (backEnv_pos A p).le)

lemma BackEst.congr {A : BackData} {u v : BackPoint → ℝ} {M : ℝ}
    (hv : BackEst A v M) (he : EqOn u v (backStrip A)) :
    BackEst A u M := by
  refine ⟨hv.nonneg, hv.cont.congr he, ?_⟩
  intro p hp
  rw [he hp]
  exact hv.bound p hp

lemma BackEst.add {A : BackData} {u v : BackPoint → ℝ} {M N : ℝ}
    (hu : BackEst A u M) (hv : BackEst A v N) :
    BackEst A (u + v) (M + N) := by
  refine ⟨add_nonneg hu.nonneg hv.nonneg, hu.cont.add hv.cont, ?_⟩
  intro p hp
  rw [Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu.bound p hp) (hv.bound p hp))

lemma BackEst.mul_left {A : BackData} {u a : BackPoint → ℝ} {M B : ℝ}
    (hu : BackEst A u M) (hB : 0 ≤ B)
    (ha : ContinuousOn a (backStrip A))
    (hb : ∀ p ∈ backStrip A, |a p| ≤ B) :
    BackEst A (a * u) (B * M) := by
  refine ⟨mul_nonneg hB hu.nonneg, ha.mul hu.cont, ?_⟩
  intro p hp
  rw [Pi.mul_apply, abs_mul, mul_assoc]
  exact mul_le_mul (hb p hp) (hu.bound p hp) (abs_nonneg _) hB

lemma BackEst.uniform {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) (p : BackPoint) (hp : p ∈ backStrip A) :
    ‖u p‖ ≤ M * backTop A := by
  rw [Real.norm_eq_abs]
  exact (hu.bound p hp).trans
    (mul_le_mul_of_nonneg_left (backEnv_le A hp) hu.nonneg)

lemma backNice_congr {A : BackData} {u v : BackPoint → ℝ}
    (he : EqOn u v (backStrip A)) (hv : backNice A v) :
    backNice A u := by
  obtain ⟨M, hM⟩ := hv
  exact ⟨M, hM.congr he⟩

def backEval (A : BackData) (u : BackPoint → ℝ)
    (p q : BackPoint) : ℝ :=
  backRaw A.D A.δ A.t p.1 q * u (backShift A.δ p q)

def backOp (A : BackData) (u : BackPoint → ℝ) (p : BackPoint) : ℝ :=
  ∫ q, backEval A u p q

def backK (A : BackData) : ℝ :=
  A.δ * ∫ q, backMajor A.D 1 q

lemma backK_nonneg (A : BackData) : 0 ≤ backK A := by
  exact mul_nonneg A.hδ.le
    (integral_nonneg (backMajor_nonneg A.hD zero_le_one))

lemma backK_small (A : BackData) : backK A * A.B ≤ 1 / 2 := by
  have he : backMajor A.D A.B =
      fun q => A.B * backMajor A.D 1 q := by
    funext q
    unfold backMajor
    ring
  have h := A.small
  rw [he, integral_const_mul] at h
  unfold backK
  exact le_trans (le_of_eq (by ring)) h

lemma backRaw_env (A : BackData) (p q : BackPoint)
    (hq : backTime A.δ p.1 q ≤ A.t) :
    |backRaw A.D A.δ A.t p.1 q| * backEnv A (backShift A.δ p q) ≤
      A.δ * backMajor A.D 1 q * backEnv A p := by
  let c := (2 * A.D)⁻¹ * (Real.sqrt (4 * Real.pi * A.D))⁻¹
  have hD := A.hD
  have hδ := A.hδ
  have hc : 0 < c := by unfold c; positivity
  have hx : |q.2| ≤ Real.exp |q.2| := by
    linarith [Real.add_one_le_exp |q.2|]
  have hw := backEnv_pos A (backShift A.δ p q)
  have hq' : backTime (backAux A).δ p.1 q ≤ (backAux A).t :=
    hq.trans (le_add_of_nonneg_right zero_le_one)
  have he := back_exponent (backAux A) p q hq'
  have hraw : |backRaw A.D A.δ A.t p.1 q| =
      A.δ * c * |q.2| * Real.exp (-(1 / (4 * A.D)) * q.2 ^ 2) := by
    unfold backRaw
    rw [if_pos hq]
    change |A.δ * c * q.2 * _| = _
    simp only [abs_mul, abs_of_pos hδ, abs_of_pos hc, abs_of_pos (Real.exp_pos _)]
  rw [hraw]
  calc
    _ ≤ A.δ * c * Real.exp |q.2| *
        Real.exp (-(1 / (4 * A.D)) * q.2 ^ 2) *
        backEnv A (backShift A.δ p q) := by gcongr
    _ = (A.δ * c) * (Real.exp |q.2| *
        Real.exp (-(1 / (4 * A.D)) * q.2 ^ 2) *
        backEnv A (backShift A.δ p q)) := by ring
    _ ≤ (A.δ * c) * (Real.exp (4 * A.D) *
        (Real.exp (-(1 : ℝ) * q.1 ^ 2) *
          Real.exp (-(1 / (16 * A.D)) * q.2 ^ 2)) * backEnv A p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [backEnv, backW, backWeight, ← Real.exp_add]
      exact Real.exp_le_exp.mpr he
    _ = _ := by unfold backMajor c; ring

lemma backEval_bound {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) (p q : BackPoint) (hp : p ∈ backStrip A) :
    |backEval A u p q| ≤
      (M * (A.δ * backEnv A p)) * backMajor A.D 1 q := by
  have hM := hu.nonneg
  by_cases hq : backTime A.δ p.1 q ≤ A.t
  · have hmem : backShift A.δ p q ∈ backStrip A :=
      ⟨backShift_mem A p q hp.1 hq, mem_univ _⟩
    unfold backEval
    rw [abs_mul]
    calc
      _ ≤ |backRaw A.D A.δ A.t p.1 q| *
          (M * backEnv A (backShift A.δ p q)) :=
        mul_le_mul_of_nonneg_left (hu.bound _ hmem) (abs_nonneg _)
      _ = M * (|backRaw A.D A.δ A.t p.1 q| *
          backEnv A (backShift A.δ p q)) := by ring
      _ ≤ M * (A.δ * backMajor A.D 1 q * backEnv A p) :=
        mul_le_mul_of_nonneg_left (backRaw_env A p q hq) hM
      _ = _ := by ring
  · have hδ := A.hδ
    have hw := backEnv_pos A p
    have hm := backMajor_nonneg A.hD zero_le_one q
    simp only [backEval, backRaw, if_neg hq, zero_mul, abs_zero]
    positivity

lemma backEval_uniform {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) (p q : BackPoint) (hp : p ∈ backStrip A) :
    ‖backEval A u p q‖ ≤
      (M * (A.δ * backTop A)) * backMajor A.D 1 q := by
  rw [Real.norm_eq_abs]
  apply (backEval_bound hu p q hp).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (backEnv_le A hp) A.hδ.le) hu.nonneg)
    (backMajor_nonneg A.hD zero_le_one q)

lemma back_cont_extension {A : BackData} {u : BackPoint → ℝ}
    (hu : ContinuousOn u (backStrip A)) :
    ∃ v : BackPoint → ℝ, Continuous v ∧ EqOn v u (backStrip A) := by
  let r : BackPoint → BackPoint :=
    fun p => (max A.T (min A.t p.1), p.2)
  have hr : Continuous r := by unfold r; fun_prop
  have hm : ∀ p, r p ∈ backStrip A := by
    intro p
    exact ⟨⟨le_max_left _ _, max_le A.hT.le (min_le_left _ _)⟩, mem_univ _⟩
  refine ⟨u ∘ r, hu.comp_continuous hr hm, ?_⟩
  intro p hp
  simp only [Function.comp_apply, r, min_eq_right hp.1.2, max_eq_right hp.1.1]

lemma backEval_congr {A : BackData} {u v : BackPoint → ℝ}
    (he : EqOn u v (backStrip A)) {p : BackPoint} (hp : p ∈ backStrip A)
    (q : BackPoint) :
    backEval A u p q = backEval A v p q := by
  by_cases hq : backTime A.δ p.1 q ≤ A.t
  · unfold backEval
    rw [he (show backShift A.δ p q ∈ backStrip A from
      ⟨backShift_mem A p q hp.1 hq, mem_univ _⟩)]
  · simp [backEval, backRaw, hq]

lemma backOp_congr {A : BackData} {u v : BackPoint → ℝ}
    (he : EqOn u v (backStrip A)) :
    EqOn (backOp A u) (backOp A v) (backStrip A) := by
  intro p hp
  exact integral_congr_ae (Eventually.of_forall (backEval_congr he hp))

lemma backEval_measurable {A : BackData} {u : BackPoint → ℝ}
    (hu : ContinuousOn u (backStrip A)) {p : BackPoint} (hp : p ∈ backStrip A) :
    Measurable (backEval A u p) := by
  obtain ⟨v, hv, he⟩ := back_cont_extension hu
  have he' : backEval A u p = backEval A v p :=
    funext (backEval_congr he.symm hp)
  rw [he']
  have hr : Measurable (fun q => backRaw A.D A.δ A.t p.1 q) := by
    unfold backRaw backTime
    apply Measurable.ite
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · fun_prop
    · exact measurable_const
  have hs : Measurable (fun q => backShift A.δ p q) :=
    (backShift_continuous A.δ).measurable.comp (measurable_const.prodMk measurable_id)
  exact hr.mul (hv.measurable.comp hs)

lemma backEval_integrable {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) {p : BackPoint} (hp : p ∈ backStrip A) :
    Integrable (backEval A u p) volume := by
  apply ((backMajor_integrable A.hD 1).const_mul
    (M * (A.δ * backEnv A p))).mono'
      (backEval_measurable hu.cont hp).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_eq_abs]
  exact backEval_bound hu p q hp

lemma back_ae_fst_ne (a : ℝ) :
    ∀ᵐ q : BackPoint ∂volume, q.1 ≠ a := by
  change ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), q.1 ≠ a
  rw [ae_iff]
  refine measure_mono_null ?_ (show
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 by
        rw [Measure.prod_prod, measure_singleton, zero_mul])
  intro q hq
  change ¬q.1 ≠ a at hq
  exact ⟨not_not.mp hq, mem_univ _⟩

lemma back_ae_time_ne (A : BackData) (p : BackPoint) :
    ∀ᵐ q : BackPoint ∂volume, backTime A.δ p.1 q ≠ A.t := by
  let a := Real.sqrt (A.t - p.1) / A.δ
  filter_upwards [back_ae_fst_ne a, back_ae_fst_ne (-a)] with q h₁ h₂
  intro he
  have hs : A.t - p.1 = (A.δ * |q.1|) ^ 2 := by
    unfold backTime at he
    linarith
  have ha : a = |q.1| := by
    unfold a
    rw [hs, Real.sqrt_sq (mul_nonneg A.hδ.le (abs_nonneg _))]
    exact mul_div_cancel_left₀ _ A.hδ.ne'
  rcases le_total 0 q.1 with h | h
  · exact h₁ (by rw [ha, abs_of_nonneg h])
  · exact h₂ (by rw [ha, abs_of_nonpos h, neg_neg])

lemma backEval_continuousWithinAt {A : BackData} {u : BackPoint → ℝ}
    (hu : ContinuousOn u (backStrip A)) {p : BackPoint} (hp : p ∈ backStrip A)
    {q : BackPoint} (hq : backTime A.δ p.1 q ≠ A.t) :
    ContinuousWithinAt (fun z => backEval A u z q) (backStrip A) p := by
  obtain ⟨v, hv, he⟩ := back_cont_extension hu
  have hc : ContinuousAt (fun z : BackPoint => backTime A.δ z.1 q) p := by
    unfold backTime
    fun_prop
  have hr : ContinuousAt (fun z : BackPoint => backRaw A.D A.δ A.t z.1 q) p := by
    rcases lt_or_gt_of_ne hq with h | h
    · have hh : (fun z : BackPoint => backRaw A.D A.δ A.t z.1 q) =ᶠ[𝓝 p]
          (fun _ => backRaw A.D A.δ A.t p.1 q) := by
        filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
        change backTime A.δ z.1 q < A.t at hz
        simp only [backRaw, if_pos hz.le, if_pos h.le]
      exact continuousAt_const.congr hh.symm
    · have hh : (fun z : BackPoint => backRaw A.D A.δ A.t z.1 q) =ᶠ[𝓝 p]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
        change A.t < backTime A.δ z.1 q at hz
        simp only [backRaw, if_neg (not_le.mpr hz)]
      exact continuousAt_const.congr hh.symm
  have hs : Continuous (fun z : BackPoint => backShift A.δ z q) :=
    (backShift_continuous A.δ).comp (continuous_id.prodMk continuous_const)
  have hv' : ContinuousAt (fun z => backEval A v z q) p :=
    hr.mul (hv.comp hs).continuousAt
  exact hv'.continuousWithinAt.congr
    (fun z hz => backEval_congr he.symm hz q) (backEval_congr he.symm hp q)

lemma backOp_continuous {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) :
    ContinuousOn (backOp A u) (backStrip A) := by
  intro p hp
  let g := fun q => (M * (A.δ * backTop A)) * backMajor A.D 1 q
  have hg : Integrable g volume :=
    (backMajor_integrable A.hD 1).const_mul _
  change Tendsto (fun z => ∫ q, backEval A u z q)
    (𝓝[backStrip A] p) (𝓝 (∫ q, backEval A u p q))
  apply tendsto_integral_filter_of_dominated_convergence g
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (backEval_measurable hu.cont hz).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Eventually.of_forall (fun q => backEval_uniform hu z q hz)
  · exact hg
  · filter_upwards [back_ae_time_ne A p] with q hq
    exact backEval_continuousWithinAt hu.cont hp hq

lemma BackEst.op {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) :
    BackEst A (backOp A u) (backK A * M) := by
  refine ⟨mul_nonneg (backK_nonneg A) hu.nonneg, backOp_continuous hu, ?_⟩
  intro p hp
  have hi := (backMajor_integrable A.hD 1).const_mul (M * (A.δ * backEnv A p))
  unfold backOp
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ q, (M * (A.δ * backEnv A p)) * backMajor A.D 1 q := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with q
      rw [Real.norm_eq_abs]
      exact backEval_bound hu p q hp
    _ = _ := by
      rw [integral_const_mul]
      unfold backK
      ring

lemma backOp_add {A : BackData} {u v : BackPoint → ℝ}
    (hu : backNice A u) (hv : backNice A v) :
    EqOn (backOp A (u + v)) (backOp A u + backOp A v) (backStrip A) := by
  obtain ⟨M, hM⟩ := hu
  obtain ⟨N, hN⟩ := hv
  intro p hp
  have he : backEval A (u + v) p = backEval A u p + backEval A v p := by
    funext q
    simp only [backEval, Pi.add_apply, mul_add]
  unfold backOp
  rw [he, Pi.add_apply]
  exact integral_add (backEval_integrable hM hp) (backEval_integrable hN hp)

lemma backEval_hasDerivAt {A : BackData} {u : BackPoint → ℝ}
    (hd : backYD A u) {s : ℝ} (hs : s ∈ Icc A.T A.t) (y : ℝ) (q : BackPoint) :
    HasDerivAt (fun x => backEval A u (s, x) q)
      (backEval A (backY u) (s, y) q) y := by
  by_cases hq : backTime A.δ s q ≤ A.t
  · have hm : backShift A.δ (s, y) q ∈ backStrip A :=
      ⟨backShift_mem A (s, y) q hs hq, mem_univ _⟩
    have h := (hd _ hm).hasDerivAt
    have hi := (hasDerivAt_id' y).add_const (A.δ * |q.1| * q.2)
    have he := (h.comp y hi).const_mul (backRaw A.D A.δ A.t s q)
    simpa only [backEval, backY, backShift, Function.comp_def, mul_one] using he
  · simp only [backEval, backRaw, if_neg hq, zero_mul]
    exact hasDerivAt_const _ _

lemma backOp_hasDerivAt {A : BackData} {u : BackPoint → ℝ}
    (hu : backNice A u) (hd : backYD A u) (hv : backNice A (backY u))
    {s : ℝ} (hs : s ∈ Icc A.T A.t) (y : ℝ) :
    HasDerivAt (fun x => backOp A u (s, x))
      (backOp A (backY u) (s, y)) y := by
  obtain ⟨M, hM⟩ := hu
  obtain ⟨N, hN⟩ := hv
  let g := fun q => (N * (A.δ * backTop A)) * backMajor A.D 1 q
  have hg : Integrable g volume :=
    (backMajor_integrable A.hD 1).const_mul _
  have hm : ∀ x : ℝ, (s, x) ∈ backStrip A := fun x => ⟨hs, mem_univ _⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q => backEval A u (s, x) q)
    (F' := fun x q => backEval A (backY u) (s, x) q)
    (bound := g) (μ := volume) (x₀ := y)
    (show (univ : Set ℝ) ∈ 𝓝 y from univ_mem)
    (Eventually.of_forall (fun x =>
      (backEval_measurable hM.cont (hm x)).aestronglyMeasurable))
    (backEval_integrable hM (hm y))
    (backEval_measurable hN.cont (hm y)).aestronglyMeasurable
    (Eventually.of_forall (fun q x _ => backEval_uniform hN (s, x) q (hm x)))
    hg (Eventually.of_forall (fun q x _ => backEval_hasDerivAt hd hs x q))).2

lemma backOp_Y {A : BackData} {u : BackPoint → ℝ}
    (hu : backNice A u) (hd : backYD A u) (hv : backNice A (backY u)) :
    backYD A (backOp A u) ∧
      EqOn (backY (backOp A u)) (backOp A (backY u)) (backStrip A) := by
  constructor
  · intro p hp
    exact (backOp_hasDerivAt hu hd hv hp.1 p.2).differentiableAt
  · intro p hp
    exact (backOp_hasDerivAt hu hd hv hp.1 p.2).deriv

lemma backApply_eq_op (A : BackData) (u : BackPoint → ℝ) :
    backApply A u = backOp A (A.b * u) := by
  funext p
  unfold backApply backOp
  apply integral_congr_ae
  filter_upwards with q
  simp only [backCoeff, backEval, Pi.mul_apply, mul_assoc]

lemma BackEst.apply {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) :
    BackEst A (backApply A u) (1 / 2 * M) := by
  rw [backApply_eq_op]
  apply (hu.mul_left A.hB A.hb.continuousOn
    (fun p _ => A.bound p)).op.weaken
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (backK_small A) hu.nonneg

lemma backBase_continuous (A : BackData) :
    ContinuousOn (backBase A) (backStrip A) := by
  have hD := A.hD
  have ha : ∀ p ∈ backStrip A, 0 < 1 + A.D * (A.t - p.1) := by
    intro p hp
    have hr := sub_nonneg.mpr hp.1.2
    positivity
  unfold backBase gaussian
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · fun_prop
    · intro p hp
      have := ha p hp
      positivity
  · apply ContinuousOn.rexp
    apply ContinuousOn.mul
    · apply ContinuousOn.neg
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro p hp
        have := ha p hp
        positivity
    · fun_prop

lemma backBase_est (A : BackData) :
    BackEst A (backBase A) backC := by
  refine ⟨backC_pos.le, backBase_continuous A, ?_⟩
  intro p hp
  exact (backBase_bound A p hp.1).trans
    (mul_le_mul_of_nonneg_left (backW_le_env A hp) backC_pos.le)

lemma backTerm_est (A : BackData) (n : ℕ) :
    BackEst A (backTerm A n) ((1 / 2 : ℝ) ^ n * backC) := by
  induction n with
  | zero => simpa only [backTerm, pow_zero, one_mul] using backBase_est A
  | succ n ih =>
    rw [backTerm, pow_succ]
    exact ih.apply.weaken (le_of_eq (by ring))

lemma backSum_est (A : BackData) :
    BackEst A (backSum A) (2 * backC) := by
  have hc := backC_pos
  refine ⟨by positivity, ?_, ?_⟩
  · unfold backSum
    apply continuousOn_tsum (fun n => (backTerm_est A n).cont)
      ((back_geometric.summable.mul_right backC).mul_right (backTop A))
    intro n p hp
    exact (backTerm_est A n).uniform p hp
  · intro p hp
    apply (backSum_bound A p hp.1).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (backW_le_env A hp) (by positivity)

def backJet (A : BackData) : ℕ → (BackPoint → ℝ) → Prop
  | 0, u => backNice A u
  | n + 1, u => backNice A u ∧ backYD A u ∧ backJet A n (backY u)

lemma backJet_nice {A : BackData} {u : BackPoint → ℝ} {n : ℕ}
    (h : backJet A n u) : backNice A u := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma backJet_congr {A : BackData} {u v : BackPoint → ℝ} {n : ℕ}
    (he : EqOn u v (backStrip A)) (hv : backJet A n v) :
    backJet A n u := by
  induction n generalizing u v with
  | zero => exact backNice_congr he hv
  | succ n ih =>
    exact ⟨backNice_congr he hv.1, backYD_congr A he hv.2.1,
      ih (backY_congr A he) hv.2.2⟩

lemma backJet_drop {A : BackData} {u : BackPoint → ℝ} {n : ℕ}
    (h : backJet A (n + 1) u) : backJet A n u := by
  induction n generalizing u with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

lemma backJet_add {A : BackData} {u v : BackPoint → ℝ} {n : ℕ}
    (hu : backJet A n u) (hv : backJet A n v) :
    backJet A n (u + v) := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨M, hM⟩ := backJet_nice hu
    obtain ⟨N, hN⟩ := backJet_nice hv
    exact ⟨M + N, hM.add hN⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := hu.1
    obtain ⟨N, hN⟩ := hv.1
    refine ⟨⟨M + N, hM.add hN⟩, ?_, ?_⟩
    · intro p hp
      exact (hu.2.1 p hp).add (hv.2.1 p hp)
    · apply backJet_congr _ (ih hu.2.2 hv.2.2)
      intro p hp
      exact ((hu.2.1 p hp).hasDerivAt.add (hv.2.1 p hp).hasDerivAt).deriv

lemma backJet_op {A : BackData} {u : BackPoint → ℝ} {n : ℕ}
    (hu : backJet A n u) :
    backJet A n (backOp A u) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨M, hM⟩ := backJet_nice hu
    exact ⟨_, hM.op⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := hu.1
    obtain ⟨hd, he⟩ := backOp_Y hu.1 hu.2.1 (backJet_nice hu.2.2)
    exact ⟨⟨_, hM.op⟩, hd, backJet_congr he (ih hu.2.2)⟩

def backMultiplier (A : BackData) (a : BackPoint → ℝ) : Prop :=
  ∀ n : ℕ, ContinuousOn (backY^[n] a) (backStrip A) ∧
    backYD A (backY^[n] a) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ backStrip A, |(backY^[n] a) p| ≤ B

lemma backMultiplier_Y {A : BackData} {a : BackPoint → ℝ}
    (ha : backMultiplier A a) :
    backMultiplier A (backY a) := by
  intro n
  simpa only [Function.iterate_succ_apply] using ha (n + 1)

lemma backJet_mul {A : BackData} {u a : BackPoint → ℝ} {n : ℕ}
    (ha : backMultiplier A a) (hu : backJet A n u) :
    backJet A n (a * u) := by
  induction n generalizing u a with
  | zero =>
    obtain ⟨M, hM⟩ := backJet_nice hu
    obtain ⟨hc, _, B, hB, hb⟩ := ha 0
    exact ⟨_, hM.mul_left hB hc hb⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := hu.1
    obtain ⟨hc, hd, B, hB, hb⟩ := ha 0
    change backYD A a at hd
    refine ⟨⟨_, hM.mul_left hB hc hb⟩, ?_, ?_⟩
    · intro p hp
      exact (hd p hp).mul (hu.2.1 p hp)
    · apply backJet_congr _
        (backJet_add (ih (backMultiplier_Y ha) (backJet_drop hu))
          (ih ha hu.2.2))
      intro p hp
      exact ((hd p hp).hasDerivAt.mul (hu.2.1 p hp).hasDerivAt).deriv

lemma backApply_Y {A : BackData} {u : BackPoint → ℝ}
    (ha : backMultiplier A A.b) (hu : backJet A 1 u) :
    backYD A (backApply A u) ∧
      EqOn (backY (backApply A u))
        (backOp A (backY A.b * u) + backApply A (backY u)) (backStrip A) := by
  have hprod := backJet_mul ha hu
  have h₁ := backJet_mul (backMultiplier_Y ha) (backJet_drop hu)
  have h₂ := backJet_mul ha (show backJet A 0 (backY u) from hu.2.2)
  have he : EqOn (backY (A.b * u))
      (backY A.b * u + A.b * backY u) (backStrip A) := by
    intro p hp
    exact (((ha 0).2.1 p hp).hasDerivAt.mul (hu.2.1 p hp).hasDerivAt).deriv
  obtain ⟨hd, hy⟩ := backOp_Y hprod.1 hprod.2.1 hprod.2.2
  rw [backApply_eq_op, backApply_eq_op]
  exact ⟨hd, hy.trans ((backOp_congr he).trans (backOp_add h₁ h₂))⟩

lemma backApply_sub {A : BackData} {u v w : BackPoint → ℝ}
    (hu : backNice A u) (hv : backNice A v)
    (he : EqOn w (u - v) (backStrip A)) :
    EqOn (backApply A w) (backApply A u - backApply A v) (backStrip A) := by
  obtain ⟨M, hM⟩ := hu
  obtain ⟨N, hN⟩ := hv
  have h₁ := hM.mul_left A.hB A.hb.continuousOn (fun p _ => A.bound p)
  have h₂ := hN.mul_left A.hB A.hb.continuousOn (fun p _ => A.bound p)
  have he' : EqOn (A.b * w) (A.b * u - A.b * v) (backStrip A) := by
    intro p hp
    simp only [Pi.mul_apply, Pi.sub_apply, he hp, mul_sub]
  rw [backApply_eq_op, backApply_eq_op, backApply_eq_op]
  intro p hp
  rw [backOp_congr he' hp, Pi.sub_apply]
  unfold backOp
  have hE : backEval A (A.b * u - A.b * v) p =
      backEval A (A.b * u) p - backEval A (A.b * v) p := by
    funext q
    simp only [backEval, Pi.sub_apply, mul_sub]
  rw [hE]
  exact integral_sub (backEval_integrable h₁ hp) (backEval_integrable h₂ hp)

def backPower (A : BackData) (u : BackPoint → ℝ) (n : ℕ) :
    BackPoint → ℝ :=
  (backApply A)^[n] u

lemma backPower_succ (A : BackData) (u : BackPoint → ℝ) (n : ℕ) :
    backPower A u (n + 1) = backApply A (backPower A u n) :=
  Function.iterate_succ_apply' _ _ _

lemma backPower_est {A : BackData} {u : BackPoint → ℝ} {M : ℝ}
    (hu : BackEst A u M) (n : ℕ) :
    BackEst A (backPower A u n) ((1 / 2 : ℝ) ^ n * M) := by
  induction n with
  | zero => simpa only [backPower, Function.iterate_zero_apply, pow_zero, one_mul] using hu
  | succ n ih =>
    rw [backPower_succ, pow_succ]
    exact ih.apply.weaken (le_of_eq (by ring))

lemma backPower_hasSum {A : BackData} {u g : BackPoint → ℝ}
    (hu : backNice A u)
    (he : EqOn u (g + backApply A u) (backStrip A))
    {p : BackPoint} (hp : p ∈ backStrip A) :
    HasSum (fun n => backPower A g n p) (u p) := by
  obtain ⟨M, hM⟩ := hu
  have hdiff : ∀ n, EqOn (backPower A g n)
      (backPower A u n - backPower A u (n + 1)) (backStrip A) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have h := he hz
      change u z = g z + backApply A u z at h
      change g z = u z - backApply A u z
      linarith
    | succ n ih =>
      rw [backPower_succ A g n, backPower_succ A u (n + 1),
        backPower_succ A u n]
      apply backApply_sub ⟨_, backPower_est hM n⟩
        ⟨_, (backPower_est hM n).apply⟩
      rw [← backPower_succ]
      exact ih
  have hs : Summable (fun n => backPower A g n p) := by
    apply back_summable (C := (M + 1 / 2 * M) * backEnv A p)
    intro n
    rw [hdiff n hp, Pi.sub_apply]
    apply (abs_sub _ _).trans
    apply (add_le_add ((backPower_est hM n).bound p hp)
      ((backPower_est hM (n + 1)).bound p hp)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have htel : ∀ n, ∑ i ∈ Finset.range n, backPower A g i p =
      u p - backPower A u n p := by
    intro n
    induction n with
    | zero => simp [backPower]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hdiff n hp, Pi.sub_apply]
      ring
  have hlim : Tendsto (fun n => backPower A u n p) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (fun n => (backPower_est hM n).uniform p hp)
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const M).mul_const (backTop A)
  have hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, backPower A g i p)
      atTop (𝓝 (u p)) := by
    simp_rw [htel]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := u p)).sub hlim
  have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hsum
  exact heq ▸ hs.hasSum

lemma backPower_deriv_est {A : BackData} {g : BackPoint → ℝ}
    (ha : backMultiplier A A.b) (hg : backJet A 1 g) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ n : ℕ,
      backYD A (backPower A g n) ∧
      BackEst A (backY (backPower A g n)) ((3 / 4 : ℝ) ^ n * N) := by
  obtain ⟨M, hM⟩ := hg.1
  obtain ⟨M', hM'⟩ := hg.2.2
  obtain ⟨hc, _, B, hB, hb⟩ := (backMultiplier_Y ha) 0
  let N := M' + 4 * (backK A * (B * M))
  have hK := backK_nonneg A
  have hm := hM.nonneg
  have hm' := hM'.nonneg
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨N, hN, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨hg.2.1, ?_⟩
    rw [pow_zero, one_mul]
    exact hM'.weaken (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have hbase := backPower_est hM n
    have hj : backJet A 1 (backPower A g n) :=
      ⟨⟨_, hbase⟩, ih.1, ⟨_, ih.2⟩⟩
    obtain ⟨hd, he⟩ := backApply_Y ha hj
    rw [backPower_succ]
    refine ⟨hd, ?_⟩
    have hfirst := (hbase.mul_left hB hc hb).op
    have hest := (hfirst.add ih.2.apply).congr he
    apply hest.weaken
    have hp : (1 / 2 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hq : backK A * (B * M) ≤ N / 4 := by
      unfold N
      linarith
    have h₁ := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ backK A * (B * M) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (3 / 4 : ℝ) ^ n by positivity)
    rw [pow_succ]
    nlinarith only [h₁, h₂]

lemma backPower_deriv_sum {A : BackData} {g : BackPoint → ℝ}
    (ha : backMultiplier A A.b) (hg : backJet A 1 g) :
    backNice A (fun p => ∑' n, backY (backPower A g n) p) ∧
    ∀ s ∈ Icc A.T A.t, ∀ y,
      HasDerivAt (fun x => ∑' n, backPower A g n (s, x))
        (∑' n, backY (backPower A g n) (s, y)) y := by
  obtain ⟨N, hN, hn⟩ := backPower_deriv_est ha hg
  obtain ⟨M, hM⟩ := hg.1
  have hs : HasSum (fun n : ℕ => (3 / 4 : ℝ) ^ n) 4 := by
    convert hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) using 1
    norm_num
  have hsum := (hs.summable.mul_right N).mul_right (backTop A)
  refine ⟨⟨4 * N, by positivity, ?_, ?_⟩, ?_⟩
  · apply continuousOn_tsum (fun n => (hn n).2.cont) hsum
    intro n p hp
    exact (hn n).2.uniform p hp
  · intro p hp
    have hb : ∀ n : ℕ, ‖backY (backPower A g n) p‖ ≤
        (3 / 4 : ℝ) ^ n * (N * backEnv A p) := by
      intro n
      rw [Real.norm_eq_abs, ← mul_assoc]
      exact (hn n).2.bound p hp
    have hi := Summable.of_norm_bounded
      (hs.summable.mul_right (N * backEnv A p)) hb
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑' n, ‖backY (backPower A g n) p‖ := norm_tsum_le_tsum_norm hi.norm
      _ ≤ ∑' n : ℕ, (3 / 4 : ℝ) ^ n * (N * backEnv A p) :=
        Summable.tsum_le_tsum hb hi.norm (hs.summable.mul_right _)
      _ = _ := by rw [(hs.mul_right _).tsum_eq]; ring
  · intro s hst y
    have hm : ∀ x : ℝ, (s, x) ∈ backStrip A :=
      fun x => ⟨hst, mem_univ _⟩
    have hd : ∀ n : ℕ, ∀ x : ℝ,
        HasDerivAt (fun z => backPower A g n (s, z))
          (backY (backPower A g n) (s, x)) x :=
      fun n x => ((hn n).1 (s, x) (hm x)).hasDerivAt
    have hb : ∀ n : ℕ, ∀ x : ℝ,
        ‖backY (backPower A g n) (s, x)‖ ≤
          ((3 / 4 : ℝ) ^ n * N) * backTop A :=
      fun n x => (hn n).2.uniform _ (hm x)
    have h₀ : Summable (fun n => backPower A g n (s, (0 : ℝ))) := by
      apply Summable.of_norm_bounded
        ((back_geometric.summable.mul_right M).mul_right (backTop A))
      intro n
      exact (backPower_est hM n).uniform _ (hm 0)
    exact hasDerivAt_tsum hsum hd hb h₀ y

lemma back_fixed_one {A : BackData} {u g : BackPoint → ℝ}
    (ha : backMultiplier A A.b) (hu : backNice A u) (hg : backJet A 1 g)
    (he : EqOn u (g + backApply A u) (backStrip A)) :
    backJet A 1 u := by
  obtain ⟨hn, hd⟩ := backPower_deriv_sum ha hg
  have hs : ∀ s ∈ Icc A.T A.t,
      (fun x => u (s, x)) = (fun x => ∑' n, backPower A g n (s, x)) := by
    intro s hst
    funext x
    exact (backPower_hasSum hu he
      (show (s, x) ∈ backStrip A from ⟨hst, mem_univ _⟩)).tsum_eq.symm
  have hy : ∀ p ∈ backStrip A, HasDerivAt (fun x => u (p.1, x))
      (∑' n, backY (backPower A g n) p) p.2 := by
    intro p hp
    rw [hs p.1 hp.1]
    exact hd p.1 hp.1 p.2
  refine ⟨hu, fun p hp => (hy p hp).differentiableAt, ?_⟩
  exact backNice_congr (fun p hp => (hy p hp).deriv) hn

lemma back_fixed_jet {A : BackData}
    (ha : backMultiplier A A.b) (n : ℕ) {u g : BackPoint → ℝ}
    (hu : backNice A u) (hg : backJet A n g)
    (he : EqOn u (g + backApply A u) (backStrip A)) :
    backJet A n u := by
  induction n generalizing u g with
  | zero => exact hu
  | succ n ih =>
    have hprev := ih hu (backJet_drop hg) he
    have hg₁ : backJet A 1 g :=
      ⟨hg.1, hg.2.1, backJet_nice hg.2.2⟩
    have hu₁ := back_fixed_one ha hu hg₁ he
    obtain ⟨hd, hy⟩ := backApply_Y ha hu₁
    let g' := backY g + backOp A (backY A.b * u)
    have hg' : backJet A n g' :=
      backJet_add hg.2.2 (backJet_op (backJet_mul (backMultiplier_Y ha) hprev))
    have he' : EqOn (backY u) (g' + backApply A (backY u)) (backStrip A) := by
      intro p hp
      have h₁ := backY_congr A he hp
      have h₂ : backY (g + backApply A u) p =
          backY g p + backY (backApply A u) p :=
        ((hg.2.1 p hp).hasDerivAt.add (hd p hp).hasDerivAt).deriv
      rw [h₁, h₂, hy hp]
      simp only [g', Pi.add_apply, add_assoc]
    exact ⟨hu, hu₁.2.1, ih hu₁.2.2 hg' he'⟩

lemma back_multiplier_of_smooth (A : BackData) {bs : ℝ}
    {β : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIT : Icc A.T A.t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    (hb : ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc A.T A.t, ∀ y,
      |(dt^[m] (dy^[j] β)) s y| ≤ B)
    (he : ∀ s ∈ Icc A.T A.t, ∀ y, A.b (s, y) = bs + β s y) :
    backMultiplier A A.b := by
  let U : Set BackPoint := I ×ˢ univ
  have ho : IsOpen U := hI.prod isOpen_univ
  have hsub : backStrip A ⊆ U := fun _ hp => ⟨hIT hp.1, mem_univ _⟩
  have hdiff : ∀ f : BackPoint → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U →
      ∀ p ∈ U, HasDerivAt (fun y => f (p.1, y))
        (fderiv ℝ f p (0, 1)) p.2 := by
    intro f hf p hp
    have hd := (hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have hi : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact hd.hasFDerivAt.comp_hasDerivAt p.2 hi
  have hy : ∀ f : BackPoint → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U →
      ContDiffOn ℝ (⊤ : ℕ∞) (backY f) U := by
    intro f hf
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen ho (by simp)
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p (0, 1)) U :=
      hfd.clm_apply contDiffOn_const
    apply hc.congr
    intro p hp
    exact (hdiff f hf p hp).deriv
  have hreg : ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (dy^[n] β)) U := by
    intro n
    induction n with
    | zero => exact hβ
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hy _ ih
  have he₁ : EqOn (backY A.b) (Function.uncurry (dy β)) (backStrip A) := by
    intro p hp
    have hh : (fun y => A.b (p.1, y)) = (fun y => bs + β p.1 y) :=
      funext (he p.1 hp.1)
    unfold backY
    rw [hh]
    exact (((hdiff _ hβ p (hsub hp)).differentiableAt.hasDerivAt).const_add bs).deriv
  have heN : ∀ n : ℕ, EqOn (backY^[n + 1] A.b)
      (Function.uncurry (dy^[n + 1] β)) (backStrip A) := by
    intro n
    induction n with
    | zero => exact he₁
    | succ n ih =>
      rw [Function.iterate_succ_apply' backY, Function.iterate_succ_apply' dy]
      exact backY_congr A ih
  intro n
  cases n with
  | zero =>
    refine ⟨A.hb.continuousOn, ?_, A.B, A.hB, fun p _ => A.bound p⟩
    intro p hp
    change DifferentiableAt ℝ (fun y => A.b (p.1, y)) p.2
    have hh : (fun y => A.b (p.1, y)) = (fun y => bs + β p.1 y) :=
      funext (he p.1 hp.1)
    rw [hh]
    exact ((hdiff _ hβ p (hsub hp)).const_add bs).differentiableAt
  | succ n =>
    have hc := (hreg (n + 1)).continuousOn.mono hsub
    obtain ⟨B, hB⟩ := hb 0 (n + 1)
    refine ⟨hc.congr (heN n), ?_, |B|, abs_nonneg _, ?_⟩
    · apply backYD_congr A (heN n)
      intro p hp
      exact (hdiff _ (hreg (n + 1)) p (hsub hp)).differentiableAt
    · intro p hp
      rw [heN n hp]
      exact (hB p.1 hp.1 p.2).trans (le_abs_self B)

end

end DiffusionWaves.BackExists
