-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxNorm

import Mathlib.Tactic

@[expose] public section

/-! # Averages in the velocity gain regularity in `x` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Continuous kernels with compact support -/

/-- A continuous kernel that is bounded by `Cb` and is zero for velocities larger than `B`. -/
structure NK (B Cb : ℝ) (k : Vec3 → Vec3 → ℝ) : Prop where
  cont : Continuous (Function.uncurry k)
  bdd : ∀ v w, |k v w| ≤ Cb
  supp : ∀ v w, B < ‖v‖ ∨ B < ‖w‖ → k v w = 0

/-- The indicator of the velocities at most `B`. -/
noncomputable def bx (B : ℝ) (v : Vec3) : ℝ≥0∞ := {v : Vec3 | ‖v‖ ≤ B}.indicator 1 v

noncomputable def kBx (B : ℝ) (v w : Vec3) : ℝ≥0∞ := bx B v * bx B w

lemma bx_set (B : ℝ) : MeasurableSet {v : Vec3 | ‖v‖ ≤ B} := measurableSet_le measurable_norm measurable_const

lemma bx_meas (B : ℝ) : Measurable (bx B) := measurable_one.indicator (bx_set B)

lemma bx_one {B : ℝ} {v : Vec3} (h : ‖v‖ ≤ B) : bx B v = 1 := by
  unfold bx; rw [indicator_of_mem (show v ∈ {v : Vec3 | ‖v‖ ≤ B} from h)]; rfl

lemma bx_zero {B : ℝ} {v : Vec3} (h : ¬ ‖v‖ ≤ B) : bx B v = 0 := by
  unfold bx; exact indicator_of_notMem (show v ∉ {v : Vec3 | ‖v‖ ≤ B} from h) _

lemma bx_le (B : ℝ) (v : Vec3) : bx B v ≤ 1 := by
  by_cases h : ‖v‖ ≤ B
  · rw [bx_one h]
  · rw [bx_zero h]; exact zero_le_one

lemma bx_sq (B : ℝ) (v : Vec3) : bx B v * bx B v = bx B v := by
  by_cases h : ‖v‖ ≤ B
  · rw [bx_one h, one_mul]
  · rw [bx_zero h, zero_mul]

lemma bx_int (B : ℝ) : (∫⁻ v, bx B v) < ⊤ := by
  unfold bx
  rw [lintegral_indicator_one (bx_set B)]
  refine lt_of_le_of_lt (measure_mono fun v hv => ?_) (measure_closedBall_lt_top (x := (0 : Vec3)) (r := B))
  simpa using hv

lemma kBx_meas (B : ℝ) : Measurable (Function.uncurry (kBx B)) := by
  have h : Measurable fun q : Vec3 × Vec3 => bx B q.1 * bx B q.2 := by have := bx_meas B; fun_prop
  exact h

lemma NK.le {B Cb B' : ℝ} {k : Vec3 → Vec3 → ℝ} (h : NK B Cb k) (hB : B ≤ B') (v w : Vec3) :
    ENNReal.ofReal |k v w| ≤ ENNReal.ofReal Cb * kBx B' v w := by
  unfold kBx
  by_cases hv : ‖v‖ ≤ B'
  · by_cases hw : ‖w‖ ≤ B'
    · rw [bx_one hv, bx_one hw, one_mul, mul_one]; exact ENNReal.ofReal_le_ofReal (h.bdd v w)
    · rw [h.supp v w (Or.inr (hB.trans_lt (not_le.mp hw))), abs_zero, ENNReal.ofReal_zero]; exact bot_le
  · rw [h.supp v w (Or.inl (hB.trans_lt (not_le.mp hv))), abs_zero, ENNReal.ofReal_zero]; exact bot_le

lemma NK.nonneg {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (h : NK B Cb k) : 0 ≤ Cb := (abs_nonneg _).trans (h.bdd 0 0)

lemma NK.meas {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (h : NK B Cb k) : Measurable (Function.uncurry k) := h.cont.measurable

lemma NK.unif {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (h : NK B Cb k) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w v' w', ‖v - v'‖ ≤ δ → ‖w - w'‖ ≤ δ → |k v w - k v' w'| ≤ ω := by
  have hc : HasCompactSupport (Function.uncurry k) := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : Vec3) B).prod (isCompact_closedBall (0 : Vec3) B)) fun q hq => ?_
    have : B < ‖q.1‖ ∨ B < ‖q.2‖ := by
      by_contra hn
      push Not at hn
      exact hq ⟨by simpa using hn.1, by simpa using hn.2⟩
    exact h.supp _ _ this
  have hu := hc.uniformContinuous_of_continuous h.cont
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu ω hω
  refine ⟨δ / 2, half_pos hδ, fun v w v' w' hv hw => ?_⟩
  have hlt : dist (v, w) (v', w') < δ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hv.trans_lt (half_lt_self hδ)) (hw.trans_lt (half_lt_self hδ))
  have := hd hlt
  rw [Real.dist_eq] at this
  exact this.le

/-- The operator with a signed kernel, applied at every `(t, x)`. -/
noncomputable def opR (k : Vec3 → Vec3 → ℝ) (G : STV → ℝ) (z : STV) : ℝ := ∫ w, k z.2.2 w * G (z.1, z.2.1, w)

lemma opR_meas {k : Vec3 → Vec3 → ℝ} (hk : Measurable (Function.uncurry k)) {G : STV → ℝ} (hG : Measurable G) : Measurable (opR k G) := by
  have h1 : Measurable fun q : STV × Vec3 => k q.1.2.2 q.2 := hk.comp (by fun_prop : Measurable fun q : STV × Vec3 => (q.1.2.2, q.2))
  have h2 : Measurable fun q : STV × Vec3 => G (q.1.1, q.1.2.1, q.2) := hG.comp (by fun_prop)
  exact (StronglyMeasurable.integral_prod_right' (h1.mul h2).stronglyMeasurable).measurable

lemma opR_abs {k : Vec3 → Vec3 → ℝ} {l : Vec3 → Vec3 → ℝ≥0∞} (h : ∀ v w, ENNReal.ofReal |k v w| ≤ l v w) (G : STV → ℝ) (z : STV) :
    ENNReal.ofReal |opR k G z| ≤ lft (kop l) (aE G) z := by
  unfold opR lft kop aE
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_left (h _ _) _

/-- A function with values in a box is integrable. -/
lemma box_int {B C : ℝ} {f : Vec3 → ℝ} (hf : Measurable f) (h : ∀ w, |f w| ≤ C) (h0 : ∀ w, B < ‖w‖ → f w = 0) : Integrable f := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (g := fun w => ENNReal.ofReal C * bx B w) fun w => ?_) ?_
  · change ‖f w‖ₑ ≤ ENNReal.ofReal C * bx B w
    rw [Real.enorm_eq_ofReal_abs]
    by_cases hw : ‖w‖ ≤ B
    · rw [bx_one hw, mul_one]; exact ENNReal.ofReal_le_ofReal (h w)
    · rw [h0 w (not_le.mp hw), abs_zero, ENNReal.ofReal_zero]; exact bot_le
  · rw [lintegral_const_mul _ (bx_meas B)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (bx_int B)

/-! ### The bound for differences -/

/-- The operator that bounds the averages: two integrals over velocities in a box and one along the path. -/
noncomputable def EE (B : ℝ) (θ : ℝ → ℝ≥0∞) (a : ℝ) (H : STV → ℝ≥0∞) : STV → ℝ≥0∞ :=
  lft (kop (kBx B)) (duK (fun v s => bx B v * θ s) a (lft (kop (kBx B)) H))

lemma EE_ker_meas (B : ℝ) {θ : ℝ → ℝ≥0∞} (hθ : Measurable θ) : Measurable (Function.uncurry fun v s => bx B v * θ s) := by
  have h : Measurable fun q : Vec3 × ℝ => bx B q.1 * θ q.2 := by have := bx_meas B; fun_prop
  exact h

lemma EE_meas (B : ℝ) {θ : ℝ → ℝ≥0∞} (hθ : Measurable θ) (a : ℝ) {H : STV → ℝ≥0∞} (hH : Measurable H) : Measurable (EE B θ a H) :=
  lft_kop_meas (kBx_meas B) (duK_meas (EE_ker_meas B hθ) a (lft_kop_meas (kBx_meas B) hH))

/-- The two velocity integrals at the time `r`. -/
noncomputable def EX (B : ℝ) (H : STV → ℝ≥0∞) (t x : ℝ) (v : Vec3) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, kBx B v w * lft (kop (kBx B)) H (r, x - (t - r) * w 0, w)

lemma EE_eq' (B : ℝ) {θ : ℝ → ℝ≥0∞} (hθ : Measurable θ) (a : ℝ) {L : STV → ℝ≥0∞} (hL : Measurable L) (t x : ℝ) (v : Vec3) :
    lft (kop (kBx B)) (duK (fun v s => bx B v * θ s) a L) (t, x, v) =
      ∫⁻ r in Ioc a t, θ (t - r) * ∫⁻ w, kBx B v w * L (r, x - (t - r) * w 0, w) := by
  have hb := bx_meas B
  have hL1 : Measurable fun q : Vec3 × ℝ => L (q.2, x - (t - q.2) * q.1 0, q.1) := hL.comp (by fun_prop)
  have hkB : Measurable fun w : Vec3 => kBx B v w := slice_meas (kBx_meas B) v
  have e1 : lft (kop (kBx B)) (duK (fun v s => bx B v * θ s) a L) (t, x, v) =
      ∫⁻ w, ∫⁻ r in Ioc a t, kBx B v w * (θ (t - r) * L (r, x - (t - r) * w 0, w)) := by
    unfold lft kop duK
    refine lintegral_congr fun w => ?_
    have hm : Measurable fun r : ℝ => L (r, x - (t - r) * w 0, w) := hL1.comp measurable_prodMk_left
    have hm2 : Measurable fun r : ℝ => bx B w * θ (t - r) * L (r, x - (t - r) * w 0, w) := by fun_prop
    rw [← lintegral_const_mul _ hm2]
    refine lintegral_congr fun r => ?_
    unfold kBx
    calc _ = bx B v * (bx B w * bx B w) * (θ (t - r) * L (r, x - (t - r) * w 0, w)) := by ring
      _ = _ := by rw [bx_sq]
  have hj : Measurable fun q : Vec3 × ℝ => kBx B v q.1 * (θ (t - q.2) * L (q.2, x - (t - q.2) * q.1 0, q.1)) :=
    (hkB.comp measurable_fst).mul ((hθ.comp (by fun_prop : Measurable fun q : Vec3 × ℝ => t - q.2)).mul hL1)
  rw [e1, lintegral_lintegral_swap hj.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hm : Measurable fun w : Vec3 => L (r, x - (t - r) * w 0, w) := hL1.comp (by fun_prop : Measurable fun w : Vec3 => (w, r))
  have hm' : Measurable fun w : Vec3 => kBx B v w * L (r, x - (t - r) * w 0, w) := hkB.mul hm
  rw [← lintegral_const_mul _ hm']
  exact lintegral_congr fun w => by ring

lemma EE_eq (B : ℝ) {θ : ℝ → ℝ≥0∞} (hθ : Measurable θ) (a : ℝ) {H : STV → ℝ≥0∞} (hH : Measurable H) (t x : ℝ) (v : Vec3) :
    EE B θ a H (t, x, v) = ∫⁻ r in Ioc a t, θ (t - r) * EX B H t x v r :=
  EE_eq' B hθ a (lft_kop_meas (kBx_meas B) hH) t x v

/-- `s e^{-ν s} ≤ (2 / ν) e^{-ν s / 2}`. -/
lemma s_exp {n s : ℝ} (hn : 0 < n) : s * Real.exp (-(n * s)) ≤ 2 / n * Real.exp (-(n / 2 * s)) := by
  have h1 := Real.add_one_le_exp (n / 2 * s)
  have h2 : Real.exp (-(n * s)) = Real.exp (-(n / 2 * s)) * Real.exp (-(n / 2 * s)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (n / 2 * s) * Real.exp (-(n / 2 * s)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-(n / 2 * s))
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h4.le
  have h5 : n / 2 * s * Real.exp (-(n / 2 * s)) ≤ 1 := by
    rw [← h3]; exact mul_le_mul_of_nonneg_right (by linarith) h4.le
  rw [le_div_iff₀ hn]; nlinarith

lemma exp_diff {α β μ : ℝ} (hα : μ ≤ α) (hβ : μ ≤ β) : |Real.exp (-α) - Real.exp (-β)| ≤ |α - β| * Real.exp (-μ) := by
  wlog h : α ≤ β generalizing α β
  · rw [abs_sub_comm, abs_sub_comm α β]; exact this hβ hα (le_of_not_ge h)
  have h1 : Real.exp (-β) ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (by linarith : α - β ≤ 0)]
  have h2 := Real.add_one_le_exp (-(β - α))
  have h3 : Real.exp (-β) = Real.exp (-α) * Real.exp (-(β - α)) := by rw [← Real.exp_add]; congr 1; ring
  have h4 := Real.exp_pos (-α)
  calc Real.exp (-α) - Real.exp (-β) = Real.exp (-α) * (1 - Real.exp (-(β - α))) := by rw [h3]; ring
    _ ≤ Real.exp (-α) * (β - α) := mul_le_mul_of_nonneg_left (by linarith) h4.le
    _ ≤ Real.exp (-μ) * (β - α) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    _ = _ := by ring

/-- The difference of the damped product of two kernels under a small shift of the middle velocity. -/
lemma kernel_diff {B Cb : ℝ} {k m : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) (hm : NK B Cb m) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (v w w' u : Vec3) (s : ℝ), 0 ≤ s → ‖w - w'‖ ≤ δ →
      |k v w * (Real.exp (-(nuM w * s)) * m w u) - k v w' * (Real.exp (-(nuM w' * s)) * m w' u)| ≤ ω * Real.exp (-(nu0 / 2 * s)) := by
  have hC := hk.nonneg
  have hn := nu0_pos
  set ω₁ := ω / (4 * (Cb + 1)) with hω₁
  have hω₁0 : 0 < ω₁ := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hk.unif hω₁0
  obtain ⟨δ₂, hδ₂, h₂⟩ := hm.unif hω₁0
  set δ₃ := ω * nu0 / (4 * (Cb ^ 2 + 1)) with hδ₃
  have hδ₃0 : 0 < δ₃ := by positivity
  refine ⟨min (min δ₁ δ₂) (min δ₃ 1), by positivity, (min_le_right _ _).trans (min_le_right _ _), fun v w w' u s hs hw => ?_⟩
  have e1 := h₁ v w v w' (by simpa using hδ₁.le) (hw.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have e2 := h₂ w u w' u (hw.trans ((min_le_left _ _).trans (min_le_right _ _))) (by simpa using hδ₂.le)
  have e3 : ‖w - w'‖ ≤ δ₃ := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  set E := Real.exp (-(nuM w * s)) with hE
  set E' := Real.exp (-(nuM w' * s)) with hE'
  set F := Real.exp (-(nu0 / 2 * s)) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have hEF : E ≤ F := Real.exp_le_exp.mpr (by nlinarith [nu0_le w])
  have hE0 : 0 < E := Real.exp_pos _
  have hdE : |E - E'| ≤ δ₃ * (2 / nu0) * F := by
    have h := exp_diff (α := nuM w * s) (β := nuM w' * s) (μ := nu0 * s) (mul_le_mul_of_nonneg_right (nu0_le w) hs)
      (mul_le_mul_of_nonneg_right (nu0_le w') hs)
    have h1 : |nuM w * s - nuM w' * s| ≤ δ₃ * s := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right ((nuM_lip w w').trans e3) hs
    calc |E - E'| ≤ |nuM w * s - nuM w' * s| * Real.exp (-(nu0 * s)) := h
      _ ≤ δ₃ * s * Real.exp (-(nu0 * s)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = δ₃ * (s * Real.exp (-(nu0 * s))) := by ring
      _ ≤ δ₃ * (2 / nu0 * F) := mul_le_mul_of_nonneg_left (s_exp hn) hδ₃0.le
      _ = _ := by ring
  have hm1 := hm.bdd w u
  have hm2 := hm.bdd w' u
  have hk2 := hk.bdd v w'
  have key : k v w * (E * m w u) - k v w' * (E' * m w' u) =
      (k v w - k v w') * (E * m w u) + k v w' * E * (m w u - m w' u) + k v w' * m w' u * (E - E') := by ring
  rw [key]
  have t1 : |(k v w - k v w') * (E * m w u)| ≤ ω₁ * (F * Cb) := by
    rw [abs_mul, abs_mul, abs_of_pos hE0]
    exact mul_le_mul e1 (mul_le_mul hEF hm1 (abs_nonneg _) hF0.le) (by positivity) hω₁0.le
  have t2 : |k v w' * E * (m w u - m w' u)| ≤ Cb * F * ω₁ := by
    rw [abs_mul, abs_mul, abs_of_pos hE0]
    exact mul_le_mul (mul_le_mul hk2 hEF hE0.le hC) e2 (abs_nonneg _) (by positivity)
  have t3 : |k v w' * m w' u * (E - E')| ≤ Cb * Cb * (δ₃ * (2 / nu0) * F) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hk2 hm2 (abs_nonneg _) hC) hdE (abs_nonneg _) (by positivity)
  have a1 : 4 * (ω₁ * Cb) ≤ ω := by
    rw [hω₁]
    have : 4 * (ω / (4 * (Cb + 1)) * Cb) = ω * (Cb / (Cb + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hω.le ((div_le_one (by positivity)).mpr (by linarith))
  have a2 : 2 * (Cb * Cb * (δ₃ * (2 / nu0))) ≤ ω := by
    rw [hδ₃]
    have : 2 * (Cb * Cb * (ω * nu0 / (4 * (Cb ^ 2 + 1)) * (2 / nu0))) = ω * (Cb ^ 2 / (Cb ^ 2 + 1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right hω.le ((div_le_one (by positivity)).mpr (by linarith))
  calc _ ≤ |(k v w - k v w') * (E * m w u)| + |k v w' * E * (m w u - m w' u)| + |k v w' * m w' u * (E - E')| := abs_add_three _ _ _
    _ ≤ ω₁ * (F * Cb) + Cb * F * ω₁ + Cb * Cb * (δ₃ * (2 / nu0) * F) := add_le_add (add_le_add t1 t2) t3
    _ ≤ ω * F := by nlinarith

section Diff

variable {B Cb A a : ℝ} {k m : Vec3 → Vec3 → ℝ} {G : STV → ℝ}

/-- The integrand of the average at the time `r`. -/
noncomputable def avI (k m : Vec3 → Vec3 → ℝ) (G : STV → ℝ) (t x : ℝ) (v : Vec3) (r : ℝ) (w : Vec3) : ℝ :=
  k v w * (Real.exp (-(nuM w * (t - r))) * opR m G (r, x - (t - r) * w 0, w))

lemma opR_bdd (hm : NK B Cb m) (hG : Measurable G) (hA : ∀ z, |G z| ≤ A) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z, |opR m G z| ≤ D := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA (0, 0, 0))
  have hC := hm.nonneg
  refine ⟨Cb * A * (∫⁻ v, bx B v).toReal, by positivity, fun z => ?_⟩
  have h1 : ENNReal.ofReal |opR m G z| ≤ ENNReal.ofReal (Cb * A * (∫⁻ v, bx B v).toReal) := by
    refine (opR_abs (hm.le le_rfl) G z).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (bx_int B).ne]
    unfold lft kop kBx aE
    rw [← lintegral_const_mul _ (bx_meas B)]
    refine lintegral_mono fun w => ?_
    refine (mul_le_mul' (mul_le_mul_right (mul_le_mul_left (bx_le B z.2.2) (bx B w)) (ENNReal.ofReal Cb))
      (ENNReal.ofReal_le_ofReal (hA (z.1, z.2.1, w)))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hC]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

lemma avI_meas (hk : NK B Cb k) (hm : NK B Cb m) (hG : Measurable G) (t x : ℝ) (v : Vec3) :
    Measurable fun q : Vec3 × ℝ => avI k m G t x v q.2 q.1 := by
  have h1 : Measurable fun q : Vec3 × ℝ => k v q.1 := (sec_meas hk.meas v).comp measurable_fst
  have h2 : Measurable fun q : Vec3 × ℝ => opR m G (q.2, x - (t - q.2) * q.1 0, q.1) := (opR_meas hm.meas hG).comp (by fun_prop)
  have hn := nuM_meas
  have h3 : Measurable fun q : Vec3 × ℝ => Real.exp (-(nuM q.1 * (t - q.2))) := by fun_prop
  exact h1.mul (h3.mul h2)

lemma avI_bdd (hk : NK B Cb k) {D : ℝ} (hD : 0 ≤ D) (h : ∀ z, |opR m G z| ≤ D) {t r : ℝ} (hr : r ≤ t) (x : ℝ) (v w : Vec3) :
    |avI k m G t x v r w| ≤ Cb * D := by
  unfold avI
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (hk.bdd v w) ?_ (by positivity) hk.nonneg
  calc _ ≤ 1 * D := mul_le_mul (Real.exp_le_one_iff.mpr (by have := nuM_pos w; nlinarith)) (h _) (abs_nonneg _) zero_le_one
    _ = D := one_mul D

lemma avI_int (hk : NK B Cb k) (hm : NK B Cb m) (hG : Measurable G) (hA : ∀ z, |G z| ≤ A) {t r : ℝ} (hr : r ≤ t) (x : ℝ) (v : Vec3) :
    Integrable (avI k m G t x v r) := by
  obtain ⟨D, hD, h⟩ := opR_bdd hm hG hA
  refine box_int (B := B) (C := Cb * D) ((avI_meas hk hm hG t x v).comp (by fun_prop : Measurable fun w : Vec3 => (w, r)))
    (fun w => avI_bdd hk hD h hr x v w) fun w hw => ?_
  unfold avI; rw [hk.supp v w (Or.inr hw), zero_mul]

lemma avI_int2 (hk : NK B Cb k) (hm : NK B Cb m) (hG : Measurable G) (hA : ∀ z, |G z| ≤ A) (t x : ℝ) (v : Vec3) :
    Integrable (Function.uncurry fun (w : Vec3) (r : ℝ) => avI k m G t x v r w) (volume.prod (volume.restrict (Ioc a t))) := by
  obtain ⟨D, hD, h⟩ := opR_bdd hm hG hA
  have hC := hk.nonneg
  refine ⟨(avI_meas hk hm hG t x v).aestronglyMeasurable, ?_⟩
  have hb : ∀ᵐ q : Vec3 × ℝ ∂(volume.prod (volume.restrict (Ioc a t))),
      ‖(Function.uncurry fun (w : Vec3) (r : ℝ) => avI k m G t x v r w) q‖ₑ ≤ ENNReal.ofReal (Cb * D) * bx B q.1 := by
    have hr : ∀ᵐ q : Vec3 × ℝ ∂(volume.prod (volume.restrict (Ioc a t))), q.2 ∈ Ioc a t :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hr] with q hq
    rw [Real.enorm_eq_ofReal_abs]
    change ENNReal.ofReal |avI k m G t x v q.2 q.1| ≤ _
    by_cases hw : ‖q.1‖ ≤ B
    · rw [bx_one hw, mul_one]; exact ENNReal.ofReal_le_ofReal (avI_bdd hk hD h hq.2 x v q.1)
    · unfold avI; rw [hk.supp v q.1 (Or.inr (not_le.mp hw)), zero_mul, abs_zero, ENNReal.ofReal_zero]; exact bot_le
  refine lt_of_le_of_lt (lintegral_mono_ae hb) ?_
  have hbm := bx_meas B
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ hbm]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (bx_int B)) ENNReal.ofReal_lt_top

/-- The average as an integral in time of integrals in the velocity. -/
lemma av_eq (hk : NK B Cb k) (hm : NK B Cb m) (hG : Measurable G) (hA : ∀ z, |G z| ≤ A) (t x : ℝ) (v : Vec3) :
    opR k (duh a (opR m G)) (t, x, v) = ∫ r in Ioc a t, ∫ w, avI k m G t x v r w := by
  rw [← integral_integral_swap (avI_int2 hk hm hG hA t x v)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  exact (integral_const_mul _ _).symm

/-- A bound at each time. -/
lemma av_abs (hk : NK B Cb k) (hm : NK B Cb m) {B' : ℝ} (hB : B ≤ B') {t r : ℝ} (hr : r ≤ t) (x : ℝ) (v : Vec3) :
    ENNReal.ofReal |∫ w, avI k m G t x v r w| ≤ ENNReal.ofReal (Cb * Cb) * EX B' (aE G) t x v r := by
  have hC := hk.nonneg
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  unfold EX
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [Real.enorm_eq_ofReal_abs]
  unfold avI
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul hC]
  have h1 : ENNReal.ofReal (Real.exp (-(nuM w * (t - r)))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]; exact Real.exp_le_one_iff.mpr (by have := nuM_pos w; nlinarith)
  have h2 := opR_abs (hm.le hB) G (r, x - (t - r) * w 0, w)
  have h3 : lft (kop fun v w => ENNReal.ofReal Cb * kBx B' v w) (aE G) (r, x - (t - r) * w 0, w) =
      ENNReal.ofReal Cb * lft (kop (kBx B')) (aE G) (r, x - (t - r) * w 0, w) := by
    unfold lft kop
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun u => by ring
  rw [h3] at h2
  calc _ ≤ (ENNReal.ofReal Cb * kBx B' v w) * (1 * (ENNReal.ofReal Cb * lft (kop (kBx B')) (aE G) (r, x - (t - r) * w 0, w))) :=
        mul_le_mul' (hk.le hB v w) (mul_le_mul' h1 h2)
    _ = _ := by ring

/-- The bound for a difference at times that are not too close: a shift in `x` is a shift of the velocity. -/
lemma av_diff (hk : NK B Cb k) (hm : NK B Cb m) (hG : Measurable G) (hA : ∀ z, |G z| ≤ A) {ω δ : ℝ} (hω : 0 < ω) (hδ1 : δ ≤ 1)
    (hdiff : ∀ (v w w' u : Vec3) (s : ℝ), 0 ≤ s → ‖w - w'‖ ≤ δ →
      |k v w * (Real.exp (-(nuM w * s)) * m w u) - k v w' * (Real.exp (-(nuM w' * s)) * m w' u)| ≤ ω * Real.exp (-(nu0 / 2 * s)))
    {t r y : ℝ} (hr : r < t) (hy : |y| ≤ δ * (t - r)) (x : ℝ) (v : Vec3) :
    ENNReal.ofReal |(∫ w, avI k m G t x v r w) - ∫ w, avI k m G t (x - y) v r w| ≤
      ENNReal.ofReal (ω * Real.exp (-(nu0 / 2 * (t - r)))) * EX (B + 1) (aE G) t x v r := by
  have hs : 0 < t - r := sub_pos.mpr hr
  set c := y / (t - r) with hc
  have hcδ : |c| ≤ δ := by rw [hc, abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hy
  set e : Vec3 := c • stdBasis 0 with he
  have he0 : e 0 = c := by rw [he]; simp [stdBasis]
  have hen : ‖e‖ ≤ δ := by rw [he, norm_smul, stdBasis_norm, mul_one, Real.norm_eq_abs]; exact hcδ
  have hshift : (∫ w, avI k m G t (x - y) v r w) = ∫ w, avI k m G t (x - y) v r (w - e) :=
    (integral_sub_right_eq_self (avI k m G t (x - y) v r) e).symm
  have hi2 : Integrable fun w => avI k m G t (x - y) v r (w - e) := (avI_int hk hm hG hA hr.le (x - y) v).comp_sub_right e
  rw [hshift, ← integral_sub (avI_int hk hm hG hA hr.le x v) hi2, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  unfold EX
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [Real.enorm_eq_ofReal_abs]
  -- both terms look at the same point `X`
  set X := x - (t - r) * w 0 with hX
  have hX' : x - y - (t - r) * (w - e) 0 = X := by
    have h1 : (w - e) 0 = w 0 - c := by rw [← he0]; rfl
    rw [h1, hX, hc]; field_simp; ring
  have hww : ‖w - (w - e)‖ ≤ δ := by rw [sub_sub_cancel]; exact hen
  have hint : ∀ w' : Vec3, Integrable fun u => k v w' * (Real.exp (-(nuM w' * (t - r))) * m w' u) * G (r, X, u) := fun w' => by
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA (0, 0, 0))
    have hC := hk.nonneg
    have hGm : Measurable fun u => G (r, X, u) := hG.comp (by fun_prop)
    have hmm := sec_meas hm.meas w'
    refine box_int (B := B) (C := Cb * (1 * Cb) * A) (by fun_prop) (fun u => ?_) fun u hu => ?_
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (mul_le_mul (hk.bdd _ _) (mul_le_mul ?_ (hm.bdd _ _) (abs_nonneg _) zero_le_one) (by positivity) hC) (hA _) (abs_nonneg _) (by positivity)
      exact Real.exp_le_one_iff.mpr (by have := nuM_pos w'; nlinarith)
    · rw [hm.supp w' u (Or.inr hu)]; ring
  have hexp : ∀ w' : Vec3, k v w' * (Real.exp (-(nuM w' * (t - r))) * opR m G (r, X, w')) =
      ∫ u, k v w' * (Real.exp (-(nuM w' * (t - r))) * m w' u) * G (r, X, u) := fun w' => by
    unfold opR
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  have hdif : avI k m G t x v r w - avI k m G t (x - y) v r (w - e) =
      ∫ u, (k v w * (Real.exp (-(nuM w * (t - r))) * m w u) - k v (w - e) * (Real.exp (-(nuM (w - e) * (t - r))) * m (w - e) u)) * G (r, X, u) := by
    unfold avI
    rw [hX', hexp w, hexp (w - e), ← integral_sub (hint w) (hint (w - e))]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hdif, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  unfold lft kop
  rw [← lintegral_const_mul' _ _ (by
      unfold kBx
      exact ENNReal.mul_ne_top ((bx_le _ _).trans_lt ENNReal.one_lt_top).ne ((bx_le _ _).trans_lt ENNReal.one_lt_top).ne),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  have hB1 : ∀ w' : Vec3, B + 1 < ‖w‖ → ‖w - w'‖ ≤ δ → B < ‖w'‖ := fun w' h1 h2 => by
    have := norm_sub_norm_le w w'
    linarith
  have hzero : ¬ (‖v‖ ≤ B + 1 ∧ ‖w‖ ≤ B + 1 ∧ ‖u‖ ≤ B + 1) →
      k v w * (Real.exp (-(nuM w * (t - r))) * m w u) - k v (w - e) * (Real.exp (-(nuM (w - e) * (t - r))) * m (w - e) u) = 0 := fun hn => by
    by_cases h1 : ‖v‖ ≤ B + 1
    · by_cases h2 : ‖w‖ ≤ B + 1
      · have h3 : B < ‖u‖ := by
          by_contra h3
          exact hn ⟨h1, h2, by linarith [not_lt.mp h3]⟩
        rw [hm.supp w u (Or.inr h3), hm.supp (w - e) u (Or.inr h3)]; ring
      · push Not at h2
        rw [hk.supp v w (Or.inr (by linarith)), hk.supp v (w - e) (Or.inr (hB1 _ h2 hww))]; ring
    · push Not at h1
      rw [hk.supp v w (Or.inl (by linarith)), hk.supp v (w - e) (Or.inl (by linarith))]; ring
  by_cases hall : ‖v‖ ≤ B + 1 ∧ ‖w‖ ≤ B + 1 ∧ ‖u‖ ≤ B + 1
  · unfold kBx aE
    rw [bx_one hall.1, bx_one hall.2.1, bx_one hall.2.2, one_mul, one_mul, one_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hdiff v w (w - e) u (t - r) hs.le hww)) _
  · rw [hzero hall, abs_zero, ENNReal.ofReal_zero, zero_mul]; exact bot_le

end Diff

end DiffusionWaves.SplitAux
