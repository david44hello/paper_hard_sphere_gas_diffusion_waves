-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxK

public import DiffusionWaves.Kinetic.EnergyAuxM

import Mathlib.Tactic

@[expose] public section

/-!
# Integration of the estimates in the time
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Two inequalities for functions of the time -/

lemma ii_sub {a T t₀ t₁ : ℝ} {F : ℝ → ℝ} (h : IntervalIntegrable F volume a T) (h0 : t₀ ∈ Icc a T) (h1 : t₁ ∈ Icc t₀ T) :
    IntervalIntegrable F volume t₀ t₁ := by
  refine h.mono_set ?_
  rw [uIcc_of_le h1.1, uIcc_of_le (h0.1.trans h0.2)]
  exact Icc_subset_Icc h0.1 h1.2

lemma ae_sub {a T t₀ t₁ : ℝ} {P : ℝ → Prop} (h : ∀ᵐ r ∂(volume.restrict (Ioc a T)), P r) (h0 : t₀ ∈ Icc a T) (h1 : t₁ ∈ Icc t₀ T) :
    ∀ᵐ r ∂(volume.restrict (Ioc t₀ t₁)), P r :=
  ae_mono (Measure.restrict_mono (Ioc_subset_Ioc h0.1 h1.2) le_rfl) h

lemma int_mono_ae {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) {F G : ℝ → ℝ} (iF : IntervalIntegrable F volume t₀ t₁) (iG : IntervalIntegrable G volume t₀ t₁)
    (hb : ∀ᵐ r ∂(volume.restrict (Ioc t₀ t₁)), F r ≤ G r) : ∫ r in t₀..t₁, F r ≤ ∫ r in t₀..t₁, G r := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp iF) ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp iG) hb

/-- The integrated inequality. -/
lemma ode_int {t₀ t₁ c : ℝ} (h : t₀ ≤ t₁) {E E' P Q : ℝ → ℝ} (iE : IntervalIntegrable E' volume t₀ t₁) (iP : IntervalIntegrable P volume t₀ t₁)
    (iQ : IntervalIntegrable Q volume t₀ t₁) (hE : E t₁ = E t₀ + ∫ r in t₀..t₁, E' r)
    (hb : ∀ᵐ r ∂(volume.restrict (Ioc t₀ t₁)), E' r ≤ -(c * P r) + Q r) : E t₁ + c * ∫ r in t₀..t₁, P r ≤ E t₀ + ∫ r in t₀..t₁, Q r := by
  have iN : IntervalIntegrable (fun r => -(c * P r)) volume t₀ t₁ := (iP.const_mul c).neg
  have h1 := int_mono_ae h iE (iN.add iQ) hb
  rw [intervalIntegral.integral_add iN iQ, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
  linarith

/-- The inequality with an exponential weight. -/
lemma ode_exp {a T c c₂ : ℝ} (haT : a ≤ T) {E E' P Q : ℝ → ℝ} (iE : IntervalIntegrable E' volume a T) (iP : IntervalIntegrable P volume a T)
    (iQ : IntervalIntegrable Q volume a T) (hE : ∀ t ∈ Icc a T, E t = E a + ∫ r in a..t, E' r)
    (hb : ∀ᵐ r ∂(volume.restrict (Ioc a T)), E' r ≤ -(c * P r) + Q r) (hc : ∀ᵐ r ∂(volume.restrict (Ioc a T)), c₂ * E r ≤ c / 2 * P r + Q r) :
    E T + c / 2 * ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * P r ≤
      Real.exp (-(c₂ * (T - a))) * E a + 2 * ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Q r := by
  have hexp : ∀ r, HasDerivAt (fun r => Real.exp (c₂ * (r - T))) (c₂ * Real.exp (c₂ * (r - T))) r := fun r => by
    have h1 : HasDerivAt (fun r => c₂ * (r - T)) c₂ r := by simpa using ((hasDerivAt_id r).sub_const T).const_mul c₂
    simpa [mul_comm] using h1.exp
  have iexp : ∀ x y, IntervalIntegrable (fun r => c₂ * Real.exp (c₂ * (r - T))) volume x y := fun x y =>
    (by fun_prop : Continuous fun r => c₂ * Real.exp (c₂ * (r - T))).intervalIntegrable _ _
  obtain ⟨i1, e1⟩ := prod_ftc haT (iexp a T) iE (U := fun r => Real.exp (c₂ * (r - T))) (fun r hr => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hexp r) (iexp a r)]; ring) hE
  have cexp : ContinuousOn (fun r => Real.exp (-(c₂ * (T - r)))) (uIcc a T) := (by fun_prop : Continuous fun r => Real.exp (-(c₂ * (T - r)))).continuousOn
  have jP : IntervalIntegrable (fun r => Real.exp (-(c₂ * (T - r))) * P r) volume a T := iP.continuousOn_mul cexp
  have jQ : IntervalIntegrable (fun r => Real.exp (-(c₂ * (T - r))) * Q r) volume a T := iQ.continuousOn_mul cexp
  have ee : ∀ r, Real.exp (c₂ * (r - T)) = Real.exp (-(c₂ * (T - r))) := fun r => by congr 1; ring
  have iN : IntervalIntegrable (fun r => -(c / 2 * (Real.exp (-(c₂ * (T - r))) * P r))) volume a T := (jP.const_mul (c / 2)).neg
  have iM : IntervalIntegrable (fun r => 2 * (Real.exp (-(c₂ * (T - r))) * Q r)) volume a T := jQ.const_mul 2
  have h2 : ∫ r in a..T, (c₂ * Real.exp (c₂ * (r - T)) * E r + Real.exp (c₂ * (r - T)) * E' r) ≤
      ∫ r in a..T, (-(c / 2 * (Real.exp (-(c₂ * (T - r))) * P r)) + 2 * (Real.exp (-(c₂ * (T - r))) * Q r)) := by
    refine int_mono_ae haT i1 (iN.add iM) ?_
    filter_upwards [hb, hc] with r h3 h4
    have h5 := Real.exp_pos (-(c₂ * (T - r)))
    rw [ee]
    have h6 := mul_le_mul_of_nonneg_left h3 h5.le
    have h7 := mul_le_mul_of_nonneg_left h4 h5.le
    linarith
  rw [intervalIntegral.integral_add iN iM, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at e1
  rw [ee] at e1
  linarith

lemma le_of_small {x y D : ℝ} (hD : 0 ≤ D) (h : ∀ δ : ℝ, 0 < δ → x ≤ y + δ * D) : x ≤ y := by
  by_contra hne
  push Not at hne
  have h1 := h ((x - y) / (2 * (D + 1))) (div_pos (by linarith) (by positivity))
  have h2 : (x - y) / (2 * (D + 1)) * D ≤ (x - y) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-! ### The norms in the statement as functions of the time -/

lemma NN_pr : ∃ C > (0 : ℝ), ∀ (k : ℕ) (u : ℝ → Vec3 → ℝ), Pm u → (∀ x, Pg k (u x)) → NN 1 u < ⊤ → NN 1 (pr u) ≤ ENNReal.ofReal C * NN 1 u := by
  obtain ⟨C₁, hC₁, h1⟩ := nn_Proj' 1
  obtain ⟨C₂, hC₂, h2⟩ := NN_split
  refine ⟨2 + 2 * C₁ * C₂, by positivity, fun k u hu hg hf => ?_⟩
  have f0 : NN 0 u < ⊤ := (NN_mono (by norm_num) u).trans_lt hf
  have hm := m5_int hu f0
  have hF := (h2 k u hu hg hf).2.2
  have hP : NN 1 (fun x => Proj (u x)) ≤ ENNReal.ofReal (C₁ * F5 u) := by
    unfold NN F5
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hm.const_mul C₁) (Eventually.of_forall fun x => mul_nonneg hC₁.le (m5'_nonneg _))]
    refine lintegral_mono fun x => ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (pg_nn_proj (hg x) 1).ne (mul_nonneg hC₁.le (m5'_nonneg _))).mpr (h1 k (u x) (hg x))
  have hX : nX u ≤ nD u := nX_le hf
  have e : pr u = fun x v => u x v + (-1) * Proj (u x) v := by funext x v; unfold pr; ring
  have h3 := NN_add hu ((pm_Proj hu).smul (-1)) 1
  rw [NN_smul] at h3
  rw [e]
  refine h3.trans ?_
  have h4 : ENNReal.ofReal ((-1) ^ 2) * NN 1 (fun x => Proj (u x)) ≤ ENNReal.ofReal (C₁ * C₂ * nD u) := by
    norm_num
    refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ C₁ * (C₂ * nX u) := by gcongr; exact hF
      _ ≤ C₁ * (C₂ * nD u) := by gcongr
      _ = _ := by ring
  have h5 : NN 1 u = ENNReal.ofReal (nD u) := (ENNReal.ofReal_toReal hf.ne).symm
  have hD := nD_nonneg u
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  calc _ ≤ 2 * NN 1 u + 2 * ENNReal.ofReal (C₁ * C₂ * nD u) := by gcongr
    _ = ENNReal.ofReal ((2 + 2 * C₁ * C₂) * nD u) := by
      rw [h5, two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), h5]

lemma jm_pr {u : ℝ → ℝ → Vec3 → ℝ} (h : Jm u) : Jm fun r => pr (u r) := jm_sub h (jm_Proj h)

lemma tn_pr {a T : ℝ} {k : ℕ} {u : ℝ → ℝ → Vec3 → ℝ} (h : TN a T 1 u) (hg : ∀ r x, Pg k (u r x)) : TN a T 1 fun r => pr (u r) := by
  obtain ⟨C, hC, hc⟩ := NN_pr
  refine ⟨jm_pr h.1, ?_⟩
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc a T)), NN 1 (u r) < ⊤ := ae_lt_top (jm_NN h.1 1) h.2.ne
  refine (lintegral_mono_ae (g := fun r => ENNReal.ofReal C * NN 1 (u r)) ?_).trans_lt ?_
  · filter_upwards [hae] with r hr
    exact hc k (u r) (pm_of_jm h.1 r) (hg r) hr
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

lemma psq1_nonneg (u : ℝ → Vec3 → ℝ) : 0 ≤ psq 1 u :=
  integral_nonneg fun z => mul_nonneg (pow_nonneg (LinInv.nu_pos z.2).le 1) (sq_nonneg _)

lemma psq1_ii {a T : ℝ} (haT : a ≤ T) {u : ℝ → ℝ → Vec3 → ℝ} (h : TN a T 1 u) : IntervalIntegrable (fun r => psq 1 (u r)) volume a T := by
  obtain ⟨c, hc, C, hC, hb⟩ := psq1
  have hm : Measurable fun r => psq 1 (u r) := by
    have h1 : Measurable fun q : ℝ × Phase => nuM q.2.2 ^ 1 * u q.1 q.2.1 q.2.2 ^ 2 :=
      ((nuM_meas.comp (measurable_snd.comp measurable_snd)).pow_const 1).mul (Measurable.pow_const h.1 2)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hi := (tn_int h haT).const_mul C
  rw [intervalIntegrable_iff, uIoc_of_le haT] at hi ⊢
  refine hi.mono' hm.aestronglyMeasurable ?_
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc a T)), NN 1 (u r) < ⊤ := ae_lt_top (jm_NN h.1 1) h.2.ne
  filter_upwards [hae] with r hr
  rw [Real.norm_of_nonneg (psq1_nonneg _)]
  exact (hb (u r) (pm_of_jm h.1 r) hr).2

/-! ### The estimates at a fixed time with an arbitrary bound for the smooth part -/

theorem snapE' (H : CitedInputs) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ ε > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ A₀ > (0 : ℝ), A₀ ≤ 1 ∧
    (∀ u w : ℝ → Vec3 → ℝ, Pm u → Pm w → NN 0 u < ⊤ → NN 0 w < ⊤ →
      ε₁ * |∫ y : Phase, SX ε u y.1 y.2 * w y.1 y.2| ≤ 1 / 4 * (nX u + nX w)) ∧
    ∀ (S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A₀ ^ 2)) →
      (2 * (∫ y : Phase, z 1 y.1 y.2 * Tz z σ 1 y.1 y.2) + ε₁ * KT ε z σ 0 ≤
        -(c * nD (z 1)) + C * ((∫ x, ∑ i, ml (ee (z 0 x)) i ^ 2) + S)) ∧
      (∀ m : ℝ, 0 ≤ m → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal m) →
        (∀ j, 1 ≤ j → j ≤ 2 →
          2 * (∫ y : Phase, z j y.1 y.2 * Tz z σ j y.1 y.2) + 2 * (∫ y : Phase, z (j + 1) y.1 y.2 * Tz z σ (j + 1) y.1 y.2) + ε₁ * KT ε z σ j ≤
            -(c * (nR (z j) + nD (z (j + 1)))) + C * (m * nD (z j) + S)) ∧
        2 * (∫ y : Phase, Tz z σ 0 y.1 y.2 * Uz z σ σ' y.1 y.2) ≤
          -(c * nR (Tz z σ 0)) + C * (m * nX (z 1) + S + Real.sqrt (nX (z 1)) * Real.sqrt S)) ∧
      nD (Tz z σ 0) ≤ 2 * nR (Tz z σ 0) + C * (nX (z 1) + S) := by
  obtain ⟨ε, hε, ε₁, hε₁, c, hc, C, hC, A₀, hA₀, hA1, hK, h⟩ := snapE H hC₀
  refine ⟨ε, hε, ε₁, hε₁, c, hc, C, hC, A₀, hA₀, hA1, fun u w mu mw fu fw => ?_, fun S z σ σ' Y hz => ?_⟩
  · have h1 := hK u w mu mw fu fw
    have h2 := sqrt_mul_le (nX_nonneg u) (nX_nonneg w)
    linarith
  obtain ⟨k1, k2, k3, k4⟩ := h S z σ σ' Y hz
  refine ⟨k1, fun m hm hzm => ?_, k4⟩
  have pick : ∀ δ : ℝ, 0 < δ → ∃ A > (0 : ℝ), A ≤ A₀ ∧ A ^ 2 ≤ m + δ ∧ ∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2) := by
    intro δ hδ
    have hmd : 0 < m + δ := by linarith
    refine ⟨min A₀ (Real.sqrt (m + δ)), by positivity, min_le_left _ _, ?_, fun x => ?_⟩
    · calc _ ≤ Real.sqrt (m + δ) ^ 2 := pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
        _ = _ := Real.sq_sqrt hmd.le
    · rcases min_choice A₀ (Real.sqrt (m + δ)) with h1 | h1
      · rw [h1]; exact hz x
      · rw [h1, Real.sq_sqrt hmd.le]
        exact (hzm x).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have C0 : 0 ≤ C := by linarith
  constructor
  · intro j h1 h2
    have D0 := nD_nonneg (z j)
    refine le_of_small (D := C * nD (z j)) (by positivity) fun δ hδ => ?_
    obtain ⟨A, hA, hAA, hA2, hzA⟩ := pick δ hδ
    refine (k2 A hA hAA hzA j h1 h2).trans ?_
    have : C * (A ^ 2 * nD (z j)) ≤ C * ((m + δ) * nD (z j)) := by gcongr
    linarith
  · have D0 := nX_nonneg (z 1)
    refine le_of_small (D := C * nX (z 1)) (by positivity) fun δ hδ => ?_
    obtain ⟨A, hA, hAA, hA2, hzA⟩ := pick δ hδ
    refine (k3 A hA hAA hzA).trans ?_
    have : C * (A ^ 2 * nX (z 1)) ≤ C * ((m + δ) * nX (z 1)) := by gcongr
    linarith

end DiffusionWaves.FB.EN
