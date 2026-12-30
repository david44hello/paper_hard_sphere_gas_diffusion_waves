-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxE

public import DiffusionWaves.Kinetic.GasLateAuxD

public import DiffusionWaves.Kinetic.FluidBoundsAuxX

import Mathlib.Tactic

@[expose] public section

/-!
# Means as integrals and weights that depend on the time

The mean over a square is the integral for a probability measure. A weight of fourth order is cut off at a velocity that grows with the time.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The probability measure of a mean -/

/-- The measure of the mean at `(t, x)`. -/
noncomputable def km (t x : ℝ) : Measure (ℝ × ℝ) := volume.withDensity fun w => ENNReal.ofReal (chi (t - w.1) * chi (x - w.2))

lemma km_dens (t x : ℝ) : Measurable fun w : ℝ × ℝ => ENNReal.ofReal (chi (t - w.1) * chi (x - w.2)) := (ker_meas ts_chi ts_chi t x).ennreal_ofReal

instance km_prob (t x : ℝ) : IsProbabilityMeasure (km t x) :=
  ⟨by unfold km; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact ker_one t x⟩

lemma km_le : ∃ A ≥ (1 : ℝ), ∀ (P : ℝ → ℝ → ℝ≥0∞), Measurable (Function.uncurry P) → ∀ t x,
    (∫⁻ w, P w.1 w.2 ∂km t x) ≤ ENNReal.ofReal A * bx P t x := by
  obtain ⟨A, hA, hk⟩ := ker_box ts_chi ts_chi
  refine ⟨A + 1, by linarith, fun P hP t x => ?_⟩
  unfold km
  have hP' : Measurable fun w : ℝ × ℝ => P w.1 w.2 := hP
  rw [lintegral_withDensity_eq_lintegral_mul _ (km_dens t x) hP']
  exact (ker_lint hk hP t x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

lemma km_int {C : ℝ} {Q : ℝ → ℝ → ℝ} (h : Av C Q) (t x : ℝ) : ∫ w, Q w.1 w.2 ∂km t x = Mol chi chi Q t x := by
  unfold km
  rw [integral_withDensity_eq_integral_toReal_smul (km_dens t x) (Eventually.of_forall fun w => ENNReal.ofReal_lt_top), mol_prod ts_chi ts_chi h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (chi_nonneg _) (chi_nonneg _))]

lemma km_ae {t x : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᵐ w : ℝ × ℝ, w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x → P w) : ∀ᵐ w ∂km t x, P w := by
  unfold km
  rw [ae_withDensity_iff (km_dens t x)]
  filter_upwards [h] with w hw h0
  refine hw ?_
  by_contra hc
  refine h0 ?_
  have : chi (t - w.1) = 0 ∨ chi (x - w.2) = 0 := by
    by_contra hd
    push Not at hd
    have a1 : t - w.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by by_contra h1; exact hd.1 (ts_chi.supp _ h1)
    have a2 : x - w.2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by by_contra h1; exact hd.2 (ts_chi.supp _ h1)
    exact hc ⟨⟨by linarith [a1.2], by linarith [a1.1]⟩, ⟨by linarith [a2.2], by linarith [a2.1]⟩⟩
  rcases this with h1 | h1 <;> rw [h1] <;> simp

lemma km_ae' {t x : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ r ∈ Icc (t - 1) t, ∀ y, P (r, y)) : ∀ᵐ w ∂km t x, P w :=
  km_ae (Eventually.of_forall fun w hw => h w.1 hw.1 w.2)

/-! ### Weights -/

/-- A weight that may depend on the time. -/
structure Wv (Ψ : ℝ → Vec3 → ℝ) (K : ℝ) : Prop where
  meas : Measurable (Function.uncurry Ψ)
  nonneg : 0 ≤ K
  bd : ∀ t v, |Ψ t v| ≤ K * (1 + |t|) * ang v ^ 3
  pg : ∀ t v, |Ψ t v| ≤ K * ang v ^ 4

lemma Wv.m {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (h : Wv Ψ K) (t : ℝ) : Measurable (Ψ t) := h.meas.comp measurable_prodMk_left

lemma Wv.p {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (h : Wv Ψ K) (t : ℝ) : Pg 4 (Ψ t) := ⟨h.m t, K, h.pg t⟩

/-- A weight of third order. -/
lemma wv_const {χ : Vec3 → ℝ} (h : Pg 3 χ) : ∃ K, Wv (fun _ => χ) K := by
  obtain ⟨hm, K, hb⟩ := h
  refine ⟨|K|, hm.comp measurable_snd, abs_nonneg _, fun t v => ?_, fun t v => ?_⟩
  · have h1 := ang_pos v
    calc _ ≤ K * ang v ^ 3 := hb v
      _ ≤ |K| * 1 * ang v ^ 3 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ _ := by gcongr; linarith [abs_nonneg t]
  · have h1 := one_le_ang v
    have h0 := ang_pos v
    calc _ ≤ K * ang v ^ 3 := hb v
      _ ≤ |K| * ang v ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ _ := by gcongr <;> norm_num

open Classical in
/-- The weight `v₁ χ` with a cut-off at `⟨v⟩ = 1 + |t|`. -/
noncomputable def cu (χ : Vec3 → ℝ) (t : ℝ) (v : Vec3) : ℝ := if ang v ≤ 1 + |t| then v 0 * χ v else 0

lemma cu_wv {χ : Vec3 → ℝ} (h : Pg 3 χ) : ∃ K, Wv (cu χ) K := by
  obtain ⟨hm, K, hb⟩ := h
  have hb' : ∀ v, |χ v| ≤ |K| * ang v ^ 3 := fun v => (hb v).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by have := ang_pos v; positivity))
  refine ⟨|K|, ?_, abs_nonneg _, fun t v => ?_, fun t v => ?_⟩
  · have hs : MeasurableSet {q : ℝ × Vec3 | ang q.2 ≤ 1 + |q.1|} :=
      measurableSet_le (FB.measurable_ang.comp measurable_snd) (by fun_prop)
    exact Measurable.ite hs (((LinInv.measurable_coord 0).comp measurable_snd).mul (hm.comp measurable_snd)) measurable_const
  · have h0 := ang_pos v
    unfold cu
    split_ifs with h1
    · rw [abs_mul]
      calc _ ≤ ang v * (|K| * ang v ^ 3) := mul_le_mul (co_le v 0) (hb' v) (abs_nonneg _) h0.le
        _ ≤ (1 + |t|) * (|K| * ang v ^ 3) := by gcongr
        _ = _ := by ring
    · rw [abs_zero]; positivity
  · have h0 := ang_pos v
    unfold cu
    split_ifs with h1
    · rw [abs_mul]
      calc _ ≤ ang v * (|K| * ang v ^ 3) := mul_le_mul (co_le v 0) (hb' v) (abs_nonneg _) h0.le
        _ = _ := by ring
    · rw [abs_zero]; positivity

/-- The part of the weight that is cut off is small for late times. -/
lemma cu_tail {χ : Vec3 → ℝ} (h : Pg 3 χ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (t : ℝ) (k : Vec3 → ℝ), Measurable k →
    ENNReal.ofReal (mw (fun v => v 0 * χ v - cu χ t v) k ^ 2) ≤ C * ENNReal.ofReal ((1 + |t|)⁻¹ ^ 4) * nn 0 k := by
  obtain ⟨hm, K, hb⟩ := h
  have pa : Pg 6 fun v => |K| * ang v ^ 6 := ⟨(FB.measurable_ang.pow_const 6).const_mul _, |K|, fun v => by
    rw [abs_of_nonneg (by have := ang_pos v; positivity)]⟩
  refine ⟨nn 0 (fun v => sM v * (|K| * ang v ^ 6)), (pa.nn 0).ne, fun t k hk => ?_⟩
  obtain ⟨Kc, hKc⟩ := cu_wv ⟨hm, K, hb⟩
  have mΨ : Measurable fun v => v 0 * χ v - cu χ t v := ((LinInv.measurable_coord 0).mul hm).sub (hKc.m t)
  have h1 := csL (φ := fun v => sM v * (v 0 * χ v - cu χ t v)) (measurable_sM.mul mΨ) hk
  simp only [mul_assoc] at h1
  unfold mw
  refine h1.trans (mul_le_mul_left ?_ _)
  set τ := 1 + |t| with hτ
  have hτ0 : 0 < τ := by positivity
  have h2 : nn 0 (fun v => sM v * (v 0 * χ v - cu χ t v)) ≤ nn 0 fun v => τ⁻¹ ^ 2 * (sM v * (|K| * ang v ^ 6)) := by
    refine nn_le fun v => ?_
    have h0 := ang_pos v
    have hs := sM_pos v
    have e : 0 ≤ τ⁻¹ ^ 2 * (sM v * (|K| * ang v ^ 6)) := by positivity
    rw [abs_of_nonneg e, abs_mul, abs_of_pos hs]
    unfold cu
    split_ifs with h3
    · rw [sub_self, abs_zero, mul_zero]; exact e
    · push Not at h3
      rw [sub_zero, abs_mul]
      have h4 : 1 ≤ τ⁻¹ * ang v := by rw [← div_eq_inv_mul, le_div_iff₀ hτ0, one_mul]; exact h3.le
      have h5 : 1 ≤ (τ⁻¹ * ang v) ^ 2 := one_le_pow₀ h4
      have h6 : |v 0| * |χ v| ≤ ang v * (|K| * ang v ^ 3) :=
        mul_le_mul (co_le v 0) ((hb v).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))) (abs_nonneg _) h0.le
      calc _ ≤ sM v * (ang v * (|K| * ang v ^ 3)) * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h6 hs.le
        _ ≤ sM v * (ang v * (|K| * ang v ^ 3)) * (τ⁻¹ * ang v) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
  refine h2.trans (le_of_eq ?_)
  rw [nn_smul, mul_comm]
  congr 2
  ring

/-! ### The moments with such a weight -/

/-- The moment of the deviation. -/
noncomputable def qT (a b : ℝ) (f : ℝ → Phase → ℝ) (Ψ : ℝ → Vec3 → ℝ) (t x : ℝ) : ℝ := ∫ v, DD a b f t (x, v) * Ψ t v

/-- The moment of the rough part. -/
noncomputable def dT (a T : ℝ) (d₁ : ℝ → Phase → ℝ) (Ψ : ℝ → Vec3 → ℝ) (t x : ℝ) : ℝ := ∫ v, dc a T d₁ t (x, v) * Ψ t v

section Gas

variable {p : ℝ} {Ψ : ℝ → Vec3 → ℝ} {K : ℝ}

lemma pair_meas {A : ℝ → Phase → ℝ} (hA : Measurable (Function.uncurry A)) (hΨ : Measurable (Function.uncurry Ψ)) :
    Measurable (Function.uncurry fun t x => ∫ v, A t (x, v) * Ψ t v) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => A q.1.1 (q.1.2, q.2) * Ψ q.1.1 q.2 :=
    (hA.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))).mul
      (hΨ.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, q.2)))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma qT_av (h : Wv Ψ K) {ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hG : Gs p ε a b f f₀) : ∃ C, Av C (qT a b f Ψ) := by
  have hm := pair_meas (DD_meas (a := a) (b := b) hG.sol.meas) h.meas
  have hp := hG.hp
  have ha := hG.ha
  have hb : 0 < b := by linarith [hG.hab]
  have hI : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hε := hG.hε
  have hK := h.nonneg
  refine ⟨K * (1 + b) * (ε * ∫ v : Vec3, ang v ^ (-(p - 3))), hm, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)).mpr (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ico a b
  · filter_upwards [DD_pbd hG.sol.meas (hG.DD_bd t)] with x hx
    refine (hx.abs_integral_mul_le (k := 3) (Φ := K * (1 + |t|)) (P := Ψ t) (by linarith) fun v => by rw [rp3]; exact h.bd t v).trans ?_
    have h1 := hx.wInt_le (k := 3) (by linarith)
    have h2 : |t| ≤ b := by rw [abs_of_nonneg (ha.trans ht.1)]; exact ht.2.le
    have h3 : 0 ≤ wInt 3 fun v => DD a b f t (x, v) := integral_nonneg fun v => by have := ang_pos v; positivity
    gcongr
  · refine Eventually.of_forall fun x => ?_
    have e : qT a b f Ψ t x = 0 := by
      unfold qT DD
      simp only [indicator_of_notMem ht, zero_mul, integral_zero]
    change |qT a b f Ψ t x| ≤ _
    rw [e, abs_zero]
    positivity

lemma wq_ang (hp : 6 < p) : Wq p fun v => ang v ^ 3 :=
  ⟨FB.measurable_ang.pow_const 3, 1, 3, by norm_num, by norm_num, by norm_num, by linarith, fun v => by
    rw [one_mul, rp3, abs_of_pos (pow_pos (ang_pos v) 3)]⟩

/-- The moments of the rough part. -/
lemma dT_sq (hp : 6 < p) (h : Wv Ψ K) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a T : ℝ) (d₁ : ℝ → Phase → ℝ), Measurable (Function.uncurry d₁) →
    ∀ t x, ENNReal.ofReal (dT a T d₁ Ψ t x ^ 2) ≤ C * ENNReal.ofReal ((1 + |t|) ^ 2) * pR p a T d₁ t x := by
  obtain ⟨C, hC, hd⟩ := dw_sq (wq_ang hp)
  obtain ⟨Cx, hCx, hdx⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a T : ℝ) (d₁ : ℝ → Phase → ℝ), Measurable (Function.uncurry d₁) →
      ∀ t x, (∫⁻ v, ‖dc a T d₁ t (x, v) * ang v ^ 3‖ₑ) ^ 2 ≤ C * pR p a T d₁ t x := by
    have hI := integrable_ang_rpow_neg (α := p - 3) (by linarith)
    refine ⟨∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))), ?_, fun a T d₁ hd t x => ?_⟩
    · rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
      exact ENNReal.ofReal_ne_top
    have hm : Measurable fun v => dc a T d₁ t (x, v) := (dc_jm hd a T).comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))
    have ha := FB.measurable_ang
    have h1 := cs_weight (μ := (volume : Measure Vec3)) (a := fun v => ang v ^ (-(p - 3))) (u := fun v => ang v ^ p * dc a T d₁ t (x, v))
      (by fun_prop) (by fun_prop) fun v => by have := ang_pos v; positivity
    refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_right (le_of_eq ?_) _))
    · congr 1
      refine lintegral_congr fun v => ?_
      congr 1
      have h0 := ang_pos v
      have e : ang v ^ (-(p - 3)) * ang v ^ p = ang v ^ 3 := by
        rw [← Real.rpow_add h0, ← rp3]; congr 1; ring
      rw [← e]; ring
    · refine lintegral_congr fun v => ?_
      congr 1
      have h0 := ang_pos v
      have e : ang v ^ (-(p - 3)) * (ang v ^ p) ^ 2 = ang v ^ (p + 3) := by
        rw [← Real.rpow_natCast (ang v ^ p), ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; congr 1; push_cast; ring
      rw [← e]; ring
  refine ⟨ENNReal.ofReal (K ^ 2) * Cx, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCx, fun a T d₁ hm t x => ?_⟩
  have hK := h.nonneg
  unfold dT
  rw [ofReal_sq_abs]
  have h1 : (∫⁻ v, ‖dc a T d₁ t (x, v) * Ψ t v‖ₑ) ≤ ENNReal.ofReal (K * (1 + |t|)) * ∫⁻ v, ‖dc a T d₁ t (x, v) * ang v ^ 3‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [eNorm_mul, eNorm_mul, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [Real.eNorm_eq_ofReal (pow_pos (ang_pos v) 3).le, ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h.bd t v)
  calc _ ≤ (ENNReal.ofReal (K * (1 + |t|)) * ∫⁻ v, ‖dc a T d₁ t (x, v) * ang v ^ 3‖ₑ) ^ 2 :=
        pow_le_pow_left ((eNorm_integral_le_lintegral_eNorm _).trans h1) 2
    _ ≤ ENNReal.ofReal (K * (1 + |t|)) ^ 2 * (Cx * pR p a T d₁ t x) := by rw [mul_pow]; exact mul_le_mul_right (hdx a T d₁ hm t x) _
    _ = _ := by
        rw [ENNReal.ofReal_mul hK, mul_pow, ENNReal.ofReal_pow hK, ENNReal.ofReal_pow (by positivity)]; ring

end Gas

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (hΨ : Wv Ψ K)

include hS hT hΨ

lemma mT_jm (j : ℕ) : Measurable (Function.uncurry fun t x => mw (Ψ t) (Dg a T g j t x)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => sM q.2 * (Ψ q.1.1 q.2 * Dg a T g j q.1.1 q.1.2 q.2) :=
    (measurable_sM.comp measurable_snd).mul ((hΨ.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, q.2))).mul (Dg_jm hS hT j).pair)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma mT_av (j : ℕ) : ∃ M, Av M fun t x => mw (Ψ t) (Dg a T g j t x) := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT j
  have hK := hΨ.nonneg
  refine ⟨K * B * ∫ v, ang v ^ 4 * sM v, mT_jm hS hT hΨ j, Eventually.of_forall fun q => ?_⟩
  have hB0 := (hB q.1 q.2).nonneg
  unfold mw
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((sM_int 4).const_mul _) (Eventually.of_forall fun v => ?_)
  have h1 := sM_pos v
  have h3 := ang_pos v
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
  calc _ ≤ sM v * (K * ang v ^ 4 * B) := by gcongr; exacts [hΨ.pg _ v, (hB q.1 q.2).le v]
    _ = _ := by ring

/-- The derivative in `x` of a mean. -/
lemma mT_x (t x : ℝ) : Mol chi (deriv chi) (fun t x => mw (Ψ t) (Dg a T g 0 t x)) t x = Mol chi chi (fun t x => mw (Ψ t) (Dg a T g 1 t x)) t x := by
  obtain ⟨C1, a1⟩ := mT_av hS hT hΨ 0
  obtain ⟨C2, a2⟩ := mT_av hS hT hΨ 1
  exact mol_parts ts_chi ts_chi a1 a2 (fun t x => mwD_deriv hS hT (hΨ.p t) 0 t x)
    (fun t => continuous_iff_continuousAt.mpr fun x => (mwD_deriv hS hT (hΨ.p t) 1 t x).continuousAt) t x

variable (hG : Gs p ε a b f f₀)

include hG

/-- The moments of the deviation are the sums of the moments of the two parts. -/
lemma qT_split {t : ℝ} (ht : t ∈ Icc a T) : ∀ᵐ x : ℝ, qT a b f Ψ t x = dT a T d₁ Ψ t x + mw (Ψ t) (Dg a T g 0 t x) := by
  have htb : t ∈ Ico a b := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have h1 := hS.decomp t htb
  rw [Measure.volume_eq_prod] at h1
  obtain ⟨B, hB⟩ := Dg_dc hS hT 0
  have hp := hG.hp
  filter_upwards [Measure.ae_ae_of_ae_prod h1, DD_pbd hG.sol.meas (hG.DD_bd t)] with x hx hD
  have i1 : Integrable fun v => DD a b f t (x, v) * Ψ t v :=
    hD.integrable_mul (k := 3) (Φ := K * (1 + |t|)) (P := Ψ t) (by linarith) (hΨ.m t) fun v => by rw [rp3]; exact hΨ.bd t v
  have i2 := ((hΨ.p t).mul (hB t x).pg).int
  have e : (fun v => dc a T d₁ t (x, v) * Ψ t v) =ᵐ[volume] fun v => DD a b f t (x, v) * Ψ t v - sM v * (Ψ t v * Dg a T g 0 t x v) := by
    filter_upwards [hx] with v hv
    have e1 : DD a b f t (x, v) = f t (x, v) - eqGas 1 0 1 (x, v) := by unfold DD; rw [indicator_of_mem htb]; rfl
    have e2 : dc a T d₁ t (x, v) = d₁ t (x, v) := by unfold dc; rw [indicator_of_mem ht]
    rw [e1, e2, hv, Dg_mem ht]
    simp only [Function.iterate_zero, id]
    ring
  unfold dT qT mw
  rw [integral_congr_ae e, integral_sub i1 i2]
  ring

lemma dT_av : ∃ C', Av C' (dT a T d₁ Ψ) := by
  obtain ⟨Cg, hCg⟩ := mT_av hS hT hΨ 0
  obtain ⟨Cq, hCq⟩ := qT_av hΨ hG
  have hm := pair_meas (dc_jm hS.meas_d₁ a T) hΨ.meas
  have hC0 : 0 ≤ Cg := by
    obtain ⟨q, hq⟩ := hCg.bd.exists
    exact (abs_nonneg _).trans hq
  have hq0 : 0 ≤ Cq := by
    obtain ⟨q, hq⟩ := hCq.bd.exists
    exact (abs_nonneg _).trans hq
  refine ⟨Cq + Cg, hm, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)).mpr ?_
  have h1 := hCg.bd
  have h2 := hCq.bd
  rw [Measure.volume_eq_prod] at h1 h2
  filter_upwards [Measure.ae_ae_of_ae_prod h1, Measure.ae_ae_of_ae_prod h2] with t ht' ht''
  by_cases ht : t ∈ Icc a T
  · filter_upwards [qT_split hS hT hΨ hG ht, ht', ht''] with x h2 h3 h4
    have e : dT a T d₁ Ψ t x = qT a b f Ψ t x - mw (Ψ t) (Dg a T g 0 t x) := by rw [h2]; ring
    change |dT a T d₁ Ψ t x| ≤ _
    rw [e]
    exact (abs_sub _ _).trans (add_le_add h4 h3)
  · refine Eventually.of_forall fun x => ?_
    have e : dT a T d₁ Ψ t x = 0 := by
      unfold dT dc
      simp only [indicator_of_notMem ht, zero_mul, integral_zero]
    change |dT a T d₁ Ψ t x| ≤ _
    rw [e, abs_zero]
    positivity

/-- A mean of the moments of the deviation. -/
lemma mol_qT {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {t : ℝ} (ht : t ∈ Icc (a + 1) T) (x : ℝ) :
    Mol α β (qT a b f Ψ) t x = Mol α β (dT a T d₁ Ψ) t x + Mol α β (fun t x => mw (Ψ t) (Dg a T g 0 t x)) t x := by
  obtain ⟨Cd, avd⟩ := dT_av hS hT hΨ hG
  obtain ⟨Cg, avg⟩ := mT_av hS hT hΨ 0
  obtain ⟨Cq, avq⟩ := qT_av hΨ hG
  have hsum : Av (Cd + Cg) fun t x => dT a T d₁ Ψ t x + mw (Ψ t) (Dg a T g 0 t x) := by
    refine ⟨avd.meas.add avg.meas, ?_⟩
    filter_upwards [avd.bd, avg.bd] with q h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [mol_congr hα hβ avq hsum (fun r hr => qT_split hS hT hΨ hG ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩) x,
    mol_lin hα hβ hsum avd avg 1 1 (Eventually.of_forall fun r => by ring), one_mul, one_mul]

end Kin

/-- The rough part of a mean. -/
lemma rough_mol {p : ℝ} (hp : 6 < p) {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (hΨ : Wv Ψ K) {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ →
      Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ t ≥ (1 : ℝ), ∀ x,
        ENNReal.ofReal (Mol α β (dT a T d₁ Ψ) t x ^ 2) ≤ M * (ENNReal.ofReal (t ^ 2) * bx (pR p a T d₁) t x) := by
  obtain ⟨A, hA, h1⟩ := mol_sq hα hβ
  obtain ⟨C, hC, h2⟩ := dT_sq hp hΨ
  refine ⟨ENNReal.ofReal A * (C * 4), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC (by norm_num)),
    fun {γ C' ε a b T f f₀ d₁ g s} hG hS hT t ht x => ?_⟩
  obtain ⟨C'', av⟩ := dT_av hS hT hΨ hG
  refine (h1 C'' _ av t x).trans ?_
  have h3 : bx (fun r q => ENNReal.ofReal (dT a T d₁ Ψ r q ^ 2)) t x ≤ bx (fun r q => (C * ENNReal.ofReal (4 * t ^ 2)) * pR p a T d₁ r q) t x := by
    refine bx_mono fun r hr q => (h2 a T d₁ hS.meas_d₁ r q).trans ?_
    refine mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
    have ht' : (1 : ℝ) ≤ t := ht
    have h4 : 0 ≤ r := by linarith [hr.1]
    rw [abs_of_nonneg h4]
    have h5 : 1 + r ≤ 2 * t := by linarith [hr.2]
    calc (1 + r) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      _ = _ := by ring
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [bx_const_mul (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top), ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by norm_num]
  ring

/-- The means of a moment of a derivative of the smooth part. -/
lemma mol_mw_sq {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (hΨ : Wv Ψ K) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ (j : ℕ) t x,
        ENNReal.ofReal (Mol chi chi (fun t x => mw (Ψ t) (Dg a T g j t x)) t x ^ 2) ≤ M * bx (fun r q => nn 0 (Dg a T g j r q)) t x := by
  obtain ⟨A, hA, h1⟩ := mol_sq ts_chi ts_chi
  have pa : Pg 4 fun v => K * ang v ^ 4 := ⟨(FB.measurable_ang.pow_const 4).const_mul _, K, fun v => by
    rw [abs_of_nonneg (mul_nonneg hΨ.nonneg (by have := ang_pos v; positivity))]⟩
  have hf := (pa.nn 0).ne
  refine ⟨ENNReal.ofReal A * nn 0 (fun v => sM v * (K * ang v ^ 4)), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,
    fun {p γ C ε a b T f d₁ g s} hS hT j t x => ?_⟩
  obtain ⟨C'', av⟩ := mT_av hS hT hΨ j
  refine (h1 C'' _ av t x).trans ?_
  rw [mul_assoc, ← bx_const_mul hf]
  refine mul_le_mul_right (bx_mono fun r _ q => ?_) _
  have h2 := csL (φ := fun v => sM v * Ψ r v) (measurable_sM.mul (hΨ.m r)) (Dg_meas hS hT j r q)
  simp only [mul_assoc] at h2
  unfold mw
  refine h2.trans (mul_le_mul_left (nn_le fun v => ?_) _)
  have h3 := sM_pos v
  have h4 := ang_pos v
  rw [abs_mul, abs_of_pos h3, abs_of_nonneg (mul_nonneg h3.le (mul_nonneg hΨ.nonneg (by positivity)))]
  exact mul_le_mul_of_nonneg_left (hΨ.pg r v) h3.le

end DiffusionWaves.FB.GL
