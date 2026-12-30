-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxC

public import DiffusionWaves.Kinetic.FluidBoundsAuxQ

import Mathlib.Tactic

@[expose] public section

/-!
# Moments of a gas with a weight of moderate growth

The moments of the deviation from `M` with a weight `ψ` that grows more slowly than `⟨v⟩^{p/2}`, their parts that belong to the rough and to the
smooth part of the gas, and the derivatives of their means.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-- A weight whose growth is less than `⟨v⟩^{p/2}`. -/
structure Wq (p : ℝ) (ψ : Vec3 → ℝ) : Prop where
  meas : Measurable ψ
  bd : ∃ K q : ℝ, 0 ≤ K ∧ 0 ≤ q ∧ q ≤ 4 ∧ 2 * q < p ∧ ∀ v, |ψ v| ≤ K * ang v ^ q

lemma Wq.pg {p : ℝ} {ψ : Vec3 → ℝ} (h : Wq p ψ) : Pg 4 ψ := by
  obtain ⟨K, q, hK, hq, hq4, -, hb⟩ := h.bd
  refine ⟨h.meas, K, fun v => (hb v).trans ?_⟩
  rw [show ang v ^ 4 = ang v ^ (4 : ℝ) by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hq4) hK

/-- The moment of `M^{1/2} h` with the weight `ψ`. -/
noncomputable def mw (ψ h : Vec3 → ℝ) : ℝ := ∫ v, sM v * (ψ v * h v)

/-- The moment of the rough part. -/
noncomputable def dw (a T : ℝ) (d₁ : ℝ → Phase → ℝ) (ψ : Vec3 → ℝ) (t x : ℝ) : ℝ := ∫ v, dc a T d₁ t (x, v) * ψ v

section Gas

variable {p : ℝ} {ψ : Vec3 → ℝ}

/-- The moments of the rough part are bounded by its weighted norm. -/
lemma dw_sq (hψ : Wq p ψ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a T : ℝ) (d₁ : ℝ → Phase → ℝ), Measurable (Function.uncurry d₁) →
    ∀ t x, ENNReal.ofReal (dw a T d₁ ψ t x ^ 2) ≤ C * pR p a T d₁ t x := by
  obtain ⟨K, q, hK, hq, hq4, hqp, hb⟩ := hψ.bd
  have hI := (integrable_ang_rpow_neg (α := p + 3 - 2 * q) (by linarith)).const_mul (K ^ 2)
  refine ⟨∫⁻ v : Vec3, ENNReal.ofReal (K ^ 2 * ang v ^ (-(p + 3 - 2 * q))), ?_, fun a T d₁ hd t x => ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
    exact ENNReal.ofReal_ne_top
  have hm : Measurable fun v => dc a T d₁ t (x, v) := (dc_jm hd a T).comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))
  have ha := FB.measurable_ang
  have hφ := hψ.meas
  unfold dw
  rw [ofReal_sq_abs]
  refine (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
  have h := lintegral_mul_sq_le (μ := (volume : Measure Vec3)) (a := fun v => ‖ang v ^ (-((p + 3) / 2)) * ψ v‖ₑ)
    (b := fun v => ‖ang v ^ ((p + 3) / 2) * dc a T d₁ t (x, v)‖ₑ) (by fun_prop) (by fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' ?_ (le_of_eq ?_)))
  · congr 1
    refine lintegral_congr fun v => ?_
    rw [← eNorm_mul]
    congr 1
    have h1 : ang v ^ (-((p + 3) / 2)) * ang v ^ ((p + 3) / 2) = 1 := by rw [← Real.rpow_add (ang_pos v)]; simp
    linear_combination -(dc a T d₁ t (x, v) * ψ v) * h1
  · refine lintegral_mono fun v => ?_
    rw [← ofReal_sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := ang_pos v
    have h1 : ψ v ^ 2 ≤ (K * ang v ^ q) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb v) 2
    calc _ = (ang v ^ (-((p + 3) / 2))) ^ 2 * ψ v ^ 2 := by ring
      _ ≤ (ang v ^ (-((p + 3) / 2))) ^ 2 * (K * ang v ^ q) ^ 2 := by gcongr
      _ = K ^ 2 * (ang v ^ (-(p + 3)) * ang v ^ (2 * q)) := by
          rw [← Real.rpow_natCast (ang v ^ (-((p + 3) / 2))), ← Real.rpow_mul h0.le, mul_pow, ← Real.rpow_natCast (ang v ^ q),
            ← Real.rpow_mul h0.le, show -((p + 3) / 2) * ((2 : ℕ) : ℝ) = -(p + 3) by push_cast; ring,
            show q * ((2 : ℕ) : ℝ) = 2 * q by push_cast; ring]
          ring
      _ = _ := by rw [← Real.rpow_add h0]; congr 2; ring
  · refine lintegral_congr fun v => ?_
    rw [← ofReal_sq_abs, mul_pow, ← Real.rpow_natCast (ang v ^ ((p + 3) / 2)), ← Real.rpow_mul (ang_pos v).le]
    congr 3
    push_cast; ring

/-- The moments of a function are bounded by its `L²` norm. -/
lemma mw_sq {k : ℕ} (hψ : Pg k ψ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h : Vec3 → ℝ), Measurable h → ENNReal.ofReal (mw ψ h ^ 2) ≤ C * nn 0 h := by
  refine ⟨nn 0 (fun v => sM v * ψ v), (hψ.nn 0).ne, fun h hm => ?_⟩
  have := csL (φ := fun v => sM v * ψ v) (measurable_sM.mul hψ.1) hm
  simp only [mul_assoc] at this
  unfold mw
  exact this

end Gas

/-! ### The smooth part -/

section Smooth

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hS : Split p γ C ε a b f d₁ g s)
  {T : ℝ} (hT : T ∈ Ico a b) {k : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg k ψ)

include hS hT hψ

lemma mwD_jm (j : ℕ) : Measurable (Function.uncurry fun t x => mw ψ (Dg a T g j t x)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => sM q.2 * (ψ q.2 * Dg a T g j q.1.1 q.1.2 q.2) :=
    (measurable_sM.comp measurable_snd).mul ((hψ.1.comp measurable_snd).mul (Dg_jm hS hT j).pair)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma mwD_le (j : ℕ) : ∃ K, ∀ t x, |mw ψ (Dg a T g j t x)| ≤ K := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT j
  obtain ⟨hm, Ψ, hb⟩ := hψ
  refine ⟨Ψ * B * ∫ v, ang v ^ k * sM v, fun t x => ?_⟩
  have hB0 := (hB t x).nonneg
  unfold mw
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((sM_int k).const_mul _) (Eventually.of_forall fun v => ?_)
  have h1 := sM_pos v
  have h3 := ang_pos v
  have h4 := (abs_nonneg _).trans (hb v)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
  calc _ ≤ sM v * (Ψ * ang v ^ k * B) := by gcongr; exacts [hb v, (hB t x).le v]
    _ = _ := by ring

lemma mwD_av (j : ℕ) : ∃ K, Av K fun t x => mw ψ (Dg a T g j t x) := by
  obtain ⟨K, hK⟩ := mwD_le hS hT hψ j
  exact ⟨K, mwD_jm hS hT hψ j, Eventually.of_forall fun q => hK q.1 q.2⟩

lemma mwD_deriv (j : ℕ) (t x : ℝ) : HasDerivAt (fun x => mw ψ (Dg a T g j t x)) (mw ψ (Dg a T g (j + 1) t x)) x := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT (j + 1)
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT j
  obtain ⟨Ψ, hb⟩ := hψ.2
  have hm : ∀ j x, AEStronglyMeasurable (fun v => sM v * (ψ v * Dg a T g j t x v)) volume := fun j x =>
    (measurable_sM.mul (hψ.1.mul (Dg_meas hS hT j t x))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := fun x v => sM v * (ψ v * Dg a T g j t x v))
    (F' := fun x v => sM v * (ψ v * Dg a T g (j + 1) t x v)) (bound := fun v => Ψ * B * (ang v ^ k * sM v)) univ_mem
    (Eventually.of_forall fun x => hm j x) ((hψ.mul (hB₀ t x).pg).int) (hm (j + 1) x) ?_ ((sM_int k).const_mul _) ?_).2
  · refine Eventually.of_forall fun v x _ => ?_
    have h1 := sM_pos v
    have h3 := ang_pos v
    have h4 := (abs_nonneg _).trans (hb v)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM v * (Ψ * ang v ^ k * B) := by gcongr; exacts [hb v, (hB t x).le v]
      _ = _ := by ring
  · exact Eventually.of_forall fun v x _ => ((Dg_deriv hS hT j t x v).const_mul (ψ v)).const_mul (sM v)

variable (hγ : 0 < γ) (hC : 0 ≤ C)

include hγ hC

lemma mwT_jm : Measurable (Function.uncurry fun t x => mw ψ (Tc a T g s t x)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => sM q.2 * (ψ q.2 * Tc a T g s q.1.1 q.1.2 q.2) :=
    (measurable_sM.comp measurable_snd).mul ((hψ.1.comp measurable_snd).mul (Tc_jm hS hT).pair)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma mwT_le : ∃ K, ∀ t x, |mw ψ (Tc a T g s t x)| ≤ K := by
  obtain ⟨K, hK, hb'⟩ := Tc_le hS hT hγ hC
  obtain ⟨hm, Ψ, hb⟩ := hψ
  refine ⟨Ψ * K * ∫ v, ang v ^ (k + 1) * sM v, fun t x => ?_⟩
  unfold mw
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((sM_int (k + 1)).const_mul _) (Eventually.of_forall fun v => ?_)
  have h1 := sM_pos v
  have h3 := ang_pos v
  have h4 := (abs_nonneg _).trans (hb v)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
  calc _ ≤ sM v * (Ψ * ang v ^ k * (K * ang v)) := by gcongr; exacts [hb v, (hb' t x v).1]
    _ = _ := by ring

lemma mwT_av : ∃ K, Av K fun t x => mw ψ (Tc a T g s t x) := by
  obtain ⟨K, hK⟩ := mwT_le hS hT hψ hγ hC
  exact ⟨K, mwT_jm hS hT hψ hγ hC, Eventually.of_forall fun q => hK q.1 q.2⟩

/-- The moments of the smooth part are the integrals of the moments of its derivative in the time. -/
lemma mw_time {t : ℝ} (ht : t ∈ Icc a T) : ∀ᵐ x : ℝ, mw ψ (Dg a T g 0 t x) = ∫ r in a..t, mw ψ (Tc a T g s r x) := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  obtain ⟨hψm, Ψ, hΨ⟩ := hψ
  filter_upwards [g_time_ae hS hT hγ hC ht] with x hx
  have e1 : mw ψ (Dg a T g 0 t x) = ∫ v, ∫ r in Ioc a t, sM v * (ψ v * Tc a T g s r x v) := by
    unfold mw
    refine integral_congr_ae ?_
    filter_upwards [hx] with v hv
    rw [hv, intervalIntegral.integral_of_le ht.1, integral_const_mul, integral_const_mul]
  have mF : Measurable fun q : Vec3 × ℝ => sM q.1 * (ψ q.1 * Tc a T g s q.2 x q.1) :=
    (measurable_sM.comp measurable_fst).mul ((hψm.comp measurable_fst).mul
      ((Tc_jm hS hT).comp (by fun_prop : Measurable fun q : Vec3 × ℝ => (q.2, ((x, q.1) : Phase)))))
  have iF : Integrable (fun q : Vec3 × ℝ => sM q.1 * (ψ q.1 * Tc a T g s q.2 x q.1)) (volume.prod (volume.restrict (Ioc a t))) := by
    have h1 : Integrable (fun q : Vec3 × ℝ => Ψ * K * (ang q.1 ^ (k + 1) * sM q.1) * 1) (volume.prod (volume.restrict (Ioc a t))) :=
      ((sM_int (k + 1)).const_mul (Ψ * K)).mul_prod (integrable_const 1)
    refine h1.mono' mF.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have h1 := sM_pos q.1
    have h3 := ang_pos q.1
    have h4 := (abs_nonneg _).trans (hΨ q.1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM q.1 * (Ψ * ang q.1 ^ k * (K * ang q.1)) := by gcongr; exacts [hΨ q.1, (hb q.2 x q.1).1]
      _ = _ := by ring
  rw [e1, integral_integral_swap iF, intervalIntegral.integral_of_le ht.1]
  rfl

end Smooth

/-! ### The derivative in the time of a mean -/

/-- Integration by parts in the time, for a function that is the integral of a bounded one. -/
lemma parts_time {α : ℝ → ℝ} (hα : Ts α) {u w : ℝ → ℝ} {a t K : ℝ} (hat : a + 1 ≤ t) (hw : Measurable w) (hb : ∀ r, |w r| ≤ K)
    (hu : ∀ᵐ r : ℝ, r ∈ Icc a t → u r = ∫ q in a..r, w q) : ∫ r, deriv α (t - r) * u r = ∫ r, α (t - r) * w r := by
  have dα : ∀ q, HasDerivAt (fun q => α (t - q)) (-deriv α (t - q)) q := fun q =>
    HasDerivAt.comp_const_sub t q ((hα.smooth.differentiable (by simp)) (t - q)).hasDerivAt
  have cα : Continuous fun q => α (t - q) := hα.smooth.continuous.comp (by fun_prop)
  have cα' : Continuous fun q => deriv α (t - q) := hα.deriv.smooth.continuous.comp (by fun_prop)
  have sup0 : ∀ {β : ℝ → ℝ}, Ts β → ∀ r, r ∉ Ioc a t → β (t - r) = 0 := fun {β} hβ r hr => hβ.supp _ fun h1 =>
    hr ⟨by linarith [h1.2], by linarith [h1.1]⟩
  -- both sides as integrals over `(a, t]`
  have e1 : ∫ r, deriv α (t - r) * u r = ∫ r in Ioc a t, deriv α (t - r) * ∫ q in Ioc a t, (Ioc a r).indicator w q := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hu] with r hr
    by_cases h1 : r ∈ Ioc a t
    · rw [indicator_of_mem h1, hr ⟨h1.1.le, h1.2⟩, intervalIntegral.integral_of_le h1.1.le, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right h1.2)]
    · rw [indicator_of_notMem h1, sup0 hα.deriv r h1, zero_mul]
  have e2 : ∫ r, α (t - r) * w r = ∫ q in Ioc a t, α (t - q) * w q := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    by_cases h1 : r ∈ Ioc a t
    · rw [indicator_of_mem h1]
    · simp only
      rw [indicator_of_notMem h1, sup0 hα r h1, zero_mul]
  obtain ⟨B, hB, hBb⟩ := hα.deriv.bound
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb 0)
  have hset : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc a z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have hF : Integrable (fun z : ℝ × ℝ => deriv α (t - z.1) * (Ioc a z.1).indicator w z.2)
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
    have hm : Measurable fun z : ℝ × ℝ => (Ioc a z.1).indicator w z.2 := by
      have e : (fun z : ℝ × ℝ => (Ioc a z.1).indicator w z.2) = {z : ℝ × ℝ | z.2 ∈ Ioc a z.1}.indicator fun z => w z.2 := by
        funext z
        by_cases h1 : z.2 ∈ Ioc a z.1
        · rw [indicator_of_mem h1, indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.2 ∈ Ioc a z.1} from h1)]
        · rw [indicator_of_notMem h1, indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z.2 ∈ Ioc a z.1} from h1)]
      rw [e]
      exact (hw.comp measurable_snd).indicator hset
    refine (integrable_const (B * K)).mono' ((cα'.measurable.comp measurable_fst).mul hm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hBb _) ?_ (abs_nonneg _) hB.le
    by_cases h1 : z.2 ∈ Ioc a z.1
    · rw [indicator_of_mem h1]; exact hb _
    · rw [indicator_of_notMem h1, abs_zero]; exact hK
  have e3 : ∫ r in Ioc a t, deriv α (t - r) * ∫ q in Ioc a t, (Ioc a r).indicator w q =
      ∫ r in Ioc a t, ∫ q in Ioc a t, deriv α (t - r) * (Ioc a r).indicator w q :=
    integral_congr_ae (Eventually.of_forall fun r => (integral_const_mul _ _).symm)
  rw [e1, e2, e3, integral_integral_swap hF]
  refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
  have e3 : ∫ r in Ioc a t, deriv α (t - r) * (Ioc a r).indicator w q = ∫ r in Ioc q t, deriv α (t - r) * w q := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ, r ≠ q := by simp [ae_iff]
    filter_upwards [hne] with r hr
    by_cases h1 : r ∈ Ioc q t
    · rw [indicator_of_mem h1, indicator_of_mem (show r ∈ Ioc a t from ⟨hq.1.trans h1.1, h1.2⟩),
        indicator_of_mem (show q ∈ Ioc a r from ⟨hq.1, h1.1.le⟩)]
    · rw [indicator_of_notMem h1]
      by_cases h2 : r ∈ Ioc a t
      · rw [indicator_of_mem h2, indicator_of_notMem, mul_zero]
        exact fun h3 => h1 ⟨lt_of_le_of_ne h3.2 (Ne.symm hr), h2.2⟩
      · rw [indicator_of_notMem h2]
  rw [e3, integral_mul_const, ← intervalIntegral.integral_of_le hq.2]
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := t) (fun r _ => dα r) (cα'.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, sub_self, hα.supp 0 (by norm_num)] at h4
  have h5 : ∫ r in q..t, deriv α (t - r) = α (t - q) := by linarith
  rw [h5]

section Mean

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hS : Split p γ C ε a b f d₁ g s)
  {T : ℝ} (hT : T ∈ Ico a b) {k : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg k ψ) (hγ : 0 < γ) (hC : 0 ≤ C)

include hS hT hψ

/-- The derivative in `x` of a mean of the moments of the smooth part. -/
lemma mol_mw_x (t x : ℝ) : Mol chi (deriv chi) (fun t x => mw ψ (Dg a T g 0 t x)) t x = Mol chi chi (fun t x => mw ψ (Dg a T g 1 t x)) t x := by
  obtain ⟨C1, a1⟩ := mwD_av hS hT hψ 0
  obtain ⟨C2, a2⟩ := mwD_av hS hT hψ 1
  exact mol_parts ts_chi ts_chi a1 a2 (fun t x => mwD_deriv hS hT hψ 0 t x)
    (fun t => continuous_iff_continuousAt.mpr fun x => (mwD_deriv hS hT hψ 1 t x).continuousAt) t x

include hγ hC

/-- The derivative in the time of a mean of the moments of the smooth part. -/
lemma mol_mw_t {t : ℝ} (ht : t ∈ Icc (a + 1) T) (x : ℝ) :
    Mol (deriv chi) chi (fun t x => mw ψ (Dg a T g 0 t x)) t x = Mol chi chi (fun t x => mw ψ (Tc a T g s t x)) t x := by
  obtain ⟨C1, a1⟩ := mwD_av hS hT hψ 0
  obtain ⟨C2, a2⟩ := mwT_av hS hT hψ hγ hC
  obtain ⟨K, hK⟩ := mwT_le hS hT hψ hγ hC
  have tc := ts_chi
  have i1 := molI_int tc.deriv tc a1 t x
  have i2 := molI_int tc tc a2 t x
  rw [mol_prod tc.deriv tc a1, mol_prod tc tc a2, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at i1 i2
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  have hae : ∀ᵐ q : ℝ, ∀ᵐ r : ℝ, r ∈ Icc a t → mw ψ (Dg a T g 0 r q) = ∫ r' in a..r, mw ψ (Tc a T g s r' q) := by
    have m1 : Measurable fun z : ℝ × ℝ => mw ψ (Dg a T g 0 z.2 z.1) := a1.meas.comp measurable_swap
    have m2 : Measurable fun z : ℝ × ℝ => ∫ r' in a..z.2, mw ψ (Tc a T g s r' z.1) := by
      have h1 : Measurable fun z : (ℝ × ℝ) × ℝ => (Ioc a z.1.2).indicator (fun r' => mw ψ (Tc a T g s r' z.1.1)) z.2 -
          (Ioc z.1.2 a).indicator (fun r' => mw ψ (Tc a T g s r' z.1.1)) z.2 := by
        have hw : Measurable fun z : (ℝ × ℝ) × ℝ => mw ψ (Tc a T g s z.2 z.1.1) :=
          a2.meas.comp (by fun_prop : Measurable fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.1))
        have s1 : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ioc a z.1.2} :=
          (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop))
        have s2 : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ioc z.1.2 a} :=
          (measurableSet_lt (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
        exact (hw.indicator s1).sub (hw.indicator s2)
      have h2 := h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
      have e : (fun z : ℝ × ℝ => ∫ r' in a..z.2, mw ψ (Tc a T g s r' z.1)) = fun z : ℝ × ℝ =>
          ∫ r', ((Ioc a z.2).indicator (fun r' => mw ψ (Tc a T g s r' z.1)) r' - (Ioc z.2 a).indicator (fun r' => mw ψ (Tc a T g s r' z.1)) r') := by
       funext z
       have hi : ∀ S : Set ℝ, MeasurableSet S → volume S < ⊤ → Integrable (S.indicator fun r' => mw ψ (Tc a T g s r' z.1)) := by
         intro S hS1 hS2
         refine (integrable_indicator_iff hS1).mpr ?_
         exact Measure.integrableOn_of_bounded hS2.ne (a2.meas.comp measurable_prodMk_right).aestronglyMeasurable
           (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hK r z.1)
       rw [integral_sub (hi _ measurableSet_Ioc (by simp)) (hi _ measurableSet_Ioc (by simp)), integral_indicator measurableSet_Ioc,
         integral_indicator measurableSet_Ioc]
       rfl
      rw [e]
      exact h2.measurable
    have hset : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Icc a t → mw ψ (Dg a T g 0 z.2 z.1) = ∫ r' in a..z.2, mw ψ (Tc a T g s r' z.1)} := by
      have e : {z : ℝ × ℝ | z.2 ∈ Icc a t → mw ψ (Dg a T g 0 z.2 z.1) = ∫ r' in a..z.2, mw ψ (Tc a T g s r' z.1)} =
          {z : ℝ × ℝ | z.2 ∈ Icc a t}ᶜ ∪ {z : ℝ × ℝ | mw ψ (Dg a T g 0 z.2 z.1) = ∫ r' in a..z.2, mw ψ (Tc a T g s r' z.1)} := by
        ext z; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact (measurable_snd measurableSet_Icc).compl.union (measurableSet_eq_fun m1 m2)
    refine (Measure.ae_ae_comm hset).mpr (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Icc a t
    · filter_upwards [mw_time hS hT hψ hγ hC (t := r) ⟨hr.1, hr.2.trans ht.2⟩] with q hq _ using hq
    · exact Eventually.of_forall fun q h1 => absurd h1 hr
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have h1 := parts_time tc (a := a) (t := t) (K := K) (by linarith [ht.1]) (a2.meas.comp measurable_prodMk_right) (fun r => hK r q) hq
  simp only [Function.uncurry, Function.comp_def] at h1
  calc _ = chi (x - q) * ∫ r, deriv chi (t - r) * mw ψ (Dg a T g 0 r q) := by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun r => by simp only; ring)
    _ = chi (x - q) * ∫ r, chi (t - r) * mw ψ (Tc a T g s r q) := by rw [h1]
    _ = _ := by rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun r => by simp only; ring)

end Mean

end DiffusionWaves.FB.GL
