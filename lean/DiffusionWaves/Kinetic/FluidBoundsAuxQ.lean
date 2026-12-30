-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxP

public import DiffusionWaves.Kinetic.FluidBoundsAuxO

import Mathlib.Tactic

@[expose] public section

/-!
# The oscillation of the conserved moments in a square

The conserved moments of the smooth part differ from their mean in a square only by the integrals of their derivatives in `t` and `x`.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

lemma ennsq (y z : ℝ≥0∞) : (y + z) ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow y z (p := 2) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simp only [ENNReal.rpow_two] at h
  rwa [mul_add] at h

/-- The integral over the unit square of a sum of a function of the second variable and a constant. -/
lemma box_lint {F : ℝ → ℝ≥0∞} (hF : Measurable F) (α c : ℝ≥0∞) (hα : α ≠ ⊤) (t x : ℝ) :
    (∫⁻ w in Icc (t - 1) t ×ˢ Icc (x - 1) x, α * (2 * F w.2 + c)) = α * (2 * (∫⁻ q in Icc (x - 1) x, F q) + c) := by
  have hv : ∀ y : ℝ, volume (Icc (y - 1) y) = 1 := fun y => by rw [Real.volume_Icc]; norm_num
  have hm : Measurable fun w : ℝ × ℝ => α * (2 * F w.2 + c) := by fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (μ := volume.restrict (Icc (t - 1) t)) (ν := volume.restrict (Icc (x - 1) x)) _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv, mul_one]
  rw [lintegral_const_mul' _ _ hα, lintegral_add_left (by fun_prop), lintegral_const_mul _ hF]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv, mul_one]

/-- The Cauchy-Schwarz inequality in the unit square. -/
lemma bx_sq {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (t x : ℝ) : bx F t x ^ 2 ≤ bx (fun r q => F r q ^ 2) t x := by
  set S : Set (ℝ × ℝ) := Icc (t - 1) t ×ˢ Icc (x - 1) x with hS
  have hSv : (volume : Measure (ℝ × ℝ)) S = 1 := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  rw [bx_eq hF, bx_eq (P := fun r q => F r q ^ 2) (hF.pow_const 2)]
  have h4 := lintegral_mul_sq_le (μ := volume.restrict S) (a := fun _ => (1 : ℝ≥0∞)) (b := fun p : ℝ × ℝ => F p.1 p.2) (by fun_prop) hF.aemeasurable
  simpa only [one_mul, one_pow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hSv] using h4

/-- The Cauchy-Schwarz inequality in the unit interval. -/
lemma ivl_sq {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ) : (∫⁻ r in Icc (t - 1) t, F r) ^ 2 ≤ ∫⁻ r in Icc (t - 1) t, F r ^ 2 := by
  have h4 := lintegral_mul_sq_le (μ := volume.restrict (Icc (t - 1) t)) (a := fun _ => (1 : ℝ≥0∞)) (b := F) (by fun_prop) hF.aemeasurable
  have hv : volume (Icc (t - 1) t) = 1 := by rw [Real.volume_Icc]; norm_num
  simpa only [one_mul, one_pow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv] using h4

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C)

include hS hT hγ hC

/-- For almost every `x` the smooth part is the integral of its derivative in the time, for almost every `v`. -/
lemma g_time_ae {t : ℝ} (ht : t ∈ Icc a T) : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, Dg a T g 0 t x v = ∫ r in a..t, Tc a T g s r x v := by
  have m1 : Measurable fun q : ℝ × Vec3 => Dg a T g 0 t q.1 q.2 :=
    (Dg_jm hS hT 0).comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (t, ((q.1, q.2) : Phase)))
  have m2 : Measurable fun q : ℝ × Vec3 => ∫ r in a..t, Tc a T g s r q.1 q.2 := by
    simp only [intervalIntegral.integral_of_le ht.1]
    have : Measurable fun q : (ℝ × Vec3) × ℝ => Tc a T g s q.2 q.1.1 q.1.2 :=
      (Tc_jm hS hT).comp (by fun_prop : Measurable fun q : (ℝ × Vec3) × ℝ => (q.2, ((q.1.1, q.1.2) : Phase)))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a t))).measurable
  have hset := measurableSet_eq_fun m1 m2
  have h1 : ∀ᵐ v : Vec3, ∀ᵐ x : ℝ, Dg a T g 0 t x v = ∫ r in a..t, Tc a T g s r x v := Eventually.of_forall fun v => g_time hS hT hγ hC ht v
  exact (Measure.ae_ae_comm hset).mpr h1

lemma mgT_jm (k : Fin 9) : Measurable (Function.uncurry fun t x => mg (Tc a T g s t x) k) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => sM q.2 * (phi k q.2 * Tc a T g s q.1.1 q.1.2 q.2) :=
    (measurable_sM.comp measurable_snd).mul (((phi_meas k).comp measurable_snd).mul (Tc_jm hS hT).pair)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma Tc_pg (t x : ℝ) : Pg 1 (Tc a T g s t x) := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  exact ⟨(Tc_jm hS hT).slice t x, K, fun v => by rw [pow_one]; exact (hb t x v).1⟩

lemma mgT_le (k : Fin 9) : ∃ K, ∀ t x, |mg (Tc a T g s t x) k| ≤ K := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  refine ⟨3 * K * ∫ v, ang v ^ 4 * sM v, fun t x => ?_⟩
  unfold mg
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((sM_int 4).const_mul _) (Eventually.of_forall fun v => ?_)
  have h1 := sM_pos v
  have h3 := ang_pos v
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
  calc _ ≤ sM v * (3 * ang v ^ 3 * (K * ang v)) := by gcongr; exacts [phi_bd k v, (hb t x v).1]
    _ = _ := by ring

/-- The moments of the smooth part are the integrals of the moments of its derivative in the time. -/
lemma gm_time {t : ℝ} (ht : t ∈ Icc a T) : ∀ᵐ x : ℝ, ∀ k, mg (Dg a T g 0 t x) k = ∫ r in a..t, mg (Tc a T g s r x) k := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  filter_upwards [g_time_ae hS hT hγ hC ht] with x hx k
  have e1 : mg (Dg a T g 0 t x) k = ∫ v, ∫ r in Ioc a t, sM v * (phi k v * Tc a T g s r x v) := by
    unfold mg
    refine integral_congr_ae ?_
    filter_upwards [hx] with v hv
    rw [hv, intervalIntegral.integral_of_le ht.1, integral_const_mul, integral_const_mul]
  have mF : Measurable fun q : Vec3 × ℝ => sM q.1 * (phi k q.1 * Tc a T g s q.2 x q.1) :=
    (measurable_sM.comp measurable_fst).mul (((phi_meas k).comp measurable_fst).mul
      ((Tc_jm hS hT).comp (by fun_prop : Measurable fun q : Vec3 × ℝ => (q.2, ((x, q.1) : Phase)))))
  have iF : Integrable (fun q : Vec3 × ℝ => sM q.1 * (phi k q.1 * Tc a T g s q.2 x q.1)) (volume.prod (volume.restrict (Ioc a t))) := by
    have h1 : Integrable (fun q : Vec3 × ℝ => 3 * K * (ang q.1 ^ 4 * sM q.1) * 1) (volume.prod (volume.restrict (Ioc a t))) :=
      ((sM_int 4).const_mul (3 * K)).mul_prod (integrable_const 1)
    refine h1.mono' mF.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have h1 := sM_pos q.1
    have h3 := ang_pos q.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM q.1 * (3 * ang q.1 ^ 3 * (K * ang q.1)) := by gcongr; exacts [phi_bd k q.1, (hb q.2 x q.1).1]
      _ = _ := by ring
  rw [e1, integral_integral_swap iF, intervalIntegral.integral_of_le ht.1]
  rfl

/-- The difference of the moments at two points. -/
lemma gm_diff_x {x q₁ q₂ : ℝ} (h₁ : q₁ ∈ Icc (x - 1) x) (h₂ : q₂ ∈ Icc (x - 1) x) (r : ℝ) (k : Fin 9) :
    ‖mg (Dg a T g 0 r q₁) k - mg (Dg a T g 0 r q₂) k‖ₑ ≤ ∫⁻ q in Icc (x - 1) x, ‖mg (Dg a T g 1 r q) k‖ₑ := by
  have hd := fun q => mgD_deriv hS hT 0 k r q
  have hc : Continuous fun q => mg (Dg a T g 1 r q) k := continuous_iff_continuousAt.mpr fun q => (mgD_deriv hS hT 1 k r q).continuousAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q) (hc.intervalIntegrable _ _), intervalIntegral]
  have gen : ∀ y z : ℝ, y ∈ Icc (x - 1) x → z ∈ Icc (x - 1) x → ‖∫ q in Ioc y z, mg (Dg a T g 1 r q) k‖ₑ ≤
      ∫⁻ q in Icc (x - 1) x, ‖mg (Dg a T g 1 r q) k‖ₑ := fun y z hy hz =>
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set fun r hr => ⟨hy.1.trans hr.1.le, hr.2.trans hz.2⟩)
  rcases le_total q₂ q₁ with h | h
  · rw [Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure, sub_zero]
    exact gen q₂ q₁ h₂ h₁
  · rw [Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure, zero_sub, eNorm_neg]
    exact gen q₁ q₂ h₁ h₂

/-- The difference of a moment at a point of the square to its mean. -/
lemma osc {A : ℝ} (hA : 0 < A) (hk : ∀ t x, ∀ p : ℝ × ℝ, |chi (t - p.1) * chi (x - p.2)| ≤ (Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun _ => A) p)
    {t : ℝ} (ht : t ∈ Icc (a + 1) T) (x : ℝ) (k : Fin 9) : ∀ᵐ w : ℝ × ℝ, w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x →
      ‖mg (Dg a T g 0 w.1 w.2) k - Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x‖ₑ ≤
        (∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r w.2) k‖ₑ) + ENNReal.ofReal A * bx (fun r q => ‖mg (Dg a T g 1 r q) k‖ₑ) t x := by
  obtain ⟨Cg, av⟩ := mgD_av hS hT 0 k
  obtain ⟨K, hK⟩ := mgT_le hS hT hγ hC k
  have m0 := mgD_jm hS hT 0 k
  have mT := mgT_jm hS hT hγ hC k
  have m1 := mgD_jm hS hT 1 k
  have inT : ∀ r ∈ Icc (t - 1) t, r ∈ Icc a T := fun r hr => ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩
  set U : ℝ → ℝ → ℝ := fun r q => ∫ z in a..r, mg (Tc a T g s z q) k with hU
  -- the moment is the integral of its derivative, almost everywhere in the plane
  have mU : Measurable fun w : ℝ × ℝ => ∫ z, (if a < z ∧ z ≤ w.1 then mg (Tc a T g s z w.2) k else 0) := by
    have : Measurable fun w : (ℝ × ℝ) × ℝ => if a < w.2 ∧ w.2 ≤ w.1.1 then mg (Tc a T g s w.2 w.1.2) k else 0 :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
        (mT.comp (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => (w.2, w.1.2))) measurable_const
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have eU : ∀ r ∈ Icc a T, ∀ q, U r q = ∫ z, (if a < z ∧ z ≤ r then mg (Tc a T g s z q) k else 0) := by
    intro r hr q
    simp only [hU]
    rw [intervalIntegral.integral_of_le hr.1, ← integral_indicator measurableSet_Ioc]
    simp only [indicator, mem_Ioc]
  have good : ∀ᵐ w : ℝ × ℝ, w.1 ∈ Icc a T → mg (Dg a T g 0 w.1 w.2) k = U w.1 w.2 := by
    have hset : MeasurableSet {w : ℝ × ℝ | w.1 ∈ Icc a T → mg (Dg a T g 0 w.1 w.2) k =
        ∫ z, (if a < z ∧ z ≤ w.1 then mg (Tc a T g s z w.2) k else 0)} := by
      have h1 : MeasurableSet {w : ℝ × ℝ | w.1 ∈ Icc a T} := measurable_fst measurableSet_Icc
      have h2 := measurableSet_eq_fun m0 mU
      have e : {w : ℝ × ℝ | w.1 ∈ Icc a T → mg (Dg a T g 0 w.1 w.2) k = ∫ z, (if a < z ∧ z ≤ w.1 then mg (Tc a T g s z w.2) k else 0)} =
          {w : ℝ × ℝ | w.1 ∈ Icc a T}ᶜ ∪ {w : ℝ × ℝ | Function.uncurry (fun t x => mg (Dg a T g 0 t x) k) w =
            ∫ z, (if a < z ∧ z ≤ w.1 then mg (Tc a T g s z w.2) k else 0)} := by
        ext w; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Function.uncurry]; tauto
      rw [e]
      exact h1.compl.union h2
    have h3 : ∀ᵐ w : ℝ × ℝ, w.1 ∈ Icc a T → mg (Dg a T g 0 w.1 w.2) k = ∫ z, (if a < z ∧ z ≤ w.1 then mg (Tc a T g s z w.2) k else 0) := by
      rw [Measure.volume_eq_prod]
      refine (Measure.ae_prod_iff_ae_ae hset).mpr (Eventually.of_forall fun r => ?_)
      by_cases hr : r ∈ Icc a T
      · filter_upwards [gm_time hS hT hγ hC hr] with q hq _
        rw [← eU r hr q]
        exact hq k
      · exact Eventually.of_forall fun q h => absurd h hr
    filter_upwards [h3] with w hw hw1
    rw [hw hw1, eU _ hw1]
  have good2 : ∀ᵐ w : ℝ × ℝ, ∀ᵐ r : ℝ, r ∈ Icc a T → mg (Dg a T g 0 r w.2) k = U r w.2 := by
    have h1 := good
    rw [Measure.volume_eq_prod] at h1
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1
    have h3 : ∀ᵐ q : ℝ, ∀ᵐ r : ℝ, r ∈ Icc a T → mg (Dg a T g 0 r q) k = U r q := Measure.ae_ae_of_ae_prod h2
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae h3
  have dU : ∀ r ∈ Icc (t - 1) t, ∀ r' ∈ Icc (t - 1) t, ∀ q, ‖U r q - U r' q‖ₑ ≤ ∫⁻ z in Icc (t - 1) t, ‖mg (Tc a T g s z q) k‖ₑ := by
    intro r hr r' hr' q
    have mTq : Measurable fun z => mg (Tc a T g s z q) k := mT.comp measurable_prodMk_right
    have ii : ∀ y z : ℝ, IntervalIntegrable (fun r => mg (Tc a T g s r q) k) volume y z := fun y z => by
      rw [intervalIntegrable_iff]
      exact Integrable.mono' (g := fun _ => K) (integrableOn_const (by simp [uIoc])) mTq.aestronglyMeasurable (Eventually.of_forall fun r => hK r q)
    simp only [hU]
    rw [intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _), intervalIntegral]
    have gen : ∀ y z : ℝ, y ∈ Icc (t - 1) t → z ∈ Icc (t - 1) t → ‖∫ r in Ioc y z, mg (Tc a T g s r q) k‖ₑ ≤
        ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) k‖ₑ := fun y z hy hz =>
      (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set fun r hr => ⟨hy.1.trans hr.1.le, hr.2.trans hz.2⟩)
    rcases le_total r' r with h | h
    · rw [Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure, sub_zero]
      exact gen r' r hr' hr
    · rw [Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure, zero_sub, eNorm_neg]
      exact gen r r' hr hr'
  filter_upwards [good, good2] with w h1 h2 hw
  set m : ℝ → ℝ → ℝ := fun t x => mg (Dg a T g 0 t x) k with hm
  set κ : ℝ × ℝ → ℝ := fun p => chi (t - p.1) * chi (x - p.2) with hκ
  have mκ : Measurable κ := ker_meas ts_chi ts_chi t x
  have i1 := molI_int ts_chi ts_chi av t x
  have iκ : Integrable κ := (box_int A t x).mono' mκ.aestronglyMeasurable (Eventually.of_forall fun p => hk t x p)
  have oneκ : ∫ p, κ p = 1 := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun r => chi (t - r)) (fun q => chi (x - q)), e1chi, e1chi, one_mul]
  have κ0 : ∀ p, 0 ≤ κ p := fun p => mul_nonneg (chi_nonneg _) (chi_nonneg _)
  have e : m w.1 w.2 - Mol chi chi m t x = ∫ p : ℝ × ℝ, κ p * (m w.1 w.2 - m p.1 p.2) := by
    rw [mol_prod ts_chi ts_chi av]
    have : (fun p : ℝ × ℝ => κ p * (m w.1 w.2 - m p.1 p.2)) = fun p => κ p * m w.1 w.2 - κ p * m p.1 p.2 := by funext p; ring
    rw [this, integral_sub (iκ.mul_const _) i1, integral_mul_const, oneκ, one_mul]
  set E := ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r w.2) k‖ₑ with hE
  have h2' : ∀ᵐ p : ℝ × ℝ, p.1 ∈ Icc a T → m p.1 w.2 = U p.1 w.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h2
  have lκ : (∫⁻ p, ENNReal.ofReal (κ p)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal iκ (Eventually.of_forall κ0), oneκ, ENNReal.ofReal_one]
  set H : ℝ → ℝ≥0∞ := fun r => ∫⁻ q in Icc (x - 1) x, ‖mg (Dg a T g 1 r q) k‖ₑ with hH
  have mH : Measurable H := by
    have : Measurable fun z : ℝ × ℝ => ‖mg (Dg a T g 1 z.1 z.2) k‖ₑ := m1.eNorm
    exact this.lintegral_prod_right'
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc (∫⁻ p : ℝ × ℝ, ‖κ p * (m w.1 w.2 - m p.1 p.2)‖ₑ) ≤ ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (κ p) * E + ENNReal.ofReal (κ p) * H p.1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h2'] with p hp
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (κ p), abs_of_nonneg (κ0 p), ← mul_add]
        by_cases hb : p ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
        · refine mul_le_mul_right ?_ _
          have d : m w.1 w.2 - m p.1 p.2 = (U w.1 w.2 - U p.1 w.2) + (m p.1 w.2 - m p.1 p.2) := by
            rw [← h1 (inT _ hw.1), ← hp (inT _ hb.1)]; ring
          rw [d]
          exact (eNorm_add_le _ _).trans (add_le_add (dU _ hw.1 _ hb.1 _) (gm_diff_x hS hT hγ hC hw.2 hb.2 p.1 k))
        · have := hk t x p
          rw [indicator_of_notMem hb] at this
          have z : κ p = 0 := abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
          rw [z]; simp
    _ = E + ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (κ p) * H p.1 := by
        rw [lintegral_add_left (mκ.ennreal_ofReal.mul_const _), lintegral_mul_const _ mκ.ennreal_ofReal, lκ, one_mul]
    _ ≤ E + ENNReal.ofReal A * bx (fun r q => ‖mg (Dg a T g 1 r q) k‖ₑ) t x := by
        refine add_le_add le_rfl ?_
        have h3 : ∀ p : ℝ × ℝ, ENNReal.ofReal (κ p) * H p.1 ≤ (Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun p => ENNReal.ofReal A * H p.1) p := by
          intro p
          have := hk t x p
          by_cases hb : p ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
          · rw [indicator_of_mem hb] at this ⊢
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans this)) _
          · rw [indicator_of_notMem hb] at this ⊢
            have z : κ p = 0 := abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
            rw [z]; simp
        refine (lintegral_mono h3).trans (le_of_eq ?_)
        have mH2 : Measurable fun w : ℝ × ℝ => ENNReal.ofReal A * H w.1 := (mH.comp measurable_fst).const_mul _
        rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod (μ := volume.restrict (Icc (t - 1) t)) (ν := volume.restrict (Icc (x - 1) x)) _ mH2.aemeasurable]
        have hv : volume (Icc (x - 1) x) = 1 := by rw [Real.volume_Icc]; norm_num
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv, mul_one]
        rw [lintegral_const_mul _ mH]
        rfl

end Kin

/-- The mean of the squares of these differences, for the conserved moments. -/
lemma osc_sq : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ t ∈ Icc (a + 1) T, ∀ x, ∀ j : Fin 9, j ≤ 4 →
      (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (chi (t - w.1) * chi (x - w.2)) *
        ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - Mol chi chi (fun t x => mg (Dg a T g 0 t x) j) t x) ^ 2)) ≤
        K * (bx (fun t x => nn 0 (Dg a T g 1 t x)) t x + bx (pS a T s) t x) := by
  obtain ⟨A, hA, hk⟩ := ker_box ts_chi ts_chi
  obtain ⟨M, hM, hmg⟩ := mg_sq
  obtain ⟨N, hN, hTT⟩ := TT_nn
  set α := ENNReal.ofReal A with hα
  have hαt : α ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨2 * α * N + 2 * α ^ 3 * M, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hαt) hN,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hαt)) hM⟩, fun {p γ C ε a b T f d₁ g s} hS hT hγ hC t ht x j hj => ?_⟩
  have m1 := mgD_jm hS hT 1 j
  have mT := mgT_jm hS hT hγ hC j
  set E : ℝ → ℝ≥0∞ := fun q => ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ with hE
  set B := bx (fun r q => ‖mg (Dg a T g 1 r q) j‖ₑ) t x with hB
  have mE2 : Measurable fun q => ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ ^ 2 := by
    have : Measurable fun z : ℝ × ℝ => ‖mg (Tc a T g s z.2 z.1) j‖ₑ ^ 2 := (mT.comp measurable_swap).eNorm.pow_const 2
    exact this.lintegral_prod_right'
  have hE2 : ∀ q, E q ^ 2 ≤ ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ ^ 2 := fun q =>
    ivl_sq (mT.comp measurable_prodMk_right).eNorm t
  have p1 : ∀ᵐ w : ℝ × ℝ, ENNReal.ofReal (chi (t - w.1) * chi (x - w.2)) *
      ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - Mol chi chi (fun t x => mg (Dg a T g 0 t x) j) t x) ^ 2) ≤
      (Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun w => α * (2 * (∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r w.2) j‖ₑ ^ 2) + 2 * (α * B) ^ 2)) w := by
    filter_upwards [osc hS hT hγ hC hA hk ht x j] with w hw
    have h1 := hk t x w
    by_cases hb : w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
    · rw [indicator_of_mem hb] at h1 ⊢
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h1)) ?_
      rw [ofReal_sq_abs]
      refine (pow_le_pow_left (hw hb) 2).trans ?_
      exact (ennsq _ _).trans (add_le_add (mul_le_mul_right (hE2 w.2) _) le_rfl)
    · rw [indicator_of_notMem hb] at h1 ⊢
      rw [abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))]; simp
  refine (lintegral_mono_ae p1).trans ?_
  rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), box_lint mE2 α _ hαt]
  set G := bx (fun t x => nn 0 (Dg a T g 1 t x)) t x with hGd
  set S := bx (pS a T s) t x with hSd
  -- the moments of the derivative in the time
  have eT : (∫⁻ q in Icc (x - 1) x, ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ ^ 2) ≤ N * (G + S) := by
    have mTT : Measurable fun z : ℝ × ℝ => ‖mg (Tc a T g s z.2 z.1) j‖ₑ ^ 2 := (mT.comp measurable_swap).eNorm.pow_const 2
    rw [lintegral_lintegral_swap mTT.aemeasurable]
    obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
    obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
    have h2 : ∀ r q, ‖mg (Tc a T g s r q) j‖ₑ ^ 2 ≤ N * (nn 0 (Dg a T g 1 r q) + pS a T s r q) := fun r q => by
      rw [← ofReal_sq_abs]
      have := (hTT B₀ _ _ _ (h0 r q) (h1 r q).pg (Ds_pg hS hT hγ hC r q)).1 j hj
      unfold Tc
      exact this
    have h3 : (∫⁻ r in Icc (t - 1) t, ∫⁻ q in Icc (x - 1) x, ‖mg (Tc a T g s r q) j‖ₑ ^ 2) ≤
        bx (fun r q => N * (nn 0 (Dg a T g 1 r q) + pS a T s r q)) t x := bx_mono fun r _ q => h2 r q
    refine h3.trans (le_of_eq ?_)
    rw [bx_const_mul hN, bx_add (jm_nn (Dg_jm hS hT 1) 0)]
  have eB : B ^ 2 ≤ M * G := by
    refine (bx_sq (F := fun r q => ‖mg (Dg a T g 1 r q) j‖ₑ) m1.eNorm t x).trans ?_
    rw [hGd, ← bx_const_mul hM]
    refine bx_mono fun r _ q => ?_
    rw [← ofReal_sq_abs]
    exact hmg _ (Dg_meas hS hT 1 r q) j
  calc _ ≤ α * (2 * (N * (G + S)) + 2 * (α * B) ^ 2) := by gcongr
    _ = 2 * α * N * (G + S) + 2 * α ^ 3 * B ^ 2 := by ring
    _ ≤ 2 * α * N * (G + S) + 2 * α ^ 3 * (M * (G + S)) := by
        gcongr
        exact eB.trans (mul_le_mul_right le_self_add _)
    _ = _ := by ring

end DiffusionWaves.FB
