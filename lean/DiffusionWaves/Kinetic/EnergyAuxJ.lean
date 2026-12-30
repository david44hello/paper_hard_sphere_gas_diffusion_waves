-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# Functions of `(t, x, v)`: square integrability, and the operators on functions that are integrals in the time
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Square integrability in `(t, x, v)` -/

/-- `∫_a^T ∫∫ ⟨v⟩^n u² < ∞`. -/
def TN (a T : ℝ) (n : ℕ) (u : ℝ → ℝ → Vec3 → ℝ) : Prop := Jm u ∧ (∫⁻ r in Ioc a T, NN n (u r)) < ⊤

/-- `∫_a^T ∫∫ ⟨v⟩^{-1} u² < ∞`. -/
def TI (a T : ℝ) (u : ℝ → ℝ → Vec3 → ℝ) : Prop := Jm u ∧ (∫⁻ r in Ioc a T, NI (u r)) < ⊤

variable {a T : ℝ} {n m : ℕ} {u w : ℝ → ℝ → Vec3 → ℝ}

lemma jm_NN (h : Jm u) (n : ℕ) : Measurable fun r => NN n (u r) := (jm_nn h n).lintegral_prod_right'

lemma jm_div (h : Jm u) : Jm fun t x v => u t x v / ang v :=
  Measurable.div h (measurable_ang.comp (measurable_snd.comp measurable_snd))

lemma jm_NI (h : Jm u) : Measurable fun r => NI (u r) := jm_NN (jm_div h) 1

lemma jm_add (h : Jm u) (h' : Jm w) : Jm fun t x v => u t x v + w t x v := Measurable.add h h'

lemma jm_sub (h : Jm u) (h' : Jm w) : Jm fun t x v => u t x v - w t x v := Measurable.sub h h'

lemma jm_smul (h : Jm u) (c : ℝ) : Jm fun t x v => c * u t x v := Measurable.const_mul h c

lemma jm_v (h : Jm u) : Jm fun t x v => v 0 * u t x v := (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2 0).mul h

lemma jm_sM : Jm fun _ _ => sM := measurable_sM.comp (by fun_prop)

lemma jm_Lop (h : Jm u) : Jm fun t x => Lop (u t x) := by
  have e : (fun t x => Lop (u t x)) = fun t x v => 2 * Gam sM (u t x) v := by funext t x v; exact Lop_eq _ _
  rw [e]; exact jm_smul (jm_Gam jm_sM h) 2

lemma tn_add (h : TN a T n u) (h' : TN a T n w) : TN a T n fun t x v => u t x v + w t x v := by
  refine ⟨jm_add h.1 h'.1, ?_⟩
  refine (lintegral_mono fun r => NN_add (pm_of_jm h.1 r) (pm_of_jm h'.1 r) n).trans_lt ?_
  rw [lintegral_add_left ((jm_NN h.1 n).const_mul _), lintegral_const_mul _ (jm_NN h.1 n), lintegral_const_mul _ (jm_NN h'.1 n)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h.2, ENNReal.mul_lt_top (by simp) h'.2⟩

lemma tn_smul (h : TN a T n u) (c : ℝ) : TN a T n fun t x v => c * u t x v := by
  refine ⟨jm_smul h.1 c, ?_⟩
  simp only [NN_smul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

lemma tn_sub (h : TN a T n u) (h' : TN a T n w) : TN a T n fun t x v => u t x v - w t x v := by
  have e : (fun t x v => u t x v - w t x v) = fun t x v => u t x v + (-1) * w t x v := by funext t x v; ring
  rw [e]; exact tn_add h (tn_smul h' _)

lemma tn_mono (hmn : m ≤ n) (h : TN a T n u) : TN a T m u := ⟨h.1, (lintegral_mono fun r => NN_mono hmn (u r)).trans_lt h.2⟩

lemma tn_v (h : TN a T (n + 2) u) : TN a T n fun t x v => v 0 * u t x v :=
  ⟨jm_v h.1, (lintegral_mono fun r => NN_v n (u r)).trans_lt h.2⟩

lemma ti_v (h : TN a T 1 u) : TI a T fun t x v => v 0 * u t x v := ⟨jm_v h.1, (lintegral_mono fun r => NI_v (u r)).trans_lt h.2⟩

lemma ti_of (h : TN a T 0 u) : TI a T u := ⟨h.1, (lintegral_mono fun r => NI_le (u r)).trans_lt h.2⟩

lemma ti_add (h : TI a T u) (h' : TI a T w) : TI a T fun t x v => u t x v + w t x v := by
  refine ⟨jm_add h.1 h'.1, ?_⟩
  refine (lintegral_mono fun r => NI_add (pm_of_jm h.1 r) (pm_of_jm h'.1 r)).trans_lt ?_
  rw [lintegral_add_left ((jm_NI h.1).const_mul _), lintegral_const_mul _ (jm_NI h.1), lintegral_const_mul _ (jm_NI h'.1)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h.2, ENNReal.mul_lt_top (by simp) h'.2⟩

lemma ti_smul (h : TI a T u) (c : ℝ) : TI a T fun t x v => c * u t x v := by
  refine ⟨jm_smul h.1 c, ?_⟩
  simp only [NI_smul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

lemma ti_sub (h : TI a T u) (h' : TI a T w) : TI a T fun t x v => u t x v - w t x v := by
  have e : (fun t x v => u t x v - w t x v) = fun t x v => u t x v + (-1) * w t x v := by funext t x v; ring
  rw [e]; exact ti_add h (ti_smul h' _)

/-- One factor of `Γ` is bounded by a multiple of `⟨v⟩^{-4}`. -/
lemma tn_Gam (hn : n ≤ 1) (hu : Jm u) (bu : ∃ B, ∀ t x, Dc B (u t x)) (hw : TN a T (n + 2) w) : TN a T n fun t x => Gam (u t x) (w t x) := by
  obtain ⟨C, hC, h⟩ := NN_Gam n hn
  obtain ⟨B, hB⟩ := bu
  refine ⟨jm_Gam hu hw.1, (lintegral_mono fun r => h B (u r) (w r) (hB r) (pm_of_jm hw.1 r)).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2

lemma ti_Gam (hu : Jm u) (bu : ∃ B, ∀ t x, Dc B (u t x)) (hw : TN a T 1 w) : TI a T fun t x => Gam (u t x) (w t x) := by
  obtain ⟨C, hC, h⟩ := NI_Gam_small
  obtain ⟨I, hI, hdc⟩ := dc_nn
  obtain ⟨B, hB⟩ := bu
  have b : ∀ r x, nn 1 (u r x) ≤ ENNReal.ofReal (Real.sqrt (I * B ^ 2) ^ 2) := fun r x => by
    rw [Real.sq_sqrt (by positivity)]; exact hdc 1 (by norm_num) B _ (hB r x)
  refine ⟨jm_Gam hu hw.1, (lintegral_mono fun r => h _ (u r) (w r) (pm_of_jm hu r) (pm_of_jm hw.1 r) (b r)).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2

lemma bd_sM : ∃ B, ∀ (_ : ℝ) (_ : ℝ), Dc B sM := by
  obtain ⟨K, -, h⟩ := dc_sM
  exact ⟨K, fun _ _ => h⟩

lemma tn_Lop (hn : n ≤ 1) (hw : TN a T (n + 2) w) : TN a T n fun t x => Lop (w t x) := by
  have e : (fun t x => Lop (w t x)) = fun t x v => 2 * Gam sM (w t x) v := by funext t x v; exact Lop_eq _ _
  rw [e]; exact tn_smul (tn_Gam hn jm_sM bd_sM hw) 2

lemma ti_Lop (hw : TN a T 1 w) : TI a T fun t x => Lop (w t x) := by
  have e : (fun t x => Lop (w t x)) = fun t x v => 2 * Gam sM (w t x) v := by funext t x v; exact Lop_eq _ _
  rw [e]; exact ti_smul (ti_Gam jm_sM bd_sM hw) 2

lemma tn_supp {R : ℝ} (hR : 0 ≤ R) (hs : ∀ t x v, R ≤ ‖v‖ → u t x v = 0) (h : TN a T 0 u) (n : ℕ) : TN a T n u := by
  refine ⟨h.1, (lintegral_mono fun r => NN_supp hR (hs r) n).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

lemma jm_SX (ε : ℝ) (h : Jm u) : Jm fun t => SX ε (u t) := by
  have hm : ∀ j, Measurable fun q : ℝ × Phase => ml (u q.1 q.2.1) j := fun j => by
    have h1 := jm_mg h (measurable_sM.mul (pg_pp j).1)
    have h2 := h1.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.1))
    have e : (fun q : ℝ × Phase => ml (u q.1 q.2.1) j) =
        (Function.uncurry fun t x => ∫ v, (sM * pp j) v * u t x v) ∘ fun q : ℝ × Phase => (q.1, q.2.1) := by
      funext q
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [Pi.mul_apply]; ring)
    rw [e]
    exact h2
  have hp : ∀ j, Measurable fun q : ℝ × Phase => pp j q.2.2 := fun j => (pg_pp j).1.comp (measurable_snd.comp measurable_snd)
  have hs : Measurable fun q : ℝ × Phase => sM q.2.2 := measurable_sM.comp (measurable_snd.comp measurable_snd)
  have t := fun i j => (hm i).mul (hp j)
  unfold Jm SX Sop
  exact hs.mul (((((((t 1 0).sub (t 0 1)).const_mul ε).add ((t 5 1).sub (t 1 5))).add ((t 6 2).sub (t 2 6))).add ((t 7 3).sub (t 3 7))).add
    ((t 8 4).sub (t 4 8)))

lemma tn_SX (ε : ℝ) (h : TN a T 0 u) : TN a T 0 fun t => SX ε (u t) := by
  obtain ⟨C, hC, hS⟩ := SX_nn ε
  refine ⟨jm_SX ε h.1, ?_⟩
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc a T)), NN 0 (u r) < ⊤ := ae_lt_top (jm_NN h.1 0) h.2.ne
  refine (lintegral_mono_ae (g := fun r => ENNReal.ofReal C * NN 0 (u r)) ?_).trans_lt ?_
  · filter_upwards [hae] with r hr
    exact hS (u r) (pm_of_jm h.1 r) hr
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

/-- The square of a function is integrable on the product. -/
lemma tn_sq (h : TN a T n u) : Integrable (fun q : ℝ × Phase => ang q.2.2 ^ n * u q.1 q.2.1 q.2.2 ^ 2) ((volume.restrict (Ioc a T)).prod volume) := by
  have hm : Measurable fun q : ℝ × Phase => ang q.2.2 ^ n * u q.1 q.2.1 q.2.2 ^ 2 :=
    ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const n).mul (Measurable.pow_const h.1 2)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => by have := ang_pos q.2.2; positivity),
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine lt_of_eq_of_lt (lintegral_congr fun r => ?_) h.2
  exact (NN_phase (pm_of_jm h.1 r) n).symm

lemma tn_mul (h : TN a T 0 u) (h' : TN a T 0 w) :
    Integrable (fun q : ℝ × Phase => u q.1 q.2.1 q.2.2 * w q.1 q.2.1 q.2.2) ((volume.restrict (Ioc a T)).prod volume) := by
  refine ((tn_sq h).add (tn_sq h')).mono' (Measurable.mul h.1 h'.1).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply, pow_zero, one_mul]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u q.1 q.2.1 q.2.2 + w q.1 q.2.1 q.2.2), sq_nonneg (u q.1 q.2.1 q.2.2 - w q.1 q.2.1 q.2.2),
    sq_nonneg (u q.1 q.2.1 q.2.2), sq_nonneg (w q.1 q.2.1 q.2.2)]

lemma tn_mul1 (h : TN a T 1 u) (h' : TI a T w) :
    Integrable (fun q : ℝ × Phase => u q.1 q.2.1 q.2.2 * w q.1 q.2.1 q.2.2) ((volume.restrict (Ioc a T)).prod volume) := by
  have h2 : TN a T 1 fun t x v => w t x v / ang v := ⟨jm_div h'.1, h'.2⟩
  refine ((tn_sq h).add (tn_sq h2)).mono' (Measurable.mul h.1 h'.1).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have hv := ang_pos q.2.2
  simp only [Pi.add_apply, pow_one]
  have e : u q.1 q.2.1 q.2.2 * w q.1 q.2.1 q.2.2 = ang q.2.2 * (u q.1 q.2.1 q.2.2 * (w q.1 q.2.1 q.2.2 / ang q.2.2)) := by field_simp
  rw [e, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_nonneg hv.le (sq_nonneg (u q.1 q.2.1 q.2.2 + w q.1 q.2.1 q.2.2 / ang q.2.2)),
    mul_nonneg hv.le (sq_nonneg (u q.1 q.2.1 q.2.2 - w q.1 q.2.1 q.2.2 / ang q.2.2)), mul_nonneg hv.le (sq_nonneg (u q.1 q.2.1 q.2.2)),
    mul_nonneg hv.le (sq_nonneg (w q.1 q.2.1 q.2.2 / ang q.2.2))]

/-- A weighted norm as a function of the time is integrable. -/
lemma tn_int (h : TN a T n u) (haT : a ≤ T) : IntervalIntegrable (fun r => (NN n (u r)).toReal) volume a T := by
  rw [intervalIntegrable_iff, uIoc_of_le haT]
  exact integrable_toReal_of_lintegral_ne_top (jm_NN h.1 n).aemeasurable h.2.ne

/-! ### `Γ` of functions that are integrals in the time -/

section Time

variable {t : ℝ} (hat : a ≤ t) {h₁ h₁' h₂ h₂' : ℝ → Vec3 → ℝ} {K : ℝ} (hK : 0 ≤ K)
  (m₁ : Measurable (Function.uncurry h₁)) (m₁' : Measurable (Function.uncurry h₁'))
  (m₂ : Measurable (Function.uncurry h₂)) (m₂' : Measurable (Function.uncurry h₂'))
  (b₁ : ∀ r v, |h₁ r v| ≤ K * ang v) (b₁' : ∀ r v, |h₁' r v| ≤ K * ang v)
  (b₂ : ∀ r v, |h₂ r v| ≤ K * ang v) (b₂' : ∀ r v, |h₂' r v| ≤ K * ang v)
  (e₁ : ∀ v, ∀ r ∈ Icc a t, h₁ r v = h₁ a v + ∫ q in a..r, h₁' q v) (e₂ : ∀ v, ∀ r ∈ Icc a t, h₂ r v = h₂ a v + ∫ q in a..r, h₂' q v)

include hat m₁' b₁' in

omit hat in
lemma ii_bd (v : Vec3) (r : ℝ) : IntervalIntegrable (fun q => h₁' q v) volume a r := by
  have hm : Measurable fun q => h₁' q v := m₁'.comp (by fun_prop : Measurable fun q : ℝ => (q, v))
  rw [intervalIntegrable_iff]
  exact Integrable.mono' (g := fun _ => K * ang v) (integrableOn_const (by simp [uIoc])) hm.aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact b₁' q v)

include hat hK m₁ m₁' m₂ m₂' b₁ b₁' b₂ b₂' e₁ e₂

lemma gp_time (v : Vec3) : IntervalIntegrable (fun r => gp (h₁' r) (h₂ r) v + gp (h₁ r) (h₂' r) v) volume a t ∧
    gp (h₁ t) (h₂ t) v = gp (h₁ a) (h₂ a) v + ∫ r in a..t, (gp (h₁' r) (h₂ r) v + gp (h₁ r) (h₂' r) v) := by
  have sl : ∀ {h : ℝ → Vec3 → ℝ}, Measurable (Function.uncurry h) → ∀ r, Measurable (h r) := fun hm r => hm.comp measurable_prodMk_left
  have pg : ∀ {h : ℝ → Vec3 → ℝ}, Measurable (Function.uncurry h) → (∀ r v, |h r v| ≤ K * ang v) → ∀ r, Pg 1 (h r) := fun hm hb r =>
    ⟨sl hm r, K, fun v => by rw [pow_one]; exact hb r v⟩
  have P1 := pg m₁ b₁
  have P1' := pg m₁' b₁'
  have P2 := pg m₂ b₂
  have P2' := pg m₂' b₂'
  have mk := ker_meas v
  have mv := meas_vP v
  have mw := meas_wP v
  have jv : ∀ {h : ℝ → Vec3 → ℝ}, Measurable (Function.uncurry h) → Measurable fun q : ℝ × (Vec3 × Sphere2) => h q.1 (vPost v q.2.1 q.2.2.1) := fun hm =>
    hm.comp (measurable_fst.prodMk (mv.comp measurable_snd))
  have jw : ∀ {h : ℝ → Vec3 → ℝ}, Measurable (Function.uncurry h) → Measurable fun q : ℝ × (Vec3 × Sphere2) => h q.1 (wPost v q.2.1 q.2.2.1) := fun hm =>
    hm.comp (measurable_fst.prodMk (mw.comp measurable_snd))
  have key := ac_bilin (μ := (volume : Measure Vec3).prod sphereProb) hat (u := fun r p => ‖v - p.1‖ * sM p.1 * h₁ r (vPost v p.1 p.2.1))
    (u' := fun r p => ‖v - p.1‖ * sM p.1 * h₁' r (vPost v p.1 p.2.1)) (w := fun r p => h₂ r (wPost v p.1 p.2.1))
    (w' := fun r p => h₂' r (wPost v p.1 p.2.1)) (Eventually.of_forall fun p r hr => ⟨(ii_bd m₁' b₁' _ r).const_mul _, by
      rw [intervalIntegral.integral_const_mul, e₁ _ r hr]; ring⟩) (Eventually.of_forall fun p r hr => ⟨ii_bd m₂' b₂' _ r, e₂ _ r hr⟩) ?_
    ((gI_int (P1 a) (P2 a) v).congr (Eventually.of_forall fun p => by simp only [gI]; ring))
  · obtain ⟨-, k2, k3⟩ := key
    have e3 : ∀ r, ∫ p, (‖v - p.1‖ * sM p.1 * h₁' r (vPost v p.1 p.2.1) * h₂ r (wPost v p.1 p.2.1) +
        ‖v - p.1‖ * sM p.1 * h₁ r (vPost v p.1 p.2.1) * h₂' r (wPost v p.1 p.2.1)) ∂(volume : Measure Vec3).prod sphereProb =
          gp (h₁' r) (h₂ r) v + gp (h₁ r) (h₂' r) v := by
      intro r
      rw [gp_gI (P1' r) (P2 r), gp_gI (P1 r) (P2' r), ← integral_add (gI_int (P1' r) (P2 r) v) (gI_int (P1 r) (P2' r) v)]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only [gI]; ring)
    have e4 : ∀ r, ∫ p, ‖v - p.1‖ * sM p.1 * h₁ r (vPost v p.1 p.2.1) * h₂ r (wPost v p.1 p.2.1) ∂(volume : Measure Vec3).prod sphereProb =
        gp (h₁ r) (h₂ r) v := by
      intro r
      rw [gp_gI (P1 r) (P2 r)]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only [gI]; ring)
    simp only [e3] at k2 k3
    have := k3 a ⟨le_rfl, hat⟩ t ⟨hat, le_rfl⟩
    rw [e4, e4] at this
    exact ⟨k2, this⟩
  · have hdom : Integrable (fun q : ℝ × (Vec3 × Sphere2) => 1 * (2 * (2 * (K * K) * ang v ^ (1 + 1 + 1)) * (ang q.2.1 ^ (1 + 1 + 1) * sM q.2.1)))
        ((volume.restrict (Ioc a t)).prod ((volume : Measure Vec3).prod sphereProb)) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) (((sM_int (1 + 1 + 1)).const_mul (2 * (2 * (K * K) * ang v ^ (1 + 1 + 1)))).comp_fst sphereProb)
    have mk' : Measurable fun q : ℝ × (Vec3 × Sphere2) => ‖v - q.2.1‖ * sM q.2.1 := mk.comp measurable_snd
    refine hdom.mono' (((mk'.mul (jv m₁')).mul (jw m₂)).add ((mk'.mul (jv m₁)).mul (jw m₂'))).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have a1 := gI_le hK hK (k := 1) (l := 1) (fun v => by rw [pow_one]; exact b₁' q.1 v) (fun v => by rw [pow_one]; exact b₂ q.1 v) v q.2
    have a2 := gI_le hK hK (k := 1) (l := 1) (fun v => by rw [pow_one]; exact b₁ q.1 v) (fun v => by rw [pow_one]; exact b₂' q.1 v) v q.2
    rw [Real.norm_eq_abs]
    have e : ‖v - q.2.1‖ * sM q.2.1 * h₁' q.1 (vPost v q.2.1 q.2.2.1) * h₂ q.1 (wPost v q.2.1 q.2.2.1) +
        ‖v - q.2.1‖ * sM q.2.1 * h₁ q.1 (vPost v q.2.1 q.2.2.1) * h₂' q.1 (wPost v q.2.1 q.2.2.1) =
        gI (h₁' q.1) (h₂ q.1) v q.2 + gI (h₁ q.1) (h₂' q.1) v q.2 := by simp only [gI]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    ring

omit m₂ m₂' b₂ b₂' e₂ in
lemma ls_time (v : Vec3) : IntervalIntegrable (fun r => ls (h₁' r) v) volume a t ∧ ∀ r ∈ Icc a t, ls (h₁ r) v = ls (h₁ a) v + ∫ q in a..r, ls (h₁' q) v := by
  have sl : ∀ {h : ℝ → Vec3 → ℝ}, Measurable (Function.uncurry h) → ∀ r, Measurable (h r) := fun hm r => hm.comp measurable_prodMk_left
  have P1 : ∀ r, Pg 1 (h₁ r) := fun r => ⟨sl m₁ r, K, fun v => by rw [pow_one]; exact b₁ r v⟩
  have mk : Measurable fun w => ‖v - w‖ * sM w := (by fun_prop : Measurable fun w => ‖v - w‖).mul measurable_sM
  have key := ac_bilin (μ := (volume : Measure Vec3)) hat (u := fun r p => ‖v - p‖ * sM p * h₁ r p)
    (u' := fun r p => ‖v - p‖ * sM p * h₁' r p) (w := fun _ _ => 1) (w' := fun _ _ => 0)
    (Eventually.of_forall fun p r hr => ⟨(ii_bd m₁' b₁' _ r).const_mul _, by
      rw [intervalIntegral.integral_const_mul, e₁ _ r hr]; ring⟩) (Eventually.of_forall fun p r hr => ⟨by simp, by simp⟩) ?_
    ((lI_int (P1 a) v).congr (Eventually.of_forall fun p => by simp only [mul_one]))
  · obtain ⟨-, k2, k3⟩ := key
    simp only [mul_one, mul_zero, add_zero] at k2 k3
    exact ⟨k2, fun r hr => k3 a ⟨le_rfl, hat⟩ r hr⟩
  · have hdom : Integrable (fun q : ℝ × Vec3 => 1 * ((2 * ang v * K) * (ang q.2 ^ (1 + 1) * sM q.2))) ((volume.restrict (Ioc a t)).prod volume) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) ((sM_int (1 + 1)).const_mul (2 * ang v * K))
    have mk' : Measurable fun q : ℝ × Vec3 => ‖v - q.2‖ * sM q.2 := mk.comp measurable_snd
    have mh : Measurable fun q : ℝ × Vec3 => h₁' q.1 q.2 := m₁'
    refine hdom.mono' (((mk'.mul mh).mul measurable_const).add ((mk'.mul (m₁ : Measurable fun q : ℝ × Vec3 => h₁ q.1 q.2)).mul measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    have hs := sM_pos q.2
    have hv := ang_pos v
    have hw := ang_pos q.2
    simp only [mul_one, mul_zero, add_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - q.2‖ * sM q.2)]
    calc _ ≤ 2 * ang v * ang q.2 * sM q.2 * (K * ang q.2) := by gcongr; exacts [dist_le v q.2, b₁' q.1 q.2]
      _ = _ := by ring

/-- `Γ` of two functions that are integrals in the time. -/
theorem Gam_time (v : Vec3) : IntervalIntegrable (fun r => Gam (h₁' r) (h₂ r) v + Gam (h₁ r) (h₂' r) v) volume a t ∧
    Gam (h₁ t) (h₂ t) v = Gam (h₁ a) (h₂ a) v + ∫ r in a..t, (Gam (h₁' r) (h₂ r) v + Gam (h₁ r) (h₂' r) v) := by
  obtain ⟨g1, g2⟩ := gp_time hat hK m₁ m₁' m₂ m₂' b₁ b₁' b₂ b₂' e₁ e₂ v
  obtain ⟨l1, l2⟩ := ls_time hat hK m₁ m₁' b₁ b₁' e₁ v
  obtain ⟨l3, l4⟩ := ls_time hat hK m₂ m₂' b₂ b₂' e₂ v
  obtain ⟨p1, p2⟩ := prod_ftc hat (ii_bd m₁' b₁' v t) l3 (e₁ v) l4
  obtain ⟨p3, p4⟩ := prod_ftc hat (ii_bd m₂' b₂' v t) l1 (e₂ v) l2
  have hi := g1.sub ((p1.add p3).const_mul (1 / 2))
  have e : ∀ r, gp (h₁' r) (h₂ r) v + gp (h₁ r) (h₂' r) v - 1 / 2 * (h₁' r v * ls (h₂ r) v + h₁ r v * ls (h₂' r) v +
      (h₂' r v * ls (h₁ r) v + h₂ r v * ls (h₁' r) v)) = Gam (h₁' r) (h₂ r) v + Gam (h₁ r) (h₂' r) v := fun r => by
    rw [Gam_eq, Gam_eq]; ring
  refine ⟨hi.congr fun r _ => e r, ?_⟩
  rw [← intervalIntegral.integral_congr fun r _ => e r, intervalIntegral.integral_sub g1 ((p1.add p3).const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add p1 p3, Gam_eq, Gam_eq, g2, p2, p4]
  ring

end Time

/-! ### The supremum in `x` -/

/-- The supremum of a function on the line is bounded by the square integrals of the function and of its derivative. -/
lemma sob1 {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (mf' : Measurable f') (i1 : Integrable fun x => f x ^ 2) (i2 : Integrable fun x => f' x ^ 2)
    (x : ℝ) : f x ^ 2 ≤ (∫ y, f y ^ 2) + ∫ y, f' y ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hb : ∀ y, |2 * f y * f' y| ≤ f y ^ 2 + f' y ^ 2 := fun y => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f y + f' y), sq_nonneg (f y - f' y)]
  have i12 := i1.add i2
  have i3 : Integrable fun y => 2 * f y * f' y :=
    i12.mono' ((cf.measurable.const_mul 2).mul mf').aestronglyMeasurable (Eventually.of_forall hb)
  have d2 : ∀ y, HasDerivAt (fun y => f y ^ 2) (2 * f y * f' y) y := fun y => ((hd y).pow 2).congr_deriv (by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have h0 : Tendsto (fun y => f y ^ 2) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) (fun y _ => d2 y) i3.integrableOn i1.integrableOn
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => d2 y) i3.integrableOn h0
  rw [sub_zero] at h1
  rw [← h1, ← integral_add i1 i2]
  calc _ ≤ ∫ y in Iic x, (f y ^ 2 + f' y ^ 2) := setIntegral_mono i3.integrableOn i12.integrableOn fun y => (le_abs_self _).trans (hb y)
    _ ≤ _ := setIntegral_le_integral i12 (Eventually.of_forall fun y => by simp only [Pi.zero_apply]; positivity)

end DiffusionWaves.FB.EN
