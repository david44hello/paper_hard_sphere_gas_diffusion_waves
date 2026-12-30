-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxA

public import DiffusionWaves.Kinetic.EnergyAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# Weighted norms of functions of `(x, v)`
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- `∫∫ ⟨v⟩^m u² dv dx`. -/
noncomputable def NN (m : ℕ) (u : ℝ → Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ x, nn m (u x)

/-- `∫∫ ⟨v⟩^{-1} u² dv dx`. -/
noncomputable def NI (u : ℝ → Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ x, ni (u x)

/-- Joint measurability. -/
def Pm (u : ℝ → Vec3 → ℝ) : Prop := Measurable fun z : Phase => u z.1 z.2

variable {u w : ℝ → Vec3 → ℝ} {m n : ℕ}

lemma Pm.slice (h : Pm u) (x : ℝ) : Measurable (u x) :=
  Measurable.comp (g := fun z : Phase => u z.1 z.2) h (by fun_prop : Measurable fun v : Vec3 => ((x, v) : Phase))

lemma Pm.add (h : Pm u) (h' : Pm w) : Pm fun x v => u x v + w x v := Measurable.add h h'

lemma Pm.sub (h : Pm u) (h' : Pm w) : Pm fun x v => u x v - w x v := Measurable.sub h h'

lemma Pm.smul (h : Pm u) (c : ℝ) : Pm fun x v => c * u x v := Measurable.const_mul h c

lemma Pm.wt (h : Pm u) {φ : Vec3 → ℝ} (hφ : Measurable φ) : Pm fun x v => φ v * u x v := (hφ.comp measurable_snd).mul h

lemma phase_meas (h : Pm u) (m : ℕ) : Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ m * u z.1 z.2 ^ 2) :=
  (((measurable_ang.comp measurable_snd).pow_const m).mul (Measurable.pow_const h 2)).ennreal_ofReal

lemma nn_slice (h : Pm u) (m : ℕ) : Measurable fun x => nn m (u x) := (phase_meas h m).lintegral_prod_right'

lemma pm_div (h : Pm u) : Pm fun x v => u x v / ang v := Measurable.div h (measurable_ang.comp measurable_snd)

lemma ni_slice (h : Pm u) : Measurable fun x => ni (u x) := nn_slice (pm_div h) 1

lemma NN_phase (h : Pm u) (m : ℕ) : NN m u = ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ m * u z.1 z.2 ^ 2) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (phase_meas h m).aemeasurable]
  rfl

lemma NN_ae (h : Pm u) (hf : NN m u < ⊤) : ∀ᵐ x, nn m (u x) < ⊤ := ae_lt_top (nn_slice h m) hf.ne

lemma NI_ae (h : Pm u) (hf : NI u < ⊤) : ∀ᵐ x, ni (u x) < ⊤ := ae_lt_top (ni_slice h) hf.ne

lemma NN_real (h : Pm u) (hf : NN m u < ⊤) : Integrable (fun x => (nn m (u x)).toReal) ∧ ∫ x, (nn m (u x)).toReal = (NN m u).toReal :=
  ⟨integrable_toReal_of_lintegral_ne_top (nn_slice h m).aemeasurable hf.ne, integral_toReal (nn_slice h m).aemeasurable (NN_ae h hf)⟩

lemma NI_real (h : Pm u) (hf : NI u < ⊤) : Integrable (fun x => (ni (u x)).toReal) ∧ ∫ x, (ni (u x)).toReal = (NI u).toReal :=
  ⟨integrable_toReal_of_lintegral_ne_top (ni_slice h).aemeasurable hf.ne, integral_toReal (ni_slice h).aemeasurable (NI_ae h hf)⟩

lemma NN_mono (hmn : m ≤ n) (u : ℝ → Vec3 → ℝ) : NN m u ≤ NN n u := lintegral_mono fun x => nn_mono hmn (u x)

lemma NI_le (u : ℝ → Vec3 → ℝ) : NI u ≤ NN 0 u := lintegral_mono fun x => ni_le (u x)

lemma NN_add (h : Pm u) (h' : Pm w) (m : ℕ) : NN m (fun x v => u x v + w x v) ≤ 2 * NN m u + 2 * NN m w := by
  unfold NN
  rw [← lintegral_const_mul _ (nn_slice h m), ← lintegral_const_mul _ (nn_slice h' m), ← lintegral_add_left ((nn_slice h m).const_mul _)]
  exact lintegral_mono fun x => nn_add m (h.slice x) (h'.slice x)

lemma NI_add (h : Pm u) (h' : Pm w) : NI (fun x v => u x v + w x v) ≤ 2 * NI u + 2 * NI w := by
  unfold NI
  rw [← lintegral_const_mul _ (ni_slice h), ← lintegral_const_mul _ (ni_slice h'), ← lintegral_add_left ((ni_slice h).const_mul _)]
  exact lintegral_mono fun x => ni_add (h.slice x) (h'.slice x)

lemma NN_smul (c : ℝ) (u : ℝ → Vec3 → ℝ) (m : ℕ) : NN m (fun x v => c * u x v) = ENNReal.ofReal (c ^ 2) * NN m u := by
  unfold NN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => nn_smul m c (u x)

lemma NI_smul (c : ℝ) (u : ℝ → Vec3 → ℝ) : NI (fun x v => c * u x v) = ENNReal.ofReal (c ^ 2) * NI u := by
  unfold NI
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => ni_smul c (u x)

lemma NN_add_lt (h : Pm u) (h' : Pm w) (f : NN m u < ⊤) (f' : NN m w < ⊤) : NN m (fun x v => u x v + w x v) < ⊤ :=
  (NN_add h h' m).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) f, ENNReal.mul_lt_top (by simp) f'⟩)

lemma NN_smul_lt (c : ℝ) (f : NN m u < ⊤) : NN m (fun x v => c * u x v) < ⊤ := by
  rw [NN_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f

lemma NN_sub_lt (h : Pm u) (h' : Pm w) (f : NN m u < ⊤) (f' : NN m w < ⊤) : NN m (fun x v => u x v - w x v) < ⊤ := by
  have e : (fun x v => u x v - w x v) = fun x v => u x v + (-1) * w x v := by funext x v; ring
  rw [e]; exact NN_add_lt h (h'.smul _) f (NN_smul_lt _ f')

/-- The weight `v₁` costs two powers of `⟨v⟩`. -/
lemma NN_v (m : ℕ) (u : ℝ → Vec3 → ℝ) : NN m (fun x v => v 0 * u x v) ≤ NN (m + 2) u := by
  refine lintegral_mono fun x => lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h0 := ang_pos v
  have h1 : v 0 ^ 2 ≤ ang v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (co_le v 0) 2
  calc _ = ang v ^ m * (v 0 ^ 2 * u x v ^ 2) := by ring
    _ ≤ ang v ^ m * (ang v ^ 2 * u x v ^ 2) := by gcongr
    _ = _ := by ring

lemma NI_v (u : ℝ → Vec3 → ℝ) : NI (fun x v => v 0 * u x v) ≤ NN 1 u := by
  refine lintegral_mono fun x => lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h0 := ang_pos v
  have h1 : (v 0 / ang v) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_div, abs_of_pos h0]
    exact pow_le_one₀ (by positivity) ((div_le_one h0).mpr (co_le v 0))
  calc _ = ang v ^ 1 * ((v 0 / ang v) ^ 2 * u x v ^ 2) := by ring
    _ ≤ ang v ^ 1 * (1 * u x v ^ 2) := by gcongr
    _ = _ := by ring

/-- A function that is zero for large `v`. -/
lemma NN_supp {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x v, R ≤ ‖v‖ → u x v = 0) (m : ℕ) : NN m u ≤ ENNReal.ofReal ((1 + R) ^ m) * NN 0 u := by
  unfold NN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 := ang_pos v
  by_cases hv : R ≤ ‖v‖
  · rw [hs x v hv]; simp
  · push Not at hv
    have h1 : ang v ≤ 1 + R := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [ang_sq]
      nlinarith [norm_nonneg v]
    rw [pow_zero, one_mul]
    gcongr

/-! ### Integrals over the phase space -/

lemma phase_int (h : Pm u) (hf : NN m u < ⊤) : Integrable (fun z : Phase => ang z.2 ^ m * u z.1 z.2 ^ 2) volume := by
  refine ⟨(((measurable_ang.comp measurable_snd).pow_const m).mul (Measurable.pow_const h 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by have := ang_pos z.2; positivity), ← NN_phase h]
  exact hf

lemma phase_int0 (h : Pm u) (hf : NN 0 u < ⊤) : Integrable (fun z : Phase => u z.1 z.2 ^ 2) volume := by
  simpa using phase_int h hf

lemma phase_real (h : Pm u) (m : ℕ) : ∫ z : Phase, ang z.2 ^ m * u z.1 z.2 ^ 2 = (NN m u).toReal := by
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := (volume : Measure Phase)) (f := fun z => ang z.2 ^ m * u z.1 z.2 ^ 2)
    (Eventually.of_forall fun z => by have := ang_pos z.2; positivity)
    (((measurable_ang.comp measurable_snd).pow_const m).mul (Measurable.pow_const h 2)).aestronglyMeasurable
  rw [h1, NN_phase h]

lemma phase_real0 (h : Pm u) : ∫ z : Phase, u z.1 z.2 ^ 2 = (NN 0 u).toReal := by
  rw [← phase_real h 0]; simp

lemma pmul_int0 (h : Pm u) (h' : Pm w) (f : NN 0 u < ⊤) (f' : NN 0 w < ⊤) : Integrable (fun z : Phase => u z.1 z.2 * w z.1 z.2) volume := by
  refine ((phase_int0 h f).add (phase_int0 h' f')).mono' (Measurable.mul h h').aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u z.1 z.2 + w z.1 z.2), sq_nonneg (u z.1 z.2 - w z.1 z.2), sq_nonneg (u z.1 z.2), sq_nonneg (w z.1 z.2)]

lemma pmul_int (h : Pm u) (h' : Pm w) (f : NN 1 u < ⊤) (f' : NI w < ⊤) : Integrable (fun z : Phase => u z.1 z.2 * w z.1 z.2) volume := by
  have i1 := phase_int h f
  have i2 := phase_int (m := 1) (pm_div h') f'
  refine (i1.add i2).mono' (Measurable.mul h h').aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hv := ang_pos z.2
  simp only [Pi.add_apply, pow_one]
  rw [Real.norm_eq_abs, abs_le]
  have e : u z.1 z.2 * w z.1 z.2 = ang z.2 * (u z.1 z.2 * (w z.1 z.2 / ang z.2)) := by field_simp
  rw [e]
  constructor <;> nlinarith [mul_nonneg hv.le (sq_nonneg (u z.1 z.2 + w z.1 z.2 / ang z.2)),
    mul_nonneg hv.le (sq_nonneg (u z.1 z.2 - w z.1 z.2 / ang z.2)), mul_nonneg hv.le (sq_nonneg (u z.1 z.2)),
    mul_nonneg hv.le (sq_nonneg (w z.1 z.2 / ang z.2))]

/-- The integral of a product is bounded by the two norms, with a parameter. -/
lemma cs_phase (h : Pm u) (h' : Pm w) (f : NN 0 u < ⊤) (f' : NN 0 w < ⊤) {t : ℝ} (ht : 0 < t) :
    |∫ z : Phase, u z.1 z.2 * w z.1 z.2| ≤ t * (NN 0 u).toReal + (NN 0 w).toReal / (4 * t) := by
  have i1 := phase_int0 h f
  have i2 := phase_int0 h' f'
  rw [← phase_real0 h, ← phase_real0 h', ← integral_const_mul, ← integral_div, ← integral_add (i1.const_mul t) (i2.div_const (4 * t)),
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((i1.const_mul t).add (i2.div_const (4 * t))) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  set x := u z.1 z.2
  set y := w z.1 z.2
  have e : t * x ^ 2 + y ^ 2 / (4 * t) - x * y = (2 * t * x - y) ^ 2 / (4 * t) := by field_simp; ring
  have e' : t * x ^ 2 + y ^ 2 / (4 * t) + x * y = (2 * t * x + y) ^ 2 / (4 * t) := by field_simp; ring
  have p1 : 0 ≤ (2 * t * x - y) ^ 2 / (4 * t) := by positivity
  have p2 : 0 ≤ (2 * t * x + y) ^ 2 / (4 * t) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The integral of a product is bounded by the product of the two norms. -/
lemma cs_phase' (h : Pm u) (h' : Pm w) (f : NN 0 u < ⊤) (f' : NN 0 w < ⊤) :
    |∫ z : Phase, u z.1 z.2 * w z.1 z.2| ≤ Real.sqrt (NN 0 u).toReal * Real.sqrt (NN 0 w).toReal := by
  set a := (NN 0 u).toReal with ha
  set b := (NN 0 w).toReal with hb
  have a0 : 0 ≤ a := ENNReal.toReal_nonneg
  have b0 : 0 ≤ b := ENNReal.toReal_nonneg
  set I := |∫ z : Phase, u z.1 z.2 * w z.1 z.2| with hI
  have I0 : 0 ≤ I := abs_nonneg _
  have key : ∀ t > 0, I ≤ t * a + b / (4 * t) := fun t ht => cs_phase h h' f f' ht
  rw [← Real.sqrt_mul a0]
  refine Real.le_sqrt_of_sq_le ?_
  rcases a0.eq_or_lt with h0 | h0
  · rw [← h0] at key ⊢
    rw [zero_mul]
    by_contra hne
    push Not at hne
    have hIp : 0 < I := by
      rcases I0.eq_or_lt with h1 | h1
      · rw [← h1] at hne; simp at hne
      · exact h1
    have := key ((b + 1) / I) (by positivity)
    rw [mul_zero, zero_add] at this
    have e : b / (4 * ((b + 1) / I)) = b * I / (4 * (b + 1)) := by field_simp
    rw [e, le_div_iff₀ (by positivity)] at this
    nlinarith
  · rcases I0.eq_or_lt with h1 | h1
    · rw [← h1, zero_pow two_ne_zero]; positivity
    · have := key (I / (2 * a)) (by positivity)
      have e : I / (2 * a) * a + b / (4 * (I / (2 * a))) = I / 2 + a * b / (2 * I) := by field_simp; ring
      rw [e] at this
      have h2 : I / 2 ≤ a * b / (2 * I) := by linarith
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith

lemma sqrt_ang_meas : Measurable fun v : Vec3 => Real.sqrt (ang v) := measurable_ang.sqrt

lemma NN_sqrt (u : ℝ → Vec3 → ℝ) : NN 0 (fun x v => Real.sqrt (ang v) * u x v) = NN 1 u := by
  refine lintegral_congr fun x => lintegral_congr fun v => ?_
  rw [mul_pow, Real.sq_sqrt (ang_pos v).le, pow_zero, one_mul, pow_one]

/-- The integral of a product is bounded by the norms with the weights `⟨v⟩` and `⟨v⟩^{-1}`. -/
lemma cs_phase1 (h : Pm u) (h' : Pm w) (f : NN 1 u < ⊤) (f' : NI w < ⊤) {t : ℝ} (ht : 0 < t) :
    |∫ z : Phase, u z.1 z.2 * w z.1 z.2| ≤ t * (NN 1 u).toReal + (NI w).toReal / (4 * t) := by
  have e1 := NN_sqrt u
  have e2 : NN 0 (fun x v => Real.sqrt (ang v) * (w x v / ang v)) = NI w := NN_sqrt fun x v => w x v / ang v
  have h1 := cs_phase (h.wt sqrt_ang_meas) ((pm_div h').wt sqrt_ang_meas) (by rw [e1]; exact f) (by rw [e2]; exact f') ht
  rw [e1, e2] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h0 := ang_pos z.2
  have h2 := Real.mul_self_sqrt h0.le
  simp only
  calc _ = ang z.2 * (u z.1 z.2 * (w z.1 z.2 / ang z.2)) := by field_simp
    _ = Real.sqrt (ang z.2) * Real.sqrt (ang z.2) * (u z.1 z.2 * (w z.1 z.2 / ang z.2)) := by rw [h2]
    _ = _ := by ring

/-- An integral over the phase space is an integral over `v` and then over `x`. -/
lemma phase_fub {F : Phase → ℝ} (hF : Integrable F volume) : Integrable (fun x : ℝ => ∫ v : Vec3, F (x, v)) ∧
    ∫ z, F z = ∫ x : ℝ, ∫ v : Vec3, F (x, v) := by
  rw [Measure.volume_eq_prod] at hF ⊢
  exact ⟨hF.integral_prod_left, integral_prod _ hF⟩

/-! ### The norms in the statement -/

lemma psq0_eq (h : Pm u) : psq 0 u = (NN 0 u).toReal := by
  rw [← phase_real0 h]; unfold psq; simp

lemma nuM_meas : Measurable nuM := LinInv.measurable_nu

lemma psq1 : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : ℝ → Vec3 → ℝ, Pm u → NN 1 u < ⊤ →
    c * (NN 1 u).toReal ≤ psq 1 u ∧ psq 1 u ≤ C * (NN 1 u).toReal := by
  obtain ⟨c, hc, hl⟩ := nu_lower
  obtain ⟨C, hC, hu⟩ := nu_upper
  refine ⟨c, hc, C, hC, fun u h f => ?_⟩
  have i1 := phase_int h f
  have i2 : Integrable (fun z : Phase => nuM z.2 ^ 1 * u z.1 z.2 ^ 2) volume := by
    refine (i1.const_mul C).mono' (((nuM_meas.comp measurable_snd).pow_const 1).mul (Measurable.pow_const h 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have := LinInv.nu_pos z.2
    have h1 := hu z.2
    unfold nuM
    rw [Real.norm_of_nonneg (by positivity), pow_one, pow_one, ← mul_assoc]
    gcongr
  rw [← phase_real h 1]
  unfold psq
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono (i1.const_mul c) i2 fun z => ?_
    simp only [pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl z.2) (sq_nonneg _)
  · refine integral_mono i2 (i1.const_mul C) fun z => ?_
    simp only [pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu z.2) (sq_nonneg _)

lemma vsq1 : ∃ c > (0 : ℝ), ∀ h : Vec3 → ℝ, Measurable h → nn 1 h < ⊤ → c * (nn 1 h).toReal ≤ vsq 1 h := by
  obtain ⟨c, hc, hl⟩ := nu_lower
  obtain ⟨C, hC, hu⟩ := nu_upper
  refine ⟨c, hc, fun h hm f => ?_⟩
  have i1 := nn_int hm f
  have i2 : Integrable (fun v => nuM v ^ 1 * h v ^ 2) volume := by
    refine (i1.const_mul C).mono' ((nuM_meas.pow_const 1).mul (hm.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have := LinInv.nu_pos z
    have h1 := hu z
    unfold nuM
    rw [Real.norm_of_nonneg (by positivity), pow_one, pow_one, ← mul_assoc]
    gcongr
  rw [nn_real hm]
  unfold vsq
  rw [← integral_const_mul]
  refine integral_mono (i1.const_mul c) i2 fun z => ?_
  simp only [pow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl z) (sq_nonneg _)

end DiffusionWaves.FB.EN
