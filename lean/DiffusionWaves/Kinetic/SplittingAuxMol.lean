-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxAvg

import Mathlib.Tactic

import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Averages and the convolution in `x` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Bounded measurable functions -/

/-- `G` is measurable and bounded. -/
def Bd (G : STV → ℝ) : Prop := Measurable G ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |G z| ≤ A

lemma Bd.add {F G : STV → ℝ} (hF : Bd F) (hG : Bd G) : Bd (fun z => F z + G z) := by
  obtain ⟨hF, A, hA, h⟩ := hF
  obtain ⟨hG, B, hB, h'⟩ := hG
  exact ⟨hF.add hG, A + B, add_nonneg hA hB, fun z => (abs_add_le _ _).trans (add_le_add (h z) (h' z))⟩

lemma Bd.neg {F : STV → ℝ} (hF : Bd F) : Bd (fun z => -F z) := by
  obtain ⟨hF, A, hA, h⟩ := hF
  exact ⟨hF.neg, A, hA, fun z => by rw [abs_neg]; exact h z⟩

lemma Bd.sub {F G : STV → ℝ} (hF : Bd F) (hG : Bd G) : Bd (fun z => F z - G z) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

lemma Bd.opR {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) {G : STV → ℝ} (hG : Bd G) : Bd (opR k G) := by
  obtain ⟨hG, A, hA, h⟩ := hG
  obtain ⟨D, hD, h1⟩ := opR_bdd hk hG h
  exact ⟨opR_meas hk.meas hG, D, hD, h1⟩

lemma opR_int {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) {G : STV → ℝ} (hG : Bd G) (z : STV) :
    Integrable fun w => k z.2.2 w * G (z.1, z.2.1, w) := by
  obtain ⟨hG, A, hA, h⟩ := hG
  have h1 := sec_meas hk.meas z.2.2
  have h2 : Measurable fun w : Vec3 => G (z.1, z.2.1, w) := hG.comp (by fun_prop)
  refine box_int (B := B) (C := Cb * A) (h1.mul h2) (fun w => ?_) fun w hw => by rw [hk.supp _ _ (Or.inr hw), zero_mul]
  rw [abs_mul]; exact mul_le_mul (hk.bdd _ _) (h _) (abs_nonneg _) hk.nonneg

lemma opR_add {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) {F G : STV → ℝ} (hF : Bd F) (hG : Bd G) (z : STV) :
    opR k (fun y => F y + G y) z = opR k F z + opR k G z := by
  unfold opR
  rw [← integral_add (opR_int hk hF z) (opR_int hk hG z)]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_add _ _ _)

lemma opR_neg {k : Vec3 → Vec3 → ℝ} (F : STV → ℝ) (z : STV) : opR k (fun y => -F y) z = -opR k F z := by
  unfold opR
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_neg _ _)

lemma opR_sub {B Cb : ℝ} {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) {F G : STV → ℝ} (hF : Bd F) (hG : Bd G) (z : STV) :
    opR k (fun y => F y - G y) z = opR k F z - opR k G z := by
  have h := opR_add hk hF hG.neg z
  rw [opR_neg] at h
  simpa only [sub_eq_add_neg] using h

/-! ### The integral along the paths -/

lemma duh_int {q : STV → ℝ} (hq : Bd q) (a : ℝ) (z : STV) :
    IntegrableOn (fun r => Real.exp (-(nuM z.2.2 * (z.1 - r))) * q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)) (Ioc a z.1) := by
  obtain ⟨hq, A, hA, h⟩ := hq
  have h2 : Measurable fun r : ℝ => q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) := hq.comp (by fun_prop)
  have h3 : Measurable fun r : ℝ => Real.exp (-(nuM z.2.2 * (z.1 - r))) := by fun_prop
  refine Measure.integrableOn_of_bounded (M := A) (by simp) (h3.mul h2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h4 : Real.exp (-(nuM z.2.2 * (z.1 - r))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (nuM_pos z.2.2).le (sub_nonneg.mpr hr.2)
    linarith)
  calc _ ≤ 1 * A := mul_le_mul h4 (h _) (abs_nonneg _) zero_le_one
    _ = A := one_mul A

lemma duh_add {q q' : STV → ℝ} (hq : Bd q) (hq' : Bd q') (a : ℝ) (z : STV) :
    duh a (fun y => q y + q' y) z = duh a q z + duh a q' z := by
  unfold duh
  rw [← integral_add (duh_int hq a z) (duh_int hq' a z)]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_add _ _ _)

lemma duh_neg (q : STV → ℝ) (a : ℝ) (z : STV) : duh a (fun y => -q y) z = -duh a q z := by
  unfold duh
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_neg _ _)

lemma duh_sub {q q' : STV → ℝ} (hq : Bd q) (hq' : Bd q') (a : ℝ) (z : STV) :
    duh a (fun y => q y - q' y) z = duh a q z - duh a q' z := by
  have h := duh_add hq hq'.neg a z
  rw [duh_neg] at h
  simpa only [sub_eq_add_neg] using h

/-- A bound for the integral along the paths, with a growth in time. -/
lemma duK_exp {q : STV → ℝ≥0∞} {β : ℝ} {z : STV} (hβ : β < nuM z.2.2) (a : ℝ) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ r ∈ Ioc a z.1, q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) ≤ ENNReal.ofReal (Real.exp (-(β * (r - a)))) * A) :
    duK expK a q z ≤ ENNReal.ofReal (nuM z.2.2 - β)⁻¹ * (ENNReal.ofReal (Real.exp (-(β * (z.1 - a)))) * A) := by
  unfold duK
  calc _ ≤ ∫⁻ r in Ioc a z.1, (expK z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (β * (z.1 - r)))) *
        (ENNReal.ofReal (Real.exp (-(β * (z.1 - a)))) * A) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        refine (mul_le_mul_right (h r hr) _).trans (le_of_eq ?_)
        rw [show -(β * (r - a)) = β * (z.1 - r) + -(β * (z.1 - a)) by ring, ← ofReal_exp_mul]
        ring
    _ = (∫⁻ r in Ioc a z.1, expK z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (β * (z.1 - r)))) *
        (ENNReal.ofReal (Real.exp (-(β * (z.1 - a)))) * A) :=
        lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
    _ ≤ _ := by
        rw [← expK_mass hβ]
        exact mul_le_mul_left (time_A (g := fun s => expK z.2.2 s * ENNReal.ofReal (Real.exp (β * s))) a z.1) _

lemma Bd.duh {q : STV → ℝ} (hq : Bd q) (a : ℝ) : Bd (duh a q) := by
  obtain ⟨hq, A, hA, h⟩ := hq
  have hn := nu0_pos
  refine ⟨duh_meas a hq, nu0⁻¹ * A, by positivity, fun z => ?_⟩
  have h1 := duK_exp (q := aE q) (β := 0) (z := z) (nuM_pos _) a (A := ENNReal.ofReal A) ENNReal.ofReal_ne_top fun r _ => by
    simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (h _)
  simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, sub_zero] at h1
  have h2 := (duh_abs a q z).trans h1
  have hnv := nuM_pos z.2.2
  rw [← ENNReal.ofReal_mul (by positivity)] at h2
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2).trans ?_
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hn (nu0_le _)) hA

/-! ### Convolution with a probability density -/

/-- A probability density with support in `[-ε, ε]`. -/
structure Mol (ε : ℝ) (φ : ℝ → ℝ) : Prop where
  meas : Measurable φ
  nonneg : ∀ y, 0 ≤ φ y
  int : Integrable φ
  one : ∫ y, φ y = 1
  supp : ∀ y, ε < |y| → φ y = 0

/-- The convolution in `x`. -/
noncomputable def cvR (φ : ℝ → ℝ) (G : STV → ℝ) (z : STV) : ℝ := ∫ y, φ y * G (z.1, z.2.1 - y, z.2.2)

lemma Mol.mass {ε : ℝ} {φ : ℝ → ℝ} (h : Mol ε φ) : (∫⁻ y, ENNReal.ofReal (φ y)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.int (Eventually.of_forall h.nonneg), h.one, ENNReal.ofReal_one]

lemma cvR_int {φ : ℝ → ℝ} (hφ : Integrable φ) {G : STV → ℝ} (hG : Bd G) (z : STV) :
    Integrable fun y => φ y * G (z.1, z.2.1 - y, z.2.2) := by
  obtain ⟨hG, A, hA, h⟩ := hG
  exact hφ.mul_bdd (c := A) (hG.comp (by fun_prop : Measurable fun y : ℝ => ((z.1, z.2.1 - y, z.2.2) : STV))).aestronglyMeasurable
    (Eventually.of_forall fun y => h _)

lemma cvR_meas {φ : ℝ → ℝ} (hφ : Measurable φ) {G : STV → ℝ} (hG : Measurable G) : Measurable (cvR φ G) := by
  have h2 : Measurable fun q : STV × ℝ => G (q.1.1, q.1.2.1 - q.2, q.1.2.2) := hG.comp (by fun_prop)
  exact (StronglyMeasurable.integral_prod_right' ((hφ.comp measurable_snd).mul h2).stronglyMeasurable).measurable

lemma cvR_abs {φ : ℝ → ℝ} (h0 : ∀ y, 0 ≤ φ y) (G : STV → ℝ) (z : STV) :
    aE (cvR φ G) z ≤ cnv (fun y => ENNReal.ofReal (φ y)) (aE G) z := by
  unfold aE cvR cnv
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => le_of_eq ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (h0 y), ENNReal.ofReal_mul (h0 y)]

lemma Bd.cvR {ε : ℝ} {φ : ℝ → ℝ} (h : Mol ε φ) {G : STV → ℝ} (hG : Bd G) : Bd (cvR φ G) := by
  obtain ⟨hG, A, hA, h'⟩ := hG
  refine ⟨cvR_meas h.meas hG, A, hA, fun z => ?_⟩
  have h1 : aE (SplitAux.cvR φ G) z ≤ ENNReal.ofReal A := by
    refine (cvR_abs h.nonneg G z).trans ?_
    unfold cnv
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal A := lintegral_mono fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal (h' _)) _
      _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h.mass, one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp h1

/-- The convolution commutes with operators in the velocity. -/
lemma opR_cvR {ε B Cb : ℝ} {φ : ℝ → ℝ} (h : Mol ε φ) {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) {G : STV → ℝ} (hG : Bd G) (z : STV) :
    opR k (cvR φ G) z = cvR φ (opR k G) z := by
  obtain ⟨hGm, A, hA, h'⟩ := hG
  have hC := hk.nonneg
  have h1 := sec_meas hk.meas z.2.2
  have hG2 : Measurable fun q : Vec3 × ℝ => G (z.1, z.2.1 - q.2, q.1) := hGm.comp (by fun_prop)
  have hi : Integrable (Function.uncurry fun (w : Vec3) (y : ℝ) => k z.2.2 w * (φ y * G (z.1, z.2.1 - y, w))) (volume.prod volume) := by
    have hb : Integrable fun w : Vec3 => k z.2.2 w :=
      box_int (B := B) (C := Cb) h1 (fun w => hk.bdd _ _) fun w hw => hk.supp _ _ (Or.inr hw)
    have hp := (hb.mul_prod h.int).mul_bdd (c := A) hG2.aestronglyMeasurable (Eventually.of_forall fun q => h' _)
    refine hp.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]; ring
  unfold opR cvR
  calc _ = ∫ w, ∫ y, k z.2.2 w * (φ y * G (z.1, z.2.1 - y, w)) :=
        integral_congr_ae (Eventually.of_forall fun w => (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ w, k z.2.2 w * (φ y * G (z.1, z.2.1 - y, w)) := integral_integral_swap hi
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun w => by ring)

/-! ### The averages differ little from their convolutions -/

/-- The difference of an average and its translate by a small distance. -/
lemma avg_diff {B Cb : ℝ} {k m : Vec3 → Vec3 → ℝ} (hk : NK B Cb k) (hm : NK B Cb m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ nu0 / 4) {κ : ℝ} (hκ : 0 < κ) :
    ∃ θ₁ θ₂ : ℝ → ℝ≥0∞, Measurable θ₁ ∧ Measurable θ₂ ∧
      (∫⁻ s in Ici (0 : ℝ), θ₁ s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal κ ∧
      (∫⁻ s in Ici (0 : ℝ), θ₂ s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal κ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ) (G : STV → ℝ), Bd G → ∀ (t x y : ℝ) (v : Vec3), |y| ≤ ε →
        ENNReal.ofReal |opR k (duh a (opR m G)) (t, x, v) - opR k (duh a (opR m G)) (t, x - y, v)| ≤
          EE (B + 1) θ₁ a (aE G) (t, x, v) + EE (B + 1) θ₂ a (aE G) (t, x, v) + EE (B + 1) θ₂ a (aE G) (t, x - y, v) := by
  have hn := nu0_pos
  have hn1 := nu0_le_one
  have hC := hk.nonneg
  set ω := κ * (nu0 / 4) with hω
  have hω0 : 0 < ω := by positivity
  obtain ⟨δ, hδ, hδ1, hd⟩ := kernel_diff hk hm hω0
  set ϱ := min 1 (κ / (3 * (Cb * Cb + 1))) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hϱ1 : ϱ ≤ 1 := min_le_left _ _
  refine ⟨fun s => ENNReal.ofReal (ω * Real.exp (-(nu0 / 2 * s))), {s : ℝ | s < ϱ}.indicator fun _ => ENNReal.ofReal (Cb * Cb), by fun_prop,
    measurable_const.indicator (measurableSet_lt measurable_id measurable_const), ?_, ?_, δ * ϱ, by positivity, fun a G hG t x y v hy => ?_⟩
  · have hpos : 0 < nu0 / 2 - γ := by linarith
    calc _ = ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal ω * ENNReal.ofReal (Real.exp (-(nu0 / 2 - γ) * s)) := by
          refine lintegral_congr fun s => ?_
          dsimp only
          rw [ENNReal.ofReal_mul hω0.le, mul_assoc, ofReal_exp_mul]
          congr 3; ring
      _ = ENNReal.ofReal ω * ENNReal.ofReal (nu0 / 2 - γ)⁻¹ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, exp_mass hpos]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hω0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_mul_inv, div_le_iff₀ hpos, hω]
          exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
  · calc _ ≤ ∫⁻ s in Ici (0 : ℝ), (Ico (0 : ℝ) ϱ).indicator (fun _ => ENNReal.ofReal (Cb * Cb * 3)) s := by
          refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
          have hs0 : 0 ≤ s := hs
          by_cases h : s < ϱ
          · rw [indicator_of_mem (show s ∈ {s : ℝ | s < ϱ} from h), indicator_of_mem (show s ∈ Ico (0 : ℝ) ϱ from ⟨hs0, h⟩),
              show ENNReal.ofReal (Cb * Cb * 3) = ENNReal.ofReal (Cb * Cb) * ENNReal.ofReal 3 from ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            have h1 : γ * s ≤ 1 := by nlinarith
            exact (Real.exp_le_exp.mpr h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
          · rw [indicator_of_notMem (show s ∉ {s : ℝ | s < ϱ} from h), zero_mul]; exact bot_le
      _ ≤ ∫⁻ s, (Ico (0 : ℝ) ϱ).indicator (fun _ => ENNReal.ofReal (Cb * Cb * 3)) s := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Cb * Cb * 3) * ENNReal.ofReal ϱ := by
          rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_Ico, sub_zero]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc Cb * Cb * 3 * ϱ ≤ Cb * Cb * 3 * (κ / (3 * (Cb * Cb + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = κ * (Cb * Cb / (Cb * Cb + 1)) := by field_simp
            _ ≤ κ := mul_le_of_le_one_right hκ.le ((div_le_one (by positivity)).mpr (by linarith))
  · obtain ⟨hGm, A, hA, hGA⟩ := hG
    have haG := aE_meas hGm
    set θ₁ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (ω * Real.exp (-(nu0 / 2 * s))) with hθ₁
    set θ₂ : ℝ → ℝ≥0∞ := {s : ℝ | s < ϱ}.indicator fun _ => ENNReal.ofReal (Cb * Cb) with hθ₂
    have hm1 : Measurable θ₁ := by unfold θ₁; fun_prop
    have hm2 : Measurable θ₂ := measurable_const.indicator (measurableSet_lt measurable_id measurable_const)
    have hEX : ∀ x : ℝ, Measurable fun r : ℝ => EX (B + 1) (aE G) t x v r := fun x => by
      have hL := lft_kop_meas (kBx_meas (B + 1)) haG
      have h1 : Measurable fun q : ℝ × Vec3 => kBx (B + 1) v q.2 * lft (kop (kBx (B + 1))) (aE G) (q.1, x - (t - q.1) * q.2 0, q.2) :=
        ((slice_meas (kBx_meas (B + 1)) v).comp measurable_snd).mul (hL.comp (by fun_prop))
      exact Measurable.lintegral_prod_right' h1
    rw [av_eq hk hm hGm hGA, av_eq hk hm hGm hGA, EE_eq _ hm1 a haG, EE_eq _ hm2 a haG, EE_eq _ hm2 a haG]
    have hi : ∀ x : ℝ, Integrable (fun r => ∫ w, avI k m G t x v r w) (volume.restrict (Ioc a t)) := fun x =>
      (avI_int2 hk hm hGm hGA t x v).integral_prod_right
    rw [← integral_sub (hi x) (hi (x - y)), ← Real.enorm_eq_ofReal_abs]
    have e1 : Measurable fun r : ℝ => θ₁ (t - r) * EX (B + 1) (aE G) t x v r := (hm1.comp (by fun_prop)).mul (hEX x)
    have e2 : Measurable fun r : ℝ => θ₂ (t - r) * EX (B + 1) (aE G) t x v r := (hm2.comp (by fun_prop)).mul (hEX x)
    have e12 : Measurable fun r : ℝ => θ₁ (t - r) * EX (B + 1) (aE G) t x v r + θ₂ (t - r) * EX (B + 1) (aE G) t x v r := e1.add e2
    rw [← lintegral_add_left e1, ← lintegral_add_left e12]
    refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    by_cases hs : t - r < ϱ
    · have h2 : θ₂ (t - r) = ENNReal.ofReal (Cb * Cb) := indicator_of_mem (show t - r ∈ {s : ℝ | s < ϱ} from hs) _
      have h3 := av_abs (G := G) hk hm (by linarith : B ≤ B + 1) hr.2 x v
      have h4 := av_abs (G := G) hk hm (by linarith : B ≤ B + 1) hr.2 (x - y) v
      rw [h2]
      calc _ ≤ ENNReal.ofReal (|∫ w, avI k m G t x v r w| + |∫ w, avI k m G t (x - y) v r w|) := ENNReal.ofReal_le_ofReal (abs_sub _ _)
        _ = ENNReal.ofReal |∫ w, avI k m G t x v r w| + ENNReal.ofReal |∫ w, avI k m G t (x - y) v r w| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := add_le_add (h3.trans (le_add_left le_rfl)) h4
    · push Not at hs
      have hrt : r < t := by linarith
      have h5 := av_diff hk hm hGm hGA hω0 hδ1 hd hrt (hy.trans (mul_le_mul_of_nonneg_left hs hδ.le)) x v
      exact h5.trans (le_add_right (le_add_right le_rfl))

/-- The bound for the difference of an average and its convolution. -/
lemma avg_cnv {ε : ℝ} {φ : ℝ → ℝ} (hφ : Mol ε φ) {J : STV → ℝ} (hJ : Bd J) {P R : STV → ℝ≥0∞} (hP : Measurable P)
    (h : ∀ (t x y : ℝ) (v : Vec3), |y| ≤ ε → ENNReal.ofReal |J (t, x, v) - J (t, x - y, v)| ≤ P (t, x, v) + R (t, x - y, v)) (z : STV) :
    ENNReal.ofReal |J z - cvR φ J z| ≤ P z + cnv (fun y => ENNReal.ofReal (φ y)) R z := by
  have h1 : J z = ∫ y, φ y * J z := by rw [integral_mul_const, hφ.one, one_mul]
  have h2 : J z - cvR φ J z = ∫ y, φ y * (J z - J (z.1, z.2.1 - y, z.2.2)) := by
    nth_rewrite 1 [h1]
    unfold cvR
    rw [← integral_sub (hφ.int.mul_const _) (cvR_int hφ.int hJ z)]
    exact integral_congr_ae (Eventually.of_forall fun y => (mul_sub _ _ _).symm)
  rw [h2, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm : Measurable fun y => ENNReal.ofReal (φ y) := hφ.meas.ennreal_ofReal
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (φ y) * P z + ENNReal.ofReal (φ y) * R (z.1, z.2.1 - y, z.2.2)) := by
        refine lintegral_mono fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hφ.nonneg y), ENNReal.ofReal_mul (hφ.nonneg y), ← mul_add]
        by_cases hy : |y| ≤ ε
        · exact mul_le_mul_right (h z.1 z.2.1 y z.2.2 hy) _
        · rw [hφ.supp y (not_le.mp hy), ENNReal.ofReal_zero, zero_mul, zero_mul]
    _ = _ := by
        rw [lintegral_add_left (hm.mul_const _), lintegral_mul_const _ hm, hφ.mass, one_mul]
        rfl

lemma ang_le_box {B : ℝ} {v : Vec3} (h : ‖v‖ ≤ B) : ang v ≤ 1 + B := by
  have h1 : ang v ≤ 1 + ‖v‖ := by nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  linarith

/-- Rows and columns of the indicator of a box. -/
lemma box_schur {p B : ℝ} (hp : 0 ≤ p) (hB : 0 ≤ B) : ∃ s : ℝ, 0 < s ∧ ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
    ∀ {H : STV → ℝ≥0∞}, Measurable H → N' (lft (kop (kBx B)) H) ≤ ENNReal.ofReal s * N H := by
  have hn := nu0_pos
  have hb := bx_meas B
  have hang := measurable_ang
  set V := (∫⁻ v, bx B v).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVE : (∫⁻ v, bx B v) = ENNReal.ofReal V := (ENNReal.ofReal_toReal (bx_int B).ne).symm
  have hB1 : 0 < 1 + B := by linarith
  set r := V * (1 + B) ^ p / nu0 with hr
  set c := (1 + B) ^ 2 * V / nu0 with hc
  have hr0 : 0 ≤ r := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hker : ∀ (G : Vec3 → ℝ≥0∞) (v : Vec3), Measurable G → kop (kBx B) G v = bx B v * ∫⁻ w, bx B w * G w := fun G v hG => by
    unfold kop kBx
    have hm : Measurable fun w => bx B w * G w := hb.mul hG
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun w => mul_assoc _ _ _
  refine ⟨r + c + 1, by positivity, fun {a b γ N N'} hN {H} hH => ?_⟩
  refine hN.schur (kBx_meas B) hr0 hc0 (by positivity) (by linarith) (by nlinarith) (fun v => ?_) (fun G hG => ?_) hH
  · rw [hker _ _ (wE_meas p)]
    by_cases hv : ‖v‖ ≤ B
    · rw [bx_one hv, one_mul]
      calc _ ≤ ∫⁻ w, bx B w := lintegral_mono fun w => mul_le_of_le_one_right bot_le (by
            unfold wE; rw [ENNReal.ofReal_le_one]; exact wt_le_one hp w)
        _ = ENNReal.ofReal V := hVE
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : ((1 + B) ^ p)⁻¹ ≤ wt p v := by
              unfold wt
              rw [Real.rpow_neg (ang_pos v).le]
              exact inv_anti₀ (Real.rpow_pos_of_pos (ang_pos v) _) (Real.rpow_le_rpow (ang_pos v).le (ang_le_box hv) hp)
            have hP : 0 < (1 + B) ^ p := Real.rpow_pos_of_pos hB1 _
            calc V = r * (nu0 * ((1 + B) ^ p)⁻¹) := by rw [hr]; field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (nu0_le v) h1 (inv_pos.mpr hP).le (nuM_pos v).le) hr0
    · rw [bx_zero hv, zero_mul]; exact bot_le
  · have hnm := nuM_meas
    calc _ = ∫⁻ v, (ENNReal.ofReal (ang v ^ 2) * bx B v) * ∫⁻ w, bx B w * G w := lintegral_congr fun v => by rw [hker _ _ hG, mul_assoc]
      _ = (∫⁻ v, ENNReal.ofReal (ang v ^ 2) * bx B v) * ∫⁻ w, bx B w * G w := lintegral_mul_const _ (by fun_prop)
      _ ≤ (ENNReal.ofReal ((1 + B) ^ 2) * ENNReal.ofReal V) * (ENNReal.ofReal nu0⁻¹ * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G w) := by
          refine mul_le_mul' ?_ ?_
          · rw [← hVE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun v => ?_
            by_cases hv : ‖v‖ ≤ B
            · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ang_pos v).le (ang_le_box hv) 2)) _
            · rw [bx_zero hv, mul_zero]; exact bot_le
          · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun w => ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left ((bx_le B w).trans ?_) _
            rw [ENNReal.one_le_ofReal, inv_mul_eq_div, one_le_div hn]
            have h1 := nu0_le w
            have h2 : 1 ≤ ang w ^ 2 := one_le_pow₀ (one_le_ang w)
            nlinarith [nuM_pos w]
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2

/-- The size of the averages in both norms. -/
lemma EE_norm {p : ℝ} (hp : 0 ≤ p) {B : ℝ} (hB : 0 ≤ B) : ∃ D : ℝ, 0 < D ∧ ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
    ∀ {θ : ℝ → ℝ≥0∞}, Measurable θ → ∀ {κ : ℝ}, 0 ≤ κ → (∫⁻ s in Ici (0 : ℝ), θ s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal κ →
      ∀ {H : STV → ℝ≥0∞}, Measurable H → N' (EE B θ a H) ≤ ENNReal.ofReal (D * κ) * N H := by
  obtain ⟨s, hs, h⟩ := box_schur hp hB
  have hn1 := nu1_pos
  have hB1 : 0 < 1 + B := by linarith
  refine ⟨s * s * nu1 * (1 + B), by positivity, fun {a b γ N N'} hN {θ} hθ {κ} hκ hm {H} hH => ?_⟩
  have hL := lft_kop_meas (kBx_meas B) hH
  have hmass : ∀ v, (∫⁻ s in Ici (0 : ℝ), bx B v * θ s * ENNReal.ofReal (Real.exp (γ * s))) ≤
      ENNReal.ofReal (κ * (nu1 * (1 + B))) * ENNReal.ofReal (nuM v)⁻¹ := fun v => by
    by_cases hv : ‖v‖ ≤ B
    · simp only [bx_one hv, one_mul]
      refine hm.trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : nuM v ≤ nu1 * (1 + B) := (nuM_le v).trans (mul_le_mul_of_nonneg_left (ang_le_box hv) hn1.le)
      rw [mul_assoc]
      refine le_mul_of_one_le_right hκ ?_
      rw [← div_eq_mul_inv, one_le_div (nuM_pos v)]; exact h1
    · simp only [bx_zero hv, zero_mul, lintegral_zero]; exact bot_le
  calc N' (EE B θ a H) ≤ ENNReal.ofReal s * N (duK (fun v s => bx B v * θ s) a (lft (kop (kBx B)) H)) :=
        h hN (duK_meas (EE_ker_meas B hθ) a hL)
    _ ≤ ENNReal.ofReal s * (ENNReal.ofReal (κ * (nu1 * (1 + B))) * (ENNReal.ofReal s * N H)) := by
        gcongr
        exact (hN.duh (EE_ker_meas B hθ) ENNReal.ofReal_ne_top hmass hL).trans (mul_le_mul_right (h hN hH) _)
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end DiffusionWaves.SplitAux
