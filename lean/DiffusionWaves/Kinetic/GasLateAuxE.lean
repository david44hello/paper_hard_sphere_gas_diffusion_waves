-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxC

public import DiffusionWaves.Kinetic.FluidBoundsAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# Means of nonlinear functions

If the mean of `X` is close to `y` and the mean of `(X - y)²` is small, then the same holds for sums, products and quotients.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

section Defect

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Cauchy-Schwarz inequality. -/
lemma cs_rt {ν : Measure Ω} {F G : Ω → ℝ≥0∞} (hF : AEMeasurable F ν) (hG : AEMeasurable G ν) :
    (∫⁻ ω, F ω * G ω ∂ν) ≤ rt (∫⁻ ω, F ω ^ 2 ∂ν) * rt (∫⁻ ω, G ω ^ 2 ∂ν) := by
  rw [← rt_mul]
  exact le_rt (lintegral_mul_sq_le hF hG)

lemma l1_rt {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → ℝ≥0∞} (hF : AEMeasurable F ν) : (∫⁻ ω, F ω ∂ν) ≤ rt (∫⁻ ω, F ω ^ 2 ∂ν) := by
  have h := cs_rt (ν := ν) (F := fun _ => 1) aemeasurable_const hF
  simpa [rt] using h

/-- The mean of `X` is `y` up to `K d`, and the mean of `(X - y)²` is at most `K d`. -/
structure Df (ν : Measure Ω) (K : ℝ) (d : ℝ≥0∞) (X : Ω → ℝ) (y : ℝ) : Prop where
  nonneg : 0 ≤ K
  meas : AEMeasurable X ν
  bd : ∀ᵐ ω ∂ν, |X ω| ≤ K
  le : |y| ≤ K
  mean : ‖(∫ ω, X ω ∂ν) - y‖ₑ ≤ ENNReal.ofReal K * d
  var : (∫⁻ ω, ENNReal.ofReal ((X ω - y) ^ 2) ∂ν) ≤ ENNReal.ofReal K * d

variable {ν : Measure Ω} {K K₁ K₂ : ℝ} {d : ℝ≥0∞} {X X₁ X₂ : Ω → ℝ} {y y₁ y₂ : ℝ}

lemma two_le {a b : ℝ≥0∞} {k₁ k₂ : ℝ} (h1 : 0 ≤ k₁) (h2 : 0 ≤ k₂) (ha : a ≤ ENNReal.ofReal k₁ * d) (hb : b ≤ ENNReal.ofReal k₂ * d) :
    a + b ≤ ENNReal.ofReal (k₁ + k₂) * d := by
  rw [ENNReal.ofReal_add h1 h2, add_mul]; exact add_le_add ha hb

lemma up_le {a : ℝ≥0∞} {k₁ k₂ : ℝ} (h : k₁ ≤ k₂) (ha : a ≤ ENNReal.ofReal k₁ * d) : a ≤ ENNReal.ofReal k₂ * d :=
  ha.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

lemma mul_le_c {a : ℝ≥0∞} {c k : ℝ} (hc : 0 ≤ c) (ha : a ≤ ENNReal.ofReal k * d) : ENNReal.ofReal c * a ≤ ENNReal.ofReal (c * k) * d := by
  rw [ENNReal.ofReal_mul hc, mul_assoc]; exact mul_le_mul_right ha _

lemma Df.mono (h : Df ν K₁ d X y) (hK : K₁ ≤ K₂) : Df ν K₂ d X y :=
  ⟨h.nonneg.trans hK, h.meas, h.bd.mono fun _ h1 => h1.trans hK, h.le.trans hK, up_le hK h.mean, up_le hK h.var⟩

lemma Df.congr (h : Df ν K d X y) (e : ∀ ω, X₁ ω = X ω) (e' : y₁ = y) : Df ν K d X₁ y₁ := by
  have : X₁ = X := funext e
  rw [this, e']; exact h

variable [IsProbabilityMeasure ν]

lemma Df.int (h : Df ν K d X y) : Integrable X ν := Integrable.of_bound h.meas.aestronglyMeasurable K h.bd

lemma Df.const (c : ℝ) : Df ν |c| d (fun _ => c) c :=
  ⟨abs_nonneg c, aemeasurable_const, Eventually.of_forall fun _ => le_rfl, le_rfl, by simp, by simp⟩

lemma Df.add (h₁ : Df ν K₁ d X₁ y₁) (h₂ : Df ν K₂ d X₂ y₂) : Df ν (2 * (K₁ + K₂)) d (fun ω => X₁ ω + X₂ ω) (y₁ + y₂) := by
  have k1 := h₁.nonneg
  have k2 := h₂.nonneg
  refine ⟨by positivity, h₁.meas.add h₂.meas, ?_, (abs_add_le _ _).trans (by linarith [h₁.le, h₂.le]), ?_, ?_⟩
  · filter_upwards [h₁.bd, h₂.bd] with ω a1 a2
    exact (abs_add_le _ _).trans (by linarith)
  · rw [integral_add h₁.int h₂.int, show (∫ ω, X₁ ω ∂ν) + (∫ ω, X₂ ω ∂ν) - (y₁ + y₂) = ((∫ ω, X₁ ω ∂ν) - y₁) + ((∫ ω, X₂ ω ∂ν) - y₂) by ring]
    exact up_le (by linarith) ((enorm_add_le _ _).trans (two_le k1 k2 h₁.mean h₂.mean))
  · have m1 := ((h₁.meas.sub_const y₁).pow_const 2).ennreal_ofReal
    have m2 := ((h₂.meas.sub_const y₂).pow_const 2).ennreal_ofReal
    calc _ ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((X₁ ω - y₁) ^ 2) + 2 * ENNReal.ofReal ((X₂ ω - y₂) ^ 2)) ∂ν := by
          refine lintegral_mono fun ω => ?_
          rw [show X₁ ω + X₂ ω - (y₁ + y₂) = (X₁ ω - y₁) + (X₂ ω - y₂) by ring]
          exact ofReal_add_sq _ _
      _ = 2 * (∫⁻ ω, ENNReal.ofReal ((X₁ ω - y₁) ^ 2) ∂ν) + 2 * ∫⁻ ω, ENNReal.ofReal ((X₂ ω - y₂) ^ 2) ∂ν := by
          rw [lintegral_add_left' (m1.const_mul _), lintegral_const_mul'' _ m1, lintegral_const_mul'' _ m2]
      _ ≤ _ := by
          rw [← mul_add, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
          exact mul_le_mul_right (two_le k1 k2 h₁.var h₂.var) _

lemma Df.mul (h₁ : Df ν K₁ d X₁ y₁) (h₂ : Df ν K₂ d X₂ y₂) :
    Df ν (4 * ((1 + K₁) * (1 + K₂)) ^ 2) d (fun ω => X₁ ω * X₂ ω) (y₁ * y₂) := by
  have k1 := h₁.nonneg
  have k2 := h₂.nonneg
  have k12 := mul_nonneg k1 k2
  have a1 : 1 ≤ (1 + K₁) * (1 + K₂) := by nlinarith
  have a2 : (1 + K₁) * (1 + K₂) ≤ ((1 + K₁) * (1 + K₂)) ^ 2 := by nlinarith
  have hbd : K₁ * K₂ ≤ 4 * ((1 + K₁) * (1 + K₂)) ^ 2 := by nlinarith
  have i12 : Integrable (fun ω => X₁ ω * X₂ ω) ν := by
    refine Integrable.of_bound (h₁.meas.mul h₂.meas).aestronglyMeasurable (K₁ * K₂) ?_
    filter_upwards [h₁.bd, h₂.bd] with ω b1 b2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul b1 b2 (abs_nonneg _) k1
  have m1 := ((h₁.meas.sub_const y₁).pow_const 2).ennreal_ofReal
  have m2 := ((h₂.meas.sub_const y₂).pow_const 2).ennreal_ofReal
  refine ⟨by positivity, h₁.meas.mul h₂.meas, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h₁.bd, h₂.bd] with ω b1 b2
    rw [abs_mul]
    exact (mul_le_mul b1 b2 (abs_nonneg _) k1).trans hbd
  · rw [abs_mul]
    exact (mul_le_mul h₁.le h₂.le (abs_nonneg _) k1).trans hbd
  · have e : (∫ ω, X₁ ω * X₂ ω ∂ν) - y₁ * y₂ = (∫ ω, (X₁ ω - y₁) * (X₂ ω - y₂) ∂ν) + (y₁ * ((∫ ω, X₂ ω ∂ν) - y₂) + y₂ * ((∫ ω, X₁ ω ∂ν) - y₁)) := by
      have e1 : ∫ ω, (X₁ ω - y₁) * (X₂ ω - y₂) ∂ν = (∫ ω, X₁ ω * X₂ ω ∂ν) - y₂ * (∫ ω, X₁ ω ∂ν) - y₁ * (∫ ω, X₂ ω ∂ν) + y₁ * y₂ := by
        have i1 : Integrable (fun ω => X₁ ω * X₂ ω - y₂ * X₁ ω) ν := i12.sub (h₁.int.const_mul y₂)
        have i2 : Integrable (fun ω => X₁ ω * X₂ ω - y₂ * X₁ ω - y₁ * X₂ ω) ν := i1.sub (h₂.int.const_mul y₁)
        have e2 : (fun ω => (X₁ ω - y₁) * (X₂ ω - y₂)) = fun ω => (X₁ ω * X₂ ω - y₂ * X₁ ω - y₁ * X₂ ω) + y₁ * y₂ := by funext ω; ring
        rw [e2, integral_add i2 (integrable_const _), integral_sub i1 (h₂.int.const_mul y₁), integral_sub i12 (h₁.int.const_mul y₂),
          integral_const_mul, integral_const_mul]
        simp
      rw [e1]; ring
    have b1 : ‖∫ ω, (X₁ ω - y₁) * (X₂ ω - y₂) ∂ν‖ₑ ≤ ENNReal.ofReal (K₁ + K₂) * d := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (two_le k1 k2 h₁.var h₂.var))
      rw [← lintegral_add_left' m1]
      refine lintegral_mono fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, ← sq_abs (X₁ ω - y₁), ← sq_abs (X₂ ω - y₂)]
      nlinarith [sq_nonneg (|X₁ ω - y₁| - |X₂ ω - y₂|), sq_nonneg (|X₁ ω - y₁|), sq_nonneg (|X₂ ω - y₂|)]
    have b2 : ‖y₁ * ((∫ ω, X₂ ω ∂ν) - y₂)‖ₑ ≤ ENNReal.ofReal (K₁ * K₂) * d := by
      rw [enorm_mul, Real.enorm_eq_ofReal_abs]
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁.le) _).trans (mul_le_c k1 h₂.mean)
    have b3 : ‖y₂ * ((∫ ω, X₁ ω ∂ν) - y₁)‖ₑ ≤ ENNReal.ofReal (K₂ * K₁) * d := by
      rw [enorm_mul, Real.enorm_eq_ofReal_abs]
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂.le) _).trans (mul_le_c k2 h₁.mean)
    rw [e]
    refine up_le ?_ ((enorm_add_le _ _).trans (two_le (by positivity) (by positivity) b1 ((enorm_add_le _ _).trans
      (two_le (by positivity) (by positivity) b2 b3))))
    nlinarith
  · calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (2 * K₂ ^ 2) * ENNReal.ofReal ((X₁ ω - y₁) ^ 2) + ENNReal.ofReal (2 * K₁ ^ 2) * ENNReal.ofReal ((X₂ ω - y₂) ^ 2)) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [h₂.bd] with ω b2
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have c1 : X₂ ω ^ 2 ≤ K₂ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
          have c2 : y₁ ^ 2 ≤ K₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁.le 2
          calc (X₁ ω * X₂ ω - y₁ * y₂) ^ 2 = ((X₁ ω - y₁) * X₂ ω + y₁ * (X₂ ω - y₂)) ^ 2 := by ring
            _ ≤ 2 * (X₂ ω ^ 2 * (X₁ ω - y₁) ^ 2) + 2 * (y₁ ^ 2 * (X₂ ω - y₂) ^ 2) := by
                nlinarith [sq_nonneg ((X₁ ω - y₁) * X₂ ω - y₁ * (X₂ ω - y₂))]
            _ ≤ 2 * (K₂ ^ 2 * (X₁ ω - y₁) ^ 2) + 2 * (K₁ ^ 2 * (X₂ ω - y₂) ^ 2) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (2 * K₂ ^ 2) * (∫⁻ ω, ENNReal.ofReal ((X₁ ω - y₁) ^ 2) ∂ν) +
          ENNReal.ofReal (2 * K₁ ^ 2) * ∫⁻ ω, ENNReal.ofReal ((X₂ ω - y₂) ^ 2) ∂ν := by
          rw [lintegral_add_left' (m1.const_mul _), lintegral_const_mul'' _ m1, lintegral_const_mul'' _ m2]
      _ ≤ _ := by
          refine up_le ?_ (two_le (by positivity) (by positivity) (mul_le_c (by positivity) h₁.var) (mul_le_c (by positivity) h₂.var))
          have c1 : K₂ ^ 2 * K₁ ≤ (1 + K₂) ^ 2 * (1 + K₁) ^ 2 := by
            refine mul_le_mul (pow_le_pow_left₀ k2 (by linarith) 2) (by nlinarith) k1 (by positivity)
          have c2 : K₁ ^ 2 * K₂ ≤ (1 + K₁) ^ 2 * (1 + K₂) ^ 2 := by
            refine mul_le_mul (pow_le_pow_left₀ k1 (by linarith) 2) (by nlinarith) k2 (by positivity)
          nlinarith

lemma Df.smul (h : Df ν K d X y) (c : ℝ) : Df ν (4 * ((1 + |c|) * (1 + K)) ^ 2) d (fun ω => c * X ω) (c * y) := (Df.const c).mul h

lemma Df.sub (h₁ : Df ν K₁ d X₁ y₁) (h₂ : Df ν K₂ d X₂ y₂) :
    Df ν (2 * (K₁ + 4 * ((1 + |(-1 : ℝ)|) * (1 + K₂)) ^ 2)) d (fun ω => X₁ ω - X₂ ω) (y₁ - y₂) :=
  (h₁.add (h₂.smul (-1))).congr (fun ω => by ring) (by ring)

lemma Df.inv (h : Df ν K d X y) (hX : ∀ᵐ ω ∂ν, 1 / 2 ≤ X ω) (hy : 1 / 2 ≤ y) : Df ν (2 + 16 * K) d (fun ω => (X ω)⁻¹) y⁻¹ := by
  have k := h.nonneg
  have hy0 : 0 < y := by linarith
  have hyi : |y⁻¹| ≤ 2 := by
    rw [abs_of_pos (by positivity), inv_le_comm₀ hy0 (by norm_num)]; linarith
  have m2 := ((h.meas.sub_const y).pow_const 2).ennreal_ofReal
  have hXi : ∀ᵐ ω ∂ν, |(X ω)⁻¹| ≤ 2 := by
    filter_upwards [hX] with ω h1
    have h0 : 0 < X ω := by linarith
    rw [abs_of_pos (by positivity), inv_le_comm₀ h0 (by norm_num)]; linarith
  refine ⟨by positivity, h.meas.inv, hXi.mono fun ω h1 => by linarith, by linarith, ?_, ?_⟩
  · have i1 : Integrable (fun ω => (X ω)⁻¹) ν := Integrable.of_bound h.meas.inv.aestronglyMeasurable 2 hXi
    have i2 : Integrable (fun ω => (X ω - y) ^ 2 * (X ω)⁻¹) ν := by
      refine Integrable.of_bound (((h.meas.sub_const y).pow_const 2).mul h.meas.inv).aestronglyMeasurable ((2 * K) ^ 2 * 2) ?_
      filter_upwards [hXi, h.bd] with ω b1 b2
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have : |X ω - y| ≤ 2 * K := (abs_sub _ _).trans (by linarith [h.le])
      gcongr
    have e : (∫ ω, (X ω)⁻¹ ∂ν) - y⁻¹ = -(y⁻¹ * y⁻¹) * ((∫ ω, X ω ∂ν) - y) + y⁻¹ * y⁻¹ * ∫ ω, (X ω - y) ^ 2 * (X ω)⁻¹ ∂ν := by
      have e1 : (∫ ω, (X ω)⁻¹ ∂ν) = ∫ ω, (y⁻¹ + -(y⁻¹ * y⁻¹) * (X ω - y) + y⁻¹ * y⁻¹ * ((X ω - y) ^ 2 * (X ω)⁻¹)) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hX] with ω h1
        have h0 : X ω ≠ 0 := by linarith
        field_simp
        ring
      have i3 : Integrable (fun ω => X ω - y) ν := h.int.sub (integrable_const y)
      have i4 : Integrable (fun ω => y⁻¹ + -(y⁻¹ * y⁻¹) * (X ω - y)) ν := (integrable_const _).add (i3.const_mul _)
      rw [e1, integral_add i4 (i2.const_mul _), integral_add (integrable_const _) (i3.const_mul _), integral_const_mul, integral_const_mul,
        integral_sub h.int (integrable_const y)]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have hyy : |y⁻¹ * y⁻¹| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg y⁻¹]
    have b1 : ‖-(y⁻¹ * y⁻¹) * ((∫ ω, X ω ∂ν) - y)‖ₑ ≤ ENNReal.ofReal (4 * K) * d := by
      rw [enorm_mul, enorm_neg, Real.enorm_eq_ofReal_abs]
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hyy) _).trans (mul_le_c (by norm_num) h.mean)
    have b2 : ‖∫ ω, (X ω - y) ^ 2 * (X ω)⁻¹ ∂ν‖ₑ ≤ ENNReal.ofReal (2 * K) * d := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (mul_le_c (by norm_num) h.var))
      rw [← lintegral_const_mul'' _ m2]
      refine lintegral_mono_ae ?_
      filter_upwards [hXi] with ω b1
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by norm_num), abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    have b3 : ‖y⁻¹ * y⁻¹ * ∫ ω, (X ω - y) ^ 2 * (X ω)⁻¹ ∂ν‖ₑ ≤ ENNReal.ofReal (4 * (2 * K)) * d := by
      rw [enorm_mul, Real.enorm_eq_ofReal_abs]
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hyy) _).trans (mul_le_c (by norm_num) b2)
    rw [e]
    exact up_le (by linarith) ((enorm_add_le _ _).trans (two_le (by positivity) (by positivity) b1 b3))
  · refine le_trans ?_ (up_le (show 16 * K ≤ 2 + 16 * K by linarith) (mul_le_c (by norm_num) h.var))
    rw [← lintegral_const_mul'' _ m2]
    refine lintegral_mono_ae ?_
    filter_upwards [hX, hXi] with ω h1 b1
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : X ω ≠ 0 := by linarith
    have e : (X ω)⁻¹ - y⁻¹ = -((X ω)⁻¹ * y⁻¹) * (X ω - y) := by field_simp; ring
    have b2 : |(X ω)⁻¹ * y⁻¹| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg y⁻¹, abs_nonneg (X ω)⁻¹]
    have b3 : ((X ω)⁻¹ * y⁻¹) ^ 2 ≤ 16 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) b2 2).trans (by norm_num)
    rw [e, mul_pow, neg_sq]
    gcongr

end Defect

/-- The fluxes as functions of nine numbers. -/
noncomputable def Pc (c : Fin 9 → ℝ) (i : Fin 4) : ℝ := Phx (fun k _ _ => c k) i 0 0

lemma Phx_Pc (m : Fin 9 → ℝ → ℝ → ℝ) (i : Fin 4) (t x : ℝ) : Phx m i t x = Pc (fun k => m k t x) i := by
  fin_cases i <;> rfl

/-- The means of the fluxes. -/
lemma df_Pc (K : ℝ) : ∃ K' : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {d : ℝ≥0∞} {X : Fin 9 → Ω → ℝ}
    {y : Fin 9 → ℝ}, (∀ k, Df ν K d (X k) (y k)) → (∀ᵐ ω ∂ν, 1 / 2 ≤ 1 + X 0 ω) → 1 / 2 ≤ 1 + y 0 →
      ∀ i, Df ν K' d (fun ω => Pc (fun k => X k ω) i) (Pc y i) := by
  have key : ∀ i, ∃ K' : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {d : ℝ≥0∞} {X : Fin 9 → Ω → ℝ}
      {y : Fin 9 → ℝ}, (∀ k, Df ν K d (X k) (y k)) → (∀ᵐ ω ∂ν, 1 / 2 ≤ 1 + X 0 ω) → 1 / 2 ≤ 1 + y 0 →
        Df ν K' d (fun ω => Pc (fun k => X k ω) i) (Pc y i) := by
    intro i
    fin_cases i
    · apply Exists.intro
      intro Ω _ ν _ d X y h h1 h2
      have r := (Df.const 1).add (h 0)
      have q := r.inv h1 h2
      have u0 := q.mul (h 1)
      have u1 := q.mul (h 2)
      have u2 := q.mul (h 3)
      have n := (u0.mul u0).add ((u1.mul u1).add (u2.mul u2))
      exact ((r.mul (u0.mul u0)).sub ((r.mul n).smul (1 / 3))).sub (h 5)
    · apply Exists.intro
      intro Ω _ ν _ d X y h h1 h2
      have r := (Df.const 1).add (h 0)
      have q := r.inv h1 h2
      exact (r.mul ((q.mul (h 1)).mul (q.mul (h 2)))).sub (h 6)
    · apply Exists.intro
      intro Ω _ ν _ d X y h h1 h2
      have r := (Df.const 1).add (h 0)
      have q := r.inv h1 h2
      exact (r.mul ((q.mul (h 1)).mul (q.mul (h 3)))).sub (h 7)
    · apply Exists.intro
      intro Ω _ ν _ d X y h h1 h2
      have r := (Df.const 1).add (h 0)
      have q := r.inv h1 h2
      have u0 := q.mul (h 1)
      have u1 := q.mul (h 2)
      have u2 := q.mul (h 3)
      have n := (u0.mul u0).add ((u1.mul u1).add (u2.mul u2))
      exact ((((((u0.mul (h 5)).add ((u1.mul (h 6)).add (u2.mul (h 7)))).add ((((Df.const 3).add (h 4)).mul u0).smul (5 / 6))).sub
        ((r.mul u0).smul (5 / 2))).sub ((r.mul n).mul u0))).sub (h 8)
  choose K' hK' using key
  refine ⟨∑ i, |K' i|, fun {Ω _ ν _ d X y} h h1 h2 i => (hK' i h h1 h2).mono ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- The means of the coefficients of the projection. -/
lemma df_cc (K : ℝ) : ∃ K' : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {d : ℝ≥0∞} {X : Fin 9 → Ω → ℝ}
    {y : Fin 9 → ℝ}, (∀ k, Df ν K d (X k) (y k)) → ∀ i, Df ν K' d (fun ω => cc (fun k => X k ω) i) (cc y i) := by
  have key : ∀ i, ∃ K' : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {d : ℝ≥0∞} {X : Fin 9 → Ω → ℝ}
      {y : Fin 9 → ℝ}, (∀ k, Df ν K d (X k) (y k)) → Df ν K' d (fun ω => cc (fun k => X k ω) i) (cc y i) := by
    intro i
    fin_cases i
    · apply Exists.intro
      intro Ω _ ν _ d X y h
      exact ((h 0).sub ((((h 4).sub ((h 0).smul 3)).smul (1 / 6)).smul 3)).congr (fun ω => by simp [cc]; ring) (by simp [cc]; ring)
    · exact ⟨K, fun {Ω _ ν _ d X y} h => h 1⟩
    · exact ⟨K, fun {Ω _ ν _ d X y} h => h 2⟩
    · exact ⟨K, fun {Ω _ ν _ d X y} h => h 3⟩
    · apply Exists.intro
      intro Ω _ ν _ d X y h
      exact (((h 4).sub ((h 0).smul 3)).smul (1 / 6)).congr (fun ω => by simp [cc]; ring) (by simp [cc]; ring)
  choose K' hK' using key
  refine ⟨∑ i, |K' i|, fun {Ω _ ν _ d X y} h i => (hK' i h).mono ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma df_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (K : ℝ) : ∃ K' : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {d : ℝ≥0∞} {X : ι → Ω → ℝ} {y : ι → ℝ}, (∀ k, Df ν K d (X k) (y k)) →
      Df ν K' d (fun ω => ∑ i ∈ S, X i ω) (∑ i ∈ S, y i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨|(0 : ℝ)|, fun {Ω _ ν _ d X y} _ => ?_⟩
    simp only [Finset.sum_empty]
    exact Df.const 0
  | insert i S hi ih =>
    obtain ⟨K₁, h1⟩ := ih
    refine ⟨2 * (K + K₁), fun {Ω _ ν _ d X y} h => ?_⟩
    simp only [Finset.sum_insert hi]
    exact (h i).add (h1 h)

/-- The means of a quadratic form. -/
lemma df_qf (β : Fin 5 → Fin 5 → ℝ) (K : ℝ) : ∃ K' : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {d : ℝ≥0∞}
    {X : Fin 9 → Ω → ℝ} {y : Fin 9 → ℝ}, (∀ k, Df ν K d (X k) (y k)) → Df ν K' d (fun ω => qf β fun k => X k ω) (qf β y) := by
  obtain ⟨K₁, h1⟩ := df_cc K
  set K₂ : ℝ := ∑ p : Fin 5 × Fin 5, 4 * ((1 + |β p.1 p.2|) * (1 + 4 * ((1 + K₁) * (1 + K₁)) ^ 2)) ^ 2 with hK₂
  obtain ⟨K₃, h3⟩ := df_sum (Finset.univ : Finset (Fin 5 × Fin 5)) K₂
  refine ⟨K₃, fun {Ω _ ν _ d X y} h => ?_⟩
  have h2 := h3 (X := fun (p : Fin 5 × Fin 5) ω => β p.1 p.2 * (cc (fun k => X k ω) p.1 * cc (fun k => X k ω) p.2))
    (y := fun p => β p.1 p.2 * (cc y p.1 * cc y p.2)) (ν := ν) (d := d) fun p =>
      (((h1 h p.1).mul (h1 h p.2)).smul (β p.1 p.2)).mono (Finset.single_le_sum (f := fun p : Fin 5 × Fin 5 =>
        4 * ((1 + |β p.1 p.2|) * (1 + 4 * ((1 + K₁) * (1 + K₁)) ^ 2)) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ p))
  refine h2.congr (fun ω => ?_) ?_
  · unfold qf; rw [Fintype.sum_prod_type]
  · unfold qf; rw [Fintype.sum_prod_type]

end DiffusionWaves.FB.GL
