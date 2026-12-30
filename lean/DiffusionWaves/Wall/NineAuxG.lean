-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxF

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- The numerical relations between the time and dissipation scales. -/

lemma ninePowers {μ Γ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) (hΓ : 1 ≤ Γ) :
    let L := μ ^ (-(1 / 2) : ℝ)
    let B := Γ ^ (1 / 2 : ℝ) * μ ^ (1 / 4 : ℝ)
    1 ≤ L ∧ 0 < B ∧ μ * Γ * L = B ^ 2 ∧ 1 ≤ B ^ 2 * L := by
  let L := μ ^ (-(1 / 2) : ℝ)
  let B := Γ ^ (1 / 2 : ℝ) * μ ^ (1 / 4 : ℝ)
  have hμ₀ := hμ.1
  have hΓ₀ : 0 < Γ := by linarith
  have hL₀ : 0 < L := Real.rpow_pos_of_pos hμ₀ _
  have hB₀ : 0 < B := by unfold B; positivity
  have hcancel : μ ^ (1 / 2 : ℝ) * L = 1 := by
    unfold L
    rw [← Real.rpow_add hμ₀, add_neg_cancel, Real.rpow_zero]
  have hhalf : μ ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hμ₀.le hμ.2 (by norm_num)
  have hL : 1 ≤ L := by
    calc
      1 = μ ^ (1 / 2 : ℝ) * L := hcancel.symm
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hhalf hL₀.le
      _ = L := one_mul _
  have hsq : (μ ^ (1 / 2 : ℝ)) ^ 2 = μ := by
    rw [sq, ← Real.rpow_add hμ₀,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hB : B ^ 2 = Γ * μ ^ (1 / 2 : ℝ) := by
    unfold B
    rw [mul_pow, sq, ← Real.rpow_add hΓ₀,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      sq, ← Real.rpow_add hμ₀,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  refine ⟨hL, hB₀, ?_, ?_⟩
  · change μ * Γ * L = B ^ 2
    calc
      _ = Γ * (μ ^ (1 / 2 : ℝ) * (μ ^ (1 / 2 : ℝ) * L)) := by
        rw [← mul_assoc (μ ^ (1 / 2 : ℝ)), ← sq, hsq]
        ring
      _ = B ^ 2 := by rw [hcancel, mul_one, hB]
  · change 1 ≤ B ^ 2 * L
    rw [hB, mul_assoc, hcancel, mul_one]
    exact hΓ

lemma nineProduction {f : ℝ → Phase → ℝ} {μ t s r : ℝ}
    (hμ : 0 < μ) (hst : s ≤ t) (hr : 1 ≤ r) (hsr : 0 ≤ s - r)
    (hgood : ∀ d ∈ Ioc 0 t, wallProd f (t - d) t ≤ ENNReal.ofReal (μ * d)) :
    wallProd f (s - r) s ≤ ENNReal.ofReal (μ * (1 + (t - s)) * r) := by
  have hd : t - (s - r) ∈ Ioc 0 t := ⟨by linarith, by linarith⟩
  have hg := hgood (t - (s - r)) hd
  rw [sub_sub_cancel] at hg
  calc
    wallProd f (s - r) s ≤ wallProd f (s - r) t := by
      unfold wallProd
      apply lintegral_mono_set
      exact Icc_subset_Icc_right hst
    _ ≤ ENNReal.ofReal (μ * (t - (s - r))) := hg
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hμ.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hr)]

lemma nineScaleMass {s x L W B A K H : ℝ} {u : NinePoint → ℝ}
    {k : Fin 2} (hL : 1 ≤ L) (hW : 0 ≤ W) (hA : 1 ≤ A) (hK : 0 < K)
    (hH : 0 ≤ H) (hWB : W * L = B ^ 2) (hBL : 1 ≤ B ^ 2 * L)
    (hu : ∀ r ∈ Icc 1 L, MemLp u 2 (volume.restrict (nineSquare s x r)) ∧
      nineMass (nineSquare s x r) u ≤ A * (H + 1) * r)
    (herr : ∀ r ∈ Icc 1 L, ∃ a b : ℝ,
      nineMass (nineSquare s x r) (fun q => u q - nineLine k a b q) ≤
        K * r ^ 2 * (A * (W * r))) :
    nineMass (nineSquare s x 1) u ≤
      210000 * ((A * (H + 1) + K * A) * B ^ 2) := by
  let J := A * (H + 1) + K * A
  let E := Real.sqrt (J * W)
  let T := Real.sqrt (J * B ^ 2)
  have hA₀ : 0 < A := by linarith
  have hJ : 0 < J := by unfold J; positivity
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hE₂ : E ^ 2 = J * W := Real.sq_sqrt (by positivity)
  have hT₂ : T ^ 2 = J * B ^ 2 := Real.sq_sqrt (by positivity)
  have hET : E ^ 2 * L ≤ T ^ 2 := by
    rw [hE₂, hT₂, mul_assoc, hWB]
  have hu' : ∀ r ∈ Icc 1 L, nineMass (nineSquare s x r) u ≤ T ^ 2 * L * r := by
    intro r hr
    have hr₀ : 0 ≤ r := by linarith [hr.1]
    calc
      _ ≤ A * (H + 1) * r := (hu r hr).2
      _ ≤ J * r := by
        apply mul_le_mul_of_nonneg_right _ hr₀
        unfold J
        linarith [mul_nonneg hK.le hA₀.le]
      _ ≤ J * (B ^ 2 * L) * r := by
        apply mul_le_mul_of_nonneg_right _ hr₀
        exact le_mul_of_one_le_right hJ.le hBL
      _ = T ^ 2 * L * r := by rw [hT₂]; ring
  have herr' : ∀ r ∈ Icc 1 L, ∃ a b : ℝ,
      nineMass (nineSquare s x r) (fun q => u q - nineLine k a b q) ≤
        E ^ 2 * r ^ 3 := by
    intro r hr
    obtain ⟨a, b, hab⟩ := herr r hr
    have hr₀ : 0 ≤ r := by linarith [hr.1]
    have hKA : K * A ≤ J := by
      unfold J
      linarith [show 0 ≤ A * (H + 1) by positivity]
    refine ⟨a, b, hab.trans ?_⟩
    rw [hE₂]
    calc
      _ = K * A * W * r ^ 3 := by ring
      _ ≤ J * W * r ^ 3 := by gcongr
  have h := nineScaleComparison hL hE hT hET (fun r hr => (hu r hr).1) hu' herr'
  rw [hT₂] at h
  exact h

/- Young's inequality on a unit square times the velocity ball. -/

lemma nineFirstMoment {s x R B K : ℝ} (hB : 0 < B) (hK : 0 ≤ K)
    (d : ℝ → Phase → ℝ)
    (h : (∫⁻ τ in Ioo (s - 1) s,
      ∫⁻ z in Ioo x (x + 1) ×ˢ Metric.ball (0 : Vec3) R,
        ENNReal.ofReal (d τ z ^ 2)) ≤ ENNReal.ofReal (K * B ^ 2)) :
    (∫⁻ τ in Ioo (s - 1) s,
      ∫⁻ z in Ioo x (x + 1) ×ˢ Metric.ball (0 : Vec3) R,
        ENNReal.ofReal |d τ z|) ≤
      ENNReal.ofReal (((volume (Metric.ball (0 : Vec3) R)).toReal + K) * B) := by
  let S := Ioo x (x + 1) ×ˢ Metric.ball (0 : Vec3) R
  let I := Ioo (s - 1) s
  let V := (volume (Metric.ball (0 : Vec3) R)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hfin : volume (Metric.ball (0 : Vec3) R) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Vec3) R).measure_lt_top
  have hS : volume S = ENNReal.ofReal V := by
    change ((volume : Measure ℝ).prod volume)
      (Ioo x (x + 1) ×ˢ Metric.ball (0 : Vec3) R) = _
    rw [Measure.prod_prod, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one,
      one_mul]
    exact (ENNReal.ofReal_toReal hfin.ne).symm
  have hI : volume I = 1 := by
    unfold I
    rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_one]
  have hpoint (τ : ℝ) (z : Phase) :
      ENNReal.ofReal B * ENNReal.ofReal |d τ z| ≤
        ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (d τ z ^ 2) := by
    rw [← ENNReal.ofReal_mul hB.le,
      ← ENNReal.ofReal_add (sq_nonneg B) (sq_nonneg (d τ z))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_nonneg (B - |d τ z|), sq_abs (d τ z), sq_nonneg B,
      sq_nonneg (d τ z)]
  have hinner (τ : ℝ) :
      ENNReal.ofReal B * (∫⁻ z in S, ENNReal.ofReal |d τ z|) ≤
        ENNReal.ofReal (B ^ 2) * ENNReal.ofReal V +
          ∫⁻ z in S, ENNReal.ofReal (d τ z ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ z in S, ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (d τ z ^ 2) :=
        lintegral_mono (hpoint τ)
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          Measure.restrict_apply_univ, hS]
  have hmain :
      ENNReal.ofReal B *
        (∫⁻ τ in I, ∫⁻ z in S, ENNReal.ofReal |d τ z|) ≤
        ENNReal.ofReal B * ENNReal.ofReal ((V + K) * B) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ τ in I, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal V +
            ∫⁻ z in S, ENNReal.ofReal (d τ z ^ 2) :=
        lintegral_mono hinner
      _ = ENNReal.ofReal (B ^ 2) * ENNReal.ofReal V +
            ∫⁻ τ in I, ∫⁻ z in S, ENNReal.ofReal (d τ z ^ 2) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          Measure.restrict_apply_univ, hI, mul_one]
      _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal V + ENNReal.ofReal (K * B ^ 2) :=
        add_le_add le_rfl h
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg B),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ B ^ 2 * V)
            (by positivity : 0 ≤ K * B ^ 2),
          ← ENNReal.ofReal_mul hB.le]
        congr 1
        ring
  have hB' : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
  have hm := mul_le_mul_of_nonneg_left hmain
    (show 0 ≤ (ENNReal.ofReal B)⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hB' ENNReal.ofReal_ne_top,
    one_mul] using hm

end DiffusionWaves
