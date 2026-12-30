-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxC

public import DiffusionWaves.Kinetic.FluidBoundsAuxK

import Mathlib.Tactic

@[expose] public section

/-!
# The norm of the gas and the smooth part, and suprema in `x`
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A bound for a continuous function almost everywhere holds everywhere. -/
lemma ae_all {u : ℝ → ℝ} (hu : Continuous u) {m : ℝ} (h : ∀ᵐ x, u x ≤ m) (x : ℝ) : u x ≤ m := by
  have h1 : Dense {x | u x ≤ m} := Measure.dense_of_ae h
  have h2 : IsClosed {x | u x ≤ m} := isClosed_le hu continuous_const
  have : x ∈ closure {x | u x ≤ m} := h1 x
  rwa [h2.closure_eq] at this

section Sp

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma l1_cont (hS : Split p γ C ε a b f d₁ g s) {t : ℝ} (ht : t ∈ Ico a b) (R : ℝ) : Continuous fun x => ∫ w in bll R, |g t x w| := by
  have hA := (g_vb hS ht 0).nonneg
  refine continuous_of_dominated (bound := fun _ => C * ε) (fun x => (continuous_abs.measurable.comp (g_meas hS t x)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun w => ?_) (integrableOn_const (bll_fin R).ne) (Eventually.of_forall fun w => ?_)
  · rw [Real.norm_eq_abs, abs_abs]
    exact ((g_vb hS ht x).2 w).trans (mul_le_of_le_one_right hA (SplitAux.wt_le_one (by norm_num) w))
  · exact (hS.g_smooth t ht w).continuous.abs

/-- The integral over a ball in terms of the norm of the gas. -/
lemma l1_norm (R : ℝ) : ∃ K > (0 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → 0 ≤ p → 0 ≤ C → 0 ≤ ε → phaseNorm p (fun z => f a z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε → ∀ t ∈ Ico a b, ∀ η ≥ (0 : ℝ),
      phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal η → ∀ x, ∫ w in bll R, |g t x w| ≤ K * (η + C * Real.exp (-(γ * (t - a))) * ε) := by
  set c := (Real.sqrt SplitAux.kA * Real.exp (-R ^ 2 / 4))⁻¹ with hc
  have hk := SplitAux.kA_pos
  have hc0 : 0 < c := by positivity
  refine ⟨c * (volume.real (bll R) + 1), by positivity, fun {p γ C ε a b f d₁ g s} hS hp hC hε ha t ht η hη hf => ae_all (l1_cont hS ht R) ?_⟩
  have h1 := hS.rough_sup t ht
  have h2 : phaseNorm p (d₁ t) ≤ ENNReal.ofReal (C * Real.exp (-(γ * (t - a))) * ε) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right ha _)
  set η' := η + C * Real.exp (-(γ * (t - a))) * ε with hη'
  have hη0 : 0 ≤ η' := by positivity
  have h3 : ∀ᵐ z : Phase, sM z.2 * |g t z.1 z.2| ≤ η' := by
    filter_upwards [PacketAux.phase_bound_ae hη hf, PacketAux.phase_bound_ae (by positivity) h2, hS.decomp t ht] with z a1 a2 a3
    have hs := SplitAux.sM_pos z.2
    have h5 : 1 ≤ ang z.2 ^ p := Real.one_le_rpow (one_le_ang _) hp
    have b1 : |f t z - eqGas 1 0 1 z| ≤ η := (le_mul_of_one_le_left (abs_nonneg _) h5).trans a1
    have b2 : |d₁ t z| ≤ C * Real.exp (-(γ * (t - a))) * ε := (le_mul_of_one_le_left (abs_nonneg _) h5).trans a2
    calc sM z.2 * |g t z.1 z.2| = |f t z - eqGas 1 0 1 z - d₁ t z| := by rw [a3, add_sub_cancel_left, abs_mul, abs_of_pos hs]
      _ ≤ |f t z - eqGas 1 0 1 z| + |d₁ t z| := abs_sub _ _
      _ ≤ _ := add_le_add b1 b2
  have h4 : ∀ᵐ x : ℝ, ∀ᵐ w : Vec3, sM w * |g t x w| ≤ η' := Measure.ae_ae_of_ae_prod h3
  filter_upwards [h4] with x hx
  have h6 : ∀ᵐ w ∂(volume.restrict (bll R)), |g t x w| ≤ c * η' := by
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem (bll_meas R)] with w hw hwR
    have hwR' : ‖w‖ ≤ R := hwR
    have h7 : c⁻¹ ≤ sM w := by
      rw [hc, inv_inv, SplitAux.sM_eq]
      have : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwR' 2
      gcongr
    have h8 : c⁻¹ * |g t x w| ≤ η' := (mul_le_mul_of_nonneg_right h7 (abs_nonneg _)).trans hw
    rwa [inv_mul_le_iff₀ hc0] at h8
  haveI : IsFiniteMeasure (volume.restrict (bll R)) := ⟨by rw [Measure.restrict_apply_univ]; exact bll_fin R⟩
  have h9 : (∫ w in bll R, |g t x w|) ≤ ∫ _w in bll R, c * η' :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _) h6
  refine h9.trans ?_
  rw [setIntegral_const, smul_eq_mul]
  have : 0 ≤ c * η' := by positivity
  nlinarith

/-- The norm of the gas in terms of the smooth part. -/
lemma norm_le (p : ℝ) : ∃ K > (0 : ℝ), ∀ {γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → 0 ≤ C → 0 ≤ ε → phaseNorm p (fun z => f a z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε → ∀ t ∈ Ico a b, ∀ A : ℝ,
      (∀ x v, |g t x v| ≤ A * SplitAux.wt 4 v) → phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤
        ENNReal.ofReal (K * A + C * Real.exp (-(γ * (t - a))) * ε) := by
  obtain ⟨K, hK, hKs⟩ := SplitAux.sM_wt p
  refine ⟨K, hK, fun {γ C ε a b f d₁ g s} hS hC hε ha t ht A hA => ?_⟩
  have hA0 : 0 ≤ A := (show SplitAux.VB 4 A (g t 0) from ⟨g_meas hS t 0, hA 0⟩).nonneg
  have h1 := hS.rough_sup t ht
  have h2 : phaseNorm p (d₁ t) ≤ ENNReal.ofReal (C * Real.exp (-(γ * (t - a))) * ε) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right ha _)
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [PacketAux.phase_bound_ae (by positivity) h2, hS.decomp t ht] with z a2 a3
  refine ENNReal.ofReal_le_ofReal ?_
  have hs := SplitAux.sM_pos z.2
  have hq : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos _) _
  have h5 : ang z.2 ^ p * sM z.2 ≤ K := by
    have := (SplitAux.vb_near hKs).2 z.2
    rwa [abs_of_pos hs] at this
  have h6 : |g t z.1 z.2| ≤ A := (hA z.1 z.2).trans (mul_le_of_le_one_right hA0 (SplitAux.wt_le_one (by norm_num) _))
  rw [a3]
  calc _ ≤ ang z.2 ^ p * (|d₁ t z| + |sM z.2 * g t z.1 z.2|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hq.le
    _ = ang z.2 ^ p * |d₁ t z| + (ang z.2 ^ p * sM z.2) * |g t z.1 z.2| := by rw [abs_mul, abs_of_pos hs]; ring
    _ ≤ C * Real.exp (-(γ * (t - a))) * ε + K * A := by gcongr
    _ = _ := add_comm _ _

end Sp

/-! ### Suprema in `x` -/

/-- A pointwise bound by integrals of the squares of the function and of its derivative. -/
lemma sob {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') {l : ℝ} (hl : 0 < l) (x : ℝ) :
    ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal (2 * l) * (∫⁻ y, ENNReal.ofReal (u y ^ 2)) + ENNReal.ofReal l⁻¹ * ∫⁻ y, ENNReal.ofReal (u' y ^ 2) := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hl' : 0 < l⁻¹ := inv_pos.mpr hl
  set β := x + l⁻¹ with hβ
  have hxβ : x < β := by linarith
  obtain ⟨y, hy, hys⟩ := small_value (m := fun y => u y ^ 2) hxβ ((cu.pow 2).intervalIntegrable _ _) le_rfl
  have e1 : β - x = l⁻¹ := by rw [hβ]; ring
  rw [e1, div_inv_eq_mul] at hys
  have h1 : u y ^ 2 - u x ^ 2 = ∫ r in x..y, 2 * u r * u' r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => u r ^ 2) (fun r _ => ?_) ((by fun_prop : Continuous fun r => 2 * u r * u' r).intervalIntegrable _ _)]
    have := (hu r).pow 2
    refine this.congr_deriv ?_
    push_cast; ring
  have cG : Continuous fun r => l * u r ^ 2 + l⁻¹ * u' r ^ 2 := by fun_prop
  have h2 : -(∫ r in x..y, 2 * u r * u' r) ≤ ∫ r in x..β, (l * u r ^ 2 + l⁻¹ * u' r ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine (intervalIntegral.integral_mono_on hy.1 ((by fun_prop : Continuous fun r => -(2 * u r * u' r)).intervalIntegrable _ _)
      (cG.intervalIntegrable _ _) fun r _ => ?_).trans
      (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 (Eventually.of_forall fun r => by simp only [Pi.zero_apply]; positivity) (cG.intervalIntegrable _ _))
    have h3 := sq_nonneg (l * u r + u' r)
    have h4 : l * u r ^ 2 + l⁻¹ * u' r ^ 2 + 2 * u r * u' r = l⁻¹ * (l * u r + u' r) ^ 2 := by field_simp; ring
    have h5 := mul_nonneg hl'.le h3
    linarith
  have h6 : u x ^ 2 ≤ ∫ r in x..β, (2 * l * u r ^ 2 + l⁻¹ * u' r ^ 2) := by
    have e : ∫ r in x..β, (2 * l * u r ^ 2 + l⁻¹ * u' r ^ 2) = (∫ r in x..β, u r ^ 2) * l + ∫ r in x..β, (l * u r ^ 2 + l⁻¹ * u' r ^ 2) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add ((by fun_prop : Continuous fun r => u r ^ 2 * l).intervalIntegrable _ _)
        (cG.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [e]; linarith
  have cu2 : Measurable fun y => ENNReal.ofReal (u y ^ 2) := (cu.pow 2).measurable.ennreal_ofReal
  have cu3 : Measurable fun y => ENNReal.ofReal (u' y ^ 2) := (hc.pow 2).measurable.ennreal_ofReal
  refine (ENNReal.ofReal_le_ofReal h6).trans ?_
  rw [intervalIntegral.integral_of_le hxβ.le, ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun r => 2 * l * u r ^ 2 + l⁻¹ * u' r ^ 2).integrableOn_Ioc) (Eventually.of_forall fun r => by simp only [Pi.zero_apply]; positivity)]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← lintegral_const_mul _ cu2, ← lintegral_const_mul _ cu3, ← lintegral_add_left (cu2.const_mul _)]
  refine lintegral_congr fun r => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hl'.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The same for functions with values in `L²(ℝ³)`. -/
lemma sobV {h h' : ℝ → Vec3 → ℝ} (hd : ∀ x v, HasDerivAt (fun x => h x v) (h' x v) x) (hc : ∀ v, Continuous fun x => h' x v)
    (i1 : Integrable fun z : Phase => h z.1 z.2 ^ 2) (i2 : Integrable fun z : Phase => h' z.1 z.2 ^ 2) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    FB.nn 0 (h x) ≤ ENNReal.ofReal (2 * l * psq 0 h + l⁻¹ * psq 0 h') := by
  have hl' : 0 < l⁻¹ := inv_pos.mpr hl
  have ps : ∀ {k : ℝ → Vec3 → ℝ}, (Integrable fun z : Phase => k z.1 z.2 ^ 2) → ENNReal.ofReal (psq 0 k) = ∫⁻ v, ∫⁻ x, ENNReal.ofReal (k x v ^ 2) := fun {k} hk => by
    have e : psq 0 k = ∫ z : Phase, k z.1 z.2 ^ 2 := by unfold psq; simp only [pow_zero, one_mul]
    rw [e, ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall fun z => sq_nonneg _)]
    exact lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3)) _ hk.1.aemeasurable.ennreal_ofReal
  have p1 : 0 ≤ psq 0 h := integral_nonneg fun z => by simp only [pow_zero, one_mul]; exact sq_nonneg _
  have p2 : 0 ≤ psq 0 h' := integral_nonneg fun z => by simp only [pow_zero, one_mul]; exact sq_nonneg _
  have m2 : AEMeasurable fun v : Vec3 => ∫⁻ x, ENNReal.ofReal (h x v ^ 2) :=
    (i1.1.aemeasurable.ennreal_ofReal.prod_swap : AEMeasurable (fun q : Vec3 × ℝ => ENNReal.ofReal (h q.2 q.1 ^ 2)) _).lintegral_prod_right'
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * l), ENNReal.ofReal_mul hl'.le, ps i1, ps i2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' (m2.const_mul _)]
  unfold FB.nn
  refine lintegral_mono fun v => ?_
  simp only [pow_zero, one_mul]
  exact sob (fun x => hd x v) (hc v) hl x

end DiffusionWaves.GF
