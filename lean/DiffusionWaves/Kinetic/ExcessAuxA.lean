-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.EntropyCutoffAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# The conservation laws against a test function of `x`
-/

namespace DiffusionWaves.ExcessAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `φ` is measurable, at most `⟨v⟩²`, and a collision invariant. -/
structure Inv (φ : Vec3 → ℝ) : Prop where
  meas : Measurable φ
  bd : ∀ v, |φ v| ≤ ang v ^ 2
  coll : ∀ (v w : Vec3) (σ : Sphere2), φ (vPost v w σ.1) + φ (wPost v w σ.1) = φ v + φ w

/-- `∫ Q(g, g) φ dv = 0`. -/
lemma Inv.orth {φ : Vec3 → ℝ} (hφ : Inv φ) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v : Vec3 => Q g v * φ v) volume ∧ ∫ v : Vec3, Q g v * φ v = 0 := by
  obtain ⟨h1, _, h3⟩ := integral_mul_Q_eq_quarter hp hW zero_le_one hg.meas (ψ := φ) hφ.meas hg.nonneg hg.bound
    (fun v => by rw [one_mul]; exact hφ.bd v)
  have e : (fun v : Vec3 => Q g v * φ v) = fun v => φ v * Q g v := funext fun v => mul_comm _ _
  rw [e]
  refine ⟨h1, ?_⟩
  rw [h3]
  have h0 : ∀ q : (Vec3 × Vec3) × Sphere2,
      φ q.1.1 + φ q.1.2 - φ (vPost q.1.1 q.1.2 q.2.1) - φ (wPost q.1.1 q.1.2 q.2.1) = 0 := fun q => by
    linarith [hφ.coll q.1.1 q.1.2 q.2]
  simp [h0]

/-- The function `f φ` and its flux have a majorant that does not depend on `x`. -/
lemma Inv.slice {φ : Vec3 → ℝ} (hφ : Inv φ) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    (∀ᵐ v : Vec3 ∂volume, ‖g v * φ v‖ ≤ W * ang v ^ (-(p - 3))) ∧
      ∀ᵐ v : Vec3 ∂volume, ‖v 0 * (g v * φ v)‖ ≤ W * ang v ^ (-(p - 3)) := by
  have key : ∀ᵐ v : Vec3 ∂volume, ang v * |g v * φ v| ≤ W * ang v ^ (-(p - 3)) := by
    filter_upwards [ec_ae_vel hW hg.bound] with v hv
    have h3 : ang v ^ (-(p - 3)) = ang v ^ (-p) * ang v ^ 3 := by
      rw [show -(p - 3) = -p + ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add (ang_pos v), Real.rpow_natCast]
    rw [abs_mul, h3]
    calc ang v * (|g v| * |φ v|) ≤ ang v * ((W * ang v ^ (-p)) * ang v ^ 2) := by
          have := ang_pos v
          have := hφ.bd v
          gcongr
      _ = _ := by ring
  constructor
  · filter_upwards [key] with v hv
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)).trans hv
  · filter_upwards [key] with v hv
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (ec_coord_le v 0) (abs_nonneg _)).trans hv

/-- The integral over the phase space as an iterated integral. -/
lemma Inv.iterate {φ : Vec3 → ℝ} (hφ : Inv φ) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {G : Phase → ℝ} (hG : Measurable G)
    (hn : ∀ z, 0 ≤ G z) (hb : phaseNorm p G ≤ ENNReal.ofReal W) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    (∫ z : Phase, χ z.1 * (G z * φ z.2)) = ∫ x, χ x * ∫ v, G (x, v) * φ v := by
  have hI : Integrable (fun v : Vec3 => W * ang v ^ (-(p - 3))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul W
  have hχi : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχs
  have hm : Measurable fun z : ℝ × Vec3 => χ z.1 * (G z * φ z.2) :=
    (hχ.continuous.measurable.comp measurable_fst).mul (hG.mul (hφ.meas.comp measurable_snd))
  have hi : Integrable (fun z : ℝ × Vec3 => χ z.1 * (G z * φ z.2)) (volume.prod volume) := by
    refine (hχi.norm.mul_prod hI).mono' hm.aestronglyMeasurable ?_
    have hmb : MeasurableSet {z : ℝ × Vec3 | ‖χ z.1 * (G z * φ z.2)‖ ≤ ‖χ z.1‖ * (W * ang z.2 ^ (-(p - 3)))} := by
      refine measurableSet_le hm.norm ?_
      exact ((hχ.continuous.measurable.comp measurable_fst).norm).mul
        (((measurable_ang.comp measurable_snd).pow_const _).const_mul W)
    refine (Measure.ae_prod_iff_ae_ae hmb).mpr ?_
    filter_upwards [ec_ae_velAdm hG hn hb] with x hx
    filter_upwards [(hφ.slice hp hW hx).1] with v hv
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [integral_const_mul])

/-- The rate of change of `∫ χ f φ` is at most `∫ |χ'|` times the third moment. -/
lemma Inv.rate {φ : Vec3 → ℝ} (hφ : Inv φ) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {G : Phase → ℝ} (hG : Measurable G)
    (hn : ∀ z, 0 ≤ G z) (hb : phaseNorm p G ≤ ENNReal.ofReal W) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    (hv : (∫ x, |deriv χ x|) ≤ 2) :
    ‖∫ z : Phase, (χ z.1 * (Q (fun w => G (z.1, w)) z.2 * φ z.2) + z.2 0 * deriv χ z.1 * (G z * φ z.2))‖ ≤
      2 * ∫ v : Vec3, W * ang v ^ (-(p - 3)) := by
  have hI : Integrable (fun v : Vec3 => W * ang v ^ (-(p - 3))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul W
  set B := ∫ v : Vec3, W * ang v ^ (-(p - 3)) with hB
  have hB0 : 0 ≤ B := integral_nonneg fun v => mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _)
  by_cases hi : Integrable (fun z : ℝ × Vec3 =>
      χ z.1 * (Q (fun w => G (z.1, w)) z.2 * φ z.2) + z.2 0 * deriv χ z.1 * (G z * φ z.2)) (volume.prod volume)
  swap
  · rw [Measure.volume_eq_prod, integral_undef hi, norm_zero]
    positivity
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have hd : Integrable (fun x => |deriv χ x|) volume :=
    ((hχ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hχs.deriv).abs
  refine (norm_integral_le_of_norm_le (hd.mul_const B) ?_).trans ?_
  · filter_upwards [ec_ae_velAdm hG hn hb] with x hx
    obtain ⟨i1, e1⟩ := hφ.orth hp hW hx
    have b2 := (hφ.slice hp hW hx).2
    have i2 : Integrable (fun v : Vec3 => v 0 * (G (x, v) * φ v)) volume := by
      refine hI.mono' (Measurable.aestronglyMeasurable ?_) b2
      exact (by fun_prop : Measurable fun v : Vec3 => v 0).mul (hx.meas.mul hφ.meas)
    have e : (∫ v : Vec3, (χ x * (Q (fun w => G (x, w)) v * φ v) + v 0 * deriv χ x * (G (x, v) * φ v))) =
        deriv χ x * ∫ v : Vec3, v 0 * (G (x, v) * φ v) := by
      have e2 : (fun v : Vec3 => χ x * (Q (fun w => G (x, w)) v * φ v) + v 0 * deriv χ x * (G (x, v) * φ v)) =
          fun v => χ x * (Q (fun w => G (x, w)) v * φ v) + deriv χ x * (v 0 * (G (x, v) * φ v)) := by
        funext v; ring
      rw [e2, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, mul_zero, zero_add]
    change ‖∫ v : Vec3, (χ x * (Q (fun w => G (x, w)) v * φ v) + v 0 * deriv χ x * (G (x, v) * φ v))‖ ≤ _
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hI b2) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hv hB0

/-- **The conservation law** against a test function of `x` whose total variation is at most two. -/
theorem Inv.weak {φ : Vec3 → ℝ} (hφ : Inv φ) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hw : ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) {t : ℝ} (ht : 0 ≤ t)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (hv : (∫ x, |deriv χ x|) ≤ 2) :
    |(∫ x, χ x * ∫ v, f t (x, v) * φ v) - ∫ x, χ x * ∫ v, f 0 (x, v) * φ v| ≤
      (2 * ∫ v : Vec3, W * ang v ^ (-(p - 3))) * t := by
  have hsol : IsSolution 1 p 0 (Icc 0 t) f f₀ := ⟨hf.meas, fun s hs => hf.nonneg s hs.1, fun T hT => hf.bounded T hT.1, hf.init,
    hf.mild.mono fun z hz s hs => hz s hs.1⟩
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp ht hsol
  have tb := test_balance hp ht hsol hy hχ hχs (k := fun _ _ v => φ v) (hφ.meas.comp measurable_snd)
    (fun r _ y' v => contDiffAt_const) (Ck := 1) (fun r _ y' v => by
      have := pow_nonneg (ang_pos v).le 2
      simp only [deriv_const, abs_zero, one_mul]
      exact ⟨hφ.bd v, this, this⟩) (s := 0) (t := t) le_rfl ht le_rfl
  simp only [deriv_const, mul_zero, add_zero] at tb
  have hm := ec_meas_slice hf.meas
  rw [hφ.iterate hp hW (hm t) (hf.nonneg t ht) (hw t ht) hχ hχs,
    hφ.iterate hp hW (hm 0) (hf.nonneg 0 (Set.mem_Ici.mpr le_rfl)) (hw 0 le_rfl) hχ hχs] at tb
  rw [tb, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ∫ v : Vec3, W * ang v ^ (-(p - 3))) fun r hr => ?_).trans ?_
  · rw [uIoc_of_le ht] at hr
    exact hφ.rate hp hW (hm r) (hf.nonneg r hr.1.le) (hw r hr.1.le) hχ hχs hv
  · rw [sub_zero, abs_of_nonneg ht]

lemma inv_one : Inv fun _ => 1 :=
  ⟨measurable_const, fun v => by rw [abs_one]; exact one_le_pow₀ (one_le_ang v), fun _ _ _ => rfl⟩

lemma inv_coord (i : Fin 3) : Inv fun v => v i :=
  ⟨by fun_prop, fun v => (ec_coord_le v i).trans (by nlinarith [one_le_ang v]), fun v w σ => ec_post_coord v w σ i⟩

lemma inv_sq : Inv fun v => ‖v‖ ^ 2 :=
  ⟨by fun_prop, fun v => by rw [abs_of_nonneg (sq_nonneg _), ang_sq]; linarith, fun v w σ => norm_sq_vPost_add_wPost v w σ⟩

end DiffusionWaves.ExcessAux
