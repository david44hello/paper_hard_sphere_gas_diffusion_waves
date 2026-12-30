-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.GrowthAuxPacket

import Mathlib.Tactic

@[expose] public section

/-! # The collisions of a gas that is close to `M` in the mean -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

theorem wcn_maxwellian_meas (ρ θ : ℝ) : Measurable (maxwellian ρ 0 θ) := by
  unfold maxwellian
  fun_prop

theorem wcn_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

/-- The Maxwellian has the same value for the product before and after a collision. -/
theorem wcn_maxwellian_cons (ρ θ : ℝ) (v w : Vec3) (σ : Sphere2) :
    maxwellian ρ 0 θ (vPost v w σ.1) * maxwellian ρ 0 θ (wPost v w σ.1) = maxwellian ρ 0 θ v * maxwellian ρ 0 θ w := by
  have h := norm_sq_vPost_add_wPost v w σ
  have key : ∀ x y : Vec3, maxwellian ρ 0 θ x * maxwellian ρ 0 θ y =
      (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) ^ 2 * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * θ)) := by
    intro x y
    unfold maxwellian
    rw [sub_zero, sub_zero, show -(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * θ) = -‖x‖ ^ 2 / (2 * θ) + -‖y‖ ^ 2 / (2 * θ) by ring, Real.exp_add]
    ring
  rw [key, key, h]

theorem wcn_weight {p B x : ℝ} (hp : 6 < p) (w : Vec3) (hx : 0 ≤ x) (h : ang w ^ p * x ≤ B) :
    ang w * x ≤ B * ang w ^ (-4 : ℝ) := by
  have hw := ang_pos w
  have h1 : ang w ^ (5 : ℝ) * x ≤ B :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)) hx).trans h
  have h2 : ang w * x = ang w ^ (5 : ℝ) * x * ang w ^ (-4 : ℝ) := by
    rw [mul_right_comm, ← Real.rpow_add hw]
    norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hw.le _)

/-- **The collisions are small in the mean** if the gas is close to the Maxwellian in the mean. -/
theorem wcn_Q_l1 {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ C ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) → (∀ᵐ v : Vec3 ∂volume, ang v ^ p * |g v - maxwellian ρ 0 θ v| ≤ W) →
      (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤ ENNReal.ofReal C * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * |g v - maxwellian ρ 0 θ v|) := by
  obtain ⟨A, hA, hAb⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let B := W + A
  have hB : 0 ≤ B := by unfold B; linarith
  refine ⟨2 * (2 * B * I + 2 * A * I), by positivity, ?_⟩
  intro g hg hg0 hgb
  let M := maxwellian ρ 0 θ
  have hM : Measurable M := wcn_maxwellian_meas ρ θ
  have hM0 : ∀ v, 0 ≤ M v := fun v => (maxwellian_pos hρ hθ 0 v).le
  let k : Vec3 → ℝ := fun v => |g v - M v|
  have hk : Measurable k := continuous_abs.measurable.comp (hg.sub hM)
  have hk0 : ∀ v, 0 ≤ k v := fun v => abs_nonneg _
  let D : Vec3 → Vec3 → ℝ := fun v w => |g v * g w - M v * M w|
  have hgB : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ B := by
    filter_upwards [hgb] with v hv
    have h1 : g v ≤ |g v - M v| + M v := by linarith [le_abs_self (g v - M v)]
    have h2 : 0 ≤ ang v ^ p := Real.rpow_nonneg (ang_pos v).le _
    calc _ ≤ ang v ^ p * (|g v - M v| + M v) := mul_le_mul_of_nonneg_left h1 h2
      _ = ang v ^ p * |g v - M v| + ang v ^ p * M v := by ring
      _ ≤ _ := add_le_add hv (hAb v)
  have hfin : weightedSupENNVel p g ≤ ENNReal.ofReal B := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hgB] with v hv
    rw [abs_of_nonneg (hg0 v)]
    exact ENNReal.ofReal_le_ofReal hv
  have h1 := lintegral_abs_Q_slice_le hp hB hg hg0 hfin
  have hvp : Measurable fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1 := by unfold vPost; fun_prop
  have hwp : Measurable fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1 := by unfold wPost; fun_prop
  have hDm : Measurable fun q : Vec3 × Vec3 => D q.1 q.2 := by
    have a1 : Measurable fun q : Vec3 × Vec3 => g q.1 * g q.2 := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
    have a2 : Measurable fun q : Vec3 × Vec3 => M q.1 * M q.2 := (hM.comp measurable_fst).mul (hM.comp measurable_snd)
    exact continuous_abs.measurable.comp (a1.sub a2)
  let F1 : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞ := fun q => ENNReal.ofReal ‖q.1.1 - q.1.2‖ * ENNReal.ofReal (D q.1.1 q.1.2)
  let F2 : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞ := fun q => ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
    ENNReal.ofReal (D (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1))
  have hnm : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖ := by fun_prop
  have hF1 : Measurable F1 := hnm.mul ((hDm.comp measurable_fst).ennreal_ofReal)
  have hF2 : Measurable F2 := hnm.mul ((hDm.comp (hvp.prodMk hwp)).ennreal_ofReal)
  -- the products after the collision
  have hex : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F2 ((v, w), σ) ∂sphereProb) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F1 ((v, w), σ) ∂sphereProb :=
    collision_exchange_lintegral (fun _ _ v' w' => ENNReal.ofReal (D v' w')) ((hDm.comp measurable_snd).ennreal_ofReal)
  have h2 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|) ∂sphereProb) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (F2 ((v, w), σ) + F1 ((v, w), σ)) ∂sphereProb := by
    refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
    change _ ≤ ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D (vPost v w σ.1) (wPost v w σ.1)) + ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D v w)
    rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hc : M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w := wcn_maxwellian_cons ρ θ v w σ
    rw [hc]
    have h3 := abs_sub_le (g (vPost v w σ.1) * g (wPost v w σ.1)) (M v * M w) (g v * g w)
    rwa [abs_sub_comm (M v * M w)] at h3
  have hs1 : ∀ v w : Vec3, Measurable fun σ : Sphere2 => F2 ((v, w), σ) := fun v w =>
    hF2.comp (measurable_const.prodMk measurable_id)
  have hin2 : Measurable fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, F2 (q, σ) ∂sphereProb := Measurable.lintegral_prod_right' hF2
  have hin2v : ∀ v : Vec3, Measurable fun w : Vec3 => ∫⁻ σ : Sphere2, F2 ((v, w), σ) ∂sphereProb := fun v =>
    hin2.comp (measurable_const.prodMk measurable_id)
  have hin3 : Measurable fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F2 ((v, w), σ) ∂sphereProb :=
    Measurable.lintegral_prod_right' (f := fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, F2 (q, σ) ∂sphereProb) hin2
  have h3 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (F2 ((v, w), σ) + F1 ((v, w), σ)) ∂sphereProb) =
      2 * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D v w) := by
    have e1 : ∀ v w : Vec3, (∫⁻ σ : Sphere2, (F2 ((v, w), σ) + F1 ((v, w), σ)) ∂sphereProb) =
        (∫⁻ σ : Sphere2, F2 ((v, w), σ) ∂sphereProb) + ∫⁻ σ : Sphere2, F1 ((v, w), σ) ∂sphereProb := fun v w =>
      lintegral_add_left (hs1 v w) _
    simp only [e1]
    have e2 : ∀ v : Vec3, (∫⁻ w : Vec3, ((∫⁻ σ : Sphere2, F2 ((v, w), σ) ∂sphereProb) + ∫⁻ σ : Sphere2, F1 ((v, w), σ) ∂sphereProb)) =
        (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F2 ((v, w), σ) ∂sphereProb) + ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F1 ((v, w), σ) ∂sphereProb := fun v =>
      lintegral_add_left (hin2v v) _
    simp only [e2]
    rw [lintegral_add_left hin3, hex, ← two_mul]
    congr 1
    refine lintegral_congr fun v => lintegral_congr fun w => ?_
    simp [F1]
  -- the products before the collision
  let X : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (ang v ^ 2 * k v)
  let Y : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (ang v ^ (-4 : ℝ))
  have hXm : Measurable X := ((wcn_ang_meas.pow_const 2).mul hk).ennreal_ofReal
  have hYm : Measurable Y := (wcn_ang_meas.pow_const (-4 : ℝ)).ennreal_ofReal
  have hYI : (∫⁻ v, Y v) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_ang_rpow_neg (by norm_num)) (Eventually.of_forall fun v => Real.rpow_nonneg (ang_pos v).le _)).symm
  have h4 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D v w) ≤
      ENNReal.ofReal (2 * B) * X v * Y w + ENNReal.ofReal (2 * A) * Y v * X w := by
    refine Eventually.of_forall fun v => ?_
    filter_upwards [hgB] with w hw
    have hav := ang_pos v
    have haw := ang_pos w
    have b1 : ang w * g w ≤ B * ang w ^ (-4 : ℝ) := wcn_weight hp w (hg0 w) hw
    have b2 : ang v * M v ≤ A * ang v ^ (-4 : ℝ) := wcn_weight hp v (hM0 v) (hAb v)
    have b3 : D v w ≤ k v * g w + M v * k w := by
      have : g v * g w - M v * M w = (g v - M v) * g w + M v * (g w - M w) := by ring
      unfold D
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hg0 w), abs_of_nonneg (hM0 v)]
    have b4 : ang v ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
    have b5 : ang w ≤ ang w ^ 2 := by nlinarith [one_le_ang w]
    have y1 : 0 ≤ ang v ^ (-4 : ℝ) := Real.rpow_nonneg hav.le _
    have y2 : 0 ≤ ang w ^ (-4 : ℝ) := Real.rpow_nonneg haw.le _
    have c1 : ang v * k v * (ang w * g w) ≤ ang v ^ 2 * k v * (B * ang w ^ (-4 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right b4 (hk0 v)) b1 (mul_nonneg haw.le (hg0 w)) (mul_nonneg (sq_nonneg _) (hk0 v))
    have c2 : ang v * M v * (ang w * k w) ≤ A * ang v ^ (-4 : ℝ) * (ang w ^ 2 * k w) :=
      mul_le_mul b2 (mul_le_mul_of_nonneg_right b5 (hk0 w)) (mul_nonneg haw.le (hk0 w)) (mul_nonneg hA.le y1)
    have c3 : ‖v - w‖ * D v w ≤ 2 * B * (ang v ^ 2 * k v) * ang w ^ (-4 : ℝ) + 2 * A * ang v ^ (-4 : ℝ) * (ang w ^ 2 * k w) := by
      calc _ ≤ (2 * ang v * ang w) * (k v * g w + M v * k w) :=
            mul_le_mul (norm_sub_le_two_ang_mul v w) b3 (abs_nonneg _) (by positivity)
        _ = 2 * (ang v * k v * (ang w * g w)) + 2 * (ang v * M v * (ang w * k w)) := by ring
        _ ≤ _ := by linarith
    have p1 : 0 ≤ ang v ^ 2 * k v := mul_nonneg (sq_nonneg _) (hk0 v)
    have p2 : 0 ≤ ang w ^ 2 * k w := mul_nonneg (sq_nonneg _) (hk0 w)
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal c3).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A * ang v ^ (-4 : ℝ)), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A)]
  have h5 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D v w)) ≤
      (ENNReal.ofReal (2 * B) * ENNReal.ofReal I + ENNReal.ofReal (2 * A) * ENNReal.ofReal I) * ∫⁻ v, X v := by
    calc _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, (ENNReal.ofReal (2 * B) * X v * Y w + ENNReal.ofReal (2 * A) * Y v * X w) := by
          refine lintegral_mono_ae ?_
          filter_upwards [h4] with v hv using lintegral_mono_ae hv
      _ = ∫⁻ v : Vec3, (ENNReal.ofReal (2 * B) * X v * ENNReal.ofReal I + ENNReal.ofReal (2 * A) * Y v * ∫⁻ w, X w) := by
          refine lintegral_congr fun v => ?_
          rw [lintegral_add_left (hYm.const_mul _), lintegral_const_mul _ hYm, lintegral_const_mul _ hXm, hYI]
      _ = _ := by
          rw [lintegral_add_left ((hXm.const_mul _).mul_const _), lintegral_mul_const _ (hXm.const_mul _), lintegral_const_mul _ hXm,
            lintegral_mul_const _ (hYm.const_mul _), lintegral_const_mul _ hYm, hYI]
          ring
  calc _ ≤ 2 * ((ENNReal.ofReal (2 * B) * ENNReal.ofReal I + ENNReal.ofReal (2 * A) * ENNReal.ofReal I) * ∫⁻ v, X v) :=
        h1.trans (h2.trans (h3.le.trans (mul_le_mul_right h5 2)))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp [X, k, M]

end DiffusionWaves
