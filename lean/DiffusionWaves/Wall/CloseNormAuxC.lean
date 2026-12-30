-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import DiffusionWaves.Cited

public import GasFollowsEuler.Steps.ConvergeAux

import Mathlib.Tactic

@[expose] public section

/-! # The collisions near the Maxwellian, for bounded and for large velocities -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem wcn_gas_eq (ρ θ : ℝ) : (⟨ρ, 0, θ⟩ : State).gas = maxwellian ρ 0 θ := by
  unfold State.gas
  rw [zero_smul]

theorem wcn_box {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ m > (0 : ℝ), ∃ B ≥ (1 : ℝ), (⟨ρ, 0, θ⟩ : State).InBox m B := by
  refine ⟨min ρ θ, lt_min hρ hθ, max 1 (max ρ θ), le_max_left _ _, ?_⟩
  refine ⟨min_le_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, min_le_right _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
  change |(0 : ℝ)| ≤ _
  rw [abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem wcn_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  have h := ang_sq v
  have h1 := ang_pos v
  nlinarith [norm_nonneg v]

theorem wcn_nu_lower {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) : ∃ c > (0 : ℝ), ∀ v : Vec3, c ≤ nu (maxwellian ρ 0 θ) v := by
  obtain ⟨m, hm, B, hB, hbox⟩ := wcn_box hρ hθ
  obtain ⟨c, hc, h⟩ := ConvergeAux.box_nu_lower hm hB
  refine ⟨c, hc, fun v => ?_⟩
  have h1 := (h _ hbox v).2
  rw [wcn_gas_eq] at h1
  exact (le_mul_of_one_le_right hc.le (one_le_ang v)).trans h1

/-- For bounded velocities the collisions are small if the flux of `(g - M)²` is small. -/
theorem wcn_remainder {p A ρ θ R δ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hA : 0 ≤ A) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ N > (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |g w - maxwellian ρ 0 θ w| ≤ A) →
      ∀ v : Vec3, ‖v‖ ≤ R → ang v ^ p * |g v - maxwellian ρ 0 θ v| ≤ A →
        |Q g v + nu (maxwellian ρ 0 θ) v * (g v - maxwellian ρ 0 θ v)| ≤ δ + N * ∫ w : Vec3, |w 0 - v 0| * (g w - maxwellian ρ 0 θ w) ^ 2 := by
  obtain ⟨m, hm, B, hB, hbox⟩ := wcn_box hρ hθ
  obtain ⟨A₀, hA₀, hM⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  obtain ⟨N, hN, h⟩ := ConvergeAux.remainder_uniform (B := B) carleman_representation hp (hA.trans (le_max_left A A₀)) hm hR hδ
  refine ⟨N, hN, fun g hg hg0 hb v hv hbv => ?_⟩
  have h1 := h _ hbox (by rw [wcn_gas_eq]; exact fun w => (hM w).trans (le_max_right _ _)) g hg hg0
    (by rw [wcn_gas_eq]; filter_upwards [hb] with w hw using hw.trans (le_max_left _ _)) v hv
    (by rw [wcn_gas_eq]; exact hbv.trans (le_max_left _ _))
  rwa [wcn_gas_eq] at h1

set_option maxHeartbeats 1600000 in
/-- **The gain is smaller than the loss** if the gas is close to the Maxwellian in a weaker norm. -/
theorem wcn_high_velocity {p q ρ θ W ε : ℝ} (hp : 6 < p) (hq : 6 < q) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ ξ > (0 : ℝ), ∀ N ≥ ε, ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |g w - maxwellian ρ 0 θ w| ≤ W ∧ ang w ^ p * |g w - maxwellian ρ 0 θ w| ≤ N ∧
        ang w ^ q * |g w - maxwellian ρ 0 θ w| ≤ ξ) →
      ∀ v : Vec3, ang v ^ p * |g v - maxwellian ρ 0 θ v| ≤ W → ang v ^ p * |g v - maxwellian ρ 0 θ v| ≤ N →
        ang v ^ q * |g v - maxwellian ρ 0 θ v| ≤ ξ →
        ang v ^ p * |Q g v + nu (maxwellian ρ 0 θ) v * (g v - maxwellian ρ 0 θ v)| ≤ nu (maxwellian ρ 0 θ) v * ((1 - η) * N) := by
  obtain ⟨m, hm, B, hB, hbox⟩ := wcn_box hρ hθ
  obtain ⟨A₀, hA₀, hM⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  obtain ⟨c, hc, hnu⟩ := wcn_nu_lower hρ hθ
  obtain ⟨η₀, hη₀, hgain⟩ := ConvergeAux.gain_uniform cited.gainLoss carleman_representation hp (hW.trans (le_max_left W A₀)) hm hB
  obtain ⟨R, hR, n₀, hn₀, hlarge⟩ := hgain (η₀ / 2 * ε) (mul_pos (half_pos hη₀.1) hε)
  let M := maxwellian ρ 0 θ
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hangm : Measurable ang := by unfold ang angR; fun_prop
  let I₁ := ∫ w : Vec3, ang w ^ (-(q - 1))
  let I₂ := ∫ w : Vec3, ang w ^ (-(4 : ℝ))
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hi₁ : Integrable fun w : Vec3 => ang w ^ (-(q - 1)) := integrable_ang_rpow_neg (by linarith)
  have hi₂ : Integrable fun w : Vec3 => ang w ^ (-(4 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  let κ := c * (1 + R) ^ (-p) * (ε / 2)
  have hR1 : 0 < 1 + R := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨N₁, hN₁, hsmall⟩ := wcn_remainder hq hρ hθ zero_le_one (show 0 < R by linarith) (half_pos hκ)
  let Z := N₁ * (2 * (1 + R) * I₂)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  let ξ := min 1 (min (n₀ / (I₁ + 1)) (κ / 2 / (Z + 1)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ1 : ξ ≤ 1 := min_le_left _ _
  have hξ2 : ξ * I₁ ≤ n₀ := by
    have h1 : ξ ≤ n₀ / (I₁ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc ξ * I₁ ≤ n₀ / (I₁ + 1) * (I₁ + 1) := mul_le_mul h1 (by linarith) hI₁ (by positivity)
      _ = n₀ := div_mul_cancel₀ _ (by positivity)
  have hξ3 : ξ * Z ≤ κ / 2 := by
    have h1 : ξ ≤ κ / 2 / (Z + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc ξ * Z ≤ κ / 2 / (Z + 1) * (Z + 1) := mul_le_mul h1 (by linarith) hZ (by positivity)
      _ = κ / 2 := div_mul_cancel₀ _ (by positivity)
  have hη1 : η₀ / 2 < 1 := by linarith [hη₀.2]
  refine ⟨η₀ / 2, ⟨half_pos hη₀.1, hη1⟩, ξ, hξ, ?_⟩
  intro N hN g hg hg0 hb v hvW hvN hvξ
  have hNpos : 0 < N := hε.trans_le hN
  have hav := ang_pos v
  have hwp : 0 < ang v ^ p := Real.rpow_pos_of_pos hav _
  have hν : 0 < nu M v := hc.trans_le (hnu v)
  have hkm : Measurable fun w => |g w - M w| := continuous_abs.measurable.comp (hg.sub hMm)
  rcases le_total R ‖v‖ with hRv | hvR
  · -- large velocities
    let b := min W N
    have hb0 : 0 ≤ b := le_min hW hNpos.le
    have hmom : (∫ w, ang w * |g w - M w|) ≤ n₀ := by
      have hdom : ∀ᵐ w : Vec3 ∂volume, ang w * |g w - M w| ≤ ξ * ang w ^ (-(q - 1)) := by
        filter_upwards [hb] with w hw
        have haw := ang_pos w
        have h1 : ang w * |g w - M w| = ang w ^ q * |g w - M w| * ang w ^ (-(q - 1)) := by
          rw [mul_right_comm, ← Real.rpow_add haw, show q + -(q - 1) = 1 by ring, Real.rpow_one]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hw.2.2 (Real.rpow_nonneg haw.le _)
      calc _ ≤ ∫ w, ξ * ang w ^ (-(q - 1)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)) (hi₁.const_mul _) hdom
        _ = ξ * I₁ := integral_const_mul _ _
        _ ≤ n₀ := hξ2
    have h1 := hlarge _ hbox (by rw [wcn_gas_eq]; exact fun w => (hM w).trans (le_max_right _ _)) g hg hg0 b hb0
      ((min_le_left _ _).trans (le_max_left _ _))
      (by rw [wcn_gas_eq]; filter_upwards [hb] with w hw using le_min hw.1 hw.2.1)
      (by rw [wcn_gas_eq]; exact hmom) v hRv (by rw [wcn_gas_eq]; exact le_min hvW hvN)
    rw [wcn_gas_eq] at h1
    have h2 : (1 - η₀) * b + η₀ / 2 * ε ≤ (1 - η₀ / 2) * N := by
      have h3 : (1 - η₀) * b ≤ (1 - η₀) * N := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [hη₀.2])
      have h4 : η₀ / 2 * ε ≤ η₀ / 2 * N := mul_le_mul_of_nonneg_left hN (half_pos hη₀.1).le
      linarith
    calc _ ≤ ang v ^ p * (nu M v * (ang v ^ (-p) * ((1 - η₀) * b + η₀ / 2 * ε))) := mul_le_mul_of_nonneg_left h1 hwp.le
      _ = nu M v * ((1 - η₀) * b + η₀ / 2 * ε) * (ang v ^ p * ang v ^ (-p)) := by ring
      _ = nu M v * ((1 - η₀) * b + η₀ / 2 * ε) := by rw [← Real.rpow_add hav, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hν.le
  · -- bounded velocities
    have h1 := hsmall g hg hg0 (by filter_upwards [hb] with w hw using hw.2.2.trans hξ1) v hvR (hvξ.trans hξ1)
    have hdom : ∀ᵐ w : Vec3 ∂volume, |w 0 - v 0| * (g w - M w) ^ 2 ≤ ξ * (2 * (1 + R)) * ang w ^ (-(4 : ℝ)) := by
      filter_upwards [hb] with w hw
      have haw := ang_pos w
      have a1 : |w 0 - v 0| ≤ 2 * (1 + R) * ang w := by
        calc |w 0 - v 0| = |(w - v) 0| := rfl
          _ ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
          _ ≤ 2 * ang w * ang v := norm_sub_le_two_ang_mul w v
          _ ≤ 2 * ang w * (1 + R) := mul_le_mul_of_nonneg_left ((wcn_ang_le v).trans (by linarith)) (by positivity)
          _ = _ := by ring
      have hx := abs_nonneg (g w - M w)
      have a2 : ang w ^ (5 : ℝ) * |g w - M w| ≤ ξ :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)) hx).trans hw.2.2
      have a3 : |g w - M w| ≤ 1 := by
        refine le_trans ?_ (a2.trans hξ1)
        exact le_mul_of_one_le_left hx (Real.one_le_rpow (one_le_ang w) (by norm_num))
      have a4 : ang w * |g w - M w| = ang w ^ (5 : ℝ) * |g w - M w| * ang w ^ (-(4 : ℝ)) := by
        rw [mul_right_comm, ← Real.rpow_add haw]
        norm_num
      have a5 : ang w * |g w - M w| ≤ ξ * ang w ^ (-(4 : ℝ)) := by
        rw [a4]
        exact mul_le_mul_of_nonneg_right a2 (Real.rpow_nonneg haw.le _)
      calc |w 0 - v 0| * (g w - M w) ^ 2 = |w 0 - v 0| * |g w - M w| * |g w - M w| := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ |w 0 - v 0| * |g w - M w| * 1 := mul_le_mul_of_nonneg_left a3 (by positivity)
        _ ≤ 2 * (1 + R) * ang w * |g w - M w| := by rw [mul_one]; exact mul_le_mul_of_nonneg_right a1 hx
        _ = 2 * (1 + R) * (ang w * |g w - M w|) := by ring
        _ ≤ 2 * (1 + R) * (ξ * ang w ^ (-(4 : ℝ))) := mul_le_mul_of_nonneg_left a5 (by positivity)
        _ = _ := by ring
    have h2 : (∫ w : Vec3, |w 0 - v 0| * (g w - M w) ^ 2) ≤ ξ * (2 * (1 + R)) * I₂ := by
      calc _ ≤ ∫ w : Vec3, ξ * (2 * (1 + R)) * ang w ^ (-(4 : ℝ)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hi₂.const_mul _) hdom
        _ = _ := integral_const_mul _ _
    have h3 : |Q g v + nu M v * (g v - M v)| ≤ κ := by
      have h4 : N₁ * (ξ * (2 * (1 + R)) * I₂) = ξ * Z := by unfold Z; ring
      have h5 := mul_le_mul_of_nonneg_left h2 hN₁.le
      linarith
    have h6 : ang v ^ p * κ ≤ c * (ε / 2) := by
      have h7 : ang v ^ p ≤ (1 + R) ^ p := Real.rpow_le_rpow hav.le ((wcn_ang_le v).trans (by linarith)) (by linarith)
      calc ang v ^ p * κ ≤ (1 + R) ^ p * κ := mul_le_mul_of_nonneg_right h7 hκ.le
        _ = c * (ε / 2) * ((1 + R) ^ p * (1 + R) ^ (-p)) := by unfold κ; ring
        _ = c * (ε / 2) := by rw [← Real.rpow_add hR1, add_neg_cancel, Real.rpow_zero, mul_one]
    calc _ ≤ ang v ^ p * κ := mul_le_mul_of_nonneg_left h3 hwp.le
      _ ≤ c * (ε / 2) := h6
      _ ≤ nu M v * ((1 - η₀ / 2) * N) := by
          refine mul_le_mul (hnu v) ?_ (by positivity) hν.le
          nlinarith [hη₀.1, hη₀.2]

end DiffusionWaves
