-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ConvergeAux

public import DiffusionWaves.Cited

import Mathlib.Tactic

import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

/-! # The collisions near a Maxwellian, linear in the size of the difference -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

/-- The bound for the collisions without the part `-ν(M) (f - M)`, where `g = |f - M|`. -/
noncomputable def rem (M g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v)

theorem Qplus_nn {a b : Vec3 → ℝ} (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (v : Vec3) : 0 ≤ Qplus a b v :=
  integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (ha _) (hb _))

theorem nu_nn {a : Vec3 → ℝ} (ha : ∀ w, 0 ≤ a w) (v : Vec3) : 0 ≤ nu a v :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (ha _)

theorem rem_nonneg {M g : Vec3 → ℝ} (hM : ∀ w, 0 ≤ M w) (hg : ∀ w, 0 ≤ g w) (v : Vec3) : 0 ≤ rem M g v := by
  unfold rem
  have h1 := Qplus_nn hM hg v
  have h2 := Qplus_nn hg hg v
  have h3 := nu_nn hg v
  have h4 := mul_nonneg (hM v) h3
  have h5 := mul_nonneg (hg v) h3
  linarith

theorem rem_scale {M g : Vec3 → ℝ} {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ c) (hb2 : b * b ≤ c) (hM : ∀ w, 0 ≤ M w) (hg : ∀ w, 0 ≤ g w)
    (v : Vec3) : rem M (fun w => b * g w) v ≤ c * rem M g v := by
  have e1 : Qplus M (fun w => b * g w) v = b * Qplus M g v := by
    unfold Qplus
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only; ring
  have e2 : Qplus (fun w => b * g w) (fun w => b * g w) v = b * (b * Qplus g g v) := by
    unfold Qplus
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only; ring
  have e3 : nu (fun w => b * g w) v = b * nu g v := by
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only; ring
  unfold rem
  rw [e1, e2, e3]
  have h1 := mul_le_mul_of_nonneg_right hb1 (Qplus_nn hM hg v)
  have h2 := mul_le_mul_of_nonneg_right hb2 (Qplus_nn hg hg v)
  have h3 := mul_le_mul_of_nonneg_right hb1 (mul_nonneg (hM v) (nu_nn hg v))
  have h4 := mul_le_mul_of_nonneg_right hb2 (mul_nonneg (hg v) (nu_nn hg v))
  linarith

theorem gas_eq (ρ θ : ℝ) : (State.mk ρ 0 θ).gas = maxwellian ρ 0 θ := by
  unfold State.gas; simp

theorem gas_box {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    0 < min ρ θ ∧ 1 ≤ max 1 (max ρ θ) ∧ (State.mk ρ 0 θ).InBox (min ρ θ) (max 1 (max ρ θ)) := by
  refine ⟨lt_min hρ hθ, le_max_left _ _, min_le_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, min_le_right _ _,
    (le_max_right _ _).trans (le_max_right _ _)⟩
  change |(0 : ℝ)| ≤ _
  rw [abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

/-- The collisions near `M` are linear in the size `b` of the difference. -/
theorem col_scaled {p ρ θ b c : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hb0 : 0 < b) (hb1 : b ≤ c) (hb2 : b * b ≤ c) {f : Vec3 → ℝ}
    (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w) (hb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - maxwellian ρ 0 θ w| ≤ b) (v : Vec3) :
    |Q f v + nu (maxwellian ρ 0 θ) v * (f v - maxwellian ρ 0 θ v)| ≤
      c * rem (maxwellian ρ 0 θ) (fun w => b⁻¹ * |f w - maxwellian ρ 0 θ w|) v := by
  have h := core_collision_remainder cited.carleman hp hb0.le hρ hθ hf hf0 hb v
  refine (show _ ≤ rem (maxwellian ρ 0 θ) (fun w => |f w - maxwellian ρ 0 θ w|) v from h).trans ?_
  have e : (fun w => |f w - maxwellian ρ 0 θ w|) = fun w => b * (b⁻¹ * |f w - maxwellian ρ 0 θ w|) := by
    funext w; rw [← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
  conv_lhs => rw [e]
  exact rem_scale hb0.le hb1 hb2 (fun w => (maxwellian_pos hρ hθ 0 w).le) (fun w => mul_nonneg (inv_nonneg.2 hb0.le) (abs_nonneg _)) v

/-- For bounded velocities the remainder is small if the flux of `g²` is small. -/
theorem rem_low_box (hZ5 : ZhuCarlemanZ5) {p A m B R δ : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hm : 0 < m)
    (hR : 0 < R) (hδ : 0 < δ) :
    ∃ N > (0 : ℝ), ∀ S : State, S.InBox m B → (∀ w, ang w ^ p * S.gas w ≤ A) →
      ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ A) →
      ∀ v : Vec3, ‖v‖ ≤ R → ang v ^ p * g v ≤ A →
      rem S.gas g v ≤ δ + N * ∫ w : Vec3, |w 0 - v 0| * g w ^ 2 := by
  let C := A * (2 / (p - 2))
  have hC : 0 ≤ C := mul_nonneg hA (div_nonneg (by norm_num) (by linarith))
  obtain ⟨N, hN, hconv⟩ := core_planar_convolution hp hA hC hR hδ
  refine ⟨N, hN, ?_⟩
  intro S hS hMA g hg hgn hb v hv hv'
  let M := S.gas
  have hm' : Measurable M := gas_meas S
  have hn : ∀ w, 0 ≤ M w := fun w => (box_gas_pos hm hS w).le
  have hM : ∀ w, ang w ^ p * |M w| ≤ A := fun w => by rw [abs_of_nonneg (hn w)]; exact hMA w
  have hMb : ∀ᵐ w : Vec3 ∂volume, M w ≤ A * ang w ^ (-p) := by
    filter_upwards with w
    exact (le_abs_self _).trans (core_weight_unwrap (hM w))
  let I := ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖
  let L := ∫ w : Vec3, |w 0 - v 0| * g w ^ 2
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [hb] with w hw
    exact (le_abs_self _).trans (core_weight_unwrap (by rwa [abs_of_nonneg (hgn w)]))
  have hgv : g v ≤ A := (core_planar_weights hp hA v (hgn v) hv').2.2
  have hmv : M v ≤ A := (le_abs_self _).trans ((core_planar_weights hp hA v (abs_nonneg _) (hM v)).2.2)
  have hν : 0 ≤ nu g v := integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  have hL : 0 ≤ L := integral_nonneg (fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  let X := max (Qplus M g v) (Qplus g g v)
  have hX : 0 ≤ X := (Qplus_nn hn hgn v).trans (le_max_left _ _)
  have hXb : ENNReal.ofReal X ≤ ENNReal.ofReal C * I := by
    rcases le_total (Qplus M g v) (Qplus g g v) with h | h
    · unfold X
      rw [max_eq_right h]
      exact core_planar_gain_potential hZ5 hp hA hg hg hgn hgn hgb v
    · unfold X
      rw [max_eq_left h]
      exact core_planar_gain_potential hZ5 hp hA hm' hg hn hgn hMb v
  have hmain : 3 * X + 2 * A * nu g v ≤ δ + N * L := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ δ + N * L)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A)]
    apply le_trans _ (hconv g hg hgn hb v hv)
    apply add_le_add
    · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
      exact mul_le_mul_right hXb _
    · apply mul_le_mul_right
      exact core_ofReal_integral_le _ (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  change rem M g v ≤ δ + N * L
  apply le_trans _ hmain
  unfold rem
  have h1 : Qplus M g v ≤ X := le_max_left _ _
  have h2 : Qplus g g v ≤ X := le_max_right _ _
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hmv hν, mul_le_mul_of_nonneg_right hgv hν]

/-- For large velocities the collisions are at most a part of the loss, uniformly in the box. -/
theorem rem_high_box (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) {p A m B : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hm : 0 < m)
    (hB : 1 ≤ B) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ R ≥ (1 : ℝ), ∃ n₀ > (0 : ℝ),
      ∀ S : State, S.InBox m B → (∀ w, ang w ^ p * S.gas w ≤ A) →
      ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → ∀ b, 0 ≤ b → b ≤ A →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ b) → (∫ w, ang w * g w) ≤ n₀ →
      ∀ v : Vec3, R ≤ ‖v‖ → ang v ^ p * g v ≤ b →
      rem S.gas g v ≤ nu S.gas v * (ang v ^ (-p) * ((1 - η) * b + ε)) := by
  obtain ⟨η, Cp, hη, hη2, hCp, hgain⟩ := hZ4 p hp
  obtain ⟨c₀, hc₀, hnu⟩ := box_nu_lower hm hB
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  refine ⟨η, ⟨hη, by linarith⟩, ?_⟩
  intro ε hε
  -- the choice of the numbers
  obtain ⟨lam, hl, hl1, hlA⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ lam ^ 2 * A ≤ ε / 4 := by
    refine ⟨min 1 (ε / (4 * (A + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : 0 < min 1 (ε / (4 * (A + 1))) := by positivity
    calc _ ≤ (1 * (ε / (4 * (A + 1)))) * A := by
          rw [sq]
          apply mul_le_mul_of_nonneg_right _ hA
          exact mul_le_mul (min_le_left _ _) (min_le_right _ _) h1.le zero_le_one
      _ ≤ (1 * (ε / (4 * (A + 1)))) * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  let X := 2 * A * (Cp * (2 / η * (A * I)))
  have hX : 0 ≤ X := by unfold X; positivity
  let Y := (A + A * (lam⁻¹) ^ 2) * ((1 + Cp) * 2)
  have hY : 0 ≤ Y := by unfold Y; positivity
  let R := 1 + X / (ε / 4 * c₀)
  have hR1 : 1 ≤ R := by unfold R; have : 0 ≤ X / (ε / 4 * c₀) := by positivity
                         linarith
  have hRX : X ≤ ε / 4 * c₀ * R := by
    unfold R
    have h1 : ε / 4 * c₀ * (1 + X / (ε / 4 * c₀)) = ε / 4 * c₀ + X := by field_simp
    rw [h1]
    have : 0 ≤ ε / 4 * c₀ := by positivity
    linarith
  let Z := Y + 4 * A + 1
  have hZ : 0 < Z := by unfold Z; positivity
  let n₀ := ε / 4 * c₀ / Z
  have hn₀ : 0 < n₀ := by unfold n₀; positivity
  have hnZ : n₀ * Z = ε / 4 * c₀ := div_mul_cancel₀ _ hZ.ne'
  have hnY : Y * n₀ + 4 * A * n₀ ≤ ε / 4 * c₀ := by
    have : n₀ * Z = Y * n₀ + 4 * A * n₀ + n₀ := by unfold Z; ring
    linarith
  refine ⟨R, hR1, n₀, hn₀, ?_⟩
  intro S hS hMA g hg hgn b hb0 hbA hb hn v hv hvb
  let M := S.gas
  have hM : Measurable M := gas_meas S
  have hMn : ∀ w, 0 ≤ M w := fun w => (box_gas_pos hm hS w).le
  have hap := ang_pos v
  have hwp : 0 < ang v ^ p := Real.rpow_pos_of_pos hap _
  have hbA' : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ A := by
    filter_upwards [hb] with w hw using hw.trans hbA
  have hMb : ∀ w : Vec3, M w ≤ A * ang w ^ (-p) := by
    intro w
    have := core_weight_unwrap (q := p) (W := A) (v := w) (x := M w) (by rw [abs_of_nonneg (hMn w)]; exact hMA w)
    exact (le_abs_self _).trans this
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [hbA'] with w hw
    exact (le_abs_self _).trans (core_weight_unwrap (by rwa [abs_of_nonneg (hgn w)]))
  have hsq := gain_le_square hZ5 hp hA hl hl1 hM hg hMn hgn (Eventually.of_forall hMb) hgb v
  set F : Vec3 → ℝ := fun w => lam * M w + lam⁻¹ * g w with hFdef
  have hF : Measurable F := (hM.const_mul _).add (hg.const_mul _)
  have hli : 0 < lam⁻¹ := inv_pos.2 hl
  have hFn : ∀ w, 0 ≤ F w := fun w => add_nonneg (mul_nonneg hl.le (hMn w)) (mul_nonneg hli.le (hgn w))
  -- the norm of F
  have hFb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |F w| ≤ lam * A + lam⁻¹ * b := by
    filter_upwards [hb] with w hw
    rw [abs_of_nonneg (hFn w)]
    calc _ = lam * (ang w ^ p * M w) + lam⁻¹ * (ang w ^ p * g w) := by rw [hFdef]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hMA w) hl.le) (mul_le_mul_of_nonneg_left hw hli.le)
  have hBF : 0 ≤ lam * A + lam⁻¹ * b := by positivity
  obtain ⟨hFfin, hFnorm⟩ := core_slice_sup hBF hFb
  have hg1 := hgain F hF hFn hFfin v
  -- the moments
  have hig : Integrable (fun w => ang w * g w) := by
    have h1 := integrable_ang_mul_of_le (k := 1) hg (by norm_num) (A := A) (by
      filter_upwards [hbA'] with w hw
      rw [abs_of_nonneg (hgn w)]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) hp.le)
        (hgn w)).trans hw)
    simpa only [Real.rpow_one, fun w => abs_of_nonneg (hgn w)] using h1
  obtain ⟨hνgi, hνg⟩ := nu_le_moment hg hgn hig v
  have hνg' : nu g v ≤ 2 * ang v * n₀ := hνg.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  obtain ⟨hνMi, hνM⟩ := hnu S hS v
  have hνM' : c₀ * ang v ≤ nu M v := hνM
  have hνMi' : Integrable (fun w : Vec3 => ‖v - w‖ * M w) := hνMi
  have hνM0 : 0 < nu M v := lt_of_lt_of_le (by positivity) hνM'
  have hνg0 : 0 ≤ nu g v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hgn w)
  have hνF : nu F v = lam * nu M v + lam⁻¹ * nu g v := by
    unfold nu
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hνMi'.const_mul _) (hνgi.const_mul _)]
    apply integral_congr_ae
    filter_upwards with w
    rw [hFdef]
    ring
  -- the tail
  let D := {w : Vec3 | η * ang v ≤ ang w}
  have hDm : MeasurableSet D := measurableSet_le measurable_const core_ang_meas
  have hcoord : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := by
    intro w
    calc |w 0 - v 0| = |(w - v) 0| := rfl
      _ ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
      _ = ‖v - w‖ := norm_sub_rev _ _
  have hi4 := core_int_four
  have htail : (∫ w in D, |w 0 - v 0| * F w) ≤ lam * (2 / η * (A * I)) + lam⁻¹ * nu g v := by
    have hmaj : Integrable (fun w => lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w)) :=
      (((hi4.const_mul A).const_mul (2 / η)).const_mul lam).add (hνgi.const_mul _)
    have hnn : ∀ w, 0 ≤ lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w) := by
      intro w
      have h1 := Real.rpow_nonneg (ang_pos w).le (-4 : ℝ)
      have h2 := hgn w
      positivity
    calc (∫ w in D, |w 0 - v 0| * F w)
        ≤ ∫ w in D, (lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w)) := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hFn w))
            hmaj.integrableOn
          filter_upwards [ae_restrict_mem hDm] with w hw
          have hw' : η * ang v ≤ ang w := hw
          have haw := ang_pos w
          have h1 : |w 0 - v 0| * M w ≤ 2 / η * (A * ang w ^ (-4 : ℝ)) := by
            have h2 : |w 0 - v 0| ≤ 2 / η * ang w ^ 2 := by
              refine (hcoord w).trans ((norm_sub_le_two_ang_mul v w).trans ?_)
              have h3 : ang v ≤ ang w / η := (le_div_iff₀ hη).2 (by linarith)
              calc 2 * ang v * ang w ≤ 2 * (ang w / η) * ang w := by gcongr
                _ = _ := by ring
            calc _ ≤ (2 / η * ang w ^ 2) * (A * ang w ^ (-p)) := mul_le_mul h2 (hMb w) (hMn w) (by positivity)
              _ = 2 / η * (A * ang w ^ (2 + -p)) := by rw [Real.rpow_add haw, Real.rpow_two]; ring
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ hA
                exact Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
          calc |w 0 - v 0| * F w = lam * (|w 0 - v 0| * M w) + lam⁻¹ * (|w 0 - v 0| * g w) := by rw [hFdef]; ring
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hl.le)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoord w) (hgn w)) hli.le)
      _ ≤ ∫ w, (lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w)) :=
          setIntegral_le_integral hmaj (Eventually.of_forall hnn)
      _ = _ := by
          rw [integral_add (((hi4.const_mul A).const_mul (2 / η)).const_mul lam) (hνgi.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
          rfl
  have hav1 := one_le_ang v
  have hRv : R ≤ ang v := hv.trans (norm_le_ang v)
  -- the gain
  have hgainb : ang v ^ p * Qplus F F v ≤ (1 - η) * b * nu M v + 3 * (ε / 4) * nu M v - 4 * A * n₀ * ang v := by
    have h1 : (1 - η) * nu F v + Cp * (∫ w in D, |w 0 - v 0| * F w) ≤
        (1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀)) := by
      rw [hνF]
      have h2 := mul_le_mul_of_nonneg_left htail hCp.le
      have h3 : (1 - η) * (lam⁻¹ * nu g v) + Cp * (lam⁻¹ * nu g v) ≤ lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀)) := by
        have h4 : (1 - η) * (lam⁻¹ * nu g v) + Cp * (lam⁻¹ * nu g v) = lam⁻¹ * ((1 - η + Cp) * nu g v) := by ring
        rw [h4]
        apply mul_le_mul_of_nonneg_left _ hli.le
        exact mul_le_mul (by linarith) hνg' hνg0 (by linarith)
      linarith
    have h0 : 0 ≤ (1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀)) := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have h5 : ang v ^ p * Qplus F F v ≤ (lam * A + lam⁻¹ * b) *
        ((1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀))) := by
      refine hg1.trans ((mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg).trans ?_)
      exact mul_le_mul_of_nonneg_right hFnorm h0
    have hll : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl.ne'
    have h6 : (lam * A + lam⁻¹ * b) *
        ((1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀))) =
        (1 - η) * b * nu M v + (1 - η) * (lam ^ 2 * A) * nu M v + (lam ^ 2 * A + b) * (Cp * (2 / η * (A * I))) +
          (A + b * (lam⁻¹) ^ 2) * ((1 + Cp) * 2) * n₀ * ang v := by
      field_simp
      ring
    rw [h6] at h5
    have h7 : (1 - η) * (lam ^ 2 * A) * nu M v ≤ ε / 4 * nu M v := by
      apply mul_le_mul_of_nonneg_right _ hνM0.le
      have : 0 ≤ lam ^ 2 * A := by positivity
      nlinarith
    have h8 : (lam ^ 2 * A + b) * (Cp * (2 / η * (A * I))) ≤ ε / 4 * nu M v := by
      calc _ ≤ 2 * A * (Cp * (2 / η * (A * I))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : lam ^ 2 * A ≤ 1 * A := mul_le_mul_of_nonneg_right (pow_le_one₀ hl.le hl1) hA
            linarith
        _ ≤ ε / 4 * c₀ * R := hRX
        _ ≤ ε / 4 * (c₀ * ang v) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRv hc₀.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hνM' (by positivity)
    have h9 : (A + b * (lam⁻¹) ^ 2) * ((1 + Cp) * 2) * n₀ * ang v ≤ ε / 4 * nu M v - 4 * A * n₀ * ang v := by
      have h10 : (A + b * (lam⁻¹) ^ 2) * ((1 + Cp) * 2) * n₀ ≤ Y * n₀ := by
        apply mul_le_mul_of_nonneg_right _ hn₀.le
        unfold Y
        gcongr
      have h11 : (Y * n₀ + 4 * A * n₀) * ang v ≤ ε / 4 * c₀ * ang v := mul_le_mul_of_nonneg_right hnY hap.le
      have h12 : ε / 4 * c₀ * ang v ≤ ε / 4 * nu M v := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hνM' (by positivity)
      have h13 := mul_le_mul_of_nonneg_right h10 hap.le
      linarith
    linarith
  -- the loss
  have hloss : ang v ^ p * ((M v + g v) * nu g v) ≤ 4 * A * n₀ * ang v := by
    have h1 : ang v ^ p * (M v + g v) ≤ 2 * A := by
      have h2 := hMA v
      have h3 : ang v ^ p * g v ≤ b := hvb
      change ang v ^ p * M v ≤ A at h2
      linarith
    calc _ = (ang v ^ p * (M v + g v)) * nu g v := by ring
      _ ≤ 2 * A * (2 * ang v * n₀) := mul_le_mul h1 hνg' hνg0 (by positivity)
      _ = _ := by ring
  have hr0 : 0 ≤ rem M g v := rem_nonneg hMn hgn v
  have hall : ang v ^ p * |rem M g v| ≤ nu M v * ((1 - η) * b + ε) := by
    rw [abs_of_nonneg hr0]
    calc _ ≤ ang v ^ p * (Qplus F F v + (M v + g v) * nu g v) := by
          apply mul_le_mul_of_nonneg_left _ hwp.le
          unfold rem
          linarith [hsq]
      _ = ang v ^ p * Qplus F F v + ang v ^ p * ((M v + g v) * nu g v) := by ring
      _ ≤ (1 - η) * b * nu M v + 3 * (ε / 4) * nu M v := by linarith
      _ ≤ _ := by
          have : 0 ≤ ε / 4 * nu M v := by positivity
          linarith
  have hfin := (le_abs_self _).trans (core_weight_unwrap (q := p) (v := v) hall)
  calc _ ≤ nu M v * ((1 - η) * b + ε) * ang v ^ (-p) := hfin
    _ = _ := by ring

/-- Moments of a function with a bound for the weighted supremum. -/
theorem nu_bd {p W : ℝ} (hp : 6 < p) {a : Vec3 → ℝ} (ha : Measurable a) (ha0 : ∀ w, 0 ≤ a w)
    (hb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * a w ≤ W) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * a w) ∧ nu a v ≤ 2 * ang v * (W * ∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  have h1 : ∀ᵐ w : Vec3 ∂volume, ang w * a w ≤ W * ang w ^ (-4 : ℝ) := by
    filter_upwards [hb] with w hw
    have h2 : ang w ^ (4 : ℝ) * |ang w * a w| ≤ W := by
      rw [abs_of_nonneg (mul_nonneg (ang_pos w).le (ha0 w)), ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (ha0 w)) hw
      calc ang w ^ (4 : ℝ) * ang w = ang w ^ (4 + 1 : ℝ) := by rw [Real.rpow_add (ang_pos w), Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
    exact (le_abs_self _).trans (core_weight_unwrap h2)
  have hi : Integrable (fun w => ang w * a w) := by
    apply (core_int_four.const_mul W).mono' (core_ang_meas.mul ha).aestronglyMeasurable
    filter_upwards [h1] with w hw
    rwa [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (ang_pos w).le (ha0 w))]
  obtain ⟨h3, h4⟩ := nu_le_moment ha ha0 hi v
  refine ⟨h3, h4.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [ang_pos v]))⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi (core_int_four.const_mul W) h1

/-- The remainder is bounded. -/
theorem rem_bound {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ K ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ 1) →
      ∀ v : Vec3, ang v ^ p * g v ≤ 1 → rem (maxwellian ρ 0 θ) g v + nu (maxwellian ρ 0 θ) v * g v ≤ K := by
  obtain ⟨η, Cp, hη, hη2, hCp, hgain⟩ := cited.gainLoss p hp
  obtain ⟨C, hC, hMC⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  let A := max 1 C
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 ≤ A := zero_le_one.trans hA1
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let U := 2 * (2 * A * I)
  have hU : 0 ≤ U := by unfold U; positivity
  let K₁ := 2 * A * ((1 + Cp) * U)
  have hK₁ : 0 ≤ K₁ := by unfold K₁; positivity
  refine ⟨1 + K₁ + 3 * (A * U), by nlinarith [mul_nonneg hA hU], fun g hg hg0 hb v hv => ?_⟩
  let M := maxwellian ρ 0 θ
  have hM : Measurable M := core_M_meas _ _ _
  have hM0 : ∀ w, 0 ≤ M w := fun w => (maxwellian_pos hρ hθ 0 w).le
  have hMA : ∀ w, ang w ^ p * M w ≤ A := fun w => (hMC w).trans (le_max_right _ _)
  have hbA : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ A := by filter_upwards [hb] with w hw using hw.trans hA1
  have hun : ∀ (a : Vec3 → ℝ), (∀ w, 0 ≤ a w) → ∀ w, ang w ^ p * a w ≤ A → a w ≤ A * ang w ^ (-p) := fun a ha w h =>
    (le_abs_self _).trans (core_weight_unwrap (by rwa [abs_of_nonneg (ha w)]))
  let F : Vec3 → ℝ := fun w => 1 * M w + 1⁻¹ * g w
  have hF : Measurable F := (hM.const_mul _).add (hg.const_mul _)
  have hF0 : ∀ w, 0 ≤ F w := fun w => by
    have := hM0 w; have := hg0 w
    change 0 ≤ 1 * M w + 1⁻¹ * g w
    rw [inv_one]; linarith
  have hsq := gain_le_square cited.carleman hp hA one_pos le_rfl hM hg hM0 hg0
    (Eventually.of_forall fun w => hun M hM0 w (hMA w)) (by filter_upwards [hbA] with w hw using hun g hg0 w hw) v
  have hFb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * F w ≤ 2 * A := by
    filter_upwards [hbA] with w hw
    have h1 := hMA w
    change ang w ^ p * (1 * M w + 1⁻¹ * g w) ≤ _
    rw [inv_one]; linarith
  obtain ⟨hfin, hnorm⟩ := core_slice_sup (p := p) (g := F) (B := 2 * A) (by linarith) (by
    filter_upwards [hFb] with w hw; rwa [abs_of_nonneg (hF0 w)])
  have hg1 := hgain F hF hF0 hfin v
  have hap := ang_pos v
  have hUe : ∀ x : ℝ, x ≤ 2 * ang v * (2 * A * I) → x ≤ ang v * U := fun x hx => hx.trans (le_of_eq (by unfold U; ring))
  obtain ⟨hFi, hFν⟩ := nu_bd hp hF hF0 hFb v
  have hFν' := hUe _ hFν
  have hD : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤ nu F v := by
    have hc : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := fun w => by
      calc |w 0 - v 0| = |(w - v) 0| := rfl
        _ ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
        _ = ‖v - w‖ := norm_sub_rev _ _
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hF0 w)) hFi.integrableOn
      (Eventually.of_forall fun w => mul_le_mul_of_nonneg_right (hc w) (hF0 w))) ?_
    exact setIntegral_le_integral hFi (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hF0 w))
  have hνF0 := nu_nn hF0 v
  have hap1 : ang v ≤ ang v ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (show (1 : ℝ) ≤ p by linarith)
  have hQ : Qplus F F v ≤ K₁ := by
    have h1 : (1 - η) * nu F v + Cp * (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤ (1 + Cp) * (ang v * U) := by
      have h2 := mul_le_mul_of_nonneg_left (hD.trans hFν') hCp.le
      have h3 : (1 - η) * nu F v ≤ 1 * (ang v * U) := mul_le_mul (by linarith) hFν' hνF0 zero_le_one
      linarith
    have h4 : 0 ≤ (1 + Cp) * (ang v * U) := by positivity
    have h5 : ang v ^ p * Qplus F F v ≤ ang v ^ p * K₁ := by
      refine hg1.trans ((mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg).trans ((mul_le_mul_of_nonneg_right hnorm h4).trans ?_))
      calc 2 * A * ((1 + Cp) * (ang v * U)) = ang v * K₁ := by unfold K₁; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hap1 hK₁
    exact le_of_mul_le_mul_left h5 (Real.rpow_pos_of_pos hap p)
  have h2A : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ 2 * A := by filter_upwards [hbA] with w hw using hw.trans (by linarith)
  have hgν := hUe _ (nu_bd hp hg hg0 h2A v).2
  have hMν := hUe _ (nu_bd hp hM hM0 (Eventually.of_forall fun w => (hMA w).trans (by linarith)) v).2
  have hang : ∀ (a : Vec3 → ℝ), (∀ w, 0 ≤ a w) → ang v ^ p * a v ≤ A → ∀ x, x ≤ ang v * U → a v * x ≤ A * U := fun a ha h x hx => by
    calc a v * x ≤ a v * (ang v * U) := mul_le_mul_of_nonneg_left hx (ha v)
      _ = (ang v * a v) * U := by ring
      _ ≤ A * U := mul_le_mul_of_nonneg_right ((core_planar_weights hp hA v (ha v) h).1) hU
  have e1 := hang M hM0 (hMA v) _ hgν
  have e2 := hang g hg0 (hv.trans hA1) _ hgν
  have e3 := hang g hg0 (hv.trans hA1) _ hMν
  have hsq' : 2 * Qplus M g v + Qplus g g v ≤ K₁ := hsq.trans hQ
  change 2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v) + nu M v * g v ≤ _
  linarith

/-- A bound for the collisions that is linear in the size of a small difference. -/
theorem Q_near {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ K ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∀ c, b ≤ c → b * b ≤ c → ∀ f : Vec3 → ℝ, Measurable f → (∀ w, 0 ≤ f w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - maxwellian ρ 0 θ w| ≤ b) →
        ∀ v : Vec3, ang v ^ p * |f v - maxwellian ρ 0 θ v| ≤ b → |Q f v| ≤ c * K := by
  obtain ⟨K, hK, h⟩ := rem_bound hp hρ hθ
  refine ⟨K, hK, fun b hb c hbc hbc2 f hf hf0 hfb v hv => ?_⟩
  have hbi : 0 ≤ b⁻¹ := inv_nonneg.2 hb.le
  have hM : Measurable (maxwellian ρ 0 θ) := core_M_meas _ _ _
  have hs : ∀ w, ang w ^ p * |f w - maxwellian ρ 0 θ w| ≤ b → ang w ^ p * (b⁻¹ * |f w - maxwellian ρ 0 θ w|) ≤ 1 := fun w hw => by
    calc _ = b⁻¹ * (ang w ^ p * |f w - maxwellian ρ 0 θ w|) := by ring
      _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left hw hbi
      _ = 1 := inv_mul_cancel₀ hb.ne'
  have h1 := h (fun w => b⁻¹ * |f w - maxwellian ρ 0 θ w|) ((core_meas_abs (hf.sub hM)).const_mul _)
    (fun w => mul_nonneg hbi (abs_nonneg _)) (by filter_upwards [hfb] with w hw using hs w hw) v (hs v hv)
  have h2 := col_scaled hp hρ hθ hb hbc hbc2 hf hf0 hfb v
  have hν := nu_nn (fun w => (maxwellian_pos hρ hθ 0 w).le) v
  have h3 : |nu (maxwellian ρ 0 θ) v * (f v - maxwellian ρ 0 θ v)| ≤
      c * (nu (maxwellian ρ 0 θ) v * (b⁻¹ * |f v - maxwellian ρ 0 θ v|)) := by
    rw [abs_mul, abs_of_nonneg hν]
    calc _ = b * (nu (maxwellian ρ 0 θ) v * (b⁻¹ * |f v - maxwellian ρ 0 θ v|)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hbc (mul_nonneg hν (mul_nonneg hbi (abs_nonneg _)))
  have h4 : Q f v = (Q f v + nu (maxwellian ρ 0 θ) v * (f v - maxwellian ρ 0 θ v)) - nu (maxwellian ρ 0 θ) v * (f v - maxwellian ρ 0 θ v) := by ring
  rw [h4]
  refine (abs_sub _ _).trans ((add_le_add h2 h3).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h1 (hb.le.trans hbc)

/-- The numbers for the Maxwellian `M`. -/
theorem col_low {p ρ θ R δ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ N > (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ 1) →
      ∀ v : Vec3, ‖v‖ ≤ R → ang v ^ p * g v ≤ 1 → rem (maxwellian ρ 0 θ) g v ≤ δ + N * ∫ w : Vec3, |w 0 - v 0| * g w ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := gas_box hρ hθ
  obtain ⟨C, hC, hM⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  obtain ⟨N, hN, h⟩ := rem_low_box cited.carleman (A := max 1 C) (B := max 1 (max ρ θ)) hp (zero_le_one.trans (le_max_left _ _)) h1 hR hδ
  refine ⟨N, hN, fun g hg hg0 hb v hv hv' => ?_⟩
  have h4 := h ⟨ρ, 0, θ⟩ h3
  rw [gas_eq] at h4
  exact h4 (fun w => (hM w).trans (le_max_right _ _)) g hg hg0 (by filter_upwards [hb] with w hw using hw.trans (le_max_left _ _)) v hv
    (hv'.trans (le_max_left _ _))

theorem col_high {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ R ≥ (1 : ℝ), ∃ n₀ > (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ 1) → (∫ w, ang w * g w) ≤ n₀ → ∀ v : Vec3, R ≤ ‖v‖ → ang v ^ p * g v ≤ 1 →
        rem (maxwellian ρ 0 θ) g v ≤ nu (maxwellian ρ 0 θ) v * (ang v ^ (-p) * ((1 - η) + ε)) := by
  obtain ⟨h1, h2, h3⟩ := gas_box hρ hθ
  obtain ⟨C, hC, hM⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  obtain ⟨η, hη, h⟩ := rem_high_box cited.gainLoss cited.carleman (A := max 1 C) hp (zero_le_one.trans (le_max_left _ _)) h1 h2
  refine ⟨η, hη, fun ε hε => ?_⟩
  obtain ⟨R, hR, n₀, hn₀, h'⟩ := h ε hε
  refine ⟨R, hR, n₀, hn₀, fun g hg hg0 hb hn v hv hv' => ?_⟩
  have h4 := h' ⟨ρ, 0, θ⟩ h3
  rw [gas_eq] at h4
  simpa only [mul_one] using h4 (fun w => (hM w).trans (le_max_right _ _)) g hg hg0 1 zero_le_one (le_max_left _ _) hb hn v hv hv'

theorem nu_lower {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ c > (0 : ℝ), ∀ v, Integrable (fun w : Vec3 => ‖v - w‖ * maxwellian ρ 0 θ w) ∧ c ≤ nu (maxwellian ρ 0 θ) v := by
  obtain ⟨h1, h2, h3⟩ := gas_box hρ hθ
  obtain ⟨c, hc, h⟩ := box_nu_lower h1 h2
  refine ⟨c, hc, fun v => ?_⟩
  have h4 := h ⟨ρ, 0, θ⟩ h3 v
  rw [gas_eq] at h4
  exact ⟨h4.1, (le_mul_of_one_le_right hc.le (one_le_ang v)).trans h4.2⟩

end DiffusionWaves.WallBack
