-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.WavesShape

public import DiffusionWaves.Kinetic.GasLeFluidAuxG

public import DiffusionWaves.Kinetic.GasLeFluidAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# The waves as functions of the velocity
-/

namespace DiffusionWaves.GW

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The speed of sound. -/
noncomputable def cs : ℝ := Real.sqrt (5 / 3)

lemma cs_pos : 0 < cs := Real.sqrt_pos.mpr (by norm_num)

lemma cs_ge : 1 ≤ cs := Real.one_le_sqrt.mpr (by norm_num)

/-- `M^{-1/2}` times the disturbance with the five amplitudes `c`. -/
noncomputable def hw (c : Fin 5 → ℝ) (v : Vec3) : ℝ :=
  sM v * (1 / 2 * (v 0 + ‖v‖ ^ 2 / (3 * cs)) * c 0 + 1 / 2 * (v 0 - ‖v‖ ^ 2 / (3 * cs)) * c 1 + 1 / 5 * (‖v‖ ^ 2 - 5) * c 2 + v 1 * c 3 + v 2 * c 4)

lemma waveSum_eq (a : Fin 5 → ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : waveSum a t z = sM z.2 * hw (fun i => a i t z.1) z.2 := by
  unfold waveSum hw
  rw [← mul_assoc, FB.sM_sq]
  rfl

/-- The five moments that belong to the amplitudes. -/
noncomputable def lm (c : Fin 5 → ℝ) (j : Fin 9) : ℝ :=
  ![(c 0 - c 1) / (2 * cs) - 2 / 5 * c 2, (c 0 + c 1) / 2, c 3, c 4, 5 * (c 0 - c 1) / (2 * cs), 0, 0, 0, 0] j

/-- The disturbance as a combination of the moments. -/
lemma hw_lm (c : Fin 5 → ℝ) (v : Vec3) : hw c v = sM v * (5 / 2 - ‖v‖ ^ 2 / 2) * lm c 0 + sM v * v 0 * lm c 1 +
    sM v * v 1 * lm c 2 + sM v * v 2 * lm c 3 + sM v * (‖v‖ ^ 2 / 6 - 1 / 2) * lm c 4 := by
  have h := cs_pos.ne'
  unfold hw lm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

lemma hw_meas (c : Fin 5 → ℝ) : Measurable (hw c) := by
  have h1 := FB.measurable_sM
  have h2 : ∀ i : Fin 3, Measurable fun v : Vec3 => v i := fun i => (pg_co i).1
  have h3 : Measurable fun v : Vec3 => ‖v‖ ^ 2 := measurable_norm.pow_const 2
  unfold hw
  have := h2 0; have := h2 1; have := h2 2
  fun_prop

/-- The size of the disturbance. -/
lemma hw_poly {c : Fin 5 → ℝ} {m : ℝ} (hc : ∀ i, |c i| ≤ m) (v : Vec3) : |hw c v| ≤ 8 * m * (ang v ^ 2 * sM v) := by
  have h1 := one_le_ang v
  have hsv := FB.sM_pos v
  have hp1 : ang v ≤ ang v ^ 2 := by nlinarith
  have h0 : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
  have hm : 0 ≤ m := (abs_nonneg _).trans (hc 0)
  have hc' := cs_ge
  have hn := nsq_le v
  have hn0 := sq_nonneg ‖v‖
  have q : ‖v‖ ^ 2 / (3 * cs) ≤ ang v ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have q0 : 0 ≤ ‖v‖ ^ 2 / (3 * cs) := by positivity
  have c0 := abs_le.mp (co_le v 0)
  have b0 : |1 / 2 * (v 0 + ‖v‖ ^ 2 / (3 * cs))| ≤ ang v ^ 2 := by rw [abs_le]; constructor <;> linarith [c0.1, c0.2]
  have b1 : |1 / 2 * (v 0 - ‖v‖ ^ 2 / (3 * cs))| ≤ ang v ^ 2 := by rw [abs_le]; constructor <;> linarith [c0.1, c0.2]
  have b2 : |1 / 5 * (‖v‖ ^ 2 - 5)| ≤ ang v ^ 2 := by rw [abs_le]; constructor <;> linarith
  have b3 : |v 1| ≤ ang v ^ 2 := (co_le v 1).trans hp1
  have b4 : |v 2| ≤ ang v ^ 2 := (co_le v 2).trans hp1
  have M : ∀ {x y : ℝ}, |x| ≤ ang v ^ 2 → |y| ≤ m → |x * y| ≤ ang v ^ 2 * m := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (by positivity)
  unfold hw
  rw [abs_mul, abs_of_pos hsv]
  have key := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (M b0 (hc 0)) (M b1 (hc 1)))) (M b2 (hc 2)))) (M b3 (hc 3)))) (M b4 (hc 4)))
  calc _ ≤ sM v * _ := mul_le_mul_of_nonneg_left key hsv.le
    _ ≤ _ := by
      have : 0 ≤ sM v * (ang v ^ 2 * m) := by positivity
      nlinarith

/-- The disturbance decays fast in `v`. -/
lemma hw_dec : ∃ K > (0 : ℝ), ∀ (c : Fin 5 → ℝ) (m : ℝ), (∀ i, |c i| ≤ m) → ∀ v, ang v * |hw c v| ≤ K * m * SplitAux.wt 4 v := by
  obtain ⟨K, hK, hKs⟩ := FB.sM_bd 7
  refine ⟨8 * K, by positivity, fun c m hc v => ?_⟩
  have h0 := ang_pos v
  have h4 : 0 < ang v ^ 4 := by positivity
  have hm : 0 ≤ m := (abs_nonneg _).trans (hc 0)
  rw [wt4_eq, ← div_eq_mul_inv, le_div_iff₀ h4]
  calc _ ≤ ang v * (8 * m * (ang v ^ 2 * sM v)) * ang v ^ 4 := by gcongr; exact hw_poly hc v
    _ = 8 * m * (ang v ^ 7 * sM v) := by ring
    _ ≤ 8 * m * K := by gcongr; exact hKs v
    _ = _ := by ring

lemma hw_dec' : ∃ K > (0 : ℝ), ∀ (c : Fin 5 → ℝ) (m : ℝ), (∀ i, |c i| ≤ m) → ∀ v, |hw c v| ≤ K * m * SplitAux.wt 4 v := by
  obtain ⟨K, hK, h⟩ := hw_dec
  exact ⟨K, hK, fun c m hc v => (le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)).trans (h c m hc v)⟩

/-- The linearized operator is zero on the disturbance. -/
lemma Lop_hw (c : Fin 5 → ℝ) (v : Vec3) : Lop (hw c) v = 0 := by
  set a := lm c 0 * (5 / 2) - lm c 4 * (1 / 2) with ha
  set b : Fin 3 → ℝ := ![lm c 1, lm c 2, lm c 3] with hb
  set d := lm c 4 * (1 / 6) - lm c 0 * (1 / 2) with hd
  have e : (fun w => sM w * hw c w) = fun w => stdGas w * LinInv.inv a b d w := by
    funext w; rw [hw_lm, ← FB.sM_sq]; simp [LinInv.inv, ha, hb, hd]; ring
  have h1 := LinInv.linOp_eq (by norm_num) (LinInv.gr_inv a b d) v
  rw [LinInv.linL_inv, mul_zero] at h1
  unfold Lop
  rw [e]
  have h2 : 2 * Qbilin stdGas (fun w => stdGas w * LinInv.inv a b d w) v = linOpL stdGas (fun w => stdGas w * LinInv.inv a b d w) v := by
    unfold linOpL linOpK Qbilin
    rw [LinInv.Qplus_symm stdGas (fun w => stdGas w * LinInv.inv a b d w) v]
    ring
  rw [h2, h1]
  simp

/-- The operator does not see the disturbance. -/
lemma Lop_sub_hw {A : ℝ} {h : Vec3 → ℝ} (hh : SplitAux.VB 4 A h) (c : Fin 5 → ℝ) (v : Vec3) :
    Lop (fun w => h w - hw c w) v = Lop h v := by
  obtain ⟨K, hK, hd⟩ := hw_dec'
  have hc : ∀ i, |c i| ≤ ∑ j, |c j| := fun i => Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : SplitAux.VB 4 _ (hw c) := ⟨hw_meas c, hd c _ hc⟩
  obtain ⟨Ks, -, hsd⟩ := dc_sM
  have toDc : ∀ {A : ℝ} {k : Vec3 → ℝ}, SplitAux.VB 4 A k → Dc A k := fun hk => ⟨hk.1, fun v => by rw [← wt4_eq]; exact hk.2 v⟩
  have h1 := Gam_add_left ((toDc hh).sub (toDc h2)) (toDc h2) hsd v
  simp only [sub_add_cancel] at h1
  rw [FB.Lop_eq, FB.Lop_eq h, Gam_symm h sM, Gam_symm (fun w => h w - hw c w) sM, h1, Gam_symm sM (hw c), mul_add, ← FB.Lop_eq (hw c), Lop_hw, add_zero]

/-- The projection and the disturbance with nearly the same moments. -/
lemma Proj_near {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) {c : Fin 5 → ℝ} {e : ℝ} (hm : ∀ j : Fin 9, j ≤ 4 → |mg h j - lm c j| ≤ e) (v : Vec3) :
    |Proj h v - hw c v| ≤ 9 * e * (ang v ^ 2 * sM v) := by
  have h1 := one_le_ang v
  have hsv := FB.sM_pos v
  have hp1 : ang v ≤ ang v ^ 2 := by nlinarith
  have h0 : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
  have hn := nsq_le v
  have hn0 := sq_nonneg ‖v‖
  have he : 0 ≤ e := (abs_nonneg _).trans (hm 0 (by decide))
  have b0 : |5 / 2 - ‖v‖ ^ 2 / 2| ≤ 3 * ang v ^ 2 := by rw [abs_le]; constructor <;> linarith
  have b1 : |v 0| ≤ ang v ^ 2 := (co_le v 0).trans hp1
  have b2 : |v 1| ≤ ang v ^ 2 := (co_le v 1).trans hp1
  have b3 : |v 2| ≤ ang v ^ 2 := (co_le v 2).trans hp1
  have b4 : |‖v‖ ^ 2 / 6 - 1 / 2| ≤ ang v ^ 2 := by rw [abs_le]; constructor <;> linarith
  have M : ∀ {x y B : ℝ}, |x| ≤ B → |y| ≤ e → |x * y| ≤ B * e := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have key := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (M b0 (hm 0 (by decide))) (M b1 (hm 1 (by decide))))) (M b2 (hm 2 (by decide))))) (M b3 (hm 3 (by decide)))))
      (M b4 (hm 4 (by decide))))
  have e1 : Proj h v - hw c v = sM v * ((5 / 2 - ‖v‖ ^ 2 / 2) * (mg h 0 - lm c 0) + v 0 * (mg h 1 - lm c 1) + v 1 * (mg h 2 - lm c 2) +
      v 2 * (mg h 3 - lm c 3) + (‖v‖ ^ 2 / 6 - 1 / 2) * (mg h 4 - lm c 4)) := by
    rw [Proj_lin H, hw_lm]; ring
  rw [e1, abs_mul, abs_of_pos hsv]
  calc _ ≤ sM v * _ := mul_le_mul_of_nonneg_left key hsv.le
    _ ≤ _ := by
      have : 0 ≤ sM v * (ang v ^ 2 * e) := by positivity
      nlinarith

/-- The projection of the orthogonal part is zero. -/
lemma Proj_orth {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Proj (fun w => h w - Proj h w) v = 0 := by
  have hP := pg_Proj H
  have h1 := H.up (le_max_left k 2)
  have h2 := hP.up (le_max_right k 2)
  have hz : ∀ j : Fin 9, j ≤ 4 → mg (fun w => h w - Proj h w) j = 0 := fun j hj => by
    have e : mg (fun w => h w - Proj h w) j = mg h j - mg (Proj h) j := by
      unfold mg
      rw [← integral_sub ((pg_phi j).mul h1).int ((pg_phi j).mul h2).int]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [e, mg_Proj H j hj, sub_self]
  rw [Proj_lin (h1.sub h2), hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)]
  ring

/-- The integral of the difference over a ball. -/
lemma ball_wave (R : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {A : ℝ} {h : Vec3 → ℝ} {c : Fin 5 → ℝ} {e : ℝ}, Dc A h → 0 ≤ e →
    (∀ j : Fin 9, j ≤ 4 → |mg h j - lm c j| ≤ e) → nn 0 (fun v => h v - Proj h v) ≤ ENNReal.ofReal (e ^ 2) → ∫ w in bll R, |h w - hw c w| ≤ K * e := by
  obtain ⟨Kb, hKb, hb⟩ := ball_split R
  obtain ⟨Ks, hKs, hs⟩ := FB.sM_bd 2
  set V := volume.real (bll R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨Kb + 9 * Ks * V, by nlinarith [mul_nonneg hKs.le hV0], fun {A h c e} hh he hm ho => ?_⟩
  have pO := (hh.pg.up (show 0 ≤ 2 by norm_num)).sub (pg_Proj hh.pg)
  have h1 := hb (h := fun v => h v - Proj h v) (M := 0) (e := e) pO le_rfl he (fun j hj => by
    have e : mg (fun w => h w - Proj h w) j = mg h j - mg (Proj h) j := by
      unfold mg
      rw [← integral_sub ((pg_phi j).mul hh.pg).int ((pg_phi j).mul (pg_Proj hh.pg)).int]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [e, mg_Proj hh.pg j hj, sub_self, abs_zero]) (by
    simp only [Proj_orth hh.pg, sub_zero]; exact ho)
  haveI : IsFiniteMeasure (volume.restrict (bll R)) := ⟨by rw [Measure.restrict_apply_univ]; exact bll_fin R⟩
  obtain ⟨CP, -, hP⟩ := Proj_dc
  have dO := hh.sub (hP A h hh)
  have i1 : Integrable (fun w => |h w - Proj h w|) (volume.restrict (bll R)) := by
    refine (integrable_const (A + CP * A)).mono' (continuous_abs.measurable.comp dO.meas).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact dO.le w
  have h2 : ∫ w in bll R, |h w - hw c w| ≤ ∫ w in bll R, (|h w - Proj h w| + 9 * e * Ks) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (i1.add (integrable_const _)) (Eventually.of_forall fun w => ?_)
    have h3 := Proj_near hh.pg hm w
    have e1 : h w - hw c w = (h w - Proj h w) + (Proj h w - hw c w) := by ring
    beta_reduce
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (h3.trans ?_))
    exact mul_le_mul_of_nonneg_left (hs w) (by positivity)
  refine h2.trans ?_
  rw [integral_add i1 (integrable_const _), setIntegral_const, smul_eq_mul]
  rw [zero_add] at h1
  calc _ ≤ Kb * e + V * (9 * e * Ks) := add_le_add h1 le_rfl
    _ = _ := by ring

end DiffusionWaves.GW
