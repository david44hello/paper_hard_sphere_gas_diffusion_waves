-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The part that is orthogonal to the null space, at a point

The derivative in time of its norm is negative up to small errors.
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The moments of the projection. -/
lemma mg_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (Proj h) j = mg h j := by
  set a := mg h 0 - 3 * pd h with ha
  set b : Fin 3 → ℝ := ![mg h 1, mg h 2, mg h 3] with hb
  set d := pd h with hd
  have e : ∀ v, sM v * (phi j v * Proj h v) = stdGas v * (LinInv.inv a b d v * phi j v) := fun v => by
    rw [Proj_eq H, ← sM_sq]; ring
  have hv := fun v => phi_vals v
  have d6 : d * 6 = mg h 4 - 3 * mg h 0 := by rw [hd]; unfold pd; ring
  have L : mg (Proj h) j = ∫ v, stdGas v * (LinInv.inv a b d v * phi j v) := integral_congr_ae (Eventually.of_forall e)
  rw [L]
  rcases five j hj with rfl | rfl | rfl | rfl | rfl
  · have h1 : ∫ v, stdGas v * (LinInv.inv a b d v * phi 0 v) = a + 3 * d := by
      rw [← LinInv.avg_inv a b d]; unfold LinInv.avg; simp only [(hv _).1, mul_one]
    rw [h1, ha]; ring
  · have h1 : ∫ v, stdGas v * (LinInv.inv a b d v * phi 1 v) = b 0 := by
      rw [← LinInv.avg_inv_coord a b d 0]; unfold LinInv.avg; simp only [(hv _).2.1]
    rw [h1, hb]; rfl
  · have h1 : ∫ v, stdGas v * (LinInv.inv a b d v * phi 2 v) = b 1 := by
      rw [← LinInv.avg_inv_coord a b d 1]; unfold LinInv.avg; simp only [(hv _).2.2.1]
    rw [h1, hb]; rfl
  · have h1 : ∫ v, stdGas v * (LinInv.inv a b d v * phi 3 v) = b 2 := by
      rw [← LinInv.avg_inv_coord a b d 2]; unfold LinInv.avg; simp only [(hv _).2.2.2.1]
    rw [h1, hb]; rfl
  · have h1 : ∫ v, stdGas v * (LinInv.inv a b d v * phi 4 v) = 3 * a + 15 * d := by
      rw [← LinInv.avg_inv_sq a b d]; unfold LinInv.avg; simp only [(hv _).2.2.2.2.1]
    rw [h1, ha]; linarith

/-- The projection of a function of the class. -/
lemma Proj_dc : ∃ C ≥ (1 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → Dc (C * A) (Proj h) := by
  obtain ⟨Cm, hCm, hm⟩ := mg_le
  obtain ⟨K, hK, hKs⟩ := sM_bd 6
  have hp0 : 0 ≤ 4 * (5 * Cm) * K := by positivity
  refine ⟨4 * (5 * Cm) * K + 1, by linarith, fun A h H => ⟨(pg_Proj H.pg).1, fun v => ?_⟩⟩
  have hA := H.nonneg
  have hv := ang_pos v
  have hs := sM_pos v
  have h4 := pow_pos hv 4
  have h1 := Proj_abs H.pg v
  have h2 : |mg h 0| + |mg h 1| + |mg h 2| + |mg h 3| + |mg h 4| ≤ 5 * (Cm * A) := by
    linarith [hm A h H 0, hm A h H 1, hm A h H 2, hm A h H 3, hm A h H 4]
  have h3 : sM v * ang v ^ 2 ≤ K * (ang v ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    calc _ = ang v ^ 6 * sM v := by ring
      _ ≤ K := hKs v
  calc _ ≤ 4 * (5 * (Cm * A)) * (K * (ang v ^ 4)⁻¹) := h1.trans (by gcongr)
    _ = 4 * (5 * Cm) * K * A * (ang v ^ 4)⁻¹ := by ring
    _ ≤ _ := by gcongr; linarith

/-- `𝓛` is zero on the null space. -/
lemma Lop_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Lop (Proj h) v = 0 := by
  set a := mg h 0 - 3 * pd h with ha
  set b : Fin 3 → ℝ := ![mg h 1, mg h 2, mg h 3] with hb
  set d := pd h with hd
  have e : (fun w => sM w * Proj h w) = fun w => stdGas w * LinInv.inv a b d w := by
    funext w; rw [Proj_eq H, ← sM_sq]; ring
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

/-- The operator sees only the orthogonal part. -/
lemma Lop_orth {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (v : Vec3) : Lop h v = Lop (fun w => h w - Proj h w) v := by
  obtain ⟨C, -, hP⟩ := Proj_dc
  obtain ⟨Ks, -, hsd⟩ := dc_sM
  have hk := H.sub (hP A h H)
  have h1 := Gam_add_left hk (hP A h H) hsd v
  simp only [sub_add_cancel] at h1
  rw [FB.Lop_eq, FB.Lop_eq, Gam_symm h sM, Gam_symm (fun w => h w - Proj h w) sM, h1, Gam_symm sM (Proj h), mul_add, ← FB.Lop_eq, Lop_Proj H.pg, add_zero]

/-- The spectral gap for the quadratic form. -/
lemma coer (H : CitedInputs) : ∃ c > (0 : ℝ), ∀ (A : ℝ) (k : Vec3 → ℝ), Dc A k → (∀ j : Fin 9, j ≤ 4 → mg k j = 0) →
    c * ∫ v, k v ^ 2 ≤ -∫ v, k v * Lop k v := by
  obtain ⟨c, hc, hg⟩ := (lem_grad H.carleman H.maxwellians 1 1 0 one_pos one_pos).2
  obtain ⟨cn, hcn, hn⟩ := LinInv.nu_lower
  obtain ⟨Cn, hCn, hnu⟩ := LinInv.nu_upper
  obtain ⟨I, hI, hdc⟩ := dc_nn
  refine ⟨c * cn, by positivity, fun A k hk hm => ?_⟩
  have hs := measurable_sM
  have hgm : Measurable fun v => sM v * k v := hs.mul hk.meas
  have h0 : ∫ v, sM v * k v = 0 := by
    rw [← hm 0 (by decide)]; exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).1]; ring)
  have h1 : ∀ i : Fin 3, ∫ v, sM v * k v * v i = 0 := by
    intro i
    fin_cases i
    · rw [← hm 1 (by decide)]; exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.1]; change sM v * k v * v 0 = _; ring)
    · rw [← hm 2 (by decide)]; exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.1]; change sM v * k v * v 1 = _; ring)
    · rw [← hm 3 (by decide)]; exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.1]; change sM v * k v * v 2 = _; ring)
  have h2 : ∫ v, ‖v‖ ^ 2 * (sM v * k v) = 0 := by
    rw [← hm 4 (by decide)]; exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.2.1]; ring)
  have i1 : Integrable fun v => ang v * k v ^ 2 := by
    refine ⟨(BoltzmannRelaxation.measurable_ang.mul (hk.meas.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
    have : nn 1 k < ⊤ := (hdc 1 (by norm_num) A k hk).trans_lt ENNReal.ofReal_lt_top
    unfold nn at this
    simpa only [pow_one] using this
  have e1 : ∀ v, nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v = nu stdGas v * k v ^ 2 := by
    intro v
    have h3 := sM_sq v
    have h4 := (sM_pos v).ne'
    change nu stdGas v * (sM v * k v) ^ 2 / stdGas v = _
    rw [← h3]
    field_simp
  have i2 : Integrable fun v => nu stdGas v * k v ^ 2 := by
    refine (i1.const_mul Cn).mono' (LinInv.measurable_nu.mul (hk.meas.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have := LinInv.nu_pos v
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    exact hnu v
  have i3 : Integrable fun v => (sM v * k v) • v := by
    refine ((hk.pg.mul (pg_co 0)).int.norm.add ((hk.pg.mul (pg_co 1)).int.norm.add (hk.pg.mul (pg_co 2)).int.norm)).mono'
      (hgm.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul]
    have hle : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [norm_sq_vec3]
      have a0 := abs_nonneg (v 0)
      have a1 := abs_nonneg (v 1)
      have a2 := abs_nonneg (v 2)
      rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
      nlinarith [mul_nonneg a0 a1, mul_nonneg a0 a2, mul_nonneg a1 a2]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    calc _ ≤ |sM v| * |k v| * (|v 0| + |v 1| + |v 2|) := by gcongr
      _ = _ := by ring
  have hG := hg (fun v => sM v * k v) hgm (by
      change Integrable fun v => nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v
      simp only [e1]; exact i2) h0 (LinInv.momentum_zero i3 h1) h2
  have e2 : ∀ v, linOpL (maxwellian 1 0 1) (fun v => sM v * k v) v * (sM v * k v) / maxwellian 1 0 1 v = k v * Lop k v := by
    intro v
    have h3 := sM_sq v
    have h4 := (sM_pos v).ne'
    have h5 := LinInv.Qplus_symm stdGas (fun v => sM v * k v) v
    change linOpL stdGas (fun v => sM v * k v) v * (sM v * k v) / stdGas v = _
    unfold linOpL linOpK Lop Qbilin
    rw [h5, ← h3]
    field_simp
    ring
  change c * (∫ v, nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v) ≤
    -(∫ v, linOpL (maxwellian 1 0 1) (fun v => sM v * k v) v * (sM v * k v) / maxwellian 1 0 1 v) at hG
  simp only [e1, e2] at hG
  refine le_trans ?_ hG
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => by positivity) i2 (Eventually.of_forall fun v => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h6 := hn v
  have h7 := one_le_ang v
  nlinarith

/-- `𝓛 h` and `Γ(h, k)` decay in `v`. -/
lemma ee_decay (H : CitedInputs) : ∃ C ≥ (1 : ℝ), ∀ (A B : ℝ) (h k : Vec3 → ℝ), Dc A h → Dc B k → ∀ v,
    |Lop h v| ≤ C * A * (ang v ^ 3)⁻¹ ∧ |Gam h k v| ≤ C * A * B * (ang v ^ 3)⁻¹ := by
  obtain ⟨CG, hCG, hG⟩ := Gam_sup
  obtain ⟨Ks, hKs, hsd⟩ := dc_sM
  have hn1 := SplitAux.nu1_pos
  have toVB : ∀ {A : ℝ} {h : Vec3 → ℝ}, Dc A h → SplitAux.VB 4 A h := fun {A h} H => ⟨H.meas, fun v => by rw [wt4_eq]; exact H.bd v⟩
  have hw : ∀ v, nuM v * SplitAux.wt 4 v ≤ SplitAux.nu1 * (ang v ^ 3)⁻¹ := fun v => by
    have h1 := SplitAux.nuM_le v
    have h2 := ang_pos v
    rw [wt4_eq]
    calc _ ≤ SplitAux.nu1 * ang v * (ang v ^ 4)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hp0 : 0 ≤ 2 * CG * Ks * SplitAux.nu1 + CG * SplitAux.nu1 := by positivity
  refine ⟨2 * CG * Ks * SplitAux.nu1 + CG * SplitAux.nu1 + 1, by linarith, fun A B h k Hh Hk v => ?_⟩
  have hA := Hh.nonneg
  have hB := Hk.nonneg
  have hv := ang_pos v
  have hi : 0 < (ang v ^ 3)⁻¹ := by positivity
  constructor
  · rw [FB.Lop_eq, abs_mul, abs_two]
    have h1 := hG Ks A sM h (toVB hsd) (toVB Hh) v
    calc _ ≤ 2 * (CG * Ks * A * (SplitAux.nu1 * (ang v ^ 3)⁻¹)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left (hw v) (by positivity))
      _ = 2 * CG * Ks * SplitAux.nu1 * (A * (ang v ^ 3)⁻¹) := by ring
      _ ≤ (2 * CG * Ks * SplitAux.nu1 + CG * SplitAux.nu1 + 1) * (A * (ang v ^ 3)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ CG * SplitAux.nu1 := by positivity
          linarith
      _ = _ := by ring
  · have h1 := hG A B h k (toVB Hh) (toVB Hk) v
    calc _ ≤ CG * A * B * (SplitAux.nu1 * (ang v ^ 3)⁻¹) := h1.trans (mul_le_mul_of_nonneg_left (hw v) (by positivity))
      _ = CG * SplitAux.nu1 * (A * B * (ang v ^ 3)⁻¹) := by ring
      _ ≤ (2 * CG * Ks * SplitAux.nu1 + CG * SplitAux.nu1 + 1) * (A * B * (ang v ^ 3)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ 2 * CG * Ks * SplitAux.nu1 := by positivity
          linarith
      _ = _ := by ring

/-- `∫ ⟨v⟩^{-7} dv`-type integrals of products. -/
lemma prod_int {A B : ℝ} {k q : Vec3 → ℝ} (hk : Dc A k) (mq : Measurable q) (hB : 0 ≤ B) (hq : ∀ v, |q v| ≤ B) :
    Integrable (fun v => k v * q v) ∧ |∫ v, k v * q v| ≤ A * B * ∫ v : Vec3, (ang v ^ 4)⁻¹ := by
  have hA := hk.nonneg
  have i4 := int_ang_inv (le_refl 4)
  have hb : ∀ v, ‖k v * q v‖ ≤ A * B * (ang v ^ 4)⁻¹ := fun v => by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (A * (ang v ^ 4)⁻¹) * B := mul_le_mul (hk.bd v) (hq v) (abs_nonneg _) (by have := ang_pos v; positivity)
      _ = _ := by ring
  refine ⟨(i4.const_mul (A * B)).mono' (hk.meas.mul mq).aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (i4.const_mul (A * B)) (Eventually.of_forall hb)

/-- **The balance of the orthogonal part at a point.** -/
theorem orth_point (H : CitedInputs) : ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ (A d σ : ℝ) (h D s : Vec3 → ℝ), Dc A h → 0 ≤ d → Dc σ s →
    (∃ B, Dc B D) → nn 0 D ≤ ENNReal.ofReal (d ^ 2) →
      Dc (C * A) (fun v => h v - Proj h v) ∧
      ∫ v, (h v - Proj h v) * (TT h D s v - Proj (TT h D s) v) ≤ C * (A ^ 3 + A * d + A * σ) - c * ∫ v, (h v - Proj h v) ^ 2 := by
  obtain ⟨CP, hCP, hP⟩ := Proj_dc
  obtain ⟨c, hc, hco⟩ := coer H
  obtain ⟨CE, hCE, hE⟩ := ee_decay H
  obtain ⟨I, hI, hdc⟩ := dc_nn
  set J := ∫ v : Vec3, (ang v ^ 4)⁻¹ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => by have := ang_pos v; positivity
  set C₁ := 1 + CP with hC₁
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨C₁ + C₁ * CE * J + C₁ * J + C₁ * (I + 1), ?_, c, hc, fun A d σ h D s hh hd hs hD hDn => ?_⟩
  · have : 0 ≤ C₁ * CE * J + C₁ * J + C₁ * (I + 1) := by positivity
    linarith
  obtain ⟨B, hB⟩ := hD
  have hA := hh.nonneg
  have hσ := hs.nonneg
  have hB0 := hB.nonneg
  set k : Vec3 → ℝ := fun v => h v - Proj h v with hk
  have dk : Dc (C₁ * A) k := by
    have := hh.sub (hP A h hh)
    rwa [show A + CP * A = C₁ * A by rw [hC₁]; ring] at this
  refine ⟨dk.mono (by
    refine mul_le_mul_of_nonneg_right ?_ hA
    have : 0 ≤ C₁ * CE * J + C₁ * J + C₁ * (I + 1) := by positivity
    linarith), ?_⟩
  have mk0 : ∀ j : Fin 9, j ≤ 4 → mg k j = 0 := by
    intro j hj
    have h1 := pg_sub_int ((pg_phi j).mul hh.pg) ((pg_phi j).mul (hP A h hh).pg)
    have h2 := mg_Proj hh.pg j hj
    unfold mg at h2 ⊢
    rw [h2, sub_self] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [hk]; ring)
  have hai : ∀ v : Vec3, (ang v ^ 3)⁻¹ ≤ 1 := fun v => inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_ang v))
  -- the four parts
  have L := hE A A h h hh hh
  have mL := measurable_Lop hh.meas
  have mG := measurable_Gam hh.meas hh.meas
  have bL : ∀ v, |Lop h v| ≤ CE * A := fun v => (L v).1.trans (mul_le_of_le_one_right (by positivity) (hai v))
  have bG : ∀ v, |Gam h h v| ≤ CE * A * A := fun v => (L v).2.trans (mul_le_of_le_one_right (by positivity) (hai v))
  obtain ⟨i1, -⟩ := prod_int dk mL (by positivity) bL
  obtain ⟨i2, e2⟩ := prod_int dk mG (by positivity) bG
  obtain ⟨i3, e3⟩ := prod_int dk hs.meas hσ hs.le
  have i4 : Integrable fun v => k v * (v 0 * D v) := by
    refine ((int_ang_inv (le_refl 4)).const_mul (C₁ * A * B)).mono' (dk.meas.mul ((LinInv.measurable_coord 0).mul hB.meas)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have hv := ang_pos v
    have hv1 := one_le_ang v
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ (C₁ * A * (ang v ^ 4)⁻¹) * (ang v * (B * (ang v ^ 4)⁻¹)) := by
          refine mul_le_mul (dk.bd v) (mul_le_mul (co_le v 0) (hB.bd v) (abs_nonneg _) hv.le) (by positivity) (by positivity)
      _ = C₁ * A * B * (ang v ^ 4)⁻¹ * (ang v ^ 3)⁻¹ := by field_simp
      _ ≤ C₁ * A * B * (ang v ^ 4)⁻¹ * 1 := by gcongr; exact hai v
      _ = _ := mul_one _
  have e4 : |∫ v, k v * (v 0 * D v)| ≤ C₁ * (I + 1) * (A * d) := by
    have h1 := csL (φ := fun v => k v * v 0) (ψ := D) (dk.meas.mul (LinInv.measurable_coord 0)) hB.meas
    have h2 : nn 0 (fun v => k v * v 0) ≤ nn 2 k := by
      refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
      have : (v 0) ^ 2 ≤ ang v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (co_le v 0) 2
      rw [pow_zero, one_mul, mul_pow, mul_comm]
      gcongr
    have h3 := h1.trans (mul_le_mul' (h2.trans (hdc 2 (by norm_num) _ k dk)) hDn)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have e : (∫ v, k v * v 0 * D v) = ∫ v, k v * (v 0 * D v) := integral_congr_ae (Eventually.of_forall fun v => mul_assoc _ _ _)
    rw [e] at h3
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine h3.trans ?_
    have h5 : I ≤ (I + 1) ^ 2 := by nlinarith
    calc I * (C₁ * A) ^ 2 * d ^ 2 ≤ (I + 1) ^ 2 * (C₁ * A) ^ 2 * d ^ 2 := by gcongr
      _ = _ := by ring
  -- the projection does not contribute
  have pT : Pg 1 (TT h D s) := ((pg_ee hh).add (hs.pg.up (by norm_num))).sub (by simpa using (pg_co 0).mul hB.pg)
  have o1 : ∫ v, k v * Proj (TT h D s) v = 0 := by
    set a₀ := mg (TT h D s) 0 - 3 * pd (TT h D s) with ha₀
    set d₀ := pd (TT h D s) with hd₀
    have m0 := mk0 0 (by decide)
    have m1 := mk0 1 (by decide)
    have m2 := mk0 2 (by decide)
    have m3 := mk0 3 (by decide)
    have m4 := mk0 4 (by decide)
    have j := fun l : Fin 9 => ((pg_phi l).mul dk.pg).int
    have e : ∀ v, k v * Proj (TT h D s) v = a₀ * (sM v * (phi 0 v * k v)) + (mg (TT h D s) 1 * (sM v * (phi 1 v * k v)) +
        (mg (TT h D s) 2 * (sM v * (phi 2 v * k v)) + (mg (TT h D s) 3 * (sM v * (phi 3 v * k v)) + d₀ * (sM v * (phi 4 v * k v))))) := fun v => by
      rw [Proj_eq pT]
      obtain ⟨p0, p1, p2, p3, p4, -⟩ := phi_vals v
      rw [p0, p1, p2, p3, p4]
      simp [LinInv.inv]
      ring
    simp only [e]
    have i34 : Integrable fun v => mg (TT h D s) 3 * (sM v * (phi 3 v * k v)) + d₀ * (sM v * (phi 4 v * k v)) :=
      ((j 3).const_mul (mg (TT h D s) 3)).add ((j 4).const_mul d₀)
    have i234 : Integrable fun v => mg (TT h D s) 2 * (sM v * (phi 2 v * k v)) + (mg (TT h D s) 3 * (sM v * (phi 3 v * k v)) + d₀ * (sM v * (phi 4 v * k v))) :=
      ((j 2).const_mul (mg (TT h D s) 2)).add i34
    have i1234 : Integrable fun v => mg (TT h D s) 1 * (sM v * (phi 1 v * k v)) + (mg (TT h D s) 2 * (sM v * (phi 2 v * k v)) +
        (mg (TT h D s) 3 * (sM v * (phi 3 v * k v)) + d₀ * (sM v * (phi 4 v * k v)))) := ((j 1).const_mul (mg (TT h D s) 1)).add i234
    unfold mg at m0 m1 m2 m3 m4
    rw [integral_add ((j 0).const_mul a₀) i1234, integral_add ((j 1).const_mul _) i234, integral_add ((j 2).const_mul _) i34,
      integral_add ((j 3).const_mul _) ((j 4).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      m0, m1, m2, m3, m4]
    ring
  have iT : Integrable fun v => k v * TT h D s v := by
    refine (((i1.add i2).add i3).sub i4).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, TT, ee]; ring
  have iP : Integrable fun v => k v * Proj (TT h D s) v := by
    -- the projection is `M^{1/2}` times a polynomial
    refine (((dk.pg.mul (pg_inv (mg (TT h D s) 0 - 3 * pd (TT h D s)) ![mg (TT h D s) 1, mg (TT h D s) 2, mg (TT h D s) 3] (pd (TT h D s)))).int)).congr
      (Eventually.of_forall fun v => ?_)
    change _ = k v * Proj (TT h D s) v
    rw [Proj_eq pT]; ring
  have eT : ∫ v, k v * TT h D s v = (∫ v, k v * Lop h v) + (∫ v, k v * Gam h h v) + (∫ v, k v * s v) - ∫ v, k v * (v 0 * D v) := by
    have i12 : Integrable fun v => k v * Lop h v + k v * Gam h h v := i1.add i2
    have i123 : Integrable fun v => k v * Lop h v + k v * Gam h h v + k v * s v := i12.add i3
    rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_sub i123 i4]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [TT, ee]; ring
  have eL : ∫ v, k v * Lop h v = ∫ v, k v * Lop k v := integral_congr_ae (Eventually.of_forall fun v => by simp only; rw [Lop_orth hh v])
  have h9 := hco _ k dk mk0
  have e0 : ∫ v, k v * (TT h D s v - Proj (TT h D s) v) = ∫ v, k v * TT h D s v := by
    have : ∀ v, k v * (TT h D s v - Proj (TT h D s) v) = k v * TT h D s v - k v * Proj (TT h D s) v := fun v => mul_sub _ _ _
    simp only [this]
    rw [integral_sub iT iP, o1, sub_zero]
  change ∫ v, k v * (TT h D s v - Proj (TT h D s) v) ≤ _ - c * ∫ v, k v ^ 2
  rw [e0, eT, eL]
  have q2 := (le_abs_self _).trans e2
  have q3 := (le_abs_self _).trans e3
  have q4 := (neg_abs_le _).trans' (neg_le_neg e4)
  have t1 : 0 ≤ C₁ * (A ^ 3 + A * d + A * σ) := by positivity
  have t2 : 0 ≤ C₁ * CE * J * (A * d + A * σ) := by positivity
  have t3 : 0 ≤ C₁ * J * (A ^ 3 + A * d) := by positivity
  have t4 : 0 ≤ C₁ * (I + 1) * (A ^ 3 + A * σ) := by positivity
  have r2 : C₁ * A * (CE * A * A) * J = C₁ * CE * J * A ^ 3 := by ring
  have r3 : C₁ * A * σ * J = C₁ * J * (A * σ) := by ring
  rw [r2] at q2
  rw [r3] at q3
  linarith

end DiffusionWaves.GF
