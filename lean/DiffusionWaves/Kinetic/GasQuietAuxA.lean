-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The dissipation at a point

For a function `h` of the velocity, its derivative `D` in `x` and a source `N`, the pairing of the orthogonal parts of `h` and of
`𝓛 h - v₁ D + N` is negative, up to `N` and up to the conserved moments of `D`.
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux FB

open scoped ENNReal Topology

/-- The part that is orthogonal to the null space. -/
noncomputable def Pp (h : Vec3 → ℝ) (v : Vec3) : ℝ := h v - Proj h v

/-- The projection is bounded by the conserved moments. -/
lemma dc_Proj : ∃ C ≥ (1 : ℝ), ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → Dc (C * Real.sqrt (m5 h)) (Proj h) := by
  obtain ⟨K, hK, hs⟩ := sM_bd 6
  refine ⟨7 * K + 1, by linarith, fun k h H => ⟨(pg_Proj H).1, fun v => ?_⟩⟩
  set S := Real.sqrt (m5 h) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hj : ∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ S := by
    intro j hj
    refine Real.abs_le_sqrt ?_
    unfold m5
    have h0 := sq_nonneg (mg h 0)
    have h1 := sq_nonneg (mg h 1)
    have h2 := sq_nonneg (mg h 2)
    have h3 := sq_nonneg (mg h 3)
    have h4 := sq_nonneg (mg h 4)
    rcases five j hj with h | h | h | h | h <;> rw [h] <;> linarith
  have a0 := hj 0 (by decide)
  have a1 := hj 1 (by decide)
  have a2 := hj 2 (by decide)
  have a3 := hj 3 (by decide)
  have a4 := hj 4 (by decide)
  have hd : |pd h| ≤ S := by
    have b0 := abs_le.mp a0
    have b4 := abs_le.mp a4
    unfold pd
    rw [abs_le]
    constructor <;> linarith [b0.1, b0.2, b4.1, b4.2]
  have ha : |mg h 0 - 3 * pd h| ≤ 3 * S := by
    have b0 := abs_le.mp a0
    have b4 := abs_le.mp a4
    unfold pd
    rw [abs_le]
    constructor <;> linarith [b0.1, b0.2, b4.1, b4.2]
  have g := (gr_inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h)).bd v
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at g
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g
  have hv := ang_pos v
  have hsv := sM_pos v
  have g2 : |LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v| ≤ 7 * S * ang v ^ 2 := by
    refine g.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  rw [Proj_eq H, abs_mul, abs_of_pos hsv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h6 := hs v
  calc _ ≤ sM v * (7 * S * ang v ^ 2) * ang v ^ 4 := by gcongr
    _ = 7 * S * (ang v ^ 6 * sM v) := by ring
    _ ≤ 7 * S * K := by gcongr
    _ ≤ _ := by nlinarith

/-- The projection keeps the conserved moments. -/
lemma mg_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (Proj h) j = mg h j := by
  have e : ∀ ψ : Vec3 → ℝ, (∫ v, sM v * (ψ v * Proj h v)) = avg fun v => LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v * ψ v := by
    intro ψ
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Proj_eq H, ← sM_sq]
    ring
  unfold mg
  rw [e]
  have c : ∀ i : Fin 3, avg (fun v => LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v * v i) = ![mg h 1, mg h 2, mg h 3] i :=
    fun i => avg_inv_coord _ _ _ i
  rcases five j hj with h' | h' | h' | h' | h' <;> subst h'
  · simp only [(phi_vals _).1, mul_one]
    refine (avg_inv _ _ _).trans ?_
    change _ = mg h 0
    ring
  · simp only [(phi_vals _).2.1]
    exact c 0
  · simp only [(phi_vals _).2.2.1]
    exact c 1
  · simp only [(phi_vals _).2.2.2.1]
    exact c 2
  · simp only [(phi_vals _).2.2.2.2.1]
    refine (avg_inv_sq _ _ _).trans ?_
    change _ = mg h 4
    unfold pd
    ring

lemma pg_Pp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Pg (max k 2) (Pp h) :=
  (H.up (le_max_left _ _)).sub ((pg_Proj H).up (le_max_right _ _))

/-- The conserved moments of the orthogonal part are zero. -/
lemma mg_Pp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (Pp h) j = 0 := by
  have p1 : Pg (3 + max k 2) fun v => phi j v * h v := (pg_phi j).mul (H.up (le_max_left _ _))
  have p2 : Pg (3 + max k 2) fun v => phi j v * Proj h v := (pg_phi j).mul ((pg_Proj H).up (le_max_right _ _))
  have := pg_sub_int p1 p2
  have e : mg (Pp h) j = mg h j - mg (Proj h) j := by
    unfold mg
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [Pp]; ring)
  rw [e, mg_Proj H j hj, sub_self]

/-- The orthogonal part is orthogonal to every projection. -/
lemma Pp_orth {k l : ℕ} {q u : Vec3 → ℝ} (Q : Pg k q) (hq : ∀ j : Fin 9, j ≤ 4 → mg q j = 0) (U : Pg l u) : ∫ v, q v * Proj u v = 0 := by
  set a := mg u 0 - 3 * pd u
  set d := pd u
  have p : ∀ (j : Fin 9) (c : ℝ), Pg (3 + k) fun v => c * (phi j v * q v) := fun j c => ((pg_phi j).mul Q).smul c
  have h0 := p 0 a
  have h1 := p 1 (mg u 1)
  have h2 := p 2 (mg u 2)
  have h3 := p 3 (mg u 3)
  have h4 := p 4 d
  have z : ∀ (j : Fin 9) (c : ℝ), j ≤ 4 → ∫ v, sM v * (c * (phi j v * q v)) = 0 := fun j c hj => by
    have e : (fun v => sM v * (c * (phi j v * q v))) = fun v => c * (sM v * (phi j v * q v)) := by funext v; ring
    have := hq j hj
    unfold mg at this
    rw [e, integral_const_mul, this, mul_zero]
  have e : ∫ v, q v * Proj u v = ∫ v, sM v * ((a * (phi 0 v * q v) + (mg u 1 * (phi 1 v * q v) + (mg u 2 * (phi 2 v * q v) +
      mg u 3 * (phi 3 v * q v)))) + d * (phi 4 v * q v)) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Proj_eq U, (phi_vals v).1, (phi_vals v).2.1, (phi_vals v).2.2.1, (phi_vals v).2.2.2.1, (phi_vals v).2.2.2.2.1]
    simp only [LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, pg_add_int (h0.add (h1.add (h2.add h3))) h4, pg_add_int h0 (h1.add (h2.add h3)), pg_add_int h1 (h2.add h3), pg_add_int h2 h3,
    z 0 a (by decide), z 1 _ (by decide), z 2 _ (by decide), z 3 _ (by decide), z 4 _ (by decide)]
  ring

/-- `𝓛` is zero on the null space. -/
lemma Lop_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Lop (Proj h) v = 0 := by
  set p := LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) with hp
  have e1 : (fun w => sM w * Proj h w) = fun w => stdGas w * p w := by
    funext w
    rw [Proj_eq H, ← sM_sq]
    ring
  have e2 : linL stdGas p v = 0 := by
    unfold linL
    simp only [hp, inv_coll, mul_zero, integral_zero, neg_zero]
  have e3 := linOp_eq (by norm_num) (gr_inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h)) v
  rw [← hp, e2, mul_zero, neg_zero] at e3
  have e4 : 2 * Qbilin stdGas (fun w => stdGas w * p w) v = linOpL stdGas (fun w => stdGas w * p w) v := by
    have h5 := Qplus_symm stdGas (fun w => stdGas w * p w) v
    unfold linOpL linOpK Qbilin
    rw [h5]
    ring
  unfold Lop
  rw [e1, e4, e3, mul_zero]

lemma Lop_add {A B : ℝ} {h k : Vec3 → ℝ} (H : Dc A h) (K : Dc B k) (v : Vec3) : Lop (fun w => h w + k w) v = Lop h v + Lop k v := by
  obtain ⟨Ks, -, hs⟩ := dc_sM
  rw [Lop_eq, Lop_eq, Lop_eq, ← Gam_symm, Gam_add_left H K hs, Gam_symm sM h, Gam_symm sM k]
  ring

lemma dc_Pp : ∃ C ≥ (1 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → Dc (C * A) (Pp h) := by
  obtain ⟨C, hC, hP⟩ := dc_Proj
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  have hC0 : 0 < C := by linarith
  have hCg0 : 0 < Cg := by linarith
  refine ⟨1 + C * (3 * Cg), by nlinarith [mul_pos hC0 hCg0], fun A h H => ?_⟩
  have hA := H.nonneg
  have h5 : Real.sqrt (m5 h) ≤ 3 * Cg * A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hj : ∀ j, mg h j ^ 2 ≤ (Cg * A) ^ 2 := fun j => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmg A h H j) 2
    unfold m5
    nlinarith [hj 0, hj 1, hj 2, hj 3, hj 4, sq_nonneg (Cg * A)]
  have := H.sub (hP 0 h H.pg)
  refine Dc.mono this ?_
  calc _ ≤ A + C * (3 * Cg * A) := by gcongr
    _ = _ := by ring

lemma Lop_Pp {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (v : Vec3) : Lop h v = Lop (Pp h) v := by
  obtain ⟨C, -, hP⟩ := dc_Proj
  obtain ⟨C', -, hP'⟩ := dc_Pp
  have := Lop_add (hP' A h H) (hP 0 h H.pg) v
  rw [Lop_Proj H.pg, add_zero] at this
  rw [← this]
  congr 1
  funext w
  simp only [Pp]
  ring

/-- **The spectral gap.** -/
lemma coercive (H : CitedInputs) : ∃ c > (0 : ℝ), ∀ (A : ℝ) (k : Vec3 → ℝ), Dc A k → (∀ j : Fin 9, j ≤ 4 → mg k j = 0) →
    c * (∫ v, ang v * k v ^ 2) ≤ -∫ v, k v * Lop k v := by
  obtain ⟨c, hc, hg⟩ := (lem_grad H.carleman H.maxwellians 1 1 0 one_pos one_pos).2
  obtain ⟨cn, hcn, hn⟩ := nu_lower
  obtain ⟨Cn, hCn, hnu⟩ := nu_upper
  obtain ⟨I, hI, hdc⟩ := dc_nn
  refine ⟨c * cn, by positivity, fun A k hk hm => ?_⟩
  have h0 : ∫ v, sM v * k v = 0 := by
    rw [← hm 0 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).1]; ring)
  have h1 : ∀ i : Fin 3, ∫ v, sM v * k v * v i = 0 := by
    intro i
    fin_cases i
    · rw [← hm 1 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.1]; simp; ring)
    · rw [← hm 2 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.1]; simp; ring)
    · rw [← hm 3 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.1]; simp; ring)
  have h2 : ∫ v, ‖v‖ ^ 2 * (sM v * k v) = 0 := by
    rw [← hm 4 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.2.1]; ring)
  have hs := measurable_sM
  have hgm : Measurable fun v => sM v * k v := hs.mul hk.meas
  have hfin : nn 1 k < ⊤ := (hdc 1 (by norm_num) A k hk).trans_lt ENNReal.ofReal_lt_top
  have i1 : Integrable fun v => ang v * k v ^ 2 := by
    refine ⟨(FB.measurable_ang.mul (hk.meas.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
    have := hfin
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
      simp only [e1]; exact i2) h0 (momentum_zero i3 h1) h2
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
  have g1 : cn * (∫ v, ang v * k v ^ 2) ≤ ∫ v, nu stdGas v * k v ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (i1.const_mul cn) i2 fun v => ?_
    simp only
    rw [← mul_assoc]
    gcongr
    exact hn v
  calc _ = c * (cn * ∫ v, ang v * k v ^ 2) := by ring
    _ ≤ _ := by gcongr
    _ ≤ _ := hG

/-! ### Pairings -/

lemma int_of_nn {φ : Vec3 → ℝ} (m : ℕ) (hφ : Measurable φ) (h : nn m φ < ⊤) : Integrable fun v => ang v ^ m * φ v ^ 2 := by
  refine ⟨((FB.measurable_ang.pow_const m).mul (hφ.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
  exact h

lemma nn_ofReal {φ : Vec3 → ℝ} (m : ℕ) (hφ : Measurable φ) (h : nn m φ < ⊤) : nn m φ = ENNReal.ofReal (∫ v, ang v ^ m * φ v ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (int_of_nn m hφ h) (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
  rfl

/-- A pairing of a function with the weight `⟨v⟩` and one with the weight `⟨v⟩^{-1}`. -/
lemma int_pair {φ ψ : Vec3 → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) (h1 : nn 1 φ < ⊤) (h2 : ni ψ < ⊤) : Integrable fun v => φ v * ψ v := by
  have i1 := int_of_nn 1 hφ h1
  have i2 := int_of_nn 1 (hψ.div FB.measurable_ang) h2
  refine (i1.add i2).mono' (hφ.mul hψ).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have h0 := ang_pos v
  simp only [Pi.add_apply, pow_one, Pi.div_apply]
  rw [Real.norm_eq_abs, abs_le]
  have e : φ v * ψ v = ang v * (φ v * (ψ v / ang v)) := by field_simp
  rw [e]
  constructor <;> nlinarith [mul_nonneg h0.le (sq_nonneg (φ v + ψ v / ang v)), mul_nonneg h0.le (sq_nonneg (φ v - ψ v / ang v)),
    mul_nonneg h0.le (sq_nonneg (φ v)), mul_nonneg h0.le (sq_nonneg (ψ v / ang v))]

lemma ni_v0 (D : Vec3 → ℝ) : ni (fun v => v 0 * D v) ≤ nn 1 D := by
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h0 := ang_pos v
  have h1 : |v 0 / ang v| ≤ 1 := by rw [abs_div, abs_of_pos h0, div_le_one h0]; exact co_le v 0
  have h2 : (v 0 / ang v) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  calc _ = ang v ^ 1 * ((v 0 / ang v) ^ 2 * D v ^ 2) := by ring
    _ ≤ ang v ^ 1 * (1 * D v ^ 2) := by gcongr
    _ = _ := by ring

lemma ni_Lop : ∃ C > (0 : ℝ), ∀ h : Vec3 → ℝ, Measurable h → ni (Lop h) ≤ ENNReal.ofReal C * nn 1 h := by
  obtain ⟨C, hC, hG⟩ := Gam_ni
  obtain ⟨K, hK, hs⟩ := dc_sM
  refine ⟨4 * (C * K ^ 2), by positivity, fun h hh => ?_⟩
  have e : Lop h = fun v => 2 * Gam sM h v := funext (Lop_eq h)
  rw [e, ni_smul]
  calc _ ≤ ENNReal.ofReal (2 ^ 2) * (ENNReal.ofReal (C * K ^ 2) * nn 1 h) := by gcongr; exact hG K sM h hs hh
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; norm_num

/-- **The dissipation at a point.** -/
lemma vel_diss (H : CitedInputs) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (B : ℝ) (h D N : Vec3 → ℝ) (k : ℕ), Dc B h → Dc B D → Pg k N →
    ENNReal.ofReal (∫ v, (c * Pp h v ^ 2 + 2 * (Pp h v * Pp (fun w => Lop h w - w 0 * D w + N w) v) + 2 * (Pp h v * (v 0 * Pp D v)))) ≤
      ENNReal.ofReal C * (ni N + ENNReal.ofReal (m5 D)) := by
  obtain ⟨c, hc, hco⟩ := coercive H
  obtain ⟨CP, hCP, hdP⟩ := dc_Proj
  obtain ⟨CP', hCP', hdP'⟩ := dc_Pp
  obtain ⟨I, hI, hnn⟩ := dc_nn
  obtain ⟨CL, hCL, hLn⟩ := ni_Lop
  refine ⟨c, hc, 2 / c * (1 + I * CP ^ 2), by positivity, fun B h D N k Hh HD HN => ?_⟩
  by_cases hN : ni N = ⊤
  · rw [hN, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hN' : ni N < ⊤ := lt_top_iff_ne_top.mpr hN
  set u : Vec3 → ℝ := fun w => Lop h w - w 0 * D w + N w with hu
  set p := Pp h with hp
  have Hp := hdP' B h Hh
  have HPD := hdP 0 D HD.pg
  set R := Proj D with hR
  have fin : ∀ {A : ℝ} {φ : Vec3 → ℝ} (m : ℕ), m ≤ 4 → Dc A φ → nn m φ < ⊤ := fun m hm hφ => (hnn m hm _ _ hφ).trans_lt ENNReal.ofReal_lt_top
  have fp := fin 1 (by norm_num) Hp
  have pLh : Pg 1 (Lop h) := by
    obtain ⟨C', hC', hk'⟩ := lop_le
    exact ⟨measurable_Lop Hh.meas, C' * B, fun v => by rw [pow_one]; exact hk' B h Hh v⟩
  have pu : Pg (max 1 k) u := ((pLh.up (le_max_left _ _)).sub ((show Pg 1 fun w : Vec3 => w 0 * D w by simpa using (pg_co 0).mul HD.pg).up
    (le_max_left _ _))).add (HN.up (le_max_right _ _))
  have mp0 : ∀ j : Fin 9, j ≤ 4 → mg p j = 0 := mg_Pp Hh.pg
  have o1 := Pp_orth Hp.pg mp0 pu
  have mv0 : Measurable fun v : Vec3 => v 0 := measurable_coord 0
  -- integrability
  have iL : Integrable fun v => p v * Lop p v := int_pair Hp.meas (measurable_Lop Hp.meas) fp
    ((hLn p Hp.meas).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fp))
  have iR : Integrable fun v => p v * (v 0 * R v) := int_pair Hp.meas (mv0.mul HPD.meas) fp ((ni_v0 R).trans_lt (fin 1 (by norm_num) HPD))
  have iN : Integrable fun v => p v * N v := int_pair Hp.meas HN.1 fp hN'
  have i2 : Integrable fun v => ang v * p v ^ 2 := by simpa only [pow_one] using int_of_nn 1 Hp.meas fp
  have i0 : Integrable fun v => p v ^ 2 := by simpa only [pow_zero, one_mul] using int_of_nn 0 Hp.meas (fin 0 (by norm_num) Hp)
  have iR2 : Integrable fun v => ang v * R v ^ 2 := by simpa only [pow_one] using int_of_nn 1 HPD.meas (fin 1 (by norm_num) HPD)
  have iN2 : Integrable fun v => ang v * (N v / ang v) ^ 2 := by
    simpa only [pow_one, Pi.div_apply] using int_of_nn 1 (HN.1.div FB.measurable_ang) hN'
  have iPu : Integrable fun v => p v * Proj u v := by
    have h1 := hdP _ u pu
    refine int_pair Hp.meas h1.meas fp ((ni_le _).trans_lt (fin 0 (by norm_num) h1))
  -- the identity
  have e : ∀ v, c * p v ^ 2 + 2 * (p v * Pp u v) + 2 * (p v * (v 0 * Pp D v)) =
      (c * p v ^ 2 + 2 * (p v * Lop p v) - 2 * (p v * (v 0 * R v)) + 2 * (p v * N v)) - 2 * (p v * Proj u v) := by
    intro v
    have h1 : Pp u v = Lop p v - v 0 * D v + N v - Proj u v := by
      change u v - Proj u v = _
      simp only [hu, Lop_Pp Hh v, hp]
    have h2 : Pp D v = D v - R v := rfl
    rw [h1, h2]
    ring
  have j1 : Integrable fun v => c * p v ^ 2 + 2 * (p v * Lop p v) - 2 * (p v * (v 0 * R v)) + 2 * (p v * N v) :=
    (((i0.const_mul c).add (iL.const_mul 2)).sub (iR.const_mul 2)).add (iN.const_mul 2)
  simp only [e]
  rw [integral_sub j1 (iPu.const_mul 2), integral_const_mul 2 (fun v => p v * Proj u v), o1, mul_zero, sub_zero]
  have key : ∫ v, (c * p v ^ 2 + 2 * (p v * Lop p v) - 2 * (p v * (v 0 * R v)) + 2 * (p v * N v)) ≤
      2 / c * ((∫ v, ang v * R v ^ 2) + ∫ v, ang v * (N v / ang v) ^ 2) := by
    have b1 : ∫ v, (c * p v ^ 2 + 2 * (p v * Lop p v) - 2 * (p v * (v 0 * R v)) + 2 * (p v * N v)) ≤
        ∫ v, (2 * c * (ang v * p v ^ 2) + 2 * (p v * Lop p v) + 2 / c * (ang v * R v ^ 2) + 2 / c * (ang v * (N v / ang v) ^ 2)) := by
      refine integral_mono j1 ((((i2.const_mul (2 * c)).add (iL.const_mul 2)).add (iR2.const_mul (2 / c))).add (iN2.const_mul (2 / c))) fun v => ?_
      have h0 := ang_pos v
      have h1 := one_le_ang v
      have a1 : c * p v ^ 2 ≤ c * (ang v * p v ^ 2) := by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) h1
      have yo : ∀ y : ℝ, 2 * (ang v * (|p v| * |y|)) ≤ c / 2 * (ang v * p v ^ 2) + 2 / c * (ang v * y ^ 2) := by
        intro y
        have h2 : 2 * (|p v| * |y|) ≤ c / 2 * p v ^ 2 + 2 / c * y ^ 2 := by
          rw [← sq_abs (p v), ← sq_abs y]
          have h3 : 0 ≤ 1 / (2 * c) * (c * |p v| - 2 * |y|) ^ 2 := by positivity
          have h4 : 1 / (2 * c) * (c * |p v| - 2 * |y|) ^ 2 = c / 2 * |p v| ^ 2 + 2 / c * |y| ^ 2 - 2 * (|p v| * |y|) := by
            field_simp; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]
      have a2 : -(2 * (p v * (v 0 * R v))) ≤ c / 2 * (ang v * p v ^ 2) + 2 / c * (ang v * R v ^ 2) := by
        refine le_trans ?_ (yo (R v))
        have h2 : |p v * (v 0 * R v)| ≤ ang v * (|p v| * |R v|) := by
          rw [abs_mul, abs_mul]
          have := co_le v 0
          calc _ ≤ |p v| * (ang v * |R v|) := by gcongr
            _ = _ := by ring
        linarith [neg_abs_le (p v * (v 0 * R v))]
      have a3 : 2 * (p v * N v) ≤ c / 2 * (ang v * p v ^ 2) + 2 / c * (ang v * (N v / ang v) ^ 2) := by
        refine le_trans ?_ (yo (N v / ang v))
        have h2 : |p v * N v| = ang v * (|p v| * |N v / ang v|) := by
          rw [abs_mul, abs_div, abs_of_pos h0]
          field_simp
        linarith [le_abs_self (p v * N v)]
      simp only
      linarith
    have b2 := hco _ p Hp mp0
    refine b1.trans (le_of_eq_of_le ?_ (show (2 * c * (∫ v, ang v * p v ^ 2) + 2 * (∫ v, p v * Lop p v) + 2 / c * (∫ v, ang v * R v ^ 2) +
      2 / c * ∫ v, ang v * (N v / ang v) ^ 2) ≤ _ by linarith))
    have k1 : Integrable fun v => 2 * c * (ang v * p v ^ 2) + 2 * (p v * Lop p v) := (i2.const_mul (2 * c)).add (iL.const_mul 2)
    have k2 : Integrable fun v => 2 * c * (ang v * p v ^ 2) + 2 * (p v * Lop p v) + 2 / c * (ang v * R v ^ 2) := k1.add (iR2.const_mul (2 / c))
    rw [integral_add k2 (iN2.const_mul (2 / c)), integral_add k1 (iR2.const_mul (2 / c)), integral_add (i2.const_mul (2 * c)) (iL.const_mul 2)]
    simp only [integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  have eN : ENNReal.ofReal (∫ v, ang v * (N v / ang v) ^ 2) = ni N := by
    have := nn_ofReal 1 (HN.1.div FB.measurable_ang) hN'
    simp only [pow_one] at this
    exact this.symm
  have eR : ENNReal.ofReal (∫ v, ang v * R v ^ 2) ≤ ENNReal.ofReal (I * CP ^ 2) * ENNReal.ofReal (m5 D) := by
    have h1 := nn_ofReal 1 HPD.meas (fin 1 (by norm_num) HPD)
    simp only [pow_one] at h1
    rw [← h1]
    refine (hnn 1 (by norm_num) _ _ HPD).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt (m5_nonneg D), mul_assoc]
  have p1 : 0 ≤ ∫ v, ang v * R v ^ 2 := integral_nonneg fun v => by have := ang_pos v; positivity
  have p2 : 0 ≤ ∫ v, ang v * (N v / ang v) ^ 2 := integral_nonneg fun v => by have := ang_pos v; positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add p1 p2, eN, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / c), mul_assoc]
  refine mul_le_mul_right ?_ _
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + I * CP ^ 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ I * CP ^ 2 by positivity])
  have h2 : ENNReal.ofReal (I * CP ^ 2) ≤ ENNReal.ofReal (1 + I * CP ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
  calc _ ≤ ENNReal.ofReal (I * CP ^ 2) * ENNReal.ofReal (m5 D) + 1 * ni N := by rw [one_mul]; gcongr
    _ ≤ ENNReal.ofReal (1 + I * CP ^ 2) * ENNReal.ofReal (m5 D) + ENNReal.ofReal (1 + I * CP ^ 2) * ni N := by gcongr
    _ = _ := by ring

end DiffusionWaves.GQ
