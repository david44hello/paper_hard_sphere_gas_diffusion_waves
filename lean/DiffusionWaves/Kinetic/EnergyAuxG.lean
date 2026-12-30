-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxF

import Mathlib.Tactic

@[expose] public section

/-!
# Derivatives in `x` of `Γ`, and products of derivatives
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- `|u| ≤ B ⟨v⟩^{-4}` for all `x`. -/
def Db (u : ℝ → Vec3 → ℝ) : Prop := ∃ B, ∀ x, Dc B (u x)

lemma Db.pg {u : ℝ → Vec3 → ℝ} (h : Db u) (x : ℝ) : Pg 0 (u x) := by
  obtain ⟨B, hB⟩ := h
  exact (hB x).pg

lemma db_bd {u : ℝ → Vec3 → ℝ} (h : Db u) : ∃ B, 0 ≤ B ∧ ∀ x v, |u x v| ≤ B * ang v ^ 0 := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, (hB 0).nonneg, fun x v => by simpa using (hB x).le v⟩

section Deriv

variable {u u' w w' : ℝ → Vec3 → ℝ} (bu : Db u) (bu' : Db u') (bw : Db w) (bw' : Db w')
  (du : ∀ x v, HasDerivAt (fun x => u x v) (u' x v) x) (dw : ∀ x v, HasDerivAt (fun x => w x v) (w' x v) x)

include bu bu' bw bw' du dw

lemma gp_deriv (x : ℝ) (v : Vec3) : HasDerivAt (fun x => gp (u x) (w x) v) (gp (u' x) (w x) v + gp (u x) (w' x) v) x := by
  obtain ⟨B₁, h₁, k₁⟩ := db_bd bu
  obtain ⟨B₂, h₂, k₂⟩ := db_bd bu'
  obtain ⟨B₃, h₃, k₃⟩ := db_bd bw
  obtain ⟨B₄, h₄, k₄⟩ := db_bd bw'
  have hi := ((sM_int 1).const_mul (2 * (B₂ * B₃) * ang v ^ 1 + 2 * (B₁ * B₄) * ang v ^ 1)).comp_fst sphereProb
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.prod sphereProb) (s := univ) (x₀ := x)
    (F := fun x p => gI (u x) (w x) v p) (F' := fun x p => gI (u' x) (w x) v p + gI (u x) (w' x) v p)
    (bound := fun p => (2 * (B₂ * B₃) * ang v ^ 1 + 2 * (B₁ * B₄) * ang v ^ 1) * (ang p.1 ^ 1 * sM p.1)) univ_mem
    (Eventually.of_forall fun y => (gI_meas (bu.pg y).1 (bw.pg y).1 v).aestronglyMeasurable) (gI_int (bu.pg x) (bw.pg x) v)
    ((gI_meas (bu'.pg x).1 (bw.pg x).1 v).add (gI_meas (bu.pg x).1 (bw'.pg x).1 v)).aestronglyMeasurable ?_ hi ?_).2
  · have e1 : (fun x => gp (u x) (w x) v) = fun x => ∫ p, gI (u x) (w x) v p ∂(volume.prod sphereProb) := by
      funext y; exact gp_gI (bu.pg y) (bw.pg y) v
    rw [e1, gp_gI (bu'.pg x) (bw.pg x), gp_gI (bu.pg x) (bw'.pg x), ← integral_add (gI_int (bu'.pg x) (bw.pg x) v) (gI_int (bu.pg x) (bw'.pg x) v)]
    exact key
  · refine Eventually.of_forall fun p y _ => ?_
    have a1 := gI_le h₂ h₃ (k₂ y) (k₃ y) v p
    have a2 := gI_le h₁ h₄ (k₁ y) (k₄ y) v p
    simp only [Nat.zero_add] at a1 a2
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    ring
  · refine Eventually.of_forall fun p y _ => ?_
    have := ((du y (vPost v p.1 p.2.1)).mul (dw y (wPost v p.1 p.2.1))).const_mul (‖v - p.1‖ * sM p.1)
    refine this.congr_deriv ?_
    simp only [gI]
    ring

omit bw bw' dw in
lemma ls_deriv (x : ℝ) (v : Vec3) : HasDerivAt (fun x => ls (u x) v) (ls (u' x) v) x := by
  obtain ⟨B₂, h₂, k₂⟩ := db_bd bu'
  have mk : Measurable fun w => ‖v - w‖ * sM w := (by fun_prop : Measurable fun w => ‖v - w‖).mul measurable_sM
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) (x₀ := x)
    (F := fun x p => ‖v - p‖ * sM p * u x p) (F' := fun x p => ‖v - p‖ * sM p * u' x p)
    (bound := fun p => ‖v - p‖ * sM p * B₂) univ_mem
    (Eventually.of_forall fun y => (mk.mul (bu.pg y).1).aestronglyMeasurable) (lI_int (bu.pg x) v)
    (mk.mul (bu'.pg x).1).aestronglyMeasurable ?_ ((ker_int v).mul_const B₂) ?_).2
  · refine Eventually.of_forall fun p y _ => ?_
    have h1 := sM_pos p
    have h2 := k₂ y p
    rw [pow_zero, mul_one] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - p‖ * sM p)]
    gcongr
  · exact Eventually.of_forall fun p y _ => (du y p).const_mul _

/-- The product rule for `Γ`. -/
theorem Gam_deriv (x : ℝ) (v : Vec3) : HasDerivAt (fun x => Gam (u x) (w x) v) (Gam (u' x) (w x) v + Gam (u x) (w' x) v) x := by
  have h1 := gp_deriv bu bu' bw bw' du dw x v
  have h2 := ls_deriv bu bu' du x v
  have h3 := ls_deriv bw bw' dw x v
  have h4 := h1.sub (((du x v).mul h3).add ((dw x v).mul h2) |>.div_const 2)
  have e : (fun x => Gam (u x) (w x) v) = fun x => gp (u x) (w x) v - (u x v * ls (w x) v + w x v * ls (u x) v) / 2 := funext fun y => Gam_eq _ _ _
  rw [e]
  refine h4.congr_deriv ?_
  rw [Gam_eq, Gam_eq]
  ring

end Deriv

lemma db_const {φ : Vec3 → ℝ} {B : ℝ} (h : Dc B φ) : Db fun _ => φ := ⟨B, fun _ => h⟩

lemma db_sM : Db fun _ => sM := by
  obtain ⟨K, -, h⟩ := dc_sM
  exact db_const h

lemma db_zero : Db fun _ _ => 0 := ⟨0, fun _ => ⟨measurable_const, fun v => by simp⟩⟩

lemma Gam_zero_left (h : Vec3 → ℝ) (v : Vec3) : Gam (fun _ => 0) h v = 0 := by
  have := Gam_smul_left 0 (fun _ => 0) h v
  simpa using this

lemma Lop_deriv {u u' : ℝ → Vec3 → ℝ} (bu : Db u) (bu' : Db u') (du : ∀ x v, HasDerivAt (fun x => u x v) (u' x v) x) (x : ℝ) (v : Vec3) :
    HasDerivAt (fun x => Lop (u x) v) (Lop (u' x) v) x := by
  have h := (Gam_deriv db_sM db_zero bu bu' (fun x v => hasDerivAt_const x (sM v)) du x v).const_mul 2
  have e : (fun x => Lop (u x) v) = fun x => 2 * Gam sM (u x) v := funext fun y => Lop_eq _ _
  rw [e]
  refine h.congr_deriv ?_
  rw [Gam_zero_left, zero_add, Lop_eq]

/-! ### The bounds in `L²` -/

lemma NN_Gam (n : ℕ) (hn : n ≤ 1) : ∃ C > (0 : ℝ), ∀ (B : ℝ) (u w : ℝ → Vec3 → ℝ), (∀ x, Dc B (u x)) → Pm w →
    NN n (fun x => Gam (u x) (w x)) ≤ ENNReal.ofReal (C * B ^ 2) * NN (n + 2) w := by
  obtain ⟨C, hC, h⟩ := Gam_sq (n + 1) (by omega)
  refine ⟨C, hC, fun B u w hu hw => ?_⟩
  unfold NN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  refine le_trans (le_of_eq ?_) (h B (u x) (w x) (hu x) (hw.slice x))
  refine lintegral_congr fun v => ?_
  have h0 := ang_pos v
  congr 1
  rw [show n + 1 + 1 = n + 2 by ring, pow_add]
  field_simp

lemma NN_Gam_lt {n : ℕ} (hn : n ≤ 1) {u w : ℝ → Vec3 → ℝ} (hu : Db u) (hw : Pm w) (hf : NN (n + 2) w < ⊤) : NN n (fun x => Gam (u x) (w x)) < ⊤ := by
  obtain ⟨C, -, h⟩ := NN_Gam n hn
  obtain ⟨B, hB⟩ := hu
  exact (h B u w hB hw).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

lemma NN_Lop_lt {n : ℕ} (hn : n ≤ 1) {w : ℝ → Vec3 → ℝ} (hw : Pm w) (hf : NN (n + 2) w < ⊤) : NN n (fun x => Lop (w x)) < ⊤ := by
  have e : (fun x => Lop (w x)) = fun x v => 2 * Gam sM (w x) v := by funext x v; exact Lop_eq _ _
  rw [e]
  exact NN_smul_lt 2 (NN_Gam_lt hn db_sM hw hf)

lemma NI_Gam : ∃ C > (0 : ℝ), ∀ (u w : ℝ → Vec3 → ℝ), Pm u → Pm w →
    NI (fun x => Gam (u x) (w x)) ≤ ENNReal.ofReal C * ∫⁻ x, nn 1 (u x) * nn 1 (w x) := by
  obtain ⟨C, hC, h⟩ := Gam_nn
  refine ⟨C, hC, fun u w hu hw => ?_⟩
  unfold NI
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => h (u x) (w x) (hu.slice x) (hw.slice x)

/-- One factor is small. -/
lemma NI_Gam_small : ∃ C > (0 : ℝ), ∀ (A : ℝ) (u w : ℝ → Vec3 → ℝ), Pm u → Pm w → (∀ x, nn 1 (u x) ≤ ENNReal.ofReal (A ^ 2)) →
    NI (fun x => Gam (u x) (w x)) ≤ ENNReal.ofReal (C * A ^ 2) * NN 1 w := by
  obtain ⟨C, hC, h⟩ := NI_Gam
  refine ⟨C, hC, fun A u w hu hw hA => (h u w hu hw).trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  unfold NN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => mul_le_mul_left (hA x) _

/-! ### Scalar products -/

/-- `∫ ⟨v⟩ u w dv`. -/
noncomputable def ip (u w : ℝ → Vec3 → ℝ) (x : ℝ) : ℝ := ∫ v, ang v * (u x v * w x v)

lemma ip_symm (u w : ℝ → Vec3 → ℝ) (x : ℝ) : ip u w x = ip w u x := by
  unfold ip; exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma ip_self {u : ℝ → Vec3 → ℝ} (h : Pm u) (x : ℝ) : ip u u x = (nn 1 (u x)).toReal := by
  rw [nn_real (h.slice x)]
  unfold ip
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma dc_mul_bd {B B' : ℝ} {f g : Vec3 → ℝ} (hf : Dc B f) (hg : Dc B' g) (v : Vec3) : |ang v * (f v * g v)| ≤ B * B' * (ang v ^ 4)⁻¹ := by
  have h0 := ang_pos v
  have h1 := one_le_ang v
  have b := hf.nonneg
  have b' := hg.nonneg
  rw [abs_mul, abs_mul, abs_of_pos h0]
  have h2 : ang v * (ang v ^ 4)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ h1 (by norm_num)
  calc _ ≤ ang v * (B * (ang v ^ 4)⁻¹ * (B' * (ang v ^ 4)⁻¹)) := by gcongr; exacts [hf.bd v, hg.bd v]
    _ = B * B' * (ang v ^ 4)⁻¹ * (ang v * (ang v ^ 4)⁻¹) := by ring
    _ ≤ B * B' * (ang v ^ 4)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

lemma dc_mul_int {B B' : ℝ} {f g : Vec3 → ℝ} (hf : Dc B f) (hg : Dc B' g) : Integrable fun v => ang v * (f v * g v) :=
  ((int_ang_inv (k := 4) le_rfl).const_mul (B * B')).mono' (measurable_ang.mul (hf.meas.mul hg.meas)).aestronglyMeasurable
    (Eventually.of_forall fun v => dc_mul_bd hf hg v)

lemma ip_deriv {u u' w w' : ℝ → Vec3 → ℝ} (bu : Db u) (bu' : Db u') (bw : Db w) (bw' : Db w')
    (du : ∀ x v, HasDerivAt (fun x => u x v) (u' x v) x) (dw : ∀ x v, HasDerivAt (fun x => w x v) (w' x v) x) (x : ℝ) :
    HasDerivAt (ip u w) (ip u' w x + ip u w' x) x := by
  obtain ⟨B₁, k₁⟩ := bu
  obtain ⟨B₂, k₂⟩ := bu'
  obtain ⟨B₃, k₃⟩ := bw
  obtain ⟨B₄, k₄⟩ := bw'
  have m : ∀ {f g : Vec3 → ℝ}, Measurable f → Measurable g → Measurable fun v => ang v * (f v * g v) := fun hf hg => measurable_ang.mul (hf.mul hg)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) (x₀ := x)
    (F := fun x v => ang v * (u x v * w x v)) (F' := fun x v => ang v * (u' x v * w x v) + ang v * (u x v * w' x v))
    (bound := fun v => (B₂ * B₃ + B₁ * B₄) * (ang v ^ 4)⁻¹) univ_mem
    (Eventually.of_forall fun y => (m (k₁ y).meas (k₃ y).meas).aestronglyMeasurable) (dc_mul_int (k₁ x) (k₃ x))
    ((m (k₂ x).meas (k₃ x).meas).add (m (k₁ x).meas (k₄ x).meas)).aestronglyMeasurable ?_ ((int_ang_inv (k := 4) le_rfl).const_mul _) ?_).2
  · unfold ip
    rw [← integral_add (dc_mul_int (k₂ x) (k₃ x)) (dc_mul_int (k₁ x) (k₄ x))]
    exact key
  · refine Eventually.of_forall fun v y _ => ?_
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add (dc_mul_bd (k₂ y) (k₃ y) v) (dc_mul_bd (k₁ y) (k₄ y) v)).trans (le_of_eq ?_))
    ring
  · refine Eventually.of_forall fun v y _ => ?_
    refine (((du y v).mul (dw y v)).const_mul (ang v)).congr_deriv ?_
    ring

lemma nn_db {u : ℝ → Vec3 → ℝ} (h : Db u) {m : ℕ} (hm : m ≤ 4) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x, nn m (u x) ≤ ENNReal.ofReal Q := by
  obtain ⟨I, hI, hdc⟩ := dc_nn
  obtain ⟨B, hB⟩ := h
  exact ⟨I * B ^ 2, by positivity, fun x => hdc m hm B (u x) (hB x)⟩

lemma ip_cs {u w : ℝ → Vec3 → ℝ} (hu : Pm u) (hw : Pm w) (bu : Db u) (bw : Db w) (x : ℝ) :
    ip u w x ^ 2 ≤ (nn 1 (u x)).toReal * (nn 1 (w x)).toReal := by
  obtain ⟨Q, -, hQ⟩ := nn_db bu (m := 1) (by norm_num)
  obtain ⟨Q', -, hQ'⟩ := nn_db bw (m := 1) (by norm_num)
  have h := csW (hu.slice x) (measurable_ang.mul (hw.slice x))
  have e : ni (ang * w x) = nn 1 (w x) := by
    unfold ni
    congr 1
    funext v
    have := (ang_pos v).ne'
    simp only [Pi.mul_apply]
    field_simp
  rw [e] at h
  have ht : nn 1 (u x) * nn 1 (w x) < ⊤ := ENNReal.mul_lt_top ((hQ x).trans_lt ENNReal.ofReal_lt_top) ((hQ' x).trans_lt ENNReal.ofReal_lt_top)
  rw [← ENNReal.toReal_mul]
  have h2 := (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp h
  have e2 : (∫ v, u x v * (ang * w x) v) = ip u w x := by
    unfold ip; exact integral_congr_ae (Eventually.of_forall fun v => by simp only [Pi.mul_apply]; ring)
  rwa [e2] at h2

/-! ### Products of derivatives -/

/-- A smooth function of `x` with its first three derivatives. -/
structure Fam (z : ℕ → ℝ → Vec3 → ℝ) : Prop where
  mz : ∀ j, Pm (z j)
  bz : ∀ j, Db (z j)
  dz : ∀ j x v, HasDerivAt (fun x => z j x v) (z (j + 1) x v) x
  f2 : ∀ j, NN 2 (z j) < ⊤

section Fam

variable {z : ℕ → ℝ → Vec3 → ℝ} (Z : Fam z)

include Z

lemma Fam.f1 (j : ℕ) : NN 1 (z j) < ⊤ := (NN_mono (by norm_num) _).trans_lt (Z.f2 j)

lemma Fam.f0 (j : ℕ) : NN 0 (z j) < ⊤ := (NN_mono (by norm_num) _).trans_lt (Z.f2 j)

lemma Fam.ln {A : ℝ} (hA : 0 < A) (h : ∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) : ∃ Q, Ln A Q (ip (z 0) (z 1)) (fun x => (nn 1 (z 1 x)).toReal)
    (ip (z 0) (z 2)) (ip (z 1) (z 2)) (fun x => (nn 1 (z 2 x)).toReal) (ip (z 1) (z 3)) (fun x => (nn 1 (z 3 x)).toReal) := by
  obtain ⟨Q, hQ0, hQ⟩ := nn_db (Z.bz 1) (m := 1) (by norm_num)
  have d := fun i j x => ip_deriv (Z.bz i) (Z.bz (i + 1)) (Z.bz j) (Z.bz (j + 1)) (Z.dz i) (Z.dz j) x
  have mi : ∀ i j, Measurable (ip (z i) (z j)) := fun i j =>
    (continuous_iff_continuousAt.mpr fun x => (d i j x).continuousAt).measurable
  have hA' : ∀ x, (nn 1 (z 0 x)).toReal ≤ A ^ 2 := fun x => ENNReal.toReal_le_of_le_ofReal (sq_nonneg A) (h x)
  have cs := fun i j x => ip_cs (Z.mz i) (Z.mz j) (Z.bz i) (Z.bz j) x
  have p0 : ∀ i x, 0 ≤ (nn 1 (z i x)).toReal := fun i x => ENNReal.toReal_nonneg
  refine ⟨Q, ⟨hA, fun x => ?_, fun x => ?_, fun x => ?_, mi 0 2, (nn_slice (Z.mz 2) 1).ennreal_toReal, mi 1 3, p0 1, p0 2, p0 3, fun x => ?_, fun x => ?_,
    fun x => cs 1 2 x, fun x => cs 1 3 x, fun x => ENNReal.toReal_le_of_le_ofReal hQ0 (hQ x), (NN_real (Z.mz 1) (Z.f1 1)).1,
    (NN_real (Z.mz 2) (Z.f1 2)).1, (NN_real (Z.mz 3) (Z.f1 3)).1⟩⟩
  · rw [← ip_self (Z.mz 1)]; exact d 0 1 x
  · have e : (fun x => (nn 1 (z 1 x)).toReal) = ip (z 1) (z 1) := funext fun x => (ip_self (Z.mz 1) x).symm
    rw [e]
    refine (d 1 1 x).congr_deriv ?_
    rw [ip_symm (z (1 + 1)) (z 1)]; ring
  · rw [← ip_self (Z.mz 2)]; exact d 1 2 x
  · exact (cs 0 1 x).trans (mul_le_mul_of_nonneg_right (hA' x) (p0 1 x))
  · exact (cs 0 2 x).trans (mul_le_mul_of_nonneg_right (hA' x) (p0 2 x))

lemma Fam.gn_a {A : ℝ} (hA : 0 < A) (h : ∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) :
    ∫⁻ x, nn 1 (z 1 x) * nn 1 (z 1 x) ≤ ENNReal.ofReal (9 * A ^ 2) * NN 1 (z 2) := by
  obtain ⟨Q, L⟩ := Z.ln hA h
  obtain ⟨Q', -, hQ'⟩ := nn_db (Z.bz 1) (m := 1) (by norm_num)
  have e : ∀ x, nn 1 (z 1 x) * nn 1 (z 1 x) = ENNReal.ofReal ((nn 1 (z 1 x)).toReal ^ 2) := fun x => by
    rw [pow_two, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((hQ' x).trans_lt ENNReal.ofReal_lt_top).ne]
  rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal L.i2 (Eventually.of_forall fun x => sq_nonneg _),
    ← ENNReal.ofReal_toReal (Z.f1 2).ne, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := L.gn2
  rwa [(NN_real (Z.mz 2) (Z.f1 2)).2] at this

lemma Fam.gn_b {A : ℝ} (hA : 0 < A) (h : ∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) :
    ∫⁻ x, nn 1 (z 1 x) * nn 1 (z 2 x) ≤ ENNReal.ofReal (25 * A ^ 2) * NN 1 (z 3) := by
  obtain ⟨Q, L⟩ := Z.ln hA h
  obtain ⟨Q', -, hQ'⟩ := nn_db (Z.bz 1) (m := 1) (by norm_num)
  obtain ⟨Q'', -, hQ''⟩ := nn_db (Z.bz 2) (m := 1) (by norm_num)
  have e : ∀ x, nn 1 (z 1 x) * nn 1 (z 2 x) = ENNReal.ofReal ((nn 1 (z 1 x)).toReal * (nn 1 (z 2 x)).toReal) := fun x => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((hQ' x).trans_lt ENNReal.ofReal_lt_top).ne,
      ENNReal.ofReal_toReal ((hQ'' x).trans_lt ENNReal.ofReal_lt_top).ne]
  rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal L.iqk (Eventually.of_forall fun x => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_toReal (Z.f1 3).ne, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := L.gn3
  rwa [(NN_real (Z.mz 3) (Z.f1 3)).2] at this

end Fam

/-- The derivatives in `x` of `Γ(g, g)` up to the order three. -/
noncomputable def Nf (z : ℕ → ℝ → Vec3 → ℝ) : ℕ → ℝ → Vec3 → ℝ
  | 0 => fun x v => Gam (z 0 x) (z 0 x) v
  | 1 => fun x v => 2 * Gam (z 0 x) (z 1 x) v
  | 2 => fun x v => 2 * Gam (z 0 x) (z 2 x) v + 2 * Gam (z 1 x) (z 1 x) v
  | 3 => fun x v => 2 * Gam (z 0 x) (z 3 x) v + 6 * Gam (z 1 x) (z 2 x) v
  | _ => fun _ _ => 0

section Fam2

variable {z : ℕ → ℝ → Vec3 → ℝ} (Z : Fam z)

include Z

lemma Fam.dN (j : ℕ) (hj : j ≤ 2) (x : ℝ) (v : Vec3) : HasDerivAt (fun x => Nf z j x v) (Nf z (j + 1) x v) x := by
  have d := fun i j => Gam_deriv (Z.bz i) (Z.bz (i + 1)) (Z.bz j) (Z.bz (j + 1)) (Z.dz i) (Z.dz j) x v
  interval_cases j
  · refine (d 0 0).congr_deriv ?_
    change Gam (z 1 x) (z 0 x) v + Gam (z 0 x) (z 1 x) v = 2 * Gam (z 0 x) (z 1 x) v
    rw [Gam_symm (z 0 x) (z 1 x)]; ring
  · refine ((d 0 1).const_mul 2).congr_deriv ?_
    change 2 * (Gam (z 1 x) (z 1 x) v + Gam (z 0 x) (z 2 x) v) = 2 * Gam (z 0 x) (z 2 x) v + 2 * Gam (z 1 x) (z 1 x) v
    ring
  · refine (((d 0 2).const_mul 2).add ((d 1 1).const_mul 2)).congr_deriv ?_
    change 2 * (Gam (z 1 x) (z 2 x) v + Gam (z 0 x) (z 3 x) v) + 2 * (Gam (z 2 x) (z 1 x) v + Gam (z 1 x) (z 2 x) v) =
      2 * Gam (z 0 x) (z 3 x) v + 6 * Gam (z 1 x) (z 2 x) v
    rw [Gam_symm (z 1 x) (z 2 x)]; ring

lemma Fam.mN (j : ℕ) : Pm (Nf z j) := by
  have g := fun i j => pm_Gam (Z.mz i) (Z.mz j)
  match j with
  | 0 => exact g 0 0
  | 1 => exact (g 0 1).smul 2
  | 2 => exact ((g 0 2).smul 2).add ((g 1 1).smul 2)
  | 3 => exact ((g 0 3).smul 2).add ((g 1 2).smul 6)
  | (n + 4) => exact measurable_const

lemma Fam.gN (j : ℕ) (x : ℝ) : Pg 1 (Nf z j x) := by
  have g := fun i j => pg_Gam ((Z.bz i).pg x) ((Z.bz j).pg x)
  match j with
  | 0 => exact g 0 0
  | 1 => exact (g 0 1).smul 2
  | 2 => exact ((g 0 2).smul 2).add ((g 1 1).smul 2)
  | 3 => exact ((g 0 3).smul 2).add ((g 1 2).smul 6)
  | (n + 4) => exact (Pg.const 0).up (by norm_num)

lemma Fam.oN (j : ℕ) (x : ℝ) (i : Fin 9) (hi : i ≤ 4) : mg (Nf z j x) i = 0 := by
  have g := fun i j => pg_Gam ((Z.bz i).pg x) ((Z.bz j).pg x)
  have o := fun a b => mg_Gam ((Z.bz a).pg x) ((Z.bz b).pg x) i hi
  match j with
  | 0 => exact o 0 0
  | 1 => change mg (fun v => 2 * Gam (z 0 x) (z 1 x) v) i = 0; rw [mg_smul, o, mul_zero]
  | 2 =>
    change mg (fun v => 2 * Gam (z 0 x) (z 2 x) v + 2 * Gam (z 1 x) (z 1 x) v) i = 0
    rw [mg_add ((g 0 2).smul 2) ((g 1 1).smul 2), mg_smul, mg_smul, o, o]; ring
  | 3 =>
    change mg (fun v => 2 * Gam (z 0 x) (z 3 x) v + 6 * Gam (z 1 x) (z 2 x) v) i = 0
    rw [mg_add ((g 0 3).smul 2) ((g 1 2).smul 6), mg_smul, mg_smul, o, o]; ring
  | (n + 4) => change mg (fun _ => 0) i = 0; unfold mg; simp

lemma Fam.fN (j : ℕ) {n : ℕ} (hn : n ≤ 1) (f : ∀ i ≤ j, NN (n + 2) (z i) < ⊤) : NN n (Nf z j) < ⊤ := by
  have g := fun i j (h : NN (n + 2) (z j) < ⊤) => NN_Gam_lt hn (Z.bz i) (Z.mz j) h
  have m := fun i j => pm_Gam (Z.mz i) (Z.mz j)
  match j with
  | 0 => exact g 0 0 (f 0 le_rfl)
  | 1 => exact NN_smul_lt 2 (g 0 1 (f 1 le_rfl))
  | 2 => exact NN_add_lt ((m 0 2).smul 2) ((m 1 1).smul 2) (NN_smul_lt 2 (g 0 2 (f 2 le_rfl))) (NN_smul_lt 2 (g 1 1 (f 1 (by norm_num))))
  | 3 => exact NN_add_lt ((m 0 3).smul 2) ((m 1 2).smul 6) (NN_smul_lt 2 (g 0 3 (f 3 le_rfl))) (NN_smul_lt 6 (g 1 2 (f 2 (by norm_num))))
  | (n + 4) => change NN _ (fun _ _ => 0) < ⊤; unfold NN nn; simp

end Fam2

/-- **Products of derivatives.** -/
theorem NI_Nf : ∃ C > (0 : ℝ), ∀ (z : ℕ → ℝ → Vec3 → ℝ), Fam z → ∀ A > (0 : ℝ), (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) →
    ∀ j, 1 ≤ j → j ≤ 3 → NI (Nf z j) ≤ ENNReal.ofReal (C * A ^ 2) * NN 1 (z j) := by
  obtain ⟨C, hC, h⟩ := NI_Gam_small
  obtain ⟨D, hD, h'⟩ := NI_Gam
  refine ⟨8 * C + 1800 * D, by positivity, fun z Z A hA hz j h1 h3 => ?_⟩
  have m := fun i j => pm_Gam (Z.mz i) (Z.mz j)
  have s := fun j => h A (z 0) (z j) (Z.mz 0) (Z.mz j) hz
  have t1 := (h' (z 1) (z 1) (Z.mz 1) (Z.mz 1)).trans (mul_le_mul_right (Z.gn_a hA hz) _)
  have t2 := (h' (z 1) (z 2) (Z.mz 1) (Z.mz 2)).trans (mul_le_mul_right (Z.gn_b hA hz) _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le] at t1 t2
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  interval_cases j
  · change NI (fun x v => 2 * Gam (z 0 x) (z 1 x) v) ≤ _
    rw [NI_smul]
    refine (mul_le_mul_right (s 1) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ D * A ^ 2 := by positivity
    have : 0 ≤ C * A ^ 2 := by positivity
    linarith
  · refine (NI_add ((m 0 2).smul 2) ((m 1 1).smul 2)).trans ?_
    rw [NI_smul, NI_smul]
    refine (add_le_add (mul_le_mul_right (mul_le_mul_right (s 2) _) _) (mul_le_mul_right (mul_le_mul_right t1 _) _)).trans ?_
    rw [two, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ D * A ^ 2 := by positivity
    linarith
  · refine (NI_add ((m 0 3).smul 2) ((m 1 2).smul 6)).trans ?_
    rw [NI_smul, NI_smul]
    refine (add_le_add (mul_le_mul_right (mul_le_mul_right (s 3) _) _) (mul_le_mul_right (mul_le_mul_right t2 _) _)).trans ?_
    rw [two, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ D * A ^ 2 := by positivity
    linarith

end DiffusionWaves.FB.EN
