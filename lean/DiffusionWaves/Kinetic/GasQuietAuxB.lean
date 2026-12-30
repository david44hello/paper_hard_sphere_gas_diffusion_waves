-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxQ

public import DiffusionWaves.Kinetic.GasQuietAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# Means in `(t, x)` of functions of `(t, x, v)`

Smoothness, bounds, and the exchange of these means with integrals over the velocity, with the projection and with `𝓛`.
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux FB

open scoped ENNReal Topology

/-- The mean in `(t, x)` of a function of `(t, x, v)`. -/
noncomputable def MV (α β : ℝ → ℝ) (F : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) (v : Vec3) : ℝ := Mol α β (fun r q => F r q v) t x

/-- `F` is jointly measurable and bounded by the weight `ω`. -/
structure Bw (ω : Vec3 → ℝ) (F : ℝ → ℝ → Vec3 → ℝ) : Prop where
  jm : Jm F
  bd : ∀ t x v, |F t x v| ≤ ω v

variable {α β : ℝ → ℝ} {ω : Vec3 → ℝ} {F : ℝ → ℝ → Vec3 → ℝ}

lemma Bw.nonneg (h : Bw ω F) (v : Vec3) : 0 ≤ ω v := (abs_nonneg _).trans (h.bd 0 0 v)

lemma jm_fix (h : Jm F) (v : Vec3) : Measurable (Function.uncurry fun r q => F r q v) :=
  h.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, ((p.2, v) : Phase)))

lemma Bw.av (h : Bw ω F) (v : Vec3) : Av (ω v) fun r q => F r q v := ⟨jm_fix h.jm v, Eventually.of_forall fun p => h.bd p.1 p.2 v⟩

lemma mol_const (c : ℝ) (Q : ℝ → ℝ → ℝ) (t x : ℝ) : Mol α β (fun r q => c * Q r q) t x = c * Mol α β Q t x := by
  unfold Mol
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)

lemma mv_sup (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ (ω : Vec3 → ℝ) (F : ℝ → ℝ → Vec3 → ℝ), Bw ω F → ∀ t x v, |MV α β F t x v| ≤ A * ω v := by
  obtain ⟨A, hA, h⟩ := mol_sup hα hβ
  exact ⟨A, hA, fun ω F hF t x v => h (ω v) (ω v) _ t (hF.av v) (hF.nonneg v) (fun r _ => Eventually.of_forall fun q => hF.bd r q v) x⟩

lemma mv_jm (hα : Ts α) (hβ : Ts β) (h : Jm F) : Jm (MV α β F) := by
  have ma := hα.smooth.continuous.measurable
  have mb := hβ.smooth.continuous.measurable
  have h1 : Measurable fun q : ((ℝ × Phase) × ℝ) × ℝ => α q.1.2 * β q.2 * F (q.1.1.1 - q.1.2) (q.1.1.2.1 - q.2) q.1.1.2.2 := by
    have h2 : Measurable fun q : ((ℝ × Phase) × ℝ) × ℝ => (q.1.1.1 - q.1.2, ((q.1.1.2.1 - q.2, q.1.1.2.2) : Phase)) := by fun_prop
    exact ((ma.comp (by fun_prop)).mul (mb.comp measurable_snd)).mul (h.comp h2)
  exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

/-- The exchange of a mean with an integral over a parameter. -/
lemma mv_int {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] (hα : Ts α) (hβ : Ts β) (h : Bw ω F) {J : Y → ℝ} {π : Y → Vec3}
    (hJ : Measurable J) (hπ : Measurable π) (hω : Measurable ω) (hi : Integrable (fun y => |J y| * ω (π y)) μ) (t x : ℝ) :
    ∫ y, J y * MV α β F t x (π y) ∂μ = Mol α β (fun r q => ∫ y, J y * F r q (π y) ∂μ) t x := by
  obtain ⟨A, hA, hk⟩ := ker_box hα hβ
  have mF : Measurable fun z : (ℝ × ℝ) × Y => F z.1.1 z.1.2 (π z.2) :=
    h.jm.comp (by fun_prop : Measurable fun z : (ℝ × ℝ) × Y => (z.1.1, ((z.1.2, π z.2) : Phase)))
  have avI : Av (∫ y, |J y| * ω (π y) ∂μ) (fun r q => ∫ y, J y * F r q (π y) ∂μ) := by
    refine ⟨?_, Eventually.of_forall fun p => ?_⟩
    · have : Measurable fun z : (ℝ × ℝ) × Y => J z.2 * F z.1.1 z.1.2 (π z.2) := (hJ.comp measurable_snd).mul mF
      exact this.stronglyMeasurable.integral_prod_right'.measurable
    · rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h.bd _ _ _) (abs_nonneg _)
  have e1 : ∀ y, J y * MV α β F t x (π y) = ∫ p : ℝ × ℝ, J y * (α (t - p.1) * β (x - p.2) * F p.1 p.2 (π y)) := fun y => by
    unfold MV
    rw [mol_prod hα hβ (h.av (π y)), integral_const_mul]
  have mk := ker_meas hα hβ t x
  have iI : Integrable (Function.uncurry fun (y : Y) (p : ℝ × ℝ) => J y * (α (t - p.1) * β (x - p.2) * F p.1 p.2 (π y))) (μ.prod volume) := by
    refine (hi.mul_prod (box_int A t x)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((hJ.comp measurable_fst).mul ((mk.comp measurable_snd).mul (mF.comp measurable_swap))).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hk t x z.2
      have h2 := h.bd z.2.1 z.2.2 (π z.1)
      have h3 := h.nonneg (π z.1)
      calc _ ≤ |J z.1| * ((Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun _ => A) z.2 * ω (π z.1)) := by
            gcongr
            exact (abs_nonneg _).trans h1
        _ = _ := by ring
  simp only [e1]
  rw [integral_integral_swap iI, mol_prod hα hβ avI]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

/-- The square of a mean. -/
lemma mv_nn (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ (ω : Vec3 → ℝ) (F : ℝ → ℝ → Vec3 → ℝ), Bw ω F → ∀ (m : ℕ) (t x : ℝ),
    nn m (MV α β F t x) ≤ ENNReal.ofReal A * bx (fun r q => nn m (F r q)) t x := by
  obtain ⟨A, hA, hs⟩ := mol_sq hα hβ
  refine ⟨A, hA, fun ω F h m t x => ?_⟩
  have mF : Measurable fun z : Vec3 × (ℝ × ℝ) => ENNReal.ofReal (ang z.1 ^ m * F z.2.1 z.2.2 z.1 ^ 2) := by
    have h1 : Measurable fun z : Vec3 × (ℝ × ℝ) => F z.2.1 z.2.2 z.1 :=
      h.jm.comp (by fun_prop : Measurable fun z : Vec3 × (ℝ × ℝ) => (z.2.1, ((z.2.2, z.1) : Phase)))
    exact (((FB.measurable_ang.comp measurable_fst).pow_const m).mul (h1.pow_const 2)).ennreal_ofReal
  have h1 : ∀ v, ENNReal.ofReal (ang v ^ m * MV α β F t x v ^ 2) ≤ ENNReal.ofReal A *
      ∫⁻ p in Icc (t - 1) t ×ˢ Icc (x - 1) x, ENNReal.ofReal (ang v ^ m * F p.1 p.2 v ^ 2) := by
    intro v
    have hv := (pow_pos (ang_pos v) m).le
    have h2 := hs (ω v) _ (h.av v) t x
    rw [bx_eq (P := fun r q => ENNReal.ofReal (F r q v ^ 2)) ((jm_fix h.jm v).pow_const 2).ennreal_ofReal] at h2
    simp only [ENNReal.ofReal_mul hv]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (ang v ^ m) * (ENNReal.ofReal A * _) := mul_le_mul_right h2 _
      _ = _ := by ring
  have mn : Measurable (Function.uncurry fun r q => nn m (F r q)) := jm_nn h.jm m
  unfold nn at mn ⊢
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, bx_eq mn, lintegral_lintegral_swap mF.aemeasurable]

lemma mv_ni (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ (ω : Vec3 → ℝ) (F : ℝ → ℝ → Vec3 → ℝ), Bw ω F → ∀ (t x : ℝ),
    ni (MV α β F t x) ≤ ENNReal.ofReal A * bx (fun r q => ni (F r q)) t x := by
  obtain ⟨A, hA, hs⟩ := mv_nn hα hβ
  refine ⟨A, hA, fun ω F h t x => ?_⟩
  have h' : Bw (fun v => (ang v)⁻¹ * ω v) (fun r q v => (ang v)⁻¹ * F r q v) := by
    refine ⟨((FB.measurable_ang.inv).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).mul h.jm, fun t x v => ?_⟩
    have := inv_pos.mpr (ang_pos v)
    rw [abs_mul, abs_of_pos this]
    exact mul_le_mul_of_nonneg_left (h.bd t x v) this.le
  have := hs _ _ h' 1 t x
  have e : MV α β (fun r q v => (ang v)⁻¹ * F r q v) t x = fun v => MV α β F t x v / ang v := by
    funext v
    unfold MV
    rw [mol_const, div_eq_inv_mul]
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  simp only [ni, div_eq_inv_mul]

/-! ### Derivatives -/

lemma mv_dt (hα : Ts α) (hβ : Ts β) (h : Bw ω F) (t x : ℝ) (v : Vec3) :
    HasDerivAt (fun s => MV α β F s x v) (MV (deriv α) β F t x v) t := mol_hasDt hα hβ (h.av v) t x

lemma mv_dx (hα : Ts α) (hβ : Ts β) (h : Bw ω F) (t x : ℝ) (v : Vec3) :
    HasDerivAt (fun y => MV α β F t y v) (MV α (deriv β) F t x v) x := by
  have h1 := mol_hasDt hβ hα (h.av v).swap x t
  have e : (fun y => MV α β F t y v) = fun y => Mol β α (fun x t => F t x v) y t := funext fun y => mol_swap hα hβ (h.av v) t y
  have e2 : MV α (deriv β) F t x v = Mol (deriv β) α (fun x t => F t x v) x t := mol_swap hα hβ.deriv (h.av v) t x
  rw [e, e2]
  exact h1

/-! ### Weights of polynomial growth -/

lemma jm_bw_dc {B : ℝ} (hj : Jm F) (hd : ∀ t x, Dc B (F t x)) : Bw (fun v => B * (ang v ^ 4)⁻¹) F := ⟨hj, fun t x v => (hd t x).bd v⟩

lemma jm_bw_pg {K : ℝ} {k : ℕ} (hj : Jm F) (hd : ∀ t x v, |F t x v| ≤ K * ang v ^ k) : Bw (fun v => K * ang v ^ k) F := ⟨hj, hd⟩

lemma mw_dc (B : ℝ) : Measurable fun v : Vec3 => B * (ang v ^ 4)⁻¹ := ((FB.measurable_ang.pow_const 4).inv).const_mul B

lemma mw_pg (K : ℝ) (k : ℕ) : Measurable fun v : Vec3 => K * ang v ^ k := (FB.measurable_ang.pow_const k).const_mul K

lemma mv_dc (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ (B : ℝ) (F : ℝ → ℝ → Vec3 → ℝ), Jm F → (∀ t x, Dc B (F t x)) → ∀ t x, Dc (A * B) (MV α β F t x) := by
  obtain ⟨A, hA, h⟩ := mv_sup hα hβ
  exact ⟨A, hA, fun B F hj hd t x => ⟨(mv_jm hα hβ hj).slice t x, fun v => by
    rw [mul_assoc]; exact h _ F (jm_bw_dc hj hd) t x v⟩⟩

lemma mv_pg (hα : Ts α) (hβ : Ts β) {K : ℝ} {k : ℕ} (hj : Jm F) (hd : ∀ t x v, |F t x v| ≤ K * ang v ^ k) : ∃ K', ∀ t x v, |MV α β F t x v| ≤ K' * ang v ^ k := by
  obtain ⟨A, hA, h⟩ := mv_sup hα hβ
  exact ⟨A * K, fun t x v => by rw [mul_assoc]; exact h _ F (jm_bw_pg hj hd) t x v⟩

lemma pg_abs {k : ℕ} {f : Vec3 → ℝ} (h : Pg k f) : Pg k fun v => |f v| := by
  obtain ⟨hm, K, hK⟩ := h
  exact ⟨continuous_abs.measurable.comp hm, K, fun v => by rw [abs_abs]; exact hK v⟩

lemma pg_ang (k : ℕ) : Pg k fun v => ang v ^ k := ⟨FB.measurable_ang.pow_const k, 1, fun v => by rw [one_mul, abs_of_pos (pow_pos (ang_pos v) k)]⟩

/-- The exchange of a mean with a moment. -/
lemma mv_mom (hα : Ts α) (hβ : Ts β) {K : ℝ} {k l : ℕ} (hj : Jm F) (hd : ∀ t x v, |F t x v| ≤ K * ang v ^ k) {ψ : Vec3 → ℝ} (hψ : Pg l ψ) (t x : ℝ) :
    ∫ v, sM v * (ψ v * MV α β F t x v) = Mol α β (fun r q => ∫ v, sM v * (ψ v * F r q v)) t x := by
  have h := mv_int (μ := (volume : Measure Vec3)) hα hβ (jm_bw_pg hj hd) (J := fun v => sM v * ψ v) (π := id) (measurable_sM.mul hψ.1) measurable_id
    (mw_pg K k) (by
      have h1 := ((pg_abs hψ).mul ((pg_ang k).smul K)).int
      refine h1.congr (Eventually.of_forall fun v => ?_)
      simp only [id, abs_mul, abs_of_pos (sM_pos v)]
      ring) t x
  simpa only [id, mul_assoc] using h

/-- The exchange of a mean with the moments. -/
lemma mv_mg (hα : Ts α) (hβ : Ts β) {K : ℝ} {k : ℕ} (hj : Jm F) (hd : ∀ t x v, |F t x v| ≤ K * ang v ^ k) (j : Fin 9) (t x : ℝ) :
    mg (MV α β F t x) j = Mol α β (fun r q => mg (F r q) j) t x := mv_mom hα hβ hj hd (pg_phi j) t x

lemma mg_av {K : ℝ} {k : ℕ} (hj : Jm F) (hd : ∀ t x v, |F t x v| ≤ K * ang v ^ k) {l : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg l ψ) :
    ∃ C, 0 ≤ C ∧ Av C (fun r q => ∫ v, sM v * (ψ v * F r q v)) := by
  have hi := ((pg_abs hψ).mul ((pg_ang k).smul K)).int
  refine ⟨|∫ v, sM v * (|ψ v| * (K * ang v ^ k))|, abs_nonneg _, ?_, Eventually.of_forall fun p => ?_⟩
  · have := jm_mg hj (ψ := fun v => sM v * ψ v) (measurable_sM.mul hψ.1)
    simpa only [mul_assoc] using this
  · refine le_trans ?_ (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun v => ?_)
    have := sM_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos this]
    gcongr
    exact hd _ _ _

/-- The kernel of the projection. -/
noncomputable def kP (v w : Vec3) : ℝ := sM v * LinInv.inv (5 / 2 - 1 / 2 * ‖v‖ ^ 2) ![v 0, v 1, v 2] (1 / 6 * ‖v‖ ^ 2 - 1 / 2) w

lemma Proj_ker {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Proj h v = ∫ w, sM w * (kP v w * h w) := by
  have p : ∀ (j : Fin 9) (c : ℝ), Pg (3 + k) fun w => c * (phi j w * h w) := fun j c => ((pg_phi j).mul H).smul c
  set c0 := sM v * (5 / 2 - 1 / 2 * ‖v‖ ^ 2)
  set c4 := sM v * (1 / 6 * ‖v‖ ^ 2 - 1 / 2)
  have h0 := p 0 c0
  have h1 := p 1 (sM v * v 0)
  have h2 := p 2 (sM v * v 1)
  have h3 := p 3 (sM v * v 2)
  have h4 := p 4 c4
  have z : ∀ (j : Fin 9) (c : ℝ), ∫ w, sM w * (c * (phi j w * h w)) = c * mg h j := fun j c => by
    unfold mg
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  have e : ∫ w, sM w * (kP v w * h w) = ∫ w, sM w * ((c0 * (phi 0 w * h w) + (sM v * v 0 * (phi 1 w * h w) + (sM v * v 1 * (phi 2 w * h w) +
      sM v * v 2 * (phi 3 w * h w)))) + c4 * (phi 4 w * h w)) := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [kP, (phi_vals w).1, (phi_vals w).2.1, (phi_vals w).2.2.1, (phi_vals w).2.2.2.1, (phi_vals w).2.2.2.2.1]
    simp only [LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c0, c4]
    ring
  rw [e, pg_add_int (h0.add (h1.add (h2.add h3))) h4, pg_add_int h0 (h1.add (h2.add h3)), pg_add_int h1 (h2.add h3), pg_add_int h2 h3,
    z, z, z, z, z, Proj_eq H]
  simp only [LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c0, c4, pd]
  ring

lemma mv_Proj (hα : Ts α) (hβ : Ts β) {K : ℝ} {k : ℕ} (hj : Jm F) (hd : ∀ t x v, |F t x v| ≤ K * ang v ^ k) (t x : ℝ) (v : Vec3) :
    Proj (MV α β F t x) v = MV α β (fun r q => Proj (F r q)) t x v := by
  obtain ⟨K', hK'⟩ := mv_pg hα hβ hj hd
  have pk : Pg 2 (kP v) := (pg_inv _ _ _).smul (sM v)
  rw [Proj_ker ⟨(mv_jm hα hβ hj).slice t x, K', hK' t x⟩, mv_mom hα hβ hj hd pk]
  unfold MV
  congr 1
  funext r q
  exact (Proj_ker ⟨hj.slice r q, K, hd r q⟩ v).symm

lemma mv_Pp (hα : Ts α) (hβ : Ts β) {B : ℝ} (hj : Jm F) (hd : ∀ t x, Dc B (F t x)) (t x : ℝ) (v : Vec3) :
    MV α β (fun r q => Pp (F r q)) t x v = Pp (MV α β F t x) v := by
  have hd0 : ∀ t x v, |F t x v| ≤ B * ang v ^ 0 := fun t x v => by rw [pow_zero, mul_one]; exact (hd t x).le v
  obtain ⟨C, -, hP⟩ := dc_Pp
  have m1 : Jm fun r q => Proj (F r q) := jm_Proj hj
  have a1 := (jm_bw_dc hj hd).av v
  have aP : Av (C * B * (ang v ^ 4)⁻¹) fun r q => Pp (F r q) v :=
    (jm_bw_dc (F := fun r q => Pp (F r q)) (hj.sub m1) fun t x => hP B _ (hd t x)).av v
  have a2 : Av (B * (ang v ^ 4)⁻¹ + C * B * (ang v ^ 4)⁻¹) fun r q => Proj (F r q) v := by
    refine ⟨jm_fix m1 v, ?_⟩
    filter_upwards [a1.bd, aP.bd] with p h1 h2
    have e : Proj (F p.1 p.2) v = F p.1 p.2 v - Pp (F p.1 p.2) v := by unfold Pp; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  unfold Pp
  rw [mv_Proj hα hβ hj hd0]
  unfold MV
  have := mol_lin hα hβ aP a1 a2 1 (-1) (Eventually.of_forall fun p => by simp only [Pp]; ring) t x
  unfold Pp at this
  rw [this]
  ring

/-- The exchange of a mean with `𝓛`. -/
lemma mv_Lop (hα : Ts α) (hβ : Ts β) {B : ℝ} (hj : Jm F) (hd : ∀ t x, Dc B (F t x)) (t x : ℝ) (v : Vec3) :
    Lop (MV α β F t x) v = MV α β (fun r q => Lop (F r q)) t x v := by
  obtain ⟨Ks, hKs, hs⟩ := dc_sM
  obtain ⟨A, hA, hdA⟩ := mv_dc hα hβ
  have hB : 0 ≤ B := (hd 0 0).nonneg
  have hd0 : ∀ t x v, |F t x v| ≤ B * ang v ^ 0 := fun t x v => by rw [pow_zero, mul_one]; exact (hd t x).le v
  have H := hdA B F hj hd t x
  have dist : Pg 1 fun w => ‖v - w‖ := ⟨by fun_prop, 2 * ang v, fun w => by
    rw [abs_of_nonneg (norm_nonneg _), pow_one]; exact dist_le v w⟩
  -- the gain part
  have g1 : gp sM (MV α β F t x) v = Mol α β (fun r q => gp sM (F r q) v) t x := by
    rw [gp_prod hs H]
    have e : ∀ r q, gp sM (F r q) v = ∫ p : Vec3 × Sphere2, (‖v - p.1‖ * sM p.1 * sM (vPost v p.1 p.2.1)) * F r q (wPost v p.1 p.2.1) ∂(volume.prod sphereProb) := by
      intro r q
      rw [gp_prod hs (hd r q)]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    simp only [e]
    have mJ : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖ * sM p.1 * sM (vPost v p.1 p.2.1) :=
      ((by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul (measurable_sM.comp measurable_fst)).mul (measurable_sM.comp (meas_vP v))
    have i0 := gpI_int hs (A := Ks) (B := 1) (h₂ := fun w => (ang w ^ 4)⁻¹) ⟨(FB.measurable_ang.pow_const 4).inv, fun w => by
      rw [one_mul, abs_of_pos (inv_pos.mpr (pow_pos (ang_pos w) 4))]⟩ v
    have := mv_int (μ := (volume : Measure Vec3).prod sphereProb) hα hβ (jm_bw_dc hj hd) mJ (meas_wP v) (mw_dc B) (by
      refine (i0.const_mul B).congr (Eventually.of_forall fun p => ?_)
      have h1 := sM_pos p.1
      have h2 := sM_pos (vPost v p.1 p.2.1)
      simp only
      rw [abs_of_nonneg (by positivity)]
      ring) t x
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  have l1 : ls (MV α β F t x) v = Mol α β (fun r q => ls (F r q) v) t x := by
    have := mv_mom hα hβ hj hd0 dist t x
    unfold ls
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) (this.trans ?_)
    · simp only; ring
    · congr 1
      funext r q
      exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  -- the three functions that are averaged
  have hv4 := inv_pos.mpr (pow_pos (ang_pos v) 4)
  have hsM : Jm fun _ _ => sM := measurable_sM.comp (by fun_prop)
  have mG : Measurable (Function.uncurry fun r q => gp sM (F r q) v) := by
    have h1 : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Sphere2 => ‖v - q.1.2‖ * sM q.1.2 *
        (sM (vPost v q.1.2 q.2.1) * F q.1.1.1 q.1.1.2 (wPost v q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Sphere2 => ‖v - q.1.2‖) := by fun_prop
      have hb : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Sphere2 => vPost v q.1.2 q.2.1) := by unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Sphere2 => (q.1.1.1, ((q.1.1.2, wPost v q.1.2 q.2.1) : Phase))) := by
        unfold wPost; fun_prop
      exact (ha.mul (measurable_sM.comp (by fun_prop))).mul ((measurable_sM.comp hb).mul (hj.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have bG : ∃ K, ∀ r q, |gp sM (F r q) v| ≤ K := by
    obtain ⟨C, hC, hL⟩ := lop_le
    obtain ⟨C', hC', hl⟩ := ls_dc
    refine ⟨(C * B * ang v + (sM v * (C' * B * ang v) + B * (C' * Ks * ang v))) / 2, fun r q => ?_⟩
    have e : gp sM (F r q) v = (Lop (F r q) v + (sM v * ls (F r q) v + F r q v * ls sM v)) / 2 := by
      rw [Lop_eq, Gam_eq]; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := hL B _ (hd r q) v
    have h2 := hl B _ (hd r q) v
    have h3 := hl Ks _ hs v
    have h4 := (hd r q).le v
    have h5 := sM_pos v
    gcongr
    refine (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul, abs_of_pos h5]; gcongr
    · rw [abs_mul]; gcongr
  obtain ⟨KG, hKG⟩ := bG
  have aG : Av KG fun r q => gp sM (F r q) v := ⟨mG, Eventually.of_forall fun p => hKG p.1 p.2⟩
  obtain ⟨Kl, -, al⟩ := mg_av hj hd0 dist
  have al' : Av Kl fun r q => ls (F r q) v := by
    have e : (fun r q => ls (F r q) v) = fun r q => ∫ w, sM w * (‖v - w‖ * F r q w) := by
      funext r q
      exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
    rw [e]; exact al
  have aF := (jm_bw_dc hj hd).av v
  have a2 : Av (|sM v| * Kl + |ls sM v| * (B * (ang v ^ 4)⁻¹)) fun r q => sM v * ls (F r q) v + ls sM v * F r q v := by
    refine ⟨(al'.meas.const_mul _).add (aF.meas.const_mul _), ?_⟩
    filter_upwards [al'.bd, aF.bd] with p h1 h2
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; gcongr
    · rw [abs_mul]; gcongr
  have aL : Av (2 * KG + (|sM v| * Kl + |ls sM v| * (B * (ang v ^ 4)⁻¹))) fun r q => Lop (F r q) v := by
    have e : ∀ r q, Lop (F r q) v = 2 * gp sM (F r q) v - (sM v * ls (F r q) v + ls sM v * F r q v) := fun r q => by
      rw [Lop_eq, Gam_eq]; ring
    refine ⟨?_, ?_⟩
    · simp only [e]
      exact (aG.meas.const_mul 2).sub a2.meas
    · filter_upwards [aG.bd, a2.bd] with p h1 h2
      rw [e]
      refine (abs_sub _ _).trans (add_le_add ?_ h2)
      rw [abs_mul, abs_two]
      linarith
  unfold MV at *
  rw [mol_lin hα hβ aL aG a2 2 (-1) (Eventually.of_forall fun p => by rw [Lop_eq, Gam_eq]; ring),
    mol_lin hα hβ a2 al' aF (sM v) (ls sM v) (Eventually.of_forall fun p => rfl), ← g1, ← l1, Lop_eq, Gam_eq]
  ring

end DiffusionWaves.GQ
