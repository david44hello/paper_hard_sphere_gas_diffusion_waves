-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxI

public import DiffusionWaves.Kinetic.EnergyAuxJ

import Mathlib.Tactic

@[expose] public section

/-!
# The functions of a splitting

The derivatives of the smooth part and of the source, cut off outside of `[a, T]`, their norms, and the derivatives in the time.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The derivatives in `x` at the time `r`. -/
noncomputable def zg (a T : ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) (j : ℕ) : ℝ → Vec3 → ℝ := Dg a T g j r

/-- The derivative in the time of `zg a T g r j`. -/
noncomputable def Tt (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (j : ℕ) (r : ℝ) : ℝ → Vec3 → ℝ := Tz (zg a T g r) (zg a T s r) j

section Cut

variable {a b T : ℝ} {h : ℝ → ℝ → Vec3 → ℝ} (hsm : ∀ t ∈ Ico a b, ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun x => h t x v)) (hT : T ∈ Ico a b)

include hsm hT

lemma cut_smooth (j : ℕ) (t : ℝ) (v : Vec3) : ContDiff ℝ (⊤ : ℕ∞) fun x => Dg a T h j t x v := by
  by_cases ht : t ∈ Icc a T
  · simp only [Dg_mem ht]
    have hsm := hsm t ⟨ht.1, ht.2.trans_lt hT.2⟩ v
    have : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun x => (dX^[j] (h t)) x v := by
      intro j
      induction j with
      | zero => exact hsm
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        exact (contDiff_infty_iff_deriv.mp ih).2
    exact this j
  · simp only [Dg_notMem ht]
    exact contDiff_const

lemma cut_deriv (j : ℕ) (t x : ℝ) (v : Vec3) : HasDerivAt (fun x => Dg a T h j t x v) (Dg a T h (j + 1) t x v) x := by
  have h1 := (((cut_smooth hsm hT j t v).differentiable (by simp)) x).hasDerivAt
  have e : deriv (fun x => Dg a T h j t x v) x = Dg a T h (j + 1) t x v := by
    by_cases ht : t ∈ Icc a T
    · rw [Dg_mem ht, Function.iterate_succ_apply']
      simp only [Dg_mem ht]
      rfl
    · rw [Dg_notMem ht]
      simp only [Dg_notMem ht, deriv_const]
  rwa [e] at h1

lemma cut_jm (hh : Jm h) (j : ℕ) : Jm (Dg a T h j) := by
  induction j with
  | zero => exact jm_cut hh a T
  | succ j ih => exact jm_deriv ih (cut_deriv hsm hT j)

lemma cut_supp {R : ℝ} (hs : ∀ t x v, R ≤ ‖v‖ → h t x v = 0) (j : ℕ) (t x : ℝ) (v : Vec3) (hv : R ≤ ‖v‖) : Dg a T h j t x v = 0 := by
  induction j generalizing x with
  | zero =>
    by_cases ht : t ∈ Icc a T
    · rw [Dg_mem ht]; exact hs t x v hv
    · rw [Dg_notMem ht]
  | succ j ih =>
    have h1 := cut_deriv hsm hT j t x v
    have e : (fun x => Dg a T h j t x v) = fun _ => 0 := funext ih
    rw [e] at h1
    exact h1.unique (hasDerivAt_const x 0)

end Cut

/-- The square of the norm of the rough part. -/
noncomputable def Sr (p : ℝ) (d₁ : ℝ → Phase → ℝ) (r : ℝ) : ℝ := (roughSq p d₁ r).toReal

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

/-! ### The norms of the smooth part -/

include hS hT

lemma g_NN2 (j : ℕ) : ∃ B : ℝ, ∀ r, NN 2 (Dg a T g j r) ≤ ENNReal.ofReal B := by
  obtain ⟨c, hc, hl⟩ := nu_lower
  obtain ⟨B, hB, -⟩ := hS.g_tame j T hT
  refine ⟨(c ^ 2)⁻¹ * B, fun r => ?_⟩
  by_cases hr : r ∈ Icc a T
  · obtain ⟨-, h2, h3⟩ := hB r hr
    have e : Dg a T g j r = dX^[j] (g r) := by funext x; exact Dg_mem hr j x
    rw [NN_phase (pm_of_jm (Dg_jm hS hT j) r), e]
    calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal ((c ^ 2)⁻¹ * (nuM z.2 ^ 2 * (dX^[j] (g r)) z.1 z.2 ^ 2)) := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          have h0 := ang_pos z.2
          have h4 : (c * ang z.2) ^ 2 ≤ nuM z.2 ^ 2 := pow_le_pow_left₀ (by positivity) (hl z.2) 2
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          calc _ = (c * ang z.2) ^ 2 := by ring
            _ ≤ _ := h4
      _ = ENNReal.ofReal ((c ^ 2)⁻¹ * psq 2 (dX^[j] (g r))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (h2.const_mul _) (Eventually.of_forall fun z => by positivity), integral_const_mul]
          rfl
      _ ≤ _ := by gcongr
  · have e : Dg a T g j r = fun _ _ => 0 := by funext x; exact Dg_notMem hr j x
    rw [e]
    unfold NN nn
    simp

lemma g_tn2 (j : ℕ) : TN a T 2 (Dg a T g j) := by
  obtain ⟨B, hB⟩ := g_NN2 hS hT j
  refine ⟨Dg_jm hS hT j, (lintegral_mono fun r => hB r).trans_lt ?_⟩
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

lemma g_tn3 (j : ℕ) : TN a T 3 (Dg a T g j) := by
  obtain ⟨c, hc, hl⟩ := nu_lower
  obtain ⟨B, -, hi⟩ := hS.g_tame j T hT
  have mz := Dg_jm hS hT j
  refine ⟨mz, ?_⟩
  have hm : Measurable fun q : ℝ × Phase => ang q.2.2 ^ 3 * Dg a T g j q.1 q.2.1 q.2.2 ^ 2 :=
    ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 3).mul (Measurable.pow_const mz 2)
  have e1 : ∫⁻ r in Ioc a T, NN 3 (Dg a T g j r) =
      ∫⁻ q in Ioc a T ×ˢ (univ : Set Phase), ENNReal.ofReal (ang q.2.2 ^ 3 * Dg a T g j q.1 q.2.1 q.2.2 ^ 2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun r => NN_phase (pm_of_jm mz r) 3
  rw [e1]
  have hi' := hi.mono_set (prod_mono (Ioc_subset_Icc_self (a := a) (b := T)) (Subset.refl (univ : Set Phase)))
  have hfin := (hi'.const_mul ((c ^ 3)⁻¹)).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => by have := LinInv.nu_pos q.2.2; unfold nuM; positivity)] at hfin
  refine lt_of_le_of_lt (setLIntegral_mono_ae' (measurableSet_Ioc.prod MeasurableSet.univ) (Eventually.of_forall fun q hq => ?_)) hfin
  refine ENNReal.ofReal_le_ofReal ?_
  have hr : q.1 ∈ Icc a T := Ioc_subset_Icc_self hq.1
  rw [Dg_mem hr]
  have h0 := ang_pos q.2.2
  have h4 : (c * ang q.2.2) ^ 3 ≤ nuM q.2.2 ^ 3 := pow_le_pow_left₀ (by positivity) (hl q.2.2) 3
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc _ = (c * ang q.2.2) ^ 3 := by ring
    _ ≤ _ := h4

lemma g_fam (r : ℝ) : Fam (zg a T g r) where
  mz := fun j => pm_of_jm (Dg_jm hS hT j) r
  bz := fun j => by
    obtain ⟨B, hB⟩ := Dg_dc hS hT j
    exact ⟨B, hB r⟩
  dz := fun j x v => Dg_deriv hS hT j r x v
  f2 := fun j => by
    obtain ⟨B, hB⟩ := g_NN2 hS hT j
    exact (hB r).trans_lt ENNReal.ofReal_lt_top

omit hT in
lemma g_a (hab : a ≤ T) (j : ℕ) (x : ℝ) (v : Vec3) : Dg a T g j a x v = 0 := by
  rw [Dg_mem (left_mem_Icc.mpr hab)]
  have h : ∀ j : ℕ, dX^[j] (g a) = fun _ _ => 0 := by
    intro j
    induction j with
    | zero => funext x v; exact hS.g_zero x v
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x v
      unfold dX
      simp
  rw [h]

/-! ### The source -/

omit hT in
lemma rough_meas : Measurable (roughSq p d₁) := by
  have h1 : Measurable fun q : ℝ × Phase => ENNReal.ofReal (ang q.2.2 ^ (p + 3) * d₁ q.1 q.2 ^ 2) :=
    (((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const (p + 3)).mul
      (Measurable.pow_const (hS.meas_d₁ : Measurable fun q : ℝ × Phase => d₁ q.1 q.2) 2)).ennreal_ofReal
  exact h1.lintegral_prod_right'

omit hT in
lemma rough_w (hγ : 0 < γ) {t₀ t₁ : ℝ} (h0 : a ≤ t₀) (h1 : t₁ < b) :
    ∫⁻ r in Ioc t₀ t₁, ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * roughSq p d₁ r ≤ ENNReal.ofReal C :=
  (lintegral_mono_set (show Ioc t₀ t₁ ⊆ Ico a b from fun r hr => ⟨h0.trans hr.1.le, hr.2.trans_lt h1⟩)).trans hS.rough_sq

lemma rough_lt (hγ : 0 < γ) : ∫⁻ r in Ioc a T, roughSq p d₁ r < ⊤ := by
  refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r hr => ?_))
    ((rough_w hS hγ le_rfl hT.2).trans_lt ENNReal.ofReal_lt_top)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  have := hr.1
  have : 0 ≤ r - a := by linarith
  positivity

lemma rough_ae (hγ : 0 < γ) : ∀ᵐ r ∂(volume.restrict (Ioc a T)), roughSq p d₁ r < ⊤ := ae_lt_top (rough_meas hS) (rough_lt hS hT hγ).ne

lemma s_jm (j : ℕ) : Jm (Dg a T s j) := cut_jm hS.s_smooth hT hS.meas_s j

lemma s_NN (j : ℕ) (hj : j ≤ 4) (r : ℝ) : NN 0 (Dg a T s j r) ≤ ENNReal.ofReal C * roughSq p d₁ r := by
  by_cases hr : r ∈ Icc a T
  · have e : Dg a T s j r = dX^[j] (s r) := by funext x; exact Dg_mem hr j x
    rw [NN_phase (pm_of_jm (s_jm hS hT j) r), e]
    simp only [pow_zero, one_mul]
    exact hS.s_sq j hj r ⟨hr.1, hr.2.trans_lt hT.2⟩
  · have e : Dg a T s j r = fun _ _ => 0 := by funext x; exact Dg_notMem hr j x
    rw [e]
    unfold NN nn
    simp

lemma s_tn (hγ : 0 < γ) (hC : 1 ≤ C) (j : ℕ) (hj : j ≤ 4) (n : ℕ) : TN a T n (Dg a T s j) := by
  refine tn_supp (R := C) (by linarith) (fun t x v hv => cut_supp hS.s_smooth hT hS.s_supp j t x v hv) ⟨s_jm hS hT j, ?_⟩ n
  refine (lintegral_mono fun r => s_NN hS hT j hj r).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rough_lt hS hT hγ)

lemma s_deriv (j : ℕ) (r x : ℝ) (v : Vec3) : HasDerivAt (fun x => Dg a T s j r x v) (Dg a T s (j + 1) r x v) x :=
  cut_deriv hS.s_smooth hT j r x v

/-! ### The derivative in the time -/

lemma Nf_tn {n : ℕ} (hn : n ≤ 1) (j : ℕ) : TN a T n fun r => Nf (zg a T g r) j := by
  have g3 := fun j => tn_mono (show n + 2 ≤ 3 by omega) (g_tn3 hS hT j)
  have G := fun i j => tn_Gam hn (Dg_jm hS hT i) (Dg_dc hS hT i) (g3 j)
  match j with
  | 0 => exact G 0 0
  | 1 => exact tn_smul (G 0 1) 2
  | 2 => exact tn_add (tn_smul (G 0 2) 2) (tn_smul (G 1 1) 2)
  | 3 => exact tn_add (tn_smul (G 0 3) 2) (tn_smul (G 1 2) 6)
  | (k + 4) =>
    refine ⟨measurable_const, ?_⟩
    change ∫⁻ r in Ioc a T, NN n (fun _ _ => 0) < ⊤
    unfold NN nn
    simp

lemma T_tn (hγ : 0 < γ) (hC : 1 ≤ C) {n : ℕ} (hn : n ≤ 1) (j : ℕ) (hj : j ≤ 4) : TN a T n (Tt a T g s j) := by
  have g3 := fun j => tn_mono (show n + 2 ≤ 3 by omega) (g_tn3 hS hT j)
  exact tn_sub (tn_add (tn_add (tn_Lop hn (g3 j)) (Nf_tn hS hT hn j)) (s_tn hS hT hγ hC j hj n)) (tn_v (g3 (j + 1)))

lemma T_deriv (j : ℕ) (hj : j ≤ 2) (r x : ℝ) (v : Vec3) : HasDerivAt (fun x => Tt a T g s j r x v) (Tt a T g s (j + 1) r x v) x := by
  have Z := g_fam hS hT r
  exact (((Lop_deriv (Z.bz j) (Z.bz (j + 1)) (Z.dz j) x v).add (Z.dN j hj x v)).add (s_deriv hS hT j r x v)).sub
    ((Z.dz (j + 1) x v).const_mul (v 0))

lemma T_bd (j : ℕ) : ∃ K, 0 ≤ K ∧ ∀ r x v, |Tt a T g s j r x v| ≤ K * ang v + |Dg a T s j r x v| := by
  obtain ⟨CL, hCL, hL⟩ := lop_le
  obtain ⟨CG, hCG, hG⟩ := gam_le
  have hB := fun j => Dg_dc hS hT j
  choose B hB using hB
  have B0 : ∀ j, 0 ≤ B j := fun j => (hB j 0 0).nonneg
  have G : ∀ i k r x v, |Gam (Dg a T g i r x) (Dg a T g k r x) v| ≤ CG * B i * B k * ang v := fun i k r x v => hG _ _ _ _ (hB i r x) (hB k r x) v
  have P : ∀ i k, 0 ≤ CG * B i * B k := fun i k => mul_nonneg (mul_nonneg hCG.le (B0 i)) (B0 k)
  have hN : ∃ K, 0 ≤ K ∧ ∀ r x v, |Nf (zg a T g r) j x v| ≤ K * ang v := by
    match j with
    | 0 => exact ⟨CG * B 0 * B 0, P 0 0, fun r x v => G 0 0 r x v⟩
    | 1 =>
      refine ⟨2 * (CG * B 0 * B 1), by linarith [P 0 1], fun r x v => ?_⟩
      change |2 * Gam (Dg a T g 0 r x) (Dg a T g 1 r x) v| ≤ _
      rw [abs_mul, abs_two]
      linarith [G 0 1 r x v]
    | 2 =>
      refine ⟨2 * (CG * B 0 * B 2) + 2 * (CG * B 1 * B 1), by linarith [P 0 2, P 1 1], fun r x v => ?_⟩
      change |2 * Gam (Dg a T g 0 r x) (Dg a T g 2 r x) v + 2 * Gam (Dg a T g 1 r x) (Dg a T g 1 r x) v| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      linarith [G 0 2 r x v, G 1 1 r x v]
    | 3 =>
      refine ⟨2 * (CG * B 0 * B 3) + 6 * (CG * B 1 * B 2), by linarith [P 0 3, P 1 2], fun r x v => ?_⟩
      change |2 * Gam (Dg a T g 0 r x) (Dg a T g 3 r x) v + 6 * Gam (Dg a T g 1 r x) (Dg a T g 2 r x) v| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith [G 0 3 r x v, G 1 2 r x v]
    | (k + 4) => exact ⟨0, le_rfl, fun r x v => by change |(0 : ℝ)| ≤ _; simp⟩
  obtain ⟨K, hK, hN⟩ := hN
  refine ⟨CL * B j + K + B (j + 1), by linarith [mul_nonneg hCL.le (B0 j), B0 (j + 1)], fun r x v => ?_⟩
  have a1 := hL _ _ (hB j r x) v
  have a2 := hN r x v
  have a3 : |v 0 * Dg a T g (j + 1) r x v| ≤ ang v * B (j + 1) := abs_mul_le' (co_le v 0) ((hB (j + 1) r x).le v)
  change |Lop (Dg a T g j r x) v + Nf (zg a T g r) j x v + Dg a T s j r x v - v 0 * Dg a T g (j + 1) r x v| ≤ _
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  linarith

lemma T_jm (j : ℕ) : Jm (Tt a T g s j) := by
  have hN : Jm fun r => Nf (zg a T g r) j := (Nf_tn hS hT (n := 0) (by norm_num) j).1
  exact jm_sub (jm_add (jm_add (jm_Lop (Dg_jm hS hT j)) hN) (s_jm hS hT j)) (jm_v (Dg_jm hS hT (j + 1)))

/-- **The functions at almost every time satisfy the hypotheses of the estimates at a fixed time.** -/
theorem snap_ae (hγ : 0 < γ) (hC : 1 ≤ C) {s' : ℝ → ℝ → Vec3 → ℝ} (ms' : Jm s')
    (hs' : ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (s' t z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C * roughSq p d₁ t) :
    ∀ᵐ r ∂(volume.restrict (Ioc a T)), Snap C (Sr p d₁ r) (zg a T g r) (zg a T s r) (s' r) := by
  have h3 : ∀ᵐ r ∂(volume.restrict (Ioc a T)), ∀ j, NN 3 (Dg a T g j r) < ⊤ := ae_all_iff.mpr fun j =>
    ae_lt_top (jm_NN (g_tn3 hS hT j).1 3) (g_tn3 hS hT j).2.ne
  have hC0 : 0 ≤ C := by linarith
  filter_upwards [h3, rough_ae hS hT hγ, ae_restrict_mem measurableSet_Ioc] with r h1 h2 hr
  have hS0 : 0 ≤ Sr p d₁ r := ENNReal.toReal_nonneg
  have e : ENNReal.ofReal (C * Sr p d₁ r) = ENNReal.ofReal C * roughSq p d₁ r := by
    rw [ENNReal.ofReal_mul hC0]; unfold Sr; rw [ENNReal.ofReal_toReal h2.ne]
  exact {
    fam := g_fam hS hT r
    hC := hC
    hS := hS0
    f3 := h1
    ms := fun j => pm_of_jm (s_jm hS hT j) r
    ms' := pm_of_jm ms' r
    ds := fun j x v => s_deriv hS hT j r x v
    supp := fun j x v hv => cut_supp hS.s_smooth hT hS.s_supp j r x v hv
    s0 := fun x v => Ds_le hS hT hγ hC0 r x v
    sq := fun j hj => by rw [e]; exact s_NN hS hT j hj r
    sq' := by
      rw [e, NN_phase (pm_of_jm ms' r)]
      simp only [pow_zero, one_mul]
      exact hs' r ⟨hr.1.le, hr.2.trans_lt hT.2⟩ }

/-! ### The supremum of the source in `x` -/

lemma s_sup_ae (hγ : 0 < γ) (hC : 1 ≤ C) (j : ℕ) (hj : j ≤ 3) : ∀ᵐ v : Vec3, ∃ β : ℝ → ℝ, IntegrableOn β (Ioc a T) volume ∧
    ∀ᵐ r ∂(volume.restrict (Ioc a T)), ∀ x, |Dg a T s j r x v| ≤ β r := by
  set Φ : ℕ → ℝ → Vec3 → ℝ≥0∞ := fun j r v => ∫⁻ x, ENNReal.ofReal (Dg a T s j r x v ^ 2) with hΦ
  have mΦ : ∀ j, Measurable (Function.uncurry (Φ j)) := fun j => by
    have h1 : Measurable fun q : (ℝ × Vec3) × ℝ => ENNReal.ofReal (Dg a T s j q.1.1 q.2 q.1.2 ^ 2) :=
      ((Measurable.comp (g := fun q : ℝ × Phase => Dg a T s j q.1 q.2.1 q.2.2) (s_jm hS hT j)
        (by fun_prop : Measurable fun q : (ℝ × Vec3) × ℝ => (q.1.1, ((q.2, q.1.2) : Phase)))).pow_const 2).ennreal_ofReal
    exact h1.lintegral_prod_right'
  have fin : ∀ j ≤ 4, ∀ᵐ v : Vec3, ∫⁻ r in Ioc a T, Φ j r v < ⊤ := by
    intro j hj
    have h1 : ∫⁻ v : Vec3, ∫⁻ r in Ioc a T, Φ j r v < ⊤ := by
      rw [lintegral_lintegral_swap (f := fun v r => Φ j r v) ((mΦ j).comp measurable_swap).aemeasurable]
      refine lt_of_eq_of_lt (lintegral_congr fun r => ?_) (s_tn hS hT hγ hC j hj 0).2
      have mz := pm_of_jm (s_jm hS hT j) r
      simp only [hΦ]
      rw [lintegral_lintegral_swap (f := fun v x => ENNReal.ofReal (Dg a T s j r x v ^ 2)) (Measurable.aemeasurable (by
        have : Measurable fun z : Phase => Dg a T s j r z.1 z.2 := mz
        exact ((this.comp measurable_swap).pow_const 2).ennreal_ofReal))]
      unfold NN nn
      simp only [pow_zero, one_mul]
    exact ae_lt_top ((mΦ j).comp measurable_swap).lintegral_prod_right' h1.ne
  filter_upwards [fin j (by omega), fin (j + 1) (by omega)] with v h1 h2
  have mv : ∀ j, Measurable fun r => Φ j r v := fun j => (mΦ j).comp (by fun_prop : Measurable fun r : ℝ => (r, v))
  refine ⟨fun r => 1 + (Φ j r v).toReal + (Φ (j + 1) r v).toReal, ?_, ?_⟩
  · exact ((integrableOn_const (by simp)).add (integrable_toReal_of_lintegral_ne_top (mv j).aemeasurable h1.ne)).add
      (integrable_toReal_of_lintegral_ne_top (mv (j + 1)).aemeasurable h2.ne)
  · filter_upwards [ae_lt_top (mv j) h1.ne, ae_lt_top (mv (j + 1)) h2.ne] with r k1 k2 x
    have mx : ∀ j, Measurable fun x => Dg a T s j r x v := fun j =>
      Measurable.comp (g := fun q : ℝ × Phase => Dg a T s j q.1 q.2.1 q.2.2) (s_jm hS hT j) (by fun_prop : Measurable fun x : ℝ => (r, ((x, v) : Phase)))
    have int : ∀ j, Φ j r v < ⊤ → Integrable (fun x => Dg a T s j r x v ^ 2) ∧ ∫ x, Dg a T s j r x v ^ 2 = (Φ j r v).toReal := fun j hj => by
      refine ⟨⟨((mx j).pow_const 2).aestronglyMeasurable, ?_⟩, ?_⟩
      · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]; exact hj
      · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) ((mx j).pow_const 2).aestronglyMeasurable]
    have := sob1 (fun x => s_deriv hS hT j r x v) (mx (j + 1)) (int j k1).1 (int (j + 1) k2).1 x
    rw [(int j k1).2, (int (j + 1) k2).2] at this
    have h3 : |Dg a T s j r x v| ≤ 1 + Dg a T s j r x v ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Dg a T s j r x v + 1), sq_nonneg (Dg a T s j r x v - 1)]
    linarith

end Kin

end DiffusionWaves.FB.EN
