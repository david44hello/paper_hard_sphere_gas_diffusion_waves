-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxA

public import GasFollowsEuler.Steps.LinInverse

import Mathlib.Tactic

@[expose] public section

/-!
# The four functions that are inverse to the fluxes

The solutions of `𝓛_M χ = ζ` for the four fluxes, their symmetry under reflections, and the pairing with `𝓛`.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv

open scoped ENNReal Topology

lemma rp3 (v : Vec3) : ang v ^ (3 : ℝ) = ang v ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `𝓛_M χ = ζ` with `χ` continuous, at most of the size `⟨v⟩³`, and orthogonal to the invariants. -/
structure LS (ζ χ : Vec3 → ℝ) : Prop where
  cont : Continuous χ
  gr : ∃ K : ℝ, Gr 3 K χ
  eq : ∀ v, linL stdGas χ v = ζ v
  orth : OrthInv stdGas χ

lemma LS.of_lin {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ) : LS ζ χ := by
  obtain ⟨C, hC⟩ := h.bound
  exact ⟨h.smooth.continuous, ⟨C, h.smooth.continuous.measurable, fun v => (hC v).1⟩, h.eq, h.orth⟩

/-! ### Isometries -/

lemma vPost_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (v w σ : Vec3) : vPost (R v) (R w) (R σ) = R (vPost v w σ) := by
  unfold vPost
  rw [show R v - R w = R (v - w) from (R.map_sub v w).symm, R.norm_map]
  simp only [map_add, map_smul]

lemma wPost_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (v w σ : Vec3) : wPost (R v) (R w) (R σ) = R (wPost v w σ) := by
  unfold wPost
  rw [show R v - R w = R (v - w) from (R.map_sub v w).symm, R.norm_map]
  simp only [map_add, _root_.map_sub, map_smul]

/-- The isometry on the sphere. -/
noncomputable def isoS (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (σ : Sphere2) : Sphere2 := ⟨R σ.1, by simp [Sphere2]⟩

lemma isoS_mp (R : Vec3 ≃ₗᵢ[ℝ] Vec3) : MeasurePreserving (isoS R) sphereProb sphereProb := by
  unfold sphereProb
  exact (sphereArea_isometry_invariant R).smul_measure _

lemma isoS_emb (R : Vec3 ≃ₗᵢ[ℝ] Vec3) : MeasurableEmbedding (isoS R) := by
  let e : Sphere2 ≃ᵐ Sphere2 :=
    { toFun := isoS R
      invFun := isoS R.symm
      left_inv := fun σ => Subtype.ext (R.symm_apply_apply σ.1)
      right_inv := fun σ => Subtype.ext (R.apply_symm_apply σ.1)
      measurable_toFun := (isoS_mp R).measurable
      measurable_invFun := (isoS_mp R.symm).measurable }
  exact e.measurableEmbedding

lemma std_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (v : Vec3) : stdGas (R v) = stdGas v := by
  unfold stdGas maxwellian
  rw [sub_zero, sub_zero, R.norm_map]

lemma ang_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (v : Vec3) : ang (R v) = ang v := by
  unfold ang
  rw [R.norm_map]

lemma int_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (F : Vec3 → ℝ) : ∫ v, F (R v) = ∫ v, F v :=
  R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding F

lemma linL_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (χ : Vec3 → ℝ) (v : Vec3) : linL stdGas (fun v => χ (R v)) v = linL stdGas χ (R v) := by
  unfold linL
  congr 1
  refine Eq.trans ?_ (int_iso R (fun w => ∫ σ : Sphere2, ‖R v - w‖ * stdGas w * collDiff χ (R v) w σ.1 ∂sphereProb))
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  refine Eq.trans ?_ ((isoS_mp R).integral_comp (isoS_emb R) (fun σ : Sphere2 => ‖R v - R w‖ * stdGas (R w) * collDiff χ (R v) (R w) σ.1))
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have h1 : (isoS R σ).1 = R σ.1 := rfl
  simp only [collDiff]
  rw [h1, vPost_iso, wPost_iso, std_iso, show R v - R w = R (v - w) from (R.map_sub v w).symm, R.norm_map]

lemma LS.iso {ζ χ : Vec3 → ℝ} (h : LS ζ χ) (R : Vec3 ≃ₗᵢ[ℝ] Vec3) : LS (fun v => ζ (R v)) (fun v => χ (R v)) := by
  obtain ⟨K, hK⟩ := h.gr
  refine ⟨h.cont.comp R.continuous, ⟨K, (h.cont.comp R.continuous).measurable, fun v => ?_⟩, fun v => ?_, ?_⟩
  · have := hK.bd (R v)
    rwa [ang_iso] at this
  · rw [linL_iso, h.eq]
  · rw [orth_iff]
    have key : ∀ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ), avg (fun v => χ (R v) * LinInv.inv a b d (R v)) = 0 := by
      intro a b d
      have h1 := orth_inv (by norm_num) hK h.orth a b d
      unfold avg at h1 ⊢
      rw [← int_iso R] at h1
      simpa only [std_iso] using h1
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [← key 1 0 0]
      exact avg_congr fun v => by simp [LinInv.inv]
    · rw [← key 0 (fun j => R (stdBasis i) j) 0]
      refine avg_congr fun v => ?_
      have e : v i = inner ℝ (R (stdBasis i)) (R v) := by
        rw [R.inner_map_map, inner_stdBasis_left]
      rw [e, inner_vec3]
      simp [LinInv.inv]
    · rw [← key 0 0 1]
      exact avg_congr fun v => by simp [LinInv.inv, R.norm_map]

lemma LS.smul {ζ χ : Vec3 → ℝ} (h : LS ζ χ) (c : ℝ) : LS (fun v => c * ζ v) (fun v => c * χ v) := by
  obtain ⟨K, hK⟩ := h.gr
  refine ⟨continuous_const.mul h.cont, ⟨_, hK.smul c⟩, fun v => ?_, ?_⟩
  · have := CorrAux.linL_comb (by norm_num) hK.meas hK.meas hK.bd hK.bd c 0 v
    simp only [zero_mul, add_zero] at this
    rw [this, h.eq]
  · exact orth_smul h.orth c

lemma LS.unique (H : CitedInputs) {ζ χ χ' : Vec3 → ℝ} (h : LS ζ χ) (h' : LS ζ χ') : χ = χ' := by
  obtain ⟨c, hc, hg⟩ := gap H
  obtain ⟨K, hK⟩ := h.gr
  obtain ⟨K', hK'⟩ := h'.gr
  have hd := hK.sub hK'
  have ho : OrthInv stdGas (fun v => χ v - χ' v) := by
    have := orth_comb (by norm_num) (by norm_num) hK hK' h.orth h'.orth 1
    simpa only [one_mul] using this
  have h1 := hg 3 _ _ (by norm_num) hd ho
  have h2 : ∀ v, linL stdGas (fun v => χ v - χ' v) v = 0 := fun v => by
    rw [linL_sub (by norm_num) hK hK', h.eq, h'.eq, sub_self]
  have h3 : avg (fun v => (χ v - χ' v) * linL stdGas (fun v => χ v - χ' v) v) = 0 := by
    simp only [h2, mul_zero, avg, integral_zero]
  rw [h3] at h1
  have h4 : energy (fun v => χ v - χ' v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (energy_nonneg _)
  obtain ⟨C, hE⟩ := gr_energy hd
  have h5 := (integral_eq_zero_iff_of_nonneg (fun v => mul_nonneg (CorrAux.stdGas_pos v).le
    (mul_nonneg (LinInv.nu_pos v).le (sq_nonneg _))) (hE.int (by norm_num))).mp h4
  have h6 : (fun v => χ v - χ' v) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h5] with v hv
    simp only [Pi.zero_apply, mul_eq_zero, (CorrAux.stdGas_pos v).ne', (LinInv.nu_pos v).ne', false_or] at hv
    exact pow_eq_zero_iff two_ne_zero |>.mp hv
  have h7 := (Continuous.ae_eq_iff_eq volume (h.cont.sub h'.cont) continuous_const).mp h6
  funext v
  exact sub_eq_zero.mp (congrFun h7 v)

/-! ### The pairing with `𝓛` -/

lemma gam_le : ∃ C > (0 : ℝ), ∀ (A B : ℝ) (h₁ h₂ : Vec3 → ℝ), Dc A h₁ → Dc B h₂ → ∀ v, |Gam h₁ h₂ v| ≤ C * A * B * ang v := by
  obtain ⟨C, hC, hk⟩ := ls_dc
  obtain ⟨C', hC', hk'⟩ := ker_le
  refine ⟨C' + C, by positivity, fun A B h₁ h₂ H₁ H₂ v => ?_⟩
  have hv := ang_pos v
  have hA := H₁.nonneg
  have hB := H₂.nonneg
  have h1 : ∫ w, ‖v - w‖ * sM w ≤ C' * ang v := by
    have := hk' v
    rwa [← ofReal_integral_eq_lintegral_ofReal (ker_int v) (Eventually.of_forall fun w => by
      have := sM_pos w
      positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have g1 : |gp h₁ h₂ v| ≤ C' * ang v * (A * B) := by
    rw [gp_prod H₁ H₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (((ker_int v).comp_fst sphereProb).mul_const (A * B))
      (Eventually.of_forall fun p => ?_)).trans ?_
    · have h1 := sM_pos p.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul (h₁ _), abs_of_nonneg (by positivity : 0 ≤ ‖v - p.1‖ * sM p.1)]
      gcongr
      · exact H₁.le _
      · exact H₂.le _
    · rw [integral_mul_const, integral_fun_fst (μ := volume) (ν := sphereProb) (fun w : Vec3 => ‖v - w‖ * sM w), probReal_univ,
        one_smul]
      gcongr
  have g2 : |h₁ v * ls h₂ v| ≤ A * (C * B * ang v) := by
    rw [abs_mul]; exact mul_le_mul (H₁.le v) (hk B h₂ H₂ v) (abs_nonneg _) hA
  have g3 : |h₂ v * ls h₁ v| ≤ B * (C * A * ang v) := by
    rw [abs_mul]; exact mul_le_mul (H₂.le v) (hk A h₁ H₁ v) (abs_nonneg _) hB
  rw [Gam_eq]
  rw [abs_le] at g1 g2 g3 ⊢
  constructor <;> nlinarith

lemma lop_le : ∃ C > (0 : ℝ), ∀ (B : ℝ) (h : Vec3 → ℝ), Dc B h → ∀ v, |Lop h v| ≤ C * B * ang v := by
  obtain ⟨K, hK, hs⟩ := dc_sM
  obtain ⟨C, hC, hk⟩ := gam_le
  refine ⟨2 * (C * K), by positivity, fun B h H v => ?_⟩
  rw [Lop_eq, abs_mul, abs_two]
  have := hk K B sM h hs H v
  linarith

lemma measurable_Lop {h : Vec3 → ℝ} (H : Measurable h) : Measurable (Lop h) := by
  have e : Lop h = fun v => 2 * Gam sM h v := funext (Lop_eq h)
  rw [e]
  exact (measurable_Gam measurable_sM H).const_mul 2

/-- A function of growth `⟨v⟩^k` times `M^{1/2}` is integrable. -/
lemma sM_mul_int {k : ℕ} {K : ℝ} {f : Vec3 → ℝ} (hf : Measurable f) (hb : ∀ v, |f v| ≤ K * ang v ^ k) :
    Integrable (fun v => sM v * f v) := by
  refine ((sM_int k).const_mul K).mono' (measurable_sM.mul hf).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have h1 := sM_pos v
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1]
  calc _ ≤ sM v * (K * ang v ^ k) := by gcongr; exact hb v
    _ = _ := by ring

/-- `∫ M^{1/2} χ 𝓛 k dv = -∫ M^{1/2} ζ k dv`. -/
lemma pairing {ζ χ : Vec3 → ℝ} (h : LS ζ χ) {A : ℝ} {k : Vec3 → ℝ} (hk : Dc A k) :
    ∫ v, sM v * (χ v * Lop k v) = -∫ v, sM v * (ζ v * k v) := by
  obtain ⟨K, hK⟩ := h.gr
  obtain ⟨CL, hCL, hL⟩ := lop_le
  obtain ⟨Cg, hCg, hg⟩ := gr_linL (m := 3) (by norm_num)
  have hK0 := hK.nonneg
  have hA := hk.nonneg
  have r4 : ∀ v : Vec3, ang v ^ ((3 : ℝ) + 1) = ang v ^ 4 := fun v => by
    rw [show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hKb : ∀ v, |χ v| ≤ K * ang v ^ 3 := fun v => by rw [← rp3]; exact hK.bd v
  -- the truncations
  set φ : ℕ → Vec3 → ℝ := fun n v => if ‖v‖ < n then χ v else 0 with hφ
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) hK.meas measurable_const
  have hφle : ∀ n v, |φ n v| ≤ |χ v| := fun n v => by
    simp only [hφ]
    split_ifs
    · exact le_rfl
    · simp
  have hφg : ∀ n, Gr 3 K (φ n) := fun n => ⟨hφm n, fun v => (hφle n v).trans (hK.bd v)⟩
  have hφb : ∀ n, ∃ B, ∀ v, |φ n v| ≤ B := by
    intro n
    refine ⟨K * angR n ^ 3, fun v => ?_⟩
    simp only [hφ]
    split_ifs with hv
    · refine (hKb v).trans ?_
      have : ang v ≤ angR n := by
        unfold ang angR
        exact Real.sqrt_le_sqrt (by gcongr)
      have := ang_pos v
      gcongr
    · rw [abs_zero]
      have := angR_pos n
      positivity
  have hG : Measurable (fun v => sM v * k v) := measurable_sM.mul hk.meas
  have iG : Integrable (fun v => ang v * |sM v * k v|) := by
    refine ((sM_int 1).const_mul A).mono' (measurable_ang.mul (continuous_abs.measurable.comp hG)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have h1 := sM_pos v
    have h2 := ang_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul, abs_of_pos h1, abs_of_pos h2, pow_one]
    calc _ ≤ ang v * (sM v * A) := by gcongr; exact hk.le v
      _ = _ := by ring
  have hw : ∀ n, ∫ v, sM v * (φ n v * Lop k v) = -∫ v, sM v * (linL stdGas (φ n) v * k v) := by
    intro n
    obtain ⟨B, hB⟩ := hφb n
    have := CorrAux.weak_linear CorrAux.continuous_stdGas.measurable (CorrAux.maxwellian_ang_abs one_pos one_pos 0) hG iG (hφm n) hB
    rw [← integral_const_mul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have := (sM_pos v).ne'
      simp only [Lop]
      field_simp
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      ring
  have l1 : Tendsto (fun n => ∫ v, sM v * (φ n v * Lop k v)) atTop (𝓝 (∫ v, sM v * (χ v * Lop k v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => ‖sM v * (|χ v| * |Lop k v|)‖) (fun n =>
      (measurable_sM.mul ((hφm n).mul (measurable_Lop hk.meas))).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · refine (sM_mul_int (k := 4) (K := K * (CL * A)) (f := fun v => |χ v| * |Lop k v|)
        ((continuous_abs.measurable.comp hK.meas).mul (continuous_abs.measurable.comp (measurable_Lop hk.meas))) fun v => ?_).norm
      rw [abs_mul, abs_abs, abs_abs]
      have := ang_pos v
      calc _ ≤ K * ang v ^ 3 * (CL * A * ang v) := mul_le_mul (hKb v) (hL A k hk v) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · refine Eventually.of_forall fun v => ?_
      have h1 := sM_pos v
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1, abs_mul, abs_of_pos h1, abs_mul, abs_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφle n v) (abs_nonneg _)) h1.le
    · refine Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖v‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have : ‖v‖ < n := hN.trans_le (by exact_mod_cast hn)
      simp only [hφ, this, ite_true]
  have l2 : Tendsto (fun n => ∫ v, sM v * (linL stdGas (φ n) v * k v)) atTop (𝓝 (∫ v, sM v * (ζ v * k v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => ‖sM v * (Cg * K * ang v ^ 4 * |k v|)‖) (fun n =>
      (measurable_sM.mul ((CorrAux.measurable_linL CorrAux.continuous_stdGas.measurable (hφm n)).mul hk.meas)).aestronglyMeasurable)
      ?_ (fun n => ?_) ?_
    · refine (sM_mul_int (k := 4) (K := Cg * K * A) (f := fun v => Cg * K * ang v ^ 4 * |k v|)
        (((measurable_ang.pow_const 4).const_mul _).mul (continuous_abs.measurable.comp hk.meas)) fun v => ?_).norm
      have := ang_pos v
      rw [abs_mul, abs_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ Cg * K * ang v ^ 4 * A := by gcongr; exact hk.le v
        _ = _ := by ring
    · refine Eventually.of_forall fun v => ?_
      have h1 := sM_pos v
      have := ang_pos v
      have h2 := (hg K (φ n) (hφg n)).bd v
      rw [r4] at h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1, abs_mul, abs_of_pos h1, abs_mul, abs_abs,
        abs_of_nonneg (by positivity : 0 ≤ Cg * K * ang v ^ 4)]
      gcongr
    · refine Eventually.of_forall fun v => ?_
      refine Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
      have hG := CorrAux.gMom_nonneg (3 + 1)
      have e : ∀ n, linL stdGas (φ n) v = ζ v - linL stdGas (fun v => χ v - φ n v) v := fun n => by
        rw [linL_sub (by norm_num) hK (hφg n), h.eq]
        ring
      simp_rw [e]
      suffices hs : Tendsto (fun n : ℕ => linL stdGas (fun v => χ v - φ n v) v) atTop (𝓝 0) by
        simpa using hs.const_sub (ζ v)
      have hb : ∀ n : ℕ, |linL stdGas (fun v => χ v - φ n v) v| ≤ 8 * CorrAux.gMom (3 + 1) * K * ang v ^ ((3 : ℝ) + 1) *
          ((if (n : ℝ) / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (-((n : ℝ) ^ 2 / 16))) := by
        intro n
        refine CorrAux.linL_tail (k := fun v => χ v - φ n v) (by norm_num) hK0 (Nat.cast_nonneg n) (hK.meas.sub (hφm n)) (fun w => ?_) v
        simp only [hφ]
        by_cases hw : ‖w‖ < n
        · simp [hw, not_le.mpr hw]
        · simp only [hw, ite_false, sub_zero, not_lt.mp hw, ite_true]
          exact hK.bd w
      have hz : Tendsto (fun n : ℕ => 8 * CorrAux.gMom (3 + 1) * K * ang v ^ ((3 : ℝ) + 1) *
          ((if (n : ℝ) / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (-((n : ℝ) ^ 2 / 16)))) atTop (𝓝 0) := by
        have t1 : Tendsto (fun n : ℕ => (if (n : ℝ) / 2 ≤ ‖v‖ then (1 : ℝ) else 0)) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖v‖)
          filter_upwards [eventually_ge_atTop N] with n hn
          have : 2 * ‖v‖ < n := hN.trans_le (by exact_mod_cast hn)
          rw [ite_eq_right (by linarith)]
        have t2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) ^ 2 / 16))) atTop (𝓝 0) := by
          refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
          exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
        simpa using (t1.add t2).const_mul (8 * CorrAux.gMom (3 + 1) * K * ang v ^ ((3 : ℝ) + 1))
      exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) hz
  have l3 := l2.neg
  simp_rw [← hw] at l3
  exact tendsto_nhds_unique l1 l3

/-! ### The four fluxes -/

/-- The four functions `v₁² - |v|²/3`, `v₁ v₂`, `v₁ v₃` and `v₁ (|v|² - 5) / 2`. -/
noncomputable def zz : Fin 4 → Vec3 → ℝ := ![zeta₁, fun v => v 0 * v 1, fun v => v 0 * v 2, zeta₄]

/-- The reflection of one coordinate. -/
noncomputable def refl (j : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i => if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

lemma refl_apply (j i : Fin 3) (v : Vec3) : refl j v i = if i = j then -v i else v i := by
  unfold refl
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = j <;> simp [h]

/-- The exchange of the second and the third coordinate. -/
noncomputable def swp : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 2)

lemma swp_apply (v : Vec3) : swp v 0 = v 0 ∧ swp v 1 = v 2 ∧ swp v 2 = v 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [swp, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.swap_apply_def]

/-- The sign of the function `zz i` under the reflection of the coordinate `j`. -/
def sg : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1], ![-1, 1, 1]]

lemma zz_refl (i : Fin 4) (j : Fin 3) (v : Vec3) : zz i (refl j v) = sg i j * zz i v := by
  have h0 := refl_apply j 0 v
  have h1 := refl_apply j 1 v
  have h2 := refl_apply j 2 v
  have hn := (refl j).norm_map v
  fin_cases i
  · change zeta₁ (refl j v) = sg 0 j * zeta₁ v
    unfold zeta₁
    rw [hn, h0]
    fin_cases j <;> simp [sg]
  · change refl j v 0 * refl j v 1 = sg 1 j * (v 0 * v 1)
    rw [h0, h1]
    fin_cases j <;> simp [sg]
  · change refl j v 0 * refl j v 2 = sg 2 j * (v 0 * v 2)
    rw [h0, h2]
    fin_cases j <;> simp [sg]
  · change zeta₄ (refl j v) = sg 3 j * zeta₄ v
    unfold zeta₄
    rw [hn, h0]
    fin_cases j <;> simp [sg]
    ring

/-- The solutions for the four fluxes, and the table of their products. -/
theorem lin_table (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) : ∃ χ : Fin 4 → Vec3 → ℝ, (∀ i, LS (zz i) (χ i)) ∧
    ∀ i j, avg (fun v => χ i v * zz j v) = if i = j then ![V.μ₁, V.μ₂, V.μ₂, 5 / 2 * V.α] i else 0 := by
  obtain ⟨χ₁, _, h₁, _⟩ := exists_linSolutions H (m := 3) (by norm_num)
  obtain ⟨χ₂, h₂, e₂⟩ := hV.viscosity
  obtain ⟨χ₄, h₄, e₄⟩ := hV.heat
  have e₁ := viscosity_symm H hV h₁
  have l₂ := LS.of_lin h₂
  have l₃ : LS (fun v => v 0 * v 2) (fun v => χ₂ (swp v)) := by
    have := l₂.iso swp
    have e : (fun v => zeta₂ (swp v)) = fun v : Vec3 => v 0 * v 2 := by
      funext v
      unfold zeta₂
      rw [(swp_apply v).1, (swp_apply v).2.1]
    rwa [e] at this
  set χ : Fin 4 → Vec3 → ℝ := ![χ₁, χ₂, fun v => χ₂ (swp v), χ₄] with hχ
  have hL : ∀ i, LS (zz i) (χ i) := by
    intro i
    fin_cases i
    · exact LS.of_lin h₁
    · exact l₂
    · exact l₃
    · exact LS.of_lin h₄
  have hsg : ∀ i j, sg i j * sg i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sg]
  have hpar : ∀ i j v, χ i (refl j v) = sg i j * χ i v := by
    intro i j v
    have a1 := (hL i).iso (refl j)
    simp_rw [zz_refl] at a1
    exact congrFun (a1.unique H ((hL i).smul (sg i j))) v
  have hoff : ∀ i k j, sg i j * sg k j = -1 → avg (fun v => χ i v * zz k v) = 0 := by
    intro i k j hs
    have a1 := int_iso (refl j) (fun v => stdGas v * (χ i v * zz k v))
    simp only [std_iso, hpar, zz_refl] at a1
    have a2 : (fun v => stdGas v * (sg i j * χ i v * (sg k j * zz k v))) = fun v => -(stdGas v * (χ i v * zz k v)) := by
      funext v
      linear_combination stdGas v * χ i v * zz k v * hs
    rw [a2, integral_neg] at a1
    unfold avg
    linarith
  refine ⟨χ, hL, fun i j => ?_⟩
  have d0 : avg (fun v => χ₁ v * zeta₁ v) = V.μ₁ := by
    rw [← e₁]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  have d1 : avg (fun v => χ₂ v * (v 0 * v 1)) = V.μ₂ := by
    rw [e₂]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [zeta₂]; ring)
  have d2 : avg (fun v => χ₂ (swp v) * (v 0 * v 2)) = V.μ₂ := by
    rw [← d1]
    unfold avg
    rw [← int_iso swp (fun v => stdGas v * (χ₂ v * (v 0 * v 1)))]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [std_iso, (swp_apply v).1, (swp_apply v).2.1]
  have d3 : avg (fun v => χ₄ v * zeta₄ v) = 5 / 2 * V.α := by
    rw [e₄, ← mul_assoc, show (5 / 2 * (2 / 5) : ℝ) = 1 by norm_num, one_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  fin_cases i <;> fin_cases j
  · simpa [hχ, zz] using d0
  · simpa using hoff 0 1 0 (by simp [sg])
  · simpa using hoff 0 2 0 (by simp [sg])
  · simpa using hoff 0 3 0 (by simp [sg])
  · simpa using hoff 1 0 0 (by simp [sg])
  · simpa [hχ, zz] using d1
  · simpa using hoff 1 2 1 (by simp [sg])
  · simpa using hoff 1 3 1 (by simp [sg])
  · simpa using hoff 2 0 0 (by simp [sg])
  · simpa using hoff 2 1 1 (by simp [sg])
  · simpa [hχ, zz] using d2
  · simpa using hoff 2 3 2 (by simp [sg])
  · simpa using hoff 3 0 0 (by simp [sg])
  · simpa using hoff 3 1 1 (by simp [sg])
  · simpa using hoff 3 2 2 (by simp [sg])
  · simpa [hχ, zz] using d3

end DiffusionWaves.FB
