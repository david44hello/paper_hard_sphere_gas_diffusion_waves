-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.ViscosityDefs

public import GasFollowsEuler.Steps.LinInverse

public import BoltzmannRelaxation.Proofs.SphereGeometry

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.LinInv

open scoped ENNReal Topology

/-! ### The source `v₁ v₂` -/

lemma src_zeta₂ {n : ℝ} (hn : 3 ≤ n) : Src n 24 zeta₂ := by
  refine src_cubic (by unfold zeta₂; fun_prop) (fun v u => ?_) hn
  have hv := one_le_ang v
  have hu0 := norm_nonneg u
  have hi : ∀ i, |v i| ≤ ang v := fun i => (coord_le v i).trans (norm_le_ang v)
  have hj : ∀ i, |u i| ≤ ‖u‖ := fun i => coord_le u i
  have hm : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h12 : ang v ≤ ang v ^ 2 := by nlinarith
  have h23 : ang v ^ 2 ≤ ang v ^ 3 := by nlinarith [sq_nonneg (ang v)]
  refine ⟨v 0 * u 1 + u 0 * v 1, u 0 * u 1, 0, fun τ => ?_, ?_, ?_, ?_, by rw [abs_zero]; positivity⟩
  · unfold zeta₂
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · have := hm (hi 0) (hi 1)
    unfold zeta₂; nlinarith
  · refine (abs_add_le _ _).trans ?_
    have h1 := hm (hi 0) (hj 1)
    have h2 := hm (hj 0) (hi 1)
    have h3 := mul_le_mul_of_nonneg_right h12 hu0
    have : 0 ≤ ang v ^ 2 * ‖u‖ := by positivity
    nlinarith
  · refine (hm (hj 0) (hj 1)).trans ?_
    have : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    nlinarith

lemma orth_zeta₂ : OrthInv stdGas zeta₂ := by
  rw [orth_iff]
  refine ⟨?_, fun i => avg_odd fun v => ?_, ?_⟩
  · have := avg_coord2 0 1
    change avg (fun v => v 0 * v 1) = 0
    simpa using this
  · unfold zeta₂
    simp only [PiLp.neg_apply]; ring
  · have := avg_coord2_sq 0 1
    change avg (fun v => v 0 * v 1 * ‖v‖ ^ 2) = 0
    simpa using this

/-! ### Uniqueness and positivity -/

/-- A solution of `𝓛_M χ = ζ` that is orthogonal to the invariants, without its derivative. -/
structure WeakSol (ζ χ : Vec3 → ℝ) : Prop where
  cont : Continuous χ
  gr : ∃ C, Gr 3 C χ
  orth : OrthInv stdGas χ
  eq : ∀ v, linL stdGas χ v = ζ v

lemma weakSol_of {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ) : WeakSol ζ χ where
  cont := h.smooth.continuous
  gr := by
    obtain ⟨C, hC⟩ := h.bound
    exact ⟨C, h.smooth.continuous.measurable, fun v => (hC v).1⟩
  orth := h.orth
  eq := h.eq

lemma eq_zero_of_energy {f : Vec3 → ℝ} (hc : Continuous f) (hg : ∃ C, Gr 3 C f) (h : energy f ≤ 0) : f = 0 := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨E, hE⟩ := gr_energy hC
  have h0 : energy f = 0 := le_antisymm h (energy_nonneg f)
  unfold energy avg at h0
  rw [integral_eq_zero_iff_of_nonneg (fun v => mul_nonneg (GasFollowsEuler.CorrAux.stdGas_pos v).le (mul_nonneg (nu_pos v).le (sq_nonneg _))) (hE.int (by norm_num))] at h0
  have hae : f =ᵐ[volume] (0 : Vec3 → ℝ) := by
    filter_upwards [h0] with v hv
    have h1 : stdGas v * (nu stdGas v * f v ^ 2) = 0 := hv
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (GasFollowsEuler.CorrAux.stdGas_pos v).ne'
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (nu_pos v).ne'
      · simpa using h3
  exact hc.ae_eq_iff_eq volume continuous_zero |>.1 hae

lemma WeakSol.lin {ζ ζ' χ χ' : Vec3 → ℝ} (h : WeakSol ζ χ) (h' : WeakSol ζ' χ') (a : ℝ) :
    WeakSol (fun v => ζ v - a * ζ' v) (fun v => χ v - a * χ' v) := by
  obtain ⟨C, hC⟩ := h.gr
  obtain ⟨C', hC'⟩ := h'.gr
  refine ⟨h.cont.sub (continuous_const.mul h'.cont), ⟨_, hC.sub (hC'.smul a)⟩, orth_comb (by norm_num) (by norm_num) hC hC' h.orth h'.orth a, fun v => ?_⟩
  rw [linL_sub (by norm_num) hC (hC'.smul a), h.eq, ← h'.eq]
  congr 1
  unfold linL
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [collDiff]; ring

lemma WeakSol.scale {ζ χ : Vec3 → ℝ} (h : WeakSol ζ χ) (a : ℝ) : WeakSol (fun v => a * ζ v) (fun v => a * χ v) := by
  have h1 := (h.lin h 1).lin h (-a)
  have e1 : (fun v => ζ v - 1 * ζ v - -a * ζ v) = fun v => a * ζ v := by funext v; ring
  have e2 : (fun v => χ v - 1 * χ v - -a * χ v) = fun v => a * χ v := by funext v; ring
  rwa [e1, e2] at h1

theorem WeakSol.unique (H : CitedInputs) {ζ χ χ' : Vec3 → ℝ} (h : WeakSol ζ χ) (h' : WeakSol ζ χ') : χ = χ' := by
  obtain ⟨c, hc, hgap⟩ := gap H
  have hd := h.lin h' 1
  obtain ⟨C, hC⟩ := hd.gr
  have h1 := hgap 3 C _ (by norm_num) hC hd.orth
  have h2 : avg (fun v => (χ v - 1 * χ' v) * linL stdGas (fun v => χ v - 1 * χ' v) v) = 0 := by
    have e : ∀ v, linL stdGas (fun v => χ v - 1 * χ' v) v = 0 := fun v => by rw [hd.eq]; ring
    unfold avg
    simp only [e, mul_zero, integral_zero]
  rw [h2] at h1
  have h3 := eq_zero_of_energy hd.cont hd.gr (by nlinarith [energy_nonneg fun v => χ v - 1 * χ' v])
  funext v
  have := congrFun h3 v
  simp only [one_mul, Pi.zero_apply] at this
  linarith

theorem WeakSol.pos (H : CitedInputs) {ζ χ : Vec3 → ℝ} (h : WeakSol ζ χ) (hζ : ∃ v, ζ v ≠ 0) : 0 < ∫ v, stdGas v * ζ v * χ v := by
  obtain ⟨c, hc, hgap⟩ := gap H
  obtain ⟨C, hC⟩ := h.gr
  have h1 := hgap 3 C _ (by norm_num) hC h.orth
  have h2 : avg (fun v => χ v * linL stdGas χ v) = ∫ v, stdGas v * ζ v * χ v := by
    unfold avg
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [h.eq]; ring
  rw [h2] at h1
  refine lt_of_lt_of_le (mul_pos hc (lt_of_not_ge fun hle => ?_)) h1
  have h3 := eq_zero_of_energy h.cont h.gr hle
  obtain ⟨v, hv⟩ := hζ
  refine hv ?_
  rw [← h.eq, h3]
  simp [linL, collDiff]

/-! ### Rotations -/

lemma sphere_iso_mp (O : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    MeasurePreserving (fun σ : Sphere2 => (⟨O σ.1, by simp [Sphere2]⟩ : Sphere2)) sphereProb sphereProb := by
  have h := sphereArea_isometry_invariant O
  refine ⟨h.measurable, ?_⟩
  unfold sphereProb
  rw [Measure.map_smul]
  · congr 1; exact h.map_eq
  · exact h.measurable.aemeasurable

lemma sphere_iso_integral (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (F : Vec3 → ℝ) : ∫ σ : Sphere2, F (O σ.1) ∂sphereProb = ∫ σ : Sphere2, F σ.1 ∂sphereProb := by
  have hcont : Continuous fun σ : Sphere2 => (⟨O σ.1, by simp [Sphere2]⟩ : Sphere2) := (O.continuous.comp continuous_subtypeVal).subtype_mk _
  have hinj : Function.Injective fun σ : Sphere2 => (⟨O σ.1, by simp [Sphere2]⟩ : Sphere2) := fun σ σ' h => by
    have h1 : O σ.1 = O σ'.1 := congrArg Subtype.val h
    exact Subtype.ext (O.injective h1)
  exact (sphere_iso_mp O).integral_comp (hcont.isClosedEmbedding hinj).measurableEmbedding (fun σ : Sphere2 => F σ.1)

lemma vec_iso_integral (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (F : Vec3 → ℝ) : ∫ v : Vec3, F (O v) = ∫ v, F v :=
  O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding F

lemma stdGas_iso (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (v : Vec3) : stdGas (O v) = stdGas v := by
  unfold stdGas maxwellian; rw [sub_zero, sub_zero, O.norm_map]

lemma linL_iso (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (k : Vec3 → ℝ) (v : Vec3) : linL stdGas (fun v => k (O v)) v = linL stdGas k (O v) := by
  have hv : ∀ w σ : Vec3, O (vPost v w σ) = vPost (O v) (O w) (O σ) := fun w σ => by
    unfold vPost; rw [map_add, map_smul, map_smul, map_add, ← _root_.map_sub, O.norm_map]
  have hw : ∀ w σ : Vec3, O (wPost v w σ) = wPost (O v) (O w) (O σ) := fun w σ => by
    unfold wPost; rw [_root_.map_sub, map_smul, map_smul, map_add, ← _root_.map_sub, O.norm_map]
  unfold linL
  congr 1
  rw [← vec_iso_integral O (fun w => ∫ σ : Sphere2, ‖O v - w‖ * stdGas w * collDiff k (O v) w σ.1 ∂sphereProb)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← sphere_iso_integral O (fun σ => ‖O v - O w‖ * stdGas (O w) * collDiff k (O v) (O w) σ)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [collDiff, hv, hw, stdGas_iso]
  rw [← _root_.map_sub, O.norm_map]

lemma WeakSol.iso {ζ χ : Vec3 → ℝ} (h : WeakSol ζ χ) (O : Vec3 ≃ₗᵢ[ℝ] Vec3) : WeakSol (fun v => ζ (O v)) (fun v => χ (O v)) := by
  obtain ⟨C, hC⟩ := h.gr
  have hang : ∀ v, ang (O v) = ang v := fun v => by unfold ang; rw [O.norm_map]
  obtain ⟨o1, o2, o3⟩ := h.orth
  refine ⟨h.cont.comp O.continuous, ⟨C, hC.meas.comp O.continuous.measurable, fun v => by rw [← hang]; exact hC.bd (O v)⟩, ⟨?_, fun i => ?_, ?_⟩,
    fun v => (linL_iso O χ v).trans (h.eq _)⟩
  · have h2 := vec_iso_integral O (fun w => stdGas w * χ w)
    simp only [stdGas_iso] at h2
    rw [h2, o1]
  · have hcoord : ∀ w : Vec3, (O.symm w) i = ∑ j : Fin 3, w j * (O (EuclideanSpace.single i 1)) j := fun w => by
      have h1 : (O.symm w) i = inner ℝ (EuclideanSpace.single i (1 : ℝ)) (O.symm w) := by simp [EuclideanSpace.inner_single_left]
      rw [h1, ← O.inner_map_map, O.apply_symm_apply, PiLp.inner_apply]
      simp
    have h2 := vec_iso_integral O (fun w => stdGas w * χ w * (O.symm w) i)
    simp only [stdGas_iso, O.symm_apply_apply] at h2
    rw [h2]
    simp only [hcoord, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have h3 : ∀ w : Vec3, stdGas w * χ w * (w j * (O (EuclideanSpace.single i 1)) j) = (O (EuclideanSpace.single i 1)) j * (stdGas w * χ w * w j) :=
        fun w => by ring
      simp only [h3]
      rw [integral_const_mul, o2 j, mul_zero]
    · intro j _
      have h3 := ((hC.mul (gr_coord j)).int (by norm_num)).mul_const ((O (EuclideanSpace.single i 1)) j)
      refine h3.congr (Eventually.of_forall fun w => ?_)
      simp only; ring
  · have h2 := vec_iso_integral O (fun w => stdGas w * χ w * ‖w‖ ^ 2)
    simp only [stdGas_iso, O.norm_map] at h2
    rw [h2, o3]

end DiffusionWaves
