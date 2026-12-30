-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasParTools

public import GasFollowsEuler.Steps.StripAux

public import GasFollowsEuler.Steps.MassCoordAux

import Mathlib

@[expose] public section

/-!
# The flux of the momentum parallel to the layers

`P = ∫ (ρ v₁ - j) v_i g dv` is zero for a Maxwellian, and it is bounded by the square root of the entropy production.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.StripTools

open scoped ENNReal Topology

/-- The flux `∫ (ρ v₁ - j) v_i g dv` of the momentum relative to the mean flow. -/
noncomputable def shearFlux (i : Fin 3) (g : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, (v 0 * dens g - massFlux g) * v i * g v

/-- The change of `v₁ v_i + w₁ w_i` in a collision. -/
noncomputable def shD (i : Fin 3) (v w σ : Vec3) : ℝ :=
  vPost v w σ 0 * vPost v w σ i + wPost v w σ 0 * wPost v w σ i - v 0 * v i - w 0 * w i

theorem shD_eq (i : Fin 3) (v w σ : Vec3) :
    shD i v w σ = ‖v - w‖ ^ 2 / 2 * (σ 0 * σ i) - (v 0 - w 0) * (v i - w i) / 2 := by
  simp only [shD, vPost, wPost, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coord_le_norm (i : Fin 3) (v : Vec3) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

theorem shD_abs (i : Fin 3) (v w : Vec3) (σ : Sphere2) : |shD i v w σ.1| ≤ ‖v - w‖ ^ 2 := by
  have h1 : ‖σ.1‖ = 1 := by simp
  have h2 := coord_le_norm 0 σ.1
  have h3 := coord_le_norm i σ.1
  have h4 := coord_le_norm 0 (v - w)
  have h5 := coord_le_norm i (v - w)
  rw [h1] at h2 h3
  rw [PiLp.sub_apply] at h4 h5
  have h6 : |σ.1 0 * σ.1 i| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ h2 (abs_nonneg _) h3
  have h7 : |(v 0 - w 0) * (v i - w i)| ≤ ‖v - w‖ ^ 2 := by
    rw [abs_mul, pow_two]; exact mul_le_mul h4 h5 (abs_nonneg _) (norm_nonneg _)
  rw [shD_eq]
  have h8 := abs_le.mp h6
  have h9 := abs_le.mp h7
  have h10 : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

theorem post_sub (v w : Vec3) (σ : Sphere2) : ‖vPost v w σ.1 - wPost v w σ.1‖ = ‖v - w‖ := by
  have h : vPost v w σ.1 - wPost v w σ.1 = ‖v - w‖ • σ.1 := by
    unfold vPost wPost
    module
  have h1 : ‖σ.1‖ = 1 := by simp
  rw [h, norm_smul, h1, mul_one, norm_norm]

/-! ### The mean over the sphere -/

theorem sphere_prod_zero {i : Fin 3} (hi : i ≠ 0) : ∫ σ : Sphere2, σ.1 0 * σ.1 i ∂sphereProb = 0 := by
  let O : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.piLpCongrRight 2
    (fun j : Fin 3 => if j = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
  have h0 : ∀ v : Vec3, (O v) 0 = -v 0 := fun v => by simp [O]
  have h1 : ∀ v : Vec3, (O v) i = v i := fun v => by simp [O, hi]
  have h := sphere_iso_integral O (fun v => v 0 * v i)
  simp only [h0, h1, neg_mul, integral_neg] at h
  linarith

theorem sphere_prod_int (i : Fin 3) : Integrable (fun σ : Sphere2 => σ.1 0 * σ.1 i) sphereProb := by
  have hc : Continuous (fun σ : Sphere2 => σ.1 0 * σ.1 i) := by fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem shD_mean {i : Fin 3} (hi : i ≠ 0) (v w : Vec3) :
    ∫ σ : Sphere2, shD i v w σ.1 ∂sphereProb = -((v 0 - w 0) * (v i - w i) / 2) := by
  simp only [shD_eq]
  rw [integral_sub ((sphere_prod_int i).const_mul _) (integrable_const _), integral_const_mul, sphere_prod_zero hi]
  simp

/-! ### Moments -/

section moments

variable {p W : ℝ} {g : Vec3 → ℝ}

theorem velAdm_int (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) {k : Vec3 → ℝ} (hk : Measurable k)
    (hkb : ∀ v, |k v| ≤ ang v ^ 2) : Integrable (fun v => k v * g v) volume := by
  refine Integrable.mono' ((integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul W) (by have := hg.meas; fun_prop) ?_
  filter_upwards [ae_decay hg.nonneg hW hg.bound] with v hv
  have h1 := ang_pos v
  have h2 : ang v ^ (-(p - 2)) = ang v ^ 2 * ang v ^ (-p) := by
    rw [show -(p - 2) = (2 : ℕ) + -p by push_cast; ring, Real.rpow_add h1, Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v), h2]
  calc |k v| * g v ≤ ang v ^ 2 * (W * ang v ^ (-p)) := mul_le_mul (hkb v) hv (hg.nonneg v) (by positivity)
    _ = _ := by ring

theorem coord_ang (i : Fin 3) (v : Vec3) : |v i| ≤ ang v := (coord_le_norm i v).trans (norm_le_ang v)

theorem coord_ang_sq (i : Fin 3) (v : Vec3) : |v i| ≤ ang v ^ 2 := by
  have h1 := coord_ang i v
  have h2 := one_le_ang v
  nlinarith

theorem coord_mul_ang (i j : Fin 3) (v : Vec3) : |v i * v j| ≤ ang v ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (coord_ang i v) (coord_ang j v) (abs_nonneg _) (ang_pos v).le

theorem shearFlux_eq (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) (i : Fin 3) :
    shearFlux i g = dens g * (∫ v : Vec3, v 0 * v i * g v) - massFlux g * ∫ v : Vec3, v i * g v := by
  have h1 := velAdm_int hp hW hg (k := fun v => v 0 * v i) (by fun_prop) (coord_mul_ang 0 i)
  have h2 := velAdm_int hp hW hg (k := fun v => v i) (by fun_prop) (coord_ang_sq i)
  unfold shearFlux
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h1.const_mul _) (h2.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

theorem pair_integral (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) (i : Fin 3) :
    ∫ q : Vec3 × Vec3, (q.1 0 - q.2 0) * (q.1 i - q.2 i) * (g q.1 * g q.2) ∂((volume : Measure Vec3).prod volume) =
      2 * shearFlux i g := by
  have h0 := velAdm_int hp hW hg (k := fun _ => 1) (by fun_prop) (fun v => by
    rw [abs_one]; exact one_le_pow₀ (one_le_ang v))
  have h1 := velAdm_int hp hW hg (k := fun v => v 0 * v i) (by fun_prop) (coord_mul_ang 0 i)
  have h2 := velAdm_int hp hW hg (k := fun v => v i) (by fun_prop) (coord_ang_sq i)
  have h3 := velAdm_int hp hW hg (k := fun v => v 0) (by fun_prop) (coord_ang_sq 0)
  have he : (fun q : Vec3 × Vec3 => (q.1 0 - q.2 0) * (q.1 i - q.2 i) * (g q.1 * g q.2)) = fun q =>
      ((q.1 0 * q.1 i * g q.1) * (1 * g q.2) + (1 * g q.1) * (q.2 0 * q.2 i * g q.2)) -
        ((q.1 0 * g q.1) * (q.2 i * g q.2) + (q.1 i * g q.1) * (q.2 0 * g q.2)) := by
    funext q; ring
  have i1 := h1.mul_prod h0
  have i2 := h0.mul_prod h1
  have i3 := h3.mul_prod h2
  have i4 := h2.mul_prod h3
  have j1 : Integrable (fun q : Vec3 × Vec3 => (q.1 0 * q.1 i * g q.1) * (1 * g q.2) + (1 * g q.1) * (q.2 0 * q.2 i * g q.2))
      ((volume : Measure Vec3).prod volume) := i1.add i2
  have j2 : Integrable (fun q : Vec3 × Vec3 => (q.1 0 * g q.1) * (q.2 i * g q.2) + (q.1 i * g q.1) * (q.2 0 * g q.2))
      ((volume : Measure Vec3).prod volume) := i3.add i4
  rw [he, integral_sub j1 j2, integral_add i1 i2, integral_add i3 i4,
    integral_prod_mul (fun v : Vec3 => v 0 * v i * g v) (fun v : Vec3 => 1 * g v),
    integral_prod_mul (fun v : Vec3 => 1 * g v) (fun v : Vec3 => v 0 * v i * g v),
    integral_prod_mul (fun v : Vec3 => v 0 * g v) (fun v : Vec3 => v i * g v),
    integral_prod_mul (fun v : Vec3 => v i * g v) (fun v : Vec3 => v 0 * g v), shearFlux_eq hp hW hg i]
  simp only [one_mul, dens, massFlux]
  ring

/-! ### Integrals over the collisions -/

theorem meas_shD (i : Fin 3) : Measurable (fun q : Coll => shD i q.1.1 q.1.2 q.2.1) := by
  unfold shD vPost wPost
  fun_prop

/-- `∫ |v - w|^{n+1} g g_*`. -/
noncomputable def speedInt (n : ℕ) (g : Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, cN q * ENNReal.ofReal (‖cV q - cW q‖ ^ n * (g (cV q) * g (cW q))) ∂collMeasure

theorem speedInt_post (n : ℕ) (hg : Measurable g) :
    ∫⁻ q, cN q * ENNReal.ofReal (‖cV q - cW q‖ ^ n * (g (cV' q) * g (cW' q))) ∂collMeasure = speedInt n g := by
  have h := exchange (Φ := fun a => ENNReal.ofReal (‖a.1.1 - a.1.2‖ ^ n * (g a.1.1 * g a.1.2))) (by fun_prop)
  unfold speedInt
  simp only at h
  rw [h]
  refine lintegral_congr fun q => ?_
  rw [show ‖cV' q - cW' q‖ = ‖cV q - cW q‖ from post_sub q.1.1 q.1.2 q.2]

/-- The bound for `speedInt`. -/
noncomputable def speedC (p W : ℝ) : ℝ≥0∞ :=
  8 * (ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
    (ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))))

theorem speedC_lt_top (hp : 6 < p) : speedC p W < ⊤ := by
  have h : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  have h1 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := W)) h
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) h1) h1

theorem ang_cube_int (hW : 0 ≤ W) (hg : VelAdm p W g) :
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 3 * g v) ≤ ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_decay hg.nonneg hW hg.bound] with v hv
  rw [← ENNReal.ofReal_mul hW]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := ang_pos v
  have h2 : ang v ^ (-(p - 3)) = ang v ^ 3 * ang v ^ (-p) := by
    rw [show -(p - 3) = (3 : ℕ) + -p by push_cast; ring, Real.rpow_add h1, Real.rpow_natCast]
  rw [h2]
  calc ang v ^ 3 * g v ≤ ang v ^ 3 * (W * ang v ^ (-p)) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

theorem speedInt_le {n : ℕ} (hn : n ≤ 2) (hW : 0 ≤ W) (hg : VelAdm p W g) : speedInt n g ≤ speedC p W := by
  have hm := hg.meas
  have hang : Measurable ang := measurable_ang
  have h1 : ∀ q : Coll, cN q * ENNReal.ofReal (‖cV q - cW q‖ ^ n * (g (cV q) * g (cW q))) ≤
      8 * ENNReal.ofReal (ang (cV q) ^ 3 * g (cV q)) * ENNReal.ofReal (ang (cW q) ^ 3 * g (cW q)) := by
    intro q
    have h2 := norm_sub_le_two_ang_mul (cV q) (cW q)
    have h3 := mul_nonneg (hg.nonneg (cV q)) (hg.nonneg (cW q))
    have h4 := one_le_ang (cV q)
    have h5 := one_le_ang (cW q)
    have h6 : 1 ≤ 2 * ang (cV q) * ang (cW q) := by nlinarith
    have h7 : 0 ≤ ang (cV q) ^ 3 * g (cV q) := mul_nonneg (by positivity) (hg.nonneg _)
    rw [cN, ← ENNReal.ofReal_mul (norm_nonneg _), show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : ‖cV q - cW q‖ ^ (n + 1) ≤ (2 * ang (cV q) * ang (cW q)) ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans (pow_le_pow_right₀ h6 (by omega))
    calc ‖cV q - cW q‖ * (‖cV q - cW q‖ ^ n * (g (cV q) * g (cW q))) = ‖cV q - cW q‖ ^ (n + 1) * (g (cV q) * g (cW q)) := by ring
      _ ≤ (2 * ang (cV q) * ang (cW q)) ^ 3 * (g (cV q) * g (cW q)) := mul_le_mul_of_nonneg_right h8 h3
      _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  rw [iter2 (Φ := fun a => 8 * ENNReal.ofReal (ang a.1 ^ 3 * g a.1) * ENNReal.ofReal (ang a.2 ^ 3 * g a.2)) (by fun_prop)]
  have h6 : Measurable fun v : Vec3 => ENNReal.ofReal (ang v ^ 3 * g v) := by fun_prop
  simp_rw [lintegral_const_mul _ h6]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have h9 := ang_cube_int hW hg
  unfold speedC
  gcongr

theorem shD_le_cN (i : Fin 3) (q : Coll) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal |shD i q.1.1 q.1.2 q.2.1 * a| ≤ cN q * ENNReal.ofReal (‖cV q - cW q‖ ^ 1 * a) := by
  rw [cN, ← ENNReal.ofReal_mul (norm_nonneg _), abs_mul, abs_of_nonneg ha]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |shD i q.1.1 q.1.2 q.2.1| * a ≤ ‖q.1.1 - q.1.2‖ ^ 2 * a := mul_le_mul_of_nonneg_right (shD_abs i _ _ _) ha
    _ = _ := by simp only [cV, cW]; ring

theorem int_pre (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) (i : Fin 3) :
    Integrable (fun q : Coll => shD i q.1.1 q.1.2 q.2.1 * (g (cV q) * g (cW q))) collMeasure := by
  have hm := hg.meas
  refine ⟨((meas_shD i).mul (by fun_prop)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun q => ?_) ((speedInt_le (n := 1) (by norm_num) hW hg).trans_lt (speedC_lt_top hp))
  rw [Real.enorm_eq_ofReal_abs]
  exact shD_le_cN i q (mul_nonneg (hg.nonneg _) (hg.nonneg _))

theorem int_post (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) (i : Fin 3) :
    Integrable (fun q : Coll => shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q))) collMeasure := by
  have hm := hg.meas
  refine ⟨((meas_shD i).mul (by fun_prop)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ((lintegral_mono fun q => ?_).trans (speedInt_post 1 hm).le)
    ((speedInt_le (n := 1) (by norm_num) hW hg).trans_lt (speedC_lt_top hp))
  rw [Real.enorm_eq_ofReal_abs]
  exact shD_le_cN i q (mul_nonneg (hg.nonneg _) (hg.nonneg _))

theorem integral_pre (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) {i : Fin 3} (hi : i ≠ 0) :
    ∫ q : Coll, shD i q.1.1 q.1.2 q.2.1 * (g (cV q) * g (cW q)) ∂collMeasure = -shearFlux i g := by
  rw [integral_prod _ (int_pre hp hW hg i)]
  have h1 : ∀ a : Vec3 × Vec3, ∫ σ : Sphere2, shD i (a, σ).1.1 (a, σ).1.2 (a, σ).2.1 * (g (cV (a, σ)) * g (cW (a, σ))) ∂sphereProb =
      -(1 / 2) * ((a.1 0 - a.2 0) * (a.1 i - a.2 i) * (g a.1 * g a.2)) := fun a => by
    simp only [cV, cW]
    rw [integral_mul_const, shD_mean hi]
    ring
  simp only [h1]
  rw [integral_const_mul, pair_integral hp hW hg i]
  ring

theorem integral_post (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) (i : Fin 3) :
    ∫ q : Coll, shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q)) ∂collMeasure =
      -∫ q : Coll, shD i q.1.1 q.1.2 q.2.1 * (g (cV q) * g (cW q)) ∂collMeasure := by
  have hm := hg.meas
  let K : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' =>
    ‖v - w‖⁻¹ * ((v' 0 * v' i + w' 0 * w' i - v 0 * v i - w 0 * w i) * (g v * g w))
  have hK : Measurable (fun a : (Vec3 × Vec3) × (Vec3 × Vec3) => K a.1.1 a.1.2 a.2.1 a.2.2) := by
    unfold K; fun_prop
  have h1 : ∀ q : Coll, ‖q.1.1 - q.1.2‖ * K q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) =
      shD i q.1.1 q.1.2 q.2.1 * (g (cV q) * g (cW q)) := fun q => by
    change ‖q.1.1 - q.1.2‖ * (‖q.1.1 - q.1.2‖⁻¹ * (shD i q.1.1 q.1.2 q.2.1 * (g (cV q) * g (cW q)))) = _
    by_cases h : ‖q.1.1 - q.1.2‖ = 0
    · have h2 := shD_abs i q.1.1 q.1.2 q.2
      rw [h] at h2
      have h3 : shD i q.1.1 q.1.2 q.2.1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using h2) (abs_nonneg _))
      rw [h3, h]; simp
    · rw [mul_inv_cancel_left₀ h]
  have h2 : ∀ q : Coll, ‖q.1.1 - q.1.2‖ * K (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2 =
      -(shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q))) := fun q => by
    simp only [K]
    rw [post_sub]
    by_cases h : ‖q.1.1 - q.1.2‖ = 0
    · have h2 := shD_abs i q.1.1 q.1.2 q.2
      rw [h] at h2
      have h3 : shD i q.1.1 q.1.2 q.2.1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using h2) (abs_nonneg _))
      rw [h3, h]; simp
    · rw [mul_inv_cancel_left₀ h]
      simp only [shD, cV', cW']
      ring
  have h3 := collision_exchange_integral K hK (by simp only [h1]; exact int_pre hp hW hg i)
  simp only [h1, h2, integral_neg] at h3
  linarith

theorem shearFlux_sym (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) {i : Fin 3} (hi : i ≠ 0) :
    shearFlux i g = 1 / 2 * ∫ q : Coll, shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q) - g (cV q) * g (cW q)) ∂collMeasure := by
  have h1 : ∀ q : Coll, shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q) - g (cV q) * g (cW q)) =
      shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q)) - shD i q.1.1 q.1.2 q.2.1 * (g (cV q) * g (cW q)) := fun q => mul_sub _ _ _
  simp only [h1]
  rw [integral_sub (int_post hp hW hg i) (int_pre hp hW hg i), integral_post hp hW hg i, integral_pre hp hW hg hi]
  ring

theorem shD_young (hg0 : ∀ v, 0 ≤ g v) (i : Fin 3) {lam : ℝ} (hlam : 0 < lam) (q : Coll) :
    ENNReal.ofReal |shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q) - g (cV q) * g (cW q))| ≤
      (ENNReal.ofReal (lam / 4) * (cN q * ENNReal.ofReal (‖cV q - cW q‖ ^ 2 * (g (cV q) * g (cW q)))) +
        ENNReal.ofReal (lam / 4) * (cN q * ENNReal.ofReal (‖cV q - cW q‖ ^ 2 * (g (cV' q) * g (cW' q))))) +
      ENNReal.ofReal (1 / (2 * lam)) * (cN q * dissipTerm (g (cV q) * g (cW q)) (g (cV' q) * g (cW' q))) := by
  set y := g (cV q) * g (cW q)
  set z := g (cV' q) * g (cW' q)
  have hy : 0 ≤ y := mul_nonneg (hg0 _) (hg0 _)
  have hz : 0 ≤ z := mul_nonneg (hg0 _) (hg0 _)
  set u := ‖cV q - cW q‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have h1 : |shD i q.1.1 q.1.2 q.2.1| ≤ u ^ 2 := shD_abs i _ _ _
  rcases hu0.eq_or_lt with h0 | h0
  · rw [← h0] at h1
    have h3 : shD i q.1.1 q.1.2 q.2.1 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using h1) (abs_nonneg _))
    rw [h3]; simp
  have h2 := amgm (mul_pos hlam h0) hy hz
  have hN : cN q = ENNReal.ofReal u := rfl
  calc ENNReal.ofReal |shD i q.1.1 q.1.2 q.2.1 * (z - y)| ≤ ENNReal.ofReal (u * (u * |z - y|)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, ← mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = ENNReal.ofReal u * (ENNReal.ofReal u * ENNReal.ofReal |z - y|) := by
        rw [ENNReal.ofReal_mul hu0, ENNReal.ofReal_mul hu0]
    _ ≤ ENNReal.ofReal u * (ENNReal.ofReal u * (ENNReal.ofReal (lam * u / 4) * (ENNReal.ofReal y + ENNReal.ofReal z) +
          ENNReal.ofReal (1 / (2 * (lam * u))) * dissipTerm y z)) := by gcongr
    _ = _ := by
        have e1 : ENNReal.ofReal u * ENNReal.ofReal (lam * u / 4) = ENNReal.ofReal (lam / 4) * ENNReal.ofReal (u ^ 2) := by
          rw [← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        have e2 : ENNReal.ofReal u * ENNReal.ofReal (1 / (2 * (lam * u))) = ENNReal.ofReal (1 / (2 * lam)) := by
          rw [← ENNReal.ofReal_mul hu0]; congr 1; field_simp
        rw [hN, ENNReal.ofReal_mul (sq_nonneg u), ENNReal.ofReal_mul (sq_nonneg u), mul_add, ← mul_assoc (ENNReal.ofReal u) (ENNReal.ofReal (lam * u / 4)),
          ← mul_assoc (ENNReal.ofReal u) (ENNReal.ofReal (1 / (2 * (lam * u)))), e1, e2]
        ring

end moments

/-- **The flux of the momentum and the entropy production.** -/
theorem shearFlux_young {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {i : Fin 3} (hi : i ≠ 0) :
    ∃ A > (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ k > (0 : ℝ),
      ENNReal.ofReal |shearFlux i g| ≤ ENNReal.ofReal (A / k) + ENNReal.ofReal k * entProd g := by
  have hC := speedC_lt_top (p := p) (W := W) hp
  refine ⟨(speedC p W).toReal + 1, by positivity, ?_⟩
  intro g hg k hk
  have hm := hg.meas
  have hlam : 0 < k⁻¹ := inv_pos.2 hk
  have h1 : (∫⁻ q : Coll, ENNReal.ofReal |shD i q.1.1 q.1.2 q.2.1 * (g (cV' q) * g (cW' q) - g (cV q) * g (cW q))| ∂collMeasure) ≤
      ENNReal.ofReal (k⁻¹ / 4) * speedInt 2 g + ENNReal.ofReal (k⁻¹ / 4) * speedInt 2 g +
        ENNReal.ofReal (1 / (2 * k⁻¹)) * (4 * entProd g) := by
    refine (lintegral_mono fun q => shD_young hg.nonneg i hlam q).trans ?_
    rw [lint_add (by fun_prop), lint_add (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, entProd_eq hm, speedInt_post 2 hm]
    rfl
  rw [consts hlam] at h1
  have h2 := speedInt_le (n := 2) le_rfl hW hg
  rw [shearFlux_sym hp hW hg hi, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs (∫ q : Coll, _ ∂collMeasure)]
  calc _ ≤ ENNReal.ofReal |(1 / 2 : ℝ)| * (ENNReal.ofReal (k⁻¹ / 2) * speedC p W + ENNReal.ofReal (2 / k⁻¹) * entProd g) := by
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        simp only [Real.enorm_eq_ofReal_abs]
        exact h1.trans (by gcongr)
    _ = ENNReal.ofReal (k⁻¹ / 4) * speedC p W + ENNReal.ofReal k * entProd g := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        congr 3
        · ring
        · rw [div_inv_eq_mul]; ring
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        have h3 : 0 ≤ (speedC p W).toReal := ENNReal.toReal_nonneg
        calc ENNReal.ofReal (k⁻¹ / 4) * speedC p W = ENNReal.ofReal (k⁻¹ / 4) * ENNReal.ofReal (speedC p W).toReal := by
              rw [ENNReal.ofReal_toReal hC.ne]
          _ = ENNReal.ofReal (k⁻¹ / 4 * (speedC p W).toReal) := (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [div_eq_mul_inv ((speedC p W).toReal + 1)]
              nlinarith [mul_nonneg hlam.le h3]

end DiffusionWaves
