-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.ViscosityDefs
public import DiffusionWaves.Kinetic.GasParExists
public import DiffusionWaves.Kinetic.GasParUnique
public import DiffusionWaves.Kinetic.GasParSymm

public import GasFollowsEuler.Steps.ErrDenseAux

public import GasFollowsEuler.Steps.CorrLinearAux

public import GasFollowsEuler.Steps.LinInverseAuxB

public import GasFollowsEuler.Steps.CitedRegularity

import Mathlib.Tactic

@[expose] public section

/-!
# The collision operator for functions with the weight `⟨v⟩^{-4}`

The bilinear operator `Γ` as an explicit integral, its bilinearity, and its bound in weighted `L²` spaces.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The square root of the Maxwellian -/

lemma sM_pos (v : Vec3) : 0 < sM v := Real.sqrt_pos.mpr (CorrAux.stdGas_pos v)

lemma sM_sq (v : Vec3) : sM v * sM v = stdGas v := Real.mul_self_sqrt (CorrAux.stdGas_pos v).le

lemma continuous_sM : Continuous sM := CorrAux.continuous_stdGas.sqrt

lemma measurable_sM : Measurable sM := continuous_sM.measurable

lemma sM_post (v w : Vec3) (σ : Sphere2) : sM (vPost v w σ.1) * sM (wPost v w σ.1) = sM v * sM w := by
  unfold sM
  rw [← Real.sqrt_mul (CorrAux.stdGas_pos _).le, ← Real.sqrt_mul (CorrAux.stdGas_pos _).le]
  congr 1
  exact maxwellian_mul_post 1 1 0 v w σ

lemma sM_eq : ∃ κ > (0 : ℝ), ∀ v, sM v = κ * maxwellian 1 0 2 v := by
  refine ⟨Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) / (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2), by positivity, fun v => ?_⟩
  have h2 : (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2) ≠ 0 := by positivity
  unfold sM stdGas maxwellian
  simp only [sub_zero, one_mul, mul_one]
  rw [Real.sqrt_mul (by positivity)]
  have e : Real.sqrt (Real.exp (-‖v‖ ^ 2 / 2)) = Real.exp (-‖v‖ ^ 2 / (2 * 2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

/-- `⟨v⟩^k M^{1/2}` is bounded. -/
lemma sM_bd (k : ℕ) : ∃ K > (0 : ℝ), ∀ v, ang v ^ k * sM v ≤ K := by
  obtain ⟨κ, hκ, he⟩ := sM_eq
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound (k : ℝ) 1 2 0 (by positivity) one_pos two_pos
  refine ⟨κ * K, by positivity, fun v => ?_⟩
  have := hb v
  rw [Real.rpow_natCast] at this
  rw [he]
  calc _ = κ * (ang v ^ k * maxwellian 1 0 2 v) := by ring
    _ ≤ _ := by gcongr

lemma sM_int (k : ℕ) : Integrable (fun v => ang v ^ k * sM v) := by
  obtain ⟨κ, hκ, he⟩ := sM_eq
  refine ((CorrAux.maxwellian_moment (k : ℝ) (by positivity) one_pos two_pos 0).const_mul κ).congr
    (Eventually.of_forall fun v => ?_)
  simp only
  rw [he, Real.rpow_natCast]
  ring

lemma measurable_ang : Measurable ang := CorrAux.continuous_ang.measurable

lemma int_ang_inv {k : ℕ} (hk : 4 ≤ k) : Integrable (fun v : Vec3 => (ang v ^ k)⁻¹) := by
  have h3 : (3 : ℝ) < k := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine (integrable_ang_rpow_neg h3).congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [Real.rpow_neg (ang_pos v).le, Real.rpow_natCast]

/-! ### Two classes of functions -/

/-- `h` is measurable and `|h| ≤ A ⟨v⟩^{-4}`. -/
structure Dc (A : ℝ) (h : Vec3 → ℝ) : Prop where
  meas : Measurable h
  bd : ∀ v, |h v| ≤ A * (ang v ^ 4)⁻¹

lemma Dc.nonneg {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) : 0 ≤ A := by
  have h1 := (abs_nonneg _).trans (H.bd 0)
  have h2 : 0 < (ang (0 : Vec3) ^ 4)⁻¹ := by have := ang_pos (0 : Vec3); positivity
  exact nonneg_of_mul_nonneg_left h1 h2

lemma ang4_inv_le (v : Vec3) : (ang v ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_ang v))

lemma Dc.le {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (v : Vec3) : |h v| ≤ A :=
  (H.bd v).trans (mul_le_of_le_one_right H.nonneg (ang4_inv_le v))

lemma Dc.mono {A B : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (hAB : A ≤ B) : Dc B h :=
  ⟨H.meas, fun v => (H.bd v).trans (mul_le_mul_of_nonneg_right hAB (by have := ang_pos v; positivity))⟩

lemma Dc.add {A B : ℝ} {h k : Vec3 → ℝ} (H : Dc A h) (K : Dc B k) : Dc (A + B) (fun v => h v + k v) :=
  ⟨H.meas.add K.meas, fun v => (abs_add_le _ _).trans ((add_le_add (H.bd v) (K.bd v)).trans (le_of_eq (by ring)))⟩

lemma Dc.sub {A B : ℝ} {h k : Vec3 → ℝ} (H : Dc A h) (K : Dc B k) : Dc (A + B) (fun v => h v - k v) :=
  ⟨H.meas.sub K.meas, fun v => (abs_sub _ _).trans ((add_le_add (H.bd v) (K.bd v)).trans (le_of_eq (by ring)))⟩

lemma Dc.smul {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (c : ℝ) : Dc (|c| * A) (fun v => c * h v) :=
  ⟨H.meas.const_mul c, fun v => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.bd v) (abs_nonneg c)⟩

lemma dc_sM : ∃ K > (0 : ℝ), Dc K sM := by
  obtain ⟨K, hK, h⟩ := sM_bd 4
  refine ⟨K, hK, measurable_sM, fun v => ?_⟩
  have h4 : 0 < ang v ^ 4 := pow_pos (ang_pos v) 4
  rw [abs_of_pos (sM_pos v), ← div_eq_mul_inv, le_div_iff₀ h4]
  linarith [h v]

/-- `∫ ⟨v⟩^m h² dv` with values in `[0, ∞]`. -/
noncomputable def nn (m : ℕ) (h : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (ang v ^ m * h v ^ 2)

/-! ### The operator `Γ` as an explicit integral -/

/-- `∫ |v - w| M^{1/2}(w) h₁(v') h₂(w') dσ dw`. -/
noncomputable def gp (h₁ h₂ : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * sM w * (h₁ (vPost v w σ.1) * h₂ (wPost v w σ.1)) ∂sphereProb

/-- `∫ |v - w| M^{1/2}(w) h(w) dw`. -/
noncomputable def ls (h : Vec3 → ℝ) (v : Vec3) : ℝ := ∫ w : Vec3, ‖v - w‖ * sM w * h w

lemma Qplus_gp (h₁ h₂ : Vec3 → ℝ) (v : Vec3) :
    Qplus (fun w => sM w * h₁ w) (fun w => sM w * h₂ w) v = sM v * gp h₁ h₂ v := by
  unfold Qplus gp
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  linear_combination ‖v - w‖ * h₁ (vPost v w σ.1) * h₂ (wPost v w σ.1) * sM_post v w σ

lemma nu_ls (h : Vec3 → ℝ) (v : Vec3) : nu (fun w => sM w * h w) v = ls h v := by
  unfold nu ls
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  ring

lemma gp_symm (h₁ h₂ : Vec3 → ℝ) (v : Vec3) : gp h₂ h₁ v = gp h₁ h₂ v := by
  have h := LinInv.Qplus_symm (fun w => sM w * h₁ w) (fun w => sM w * h₂ w) v
  rw [Qplus_gp, Qplus_gp] at h
  exact mul_left_cancel₀ (sM_pos v).ne' h

lemma Gam_eq (h₁ h₂ : Vec3 → ℝ) (v : Vec3) :
    Gam h₁ h₂ v = gp h₁ h₂ v - (h₁ v * ls h₂ v + h₂ v * ls h₁ v) / 2 := by
  have hs := (sM_pos v).ne'
  unfold Gam Qbilin
  rw [Qplus_gp, Qplus_gp, nu_ls, nu_ls, gp_symm]
  field_simp
  ring

lemma Lop_eq (h : Vec3 → ℝ) (v : Vec3) : Lop h v = 2 * Gam sM h v := by
  unfold Lop Gam
  have e : (fun w => sM w * sM w) = stdGas := funext sM_sq
  rw [e]
  ring

lemma Gam_symm (h₁ h₂ : Vec3 → ℝ) (v : Vec3) : Gam h₂ h₁ v = Gam h₁ h₂ v := by
  rw [Gam_eq, Gam_eq, gp_symm]
  ring

/-! ### Integrability -/

lemma dist_le (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := norm_sub_le_two_ang_mul v w

lemma ker_int (v : Vec3) : Integrable (fun w => ‖v - w‖ * sM w) := by
  refine ((sM_int 1).const_mul (2 * ang v)).mono' ((by fun_prop : Measurable fun w => ‖v - w‖).mul
    measurable_sM).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have h1 := sM_pos w
  rw [Real.norm_of_nonneg (by positivity), pow_one]
  calc _ ≤ 2 * ang v * ang w * sM w := by gcongr; exact dist_le v w
    _ = _ := by ring

lemma ker_le : ∃ C > (0 : ℝ), ∀ v, (∫⁻ w, ENNReal.ofReal (‖v - w‖ * sM w)) ≤ ENNReal.ofReal (C * ang v) := by
  have h0 : 0 ≤ ∫ v, ang v ^ 1 * sM v := integral_nonneg fun v => by have := ang_pos v; have := sM_pos v; positivity
  refine ⟨2 * (∫ v, ang v ^ 1 * sM v) + 1, by positivity, fun v => ?_⟩
  have hv := ang_pos v
  rw [← ofReal_integral_eq_lintegral_ofReal (ker_int v) (Eventually.of_forall fun w => by
    have := sM_pos w
    positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∫ w, 2 * ang v * (ang w ^ 1 * sM w) := by
        refine integral_mono (ker_int v) ((sM_int 1).const_mul (2 * ang v)) fun w => ?_
        have h1 := sM_pos w
        simp only [pow_one]
        calc _ ≤ 2 * ang v * ang w * sM w := by gcongr; exact dist_le v w
          _ = _ := by ring
    _ = 2 * (∫ v, ang v ^ 1 * sM v) * ang v := by rw [integral_const_mul]; ring
    _ ≤ _ := by nlinarith

lemma meas_vP (v : Vec3) : Measurable (fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1) := by unfold vPost; fun_prop

lemma meas_wP (v : Vec3) : Measurable (fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1) := by unfold wPost; fun_prop

lemma gpI_int {A B : ℝ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Dc A h₁) (H₂ : Dc B h₂) (v : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * sM p.1 * (h₁ (vPost v p.1 p.2.1) * h₂ (wPost v p.1 p.2.1)))
      (volume.prod sphereProb) := by
  have hm : Measurable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * sM p.1) :=
    (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul (measurable_sM.comp measurable_fst)
  refine (((ker_int v).comp_fst sphereProb).mul_const (A * B)).mono'
    (hm.mul ((H₁.meas.comp (meas_vP v)).mul (H₂.meas.comp (meas_wP v)))).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have h1 := sM_pos p.1
  have := H₁.nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_mul (h₁ _), abs_of_nonneg (by positivity : 0 ≤ ‖v - p.1‖ * sM p.1)]
  gcongr
  · exact H₁.le _
  · exact H₂.le _

lemma gp_prod {A B : ℝ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Dc A h₁) (H₂ : Dc B h₂) (v : Vec3) :
    gp h₁ h₂ v = ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * sM p.1 * (h₁ (vPost v p.1 p.2.1) * h₂ (wPost v p.1 p.2.1))
      ∂(volume.prod sphereProb) := by
  rw [integral_prod _ (gpI_int H₁ H₂ v)]
  rfl

lemma lsI_int {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (v : Vec3) : Integrable (fun w => ‖v - w‖ * sM w * h w) := by
  refine ((ker_int v).mul_const A).mono' (((by fun_prop : Measurable fun w => ‖v - w‖).mul
    measurable_sM).mul H.meas).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have h1 := sM_pos w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖ * sM w)]
  gcongr
  exact H.le _

lemma gp_add_left {A B D : ℝ} {h₁ h₂ k : Vec3 → ℝ} (H₁ : Dc A h₁) (H₂ : Dc B h₂) (K : Dc D k) (v : Vec3) :
    gp (fun w => h₁ w + h₂ w) k v = gp h₁ k v + gp h₂ k v := by
  rw [gp_prod (H₁.add H₂) K, gp_prod H₁ K, gp_prod H₂ K, ← integral_add (gpI_int H₁ K v) (gpI_int H₂ K v)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

lemma ls_add {A B : ℝ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Dc A h₁) (H₂ : Dc B h₂) (v : Vec3) :
    ls (fun w => h₁ w + h₂ w) v = ls h₁ v + ls h₂ v := by
  unfold ls
  rw [← integral_add (lsI_int H₁ v) (lsI_int H₂ v)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

lemma Gam_add_left {A B D : ℝ} {h₁ h₂ k : Vec3 → ℝ} (H₁ : Dc A h₁) (H₂ : Dc B h₂) (K : Dc D k) (v : Vec3) :
    Gam (fun w => h₁ w + h₂ w) k v = Gam h₁ k v + Gam h₂ k v := by
  rw [Gam_eq, Gam_eq, Gam_eq, gp_add_left H₁ H₂ K, ls_add H₁ H₂]
  ring

/-- The expansion of the quadratic form. -/
lemma Gam_square {A B : ℝ} {h₁ h₂ : Vec3 → ℝ} (H₁ : Dc A h₁) (H₂ : Dc B h₂) (v : Vec3) :
    Gam (fun w => h₁ w + h₂ w) (fun w => h₁ w + h₂ w) v = Gam h₁ h₁ v + 2 * Gam h₁ h₂ v + Gam h₂ h₂ v := by
  rw [Gam_add_left H₁ H₂ (H₁.add H₂), Gam_symm (fun w => h₁ w + h₂ w) h₁, Gam_symm (fun w => h₁ w + h₂ w) h₂,
    Gam_add_left H₁ H₂ H₁, Gam_add_left H₁ H₂ H₂, Gam_symm h₁ h₂]
  ring

/-! ### The bound in weighted `L²` spaces -/

lemma ofReal_sq_abs (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The Cauchy-Schwarz inequality with a weight. -/
lemma cs_weight {α : Type*} [MeasurableSpace α] {μ : Measure α} {a u : α → ℝ} (ha : Measurable a) (hu : Measurable u)
    (h0 : ∀ x, 0 ≤ a x) :
    (∫⁻ x, ‖a x * u x‖ₑ ∂μ) ^ 2 ≤ (∫⁻ x, ENNReal.ofReal (a x) ∂μ) * ∫⁻ x, ENNReal.ofReal (a x * u x ^ 2) ∂μ := by
  have h := lintegral_mul_sq_le (μ := μ) (a := fun x => ENNReal.ofReal (Real.sqrt (a x)))
    (b := fun x => ENNReal.ofReal (Real.sqrt (a x)) * ‖u x‖ₑ) (by fun_prop) (by fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (h0 x), eNorm_mul,
      Real.eNorm_eq_ofReal_abs (a x), abs_of_nonneg (h0 x)]
  · congr 1
    · refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (h0 x)]
    · refine lintegral_congr fun x => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (h0 x), ← ofReal_sq_abs,
        ← ENNReal.ofReal_mul (h0 x)]

lemma gp_point : ∃ C > (0 : ℝ), ∀ (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ → ∀ v,
    ENNReal.ofReal (gp h₁ h₂ v ^ 2) ≤ ENNReal.ofReal (C * ang v) * ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (sM w * (h₁ (vPost v w σ.1) * h₂ (wPost v w σ.1)) ^ 2) ∂sphereProb := by
  obtain ⟨C, hC, hk⟩ := ker_le
  refine ⟨C, hC, fun h₁ h₂ m₁ m₂ v => ?_⟩
  have hm : Measurable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * sM p.1) :=
    (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul (measurable_sM.comp measurable_fst)
  have hu : Measurable (fun p : Vec3 × Sphere2 => h₁ (vPost v p.1 p.2.1) * h₂ (wPost v p.1 p.2.1)) :=
    (m₁.comp (meas_vP v)).mul (m₂.comp (meas_wP v))
  have h0 : ∀ p : Vec3 × Sphere2, 0 ≤ ‖v - p.1‖ * sM p.1 := fun p => mul_nonneg (norm_nonneg _) (sM_pos _).le
  have h1 : ‖gp h₁ h₂ v‖ₑ ≤ ∫⁻ p : Vec3 × Sphere2, ‖‖v - p.1‖ * sM p.1 * (h₁ (vPost v p.1 p.2.1) *
      h₂ (wPost v p.1 p.2.1))‖ₑ ∂(volume.prod sphereProb) := by
    have hmu : Measurable (fun p : Vec3 × Sphere2 => ‖‖v - p.1‖ * sM p.1 * (h₁ (vPost v p.1 p.2.1) *
      h₂ (wPost v p.1 p.2.1))‖ₑ) := (hm.mul hu).eNorm
    unfold gp
    rw [lintegral_prod _ hmu.aemeasurable]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
    exact eNorm_integral_le_lintegral_eNorm _
  rw [ofReal_sq_abs]
  refine (pow_le_pow_left h1 2).trans ((cs_weight hm hu h0).trans ?_)
  have hm2 : Measurable (fun p : Vec3 × Sphere2 => ENNReal.ofReal (‖v - p.1‖ * sM p.1 * (h₁ (vPost v p.1 p.2.1) *
      h₂ (wPost v p.1 p.2.1)) ^ 2)) := (hm.mul (hu.pow_const 2)).ennreal_ofReal
  refine mul_le_mul' ?_ (le_of_eq ?_)
  · rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact hk v
  · rw [lintegral_prod _ hm2.aemeasurable]
    refine lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

/-- The gain part. -/
lemma gp_sq (n : ℕ) (hn : n ≤ 2) : ∃ C > (0 : ℝ), ∀ (A : ℝ) (h₁ h₂ : Vec3 → ℝ), Dc A h₁ → Measurable h₂ →
    (∫⁻ v, ENNReal.ofReal (ang v ^ (n + 1) * (gp h₁ h₂ v / ang v) ^ 2)) ≤ ENNReal.ofReal (C * A ^ 2) * nn (n + 1) h₂ := by
  obtain ⟨C, hC, hp⟩ := gp_point
  obtain ⟨K, hK, hsK⟩ := sM_bd 0
  simp only [pow_zero, one_mul] at hsK
  have hI := int_ang_inv (k := 5) (by norm_num)
  have hI0 : 0 ≤ ∫ v : Vec3, (ang v ^ 5)⁻¹ := integral_nonneg fun v => by have := ang_pos v; positivity
  refine ⟨C * (2 * K * (∫ v : Vec3, (ang v ^ 5)⁻¹) + 1), by positivity, fun A h₁ h₂ H₁ m₂ => ?_⟩
  have hA := H₁.nonneg
  set F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w v' w' =>
    ENNReal.ofReal (ang v ^ n * (sM w * (h₁ v' * h₂ w') ^ 2)) with hF
  have hFm : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) := by
    refine Measurable.ennreal_ofReal ?_
    exact ((measurable_ang.comp (measurable_fst.comp measurable_fst)).pow_const n).mul
      ((measurable_sM.comp (measurable_snd.comp measurable_fst)).mul
        (((H₁.meas.comp (measurable_fst.comp measurable_snd)).mul (m₂.comp (measurable_snd.comp measurable_snd))).pow_const 2))
  have s1 : (∫⁻ v, ENNReal.ofReal (ang v ^ (n + 1) * (gp h₁ h₂ v / ang v) ^ 2)) ≤ ENNReal.ofReal C *
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have hv := ang_pos v
    have e1 : ang v ^ (n + 1) * (gp h₁ h₂ v / ang v) ^ 2 = ang v ^ n / ang v * gp h₁ h₂ v ^ 2 := by
      field_simp
      ring
    rw [e1, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (hp h₁ h₂ H₁.meas m₂ v) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show ang v ^ n / ang v * (C * ang v) = C * ang v ^ n by field_simp, ENNReal.ofReal_mul hC.le, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun σ => ?_
    simp only [hF]
    rw [ENNReal.ofReal_mul (p := ang v ^ n) (by positivity)]
    ring
  rw [collision_exchange_lintegral F hFm] at s1
  refine s1.trans ?_
  have s2 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (2 * K * A ^ 2 * (ang v ^ 5)⁻¹) * ENNReal.ofReal (ang w ^ (n + 1) * h₂ w ^ 2) := by
    refine lintegral_mono fun v => lintegral_mono fun w => ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * K * A ^ 2 * (ang v ^ 5)⁻¹) *
      ENNReal.ofReal (ang w ^ (n + 1) * h₂ w ^ 2)) fun σ => ?_).trans (by simp)
    have hv := ang_pos v
    have hw := ang_pos w
    have hv1 := one_le_ang v
    simp only [hF]
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 := dist_le v w
    have b2 : ang (vPost v w σ.1) ^ n ≤ (ang v * ang w) ^ n := pow_le_pow_left₀ (ang_pos _).le (CorrAux.ang_vPost_le v w σ) n
    have b3 : h₁ v ^ 2 ≤ A ^ 2 * ((ang v ^ 4)⁻¹) ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H₁.bd v) 2
    have b4 := hsK (wPost v w σ.1)
    have b5 := sM_pos (wPost v w σ.1)
    have b6 : ang v ^ (n + 1) * ((ang v ^ 4)⁻¹) ^ 2 ≤ (ang v ^ 5)⁻¹ := by
      have h8 : ang v ^ (n + 1) * ang v ^ 5 ≤ ang v ^ 8 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hv1 (by omega)
      calc _ = ang v ^ (n + 1) * ang v ^ 5 * ((ang v ^ 8)⁻¹ * (ang v ^ 5)⁻¹) := by field_simp
        _ ≤ ang v ^ 8 * ((ang v ^ 8)⁻¹ * (ang v ^ 5)⁻¹) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 2 * ang v * ang w * ((ang v * ang w) ^ n * (K * (A ^ 2 * ((ang v ^ 4)⁻¹) ^ 2 * h₂ w ^ 2))) := by
          rw [mul_pow (h₁ v)]
          have := ang_pos (vPost v w σ.1)
          gcongr
      _ = 2 * K * A ^ 2 * (ang v ^ (n + 1) * ((ang v ^ 4)⁻¹) ^ 2) * (ang w ^ (n + 1) * h₂ w ^ 2) := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have hmw : Measurable (fun w => ENNReal.ofReal (ang w ^ (n + 1) * h₂ w ^ 2)) :=
    ((measurable_ang.pow_const _).mul (m₂.pow_const 2)).ennreal_ofReal
  have s3 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (2 * K * A ^ 2 * (ang v ^ 5)⁻¹) *
      ENNReal.ofReal (ang w ^ (n + 1) * h₂ w ^ 2)) = ENNReal.ofReal (2 * K * A ^ 2 * ∫ v : Vec3, (ang v ^ 5)⁻¹) * nn (n + 1) h₂ := by
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_mul_const _ (by have := measurable_ang; fun_prop)]
    congr 1
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (Eventually.of_forall fun v => by
      have := ang_pos v
      positivity)]
  rw [s3] at s2
  refine (mul_le_mul_right s2 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  nlinarith [sq_nonneg A, mul_nonneg hC.le (sq_nonneg A)]

/-- The loss parts. -/
lemma ls_dc : ∃ C > (0 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → ∀ v, |ls h v| ≤ C * A * ang v := by
  obtain ⟨C, hC, hk⟩ := ker_le
  refine ⟨C, hC, fun A h H v => ?_⟩
  have hv := ang_pos v
  have hA := H.nonneg
  have h1 : ∫ w, ‖v - w‖ * sM w ≤ C * ang v := by
    have := hk v
    rwa [← ofReal_integral_eq_lintegral_ofReal (ker_int v) (Eventually.of_forall fun w => by
      have := sM_pos w
      positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  calc |ls h v| ≤ ∫ w, ‖v - w‖ * sM w * A := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((ker_int v).mul_const A) (Eventually.of_forall fun w => ?_)
        have h1 := sM_pos w
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖ * sM w)]
        gcongr
        exact H.le _
    _ = (∫ w, ‖v - w‖ * sM w) * A := integral_mul_const _ _
    _ ≤ C * ang v * A := by gcongr
    _ = _ := by ring

lemma ls_point : ∃ C > (0 : ℝ), ∀ (m : ℕ) (h : Vec3 → ℝ), Measurable h → ∀ v,
    ENNReal.ofReal (ls h v ^ 2) ≤ ENNReal.ofReal (C * ang v ^ 2) * nn m h := by
  obtain ⟨C, hC, hk⟩ := ker_le
  obtain ⟨K, hK, hsK⟩ := sM_bd 1
  refine ⟨C * (2 * K), by positivity, fun m h hm v => ?_⟩
  have hv := ang_pos v
  have h1 : ‖ls h v‖ₑ ≤ ∫⁻ w, ‖‖v - w‖ * sM w * h w‖ₑ := eNorm_integral_le_lintegral_eNorm _
  have hmk : Measurable (fun w => ‖v - w‖ * sM w) := (by fun_prop : Measurable fun w => ‖v - w‖).mul measurable_sM
  rw [ofReal_sq_abs]
  refine (pow_le_pow_left h1 2).trans ((cs_weight hmk hm fun w => mul_nonneg (norm_nonneg _) (sM_pos _).le).trans ?_)
  have h2 : (∫⁻ w, ENNReal.ofReal (‖v - w‖ * sM w * h w ^ 2)) ≤ ENNReal.ofReal (2 * K * ang v) * nn m h := by
    unfold nn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw := hsK w
    rw [pow_one] at hw
    have h3 := sM_pos w
    have h4 : 1 ≤ ang w ^ m := one_le_pow₀ (one_le_ang w)
    calc _ ≤ 2 * ang v * ang w * sM w * h w ^ 2 := by gcongr; exact dist_le v w
      _ = 2 * ang v * (ang w * sM w) * (1 * h w ^ 2) := by ring
      _ ≤ 2 * ang v * K * (ang w ^ m * h w ^ 2) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul' (hk v) h2).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- `Γ` is bounded: one factor in the class `⟨v⟩^{-4}`, the other one in a weighted `L²` space. -/
lemma Gam_sq (n : ℕ) (hn : n ≤ 2) : ∃ C > (0 : ℝ), ∀ (A : ℝ) (h₁ h₂ : Vec3 → ℝ), Dc A h₁ → Measurable h₂ →
    (∫⁻ v, ENNReal.ofReal (ang v ^ (n + 1) * (Gam h₁ h₂ v / ang v) ^ 2)) ≤ ENNReal.ofReal (C * A ^ 2) * nn (n + 1) h₂ := by
  obtain ⟨C₁, hC₁, k1⟩ := gp_sq n hn
  obtain ⟨C₂, hC₂, k2⟩ := ls_dc
  obtain ⟨C₃, hC₃, k3⟩ := ls_point
  have hI := int_ang_inv (k := 5) (by norm_num)
  have hI0 : 0 ≤ ∫ v : Vec3, (ang v ^ 5)⁻¹ := integral_nonneg fun v => by have := ang_pos v; positivity
  refine ⟨2 * C₁ + C₃ * (∫ v : Vec3, (ang v ^ 5)⁻¹) + C₂ ^ 2, by positivity, fun A h₁ h₂ H₁ m₂ => ?_⟩
  have hA := H₁.nonneg
  have hgm : Measurable (gp h₁ h₂) := by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * sM q.1.2 *
        (h₁ (vPost q.1.1 q.1.2 q.2.1) * h₂ (wPost q.1.1 q.1.2 q.2.1))) :=
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        (measurable_sM.comp (by fun_prop))).mul ((H₁.meas.comp CorrAux.continuous_vPost.measurable).mul
          (m₂.comp CorrAux.continuous_wPost.measurable))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hlm : Measurable (ls h₂) := by
    have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * sM q.2 * h₂ q.2) :=
      ((by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (measurable_sM.comp measurable_snd)).mul
        (m₂.comp measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hma := measurable_ang
  set N := nn (n + 1) h₂ with hN
  have p1 : ∀ v, ENNReal.ofReal (ang v ^ (n + 1) * (Gam h₁ h₂ v / ang v) ^ 2) ≤
      2 * ENNReal.ofReal (ang v ^ (n + 1) * (gp h₁ h₂ v / ang v) ^ 2) +
        (ENNReal.ofReal (C₃ * A ^ 2 * (ang v ^ 5)⁻¹) * N + ENNReal.ofReal (C₂ ^ 2 * A ^ 2 * (ang v ^ (n + 1) * h₂ v ^ 2))) := by
    intro v
    have hv := ang_pos v
    have hv1 := one_le_ang v
    have q1 : ang v ^ (n + 1) * (Gam h₁ h₂ v / ang v) ^ 2 ≤ 2 * (ang v ^ (n + 1) * (gp h₁ h₂ v / ang v) ^ 2) +
        (ang v ^ (n + 1) * (h₁ v / ang v) ^ 2 * ls h₂ v ^ 2 + ang v ^ (n + 1) * (h₂ v ^ 2 * (ls h₁ v / ang v) ^ 2)) := by
      rw [Gam_eq]
      set x := gp h₁ h₂ v / ang v
      set y := h₁ v / ang v * ls h₂ v
      set z := h₂ v * (ls h₁ v / ang v)
      have e : (gp h₁ h₂ v - (h₁ v * ls h₂ v + h₂ v * ls h₁ v) / 2) / ang v = x - (y + z) / 2 := by
        simp only [x, y, z]
        field_simp
      have h2 : (x - (y + z) / 2) ^ 2 ≤ 2 * x ^ 2 + (y ^ 2 + z ^ 2) := by
        nlinarith [sq_nonneg (x + (y + z) / 2), sq_nonneg (y - z)]
      rw [e]
      calc _ ≤ ang v ^ (n + 1) * (2 * x ^ 2 + (y ^ 2 + z ^ 2)) := by gcongr
        _ = _ := by simp only [y, z]; ring
    have q2 : ang v ^ (n + 1) * (h₁ v / ang v) ^ 2 * (C₃ * ang v ^ 2) ≤ C₃ * A ^ 2 * (ang v ^ 5)⁻¹ := by
      have b3 : h₁ v ^ 2 ≤ A ^ 2 * ((ang v ^ 4)⁻¹) ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (H₁.bd v) 2
      have h8 : ang v ^ (n + 1) * ang v ^ 5 ≤ ang v ^ 8 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hv1 (by omega)
      calc _ = C₃ * ang v ^ (n + 1) * h₁ v ^ 2 := by field_simp
        _ ≤ C₃ * ang v ^ (n + 1) * (A ^ 2 * ((ang v ^ 4)⁻¹) ^ 2) := by gcongr
        _ = C₃ * A ^ 2 * (ang v ^ (n + 1) * ang v ^ 5 * ((ang v ^ 8)⁻¹ * (ang v ^ 5)⁻¹)) := by field_simp
        _ ≤ C₃ * A ^ 2 * (ang v ^ 8 * ((ang v ^ 8)⁻¹ * (ang v ^ 5)⁻¹)) := by gcongr
        _ = _ := by field_simp
    have q3 : (ls h₁ v / ang v) ^ 2 ≤ C₂ ^ 2 * A ^ 2 := by
      rw [← mul_pow, ← sq_abs, abs_div, abs_of_pos hv]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ hv]
      exact k2 A h₁ H₁ v
    refine (ENNReal.ofReal_le_ofReal q1).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    refine add_le_add le_rfl (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
    · rw [ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul_right (k3 (n + 1) h₂ m₂ v) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal q2) _
    · calc _ ≤ ang v ^ (n + 1) * (h₂ v ^ 2 * (C₂ ^ 2 * A ^ 2)) := by gcongr
        _ = _ := by ring
  refine (lintegral_mono p1).trans ?_
  have m1 : Measurable (fun v => ENNReal.ofReal (ang v ^ (n + 1) * (gp h₁ h₂ v / ang v) ^ 2)) := by fun_prop
  have m2 : Measurable (fun v => ENNReal.ofReal (C₃ * A ^ 2 * (ang v ^ 5)⁻¹) * N) := by fun_prop
  rw [lintegral_add_left (m1.const_mul 2), lintegral_add_left m2, lintegral_const_mul _ m1,
    lintegral_mul_const _ (by fun_prop)]
  have e2 : (∫⁻ v : Vec3, ENNReal.ofReal (C₃ * A ^ 2 * (ang v ^ 5)⁻¹)) = ENNReal.ofReal (C₃ * A ^ 2 * ∫ v : Vec3, (ang v ^ 5)⁻¹) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (Eventually.of_forall fun v => by
      have := ang_pos v
      positivity)]
  have e3 : (∫⁻ v : Vec3, ENNReal.ofReal (C₂ ^ 2 * A ^ 2 * (ang v ^ (n + 1) * h₂ v ^ 2))) = ENNReal.ofReal (C₂ ^ 2 * A ^ 2) * N := by
    rw [hN, nn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun v => ENNReal.ofReal_mul (by positivity)
  rw [e2, e3]
  calc _ ≤ 2 * (ENNReal.ofReal (C₁ * A ^ 2) * N) + (ENNReal.ofReal (C₃ * A ^ 2 * ∫ v : Vec3, (ang v ^ 5)⁻¹) * N +
        ENNReal.ofReal (C₂ ^ 2 * A ^ 2) * N) := by gcongr; exact k1 A h₁ h₂ H₁ m₂
    _ = ENNReal.ofReal ((2 * C₁ + C₃ * (∫ v : Vec3, (ang v ^ 5)⁻¹) + C₂ ^ 2) * A ^ 2) * N := by
      rw [show (2 * C₁ + C₃ * (∫ v : Vec3, (ang v ^ 5)⁻¹) + C₂ ^ 2) * A ^ 2 = 2 * (C₁ * A ^ 2) +
        (C₃ * A ^ 2 * (∫ v : Vec3, (ang v ^ 5)⁻¹) + C₂ ^ 2 * A ^ 2) by ring,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ring

lemma measurable_Gam {h₁ h₂ : Vec3 → ℝ} (H₁ : Measurable h₁) (m₂ : Measurable h₂) : Measurable (Gam h₁ h₂) := by
  have hg : ∀ {h₁ h₂ : Vec3 → ℝ}, Measurable h₁ → Measurable h₂ → Measurable (gp h₁ h₂) := by
    intro h₁ h₂ H₁ m₂
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * sM q.1.2 *
        (h₁ (vPost q.1.1 q.1.2 q.2.1) * h₂ (wPost q.1.1 q.1.2 q.2.1))) :=
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        (measurable_sM.comp (by fun_prop))).mul ((H₁.comp CorrAux.continuous_vPost.measurable).mul
          (m₂.comp CorrAux.continuous_wPost.measurable))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hl : ∀ {h : Vec3 → ℝ}, Measurable h → Measurable (ls h) := by
    intro h H
    have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * sM q.2 * h q.2) :=
      ((by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (measurable_sM.comp measurable_snd)).mul
        (H.comp measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have e : Gam h₁ h₂ = fun v => gp h₁ h₂ v - (h₁ v * ls h₂ v + h₂ v * ls h₁ v) / 2 := funext (Gam_eq h₁ h₂)
  rw [e]
  have := hg H₁ m₂
  have := hl H₁
  have := hl m₂
  fun_prop

end DiffusionWaves.FB
