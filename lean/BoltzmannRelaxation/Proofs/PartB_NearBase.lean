-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Witness

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_Main

public import BoltzmannRelaxation.Proofs.PartB_L1

public import BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

noncomputable def linOpK (M g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  2 * Qplus M g v - M v * nu g v

noncomputable def linOpL (M g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  -nu M v * g v + linOpK M g v

private noncomputable def gradKernel (m0 temp : ℝ) (u v w : Vec3) : ℝ :=
  let M := maxwellian m0 u temp
  let d := ‖v - w‖
  let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  4 * temp * A / d *
      Real.exp (-(d ^ 2 + ((‖w - u‖ ^ 2 - ‖v - u‖ ^ 2) / d) ^ 2) /
        (8 * temp)) -
    Real.sqrt (M v) * d * Real.sqrt (M w)

private lemma gradKernel_measurable (m0 temp : ℝ) (u : Vec3) :
    Measurable (Function.uncurry (gradKernel m0 temp u)) := by
  unfold Function.uncurry gradKernel maxwellian
  fun_prop

private lemma gradKernel_symm (m0 temp : ℝ) (u v w : Vec3) :
    gradKernel m0 temp u v w = gradKernel m0 temp u w v := by
  unfold gradKernel
  dsimp only
  rw [norm_sub_rev w v]
  have he :
      ((‖v - u‖ ^ 2 - ‖w - u‖ ^ 2) / ‖v - w‖) ^ 2 =
        ((‖w - u‖ ^ 2 - ‖v - u‖ ^ 2) / ‖v - w‖) ^ 2 := by
    rw [← neg_sub (‖w - u‖ ^ 2) (‖v - u‖ ^ 2), neg_div, neg_sq]
  rw [he]
  ring

private noncomputable def gradSize (k : Vec3 → Vec3 → ℝ) (v w : Vec3) : ℝ :=
  1 + ‖v‖ + ‖w‖ + |k v w|

private noncomputable def gradRow (k : Vec3 → Vec3 → ℝ) (v w : Vec3) : ℝ :=
  (1 + ang v ^ 2 / ang w ^ 2) * |k v w| * gradSize k v w

private def GradRows (k : Vec3 → Vec3 → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ v : Vec3,
    Integrable (gradRow k v) ∧ (∫ w : Vec3, gradRow k v w) ≤ A

private noncomputable def gradRay (f : Vec3 → ℝ) (v x : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (f (v + s • x))

private lemma gradRay_measurable (f : Vec3 → ℝ) (hf : Measurable f) (v : Vec3) :
    Measurable (gradRay f v) := by
  have h : Measurable (fun z : Vec3 × ℝ =>
      ENNReal.ofReal z.2 * ENNReal.ofReal (f (v + z.2 • z.1))) := by
    fun_prop
  unfold gradRay
  exact h.lintegral_prod_right

set_option maxHeartbeats 600000 in
private lemma grad_carleman_rays
    (hZ5 : ZhuCarlemanZ5)
    (f g : Vec3 → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (v : Vec3) :
    QplusENN f g v =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          gradRay f v (orthoDir ω θ) * gradRay g v ω.1) ∂sphereArea := by
  have hrf := gradRay_measurable f hf v
  have hrg := gradRay_measurable g hg v
  have hm : Measurable (Function.uncurry
      (fun x y : Vec3 => gradRay f v x * gradRay g v y)) :=
    (hrf.comp measurable_fst).mul (hrg.comp measurable_snd)
  have hswap := sphere_ortho_swap
    (fun x y : Vec3 => gradRay f v x * gradRay g v y) hm
  rw [hZ5 f g hf hg hf0 hg0 v]
  refine congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (1 / Real.pi) * a) ?_
  refine Eq.trans ?_ hswap
  apply lintegral_congr_ae
  filter_upwards with ω
  apply lintegral_congr_ae
  filter_upwards with θ
  have hsm : Measurable (fun s : ℝ =>
      ENNReal.ofReal s * ENNReal.ofReal (f (v + s • ω.1))) := by
    fun_prop
  have hrm : Measurable (fun r : ℝ =>
      ENNReal.ofReal r * ENNReal.ofReal (g (v + r • orthoDir ω θ))) := by
    fun_prop
  unfold gradRay
  rw [← lintegral_mul_const _ hsm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [← lintegral_const_mul _ hrm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [ENNReal.ofReal_mul (mul_nonneg hs.le (hf0 _)),
    ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul hr.le]

private noncomputable def gradTail (m0 temp a : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (a ^ 2), ENNReal.ofReal
    (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
      Real.exp (-y / (2 * temp)))

private lemma grad_plane (m0 temp : ℝ) (u v : Vec3) (ω : Sphere2) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      gradRay (maxwellian m0 u temp) v (orthoDir ω θ)) =
    ENNReal.ofReal Real.pi * gradTail m0 temp (inner ℝ (v - u) ω.1) := by
  let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
    (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
      Real.exp (-y / (2 * temp)))
  have hF : Measurable F := by
    unfold F
    fun_prop
  refine Eq.trans ?_ (plane_radial_integral ω (v - u) F hF)
  apply lintegral_congr_ae
  filter_upwards with θ
  unfold gradRay
  apply lintegral_congr_ae
  filter_upwards with r
  simp only [maxwellian, F, add_sub_right_comm v (r • orthoDir ω θ) u]

private lemma gradTail_eval (m0 temp a : ℝ) (hm0 : 0 < m0) (htemp : 0 < temp) :
    gradTail m0 temp a =
      ENNReal.ofReal (2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-a ^ 2 / (2 * temp))) := by
  let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hA : 0 < A := by
    unfold A
    positivity
  have hb : 0 < (2 * temp)⁻¹ := by positivity
  have he :
      (∫ y in Ioi (a ^ 2), A * Real.exp (-y / (2 * temp))) =
        2 * temp * A * Real.exp (-a ^ 2 / (2 * temp)) := by
    have hm (y : ℝ) : -y / (2 * temp) = -((2 * temp)⁻¹ * y) := by ring
    simp_rw [hm]
    rw [integral_const_mul,
      integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) (a ^ 2) hb,
      integral_exp_neg_Ioi, inv_inv, smul_eq_mul]
    ring
  have hi : IntegrableOn (fun y => A * Real.exp (-y / (2 * temp)))
      (Ioi (a ^ 2)) volume := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (ne_of_gt (show 0 < 2 * temp * A *
      Real.exp (-a ^ 2 / (2 * temp)) by positivity)) he.symm
  change (∫⁻ y in Ioi (a ^ 2), ENNReal.ofReal
    (A * Real.exp (-y / (2 * temp)))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun y => mul_nonneg hA.le (Real.exp_pos _).le)), he]

set_option maxHeartbeats 1200000 in
private lemma grad_gain_spherical
    (hZ5 : ZhuCarlemanZ5)
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (g : Vec3 → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (v : Vec3) :
    QplusENN (maxwellian m0 u temp) g v =
      ∫⁻ ω : Sphere2,
        gradTail m0 temp (inner ℝ (v - u) ω.1) * gradRay g v ω.1
        ∂sphereArea := by
  let M := maxwellian m0 u temp
  have hM : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hM0 (x : Vec3) : 0 ≤ M x := (maxwellian_pos hm0 htemp u x).le
  have hinner (ω : Sphere2) :
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        gradRay M v (orthoDir ω θ) * gradRay g v ω.1) =
      ENNReal.ofReal Real.pi *
        (gradTail m0 temp (inner ℝ (v - u) ω.1) * gradRay g v ω.1) := by
    have hdir : Measurable (fun θ : ℝ => gradRay M v (orthoDir ω θ)) := by
      apply (gradRay_measurable M hM v).comp
      unfold orthoDir
      fun_prop
    rw [lintegral_mul_const _ hdir]
    unfold M
    rw [grad_plane m0 temp u v ω, mul_assoc]
  have htail : Measurable (fun ω : Sphere2 =>
      gradTail m0 temp (inner ℝ (v - u) ω.1)) := by
    simp_rw [fun a => gradTail_eval m0 temp a hm0 htemp]
    fun_prop
  have hray : Measurable (fun ω : Sphere2 => gradRay g v ω.1) :=
    (gradRay_measurable g hg v).comp measurable_subtype_coe
  rw [grad_carleman_rays hZ5 M g hM hg hM0 hg0 v]
  simp_rw [hinner]
  have hprod : Measurable (fun ω : Sphere2 =>
      gradTail m0 temp (inner ℝ (v - u) ω.1) * gradRay g v ω.1) :=
    htail.mul hray
  rw [lintegral_const_mul _ hprod, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / Real.pi),
    one_div, inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]

private noncomputable def gradGainDensity (m0 temp : ℝ) (u v w : Vec3) : ℝ :=
  let d := ‖v - w‖
  let a := ((‖w - u‖ ^ 2 - ‖v - u‖ ^ 2) / d - d) / 2
  2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) / d *
    Real.exp (-a ^ 2 / (2 * temp))

private lemma gradGainDensity_measurable (m0 temp : ℝ) (u : Vec3) :
    Measurable (Function.uncurry (gradGainDensity m0 temp u)) := by
  unfold Function.uncurry gradGainDensity
  fun_prop

private lemma gradGainDensity_ray
    (m0 temp : ℝ) (u v : Vec3) (ω : Sphere2) (s : ℝ) (hs : 0 < s) :
    gradGainDensity m0 temp u v (v + s • ω.1) =
      2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) / s *
        Real.exp (-(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp)) := by
  have hω : ‖ω.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  have hd : ‖v - (v + s • ω.1)‖ = s := by
    rw [norm_sub_rev, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, hω, mul_one]
  have he : ‖v + s • ω.1 - u‖ ^ 2 - ‖v - u‖ ^ 2 =
      2 * s * inner ℝ (v - u) ω.1 + s ^ 2 := by
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, hω]
    ring
  have ha : ((2 * s * inner ℝ (v - u) ω.1 + s ^ 2) / s - s) / 2 =
      inner ℝ (v - u) ω.1 := by
    field_simp
    <;> ring
  unfold gradGainDensity
  dsimp only
  rw [hd, he, ha]

set_option maxHeartbeats 600000 in
private lemma gradKernel_scaled
    (m0 temp : ℝ) (u v w : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    Real.sqrt (M v) * gradKernel m0 temp u v w =
      2 * (gradGainDensity m0 temp u v w * Real.sqrt (M w)) -
        M v * (‖v - w‖ * Real.sqrt (M w)) := by
  let M := maxwellian m0 u temp
  let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  let d := ‖v - w‖
  let q := (‖w - u‖ ^ 2 - ‖v - u‖ ^ 2) / d
  have hA : 0 < A := by
    unfold A
    positivity
  have hroot (x : Vec3) :
      Real.sqrt (M x) = Real.sqrt A * Real.exp (-‖x - u‖ ^ 2 / (4 * temp)) := by
    change Real.sqrt (A * Real.exp (-‖x - u‖ ^ 2 / (2 * temp))) = _
    have hexp : Real.exp (-‖x - u‖ ^ 2 / (2 * temp)) =
        Real.exp (-‖x - u‖ ^ 2 / (4 * temp)) ^ 2 := by
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [Real.sqrt_mul hA.le, hexp, Real.sqrt_sq (Real.exp_pos _).le]
  have hgain :
      Real.sqrt (M v) * (4 * temp * A / d *
        Real.exp (-(d ^ 2 + q ^ 2) / (8 * temp))) =
      2 * (gradGainDensity m0 temp u v w * Real.sqrt (M w)) := by
    change Real.sqrt (M v) * (4 * temp * A / d *
        Real.exp (-(d ^ 2 + q ^ 2) / (8 * temp))) =
      2 * (2 * temp * A / d * Real.exp (-((q - d) / 2) ^ 2 / (2 * temp)) *
        Real.sqrt (M w))
    by_cases hd : d = 0
    · simp [hd]
    have hw : ‖w - u‖ ^ 2 = ‖v - u‖ ^ 2 + d * q := by
      have hq : d * q = ‖w - u‖ ^ 2 - ‖v - u‖ ^ 2 := by
        unfold q
        field_simp
      rw [hq]
      ring
    have he :
        -‖v - u‖ ^ 2 / (4 * temp) + -(d ^ 2 + q ^ 2) / (8 * temp) =
          -((q - d) / 2) ^ 2 / (2 * temp) + -‖w - u‖ ^ 2 / (4 * temp) := by
      rw [hw]
      field_simp
      <;> ring
    rw [hroot v, hroot w,
      mul_mul_mul_comm (Real.sqrt A) _ (4 * temp * A / d) _,
      ← Real.exp_add, he, Real.exp_add]
    ring
  change Real.sqrt (M v) *
      (4 * temp * A / d * Real.exp (-(d ^ 2 + q ^ 2) / (8 * temp)) -
        Real.sqrt (M v) * d * Real.sqrt (M w)) =
    2 * (gradGainDensity m0 temp u v w * Real.sqrt (M w)) -
      M v * (d * Real.sqrt (M w))
  rw [mul_sub, hgain, ← mul_assoc (Real.sqrt (M v)) (Real.sqrt (M v) * d),
    ← mul_assoc (Real.sqrt (M v)) (Real.sqrt (M v)),
    Real.mul_self_sqrt (maxwellian_pos hm0 htemp u v).le]
  ring

private lemma grad_ae_ne (v : Vec3) :
    ∀ᵐ w : Vec3 ∂volume, w ≠ v := by
  simp [ae_iff]

set_option maxHeartbeats 1000000 in
private lemma grad_gaussian_radial (v : Vec3) (β : ℝ) (hβ : 0 < β) :
    (∫⁻ w : Vec3, ENNReal.ofReal (Real.exp (-β * ‖w - v‖ ^ 2)) /
      ENNReal.ofReal ‖v - w‖) ≠ ⊤ := by
  let b := Real.sqrt (β / 6)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b ^ 2 = β / 6 := Real.sq_sqrt (by positivity)
  have hJ :
      (∫ s in Ioi (0 : ℝ), b * s * Real.exp (-6 * (b * s) ^ 2)) ≠ 0 := by
    rw [integral_comp_mul_left_Ioi
      (fun x => x * Real.exp (-6 * x ^ 2)) 0 hb,
      mul_zero, integral_J_zero, smul_eq_mul]
    positivity
  have hfun (s : ℝ) :
      b * s * Real.exp (-6 * (b * s) ^ 2) =
        b * (s * Real.exp (-β * s ^ 2)) := by
    have he : -6 * (b * s) ^ 2 = -β * s ^ 2 := by
      rw [mul_pow, hb2]
      ring
    rw [he, mul_assoc]
  have hi : IntegrableOn (fun s => s * Real.exp (-β * s ^ 2))
      (Ioi (0 : ℝ)) volume := by
    by_contra hn
    apply hJ
    simp_rw [hfun]
    rw [integral_const_mul, integral_undef hn, mul_zero]
  let H : Vec3 → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (Real.exp (-β * ‖w - v‖ ^ 2))
  have hH : Measurable H := by
    unfold H
    fun_prop
  have he (ω : Sphere2) :
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * H (v + s • ω.1)) =
        ENNReal.ofReal (∫ s in Ioi (0 : ℝ), s * Real.exp (-β * s ^ 2)) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun s => s * Real.exp (-β * s ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (le_of_lt hs) (Real.exp_pos _).le
    rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    have hω : ‖ω.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
    unfold H
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      hω, mul_one, ENNReal.ofReal_mul hs.le]
  change (∫⁻ w : Vec3, H w / ENNReal.ofReal ‖v - w‖) ≠ ⊤
  rw [lintegral_div_norm_eq_sphere_radial v H hH]
  simp_rw [he]
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top sphereArea_univ_ne_top

set_option maxHeartbeats 1600000 in
private lemma grad_gaussian_weight
    (m0 temp : ℝ) (u v : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (F : Vec3 → ℝ) (hFm : Measurable F) (B : ℝ) (hB : 0 < B)
    (hF : ∀ w : Vec3, w ≠ v → ‖v - w‖ * |F w| ≤ B * (1 + ‖v - w‖ ^ 2)) :
    Integrable (fun w => F w * Real.sqrt (maxwellian m0 u temp w)) := by
  let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  let β := 1 / (16 * temp)
  let C := B * (1 + β⁻¹) *
    (Real.sqrt A * Real.exp (4 * β * ‖v - u‖ ^ 2))
  have hA : 0 < A := by
    unfold A
    positivity
  have hβ : 0 < β := by
    unfold β
    positivity
  have hC : 0 < C := by
    unfold C
    positivity
  have hroot (w : Vec3) :
      Real.sqrt (maxwellian m0 u temp w) ≤
        Real.sqrt A * (Real.exp (4 * β * ‖v - u‖ ^ 2) *
          Real.exp (-2 * β * ‖v - w‖ ^ 2)) := by
    change Real.sqrt (A * Real.exp (-‖w - u‖ ^ 2 / (2 * temp))) ≤ _
    have hexp : Real.exp (-‖w - u‖ ^ 2 / (2 * temp)) =
        Real.exp (-‖w - u‖ ^ 2 / (4 * temp)) ^ 2 := by
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [Real.sqrt_mul hA.le, hexp, Real.sqrt_sq (Real.exp_pos _).le,
      ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    have ht : ‖v - w‖ ≤ ‖v - u‖ + ‖w - u‖ := by
      simpa only [norm_sub_rev u w] using norm_sub_le_norm_sub_add_norm_sub v u w
    have hd : ‖v - w‖ ^ 2 ≤ 2 * (‖v - u‖ ^ 2 + ‖w - u‖ ^ 2) := by
      nlinarith [sq_le_sq₀ (norm_nonneg (v - w))
        (add_nonneg (norm_nonneg (v - u)) (norm_nonneg (w - u))) |>.mpr ht,
        sq_nonneg (‖v - u‖ - ‖w - u‖)]
    have he : -‖w - u‖ ^ 2 / (4 * temp) = -4 * β * ‖w - u‖ ^ 2 := by
      unfold β
      ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hd hβ.le]
  have hpoly (d : ℝ) :
      1 + d ^ 2 ≤ (1 + β⁻¹) * Real.exp (β * d ^ 2) := by
    have he := Real.add_one_le_exp (β * d ^ 2)
    have hn := mul_nonneg hβ.le (sq_nonneg d)
    have h1 : 1 ≤ Real.exp (β * d ^ 2) := by linarith
    have h2 : d ^ 2 ≤ β⁻¹ * Real.exp (β * d ^ 2) := by
      rw [le_inv_mul_iff₀ hβ]
      linarith
    rw [add_mul, one_mul]
    exact add_le_add h1 h2
  have hbound (w : Vec3) (hw : w ≠ v) :
      ‖v - w‖ * |F w * Real.sqrt (maxwellian m0 u temp w)| ≤
        C * Real.exp (-β * ‖w - v‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
    calc
      _ ≤ (B * ((1 + β⁻¹) * Real.exp (β * ‖v - w‖ ^ 2))) *
          (Real.sqrt A * (Real.exp (4 * β * ‖v - u‖ ^ 2) *
            Real.exp (-2 * β * ‖v - w‖ ^ 2))) := by
        apply mul_le_mul ((hF w hw).trans
          (mul_le_mul_of_nonneg_left (hpoly _) hB.le)) (hroot w)
          (Real.sqrt_nonneg _) (by positivity)
      _ = C * (Real.exp (β * ‖v - w‖ ^ 2) *
            Real.exp (-2 * β * ‖v - w‖ ^ 2)) := by
        unfold C
        ring
      _ = C * Real.exp (-β * ‖w - v‖ ^ 2) := by
        rw [← Real.exp_add, norm_sub_rev w v]
        congr 2
        ring
  have hm : Measurable (fun w => F w * Real.sqrt (maxwellian m0 u temp w)) := by
    unfold maxwellian
    fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ w : Vec3, ‖F w * Real.sqrt (maxwellian m0 u temp w)‖ₑ) < ⊤
  have hfin :
      ENNReal.ofReal C *
        (∫⁻ w : Vec3, ENNReal.ofReal (Real.exp (-β * ‖w - v‖ ^ 2)) /
          ENNReal.ofReal ‖v - w‖) < ⊤ :=
    lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (grad_gaussian_radial v β hβ))
  have hmeas : Measurable (fun w : Vec3 =>
      ENNReal.ofReal (Real.exp (-β * ‖w - v‖ ^ 2)) /
        ENNReal.ofReal ‖v - w‖) := by
    fun_prop
  rw [← lintegral_const_mul _ hmeas] at hfin
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [grad_ae_ne v] with w hw
  have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  rw [Real.enorm_eq_ofReal_abs, ← mul_div_assoc,
    ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_div_of_pos hd]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hd, mul_comm]
  exact hbound w hw

set_option maxHeartbeats 1200000 in
private lemma grad_gain_signed
    (M D : Vec3 → ℝ) (v : Vec3) (hMm : Measurable M)
    (hM : ∀ w, 0 ≤ M w) (hD : ∀ᵐ w ∂volume, 0 ≤ D w)
    (hen : ∀ f : Vec3 → ℝ, Measurable f → (∀ w, 0 ≤ f w) →
      QplusENN M f v = ∫⁻ w : Vec3, ENNReal.ofReal (D w * f w))
    (f : Vec3 → ℝ) (hf : Measurable f)
    (hi : Integrable (fun w => D w * f w)) :
    Qplus M f v = ∫ w : Vec3, D w * f w := by
  let μ : Measure (Vec3 × Sphere2) := volume.prod sphereProb
  let T : (Vec3 → ℝ) → Vec3 × Sphere2 → ℝ := fun g z =>
    ‖v - z.1‖ * (M (vPost v z.1 z.2.1) * g (wPost v z.1 z.2.1))
  have hm (g : Vec3 → ℝ) (hg : Measurable g) : Measurable (T g) := by
    unfold T vPost wPost
    fun_prop
  have he (g : Vec3 → ℝ) (hg : Measurable g) (hg0 : ∀ w, 0 ≤ g w) :
      (∫⁻ z, ENNReal.ofReal (T g z) ∂μ) =
        ∫⁻ w : Vec3, ENNReal.ofReal (D w * g w) := by
    rw [← hen g hg hg0]
    exact lintegral_prod _ (hm g hg).ennreal_ofReal.aemeasurable
  have hit : Integrable (T f) μ := by
    refine ⟨(hm f hf).aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖T f z‖ₑ ∂μ) < ⊤
    have hab (z : Vec3 × Sphere2) :
        ‖T f z‖ₑ = ENNReal.ofReal (T (fun w => |f w|) z) := by
      rw [Real.enorm_eq_ofReal_abs]
      simp only [T, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (hM _)]
    simp_rw [hab]
    have hfa : Measurable (fun w => |f w|) := by
      simp_rw [← Real.norm_eq_abs]
      exact hf.norm
    rw [he (fun w => |f w|) hfa (fun w => abs_nonneg _)]
    have hfin : (∫⁻ w : Vec3, ‖D w * f w‖ₑ) < ⊤ := hi.hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [hD] with w hw
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hw]
  have hpos (a x : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal (a * x) = ENNReal.ofReal (a * max x 0) := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx, mul_zero, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)]
  have hpart (g : Vec3 → ℝ) (hg : Measurable g) :
      (∫⁻ z, ENNReal.ofReal (T g z) ∂μ) =
        ∫⁻ w : Vec3, ENNReal.ofReal (D w * g w) := by
    refine Eq.trans ?_ ((he (fun w => max (g w) 0)
      (hg.max measurable_const) (fun w => le_max_right _ _)).trans ?_)
    · apply lintegral_congr_ae
      filter_upwards with z
      unfold T
      rw [← mul_assoc, ← mul_assoc]
      exact hpos _ _ (mul_nonneg (norm_nonneg _) (hM _))
    · apply lintegral_congr_ae
      filter_upwards [hD] with w hw
      exact (hpos _ _ hw).symm
  have hn := hpart (fun w => -f w) hf.neg
  have hneg (z : Vec3 × Sphere2) : T (fun w => -f w) z = -T f z := by
    simp only [T, mul_neg]
  simp only [hneg, mul_neg] at hn
  refine (integral_prod (T f) hit).symm.trans ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hit,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    hpart f hf, hn]

set_option maxHeartbeats 2000000 in
private lemma grad_carleman_bounds
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (D : Vec3 → Vec3 → ℝ) (hD : Measurable (Function.uncurry D))
    (hray : ∀ (v : Vec3) (ω : Sphere2) (s : ℝ), 0 < s →
      D v (v + s • ω.1) =
        2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) / s *
          Real.exp (-(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp))) :
    let M := maxwellian m0 u temp
    ∀ g : Vec3 → ℝ, Measurable g → weightedSupENNVel 7 g < ⊤ → ∀ v,
      Integrable (fun w => D v w * (Real.sqrt (M w) * g w)) ∧
      Integrable (fun w => ‖v - w‖ * (Real.sqrt (M w) * g w)) := by
  intro M g hg hbg v
  let A := 2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
  have hA : 0 < A := by
    unfold A
    positivity
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hDv : Measurable (D v) :=
    hD.comp (show Measurable (fun w : Vec3 => (v, w)) by fun_prop)
  have hdir (w : Vec3) (hw : w ≠ v) :
      0 ≤ D v w ∧ ‖v - w‖ * |D v w| ≤ A := by
    let d := ‖w - v‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    let ω : Sphere2 := ⟨d⁻¹ • (w - v), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd)]
      exact inv_mul_cancel₀ hd.ne'⟩
    have hw' : v + d • ω.1 = w := by
      change v + d • (d⁻¹ • (w - v)) = w
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
    have he := hray v ω d hd
    rw [hw'] at he
    let z := -(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp)
    change D v w = A / d * Real.exp z at he
    have hz : z ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)
    have hdv : 0 ≤ D v w := by
      rw [he]
      positivity
    refine ⟨hdv, ?_⟩
    rw [abs_of_nonneg hdv, he, norm_sub_rev v w]
    change d * (A / d * Real.exp z) ≤ A
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne']
    exact mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr hz)
  have hd0 : ∀ᵐ w : Vec3 ∂volume, 0 ≤ D v w := by
    filter_upwards [grad_ae_ne v] with w hw
    exact (hdir w hw).1
  have hbound : ∀ᵐ w : Vec3 ∂volume,
      |g w| ≤ (weightedSupENNVel 7 g).toReal := by
    have hae : ∀ᵐ w : Vec3 ∂volume,
        ENNReal.ofReal (ang w ^ (7 : ℝ) * |g w|) ≤ weightedSupENNVel 7 g :=
      ENNReal.ae_le_essSup (fun w : Vec3 =>
        ENNReal.ofReal (ang w ^ (7 : ℝ) * |g w|))
    filter_upwards [hae] with w hw
    have h1 : 1 ≤ ang w ^ (7 : ℝ) :=
      Real.one_le_rpow (one_le_ang w) (by norm_num)
    have hr := ENNReal.toReal_mono hbg.ne hw
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (zero_le_one.trans h1) (abs_nonneg _))] at hr
    exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans hr
  have hmul (F : Vec3 → ℝ) (hi : Integrable F) :
      Integrable (fun w => F w * g w) := by
    apply (hi.norm.mul_const (weightedSupENNVel 7 g).toReal).mono'
      (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards [hbound] with w hw
    change ‖F w * g w‖ ≤ ‖F w‖ * (weightedSupENNVel 7 g).toReal
    rw [norm_mul, Real.norm_eq_abs (g w)]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have hgi : Integrable (fun w => D v w * (Real.sqrt (M w) * g w)) := by
    have hi := grad_gaussian_weight m0 temp u v hm0 htemp (D v) hDv A hA
      (fun w hw => (hdir w hw).2.trans
        (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (sq_nonneg _))))
    simp_rw [← mul_assoc]
    exact hmul _ hi
  have hli : Integrable (fun w => ‖v - w‖ * (Real.sqrt (M w) * g w)) := by
    have hi := grad_gaussian_weight m0 temp u v hm0 htemp
      (fun w => ‖v - w‖) (by fun_prop) 1 one_pos
      (by
        intro w hw
        rw [abs_of_nonneg (norm_nonneg _), one_mul, ← pow_two]
        exact le_add_of_nonneg_left zero_le_one)
    simp_rw [← mul_assoc]
    exact hmul _ hi
  exact ⟨hgi, hli⟩

set_option maxHeartbeats 1600000 in
private lemma grad_carleman_integral
    (hZ5 : ZhuCarlemanZ5)
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    let D := gradGainDensity m0 temp u
    ∀ (v : Vec3) (g : Vec3 → ℝ), Measurable g →
      Integrable (fun w => D v w * g w) →
      Qplus M g v = ∫ w : Vec3, D v w * g w := by
  intro M D v g hg hgi
  have hApos : 0 < 2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) := by positivity
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hDv : Measurable (D v) := by
    change Measurable (Function.uncurry (gradGainDensity m0 temp u) ∘ fun w : Vec3 => (v, w))
    exact (gradGainDensity_measurable m0 temp u).comp (measurable_const.prodMk measurable_id)
  have hd0 : ∀ᵐ w : Vec3 ∂volume, 0 ≤ D v w :=
    Eventually.of_forall fun w => by
      dsimp only [D, gradGainDensity]
      exact mul_nonneg (div_nonneg hApos.le (norm_nonneg _)) (Real.exp_pos _).le
  have hen (f : Vec3 → ℝ) (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w) :
      QplusENN M f v = ∫⁻ w : Vec3, ENNReal.ofReal (D v w * f w) := by
    have hH : Measurable (fun w : Vec3 =>
        ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D v w * f w)) :=
      ((measurable_const.sub measurable_id).norm.ennreal_ofReal).mul
        ((hDv.mul hf).ennreal_ofReal)
    have he :
        (∫⁻ w : Vec3, ENNReal.ofReal (D v w * f w)) =
          ∫⁻ w : Vec3, (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (D v w * f w)) /
            ENNReal.ofReal ‖v - w‖ := by
      refine lintegral_congr_ae ((grad_ae_ne v).mono fun w hw => ?_)
      dsimp only
      have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
      rw [mul_comm (ENNReal.ofReal ‖v - w‖), ENNReal.mul_div_cancel_right
        (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top]
    rw [grad_gain_spherical hZ5 m0 temp u hm0 htemp f hf hf0 v, he,
      lintegral_div_norm_eq_sphere_radial v _ hH]
    refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    have hsm : Measurable (fun s : ℝ =>
        ENNReal.ofReal s * ENNReal.ofReal (f (v + s • ω.1))) :=
      measurable_id.ennreal_ofReal.mul
        ((hf.comp (measurable_const.add (measurable_id.smul_const ω.1))).ennreal_ofReal)
    rw [gradTail_eval m0 temp _ hm0 htemp, gradRay, ← lintegral_const_mul _ hsm]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    dsimp only
    have hs0 : 0 < s := hs
    have hω : ‖ω.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
    have hd : ‖v - (v + s • ω.1)‖ = s := by
      rw [norm_sub_rev, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs0, hω, mul_one]
    have hmul :
        ENNReal.ofReal ‖v - (v + s • ω.1)‖ *
            ENNReal.ofReal (D v (v + s • ω.1) * f (v + s • ω.1)) =
          ENNReal.ofReal (2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
              Real.exp (-(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp))) *
            ENNReal.ofReal (f (v + s • ω.1)) := by
      dsimp only [D]
      rw [hd, ← ENNReal.ofReal_mul hs0.le,
        gradGainDensity_ray m0 temp u v ω s hs0,
        ← ENNReal.ofReal_mul (mul_nonneg hApos.le (Real.exp_pos _).le)]
      congr 1
      have hAs :
          s * (2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) / s) =
            2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) :=
        mul_div_cancel₀ _ hs0.ne'
      calc
        s * (2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) / s *
              Real.exp (-(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp)) * f (v + s • ω.1)) =
            (s * (2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) / s)) *
              (Real.exp (-(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp)) * f (v + s • ω.1)) := by ring
        _ = 2 * temp * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
              Real.exp (-(inner ℝ (v - u) ω.1) ^ 2 / (2 * temp)) * f (v + s • ω.1) := by
            rw [hAs]; ring
    rw [hmul, mul_left_comm]
  exact grad_gain_signed M (D v) v hMm
    (fun w => (maxwellian_pos hm0 htemp u w).le) hd0 hen g hg hgi

set_option maxHeartbeats 1600000 in
private lemma grad_representation
    (hZ5 : ZhuCarlemanZ5)
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∀ (g : Vec3 → ℝ), Measurable g → weightedSupENNVel 7 g < ⊤ →
      ∀ v, (M v) ^ (-(1 / 2 : ℝ)) *
          linOpK M (fun w => (M w) ^ (1 / 2 : ℝ) * g w) v =
        ∫ w : Vec3, gradKernel m0 temp u v w * g w := by
  intro M
  let D := gradGainDensity m0 temp u
  have hM (x : Vec3) : 0 < M x := maxwellian_pos hm0 htemp u x
  have hcar := grad_carleman_bounds m0 temp u hm0 htemp D
    (gradGainDensity_measurable m0 temp u)
    (gradGainDensity_ray m0 temp u)
  intro g hg hbg v
  obtain ⟨hgi, hli⟩ := hcar g hg hbg v
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hq := grad_carleman_integral hZ5 m0 temp u hm0 htemp v
    (fun w => Real.sqrt (M w) * g w) (by fun_prop) hgi
  have hs (x : Vec3) : (M x) ^ (1 / 2 : ℝ) = Real.sqrt (M x) :=
    (Real.sqrt_eq_rpow _).symm
  have hn : (M v) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (M v))⁻¹ := by
    rw [Real.rpow_neg (hM v).le, hs]
  have h2 : Integrable (fun w => 2 * (D v w * (Real.sqrt (M w) * g w))) :=
    hgi.const_mul 2
  have h3 : Integrable (fun w =>
      M v * (‖v - w‖ * (Real.sqrt (M w) * g w))) :=
    hli.const_mul (M v)
  change (M v) ^ (-(1 / 2 : ℝ)) *
      linOpK M (fun w => (M w) ^ (1 / 2 : ℝ) * g w) v =
    ∫ w : Vec3, gradKernel m0 temp u v w * g w
  rw [hn]
  have hroot := (Real.sqrt_pos.mpr (hM v)).ne'
  apply mul_left_cancel₀ hroot
  rw [← mul_assoc, mul_inv_cancel₀ hroot, one_mul]
  simp_rw [hs]
  change Qplus M (fun w => Real.sqrt (M w) * g w) v =
    ∫ w : Vec3, D v w * (Real.sqrt (M w) * g w) at hq
  rw [linOpK, hq, nu, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub h2 h3]
  apply integral_congr_ae
  filter_upwards with w
  rw [← mul_assoc (Real.sqrt (M v)) (gradKernel m0 temp u v w),
    gradKernel_scaled m0 temp u v w hm0 htemp]
  change 2 * (D v w * (Real.sqrt (M w) * g w)) -
      M v * (‖v - w‖ * (Real.sqrt (M w) * g w)) =
    (2 * (D v w * Real.sqrt (M w)) - M v * (‖v - w‖ * Real.sqrt (M w))) * g w
  ring

private lemma grad_lintegral_ofReal_finite
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
  have hfin : (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤ := hf.hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono ?_) hfin
  intro x
  change ENNReal.ofReal (f x) ≤ ‖f x‖ₑ
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma grad_radial_moments (β : ℝ) (hβ : 0 < β) (m : ℕ) :
    Integrable (fun s : ℝ => (1 + s) ^ m * Real.exp (-β * s ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hmono (n : ℕ) :
      Integrable (fun s : ℝ => s ^ n * Real.exp (-β * s ^ 2))
        (volume.restrict (Ioi (0 : ℝ))) := by
    have hn : -1 < (n : ℝ) := by
      have : 0 ≤ (n : ℝ) := by positivity
      linarith
    rw [← IntegrableOn]
    simpa only [Real.rpow_natCast, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_sq hβ hn)
  have hpoly (j : ℕ) : ∀ n : ℕ,
      Integrable (fun s : ℝ =>
        (1 + s) ^ j * s ^ n * Real.exp (-β * s ^ 2))
        (volume.restrict (Ioi (0 : ℝ))) := by
    induction j with
    | zero =>
      intro n
      simpa only [pow_zero, one_mul] using hmono n
    | succ j ih =>
      intro n
      have he (s : ℝ) :
          (1 + s) ^ (j + 1) * s ^ n * Real.exp (-β * s ^ 2) =
          (1 + s) ^ j * s ^ n * Real.exp (-β * s ^ 2) +
          (1 + s) ^ j * s ^ (n + 1) * Real.exp (-β * s ^ 2) := by
        rw [pow_succ, pow_succ s]
        ring
      simp_rw [he]
      exact (ih n).add (ih (n + 1))
  simpa only [pow_zero, mul_one] using hpoly m 0

set_option maxHeartbeats 800000 in
private lemma grad_angular_bound (β : ℝ) (hβ : 0 < β) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x : Vec3,
      (∫⁻ ω : Sphere2, ENNReal.ofReal
        ((1 + ‖x‖) * Real.exp (-β * (inner ℝ x ω.1) ^ 2))
        ∂sphereArea) ≤ B := by
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-β * t ^ 2))
  have hFm : Measurable F := by
    unfold F
    fun_prop
  have hFi : Integrable (fun t : ℝ => Real.exp (-β * t ^ 2)) := by
    simpa only [Real.rpow_zero, one_mul, neg_mul] using
      (integrable_rpow_mul_exp_neg_mul_sq hβ (s := 0) (by norm_num))
  have hFfin : (∫⁻ t : ℝ, F t) < ⊤ :=
    grad_lintegral_ofReal_finite hFi
  let B₁ := ENNReal.ofReal 2 * sphereArea univ
  let B₂ := ENNReal.ofReal (4 * Real.pi) * ∫⁻ t : ℝ, F t
  have hB₁ : B₁ < ⊤ :=
    lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sphereArea_univ_ne_top)
  have hB₂ : B₂ < ⊤ :=
    lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfin.ne)
  refine ⟨max B₁ B₂, max_lt_iff.mpr ⟨hB₁, hB₂⟩, ?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    calc
      _ ≤ ∫⁻ _ω : Sphere2, ENNReal.ofReal 2 ∂sphereArea := by
        apply lintegral_mono
        intro ω
        apply ENNReal.ofReal_le_ofReal
        have he : Real.exp (-β * (inner ℝ x ω.1) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
              (sq_nonneg _))
        exact (mul_le_of_le_one_right (by positivity : 0 ≤ 1 + ‖x‖) he).trans
          (by linarith)
      _ = B₁ := by rw [lintegral_const]
  · have hx1 : 1 < ‖x‖ := lt_of_not_ge hx
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx1
    have hxne : x ≠ 0 := norm_pos_iff.mp hx0
    have hm : Measurable (fun ω : Sphere2 => F (inner ℝ x ω.1)) := by
      unfold F
      fun_prop
    have hc : (1 + ‖x‖) * (2 * Real.pi / ‖x‖) ≤ 4 * Real.pi := by
      rw [← mul_div_assoc, div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_right hx1.le Real.pi_pos.le]
    have hsub :
        (∫⁻ t in Ioo (-‖x‖) ‖x‖, F t) ≤ ∫⁻ t : ℝ, F t := by
      calc
        _ ≤ ∫⁻ t in (univ : Set ℝ), F t :=
          lintegral_mono_set (subset_univ _)
        _ = _ := by rw [Measure.restrict_univ]
    refine le_trans ?_ (le_max_right _ _)
    have he (ω : Sphere2) :
        ENNReal.ofReal ((1 + ‖x‖) * Real.exp (-β * (inner ℝ x ω.1) ^ 2)) =
          ENNReal.ofReal (1 + ‖x‖) * F (inner ℝ x ω.1) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ‖x‖)]
    simp_rw [he]
    rw [lintegral_const_mul _ hm, sphere_dot_uniform x hxne F hFm,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ‖x‖)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hc) hsub bot_le bot_le

set_option maxHeartbeats 1800000 in
private lemma grad_kernel_ray_bound
    (m0 temp : ℝ) (u v : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (ω : Sphere2) (s : ℝ) (hs : 0 < s) :
    let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
    let β := 1 / (32 * temp)
    s * |gradKernel m0 temp u v (v + s • ω.1)| ≤
      (4 * temp * A + A) * (1 + s) ^ 2 *
        (Real.exp (-β * s ^ 2) *
          Real.exp (-β * (inner ℝ (v - u) ω.1) ^ 2)) := by
  intro A β
  let w := v + s • ω.1
  let a := inner ℝ (v - u) ω.1
  let E := Real.exp (-β * s ^ 2) * Real.exp (-β * a ^ 2)
  have hA : 0 < A := by
    unfold A
    positivity
  have hE : 0 < E := by
    unfold E
    positivity
  have hω : ‖ω.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  have hd : ‖v - w‖ = s := by
    unfold w
    rw [norm_sub_rev, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, hω, mul_one]
  have hq : (‖w - u‖ ^ 2 - ‖v - u‖ ^ 2) / s = 2 * a + s := by
    unfold w a
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, hω]
    field_simp
    <;> ring
  have ha : a ^ 2 ≤ ‖v - u‖ ^ 2 := by
    have hh : |a| ≤ ‖v - u‖ := by
      simpa only [a, hω, mul_one] using abs_real_inner_le_norm (v - u) ω.1
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) hh 2
  have hd2 : s ^ 2 ≤ 2 * (‖v - u‖ ^ 2 + ‖w - u‖ ^ 2) := by
    have ht : s ≤ ‖v - u‖ + ‖w - u‖ := by
      simpa only [hd, norm_sub_rev u w] using
        norm_sub_le_norm_sub_add_norm_sub v u w
    nlinarith [pow_le_pow_left₀ hs.le ht 2,
      sq_nonneg (‖v - u‖ - ‖w - u‖)]
  have hge :
      Real.exp (-(s ^ 2 + (2 * a + s) ^ 2) / (8 * temp)) ≤ E := by
    unfold E
    rw [← Real.exp_add, Real.exp_le_exp]
    have ha2 : 2 * a ^ 2 ≤ s ^ 2 + (2 * a + s) ^ 2 := by
      nlinarith [sq_nonneg (s + a)]
    unfold β
    field_simp
    <;> linarith [sq_nonneg s, sq_nonneg (2 * a + s)]
  have hle :
      Real.exp (-‖v - u‖ ^ 2 / (4 * temp)) *
        Real.exp (-‖w - u‖ ^ 2 / (4 * temp)) ≤ E := by
    unfold E
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    unfold β
    field_simp
    <;> linarith [sq_nonneg ‖v - u‖, sq_nonneg ‖w - u‖]
  have hroot (x : Vec3) :
      Real.sqrt (maxwellian m0 u temp x) =
        Real.sqrt A * Real.exp (-‖x - u‖ ^ 2 / (4 * temp)) := by
    change Real.sqrt (A * Real.exp (-‖x - u‖ ^ 2 / (2 * temp))) = _
    have hexp : Real.exp (-‖x - u‖ ^ 2 / (2 * temp)) =
        Real.exp (-‖x - u‖ ^ 2 / (4 * temp)) ^ 2 := by
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [Real.sqrt_mul hA.le, hexp, Real.sqrt_sq (Real.exp_pos _).le]
  let G := 4 * temp * A / s *
    Real.exp (-(s ^ 2 + (2 * a + s) ^ 2) / (8 * temp))
  let L := Real.sqrt (maxwellian m0 u temp v) * s *
    Real.sqrt (maxwellian m0 u temp w)
  have hG0 : 0 ≤ G := by
    unfold G
    positivity
  have hL0 : 0 ≤ L := by
    unfold L
    positivity
  have hG : s * G ≤ 4 * temp * A * E := by
    unfold G
    rw [← mul_assoc, mul_div_cancel₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hL : s * L ≤ A * s ^ 2 * E := by
    calc
      _ = (Real.sqrt A * Real.sqrt A) * s ^ 2 *
          (Real.exp (-‖v - u‖ ^ 2 / (4 * temp)) *
            Real.exp (-‖w - u‖ ^ 2 / (4 * temp))) := by
        unfold L
        rw [hroot v, hroot w]
        ring
      _ ≤ A * s ^ 2 * E := by
        rw [Real.mul_self_sqrt hA.le]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hk : gradKernel m0 temp u v w = G - L := by
    unfold gradKernel
    dsimp only
    rw [hd, hq]
  have habs : |G - L| ≤ G + L := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hG0,
      abs_of_nonneg hL0] using abs_sub_le G 0 L
  change s * |gradKernel m0 temp u v w| ≤
    (4 * temp * A + A) * (1 + s) ^ 2 * E
  rw [hk]
  calc
    _ ≤ s * (G + L) := mul_le_mul_of_nonneg_left habs hs.le
    _ ≤ 4 * temp * A * E + A * s ^ 2 * E := by
      rw [mul_add]
      exact add_le_add hG hL
    _ = (4 * temp * A + A * s ^ 2) * E := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE.le
      rw [add_mul]
      apply add_le_add
      · exact le_mul_of_one_le_right (by positivity)
          (by nlinarith [sq_nonneg s])
      · exact mul_le_mul_of_nonneg_left (by nlinarith) hA.le

private lemma grad_ray_weight (v w : Vec3) (s : ℝ) (hs : 0 < s)
    (hd : ‖v - w‖ = s) :
    1 + ang v ^ 2 / ang w ^ 2 ≤ 4 * (1 + s) ^ 2 := by
  have ht : ‖v‖ ≤ s + ‖w‖ := by
    simpa only [sub_add_cancel, hd] using norm_add_le (v - w) w
  have hsq : ‖v‖ ^ 2 ≤ 2 * (s ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) ht 2,
      sq_nonneg (s - ‖w‖)]
  have hr : ang v ^ 2 / ang w ^ 2 ≤ 2 * (1 + s ^ 2) := by
    rw [ang_sq, ang_sq, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖w‖)]
  nlinarith [sq_nonneg s]

set_option maxHeartbeats 1200000 in
private lemma grad_row_ray_bound
    (k : Vec3 → Vec3 → ℝ) (u v w : Vec3) (s a β C : ℝ)
    (hs : 0 < s) (hβ : 0 < β) (hC : 0 < C) (hd : ‖v - w‖ = s)
    (hk : s * |k v w| ≤ C * (1 + s) ^ 2 *
      (Real.exp (-β * s ^ 2) * Real.exp (-β * a ^ 2))) :
    s * (s * gradRow k v w) ≤
      4 * C * (2 + 2 * ‖u‖ + C) *
        ((1 + ‖v - u‖) * Real.exp (-β * a ^ 2)) *
        ((1 + s) ^ 6 * Real.exp (-β * s ^ 2)) := by
  let B := 2 + 2 * ‖u‖
  let E := Real.exp (-β * s ^ 2) * Real.exp (-β * a ^ 2)
  have hB : 0 < B := by
    unfold B
    positivity
  have hE : E ≤ 1 := by
    unfold E
    rw [← Real.exp_add, Real.exp_le_one_iff]
    exact add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sq_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sq_nonneg _))
  have hkv : s * |k v w| ≤ C * (1 + s) ^ 2 :=
    hk.trans (mul_le_of_le_one_right (by positivity) hE)
  have hv : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - u) u
  have hw : ‖w‖ ≤ s + ‖v‖ := by
    simpa only [sub_add_cancel, norm_sub_rev w v, hd] using norm_add_le (w - v) v
  have hb1 : 1 ≤ B * (1 + ‖v - u‖) := by
    unfold B
    nlinarith [norm_nonneg u, norm_nonneg (v - u),
      mul_nonneg (norm_nonneg u) (norm_nonneg (v - u))]
  have hbase :
      1 + ‖v‖ + ‖w‖ ≤ B * (1 + ‖v - u‖) * (1 + s) := by
    calc
      _ ≤ B * (1 + ‖v - u‖) + s := by
        unfold B
        nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg (v - u))]
      _ ≤ _ := by
        rw [mul_add (B * (1 + ‖v - u‖)) 1 s, mul_one]
        exact add_le_add le_rfl (le_mul_of_one_le_left hs.le hb1)
  have hsize : s * gradSize k v w ≤ (B + C) * (1 + s) ^ 2 * (1 + ‖v - u‖) := by
    unfold gradSize
    rw [mul_add]
    calc
      _ ≤ (1 + s) * (B * (1 + ‖v - u‖) * (1 + s)) +
          C * (1 + s) ^ 2 * (1 + ‖v - u‖) := by
        apply add_le_add
        · exact mul_le_mul (by linarith) hbase (by positivity) (by positivity)
        · exact hkv.trans (le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (norm_nonneg _)))
      _ = _ := by ring
  have hsize0 : 0 ≤ gradSize k v w := by
    unfold gradSize
    positivity
  have hweight := grad_ray_weight v w s hs hd
  calc
    _ = (1 + ang v ^ 2 / ang w ^ 2) * (s * |k v w|) *
          (s * gradSize k v w) := by
      unfold gradRow
      ring
    _ ≤ (4 * (1 + s) ^ 2) *
          (C * (1 + s) ^ 2 * (Real.exp (-β * s ^ 2) * Real.exp (-β * a ^ 2))) *
          ((B + C) * (1 + s) ^ 2 * (1 + ‖v - u‖)) := by
      exact mul_le_mul
        (mul_le_mul hweight hk (by positivity) (by positivity))
        hsize (mul_nonneg hs.le hsize0) (by positivity)
    _ = _ := by
      unfold B
      ring

set_option maxHeartbeats 2000000 in
private lemma grad_rows_from_rays
    (k : Vec3 → Vec3 → ℝ) (hk : Measurable (Function.uncurry k))
    (u : Vec3) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (hray : ∀ (v : Vec3) (ω : Sphere2) (s : ℝ), 0 < s →
      s * (s * gradRow k v (v + s • ω.1)) ≤
        C * ((1 + ‖v - u‖) * Real.exp (-β * (inner ℝ (v - u) ω.1) ^ 2)) *
          ((1 + s) ^ 6 * Real.exp (-β * s ^ 2))) :
    GradRows k := by
  obtain ⟨B, hB, hangular⟩ := grad_angular_bound β hβ
  let R : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal ((1 + s) ^ 6 * Real.exp (-β * s ^ 2))
  let J := ∫⁻ s in Ioi (0 : ℝ), R s
  have hRm : Measurable R := by
    unfold R
    fun_prop
  have hJ : J < ⊤ :=
    grad_lintegral_ofReal_finite (grad_radial_moments β hβ 6)
  let D := ENNReal.ofReal C * (B * J)
  have hD : D < ⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hB.ne hJ.ne))
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro v
  have hkv : Measurable (k v) :=
    hk.comp (show Measurable (fun w : Vec3 => (v, w)) by fun_prop)
  have hrm : Measurable (gradRow k v) := by
    unfold gradRow gradSize ang angR
    simp_rw [← Real.norm_eq_abs]
    fun_prop
  have hr0 (w : Vec3) : 0 ≤ gradRow k v w := by
    unfold gradRow gradSize
    positivity
  let H : Vec3 → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (gradRow k v w)
  have hH : Measurable H := by
    unfold H
    fun_prop
  have he :
      (∫⁻ w : Vec3, ENNReal.ofReal (gradRow k v w)) =
        ∫⁻ w : Vec3, H w / ENNReal.ofReal ‖v - w‖ := by
    apply lintegral_congr_ae
    filter_upwards [grad_ae_ne v] with w hw
    have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
    unfold H
    rw [mul_comm (ENNReal.ofReal ‖v - w‖), ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top]
  let P : Sphere2 → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((1 + ‖v - u‖) * Real.exp (-β * (inner ℝ (v - u) ω.1) ^ 2))
  have hPm : Measurable P := by
    unfold P
    fun_prop
  have hPJ : Measurable (fun ω : Sphere2 => P ω * J) :=
    hPm.mul measurable_const
  have hinner (ω : Sphere2) :
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * H (v + s • ω.1)) ≤
        ENNReal.ofReal C * (P ω * J) := by
    rw [← mul_assoc]
    unfold J
    rw [← lintegral_const_mul _ hRm]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    have hω : ‖ω.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
    have hd : ‖v - (v + s • ω.1)‖ = s := by
      rw [norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, hω, mul_one]
    unfold H P R
    rw [hd, ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hs.le,
      ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hray v ω s hs)
  have hbound : (∫⁻ w : Vec3, ENNReal.ofReal (gradRow k v w)) ≤ D := by
    rw [he, lintegral_div_norm_eq_sphere_radial v H hH]
    calc
      _ ≤ ∫⁻ ω : Sphere2, ENNReal.ofReal C * (P ω * J) ∂sphereArea :=
        lintegral_mono hinner
      _ = ENNReal.ofReal C * ((∫⁻ ω : Sphere2, P ω ∂sphereArea) * J) := by
        rw [lintegral_const_mul _ hPJ, lintegral_mul_const _ hPm]
      _ ≤ D := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hangular (v - u)) bot_le) bot_le
  have hi : Integrable (gradRow k v) := by
    refine ⟨hrm.aestronglyMeasurable, ?_⟩
    change (∫⁻ w : Vec3, ‖gradRow k v w‖ₑ) < ⊤
    have hn (w : Vec3) :
        ‖gradRow k v w‖ₑ = ENNReal.ofReal (gradRow k v w) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hr0 w)]
    simp_rw [hn]
    exact lt_of_le_of_lt hbound hD
  refine ⟨hi, ?_⟩
  have hreal := ENNReal.toReal_mono hD.ne hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hr0),
    ENNReal.toReal_ofReal (integral_nonneg hr0)] at hreal
  exact hreal.trans (le_add_of_nonneg_right zero_le_one)

private lemma grad_row_estimate
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    GradRows (gradKernel m0 temp u) := by
  let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  let β := 1 / (32 * temp)
  let C := 4 * temp * A + A
  have hA : 0 < A := by
    unfold A
    positivity
  have hβ : 0 < β := by
    unfold β
    positivity
  have hC : 0 < C := by
    unfold C
    positivity
  refine grad_rows_from_rays (gradKernel m0 temp u)
    (gradKernel_measurable m0 temp u) u β
    (4 * C * (2 + 2 * ‖u‖ + C)) hβ (by positivity) ?_
  intro v ω s hs
  have hω : ‖ω.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  have hd : ‖v - (v + s • ω.1)‖ = s := by
    rw [norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, hω, mul_one]
  exact grad_row_ray_bound (gradKernel m0 temp u) u v (v + s • ω.1)
    s (inner ℝ (v - u) ω.1) β C hs hβ hC hd
    (grad_kernel_ray_bound m0 temp u v hm0 htemp ω s hs)

private lemma gradSize_one_le (k : Vec3 → Vec3 → ℝ) (v w : Vec3) :
    1 ≤ gradSize k v w := by
  unfold gradSize
  linarith [norm_nonneg v, norm_nonneg w, abs_nonneg (k v w)]

private lemma grad_weight_abs_le (k : Vec3 → Vec3 → ℝ) (v w : Vec3) :
    ang v ^ 2 / ang w ^ 2 * |k v w| ≤
      (1 + ang v ^ 2 / ang w ^ 2) * |k v w| := by
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private lemma grad_weight_domination
    (k : Vec3 → Vec3 → ℝ) (v w : Vec3) :
    ang v ^ 2 / ang w ^ 2 * |k v w| ≤ gradRow k v w := by
  have h : 0 ≤ (1 + ang v ^ 2 / ang w ^ 2) * |k v w| := by
    positivity
  exact (grad_weight_abs_le k v w).trans
    (le_mul_of_one_le_right h (gradSize_one_le k v w))

private lemma grad_integral_bound
    (k : Vec3 → Vec3 → ℝ) (v : Vec3) (A r : ℝ)
    (hA : 0 < A) (hr : 0 < r)
    (hi : Integrable (gradRow k v))
    (hb : (∫ w : Vec3, gradRow k v w) ≤ A)
    (f : Vec3 → ℝ) (hf : Measurable f)
    (hf0 : ∀ w, 0 ≤ f w)
    (hdom : ∀ w, r * f w ≤ gradRow k v w) :
    r * (∫ w : Vec3, f w) ≤ A := by
  have hri : Integrable (fun w => r * f w) := by
    apply hi.mono' (measurable_const.mul hf).aestronglyMeasurable
    filter_upwards with w
    change ‖r * f w‖ ≤ gradRow k v w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le (hf0 w))]
    exact hdom w
  rw [← integral_const_mul]
  exact (integral_mono hri hi hdom).trans hb

private lemma grad_section_measurable (k : Vec3 → Vec3 → ℝ)
    (hk : Measurable (Function.uncurry k)) (v : Vec3) :
    Measurable (k v) := by
  exact hk.comp (show Measurable (fun w : Vec3 => (v, w)) by fun_prop)

set_option maxHeartbeats 2400000 in
private lemma grad_cutoffs (k : Vec3 → Vec3 → ℝ)
    (hk : Measurable (Function.uncurry k)) (hrows : GradRows k) :
    ∃ Ck : ℝ, 0 < Ck ∧
      (∀ v : Vec3, (∫ w : Vec3, (ang v ^ 2 / ang w ^ 2) * |k v w|) ≤ Ck) ∧
      (∀ N : ℕ, 0 < N → ∃ kN : Vec3 → Vec3 → ℝ,
        Measurable (Function.uncurry kN) ∧
        (∃ B R : ℝ, ∀ v w, |kN v w| ≤ B ∧ (R < ‖v‖ ∨ R < ‖w‖ → kN v w = 0)) ∧
        ∀ v : Vec3, (∫ w : Vec3, (ang v ^ 2 / ang w ^ 2) * |k v w - kN v w|) ≤
          (N : ℝ)⁻¹) := by
  obtain ⟨A, hA, hrow⟩ := hrows
  have h (angV : Vec3) : Measurable (k angV) :=
    grad_section_measurable k hk angV
  have hang : Measurable ang := by
    unfold ang angR
    fun_prop
  refine ⟨A, hA, ?_, ?_⟩
  · intro v
    have hi := grad_integral_bound k v A 1 hA one_pos (hrow v).1 (hrow v).2
      (fun w => ang v ^ 2 / ang w ^ 2 * |k v w|)
      (by
        have hkv := h v
        fun_prop)
      (fun w => by positivity)
      (fun w => by simpa only [one_mul] using grad_weight_domination k v w)
    simpa only [one_mul] using hi
  · intro N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    let R : ℝ := (N : ℝ) * A
    have hR : 0 < R := mul_pos hNr hA
    let kN : Vec3 → Vec3 → ℝ := fun v w =>
      if gradSize k v w ≤ R then k v w else 0
    have habsk : Measurable (fun z : Vec3 × Vec3 => |k z.1 z.2|) := by
      simp_rw [← Real.norm_eq_abs]
      exact hk.norm
    have hs : Measurable (fun z : Vec3 × Vec3 => gradSize k z.1 z.2) := by
      unfold gradSize
      exact ((measurable_const.add measurable_fst.norm).add
        measurable_snd.norm).add habsk
    have hkN : Measurable (Function.uncurry kN) := by
      exact Measurable.ite (measurableSet_le hs measurable_const) hk measurable_const
    refine ⟨kN, hkN, ⟨R, R, ?_⟩, ?_⟩
    · intro v w
      by_cases hsmall : gradSize k v w ≤ R
      · have habs : |k v w| ≤ R := by
          unfold gradSize at hsmall
          linarith [norm_nonneg v, norm_nonneg w]
        have hv : ‖v‖ ≤ R := by
          unfold gradSize at hsmall
          linarith [norm_nonneg w, abs_nonneg (k v w)]
        have hw : ‖w‖ ≤ R := by
          unfold gradSize at hsmall
          linarith [norm_nonneg v, abs_nonneg (k v w)]
        refine ⟨by simpa [kN, hsmall] using habs, ?_⟩
        rintro (hv' | hw')
        · exact (hv.not_gt hv').elim
        · exact (hw.not_gt hw').elim
      · have hz : kN v w = 0 := if_neg hsmall
        refine ⟨?_, fun _ => hz⟩
        rw [hz, abs_zero]
        exact hR.le
    · intro v
      have hkv : Measurable (k v) := h v
      have hkNv : Measurable (kN v) :=
        grad_section_measurable kN hkN v
      have hdom (w : Vec3) :
          R * (ang v ^ 2 / ang w ^ 2 * |k v w - kN v w|) ≤ gradRow k v w := by
        by_cases hsmall : gradSize k v w ≤ R
        · have hz : 0 ≤ gradRow k v w := by
            unfold gradRow
            have hsize := (show (0 : ℝ) ≤ 1 by norm_num).trans
              (gradSize_one_le k v w)
            positivity
          simpa [kN, hsmall] using hz
        · have hlarge : R ≤ gradSize k v w := le_of_not_ge hsmall
          have hleft : 0 ≤ ang v ^ 2 / ang w ^ 2 * |k v w| := by
            positivity
          have hsize : 0 ≤ gradSize k v w := hR.le.trans hlarge
          simp only [kN, if_neg hsmall, sub_zero]
          calc
            R * (ang v ^ 2 / ang w ^ 2 * |k v w|) ≤
                gradSize k v w * (ang v ^ 2 / ang w ^ 2 * |k v w|) :=
              mul_le_mul_of_nonneg_right hlarge hleft
            _ ≤ gradSize k v w * ((1 + ang v ^ 2 / ang w ^ 2) * |k v w|) :=
              mul_le_mul_of_nonneg_left (grad_weight_abs_le k v w) hsize
            _ = gradRow k v w := mul_comm _ _
      have hdiff : Measurable (fun w => |k v w - kN v w|) := by
        simp_rw [← Real.norm_eq_abs]
        exact (hkv.sub hkNv).norm
      have hi := grad_integral_bound k v A R hA hR (hrow v).1 (hrow v).2
        (fun w => ang v ^ 2 / ang w ^ 2 * |k v w - kN v w|)
        ((measurable_const.div (hang.pow_const (2 : ℕ))).mul hdiff)
        (fun w => by positivity) hdom
      apply le_of_mul_le_mul_left _ hR
      refine hi.trans (le_of_eq ?_)
      dsimp [R]
      field_simp

private noncomputable def gradEnergy (M g : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, nu M v * g v ^ 2 / M v

private noncomputable def gradPair (M : Vec3 → ℝ)
    (k : Vec3 → Vec3 → ℝ) (g : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, (∫ w : Vec3, k v w * (g w / Real.sqrt (M w))) *
    (g v / Real.sqrt (M v))

private def GradAdmissible (M g : Vec3 → ℝ) : Prop :=
  Measurable g ∧
    Integrable (fun v => nu M v * g v ^ 2 / M v) ∧
    (∫ v, g v) = 0 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 0

private noncomputable def gradDefect (M g : Vec3 → ℝ)
    (z : (Vec3 × Vec3) × Sphere2) : ℝ :=
  let v := z.1.1
  let w := z.1.2
  let r := fun x => g x / M x
  ‖v - w‖ * M v * M w *
    (r (vPost v w z.2.1) + r (wPost v w z.2.1) - (r v + r w)) ^ 2 / 4

set_option maxHeartbeats 1800000 in
private lemma grad_gaussian_moment
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    Integrable (fun w : Vec3 =>
      (1 + ‖w‖ ^ 2) ^ 2 * maxwellian m0 u temp w) := by
  let M := maxwellian m0 u temp
  let A := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  let L := 1 + 2 * ‖u‖ ^ 2 + 16 * temp
  let F : Vec3 → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ 2 * Real.sqrt (M w)
  have hA : 0 < A := by
    unfold A
    positivity
  have hL : 0 < L := by
    unfold L
    positivity
  have hM (w : Vec3) : 0 < M w := maxwellian_pos hm0 htemp u w
  have hFm : Measurable F := by
    unfold F M maxwellian
    fun_prop
  have hbound (w : Vec3) : |F w| ≤ L ^ 2 * Real.sqrt A := by
    let z := ‖w - u‖ ^ 2 / (8 * temp)
    have hz : 0 ≤ z := by
      unfold z
      positivity
    have ht : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - u) u
    have hs : ‖w‖ ^ 2 ≤ 2 * (‖w - u‖ ^ 2 + ‖u‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg w) ht 2,
        sq_nonneg (‖w - u‖ - ‖u‖)]
    have htz : 16 * temp * z = 2 * ‖w - u‖ ^ 2 := by
      unfold z
      field_simp
      <;> ring
    have hp : 1 + ‖w‖ ^ 2 ≤ L * Real.exp z := by
      calc
        _ ≤ L * (z + 1) := by
          unfold L
          nlinarith [mul_nonneg (sq_nonneg ‖u‖) hz]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hL.le
    have he : Real.sqrt (M w) = Real.sqrt A * Real.exp (-2 * z) := by
      change Real.sqrt (A * Real.exp (-‖w - u‖ ^ 2 / (2 * temp))) = _
      have hexp : Real.exp (-‖w - u‖ ^ 2 / (2 * temp)) =
          Real.exp (-2 * z) ^ 2 := by
        rw [pow_two (Real.exp _), ← Real.exp_add]
        congr 1
        unfold z
        ring
      rw [Real.sqrt_mul hA.le, hexp, Real.sqrt_sq (Real.exp_pos _).le]
    have hF0 : 0 ≤ F w := by
      unfold F
      positivity
    rw [abs_of_nonneg hF0]
    unfold F
    calc
      _ ≤ (L * Real.exp z) ^ 2 * Real.sqrt (M w) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hp 2) (Real.sqrt_nonneg _)
      _ = L ^ 2 * Real.sqrt A *
          (Real.exp z * Real.exp z * Real.exp (-2 * z)) := by
        rw [he]
        ring
      _ = L ^ 2 * Real.sqrt A := by
        rw [← Real.exp_add, ← Real.exp_add,
          show z + z + -2 * z = 0 by ring, Real.exp_zero, mul_one]
  have hi := grad_gaussian_weight m0 temp u u hm0 htemp F hFm
    (L ^ 2 * Real.sqrt A) (by positivity)
    (by
      intro w hw
      calc
        _ ≤ ‖u - w‖ * (L ^ 2 * Real.sqrt A) :=
          mul_le_mul_of_nonneg_left (hbound w) (norm_nonneg _)
        _ ≤ (1 + ‖u - w‖ ^ 2) * (L ^ 2 * Real.sqrt A) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg (‖u - w‖ - 1)]
        _ = _ := mul_comm _ _)
  refine hi.congr ?_
  filter_upwards with w
  change (1 + ‖w‖ ^ 2) ^ 2 * Real.sqrt (M w) * Real.sqrt (M w) =
    (1 + ‖w‖ ^ 2) ^ 2 * M w
  rw [mul_assoc, Real.mul_self_sqrt (hM w).le]

private lemma grad_nu_integrable
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hi : Integrable (fun w : Vec3 => (1 + ‖w‖ ^ 2) ^ 2 * M w))
    (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * M w) := by
  apply (hi.const_mul (1 + ‖v‖)).mono'
    (show Measurable (fun w => ‖v - w‖ * M w) by fun_prop).aestronglyMeasurable
  filter_upwards with w
  change ‖‖v - w‖ * M w‖ ≤ (1 + ‖v‖) * ((1 + ‖w‖ ^ 2) ^ 2 * M w)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hM w).le),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hM w).le
  calc
    _ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
    _ ≤ (1 + ‖v‖) * (1 + ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w‖ - 1),
        mul_nonneg (norm_nonneg v) (sq_nonneg ‖w‖)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (‖w‖ ^ 2), sq_nonneg ‖w‖]

set_option maxHeartbeats 1000000 in
private lemma grad_nu_lower
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    (hi : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * M w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ ≤ nu M v := by
  let f : Vec3 → ℝ := fun w => max (‖w‖ - 1) 0 * M w
  let g : Vec3 → ℝ := fun w => max (1 - ‖w‖) 0 * M w
  have hfc : Continuous f := by
    unfold f
    fun_prop
  have hgc : Continuous g := by
    unfold g
    fun_prop
  have hf0 (w : Vec3) : 0 ≤ f w :=
    mul_nonneg (le_max_right _ _) (hM w).le
  have hg0 (w : Vec3) : 0 ≤ g w :=
    mul_nonneg (le_max_right _ _) (hM w).le
  have hf (v : Vec3) (hv : ‖v‖ ≤ 1) (w : Vec3) :
      f w ≤ ‖v - w‖ * M w := by
    apply mul_le_mul_of_nonneg_right _ (hM w).le
    apply max_le _ (norm_nonneg _)
    have ht : ‖w‖ ≤ ‖v - w‖ + ‖v‖ := by
      simpa only [sub_add_cancel, norm_sub_rev w v] using norm_add_le (w - v) v
    linarith
  have hg (v : Vec3) (hv : 1 ≤ ‖v‖) (w : Vec3) :
      g w ≤ ‖v - w‖ * M w := by
    apply mul_le_mul_of_nonneg_right _ (hM w).le
    apply max_le _ (norm_nonneg _)
    have ht : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - w) w
    linarith
  have hfi : Integrable f := by
    apply (hi 0).mono' hfc.measurable.aestronglyMeasurable
    filter_upwards with w
    change ‖f w‖ ≤ ‖(0 : Vec3) - w‖ * M w
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 w)]
    exact hf 0 (by simp) w
  have hgi : Integrable g := by
    apply (hi (stdBasis 0)).mono' hgc.measurable.aestronglyMeasurable
    filter_upwards with w
    change ‖g w‖ ≤ ‖stdBasis 0 - w‖ * M w
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 w)]
    exact hg (stdBasis 0) (stdBasis_norm 0).ge w
  have hfp : 0 < ∫ w, f w := by
    rw [integral_pos_iff_support_of_nonneg hf0 hfi]
    have ho : IsOpen (Function.support f) :=
      isOpen_ne_fun hfc continuous_const
    apply ho.measure_pos volume
    refine ⟨(2 : ℝ) • stdBasis 0, ?_⟩
    change f ((2 : ℝ) • stdBasis 0) ≠ 0
    apply ne_of_gt
    unfold f
    apply mul_pos _ (hM _)
    apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [norm_smul, stdBasis_norm, Real.norm_eq_abs]
    norm_num
  have hgp : 0 < ∫ w, g w := by
    rw [integral_pos_iff_support_of_nonneg hg0 hgi]
    have ho : IsOpen (Function.support g) :=
      isOpen_ne_fun hgc continuous_const
    apply ho.measure_pos volume
    refine ⟨0, ?_⟩
    change g 0 ≠ 0
    apply ne_of_gt
    unfold g
    apply mul_pos _ (hM _)
    norm_num
  refine ⟨min (∫ w, f w) (∫ w, g w), lt_min hfp hgp, ?_⟩
  intro v
  rcases le_total ‖v‖ 1 with hv | hv
  · exact (min_le_left _ _).trans (integral_mono hfi (hi v) (hf v hv))
  · exact (min_le_right _ _).trans (integral_mono hgi (hi v) (hg v hv))

private lemma grad_normalized_sq
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hg : GradAdmissible M g)
    (δ : ℝ) (hδ : 0 < δ) (hν : ∀ v, δ ≤ nu M v) :
    Integrable (fun v => (g v / Real.sqrt (M v)) ^ 2) ∧
      δ * (∫ v, (g v / Real.sqrt (M v)) ^ 2) ≤ gradEnergy M g := by
  have hgm := hg.1
  have hi := hg.2.1
  have hm : Measurable (fun v => (g v / Real.sqrt (M v)) ^ 2) := by
    fun_prop
  have hle (v : Vec3) :
      δ * (g v / Real.sqrt (M v)) ^ 2 ≤ nu M v * g v ^ 2 / M v := by
    rw [div_pow, Real.sq_sqrt (hM v).le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hν v) (sq_nonneg _)) (hM v).le
  have hi2 : Integrable (fun v => (g v / Real.sqrt (M v)) ^ 2) := by
    apply (hi.const_mul δ⁻¹).mono' hm.aestronglyMeasurable
    filter_upwards with v
    change ‖(g v / Real.sqrt (M v)) ^ 2‖ ≤ δ⁻¹ * (nu M v * g v ^ 2 / M v)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hδ]
    exact hle v
  refine ⟨hi2, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono (hi2.const_mul δ) hi hle

set_option maxHeartbeats 1000000 in
private lemma grad_integrable_moments
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hgm : Measurable g)
    (hMi : Integrable (fun v : Vec3 => (1 + ‖v‖ ^ 2) ^ 2 * M v))
    (hi2 : Integrable (fun v => (g v / Real.sqrt (M v)) ^ 2)) :
    Integrable g ∧ Integrable (fun v => g v • v) ∧
      Integrable (fun v => ‖v‖ ^ 2 * g v) := by
  let B : Vec3 → ℝ := fun v =>
    (1 + ‖v‖ ^ 2) ^ 2 * M v + (g v / Real.sqrt (M v)) ^ 2
  have hBi : Integrable B := hMi.add hi2
  have hbound (v : Vec3) : (1 + ‖v‖ ^ 2) * |g v| ≤ B v := by
    let a := (1 + ‖v‖ ^ 2) * Real.sqrt (M v)
    let b := g v / Real.sqrt (M v)
    have hr := (Real.sqrt_pos.mpr (hM v)).ne'
    have ha : a ^ 2 = (1 + ‖v‖ ^ 2) ^ 2 * M v := by
      unfold a
      rw [mul_pow, Real.sq_sqrt (hM v).le]
    have hab : a * b = (1 + ‖v‖ ^ 2) * g v := by
      unfold a b
      field_simp
    have hsq : |a * b| ≤ a ^ 2 + b ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b),
        sq_nonneg a, sq_nonneg b]
    rw [hab, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖v‖ ^ 2),
      ha] at hsq
    exact hsq
  refine ⟨?_, ?_, ?_⟩
  · apply hBi.mono' hgm.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg ‖v‖))).trans (hbound v)
  · have hm : Measurable (fun v => g v • v) := by fun_prop
    apply hBi.mono' hm.aestronglyMeasurable
    filter_upwards with v
    change ‖g v • v‖ ≤ B v
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (‖v‖ - 1)] : ‖v‖ ≤ 1 + ‖v‖ ^ 2)
      (abs_nonneg _)).trans (hbound v)
  · have hm : Measurable (fun v => ‖v‖ ^ 2 * g v) := by fun_prop
    apply hBi.mono' hm.aestronglyMeasurable
    filter_upwards with v
    change ‖‖v‖ ^ 2 * g v‖ ≤ B v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans (hbound v)

private lemma grad_loss_integrable
    (g : Vec3 → ℝ) (hgm : Measurable g)
    (hi0 : Integrable g) (hi1 : Integrable (fun v => g v • v))
    (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) := by
  have hm : Measurable (fun w => ‖v - w‖ * g w) := by fun_prop
  apply ((hi0.norm.const_mul ‖v‖).add hi1.norm).mono'
    hm.aestronglyMeasurable
  filter_upwards with w
  change ‖‖v - w‖ * g w‖ ≤ ‖v‖ * ‖g w‖ + ‖g w • w‖
  rw [norm_mul, norm_norm, norm_smul, mul_comm ‖g w‖ ‖w‖, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)

private lemma grad_row_sq_le (k : Vec3 → Vec3 → ℝ) (v w : Vec3) :
    |k v w| ^ 2 ≤ gradRow k v w := by
  have hs : |k v w| ≤ gradSize k v w := by
    unfold gradSize
    exact le_add_of_nonneg_left (by positivity)
  have hw : |k v w| ≤ (1 + ang v ^ 2 / ang w ^ 2) * |k v w| :=
    le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
  rw [pow_two]
  exact mul_le_mul hw hs (abs_nonneg _) (by positivity)

private lemma grad_row_mul_integrable
    (k : Vec3 → Vec3 → ℝ) (hk : Measurable (Function.uncurry k))
    (hrows : GradRows k) (f : Vec3 → ℝ) (hf : Measurable f)
    (hi : Integrable (fun w => f w ^ 2)) (v : Vec3) :
    Integrable (fun w => k v w * f w) := by
  obtain ⟨A, hA, hrow⟩ := hrows
  have hm := (grad_section_measurable k hk v).mul hf
  apply ((hrow v).1.add hi).mono' hm.aestronglyMeasurable
  filter_upwards with w
  change ‖k v w * f w‖ ≤ gradRow k v w + f w ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |k v w| ^ 2 + |f w| ^ 2 := by
      nlinarith [sq_nonneg (|k v w| - |f w|),
        sq_nonneg |k v w|, sq_nonneg |f w|]
    _ ≤ _ := by
      rw [sq_abs (f w)]
      exact add_le_add (grad_row_sq_le k v w) le_rfl

set_option maxHeartbeats 1600000 in
private lemma grad_linOpK_general
    (hZ5 : ZhuCarlemanZ5)
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (g : Vec3 → ℝ) (hgm : Measurable g)
    (hi0 : Integrable g) (hi1 : Integrable (fun v => g v • v))
    (hi2 : Integrable (fun v => (g v / Real.sqrt (maxwellian m0 u temp v)) ^ 2)) :
    let M := maxwellian m0 u temp
    let k := gradKernel m0 temp u
    ∀ v, linOpK M g v = Real.sqrt (M v) *
      ∫ w : Vec3, k v w * (g w / Real.sqrt (M w)) := by
  intro M k v
  let D := gradGainDensity m0 temp u
  have hM (w : Vec3) : 0 < M w := maxwellian_pos hm0 htemp u w
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hki := grad_row_mul_integrable k (gradKernel_measurable m0 temp u)
    (grad_row_estimate m0 temp u hm0 htemp)
    (fun w => g w / Real.sqrt (M w)) (by fun_prop) hi2 v
  have hli := grad_loss_integrable g hgm hi0 hi1 v
  have hscale (w : Vec3) :
      Real.sqrt (M v) * (k v w * (g w / Real.sqrt (M w))) =
        2 * (D v w * g w) - M v * (‖v - w‖ * g w) := by
    have hs := gradKernel_scaled m0 temp u v w hm0 htemp
    change Real.sqrt (M v) * k v w =
      2 * (D v w * Real.sqrt (M w)) -
        M v * (‖v - w‖ * Real.sqrt (M w)) at hs
    have hr := (Real.sqrt_pos.mpr (hM w)).ne'
    rw [← mul_assoc, hs]
    field_simp
    <;> ring
  have hgi : Integrable (fun w => D v w * g w) := by
    have hi := ((hki.const_mul (Real.sqrt (M v))).add
      (hli.const_mul (M v))).const_mul (1 / 2 : ℝ)
    refine hi.congr ?_
    filter_upwards with w
    change (1 / 2 : ℝ) *
        (Real.sqrt (M v) * (k v w * (g w / Real.sqrt (M w))) +
          M v * (‖v - w‖ * g w)) = D v w * g w
    rw [hscale]
    ring
  have hq := grad_carleman_integral hZ5 m0 temp u hm0 htemp v g hgm hgi
  change Qplus M g v = ∫ w : Vec3, D v w * g w at hq
  rw [linOpK, hq, nu, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hgi.const_mul 2) (hli.const_mul (M v))]
  exact integral_congr_ae (Eventually.of_forall fun w => (hscale w).symm)

private abbrev GradZ := (Vec3 × Vec3) × Sphere2

private abbrev GradX := (Vec3 × Vec3) × (Vec3 × Vec3)

private noncomputable abbrev gradμ : Measure GradZ :=
  (volume.prod volume).prod sphereProb

private noncomputable def gradConfig (z : GradZ) : GradX :=
  (z.1, vPost z.1.1 z.1.2 z.2.1, wPost z.1.1 z.1.2 z.2.1)

private def gradSwap (x : GradX) : GradX :=
  ((x.1.2, x.1.1), x.2)

private noncomputable def gradWt (M : Vec3 → ℝ) (z : GradZ) : ℝ :=
  ‖z.1.1 - z.1.2‖ * (M z.1.1 * M z.1.2)

private noncomputable def gradObs (M : Vec3 → ℝ) (F : GradX → ℝ)
    (z : GradZ) : ℝ :=
  gradWt M z * F (gradConfig z)

private def GradPreserves (M : Vec3 → ℝ) (e : GradX → GradX) : Prop :=
  ∀ F : GradX → ℝ≥0∞, Measurable F →
    (∫⁻ z, ENNReal.ofReal (gradWt M z) * F (gradConfig z) ∂gradμ) =
      ∫⁻ z, ENNReal.ofReal (gradWt M z) * F (e (gradConfig z)) ∂gradμ

private lemma gradConfig_meas : Measurable gradConfig := by
  unfold gradConfig vPost wPost
  fun_prop

private lemma gradSwap_meas : Measurable gradSwap := by
  unfold gradSwap
  fun_prop

private lemma gradWt_meas (M : Vec3 → ℝ) (hM : Measurable M) :
    Measurable (gradWt M) := by
  unfold gradWt
  fun_prop

private lemma gradObs_meas (M : Vec3 → ℝ) (hM : Measurable M)
    (F : GradX → ℝ) (hF : Measurable F) :
    Measurable (gradObs M F) :=
  (gradWt_meas M hM).mul (hF.comp gradConfig_meas)

private lemma grad_triple_lintegral (f : GradZ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂gradμ) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, f ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 =>
      ∫⁻ σ : Sphere2, f (p, σ) ∂sphereProb) :=
    hf.lintegral_prod_right'
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_prod _ hm.aemeasurable

private lemma grad_triple_lintegral_rev (f : GradZ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂gradμ) =
      ∫⁻ w : Vec3, ∫⁻ v : Vec3, ∫⁻ σ : Sphere2, f ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 =>
      ∫⁻ σ : Sphere2, f (p, σ) ∂sphereProb) :=
    hf.lintegral_prod_right'
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_prod_symm _ hm.aemeasurable

set_option maxHeartbeats 1200000 in
private lemma grad_preserves_swap (M : Vec3 → ℝ) (hM : Measurable M) :
    GradPreserves M gradSwap := by
  intro F hF
  have h₁ : Measurable (fun z : GradZ => ENNReal.ofReal (gradWt M z) * F (gradConfig z)) :=
    (gradWt_meas M hM).ennreal_ofReal.mul (hF.comp gradConfig_meas)
  have h₂ : Measurable (fun z : GradZ =>
      ENNReal.ofReal (gradWt M z) * F (gradSwap (gradConfig z))) :=
    (gradWt_meas M hM).ennreal_ofReal.mul
      (hF.comp (gradSwap_meas.comp gradConfig_meas))
  rw [grad_triple_lintegral _ h₁, grad_triple_lintegral_rev _ h₂]
  apply lintegral_congr_ae
  filter_upwards with v
  apply lintegral_congr_ae
  filter_upwards with w
  apply lintegral_congr_ae
  filter_upwards with σ
  simp only [gradWt, gradConfig, gradSwap, vPost, wPost,
    norm_sub_rev w v, add_comm w v, mul_comm (M w) (M v)]

set_option maxHeartbeats 1800000 in
private lemma grad_preserves_exchange
    (m0 temp : ℝ) (u : Vec3) :
    GradPreserves (maxwellian m0 u temp) Prod.swap := by
  let M := maxwellian m0 u temp
  have hM : Measurable M := by
    unfold M maxwellian
    fun_prop
  intro F hF
  let G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w a b =>
    ENNReal.ofReal (M v * M w) * F ((v, w), (a, b))
  have hG : Measurable (fun p : GradX =>
      G p.1.1 p.1.2 p.2.1 p.2.2) := by
    unfold G
    fun_prop
  have h₁ : Measurable (fun z : GradZ => ENNReal.ofReal (gradWt M z) * F (gradConfig z)) :=
    (gradWt_meas M hM).ennreal_ofReal.mul (hF.comp gradConfig_meas)
  have h₂ : Measurable (fun z : GradZ =>
      ENNReal.ofReal (gradWt M z) * F (Prod.swap (gradConfig z))) :=
    (gradWt_meas M hM).ennreal_ofReal.mul
      (hF.comp (measurable_swap.comp gradConfig_meas))
  rw [grad_triple_lintegral _ h₁, grad_triple_lintegral _ h₂]
  refine Eq.trans ?_ ((collision_exchange_lintegral G hG).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards with v
    apply lintegral_congr_ae
    filter_upwards with w
    apply lintegral_congr_ae
    filter_upwards with σ
    simp only [gradWt, gradConfig, G, ENNReal.ofReal_mul (norm_nonneg _),
      mul_assoc]
  · apply lintegral_congr_ae
    filter_upwards with v
    apply lintegral_congr_ae
    filter_upwards with w
    apply lintegral_congr_ae
    filter_upwards with σ
    have hp : M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w :=
      maxwellian_mul_post m0 temp u v w σ
    simp only [G, hp, gradWt, gradConfig, Prod.swap,
      ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

set_option maxHeartbeats 1800000 in
private lemma grad_obs_transform
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (e : GradX → GradX) (hem : Measurable e) (he : GradPreserves M e)
    (F : GradX → ℝ) (hF : Measurable F)
    (hi : Integrable (gradObs M F) gradμ) :
    Integrable (gradObs M (fun x => F (e x))) gradμ ∧
      (∫ z, gradObs M (fun x => F (e x)) z ∂gradμ) =
        ∫ z, gradObs M F z ∂gradμ := by
  have hw (z : GradZ) : 0 ≤ gradWt M z :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (hM _).le (hM _).le)
  have hpart (p : ℝ → ℝ) (hp : Measurable p)
      (hmul : ∀ a b : ℝ, 0 ≤ a → p (a * b) = a * p b) :
      (∫⁻ z, ENNReal.ofReal (p (gradObs M F z)) ∂gradμ) =
        ∫⁻ z, ENNReal.ofReal (p (gradObs M (fun x => F (e x)) z)) ∂gradμ := by
    have ht := he (fun x => ENNReal.ofReal (p (F x)))
      (hp.comp hF).ennreal_ofReal
    refine Eq.trans ?_ (ht.trans ?_)
    · apply lintegral_congr_ae
      filter_upwards with z
      unfold gradObs
      rw [hmul _ _ (hw z), ENNReal.ofReal_mul (hw z)]
    · apply lintegral_congr_ae
      filter_upwards with z
      unfold gradObs
      rw [hmul _ _ (hw z), ENNReal.ofReal_mul (hw z)]
  have hab := hpart (fun x => |x|) (by fun_prop)
    (by
      intro a b ha
      rw [abs_mul, abs_of_nonneg ha])
  have hj : Integrable (gradObs M (fun x => F (e x))) gradμ := by
    refine ⟨(gradObs_meas M hMm _ (hF.comp hem)).aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖gradObs M (fun x => F (e x)) z‖ₑ ∂gradμ) < ⊤
    have hfin : (∫⁻ z, ‖gradObs M F z‖ₑ ∂gradμ) < ⊤ :=
      hi.hasFiniteIntegral
    simp only [Real.enorm_eq_ofReal_abs] at hfin ⊢
    exact hab ▸ hfin
  have hp := hpart (fun x => x) measurable_id (fun _ _ _ => rfl)
  have hn := hpart (fun x => -x) measurable_id.neg
    (fun a b _ => (mul_neg a b).symm)
  refine ⟨hj, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hp, hn]

private lemma grad_obs_double
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (e : GradX → GradX) (hem : Measurable e) (he : GradPreserves M e)
    (F : GradX → ℝ) (hF : Measurable F)
    (hi : Integrable (gradObs M F) gradμ) :
    Integrable (gradObs M (fun x => F x + F (e x))) gradμ ∧
      (∫ z, gradObs M (fun x => F x + F (e x)) z ∂gradμ) =
        2 * ∫ z, gradObs M F z ∂gradμ := by
  obtain ⟨hj, heq⟩ := grad_obs_transform M hM hMm e hem he F hF hi
  have hadd : gradObs M (fun x => F x + F (e x)) =
      fun z => gradObs M F z + gradObs M (fun x => F (e x)) z := by
    funext z
    exact mul_add _ _ _
  rw [hadd]
  exact ⟨hi.add hj, by rw [integral_add hi hj, heq, two_mul]⟩

private noncomputable def gradMarginal (f : GradZ → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2, f ((v, w), σ) ∂sphereProb

private lemma grad_marginal_integral (f : GradZ → ℝ)
    (hi : Integrable f gradμ) :
    Integrable (gradMarginal f) ∧
      (∫ v, gradMarginal f v) = ∫ z, f z ∂gradμ := by
  have hj : Integrable (fun p : Vec3 × Vec3 =>
      ∫ σ : Sphere2, f (p, σ) ∂sphereProb) (volume.prod volume) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  constructor
  · unfold gradMarginal
    first
    | exact hj.integral_prod_left
    | exact hj.integral_prod_right
  · unfold gradMarginal
    rw [integral_prod _ hi, integral_prod _ hj]

set_option maxHeartbeats 1600000 in
private lemma grad_square_integrable
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hg : GradAdmissible M g)
    (hν : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * M w)) :
    Integrable (gradObs M (fun x => (g x.1.1 / M x.1.1) ^ 2)) gradμ := by
  let a : Vec3 × Vec3 → ℝ := fun p =>
    ‖p.1 - p.2‖ * M p.2 * (g p.1 ^ 2 / M p.1)
  have hgm := hg.1
  have ham : Measurable a := by
    unfold a
    fun_prop
  have ha0 (v w : Vec3) : 0 ≤ a (v, w) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hM w).le)
      (div_nonneg (sq_nonneg _) (hM v).le)
  have ha : Integrable a (volume.prod volume) := by
    refine (integrable_prod_iff ham.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun v => (hν v).mul_const (g v ^ 2 / M v)
    · have he (v : Vec3) :
          (∫ w : Vec3, ‖a (v, w)‖) = nu M v * g v ^ 2 / M v := by
        have hn (w : Vec3) : ‖a (v, w)‖ = a (v, w) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (ha0 v w)]
        simp_rw [hn]
        dsimp only [a, nu]
        rw [integral_mul_const, mul_div_assoc]
      simp_rw [he]
      exact hg.2.1
  have hai : Integrable (fun z : GradZ => a z.1) gradμ := by
    refine (integrable_prod_iff
      (ham.comp measurable_fst).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun p =>
        (integrable_const (a p) : Integrable (fun _ : Sphere2 => a p) sphereProb)
    · simpa using ha.norm
  refine hai.congr ?_
  filter_upwards with z
  rcases z with ⟨⟨v, w⟩, σ⟩
  change ‖v - w‖ * M w * (g v ^ 2 / M v) =
    ‖v - w‖ * (M v * M w) * (g v / M v) ^ 2
  have hv := (hM v).ne'
  field_simp
  <;> ring

private lemma grad_cross_integrable
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (a b : GradX → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (gradObs M (fun x => a x ^ 2)) gradμ)
    (hj : Integrable (gradObs M (fun x => b x ^ 2)) gradμ) :
    Integrable (gradObs M (fun x => a x * b x)) gradμ := by
  apply (hi.add hj).mono'
    (gradObs_meas M hMm _ (ha.mul hb)).aestronglyMeasurable
  filter_upwards with z
  have hw : 0 ≤ gradWt M z :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (hM _).le (hM _).le)
  change ‖gradWt M z * (a (gradConfig z) * b (gradConfig z))‖ ≤
    gradWt M z * a (gradConfig z) ^ 2 + gradWt M z * b (gradConfig z) ^ 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (a (gradConfig z) + b (gradConfig z)),
      sq_nonneg (a (gradConfig z) - b (gradConfig z)),
      sq_nonneg (a (gradConfig z)), sq_nonneg (b (gradConfig z))]

set_option maxHeartbeats 2400000 in
private lemma grad_symmetrize
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hgm : Measurable g)
    (hex : GradPreserves M Prod.swap)
    (hi : Integrable (gradObs M (fun x =>
      (g x.1.1 / M x.1.1) *
        (g x.1.1 / M x.1.1 + g x.1.2 / M x.1.2 -
          2 * (g x.2.2 / M x.2.2)))) gradμ) :
    Integrable (gradDefect M g) gradμ ∧
      (∫ z, gradDefect M g z ∂gradμ) =
        ∫ z, gradObs M (fun x =>
          (g x.1.1 / M x.1.1) *
            (g x.1.1 / M x.1.1 + g x.1.2 / M x.1.2 -
              2 * (g x.2.2 / M x.2.2))) z ∂gradμ := by
  let r := fun v => g v / M v
  let U : GradX → ℝ := fun x => r x.1.1 *
    (r x.1.1 + r x.1.2 - 2 * r x.2.2)
  let V : GradX → ℝ := fun x => U x + U (gradSwap x)
  let W : GradX → ℝ := fun x => V x.swap
  let X : GradX → ℝ := fun x => W x + W (gradSwap x)
  let Y : GradX → ℝ := fun x => X x + X x.swap
  have hr : Measurable r := hgm.div hMm
  have hU : Measurable U := by
    unfold U
    fun_prop
  have hV : Measurable V := hU.add (hU.comp gradSwap_meas)
  have hW : Measurable W := hV.comp measurable_swap
  have hX : Measurable X := hW.add (hW.comp gradSwap_meas)
  have hsw := grad_preserves_swap M hMm
  obtain ⟨hiV, heV⟩ := grad_obs_double M hM hMm gradSwap
    gradSwap_meas hsw U hU hi
  obtain ⟨hiW, heW⟩ := grad_obs_transform M hM hMm Prod.swap
    measurable_swap hex V hV hiV
  obtain ⟨hiX, heX⟩ := grad_obs_double M hM hMm gradSwap
    gradSwap_meas hsw W hW hiW
  obtain ⟨hiY, heY⟩ := grad_obs_double M hM hMm Prod.swap
    measurable_swap hex X hX hiX
  have hpoly (x : GradX) :
      Y x = 2 * (r x.2.1 + r x.2.2 - (r x.1.1 + r x.1.2)) ^ 2 := by
    simp only [Y, X, W, V, U, gradSwap, Prod.swap]
    ring
  have heq : gradDefect M g = fun z => (1 / 8 : ℝ) * gradObs M Y z := by
    funext z
    unfold gradObs
    rw [hpoly]
    simp only [gradDefect, gradWt, gradConfig, r]
    ring
  rw [heq]
  refine ⟨hiY.const_mul _, ?_⟩
  change (∫ z, (1 / 8 : ℝ) * gradObs M Y z ∂gradμ) =
    ∫ z, gradObs M U z ∂gradμ
  change (∫ z, gradObs M Y z ∂gradμ) =
    2 * ∫ z, gradObs M X z ∂gradμ at heY
  change (∫ z, gradObs M X z ∂gradμ) =
    2 * ∫ z, gradObs M W z ∂gradμ at heX
  change (∫ z, gradObs M W z ∂gradμ) =
    ∫ z, gradObs M V z ∂gradμ at heW
  change (∫ z, gradObs M V z ∂gradμ) =
    2 * ∫ z, gradObs M U z ∂gradμ at heV
  rw [integral_const_mul, heY, heX, heW, heV]
  ring

set_option maxHeartbeats 1600000 in
private lemma grad_collision_identity
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (g : Vec3 → ℝ) (hg : GradAdmissible (maxwellian m0 u temp) g)
    (hν : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * maxwellian m0 u temp w))
    (hi0 : Integrable g) (hi1 : Integrable (fun v => g v • v)) :
    let M := maxwellian m0 u temp
    Integrable (gradDefect M g) ((volume.prod volume).prod sphereProb) ∧
      Integrable (fun v => linOpL M g v * g v / M v) ∧
      -(∫ v, linOpL M g v * g v / M v) =
        ∫ z, gradDefect M g z ∂((volume.prod volume).prod sphereProb) := by
  intro M
  have hM (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  let r := fun v => g v / M v
  let a : GradX → ℝ := fun x => r x.1.1
  let b : GradX → ℝ := fun x => r x.1.2
  let c : GradX → ℝ := fun x => r x.2.2
  let A := gradObs M (fun x => a x ^ 2)
  let B := gradObs M (fun x => a x * b x)
  let C := gradObs M (fun x => a x * c x)
  let U : GradX → ℝ := fun x => a x * (a x + b x - 2 * c x)
  have hr : Measurable r := hg.1.div hMm
  have ha : Measurable a := hr.comp measurable_fst.fst
  have hb : Measurable b := hr.comp measurable_fst.snd
  have hc : Measurable c := hr.comp measurable_snd.snd
  have hex : GradPreserves M Prod.swap :=
    grad_preserves_exchange m0 temp u
  have hsw := grad_preserves_swap M hMm
  have hAi : Integrable A gradμ :=
    grad_square_integrable M g hM hMm hg hν
  have hbi : Integrable (gradObs M (fun x => b x ^ 2)) gradμ :=
    (grad_obs_transform M hM hMm gradSwap gradSwap_meas hsw
      (fun x => a x ^ 2) (ha.pow_const 2) hAi).1
  have hci : Integrable (gradObs M (fun x => c x ^ 2)) gradμ :=
    (grad_obs_transform M hM hMm Prod.swap measurable_swap hex
      (fun x => b x ^ 2) (hb.pow_const 2) hbi).1
  have hBi : Integrable B gradμ :=
    grad_cross_integrable M hM hMm a b ha hb hAi hbi
  have hCi : Integrable C gradμ :=
    grad_cross_integrable M hM hMm a c ha hc hAi hci
  have hU : gradObs M U = fun z => A z + B z - 2 * C z := by
    funext z
    unfold A B C gradObs U
    ring
  have hUi : Integrable (gradObs M U) gradμ := by
    rw [hU]
    exact (hAi.add hBi).sub (hCi.const_mul 2)
  obtain ⟨hiD, heD⟩ := grad_symmetrize M g hM hMm hg.1 hex hUi
  change (∫ z, gradDefect M g z ∂gradμ) =
    ∫ z, gradObs M U z ∂gradμ at heD
  obtain ⟨hiA, heA⟩ := grad_marginal_integral A hAi
  obtain ⟨hiB, heB⟩ := grad_marginal_integral B hBi
  obtain ⟨hiC, heC⟩ := grad_marginal_integral C hCi
  have hA (v : Vec3) : gradMarginal A v = nu M v * g v ^ 2 / M v := by
    have he (w : Vec3) (σ : Sphere2) :
        A ((v, w), σ) = ‖v - w‖ * M w * (g v ^ 2 / M v) := by
      change ‖v - w‖ * (M v * M w) * (g v / M v) ^ 2 = _
      have hv := (hM v).ne'
      field_simp
      <;> ring
    unfold gradMarginal
    simp_rw [he]
    simp [nu, integral_mul_const, mul_div_assoc]
  have hB (v : Vec3) : gradMarginal B v = nu g v * g v := by
    have he (w : Vec3) (σ : Sphere2) :
        B ((v, w), σ) = ‖v - w‖ * g w * g v := by
      change ‖v - w‖ * (M v * M w) * (g v / M v * (g w / M w)) = _
      have hv := (hM v).ne'
      have hw := (hM w).ne'
      field_simp
      <;> ring
    unfold gradMarginal
    simp_rw [he]
    simp [nu, integral_mul_const]
  have hC (v : Vec3) : gradMarginal C v = Qplus M g v * (g v / M v) := by
    have he (w : Vec3) (σ : Sphere2) :
        C ((v, w), σ) =
          ‖v - w‖ * (M (vPost v w σ.1) * g (wPost v w σ.1)) *
            (g v / M v) := by
      change ‖v - w‖ * (M v * M w) *
        (g v / M v * (g (wPost v w σ.1) / M (wPost v w σ.1))) = _
      have hp : M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w :=
        maxwellian_mul_post m0 temp u v w σ
      rw [← hp]
      have hv := (hM v).ne'
      have hw := (hM (wPost v w σ.1)).ne'
      field_simp
      <;> ring
    unfold gradMarginal
    simp_rw [he]
    simp only [Qplus, integral_mul_const]
  have hL : (fun v => linOpL M g v * g v / M v) =
      fun v => -(gradMarginal A v + gradMarginal B v - 2 * gradMarginal C v) := by
    funext v
    rw [hA, hB, hC, linOpL, linOpK]
    have hv := (hM v).ne'
    field_simp
    <;> ring
  have hiAB : Integrable (fun v => gradMarginal A v + gradMarginal B v) :=
    hiA.add hiB
  have hi2C : Integrable (fun v => 2 * gradMarginal C v) := hiC.const_mul 2
  have hAB : Integrable (fun z => A z + B z) gradμ := hAi.add hBi
  have h2C : Integrable (fun z => 2 * C z) gradμ := hCi.const_mul 2
  refine ⟨hiD, ?_, ?_⟩
  · rw [hL]
    exact (hiAB.sub hi2C).neg
  · rw [hL, integral_neg, neg_neg, integral_sub hiAB hi2C,
      integral_add hiA hiB, integral_const_mul, heA, heB, heC,
      heD, hU, integral_sub hAB h2C, integral_add hAi hBi,
      integral_const_mul]

set_option maxHeartbeats 1600000 in
private lemma grad_form_identity
    (hZ5 : ZhuCarlemanZ5)
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (g : Vec3 → ℝ) (hg : GradAdmissible (maxwellian m0 u temp) g) :
    let M := maxwellian m0 u temp
    let k := gradKernel m0 temp u
    Integrable g ∧ Integrable (fun v => g v • v) ∧
    Integrable (fun v => ‖v‖ ^ 2 * g v) ∧
    Integrable (gradDefect M g) ((volume.prod volume).prod sphereProb) ∧
    (-(∫ v, linOpL M g v * g v / M v) = gradEnergy M g - gradPair M k g) ∧
    gradEnergy M g - gradPair M k g =
      ∫ z, gradDefect M g z ∂((volume.prod volume).prod sphereProb) := by
  intro M k
  have hM (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMc : Continuous M := by
    unfold M maxwellian
    fun_prop
  have hMi := grad_gaussian_moment m0 temp u hm0 htemp
  have hν := grad_nu_integrable M hM hMc.measurable hMi
  obtain ⟨δ, hδ, hlow⟩ := grad_nu_lower M hM hMc hν
  obtain ⟨hni, _⟩ := grad_normalized_sq M g hM hMc.measurable hg δ hδ hlow
  obtain ⟨hi0, hi1, hi2⟩ := grad_integrable_moments M g hM hg.1 hMi hni
  obtain ⟨hiD, hiL, hD⟩ :=
    grad_collision_identity m0 temp u hm0 htemp g hg hν hi0 hi1
  have hK := grad_linOpK_general hZ5 m0 temp u hm0 htemp g hg.1 hi0 hi1 hni
  have hpoint (v : Vec3) :
      (∫ w : Vec3, k v w * (g w / Real.sqrt (M w))) *
          (g v / Real.sqrt (M v)) =
        nu M v * g v ^ 2 / M v + linOpL M g v * g v / M v := by
    have hr := (Real.sqrt_pos.mpr (hM v)).ne'
    have hd : g v / Real.sqrt (M v) = Real.sqrt (M v) * g v / M v := by
      rw [div_eq_div_iff hr (hM v).ne']
      calc
        _ = Real.sqrt (M v) * Real.sqrt (M v) * g v := by
          rw [Real.mul_self_sqrt (hM v).le, mul_comm]
        _ = _ := by ring
    have hk : linOpK M g v = Real.sqrt (M v) *
        ∫ w : Vec3, k v w * (g w / Real.sqrt (M w)) := hK v
    rw [hd, linOpL, hk]
    ring
  have hpair : gradPair M k g =
      gradEnergy M g + ∫ v, linOpL M g v * g v / M v := by
    unfold gradPair gradEnergy
    simp_rw [hpoint]
    exact integral_add hg.2.1 hiL
  have hL : -(∫ v, linOpL M g v * g v / M v) =
      gradEnergy M g - gradPair M k g := by
    rw [hpair]
    ring
  exact ⟨hi0, hi1, hi2, hiD, hL, hL.symm.trans hD⟩

private lemma grad_separable_L2_vec3 :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure Vec3)) := by
  classical
  let K : ℕ → Set Vec3 := fun n => Metric.closedBall (0 : Vec3) (n : ℝ)
  have hK_compact : ∀ n, IsCompact (K n) := fun n => isCompact_closedBall (0 : Vec3) (n : ℝ)
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n => (hK_compact n).isClosed.measurableSet
  have hK_fin : ∀ n, volume (K n) < ⊤ := fun n => (hK_compact n).measure_lt_top
  let indLp : ℕ → Lp ℝ 2 (volume : Measure Vec3) → Lp ℝ 2 (volume : Measure Vec3) := fun n F =>
    ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).toLp
      ((K n).indicator (F : Vec3 → ℝ))
  have hDn : ∀ n : ℕ, ∃ S : Set (Lp ℝ 2 (volume : Measure Vec3)), S.Countable ∧
      ∀ F : Lp ℝ 2 (volume : Measure Vec3), ∀ ε : ℝ, 0 < ε →
        ∃ G ∈ S, dist (indLp n F) G < ε := by
    intro n
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_compact n)
    let νn : Measure (K n) := (volume : Measure Vec3).comap Subtype.val
    have hme := MeasurableEmbedding.subtypeVal (hK_meas n)
    have hνn_fin : IsFiniteMeasure νn := by
      constructor
      have h1 : νn Set.univ = (volume : Measure Vec3) (Subtype.val '' (Set.univ : Set (K n))) :=
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs => hme.measurableSet_image.mpr hs) _ MeasurableSet.univ
      rw [h1, Set.image_univ, Subtype.range_coe]
      exact hK_fin n
    have h_dense_C := ContinuousMap.toLp_denseRange (α := K n) ℝ νn (p := 2) ℝ (by norm_num)
    obtain ⟨C0, hC0_cnt, hC0_dense⟩ := TopologicalSpace.exists_countable_dense C(K n, ℝ)
    let extFn : C(K n, ℝ) → (Vec3 → ℝ) := fun φ x =>
      if hx : x ∈ K n then φ ⟨x, hx⟩ else 0
    have hext_memLp : ∀ φ : C(K n, ℝ), MemLp (extFn φ) 2 (volume : Measure Vec3) := by
      intro φ
      have hmeas : Measurable (extFn φ) :=
        Measurable.dite (f := fun x : K n => φ x) (g := fun _ : ((K n)ᶜ : Set _) => (0 : ℝ))
          φ.continuous.measurable measurable_const (hK_meas n)
      refine (memLp_indicator_const 2 (hK_meas n).nullMeasurableSet (‖φ‖ : ℝ) (Or.inr (hK_fin n).ne)).mono'
        hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      dsimp only [extFn]
      by_cases hx : x ∈ K n
      · rw [dif_pos hx, Set.indicator_of_mem hx]
        exact ContinuousMap.norm_coe_le_norm φ ⟨x, hx⟩
      · rw [dif_neg hx, Set.indicator_of_notMem hx, norm_zero]
    let toL2 : C(K n, ℝ) → Lp ℝ 2 (volume : Measure Vec3) := fun φ => (hext_memLp φ).toLp (extFn φ)
    refine ⟨toL2 '' C0, hC0_cnt.image toL2, fun F ε hε => ?_⟩
    let Fsub : K n → ℝ := fun x => (F : Vec3 → ℝ) x.1
    have hmp_sub : MeasurePreserving (Subtype.val : K n → Vec3) νn
        ((volume : Measure Vec3).restrict (K n)) := by
      refine ⟨measurable_subtypeVal, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_subtypeVal hs, Measure.restrict_apply hs]
      have hcomap := Measure.comap_apply (Subtype.val : K n → Vec3) Subtype.val_injective
        (fun t ht => hme.measurableSet_image.mpr ht) volume (measurable_subtypeVal hs)
      rw [hcomap, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hFsub_memLp : MemLp Fsub 2 νn :=
      ((Lp.memLp F).restrict (K n)).comp_measurePreserving hmp_sub
    let FsubLp : Lp ℝ 2 νn := hFsub_memLp.toLp Fsub
    have hcont_toLp : Continuous (ContinuousMap.toLp (p := 2) (μ := νn) (E := ℝ) ℝ) :=
      (ContinuousMap.toLp (p := 2) (μ := νn) (E := ℝ) ℝ).continuous
    have hdense_im : Dense (ContinuousMap.toLp (p := 2) (μ := νn) ℝ '' C0) :=
      h_dense_C.dense_image hcont_toLp hC0_dense
    rw [Metric.dense_iff] at hdense_im
    obtain ⟨y, hy_ball, ⟨φ, hφC0, rfl⟩⟩ := hdense_im FsubLp ε hε
    have hdist_sub : dist FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ) < ε := by
      rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
    refine ⟨toL2 φ, ⟨φ, hφC0, rfl⟩, ?_⟩
    have hdist_eq : dist (indLp n F) (toL2 φ) =
        dist FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq_eq : ‖indLp n F - toL2 φ‖ ^ 2 =
          ‖FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have hL : ∫ x, inner ℝ ((indLp n F - toL2 φ : Lp ℝ 2 (volume : Measure Vec3)) x)
              ((indLp n F - toL2 φ : Lp ℝ 2 (volume : Measure Vec3)) x) =
            ∫ x in K n, ((F : Vec3 → ℝ) x - extFn φ x) ^ 2 := by
          rw [← integral_indicator (hK_meas n)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (indLp n F) (toL2 φ),
            ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).coeFn_toLp,
            (hext_memLp φ).coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          by_cases hx : x ∈ K n
          · simp [Set.indicator_of_mem hx, sq]
          · simp [Set.indicator_of_notMem hx, extFn, dif_neg hx]
        have hR : ∫ x : K n, inner ℝ ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x)
              ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x) ∂νn =
            ∫ x in K n, ((F : Vec3 → ℝ) x - extFn φ x) ^ 2 := by
          have h1 : ∫ x : K n, inner ℝ ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x)
                ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x) ∂νn =
              ∫ x : K n, ((F : Vec3 → ℝ) x.1 - extFn φ x.1) ^ 2 ∂νn := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ),
              hFsub_memLp.coeFn_toLp,
              ContinuousMap.coeFn_toLp (p := 2) (μ := νn) (𝕜 := ℝ) φ] with x hx1 hx2 hx3
            rw [hx1, Pi.sub_apply, hx2, hx3]
            simp [Fsub, extFn, x.2, sq]
          rw [h1, ← hmp_sub.integral_comp hme (fun x => ((F : Vec3 → ℝ) x - extFn φ x) ^ 2)]
        rw [hL, hR]
      rw [← Real.sqrt_sq (norm_nonneg (indLp n F - toL2 φ)), hsq_eq,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hdist_eq]; exact hdist_sub
  choose S hS_cnt hS_approx using hDn
  refine ⟨⟨⋃ n, S n, Set.countable_iUnion hS_cnt, ?_⟩⟩
  rw [Metric.dense_iff]
  intro F ε hε
  have htail : Tendsto (fun n : ℕ => ‖F - indLp n F‖ ^ 2) atTop (𝓝 0) := by
    have hsq : ∀ n : ℕ, ‖F - indLp n F‖ ^ 2 =
        ∫ x, ((K n)ᶜ.indicator ((F : Vec3 → ℝ) ^ 2)) x := by
      intro n
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub F (indLp n F),
        ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      by_cases hx : x ∈ K n
      · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx), sq]
    simp_rw [hsq]
    have hlim := tendsto_integral_of_dominated_convergence (fun x => (F : Vec3 → ℝ) x ^ 2)
      (fun n => ((Lp.aestronglyMeasurable F).pow 2).indicator (hK_meas n).compl)
      (Lp.memLp F).integrable_sq
      (fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ (K n)ᶜ
        · rw [Set.indicator_of_mem hx, Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg _)
      (Eventually.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hxK : x ∈ K n := by
          simp only [K, Metric.mem_closedBall, dist_zero_right]
          exact hN.trans (Nat.cast_le.mpr hn)
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxK)])
    simpa only [integral_zero] using hlim
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))).exists
  have hF_ind : dist F (indLp N F) < ε / 2 := by
    rw [dist_eq_norm]
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hN
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hε).le] at h1
  obtain ⟨G, hGS, hG_dist⟩ := hS_approx N F (ε / 2) (half_pos hε)
  refine ⟨G, ?_, Set.mem_iUnion.mpr ⟨N, hGS⟩⟩
  rw [Metric.mem_ball, dist_comm]
  exact lt_of_le_of_lt (dist_triangle F (indLp N F) G) (by linarith)

set_option maxHeartbeats 2400000 in
private lemma grad_finite_rank_approx
    (K : Vec3 → Vec3 → ℝ) (hKm : Measurable (Function.uncurry K))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R)
    (hKbd : ∀ v w, |K v w| ≤ B ∧ (R < ‖v‖ ∨ R < ‖w‖ → K v w = 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (a b : Fin m → Vec3 → ℝ),
      (∀ i, MemLp (a i) 2 (volume : Measure Vec3) ∧ MemLp (b i) 2 (volume : Measure Vec3)) ∧
      Integrable (fun z : Vec3 × Vec3 =>
        (K z.1 z.2 - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2) (volume.prod volume) ∧
      (∫ z : Vec3 × Vec3, (K z.1 z.2 - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2
        ∂(volume.prod volume)) ≤ ε ^ 2 := by
  classical
  let Q : Set Vec3 := Metric.closedBall (0 : Vec3) R
  have hQc : IsCompact Q := isCompact_closedBall (0 : Vec3) R
  have hQm : MeasurableSet Q := hQc.isClosed.measurableSet
  have hQfin : volume Q < ⊤ := hQc.measure_lt_top
  have hQQc : IsCompact (Q ×ˢ Q) := hQc.prod hQc
  have hQQm : MeasurableSet (Q ×ˢ Q) := hQm.prod hQm
  have hQQfin : (volume.prod volume : Measure (Vec3 × Vec3)) (Q ×ˢ Q) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hQfin hQfin
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp hQc
  let ν : Measure (Q × Q) :=
    (volume.prod volume : Measure (Vec3 × Vec3)).comap (fun q : Q × Q => (q.1.1, q.2.1))
  have hι_inj : Function.Injective (fun q : Q × Q => (q.1.1, q.2.1)) :=
    fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hι_emb : MeasurableEmbedding (fun q : Q × Q => (q.1.1, q.2.1)) :=
    (MeasurableEmbedding.subtypeVal hQm).prodMap (MeasurableEmbedding.subtypeVal hQm)
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    have h1 : ν Set.univ = (volume.prod volume : Measure (Vec3 × Vec3))
        ((fun q : Q × Q => (q.1.1, q.2.1)) '' Set.univ) :=
      Measure.comap_apply _ hι_inj (fun s hs => hι_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ
    have h2 : (fun q : Q × Q => (q.1.1, q.2.1)) '' Set.univ = Q ×ˢ Q := by
      ext ⟨v, w⟩
      simp [Set.mem_prod]
    rw [h1, h2]
    exact hQQfin
  have hmp : MeasurePreserving (fun q : Q × Q => (q.1.1, q.2.1)) ν
      ((volume.prod volume : Measure (Vec3 × Vec3)).restrict (Q ×ˢ Q)) := by
    refine ⟨hι_emb.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hι_emb.measurable hs, Measure.restrict_apply hs]
    have hcomap := Measure.comap_apply (fun q : Q × Q => (q.1.1, q.2.1)) hι_inj
      (fun t ht => hι_emb.measurableSet_image.mpr ht) (volume.prod volume) (hι_emb.measurable hs)
    have hrange : Set.range (fun q : Q × Q => (q.1.1, q.2.1)) = Q ×ˢ Q := by
      ext ⟨v, w⟩; simp [Set.mem_prod]
    rw [hcomap, Set.image_preimage_eq_inter_range, hrange]
  let Ksub : Q × Q → ℝ := fun q => K q.1.1 q.2.1
  have hKsub_memLp : MemLp Ksub 2 ν :=
    MemLp.of_bound (hKm.comp hι_emb.measurable).aestronglyMeasurable B
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact (hKbd q.1.1 q.2.1).1)
  have h_dense_C := ContinuousMap.toLp_denseRange (α := Q × Q) ℝ ν (p := 2) ℝ (by norm_num)
  rw [DenseRange, Metric.dense_iff] at h_dense_C
  obtain ⟨y, hy_ball, ⟨Ψ, rfl⟩⟩ := h_dense_C (hKsub_memLp.toLp Ksub) (ε / 2) (half_pos hε)
  have hdist_Ψ : ‖hKsub_memLp.toLp Ksub - ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hy_ball
  -- Stone-Weierstrass on `Q × Q`
  let S : Set C(Q × Q, ℝ) :=
    {f | (∃ a : C(Q, ℝ), ∀ q : Q × Q, f q = a q.1) ∨
         (∃ b : C(Q, ℝ), ∀ q : Q × Q, f q = b q.2)}
  let A : Subalgebra ℝ C(Q × Q, ℝ) := Algebra.adjoin ℝ S
  have hA_sep : A.SeparatesPoints := by
    intro q1 q2 hne
    by_cases h1 : q1.1 ≠ q2.1
    · let a : C(Q, ℝ) := ⟨fun v => dist v.1 q1.1.1,
        (continuous_subtypeVal.dist continuous_const)⟩
      let f : C(Q × Q, ℝ) := ⟨fun q => a q.1, a.continuous.comp continuous_fst⟩
      refine ⟨f, Set.mem_image_of_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, fun _ => rfl⟩)), ?_⟩
      change dist q1.1.1 q1.1.1 ≠ dist q2.1.1 q1.1.1
      rw [dist_self]
      exact (dist_pos.mpr (fun h => h1 (Subtype.ext h.symm))).ne
    · push Not at h1
      have h2 : q1.2 ≠ q2.2 := fun h2 => hne (Prod.ext h1 h2)
      let b : C(Q, ℝ) := ⟨fun w => dist w.1 q1.2.1,
        (continuous_subtypeVal.dist continuous_const)⟩
      let f : C(Q × Q, ℝ) := ⟨fun q => b q.2, b.continuous.comp continuous_snd⟩
      refine ⟨f, Set.mem_image_of_mem _ (Algebra.subset_adjoin (Or.inr ⟨b, fun _ => rfl⟩)), ?_⟩
      change dist q1.2.1 q1.2.1 ≠ dist q2.2.1 q1.2.1
      rw [dist_self]
      exact (dist_pos.mpr (fun h => h2 (Subtype.ext h.symm))).ne
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hΨ_mem : Ψ ∈ closure (A : Set C(Q × Q, ℝ)) := by
    have : Ψ ∈ (A.topologicalClosure : Set C(Q × Q, ℝ)) := by rw [hA_dense]; trivial
    exact this
  let V : ℝ := (ν Set.univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let δ_sw : ℝ := ε / (2 * (Real.sqrt V + 1))
  have hδ_sw : 0 < δ_sw := by unfold δ_sw; positivity
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hΨ_mem δ_sw hδ_sw
  have hP_repr : ∃ (m : ℕ) (a b : Fin m → C(Q, ℝ)),
      ∀ q : Q × Q, P q = ∑ i : Fin m, a i q.1 * b i q.2 := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP_mem
    · intro f hf
      rcases hf with ⟨a, hf_eq⟩ | ⟨b, hf_eq⟩
      · exact ⟨1, fun _ => a, fun _ => 1, fun q => by simp [hf_eq q]⟩
      · exact ⟨1, fun _ => 1, fun _ => b, fun q => by simp [hf_eq q]⟩
    · intro c
      exact ⟨1, fun _ => ContinuousMap.const Q c, fun _ => 1, fun q => by simp⟩
    · rintro f1 f2 _ _ ⟨m1, a1, b1, heq1⟩ ⟨m2, a2, b2, heq2⟩
      refine ⟨m1 + m2, Fin.append a1 a2, Fin.append b1 b2, fun q => ?_⟩
      simp only [FunLike.coe_add, Pi.add_apply, heq1 q, heq2 q, Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i1 _ => by simp [Fin.append_left]
      · exact Finset.sum_congr rfl fun i2 _ => by simp [Fin.append_right]
    · rintro f1 f2 _ _ ⟨m1, a1, b1, heq1⟩ ⟨m2, a2, b2, heq2⟩
      let e := finProdFinEquiv (m := m1) (n := m2)
      refine ⟨m1 * m2,
        fun k => a1 (e.symm k).1 * a2 (e.symm k).2,
        fun k => b1 (e.symm k).1 * b2 (e.symm k).2, fun q => ?_⟩
      simp only [FunLike.coe_mul, Pi.mul_apply, heq1 q, heq2 q, Finset.sum_mul_sum]
      have hcomp : (∑ k : Fin (m1 * m2),
          (a1 (e.symm k).1 q.1 * a2 (e.symm k).2 q.1) *
            (b1 (e.symm k).1 q.2 * b2 (e.symm k).2 q.2)) =
          ∑ ij : Fin m1 × Fin m2,
            (a1 ij.1 q.1 * a2 ij.2 q.1) * (b1 ij.1 q.2 * b2 ij.2 q.2) :=
        Equiv.sum_comp e.symm (fun ij : Fin m1 × Fin m2 =>
          (a1 ij.1 q.1 * a2 ij.2 q.1) * (b1 ij.1 q.2 * b2 ij.2 q.2))
      rw [hcomp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => by ring
  obtain ⟨m, aC, bC, hP_eq⟩ := hP_repr
  let extQ : C(Q, ℝ) → Vec3 → ℝ := fun f x => if hx : x ∈ Q then f ⟨x, hx⟩ else 0
  have hext_mem : ∀ f : C(Q, ℝ), MemLp (extQ f) 2 (volume : Measure Vec3) := by
    intro f
    have hmeas : Measurable (extQ f) :=
      Measurable.dite (f := fun x : Q => f x) (g := fun _ : (Qᶜ : Set _) => (0 : ℝ))
        f.continuous.measurable measurable_const hQm
    refine (memLp_indicator_const 2 hQm.nullMeasurableSet (‖f‖ : ℝ) (Or.inr hQfin.ne)).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only [extQ]
    by_cases hx : x ∈ Q
    · rw [dif_pos hx, Set.indicator_of_mem hx]
      exact ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
    · rw [dif_neg hx, Set.indicator_of_notMem hx, norm_zero]
  let a : Fin m → Vec3 → ℝ := fun i => extQ (aC i)
  let b : Fin m → Vec3 → ℝ := fun i => extQ (bC i)
  have hP_dist_L2 : ‖ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ -
      ContinuousMap.toLp (p := 2) (μ := ν) ℝ P‖ ≤ ε / 2 := by
    have hsq : ‖ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ -
        ContinuousMap.toLp (p := 2) (μ := ν) ℝ P‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : ∫ q : Q × Q, inner ℝ
            ((ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ -
              ContinuousMap.toLp (p := 2) (μ := ν) ℝ P : Lp ℝ 2 ν) q)
            ((ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ -
              ContinuousMap.toLp (p := 2) (μ := ν) ℝ P : Lp ℝ 2 ν) q) ∂ν =
          ∫ q : Q × Q, (Ψ q - P q) ^ 2 ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ)
            (ContinuousMap.toLp (p := 2) (μ := ν) ℝ P),
          ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) Ψ,
          ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) P] with q h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; simp [sq]
      rw [heq]
      have hpt : ∀ q : Q × Q, (Ψ q - P q) ^ 2 ≤ δ_sw ^ 2 := by
        intro q
        have h1 : |Ψ q - P q| ≤ dist Ψ P := by
          simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist q (f := Ψ) (g := P)
        have h2 : |Ψ q - P q| ≤ δ_sw := h1.trans (le_of_lt (by simpa [dist_comm] using hP_dist))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hcont : Continuous (fun q : Q × Q => (Ψ q - P q) ^ 2) :=
        (Ψ.continuous.sub P.continuous).pow 2
      calc (∫ q : Q × Q, (Ψ q - P q) ^ 2 ∂ν)
          ≤ ∫ _q : Q × Q, δ_sw ^ 2 ∂ν :=
            integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) hpt
        _ = V * δ_sw ^ 2 := by
            rw [integral_const, smul_eq_mul, Measure.real]
        _ ≤ (Real.sqrt V + 1) ^ 2 * δ_sw ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith [Real.sq_sqrt hV, Real.sqrt_nonneg V]
        _ = (ε / 2) ^ 2 := by
            unfold δ_sw
            have hne : Real.sqrt V + 1 ≠ 0 := by positivity
            field_simp
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hε).le] at h1
  have htot : ‖hKsub_memLp.toLp Ksub - ContinuousMap.toLp (p := 2) (μ := ν) ℝ P‖ ≤ ε := by
    calc ‖hKsub_memLp.toLp Ksub - ContinuousMap.toLp (p := 2) (μ := ν) ℝ P‖
        = ‖(hKsub_memLp.toLp Ksub - ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ) +
            (ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ -
              ContinuousMap.toLp (p := 2) (μ := ν) ℝ P)‖ := by congr 1; abel
      _ ≤ ‖hKsub_memLp.toLp Ksub - ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ‖ +
            ‖ContinuousMap.toLp (p := 2) (μ := ν) ℝ Ψ -
              ContinuousMap.toLp (p := 2) (μ := ν) ℝ P‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hdist_Ψ.le hP_dist_L2
      _ = ε := add_halves ε
  have hsq_sub : ∫ q : Q × Q, (K q.1.1 q.2.1 - P q) ^ 2 ∂ν ≤ ε ^ 2 := by
    have h1 : ∫ q : Q × Q, (K q.1.1 q.2.1 - P q) ^ 2 ∂ν =
        ‖hKsub_memLp.toLp Ksub - ContinuousMap.toLp (p := 2) (μ := ν) ℝ P‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hKsub_memLp.toLp Ksub)
          (ContinuousMap.toLp (p := 2) (μ := ν) ℝ P),
        hKsub_memLp.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) P] with q h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; simp [Ksub, sq]
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) htot 2
  let D : Vec3 × Vec3 → ℝ := fun z => (K z.1 z.2 - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2
  have hD_zero : ∀ z : Vec3 × Vec3, z ∉ Q ×ˢ Q → D z = 0 := by
    intro z hz
    dsimp only [D]
    have hK0 : K z.1 z.2 = 0 := by
      apply (hKbd z.1 z.2).2
      rw [Set.mem_prod] at hz
      push Not at hz
      by_cases hv : z.1 ∈ Q
      · right
        have hw := hz hv
        simp only [Q, Metric.mem_closedBall, dist_zero_right, not_le] at hw
        exact hw
      · left
        simp only [Q, Metric.mem_closedBall, dist_zero_right, not_le] at hv
        exact hv
    have hP0 : ∑ i : Fin m, a i z.1 * b i z.2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Set.mem_prod] at hz
      by_cases hv : z.1 ∈ Q
      · have hw : z.2 ∉ Q := fun hw => hz ⟨hv, hw⟩
        simp [b, extQ, dif_neg hw]
      · simp [a, extQ, dif_neg hv]
    rw [hK0, hP0, sub_self, zero_pow two_ne_zero]
  have hD_eq_ind : D = (Q ×ˢ Q).indicator D := by
    funext z
    by_cases hz : z ∈ Q ×ˢ Q
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hD_zero z hz]
  have hD_int_sub : Integrable (fun q : Q × Q => (K q.1.1 q.2.1 - P q) ^ 2) ν := by
    have hP_memLp : MemLp (fun q : Q × Q => P q) 2 ν :=
      MemLp.of_bound P.continuous.measurable.aestronglyMeasurable ‖P‖
        (Eventually.of_forall fun q => ContinuousMap.norm_coe_le_norm P q)
    exact (hKsub_memLp.sub hP_memLp).integrable_sq
  have hD_eq_on : ∀ q : Q × Q, D (q.1.1, q.2.1) = (K q.1.1 q.2.1 - P q) ^ 2 := by
    intro q
    dsimp only [D]
    rw [hP_eq q]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [a, b, extQ, dif_pos q.1.2, dif_pos q.2.2]
  have hD_int_res : IntegrableOn D (Q ×ˢ Q) (volume.prod volume) := by
    rw [IntegrableOn, ← hmp.map_eq, hι_emb.integrable_map_iff]
    simpa only [Function.comp_def, hD_eq_on] using hD_int_sub
  refine ⟨m, a, b, fun i => ⟨hext_mem (aC i), hext_mem (bC i)⟩, ?_, ?_⟩
  · change Integrable D (volume.prod volume)
    rw [hD_eq_ind]
    exact hD_int_res.integrable_indicator hQQm
  · change (∫ z : Vec3 × Vec3, D z ∂(volume.prod volume)) ≤ ε ^ 2
    rw [hD_eq_ind, integral_indicator hQQm, ← hmp.integral_comp hι_emb D]
    simpa only [hD_eq_on] using hsq_sub

set_option maxHeartbeats 2400000 in
private lemma grad_compact_pair
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (k : Vec3 → Vec3 → ℝ)
    (hk : Measurable (Function.uncurry k))
    (hsymm : ∀ v w, k v w = k w v)
    (hrows : GradRows k) :
    let M := maxwellian m0 u temp
    ∀ g : ℕ → Vec3 → ℝ,
      (∀ n, GradAdmissible M (g n)) →
      (∀ n, gradEnergy M (g n) ≤ 1) →
      ∃ (h : Vec3 → ℝ) (φ : ℕ → ℕ),
        GradAdmissible M h ∧ gradEnergy M h ≤ 1 ∧ StrictMono φ ∧
        Tendsto (fun n => gradPair M k (g (φ n))) atTop (𝓝 (gradPair M k h)) := by
  intro M g hg hE
  haveI : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure Vec3)) :=
    grad_separable_L2_vec3
  have hM : ∀ v, 0 < M v := maxwellian_pos hm0 htemp u
  have hMc : Continuous M := by unfold M maxwellian; fun_prop
  have hMm : Measurable M := hMc.measurable
  have hMi := grad_gaussian_moment m0 temp u hm0 htemp
  have hν_int := grad_nu_integrable M hM hMm hMi
  obtain ⟨δ, hδ, hν_lo⟩ := grad_nu_lower M hM hMc hν_int
  have hν_pos : ∀ v, 0 < nu M v := fun v => lt_of_lt_of_le hδ (hν_lo v)
  have hν_meas : Measurable (nu M) := by
    unfold nu
    have hm : Measurable (fun z : Vec3 × Vec3 => ‖z.1 - z.2‖ * M z.2) := by fun_prop
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  -- Map `g n` into `L²(Vec3)` via `un n v = √(ν(v)) * g n v / √(M(v))`
  let un : ℕ → Vec3 → ℝ := fun n v => Real.sqrt (nu M v) * (g n v / Real.sqrt (M v))
  have hun_meas : ∀ n, Measurable (un n) := fun n => by
    have hgn := (hg n).1
    unfold un; fun_prop
  have hun_sq : ∀ n v, (un n v) ^ 2 = nu M v * g n v ^ 2 / M v := fun n v => by
    dsimp only [un]
    rw [mul_pow, div_pow, Real.sq_sqrt (hν_pos v).le, Real.sq_sqrt (hM v).le]
    ring
  have hun_memLp : ∀ n, MemLp (un n) 2 (volume : Measure Vec3) := fun n => by
    rw [memLp_two_iff_integrable_sq (hun_meas n).aestronglyMeasurable]
    simpa only [hun_sq n] using (hg n).2.1
  let uLp : ℕ → Lp ℝ 2 (volume : Measure Vec3) := fun n => (hun_memLp n).toLp (un n)
  have huLp_norm : ∀ n, ‖uLp n‖ ≤ 1 := by
    intro n
    have hsq : ‖uLp n‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : ∫ v, inner ℝ ((uLp n : Vec3 → ℝ) v) ((uLp n : Vec3 → ℝ) v) = gradEnergy M (g n) := by
        unfold gradEnergy
        refine integral_congr_ae ?_
        filter_upwards [(hun_memLp n).coeFn_toLp] with v hv
        rw [hv, RCLike.inner_apply, conj_trivial, ← sq, hun_sq n v]
      rw [heq]; exact hE n
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h1
  -- Weak sequential compactness in `L²(Vec3)`
  let toW : Lp ℝ 2 (volume : Measure Vec3) → WeakDual ℝ (Lp ℝ 2 (volume : Measure Vec3)) :=
    fun F => (WeakDual.toStrongDual.symm : StrongDual ℝ (Lp ℝ 2 (volume : Measure Vec3)) → _)
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure Vec3)) F)
  have hmem_ball : ∀ n, toW (uLp n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 (volume : Measure Vec3))) 1 := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, toW,
      LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    exact huLp_norm n
  obtain ⟨L, hL_ball, φ, hφ_mono, hφ_lim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 (volume : Measure Vec3)) 0 1 hmem_ball
  let uLim : Lp ℝ 2 (volume : Measure Vec3) :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure Vec3))).symm (WeakDual.toStrongDual L)
  have huLim_norm : ‖uLim‖ ≤ 1 := by
    have h1 : ‖WeakDual.toStrongDual L‖ ≤ 1 := by
      simpa [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hL_ball
    simpa [uLim] using h1
  let um : Vec3 → ℝ := (Lp.aestronglyMeasurable uLim).mk (uLim : Vec3 → ℝ)
  have hum_meas : Measurable um := (Lp.aestronglyMeasurable uLim).stronglyMeasurable_mk.measurable
  have hum_ae : (uLim : Vec3 → ℝ) =ᵐ[volume] um := (Lp.aestronglyMeasurable uLim).ae_eq_mk
  have hum_memLp : MemLp um 2 (volume : Measure Vec3) := (Lp.memLp uLim).ae_eq hum_ae
  have hweak : ∀ ψ : Vec3 → ℝ, MemLp ψ 2 (volume : Measure Vec3) →
      Tendsto (fun n => ∫ v, un (φ n) v * ψ v) atTop (𝓝 (∫ v, um v * ψ v)) := by
    intro ψ hψ
    let ψLp : Lp ℝ 2 (volume : Measure Vec3) := hψ.toLp ψ
    have h1 : Tendsto (fun n => (toW (uLp (φ n))) ψLp) atTop (𝓝 (L ψLp)) :=
      ((WeakDual.continuous_eval continuous_id ψLp).tendsto L).comp hφ_lim
    have hL_eq : L ψLp = ∫ v, um v * ψ v := by
      have h2 : L ψLp = (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure Vec3)) uLim) ψLp := by
        simp [uLim]
      rw [h2, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hum_ae, hψ.coeFn_toLp] with v hv1 hv2
      rw [hv1, hv2]; simp [RCLike.inner_apply, mul_comm]
    have hstep_eq : ∀ n, (toW (uLp (φ n))) ψLp = ∫ v, un (φ n) v * ψ v := by
      intro n
      have h2 : (toW (uLp (φ n))) ψLp =
          (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure Vec3)) (uLp (φ n))) ψLp := rfl
      rw [h2, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hun_memLp (φ n)).coeFn_toLp, hψ.coeFn_toLp] with v hv1 hv2
      rw [hv1, hv2]; simp [RCLike.inner_apply, mul_comm]
    simp_rw [hstep_eq, hL_eq] at h1
    exact h1
  -- Define `h v = √(M v) * um v / √(nu M v)`
  let h : Vec3 → ℝ := fun v => Real.sqrt (M v) * um v / Real.sqrt (nu M v)
  have hh_meas : Measurable h := by unfold h; fun_prop
  have hh_un : ∀ v, Real.sqrt (nu M v) * (h v / Real.sqrt (M v)) = um v := fun v => by
    dsimp only [h]
    have h1 := (Real.sqrt_pos.mpr (hM v)).ne'
    have h2 := (Real.sqrt_pos.mpr (hν_pos v)).ne'
    field_simp
  have hh_sq : ∀ v, nu M v * h v ^ 2 / M v = um v ^ 2 := fun v => by
    dsimp only [h]
    rw [div_pow, mul_pow, Real.sq_sqrt (hM v).le, Real.sq_sqrt (hν_pos v).le]
    have h1 := (hM v).ne'
    have h2 := (hν_pos v).ne'
    field_simp
  have hh_int : Integrable (fun v => nu M v * h v ^ 2 / M v) := by
    simp_rw [hh_sq]
    exact hum_memLp.integrable_sq
  have hh_E : gradEnergy M h ≤ 1 := by
    unfold gradEnergy
    simp_rw [hh_sq]
    have heq : ∫ v, um v ^ 2 = ‖uLim‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hum_ae] with v hv
      rw [hv]; simp [sq]
    rw [heq]
    nlinarith [norm_nonneg uLim]
  -- Helper: test functions `p(v) * √(M v) / √(nu M v)` are in `L²(Vec3)`
  have htest_memLp : ∀ (p : Vec3 → ℝ), Measurable p → (∀ v, |p v| ≤ 1 + ‖v‖ ^ 2) →
      MemLp (fun v => p v * Real.sqrt (M v) / Real.sqrt (nu M v)) 2 (volume : Measure Vec3) := by
    intro p hpm hpbd
    rw [memLp_two_iff_integrable_sq (by fun_prop : Measurable _).aestronglyMeasurable]
    refine (hMi.const_mul δ⁻¹).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, mul_pow, Real.sq_sqrt (hM v).le,
      Real.sq_sqrt (hν_pos v).le]
    have hp2 : p v ^ 2 ≤ (1 + ‖v‖ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpbd v) 2
    have h1 : p v ^ 2 * M v / nu M v ≤ (1 + ‖v‖ ^ 2) ^ 2 * M v / δ :=
      div_le_div₀ (mul_nonneg (sq_nonneg _) (hM v).le) (mul_le_mul_of_nonneg_right hp2 (hM v).le) hδ (hν_lo v)
    simpa only [div_eq_inv_mul] using h1
  have htest_mul_g : ∀ (n : ℕ) (p : Vec3 → ℝ) (v : Vec3),
      un n v * (p v * Real.sqrt (M v) / Real.sqrt (nu M v)) = p v * g n v := by
    intro n p v
    dsimp only [un]
    have h1 := (Real.sqrt_pos.mpr (hM v)).ne'
    have h2 := (Real.sqrt_pos.mpr (hν_pos v)).ne'
    field_simp
  have htest_mul_h : ∀ (p : Vec3 → ℝ) (v : Vec3),
      um v * (p v * Real.sqrt (M v) / Real.sqrt (nu M v)) = p v * h v := by
    intro p v
    dsimp only [h]
    ring
  have hh_0 : (∫ v, h v) = 0 := by
    have hlim := hweak (fun v => (1 : ℝ) * Real.sqrt (M v) / Real.sqrt (nu M v))
      (htest_memLp (fun _ => 1) measurable_const (fun v => by simp))
    have hlim' : Tendsto (fun n => ∫ v, g (φ n) v) atTop (𝓝 (∫ v, h v)) := by
      have hl : Tendsto (fun n => ∫ v, g (φ n) v) atTop
          (𝓝 (∫ v, um v * ((1 : ℝ) * Real.sqrt (M v) / Real.sqrt (nu M v)))) :=
        hlim.congr fun n => integral_congr_ae (Eventually.of_forall fun v => by
          simpa only [one_mul] using htest_mul_g (φ n) (fun _ => 1) v)
      have hr : (∫ v, um v * ((1 : ℝ) * Real.sqrt (M v) / Real.sqrt (nu M v))) = ∫ v, h v :=
        integral_congr_ae (Eventually.of_forall fun v => by
          simpa only [one_mul] using htest_mul_h (fun _ => 1) v)
      rwa [hr] at hl
    have hconst : (fun n => ∫ v, g (φ n) v) = fun _ => 0 := funext fun n => (hg (φ n)).2.2.1
    rw [hconst] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hh_2 : (∫ v, ‖v‖ ^ 2 * h v) = 0 := by
    have hlim := hweak (fun v => ‖v‖ ^ 2 * Real.sqrt (M v) / Real.sqrt (nu M v))
      (htest_memLp (fun v => ‖v‖ ^ 2) (by fun_prop) (fun v => by
        rw [abs_of_nonneg (sq_nonneg _)]; linarith))
    have hlim' : Tendsto (fun n => ∫ v, ‖v‖ ^ 2 * g (φ n) v) atTop (𝓝 (∫ v, ‖v‖ ^ 2 * h v)) := by
      have hl : Tendsto (fun n => ∫ v, ‖v‖ ^ 2 * g (φ n) v) atTop
          (𝓝 (∫ v, um v * (‖v‖ ^ 2 * Real.sqrt (M v) / Real.sqrt (nu M v)))) :=
        hlim.congr fun n => integral_congr_ae (Eventually.of_forall fun v =>
          htest_mul_g (φ n) (fun w => ‖w‖ ^ 2) v)
      have hr : (∫ v, um v * (‖v‖ ^ 2 * Real.sqrt (M v) / Real.sqrt (nu M v))) = ∫ v, ‖v‖ ^ 2 * h v :=
        integral_congr_ae (Eventually.of_forall fun v => htest_mul_h (fun w => ‖w‖ ^ 2) v)
      rwa [hr] at hl
    have hconst : (fun n => ∫ v, ‖v‖ ^ 2 * g (φ n) v) = fun _ => 0 :=
      funext fun n => (hg (φ n)).2.2.2.2
    rw [hconst] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hh_1 : (∫ v, h v • v) = 0 := by
    have hni_h : Integrable (fun v => (h v / Real.sqrt (M v)) ^ 2) := by
      refine (hum_memLp.integrable_sq.const_mul δ⁻¹).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have heq : (h v / Real.sqrt (M v)) ^ 2 = um v ^ 2 / nu M v := by
        dsimp only [h]
        have h1 := (Real.sqrt_pos.mpr (hM v)).ne'
        rw [div_div, mul_comm (Real.sqrt (nu M v)), ← div_div, mul_div_cancel_left₀ _ h1,
          div_pow, Real.sq_sqrt (hν_pos v).le]
      rw [heq, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hν_lo v)) (sq_nonneg _)
    have hh_mom := (grad_integrable_moments M h hM hh_meas hMi hni_h).2.1
    ext i
    let proj : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    have hproj_h : proj (∫ v, h v • v) = ∫ v, v i * h v := by
      rw [← proj.integral_comp_comm hh_mom]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [proj, smul_eq_mul, mul_comm]
    have hproj_g : ∀ n, ∫ v, v i * g n v = 0 := by
      intro n
      have hni_n := (grad_normalized_sq M (g n) hM hMm (hg n) δ hδ hν_lo).1
      have hg_mom := (grad_integrable_moments M (g n) hM (hg n).1 hMi hni_n).2.1
      have h1 : proj (∫ v, g n v • v) = ∫ v, v i * g n v := by
        rw [← proj.integral_comp_comm hg_mom]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp [proj, smul_eq_mul, mul_comm]
      rw [← h1, (hg n).2.2.2.1, map_zero]
    have hlim := hweak (fun v => v i * Real.sqrt (M v) / Real.sqrt (nu M v))
      (htest_memLp (fun v => v i) (by fun_prop) (fun v => by
        have h1 : |v i| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) v i)
        nlinarith [sq_nonneg (‖v‖ - 1)]))
    have hlim' : Tendsto (fun n => ∫ v, v i * g (φ n) v) atTop (𝓝 (∫ v, v i * h v)) := by
      have hl : Tendsto (fun n => ∫ v, v i * g (φ n) v) atTop
          (𝓝 (∫ v, um v * (v i * Real.sqrt (M v) / Real.sqrt (nu M v)))) :=
        hlim.congr fun n => integral_congr_ae (Eventually.of_forall fun v =>
          htest_mul_g (φ n) (fun w => w i) v)
      have hr : (∫ v, um v * (v i * Real.sqrt (M v) / Real.sqrt (nu M v))) = ∫ v, v i * h v :=
        integral_congr_ae (Eventually.of_forall fun v => htest_mul_h (fun w => w i) v)
      rwa [hr] at hl
    simp_rw [hproj_g] at hlim'
    change proj (∫ v, h v • v) = 0
    rw [hproj_h]
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hh_adm : GradAdmissible M h := ⟨hh_meas, hh_int, hh_0, hh_1, hh_2⟩
  refine ⟨h, φ, hh_adm, hh_E, hφ_mono, ?_⟩
  -- Now prove `gradPair M k (g (φ n)) → gradPair M k h` via cutoff `kR` + finite-rank `P`
  obtain ⟨A, hA, hrow⟩ := hrows
  have hKtilde_eq : ∀ f : Vec3 → ℝ,
      gradPair M k f = ∫ v : Vec3, (∫ w : Vec3,
        (k v w / (Real.sqrt (nu M v) * Real.sqrt (nu M w))) *
          (Real.sqrt (nu M w) * (f w / Real.sqrt (M w)))) *
        (Real.sqrt (nu M v) * (f v / Real.sqrt (M v))) := by
    intro f
    unfold gradPair
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hv := (Real.sqrt_pos.mpr (hν_pos v)).ne'
    have hin : ∀ w : Vec3,
        (k v w / (Real.sqrt (nu M v) * Real.sqrt (nu M w))) *
            (Real.sqrt (nu M w) * (f w / Real.sqrt (M w))) =
          (Real.sqrt (nu M v))⁻¹ * (k v w * (f w / Real.sqrt (M w))) := fun w => by
      have hw := (Real.sqrt_pos.mpr (hν_pos w)).ne'
      field_simp
    simp_rw [hin, integral_const_mul]
    field_simp
  let Ktilde : Vec3 → Vec3 → ℝ := fun v w =>
    k v w / (Real.sqrt (nu M v) * Real.sqrt (nu M w))
  have hKtilde_meas : Measurable (Function.uncurry Ktilde) := by
    unfold Function.uncurry Ktilde
    exact hk.div ((hν_meas.comp measurable_fst).sqrt.mul (hν_meas.comp measurable_snd).sqrt)
  -- Helper: Schur-type bound for symmetric `E` with row `L¹` bound `≤ η`
  have hschur : ∀ (E : Vec3 → Vec3 → ℝ) (η : ℝ),
      Measurable (Function.uncurry E) →
      (∀ v w, |E v w| = |E w v|) →
      (∀ v, Integrable (fun w => |E v w|) ∧ (∫ w, |E v w|) ≤ η) →
      ∀ (u : Vec3 → ℝ), Measurable u → Integrable (fun v => u v ^ 2) → (∫ v, u v ^ 2) ≤ 1 →
        Integrable (fun z : Vec3 × Vec3 => E z.1 z.2 * u z.2 * u z.1) (volume.prod volume) ∧
        |∫ v, (∫ w, E v w * u w) * u v| ≤ η := by
    intro E η hEm hEsym hErow u hum hu2 hu2_le
    have hEm_abs : Measurable (fun z : Vec3 × Vec3 => |E z.1 z.2|) :=
      continuous_abs.measurable.comp hEm
    have hdom_meas : Measurable (fun z : Vec3 × Vec3 =>
        |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2)) := by
      have h2 : Measurable (fun z : Vec3 × Vec3 => (u z.1 ^ 2 + u z.2 ^ 2) / 2) :=
        (((hum.comp measurable_fst).pow_const 2).add
          ((hum.comp measurable_snd).pow_const 2)).div_const 2
      exact hEm_abs.mul h2
    have hpart1 : Integrable (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2)
        (volume.prod volume) ∧
        (∫ z : Vec3 × Vec3, |E z.1 z.2| * u z.1 ^ 2 ∂(volume.prod volume)) ≤ η := by
      have hm1 : Measurable (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2) :=
        hEm_abs.mul ((hum.comp measurable_fst).pow_const 2)
      have hint1 : Integrable (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2)
          (volume.prod volume) := by
        rw [integrable_prod_iff hm1.aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun v => by
          dsimp only; exact (hErow v).1.mul_const (u v ^ 2), ?_⟩
        have heq : ∀ v, (∫ w, ‖|E v w| * u v ^ 2‖) = (∫ w, |E v w|) * u v ^ 2 := fun v => by
          have hnn : ∀ w, ‖|E v w| * u v ^ 2‖ = |E v w| * u v ^ 2 := fun w =>
            Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
          simp_rw [hnn, integral_mul_const]
        simp_rw [heq]
        refine (hu2.const_mul η).mono' (by
          have hm_row : Measurable (fun v => ∫ w, |E v w|) :=
            hEm_abs.stronglyMeasurable.integral_prod_right.measurable
          exact (hm_row.mul (hum.pow_const 2)).aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hErow v).2 (sq_nonneg _)
      refine ⟨hint1, ?_⟩
      rw [integral_prod _ hint1]
      have hle : ∀ v, (∫ w, |E v w| * u v ^ 2) ≤ η * u v ^ 2 := fun v => by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hErow v).2 (sq_nonneg _)
      calc (∫ v, ∫ w, |E v w| * u v ^ 2)
          ≤ ∫ v, η * u v ^ 2 := integral_mono hint1.integral_prod_left (hu2.const_mul η) hle
        _ = η * ∫ v, u v ^ 2 := integral_const_mul _ _
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hu2_le
            (le_trans (integral_nonneg fun _ => abs_nonneg _) (hErow 0).2)
        _ = η := mul_one η
    have hpart2 : Integrable (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.2 ^ 2)
        (volume.prod volume) ∧
        (∫ z : Vec3 × Vec3, |E z.1 z.2| * u z.2 ^ 2 ∂(volume.prod volume)) ≤ η := by
      have hswap := Measure.measurePreserving_swap (μ := (volume : Measure Vec3))
        (ν := (volume : Measure Vec3))
      have hcomp : (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.2 ^ 2) =
          (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2) ∘ Prod.swap := by
        funext ⟨v, w⟩; simp [hEsym v w]
      rw [hcomp]
      have hint2 : Integrable ((fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2) ∘ Prod.swap)
          (volume.prod volume) := by
        change Integrable ((fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2) ∘ MeasurableEquiv.prodComm)
          (volume.prod volume)
        have hswap_eq : Measure.map MeasurableEquiv.prodComm (volume.prod volume) =
            (volume.prod volume : Measure (Vec3 × Vec3)) := hswap.map_eq
        rw [← MeasurableEquiv.prodComm.measurableEmbedding.integrable_map_iff, hswap_eq]
        exact hpart1.1
      refine ⟨hint2, ?_⟩
      change (∫ z : Vec3 × Vec3, (fun p : Vec3 × Vec3 => |E p.1 p.2| * u p.1 ^ 2) (Prod.swap z)
        ∂(volume.prod volume)) ≤ η
      rw [hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun z : Vec3 × Vec3 => |E z.1 z.2| * u z.1 ^ 2)]
      exact hpart1.2
    have hdom_int : Integrable (fun z : Vec3 × Vec3 =>
        |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2)) (volume.prod volume) := by
      have heq : (fun z : Vec3 × Vec3 => |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2)) =
          fun z => (|E z.1 z.2| * u z.1 ^ 2 + |E z.1 z.2| * u z.2 ^ 2) / 2 := by
        funext z; ring
      rw [heq]; exact (hpart1.1.add hpart2.1).div_const 2
    have hf_int : Integrable (fun z : Vec3 × Vec3 => E z.1 z.2 * u z.2 * u z.1)
        (volume.prod volume) := by
      refine hdom_int.mono'
        ((hEm.mul (hum.comp measurable_snd)).mul (hum.comp measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hab : |u z.2| * |u z.1| ≤ (u z.1 ^ 2 + u z.2 ^ 2) / 2 := by
        nlinarith [sq_nonneg (|u z.1| - |u z.2|), sq_abs (u z.1), sq_abs (u z.2)]
      calc |E z.1 z.2| * |u z.2| * |u z.1|
          = |E z.1 z.2| * (|u z.2| * |u z.1|) := by ring
        _ ≤ |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    refine ⟨hf_int, ?_⟩
    have hiter : (∫ v, (∫ w, E v w * u w) * u v) =
        ∫ z : Vec3 × Vec3, E z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume) := by
      rw [integral_prod _ hf_int]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      exact (integral_mul_const (u v) (fun w => E v w * u w)).symm
    rw [hiter]
    calc |∫ z : Vec3 × Vec3, E z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)|
        ≤ ∫ z : Vec3 × Vec3, ‖E z.1 z.2 * u z.2 * u z.1‖ ∂(volume.prod volume) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z : Vec3 × Vec3, |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2) ∂(volume.prod volume) := by
          refine integral_mono hf_int.norm hdom_int fun z => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hab : |u z.2| * |u z.1| ≤ (u z.1 ^ 2 + u z.2 ^ 2) / 2 := by
            nlinarith [sq_nonneg (|u z.1| - |u z.2|), sq_abs (u z.1), sq_abs (u z.2)]
          calc |E z.1 z.2| * |u z.2| * |u z.1|
              = |E z.1 z.2| * (|u z.2| * |u z.1|) := by ring
            _ ≤ |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = ((∫ z : Vec3 × Vec3, |E z.1 z.2| * u z.1 ^ 2 ∂(volume.prod volume)) +
            (∫ z : Vec3 × Vec3, |E z.1 z.2| * u z.2 ^ 2 ∂(volume.prod volume))) / 2 := by
          have heq : (fun z : Vec3 × Vec3 => |E z.1 z.2| * ((u z.1 ^ 2 + u z.2 ^ 2) / 2)) =
              fun z => (|E z.1 z.2| * u z.1 ^ 2 + |E z.1 z.2| * u z.2 ^ 2) / 2 := by
            funext z; ring
          rw [heq, integral_div, integral_add hpart1.1 hpart2.1]
      _ ≤ (η + η) / 2 := by linarith [hpart1.2, hpart2.2]
      _ = η := by ring
  -- Helper: `L²(Vec3 × Vec3)` error bound using Young's inequality
  have hL2_pair : ∀ (E : Vec3 → Vec3 → ℝ) (ε1 : ℝ), 0 < ε1 →
      Measurable (Function.uncurry E) →
      Integrable (fun z : Vec3 × Vec3 => E z.1 z.2 ^ 2) (volume.prod volume) →
      (∫ z : Vec3 × Vec3, E z.1 z.2 ^ 2 ∂(volume.prod volume)) ≤ ε1 ^ 2 →
      ∀ (u : Vec3 → ℝ), Measurable u → Integrable (fun v => u v ^ 2) → (∫ v, u v ^ 2) ≤ 1 →
        Integrable (fun z : Vec3 × Vec3 => E z.1 z.2 * u z.2 * u z.1) (volume.prod volume) ∧
        |∫ z : Vec3 × Vec3, E z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)| ≤ ε1 := by
    intro E ε1 hε1 hEm hE2 hE2_le u hum hu2 hu2_le
    have hu_prod_int : Integrable (fun z : Vec3 × Vec3 => u z.1 ^ 2 * u z.2 ^ 2)
        (volume.prod volume) := hu2.mul_prod hu2
    have hu_prod_val : (∫ z : Vec3 × Vec3, u z.1 ^ 2 * u z.2 ^ 2 ∂(volume.prod volume)) ≤ 1 := by
      rw [integral_prod_mul (f := fun v => u v ^ 2) (g := fun w => u w ^ 2)]
      have hnn : 0 ≤ ∫ v, u v ^ 2 := integral_nonneg fun _ => sq_nonneg _
      nlinarith
    have hdom_int : Integrable (fun z : Vec3 × Vec3 =>
        (ε1⁻¹ * E z.1 z.2 ^ 2 + ε1 * (u z.1 ^ 2 * u z.2 ^ 2)) / 2) (volume.prod volume) :=
      ((hE2.const_mul ε1⁻¹).add (hu_prod_int.const_mul ε1)).div_const 2
    have hpt : ∀ z : Vec3 × Vec3,
        |E z.1 z.2 * u z.2 * u z.1| ≤
          (ε1⁻¹ * E z.1 z.2 ^ 2 + ε1 * (u z.1 ^ 2 * u z.2 ^ 2)) / 2 := fun z => by
      have hsq := sq_nonneg (Real.sqrt ε1⁻¹ * |E z.1 z.2| - Real.sqrt ε1 * |u z.1 * u z.2|)
      have hs1 : Real.sqrt ε1⁻¹ ^ 2 = ε1⁻¹ := Real.sq_sqrt (inv_pos.mpr hε1).le
      have hs2 : Real.sqrt ε1 ^ 2 = ε1 := Real.sq_sqrt hε1.le
      have hs12 : Real.sqrt ε1⁻¹ * Real.sqrt ε1 = 1 := by
        rw [← Real.sqrt_mul (inv_pos.mpr hε1).le, inv_mul_cancel₀ hε1.ne', Real.sqrt_one]
      have hexp : (Real.sqrt ε1⁻¹ * |E z.1 z.2| - Real.sqrt ε1 * |u z.1 * u z.2|) ^ 2 =
          ε1⁻¹ * E z.1 z.2 ^ 2 - 2 * (|E z.1 z.2| * |u z.1 * u z.2|) +
            ε1 * (u z.1 ^ 2 * u z.2 ^ 2) := by
        have hmid : 2 * (Real.sqrt ε1⁻¹ * |E z.1 z.2|) * (Real.sqrt ε1 * |u z.1 * u z.2|) =
            2 * (|E z.1 z.2| * |u z.1 * u z.2|) := by
          calc 2 * (Real.sqrt ε1⁻¹ * |E z.1 z.2|) * (Real.sqrt ε1 * |u z.1 * u z.2|)
              = 2 * (Real.sqrt ε1⁻¹ * Real.sqrt ε1) * (|E z.1 z.2| * |u z.1 * u z.2|) := by ring
            _ = 2 * (|E z.1 z.2| * |u z.1 * u z.2|) := by rw [hs12]; ring
        rw [sub_sq, mul_pow, mul_pow, hs1, hs2, sq_abs, sq_abs, mul_pow, hmid]
      have hmul : |E z.1 z.2 * u z.2 * u z.1| = |E z.1 z.2| * |u z.1 * u z.2| := by
        rw [abs_mul, abs_mul, abs_mul]; ring
      rw [hmul]
      linarith
    have hf_int : Integrable (fun z : Vec3 × Vec3 => E z.1 z.2 * u z.2 * u z.1)
        (volume.prod volume) :=
      hdom_int.mono'
        ((hEm.mul (hum.comp measurable_snd)).mul (hum.comp measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hpt z)
    refine ⟨hf_int, ?_⟩
    calc |∫ z : Vec3 × Vec3, E z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)|
        ≤ ∫ z : Vec3 × Vec3, ‖E z.1 z.2 * u z.2 * u z.1‖ ∂(volume.prod volume) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z : Vec3 × Vec3, (ε1⁻¹ * E z.1 z.2 ^ 2 + ε1 * (u z.1 ^ 2 * u z.2 ^ 2)) / 2
            ∂(volume.prod volume) :=
          integral_mono hf_int.norm hdom_int fun z => by rw [Real.norm_eq_abs]; exact hpt z
      _ = (ε1⁻¹ * (∫ z : Vec3 × Vec3, E z.1 z.2 ^ 2 ∂(volume.prod volume)) +
            ε1 * (∫ z : Vec3 × Vec3, u z.1 ^ 2 * u z.2 ^ 2 ∂(volume.prod volume))) / 2 := by
          rw [integral_div, integral_add (hE2.const_mul ε1⁻¹) (hu_prod_int.const_mul ε1),
            integral_const_mul, integral_const_mul]
      _ ≤ (ε1⁻¹ * ε1 ^ 2 + ε1 * 1) / 2 := by
          have h1 : ε1⁻¹ * (∫ z : Vec3 × Vec3, E z.1 z.2 ^ 2 ∂(volume.prod volume)) ≤ ε1⁻¹ * ε1 ^ 2 :=
            mul_le_mul_of_nonneg_left hE2_le (inv_pos.mpr hε1).le
          have h2 : ε1 * (∫ z : Vec3 × Vec3, u z.1 ^ 2 * u z.2 ^ 2 ∂(volume.prod volume)) ≤ ε1 * 1 :=
            mul_le_mul_of_nonneg_left hu_prod_val hε1.le
          linarith
      _ = ε1 := by field_simp; ring
  -- Main `ε/3` convergence argument
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (7 * A / (δ * ε))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAR : A / (δ * R) < ε / 6 := by
    have hR2 : 7 * A / (δ * ε) ≤ R := le_max_right _ _
    have h1 : 7 * A ≤ R * (δ * ε) := (div_le_iff₀ (mul_pos hδ hε)).mp hR2
    rw [div_lt_div_iff₀ (mul_pos hδ hR) (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  let kR : Vec3 → Vec3 → ℝ := fun v w => if gradSize k v w ≤ R then k v w else 0
  have hgs_meas : Measurable (fun z : Vec3 × Vec3 => gradSize k z.1 z.2) := by
    unfold gradSize
    exact ((measurable_const.add measurable_fst.norm).add measurable_snd.norm).add
      (continuous_abs.measurable.comp hk)
  have hkR_meas : Measurable (Function.uncurry kR) :=
    Measurable.ite (measurableSet_le hgs_meas measurable_const) hk measurable_const
  have hgs_symm : ∀ v w, gradSize k v w = gradSize k w v := fun v w => by
    unfold gradSize; rw [hsymm v w]; ring
  have hkR_symm : ∀ v w, kR v w = kR w v := fun v w => by
    dsimp only [kR]; rw [hgs_symm v w, hsymm v w]
  let KR : Vec3 → Vec3 → ℝ := fun v w => kR v w / (Real.sqrt (nu M v) * Real.sqrt (nu M w))
  have hKR_meas : Measurable (Function.uncurry KR) :=
    hkR_meas.div ((hν_meas.comp measurable_fst).sqrt.mul (hν_meas.comp measurable_snd).sqrt)
  have hKR_bd : ∀ v w, |KR v w| ≤ R / δ ∧ (R < ‖v‖ ∨ R < ‖w‖ → KR v w = 0) := by
    intro v w
    have hden : δ ≤ Real.sqrt (nu M v) * Real.sqrt (nu M w) := by
      have h1 : Real.sqrt δ ≤ Real.sqrt (nu M v) := Real.sqrt_le_sqrt (hν_lo v)
      have h2 : Real.sqrt δ ≤ Real.sqrt (nu M w) := Real.sqrt_le_sqrt (hν_lo w)
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
        _ ≤ Real.sqrt (nu M v) * Real.sqrt (nu M w) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases hsmall : gradSize k v w ≤ R
    · have habs : |k v w| ≤ R := by unfold gradSize at hsmall; linarith [norm_nonneg v, norm_nonneg w]
      have hv : ‖v‖ ≤ R := by unfold gradSize at hsmall; linarith [norm_nonneg w, abs_nonneg (k v w)]
      have hw : ‖w‖ ≤ R := by unfold gradSize at hsmall; linarith [norm_nonneg v, abs_nonneg (k v w)]
      refine ⟨?_, fun h => by rcases h with h | h <;> linarith⟩
      dsimp only [KR, kR]
      rw [if_pos hsmall, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (hν_pos v)) (Real.sqrt_pos.mpr (hν_pos w)))]
      exact div_le_div₀ hR.le habs hδ hden
    · have hz : KR v w = 0 := by simp [KR, kR, if_neg hsmall]
      exact ⟨by rw [hz, abs_zero]; positivity, fun _ => hz⟩
  let Etail : Vec3 → Vec3 → ℝ := fun v w => Ktilde v w - KR v w
  have hEtail_meas : Measurable (Function.uncurry Etail) := hKtilde_meas.sub hKR_meas
  have hEtail_symm : ∀ v w, |Etail v w| = |Etail w v| := fun v w => by
    dsimp only [Etail, Ktilde, KR]
    rw [hsymm v w, hkR_symm v w, mul_comm (Real.sqrt (nu M v))]
  have hEtail_row : ∀ v, Integrable (fun w => |Etail v w|) ∧ (∫ w, |Etail v w|) ≤ A / (δ * R) := by
    intro v
    have hpt : ∀ w, |Etail v w| ≤ (δ * R)⁻¹ * gradRow k v w := fun w => by
      have hden : δ ≤ Real.sqrt (nu M v) * Real.sqrt (nu M w) := by
        calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
          _ ≤ Real.sqrt (nu M v) * Real.sqrt (nu M w) :=
              mul_le_mul (Real.sqrt_le_sqrt (hν_lo v)) (Real.sqrt_le_sqrt (hν_lo w))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have heq : Etail v w = (k v w - kR v w) / (Real.sqrt (nu M v) * Real.sqrt (nu M w)) := by
        dsimp only [Etail, Ktilde, KR]; ring
      rw [heq, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (hν_pos v)) (Real.sqrt_pos.mpr (hν_pos w)))]
      have hnum : R * |k v w - kR v w| ≤ gradRow k v w := by
        by_cases hsmall : gradSize k v w ≤ R
        · simp only [kR, if_pos hsmall, sub_self, abs_zero, mul_zero]
          unfold gradRow gradSize
          have h1 : 0 ≤ 1 + ang v ^ 2 / ang w ^ 2 := by positivity
          have h2 : 0 ≤ 1 + ‖v‖ + ‖w‖ + |k v w| := by positivity
          positivity
        · have hlarge : R ≤ gradSize k v w := le_of_not_ge hsmall
          simp only [kR, if_neg hsmall, sub_zero]
          unfold gradRow
          have h1 : 1 ≤ 1 + ang v ^ 2 / ang w ^ 2 := le_add_of_nonneg_right (by positivity)
          have h2 : |k v w| ≤ (1 + ang v ^ 2 / ang w ^ 2) * |k v w| :=
            le_mul_of_one_le_left (abs_nonneg _) h1
          calc R * |k v w| ≤ gradSize k v w * |k v w| :=
                mul_le_mul_of_nonneg_right hlarge (abs_nonneg _)
            _ ≤ gradSize k v w * ((1 + ang v ^ 2 / ang w ^ 2) * |k v w|) :=
                mul_le_mul_of_nonneg_left h2 (hR.le.trans hlarge)
            _ = (1 + ang v ^ 2 / ang w ^ 2) * |k v w| * gradSize k v w := by ring
      have hnum' : |k v w - kR v w| ≤ gradRow k v w / R := (le_div_iff₀ hR).mpr (by linarith)
      have hgr_nn : 0 ≤ gradRow k v w := by
        unfold gradRow gradSize
        have h1 : 0 ≤ 1 + ang v ^ 2 / ang w ^ 2 := by positivity
        have h2 : 0 ≤ 1 + ‖v‖ + ‖w‖ + |k v w| := by positivity
        exact mul_nonneg (mul_nonneg h1 (abs_nonneg _)) h2
      calc |k v w - kR v w| / (Real.sqrt (nu M v) * Real.sqrt (nu M w))
          ≤ (gradRow k v w / R) / δ := div_le_div₀ (div_nonneg hgr_nn hR.le) hnum' hδ hden
        _ = (δ * R)⁻¹ * gradRow k v w := by field_simp
    have hEtail_v : Measurable (fun w => |Etail v w|) :=
      continuous_abs.measurable.comp (hEtail_meas.comp (measurable_const.prodMk measurable_id))
    have hint : Integrable (fun w => |Etail v w|) :=
      ((hrow v).1.const_mul (δ * R)⁻¹).mono' hEtail_v.aestronglyMeasurable
        (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt w)
    refine ⟨hint, ?_⟩
    calc (∫ w, |Etail v w|) ≤ ∫ w, (δ * R)⁻¹ * gradRow k v w :=
          integral_mono hint ((hrow v).1.const_mul (δ * R)⁻¹) hpt
      _ = (δ * R)⁻¹ * ∫ w, gradRow k v w := integral_const_mul _ _
      _ ≤ (δ * R)⁻¹ * A := mul_le_mul_of_nonneg_left (hrow v).2 (by positivity)
      _ = A / (δ * R) := by rw [div_eq_inv_mul]
  -- Finite-rank approximation of `KR` within `ε / 6` in `L²(Vec3 × Vec3)`
  obtain ⟨m, a, b, hab_mem, hdiff_int, hdiff_le⟩ :=
    grad_finite_rank_approx KR hKR_meas (R / δ) R (by positivity) hR hKR_bd (ε / 6) (by positivity)
  let am : Fin m → Vec3 → ℝ := fun i => (hab_mem i).1.aestronglyMeasurable.mk (a i)
  let bm : Fin m → Vec3 → ℝ := fun i => (hab_mem i).2.aestronglyMeasurable.mk (b i)
  have ham_meas : ∀ i, Measurable (am i) := fun i => (hab_mem i).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hbm_meas : ∀ i, Measurable (bm i) := fun i => (hab_mem i).2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ham_ae : ∀ i, a i =ᵐ[volume] am i := fun i => (hab_mem i).1.aestronglyMeasurable.ae_eq_mk
  have hbm_ae : ∀ i, b i =ᵐ[volume] bm i := fun i => (hab_mem i).2.aestronglyMeasurable.ae_eq_mk
  have ham_mem : ∀ i, MemLp (am i) 2 (volume : Measure Vec3) := fun i => (hab_mem i).1.ae_eq (ham_ae i)
  have hbm_mem : ∀ i, MemLp (bm i) 2 (volume : Measure Vec3) := fun i => (hab_mem i).2.ae_eq (hbm_ae i)
  let P : Vec3 → Vec3 → ℝ := fun v w => ∑ i : Fin m, am i v * bm i w
  have hP_meas : Measurable (Function.uncurry P) :=
    Finset.measurable_sum _ fun i _ => ((ham_meas i).comp measurable_fst).mul ((hbm_meas i).comp measurable_snd)
  have hP_ae : (fun z : Vec3 × Vec3 => ∑ i : Fin m, a i z.1 * b i z.2) =ᵐ[volume.prod volume]
      Function.uncurry P := by
    have h1 : ∀ i : Fin m, (fun z : Vec3 × Vec3 => a i z.1 * b i z.2) =ᵐ[volume.prod volume]
        (fun z : Vec3 × Vec3 => am i z.1 * bm i z.2) := fun i => by
      have ha1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Vec3))
        (ν := (volume : Measure Vec3))).ae (ham_ae i)
      have hb1 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Vec3))
        (ν := (volume : Measure Vec3))).ae (hbm_ae i)
      filter_upwards [ha1, hb1] with z hza hzb
      rw [hza, hzb]
    filter_upwards [ae_all_iff.mpr h1] with z hz
    exact Finset.sum_congr rfl fun i _ => hz i
  have hKR_P_sq_int : Integrable (fun z : Vec3 × Vec3 => (KR z.1 z.2 - P z.1 z.2) ^ 2)
      (volume.prod volume) :=
    hdiff_int.congr (hP_ae.mono fun z hz => by
      change (KR z.1 z.2 - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2 = (KR z.1 z.2 - P z.1 z.2) ^ 2
      have hz' : ∑ i : Fin m, a i z.1 * b i z.2 = P z.1 z.2 := hz
      rw [hz'])
  have hKR_P_sq_le : (∫ z : Vec3 × Vec3, (KR z.1 z.2 - P z.1 z.2) ^ 2 ∂(volume.prod volume)) ≤
      (ε / 6) ^ 2 := by
    have heq : (∫ z : Vec3 × Vec3, (KR z.1 z.2 - P z.1 z.2) ^ 2 ∂(volume.prod volume)) =
        ∫ z : Vec3 × Vec3, (KR z.1 z.2 - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2
          ∂(volume.prod volume) :=
      integral_congr_ae (hP_ae.symm.mono fun z hz => by
        change (KR z.1 z.2 - P z.1 z.2) ^ 2 = (KR z.1 z.2 - ∑ i : Fin m, a i z.1 * b i z.2) ^ 2
        have hz' : P z.1 z.2 = ∑ i : Fin m, a i z.1 * b i z.2 := hz
        rw [hz'])
    rw [heq]
    exact hdiff_le
  -- Combine bounds for any `u` (`un n` or `um`)
  have happrox : ∀ (f u : Vec3 → ℝ),
      Measurable u → Integrable (fun v => u v ^ 2) → (∫ v, u v ^ 2) ≤ 1 →
      (∀ v, Real.sqrt (nu M v) * (f v / Real.sqrt (M v)) = u v) →
      |gradPair M k f - ∑ i : Fin m, (∫ w, bm i w * u w) * (∫ v, am i v * u v)| ≤
        A / (δ * R) + ε / 6 := by
    intro f u hum hu2 hu2_le hfu
    have hgp : gradPair M k f = ∫ v, (∫ w, Ktilde v w * u w) * u v := by
      dsimp only [Ktilde]; rw [hKtilde_eq f]; simp_rw [hfu]
    obtain ⟨hE1_int, hE1_bd⟩ := hschur Etail (A / (δ * R)) hEtail_meas hEtail_symm hEtail_row u hum hu2 hu2_le
    obtain ⟨hE2_int, hE2_bd⟩ := hL2_pair (fun v w => KR v w - P v w) (ε / 6) (by positivity)
      (hKR_meas.sub hP_meas) hKR_P_sq_int hKR_P_sq_le u hum hu2 hu2_le
    have hterm_int : ∀ i : Fin m, Integrable (fun z : Vec3 × Vec3 =>
        (am i z.1 * u z.1) * (bm i z.2 * u z.2)) (volume.prod volume) := fun i => by
      have ha_int : Integrable (fun v => am i v * u v) :=
        (ham_mem i).integrable_mul ((memLp_two_iff_integrable_sq hum.aestronglyMeasurable).mpr hu2)
      have hb_int : Integrable (fun w => bm i w * u w) :=
        (hbm_mem i).integrable_mul ((memLp_two_iff_integrable_sq hum.aestronglyMeasurable).mpr hu2)
      exact ha_int.mul_prod hb_int
    have hsum_int : ∀ S : Finset (Fin m),
        Integrable (fun z : Vec3 × Vec3 => ∑ i ∈ S, (am i z.1 * u z.1) * (bm i z.2 * u z.2))
          (volume.prod volume) ∧
        (∫ z : Vec3 × Vec3, ∑ i ∈ S, (am i z.1 * u z.1) * (bm i z.2 * u z.2) ∂(volume.prod volume)) =
          ∑ i ∈ S, (∫ w, bm i w * u w) * (∫ v, am i v * u v) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a0 S ha0 ih =>
        have h1 : (fun z : Vec3 × Vec3 => ∑ i ∈ insert a0 S, (am i z.1 * u z.1) * (bm i z.2 * u z.2)) =
            fun z => (am a0 z.1 * u z.1) * (bm a0 z.2 * u z.2) +
              ∑ i ∈ S, (am i z.1 * u z.1) * (bm i z.2 * u z.2) := by
          funext z; exact Finset.sum_insert ha0
        rw [h1, Finset.sum_insert ha0]
        refine ⟨(hterm_int a0).add ih.1, ?_⟩
        rw [integral_add (hterm_int a0) ih.1, ih.2,
          integral_prod_mul (f := fun v => am a0 v * u v) (g := fun w => bm a0 w * u w), mul_comm]
    have hP_eq_sum : (fun z : Vec3 × Vec3 => P z.1 z.2 * u z.2 * u z.1) =
        fun z => ∑ i : Fin m, (am i z.1 * u z.1) * (bm i z.2 * u z.2) := by
      funext z; dsimp only [P]; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hP_prod_int : Integrable (fun z : Vec3 × Vec3 => P z.1 z.2 * u z.2 * u z.1)
        (volume.prod volume) := by
      rw [hP_eq_sum]; exact (hsum_int Finset.univ).1
    have hP_val : (∫ z : Vec3 × Vec3, P z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)) =
        ∑ i : Fin m, (∫ w, bm i w * u w) * (∫ v, am i v * u v) := by
      rw [hP_eq_sum]; exact (hsum_int Finset.univ).2
    have hKt_int : Integrable (fun z : Vec3 × Vec3 => Ktilde z.1 z.2 * u z.2 * u z.1)
        (volume.prod volume) := by
      have heq : (fun z : Vec3 × Vec3 => Ktilde z.1 z.2 * u z.2 * u z.1) =
          fun z => (Etail z.1 z.2 * u z.2 * u z.1 + (KR z.1 z.2 - P z.1 z.2) * u z.2 * u z.1) +
            P z.1 z.2 * u z.2 * u z.1 := by
        funext z; dsimp only [Etail]; ring
      rw [heq]; exact (hE1_int.add hE2_int).add hP_prod_int
    have hgp_prod : gradPair M k f =
        ∫ z : Vec3 × Vec3, Ktilde z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume) := by
      rw [hgp, integral_prod _ hKt_int]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      exact (integral_mul_const (u v) (fun w => Ktilde v w * u w)).symm
    have hsplit : gradPair M k f - ∑ i : Fin m, (∫ w, bm i w * u w) * (∫ v, am i v * u v) =
        (∫ z : Vec3 × Vec3, Etail z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)) +
        (∫ z : Vec3 × Vec3, (KR z.1 z.2 - P z.1 z.2) * u z.2 * u z.1 ∂(volume.prod volume)) := by
      rw [hgp_prod, ← hP_val]
      have hkt_split : (∫ z : Vec3 × Vec3, Ktilde z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)) =
          ((∫ z : Vec3 × Vec3, Etail z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)) +
           (∫ z : Vec3 × Vec3, (KR z.1 z.2 - P z.1 z.2) * u z.2 * u z.1 ∂(volume.prod volume))) +
          (∫ z : Vec3 × Vec3, P z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)) := by
        let f1 : Vec3 × Vec3 → ℝ := fun z => Etail z.1 z.2 * u z.2 * u z.1
        let f2 : Vec3 × Vec3 → ℝ := fun z => (KR z.1 z.2 - P z.1 z.2) * u z.2 * u z.1
        let f3 : Vec3 × Vec3 → ℝ := fun z => P z.1 z.2 * u z.2 * u z.1
        have heq : (fun z : Vec3 × Vec3 => Ktilde z.1 z.2 * u z.2 * u z.1) =
            fun z => (f1 z + f2 z) + f3 z := by
          funext z; dsimp only [f1, f2, f3, Etail]; ring
        have h12 : Integrable (fun z => f1 z + f2 z) (volume.prod volume) := hE1_int.add hE2_int
        rw [heq, integral_add h12 hP_prod_int, integral_add hE1_int hE2_int]
      linarith
    have hE1_prod : |∫ z : Vec3 × Vec3, Etail z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)| ≤
        A / (δ * R) := by
      have heq : (∫ z : Vec3 × Vec3, Etail z.1 z.2 * u z.2 * u z.1 ∂(volume.prod volume)) =
          ∫ v, (∫ w, Etail v w * u w) * u v := by
        rw [integral_prod _ hE1_int]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        exact integral_mul_const (u v) (fun w => Etail v w * u w)
      rw [heq]; exact hE1_bd
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hE1_prod hE2_bd)
  -- Weak convergence of the finite-rank sum
  have hP_lim : Tendsto
      (fun n => ∑ i : Fin m, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v))
      atTop (𝓝 (∑ i : Fin m, (∫ w, bm i w * um w) * (∫ v, am i v * um v))) := by
    have hstep : ∀ S : Finset (Fin m), Tendsto
        (fun n => ∑ i ∈ S, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v))
        atTop (𝓝 (∑ i ∈ S, (∫ w, bm i w * um w) * (∫ v, am i v * um v))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a0 S ha0 ih =>
        simp_rw [Finset.sum_insert ha0]
        have h1 : Tendsto (fun n => ∫ w, bm a0 w * un (φ n) w) atTop (𝓝 (∫ w, bm a0 w * um w)) := by
          simpa only [mul_comm (bm a0 _)] using hweak (bm a0) (hbm_mem a0)
        have h2 : Tendsto (fun n => ∫ v, am a0 v * un (φ n) v) atTop (𝓝 (∫ v, am a0 v * um v)) := by
          simpa only [mul_comm (am a0 _)] using hweak (am a0) (ham_mem a0)
        exact (h1.mul h2).add ih
    exact hstep Finset.univ
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hP_lim (ε / 3) (by positivity)
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := happrox (g (φ n)) (un (φ n)) (hun_meas (φ n))
    (hun_memLp (φ n)).integrable_sq (by
      have heq : (∫ v, un (φ n) v ^ 2) = gradEnergy M (g (φ n)) := by
        unfold gradEnergy; exact integral_congr_ae (Eventually.of_forall (hun_sq (φ n)))
      rw [heq]; exact hE (φ n)) (fun _ => rfl)
  have h2 := happrox h um hum_meas hum_memLp.integrable_sq
    (by
      have heq : (∫ v, um v ^ 2) = gradEnergy M h := by
        unfold gradEnergy; exact integral_congr_ae (Eventually.of_forall fun v => (hh_sq v).symm)
      rw [heq]; exact hh_E) hh_un
  have h3 : |(∑ i : Fin m, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v)) -
      (∑ i : Fin m, (∫ w, bm i w * um w) * (∫ v, am i v * um v))| < ε / 3 := by
    simpa only [Real.dist_eq] using hN0 n hn
  have htri : |gradPair M k (g (φ n)) - gradPair M k h| ≤
      |gradPair M k (g (φ n)) - ∑ i : Fin m, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v)| +
      |(∑ i : Fin m, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v)) -
        (∑ i : Fin m, (∫ w, bm i w * um w) * (∫ v, am i v * um v))| +
      |gradPair M k h - ∑ i : Fin m, (∫ w, bm i w * um w) * (∫ v, am i v * um v)| := by
    let x1 := gradPair M k (g (φ n)) - ∑ i : Fin m, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v)
    let x2 := (∑ i : Fin m, (∫ w, bm i w * un (φ n) w) * (∫ v, am i v * un (φ n) v)) -
        (∑ i : Fin m, (∫ w, bm i w * um w) * (∫ v, am i v * um v))
    let x3 := gradPair M k h - ∑ i : Fin m, (∫ w, bm i w * um w) * (∫ v, am i v * um v)
    have heq : gradPair M k (g (φ n)) - gradPair M k h = (x1 + x2) - x3 := by
      dsimp only [x1, x2, x3]; ring
    rw [heq]
    exact (abs_sub (x1 + x2) x3).trans (add_le_add (abs_add_le x1 x2) le_rfl)
  linarith

private lemma gradDefect_nonneg (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v)
    (z : (Vec3 × Vec3) × Sphere2) :
    0 ≤ gradDefect M g z := by
  unfold gradDefect
  dsimp only
  have hv := hM z.1.1
  have hw := hM z.1.2
  positivity

private lemma grad_collision_invariant
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v)
    (hi : Integrable (gradDefect M g) ((volume.prod volume).prod sphereProb))
    (hz : (∫ z, gradDefect M g z ∂((volume.prod volume).prod sphereProb)) = 0) :
    let r := fun v => g v / M v
    ∀ᵐ z : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
      r (vPost z.1.1 z.1.2 z.2.1) + r (wPost z.1.1 z.1.2 z.2.1) =
        r z.1.1 + r z.1.2 := by
  have hae := (integral_eq_zero_iff_of_nonneg
    (gradDefect_nonneg M g hM) hi).mp hz
  let r := fun v => g v / M v
  filter_upwards [hae] with z hzero
  rcases z with ⟨⟨v, w⟩, σ⟩
  change r (vPost v w σ.1) + r (wPost v w σ.1) = r v + r w
  by_cases hvw : v = w
  · subst w
    have hh : (1 / 2 : ℝ) • (v + v) = v := by
      rw [← two_smul ℝ v, smul_smul]
      norm_num
    simp only [vPost, wPost, hh, sub_self, norm_zero, zero_div,
      zero_smul, add_zero, sub_zero]
  · change ‖v - w‖ * M v * M w *
        (r (vPost v w σ.1) + r (wPost v w σ.1) - (r v + r w)) ^ 2 / 4 = 0
      at hzero
    by_contra hne
    have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact (ne_of_gt (div_pos
      (mul_pos (mul_pos (mul_pos hd (hM v)) (hM w)) hs)
      (by norm_num : (0 : ℝ) < 4))) hzero

private lemma grad_orthogonal_zero
    (hCIP : CIPChapter3)
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hg : GradAdmissible M g)
    (hi0 : Integrable g)
    (hi1 : Integrable (fun v => g v • v))
    (hi2 : Integrable (fun v => ‖v‖ ^ 2 * g v))
    (hinv :
      let r := fun v => g v / M v
      ∀ᵐ z : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
        r (vPost z.1.1 z.1.2 z.2.1) + r (wPost z.1.1 z.1.2 z.2.1) =
          r z.1.1 + r z.1.2) :
    gradEnergy M g = 0 := by
  obtain ⟨hgm, _, h0, h1, h2⟩ := hg
  obtain ⟨a, c, b, habc⟩ := hCIP.collision_invariant
    (fun v => g v / M v) (hgm.div hMm) hinv
  let L : Vec3 →L[ℝ] ℝ := innerSL ℝ b
  have hL : Integrable (fun v => L (g v • v)) := L.integrable_comp hi1
  have hia : Integrable (fun v => a * g v) := hi0.const_mul a
  have hic : Integrable (fun v => c * (‖v‖ ^ 2 * g v)) := hi2.const_mul c
  have heq : (fun v => g v ^ 2 / M v) =ᵐ[volume]
      (fun v => a * g v + L (g v • v) + c * (‖v‖ ^ 2 * g v)) := by
    filter_upwards [habc] with v hv
    change g v / M v = a + inner ℝ b v + c * ‖v‖ ^ 2 at hv
    change g v ^ 2 / M v =
      a * g v + L (g v • v) + c * (‖v‖ ^ 2 * g v)
    rw [pow_two, mul_div_assoc, hv, map_smul, smul_eq_mul]
    change g v * (a + inner ℝ b v + c * ‖v‖ ^ 2) =
      a * g v + g v * inner ℝ b v + c * (‖v‖ ^ 2 * g v)
    ring
  have hi : Integrable (fun v => g v ^ 2 / M v) :=
    ((hia.add hL).add hic).congr heq.symm
  have hiaL : Integrable (fun v => a * g v + L (g v • v)) := hia.add hL
  have hz : (∫ v, g v ^ 2 / M v) = 0 := by
    rw [integral_congr_ae heq, integral_add hiaL hic,
      integral_add hia hL, integral_const_mul, L.integral_comp_comm hi1,
      integral_const_mul, h0, h1, h2]
    simp
  have hnonneg (v : Vec3) : 0 ≤ g v ^ 2 / M v :=
    div_nonneg (sq_nonneg _) (hM v).le
  have hzero := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hz
  have he : (fun v => nu M v * g v ^ 2 / M v) =ᵐ[volume]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hzero] with v hv
    change g v ^ 2 / M v = 0 at hv
    change nu M v * g v ^ 2 / M v = 0
    rw [mul_div_assoc, hv, mul_zero]
  unfold gradEnergy
  rw [integral_congr_ae he, integral_zero]

private lemma grad_scale (M : Vec3 → ℝ) (k : Vec3 → Vec3 → ℝ)
    (g : Vec3 → ℝ) (hg : GradAdmissible M g) (r : ℝ) :
    GradAdmissible M (fun v => r * g v) ∧
      gradEnergy M (fun v => r * g v) = r ^ 2 * gradEnergy M g ∧
      gradPair M k (fun v => r * g v) = r ^ 2 * gradPair M k g := by
  obtain ⟨hm, hi, h0, h1, h2⟩ := hg
  have he (v : Vec3) :
      nu M v * (r * g v) ^ 2 / M v = r ^ 2 * (nu M v * g v ^ 2 / M v) := by
    ring
  have hv (v : Vec3) : (r * g v) • v = r • (g v • v) := by
    rw [smul_smul]
  have hw (v : Vec3) : ‖v‖ ^ 2 * (r * g v) = r * (‖v‖ ^ 2 * g v) := by
    ring
  refine ⟨⟨measurable_const.mul hm, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp_rw [he]
    exact hi.const_mul _
  · rw [integral_const_mul, h0, mul_zero]
  · simp_rw [hv]
    rw [integral_smul, h1, smul_zero]
  · simp_rw [hw]
    rw [integral_const_mul, h2, mul_zero]
  · unfold gradEnergy
    simp_rw [he]
    rw [integral_const_mul]
  · have hin (v w : Vec3) :
        k v w * (r * g w / Real.sqrt (M w)) =
          r * (k v w * (g w / Real.sqrt (M w))) := by ring
    have hout (v : Vec3) :
        (r * (∫ w : Vec3, k v w * (g w / Real.sqrt (M w)))) *
          (r * g v / Real.sqrt (M v)) =
        r ^ 2 * ((∫ w : Vec3, k v w * (g w / Real.sqrt (M w))) *
          (g v / Real.sqrt (M v))) := by ring
    unfold gradPair
    simp_rw [hin, integral_const_mul, hout]
    rw [integral_const_mul]

private lemma grad_gap
    (M : Vec3 → ℝ) (k : Vec3 → Vec3 → ℝ)
    (hform : ∀ g, GradAdmissible M g →
      gradPair M k g ≤ gradEnergy M g ∧
      (gradPair M k g = gradEnergy M g → gradEnergy M g = 0))
    (hcompact : ∀ g : ℕ → Vec3 → ℝ,
      (∀ n, GradAdmissible M (g n)) →
      (∀ n, gradEnergy M (g n) ≤ 1) →
      ∃ (h : Vec3 → ℝ) (φ : ℕ → ℕ),
        GradAdmissible M h ∧ gradEnergy M h ≤ 1 ∧ StrictMono φ ∧
        Tendsto (fun n => gradPair M k (g (φ n))) atTop (𝓝 (gradPair M k h))) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, GradAdmissible M g →
      c * gradEnergy M g ≤ gradEnergy M g - gradPair M k g := by
  by_contra hno
  let d : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < d n := by
    unfold d
    positivity
  have hd0 : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbad (n : ℕ) : ∃ g, GradAdmissible M g ∧
      gradEnergy M g = 1 ∧ 1 - d n < gradPair M k g := by
    have hnot : ¬ ∀ g, GradAdmissible M g →
        d n * gradEnergy M g ≤ gradEnergy M g - gradPair M k g :=
      fun h => hno ⟨d n, hd n, h⟩
    push_neg at hnot
    obtain ⟨g, hg, hlt⟩ := hnot
    have hpos : 0 < gradEnergy M g := by
      have hle := (hform g hg).1
      exact pos_of_mul_pos_right
        (lt_of_le_of_lt (sub_nonneg.mpr hle) hlt) (hd n).le
    let r := (Real.sqrt (gradEnergy M g))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 hpos)
    have hrE : r ^ 2 * gradEnergy M g = 1 := by
      unfold r
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    obtain ⟨hga, hge, hgp⟩ := grad_scale M k g hg r
    refine ⟨fun v => r * g v, hga, hge.trans hrE, ?_⟩
    rw [hgp]
    have hmul := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hr)
    calc
      1 - d n = r ^ 2 * gradEnergy M g - d n * (r ^ 2 * gradEnergy M g) := by
        rw [hrE, mul_one]
      _ < r ^ 2 * gradPair M k g := by linarith
  choose g hg hge hgp using hbad
  obtain ⟨h, φ, hh, hhe, hφ, hlim⟩ :=
    hcompact g hg (fun n => (hge n).le)
  have hdφ : Tendsto (fun n => d (φ n)) atTop (𝓝 0) :=
    hd0.comp hφ.tendsto_atTop
  have hlow : Tendsto (fun n => 1 - d (φ n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdφ
  have hpair : 1 ≤ gradPair M k h :=
    le_of_tendsto_of_tendsto hlow hlim
      (Eventually.of_forall (fun n => (hgp (φ n)).le))
  obtain ⟨hle, hzero⟩ := hform h hh
  have heq : gradPair M k h = gradEnergy M h := by linarith
  have hz := hzero heq
  linarith

theorem lem_grad
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3)
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    (∃ (k : Vec3 → Vec3 → ℝ) (Ck : ℝ), Measurable (Function.uncurry k) ∧ 0 < Ck ∧
      (∀ (g : Vec3 → ℝ), Measurable g → weightedSupENNVel 7 g < ⊤ →
        ∀ v, (M v) ^ (-(1 / 2 : ℝ)) * linOpK M (fun w => (M w) ^ (1 / 2 : ℝ) * g w) v =
          ∫ w : Vec3, k v w * g w) ∧
      (∀ v : Vec3, (∫ w : Vec3, (ang v ^ 2 / ang w ^ 2) * |k v w|) ≤ Ck) ∧
      (∀ N : ℕ, 0 < N → ∃ kN : Vec3 → Vec3 → ℝ,
        Measurable (Function.uncurry kN) ∧
        (∃ B R : ℝ, ∀ v w, |kN v w| ≤ B ∧ (R < ‖v‖ ∨ R < ‖w‖ → kN v w = 0)) ∧
        ∀ v : Vec3, (∫ w : Vec3, (ang v ^ 2 / ang w ^ 2) * |k v w - kN v w|) ≤ (N : ℝ)⁻¹)) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ g : Vec3 → ℝ, Measurable g →
        Integrable (fun v => nu M v * g v ^ 2 / M v) →
        (∫ v, g v) = 0 → (∫ v, g v • v) = 0 → (∫ v, ‖v‖ ^ 2 * g v) = 0 →
        c * (∫ v, nu M v * g v ^ 2 / M v) ≤ -(∫ v, linOpL M g v * g v / M v)) := by
  let M := maxwellian m0 u temp
  let k := gradKernel m0 temp u
  have hk : Measurable (Function.uncurry k) :=
    gradKernel_measurable m0 temp u
  have hrows : GradRows k := grad_row_estimate m0 temp u hm0 htemp
  have hM (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  constructor
  · obtain ⟨A, hA, hb, hcut⟩ := grad_cutoffs k hk hrows
    exact ⟨k, A, hk, hA, grad_representation hZ5 m0 temp u hm0 htemp, hb, hcut⟩
  · have hform : ∀ g, GradAdmissible M g →
        gradPair M k g ≤ gradEnergy M g ∧
        (gradPair M k g = gradEnergy M g → gradEnergy M g = 0) := by
      intro g hg
      obtain ⟨hi0, hi1, hi2, hiD, _, hD⟩ :=
        grad_form_identity hZ5 m0 temp u hm0 htemp g hg
      change gradEnergy M g - gradPair M k g =
        ∫ z, gradDefect M g z ∂((volume.prod volume).prod sphereProb) at hD
      constructor
      · apply sub_nonneg.mp
        rw [hD]
        exact integral_nonneg (gradDefect_nonneg M g hM)
      · intro heq
        have hz : (∫ z, gradDefect M g z ∂((volume.prod volume).prod sphereProb)) = 0 := by
          rw [← hD, heq, sub_self]
        exact grad_orthogonal_zero hCIP M g hM hMm hg hi0 hi1 hi2
          (grad_collision_invariant M g hM hiD hz)
    obtain ⟨c, hc, hgap⟩ := grad_gap M k hform
      (grad_compact_pair m0 temp u hm0 htemp k hk
        (gradKernel_symm m0 temp u) hrows)
    refine ⟨c, hc, ?_⟩
    intro g hgm hgi hg0 hg1 hg2
    have hg : GradAdmissible M g := ⟨hgm, hgi, hg0, hg1, hg2⟩
    obtain ⟨_, _, _, _, hL, _⟩ :=
      grad_form_identity hZ5 m0 temp u hm0 htemp g hg
    rw [hL]
    exact hgap g hg

private noncomputable def nearWeight (v : Vec3) : ℝ :=
  ((1 + ‖v‖ ^ 2) ^ 2)⁻¹

private lemma nearWeight_eq (v : Vec3) :
    nearWeight v = ang v ^ (-4 : ℝ) := by
  rw [Real.rpow_neg (ang_pos v).le,
    show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
  unfold nearWeight
  rw [← ang_sq]
  congr 1
  ring

set_option maxHeartbeats 800000 in
private lemma nearWeight_integrable : Integrable nearWeight := by
  let J : ℝ → ℝ := fun s => s ^ 2 / (1 + s ^ 2) ^ 2
  have hJc : Continuous J := by
    unfold J
    fun_prop (disch := intro x; positivity)
  have hJ0 (s : ℝ) : 0 ≤ J s := by unfold J; positivity
  have hJi : IntegrableOn J (Ioi (0 : ℝ)) volume := by
    have hsmall : IntegrableOn J (Ioc (0 : ℝ) 1) volume :=
      (hJc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hpow : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume := by
      first
      | exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
      | exact integrableOn_rpow_Ioi_of_lt (by norm_num) (by norm_num)
      | by_contra hn
        have he := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ))
          (by norm_num) (by norm_num)
        rw [integral_undef hn] at he
        norm_num at he
    have hlarge : IntegrableOn J (Ioi (1 : ℝ)) volume := by
      refine hpow.mono' hJc.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := zero_lt_one.trans hs
      rw [Real.norm_of_nonneg (hJ0 s), Real.rpow_neg hs0.le, Real.rpow_two]
      unfold J
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg s]
    apply (hsmall.union hlarge).mono_set
    intro s hs
    exact (le_total s 1).elim (fun h => Or.inl ⟨hs, h⟩)
      (fun h => by
        rcases h.eq_or_lt with he | hl
        · exact Or.inl ⟨hs, he.ge⟩
        · exact Or.inr hl)
  have hWm : Measurable nearWeight := by
    unfold nearWeight
    fun_prop
  have hW0 (v : Vec3) : 0 ≤ nearWeight v := by
    unfold nearWeight
    positivity
  let H : Vec3 → ℝ≥0∞ := fun v =>
    ENNReal.ofReal ‖v‖ * ENNReal.ofReal (nearWeight v)
  have hHm : Measurable H := by unfold H; fun_prop
  have he :
      (∫⁻ v : Vec3, ENNReal.ofReal (nearWeight v)) =
        ∫⁻ v : Vec3, H v / ENNReal.ofReal ‖(0 : Vec3) - v‖ := by
    apply lintegral_congr_ae
    filter_upwards [grad_ae_ne 0] with v hv
    have hp := norm_pos_iff.mpr hv
    unfold H
    rw [zero_sub, norm_neg, mul_comm, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  have hr (ω : Sphere2) :
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * H (0 + s • ω.1)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (J s) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    have hω : ‖ω.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
    unfold H nearWeight J
    rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hω, mul_one,
      ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hs.le]
    congr 1
    ring
  refine ⟨hWm.aestronglyMeasurable, ?_⟩
  change (∫⁻ v : Vec3, ‖nearWeight v‖ₑ) < ⊤
  have hen (v : Vec3) : ‖nearWeight v‖ₑ = ENNReal.ofReal (nearWeight v) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hW0 v)]
  simp_rw [hen]
  rw [he, lintegral_div_norm_eq_sphere_radial 0 H hHm]
  simp_rw [hr]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (grad_lintegral_ofReal_finite hJi)
    (lt_top_iff_ne_top.mpr sphereArea_univ_ne_top)

private lemma near_perturbation_weight {q r : ℝ} (hq : 6 < q) (hr : 0 ≤ r)
    (v : Vec3) (a : ℝ) (ha : ang v ^ q * |a| ≤ r) :
    |a| * ang v ^ 2 ≤ r * nearWeight v := by
  have hv := ang_pos v
  calc
    _ = (ang v ^ q * |a|) * ang v ^ (2 - q) := by
      rw [mul_right_comm, ← Real.rpow_add hv, add_sub_cancel, Real.rpow_two,
        mul_comm]
    _ ≤ r * ang v ^ (2 - q) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hv.le _)
    _ ≤ r * nearWeight v := by
      rw [nearWeight_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)) hr

private abbrev NearParams := ℝ × Vec3 × ℝ

private noncomputable def nearPref (p : NearParams) : ℝ :=
  p.1 * (2 * Real.pi * p.2.2) ^ (-(3 : ℝ) / 2)

private noncomputable def nearEnvelope (q : ℝ) (p : NearParams) : ℝ :=
  nearPref p * Real.exp (q * (1 + ‖p.2.1‖) + q ^ 2 * p.2.2 / 2)

private noncomputable def nearMax (p : NearParams) : Vec3 → ℝ :=
  maxwellian p.1 p.2.1 p.2.2

private lemma nearPref_pos {p : NearParams} (hm : 0 < p.1) (ht : 0 < p.2.2) :
    0 < nearPref p := by
  unfold nearPref
  positivity

private lemma near_envelope_bound
    {q : ℝ} (hq : 0 ≤ q) {p : NearParams}
    (hm : 0 < p.1) (ht : 0 < p.2.2) (v : Vec3) :
    ang v ^ q * nearMax p v ≤ nearEnvelope q p := by
  have ha := ang_pos v
  have hD := nearPref_pos hm ht
  have hav : ang v ≤ 1 + ‖p.2.1‖ + ‖v - p.2.1‖ := by
    have h1 : ang v ≤ 1 + ‖v‖ := by
      nlinarith [ang_sq v, norm_nonneg v]
    have h2 : ‖v‖ ≤ ‖v - p.2.1‖ + ‖p.2.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - p.2.1) p.2.1
    linarith
  change ang v ^ q * (nearPref p * Real.exp (-‖v - p.2.1‖ ^ 2 / (2 * p.2.2))) ≤ _
  rw [Real.rpow_def_of_pos ha, mul_left_comm, ← Real.exp_add]
  unfold nearEnvelope
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply Real.exp_le_exp.mpr
  have hlog := mul_le_mul_of_nonneg_right
    ((Real.log_le_self ha.le).trans hav) hq
  have hsq : 0 ≤ (‖v - p.2.1‖ - q * p.2.2) ^ 2 / (2 * p.2.2) := by
    positivity
  have he :
      (q * (1 + ‖p.2.1‖) + q ^ 2 * p.2.2 / 2) -
        ((1 + ‖p.2.1‖ + ‖v - p.2.1‖) * q +
          -‖v - p.2.1‖ ^ 2 / (2 * p.2.2)) =
      (‖v - p.2.1‖ - q * p.2.2) ^ 2 / (2 * p.2.2) := by
    field_simp
    <;> ring
  linarith

private noncomputable def nearTail (q : ℝ) (v : Vec3) : ℝ :=
  ang v ^ (-q)

private def NearVBound (q A : ℝ) (f : Vec3 → ℝ) : Prop :=
  Measurable f ∧ ∀ v, ang v ^ q * |f v| ≤ A

private lemma near_tail_pos (q : ℝ) (v : Vec3) :
    0 < nearTail q v :=
  Real.rpow_pos_of_pos (ang_pos v) _

private lemma near_tail_cancel (q : ℝ) (v : Vec3) :
    ang v ^ q * nearTail q v = 1 := by
  unfold nearTail
  rw [← Real.rpow_add (ang_pos v), add_neg_cancel, Real.rpow_zero]

private lemma near_tail_bound (q : ℝ) : NearVBound q 1 (nearTail q) := by
  constructor
  · unfold nearTail
    exact measurable_ang.pow_const _
  · intro v
    rw [abs_of_pos (near_tail_pos q v), near_tail_cancel]

private lemma near_unwrap {q A : ℝ} {f : Vec3 → ℝ}
    (hf : NearVBound q A f) (v : Vec3) :
    |f v| ≤ A * nearTail q v := by
  calc
    _ = (ang v ^ q * |f v|) * nearTail q v := by
      rw [mul_right_comm, near_tail_cancel, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hf.2 v) (near_tail_pos q v).le

private lemma near_tail_post {q : ℝ} (hq : 0 ≤ q)
    (v w : Vec3) (σ : Sphere2) :
    nearTail q (vPost v w σ.1) * nearTail q (wPost v w σ.1) ≤
      nearTail q w := by
  let x := vPost v w σ.1
  let y := wPost v w σ.1
  have he : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 :=
    norm_sq_vPost_add_wPost v w σ
  have hxy : ang w ≤ ang x * ang y := by
    apply (sq_le_sq₀ (ang_pos w).le
      (mul_nonneg (ang_pos x).le (ang_pos y).le)).mp
    rw [mul_pow, ang_sq, ang_sq, ang_sq]
    nlinarith [sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  change ang x ^ (-q) * ang y ^ (-q) ≤ ang w ^ (-q)
  rw [← Real.mul_rpow (ang_pos x).le (ang_pos y).le,
    Real.rpow_neg (mul_pos (ang_pos x) (ang_pos y)).le,
    Real.rpow_neg (ang_pos w).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos (ang_pos w) _)
    (Real.rpow_le_rpow (ang_pos w).le hxy hq)

private lemma near_frequency_domination {q A : ℝ} (hq : 6 < q)
    (hA : 0 ≤ A) {f : Vec3 → ℝ} (hf : NearVBound q A f)
    (v w : Vec3) :
    ‖‖v - w‖ * f w‖ ≤ (2 * ang v * A) * nearWeight w := by
  have hv := one_le_ang v
  have hw := one_le_ang w
  have hw2 : 1 ≤ ang w ^ 2 := one_le_pow₀ hw
  have hww : ang w ≤ ang w ^ 2 := by nlinarith
  have hdist : ‖v - w‖ ≤ 2 * ang v * ang w ^ 2 := by
    have h1 : ang v ≤ ang v * ang w ^ 2 :=
      le_mul_of_one_le_right (ang_pos v).le hw2
    have h2 : ang w ^ 2 ≤ ang v * ang w ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hv
    linarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]
  rw [norm_mul, norm_norm, Real.norm_eq_abs]
  calc
    _ ≤ 2 * ang v * ang w ^ 2 * |f w| :=
      mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
    _ = 2 * ang v * (|f w| * ang w ^ 2) := by ring
    _ ≤ 2 * ang v * (A * nearWeight w) :=
      mul_le_mul_of_nonneg_left
        (near_perturbation_weight hq hA w (f w) (hf.2 w))
        (mul_nonneg (by norm_num) (ang_pos v).le)
    _ = _ := by ring

private lemma near_frequency_integrable {q A : ℝ} (hq : 6 < q)
    (hA : 0 ≤ A) {f : Vec3 → ℝ} (hf : NearVBound q A f)
    (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * f w) := by
  have hm := hf.1
  apply (nearWeight_integrable.const_mul (2 * ang v * A)).mono'
    (show Measurable (fun w => ‖v - w‖ * f w) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (near_frequency_domination hq hA hf v)

private lemma near_frequency_bound {q A : ℝ} (hq : 6 < q)
    (hA : 0 ≤ A) {f : Vec3 → ℝ} (hf : NearVBound q A f)
    (v : Vec3) :
    |nu f v| ≤ (2 * ang v * A) * ∫ w, nearWeight w := by
  have hi := near_frequency_integrable hq hA hf v
  unfold nu
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm (nearWeight_integrable.const_mul _)
      (near_frequency_domination hq hA hf v))

private abbrev NearPair := Vec3 × Sphere2

private noncomputable abbrev nearPairMeasure : Measure NearPair :=
  volume.prod sphereProb

private noncomputable def nearKernel (c : ℝ) (v : Vec3)
    (f g : Vec3 → ℝ) (z : NearPair) : ℝ :=
  ‖v - z.1‖ *
    (f (vPost v z.1 z.2.1) * g (wPost v z.1 z.2.1) + c * (f v * g z.1))

set_option maxHeartbeats 1200000 in
private lemma near_kernel_integral
    {q A B : ℝ} (hq : 6 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : Vec3 → ℝ} (hf : NearVBound q A f) (hg : NearVBound q B g)
    (c : ℝ) (v : Vec3) :
    Integrable (nearKernel c v f g) nearPairMeasure ∧
      (∫ z, nearKernel c v f g z ∂nearPairMeasure) =
        Qplus f g v + c * (f v * nu g v) := by
  let G : NearPair → ℝ := fun z => ‖v - z.1‖ *
    (f (vPost v z.1 z.2.1) * g (wPost v z.1 z.2.1))
  let L : NearPair → ℝ := fun z => ‖v - z.1‖ * g z.1
  have hfm := hf.1
  have hgm := hg.1
  have hGm : Measurable G := by
    unfold G vPost wPost
    fun_prop
  have hWi := near_frequency_integrable hq zero_le_one (near_tail_bound q) v
  have hWpair : Integrable (fun z : NearPair => ‖v - z.1‖ * nearTail q z.1)
      nearPairMeasure := by
    have h1 : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb :=
      integrable_const _
    simpa only [mul_one] using hWi.mul_prod h1
  have hGi : Integrable G nearPairMeasure := by
    apply (hWpair.const_mul (A * B)).mono' hGm.aestronglyMeasurable
    filter_upwards with z
    change ‖G z‖ ≤ A * B * (‖v - z.1‖ * nearTail q z.1)
    let x := vPost v z.1 z.2.1
    let y := wPost v z.1 z.2.1
    have hxy : |f x| * |g y| ≤ A * B * nearTail q z.1 := by
      calc
        _ ≤ (A * nearTail q x) * (B * nearTail q y) :=
          mul_le_mul (near_unwrap hf x) (near_unwrap hg y) (abs_nonneg _)
            (mul_nonneg hA (near_tail_pos q x).le)
        _ = A * B * (nearTail q x * nearTail q y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (near_tail_post (by linarith : 0 ≤ q) v z.1 z.2) (mul_nonneg hA hB)
    change ‖‖v - z.1‖ * (f x * g y)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul]
    calc
      _ ≤ ‖v - z.1‖ * (A * B * nearTail q z.1) :=
        mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
      _ = _ := by ring
  have hLi : Integrable L nearPairMeasure := by
    have h1 : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb :=
      integrable_const _
    simpa only [L, mul_one] using
      (near_frequency_integrable hq hB hg v).mul_prod h1
  have hG : (∫ z, G z ∂nearPairMeasure) = Qplus f g v := by
    rw [integral_prod _ hGi]
    rfl
  have hL : (∫ z, L z ∂nearPairMeasure) = nu g v := by
    rw [integral_prod _ hLi]
    simp [L, nu]
  have he : nearKernel c v f g = fun z => G z + c * (f v * L z) := by
    funext z
    unfold nearKernel G L
    ring
  have hc : Integrable (fun z => c * (f v * L z)) nearPairMeasure :=
    (hLi.const_mul (f v)).const_mul c
  rw [he]
  exact ⟨hGi.add hc, by
    rw [integral_add hGi hc, integral_const_mul, integral_const_mul, hG, hL]⟩

private lemma near_tail_coefficient
    (hZ4 : ZhuGainLossZ4) {q : ℝ} (hq : 6 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
      ang v ^ q * (Qplus (nearTail q) (nearTail q) v +
        nearTail q v * nu (nearTail q) v) ≤ C * ang v := by
  let W := nearTail q
  let J := ∫ w, nearWeight w
  have hJ : 0 ≤ J := integral_nonneg fun w => by
    unfold nearWeight
    positivity
  obtain ⟨K, hK, hgain⟩ := Qplus_tail_bound_of_Z4 hZ4 hq zero_le_one
  have hW : NearVBound q 1 W := near_tail_bound q
  have hsup : weightedSupENNVel q W ≤ ENNReal.ofReal 1 := by
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards with w
    exact ENNReal.ofReal_le_ofReal (hW.2 w)
  refine ⟨K + 2 * J + 1, by positivity, fun v => ?_⟩
  have hG := (hgain W hW.1 (fun w => (near_tail_pos q w).le) hsup v).2
  have hν : nu W v ≤ 2 * ang v * J := by
    have h := (le_abs_self (nu W v)).trans
      (near_frequency_bound hq zero_le_one hW v)
    simpa only [mul_one, J] using h
  have hv := ang_pos v
  have hG' : ang v ^ q * Qplus W W v ≤ K * ang v := by
    calc
      _ ≤ ang v ^ q * (K * ang v ^ (1 - q)) :=
        mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hv.le _)
      _ = K * ang v := by
        rw [mul_left_comm, ← Real.rpow_add hv,
          show q + (1 - q) = 1 by ring, Real.rpow_one]
  change ang v ^ q * (Qplus W W v + W v * nu W v) ≤ _
  have hc : ang v ^ q * W v = 1 := near_tail_cancel q v
  rw [mul_add, ← mul_assoc, hc, one_mul]
  linarith

private lemma near_Qplus_symm (g h : Vec3 → ℝ) (v : Vec3) :
    Qplus h g v = Qplus g h v := by
  unfold Qplus
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  let negR : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.neg ℝ
  have hmp_area := sphereArea_isometry_invariant negR
  let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
  have hfNeg_meas : Measurable fNeg :=
    (continuous_neg.comp continuous_subtypeVal).measurable.subtype_mk
  have hfNeg_emb : MeasurableEmbedding fNeg :=
    (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
  have hmp_prob : MeasurePreserving fNeg sphereProb sphereProb := by
    refine ⟨hfNeg_meas, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1
      exact hmp_area.map_eq
    · exact hfNeg_meas.aemeasurable
  dsimp only
  rw [← hmp_prob.integral_comp hfNeg_emb]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have hv' : vPost v w (fNeg σ).1 = wPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  have hw' : wPost v w (fNeg σ).1 = vPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  dsimp only
  rw [hv', hw', mul_comm (h (wPost v w σ.1))]

set_option maxHeartbeats 1200000 in
private lemma near_nu_M_ang_lower
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ c : ℝ, 0 < c ∧ ∀ v : Vec3, c * ang v ≤ nu M v := by
  intro M
  have hMc : Continuous M := by unfold M maxwellian; fun_prop
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  let K := nearEnvelope 7 (m0, u, temp)
  have hK : 0 ≤ K :=
    (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
  have hM7 : NearVBound 7 K M := by
    refine ⟨hMc.measurable, fun v => ?_⟩
    rw [abs_of_pos (hMp v)]
    exact near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
  have hν_int (v : Vec3) : Integrable (fun w => ‖v - w‖ * M w) :=
    near_frequency_integrable (by norm_num : (6 : ℝ) < 7) hK hM7 v
  obtain ⟨δ, hδ, hlow⟩ := grad_nu_lower M hMp hMc hν_int
  have hM_int : Integrable M := by
    refine (nearWeight_integrable.const_mul K).mono' hMc.measurable.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (hMp w).le]
    have h1 := near_perturbation_weight (by norm_num : (6 : ℝ) < 7) hK w (M w) (by
      rw [abs_of_pos (hMp w)]; exact (abs_of_pos (hMp w)).symm ▸ hM7.2 w)
    have h2 : 1 ≤ ang w ^ 2 := one_le_pow₀ (one_le_ang w)
    have h3 : M w ≤ |M w| * ang w ^ 2 := by
      rw [abs_of_pos (hMp w)]; exact le_mul_of_one_le_right (hMp w).le h2
    exact h3.trans h1
  have hM1_int : Integrable (fun w => ‖w‖ * M w) := by
    simpa only [zero_sub, norm_neg] using hν_int 0
  have hmass : (∫ w, M w) = m0 := integral_maxwellian htemp u
  let C1 := ∫ w, ‖w‖ * M w
  have hC1 : 0 ≤ C1 := integral_nonneg fun w => mul_nonneg (norm_nonneg w) (hMp w).le
  let R0 := 2 * (C1 + m0) / m0
  have hR0 : 0 < R0 := by unfold R0; positivity
  let c := min (m0 / 4) (δ / (1 + R0))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun v => ?_⟩
  have hang_le : ang v ≤ 1 + ‖v‖ := by
    nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  by_cases hv : ‖v‖ ≤ R0
  · have h1 : c ≤ δ / (1 + R0) := min_le_right _ _
    have h2 : ang v ≤ 1 + R0 := by linarith
    calc
      c * ang v ≤ (δ / (1 + R0)) * (1 + R0) :=
        mul_le_mul h1 h2 (ang_pos v).le (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
      _ ≤ nu M v := hlow v
  · push Not at hv
    have hlin : m0 * ‖v‖ - C1 ≤ nu M v := by
      have hpt (w : Vec3) : ‖v‖ * M w - ‖w‖ * M w ≤ ‖v - w‖ * M w := by
        have htri : ‖v‖ - ‖w‖ ≤ ‖v - w‖ := by
          have := norm_add_le (v - w) w
          rw [sub_add_cancel] at this
          linarith
        calc
          ‖v‖ * M w - ‖w‖ * M w = (‖v‖ - ‖w‖) * M w := by ring
          _ ≤ ‖v - w‖ * M w := mul_le_mul_of_nonneg_right htri (hMp w).le
      have hint := integral_mono ((hM_int.const_mul ‖v‖).sub hM1_int) (hν_int v) hpt
      change (∫ w : Vec3, ‖v‖ * M w - ‖w‖ * M w) ≤ nu M v at hint
      rw [integral_sub (hM_int.const_mul ‖v‖) hM1_int, integral_const_mul, hmass] at hint
      linarith
    have h1 : c ≤ m0 / 4 := min_le_left _ _
    have h2 : R0 * m0 = 2 * (C1 + m0) := div_mul_cancel₀ _ hm0.ne'
    have h3 : 2 * (C1 + m0) < ‖v‖ * m0 := by
      rw [← h2]; exact mul_lt_mul_of_pos_right hv hm0
    have h4 : (m0 / 4) * ang v ≤ m0 * ‖v‖ - C1 := by
      have h5 : (m0 / 4) * ang v ≤ (m0 / 4) * (1 + ‖v‖) :=
        mul_le_mul_of_nonneg_left hang_le (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (ang_pos v).le).trans (h4.trans hlin)

end BoltzmannRelaxation
