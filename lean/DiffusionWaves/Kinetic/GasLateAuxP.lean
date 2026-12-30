-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxI

public import DiffusionWaves.Kinetic.GasLateAuxF

public import DiffusionWaves.Kinetic.GasLateAuxM

import Mathlib.Tactic

@[expose] public section

/-!
# The late times of the smooth part

At a good time in `[t/4, t/2]` the energy is of the order `1/t`. This bounds the smooth part and its first derivatives at the time `t`.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

/-! ### The mean of the dissipation -/

lemma del_nn (g : ℝ → ℝ → Vec3 → ℝ) (t : ℝ) :
    0 ≤ Del g t := by
  unfold Del psq
  apply integral_nonneg
  intro z
  apply mul_nonneg _ (sq_nonneg _)
  rw [pow_one]
  unfold nuM nu
  apply integral_nonneg
  intro w
  unfold stdGas maxwellian
  positivity

lemma exp_ker {c u v : ℝ} (hc : 0 < c) (huv : u ≤ v) :
    (∫ s in u..v, Real.exp (-(c * (s - u)))) ≤ 1 / c := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun x => Real.exp (-(c * (x - u))) / (-c))
      (Real.exp (-(c * (s - u)))) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => -(c * (x - u))) (-c) s := by
      simpa only [neg_mul, mul_one] using!
        ((hasDerivAt_id' s).sub_const u).const_mul (-c)
    convert hlin.exp.div_const (-c) using 1 <;> field_simp <;> ring
  have hi : IntervalIntegrable (fun s => Real.exp (-(c * (s - u))))
      volume u v := (by fun_prop : Continuous
        (fun s : ℝ => Real.exp (-(c * (s - u))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, div_neg]
  have h := div_nonneg (Real.exp_pos (-(c * (v - u)))).le hc.le
  linarith

lemma conv_bd {c a t : ℝ} (hc : 0 < c) (hat : a ≤ t)
    {D : ℝ → ℝ} (hn : ∀ r, 0 ≤ D r)
    (hi : IntervalIntegrable D volume a t) :
    IntervalIntegrable (fun s => ∫ r in a..s,
      Real.exp (-(c * (s - r))) * D r) volume a t ∧
    (∫ s in a..t, ∫ r in a..s, Real.exp (-(c * (s - r))) * D r) ≤
      (1 / c) * ∫ r in a..t, D r := by
  let μ := volume.restrict (Ioc a t)
  haveI : IsFiniteMeasure μ := by
    unfold μ
    infer_instance
  have hD : Integrable D μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hi
  let K : ℝ × ℝ → ℝ := fun q =>
    if q.2 ≤ q.1 then Real.exp (-(c * (q.1 - q.2))) * D q.2 else 0
  have hbase : Integrable (fun q : ℝ × ℝ => D q.2) (μ.prod μ) := by
    simpa only [one_mul] using
      ((integrable_const (μ := μ) (1 : ℝ)).mul_prod hD)
  have hK : Integrable K (μ.prod μ) := by
    have he : Continuous (fun q : ℝ × ℝ =>
        Real.exp (-(c * (q.1 - q.2)))) := by fun_prop
    have hs : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hm : AEStronglyMeasurable K (μ.prod μ) := by
      exact (he.aestronglyMeasurable.mul hbase.aestronglyMeasurable).indicator hs
    apply hbase.mono' hm
    filter_upwards with q
    unfold K
    split_ifs with hq
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (hn _))]
      have hle : Real.exp (-(c * (q.1 - q.2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hc.le (sub_nonneg.mpr hq)))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (hn q.2)
    · simpa using hn q.2
  have hrow : ∀ s ∈ Ioc a t, (∫ r, K (s, r) ∂μ) =
      ∫ r in a..s, Real.exp (-(c * (s - r))) * D r := by
    intro s hs
    change (∫ r in Ioc a t, (Iic s).indicator
      (fun r => Real.exp (-(c * (s - r))) * D r) r) = _
    rw [setIntegral_indicator measurableSet_Iic,
      intervalIntegral.integral_of_le hs.1.le]
    have he : Ioc a t ∩ Iic s = Ioc a s := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [he]
  have hcol : ∀ r ∈ Ioc a t, (∫ s, K (s, r) ∂μ) ≤ (1 / c) * D r := by
    intro r hr
    change (∫ s in Ioc a t, (Ici r).indicator
      (fun s => Real.exp (-(c * (s - r))) * D r) s) ≤ _
    rw [setIntegral_indicator measurableSet_Ici]
    have he : Ioc a t ∩ Ici r = Icc r t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [he, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (exp_ker hc hr.2) (hn r)
  have hi₁ : Integrable (fun s => ∫ r, K (s, r) ∂μ) μ := by
    first
    | exact hK.integral_prod_left
    | exact hK.integral_prod_right
  have hi₂ : Integrable (fun r => ∫ s, K (s, r) ∂μ) μ := by
    first
    | exact hK.integral_prod_right
    | exact hK.integral_prod_left
  have hae : (fun s => ∫ r, K (s, r) ∂μ) =ᵐ[μ]
      (fun s => ∫ r in a..s, Real.exp (-(c * (s - r))) * D r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hrow s hs
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr
    (hi₁.congr hae), ?_⟩
  rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
  calc
    _ = ∫ s, ∫ r, K (s, r) ∂μ ∂μ := (integral_congr_ae hae).symm
    _ = ∫ r, ∫ s, K (s, r) ∂μ ∂μ := by
      exact integral_integral_swap (f := fun s r => K (s, r)) hK
    _ ≤ ∫ r, (1 / c) * D r ∂μ := by
      apply integral_mono_ae hi₂ (hD.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hcol r hr
    _ = _ := integral_const_mul _ _

/-- The integral of the mean over all times. -/
lemma mbar_int {c CE a T : ℝ} (hc : 0 < c) (haT : a ≤ T) {g : ℝ → ℝ → Vec3 → ℝ} (hi : IntervalIntegrable (Del g) volume a T)
    (hle : ∫ r in a..T, Del g r ≤ CE) : IntervalIntegrable (mBar c a g) volume a T ∧ ∫ r in a..T, mBar c a g r ≤ (1 + CE) / c := by
  have he : Continuous (fun s : ℝ => Real.exp (-(c * (s - a)))) := by fun_prop
  obtain ⟨h1, h2⟩ := conv_bd hc haT (del_nn g) hi
  refine ⟨(he.intervalIntegrable a T).add h1, ?_⟩
  unfold mBar
  rw [intervalIntegral.integral_add (he.intervalIntegrable a T) h1]
  have h3 := exp_ker hc haT
  have h4 : 1 / c * (∫ r in a..T, Del g r) ≤ 1 / c * CE := mul_le_mul_of_nonneg_left hle (by positivity)
  calc _ ≤ 1 / c + 1 / c * CE := add_le_add h3 (h2.trans h4)
    _ = _ := by ring

lemma mbar_nn {c a t : ℝ} (hat : a ≤ t) (g : ℝ → ℝ → Vec3 → ℝ) : 0 ≤ mBar c a g t :=
  add_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hat fun r _ => mul_nonneg (Real.exp_pos _).le (del_nn g r))

/-- The mean does not change much in a unit of time. -/
lemma mbar_back {c a r t : ℝ} (hc : 0 < c) (har : a ≤ r) (hrt : r ≤ t) (h1 : t - 1 ≤ r) {g : ℝ → ℝ → Vec3 → ℝ}
    (hi : IntervalIntegrable (Del g) volume a t) : mBar c a g r ≤ Real.exp c * mBar c a g t := by
  have hat := har.trans hrt
  have ei : ∀ u, IntervalIntegrable (fun q => Real.exp (-(c * (u - q))) * Del g q) volume a t := fun u =>
    hi.continuousOn_mul (by fun_prop : Continuous fun q : ℝ => Real.exp (-(c * (u - q)))).continuousOn
  have e1 : ∀ q, Real.exp (-(c * (r - q))) = Real.exp (c * (t - r)) * Real.exp (-(c * (t - q))) := fun q => by rw [← Real.exp_add]; congr 1; ring
  have h2 : mBar c a g r = Real.exp (c * (t - r)) * (Real.exp (-(c * (t - a))) + ∫ q in a..r, Real.exp (-(c * (t - q))) * Del g q) := by
    unfold mBar
    rw [mul_add, ← e1 a, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun q _ => ?_
    beta_reduce
    rw [e1 q]; ring
  have h3 : ∫ q in a..r, Real.exp (-(c * (t - q))) * Del g q ≤ ∫ q in a..t, Real.exp (-(c * (t - q))) * Del g q :=
    intervalIntegral.integral_mono_interval le_rfl har hrt (Eventually.of_forall fun q => mul_nonneg (Real.exp_pos _).le (del_nn g q)) (ei t)
  have h4 : Real.exp (c * (t - r)) ≤ Real.exp c := Real.exp_le_exp.mpr (by nlinarith)
  rw [h2]
  refine mul_le_mul h4 (add_le_add le_rfl h3) ?_ (Real.exp_pos _).le
  exact add_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg har fun q _ => mul_nonneg (Real.exp_pos _).le (del_nn g q))

/-! ### Powers of the time -/

lemma q14 {t : ℝ} (ht : 0 < t) : t ^ (-(1 / 4) : ℝ) = (t⁻¹) ^ (1 / 4 : ℝ) := by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]

lemma q4 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma q2 {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

lemma inv_half {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ≤ t ^ (-(1 / 2) : ℝ) := by
  rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

lemma inv_quarter {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ≤ t ^ (-(1 / 4) : ℝ) := by
  rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

/-- A quarter of the time changes the power by a factor of two at most. -/
lemma quarter_two {r t : ℝ} (ht : 0 < t) (h : t / 4 ≤ r) : r ^ (-(1 / 4) : ℝ) ≤ 2 * t ^ (-(1 / 4) : ℝ) := by
  have h1 : r ^ (-(1 / 4) : ℝ) ≤ (t / 4) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
  refine h1.trans ?_
  rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
  rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- The square of the norm at a point, from a bound with a weight. -/
lemma vsq_dc {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) : vsq 1 h ≤ SplitAux.nu1 * (∫ v : Vec3, (ang v ^ 4)⁻¹) * A ^ 2 := by
  have hI := int_ang_inv (k := 4) le_rfl
  have h1 := SplitAux.nu1_pos
  unfold vsq
  have e : SplitAux.nu1 * (∫ v : Vec3, (ang v ^ 4)⁻¹) * A ^ 2 = ∫ v : Vec3, SplitAux.nu1 * A ^ 2 * (ang v ^ 4)⁻¹ := by
    rw [integral_const_mul]; ring
  rw [e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => by have := SplitAux.nuM_pos v; positivity) (hI.const_mul _)
    (Eventually.of_forall fun v => ?_)
  beta_reduce
  have h2 := SplitAux.nuM_le v
  have h0 := ang_pos v
  have h3 := one_le_ang v
  have h4 : h v ^ 2 ≤ (A * (ang v ^ 4)⁻¹) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.bd v) 2
  rw [pow_one]
  calc nuM v * h v ^ 2 ≤ (SplitAux.nu1 * ang v) * (A * (ang v ^ 4)⁻¹) ^ 2 := mul_le_mul h2 h4 (sq_nonneg _) (by positivity)
    _ = SplitAux.nu1 * A ^ 2 * (ang v ^ 4)⁻¹ * (ang v ^ 3)⁻¹ := by field_simp
    _ ≤ SplitAux.nu1 * A ^ 2 * (ang v ^ 4)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ h3)) (by positivity)
    _ = _ := mul_one _

/-! ### The integrals of `GG` -/

section Int

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

/-- The bound of `GG` at the time `t`. -/
noncomputable def UU (p a T C : ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (ω t : ℝ) : ℝ≥0∞ :=
  (∫⁻ r in Icc (t - 1) t, EN a T g s r) + ENNReal.ofReal (t ^ 4) * (ENNReal.ofReal (C + 1) * ∫⁻ r in Icc (t - 1) t, roughSq p d₁ r) +
    ENNReal.ofReal ω * ENNReal.ofReal C

lemma gg_le (hS : Split p γ C ε a b f d₁ g s) (hC : 0 ≤ C) {T : ℝ} (hT : T ∈ Ico a b) {t : ℝ} (ht : t ∈ Icc (a + 1) T) (ω : ℝ) :
    (∫⁻ x, GG p a T d₁ g s ω t x) ≤ UU p a T C d₁ g s ω t ∧ ∀ x, GG p a T d₁ g s ω t x ≤ UU p a T C d₁ g s ω t := by
  have mT : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q)) := jm_nn (Tc_jm hS hT) 0
  have mG : Measurable (Function.uncurry (pG a T g 1)) := jm_nn (Dg_jm hS hT 1) 1
  have m2 : Measurable (Function.uncurry fun r q => nn 0 (Dg a T g 2 r q)) := jm_nn (Dg_jm hS hT 2) 0
  have mS : Measurable (Function.uncurry (pS a T s)) := jm_nn (Ds_jm hS hT) 0
  have mR := pR_jm hS.meas_d₁ p a T
  have m0 : Measurable (Function.uncurry fun r q => nn 0 (Dg a T g 0 r q)) := jm_nn (Dg_jm hS hT 0) 0
  set c4 := ENNReal.ofReal (t ^ 4) with hc4
  set cω := ENNReal.ofReal ω with hcω
  have t4 : c4 ≠ ⊤ := ENNReal.ofReal_ne_top
  have tω : cω ≠ ⊤ := ENNReal.ofReal_ne_top
  set P : ℝ → ℝ → ℝ≥0∞ := fun r q => nn 0 (Tc a T g s r q) + pG a T g 1 r q + nn 0 (Dg a T g 2 r q) + c4 * (pS a T s r q + pR p a T d₁ r q) +
    cω * nn 0 (Dg a T g 0 r q) with hP
  have a1 : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q) + pG a T g 1 r q) := mT.add mG
  have a2 : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q) + pG a T g 1 r q + nn 0 (Dg a T g 2 r q)) := a1.add m2
  have a3 : Measurable (Function.uncurry fun r q => c4 * (pS a T s r q + pR p a T d₁ r q)) := (mS.add mR).const_mul c4
  have a4 : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q) + pG a T g 1 r q + nn 0 (Dg a T g 2 r q) +
    c4 * (pS a T s r q + pR p a T d₁ r q)) := a2.add a3
  have mP : Measurable (Function.uncurry P) := a4.add (m0.const_mul cω)
  have eG : ∀ x, GG p a T d₁ g s ω t x = bx P t x := fun x => by
    rw [hP, bx_add a4, bx_add a2, bx_add a1, bx_add mT, bx_const_mul t4, bx_const_mul tω, bx_add mS]
    rfl
  have sl : ∀ {Q : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry Q) → ∀ r, Measurable (Q r) := fun h r => h.comp measurable_prodMk_left
  have il : ∀ {Q : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry Q) → Measurable fun r => ∫⁻ x, Q r x := fun h => h.lintegral_prod_right'
  have mE : Measurable (EN a T g s) := ((il mT).add (il mG)).add (il m2)
  have key : (∫⁻ r in Icc (t - 1) t, ∫⁻ x, P r x) ≤ UU p a T C d₁ g s ω t := by
    have h1 : ∀ r ∈ Icc (t - 1) t, (∫⁻ x, P r x) ≤ EN a T g s r + (c4 * ENNReal.ofReal (C + 1)) * roughSq p d₁ r + cω * ENNReal.ofReal C := by
      intro r hr
      have hrT : r ∈ Icc a T := ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩
      have e : (∫⁻ x, P r x) = EN a T g s r + c4 * ((∫⁻ x, pS a T s r x) + ∫⁻ x, pR p a T d₁ r x) + cω * ∫⁻ x, nn 0 (Dg a T g 0 r x) := by
        have b1 : (∫⁻ x, P r x) = (∫⁻ x, (nn 0 (Tc a T g s r x) + pG a T g 1 r x + nn 0 (Dg a T g 2 r x) + c4 * (pS a T s r x + pR p a T d₁ r x))) +
            ∫⁻ x, cω * nn 0 (Dg a T g 0 r x) := lintegral_add_left (sl a4 r) _
        have b2 : (∫⁻ x, (nn 0 (Tc a T g s r x) + pG a T g 1 r x + nn 0 (Dg a T g 2 r x) + c4 * (pS a T s r x + pR p a T d₁ r x))) =
            (∫⁻ x, (nn 0 (Tc a T g s r x) + pG a T g 1 r x + nn 0 (Dg a T g 2 r x))) + ∫⁻ x, c4 * (pS a T s r x + pR p a T d₁ r x) :=
          lintegral_add_left (sl a2 r) _
        have b3 : (∫⁻ x, (pS a T s r x + pR p a T d₁ r x)) = (∫⁻ x, pS a T s r x) + ∫⁻ x, pR p a T d₁ r x := lintegral_add_left (sl mS r) _
        rw [b1, b2, li3 (sl mT r) (sl mG r), lintegral_const_mul' _ _ t4, lintegral_const_mul' _ _ tω, b3]
        rfl
      rw [e, nn_psq hS hT hrT 0]
      refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hS.g_sq r ⟨hrT.1, hrT.2.trans_lt hT.2⟩)) _)
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      calc _ ≤ ENNReal.ofReal C * roughSq p d₁ r + roughSq p d₁ r := add_le_add (pS_rough hS hT hrT) (pR_rough hS T r)
        _ = _ := by rw [ENNReal.ofReal_add hC zero_le_one, ENNReal.ofReal_one]; ring
    refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_add_left mE, lintegral_const_mul' _ _ (ENNReal.mul_ne_top t4 ENNReal.ofReal_ne_top)]
    unfold UU
    refine add_le_add (add_le_add le_rfl (le_of_eq (mul_assoc _ _ _))) (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Icc]
    simp [hcω]
  constructor
  · simp only [eG]
    rw [bx_int mP]; exact key
  · intro x
    rw [eG]
    refine le_trans ?_ key
    unfold bx
    exact lintegral_mono fun r => setLIntegral_le_lintegral _ _

end Int

end DiffusionWaves.FB.GL
