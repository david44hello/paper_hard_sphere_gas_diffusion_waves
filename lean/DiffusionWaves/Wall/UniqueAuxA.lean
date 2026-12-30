-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import BoltzmannRelaxation.Proofs.PartG

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # Estimates for the difference of two gases in the norm with the weight `(1 + (x / r)²)⁻¹ ⟨v⟩²` -/

namespace DiffusionWaves.WallUniq

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The weight `(1 + (x / r)²)⁻¹` -/

/-- The weight in the variable `x`. -/
noncomputable def uW (r x : ℝ) : ℝ := (1 + (x / r) ^ 2)⁻¹

/-- The derivative of the weight. -/
noncomputable def uW' (r x : ℝ) : ℝ := -(2 * x / r ^ 2) * uW r x ^ 2

lemma uW_pos (r x : ℝ) : 0 < uW r x := by unfold uW; positivity

lemma uW_hasDerivAt (r x : ℝ) : HasDerivAt (uW r) (uW' r x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + (x / r) ^ 2) (2 * x / r ^ 2) x := by
    have h2 := (((hasDerivAt_id x).div_const r).pow 2).const_add 1
    refine h2.congr_deriv ?_
    simp only [id]; ring
  have h0 : (1 + (x / r) ^ 2) ≠ 0 := by positivity
  refine (h1.inv h0).congr_deriv ?_
  unfold uW' uW
  rw [inv_pow]; ring

lemma uW'_le {r : ℝ} (hr : 0 < r) (x : ℝ) : |uW' r x| ≤ uW r x / r := by
  have hp := uW_pos r x
  have h1 : 2 * |x / r| * uW r x ≤ 1 := by
    unfold uW
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [sq_nonneg (|x / r| - 1), sq_abs (x / r)]
  have h2 : |uW' r x| = (2 * |x / r| * uW r x) * (uW r x / r) := by
    unfold uW'
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (uW r x)), abs_div, abs_div, abs_mul, abs_of_pos hr,
      abs_of_pos (by positivity : (0 : ℝ) < r ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp
  rw [h2]
  exact mul_le_of_le_one_left (by positivity) h1

lemma uW_measurable (r : ℝ) : Measurable (uW r) := by unfold uW; fun_prop

lemma uW'_measurable (r : ℝ) : Measurable (uW' r) := by
  unfold uW'; exact (by fun_prop : Measurable fun x : ℝ => -(2 * x / r ^ 2)).mul ((uW_measurable r).pow_const 2)

lemma uW'_continuous (r : ℝ) : Continuous (uW' r) := by
  have h : Continuous (uW r) := by
    unfold uW; exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  unfold uW'; exact (by fun_prop : Continuous fun x : ℝ => -(2 * x / r ^ 2)).mul (h.pow 2)

lemma uW_integral {r : ℝ} (hr : 0 < r) : Integrable (uW r) volume ∧ (∫ x, uW r x) = r * Real.pi := by
  constructor
  · exact (integrable_inv_one_add_sq).comp_div hr.ne'
  · have h := Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) r
    rw [integral_univ_inv_one_add_sq, abs_of_pos hr, smul_eq_mul] at h
    exact h

lemma uW_mono {r : ℝ} (hr : 1 ≤ r) (x : ℝ) : uW 1 x ≤ uW r x := by
  unfold uW
  have h0 : 0 < r := by linarith
  refine inv_anti₀ (by positivity) ?_
  have : (x / r) ^ 2 ≤ (x / 1) ^ 2 := by
    rw [div_pow, div_one, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by nlinarith : 0 ≤ r ^ 2 - 1)]
  linarith

/-! ### Gronwall's inequality in integral form -/

lemma uniq_ii {F : ℝ → ℝ} (hF : Measurable F) {a b C : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, |F s| ≤ C) :
    IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact h s hs

lemma uniq_gronwall {a T B L K : ℝ} (haT : a ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) {E : ℝ → ℝ}
    (hE : Measurable E) (hbd : ∀ t ∈ Icc a T, 0 ≤ E t ∧ E t ≤ B)
    (hgr : ∀ t ∈ Icc a T, E t ≤ K + L * ∫ s in a..t, E s) :
    ∀ t ∈ Icc a T, E t ≤ K * Real.exp (L * (t - a)) := by
  have h0T : 0 ≤ T - a := by linarith
  let F : ℝ → ℝ := fun s => max 0 (E (a + s) - K * Real.exp (L * s))
  have hEa_m : Measurable (fun s => E (a + s)) := hE.comp (measurable_const.add measurable_id)
  have hF_m : Measurable F := measurable_const.max (hEa_m.sub (by fun_prop))
  have hmem : ∀ s ∈ Icc (0 : ℝ) (T - a), a + s ∈ Icc a T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hF_bd : ∀ s ∈ Icc (0 : ℝ) (T - a), 0 ≤ F s ∧ F s ≤ B := fun s hs =>
    ⟨le_max_left _ _, max_le hB (by
      have h1 := (hbd (a + s) (hmem s hs)).2
      have h2 : 0 ≤ K * Real.exp (L * s) := by positivity
      linarith)⟩
  have hF_gr : ∀ s ∈ Icc (0 : ℝ) (T - a), F s ≤ L * ∫ τ in (0 : ℝ)..s, F τ := by
    intro s hs
    have hsub : ∀ τ ∈ Icc (0 : ℝ) s, τ ∈ Icc (0 : ℝ) (T - a) := fun τ hτ => ⟨hτ.1, hτ.2.trans hs.2⟩
    have hF_ii : IntervalIntegrable F volume 0 s := uniq_ii hF_m (C := B) hs.1 fun τ hτ => by
      have h1 := hF_bd τ (hsub τ hτ)
      rw [abs_of_nonneg h1.1]; exact h1.2
    have hE_ii : IntervalIntegrable (fun s => E (a + s)) volume 0 s := uniq_ii hEa_m (C := B) hs.1 fun τ hτ => by
      have h1 := hbd _ (hmem τ (hsub τ hτ))
      rw [abs_of_nonneg h1.1]; exact h1.2
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, F τ :=
      intervalIntegral.integral_nonneg hs.1 (fun τ _ => le_max_left _ _)
    refine max_le (mul_nonneg hL hint_nn) ?_
    have h1 := hgr (a + s) (hmem s hs)
    have h2 : ∫ τ in a..(a + s), E τ = ∫ τ in (0 : ℝ)..s, E (a + τ) := by
      have h := intervalIntegral.integral_comp_add_left (fun x => E x) a (a := 0) (b := s)
      simpa using h.symm
    have hexp_c : Continuous fun τ : ℝ => K * Real.exp (L * τ) := by fun_prop
    have hexp_ii : IntervalIntegrable (fun τ : ℝ => K * Real.exp (L * τ)) volume 0 s := hexp_c.intervalIntegrable _ _
    have h3 : L * (∫ τ in (0 : ℝ)..s, K * Real.exp (L * τ)) = K * Real.exp (L * s) - K := by
      rw [← intervalIntegral.integral_const_mul]
      have hd : ∀ τ ∈ uIcc (0 : ℝ) s, HasDerivAt (fun τ : ℝ => K * Real.exp (L * τ)) (L * (K * Real.exp (L * τ))) τ := by
        intro τ _
        have h4 := (((hasDerivAt_id τ).const_mul L).exp).const_mul K
        refine h4.congr_deriv ?_
        simp only [id]; ring
      have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hexp_ii.const_mul L)
      rw [h5]; simp
    have h4 : (∫ τ in (0 : ℝ)..s, E (a + τ)) ≤ (∫ τ in (0 : ℝ)..s, F τ) + ∫ τ in (0 : ℝ)..s, K * Real.exp (L * τ) := by
      rw [← intervalIntegral.integral_add hF_ii hexp_ii]
      refine intervalIntegral.integral_mono_on hs.1 hE_ii (hF_ii.add hexp_ii) fun τ _ => ?_
      have h6 : E (a + τ) - K * Real.exp (L * τ) ≤ F τ := le_max_right _ _
      linarith
    rw [h2] at h1
    have h5 := mul_le_mul_of_nonneg_left h4 hL
    rw [mul_add, h3] at h5
    linarith
  intro t ht
  have h1 := gronwall_zero_of_le_integral h0T hB hL hF_m hF_bd hF_gr (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : E (a + (t - a)) - K * Real.exp (L * (t - a)) ≤ F (t - a) := le_max_right _ _
  rw [h1, add_sub_cancel] at h2
  linarith

/-! ### Free transport on the line -/

lemma uniq_shift_meas (a : ℝ) : Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) := by
  fun_prop

/-- The free transport `(x, v) ↦ (x + a v₁, v)`. -/
noncomputable def uShift (a : ℝ) : Phase ≃ᵐ Phase where
  toFun := fun z => (z.1 + a * z.2 0, z.2)
  invFun := fun z => (z.1 + (-a) * z.2 0, z.2)
  left_inv := fun z => by ext <;> simp
  right_inv := fun z => by ext <;> simp
  measurable_toFun := uniq_shift_meas a
  measurable_invFun := uniq_shift_meas (-a)

lemma uShift_apply (a : ℝ) (z : Phase) : uShift a z = (z.1 + a * z.2 0, z.2) := rfl

lemma uShift_mp (a : ℝ) : MeasurePreserving (uShift a) (volume : Measure Phase) volume := by
  refine ⟨(uShift a).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (uShift a).measurable hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((uShift a).measurable hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

/-! ### Measurability and slices -/

lemma uniq_measurable_Q {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hm_Qplus : Measurable (fun p : ℝ × Phase =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖ *
          (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
           f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
        fun_prop
      have hb : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
          (q.1.1.1, ((q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
          (q.1.1.1, ((q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold wPost; fun_prop
      exact ha.mul ((hf.comp hb).mul (hf.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun p : ℝ × Phase => nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : (ℝ × Phase) × Vec3 =>
        ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
      have ha : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase))) := by fun_prop
      exact ha.mul (hf.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hf.mul hm_nu)

lemma uniq_measurable_Q_vel {u : Vec3 → ℝ} (hu : Measurable u) : Measurable (Q u) := by
  have hf : Measurable (Function.uncurry (fun (_ : ℝ) (z : Phase) => u z.2)) :=
    hu.comp (measurable_snd.comp measurable_snd)
  have h1 := uniq_measurable_Q hf
  have h2 : Measurable (fun v : Vec3 => ((0 : ℝ), ((0 : ℝ), v))) := by fun_prop
  have h3 := h1.comp h2
  have h4 : (fun p : ℝ × Phase => Q (fun w => u ((p.2.1, w) : Phase).2) p.2.2) ∘
      (fun v : Vec3 => ((0 : ℝ), ((0 : ℝ), v))) = Q u := by
    ext v; rfl
  rw [← h4]
  exact h3

lemma uniq_ae_slice {p M : ℝ} {g : Phase → ℝ} (hg : phaseNorm p g ≤ ENNReal.ofReal M) :
    ∀ᵐ x : ℝ ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal M := by
  have hae : ∀ᵐ xv : ℝ × Vec3 ∂(volume.prod volume),
      ENNReal.ofReal (ang xv.2 ^ p * |g xv|) ≤ ENNReal.ofReal M := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun xv : Phase => ENNReal.ofReal (ang xv.2 ^ p * |g xv|))] with xv hxv
    exact le_trans hxv hg
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

lemma uniq_decay {p M v y : ℝ} (hv : 0 < v) (hM : 0 ≤ M)
    (h : ENNReal.ofReal (v ^ p * |y|) ≤ ENNReal.ofReal M) : |y| ≤ M * v ^ (-p) := by
  have h1 := (ENNReal.ofReal_le_ofReal_iff hM).mp h
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hv p), mul_comm]
  exact h1

/-! ### Estimates for one value of `x` -/

noncomputable def uIp (p : ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))

/-- The integral of `⟨v⟩^(3-p)` over the large velocities. -/
noncomputable def uTail (p r : ℝ) : ℝ := ∫ v in {v : Vec3 | r < ‖v‖}, ang v ^ (-(p - 3))

/-- The collision terms. -/
lemma uniq_slice_Q {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {a b : Vec3 → ℝ}
    (ha_m : Measurable a) (hb_m : Measurable b) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M) (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ‖ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))‖ₑ) ≤
      4 * (ENNReal.ofReal (2 * 1 * M * M) * uIp p * uIp p) ∧
    Integrable (fun v : Vec3 => ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))) volume ∧
    (∫ v : Vec3, ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))) ≤
      4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) * ∫ v : Vec3, ang v ^ 2 * |a v - b v| := by
  have hGm : Measurable (fun v : Vec3 => ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))) :=
    (measurable_ang.pow_const 2).mul ((measurable_sgn0.comp (ha_m.sub hb_m)).mul
      ((uniq_measurable_Q_vel ha_m).sub (uniq_measurable_Q_vel hb_m)))
  have hQ_abs : ∀ (u : Vec3 → ℝ), (∀ v, 0 ≤ u v) → ∀ v, |Q u v| ≤ Qplus u u v + u v * nu u v := by
    intro u hnn v
    unfold Q
    have h1 : 0 ≤ Qplus u u v :=
      integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hnn _) (hnn _))
    have h2 : 0 ≤ u v * nu u v :=
      mul_nonneg (hnn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hnn _))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmaj : (∫⁻ v : Vec3, ‖ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))‖ₑ) ≤
      4 * (ENNReal.ofReal (2 * 1 * M * M) * uIp p * uIp p) := by
    refine le_trans (lintegral_mono fun v => ?_)
      (lintegral_ang_sq_Q_majorant_le hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ang v)), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc |sgn0 (a v - b v)| * |Q a v - Q b v| ≤ 1 * (|Q a v| + |Q b v|) :=
          mul_le_mul (abs_sgn0_le_one _) (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith [hQ_abs a ha_nn v, hQ_abs b hb_nn v]
  have hIp3 : uIp p < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  have hGi : Integrable (fun v : Vec3 => ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))) volume := by
    refine ⟨hGm.aestronglyMeasurable, lt_of_le_of_lt hmaj ?_⟩
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp3) hIp3)
  refine ⟨hmaj, hGi, ?_⟩
  let δ : Vec3 → ℝ := fun v => |a v - b v|
  let σ : Vec3 → ℝ := fun v => a v + b v
  have hδ_m : Measurable δ := continuous_abs.measurable.comp (ha_m.sub hb_m)
  have hσ_m : Measurable σ := ha_m.add hb_m
  have hδ_nn : ∀ v, 0 ≤ δ v := fun v => abs_nonneg _
  have hσ_nn : ∀ v, 0 ≤ σ v := fun v => add_nonneg (ha_nn v) (hb_nn v)
  have hσ_bd : weightedSupENNVel p σ ≤ ENNReal.ofReal (2 * M) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards
      [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume),
       ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |b v|)) (μ := volume)]
      with v hva hvb
    rw [abs_of_nonneg (ha_nn v)] at hva
    rw [abs_of_nonneg (hb_nn v)] at hvb
    have h1 := (ENNReal.ofReal_le_ofReal_iff hM).mp (le_trans hva ha_bd)
    have h2 := (ENNReal.ofReal_le_ofReal_iff hM).mp (le_trans hvb hb_bd)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (hσ_nn v)]; dsimp [σ]; linarith
  have hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal (2 * M) := by
    refine le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)) hσ_bd
    rw [abs_of_nonneg (hδ_nn v), abs_of_nonneg (hσ_nn v)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ha_nn v, hb_nn v],
      by linarith [ha_nn v, hb_nn v]⟩) (Real.rpow_nonneg (ang_pos v).le p)
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_m : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨hg1, hl1, _, _⟩ := integrable_mul_Qplus_and_loss hp (by linarith : 0 ≤ 2 * M) (by linarith : 0 ≤ 2 * M)
    zero_le_one hδ_m hσ_m hψ_m hδ_nn hσ_nn hδ_bd hσ_bd hψ_bd
  obtain ⟨_, hl2, _, _⟩ := integrable_mul_Qplus_and_loss hp (by linarith : 0 ≤ 2 * M) (by linarith : 0 ≤ 2 * M)
    zero_le_one hσ_m hδ_m hψ_m hσ_nn hδ_nn hσ_bd hδ_bd hψ_bd
  have hI_Q : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus δ σ v) volume := by
    have h1 := hg1.integral_prod_left.integral_prod_left
    convert h1 using 1; ext v; unfold Qplus; rw [← integral_const_mul]
    congr 1; ext w; rw [← integral_const_mul]; congr 1; ext σ0
    simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]; ring
  have hI_l1 : Integrable (fun v : Vec3 => ang v ^ 2 * (δ v * nu σ v)) volume := by
    have h1 := hl1.integral_prod_left.integral_prod_left
    convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
  have hI_l2 : Integrable (fun v : Vec3 => ang v ^ 2 * (σ v * nu δ v)) volume := by
    have h1 := hl2.integral_prod_left.integral_prod_left
    convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
  have hstep1 : (∫ v : Vec3, ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))) ≤
      ∫ v : Vec3, ((ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) +
        (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v))) := by
    refine integral_mono_ae hGi ((hI_Q.sub (hI_l1.const_mul _)).add (hI_l2.const_mul _)) ?_
    filter_upwards [sgn0_mul_Q_sub_le_ae hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd] with v hv
    have hmul := mul_le_mul_of_nonneg_left hv (sq_nonneg (ang v))
    linarith
  have hlin : (∫ v : Vec3, ((ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) +
        (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v)))) =
      (∫ v : Vec3, ang v ^ 2 * Qplus δ σ v) - (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (δ v * nu σ v)) +
        (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v)) := by
    have h1 : Integrable (fun v : Vec3 => (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) volume :=
      hI_l1.const_mul (1 / 2 : ℝ)
    have h2 : Integrable (fun v : Vec3 => (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v))) volume :=
      hI_l2.const_mul (1 / 2 : ℝ)
    have hsub : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus δ σ v -
        (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) volume := hI_Q.sub h1
    rw [integral_add hsub h2, integral_sub hI_Q h1, integral_const_mul, integral_const_mul]
  rw [hlin, integral_ang_sq_mul_Qplus hp (by linarith) (by linarith) hδ_m hσ_m hδ_nn hσ_nn hδ_bd hσ_bd] at hstep1
  have hstep2 := integral_ang_sq_mul_nu_le hp (by linarith : 0 ≤ 2 * M) (by linarith : 0 ≤ 2 * M)
    hσ_m hδ_m hσ_nn hδ_nn hσ_bd hδ_bd
  have hL_eq : 2 * (2 * M) * (∫ v : Vec3, ang v ^ (-(p - 3))) = 4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) := by ring
  rw [hL_eq] at hstep2
  linarith

/-- The term with the derivative of the weight. -/
lemma uniq_slice_x {p M r : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {a b : Vec3 → ℝ}
    (ha_m : Measurable a) (hb_m : Measurable b) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M) (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ‖ang v ^ 2 * (|a v - b v| * v 0)‖ₑ) ≤ ENNReal.ofReal (2 * M) * uIp p ∧
    Integrable (fun v : Vec3 => ang v ^ 2 * |a v - b v|) volume ∧
    Integrable (fun v : Vec3 => ang v ^ 2 * (|a v - b v| * v 0)) volume ∧
    (∫ v : Vec3, |ang v ^ 2 * (|a v - b v| * v 0)|) ≤
      r * (∫ v : Vec3, ang v ^ 2 * |a v - b v|) + 2 * M * uTail p r := by
  have hd : ∀ᵐ v : Vec3 ∂volume, |a v - b v| ≤ 2 * M * ang v ^ (-p) := by
    filter_upwards
      [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume),
       ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |b v|)) (μ := volume)] with v hva hvb
    have h1 := uniq_decay (ang_pos v) hM (hva.trans ha_bd)
    have h2 := uniq_decay (ang_pos v) hM (hvb.trans hb_bd)
    calc |a v - b v| ≤ |a v| + |b v| := abs_sub _ _
      _ ≤ 2 * M * ang v ^ (-p) := by linarith
  have hpow : ∀ (v : Vec3) (k : ℕ), ang v ^ k * ang v ^ (-p) = ang v ^ (-(p - k)) := fun v k => by
    rw [← Real.rpow_natCast (ang v) k, ← Real.rpow_add (ang_pos v)]; ring_nf
  have hv0 : ∀ v : Vec3, |v 0| ≤ ‖v‖ := fun v => by
    have := PiLp.norm_apply_le v 0
    simpa [Real.norm_eq_abs] using this
  have hd2 : ∀ᵐ v : Vec3 ∂volume, ang v ^ 2 * |a v - b v| ≤ 2 * M * ang v ^ (-(p - 2)) := by
    filter_upwards [hd] with v hv
    calc ang v ^ 2 * |a v - b v| ≤ ang v ^ 2 * (2 * M * ang v ^ (-p)) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = 2 * M * (ang v ^ 2 * ang v ^ (-p)) := by ring
      _ = 2 * M * ang v ^ (-(p - 2)) := by rw [hpow v 2]; norm_num
  have hd3 : ∀ᵐ v : Vec3 ∂volume, |ang v ^ 2 * (|a v - b v| * v 0)| ≤ 2 * M * ang v ^ (-(p - 3)) := by
    filter_upwards [hd] with v hv
    have hvn := (hv0 v).trans (norm_le_ang v)
    have hrw : |ang v ^ 2 * (|a v - b v| * v 0)| = ang v ^ 2 * |v 0| * |a v - b v| := by
      rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (ang v))]; ring
    rw [hrw]
    have hav := ang_pos v
    calc ang v ^ 2 * |v 0| * |a v - b v| ≤ ang v ^ 2 * ang v * (2 * M * ang v ^ (-p)) := by gcongr
      _ = 2 * M * (ang v ^ 3 * ang v ^ (-p)) := by ring
      _ = 2 * M * ang v ^ (-(p - 3)) := by rw [hpow v 3]; norm_num
  have hm_abs : Measurable (fun v => |a v - b v|) := continuous_abs.measurable.comp (ha_m.sub hb_m)
  have hm2 : Measurable (fun v : Vec3 => ang v ^ 2 * |a v - b v|) := (measurable_ang.pow_const 2).mul hm_abs
  have hm3 : Measurable (fun v : Vec3 => ang v ^ 2 * (|a v - b v| * v 0)) :=
    (measurable_ang.pow_const 2).mul (hm_abs.mul (by fun_prop))
  have hI2 : Integrable (fun v : Vec3 => ang v ^ 2 * |a v - b v|) volume := by
    refine ((integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul (2 * M)).mono' hm2.aestronglyMeasurable ?_
    filter_upwards [hd2] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]; exact hv
  have hIa := (integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul (2 * M)
  have hI3 : Integrable (fun v : Vec3 => ang v ^ 2 * (|a v - b v| * v 0)) volume := by
    refine hIa.mono' hm3.aestronglyMeasurable ?_
    filter_upwards [hd3] with v hv
    exact hv
  refine ⟨?_, hI2, hI3, ?_⟩
  · calc (∫⁻ v : Vec3, ‖ang v ^ 2 * (|a v - b v| * v 0)‖ₑ)
        ≤ ∫⁻ v : Vec3, ENNReal.ofReal (2 * M) * ENNReal.ofReal (ang v ^ (-(p - 3))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hd3] with v hv
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal hv
      _ = ENNReal.ofReal (2 * M) * uIp p := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · have hSm : MeasurableSet {v : Vec3 | r < ‖v‖} := measurableSet_lt measurable_const measurable_norm
    have hrhs : r * (∫ v : Vec3, ang v ^ 2 * |a v - b v|) + 2 * M * uTail p r =
        ∫ v : Vec3, (r * (ang v ^ 2 * |a v - b v|) +
          {v : Vec3 | r < ‖v‖}.indicator (fun v => 2 * M * ang v ^ (-(p - 3))) v) := by
      rw [integral_add (hI2.const_mul r) (hIa.indicator hSm), integral_const_mul, integral_indicator hSm,
        integral_const_mul]
      rfl
    rw [hrhs]
    refine integral_mono_ae hI3.abs ((hI2.const_mul r).add (hIa.indicator hSm)) ?_
    filter_upwards [hd3] with v hv
    have h0 : 0 ≤ ang v ^ 2 * |a v - b v| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
    by_cases hvr : r < ‖v‖
    · have hmem : v ∈ {v : Vec3 | r < ‖v‖} := hvr
      simp only [indicator_of_mem hmem]
      have : 0 ≤ r * (ang v ^ 2 * |a v - b v|) := mul_nonneg (by linarith) h0
      linarith
    · have hmem : v ∉ {v : Vec3 | r < ‖v‖} := hvr
      simp only [indicator_of_notMem hmem, add_zero]
      rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (ang v)), ← mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hv0 v).trans (not_lt.mp hvr)) h0

/-- Both terms together. -/
lemma uniq_slice {p M r ω ω' : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) (hω : 0 ≤ ω) (hω' : |ω'| ≤ ω / r)
    {a b : Vec3 → ℝ} (ha_m : Measurable a) (hb_m : Measurable b) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M) (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ‖ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0))‖ₑ) ≤
      ENNReal.ofReal ω * (4 * (ENNReal.ofReal (2 * 1 * M * M) * uIp p * uIp p) + ENNReal.ofReal (2 * M) * uIp p) ∧
    (∫ v : Vec3, ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0))) ≤
      ω * ((4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * (∫ v : Vec3, ang v ^ 2 * |a v - b v|)
        + 2 * M * uTail p r / r) := by
  obtain ⟨hq1, hq2, hq3⟩ := uniq_slice_Q hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd
  obtain ⟨hx1, hx2, hx3, hx4⟩ := uniq_slice_x hp hM hr ha_m hb_m ha_nn hb_nn ha_bd hb_bd
  have hr0 : 0 < r := by linarith
  have hω'2 : |ω'| ≤ ω := hω'.trans (div_le_self hω hr)
  have hfun : (fun v : Vec3 => ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0))) =
      fun v => ω * (ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))) + ω' * (ang v ^ 2 * (|a v - b v| * v 0)) := by
    ext v; ring
  constructor
  · have hle : ∀ v : Vec3, ‖ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0))‖ₑ ≤
        ENNReal.ofReal ω * ‖ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))‖ₑ +
          ENNReal.ofReal ω * ‖ang v ^ 2 * (|a v - b v| * v 0)‖ₑ := by
      intro v
      rw [congrFun hfun v]
      refine (eNorm_add_le _ _).trans ?_
      rw [eNorm_mul ω, eNorm_mul ω', Real.eNorm_eq_ofReal hω, Real.eNorm_eq_ofReal_abs ω']
      gcongr
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left' (hq2.aestronglyMeasurable.eNorm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add]
    gcongr
  · rw [hfun, integral_add (hq2.const_mul ω) (hx3.const_mul ω'), integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hq3 hω
    have h2 : ω' * (∫ v : Vec3, ang v ^ 2 * (|a v - b v| * v 0)) ≤
        ω / r * (r * (∫ v : Vec3, ang v ^ 2 * |a v - b v|) + 2 * M * uTail p r) := by
      calc ω' * (∫ v : Vec3, ang v ^ 2 * (|a v - b v| * v 0))
          ≤ |ω'| * |∫ v : Vec3, ang v ^ 2 * (|a v - b v| * v 0)| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ω / r * (r * (∫ v : Vec3, ang v ^ 2 * |a v - b v|) + 2 * M * uTail p r) :=
            mul_le_mul hω' (abs_integral_le_integral_abs.trans hx4) (abs_nonneg _) (by positivity)
    have h3 : ω / r * (r * (∫ v : Vec3, ang v ^ 2 * |a v - b v|) + 2 * M * uTail p r) =
        ω * (∫ v : Vec3, ang v ^ 2 * |a v - b v|) + ω * (2 * M * uTail p r / r) := by
      field_simp
    rw [h3] at h2
    linarith

lemma uTail_tendsto {p : ℝ} (hp : 6 < p) : Tendsto (fun n : ℕ => uTail p n) atTop (𝓝 0) := by
  have hS : ∀ n : ℕ, MeasurableSet {v : Vec3 | (n : ℝ) < ‖v‖} := fun n =>
    measurableSet_lt measurable_const measurable_norm
  have hanti : Antitone (fun n : ℕ => {v : Vec3 | (n : ℝ) < ‖v‖}) := by
    intro m n hmn v hv
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact lt_of_le_of_lt h1 hv
  have h := tendsto_setIntegral_of_antitone (μ := (volume : Measure Vec3)) (f := fun v : Vec3 => ang v ^ (-(p - 3)))
    hS hanti ⟨0, (integrable_ang_rpow_neg (by linarith : 3 < p - 3)).integrableOn⟩
  have hempty : (⋂ n : ℕ, {v : Vec3 | (n : ℝ) < ‖v‖}) = ∅ := by
    ext v
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge ‖v‖
  rw [hempty, Measure.restrict_empty, integral_zero_measure] at h
  exact h

lemma uTail_nonneg (p r : ℝ) : 0 ≤ uTail p r :=
  integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _

/-! ### The equation along a free path -/

lemma uniq_char {a t : ℝ} (hat : a ≤ t) {D q w w' : ℝ → ℝ} (hq : IntervalIntegrable q volume a t)
    (hD : ∀ s ∈ Icc a t, D s = D a + ∫ τ in a..s, q τ) (hD0 : D a = 0) (hw' : IntervalIntegrable w' volume a t)
    (hw : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, w' τ) :
    |D t| * w t = ∫ s in a..t, (sgn0 (D s) * q s * w s + |D s| * w' s) := by
  have habs : ∀ s ∈ Icc a t, IntervalIntegrable (fun τ => sgn0 (D τ) * q τ) volume a s ∧
      |D s| = |D a| + ∫ τ in a..s, sgn0 (D τ) * q τ := by
    intro s hs
    have hqs : IntervalIntegrable q volume a s := hq.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hat]; exact Icc_subset_Icc_right hs.2)
    have hDs : ∀ s' ∈ Icc a s, D s' = D a + ∫ τ in a..s', q τ := fun s' hs' => hD s' ⟨hs'.1, hs'.2.trans hs.2⟩
    have hneg : ∀ s' ∈ Icc a s, (-D s') = (-D a) + ∫ τ in a..s', -(q τ) := by
      intro s' hs'
      rw [hDs s' hs', intervalIntegral.integral_neg]; ring
    obtain ⟨hp1_int, hp1⟩ := ac_pos_part_sub_eq_integral hs.1 0 hqs hDs
    obtain ⟨hp2_int, hp2⟩ := ac_pos_part_sub_eq_integral (g := fun s => -D s) (q := fun τ => -(q τ)) hs.1 0 hqs.neg hneg
    have hmax : ∀ y : ℝ, |y| = max y 0 + max (-y) 0 := by
      intro y
      rcases le_total y 0 with hle | hge
      · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (by linarith)]; ring
    have hfun : (fun τ => sgn0 (D τ) * q τ) =
        fun τ => posPartDeriv 0 (D τ) * q τ + posPartDeriv 0 (-D τ) * -(q τ) := by
      ext τ; simp only [sgn0]; ring
    refine ⟨by rw [hfun]; exact hp1_int.add hp2_int, ?_⟩
    rw [hfun, intervalIntegral.integral_add hp1_int hp2_int, ← hp1, ← hp2, hmax (D s), hmax (D a)]
    simp only [sub_zero]; ring
  have h := ac_prod_sub_eq_integral hat (y := fun s => |D s|) (w := w) (habs t ⟨hat, le_rfl⟩).1 hw'
    (fun s hs => (habs s hs).2) hw
  rw [hD0, abs_zero, zero_mul, sub_zero] at h
  exact h

/-! ### The weighted distance of two solutions -/

/-- `X_r(t) = ∫∫ (1 + (x/r)²)⁻¹ ⟨v⟩² |f - g| dv dx`. -/
noncomputable def uX (r : ℝ) (f g : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  ∫ z : Phase, uW r z.1 * (ang z.2 ^ 2 * |f t z - g t z|)

lemma uX_integrable {p M r s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal M) (hgb : phaseNorm p (g s) ≤ ENNReal.ofReal M) :
    Integrable (fun z : Phase => uW r z.1 * (ang z.2 ^ 2 * |f s z - g s z|)) volume ∧
      0 ≤ uX r f g s ∧ uX r f g s ≤ (r * Real.pi) * (2 * M * ∫ v : Vec3, ang v ^ (-(p - 2))) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hWi, hWe⟩ := uW_integral hr0
  have hvi := (integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul (2 * M)
  have hdom : Integrable (fun z : Phase => uW r z.1 * (2 * M * ang z.2 ^ (-(p - 2)))) volume := by
    rw [Measure.volume_eq_prod]; exact hWi.mul_prod hvi
  have hpt : ∀ᵐ z : Phase ∂volume,
      uW r z.1 * (ang z.2 ^ 2 * |f s z - g s z|) ≤ uW r z.1 * (2 * M * ang z.2 ^ (-(p - 2))) := by
    filter_upwards
      [ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f s z|)) (μ := volume),
       ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g s z|)) (μ := volume)] with z hz1 hz2
    have h1 := uniq_decay (ang_pos z.2) hM (hz1.trans hfb)
    have h2 := uniq_decay (ang_pos z.2) hM (hz2.trans hgb)
    have h3 : |f s z - g s z| ≤ 2 * M * ang z.2 ^ (-p) := (abs_sub _ _).trans (by linarith)
    have hpow : ang z.2 ^ 2 * ang z.2 ^ (-p) = ang z.2 ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast (ang z.2) 2, ← Real.rpow_add (ang_pos z.2)]; ring_nf
    refine mul_le_mul_of_nonneg_left ?_ (uW_pos r z.1).le
    calc ang z.2 ^ 2 * |f s z - g s z| ≤ ang z.2 ^ 2 * (2 * M * ang z.2 ^ (-p)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 2 * M * (ang z.2 ^ 2 * ang z.2 ^ (-p)) := by ring
      _ = 2 * M * ang z.2 ^ (-(p - 2)) := by rw [hpow]
  have hnn : ∀ z : Phase, 0 ≤ uW r z.1 * (ang z.2 ^ 2 * |f s z - g s z|) := fun z =>
    mul_nonneg (uW_pos r z.1).le (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hm : Measurable (fun z : Phase => uW r z.1 * (ang z.2 ^ 2 * |f s z - g s z|)) :=
    ((uW_measurable r).comp measurable_fst).mul (((measurable_ang.comp measurable_snd).pow_const 2).mul
      (continuous_abs.measurable.comp ((measurable_curry_left hf s).sub (measurable_curry_left hg s))))
  have hi : Integrable (fun z : Phase => uW r z.1 * (ang z.2 ^ 2 * |f s z - g s z|)) volume := by
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_of_nonneg (hnn z)]; exact hz
  refine ⟨hi, integral_nonneg hnn, ?_⟩
  refine (integral_mono_ae hi hdom hpt).trans_eq ?_
  have h1 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))
    (f := uW r) (g := fun v : Vec3 => 2 * M * ang v ^ (-(p - 2)))
  rw [hWe, integral_const_mul] at h1
  rw [Measure.volume_eq_prod]; exact h1

lemma uX_measurable (r : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) : Measurable (uX r f g) := by
  have hm : Measurable (fun q : ℝ × Phase => uW r q.2.1 * (ang q.2.2 ^ 2 * |f q.1 q.2 - g q.1 q.2|)) :=
    ((uW_measurable r).comp (measurable_fst.comp measurable_snd)).mul
      (((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul
        (continuous_abs.measurable.comp (hf.sub hg)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- The integrand of the balance of `X_r`. -/
noncomputable def uG (r : ℝ) (f g : ℝ → Phase → ℝ) (s : ℝ) (y : Phase) : ℝ :=
  ang y.2 ^ 2 * (sgn0 (f s y - g s y) *
    (Q (fun u => f s (y.1, u)) y.2 - Q (fun u => g s (y.1, u)) y.2) * uW r y.1 +
      |f s y - g s y| * (uW' r y.1 * y.2 0))

lemma uG_measurable (r : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => uG r f g q.1 q.2) := by
  have hd : Measurable (fun q : ℝ × Phase => f q.1 q.2 - g q.1 q.2) := hf.sub hg
  have hv : Measurable (fun q : ℝ × Phase => q.2.2 0) := by fun_prop
  have hx : Measurable (fun q : ℝ × Phase => q.2.1) := measurable_fst.comp measurable_snd
  exact ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul
    ((((measurable_sgn0.comp hd).mul ((uniq_measurable_Q hf).sub (uniq_measurable_Q hg))).mul
      ((uW_measurable r).comp hx)).add
      ((continuous_abs.measurable.comp hd).mul (((uW'_measurable r).comp hx).mul hv)))

/-- The constant in the bound for the absolute value of the integrand. -/
noncomputable def uKc (p M : ℝ) : ℝ≥0∞ :=
  4 * (ENNReal.ofReal (2 * 1 * M * M) * uIp p * uIp p) + ENNReal.ofReal (2 * M) * uIp p

lemma uKc_lt_top {p M : ℝ} (hp : 6 < p) : uKc p M < ⊤ := by
  have hIp3 : uIp p < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp3) hIp3),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp3⟩

lemma uG_slice {p M r s x : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfx : weightedSupENNVel p (fun v => f s (x, v)) ≤ ENNReal.ofReal M)
    (hgx : weightedSupENNVel p (fun v => g s (x, v)) ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ‖uG r f g s (x, v)‖ₑ) ≤ ENNReal.ofReal (uW r x) * uKc p M ∧
      (∫ v : Vec3, uG r f g s (x, v)) ≤ uW r x * ((4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) *
        (∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)|) + 2 * M * uTail p r / r) := by
  have hr0 : 0 < r := by linarith
  have ha_m : Measurable (fun v : Vec3 => f s (x, v)) :=
    hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hb_m : Measurable (fun v : Vec3 => g s (x, v)) :=
    hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h := uniq_slice hp hM hr (uW_pos r x).le (uW'_le hr0 x) ha_m hb_m
    (fun v => hf0 (x, v)) (fun v => hg0 (x, v)) hfx hgx
  unfold uG uKc
  exact h

lemma uG_measurable_slice (r s : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) : Measurable (uG r f g s) := by
  have h1 : Measurable (fun z : Phase => (s, z)) := measurable_const.prodMk measurable_id
  have h2 := (uG_measurable r hf hg).comp h1
  exact h2

lemma uG_lintegral {p M r s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal M) (hgb : phaseNorm p (g s) ≤ ENNReal.ofReal M) :
    Integrable (uG r f g s) volume ∧
    (∫⁻ z : Phase, ‖uG r f g s z‖ₑ) ≤ ENNReal.ofReal (r * Real.pi) * uKc p M := by
  obtain ⟨hWi, hWe⟩ := uW_integral (by linarith : 0 < r)
  have hGm : Measurable (uG r f g s) := uG_measurable_slice r s hf hg
  have hfin : ENNReal.ofReal (r * Real.pi) * uKc p M < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (uKc_lt_top hp)
  have hlin : (∫⁻ z : Phase, ‖uG r f g s z‖ₑ) ≤ ENNReal.ofReal (r * Real.pi) * uKc p M := by
    rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hGm.eNorm.aemeasurable]
    have hsl : ∀ᵐ x : ℝ ∂volume, (∫⁻ v : Vec3, ‖uG r f g s (x, v)‖ₑ) ≤ ENNReal.ofReal (uW r x) * uKc p M := by
      filter_upwards [uniq_ae_slice hfb, uniq_ae_slice hgb] with x hfx hgx
      exact (uG_slice hp hM hr hf hg hf0 hg0 hfx hgx).1
    calc (∫⁻ x : ℝ, ∫⁻ v : Vec3, ‖uG r f g s (x, v)‖ₑ)
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (uW r x) * uKc p M := lintegral_mono_ae hsl
      _ = ENNReal.ofReal (r * Real.pi) * uKc p M := by
          rw [lintegral_mul_const' _ _ (uKc_lt_top hp).ne, ← hWe,
            ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall fun x => (uW_pos r x).le)]
  have hfi : HasFiniteIntegral (uG r f g s) volume := by
    unfold HasFiniteIntegral
    exact lt_of_le_of_lt hlin hfin
  exact ⟨⟨hGm.aestronglyMeasurable, hfi⟩, hlin⟩

lemma uX_slices {p M r s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal M) (hgb : phaseNorm p (g s) ≤ ENNReal.ofReal M) :
    Integrable (fun x : ℝ => uW r x * ∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)|) volume ∧
    uX r f g s = ∫ x : ℝ, uW r x * ∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)| := by
  have hXi := (uX_integrable (r := r) hp hM hr hf hg hfb hgb).1
  rw [Measure.volume_eq_prod] at hXi
  constructor
  · have h := hXi.integral_prod_left
    simpa only [integral_const_mul] using h
  · unfold uX
    rw [Measure.volume_eq_prod, integral_prod _ hXi]
    simp only [integral_const_mul]

lemma uG_integral {p M r s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal M) (hgb : phaseNorm p (g s) ≤ ENNReal.ofReal M) :
    (∫ z : Phase, uG r f g s z) ≤
      (4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * uX r f g s + 2 * M * Real.pi * uTail p r := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hWi, hWe⟩ := uW_integral hr0
  obtain ⟨hXi, hXe⟩ := uX_slices (r := r) hp hM hr hf hg hfb hgb
  have hGi := (uG_lintegral (r := r) hp hM hr hf hg hf0 hg0 hfb hgb).1
  rw [Measure.volume_eq_prod] at hGi
  rw [Measure.volume_eq_prod, integral_prod _ hGi, hXe]
  have hrhs : (4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) *
        (∫ x : ℝ, uW r x * ∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)|) + 2 * M * Real.pi * uTail p r =
      ∫ x : ℝ, ((4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) *
        (uW r x * ∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)|) + (2 * M * uTail p r / r) * uW r x) := by
    rw [integral_add (hXi.const_mul _) (hWi.const_mul _), integral_const_mul, integral_const_mul, hWe]
    field_simp
  rw [hrhs]
  refine integral_mono_ae hGi.integral_prod_left ((hXi.const_mul _).add (hWi.const_mul _)) ?_
  filter_upwards [uniq_ae_slice hfb, uniq_ae_slice hgb] with x hfx hgx
  refine (uG_slice hp hM hr hf hg hf0 hg0 hfx hgx).2.trans_eq ?_
  ring

end DiffusionWaves.WallUniq
