-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.UniqueAuxA

import Mathlib.Tactic

@[expose] public section

/-! # The second weight `(1 + x²)⁻¹` for the velocities `v₁ < 0` -/

namespace DiffusionWaves.WallUniq

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma left_meas : MeasurableSet {v : Vec3 | v 0 < 0} :=
  measurableSet_lt (by fun_prop) measurable_const

lemma abs_first_le_sq (v : Vec3) : |v 0| ≤ ang v ^ 2 := by
  have h1 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  nlinarith

/-- The gain with the weight `1`. -/
lemma gain_mass {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {δ σ : Vec3 → ℝ} (hδ_m : Measurable δ) (hσ_m : Measurable σ)
    (hδ_nn : ∀ v, 0 ≤ δ v) (hσ_nn : ∀ v, 0 ≤ σ v) (hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal M)
    (hσ_bd : weightedSupENNVel p σ ≤ ENNReal.ofReal M) :
    Integrable (Qplus δ σ) volume ∧ Integrable (fun v => σ v * nu δ v) volume ∧
      (∫ v : Vec3, Qplus δ σ v) = ∫ v : Vec3, σ v * nu δ v := by
  have h1b : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := fun v => by
    rw [abs_one, one_mul]; nlinarith [one_le_ang v]
  obtain ⟨hg, hl, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one hδ_m hσ_m
    (measurable_const (a := (1 : ℝ))) hδ_nn hσ_nn hδ_bd hσ_bd h1b
  obtain ⟨_, hl2, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one hσ_m hδ_m
    (measurable_const (a := (1 : ℝ))) hσ_nn hδ_nn hσ_bd hδ_bd h1b
  simp only [abs_one, mul_one] at hg hl hl2
  have hQ : (fun v : Vec3 => ∫ w : Vec3, ∫ s : Sphere2, ‖v - w‖ * (δ (vPost v w s.1) * σ (wPost v w s.1)) ∂sphereProb) =
      Qplus δ σ := rfl
  have hvw : Integrable (fun k : Vec3 × Vec3 => ‖k.1 - k.2‖ * (δ k.1 * σ k.2)) (volume.prod volume) := by
    have h := hl.integral_prod_left
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · have h := hg.integral_prod_left.integral_prod_left
    exact h
  · have h := hl2.integral_prod_left.integral_prod_left
    convert h using 1
    ext v
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp
    ring
  · have e1 : (∫ v : Vec3, Qplus δ σ v) = ∫ q : (Vec3 × Vec3) × Sphere2,
        ‖q.1.1 - q.1.2‖ * (δ (vPost q.1.1 q.1.2 q.2.1) * σ (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure := by
      rw [integral_prod _ hg, integral_prod _ hg.integral_prod_left]
      rfl
    have e2 := collision_exchange_integral (fun _ _ v' w' => δ v' * σ w')
      ((hδ_m.comp (measurable_fst.comp measurable_snd)).mul (hσ_m.comp (measurable_snd.comp measurable_snd))) hg
    have e3 : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (δ q.1.1 * σ q.1.2) ∂collMeasure) =
        ∫ k : Vec3 × Vec3, ‖k.1 - k.2‖ * (δ k.1 * σ k.2) ∂(volume.prod volume) := by
      rw [integral_prod _ hl]
      simp
    rw [e1, e2, e3, integral_prod_symm _ hvw]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [norm_sub_rev]; ring

/-- The collisions with the weight `1` for `v₁ < 0`. -/
lemma left_slice_Q {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {a b : Vec3 → ℝ}
    (ha_m : Measurable a) (hb_m : Measurable b) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M) (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    Integrable ({v : Vec3 | v 0 < 0}.indicator fun v => sgn0 (a v - b v) * (Q a v - Q b v)) volume ∧
    (∫ v : Vec3, {v : Vec3 | v 0 < 0}.indicator (fun v => sgn0 (a v - b v) * (Q a v - Q b v)) v) ≤
      6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) * ∫ v : Vec3, ang v ^ 2 * |a v - b v| := by
  obtain ⟨-, hi, -⟩ := uniq_slice_Q hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd
  have hGm : Measurable (fun v : Vec3 => sgn0 (a v - b v) * (Q a v - Q b v)) :=
    (measurable_sgn0.comp (ha_m.sub hb_m)).mul ((uniq_measurable_Q_vel ha_m).sub (uniq_measurable_Q_vel hb_m))
  have hG : Integrable (fun v : Vec3 => sgn0 (a v - b v) * (Q a v - Q b v)) volume := by
    refine hi.mono hGm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_mul (ang v ^ 2), Real.norm_of_nonneg (sq_nonneg (ang v))]
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [one_le_ang v])
  refine ⟨hG.indicator left_meas, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Vec3 → ℝ, δ = fun v => |a v - b v| := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Vec3 → ℝ, σ = fun v => a v + b v := ⟨_, rfl⟩
  have hδ_m : Measurable δ := by rw [hδ]; exact continuous_abs.measurable.comp (ha_m.sub hb_m)
  have hσ_m : Measurable σ := by rw [hσ]; exact ha_m.add hb_m
  have hδ_nn : ∀ v, 0 ≤ δ v := fun v => by rw [hδ]; exact abs_nonneg _
  have hσ_nn : ∀ v, 0 ≤ σ v := fun v => by rw [hσ]; exact add_nonneg (ha_nn v) (hb_nn v)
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
    rw [abs_of_nonneg (hσ_nn v), hσ]; dsimp only; linarith
  have hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal (2 * M) := by
    refine le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)) hσ_bd
    rw [abs_of_nonneg (hδ_nn v), abs_of_nonneg (hσ_nn v), hδ, hσ]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ha_nn v, hb_nn v],
      by linarith [ha_nn v, hb_nn v]⟩) (Real.rpow_nonneg (ang_pos v).le p)
  have h2M : 0 ≤ 2 * M := by linarith
  obtain ⟨hgi, hli, hge⟩ := gain_mass hp h2M hδ_m hσ_m hδ_nn hσ_nn hδ_bd hσ_bd
  have hnuδ : ∀ v, 0 ≤ σ v * nu δ v := fun v =>
    mul_nonneg (hσ_nn v) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hδ_nn w))
  have hnuσ : ∀ v, 0 ≤ δ v * nu σ v := fun v =>
    mul_nonneg (hδ_nn v) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hσ_nn w))
  have hQnn : ∀ v, 0 ≤ Qplus δ σ v := fun v =>
    integral_nonneg fun w => integral_nonneg fun s => mul_nonneg (norm_nonneg _) (mul_nonneg (hδ_nn _) (hσ_nn _))
  have hstep : (∫ v : Vec3, {v : Vec3 | v 0 < 0}.indicator (fun v => sgn0 (a v - b v) * (Q a v - Q b v)) v) ≤
      ∫ v : Vec3, (Qplus δ σ v + (1 / 2 : ℝ) * (σ v * nu δ v)) := by
    refine integral_mono_ae (hG.indicator left_meas) (hgi.add (hli.const_mul _)) ?_
    filter_upwards [sgn0_mul_Q_sub_le_ae hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd] with v hv
    have hv' : sgn0 (a v - b v) * (Q a v - Q b v) ≤
        Qplus δ σ v - (1 / 2 : ℝ) * (δ v * nu σ v) + (1 / 2 : ℝ) * (σ v * nu δ v) := by rw [hδ, hσ]; exact hv
    have h1 := hnuδ v
    have h2 := hnuσ v
    have h3 := hQnn v
    by_cases hv0 : v ∈ {v : Vec3 | v 0 < 0}
    · rw [indicator_of_mem hv0]; linarith
    · rw [indicator_of_notMem hv0]; linarith
  rw [integral_add hgi (hli.const_mul _), integral_const_mul, hge] at hstep
  have h4 := integral_ang_sq_mul_nu_le hp h2M h2M hσ_m hδ_m hσ_nn hδ_nn hσ_bd hδ_bd
  have hli2 : Integrable (fun v : Vec3 => ang v ^ 2 * (σ v * nu δ v)) volume := by
    obtain ⟨_, hl2, _, _⟩ := integrable_mul_Qplus_and_loss hp h2M h2M zero_le_one hσ_m hδ_m
      (measurable_ang.pow_const 2) hσ_nn hδ_nn hσ_bd hδ_bd
      (fun v => by rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul])
    have h := hl2.integral_prod_left.integral_prod_left
    convert h using 1; ext v; unfold nu; simp [abs_of_nonneg (sq_nonneg (ang v))]
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
  have h5 : (∫ v : Vec3, σ v * nu δ v) ≤ ∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v) :=
    integral_mono hli hli2 fun v => le_mul_of_one_le_left (hnuδ v) (by nlinarith [one_le_ang v])
  have h6 : (∫ v : Vec3, ang v ^ 2 * |a v - b v|) = ∫ v : Vec3, ang v ^ 2 * δ v := by rw [hδ]
  rw [h6]
  linarith

/-- The second term of the balance for one value of `x`. -/
lemma left_slice {p M r ω ω' Ω : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) (hω : 0 ≤ ω) (hω' : |ω'| ≤ ω) (hΩ : ω ≤ Ω)
    {a b : Vec3 → ℝ} (ha_m : Measurable a) (hb_m : Measurable b) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M) (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ‖{v : Vec3 | v 0 < 0}.indicator
        (fun v => sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0)) v‖ₑ) ≤ ENNReal.ofReal Ω * uKc p M ∧
    (∫ v : Vec3, {v : Vec3 | v 0 < 0}.indicator
        (fun v => sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0)) v) ≤
      Ω * ((6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * ∫ v : Vec3, ang v ^ 2 * |a v - b v|) := by
  obtain ⟨hq1, hq2, -⟩ := uniq_slice_Q hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd
  obtain ⟨hx1, hx2, hx3, -⟩ := uniq_slice_x hp hM hr ha_m hb_m ha_nn hb_nn ha_bd hb_bd
  obtain ⟨hl1, hl2⟩ := left_slice_Q hp hM ha_m hb_m ha_nn hb_nn ha_bd hb_bd
  have hΩ0 : 0 ≤ Ω := hω.trans hΩ
  have hang : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => by nlinarith [one_le_ang v]
  constructor
  · have hle : ∀ v : Vec3, ‖{v : Vec3 | v 0 < 0}.indicator
        (fun v => sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0)) v‖ₑ ≤
        ENNReal.ofReal Ω * ‖ang v ^ 2 * (sgn0 (a v - b v) * (Q a v - Q b v))‖ₑ +
          ENNReal.ofReal Ω * ‖ang v ^ 2 * (|a v - b v| * v 0)‖ₑ := by
      intro v
      by_cases hv : v ∈ {v : Vec3 | v 0 < 0}
      · rw [indicator_of_mem hv]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hΩ0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul _ ω, abs_of_nonneg hω, abs_mul (ang v ^ 2), abs_of_nonneg (sq_nonneg (ang v)), mul_comm]
          exact mul_le_mul hΩ (le_mul_of_one_le_left (abs_nonneg _) (hang v)) (abs_nonneg _) hΩ0
        · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hΩ0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show |a v - b v| * (ω' * v 0) = ω' * (|a v - b v| * v 0) by ring, abs_mul ω', abs_mul (ang v ^ 2),
            abs_of_nonneg (sq_nonneg (ang v))]
          exact mul_le_mul (hω'.trans hΩ) (le_mul_of_one_le_left (abs_nonneg _) (hang v)) (abs_nonneg _) hΩ0
      · rw [indicator_of_notMem hv]; simp
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left' (hq2.aestronglyMeasurable.eNorm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add]
    unfold uKc
    gcongr
  · have hd_m : Measurable (fun v : Vec3 => |a v - b v|) := continuous_abs.measurable.comp (ha_m.sub hb_m)
    have hy_m : Measurable (fun v : Vec3 => {v : Vec3 | v 0 < 0}.indicator (fun v => |a v - b v| * (ω' * v 0)) v) :=
      (hd_m.mul (by fun_prop)).indicator left_meas
    have hpt : ∀ v : Vec3, |{v : Vec3 | v 0 < 0}.indicator (fun v => |a v - b v| * (ω' * v 0)) v| ≤
        ω * (ang v ^ 2 * |a v - b v|) := by
      intro v
      by_cases hv : v ∈ {v : Vec3 | v 0 < 0}
      · rw [indicator_of_mem hv, abs_mul, abs_abs, abs_mul]
        have h1 := abs_first_le_sq v
        calc |a v - b v| * (|ω'| * |v 0|) ≤ |a v - b v| * (ω * ang v ^ 2) := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem hv, abs_zero]; positivity
    have hyi : Integrable (fun v : Vec3 => {v : Vec3 | v 0 < 0}.indicator (fun v => |a v - b v| * (ω' * v 0)) v) volume :=
      (hx2.const_mul ω).mono' hy_m.aestronglyMeasurable (Eventually.of_forall hpt)
    have hsplit : (fun v : Vec3 => {v : Vec3 | v 0 < 0}.indicator
        (fun v => sgn0 (a v - b v) * (Q a v - Q b v) * ω + |a v - b v| * (ω' * v 0)) v) = fun v =>
        ω * {v : Vec3 | v 0 < 0}.indicator (fun v => sgn0 (a v - b v) * (Q a v - Q b v)) v +
          {v : Vec3 | v 0 < 0}.indicator (fun v => |a v - b v| * (ω' * v 0)) v := by
      ext v
      by_cases hv : v ∈ {v : Vec3 | v 0 < 0}
      · simp only [indicator_of_mem hv]; ring
      · simp only [indicator_of_notMem hv]; ring
    rw [hsplit, integral_add (hl1.const_mul ω) hyi, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hl2 hω
    have h2 : (∫ v : Vec3, {v : Vec3 | v 0 < 0}.indicator (fun v => |a v - b v| * (ω' * v 0)) v) ≤
        ω * ∫ v : Vec3, ang v ^ 2 * |a v - b v| := by
      rw [← integral_const_mul]
      exact integral_mono hyi (hx2.const_mul ω) fun v => (le_abs_self _).trans (hpt v)
    have hX : 0 ≤ ∫ v : Vec3, ang v ^ 2 * |a v - b v| := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hI : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    have h3 : ω * ((6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * ∫ v : Vec3, ang v ^ 2 * |a v - b v|) ≤
        Ω * ((6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * ∫ v : Vec3, ang v ^ 2 * |a v - b v|) :=
      mul_le_mul_of_nonneg_right hΩ (by positivity)
    linarith

/-- The integrand of the balance with the second weight. -/
noncomputable def uE (f g : ℝ → Phase → ℝ) (s : ℝ) (y : Phase) : ℝ :=
  {v : Vec3 | v 0 < 0}.indicator (fun v => sgn0 (f s (y.1, v) - g s (y.1, v)) *
    (Q (fun u => f s (y.1, u)) v - Q (fun u => g s (y.1, u)) v) * uW 1 y.1 +
      |f s (y.1, v) - g s (y.1, v)| * (uW' 1 y.1 * v 0)) y.2

lemma uE_measurable {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => uE f g q.1 q.2) := by
  have hd : Measurable (fun q : ℝ × Phase => f q.1 q.2 - g q.1 q.2) := hf.sub hg
  have hv : Measurable (fun q : ℝ × Phase => q.2.2 0) := by fun_prop
  have hx : Measurable (fun q : ℝ × Phase => q.2.1) := measurable_fst.comp measurable_snd
  have h : Measurable (fun q : ℝ × Phase => sgn0 (f q.1 q.2 - g q.1 q.2) *
    (Q (fun u => f q.1 (q.2.1, u)) q.2.2 - Q (fun u => g q.1 (q.2.1, u)) q.2.2) * uW 1 q.2.1 +
      |f q.1 q.2 - g q.1 q.2| * (uW' 1 q.2.1 * q.2.2 0)) :=
    (((measurable_sgn0.comp hd).mul ((uniq_measurable_Q hf).sub (uniq_measurable_Q hg))).mul
      ((uW_measurable 1).comp hx)).add
      ((continuous_abs.measurable.comp hd).mul (((uW'_measurable 1).comp hx).mul hv))
  have h2 := h.indicator (measurableSet_lt hv measurable_const : MeasurableSet {q : ℝ × Phase | q.2.2 0 < 0})
  exact h2

lemma uE_measurable_slice (s : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) : Measurable (uE f g s) := by
  have h2 := (uE_measurable hf hg).comp (measurable_const.prodMk measurable_id : Measurable (fun z : Phase => (s, z)))
  exact h2

lemma uE_slice {p M r s x : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfx : weightedSupENNVel p (fun v => f s (x, v)) ≤ ENNReal.ofReal M)
    (hgx : weightedSupENNVel p (fun v => g s (x, v)) ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ‖uE f g s (x, v)‖ₑ) ≤ ENNReal.ofReal (uW r x) * uKc p M ∧
      (∫ v : Vec3, uE f g s (x, v)) ≤ uW r x * ((6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) *
        ∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)|) := by
  have ha_m : Measurable (fun v : Vec3 => f s (x, v)) :=
    hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hb_m : Measurable (fun v : Vec3 => g s (x, v)) :=
    hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hw : |uW' 1 x| ≤ uW 1 x := by simpa using uW'_le one_pos x
  have h := left_slice hp hM hr (uW_pos 1 x).le hw (uW_mono hr x) ha_m hb_m
    (fun v => hf0 (x, v)) (fun v => hg0 (x, v)) hfx hgx
  exact h

lemma uE_lintegral {p M r s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal M) (hgb : phaseNorm p (g s) ≤ ENNReal.ofReal M) :
    Integrable (uE f g s) volume ∧
    (∫⁻ z : Phase, ‖uE f g s z‖ₑ) ≤ ENNReal.ofReal (r * Real.pi) * uKc p M := by
  obtain ⟨hWi, hWe⟩ := uW_integral (by linarith : 0 < r)
  have hGm : Measurable (uE f g s) := uE_measurable_slice s hf hg
  have hfin : ENNReal.ofReal (r * Real.pi) * uKc p M < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (uKc_lt_top hp)
  have hlin : (∫⁻ z : Phase, ‖uE f g s z‖ₑ) ≤ ENNReal.ofReal (r * Real.pi) * uKc p M := by
    rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hGm.eNorm.aemeasurable]
    have hsl : ∀ᵐ x : ℝ ∂volume, (∫⁻ v : Vec3, ‖uE f g s (x, v)‖ₑ) ≤ ENNReal.ofReal (uW r x) * uKc p M := by
      filter_upwards [uniq_ae_slice hfb, uniq_ae_slice hgb] with x hfx hgx
      exact (uE_slice hp hM hr hf hg hf0 hg0 hfx hgx).1
    calc (∫⁻ x : ℝ, ∫⁻ v : Vec3, ‖uE f g s (x, v)‖ₑ)
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (uW r x) * uKc p M := lintegral_mono_ae hsl
      _ = ENNReal.ofReal (r * Real.pi) * uKc p M := by
          rw [lintegral_mul_const' _ _ (uKc_lt_top hp).ne, ← hWe,
            ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall fun x => (uW_pos r x).le)]
  have hfi : HasFiniteIntegral (uE f g s) volume := by
    unfold HasFiniteIntegral
    exact lt_of_le_of_lt hlin hfin
  exact ⟨⟨hGm.aestronglyMeasurable, hfi⟩, hlin⟩

lemma uE_integral {p M r s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal M) (hgb : phaseNorm p (g s) ≤ ENNReal.ofReal M) :
    (∫ z : Phase, uE f g s z) ≤ (6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * uX r f g s := by
  obtain ⟨hXi, hXe⟩ := uX_slices (r := r) hp hM hr hf hg hfb hgb
  have hGi := (uE_lintegral (r := r) hp hM hr hf hg hf0 hg0 hfb hgb).1
  rw [Measure.volume_eq_prod] at hGi
  rw [Measure.volume_eq_prod, integral_prod _ hGi, hXe, ← integral_const_mul]
  refine integral_mono_ae hGi.integral_prod_left (hXi.const_mul _) ?_
  filter_upwards [uniq_ae_slice hfb, uniq_ae_slice hgb] with x hfx hgx
  refine (uE_slice hp hM hr hf hg hf0 hg0 hfx hgx).2.trans_eq ?_
  ring

end DiffusionWaves.WallUniq
