-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Line.ConstWave

public import GasFollowsEuler.Steps.LocalExistenceAuxE

public import GasFollowsEuler.Steps.Examples

public import GasFollowsEuler.Steps.GlobalAux

import Mathlib.Tactic

@[expose] public section

/-!
# The weighted excess of a gas on bounded time intervals

The distance `∫∫ (1 + (x/r)²)⁻¹ ⟨v⟩² |f - g| dv dx` of two solutions with different data grows at most exponentially, up to an error
that tends to zero as `r → ∞`. With `g = M` the function `⟨v⟩² (f(t) - M)` is integrable, uniformly on bounded time intervals.
-/

namespace DiffusionWaves.GM

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LocalAux

open scoped ENNReal Topology

lemma char_two {a t : ℝ} (hat : a ≤ t) {D q w w' : ℝ → ℝ} (hq : IntervalIntegrable q volume a t)
    (hD : ∀ s ∈ Icc a t, D s = D a + ∫ τ in a..s, q τ) (hw' : IntervalIntegrable w' volume a t)
    (hw : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, w' τ) :
    |D t| * w t - |D a| * w a = ∫ s in a..t, (sgn0 (D s) * q s * w s + |D s| * w' s) := by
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
  exact ac_prod_sub_eq_integral hat (y := fun s => |D s|) (w := w) (habs t ⟨hat, le_rfl⟩).1 hw'
    (fun s hs => (habs s hs).2) hw

/-- The integrand of the balance along the free paths. -/
noncomputable def gs (r t₀ : ℝ) (f g : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ := uG r f g q.1 (uShift (q.1 - t₀) q.2)

lemma gs_measurable (r t₀ : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) : Measurable (gs r t₀ f g) := by
  have h1 : Measurable (fun q : ℝ × Phase => (q.1, uShift (q.1 - t₀) q.2)) := by
    simp only [uShift_apply]; fun_prop
  have h2 := (uG_measurable r hf hg).comp h1
  exact h2

lemma balance_path {p t₀ T t r : ℝ} {f g : ℝ → Phase → ℝ} {f₀ g₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hg : IsSolution 1 p t₀ (Icc t₀ T) g g₀) (ht : t ∈ Icc t₀ T) :
    ∀ᵐ z : Phase ∂volume, uW r (uShift (t - t₀) z).1 *
        (ang (uShift (t - t₀) z).2 ^ 2 * |f t (uShift (t - t₀) z) - g t (uShift (t - t₀) z)|) -
        uW r z.1 * (ang z.2 ^ 2 * |f t₀ z - g t₀ z|) = ∫ s in Ioc t₀ t, gs r t₀ f g (s, z) := by
  filter_upwards [hf.mild, hg.mild] with z hfm hgm
  have hsub : ∀ {s : ℝ}, s ∈ Icc t₀ t → s ∈ Icc t₀ T := fun hs => ⟨hs.1, hs.2.trans ht.2⟩
  let D : ℝ → ℝ := fun s => f s (z.1 + (s - t₀) * z.2 0, z.2) - g s (z.1 + (s - t₀) * z.2 0, z.2)
  let q : ℝ → ℝ := fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 -
    Q (fun w => g s (z.1 + (s - t₀) * z.2 0, w)) z.2
  let w : ℝ → ℝ := fun s => uW r (z.1 + (s - t₀) * z.2 0)
  let w' : ℝ → ℝ := fun s => uW' r (z.1 + (s - t₀) * z.2 0) * z.2 0
  have hq : IntervalIntegrable q volume t₀ t := (hfm t ht).1.sub (hgm t ht).1
  have hz0 : ((z.1 + (t₀ - t₀) * z.2 0, z.2) : Phase) = z := by simp
  have hD0 : D t₀ = f t₀ z - g t₀ z := by simp only [D]; rw [hz0]
  have hD : ∀ s ∈ Icc t₀ t, D s = D t₀ + ∫ τ in t₀..s, q τ := by
    intro s hs
    have h1 := hfm s (hsub hs)
    have h2 := hgm s (hsub hs)
    have h3 : (∫ τ in t₀..s, q τ) = (∫ τ in t₀..s, Q (fun w => f τ (z.1 + (τ - t₀) * z.2 0, w)) z.2) -
        ∫ τ in t₀..s, Q (fun w => g τ (z.1 + (τ - t₀) * z.2 0, w)) z.2 := intervalIntegral.integral_sub h1.1 h2.1
    rw [hD0, h3]
    simp only [D]
    rw [h1.2, h2.2]
    ring
  have hw'c : Continuous w' := ((uW'_continuous r).comp (by fun_prop)).mul continuous_const
  have hw : ∀ s ∈ Icc t₀ t, w s = w t₀ + ∫ τ in t₀..s, w' τ := by
    intro s _
    have hd : ∀ τ ∈ uIcc t₀ s, HasDerivAt w (w' τ) τ := by
      intro τ _
      have h1 : HasDerivAt (fun τ : ℝ => z.1 + (τ - t₀) * z.2 0) (z.2 0) τ := by
        have h2 := (((hasDerivAt_id τ).sub_const t₀).mul_const (z.2 0)).const_add z.1
        simpa using h2
      exact (uW_hasDerivAt r _).comp τ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw'c.intervalIntegrable _ _)]
    ring
  have h := char_two ht.1 hq hD (hw'c.intervalIntegrable _ _) hw
  rw [intervalIntegral.integral_of_le ht.1] at h
  have hG : ∀ s, gs r t₀ f g (s, z) = ang z.2 ^ 2 * (sgn0 (D s) * q s * w s + |D s| * w' s) := fun s => rfl
  simp only [hG, integral_const_mul, ← h]
  have hw0 : w t₀ = uW r z.1 := by simp [w]
  rw [hw0, hD0]
  simp only [uShift_apply, D, w]
  ring

lemma x_shift (r a : ℝ) (f g : ℝ → Phase → ℝ) (t : ℝ) :
    uX r f g t = ∫ z : Phase, uW r (uShift a z).1 *
        (ang (uShift a z).2 ^ 2 * |f t (uShift a z) - g t (uShift a z)|) :=
  ((uShift_mp a).integral_comp (uShift a).measurableEmbedding
    (fun z : Phase => uW r z.1 * (ang z.2 ^ 2 * |f t z - g t z|))).symm

lemma gs_integrable {p M t₀ T t r : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ}
    {f₀ g₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hg : IsSolution 1 p t₀ (Icc t₀ T) g g₀)
    (hfb : ∀ s ∈ Icc t₀ T, phaseNorm p (f s) ≤ ENNReal.ofReal M)
    (hgb : ∀ s ∈ Icc t₀ T, phaseNorm p (g s) ≤ ENNReal.ofReal M) (ht : t ∈ Icc t₀ T) :
    Integrable (gs r t₀ f g) ((volume.restrict (Ioc t₀ t)).prod volume) := by
  have hm := gs_measurable r t₀ hf.meas hg.meas
  have hfin : ENNReal.ofReal (r * Real.pi) * uKc p M < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (uKc_lt_top hp)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [MeasureTheory.lintegral_prod _ hm.eNorm.aemeasurable]
  have hle : (∫⁻ s in Ioc t₀ t, ∫⁻ z : Phase, ‖gs r t₀ f g (s, z)‖ₑ) ≤
      ∫⁻ _ in Ioc t₀ t, ENNReal.ofReal (r * Real.pi) * uKc p M := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 := (uG_lintegral (r := r) hp hM hr hf.meas hg.meas (hf.nonneg s hs') (hg.nonneg s hs')
      (hfb s hs') (hgb s hs')).2
    have h2 := (uShift_mp (s - t₀)).lintegral_comp (uG_measurable_slice r s hf.meas hg.meas).eNorm
    exact h2.le.trans h1
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hfin measure_Ioc_lt_top

lemma x_le {p M t₀ T t r : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) {f g : ℝ → Phase → ℝ} {f₀ g₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hg : IsSolution 1 p t₀ (Icc t₀ T) g g₀)
    (hfb : ∀ s ∈ Icc t₀ T, phaseNorm p (f s) ≤ ENNReal.ofReal M)
    (hgb : ∀ s ∈ Icc t₀ T, phaseNorm p (g s) ≤ ENNReal.ofReal M) (ht : t ∈ Icc t₀ T) :
    uX r f g t ≤ (uX r f g t₀ + (2 * M * Real.pi * uTail p r) * (T - t₀)) +
      (4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * ∫ s in t₀..t, uX r f g s := by
  have hGi := gs_integrable (r := r) hp hM hr hf hg hfb hgb ht
  have he0 : 0 ≤ 2 * M * Real.pi * uTail p r := by
    have := uTail_nonneg p r
    have := Real.pi_pos
    positivity
  have h00 : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hX : uX r f g t - uX r f g t₀ = ∫ s in Ioc t₀ t, ∫ z : Phase, gs r t₀ f g (s, z) := by
    have i1 := (uX_integrable (r := r) hp hM hr hf.meas hg.meas (hfb t ht) (hgb t ht)).1
    have i2 := (uX_integrable (r := r) hp hM hr hf.meas hg.meas (hfb t₀ h00) (hgb t₀ h00)).1
    have i1' := ((uShift_mp (t - t₀)).integrable_comp_emb (uShift (t - t₀)).measurableEmbedding).mpr i1
    have e := integral_congr_ae (balance_path (r := r) hf hg ht)
    rw [← integral_prod_symm _ hGi, integral_prod _ hGi] at e
    rw [← e, x_shift r (t - t₀)]
    exact (integral_sub i1' i2).symm
  have hXii : IntervalIntegrable (uX r f g) volume t₀ t := by
    refine uniq_ii (uX_measurable r hf.meas hg.meas)
      (C := (r * Real.pi) * (2 * M * ∫ v : Vec3, ang v ^ (-(p - 2)))) ht.1 fun s hs => ?_
    have hs' : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 := (uX_integrable (r := r) hp hM hr hf.meas hg.meas (hfb s hs') (hgb s hs')).2
    rw [abs_of_nonneg h1.1]; exact h1.2
  have hXi : Integrable (uX r f g) (volume.restrict (Ioc t₀ t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hXii
  have hci : Integrable (fun _ : ℝ => 2 * M * Real.pi * uTail p r) (volume.restrict (Ioc t₀ t)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hle : (∫ s in Ioc t₀ t, ∫ z : Phase, gs r t₀ f g (s, z)) ≤
      ∫ s in Ioc t₀ t, ((4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * uX r f g s +
        2 * M * Real.pi * uTail p r) := by
    refine integral_mono_ae hGi.integral_prod_left ((hXi.const_mul _).add hci) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 := uG_integral (r := r) hp hM hr hf.meas hg.meas (hf.nonneg s hs') (hg.nonneg s hs')
      (hfb s hs') (hgb s hs')
    have h2 := (uShift_mp (s - t₀)).integral_comp (uShift (s - t₀)).measurableEmbedding (uG r f g s)
    exact h2.le.trans h1
  rw [← hX] at hle
  rw [intervalIntegral.integral_of_le ht.1]
  rw [integral_add (hXi.const_mul _) hci, integral_const_mul, setIntegral_const, smul_eq_mul] at hle
  have hvol : volume.real (Ioc t₀ t) = t - t₀ := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1])]
  rw [hvol] at hle
  have h3 : (t - t₀) * (2 * M * Real.pi * uTail p r) ≤ (T - t₀) * (2 * M * Real.pi * uTail p r) :=
    mul_le_mul_of_nonneg_right (by linarith [ht.2]) he0
  linarith

/-- The gas in equilibrium is a solution. -/
lemma eq_solution (p : ℝ) : IsSolution 1 p 0 (Ici 0) (fun _ => eqGas 1 0 1) (eqGas 1 0 1) := by
  have h := const_solution (p := p) (ε := 1) (t₀ := 0) (S := restState 1 1) one_pos one_pos
  have e : (fun z : Phase => (restState 1 1).gas z.2) = eqGas 1 0 1 := by
    funext z; rw [restState_gas]; rfl
  rw [e] at h
  exact h

lemma tail_le (p : ℝ) (hp : 6 < p) (r : ℝ) : uTail p r ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) :=
  setIntegral_le_integral (integrable_ang_rpow_neg (by linarith : 3 < p - 3))
    (Eventually.of_forall fun v => Real.rpow_nonneg (ang_pos v).le _)

/-- The weighted excess on bounded time intervals. -/
theorem local_control {p : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) (T : ℝ) (hT : 0 ≤ T) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, Measurable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f t z - eqGas 1 0 1 z)) ∧
      ∀ n : ℕ, (∫⁻ z in {z : Phase | |z.1| ≤ (n : ℝ)},
        ‖(1 + ‖z.2‖ ^ 2) * (f t z - eqGas 1 0 1 z)‖ₑ) ≤ ENNReal.ofReal B := by
  have hf' : IsSolution 1 p 0 (Icc 0 T) f f₀ := Global.isSolution_mono Icc_subset_Ici_self hf
  let g : ℝ → Phase → ℝ := fun _ => eqGas 1 0 1
  have hg : IsSolution 1 p 0 (Icc 0 T) g (eqGas 1 0 1) := Global.isSolution_mono Icc_subset_Ici_self (eq_solution p)
  obtain ⟨W₁, hW₁⟩ := hf'.bounded T ⟨hT, le_rfl⟩
  obtain ⟨W₂, hW₂⟩ := hg.bounded T ⟨hT, le_rfl⟩
  obtain ⟨M, hM, hM₁, hM₂⟩ : ∃ M : ℝ, 0 ≤ M ∧ W₁ ≤ M ∧ W₂ ≤ M :=
    ⟨max 0 (max W₁ W₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hfb : ∀ s ∈ Icc 0 T, phaseNorm p (f s) ≤ ENNReal.ofReal M := fun s hs =>
    (hW₁ s hs).trans (ENNReal.ofReal_le_ofReal hM₁)
  have hgb : ∀ s ∈ Icc 0 T, phaseNorm p (g s) ≤ ENNReal.ofReal M := fun s hs =>
    (hW₂ s hs).trans (ENNReal.ofReal_le_ofReal hM₂)
  have hI3 : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hI2 : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 2)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  obtain ⟨A, hA, hA0⟩ : ∃ A : ℝ, A = 4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1 ∧ 0 ≤ A :=
    ⟨_, rfl, by positivity⟩
  have hpi := Real.pi_pos
  let N := ∫ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)‖
  have hN : 0 ≤ N := integral_nonneg fun z => norm_nonneg _
  let K := N + (2 * M * Real.pi * ∫ v : Vec3, ang v ^ (-(p - 3))) * T
  have hK : 0 ≤ K := by positivity
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hW1 : ∀ r x : ℝ, uW r x ≤ 1 := fun r x => by
    unfold uW; exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x / r)])
  have hw : ∀ (s : ℝ) (z : Phase), ang z.2 ^ 2 * |f s z - g s z| = ‖(1 + ‖z.2‖ ^ 2) * (f s z - eqGas 1 0 1 z)‖ := fun s z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖z.2‖ ^ 2), ang_sq]
  -- the datum
  have hstart : ∀ r : ℝ, 1 ≤ r → uX r f g 0 ≤ N := by
    intro r hr
    have i1 := (uX_integrable (r := r) hp hM hr hf'.meas hg.meas (hfb 0 h00) (hgb 0 h00)).1
    refine integral_mono_ae i1 hi.norm ?_
    filter_upwards [hf'.init] with z hz
    rw [hw 0 z, hz]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW1 r z.1)
  -- the bound for each radius
  have hbound : ∀ r : ℝ, 1 ≤ r → ∀ t ∈ Icc 0 T, uX r f g t ≤ K * Real.exp (A * T) := by
    intro r hr t ht
    have htail := uTail_nonneg p r
    refine (uniq_gronwall (B := (r * Real.pi) * (2 * M * ∫ v : Vec3, ang v ^ (-(p - 2)))) hT (by positivity) hA0
      hK (uX_measurable r hf'.meas hg.meas) (fun s hs => ?_) (fun s hs => ?_) t ht).trans ?_
    · exact (uX_integrable (r := r) hp hM hr hf'.meas hg.meas (hfb s hs) (hgb s hs)).2
    · refine (x_le hp hM hr hf' hg hfb hgb hs).trans ?_
      rw [← hA]
      have h1 : 2 * M * Real.pi * uTail p r ≤ 2 * M * Real.pi * ∫ v : Vec3, ang v ^ (-(p - 3)) :=
        mul_le_mul_of_nonneg_left (tail_le p hp r) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hT
      have h3 := hstart r hr
      simp only [K, sub_zero]
      linarith
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA0)) hK
  refine ⟨2 * (K * Real.exp (A * T)), by positivity, fun t ht => ?_⟩
  have hmt : Measurable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f t z - eqGas 1 0 1 z)) :=
    (by fun_prop : Measurable fun z : Phase => 1 + ‖z.2‖ ^ 2).mul
      ((measurable_curry_left hf'.meas t).sub (measurable_curry_left hg.meas t))
  refine ⟨hmt, fun n => ?_⟩
  let r : ℝ := max 1 (n : ℝ)
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  obtain ⟨i1, _, _⟩ := uX_integrable (r := r) (s := t) hp hM hr hf'.meas hg.meas (hfb t ht) (hgb t ht)
  have hS : MeasurableSet {z : Phase | |z.1| ≤ (n : ℝ)} := measurableSet_le measurable_fst.abs measurable_const
  calc (∫⁻ z in {z : Phase | |z.1| ≤ (n : ℝ)}, ‖(1 + ‖z.2‖ ^ 2) * (f t z - eqGas 1 0 1 z)‖ₑ)
      ≤ ∫⁻ z in {z : Phase | |z.1| ≤ (n : ℝ)}, ENNReal.ofReal (2 * (uW r z.1 * (ang z.2 ^ 2 * |f t z - g t z|))) := by
        refine setLIntegral_mono' hS fun z hz => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← hw t z]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 / 2 ≤ uW r z.1 := by
          unfold uW
          rw [one_div]
          refine inv_anti₀ (by positivity) ?_
          have h2 : |z.1 / r| ≤ 1 := by
            rw [abs_div, abs_of_pos hr0, div_le_one hr0]
            exact le_trans hz (le_max_right _ _)
          have h3 : (z.1 / r) ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
          linarith
        have h4 : 0 ≤ ang z.2 ^ 2 * |f t z - g t z| := by positivity
        nlinarith
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (2 * (uW r z.1 * (ang z.2 ^ 2 * |f t z - g t z|))) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * uX r f g t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (i1.const_mul 2) (Eventually.of_forall fun z =>
          mul_nonneg two_pos.le (mul_nonneg (uW_pos r z.1).le (by positivity))), integral_const_mul]
        rfl
    _ ≤ ENNReal.ofReal (2 * (K * Real.exp (A * T))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbound r hr t ht) two_pos.le)

end DiffusionWaves.GM
