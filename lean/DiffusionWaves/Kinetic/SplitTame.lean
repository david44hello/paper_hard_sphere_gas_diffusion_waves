-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

@[expose] public section

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A nonnegative function with a finite integral. -/
lemma int_of_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hm : Measurable f) (h0 : ∀ z, 0 ≤ f z) {K : ℝ} (hK : 0 ≤ K)
    (h : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal K) : Integrable f μ ∧ ∫ z, f z ∂μ ≤ K := by
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]; exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK h

lemma le_sq_of_half {x y : ℝ≥0∞} (h : x ^ (1 / 2 : ℝ) ≤ y) : x ≤ y ^ 2 := by
  have h1 := pow_le_pow_left' h 2
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h1

lemma of_sq {m : ℕ} {v : Vec3} (hv : 0 ≤ nuM v) (f : STV → ℝ) (z : STV) : ENNReal.ofReal (nuM v ^ m * f z ^ 2) = rn m v * aE f z ^ 2 := by
  unfold rn aE
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The bounds on bounded time intervals for a function in the image of the Duhamel operator. -/
theorem tame_of_lift {a b l : ℝ} (hl : 0 < l) {u : ZS (wp4 a b (-l))} {q : ZS (wp4' a b (-l))} (hu : ∀ z, ev u z = win a b (duh a (ev q)) z)
    {T : ℝ} (hT : T ∈ Ico a b) : ∃ B : ℝ, (∀ t ∈ Icc a T, (∀ x v, ang v ^ 4 * |ev u (t, x, v)| ≤ B) ∧
      Integrable (fun z : Phase => nuM z.2 ^ 2 * ev u (t, z) ^ 2) volume ∧ ∫ z : Phase, nuM z.2 ^ 2 * ev u (t, z) ^ 2 ≤ B) ∧
      IntegrableOn (fun y : ℝ × Phase => nuM y.2.2 ^ 3 * ev u y ^ 2) (Icc a T ×ˢ univ) volume := by
  have hat := hT.1
  have hum := ev_meas u
  have hqm := aE_meas (ev_meas q)
  have hnm := nuM_meas
  -- the two square means
  have I2u : I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * -l * (z.1 - a))) * (rn 3 z.2.2 * aE (ev u) z ^ 2)) ≤ ENNReal.ofReal ‖u‖ ^ 2 := le_sq_of_half (ev4_L2 u)
  have I2q : I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * -l * (z.1 - a))) * (rn 1 z.2.2 * aE (ev q) z ^ 2)) ≤ ENNReal.ofReal ‖q‖ ^ 2 := le_sq_of_half (ev4'_L2 q)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * l * (T - a)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hone : ∀ r ∈ Icc a T, (1 : ℝ≥0∞) ≤ ENNReal.ofReal E * ENNReal.ofReal (Real.exp (2 * -l * (r - a))) := fun r hr => by
    rw [← ENNReal.ofReal_mul hE0.le, hE, ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [hr.2]))
  -- from the window to the time interval
  have hwin : ∀ (W : STV → ℝ≥0∞), (∫⁻ r in Icc a T, ∫⁻ z : Phase, W (r, z)) ≤
      ENNReal.ofReal E * I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * -l * (z.1 - a))) * W z) := fun W => by
    have hs : Icc a T ⊆ Ico a b := fun r hr => ⟨hr.1, hr.2.trans_lt hT.2⟩
    unfold I2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set hs)
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    dsimp only
    rw [← mul_assoc]
    calc W (r, z) = 1 * W (r, z) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (hone r hr) _
  -- the square mean at one time
  have hsl : ∀ t ∈ Icc a T, (∫⁻ z : Phase, ENNReal.ofReal (nuM z.2 ^ 2 * ev u (t, z) ^ 2)) ≤ ENNReal.ofReal (E * ‖q‖ ^ 2) := fun t ht => by
    have hm : ∀ v, (∫⁻ s in Ici (0 : ℝ), expK v s) ≤ ENNReal.ofReal (nuM v)⁻¹ := fun v => by simpa using mass_nu (le_refl (0 : ℝ)) v
    calc _ ≤ ∫⁻ z : Phase, rn 2 z.2 * duK expK a (aE (ev q)) (t, z) ^ 2 := lintegral_mono fun z => by
          have h1 : aE (ev u) (t, z) ≤ duK expK a (aE (ev q)) (t, z) := by
            unfold aE; rw [hu]; exact (win_abs _ _).trans (duh_abs a _ _)
          rw [of_sq (nuM_pos z.2).le]
          exact mul_le_mul_right (pow_le_pow_left' h1 2) _
      _ ≤ ∫⁻ r in Ioc a t, ∫⁻ z : Phase, rn 2 z.2 * ENNReal.ofReal (nuM z.2)⁻¹ * expK z.2 (t - r) * aE (ev q) (r, z) ^ 2 :=
          duK_slice expK_meas a t hqm (rn_meas 2) (m := fun v => ENNReal.ofReal (nuM v)⁻¹) (by fun_prop) hm
      _ ≤ ∫⁻ r in Ioc a t, ∫⁻ z : Phase, rn 1 z.2 * aE (ev q) (r, z) ^ 2 := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => lintegral_mono fun z => mul_le_mul_left ?_ _
          have hv := nuM_pos z.2
          unfold rn expK
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : Real.exp (-(nuM z.2 * (t - r))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.2])
          have h3 : nuM z.2 ^ 2 * (nuM z.2)⁻¹ = nuM z.2 ^ 1 := by field_simp
          rw [h3]
          exact mul_le_of_le_one_right (by positivity) h2
      _ ≤ ∫⁻ r in Icc a T, ∫⁻ z : Phase, rn 1 z.2 * aE (ev q) (r, z) ^ 2 := lintegral_mono_set fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
      _ ≤ _ := hwin fun z => rn 1 z.2.2 * aE (ev q) z ^ 2
      _ ≤ ENNReal.ofReal E * ENNReal.ofReal ‖q‖ ^ 2 := mul_le_mul_right I2q _
      _ = _ := by rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hE0.le]
  have hB2 : 0 ≤ E * ‖q‖ ^ 2 := by positivity
  have hB1 : 0 ≤ ‖u‖ * Real.exp (l * (T - a)) := by positivity
  refine ⟨‖u‖ * Real.exp (l * (T - a)) + E * ‖q‖ ^ 2, fun t ht => ⟨fun x v => ?_, ?_⟩, ?_⟩
  · have h1 : |ev u (t, x, v)| ≤ ‖u‖ * (Real.exp (-(-l * (t - a))) * wt 4 v) := ev_abs u (t, x, v)
    have h2 : ang v ^ 4 * wt 4 v = 1 := by
      have := wt_cancel 4 v
      rwa [show ang v ^ (4 : ℝ) = ang v ^ 4 by norm_cast] at this
    have h3 : Real.exp (-(-l * (t - a))) ≤ Real.exp (l * (T - a)) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    calc _ ≤ ang v ^ 4 * (‖u‖ * (Real.exp (-(-l * (t - a))) * wt 4 v)) := mul_le_mul_of_nonneg_left h1 (by have := ang_pos v; positivity)
      _ = ‖u‖ * Real.exp (-(-l * (t - a))) * (ang v ^ 4 * wt 4 v) := by ring
      _ ≤ ‖u‖ * Real.exp (l * (T - a)) := by rw [h2, mul_one]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right hB2
  · have hm : Measurable fun z : Phase => nuM z.2 ^ 2 * ev u (t, z) ^ 2 := by
      have := hum.comp (measurable_prodMk_left (x := t) : Measurable fun z : Phase => (t, z))
      exact ((hnm.comp measurable_snd).pow_const 2).mul (this.pow_const 2)
    obtain ⟨h1, h2⟩ := int_of_lint hm (fun z => by positivity) hB2 (hsl t ht)
    exact ⟨h1, h2.trans (le_add_of_nonneg_left hB1)⟩
  · have hm : Measurable fun y : ℝ × Phase => nuM y.2.2 ^ 3 * ev u y ^ 2 :=
      ((hnm.comp (by fun_prop : Measurable fun y : ℝ × Phase => y.2.2)).pow_const 3).mul (hum.pow_const 2)
    refine (int_of_lint (K := E * ‖u‖ ^ 2) hm (fun y => by have := nuM_pos y.2.2; positivity) (by positivity) ?_).1
    have e : (volume : Measure (ℝ × Phase)).restrict (Icc a T ×ˢ univ) = (volume.restrict (Icc a T)).prod (volume : Measure Phase) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    calc _ = ∫⁻ r in Icc a T, ∫⁻ z : Phase, rn 3 z.2 * aE (ev u) (r, z) ^ 2 := lintegral_congr fun r => lintegral_congr fun z => of_sq (nuM_pos z.2).le _ _
      _ ≤ _ := hwin fun z => rn 3 z.2.2 * aE (ev u) z ^ 2
      _ ≤ ENNReal.ofReal E * ENNReal.ofReal ‖u‖ ^ 2 := mul_le_mul_right I2u _
      _ = _ := by rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hE0.le]

end DiffusionWaves.SplitAux
