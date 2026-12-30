-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxE

public import DiffusionWaves.Kinetic.GasLeFluidAuxF

import Mathlib.Tactic

@[expose] public section

/-!
# The integrals of the derivatives of the smooth part

The integrals over all times are bounded, and the integrals over time intervals of the length one are bounded by the energy at a good time.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

/-- The densities at one time, integrated over the space. -/
noncomputable def EN (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, nn 0 (Tc a T g s r x)) + (∫⁻ x, pG a T g 1 r x) + ∫⁻ x, nn 0 (Dg a T g 2 r x)

/-- An integral of `nn 1` is bounded by the integral of `psq 1`. -/
lemma time_le {u v : ℝ} (huv : u ≤ v) {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (hf : (∫⁻ r in Icc u v, ∫⁻ x, nn 1 (h r x)) < ⊤) :
    (∫⁻ r in Icc u v, ∫⁻ x, nn 1 (h r x)) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ * ENNReal.ofReal (∫ r in u..v, psq 1 (h r)) := by
  have hnm := SplitAux.nuM_meas
  have hn1 := SplitAux.nu1_pos
  have hn0 := SplitAux.nu0_pos
  set F : ℝ × Phase → ℝ := fun q => nuM q.2.2 ^ 1 * h q.1 q.2.1 q.2.2 ^ 2 with hF
  have mF : Measurable F := ((hnm.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).pow_const 1).mul (hh.pow_const 2)
  have F0 : ∀ q, 0 ≤ F q := fun q => by have := SplitAux.nuM_pos q.2.2; positivity
  have slice : ∀ r, (∫⁻ z : Phase, ENNReal.ofReal (F (r, z))) = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (F (r, (x, v))) := fun r => by
    have m1 : Measurable fun z : Phase => ENNReal.ofReal (F (r, z)) := (mF.comp measurable_prodMk_left).ennreal_ofReal
    change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (F (r, z)) ∂(volume.prod volume)) = _
    rw [lintegral_prod _ m1.aemeasurable]
  have iF : Integrable F ((volume.restrict (Icc u v)).prod volume) := by
    refine ⟨mF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall F0), lintegral_prod _ mF.ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g := fun r => ENNReal.ofReal SplitAux.nu1 * ∫⁻ x, nn 1 (h r x)) fun r => ?_) ?_
    · beta_reduce
      rw [slice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      unfold nn
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v => ?_
      rw [← ENNReal.ofReal_mul hn1.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := SplitAux.nuM_le v
      simp only [hF, pow_one]
      rw [← mul_assoc]
      gcongr
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  have e1 : ∫ r in u..v, psq 1 (h r) = ∫ q, F q ∂((volume.restrict (Icc u v)).prod volume) := by
    rw [integral_prod _ iF, intervalIntegral.integral_of_le huv, integral_Icc_eq_integral_Ioc]
    rfl
  rw [e1, ofReal_integral_eq_lintegral_ofReal iF (Eventually.of_forall F0), lintegral_prod _ mF.ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun r => ?_
  rw [slice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := SplitAux.nu0_ang v
  simp only [hF, pow_one]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← div_eq_inv_mul, le_div_iff₀ hn0]
  linarith

lemma li3 {μ : Measure ℝ} {A B D : ℝ → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ x, (A x + B x + D x) ∂μ = (∫⁻ x, A x ∂μ) + (∫⁻ x, B x ∂μ) + ∫⁻ x, D x ∂μ := by
  have h1 : ∫⁻ x, (A x + B x + D x) ∂μ = (∫⁻ x, (A x + B x) ∂μ) + ∫⁻ x, D x ∂μ := lintegral_add_left (hA.add hB) D
  rw [h1, lintegral_add_left hA]

lemma li2 {μ : Measure ℝ} {A B : ℝ → ℝ≥0∞} {P : ℝ≥0∞} (hA : Measurable A) (hP : P ≠ ⊤) :
    ∫⁻ x, (2 * A x + 2 * (P * B x)) ∂μ = 2 * (∫⁻ x, A x ∂μ) + 2 * (P * ∫⁻ x, B x ∂μ) := by
  have h1 : ∫⁻ x, (2 * A x + 2 * (P * B x)) ∂μ = (∫⁻ x, 2 * A x ∂μ) + ∫⁻ x, 2 * (P * B x) ∂μ := lintegral_add_left (hA.const_mul 2) _
  rw [h1, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ hP]

lemma dbl3 {I : Set ℝ} {A B D R : ℝ → ℝ → ℝ≥0∞} {N : ℝ≥0∞} (hN : N ≠ ⊤) (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B))
    (h : ∀ r x, R r x ≤ N * (A r x + B r x + D r x)) :
    (∫⁻ r in I, ∫⁻ x, R r x) ≤ N * ((∫⁻ r in I, ∫⁻ x, A r x) + (∫⁻ r in I, ∫⁻ x, B r x) + ∫⁻ r in I, ∫⁻ x, D r x) := by
  have nA : ∀ r, Measurable (A r) := fun r => mA.comp measurable_prodMk_left
  have nB : ∀ r, Measurable (B r) := fun r => mB.comp measurable_prodMk_left
  have iA : Measurable fun r => ∫⁻ x, A r x := mA.lintegral_prod_right'
  have iB : Measurable fun r => ∫⁻ x, B r x := mB.lintegral_prod_right'
  rw [← li3 iA iB, ← lintegral_const_mul' _ _ hN]
  refine lintegral_mono fun r => ?_
  beta_reduce
  rw [← li3 (nA r) (nB r), ← lintegral_const_mul' _ _ hN]
  exact lintegral_mono fun x => h r x

lemma dbl2 {I : Set ℝ} {A B R : ℝ → ℝ → ℝ≥0∞} {P : ℝ≥0∞} (hP : P ≠ ⊤) (mA : Measurable (Function.uncurry A))
    (h : ∀ r x, R r x ≤ 2 * A r x + 2 * (P * B r x)) :
    (∫⁻ r in I, ∫⁻ x, R r x) ≤ 2 * (∫⁻ r in I, ∫⁻ x, A r x) + 2 * (P * ∫⁻ r in I, ∫⁻ x, B r x) := by
  have nA : ∀ r, Measurable (A r) := fun r => mA.comp measurable_prodMk_left
  have iA : Measurable fun r => ∫⁻ x, A r x := mA.lintegral_prod_right'
  rw [← li2 iA hP]
  refine lintegral_mono fun r => ?_
  beta_reduce
  rw [← li2 (nA r) hP]
  exact lintegral_mono fun x => h r x

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

/-- The rough part after a time. -/
lemma rough_tail (hS : Split p γ C ε a b f d₁ g s) (hγ : 0 < γ) {u v : ℝ} (hu : a ≤ u) (hv : v < b) :
    (∫⁻ r in Icc u v, roughSq p d₁ r) ≤ ENNReal.ofReal (C * Real.exp (-(2 * γ * (u - a)))) := by
  have h1 : (∫⁻ r in Icc u v, roughSq p d₁ r) ≤ ENNReal.ofReal (Real.exp (-(2 * γ * (u - a)))) *
      ∫⁻ t in Ico a b, ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * roughSq p d₁ t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Icc fun r hr => ?_).trans (lintegral_mono_set (t := Ico a b) fun r hr => ⟨hu.trans hr.1, hr.2.trans_lt hv⟩)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    have := hr.1
    nlinarith
  refine h1.trans ((mul_le_mul_right hS.rough_sq _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

lemma pS_rough (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) {r : ℝ} (hr : r ∈ Icc a T) :
    (∫⁻ x, pS a T s r x) ≤ ENNReal.ofReal C * roughSq p d₁ r := by
  have hr' : r ∈ Ico a b := ⟨hr.1, hr.2.trans_lt hT.2⟩
  have h2 := hS.s_sq 0 (by norm_num) r hr'
  simp only [Function.iterate_zero, id] at h2
  refine le_trans (le_of_eq ?_) h2
  have ms : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal (s r z.1 z.2 ^ 2) :=
    ((hS.meas_s.comp (by fun_prop : Measurable fun z : Phase => (r, z))).pow_const 2).ennreal_ofReal
  change _ = ∫⁻ z : ℝ × Vec3, ENNReal.ofReal (s r z.1 z.2 ^ 2) ∂(volume.prod volume)
  rw [lintegral_prod _ ms.aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold pS nn
  refine lintegral_congr fun v => ?_
  rw [Dg_mem hr, pow_zero, one_mul]
  rfl

lemma pR_rough (hS : Split p γ C ε a b f d₁ g s) (T : ℝ) (r : ℝ) : (∫⁻ x, pR p a T d₁ r x) ≤ roughSq p d₁ r := by
  have m1 : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ r z ^ 2) := by
    have h1 : Measurable fun z : Phase => d₁ r z := hS.meas_d₁.comp (by fun_prop : Measurable fun z : Phase => (r, z))
    have h2 := FB.measurable_ang
    fun_prop
  change _ ≤ ∫⁻ z : ℝ × Vec3, ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ r z ^ 2) ∂(volume.prod volume)
  rw [lintegral_prod _ m1.aemeasurable]
  refine lintegral_mono fun x => ?_
  unfold pR
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have := ang_pos v
  unfold dc
  by_cases h : r ∈ Icc a T
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- The `L²` norm of a derivative at one time. -/
lemma nn_psq (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) {r : ℝ} (hr : r ∈ Icc a T) (j : ℕ) :
    (∫⁻ x, nn 0 (Dg a T g j r x)) = ENNReal.ofReal (psq 0 (dX^[j] (g r))) := by
  have hi := (psq_zero_le hS ⟨hr.1, hr.2.trans_lt hT.2⟩ j).1
  unfold psq
  simp only [pow_zero, one_mul]
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => sq_nonneg _)]
  have ms : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal ((dX^[j] (g r)) z.1 z.2 ^ 2) := by
    have h1 : Measurable fun z : Phase => Dg a T g j r z.1 z.2 := (Dg_jm hS hT j).comp (by fun_prop : Measurable fun z : Phase => (r, z))
    have e : (fun z : Phase => Dg a T g j r z.1 z.2) = fun z => (dX^[j] (g r)) z.1 z.2 := by funext z; rw [Dg_mem hr]
    rw [e] at h1
    exact (h1.pow_const 2).ennreal_ofReal
  change _ = ∫⁻ z : ℝ × Vec3, ENNReal.ofReal ((dX^[j] (g r)) z.1 z.2 ^ 2) ∂(volume.prod volume)
  rw [lintegral_prod _ ms.aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold nn
  refine lintegral_congr fun v => ?_
  rw [Dg_mem hr, pow_zero, one_mul]

set_option maxHeartbeats 1000000 in
/-- The integral over a time interval in terms of the parts that the energy estimates control. -/
lemma en_parts : ∃ M ≥ (1 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → 0 < γ → 0 ≤ C → ∀ T ∈ Ico a b, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ T →
      (∫⁻ r in Icc u v, EN a T g s r) ≤ ENNReal.ofReal M * ((∫⁻ r in Icc u v, ∫⁻ x, nn 0 (Dg a T g 1 r x)) +
        ENNReal.ofReal (∫ r in u..v, (psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
              psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v))) + ENNReal.ofReal C * ∫⁻ r in Icc u v, roughSq p d₁ r) := by
  obtain ⟨N, hN, hTT⟩ := TT_nn
  obtain ⟨P, hP, hPr⟩ := nn1_Proj
  have hn0 := SplitAux.nu0_pos
  set ι := ENNReal.ofReal SplitAux.nu0⁻¹ with hι
  have hιt : ι ≠ ⊤ := ENNReal.ofReal_ne_top
  set M₀ : ℝ≥0∞ := (N * ι + N + N) + (2 * ι + 2 * P) + ι with hM₀
  have hMt : M₀ ≠ ⊤ := by
    simp only [hM₀, ne_eq, ENNReal.add_eq_top, not_or]
    exact ⟨⟨⟨⟨ENNReal.mul_ne_top hN hιt, hN⟩, hN⟩, ENNReal.mul_ne_top (by norm_num) hιt, ENNReal.mul_ne_top (by norm_num) hP⟩, hιt⟩
  refine ⟨M₀.toReal + 1, by linarith [ENNReal.toReal_nonneg (a := M₀)], fun {p γ C ε a b f d₁ g s} hS hγ hC T hT u v hu huv hv => ?_⟩
  have hMle : M₀ ≤ ENNReal.ofReal (M₀.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hMt]; exact le_self_add
  have sub : Icc u v ⊆ Icc a T := Icc_subset_Icc hu hv
  obtain ⟨i2, iW, iT⟩ := five_int hS hT hγ hC
  have haT := hT.1
  have isub : ∀ {F : ℝ → ℝ}, IntervalIntegrable F volume a T → IntervalIntegrable F volume u v := fun hF =>
    hF.mono_set (by rw [uIcc_of_le huv, uIcc_of_le haT]; exact Icc_subset_Icc hu hv)
  have mem : ∀ r ∈ uIcc u v, r ∈ Icc a T := fun r hr => by rw [uIcc_of_le huv] at hr; exact sub hr
  have j1 := Dg_jm hS hT 1
  have j2 := Dg_jm hS hT 2
  have jT := Tc_jm hS hT
  have hsub : ∀ {h : ℝ → ℝ → Vec3 → ℝ}, Jm h → Jm fun r x v => h r x v - Proj (h r x) v := fun hh => Measurable.sub hh (jm_Proj hh)
  have pg1 : ∀ r x, Pg 0 (Dg a T g 1 r x) := fun r x => by obtain ⟨B, hB⟩ := Dg_dc hS hT 1; exact (hB r x).pg
  have pT1 : ∀ r x, Pg 1 (Tc a T g s r x) := fun r x => Tc_pg hS hT hγ hC r x
  have fin : ∀ {Q : ℝ → ℝ≥0∞}, (∫⁻ r in Icc a T, Q r) < ⊤ → (∫⁻ r in Icc u v, Q r) < ⊤ := fun h => (lintegral_mono_set sub).trans_lt h
  have f2 : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (Dg a T g 2 r x)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun r => lintegral_mono fun x => nn_mono (by norm_num) _) (tame_fin hS hT 2)
  have f1 : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (Dg a T g 1 r x)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun r => lintegral_mono fun x => nn_mono (by norm_num) _) (tame_fin hS hT 1)
  have fW := orth_fin j1 pg1 f1
  have fT := orth_fin jT pT1 (T_fin hS hT hγ hC)
  -- the three integrals in terms of the norms
  set X₂ := ∫ r in u..v, psq 1 (dX^[2] (g r)) with hX₂
  set XW := ∫ r in u..v, psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) with hXW
  set XT := ∫ r in u..v, psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v) with hXT
  have k2 : (∫⁻ r in Icc u v, ∫⁻ x, nn 1 (Dg a T g 2 r x)) ≤ ι * ENNReal.ofReal X₂ := by
    refine (time_le huv j2 (fin f2)).trans (le_of_eq ?_)
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have : Dg a T g 2 r = dX^[2] (g r) := by funext x; exact Dg_mem (mem r hr) 2 x
    simp only [this]
  have kW : (∫⁻ r in Icc u v, ∫⁻ x, nn 1 (fun v => Dg a T g 1 r x v - Proj (Dg a T g 1 r x) v)) ≤ ι * ENNReal.ofReal XW := by
    refine (time_le huv (hsub j1) (fin fW)).trans (le_of_eq ?_)
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have : Dg a T g 1 r = dX (g r) := by funext x; exact Dg_mem (mem r hr) 1 x
    simp only [this]
  have kT : (∫⁻ r in Icc u v, ∫⁻ x, nn 1 (fun v => Tc a T g s r x v - Proj (Tc a T g s r x) v)) ≤ ι * ENNReal.ofReal XT := by
    refine (time_le huv (hsub jT) (fin fT)).trans (le_of_eq ?_)
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have : Tc a T g s r = gT g s r := by
      funext x v
      unfold Tc TT ee gT
      rw [Dg_mem (mem r hr), Dg_mem (mem r hr), Dg_mem (mem r hr)]
      rfl
    simp only [this]
  have n2 : 0 ≤ X₂ := intervalIntegral.integral_nonneg huv fun r _ => psq_nonneg _ _
  have nW : 0 ≤ XW := intervalIntegral.integral_nonneg huv fun r _ => psq_nonneg _ _
  have nT : 0 ≤ XT := intervalIntegral.integral_nonneg huv fun r _ => psq_nonneg _ _
  have esum : ∫ r in u..v, (psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
      psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) = X₂ + XW + XT := by
    have iW1 : IntervalIntegrable (fun r => psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v)) volume u v := isub (iW 1)
    rw [intervalIntegral.integral_add ((isub (i2 2)).add iW1) (isub iT), intervalIntegral.integral_add (isub (i2 2)) iW1]
  rw [esum]
  set Y := ENNReal.ofReal (X₂ + XW + XT) with hY
  have y2 : ENNReal.ofReal X₂ ≤ Y := ENNReal.ofReal_le_ofReal (by linarith)
  have yW : ENNReal.ofReal XW ≤ Y := ENNReal.ofReal_le_ofReal (by linarith)
  have yT : ENNReal.ofReal XT ≤ Y := ENNReal.ofReal_le_ofReal (by linarith)
  set D := ∫⁻ r in Icc u v, ∫⁻ x, nn 0 (Dg a T g 1 r x) with hD
  set R := ENNReal.ofReal C * ∫⁻ r in Icc u v, roughSq p d₁ r with hR
  have mm0 : ∀ {h : ℝ → ℝ → Vec3 → ℝ} (m : ℕ), Jm h → Measurable (Function.uncurry fun r x => nn m (h r x)) := fun m hh => jm_nn hh m
  have mi : ∀ {Q : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry Q) → Measurable fun r => ∫⁻ x, Q r x := fun h => h.lintegral_prod_right'
  have kS : (∫⁻ r in Icc u v, ∫⁻ x, pS a T s r x) ≤ R := by
    rw [hR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Icc fun r hr => pS_rough hS hT (sub hr)
  -- the three densities
  have b1 : (∫⁻ r in Icc u v, ∫⁻ x, nn 0 (Tc a T g s r x)) ≤ N * (ι * Y + D + R) := by
    have hp : ∀ r x, nn 0 (Tc a T g s r x) ≤ N * (nn 1 (fun v => Tc a T g s r x v - Proj (Tc a T g s r x) v) + nn 0 (Dg a T g 1 r x) + pS a T s r x) := by
      intro r x
      obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
      refine ((hTT B₀ _ _ _ (h0 r x) (pg1 r x) (Ds_pg hS hT hγ hC r x)).2).trans (mul_le_mul_right ?_ _)
      exact add_le_add (add_le_add (nn_mono (by norm_num) _) le_rfl) le_rfl
    have mA := mm0 1 (hsub jT)
    have mB := mm0 0 j1
    refine (dbl3 (A := fun r x => nn 1 (fun v => Tc a T g s r x v - Proj (Tc a T g s r x) v)) (B := fun r x => nn 0 (Dg a T g 1 r x))
      (D := fun r x => pS a T s r x) (R := fun r x => nn 0 (Tc a T g s r x)) hN mA mB hp).trans ?_
    exact mul_le_mul_right (add_le_add (add_le_add (kT.trans (mul_le_mul_right yT _)) le_rfl) kS) _
  have b2 : (∫⁻ r in Icc u v, ∫⁻ x, pG a T g 1 r x) ≤ 2 * (ι * Y) + 2 * (P * D) := by
    have hp : ∀ r x, pG a T g 1 r x ≤ 2 * nn 1 (fun v => Dg a T g 1 r x v - Proj (Dg a T g 1 r x) v) + 2 * (P * nn 0 (Dg a T g 1 r x)) := by
      intro r x
      have h1 := nn_add 1 ((pg1 r x).1.sub (pg_Proj (pg1 r x)).1) (pg_Proj (pg1 r x)).1
      have e : (fun v => (Dg a T g 1 r x v - Proj (Dg a T g 1 r x) v) + Proj (Dg a T g 1 r x) v) = Dg a T g 1 r x := by funext v; ring
      simp only [Pi.sub_apply] at h1
      rw [e] at h1
      exact h1.trans (add_le_add le_rfl (mul_le_mul_right (hPr 0 _ (pg1 r x)) _))
    have mA := mm0 1 (hsub j1)
    refine (dbl2 (A := fun r x => nn 1 (fun v => Dg a T g 1 r x v - Proj (Dg a T g 1 r x) v)) (B := fun r x => nn 0 (Dg a T g 1 r x))
      (R := fun r x => pG a T g 1 r x) hP mA hp).trans ?_
    exact add_le_add (mul_le_mul_right (kW.trans (mul_le_mul_right yW _)) _) le_rfl
  have b3 : (∫⁻ r in Icc u v, ∫⁻ x, nn 0 (Dg a T g 2 r x)) ≤ ι * Y :=
    (lintegral_mono fun r => lintegral_mono fun x => nn_mono (by norm_num) _).trans (k2.trans (mul_le_mul_right y2 _))
  have hEN : (∫⁻ r in Icc u v, EN a T g s r) = (∫⁻ r in Icc u v, ∫⁻ x, nn 0 (Tc a T g s r x)) + (∫⁻ r in Icc u v, ∫⁻ x, pG a T g 1 r x) +
      ∫⁻ r in Icc u v, ∫⁻ x, nn 0 (Dg a T g 2 r x) := by
    unfold EN
    have m1 : Measurable fun r => ∫⁻ x, nn 0 (Tc a T g s r x) := mi (mm0 0 jT)
    have m2 : Measurable fun r => ∫⁻ x, pG a T g 1 r x := mi (mm0 1 j1)
    exact li3 m1 m2
  rw [hEN]
  calc _ ≤ N * (ι * Y + D + R) + (2 * (ι * Y) + 2 * (P * D)) + ι * Y := add_le_add (add_le_add b1 b2) b3
    _ ≤ M₀ * (D + Y + R) := by
        have e : N * (ι * Y + D + R) + (2 * (ι * Y) + 2 * (P * D)) + ι * Y = (N * ι + 2 * ι + ι) * Y + (N + 2 * P) * D + N * R := by ring
        have e2 : M₀ * (D + Y + R) = M₀ * Y + M₀ * D + M₀ * R := by ring
        rw [e, e2]
        have a1 : N * ι + 2 * ι + ι ≤ M₀ := by
          have : M₀ = (N * ι + 2 * ι + ι) + (N + N + 2 * P) := by rw [hM₀]; ring
          rw [this]; exact le_self_add
        have a2 : N + 2 * P ≤ M₀ := by
          have : M₀ = (N + 2 * P) + (N * ι + N + 2 * ι + ι) := by rw [hM₀]; ring
          rw [this]; exact le_self_add
        have a3 : N ≤ M₀ := by
          have : M₀ = N + (N * ι + N + 2 * ι + 2 * P + ι) := by rw [hM₀]; ring
          rw [this]; exact le_self_add
        gcongr
    _ ≤ _ := mul_le_mul_left hMle _

set_option maxHeartbeats 1000000 in
/-- **The integrals of the densities.** -/
theorem en_bounds {CE c₂ C : ℝ} (hCE : 1 ≤ CE) (hC : 0 ≤ C) : ∃ K ≥ (1 : ℝ), ∀ {p γ ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → EB CE c₂ γ a b g s → 0 < γ → ∀ T ∈ Ico a b,
      ((∀ t ∈ Icc a T, ∀ x, vsq 1 (g t x) ≤ 1) → (∫⁻ r in Icc a T, EN a T g s r) ≤ ENNReal.ofReal K) ∧
      ∀ t₀ ∈ Icc a T, ∀ n : ℝ, (∀ t ∈ Icc t₀ T, ∀ x, vsq 1 (g t x) ≤ n ^ 2) → ∀ t ∈ Icc (t₀ + 1) T,
        (∫⁻ r in Icc (t - 1) t, EN a T g s r) ≤ ENNReal.ofReal (K * (E1 g s t₀ + n ^ 2 + Real.exp (-(γ * (t₀ - a))))) := by
  obtain ⟨M, hM, hp⟩ := en_parts
  have hn0 := SplitAux.nu0_pos
  set K := M * (SplitAux.nu0⁻¹ * CE + CE * (2 * CE + 1) + C * C + 2 * CE * CE + 2 * CE) with hK
  have hKn : 1 ≤ K := by
    have h1 : 0 ≤ SplitAux.nu0⁻¹ * CE + C * C + 2 * CE * CE + CE * (2 * CE + 1) := by positivity
    have h2 : 1 ≤ SplitAux.nu0⁻¹ * CE + CE * (2 * CE + 1) + C * C + 2 * CE * CE + 2 * CE := by linarith
    rw [hK]; nlinarith
  refine ⟨K, hKn, fun {p γ ε a b f d₁ g s} hS hE hγ T hT => ?_⟩
  have haT := hT.1
  have haa : a ∈ Ico a b := ⟨le_rfl, haT.trans_lt hT.2⟩
  obtain ⟨hD, hDle⟩ := hE.tot T hT
  obtain ⟨i2, iW, iT⟩ := five_int hS hT hγ hC
  have E1n : ∀ t, 0 ≤ E1 g s t := fun t => add_nonneg (add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)) (psq_nonneg _ _)
  have E2n : ∀ t, 0 ≤ E2 g t := fun t => add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)
  set WW : ℝ → ℝ := fun r => psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
    psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v) with hWW
  have WWn : ∀ r, 0 ≤ WW r := fun r => add_nonneg (add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)) (psq_nonneg _ _)
  have iWW : IntervalIntegrable WW volume a T := ((i2 2).add (iW 1)).add iT
  constructor
  · intro hn
    have h1 := (hE.loc a haa T ⟨haT, hT.2⟩ 1 (by simpa using hn)).1 a ⟨le_rfl, haT⟩
    have hm : mBar c₂ a g a = 1 := by unfold mBar; simp
    have h2 := hE.bar a haa
    rw [hm, mul_one] at h2
    have h3 : ∫ r in a..T, WW r ≤ CE * (2 * CE + 1) := by
      have h4 : CE * (E1 g s a + 1 ^ 2 * (∫ r in a..T, Del g r) + Real.exp (-(γ * (a - a)))) ≤ CE * (2 * CE + 1) := by
        have h5 : Real.exp (-(γ * (a - a))) = 1 := by simp
        rw [h5]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith [E2n a]
      linarith [E1n a]
    refine (hp hS hγ hC T hT a T le_rfl haT le_rfl).trans ?_
    have h5 : (∫⁻ r in Icc a T, ∫⁻ x, nn 0 (Dg a T g 1 r x)) ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * CE) := by
      refine (lintegral_mono fun r => lintegral_mono fun x => nn_mono (n := 1) (by norm_num) _).trans ?_
      refine (time_le haT (Dg_jm hS hT 1) (lt_of_le_of_lt (lintegral_mono fun r => lintegral_mono fun x => nn_mono (by norm_num) _)
        (tame_fin hS hT 1))).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hDle) (by positivity))
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le haT] at hr
      have : Dg a T g 1 r = dX (g r) := by funext x; exact Dg_mem hr 1 x
      simp only [this]; rfl
    have h6 : (∫⁻ r in Icc a T, roughSq p d₁ r) ≤ ENNReal.ofReal C := by
      refine (rough_tail hS hγ le_rfl hT.2).trans (le_of_eq ?_); simp
    calc _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (SplitAux.nu0⁻¹ * CE) + ENNReal.ofReal (CE * (2 * CE + 1)) + ENNReal.ofReal C * ENNReal.ofReal C) := by
          gcongr
      _ = ENNReal.ofReal (M * (SplitAux.nu0⁻¹ * CE + CE * (2 * CE + 1) + C * C)) := by
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by linarith)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by linarith))
          have : 0 ≤ 2 * CE * CE + 2 * CE := by positivity
          linarith
  · intro t₀ ht₀ n hn t ht
    have ht₀b : t₀ ∈ Ico a b := ⟨ht₀.1, ht₀.2.trans_lt hT.2⟩
    have l1 := (hE.loc t₀ ht₀b T ⟨ht₀.2, hT.2⟩ n hn).1
    set τ := Real.exp (-(γ * (t₀ - a))) with hτ
    have hτ0 : 0 < τ := Real.exp_pos _
    set X := E1 g s t₀ + n ^ 2 + τ with hX
    have hX0 : 0 ≤ X := add_nonneg (add_nonneg (E1n _) (sq_nonneg n)) hτ0.le
    have hDl : ∫ r in t₀..T, Del g r ≤ CE := by
      refine le_trans ?_ hDle
      exact intervalIntegral.integral_mono_interval ht₀.1 ht₀.2 le_rfl (Eventually.of_forall fun r => psq_nonneg _ _) hD
    have hr : CE * (E1 g s t₀ + n ^ 2 * (∫ r in t₀..T, Del g r) + τ) ≤ CE * CE * X := by
      have h1 : n ^ 2 * (∫ r in t₀..T, Del g r) ≤ n ^ 2 * CE := mul_le_mul_of_nonneg_left hDl (sq_nonneg n)
      have h2 : E1 g s t₀ + n ^ 2 * (∫ r in t₀..T, Del g r) + τ ≤ CE * X := by
        rw [hX]; nlinarith [E1n t₀]
      calc _ ≤ CE * (CE * X) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    have iWs : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ T → IntervalIntegrable WW volume u v := fun hu huv hv =>
      iWW.mono_set (by rw [uIcc_of_le huv, uIcc_of_le haT]; exact Icc_subset_Icc hu hv)
    have hW0 : 0 ≤ ∫ r in t₀..T, WW r := intervalIntegral.integral_nonneg ht₀.2 fun r _ => WWn r
    have hE1 : ∀ r ∈ Icc t₀ T, E1 g s r ≤ CE * CE * X := fun r hr' => by linarith [l1 r hr']
    have hWl : ∫ r in t₀..T, WW r ≤ CE * CE * X := by linarith [l1 t₀ ⟨le_rfl, ht₀.2⟩, E1n t₀]
    have ht1 : t₀ ≤ t - 1 := by linarith [ht.1]
    have hat : a ≤ t - 1 := ht₀.1.trans ht1
    refine (hp hS hγ hC T hT (t - 1) t hat (by linarith) ht.2).trans ?_
    have h3 : ∫ r in (t - 1)..t, WW r ≤ CE * CE * X := by
      refine le_trans ?_ hWl
      exact intervalIntegral.integral_mono_interval ht1 (by linarith) ht.2 (Eventually.of_forall fun r => WWn r) (iWs ht₀.1 ht₀.2 le_rfl)
    have h5 : (∫⁻ r in Icc (t - 1) t, ∫⁻ x, nn 0 (Dg a T g 1 r x)) ≤ ENNReal.ofReal (CE * CE * X) := by
      calc _ ≤ ∫⁻ _ in Icc (t - 1) t, ENNReal.ofReal (CE * CE * X) := by
            refine setLIntegral_mono' measurableSet_Icc fun r hr' => ?_
            rw [nn_psq hS hT ⟨hat.trans hr'.1, hr'.2.trans ht.2⟩ 1]
            refine ENNReal.ofReal_le_ofReal ?_
            have h6 := hE1 r ⟨ht1.trans hr'.1, hr'.2.trans ht.2⟩
            have h7 : psq 0 (dX (g r)) ≤ E1 g s r := by unfold E1; linarith [psq_nonneg 0 (dX^[2] (g r)), psq_nonneg 0 (gT g s r)]
            exact h7.trans h6
        _ = _ := by simp
    have h6 : (∫⁻ r in Icc (t - 1) t, roughSq p d₁ r) ≤ ENNReal.ofReal (C * X) := by
      refine (rough_tail hS hγ hat (ht.2.trans_lt hT.2)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
      have h7 : Real.exp (-(2 * γ * (t - 1 - a))) ≤ τ := by
        rw [hτ]; refine Real.exp_le_exp.mpr ?_
        have h8 : 0 ≤ t₀ - a := by linarith [ht₀.1]
        have h9 : t₀ - a ≤ t - 1 - a := by linarith
        nlinarith
      refine h7.trans ?_
      have h8 := E1n t₀
      have h9 := sq_nonneg n
      linarith
    calc _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (CE * CE * X) + ENNReal.ofReal (CE * CE * X) + ENNReal.ofReal C * ENNReal.ofReal (C * X)) := by
          gcongr
      _ = ENNReal.ofReal (M * (CE * CE * X + CE * CE * X + C * (C * X))) := by
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by linarith)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : K * X = M * ((SplitAux.nu0⁻¹ * CE + CE * (2 * CE + 1) + C * C + 2 * CE * CE + 2 * CE) * X) := by rw [hK]; ring
          rw [e]
          have h7 : 0 ≤ (SplitAux.nu0⁻¹ * CE + CE * (2 * CE + 1) + 2 * CE) * X := by positivity
          have h8 : CE * CE * X + CE * CE * X + C * (C * X) ≤ (SplitAux.nu0⁻¹ * CE + CE * (2 * CE + 1) + C * C + 2 * CE * CE + 2 * CE) * X := by
            linarith
          exact mul_le_mul_of_nonneg_left h8 (le_trans zero_le_one hM)

end DiffusionWaves.FB.GL
