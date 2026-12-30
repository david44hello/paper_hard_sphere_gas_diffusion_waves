-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxD

public import DiffusionWaves.Kinetic.FluidBoundsAuxQ

import Mathlib.Tactic

@[expose] public section

/-!
# The dissipation is integrable in time
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The projection at a point in terms of the moments. -/
lemma Proj_abs {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) :
    |Proj h v| ≤ 4 * (|mg h 0| + |mg h 1| + |mg h 2| + |mg h 3| + |mg h 4|) * (sM v * ang v ^ 2) := by
  have h1 := one_le_ang v
  have hsv := sM_pos v
  have hav := ang_pos v
  have hp : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
  have hp1 : ang v ≤ ang v ^ 2 := by nlinarith
  set s := |mg h 0| + |mg h 1| + |mg h 2| + |mg h 3| + |mg h 4| with hsd
  have h0 := abs_nonneg (mg h 0)
  have hm1 := abs_nonneg (mg h 1)
  have hm2 := abs_nonneg (mg h 2)
  have hm3 := abs_nonneg (mg h 3)
  have hm4 := abs_nonneg (mg h 4)
  have hb : |LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v| ≤ 4 * s * ang v ^ 2 := by
    have e : LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v =
        mg h 0 * (5 / 2) - mg h 4 * (1 / 2) + (mg h 1 * v 0 + mg h 2 * v 1 + mg h 3 * v 2) +
          (mg h 4 * (1 / 6) - mg h 0 * (1 / 2)) * ‖v‖ ^ 2 := by simp [LinInv.inv, pd]; ring
    rw [e]
    have c1 := abs_le.mp (abs_mul_le' (le_refl |mg h 1|) (co_le v 0))
    have c2 := abs_le.mp (abs_mul_le' (le_refl |mg h 2|) (co_le v 1))
    have c3 := abs_le.mp (abs_mul_le' (le_refl |mg h 3|) (co_le v 2))
    have hq : |‖v‖ ^ 2| ≤ ang v ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; exact nsq_le v
    have c4 := abs_le.mp (abs_mul_le' (le_refl |mg h 4|) hq)
    have c5 := abs_le.mp (abs_mul_le' (le_refl |mg h 0|) hq)
    have d0 := abs_le.mp (le_refl |mg h 0|)
    have d4 := abs_le.mp (le_refl |mg h 4|)
    have p0 := mul_le_mul_of_nonneg_left hp h0
    have p4 := mul_le_mul_of_nonneg_left hp hm4
    have p1 := mul_le_mul_of_nonneg_left hp1 hm1
    have p2 := mul_le_mul_of_nonneg_left hp1 hm2
    have p3 := mul_le_mul_of_nonneg_left hp1 hm3
    have q1 : 0 ≤ |mg h 1| * ang v ^ 2 := by positivity
    have q2 : 0 ≤ |mg h 2| * ang v ^ 2 := by positivity
    have q3 : 0 ≤ |mg h 3| * ang v ^ 2 := by positivity
    have q4 : 0 ≤ |mg h 4| * ang v ^ 2 := by positivity
    have q0 : 0 ≤ |mg h 0| * ang v ^ 2 := by positivity
    rw [hsd, abs_le]
    constructor <;> nlinarith
  rw [Proj_eq H, abs_mul, abs_of_pos hsv]
  calc _ ≤ sM v * (4 * s * ang v ^ 2) := by gcongr
    _ = _ := by ring

/-- The projection is bounded in the weighted spaces. -/
lemma nn1_Proj : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → nn 1 (Proj h) ≤ C * nn 0 h := by
  obtain ⟨M, hM, hmg⟩ := mg_sq
  have hf : nn 1 (fun v => sM v * ang v ^ 2) < ⊤ := Pg.nn (k := 2) ⟨BoltzmannRelaxation.measurable_ang.pow_const 2, 1, fun v => by
    rw [one_mul, abs_of_pos (pow_pos (ang_pos v) 2)]⟩ 1
  refine ⟨80 * nn 1 (fun v => sM v * ang v ^ 2) * (5 * M), ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne) (ENNReal.mul_ne_top (by norm_num) hM),
    fun k h H => ?_⟩
  set S := |mg h 0| + |mg h 1| + |mg h 2| + |mg h 3| + |mg h 4| with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 : nn 1 (Proj h) ≤ nn 1 fun v => 4 * S * (sM v * ang v ^ 2) := nn_le fun v => by
    have := sM_pos v
    rw [abs_of_nonneg (by have := ang_pos v; positivity : 0 ≤ 4 * S * (sM v * ang v ^ 2))]
    exact Proj_abs H v
  rw [nn_smul] at h1
  have h2 : (4 * S) ^ 2 ≤ 80 * m5 h := by
    unfold m5
    rw [← sq_abs (mg h 0), ← sq_abs (mg h 1), ← sq_abs (mg h 2), ← sq_abs (mg h 3), ← sq_abs (mg h 4), hS]
    nlinarith [sq_nonneg (|mg h 0| - |mg h 1|), sq_nonneg (|mg h 0| - |mg h 2|), sq_nonneg (|mg h 0| - |mg h 3|),
      sq_nonneg (|mg h 0| - |mg h 4|), sq_nonneg (|mg h 1| - |mg h 2|), sq_nonneg (|mg h 1| - |mg h 3|),
      sq_nonneg (|mg h 1| - |mg h 4|), sq_nonneg (|mg h 2| - |mg h 3|), sq_nonneg (|mg h 2| - |mg h 4|),
      sq_nonneg (|mg h 3| - |mg h 4|)]
  have h3 : ENNReal.ofReal (m5 h) ≤ 5 * M * nn 0 h := by
    unfold m5
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    calc _ ≤ M * nn 0 h + M * nn 0 h + M * nn 0 h + M * nn 0 h + M * nn 0 h := by
          gcongr <;> exact hmg h H.1 _
      _ = _ := by ring
  have h80 : (80 : ℝ≥0∞) = ENNReal.ofReal 80 := by norm_num
  calc _ ≤ ENNReal.ofReal ((4 * S) ^ 2) * nn 1 (fun v => sM v * ang v ^ 2) := h1
    _ ≤ (80 * (5 * M * nn 0 h)) * nn 1 (fun v => sM v * ang v ^ 2) := by
        gcongr
        refine (ENNReal.ofReal_le_ofReal h2).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ← h80]
        gcongr
    _ = _ := by ring

/-- A finite double integral gives an integrable function of the time. -/
lemma time_psq {a T : ℝ} (haT : a ≤ T) {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (hf : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (h r x)) < ⊤) :
    IntervalIntegrable (fun r => psq 1 (h r)) volume a T := by
  have hnm := SplitAux.nuM_meas
  have hn1 := SplitAux.nu1_pos
  set F : ℝ × Phase → ℝ := fun q => nuM q.2.2 ^ 1 * h q.1 q.2.1 q.2.2 ^ 2 with hF
  have mF : Measurable F := ((hnm.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).pow_const 1).mul (hh.pow_const 2)
  have F0 : ∀ q, 0 ≤ F q := fun q => by have := SplitAux.nuM_pos q.2.2; positivity
  have iF : Integrable F ((volume.restrict (Icc a T)).prod volume) := by
    refine ⟨mF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall F0), lintegral_prod _ mF.ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g := fun r => ENNReal.ofReal SplitAux.nu1 * ∫⁻ x, nn 1 (h r x)) fun r => ?_) ?_
    · have m1 : Measurable fun z : Phase => ENNReal.ofReal (F (r, z)) := (mF.comp measurable_prodMk_left).ennreal_ofReal
      change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (F (r, z)) ∂(volume.prod volume)) ≤ _
      rw [lintegral_prod _ m1.aemeasurable]
      beta_reduce
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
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
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le haT]
  exact iF.integral_prod_left

section Sp

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma tame_fin (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (j : ℕ) : (∫⁻ r in Icc a T, ∫⁻ x, nn 3 (Dg a T g j r x)) < ⊤ := by
  obtain ⟨B, -, hB⟩ := hS.g_tame j T hT
  have hn := SplitAux.nu0_pos
  have hj := Dg_jm hS hT j
  have mF : Measurable fun q : ℝ × Phase => ENNReal.ofReal (ang q.2.2 ^ 3 * Dg a T g j q.1 q.2.1 q.2.2 ^ 2) :=
    (((BoltzmannRelaxation.measurable_ang.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).pow_const 3).mul (hj.pow_const 2)).ennreal_ofReal
  have e : (∫⁻ r in Icc a T, ∫⁻ x, nn 3 (Dg a T g j r x)) =
      ∫⁻ q in Icc a T ×ˢ (univ : Set Phase), ENNReal.ofReal (ang q.2.2 ^ 3 * Dg a T g j q.1 q.2.1 q.2.2 ^ 2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ mF.aemeasurable]
    refine lintegral_congr fun r => ?_
    exact (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3)) (fun z : ℝ × Vec3 => ENNReal.ofReal (ang z.2 ^ 3 * Dg a T g j r z.1 z.2 ^ 2))
      (mF.comp measurable_prodMk_left).aemeasurable).symm
  rw [e]
  have h1 := hB.2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => by have := SplitAux.nuM_pos q.2.2; positivity)] at h1
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Icc.prod MeasurableSet.univ)
    (g := fun q => ENNReal.ofReal (SplitAux.nu0 ^ 3)⁻¹ * ENNReal.ofReal (nuM q.2.2 ^ 3 * (dX^[j] (g q.1)) q.2.1 q.2.2 ^ 2)) fun q hq => ?_) ?_
  · rw [Dg_mem hq.1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := pow_le_pow_left₀ (by have := ang_pos q.2.2; positivity) (SplitAux.nu0_ang q.2.2) 3
    rw [mul_pow] at h2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1

lemma src_fin (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) :
    (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (Dg a T s 0 r x)) < ⊤ := by
  have h1 : (∫⁻ r in Icc a T, roughSq p d₁ r) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ hS.rough_sq
    refine (setLIntegral_mono' measurableSet_Icc (g := fun t => ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * roughSq p d₁ t) fun r hr => ?_).trans
      (lintegral_mono_set fun r hr => ⟨hr.1, hr.2.trans_lt hT.2⟩)
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    have := hr.1
    have : 0 ≤ r - a := by linarith
    positivity
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc (g := fun r => ENNReal.ofReal (1 + C) * (ENNReal.ofReal C * roughSq p d₁ r)) fun r hr => ?_) ?_
  · have hr' : r ∈ Ico a b := ⟨hr.1, hr.2.trans_lt hT.2⟩
    have h2 := hS.s_sq 0 (by norm_num) r hr'
    simp only [Function.iterate_zero, id] at h2
    refine le_trans ?_ (mul_le_mul_right h2 _)
    have ms : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal (s r z.1 z.2 ^ 2) :=
      ((hS.meas_s.comp (by fun_prop : Measurable fun z : Phase => (r, z))).pow_const 2).ennreal_ofReal
    change _ ≤ _ * ∫⁻ z : ℝ × Vec3, ENNReal.ofReal (s r z.1 z.2 ^ 2) ∂(volume.prod volume)
    rw [lintegral_prod _ ms.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    unfold nn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul (by positivity), Dg_mem hr, pow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    change ang v * s r x v ^ 2 ≤ _
    by_cases hv : C ≤ ‖v‖
    · rw [hS.s_supp r x v hv]; simp
    · push Not at hv
      gcongr
      exact SplitAux.ang_le_box hv.le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h1.trans_lt ENNReal.ofReal_lt_top))

/-- `2 x + 2 y` is finite in the double integral. -/
lemma fin_two {a T : ℝ} {P Q R : ℝ → ℝ → ℝ≥0∞} {c d : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ ⊤) (mP : Measurable (Function.uncurry P))
    (hP : (∫⁻ r in Icc a T, ∫⁻ x, P r x) < ⊤) (hQ : (∫⁻ r in Icc a T, ∫⁻ x, Q r x) < ⊤) (h : ∀ r x, R r x ≤ c * P r x + d * Q r x) :
    (∫⁻ r in Icc a T, ∫⁻ x, R r x) < ⊤ := by
  have e : ∀ r, (∫⁻ x, (c * P r x + d * Q r x)) = c * (∫⁻ x, P r x) + d * ∫⁻ x, Q r x := fun r => by
    have m1 : Measurable fun x => P r x := mP.comp measurable_prodMk_left
    rw [lintegral_add_left (m1.const_mul c), lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hd]
  have m2 : Measurable fun r => ∫⁻ x, P r x := mP.lintegral_prod_right'
  refine lt_of_le_of_lt (lintegral_mono fun r => (lintegral_mono (h r)).trans (le_of_eq (e r))) ?_
  rw [lintegral_add_left (m2.const_mul c), lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hd]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hc.lt_top hP, ENNReal.mul_lt_top hd.lt_top hQ⟩

lemma T_fin (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) :
    (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (Tc a T g s r x)) < ⊤ := by
  obtain ⟨CG, hCG, hG⟩ := Gam_sq 2 le_rfl
  obtain ⟨Ks, hKs, hsM⟩ := dc_sM
  obtain ⟨B, hB⟩ := Dg_dc hS hT 0
  have j0 := Dg_jm hS hT 0
  have j1 := Dg_jm hS hT 1
  have js := Ds_jm hS hT
  have hGn : ∀ (A : ℝ) (h₁ h₂ : Vec3 → ℝ), Dc A h₁ → Measurable h₂ → nn 1 (Gam h₁ h₂) ≤ ENNReal.ofReal (CG * A ^ 2) * nn 3 h₂ := fun A h₁ h₂ H₁ m₂ => by
    refine le_trans (le_of_eq ?_) (hG A h₁ h₂ H₁ m₂)
    unfold nn
    refine lintegral_congr fun v => ?_
    have := (ang_pos v).ne'
    congr 1
    rw [div_pow]
    field_simp
    ring
  have two : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- the part without the transport
  have m3 := jm_nn j0 3
  have h0 := tame_fin hS hT 0
  have h1 := tame_fin hS hT 1
  have hs := src_fin hS hT hγ hC
  have hee : ∀ r x, nn 1 (ee (Dg a T g 0 r x)) ≤ (2 * (ENNReal.ofReal (2 ^ 2) * ENNReal.ofReal (CG * Ks ^ 2)) + 2 * ENNReal.ofReal (CG * B ^ 2)) * nn 3 (Dg a T g 0 r x) + 0 * nn 3 (Dg a T g 0 r x) := fun r x => by
    have m := j0.slice r x
    have e : ee (Dg a T g 0 r x) = fun v => 2 * Gam sM (Dg a T g 0 r x) v + Gam (Dg a T g 0 r x) (Dg a T g 0 r x) v := by funext v; unfold ee; rw [FB.Lop_eq]
    rw [e, zero_mul, add_zero]
    refine (nn_add 1 ((measurable_Gam measurable_sM m).const_mul 2) (measurable_Gam m m)).trans ?_
    rw [nn_smul, add_mul, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    · exact hGn Ks _ _ hsM m
    · exact hGn B _ _ (hB r x) m
  have f1 : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (ee (Dg a T g 0 r x))) < ⊤ :=
    fin_two (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top two (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.mul_ne_top two ENNReal.ofReal_ne_top⟩) ENNReal.zero_ne_top m3 h0 h0 hee
  have jee : Jm fun r x => ee (Dg a T g 0 r x) := by
    have hsMj : Jm fun _ _ => sM := measurable_sM.comp (by fun_prop)
    have h1 := jm_Gam hsMj j0
    have h2 := jm_Gam j0 j0
    unfold Jm at *
    unfold ee
    simp only [FB.Lop_eq]
    exact (h1.const_mul 2).add h2
  have f2 : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (fun v => ee (Dg a T g 0 r x) v + Dg a T s 0 r x v)) < ⊤ :=
    fin_two two two (jm_nn jee 1) f1 hs fun r x => nn_add 1 (jee.slice r x) (js.slice r x)
  have jes : Jm fun r x v => ee (Dg a T g 0 r x) v + Dg a T s 0 r x v := Measurable.add jee js
  refine fin_two two two (jm_nn jes 1) f2 h1 fun r x => ?_
  have mD := j1.slice r x
  have e : Tc a T g s r x = fun v => (ee (Dg a T g 0 r x) v + Dg a T s 0 r x v) + -(v 0 * Dg a T g 1 r x v) := by funext v; unfold Tc TT; ring
  rw [e]
  refine (nn_add 1 (jes.slice r x) ((LinInv.measurable_coord 0).mul mD).neg).trans ?_
  gcongr
  unfold nn
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h2 : (v 0) ^ 2 ≤ ang v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (co_le v 0) 2
  have h3 := ang_pos v
  calc ang v ^ 1 * (-(v 0 * Dg a T g 1 r x v)) ^ 2 = ang v * ((v 0) ^ 2 * Dg a T g 1 r x v ^ 2) := by ring
    _ ≤ ang v * (ang v ^ 2 * Dg a T g 1 r x v ^ 2) := by gcongr
    _ = _ := by ring

/-- The orthogonal part is finite too. -/
lemma orth_fin {a T : ℝ} {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) {k : ℕ} (hp : ∀ r x, Pg k (h r x)) (hf : (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (h r x)) < ⊤) :
    (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (fun v => h r x v - Proj (h r x) v)) < ⊤ := by
  obtain ⟨M, hM, hP⟩ := nn1_Proj
  refine fin_two (d := 0) (c := 2 + 2 * M) (ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hM⟩) ENNReal.zero_ne_top (jm_nn hh 1) hf hf fun r x => ?_
  have h1 := nn_add 1 (hp r x).1 ((pg_Proj (hp r x)).1.const_mul (-1))
  have e : (fun v => h r x v - Proj (h r x) v) = fun v => h r x v + (-1) * Proj (h r x) v := by funext v; ring
  rw [e, zero_mul, add_zero]
  refine h1.trans ?_
  rw [nn_smul, add_mul, mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  norm_num
  exact (hP k _ (hp r x)).trans (mul_le_mul_right (nn_mono (by norm_num) _) _)

/-- **The five functions of the time are integrable.** -/
lemma five_int (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) :
    (∀ j, IntervalIntegrable (fun r => psq 1 (dX^[j] (g r))) volume a T) ∧
    (∀ j, IntervalIntegrable (fun r => psq 1 (fun x v => (dX^[j] (g r)) x v - Proj ((dX^[j] (g r)) x) v)) volume a T) ∧
    IntervalIntegrable (fun r => psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) volume a T := by
  have f1 : ∀ j, (∫⁻ r in Icc a T, ∫⁻ x, nn 1 (Dg a T g j r x)) < ⊤ := fun j =>
    lt_of_le_of_lt (lintegral_mono fun r => lintegral_mono fun x => nn_mono (by norm_num) _) (tame_fin hS hT j)
  have mem : ∀ r ∈ uIoc a T, r ∈ Icc a T := fun r hr => by rw [uIoc_of_le hT.1] at hr; exact ⟨hr.1.le, hr.2⟩
  have hsub : ∀ {h : ℝ → ℝ → Vec3 → ℝ}, Jm h → Jm fun r x v => h r x v - Proj (h r x) v := fun hh => Measurable.sub hh (jm_Proj hh)
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · refine (time_psq hT.1 (Dg_jm hS hT j) (f1 j)).congr fun r hr => ?_
    have : Dg a T g j r = dX^[j] (g r) := by funext x; exact Dg_mem (mem r hr) j x
    simp only [this]
  · refine (time_psq hT.1 (hsub (Dg_jm hS hT j)) (orth_fin (Dg_jm hS hT j) (k := 0) (fun r x => ?_) (f1 j))).congr fun r hr => ?_
    · obtain ⟨B, hB⟩ := Dg_dc hS hT j
      exact (hB r x).pg
    · have : Dg a T g j r = dX^[j] (g r) := by funext x; exact Dg_mem (mem r hr) j x
      simp only [this]
  · refine (time_psq hT.1 (hsub (Tc_jm hS hT)) (orth_fin (Tc_jm hS hT) (fun r x => Tc_pg hS hT hγ hC r x) (T_fin hS hT hγ hC))).congr fun r hr => ?_
    have : Tc a T g s r = gT g s r := by
      funext x v
      unfold Tc TT ee gT
      rw [Dg_mem (mem r hr), Dg_mem (mem r hr), Dg_mem (mem r hr)]
      rfl
    simp only [this]

end Sp

end DiffusionWaves.GF
