-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxG

import Mathlib.Tactic

@[expose] public section

/-!
# The orthogonal part dies out in time, at almost every point
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The projection as a linear function of the moments. -/
lemma Proj_lin {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (v : Vec3) : Proj h v = sM v * (5 / 2 - ‖v‖ ^ 2 / 2) * mg h 0 + sM v * v 0 * mg h 1 +
    sM v * v 1 * mg h 2 + sM v * v 2 * mg h 3 + sM v * (‖v‖ ^ 2 / 6 - 1 / 2) * mg h 4 := by
  rw [Proj_eq H]
  simp [LinInv.inv, pd]; ring

/-- The orthogonal part. -/
noncomputable def ot (h : ℝ → ℝ → Vec3 → ℝ) (r x : ℝ) (v : Vec3) : ℝ := h r x v - Proj (h r x) v

lemma ot_jm {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) : Jm (ot h) := Measurable.sub hh (jm_Proj hh)

lemma int_ang6 : Integrable fun v : Vec3 => (ang v ^ 3)⁻¹ * (ang v ^ 3)⁻¹ := by
  refine (int_ang_inv (k := 6) (by norm_num)).congr (Eventually.of_forall fun v => ?_)
  have := (ang_pos v).ne'
  field_simp

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

/-- The orthogonal part of the derivative in time decays in `v`. -/
lemma HH_le (H : CitedInputs) (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ r x v, |ot (Tc a T g s) r x v| ≤ K * (ang v ^ 3)⁻¹ := by
  obtain ⟨CE, hCE, hE⟩ := ee_decay H
  obtain ⟨B₀, h0⟩ := Dg_dc hS hT 0
  obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
  obtain ⟨Kp, hKp, hKs⟩ := sM_bd 5
  have p0 := (h0 0 0).nonneg
  have p1 := (h1 0 0).nonneg
  choose Km hKm using fun k : Fin 9 => mgT_le hS hT hγ hC k
  set S := |Km 0| + |Km 1| + |Km 2| + |Km 3| + |Km 4| with hSd
  refine ⟨CE * B₀ + CE * B₀ * B₀ + C * (1 + C) ^ 4 + B₁ + 4 * S * Kp, by positivity, fun r x v => ?_⟩
  have hv := ang_pos v
  have hv1 := one_le_ang v
  have hsv := sM_pos v
  have hi : 0 < (ang v ^ 3)⁻¹ := by positivity
  have h43 : (ang v ^ 4)⁻¹ ≤ (ang v ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hv1 (by norm_num))
  obtain ⟨a1, a2⟩ := hE B₀ B₀ _ _ (h0 r x) (h0 r x) v
  have a3 : |Dg a T s 0 r x v| ≤ C * (1 + C) ^ 4 * (ang v ^ 3)⁻¹ := by
    by_cases hr : r ∈ Icc a T
    · rw [Dg_mem hr]
      have := s_wt hS hC hγ le_rfl (s₁ := r) (t := r) ⟨hr.1, hr.2.trans_lt hT.2⟩ x v
      rw [wt4_eq] at this
      refine this.trans ?_
      have he : Real.exp (-(γ * (r - a))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      calc _ ≤ C * (1 + C) ^ 4 * 1 * (ang v ^ 3)⁻¹ := by gcongr
        _ = _ := by ring
    · rw [Dg_notMem hr, abs_zero]; positivity
  have a4 : |v 0 * Dg a T g 1 r x v| ≤ B₁ * (ang v ^ 3)⁻¹ := by
    rw [abs_mul]
    calc _ ≤ ang v * (B₁ * (ang v ^ 4)⁻¹) := mul_le_mul (co_le v 0) ((h1 r x).bd v) (abs_nonneg _) hv.le
      _ = _ := by field_simp
  have a5 : |Proj (Tc a T g s r x) v| ≤ 4 * S * Kp * (ang v ^ 3)⁻¹ := by
    refine (Proj_abs (Tc_pg hS hT hγ hC r x) v).trans ?_
    have b1 : ∀ k, |mg (Tc a T g s r x) k| ≤ |Km k| := fun k => (hKm k r x).trans (le_abs_self _)
    have b2 : sM v * ang v ^ 2 ≤ Kp * (ang v ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc _ = ang v ^ 5 * sM v := by ring
        _ ≤ Kp := hKs v
    calc _ ≤ 4 * S * (Kp * (ang v ^ 3)⁻¹) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num)) b2 (by positivity) (by positivity)
          rw [hSd]; linarith [b1 0, b1 1, b1 2, b1 3, b1 4]
      _ = _ := by ring
  have e : ot (Tc a T g s) r x v = Lop (Dg a T g 0 r x) v + Gam (Dg a T g 0 r x) (Dg a T g 0 r x) v + Dg a T s 0 r x v - v 0 * Dg a T g 1 r x v -
      Proj (Tc a T g s r x) v := by
    change TT (Dg a T g 0 r x) (Dg a T g 1 r x) (Dg a T s 0 r x) v - Proj (Tc a T g s r x) v = _
    unfold TT ee; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
  calc _ ≤ CE * B₀ * (ang v ^ 3)⁻¹ + CE * B₀ * B₀ * (ang v ^ 3)⁻¹ + C * (1 + C) ^ 4 * (ang v ^ 3)⁻¹ + B₁ * (ang v ^ 3)⁻¹ + 4 * S * Kp * (ang v ^ 3)⁻¹ := by
        linarith
    _ = _ := by ring

/-- The integral of a sum of five products. -/
lemma int_five {a r : ℝ} (α : Fin 5 → ℝ) {m : Fin 5 → ℝ → ℝ} (h : ∀ k, IntervalIntegrable (m k) volume a r) :
    IntervalIntegrable (fun z => α 0 * m 0 z + α 1 * m 1 z + α 2 * m 2 z + α 3 * m 3 z + α 4 * m 4 z) volume a r ∧
      ∫ z in a..r, (α 0 * m 0 z + α 1 * m 1 z + α 2 * m 2 z + α 3 * m 3 z + α 4 * m 4 z) =
        α 0 * (∫ z in a..r, m 0 z) + α 1 * (∫ z in a..r, m 1 z) + α 2 * (∫ z in a..r, m 2 z) + α 3 * (∫ z in a..r, m 3 z) + α 4 * ∫ z in a..r, m 4 z := by
  have c := fun k => (h k).const_mul (α k)
  refine ⟨(((c 0).add (c 1)).add (c 2)).add (c 3) |>.add (c 4), ?_⟩
  rw [intervalIntegral.integral_add ((((c 0).add (c 1)).add (c 2)).add (c 3)) (c 4), intervalIntegral.integral_add (((c 0).add (c 1)).add (c 2)) (c 3),
    intervalIntegral.integral_add ((c 0).add (c 1)) (c 2), intervalIntegral.integral_add (c 0) (c 1)]
  simp only [intervalIntegral.integral_const_mul]

/-- A measurable bounded function is integrable on bounded intervals. -/
lemma int_of_bdd {F : ℝ → ℝ} {M a r : ℝ} (hF : Measurable F) (hM : ∀ z, |F z| ≤ M) : IntervalIntegrable F volume a r := by
  rw [intervalIntegrable_iff]
  exact Integrable.mono' (g := fun _ => M) (integrableOn_const (by simp [uIoc])) hF.aestronglyMeasurable (Eventually.of_forall hM)

/-- The orthogonal part of an integral in time. -/
lemma ot_of_int {Φ : ℝ → ℝ → Vec3 → ℝ} {ψ : Vec3 → ℝ} {k : ℕ} {a r x : ℝ} (hΦ : ∀ z, Pg k (Φ z x)) {k' : ℕ} (hψ : Pg k' ψ) {v : Vec3}
    (iT : IntervalIntegrable (fun z => Φ z x v) volume a r) (im : ∀ k : Fin 9, IntervalIntegrable (fun z => mg (Φ z x) k) volume a r)
    (hv : ψ v = ∫ z in a..r, Φ z x v) (h2 : ∀ k : Fin 9, mg ψ k = ∫ z in a..r, mg (Φ z x) k) :
    ψ v - Proj ψ v = ∫ z in a..r, (Φ z x v - Proj (Φ z x) v) := by
  obtain ⟨α, hα⟩ : ∃ α : Fin 5 → ℝ, α = ![sM v * (5 / 2 - ‖v‖ ^ 2 / 2), sM v * v 0, sM v * v 1, sM v * v 2, sM v * (‖v‖ ^ 2 / 6 - 1 / 2)] := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 5 → ℝ → ℝ, m = fun k z => mg (Φ z x) (Fin.castLE (by norm_num) k) := ⟨_, rfl⟩
  have im' : ∀ k, IntervalIntegrable (m k) volume a r := fun k => by rw [hm]; exact im _
  obtain ⟨i5, e5⟩ := int_five α im'
  have e6 : (fun z => Proj (Φ z x) v) = fun z => α 0 * m 0 z + α 1 * m 1 z + α 2 * m 2 z + α 3 * m 3 z + α 4 * m 4 z := by
    funext z; rw [Proj_lin (hΦ z) v, hα, hm]; rfl
  have eP : ∫ z in a..r, Proj (Φ z x) v = Proj ψ v := by
    rw [e6, e5, Proj_lin hψ v, h2 0, h2 1, h2 2, h2 3, h2 4, hα, hm]; rfl
  have iP : IntervalIntegrable (fun z => Proj (Φ z x) v) volume a r := by rw [e6]; exact i5
  rw [intervalIntegral.integral_sub iT iP, eP, hv]

/-- For almost every `x` the orthogonal part is an integral in time. -/
lemma ot_time (H : CitedInputs) (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) {r : ℝ} (hr : r ∈ Icc a T) :
    ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ot (Dg a T g 0) r x v = ∫ z in a..r, ot (Tc a T g s) z x v := by
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  choose Km hKm using fun k : Fin 9 => mgT_le hS hT hγ hC k
  obtain ⟨B, hB⟩ := Dg_dc hS hT 0
  have hpg := Tc_pg hS hT hγ hC
  have jT := Tc_jm hS hT
  have jm := mgT_jm hS hT hγ hC
  have key : ∀ x : ℝ, (∀ᵐ v : Vec3, Dg a T g 0 r x v = ∫ z in a..r, Tc a T g s z x v) → (∀ k : Fin 9, mg (Dg a T g 0 r x) k = ∫ z in a..r, mg (Tc a T g s z x) k) →
      ∀ᵐ v : Vec3, Dg a T g 0 r x v - Proj (Dg a T g 0 r x) v = ∫ z in a..r, (Tc a T g s z x v - Proj (Tc a T g s z x) v) := by
    intro x h1 h2
    have hψ := (hB r x).pg
    have hpx := fun z => hpg z x
    have mx : ∀ k : Fin 9, Measurable fun z : ℝ => mg (Tc a T g s z x) k := fun k => by
      have h3 := jm k
      generalize Tc a T g s = Φ at h3 ⊢
      exact h3.comp (measurable_id.prodMk measurable_const : Measurable fun z : ℝ => (z, x))
    have mv : ∀ v, Measurable fun z : ℝ => Tc a T g s z x v := fun v => by
      have h3 := jT
      generalize Tc a T g s = Φ at h3 ⊢
      exact h3.comp (by fun_prop : Measurable fun z : ℝ => (z, ((x, v) : Phase)))
    have ix : ∀ k : Fin 9, IntervalIntegrable (fun z => mg (Tc a T g s z x) k) volume a r := fun k =>
      int_of_bdd (F := fun z => mg (Tc a T g s z x) k) (mx k) fun z => hKm k z x
    have iv : ∀ v, IntervalIntegrable (fun z => Tc a T g s z x v) volume a r := fun v =>
      int_of_bdd (F := fun z => Tc a T g s z x v) (mv v) fun z => (hb z x v).1
    clear hb hB hKm hpg jT jm
    generalize Tc a T g s = Φ at *
    generalize Dg a T g 0 r x = ψ at *
    exact h1.mono fun v hv => ot_of_int hpx hψ (iv v) ix hv h2
  exact (g_time_ae hS hT hγ hC hr).mp ((gm_time hS hT hγ hC hr).mono fun x h2 h1 => key x h1 h2)

/-- The integral in time, as a measurable function of all variables. -/
noncomputable def II (a : ℝ) (h : ℝ → ℝ → Vec3 → ℝ) (r x : ℝ) (v : Vec3) : ℝ := ∫ z, (if a < z ∧ z ≤ r then h z x v else 0)

lemma II_eq {a : ℝ} (h : ℝ → ℝ → Vec3 → ℝ) {r : ℝ} (hr : a ≤ r) (x : ℝ) (v : Vec3) : II a h r x v = ∫ z in a..r, h z x v := by
  unfold II
  rw [intervalIntegral.integral_of_le hr, ← integral_indicator measurableSet_Ioc]
  simp only [indicator, mem_Ioc]

lemma II_jm (a : ℝ) {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) : Jm (II a h) := by
  have : Measurable fun w : (ℝ × Phase) × ℝ => if a < w.2 ∧ w.2 ≤ w.1.1 then h w.2 w.1.2.1 w.1.2.2 else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
      (hh.comp (by fun_prop : Measurable fun w : (ℝ × Phase) × ℝ => (w.2, ((w.1.2.1, w.1.2.2) : Phase)))) measurable_const
  exact this.stronglyMeasurable.integral_prod_right'.measurable

/-- The same for almost every time at almost every point. -/
lemma ot_time_ae (H : CitedInputs) (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∀ᵐ x : ℝ, ∀ᵐ r : ℝ, r ∈ Icc a T → ∀ᵐ v : Vec3, ot (Dg a T g 0) r x v = II a (ot (Tc a T g s)) r x v := by
  have j1 := ot_jm (Dg_jm hS hT 0)
  have j2 := II_jm a (ot_jm (Tc_jm hS hT))
  set N : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ v, ‖ot (Dg a T g 0) q.1 q.2 v - II a (ot (Tc a T g s)) q.1 q.2 v‖ₑ with hN
  have mN : Measurable N := by
    have : Measurable fun q : (ℝ × ℝ) × Vec3 => ‖ot (Dg a T g 0) q.1.1 q.1.2 q.2 - II a (ot (Tc a T g s)) q.1.1 q.1.2 q.2‖ₑ := (j1.pair.sub j2.pair).eNorm
    exact this.lintegral_prod_right'
  have key : ∀ r x, N (r, x) = 0 ↔ ∀ᵐ v : Vec3, ot (Dg a T g 0) r x v = II a (ot (Tc a T g s)) r x v := fun r x => by
    simp only [hN]
    refine (lintegral_eq_zero_iff (f := fun v => ‖ot (Dg a T g 0) r x v - II a (ot (Tc a T g s)) r x v‖ₑ) ((j1.slice r x).sub (j2.slice r x)).eNorm).trans ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h] with v hv
      simpa [sub_eq_zero] using hv
    · filter_upwards [h] with v hv
      simp [hv]
  have hset : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc a T → N (q.1, q.2) = 0} := by
    have e : {q : ℝ × ℝ | q.1 ∈ Icc a T → N (q.1, q.2) = 0} = {q : ℝ × ℝ | q.1 ∈ Icc a T}ᶜ ∪ {q : ℝ × ℝ | N q = 0} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (measurable_fst measurableSet_Icc : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc a T}).compl.union (mN (measurableSet_singleton 0))
  have h1 : ∀ᵐ r : ℝ, ∀ᵐ x : ℝ, (r ∈ Icc a T → N (r, x) = 0) := Eventually.of_forall fun r => by
    by_cases hr : r ∈ Icc a T
    · filter_upwards [ot_time H hS hT hγ hC hr] with x hx _
      rw [key]
      filter_upwards [hx] with v hv
      rw [hv, II_eq _ hr.1]
    · exact Eventually.of_forall fun x h => absurd h hr
  have h2 := (Measure.ae_ae_comm (p := fun r x => r ∈ Icc a T → N (r, x) = 0) hset).mp h1
  filter_upwards [h2] with x hx
  filter_upwards [hx] with r hr hrT
  exact (key r x).mp (hr hrT)

/-- The change in time of the square of the norm. -/
lemma II_sq {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) {K a T : ℝ} (hK : 0 ≤ K) (hb : ∀ r x v, |h r x v| ≤ K * (ang v ^ 3)⁻¹) (x : ℝ) :
    (∀ r ∈ Icc a T, Integrable fun v => II a h r x v ^ 2) ∧ IntervalIntegrable (fun r => ∫ v, 2 * (II a h r x v * h r x v)) volume a T ∧
    ∀ r₁ r₂, a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T → (∫ v, II a h r₂ x v ^ 2) - (∫ v, II a h r₁ x v ^ 2) = ∫ r in r₁..r₂, ∫ v, 2 * (II a h r x v * h r x v) := by
  have jI := II_jm a hh
  have slt : ∀ v, Measurable fun z : ℝ => h z x v := fun v => hh.comp (by fun_prop : Measurable fun z : ℝ => (z, ((x, v) : Phase)))
  have ih : ∀ v (y z : ℝ), IntervalIntegrable (fun z => h z x v) volume y z := fun v y z => by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (g := fun _ => K * (ang v ^ 3)⁻¹) (integrableOn_const (by simp [uIoc])) (slt v).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z x v)
  have bI : ∀ r ∈ Icc a T, ∀ v, |II a h r x v| ≤ K * (T - a) * (ang v ^ 3)⁻¹ := fun r hr v => by
    have hv := ang_pos v
    rw [II_eq _ hr.1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => h z x v) (C := K * (ang v ^ 3)⁻¹) fun z _ => by rw [Real.norm_eq_abs]; exact hb z x v).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    calc _ ≤ K * (ang v ^ 3)⁻¹ * (T - a) := by gcongr; exact hr.2
      _ = _ := by ring
  have mF : Measurable fun q : ℝ × Vec3 => 2 * (II a h q.1 x q.2 * h q.1 x q.2) :=
    ((jI.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1, ((x, q.2) : Phase)))).mul
      (hh.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1, ((x, q.2) : Phase))))).const_mul 2
  have bF : ∀ r ∈ Icc a T, ∀ v, |2 * (II a h r x v * h r x v)| ≤ 2 * K * (K * (T - a)) * ((ang v ^ 3)⁻¹ * (ang v ^ 3)⁻¹) := fun r hr v => by
    have hv := ang_pos v
    have hTa : 0 ≤ T - a := sub_nonneg.mpr (hr.1.trans hr.2)
    rw [abs_mul, abs_two, abs_mul]
    calc _ ≤ 2 * ((K * (T - a) * (ang v ^ 3)⁻¹) * (K * (ang v ^ 3)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (bI r hr v) (hb r x v) (abs_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have iF : ∀ r₁ r₂, a ≤ r₁ → r₂ ≤ T → Integrable (fun q : ℝ × Vec3 => 2 * (II a h q.1 x q.2 * h q.1 x q.2)) ((volume.restrict (Ioc r₁ r₂)).prod volume) := by
    intro r₁ r₂ h1 h2
    have i0 : Integrable (fun q : ℝ × Vec3 => (2 * K * (K * (T - a))) * ((ang q.2 ^ 3)⁻¹ * (ang q.2 ^ 3)⁻¹)) ((volume.restrict (Ioc r₁ r₂)).prod volume) :=
      Integrable.mul_prod (f := fun _ : ℝ => 2 * K * (K * (T - a))) (g := fun v : Vec3 => (ang v ^ 3)⁻¹ * (ang v ^ 3)⁻¹) (integrable_const _) int_ang6
    refine i0.mono' mF.aestronglyMeasurable ?_
    have h3 : ∀ᵐ q ∂((volume.restrict (Ioc r₁ r₂)).prod (volume : Measure Vec3)), q.1 ∈ Ioc r₁ r₂ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h3] with q hq
    exact bF q.1 ⟨h1.trans hq.1.le, hq.2.trans h2⟩ q.2
  refine ⟨fun r hr => ?_, ?_, fun r₁ r₂ h1 h12 h2 => ?_⟩
  · refine (int_ang6.const_mul ((K * (T - a)) ^ 2)).mono' ((jI.slice r x).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    calc _ ≤ (K * (T - a) * (ang v ^ 3)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (bI r hr v) 2
      _ = _ := by ring
  · by_cases haT : a ≤ T
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haT]
      exact (iF a T le_rfl le_rfl).integral_prod_left
    · push Not at haT
      have : IntervalIntegrable (fun r => ∫ v, 2 * (II a h r x v * h r x v)) volume T a := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haT.le]
        refine (integrable_zero ℝ ℝ _).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have h0 : ∀ v, II a h r x v = 0 := fun v => by
          have h1 : ∀ z : ℝ, ¬(a < z ∧ z ≤ r) := fun z h2 => absurd (h2.1.trans_le (h2.2.trans hr.2)) (lt_irrefl a)
          simp [II, h1]
        simp [h0]
      exact this.symm
  · have i2 : ∀ r ∈ Icc a T, Integrable fun v => II a h r x v ^ 2 := fun r hr => by
      refine (int_ang6.const_mul ((K * (T - a)) ^ 2)).mono' ((jI.slice r x).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      calc _ ≤ (K * (T - a) * (ang v ^ 3)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (bI r hr v) 2
        _ = _ := by ring
    rw [← integral_sub (i2 r₂ ⟨h1.trans h12, h2⟩) (i2 r₁ ⟨h1, h12.trans h2⟩), intervalIntegral.integral_of_le h12, integral_integral_swap (iF r₁ r₂ h1 h2)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have h3 := sq_ac (φ := fun r => II a h r x v) (ih v a T) (fun t ht => II_eq _ ht.1 x v) h1 h12 h2
    beta_reduce at h3 ⊢
    rw [h3, intervalIntegral.integral_of_le h12]

end Kin

end DiffusionWaves.GF
