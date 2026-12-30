-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxN

public import DiffusionWaves.Kinetic.GasQuietAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The decay of the orthogonal part

A smooth solution of `∂_t u + v₁ ∂_x u = 𝓛 u + N` forgets the orthogonal part of its start exponentially fast. What remains is bounded by `N`
and by the conserved moments of `∂_x u`.
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The positive part bounds an integral. -/
lemma ofReal_int_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases h : Integrable f μ
  · have h2 : Integrable (fun x => max (f x) 0) μ := h.pos_part
    have h1 : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ := integral_mono h h2 fun x => le_max_left _ _
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => le_max_right _ _)]
    refine lintegral_congr fun x => ?_
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  · rw [integral_undef h, ENNReal.ofReal_zero]; exact zero_le

/-- `∫∫ ⟨v⟩² A² dv dx`. -/
noncomputable def w2 (A : Phase → ℝ) : ℝ≥0∞ := ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ 2 * A z ^ 2)

lemma mang2 : Measurable fun z : Phase => ang z.2 := FB.measurable_ang.comp measurable_snd

lemma w2_int {A : Phase → ℝ} (hA : Measurable A) (h : w2 A < ⊤) : Integrable fun z : Phase => ang z.2 ^ 2 * A z ^ 2 := by
  refine ⟨((mang2.pow_const 2).mul (hA.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by have := ang_pos z.2; positivity)]
  exact h

lemma ang2_one (v : Vec3) : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)

/-- A pairing in the phase space, with a weight of the size `⟨v⟩²`. -/
lemma w2_pair {A A' w : Phase → ℝ} (hA : Measurable A) (hA' : Measurable A') (hw : Measurable w) (hb : ∀ z, |w z| ≤ ang z.2 ^ 2)
    (h : w2 A < ⊤) (h' : w2 A' < ⊤) : Integrable fun z => A z * (w z * A' z) := by
  refine ((w2_int hA h).add (w2_int hA' h')).mono' (hA.mul (hw.mul hA')).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have h1 := hb z
  have h2 : 0 ≤ ang z.2 ^ 2 := by positivity
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc _ ≤ |A z| * (ang z.2 ^ 2 * |A' z|) := by gcongr
    _ = ang z.2 ^ 2 * (|A z| * |A' z|) := by ring
    _ ≤ ang z.2 ^ 2 * (A z ^ 2 + A' z ^ 2) := by
        gcongr
        rw [← sq_abs (A z), ← sq_abs (A' z)]
        nlinarith [sq_nonneg (|A z| - |A' z|), sq_nonneg (|A z|), sq_nonneg (|A' z|)]
    _ = _ := by ring

/-- A field `u` with `∂_t u = 𝓛 u - v₁ ∂_x u + N` for the times in `[t₀, t₁]`. -/
structure Ev (B K : ℝ) (L : ℝ≥0∞) (t₀ t₁ : ℝ) (u ut ux N : ℝ → ℝ → Vec3 → ℝ) : Prop where
  ju : Jm u
  jt : Jm ut
  jx : Jm ux
  jN : Jm N
  du : ∀ t x, Dc B (u t x)
  dt : ∀ t x, Dc B (ut t x)
  dx : ∀ t x, Dc B (ux t x)
  pN : ∀ t x v, |N t x v| ≤ K * ang v ^ 1
  ht : ∀ t x v, HasDerivAt (fun s => Pp (u s x) v) (Pp (ut t x) v) t
  hx : ∀ t x v, HasDerivAt (fun y => Pp (u t y) v) (Pp (ux t x) v) x
  lt : L < ⊤
  l2 : ∀ t ∈ Icc t₀ t₁, (∫⁻ x, nn 2 (Pp (u t x))) ≤ L ∧ (∫⁻ x, nn 2 (Pp (ut t x))) ≤ L ∧ (∫⁻ x, nn 2 (Pp (ux t x))) ≤ L
  eq : ∀ t ∈ Icc t₀ t₁, ∀ x v, ut t x v = Lop (u t x) v - v 0 * ux t x v + N t x v

lemma jm_Pp {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) : Jm fun t x => Pp (h t x) := hh.sub (jm_Proj hh)

lemma jm_at {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (t : ℝ) : Measurable fun z : Phase => h t z.1 z.2 := hh.comp measurable_prodMk_left

lemma nn_phase {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (m : ℕ) (t : ℝ) :
    (∫⁻ x, nn m (h t x)) = ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ m * h t z.1 z.2 ^ 2) := by
  have h1 : Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ m * h t z.1 z.2 ^ 2) :=
    ((mang2.pow_const m).mul ((jm_at hh t).pow_const 2)).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ h1.aemeasurable]
  rfl

section

variable {B K : ℝ} {L : ℝ≥0∞} {t₀ t₁ : ℝ} {u ut ux N : ℝ → ℝ → Vec3 → ℝ}

/-- The transport of the orthogonal part does not change its norm. -/
lemma Ev.trans (h : Ev B K L t₀ t₁ u ut ux N) {r : ℝ} (hr : r ∈ Icc t₀ t₁) :
    Integrable (fun z : Phase => Pp (u r z.1) z.2 * (z.2 0 * Pp (ux r z.1) z.2)) ∧ ∫ z : Phase, Pp (u r z.1) z.2 * (z.2 0 * Pp (ux r z.1) z.2) = 0 := by
  obtain ⟨l1, -, l3⟩ := h.l2 r hr
  rw [nn_phase (jm_Pp h.ju)] at l1
  rw [nn_phase (jm_Pp h.jx)] at l3
  have f1 : w2 (fun z : Phase => Pp (u r z.1) z.2) < ⊤ := l1.trans_lt h.lt
  have f3 : w2 (fun z : Phase => Pp (ux r z.1) z.2) < ⊤ := l3.trans_lt h.lt
  have m1 := jm_at (jm_Pp h.ju) r
  have m3 := jm_at (jm_Pp h.jx) r
  have mv : Measurable fun z : Phase => z.2 0 := by fun_prop
  have i1 : Integrable (fun z : Phase => Pp (u r z.1) z.2 * (z.2 0 * Pp (ux r z.1) z.2)) := w2_pair m1 m3 mv (fun z =>
    (co_le z.2 0).trans (by nlinarith [one_le_ang z.2])) f1 f3
  have i0 : Integrable (fun z : Phase => Pp (u r z.1) z.2 * (1 * Pp (u r z.1) z.2)) := w2_pair m1 m1 measurable_const (fun z => by
    rw [abs_one]; exact ang2_one z.2) f1 f1
  refine ⟨i1, ?_⟩
  rw [Measure.volume_eq_prod] at i1 i0 ⊢
  rw [integral_prod_symm _ i1]
  have z : ∀ᵐ v : Vec3, ∫ x, Pp (u r x) v * (v 0 * Pp (ux r x) v) = 0 := by
    filter_upwards [i1.prod_left_ae, i0.prod_left_ae] with v h1 h0
    have hd : ∀ x, HasDerivAt (fun x => v 0 / 2 * (Pp (u r x) v * (1 * Pp (u r x) v))) (Pp (u r x) v * (v 0 * Pp (ux r x) v)) x := by
      intro x
      have := (((h.hx r x v).mul (h.hx r x v)).const_mul (v 0 / 2))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · ring
      · simp only [Pi.mul_apply, one_mul]
    exact integral_eq_zero_of_hasDerivAt_of_integrable hd h1 (h0.const_mul _)
  rw [integral_congr_ae z, integral_zero]

/-- **The decay of the orthogonal part.** -/
theorem ev_decay (H : CitedInputs) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {B K : ℝ} {L : ℝ≥0∞} {t₀ t₁ : ℝ} {u ut ux N : ℝ → ℝ → Vec3 → ℝ},
    Ev B K L t₀ t₁ u ut ux N → t₀ ≤ t₁ →
      (∫⁻ x, nn 0 (Pp (u t₁ x))) ≤ ENNReal.ofReal (Real.exp (-(c * (t₁ - t₀)))) * (∫⁻ x, nn 0 (Pp (u t₀ x))) +
        ENNReal.ofReal C * ∫⁻ r in Icc t₀ t₁, ENNReal.ofReal (Real.exp (-(c * (t₁ - r)))) * ∫⁻ x, (ni (N r x) + ENNReal.ofReal (m5 (ux r x))) := by
  obtain ⟨c, hc, C, hC, hv⟩ := vel_diss H
  refine ⟨c, hc, C, hC, fun {B K L t₀ t₁ u ut ux N} h h01 => ?_⟩
  set P : ℝ → Phase → ℝ := fun r z => Pp (u r z.1) z.2 with hP
  set Pt : ℝ → Phase → ℝ := fun r z => Pp (ut r z.1) z.2 with hPt
  set Px : ℝ → Phase → ℝ := fun r z => Pp (ux r z.1) z.2 with hPx
  set e : ℝ → ℝ := fun r => Real.exp (-(c * (t₁ - r))) with he
  have e0 : ∀ r, 0 < e r := fun r => Real.exp_pos _
  have me : Measurable e := by simp only [he]; fun_prop
  have mP : Measurable (Function.uncurry P) := jm_Pp h.ju
  have mPt : Measurable (Function.uncurry Pt) := jm_Pp h.jt
  have mP1 : ∀ r, Measurable (P r) := fun r => jm_at (jm_Pp h.ju) r
  have mPt1 : ∀ r, Measurable (Pt r) := fun r => jm_at (jm_Pp h.jt) r
  have l1 : ∀ r ∈ Icc t₀ t₁, w2 (P r) ≤ L := fun r hr => by have := (h.l2 r hr).1; rwa [nn_phase (jm_Pp h.ju)] at this
  have l2 : ∀ r ∈ Icc t₀ t₁, w2 (Pt r) ≤ L := fun r hr => by have := (h.l2 r hr).2.1; rwa [nn_phase (jm_Pp h.jt)] at this
  set F : ℝ → Phase → ℝ := fun r z => e r * (c * P r z ^ 2 + 2 * (P r z * Pt r z)) with hF
  have mF : Measurable (Function.uncurry F) := (me.comp measurable_fst).mul (((mP.pow_const 2).const_mul c).add ((mP.mul mPt).const_mul 2))
  -- the derivative in the time
  have dF : ∀ z r, HasDerivAt (fun r => e r * P r z ^ 2) (F r z) r := by
    intro z r
    have h1 : HasDerivAt e (e r * c) r := by
      have h2 : HasDerivAt (fun r => -(c * (t₁ - r))) c r := by
        have := (((hasDerivAt_id r).const_sub t₁).const_mul c).neg
        refine this.congr_deriv (by ring)
      exact h2.exp
    have h3 := h1.mul ((h.ht r z.1 z.2).pow 2)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
    simp only [hF, hP, hPt, Pi.pow_apply]
    push_cast
    ring
  -- integrability in the time and in the phase space
  have iF : Integrable (Function.uncurry F) ((volume.restrict (Ioc t₀ t₁)).prod volume) := by
    refine ⟨mF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have mE : Measurable fun q : ℝ × Phase => ‖Function.uncurry F q‖ₑ := mF.enorm
    rw [lintegral_prod _ mE.aemeasurable]
    have bd : ∀ r ∈ Ioc t₀ t₁, (∫⁻ z, ‖F r z‖ₑ) ≤ ENNReal.ofReal (c + 1) * (L + L) := by
      intro r hr
      have hr' : r ∈ Icc t₀ t₁ := ⟨hr.1.le, hr.2⟩
      have p1 : ∀ z, ‖F r z‖ₑ ≤ ENNReal.ofReal (c + 1) * (ENNReal.ofReal (ang z.2 ^ 2 * P r z ^ 2) + ENNReal.ofReal (ang z.2 ^ 2 * Pt r z ^ 2)) := by
        intro z
        have a2 := ang2_one z.2
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : e r ≤ 1 := by
          simp only [he]
          rw [Real.exp_le_one_iff]
          nlinarith [hr.2]
        have y1 : |c * P r z ^ 2 + 2 * (P r z * Pt r z)| ≤ (c + 1) * (P r z ^ 2 + Pt r z ^ 2) := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (P r z + Pt r z), sq_nonneg (P r z - Pt r z), mul_nonneg hc.le (sq_nonneg (P r z)),
            mul_nonneg hc.le (sq_nonneg (Pt r z))]
        simp only [hF]
        rw [abs_mul, abs_of_pos (e0 r)]
        have y2 : 0 ≤ P r z ^ 2 + Pt r z ^ 2 := by positivity
        calc _ ≤ 1 * ((c + 1) * (P r z ^ 2 + Pt r z ^ 2)) := by gcongr
          _ ≤ (c + 1) * (ang z.2 ^ 2 * (P r z ^ 2 + Pt r z ^ 2)) := by
              rw [one_mul]
              gcongr
              exact le_mul_of_one_le_left y2 a2
          _ = _ := by ring
      refine (lintegral_mono p1).trans ?_
      have m1 : Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ 2 * P r z ^ 2) := ((mang2.pow_const 2).mul ((mP1 r).pow_const 2)).ennreal_ofReal
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1]
      gcongr
      · exact l1 r hr'
      · exact l2 r hr'
    refine (setLIntegral_mono' measurableSet_Ioc bd).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h.lt, h.lt⟩)) measure_Ioc_lt_top
  have i2 : ∀ r ∈ Icc t₀ t₁, Integrable fun z => P r z ^ 2 := fun r hr => by
    have := w2_pair (mP1 r) (mP1 r) (measurable_const (a := (1 : ℝ))) (fun z => by rw [abs_one]; exact ang2_one z.2) ((l1 r hr).trans_lt h.lt)
      ((l1 r hr).trans_lt h.lt)
    exact this.congr (Eventually.of_forall fun z => by simp only; ring)
  have i3 : ∀ r ∈ Icc t₀ t₁, Integrable fun z => P r z * Pt r z := fun r hr => by
    have := w2_pair (mP1 r) (mPt1 r) (measurable_const (a := (1 : ℝ))) (fun z => by rw [abs_one]; exact ang2_one z.2) ((l1 r hr).trans_lt h.lt)
      ((l2 r hr).trans_lt h.lt)
    exact this.congr (Eventually.of_forall fun z => by simp only; ring)
  -- the identity
  have key : (∫ z, P t₁ z ^ 2) - e t₀ * ∫ z, P t₀ z ^ 2 = ∫ r in Ioc t₀ t₁, ∫ z, F r z := by
    rw [integral_integral_swap iF, ← integral_const_mul, ← integral_sub (i2 t₁ ⟨h01, le_rfl⟩) ((i2 t₀ ⟨le_rfl, h01⟩).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [iF.prod_left_ae] with z hz
    have h1 : IntervalIntegrable (fun r => F r z) volume t₀ t₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mpr hz
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dF z r) h1
    rw [intervalIntegral.integral_of_le h01] at h2
    rw [h2]
    have : e t₁ = 1 := by simp [he]
    rw [this, one_mul]
  -- the dissipation at a fixed time
  have dis : ∀ r ∈ Ioc t₀ t₁, ENNReal.ofReal (∫ z, F r z) ≤ ENNReal.ofReal C * (ENNReal.ofReal (e r) * ∫⁻ x, (ni (N r x) + ENNReal.ofReal (m5 (ux r x)))) := by
    intro r hr
    have hr' : r ∈ Icc t₀ t₁ := ⟨hr.1.le, hr.2⟩
    obtain ⟨j1, j2⟩ := h.trans hr'
    have k1 : Integrable fun z : Phase => c * P r z ^ 2 + 2 * (P r z * Pt r z) := ((i2 r hr').const_mul c).add ((i3 r hr').const_mul 2)
    have k2 : Integrable fun z : Phase => c * P r z ^ 2 + 2 * (P r z * Pt r z) + 2 * (P r z * (z.2 0 * Px r z)) := k1.add (j1.const_mul 2)
    have e1 : ∫ z, F r z = e r * ∫ z : Phase, (c * P r z ^ 2 + 2 * (P r z * Pt r z) + 2 * (P r z * (z.2 0 * Px r z))) := by
      rw [integral_add k1 (j1.const_mul 2), integral_const_mul 2, j2, mul_zero, add_zero, ← integral_const_mul]
    rw [e1, ENNReal.ofReal_mul (e0 r).le]
    rw [Measure.volume_eq_prod] at k2 ⊢
    rw [integral_prod _ k2]
    refine (mul_le_mul_right (ofReal_int_le _) _).trans ?_
    have p1 : ∀ x, ENNReal.ofReal (∫ v, (c * P r (x, v) ^ 2 + 2 * (P r (x, v) * Pt r (x, v)) + 2 * (P r (x, v) * (v 0 * Px r (x, v))))) ≤
        ENNReal.ofReal C * (ni (N r x) + ENNReal.ofReal (m5 (ux r x))) := by
      intro x
      have h1 := hv B (u r x) (ux r x) (N r x) 1 (h.du r x) (h.dx r x) ⟨h.jN.slice r x, K, h.pN r x⟩
      have h2 : ut r x = fun w => Lop (u r x) w - w 0 * ux r x w + N r x w := funext (h.eq r hr' x)
      rw [← h2] at h1
      exact h1
    calc _ ≤ ENNReal.ofReal (e r) * ∫⁻ x, ENNReal.ofReal C * (ni (N r x) + ENNReal.ofReal (m5 (ux r x))) := mul_le_mul_right (lintegral_mono p1) _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
  -- the end
  have n0 : ∀ r ∈ Icc t₀ t₁, (∫⁻ x, nn 0 (Pp (u r x))) = ENNReal.ofReal (∫ z, P r z ^ 2) := fun r hr => by
    rw [nn_phase (jm_Pp h.ju), ofReal_integral_eq_lintegral_ofReal (i2 r hr) (Eventually.of_forall fun z => sq_nonneg _)]
    simp only [pow_zero, one_mul, hP]
  rw [n0 t₁ ⟨h01, le_rfl⟩, n0 t₀ ⟨le_rfl, h01⟩]
  have fin : ∫ z, P t₁ z ^ 2 = e t₀ * (∫ z, P t₀ z ^ 2) + ∫ r in Ioc t₀ t₁, ∫ z, F r z := by linarith
  rw [fin]
  refine ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq (ENNReal.ofReal_mul (e0 t₀).le)) ?_)
  refine (ofReal_int_le _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioc dis).trans ?_
  exact lintegral_mono_set Ioc_subset_Icc_self

end

end DiffusionWaves.GQ
