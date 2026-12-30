-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasQuietAuxG

public import DiffusionWaves.Kinetic.GasLateAuxQ

public import DiffusionWaves.Kinetic.FluidBoundsAuxTg

import Mathlib.Tactic

@[expose] public section

/-!
# The orthogonal parts of the means at the end of a long time interval
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB FT FB.GL GF

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

lemma Ev.sub {B K : ℝ} {L : ℝ≥0∞} {t₀ t₁ t₀' t₁' : ℝ} {u ut ux N : ℝ → ℝ → Vec3 → ℝ} (h : Ev B K L t₀ t₁ u ut ux N) (h0 : t₀ ≤ t₀') (h1 : t₁' ≤ t₁) :
    Ev B K L t₀' t₁' u ut ux N :=
  { h with
    l2 := fun t ht => h.l2 t ⟨h0.trans ht.1, ht.2.trans h1⟩
    eq := fun t ht => h.eq t ⟨h0.trans ht.1, ht.2.trans h1⟩ }

/-- The decay with a source that is bounded in the time. -/
lemma ev_use (H : CitedInputs) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {B K : ℝ} {L : ℝ≥0∞} {t₀ t₁ : ℝ} {u ut ux N : ℝ → ℝ → Vec3 → ℝ},
    Ev B K L t₀ t₁ u ut ux N → t₀ ≤ t₁ → ∀ Z : ℝ≥0∞, (∀ r ∈ Icc t₀ t₁, (∫⁻ x, (ni (N r x) + ENNReal.ofReal (m5 (ux r x)))) ≤ Z) →
      (∫⁻ x, nn 0 (Pp (u t₁ x))) ≤ ENNReal.ofReal (Real.exp (-(c * (t₁ - t₀)))) * (∫⁻ x, nn 0 (Pp (u t₀ x))) + ENNReal.ofReal C * Z := by
  obtain ⟨c, hc, C, hC, h⟩ := ev_decay H
  refine ⟨c, hc, C * (1 / c), by positivity, fun {B K L t₀ t₁ u ut ux N} hE h01 Z hZ => ?_⟩
  refine (h hE h01).trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have me : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-(c * (t₁ - r)))) := by fun_prop
  have h1 : (∫⁻ r in Icc t₀ t₁, ENNReal.ofReal (Real.exp (-(c * (t₁ - r))))) ≤ ENNReal.ofReal (1 / c) := by
    have ce : Continuous fun r : ℝ => Real.exp (-(c * (t₁ - r))) := by fun_prop
    have i1 : IntegrableOn (fun r : ℝ => Real.exp (-(c * (t₁ - r)))) (Icc t₀ t₁) := ce.continuousOn.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun r => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01]
    have d : ∀ r ∈ uIcc t₀ t₁, HasDerivAt (fun r => 1 / c * Real.exp (-(c * (t₁ - r)))) (Real.exp (-(c * (t₁ - r)))) r := fun r _ => by
      have h2 : HasDerivAt (fun r => -(c * (t₁ - r))) c r := by
        have := (((hasDerivAt_id r).const_sub t₁).const_mul c).neg
        exact this.congr_deriv (by ring)
      refine (h2.exp.const_mul (1 / c)).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (ce.intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ 1 / c * Real.exp (-(c * (t₁ - t₀))) := by positivity
    linarith
  calc _ ≤ ∫⁻ r in Icc t₀ t₁, ENNReal.ofReal (Real.exp (-(c * (t₁ - r)))) * Z :=
        setLIntegral_mono' measurableSet_Icc fun r hr => mul_le_mul_right (hZ r hr) _
    _ = (∫⁻ r in Icc t₀ t₁, ENNReal.ofReal (Real.exp (-(c * (t₁ - r))))) * Z := lintegral_mul_const _ me
    _ ≤ _ := mul_le_mul_left h1 _

/-- The orthogonal part of one mean. -/
lemma perp_one (H : CitedInputs) : ∃ c > (0 : ℝ), ∀ {α β : ℝ → ℝ}, Ts α → Ts β → ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ t₀ ∈ Icc (a + 1) T, ∀ t ∈ Icc t₀ T,
      ∀ Z : ℝ≥0∞, (∀ r ∈ Icc t₀ t, (∫⁻ x, (ni (MV α β (N0 a T g s) r x) + ENNReal.ofReal (m5 (MV α (deriv β) (Dg a T g 0) r x)))) ≤ Z) →
        (∫⁻ x, nn 0 (Pp (MV α β (Dg a T g 0) t x))) ≤ M * (ENNReal.ofReal (Real.exp (-(c * (t - t₀)))) * ENNReal.ofReal C + Z) := by
  obtain ⟨c, hc, C₁, hC₁, he⟩ := ev_use H
  refine ⟨c, hc, fun {α β} hα hβ => ?_⟩
  obtain ⟨MP, hMP, hP⟩ := nn_Pp
  obtain ⟨A, hA, hnn⟩ := mv_nn hα hβ
  obtain ⟨A₁, hA₁, hdc⟩ := mv_dc hα hβ
  refine ⟨MP * ENNReal.ofReal A + ENNReal.ofReal C₁, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMP ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩,
    fun {p γ C ε a b T f d₁ g s} hS hT hγ hC t₀ ht₀ t ht Z hZ => ?_⟩
  obtain ⟨B, K, L, ev⟩ := ev_mk hS hT hγ hC hα hβ
  have h1 := he (ev.sub ht₀.1 ht.2) ht.1 Z hZ
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT 0
  have j0 := Dg_jm hS hT 0
  have h2 : (∫⁻ x, nn 0 (Pp (MV α β (Dg a T g 0) t₀ x))) ≤ MP * ENNReal.ofReal A * ENNReal.ofReal C := by
    have m0 := m_n hS hT 0 0
    calc _ ≤ ∫⁻ x, MP * (ENNReal.ofReal A * bx (fun r q => nn 0 (Dg a T g 0 r q)) t₀ x) := lintegral_mono fun x =>
          (hP 0 (by norm_num) 0 _ (hdc B₀ _ j0 hB₀ t₀ x).pg).trans (mul_le_mul_right (hnn _ _ (jm_bw_dc j0 hB₀) 0 t₀ x) _)
      _ = MP * (ENNReal.ofReal A * Jt (fun r q => nn 0 (Dg a T g 0 r q)) t₀) := by
          rw [lintegral_const_mul' _ _ hMP, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Jt_bx m0]
      _ ≤ MP * (ENNReal.ofReal A * ENNReal.ofReal C) := by
          gcongr
          exact wsup hS hT hγ hC (u := t₀ - 1) (v := t₀) (by linarith [ht₀.1]) (by linarith) ht₀.2 (j := 0) hC (by linarith)
            fun r hr => hS.g_sq r ⟨by linarith [ht₀.1, hr.1], (hr.2.trans ht₀.2).trans_lt hT.2⟩
      _ = _ := by rw [mul_assoc]
  refine h1.trans ?_
  set E := ENNReal.ofReal (Real.exp (-(c * (t - t₀))))
  calc _ ≤ E * (MP * ENNReal.ofReal A * ENNReal.ofReal C) + ENNReal.ofReal C₁ * Z := by gcongr
    _ = MP * ENNReal.ofReal A * (E * ENNReal.ofReal C) + ENNReal.ofReal C₁ * Z := by ring
    _ ≤ (MP * ENNReal.ofReal A + ENNReal.ofReal C₁) * (E * ENNReal.ofReal C) + (MP * ENNReal.ofReal A + ENNReal.ofReal C₁) * Z := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

/-- What is known for each unit interval of the time after `s₂`. -/
structure Un (K κ e p a T s₂ : ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) : Prop where
  G1 : ∀ r ∈ Icc (s₂ + 1) T, Jt (pG a T g 1) r ≤ ENNReal.ofReal (K * e ^ 2)
  T0 : ∀ r ∈ Icc (s₂ + 1) T, Jt (fun r x => nn 0 (Tc a T g s r x)) r ≤ ENNReal.ofReal (K * e ^ 2)
  T1 : ∀ r ∈ Icc (s₂ + 1) T, Jt (fun r x => nn 1 (Tc a T g s r x)) r ≤ ENNReal.ofReal (K * e ^ 2)
  G2 : ∀ r ∈ Icc (s₂ + 1) T, Jt (fun r x => nn 0 (Dg a T g 2 r x)) r ≤ ENNReal.ofReal (K * e ^ 4)
  S : ∀ r ∈ Icc (s₂ + 1) T, Jt (pS a T s) r ≤ ENNReal.ofReal (K * e ^ 4)
  R : ∀ r ∈ Icc (s₂ + 1) T, Jt (pR p a T d₁) r ≤ ENNReal.ofReal (K * e ^ 4)
  B : ∀ r ∈ Icc (s₂ + 1) T, Jt (PB p a T d₁ g) r ≤ ENNReal.ofReal (K * e ^ 2)

  C3 : Wd (PC p a T d₁ g (κ * e)) s₂ T ≤ ENNReal.ofReal (K * e ^ 4)
  D : ∀ r ∈ Icc s₂ T, ∀ y, Dc (κ * e) (Dg a T g 0 r y)

lemma int_three {c : ℝ≥0∞} (hc : c ≠ ⊤) {A B D : ℝ → ℝ≥0∞} (mA : Measurable A) (mB : Measurable B) :
    (∫⁻ x, (c * A x + B x + D x)) = c * (∫⁻ x, A x) + (∫⁻ x, B x) + ∫⁻ x, D x := by
  have m1 : Measurable fun x => c * A x := mA.const_mul c
  have m2 : Measurable fun x => c * A x + B x := m1.add mB
  rw [lintegral_add_left m2, lintegral_add_left m1, lintegral_const_mul' _ _ hc]

/-- **The orthogonal parts of the two means.** -/
theorem perp_two (H : CitedInputs) {C K κ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c > (0 : ℝ), ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {p γ ε a b T : ℝ} {f : ℝ → Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → ∀ e s₂ : ℝ, a ≤ s₂ →
      Un K κ e p a T s₂ d₁ g s → ∀ t ∈ Icc (s₂ + 1) T, Real.exp (-(c * (t - (s₂ + 1)))) ≤ e ^ 4 →
        (∫⁻ x, nn 0 (Pp (MV (deriv chi) chi (Dg a T g 0) t x))) ≤ M * ENNReal.ofReal (e ^ 4) ∧
        (∫⁻ x, nn 0 (Pp (MV chi (deriv chi) (Dg a T g 0) t x))) ≤ M * ENNReal.ofReal (e ^ 4) := by
  obtain ⟨c, hc, hp⟩ := perp_one H
  obtain ⟨M₁, hM₁, h1⟩ := hp ts_chi.deriv ts_chi
  obtain ⟨M₂, hM₂, h2⟩ := hp ts_chi ts_chi.deriv
  obtain ⟨K₁, hK₁, sx⟩ := src_x
  obtain ⟨K₂, hK₂, st⟩ := src_t
  have hm : ∀ {M K' : ℝ≥0∞}, M ≠ ⊤ → K' ≠ ⊤ → M * (ENNReal.ofReal C + K' * ENNReal.ofReal (κ ^ 2 * K + K + K)) ≠ ⊤ := fun h h' =>
    ENNReal.mul_ne_top h (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top h' ENNReal.ofReal_ne_top⟩)
  refine ⟨c, hc, M₁ * (ENNReal.ofReal C + K₂ * ENNReal.ofReal (κ ^ 2 * K + K + K)) + M₂ * (ENNReal.ofReal C + K₁ * ENNReal.ofReal (κ ^ 2 * K + K + K)),
    ENNReal.add_ne_top.mpr ⟨hm hM₁ hK₂, hm hM₂ hK₁⟩, fun {p γ ε a b T f d₁ g s} hS hT hγ e s₂ hs₂ hU t ht hex => ?_⟩
  have e4 : 0 ≤ e ^ 4 := by positivity
  have hD : ∀ r ∈ Icc (s₂ + 1) t, ∀ q ∈ Icc (r - 1) r, ∀ y, Dc (κ * e) (Dg a T g 0 q y) := fun r hr q hq y =>
    hU.D q ⟨by linarith [hr.1, hq.1], by linarith [hr.2, hq.2, ht.2]⟩ y
  have ht₀ : s₂ + 1 ∈ Icc (a + 1) T := ⟨by linarith, ht.1.trans ht.2⟩
  have mG := m_G hS hT 1
  have mT := jm_nn (Tc_jm hS hT) 1
  have m2 := m_n hS hT 2 0
  have mS := m_S hS hT
  -- the integral of the sources
  have key : ∀ {X : ℝ → ℝ → ℝ≥0∞} {K' : ℝ≥0∞}, K' ≠ ⊤ → Measurable (Function.uncurry X) → ∀ r ∈ Icc (s₂ + 1) t, Jt X r ≤ ENNReal.ofReal (K * e ^ 2) →
      (∫⁻ x, K' * (ENNReal.ofReal ((κ * e) ^ 2) * bx X r x + bx (fun t x => nn 0 (Dg a T g 2 t x)) r x + bx (pS a T s) r x)) ≤
        K' * ENNReal.ofReal ((κ ^ 2 * K + K + K) * e ^ 4) := fun {X K'} hK' mX r hr hX => by
    have hr' : r ∈ Icc (s₂ + 1) T := ⟨hr.1, hr.2.trans ht.2⟩
    rw [lintegral_const_mul' _ _ hK']
    refine mul_le_mul_right ?_ _
    refine (int_three (D := fun x => bx (pS a T s) r x) ENNReal.ofReal_ne_top (bx_meas mX r) (bx_meas m2 r)).le.trans ?_
    rw [Jt_bx mX, Jt_bx m2, Jt_bx mS]

    calc _ ≤ ENNReal.ofReal ((κ * e) ^ 2) * ENNReal.ofReal (K * e ^ 2) + ENNReal.ofReal (K * e ^ 4) + ENNReal.ofReal (K * e ^ 4) := by
          gcongr
          · exact hU.G2 r hr'
          · exact hU.S r hr'
      _ = _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have fin : ∀ {M K' M' : ℝ≥0∞} {I : ℝ≥0∞}, I ≤ M * (ENNReal.ofReal (Real.exp (-(c * (t - (s₂ + 1))))) * ENNReal.ofReal C +
      K' * ENNReal.ofReal ((κ ^ 2 * K + K + K) * e ^ 4)) → M * (ENNReal.ofReal C + K' * ENNReal.ofReal (κ ^ 2 * K + K + K)) ≤ M' → I ≤ M' * ENNReal.ofReal (e ^ 4) :=
    fun {M K' M' I} h h' => by
      refine h.trans (le_trans ?_ (mul_le_mul_left h' _))
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ κ ^ 2 * K + K + K)]
      calc _ ≤ M * (ENNReal.ofReal (e ^ 4) * ENNReal.ofReal C + K' * (ENNReal.ofReal (κ ^ 2 * K + K + K) * ENNReal.ofReal (e ^ 4))) := by gcongr
        _ = _ := by ring
  constructor
  · refine fin (h1 hS hT hγ hC (s₂ + 1) ht₀ t ht _ fun r hr => (lintegral_mono fun x => ?_).trans
      (key hK₂ mT r hr (hU.T1 r ⟨hr.1, hr.2.trans ht.2⟩))) le_self_add
    exact st hS hT hγ hC (κ * e) r ⟨by linarith [hr.1], hr.2.trans ht.2⟩ (hD r hr) x
  · refine fin (h2 hS hT hγ hC (s₂ + 1) ht₀ t ht _ fun r hr => (lintegral_mono fun x => ?_).trans
      (key hK₁ mG r hr (hU.G1 r ⟨hr.1, hr.2.trans ht.2⟩))) le_add_self
    exact sx hS hT hγ hC (κ * e) r (hD r hr) x

end DiffusionWaves.GQ
