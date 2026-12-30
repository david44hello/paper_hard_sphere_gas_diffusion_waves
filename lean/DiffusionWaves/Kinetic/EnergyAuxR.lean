-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxO

import Mathlib.Tactic

@[expose] public section

/-!
# The three parts of the estimate of the energy

The bound for the total dissipation, the bound at each time by the dissipation in the near past, and the bound from any time on.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The constants for which the estimates at a fixed time hold. -/
structure Gd (C₀ κ ε₁ c C A₀ : ℝ) : Prop where
  hC₀ : 1 ≤ C₀
  hε : 0 < ε₁
  hc : 0 < c
  hC : 1 ≤ C
  hA : 0 < A₀
  hA1 : A₀ ≤ 1
  hK : ∀ u w : ℝ → Vec3 → ℝ, Pm u → Pm w → NN 0 u < ⊤ → NN 0 w < ⊤ →
    ε₁ * |∫ y : Phase, SX κ u y.1 y.2 * w y.1 y.2| ≤ 1 / 4 * (nX u + nX w)
  est : ∀ (S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A₀ ^ 2)) →
    DZ κ ε₁ z σ ≤ -(c * nD (z 1)) + C * ((∫ x, ∑ i, ml (ee (z 0 x)) i ^ 2) + S) ∧
    (∀ m : ℝ, 0 ≤ m → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal m) →
      (∀ j, 1 ≤ j → j ≤ 2 → DE κ ε₁ z σ j ≤ -(c * (nR (z j) + nD (z (j + 1)))) + C * (m * nD (z j) + S)) ∧
      DT z σ σ' ≤ -(c * nR (Tz z σ 0)) + C * (m * nX (z 1) + S + Real.sqrt (nX (z 1)) * Real.sqrt S)) ∧
    nD (Tz z σ 0) ≤ 2 * nR (Tz z σ 0) + C * (nX (z 1) + S)

theorem exists_gd (H : CitedInputs) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ κ ε₁ c C A₀ : ℝ, Gd C₀ κ ε₁ c C A₀ := by
  obtain ⟨κ, -, ε₁, hε₁, c, hc, C, hC, A₀, hA₀, hA1, hK, h⟩ := snapE' H hC₀
  exact ⟨κ, ε₁, c, C, A₀, hC₀, hε₁, hc, hC, hA₀, hA1, hK, h⟩

section Equiv

variable {C₀ κ ε₁ c C A₀ : ℝ} (G : Gd C₀ κ ε₁ c C A₀) {z : ℕ → ℝ → Vec3 → ℝ} (Z : Fam z)

include G Z

lemma Gd.KK_le (j : ℕ) : |ε₁ * KK κ z j| ≤ 1 / 4 * (nX (z j) + nX (z (j + 1))) := by
  rw [abs_mul, abs_of_pos G.hε]
  exact G.hK _ _ (Z.mz j) (Z.mz (j + 1)) (Z.f0 j) (Z.f0 (j + 1))

lemma Gd.EE_equiv (j : ℕ) : 3 / 4 * (nX (z j) + nX (z (j + 1))) ≤ EE κ ε₁ z j ∧ EE κ ε₁ z j ≤ 5 / 4 * (nX (z j) + nX (z (j + 1))) := by
  have h := abs_le.mp (G.KK_le Z j)
  unfold EE
  constructor <;> linarith [h.1, h.2]

lemma Gd.EZ_low : 3 / 4 * nX (z 1) - 1 / 4 * nX (z 0) ≤ EZ κ ε₁ z := by
  have h := abs_le.mp (G.KK_le Z 0)
  rw [zero_add] at h
  unfold EZ
  linarith [h.1]

end Equiv

/-- The entropy production of the gas on a time interval. -/
lemma prod_le {p a h : ℝ} (hp : 6 < p) (ha : 0 ≤ a) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (hh : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h) {T : ℝ} (haT : a ≤ T) :
    ∫⁻ r in Ioc a T, ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) ≤ ENNReal.ofReal h := by
  have hr : IsSolution 1 p 0 (Icc 0 T) f f₀ := by
    refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1, fun t ht => hf.bounded t ht.1, hf.init, ?_⟩
    filter_upwards [hf.mild] with z hz
    exact fun t ht => hz t ht.1
  have hinit : relEnt (f 0) (eqGas 1 0 1) = relEnt f₀ (eqGas 1 0 1) := by
    unfold relEnt
    apply lintegral_congr_ae
    filter_upwards [hf.init] with z hz
    simp only [hz]
  have h1 := entropy_line hp one_pos one_pos hr (a := 0) le_rfl (ha.trans haT) le_rfl
  rw [hinit] at h1
  have h2 : ∫⁻ r in Ioc a T, ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) ≤ totalProd f 0 T :=
    lintegral_mono_set fun r hr => ⟨ha.trans hr.1.le, hr.2⟩
  exact h2.trans (le_add_self.trans (h1.trans hh))

section Kin

variable {p γ C₀ ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C₀ ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) {κ ε₁ c C A₀ : ℝ} (G : Gd C₀ κ ε₁ c C A₀)
  (hz : ∀ r ∈ Icc a T, ∀ x, nn 1 (zg a T g r 0 x) ≤ ENNReal.ofReal (A₀ ^ 2))

include hS hT hγ

lemma rough_int_le : ∫⁻ r in Ioc a T, roughSq p d₁ r ≤ ENNReal.ofReal C₀ := by
  refine le_trans (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r hr => ?_)) (rough_w hS hγ le_rfl hT.2)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  have := hr.1
  have : 0 ≤ r - a := by linarith
  positivity

include G hz

/-- **The first part:** the total dissipation is bounded. -/
theorem part1 {Ce h : ℝ} (hCe : 0 < Ce) (hh : 0 ≤ h)
    (hent : ∀ (f d : Phase → ℝ) (u : ℝ → Vec3 → ℝ), Measurable f → (∀ z, 0 ≤ f z) →
      phaseNorm p (fun z => f z - eqGas 1 0 1 z) ≤ ENNReal.ofReal 1 → Pm u → (∀ x, Dc 1 (u x)) →
      (∀ᵐ z : Phase, f z - eqGas 1 0 1 z = d z + sM z.2 * u z.1 z.2) →
      ENNReal.ofReal (∫ x, ∑ i, ml (ee (u x)) i ^ 2) ≤ ENNReal.ofReal Ce * ((∫⁻ x : ℝ, entProd fun v => f (x, v)) +
        ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * d z ^ 2)))
    (mf : Measurable (Function.uncurry f)) (f0 : ∀ r ∈ Icc a T, ∀ z, 0 ≤ f r z)
    (near : ∀ r ∈ Icc a T, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal 1)
    (hz1 : ∀ r ∈ Icc a T, ∀ x, Dc 1 (zg a T g r 0 x))
    (hprod : ∫⁻ r in Ioc a T, ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) ≤ ENNReal.ofReal h) :
    c * ∫ r in a..T, nD (zg a T g r 1) ≤ C₀ / 4 + C * (Ce * (h + C₀) + C₀) := by
  have hC₀ := G.hC₀
  have hC := G.hC
  have haT := hT.1
  have aa : a ∈ Icc a T := left_mem_Icc.mpr haT
  have TT : T ∈ Icc a T := right_mem_Icc.mpr haT
  obtain ⟨s', snap, ⟨iZ, eZ⟩, -, -, -, -⟩ := energy_id hS hT hγ hC₀ κ ε₁
  -- the majorant of the moments of the collision term
  set q : ℝ → ℝ≥0∞ := fun r => (∫⁻ x : ℝ, entProd (fun v => f r (x, v))) + roughSq p d₁ r with hq
  have mE : Measurable fun r => ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) := (MeansAux.measurable_entProd mf).lintegral_prod_right'
  have mq : Measurable q := mE.add (rough_meas hS)
  have hC00 : 0 ≤ C₀ := by linarith
  have iq : ∫⁻ r in Ioc a T, q r ≤ ENNReal.ofReal (h + C₀) := by
    rw [ENNReal.ofReal_add hh hC00]
    simp only [hq]
    rw [lintegral_add_left mE]
    exact add_le_add hprod (rough_int_le hS hT hγ)
  have fq := iq.trans_lt ENNReal.ofReal_lt_top
  have aq : ∀ᵐ r ∂(volume.restrict (Ioc a T)), q r < ⊤ := ae_lt_top mq fq.ne
  have iQ : IntervalIntegrable (fun r => (q r).toReal) volume a T := by
    rw [intervalIntegrable_iff, uIoc_of_le haT]
    exact integrable_toReal_of_lintegral_ne_top mq.aemeasurable fq.ne
  have vQ : ∫ r in a..T, (q r).toReal ≤ h + C₀ := by
    rw [intervalIntegral.integral_of_le haT, integral_toReal mq.aemeasurable aq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) iq
  have iS := S_ii hS hT hγ
  have iR : IntervalIntegrable (fun r => C * (Ce * (q r).toReal + Sr p d₁ r)) volume a T := ((iQ.const_mul Ce).add iS).const_mul C
  have key := ode_int (E := fun t => EZ κ ε₁ (zg a T g t)) haT iZ (z_ii hS hT 1) iR (eZ a aa T TT) (c := c) (by
    filter_upwards [snap, aq, ae_restrict_mem measurableSet_Ioc] with r Y hr hr'
    have rI : r ∈ Icc a T := ⟨hr'.1.le, hr'.2⟩
    refine (G.est _ _ _ _ Y (hz r rI)).1.trans ?_
    have h1 := hent (f r) (d₁ r) (zg a T g r 0) (mf.comp measurable_prodMk_left) (f0 r rI) (near r rI) ((g_fam hS hT r).mz 0) (hz1 r rI) (by
      filter_upwards [hS.decomp r ⟨rI.1, rI.2.trans_lt hT.2⟩] with z hz'
      rw [hz']
      have : zg a T g r 0 z.1 z.2 = g r z.1 z.2 := by
        change Dg a T g 0 r z.1 z.2 = _
        rw [Dg_mem rI]; rfl
      rw [this])
    change _ ≤ ENNReal.ofReal Ce * q r at h1
    rw [← ENNReal.ofReal_toReal hr.ne, ← ENNReal.ofReal_mul hCe.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have : C * ((∫ x, ∑ i, ml (ee (zg a T g r 0 x)) i ^ 2) + Sr p d₁ r) ≤ C * (Ce * (q r).toReal + Sr p d₁ r) := by gcongr
    linarith)
  beta_reduce at key
  have low := G.EZ_low (g_fam hS hT T)
  have e0 : EZ κ ε₁ (zg a T g a) = 0 := by
    unfold EZ
    rw [zX_a hS haT, KK_a hS haT]; ring
  have X1 := nX_nonneg (zg a T g T 1)
  have X0 : nX (zg a T g T 0) ≤ C₀ := by
    have h1 := hS.g_sq T ⟨haT, hT.2⟩
    have e : zg a T g T 0 = g T := by funext x; exact Dg_mem TT 0 x
    have m1 : Pm (g T) := by rw [← e]; exact (g_fam hS hT T).mz 0
    rw [psq0_eq m1] at h1
    rw [e]; exact h1
  have vR : ∫ r in a..T, C * (Ce * (q r).toReal + Sr p d₁ r) ≤ C * (Ce * (h + C₀) + C₀) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iQ.const_mul Ce) iS, intervalIntegral.integral_const_mul]
    have h1 := S_tail hS hT hγ hC₀ aa TT
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at h1
    gcongr
  rw [e0, zero_add] at key
  linarith

omit hz in
/-- The bound for small times, as an inequality for almost every time. -/
lemma ae_est {t₀ : ℝ} (h₀ : t₀ ∈ Icc a T) {m : ℝ} (hm : 0 ≤ m) (hz : ∀ r ∈ Icc a T, ∀ x, nn 1 (zg a T g r 0 x) ≤ ENNReal.ofReal (A₀ ^ 2))
    (hzm : ∀ r ∈ Icc t₀ T, ∀ x, nn 1 (zg a T g r 0 x) ≤ ENNReal.ofReal m) {s' : ℝ → ℝ → Vec3 → ℝ}
    (snap : ∀ᵐ r ∂(volume.restrict (Ioc a T)), Snap C₀ (Sr p d₁ r) (zg a T g r) (zg a T s r) (s' r)) :
    ∀ᵐ r ∂(volume.restrict (Ioc t₀ T)),
      (∀ j, 1 ≤ j → j ≤ 2 → DE κ ε₁ (zg a T g r) (zg a T s r) j ≤ -(c * (nR (zg a T g r j) + nD (zg a T g r (j + 1)))) +
        C * (m * nD (zg a T g r j) + Sr p d₁ r)) ∧
      DT (zg a T g r) (zg a T s r) (s' r) ≤ -(c * nR (Tt a T g s 0 r)) +
        C * (m * nX (zg a T g r 1) + Sr p d₁ r + Real.sqrt (nX (zg a T g r 1)) * Real.sqrt (Sr p d₁ r)) ∧
      nD (Tt a T g s 0 r) ≤ 2 * nR (Tt a T g s 0 r) + C * (nX (zg a T g r 1) + Sr p d₁ r) ∧ nX (Tt a T g s 0 r) ≤ nD (Tt a T g s 0 r) := by
  filter_upwards [ae_sub snap h₀ (right_mem_Icc.mpr h₀.2), ae_restrict_mem measurableSet_Ioc] with r Y hr
  have rI : r ∈ Icc a T := ⟨h₀.1.trans hr.1.le, hr.2⟩
  obtain ⟨-, k2, k3⟩ := G.est _ _ _ _ Y (hz r rI)
  obtain ⟨k4, k5⟩ := k2 m hm (hzm r ⟨hr.1.le, hr.2⟩)
  exact ⟨k4, k5, k3, nX_le (Y.fT 1 le_rfl 0 (by norm_num))⟩

/-- **The second part:** the derivatives are bounded by the dissipation in the near past. -/
theorem part2 {c₂ : ℝ} (h0 : 0 < c₂) (h1 : c₂ ≤ γ) (h2 : c₂ ≤ c / 4) (h3 : c₂ ≤ 1 / 2) :
    nX (zg a T g T 1) + nX (zg a T g T 2) + nX (Tt a T g s 0 T) + (nX (zg a T g T 2) + nX (zg a T g T 3)) ≤
      (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * C₀ *
        (Real.exp (-(c₂ * (T - a))) + ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * nD (zg a T g r 1)) := by
  have hC₀ := G.hC₀
  have hC := G.hC
  have hc := G.hc
  have haT := hT.1
  have aa : a ∈ Icc a T := left_mem_Icc.mpr haT
  have TT : T ∈ Icc a T := right_mem_Icc.mpr haT
  obtain ⟨s', snap, -, en, ⟨iT, eT⟩, -, nTa⟩ := energy_id hS hT hγ hC₀ κ ε₁
  have est := ae_est hS hT hγ G aa (sq_nonneg A₀) hz hz snap
  have Asq : A₀ ^ 2 ≤ 1 := pow_le_one₀ G.hA.le G.hA1
  have iS := S_ii hS hT hγ
  have iD := z_ii hS hT
  have cw : ContinuousOn (fun r => Real.exp (-(c₂ * (T - r)))) (uIcc a T) := (by fun_prop : Continuous fun r => Real.exp (-(c₂ * (T - r)))).continuousOn
  have jD := fun j => (iD j).continuousOn_mul cw
  have jS := iS.continuousOn_mul cw
  set e := Real.exp (-(c₂ * (T - a))) with he
  have e0 : 0 < e := Real.exp_pos _
  set W : ℕ → ℝ := fun j => ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * nD (zg a T g r j) with hW
  have W0 : ∀ j, 0 ≤ W j := fun j => intervalIntegral.integral_nonneg haT fun r _ => mul_nonneg (Real.exp_pos _).le (nD_nonneg _)
  have vS := S_exp hS hT hγ hC₀ h1
  have wQ : ∀ (K : ℝ) j, ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * (K * (nD (zg a T g r j) + Sr p d₁ r)) =
      K * (W j + ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Sr p d₁ r) := fun K j => by
    simp only [hW]
    rw [← intervalIntegral.integral_add (jD j) jS, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => by ring
  -- the inequality for the derivatives in `x`
  have st : ∀ j, 1 ≤ j → j ≤ 2 → 3 / 4 * (nX (zg a T g T j) + nX (zg a T g T (j + 1))) + c / 2 * W (j + 1) ≤ 2 * (C * (W j + C₀ * e)) := by
    intro j j1 j2
    obtain ⟨iE, eE⟩ := en j j2
    have key := ode_exp (c := c) (c₂ := c₂) haT iE (iD (j + 1)) (((iD j).add iS).const_mul C) (eE a aa) (by
      filter_upwards [est] with r hr
      have k := hr.1 j j1 j2
      have R0 := nR_nonneg (zg a T g r j)
      have D0 := nD_nonneg (zg a T g r j)
      have k1 : C * (A₀ ^ 2 * nD (zg a T g r j) + Sr p d₁ r) ≤ C * (nD (zg a T g r j) + Sr p d₁ r) := by
        gcongr; exact mul_le_of_le_one_left D0 Asq
      have k2 : 0 ≤ c * nR (zg a T g r j) := by positivity
      linarith) (Eventually.of_forall fun r => by
      have Z := g_fam hS hT r
      have k := (G.EE_equiv Z j).2
      have x1 := nX_le (Z.f1 j)
      have x2 := nX_le (Z.f1 (j + 1))
      have D0 := nD_nonneg (zg a T g r j)
      have D1 := nD_nonneg (zg a T g r (j + 1))
      have S0 := S_nonneg p d₁ r
      have k1 : c₂ * EE κ ε₁ (zg a T g r) j ≤ c₂ * (5 / 4 * (nD (zg a T g r j) + nD (zg a T g r (j + 1)))) := by
        gcongr
        exact k.trans (by gcongr)
      have k2 : c₂ * (5 / 4 * (nD (zg a T g r j) + nD (zg a T g r (j + 1)))) =
          5 / 4 * c₂ * nD (zg a T g r j) + 5 / 4 * c₂ * nD (zg a T g r (j + 1)) := by ring
      have k3 : 5 / 4 * c₂ * nD (zg a T g r (j + 1)) ≤ c / 2 * nD (zg a T g r (j + 1)) := mul_le_mul_of_nonneg_right (by linarith) D1
      have k4 : 5 / 4 * c₂ * nD (zg a T g r j) ≤ C * nD (zg a T g r j) := mul_le_mul_of_nonneg_right (by linarith) D0
      have k5 : 0 ≤ C * Sr p d₁ r := by positivity
      linarith)
    have ea : EE κ ε₁ (zg a T g a) j = 0 := by
      unfold EE
      rw [zX_a hS haT, zX_a hS haT, KK_a hS haT]; ring
    rw [ea, mul_zero, zero_add, wQ C j] at key
    have low := (G.EE_equiv (g_fam hS hT T) j).1
    have k1 : C * (W j + ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Sr p d₁ r) ≤ C * (W j + C₀ * e) := by gcongr; linarith
    linarith
  -- the inequality for the derivative in the time
  have sT : nX (Tt a T g s 0 T) ≤ e * C₀ + 2 * (2 * C * (W 1 + C₀ * e)) := by
    have key := ode_exp (c := c) (c₂ := c₂) haT iT (TR_ii hS hT hγ hC₀) (((iD 1).add iS).const_mul (2 * C)) (eT a aa) (by
      filter_upwards [est] with r hr
      have k := hr.2.1
      have Z := g_fam hS hT r
      have x1 := nX_le (Z.f1 1)
      have X0 := nX_nonneg (zg a T g r 1)
      have S0 := S_nonneg p d₁ r
      have q1 := sqrt_mul_le X0 S0
      have q2 : A₀ ^ 2 * nX (zg a T g r 1) ≤ nX (zg a T g r 1) := mul_le_of_le_one_left X0 Asq
      have k1 : C * (A₀ ^ 2 * nX (zg a T g r 1) + Sr p d₁ r + Real.sqrt (nX (zg a T g r 1)) * Real.sqrt (Sr p d₁ r)) ≤
          C * (2 * (nD (zg a T g r 1) + Sr p d₁ r)) := by gcongr; linarith
      linarith) (by
      filter_upwards [est] with r hr
      obtain ⟨-, -, k1, k2⟩ := hr
      have Z := g_fam hS hT r
      have x1 := nX_le (Z.f1 1)
      have R0 := nR_nonneg (Tt a T g s 0 r)
      have S0 := S_nonneg p d₁ r
      have D0 := nD_nonneg (zg a T g r 1)
      have k3 : c₂ * nX (Tt a T g s 0 r) ≤ c₂ * (2 * nR (Tt a T g s 0 r) + C * (nD (zg a T g r 1) + Sr p d₁ r)) := by
        gcongr
        exact (k2.trans k1).trans (by gcongr)
      have k4 : c₂ * (2 * nR (Tt a T g s 0 r) + C * (nD (zg a T g r 1) + Sr p d₁ r)) =
          2 * c₂ * nR (Tt a T g s 0 r) + c₂ * (C * (nD (zg a T g r 1) + Sr p d₁ r)) := by ring
      have k5 : 2 * c₂ * nR (Tt a T g s 0 r) ≤ c / 2 * nR (Tt a T g s 0 r) := mul_le_mul_of_nonneg_right (by linarith) R0
      have k6 : 0 ≤ C * (nD (zg a T g r 1) + Sr p d₁ r) := by positivity
      have k7 : c₂ * (C * (nD (zg a T g r 1) + Sr p d₁ r)) ≤ 1 * (C * (nD (zg a T g r 1) + Sr p d₁ r)) := mul_le_mul_of_nonneg_right (by linarith) k6
      linarith)
    rw [wQ (2 * C) 1] at key
    have R0 : 0 ≤ c / 2 * ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * nR (Tt a T g s 0 r) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg haT fun r _ => mul_nonneg (Real.exp_pos _).le (nR_nonneg _))
    have k1 : 2 * C * (W 1 + ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Sr p d₁ r) ≤ 2 * C * (W 1 + C₀ * e) := by gcongr; linarith
    have k2 : e * nX (Tt a T g s 0 a) ≤ e * C₀ := by gcongr
    linarith
  -- the sum
  have s1 := st 1 le_rfl (by norm_num)
  have s2 := st 2 (by norm_num) le_rfl
  simp only [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at s1 s2
  set M := W 1 + C₀ * e with hM
  have M0 : 0 ≤ M := by have := W0 1; positivity
  have x1 := nX_nonneg (zg a T g T 1)
  have x2 := nX_nonneg (zg a T g T 2)
  have x3 := nX_nonneg (zg a T g T 3)
  have w2 : W 2 ≤ 4 * C / c * M := by
    have : c / 2 * W 2 ≤ 2 * (C * M) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have w3 : 0 ≤ c / 2 * W 3 := mul_nonneg (by positivity) (W0 3)
  have w2' : 0 ≤ c / 2 * W 2 := mul_nonneg (by positivity) (W0 2)
  have eM : C₀ * e ≤ M := by have := W0 1; linarith
  have s3 : C * (W 2 + C₀ * e) ≤ C * (4 * C / c + 1) * M := by
    calc _ ≤ C * (4 * C / c * M + M) := by gcongr
      _ = _ := by ring
  have hMM : M ≤ C₀ * (e + W 1) := by
    have : W 1 ≤ C₀ * W 1 := le_mul_of_one_le_left (W0 1) hC₀
    rw [hM, mul_add]; linarith
  have K0 : 0 ≤ 3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1 := by positivity
  have fin : nX (zg a T g T 1) + nX (zg a T g T 2) + nX (Tt a T g s 0 T) + (nX (zg a T g T 2) + nX (zg a T g T 3)) ≤
      (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * M := by
    have p1 : 0 ≤ C * M := by positivity
    have p2 : 0 ≤ C * (4 * C / c + 1) * M := by positivity
    have e1 : (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * M = 3 * (C * M) + 3 * (C * (4 * C / c + 1) * M) + 4 * (C * M) + M := by ring
    rw [e1]
    linarith
  calc _ ≤ (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * M := fin
    _ ≤ (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * (C₀ * (e + W 1)) := mul_le_mul_of_nonneg_left hMM K0
    _ = (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * C₀ * (e + W 1) := by ring

/-- **The third part:** the estimates from the time `t₀` on. -/
theorem part3 {t₀ : ℝ} (h₀ : t₀ ∈ Icc a T) {m : ℝ} (hm : 0 ≤ m) (hzm : ∀ r ∈ Icc t₀ T, ∀ x, nn 1 (zg a T g r 0 x) ≤ ENNReal.ofReal m) :
    (∀ t ∈ Icc t₀ T, nX (zg a T g t 1) + nX (zg a T g t 2) + nX (Tt a T g s 0 t) +
        ∫ r in t₀..T, (nD (zg a T g r 2) + nR (zg a T g r 1) + nR (Tt a T g s 0 r)) ≤
      (2 * (2 * C * C₀) + (C * C₀ + C * (2 * C * C₀) + C * (1 / γ + C₀) ^ 2)) * (1 + 1 / c) *
        (nX (zg a T g t₀ 1) + nX (zg a T g t₀ 2) + nX (Tt a T g s 0 t₀) + m * (∫ r in t₀..T, nD (zg a T g r 1)) + Real.exp (-(γ * (t₀ - a))))) ∧
    ∀ t ∈ Icc t₀ T, nX (zg a T g t 2) + nX (zg a T g t 3) + ∫ r in t₀..T, (nD (zg a T g r 3) + nR (zg a T g r 2)) ≤
      (2 * (2 * C * C₀) + (C * C₀ + C * (2 * C * C₀) + C * (1 / γ + C₀) ^ 2)) * (1 + 1 / c) *
        (nX (zg a T g t₀ 2) + nX (zg a T g t₀ 3) + m * (∫ r in t₀..T, nD (zg a T g r 2)) + Real.exp (-(γ * (t₀ - a)))) := by
  have hC₀ := G.hC₀
  have hC := G.hC
  have hc := G.hc
  have TT : T ∈ Icc t₀ T := right_mem_Icc.mpr h₀.2
  obtain ⟨s', snap, -, en, ⟨iT, eT⟩, -, -⟩ := energy_id hS hT hγ hC₀ κ ε₁
  have est := ae_est hS hT hγ G h₀ hm hz hzm snap
  have iS := S_ii hS hT hγ
  have iD := z_ii hS hT
  have iR := zR_ii hS hT
  have iTR := TR_ii hS hT hγ hC₀
  have iQ := S_sqrt_ii hS hT hγ
  set e := Real.exp (-(γ * (t₀ - a))) with he
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by have := h₀.1; nlinarith)
  set L := 1 / γ + C₀ with hL
  have L0 : 0 < L := by positivity
  set K₁ := 2 * C * C₀ with hK₁
  have CC : 1 ≤ C * C₀ := one_le_mul_of_one_le_of_one_le hC hC₀
  have hK1 : 2 ≤ K₁ := by rw [hK₁, mul_assoc]; linarith
  set J : ℕ → ℝ := fun j => ∫ r in t₀..T, nD (zg a T g r j) with hJ
  have J0 : ∀ j, 0 ≤ J j := fun j => intervalIntegral.integral_nonneg h₀.2 fun r _ => nD_nonneg _
  have sub1 : ∀ {F : ℝ → ℝ}, IntervalIntegrable F volume a T → ∀ t ∈ Icc t₀ T, IntervalIntegrable F volume t₀ t := fun hF t ht => ii_sub hF h₀ ht
  have mono : ∀ {F : ℝ → ℝ}, IntervalIntegrable F volume a T → (∀ r, 0 ≤ F r) → ∀ t ∈ Icc t₀ T, ∫ r in t₀..t, F r ≤ ∫ r in t₀..T, F r := by
    intro F hF F0 t ht
    have h2 : IntervalIntegrable F volume t T := ii_sub hF ⟨h₀.1.trans ht.1, ht.2⟩ (right_mem_Icc.mpr ht.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals (sub1 hF t ht) h2]
    have := intervalIntegral.integral_nonneg (μ := volume) (f := F) ht.2 fun r _ => F0 r
    linarith
  have aes : ∀ {P : ℝ → Prop}, (∀ᵐ r ∂(volume.restrict (Ioc t₀ T)), P r) → ∀ t ∈ Icc t₀ T, ∀ᵐ r ∂(volume.restrict (Ioc t₀ t)), P r := fun hP t ht =>
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hP
  -- the inequality for the derivatives in `x`
  set B : ℕ → ℝ := fun j => K₁ * (nX (zg a T g t₀ j) + nX (zg a T g t₀ (j + 1)) + m * J j + e) with hB
  have st : ∀ j, 1 ≤ j → j ≤ 2 → ∀ t ∈ Icc t₀ T, 3 / 4 * (nX (zg a T g t j) + nX (zg a T g t (j + 1))) +
      c * (∫ r in t₀..t, (nR (zg a T g r j) + nD (zg a T g r (j + 1)))) ≤ B j := by
    intro j j1 j2 t ht
    obtain ⟨iE, eE⟩ := en j j2
    have iG : IntervalIntegrable (fun r => C * (m * nD (zg a T g r j) + Sr p d₁ r)) volume a T := (((iD j).const_mul m).add iS).const_mul C
    have key := ode_int (E := fun t => EE κ ε₁ (zg a T g t) j) (c := c) ht.1 (sub1 iE t ht) (sub1 ((iR j).add (iD (j + 1))) t ht) (sub1 iG t ht)
      (eE t₀ h₀ t ht) (by
        filter_upwards [aes est t ht] with r hr
        exact hr.1 j j1 j2)
    beta_reduce at key
    have k1 := mono iG (fun r => by have := nD_nonneg (zg a T g r j); have := S_nonneg p d₁ r; positivity) t ht
    have k2 : ∫ r in t₀..T, C * (m * nD (zg a T g r j) + Sr p d₁ r) ≤ C * (m * J j + e * C₀) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((sub1 (iD j) T TT).const_mul m) (sub1 iS T TT),
        intervalIntegral.integral_const_mul]
      have := S_tail hS hT hγ hC₀ h₀ TT
      gcongr
    have k3 := (G.EE_equiv (g_fam hS hT t) j).1
    have k4 := (G.EE_equiv (g_fam hS hT t₀) j).2
    have x1 := nX_nonneg (zg a T g t₀ j)
    have x2 := nX_nonneg (zg a T g t₀ (j + 1))
    have k5 : 0 ≤ m * J j := mul_nonneg hm (J0 j)
    have k6 : C * (m * J j) ≤ K₁ * (m * J j) := mul_le_mul_of_nonneg_right (by rw [hK₁]; nlinarith) k5
    have k7 : C * (e * C₀) ≤ K₁ * e := by rw [hK₁]; nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ C₀)) e0.le]
    have k8 : 5 / 4 * (nX (zg a T g t₀ j) + nX (zg a T g t₀ (j + 1))) ≤ K₁ * (nX (zg a T g t₀ j) + nX (zg a T g t₀ (j + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k9 : B j = K₁ * (nX (zg a T g t₀ j) + nX (zg a T g t₀ (j + 1))) + K₁ * (m * J j) + K₁ * e := by simp only [hB]; ring
    rw [k9]
    linarith
  have dis : ∀ j, 1 ≤ j → j ≤ 2 → ∫ r in t₀..T, (nR (zg a T g r j) + nD (zg a T g r (j + 1))) ≤ B j / c := fun j j1 j2 => by
    have := st j j1 j2 T TT
    have x1 := nX_nonneg (zg a T g T j)
    have x2 := nX_nonneg (zg a T g T (j + 1))
    rw [le_div_iff₀ hc]
    linarith
  have sup : ∀ j, 1 ≤ j → j ≤ 2 → ∀ t ∈ Icc t₀ T, nX (zg a T g t j) + nX (zg a T g t (j + 1)) ≤ 2 * B j := fun j j1 j2 t ht => by
    have := st j j1 j2 t ht
    have x1 := nX_nonneg (zg a T g t j)
    have x2 := nX_nonneg (zg a T g t (j + 1))
    have x3 : 0 ≤ c * ∫ r in t₀..t, (nR (zg a T g r j) + nD (zg a T g r (j + 1))) :=
      mul_nonneg hc.le (intervalIntegral.integral_nonneg ht.1 fun r _ => add_nonneg (nR_nonneg _) (nD_nonneg _))
    linarith
  have B0 : ∀ j, 0 ≤ B j := fun j => by
    have x1 := nX_nonneg (zg a T g t₀ j)
    have x2 := nX_nonneg (zg a T g t₀ (j + 1))
    have k5 : 0 ≤ m * J j := mul_nonneg hm (J0 j)
    simp only [hB]
    positivity
  set K₂ := C * C₀ + C * K₁ + C * L ^ 2 with hK₂
  have K20 : 0 ≤ K₂ := by positivity
  constructor
  · -- the first inequality
    set M := 2 * B 1 with hM
    have M0 : 0 ≤ M := by have := B0 1; positivity
    set XT := nX (Tt a T g s 0 t₀) with hXT
    have XT0 : 0 ≤ XT := nX_nonneg _
    have tm : ∀ t ∈ Icc t₀ T, nX (Tt a T g s 0 t) + c * (∫ r in t₀..t, nR (Tt a T g s 0 r)) ≤
        XT + C * (m * J 1 + e * C₀ + Real.sqrt M * (L * e)) := by
      intro t ht
      have iG : IntervalIntegrable (fun r => C * (m * nD (zg a T g r 1) + Sr p d₁ r + Real.sqrt M * Real.sqrt (Sr p d₁ r))) volume a T :=
        ((((iD 1).const_mul m).add iS).add (iQ.const_mul (Real.sqrt M))).const_mul C
      have key := ode_int (E := fun t => nX (Tt a T g s 0 t)) (c := c) ht.1 (sub1 iT t ht) (sub1 iTR t ht) (sub1 iG t ht) (eT t₀ h₀ t ht) (by
        filter_upwards [aes est t ht, ae_restrict_mem measurableSet_Ioc] with r hr hr'
        refine hr.2.1.trans ?_
        have rI : r ∈ Icc t₀ T := ⟨hr'.1.le, hr'.2.trans ht.2⟩
        have x1 := nX_le ((g_fam hS hT r).f1 1)
        have x2 := nX_nonneg (zg a T g r (1 + 1))
        have x3 := sup 1 le_rfl (by norm_num) r rI
        have x4 : nX (zg a T g r 1) ≤ M := by linarith
        have x5 : C * (m * nX (zg a T g r 1) + Sr p d₁ r + Real.sqrt (nX (zg a T g r 1)) * Real.sqrt (Sr p d₁ r)) ≤
            C * (m * nD (zg a T g r 1) + Sr p d₁ r + Real.sqrt M * Real.sqrt (Sr p d₁ r)) := by gcongr
        linarith)
      beta_reduce at key
      have k1 := mono iG (fun r => by have := nD_nonneg (zg a T g r 1); have := S_nonneg p d₁ r; positivity) t ht
      have k2 : ∫ r in t₀..T, C * (m * nD (zg a T g r 1) + Sr p d₁ r + Real.sqrt M * Real.sqrt (Sr p d₁ r)) ≤
          C * (m * J 1 + e * C₀ + Real.sqrt M * (L * e)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (((sub1 (iD 1) T TT).const_mul m).add (sub1 iS T TT))
          ((sub1 iQ T TT).const_mul _), intervalIntegral.integral_add ((sub1 (iD 1) T TT).const_mul m) (sub1 iS T TT),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have h1 := S_tail hS hT hγ hC₀ h₀ TT
        have h2 := S_sqrt hS hT hγ hC₀ h₀ TT
        gcongr
      linarith
    set Y := nX (zg a T g t₀ 1) + nX (zg a T g t₀ 2) + XT + m * J 1 + e with hY
    have y1 := nX_nonneg (zg a T g t₀ 1)
    have y2 := nX_nonneg (zg a T g t₀ 2)
    have y3 : 0 ≤ m * J 1 := mul_nonneg hm (J0 1)
    have Y0 : 0 ≤ Y := by positivity
    have b1 : B 1 ≤ K₁ * Y := by
      simp only [hB]
      have : 0 ≤ K₁ := by linarith
      refine mul_le_mul_of_nonneg_left ?_ this
      simp only [hY, show 1 + 1 = 2 from rfl]
      linarith
    have b2 : XT + C * (m * J 1 + e * C₀ + Real.sqrt M * (L * e)) ≤ K₂ * Y := by
      have q1 : Real.sqrt M * (L * e) ≤ B 1 + L ^ 2 * e := by
        have t1 := Real.sq_sqrt M0
        have t2 : (L * e) ^ 2 ≤ L ^ 2 * e := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
          nlinarith
        have t3 : 0 ≤ L ^ 2 * e := by positivity
        nlinarith [sq_nonneg (Real.sqrt M - L * e)]
      have q2 : XT + C * (m * J 1 + e * C₀) ≤ C * C₀ * Y := by
        have r1 : XT ≤ C * C₀ * XT := le_mul_of_one_le_left XT0 CC
        have r2 : C * (m * J 1) ≤ C * C₀ * (m * J 1) := by
          refine mul_le_mul_of_nonneg_right ?_ y3
          nlinarith
        have r3 : 0 ≤ C * C₀ * (nX (zg a T g t₀ 1) + nX (zg a T g t₀ 2)) := by positivity
        have r4 : C * C₀ * Y = C * C₀ * (nX (zg a T g t₀ 1) + nX (zg a T g t₀ 2)) + C * C₀ * XT + C * C₀ * (m * J 1) + C * (e * C₀) := by
          rw [hY]; ring
        rw [r4]; linarith
      have q3 : C * (Real.sqrt M * (L * e)) ≤ C * K₁ * Y + C * L ^ 2 * Y := by
        have r1 : e ≤ Y := by rw [hY]; linarith
        calc _ ≤ C * (B 1 + L ^ 2 * e) := by gcongr
          _ ≤ C * (K₁ * Y + L ^ 2 * Y) := by gcongr
          _ = _ := by ring
      have q4 : K₂ * Y = C * C₀ * Y + (C * K₁ * Y + C * L ^ 2 * Y) := by rw [hK₂]; ring
      rw [q4]
      linarith
    intro t ht
    have s1 := sup 1 le_rfl (by norm_num) t ht
    have s2 := (dis 1 le_rfl (by norm_num)).trans (div_le_div_of_nonneg_right b1 hc.le)
    have s3 := (tm t ht).trans b2
    have s4 := (tm T TT).trans b2
    have R0 : 0 ≤ c * ∫ r in t₀..t, nR (Tt a T g s 0 r) := mul_nonneg hc.le (intervalIntegral.integral_nonneg ht.1 fun r _ => nR_nonneg _)
    have x0 := nX_nonneg (Tt a T g s 0 T)
    have s5 : ∫ r in t₀..T, nR (Tt a T g s 0 r) ≤ K₂ * Y / c := by
      rw [le_div_iff₀ hc]; linarith
    have s6 : ∫ r in t₀..T, (nD (zg a T g r 2) + nR (zg a T g r 1) + nR (Tt a T g s 0 r)) =
        (∫ r in t₀..T, (nR (zg a T g r 1) + nD (zg a T g r (1 + 1)))) + ∫ r in t₀..T, nR (Tt a T g s 0 r) := by
      rw [← intervalIntegral.integral_add ((sub1 (iR 1) T TT).add (sub1 (iD (1 + 1)) T TT)) (sub1 iTR T TT)]
      exact intervalIntegral.integral_congr fun r _ => by simp only [show 1 + 1 = 2 from rfl]; ring
    rw [s6]
    simp only [show 1 + 1 = 2 from rfl] at s1 s2 ⊢
    have K10 : 0 ≤ K₁ * Y / c := by positivity
    have e3 : (2 * K₁ + K₂) * (1 + 1 / c) * Y = 2 * (K₁ * Y) + K₂ * Y + 2 * (K₁ * Y / c) + K₂ * Y / c := by ring
    rw [e3]
    linarith
  · -- the second inequality
    intro t ht
    have s1 := sup 2 (by norm_num) le_rfl t ht
    have s2 := dis 2 (by norm_num) le_rfl
    simp only [show 2 + 1 = 3 from rfl] at s1 s2
    set Y := nX (zg a T g t₀ 2) + nX (zg a T g t₀ 3) + m * J 2 + e with hY
    have b1 : B 2 = K₁ * Y := rfl
    have Y0 : 0 ≤ Y := by
      have y1 := nX_nonneg (zg a T g t₀ 2)
      have y2 := nX_nonneg (zg a T g t₀ 3)
      have y3 : 0 ≤ m * J 2 := mul_nonneg hm (J0 2)
      positivity
    rw [b1] at s1 s2
    have s6 : ∫ r in t₀..T, (nD (zg a T g r 3) + nR (zg a T g r 2)) = ∫ r in t₀..T, (nR (zg a T g r 2) + nD (zg a T g r 3)) :=
      intervalIntegral.integral_congr fun r _ => add_comm _ _
    rw [s6]
    have K10 : 0 ≤ K₁ * Y / c := by positivity
    have K11 : 0 ≤ K₂ * Y := by positivity
    have K12 : 0 ≤ K₂ * Y / c := by positivity
    have e3 : (2 * K₁ + K₂) * (1 + 1 / c) * Y = 2 * (K₁ * Y) + K₂ * Y + 2 * (K₁ * Y / c) + K₂ * Y / c := by ring
    rw [e3]
    linarith

end Kin

end DiffusionWaves.FB.EN
