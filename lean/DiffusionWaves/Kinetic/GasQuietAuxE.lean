-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxX

public import DiffusionWaves.Kinetic.GasQuietAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# The sources in the averaged equation

The kernels of the means have the mean zero in one of the variables. So the products contribute only their oscillation in a square, and the
conserved moments of the derivative in `x` contain two derivatives.
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-! ### Kernels with the mean zero -/

lemma ts_int0 {β : ℝ → ℝ} (h : Ts β) : ∫ r, deriv β r = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (fun r => ((h.smooth.differentiable (by simp)) r).hasDerivAt)
    (h.deriv.smooth.continuous.integrable_of_hasCompactSupport h.deriv.compact) (h.smooth.continuous.integrable_of_hasCompactSupport h.compact)

lemma mol_zero_x {α β : ℝ → ℝ} (h : ∫ q, β q = 0) (Q : ℝ → ℝ) (t x : ℝ) : Mol α β (fun r _ => Q r) t x = 0 := by
  unfold Mol
  have e : ∀ r, ∫ q, α r * β q * Q (t - r) = 0 := fun r => by
    have : (fun q => α r * β q * Q (t - r)) = fun q => α r * Q (t - r) * β q := by funext q; ring
    rw [this, integral_const_mul, h, mul_zero]
  simp only [e, integral_zero]

lemma mol_zero_t {α β : ℝ → ℝ} (h : ∫ r, α r = 0) (Q : ℝ → ℝ) (t x : ℝ) : Mol α β (fun _ q => Q q) t x = 0 := by
  unfold Mol
  have e : ∀ r, ∫ q, α r * β q * Q (x - q) = α r * ∫ q, β q * Q (x - q) := fun r => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)
  simp only [e]
  rw [integral_mul_const, h, zero_mul]

lemma bx_mono_ae {P P' : ℝ → ℝ → ℝ≥0∞} {t x : ℝ} (h : ∀ r ∈ Icc (t - 1) t, ∀ᵐ q, q ∈ Icc (x - 1) x → P r q ≤ P' r q) : bx P t x ≤ bx P' t x :=
  setLIntegral_mono' measurableSet_Icc fun r hr => lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr (h r hr))

/-- A function that is constant in the first variable. -/
lemma bx_time {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t x : ℝ) :
    bx (fun _ q => ∫⁻ w in Icc (t - 1) t, P w q) t x = bx P t x := by
  have hv : volume (Icc (t - 1) t) = 1 := by rw [Real.volume_Icc]; norm_num
  unfold bx
  rw [setLIntegral_const, hv, mul_one, lintegral_lintegral_swap]
  exact (hP.comp measurable_swap).aemeasurable

/-! ### Differences of the products -/

lemma nn1_sqrt (h : Vec3 → ℝ) : nn 1 h = nn 0 fun v => Real.sqrt (ang v) * h v := by
  refine lintegral_congr fun v => ?_
  rw [mul_pow, Real.sq_sqrt (ang_pos v).le, pow_zero, pow_one, one_mul]

lemma gam_diff : ∃ C > (0 : ℝ), ∀ (A : ℝ) (h k : Vec3 → ℝ), Dc A h → Dc A k →
    ni (fun v => Gam h h v - Gam k k v) ≤ ENNReal.ofReal (C * A ^ 2) * nn 1 (fun v => h v - k v) := by
  obtain ⟨C, hC, hr⟩ := rr_ni
  refine ⟨C * 4, by positivity, fun A h k Hh Hk => ?_⟩
  have hA := Hh.nonneg
  have Hd := Hh.sub Hk
  have e : (fun v => Gam h h v - Gam k k v) = rr k fun v => h v - k v := by
    funext v
    have := Gam_square Hk Hd v
    have e2 : (fun w => k w + (h w - k w)) = h := by funext w; ring
    rw [e2] at this
    unfold rr
    rw [this]
    ring
  rw [e]
  have := hr (A + A) k _ (Hk.mono (by linarith)) Hd
  refine this.trans (le_of_eq ?_)
  congr 2
  ring

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C)

include hS hT

lemma slope1 (r : ℝ) {x x₁ x₂ : ℝ} (h₁ : x₁ ∈ Icc (x - 1) x) (h₂ : x₂ ∈ Icc (x - 1) x) :
    nn 1 (fun v => Dg a T g 0 r x₁ v - Dg a T g 0 r x₂ v) ≤ ∫⁻ q in Icc (x - 1) x, nn 1 (Dg a T g 1 r q) := by
  have hm : Measurable fun q : ℝ × Vec3 => Real.sqrt (ang q.2) * Dg a T g 1 r q.1 q.2 :=
    ((Real.continuous_sqrt.measurable.comp FB.measurable_ang).comp measurable_snd).mul
      ((Dg_jm hS hT 1).comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (r, ((q.1, q.2) : Phase))))
  have := slope_nn (F := fun z v => Real.sqrt (ang v) * Dg a T g 0 r z v) (F' := fun z v => Real.sqrt (ang v) * Dg a T g 1 r z v)
    (fun z v => (Dg_deriv hS hT 0 r z v).const_mul _) (fun v => (Dg_smooth hS hT 1 r v).continuous.const_mul _) hm h₁ h₂
  simp only [nn1_sqrt]
  simpa only [mul_sub] using this

/-- The derivative in `x` of a moment. -/
lemma mom_deriv {l : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg l ψ) (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun x => ∫ v, sM v * (ψ v * Dg a T g j t x v)) (∫ v, sM v * (ψ v * Dg a T g (j + 1) t x v)) x := by
  obtain ⟨B, hB⟩ := Dg_dc hS hT (j + 1)
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT j
  have hm : ∀ j x, AEStronglyMeasurable (fun v => sM v * (ψ v * Dg a T g j t x v)) volume := fun j x =>
    (measurable_sM.mul (hψ.1.mul (Dg_meas hS hT j t x))).aestronglyMeasurable
  have hB0 := (hB 0 0).nonneg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (F := fun x v => sM v * (ψ v * Dg a T g j t x v))
    (F' := fun x v => sM v * (ψ v * Dg a T g (j + 1) t x v)) (bound := fun v => B * (sM v * |ψ v|)) univ_mem
    (Eventually.of_forall fun x => hm j x) ((hψ.mul (hB₀ t x).pg).int) (hm (j + 1) x) ?_ ((pg_abs hψ).int.const_mul _) ?_).2
  · refine Eventually.of_forall fun v x _ => ?_
    have h1 := sM_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM v * (|ψ v| * B) := by gcongr; exact (hB t x).le v
      _ = _ := by ring
  · exact Eventually.of_forall fun v x _ => ((Dg_deriv hS hT j t x v).const_mul (ψ v)).const_mul (sM v)

/-- One derivative goes over from the kernel to the function. -/
lemma mom_parts {l : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg l ψ) (j : ℕ) {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) (t x : ℝ) :
    Mol α (deriv β) (fun r q => ∫ v, sM v * (ψ v * Dg a T g j r q v)) t x = Mol α β (fun r q => ∫ v, sM v * (ψ v * Dg a T g (j + 1) r q v)) t x := by
  obtain ⟨K, -, h0⟩ := D0_le hS hT j
  obtain ⟨K', -, h1⟩ := D0_le hS hT (j + 1)
  obtain ⟨C1, -, a1⟩ := mg_av (Dg_jm hS hT j) (h0 0) hψ
  obtain ⟨C2, -, a2⟩ := mg_av (Dg_jm hS hT (j + 1)) (h1 0) hψ
  exact mol_parts hα hβ a1 a2 (fun r q => mom_deriv hS hT hψ j r q)
    (fun r => continuous_iff_continuousAt.mpr fun q => (mom_deriv hS hT hψ (j + 1) r q).continuousAt) t x

include hγ hC

/-- The difference at two times. -/
lemma slope_t {t r : ℝ} (ht : t ∈ Icc (a + 1) T) (hr : r ∈ Icc (t - 1) t) : ∀ᵐ y : ℝ,
    nn 1 (fun v => Dg a T g 0 r y v - Dg a T g 0 t y v) ≤ ∫⁻ z in Icc (t - 1) t, nn 1 (Tc a T g s z y) := by
  have htT : t ∈ Icc a T := ⟨by linarith [ht.1], ht.2⟩
  have hrT : r ∈ Icc a T := ⟨by linarith [ht.1, hr.1], hr.2.trans ht.2⟩
  have mTc := Tc_jm hS hT
  filter_upwards [g_time_ae hS hT hγ hC htT, g_time_ae hS hT hγ hC hrT] with y e1 e2
  obtain ⟨K, hK, hb⟩ := Tc_le hS hT hγ hC
  have mv : ∀ v, Measurable fun z => Tc a T g s z y v := fun v => mTc.comp (by fun_prop : Measurable fun z : ℝ => (z, ((y, v) : Phase)))
  have h3 : ∀ᵐ v : Vec3, ENNReal.ofReal (ang v ^ 1 * (Dg a T g 0 r y v - Dg a T g 0 t y v) ^ 2) ≤
      ∫⁻ z in Icc (t - 1) t, ENNReal.ofReal (ang v ^ 1 * Tc a T g s z y v ^ 2) := by
    filter_upwards [e1, e2] with v f1 f2
    have ii : ∀ y' z' : ℝ, IntervalIntegrable (fun z => Tc a T g s z y v) volume y' z' := fun y' z' => by
      rw [intervalIntegrable_iff]
      exact Integrable.mono' (g := fun _ => K * ang v) (integrableOn_const (by simp [uIoc])) (mv v).aestronglyMeasurable
        (Eventually.of_forall fun z => (hb z y v).1)
    have ha : 0 ≤ ang v ^ 1 := by have := ang_pos v; positivity
    simp only [ENNReal.ofReal_mul ha, ofReal_sq_abs]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have h4 : ‖Dg a T g 0 r y v - Dg a T g 0 t y v‖ₑ ≤ ∫⁻ z in Icc (t - 1) t, ‖Tc a T g s z y v‖ₑ := by
      rw [← eNorm_neg, neg_sub, f1, f2, intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _), intervalIntegral.integral_of_le hr.2]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set fun z hz => ⟨hr.1.trans hz.1.le, hz.2⟩)
    exact (pow_le_pow_left h4 2).trans (ivl_sq (mv v).eNorm t)
  unfold nn
  refine (lintegral_mono_ae h3).trans (le_of_eq ?_)
  refine lintegral_lintegral_swap ?_
  have : Measurable fun q : Vec3 × ℝ => ENNReal.ofReal (ang q.1 ^ 1 * Tc a T g s q.2 y q.1 ^ 2) := by
    have h3 : Measurable fun q : Vec3 × ℝ => Tc a T g s q.2 y q.1 := mTc.comp (by fun_prop : Measurable fun q : Vec3 × ℝ => (q.2, ((y, q.1) : Phase)))
    exact (((FB.measurable_ang.comp measurable_fst).pow_const 1).mul (h3.pow_const 2)).ennreal_ofReal
  exact this.aemeasurable

/-- The averaged source is the averaged difference of the products to their values at a reference point, plus the averaged source `s`. -/
lemma N_ref {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) {G' : ℝ → ℝ → Vec3 → ℝ} (jG' : Jm G') (hG' : ∃ B, ∀ r q, Dc B (G' r q)) (t x : ℝ)
    (h0 : ∀ v, Mol α β (fun r q => Gam (G' r q) (G' r q) v) t x = 0) :
    (∃ K, Bw (fun v => K * ang v ^ 1) fun r q v => Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v - Gam (G' r q) (G' r q) v) ∧
    ni (MV α β (N0 a T g s) t x) ≤ 2 * ni (MV α β (fun r q v => Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v - Gam (G' r q) (G' r q) v) t x) +
      2 * nn 0 (MV α β (Dg a T s 0) t x) := by
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT 0
  obtain ⟨B₁, hB₁⟩ := hG'
  obtain ⟨CG, hCG, hGm⟩ := gam_le
  have p0 := (hB₀ 0 0).nonneg
  have p1 := (hB₁ 0 0).nonneg
  have j0 := Dg_jm hS hT 0
  have jS := Ds_jm hS hT
  have b1 : ∀ r q v, |Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v| ≤ CG * B₀ * B₀ * ang v ^ 1 := fun r q v => by
    rw [pow_one]; exact hGm _ _ _ _ (hB₀ r q) (hB₀ r q) v
  have b2 : ∀ r q v, |Gam (G' r q) (G' r q) v| ≤ CG * B₁ * B₁ * ang v ^ 1 := fun r q v => by
    rw [pow_one]; exact hGm _ _ _ _ (hB₁ r q) (hB₁ r q) v
  have w1 := jm_bw_pg (jm_Gam j0 j0) b1
  have w2 := jm_bw_pg (jm_Gam jG' jG') b2
  have w3 : Bw (fun v => (CG * B₀ * B₀ + CG * B₁ * B₁) * ang v ^ 1) fun r q v => Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v - Gam (G' r q) (G' r q) v :=
    ⟨(jm_Gam j0 j0).sub (jm_Gam jG' jG'), fun r q v => by rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (b1 r q v) (b2 r q v))⟩
  have wS : Bw (fun _ => C) (Dg a T s 0) := ⟨jS, fun r q v => Ds_le hS hT hγ hC r q v⟩
  obtain ⟨KN, hKN, hN⟩ := N0_le hS hT hγ hC
  have wN := jm_bw_pg (N0_jm hS hT) hN
  refine ⟨⟨_, w3⟩, ?_⟩
  set R : ℝ → ℝ → Vec3 → ℝ := fun r q v => Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v - Gam (G' r q) (G' r q) v with hR
  have e : MV α β (N0 a T g s) t x = fun v => MV α β R t x v + MV α β (Dg a T s 0) t x v := by
    funext v
    have aX : Av (CG * B₀ * B₀ * ang v ^ 1 + C) fun r q => R r q v + Dg a T s 0 r q v - 0 + Gam (G' r q) (G' r q) v := by
      refine ⟨(((w3.av v).meas.add (wS.av v).meas).sub measurable_const).add (w2.av v).meas, Eventually.of_forall fun z => ?_⟩
      have h1 := b1 z.1 z.2 v
      have h2 := Ds_le hS hT hγ hC z.1 z.2 v
      have e3 : R z.1 z.2 v + Dg a T s 0 z.1 z.2 v - 0 + Gam (G' z.1 z.2) (G' z.1 z.2) v = Gam (Dg a T g 0 z.1 z.2) (Dg a T g 0 z.1 z.2) v + Dg a T s 0 z.1 z.2 v := by
        simp only [hR]; ring
      rw [e3]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have aY : Av ((CG * B₀ * B₀ + CG * B₁ * B₁) * ang v ^ 1 + C) fun r q => R r q v + Dg a T s 0 r q v := by
      refine ⟨(w3.av v).meas.add (wS.av v).meas, Eventually.of_forall fun z => ?_⟩
      exact (abs_add_le _ _).trans (add_le_add (w3.bd z.1 z.2 v) (wS.bd z.1 z.2 v))
    unfold MV
    rw [mol_lin hα hβ (wN.av v) aY (w2.av v) 1 1 (Eventually.of_forall fun z => by simp only [N0, hR]; ring), h0 v,
      mol_lin hα hβ aY (w3.av v) (wS.av v) 1 1 (Eventually.of_forall fun z => by ring)]
    ring
  rw [e]
  have m1 := (mv_jm hα hβ w3.jm).slice t x
  have m2 := (mv_jm hα hβ jS).slice t x
  exact (ni_add m1 m2).trans (add_le_add le_rfl (mul_le_mul_right (ni_le _) _))

end Kin

/-! ### The two sources -/

/-- **The source for the derivative in `x`.** -/
theorem src_x : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, ∀ t : ℝ, (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x,
      ni (MV chi (deriv chi) (N0 a T g s) t x) + ENNReal.ofReal (m5 (MV chi (deriv (deriv chi)) (Dg a T g 0) t x)) ≤
        K * (ENNReal.ofReal (η ^ 2) * bx (pG a T g 1) t x + bx (fun t x => nn 0 (Dg a T g 2 t x)) t x + bx (pS a T s) t x) := by
  have tc := ts_chi
  obtain ⟨A₁, hA₁, h1⟩ := mv_ni tc tc.deriv
  obtain ⟨A₂, hA₂, h2⟩ := mv_nn tc tc.deriv
  obtain ⟨A₃, hA₃, h3⟩ := mol_sq tc tc
  obtain ⟨Cd, hCd, hd⟩ := gam_diff
  obtain ⟨M, hM, hmg⟩ := mg_sq
  set K₁ : ℝ≥0∞ := 2 * (ENNReal.ofReal A₁ * ENNReal.ofReal Cd) with hK₁
  set K₂ : ℝ≥0∞ := 2 * ENNReal.ofReal A₂ with hK₂
  set K₃ : ℝ≥0∞ := 5 * (ENNReal.ofReal A₃ * M) with hK₃
  have t1 : K₁ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have t2 : K₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have t3 : K₃ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)
  refine ⟨K₁ + K₂ + K₃, ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨t1, t2⟩, t3⟩, fun {p γ C ε a b T f d₁ g s} hS hT hγ hC η t hDc x => ?_⟩
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT 0
  have j0 := Dg_jm hS hT 0
  have jG' : Jm fun r _ => Dg a T g 0 r x := j0.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, ((x, q.2.2) : Phase)))
  obtain ⟨⟨K', wR⟩, n1⟩ := N_ref hS hT hγ hC tc tc.deriv jG' ⟨B₀, fun r _ => hB₀ r x⟩ t x
    fun v => mol_zero_x (ts_int0 tc) (fun r => Gam (Dg a T g 0 r x) (Dg a T g 0 r x) v) t x
  have mG1 : Measurable (Function.uncurry (pG a T g 1)) := jm_nn (Dg_jm hS hT 1) 1
  -- the products
  have b1 : ni (MV chi (deriv chi) (fun r q v => Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v - Gam (Dg a T g 0 r x) (Dg a T g 0 r x) v) t x) ≤
      ENNReal.ofReal A₁ * (ENNReal.ofReal Cd * (ENNReal.ofReal (η ^ 2) * bx (pG a T g 1) t x)) := by
    refine (h1 _ _ wR t x).trans (mul_le_mul_right ?_ _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCd.le, ← bx_const_mul ENNReal.ofReal_ne_top,
      ← bx_line (P := fun r q => ENNReal.ofReal (Cd * η ^ 2) * pG a T g 1 r q)]
    refine bx_mono_ae fun r hr => Eventually.of_forall fun q hq => ?_
    refine (hd η _ _ (hDc r hr q) (hDc r hr x)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (slope1 hS hT r hq ⟨by linarith, le_rfl⟩) _
  have wS : Bw (fun _ => C) (Dg a T s 0) := ⟨Ds_jm hS hT, fun r q v => Ds_le hS hT hγ hC r q v⟩
  have b2 : nn 0 (MV chi (deriv chi) (Dg a T s 0) t x) ≤ ENNReal.ofReal A₂ * bx (pS a T s) t x := h2 _ _ wS 0 t x
  -- the moments
  have b3 : ENNReal.ofReal (m5 (MV chi (deriv (deriv chi)) (Dg a T g 0) t x)) ≤ K₃ * bx (fun t x => nn 0 (Dg a T g 2 t x)) t x := by
    obtain ⟨K0, -, hK0⟩ := D0_le hS hT 0
    have hj : ∀ j : Fin 9, ENNReal.ofReal (mg (MV chi (deriv (deriv chi)) (Dg a T g 0) t x) j ^ 2) ≤
        ENNReal.ofReal A₃ * M * bx (fun t x => nn 0 (Dg a T g 2 t x)) t x := by
      intro j
      rw [mv_mg tc tc.deriv.deriv j0 (hK0 0) j t x]
      have e : Mol chi (deriv (deriv chi)) (fun r q => mg (Dg a T g 0 r q) j) t x = Mol chi chi (fun r q => mg (Dg a T g 2 r q) j) t x :=
        (mom_parts hS hT (pg_phi j) 0 tc tc.deriv t x).trans (mom_parts hS hT (pg_phi j) 1 tc tc t x)
      rw [e]
      obtain ⟨C', av⟩ := mgD_av hS hT 2 j
      refine (h3 C' _ av t x).trans ?_
      rw [mul_assoc, ← bx_const_mul hM]
      exact mul_le_mul_right (bx_mono fun r _ q => hmg _ (Dg_meas hS hT 2 r q) j) _
    unfold m5
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    set Z := bx (fun t x => nn 0 (Dg a T g 2 t x)) t x
    calc _ ≤ ENNReal.ofReal A₃ * M * Z + ENNReal.ofReal A₃ * M * Z + ENNReal.ofReal A₃ * M * Z + ENNReal.ofReal A₃ * M * Z + ENNReal.ofReal A₃ * M * Z := by
          gcongr <;> exact hj _
      _ = _ := by rw [hK₃]; ring
  set X := ENNReal.ofReal (η ^ 2) * bx (pG a T g 1) t x
  set Y := bx (fun t x => nn 0 (Dg a T g 2 t x)) t x
  set Z := bx (pS a T s) t x
  calc _ ≤ (2 * (ENNReal.ofReal A₁ * (ENNReal.ofReal Cd * X)) + 2 * (ENNReal.ofReal A₂ * Z)) + K₃ * Y :=
        add_le_add (n1.trans (add_le_add (mul_le_mul_right b1 _) (mul_le_mul_right b2 _))) b3
    _ = K₁ * X + K₂ * Z + K₃ * Y := by rw [hK₁, hK₂]; ring
    _ ≤ (K₁ + K₂ + K₃) * X + (K₁ + K₂ + K₃) * Z + (K₁ + K₂ + K₃) * Y := by
        gcongr
        · exact le_self_add.trans le_self_add
        · exact le_add_self.trans le_self_add
        · exact le_add_self
    _ = _ := by ring

/-- **The source for the derivative in the time.** -/
theorem src_t : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, ∀ t ∈ Icc (a + 1) T, (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x,
      ni (MV (deriv chi) chi (N0 a T g s) t x) + ENNReal.ofReal (m5 (MV (deriv chi) (deriv chi) (Dg a T g 0) t x)) ≤
        K * (ENNReal.ofReal (η ^ 2) * bx (fun t x => nn 1 (Tc a T g s t x)) t x + bx (fun t x => nn 0 (Dg a T g 2 t x)) t x + bx (pS a T s) t x) := by
  have tc := ts_chi
  obtain ⟨A₁, hA₁, h1⟩ := mv_ni tc.deriv tc
  obtain ⟨A₂, hA₂, h2⟩ := mv_nn tc.deriv tc
  obtain ⟨A₃, hA₃, h3⟩ := mol_sq tc tc
  obtain ⟨A₄, hA₄, h4⟩ := mol_sq tc tc.deriv
  obtain ⟨Cd, hCd, hd⟩ := gam_diff
  obtain ⟨M, hM, hmg⟩ := mg_sq
  set c₁ : ℝ≥0∞ := ∑ j : Fin 9, nn 0 (fun v => sM v * (phi j v * v 0)) with hc₁
  have hc : c₁ ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun j _ => ((pg_phi j).mul (pg_co 0)).nn 0).ne
  have hle : ∀ j : Fin 9, nn 0 (fun v => sM v * (phi j v * v 0)) ≤ c₁ := fun j =>
    Finset.single_le_sum (f := fun j : Fin 9 => nn 0 (fun v => sM v * (phi j v * v 0))) (fun _ _ => zero_le) (Finset.mem_univ j)
  set K₁ : ℝ≥0∞ := 2 * (ENNReal.ofReal A₁ * ENNReal.ofReal Cd) with hK₁
  set K₂ : ℝ≥0∞ := 2 * ENNReal.ofReal A₂ with hK₂
  set K₃ : ℝ≥0∞ := 5 * (2 * (ENNReal.ofReal A₄ * M) + 2 * (ENNReal.ofReal A₃ * c₁)) with hK₃
  have t1 : K₁ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have t2 : K₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have t3 : K₃ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM),
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)⟩)
  refine ⟨K₁ + K₂ + K₃, ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨t1, t2⟩, t3⟩, fun {p γ C ε a b T f d₁ g s} hS hT hγ hC η t ht hDc x => ?_⟩
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT 0
  have j0 := Dg_jm hS hT 0
  have jG' : Jm fun _ q => Dg a T g 0 t q := j0.comp (by fun_prop : Measurable fun q : ℝ × Phase => (t, ((q.2.1, q.2.2) : Phase)))
  obtain ⟨⟨K', wR⟩, n1⟩ := N_ref hS hT hγ hC tc.deriv tc jG' ⟨B₀, fun _ q => hB₀ t q⟩ t x
    fun v => mol_zero_t (ts_int0 tc) (fun q => Gam (Dg a T g 0 t q) (Dg a T g 0 t q) v) t x
  have mT1 : Measurable (Function.uncurry fun t x => nn 1 (Tc a T g s t x)) := jm_nn (Tc_jm hS hT) 1
  -- the products
  have b1 : ni (MV (deriv chi) chi (fun r q v => Gam (Dg a T g 0 r q) (Dg a T g 0 r q) v - Gam (Dg a T g 0 t q) (Dg a T g 0 t q) v) t x) ≤
      ENNReal.ofReal A₁ * (ENNReal.ofReal Cd * (ENNReal.ofReal (η ^ 2) * bx (fun t x => nn 1 (Tc a T g s t x)) t x)) := by
    refine (h1 _ _ wR t x).trans (mul_le_mul_right ?_ _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCd.le, ← bx_const_mul ENNReal.ofReal_ne_top,
      ← bx_time (P := fun r q => ENNReal.ofReal (Cd * η ^ 2) * nn 1 (Tc a T g s r q)) (mT1.const_mul _)]
    refine bx_mono_ae fun r hr => ?_
    filter_upwards [slope_t hS hT hγ hC ht hr] with q hq _
    refine (hd η _ _ (hDc r hr q) (hDc t ⟨by linarith, le_rfl⟩ q)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hq _
  have wS : Bw (fun _ => C) (Dg a T s 0) := ⟨Ds_jm hS hT, fun r q v => Ds_le hS hT hγ hC r q v⟩
  have b2 : nn 0 (MV (deriv chi) chi (Dg a T s 0) t x) ≤ ENNReal.ofReal A₂ * bx (pS a T s) t x := h2 _ _ wS 0 t x
  -- the moments
  set Y := bx (fun t x => nn 0 (Dg a T g 2 t x)) t x with hY
  set Z := bx (pS a T s) t x with hZ
  have b3 : ENNReal.ofReal (m5 (MV (deriv chi) (deriv chi) (Dg a T g 0) t x)) ≤ K₃ * (Y + Z) := by
    obtain ⟨K0, -, hK0⟩ := D0_le hS hT 0
    obtain ⟨K1, -, hK1⟩ := D0_le hS hT 1
    obtain ⟨K2, -, hK2⟩ := D0_le hS hT 2
    have hj : ∀ j : Fin 9, j ≤ 4 → ENNReal.ofReal (mg (MV (deriv chi) (deriv chi) (Dg a T g 0) t x) j ^ 2) ≤
        (2 * (ENNReal.ofReal A₄ * M) + 2 * (ENNReal.ofReal A₃ * c₁)) * (Y + Z) := by
      intro j hj
      have pj : Pg 4 fun v => phi j v * v 0 := (pg_phi j).mul (pg_co 0)
      rw [mv_mg tc.deriv tc.deriv j0 (hK0 0) j t x]
      obtain ⟨C0, a0⟩ := mgD_av hS hT 0 j
      obtain ⟨KT, hKT⟩ := mgT_le hS hT hγ hC j
      have mT := mgT_jm hS hT hγ hC j
      have e1 := mol_time tc tc.deriv a0 mT hKT hT.1 (fun r hr => (gm_time hS hT hγ hC hr).mono fun y hy => hy j) ht x
      rw [e1]
      obtain ⟨CS, -, aS⟩ := mg_av (Ds_jm hS hT) (K := C) (k := 0) (fun r q v => by rw [pow_zero, mul_one]; exact Ds_le hS hT hγ hC r q v) (pg_phi j)
      obtain ⟨CD, -, aD⟩ := mg_av (Dg_jm hS hT 1) (hK1 0) pj
      obtain ⟨CE, -, aE⟩ := mg_av (Dg_jm hS hT 2) (hK2 0) pj
      have e2 : ∀ r q, mg (Tc a T g s r q) j = (∫ v, sM v * (phi j v * Dg a T s 0 r q v)) - ∫ v, sM v * (phi j v * v 0 * Dg a T g 1 r q v) := by
        intro r q
        obtain ⟨B₁, hB₁⟩ := Dg_dc hS hT 1
        have := mg_TT (hB₀ r q) (hB₁ r q).pg (Ds_pg hS hT hγ hC r q) j hj
        unfold Tc
        exact this
      have aT : Av KT fun r q => mg (Tc a T g s r q) j := ⟨mT, Eventually.of_forall fun z => hKT z.1 z.2⟩
      rw [mol_lin tc tc.deriv aT aS aD 1 (-1) (Eventually.of_forall fun z => by rw [e2]; ring), mom_parts hS hT pj 1 tc tc t x]
      refine (ofReal_add_sq _ _).trans ?_
      rw [one_mul, neg_one_mul, neg_sq]
      have c1 : ENNReal.ofReal (Mol chi (deriv chi) (fun r q => ∫ v, sM v * (phi j v * Dg a T s 0 r q v)) t x ^ 2) ≤ ENNReal.ofReal A₄ * (M * Z) := by
        refine (h4 CS _ aS t x).trans (mul_le_mul_right ?_ _)
        rw [hZ, ← bx_const_mul hM]
        exact bx_mono fun r _ q => hmg _ ((Ds_jm hS hT).slice r q) j
      have c2 : ENNReal.ofReal (Mol chi chi (fun r q => ∫ v, sM v * (phi j v * v 0 * Dg a T g 2 r q v)) t x ^ 2) ≤ ENNReal.ofReal A₃ * (c₁ * Y) := by
        refine (h3 CE _ aE t x).trans (mul_le_mul_right ?_ _)
        rw [hY, ← bx_const_mul hc]
        refine bx_mono fun r _ q => ?_
        have := csL (φ := fun v => sM v * (phi j v * v 0)) (measurable_sM.mul pj.1) (Dg_meas hS hT 2 r q)
        simp only [mul_assoc] at this ⊢
        exact this.trans (mul_le_mul_left (by simpa only [mul_assoc] using hle j) _)
      calc _ ≤ 2 * (ENNReal.ofReal A₄ * (M * Z)) + 2 * (ENNReal.ofReal A₃ * (c₁ * Y)) := add_le_add (mul_le_mul_right c1 _) (mul_le_mul_right c2 _)
        _ = 2 * (ENNReal.ofReal A₄ * M) * Z + 2 * (ENNReal.ofReal A₃ * c₁) * Y := by ring
        _ ≤ (2 * (ENNReal.ofReal A₄ * M) + 2 * (ENNReal.ofReal A₃ * c₁)) * Z + (2 * (ENNReal.ofReal A₄ * M) + 2 * (ENNReal.ofReal A₃ * c₁)) * Y :=
            add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
        _ = _ := by ring
    unfold m5
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    calc _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (hj 0 (by decide)) (hj 1 (by decide))) (hj 2 (by decide))) (hj 3 (by decide)))
          (hj 4 (by decide))
      _ = _ := by rw [hK₃]; ring
  set X := ENNReal.ofReal (η ^ 2) * bx (fun t x => nn 1 (Tc a T g s t x)) t x
  calc _ ≤ (2 * (ENNReal.ofReal A₁ * (ENNReal.ofReal Cd * X)) + 2 * (ENNReal.ofReal A₂ * Z)) + K₃ * (Y + Z) :=
        add_le_add (n1.trans (add_le_add (mul_le_mul_right b1 _) (mul_le_mul_right b2 _))) b3
    _ = K₁ * X + K₃ * Y + (K₂ + K₃) * Z := by rw [hK₁, hK₂]; ring
    _ ≤ (K₁ + K₂ + K₃) * X + (K₁ + K₂ + K₃) * Y + (K₁ + K₂ + K₃) * Z := by
        gcongr
        · exact le_self_add.trans le_self_add
        · exact le_add_self
        · exact le_add_self
    _ = _ := by ring

end DiffusionWaves.GQ
