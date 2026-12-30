-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.OptimalAuxB

public import DiffusionWaves.Line.ShearBalance

import Mathlib

@[expose] public section

/-!
# The balance of the momentum in the mass coordinate, away from the wall
-/

namespace DiffusionWaves.WallOpt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma half_y_cont {T x₀ : ℝ} {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Continuous (y r) := by
  have hm : MapsTo (fun x : ℝ => (r, x)) univ (Icc 0 T ×ˢ univ) := fun x _ => ⟨hr, mem_univ _⟩
  exact continuousOn_univ.mp (hy.cont.comp (continuous_const.prodMk continuous_id).continuousOn hm)

lemma half_endpoint {p W ρ θ T R B x₀ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ}
    (hb : HalfGas p W 0 T f)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (i : Fin 3) {r : ℝ} (hr : r ∈ Icc 0 T)
    (hφy : ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0) :
    (∫ z : Phase, φ z.1 * (f r z * sbK χ i R r (y r z.1) z.2)) =
      sbMom χ i R (y r) (fun z => f r z - eqGas ρ 0 θ z) := by
  have hR0 : 0 < R := by linarith
  have hcx : ∀ x, χ (y r x / R) ≠ 0 → φ x = 1 := fun x hx => by
    refine (hφy x ?_).1
    by_contra hn
    refine hx (hχ.zero _ ?_)
    rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0]
    exact lt_of_not_ge hn
  have hc : Continuous (fun x => χ (y r x / R)) := hχ.smooth.continuous.comp ((half_y_cont hy hr).div_const R)
  have hcs : HasCompactSupport (fun x => χ (y r x / R)) := hφs.mono fun x hx => by
    rw [Function.mem_support, hcx x hx]; exact one_ne_zero
  have hfm : Measurable (f r) := MassCoordAux.measurable_time hb.meas r
  obtain ⟨K, hK, hKa⟩ := gas_adm hb.hp hρ hθ
  obtain ⟨i1, e1⟩ := slab_fubini hc hcs (G := fun z => z.2 i * f r z) (by fun_prop) (A := 1 * (W * ∫ v : Vec3, ang v ^ (-(p - 2)))) (by
    filter_upwards [hb.slice hr] with x hx
    exact velAdm_int_le hb.hp hb.hW hx (k := fun v => v i) (by fun_prop) zero_le_one (fun v => by rw [one_mul]; exact coord_ang_sq i v))
  have hMm : Measurable (eqGas ρ 0 θ) := by unfold eqGas maxwellian; fun_prop
  obtain ⟨i2, e2⟩ := slab_fubini hc hcs (G := fun z => z.2 i * eqGas ρ 0 θ z) (by fun_prop) (A := 1 * (K * ∫ v : Vec3, ang v ^ (-(p - 2)))) (by
    refine Eventually.of_forall fun x => ?_
    exact velAdm_int_le hb.hp hK hKa (k := fun v => v i) (by fun_prop) zero_le_one (fun v => by rw [one_mul]; exact coord_ang_sq i v))
  have e3 : (∫ z : Phase, χ (y r z.1 / R) * (z.2 i * eqGas ρ 0 θ z)) = 0 := by
    rw [e2]
    simp only [eqGas, gas_coord_zero, mul_zero, integral_zero]
  unfold sbMom
  have h1 : ∀ z : Phase, χ (y r z.1 / R) * (z.2 i * (f r z - eqGas ρ 0 θ z)) =
      χ (y r z.1 / R) * (z.2 i * f r z) - χ (y r z.1 / R) * (z.2 i * eqGas ρ 0 θ z) := fun z => by ring
  simp only [h1]
  rw [integral_sub i1 i2, e3, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [sbK]
  by_cases hz : χ (y r z.1 / R) = 0
  · rw [hz]; ring
  · rw [hcx _ hz]; ring

lemma half_collisions {p W T : ℝ} {f : ℝ → Phase → ℝ} (hb : HalfGas p W 0 T f) (i : Fin 3)
    {r : ℝ} (hr : r ∈ Icc 0 T) {c : ℝ → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun z : Phase => c z.1 * (z.2 i * Q (fun w => f r (z.1, w)) z.2)) volume ∧
      (∫ z : Phase, c z.1 * (z.2 i * Q (fun w => f r (z.1, w)) z.2)) = 0 := by
  have hQm : Measurable (fun z : Phase => Q (fun w => f r (z.1, w)) z.2) :=
    MassCoordAux.measurable_time (f := fun s z => Q (fun w => f s (z.1, w)) z.2) (MassCoordAux.measurable_Qf hb.meas) r
  have hvm : Measurable (fun z : Phase => z.2 i) := by fun_prop
  obtain ⟨i1, e1⟩ := slab_fubini hc hcs (G := fun z => z.2 i * Q (fun w => f r (z.1, w)) z.2) (hvm.mul hQm)
    (A := (MassCoordAux.collC p W).toReal) (by
    filter_upwards [hb.slice hr] with x hx
    obtain ⟨j1, _, j3⟩ := Q_coord hb.hp hb.hW hx i
    exact ⟨j1, j3⟩)
  refine ⟨i1, ?_⟩
  rw [e1]
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  filter_upwards [hb.slice hr] with x hx
  rw [(Q_coord hb.hp hb.hW hx i).2.1, mul_zero]

lemma half_stress {p W T : ℝ} {f : ℝ → Phase → ℝ} (hb : HalfGas p W 0 T f) (i : Fin 3)
    {r : ℝ} (hr : r ∈ Icc 0 T) {c : ℝ → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun z : Phase => c z.1 *
        ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)) volume ∧
      (∫ z : Phase, c z.1 * ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)) =
        ∫ x : ℝ, c x * shearFlux i (fun v => f r (x, v)) := by
  have hfm : Measurable (f r) := MassCoordAux.measurable_time hb.meas r
  have hρm : Measurable (fun x : ℝ => dens (fun v => f r (x, v))) :=
    (MassCoordAux.measurable_rho hb.meas).comp (measurable_const.prodMk measurable_id)
  have hjm : Measurable (fun x : ℝ => massFlux (fun v => f r (x, v))) :=
    (MassCoordAux.measurable_flux hb.meas).comp (measurable_const.prodMk measurable_id)
  have h1 : Measurable (fun z : ℝ × Vec3 => dens (fun v => f r (z.1, v))) := hρm.comp measurable_fst
  have h2 : Measurable (fun z : ℝ × Vec3 => massFlux (fun v => f r (z.1, v))) := hjm.comp measurable_fst
  have h3 : Measurable (fun z : ℝ × Vec3 => z.2 0) := by fun_prop
  have h4 : Measurable (fun z : ℝ × Vec3 => z.2 i) := by fun_prop
  exact slab_fubini hc hcs
    (G := fun z => (z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)
    ((((h3.mul h1).sub h2).mul h4).mul hfm)
    (A := 2 * (MassCoordAux.momC p W : ℝ) * (W * ∫ v : Vec3, ang v ^ (-(p - 2)))) (by
    filter_upwards [hb.slice hr, hb.bounds hr] with x hx hbx
    exact velAdm_int_le hb.hp hb.hW hx (k := fun v => (v 0 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v))) * v i)
      (by fun_prop) (by positivity) (flux_weight (NNReal.coe_nonneg _) hbx.1 hbx.2 i))

lemma half_source_integral {p W T R B x₀ : ℝ}
    {f : ℝ → Phase → ℝ}
    (hb : HalfGas p W 0 T f)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφs : HasCompactSupport φ)
    (i : Fin 3) {r : ℝ} (hr : r ∈ Icc 0 T)
    (hφy : ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0) :
    (∫ z : Phase, sbSource χ φ i R f y r z) =
      ∫ x : ℝ, sbD χ R (y r x) * shearFlux i (fun v => f r (x, v)) := by
  have hR0 : 0 < R := by linarith
  have hin : ∀ x, ¬ 2 < |y r x / R| → φ x = 1 ∧ deriv φ x = 0 := fun x hx => by
    refine hφy x ?_
    rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0] at hx
    exact not_lt.mp hx
  have hc : Continuous (fun x => χ (y r x / R)) := hχ.smooth.continuous.comp ((half_y_cont hy hr).div_const R)
  have hcs : HasCompactSupport (fun x => χ (y r x / R)) := hφs.mono fun x hx => by
    rw [Function.mem_support, (hin x fun h => hx (hχ.zero _ h)).1]; exact one_ne_zero
  have hd : Continuous (fun x => sbD χ R (y r x)) :=
    ((hχ.smooth.continuous_deriv le_rfl).comp ((half_y_cont hy hr).div_const R)).div_const R
  have hds : HasCompactSupport (fun x => sbD χ R (y r x)) := hφs.mono fun x hx => by
    rw [Function.mem_support, (hin x fun h => hx (by simp [sbD, hχ.deriv_zero _ h])).1]; exact one_ne_zero
  obtain ⟨i1, e1⟩ := half_collisions hb i hr hc hcs
  obtain ⟨i2, e2⟩ := half_stress hb i hr hd hds
  calc (∫ z : Phase, sbSource χ φ i R f y r z) = ∫ z : Phase, (χ (y r z.1 / R) * (z.2 i * Q (fun w => f r (z.1, w)) z.2) +
      sbD χ R (y r z.1) * ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)) :=
        integral_congr_ae (Eventually.of_forall fun z => sbSource_eq hχ i f y r z (hin z.1))
    _ = _ := by rw [integral_add i1 i2, e1, zero_add, e2]

lemma half_balance {p W ρ θ T R B x₀ η : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ}
    (hb : HalfGas p W 0 T f)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hη : 0 < η) (hφ0 : ∀ x ≤ η, φ x = 0 ∧ deriv φ x = 0)
    (hφy : ∀ r ∈ Icc 0 T, ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0)
    (i : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    sbMom χ i R (y t) (fun z => f t z - eqGas ρ 0 θ z) -
      sbMom χ i R (y s) (fun z => f s z - eqGas ρ 0 θ z) =
      ∫ r in s..t, ∫ x : ℝ, sbD χ R (y r x) * shearFlux i (fun v => f r (x, v)) := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  rw [← half_endpoint hρ hθ hb hy hχ hR hφ hφs i ht' (hφy t ht'),
    ← half_endpoint hρ hθ hb hy hχ hR hφ hφs i hs' (hφy s hs')]
  calc
    _ = ∫ r in s..t, ∫ z : Phase, sbSource χ φ i R f y r z :=
      half_test_balance hη hb hy hφ hφs hφ0
        (k := sbK χ i R) (sbK_meas hχ i R)
        (fun r _ a v => sbK_smooth hχ i R r a v)
        (Ck := B + 1) (fun r _ a v => sbK_bound hχ hR i r a v)
        hs hst ht
    _ = _ := by
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
      exact half_source_integral hb hy hχ hR hφs i hr' (hφy r hr')

lemma half_rate_bound {p W T R B A L : ℝ}
    {f : ℝ → Phase → ℝ}
    (hb : HalfGas p W 0 T f)
    {χ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hA : 0 < A) (hL : 0 < L) (i : Fin 3)
    (hS : ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ k > (0 : ℝ),
      ENNReal.ofReal |shearFlux i g| ≤
        ENNReal.ofReal (A / k) + ENNReal.ofReal k * entProd g)
    {r : ℝ} (hr : r ∈ Icc 0 T) {Y : ℝ → ℝ}
    (hcover : ∃ a : ℝ, ∀ x, |Y x| ≤ 2 * R → x ∈ Icc a (a + L * R))
    {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal |∫ x : ℝ, sbD χ R (Y x) * shearFlux i (fun v => f r (x, v))| ≤
      ENNReal.ofReal (B ^ 2 * A * L / (u * R)) +
        ENNReal.ofReal u * ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) := by
  obtain ⟨a, ha⟩ := hcover
  have hB := hχ.pos
  have hR₀ : 0 < R := by linarith
  let k := u * R / B
  have hk : 0 < k := by unfold k; positivity
  let J := Icc a (a + L * R)
  let G : ℝ → ℝ≥0∞ := J.indicator (fun _ => ENNReal.ofReal (B / R * (A / k)))
  have hG : Measurable G := measurable_const.indicator measurableSet_Icc
  have hGI : (∫⁻ x, G x) = ENNReal.ofReal (B ^ 2 * A * L / (u * R)) := by
    unfold G J
    rw [lintegral_indicator measurableSet_Icc, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc,
      show a + L * R - a = L * R by ring, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold k
    field_simp
    <;> ring
  rw [← hGI]
  apply sb_integral_estimate hG ENNReal.ofReal_ne_top
  filter_upwards [hb.slice hr] with x hx
  by_cases hy : |Y x| ≤ 2 * R
  · have hmem : x ∈ J := ha x hy
    have hd : |sbD χ R (Y x)| ≤ B / R := by
      unfold sbD
      rw [abs_div, abs_of_pos hR₀]
      exact div_le_div_of_nonneg_right (hχ.deriv_bound _) hR₀.le
    have hku : B / R * k = u := by
      unfold k
      field_simp
    rw [show G x = ENNReal.ofReal (B / R * (A / k)) from indicator_of_mem hmem _,
      Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hd) (hS _ hx k hk)).trans ?_
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hku]
  · have hbig : 2 < |Y x / R| := by
      rw [abs_div, abs_of_pos hR₀, lt_div_iff₀ hR₀]
      exact lt_of_not_ge hy
    simp only [sbD, hχ.deriv_zero _ hbig, zero_div, zero_mul, enorm_zero]
    exact bot_le

/-- The change of the momentum in the layer is bounded by the entropy production. -/
lemma half_change {p W ρ θ T R B A L x₀ η h : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} (hb : HalfGas p W 0 T f)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hη : 0 < η) (hφ0 : ∀ x ≤ η, φ x = 0 ∧ deriv φ x = 0)
    (hφy : ∀ r ∈ Icc 0 T, ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0)
    (hA : 0 < A) (hL : 0 < L) (i : Fin 3)
    (hS : ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ k > (0 : ℝ),
      ENNReal.ofReal |shearFlux i g| ≤
        ENNReal.ofReal (A / k) + ENNReal.ofReal k * entProd g)
    (hcover : ∀ r ∈ Icc 0 T, ∃ a : ℝ, ∀ x, |y r x| ≤ 2 * R → x ∈ Icc a (a + L * R))
    {t : ℝ} (ht : t ∈ Icc 0 T) (hh : 0 ≤ h) (hprod : totalProd f 0 t ≤ ENNReal.ofReal h) {u : ℝ} (hu : 0 < u) :
    |sbMom χ i R (y t) (fun z => f t z - eqGas ρ 0 θ z) -
      sbMom χ i R (y 0) (fun z => f 0 z - eqGas ρ 0 θ z)| ≤
      B ^ 2 * A * L * (t - 0) / (u * R) + u * h := by
  rw [half_balance hρ hθ hb hy hχ hR hφ hφs hη hφ0 hφy i le_rfl ht.1 ht.2]
  have hB := hχ.pos
  refine sb_time_bound ht.1 (by positivity) hu (by linarith) hh hprod ?_
  intro r hr
  have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
  exact half_rate_bound hb hχ hR hA hL i hS hr' (hcover r hr') hu

/-- A cut-off that is one on `[2, U]` and zero for `x ≤ 1`. -/
lemma half_cut {U : ℝ} (hU : 2 ≤ U) : ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    (∀ x ≤ 1, φ x = 0 ∧ deriv φ x = 0) ∧ ∀ x ∈ Icc 2 U, φ x = 1 ∧ deriv φ x = 0 := by
  let b : ContDiffBump ((U + 2) / 2 : ℝ) := ⟨(U - 2) / 2 + 1 / 4, (U - 2) / 2 + 1 / 2, by linarith, by linarith⟩
  have hz : ∀ x < 3 / 2, b x = 0 := fun x hx => by
    apply b.zero_of_le_dist
    change (U - 2) / 2 + 1 / 2 ≤ _
    rw [Real.dist_eq, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have ho : ∀ x ∈ Ioo (7 / 4 : ℝ) (U + 1 / 4), b x = 1 := fun x hx => by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change _ ≤ (U - 2) / 2 + 1 / 4
    exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun x => b x, b.contDiff, b.hasCompactSupport, fun x hx => ⟨hz x (by linarith), ?_⟩, fun x hx => ⟨ho x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩⟩
  · have h : (fun x => b x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show x < 3 / 2 by linarith)] with u hu
      exact hz u hu
    rw [h.deriv_eq, deriv_const]
  · have h : (fun x => b x) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show (7 / 4 : ℝ) < x by linarith [hx.1]) (show x < U + 1 / 4 by linarith [hx.2])] with u hu
      exact ho u hu
    rw [h.deriv_eq, deriv_const]

end DiffusionWaves.WallOpt
