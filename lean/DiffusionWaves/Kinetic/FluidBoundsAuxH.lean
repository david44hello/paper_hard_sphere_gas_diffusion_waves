-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxD

public import DiffusionWaves.Kinetic.FluidBoundsAuxG

public import GasFollowsEuler.Steps.TestBalance

import Mathlib.Tactic

@[expose] public section

/-!
# The conservation laws for the means
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux GasFollowsEuler.LinInv

open scoped ENNReal Topology

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- `∫ |Q(F, F) ψ| dv` is bounded for `|ψ| ≤ Ψ ⟨v⟩²`. -/
lemma Q_abs {K : ℝ} {F ψ : Vec3 → ℝ} {Ψ : ℝ} (hF : PBd p K F) (hp : 6 < p) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ)
    (hb : ∀ v, |ψ v| ≤ Ψ * ang v ^ (2 : ℝ)) :
    (∫⁻ v, ‖Q F v * ψ v‖ₑ) ≤ ENNReal.ofReal (4 * Ψ * (wInt 3 F * wInt 3 F)) := by
  have h2 : (2 : ℝ) + 1 < p - 3 := by linarith
  obtain ⟨iG, bG⟩ := gainI_integrable hF hF (by norm_num) h2 hΨ hψ hb
  obtain ⟨iL, bL⟩ := lossI_integrable hF hF (by norm_num) h2 hΨ hψ hb
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at bG bL
  have key : ∀ {H : (Vec3 × Vec3) × Sphere2 → ℝ} {J : Vec3 → ℝ}, Integrable H collMeasure →
      (∀ v, J v = ∫ w : Vec3, ∫ σ : Sphere2, H ((v, w), σ) ∂sphereProb) → (∫⁻ v, ‖J v‖ₑ) ≤ ENNReal.ofReal (∫ q, ‖H q‖ ∂collMeasure) := by
    intro H J hH hJ
    rw [ofReal_integral_norm_eq_lintegral_eNorm hH, lintegral_prod _ hH.aestronglyMeasurable.eNorm]
    have hm : AEMeasurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2, ‖H (p, σ)‖ₑ ∂sphereProb) (volume.prod volume) :=
      hH.aestronglyMeasurable.eNorm.lintegral_prod_right'
    rw [lintegral_prod _ hm]
    refine lintegral_mono fun v => ?_
    rw [hJ v]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => eNorm_integral_le_lintegral_eNorm _)
  have hG := key (J := fun v => Qplus F F v * ψ v) iG fun v => by
    unfold gainI Qplus
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_mul_const]
  have hL := key (J := fun v => F v * nu F v * ψ v) iL fun v => by
    unfold lossI nu
    simp only [integral_const, probReal_univ, one_smul]
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  have hmG : AEMeasurable (fun v => ‖Qplus F F v * ψ v‖ₑ) := (integral_gainI iG).1.aestronglyMeasurable.eNorm
  have h0 : 0 ≤ Ψ * (wInt 3 F * wInt 3 F) := by have := wInt_nonneg 3 F; positivity
  calc _ ≤ ∫⁻ v, (‖Qplus F F v * ψ v‖ₑ + ‖F v * nu F v * ψ v‖ₑ) := by
        refine lintegral_mono fun v => ?_
        have e : Q F v * ψ v = Qplus F F v * ψ v - F v * nu F v * ψ v := by unfold Q; ring
        rw [e]
        exact eNorm_sub_le
    _ = (∫⁻ v, ‖Qplus F F v * ψ v‖ₑ) + ∫⁻ v, ‖F v * nu F v * ψ v‖ₑ := lintegral_add_left' hmG _
    _ ≤ ENNReal.ofReal (2 * Ψ * (wInt 3 F * wInt 3 F)) + ENNReal.ofReal (2 * Ψ * (wInt 3 F * wInt 3 F)) :=
        add_le_add (hG.trans (ENNReal.ofReal_le_ofReal bG)) (hL.trans (ENNReal.ofReal_le_ofReal bL))
    _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

/-- A function of `(x, v)` with a bound for the integral in `v`, times an integrable function of `x`. -/
lemma slice_int {G : Phase → ℝ} {φ : ℝ → ℝ} {C : ℝ≥0∞} (hC : C < ⊤) (hG : Measurable G) (hφ : Measurable φ) (iφ : Integrable φ)
    (hb : ∀ᵐ x : ℝ, (∫⁻ v : Vec3, ‖G (x, v)‖ₑ) ≤ C) : Integrable (fun z : Phase => φ z.1 * G z) := by
  have hm : Measurable fun z : Phase => φ z.1 * G z := (hφ.comp measurable_fst).mul hG
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.eNorm.aemeasurable]
  refine lt_of_le_of_lt (b := ∫⁻ x, ‖φ x‖ₑ * C) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [hb] with x hx
    simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    gcongr
  · rw [lintegral_mul_const _ hφ.eNorm]
    exact ENNReal.mul_lt_top iφ.2 hC

/-- The moment of the deviation with the weight `ψ`. -/
noncomputable def qp (a b : ℝ) (f : ℝ → Phase → ℝ) (ψ : Vec3 → ℝ) (t x : ℝ) : ℝ := ∫ v, DD a b f t (x, v) * ψ v

lemma Gs.qp_av (h : Gs p ε a b f f₀) {ψ : Vec3 → ℝ} (hψ : Pg 3 ψ) : ∃ C, Av C (qp a b f ψ) := by
  obtain ⟨hm, Ψ, hb⟩ := hψ
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => DD a b f q.1.1 (q.1.2, q.2) * ψ q.2 :=
    ((DD_meas h.sol.meas).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))).mul
      (hm.comp measurable_snd)
  have hqm : Measurable (Function.uncurry (qp a b f ψ)) := h1.stronglyMeasurable.integral_prod_right'.measurable
  have hΨ : 0 ≤ Ψ := by
    have := (abs_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (pow_pos (ang_pos _) 3)
  refine ⟨Ψ * (ε * ∫ v : Vec3, ang v ^ (-(p - 3))), hqm, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp hqm) measurable_const)).mpr
    (Eventually.of_forall fun t => ?_)
  filter_upwards [DD_pbd h.sol.meas (h.DD_bd t)] with x hx
  have hp := h.hp
  refine (hx.abs_integral_mul_le (k := 3) (Φ := Ψ) (P := ψ) (by linarith) fun v => by rw [rp3]; exact hb v).trans ?_
  have := hx.wInt_le (k := 3) (by linarith)
  gcongr

lemma e1chi (y : ℝ) : ∫ x', chi (y - x') = 1 := by rw [integral_sub_left_eq_self chi volume y, chi_int]

lemma dchi_int : Integrable (deriv chi) := ts_chi.deriv.smooth.continuous.integrable_of_hasCompactSupport ts_chi.deriv.compact

lemma e2chi (y : ℝ) : ∫ x', deriv chi (y - x') = 0 := by
  have h1 : Tendsto chi atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with s hs
    exact (ts_chi.supp _ fun h => by linarith [h.2]).symm
  have h2 : Tendsto chi atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with s hs
    exact (ts_chi.supp _ fun h => by linarith [h.1]).symm
  rw [integral_sub_left_eq_self (deriv chi) volume y]
  exact (integral_of_hasDerivAt_of_tendsto (fun s => ((ts_chi.smooth.differentiable (by simp)) s).hasDerivAt) dchi_int h2 h1).trans (sub_self 0)

lemma std_pbd' {p : ℝ} (hp : 0 ≤ p) : ∃ K, PBd p K stdGas := by
  obtain ⟨K, -, h⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  refine ⟨K, CorrAux.continuous_stdGas.measurable, Eventually.of_forall fun v => ?_⟩
  rw [abs_of_pos (CorrAux.stdGas_pos v), Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) _), mul_comm]
  exact h v

section Slice

variable (h : Gs p ε a b f f₀) {r : ℝ} (hrab : r ∈ Ico a b)

include h hrab

/-- At almost every point `f` belongs to the class, and its deviation too. -/
lemma Gs.near_ae : ∃ K, 0 ≤ K ∧ ∀ᵐ x' : ℝ, PBd p K (fun v => f r (x', v)) ∧ PBd p ε (fun v => DD a b f r (x', v)) ∧
    ∀ v, f r (x', v) = stdGas v + DD a b f r (x', v) := by
  obtain ⟨Ks, hKs⟩ := std_pbd' (p := p) (by linarith [h.hp])
  have h1 : 0 ≤ Ks := by
    obtain ⟨v, hv⟩ := hKs.bd.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hv) (Real.rpow_pos_of_pos (ang_pos v) _)
  refine ⟨Ks + ε, add_nonneg h1 h.hε, ?_⟩
  filter_upwards [DD_pbd h.sol.meas (h.DD_bd r)] with x' hx'
  have e : ∀ v, f r (x', v) = stdGas v + DD a b f r (x', v) := fun v => by
    unfold DD; rw [indicator_of_mem hrab]; ring
  refine ⟨?_, hx', e⟩
  have := hKs.add hx'
  rwa [← show (fun v => f r (x', v)) = fun v => stdGas v + DD a b f r (x', v) from funext e] at this

/-- The part with a moment. -/
lemma Gs.slice_mom {α : ℝ → ℝ} (hα : Continuous α) (iα : Integrable α) {P : Vec3 → ℝ} (hP : Pg 3 P) (x : ℝ) :
    Integrable (fun z : Phase => α (x - z.1) * (f r z * P z.2)) ∧ (∫ z : Phase, α (x - z.1) * (f r z * P z.2)) =
      (∫ x', α (x - x')) * (∫ v, stdGas v * P v) + ∫ x', α (x - x') * qp a b f P r x' := by
  have hp := h.hp
  obtain ⟨K, hK, near⟩ := h.near_ae hrab
  obtain ⟨Ks, hKs⟩ := std_pbd' (p := p) (by linarith)
  obtain ⟨C, av⟩ := h.qp_av hP
  obtain ⟨hPm, Φ, hPb⟩ := hP
  have hPb' : ∀ v, |P v| ≤ Φ * ang v ^ (3 : ℝ) := fun v => by rw [rp3]; exact hPb v
  have hΦ : 0 ≤ Φ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hPb 0)) (pow_pos (ang_pos _) 3)
  set I₀ := ∫ v : Vec3, ang v ^ (-(p - 3)) with hI₀
  have mf : Measurable (f r) := h.sol.meas.comp measurable_prodMk_left
  have iα' : Integrable fun x' => α (x - x') := iα.comp_sub_left x
  have hm : Measurable fun z : Phase => f r z * P z.2 := mf.mul (hPm.comp measurable_snd)
  have hb : ∀ᵐ x' : ℝ, (∫⁻ v : Vec3, ‖f r (x', v) * P v‖ₑ) ≤ ENNReal.ofReal (Φ * (K * I₀)) := by
    filter_upwards [near] with x' hx'
    have h1 := hx'.1.integrable_mul (k := 3) (Φ := Φ) (by linarith) hPm hPb'
    rw [← ofReal_integral_norm_eq_lintegral_eNorm h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hx'.1.wInt_le (k := 3) (by linarith)
    have h3 := hx'.1.integrable (k := 3) (by linarith)
    calc _ ≤ ∫ v, Φ * (ang v ^ (3 : ℝ) * |f r (x', v)|) := by
          refine integral_mono h1.norm (h3.const_mul _) fun v => ?_
          simp only [Real.norm_eq_abs, abs_mul]
          have := mul_le_mul_of_nonneg_left (hPb' v) (abs_nonneg (f r (x', v)))
          linarith
      _ = Φ * wInt 3 fun v => f r (x', v) := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have i2 : Integrable (fun z : Phase => α (x - z.1) * (f r z * P z.2)) :=
    slice_int (φ := fun x' => α (x - x')) ENNReal.ofReal_lt_top hm (hα.measurable.comp (by fun_prop : Measurable fun x' : ℝ => x - x')) iα' hb
  refine ⟨i2, ?_⟩
  have i2' := i2
  rw [Measure.volume_eq_prod] at i2'
  rw [Measure.volume_eq_prod, integral_prod _ i2']
  have q1 : ∀ᵐ x', |qp a b f P r x'| ≤ Φ * (ε * I₀) := by
    filter_upwards [near] with x' hx'
    refine (hx'.2.1.abs_integral_mul_le (k := 3) (Φ := Φ) (P := P) (by linarith) hPb').trans ?_
    have := hx'.2.1.wInt_le (k := 3) (by linarith)
    gcongr
  have box : Integrable fun x' => α (x - x') * qp a b f P r x' := by
    refine (iα'.norm.mul_const (Φ * (ε * I₀))).mono' ((hα.measurable.comp (by fun_prop : Measurable fun x' : ℝ => x - x')).mul
      (av.meas.comp measurable_prodMk_left)).aestronglyMeasurable ?_
    filter_upwards [q1] with x' hx'
    rw [norm_mul, Real.norm_eq_abs (qp a b f P r x')]
    gcongr
  have this : ∀ᵐ x' : ℝ, (∫ v : Vec3, α (x - x') * (f r (x', v) * P v)) = α (x - x') * (∫ v, stdGas v * P v) + α (x - x') * qp a b f P r x' := by
    filter_upwards [near] with x' hx'
    have j1 := hKs.integrable_mul (k := 3) (Φ := Φ) (by linarith) hPm hPb'
    have j2 := hx'.2.1.integrable_mul (k := 3) (Φ := Φ) (by linarith) hPm hPb'
    rw [integral_const_mul, ← mul_add]
    congr 1
    unfold qp
    rw [← integral_add j1 j2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [hx'.2.2 v]
    ring
  rw [integral_congr_ae this, integral_add (iα'.mul_const _) box, integral_mul_const]

/-- The part with the collisions. -/
lemma Gs.slice_coll (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ x : ℝ) {G : Phase → ℝ} (hG : ∀ z, G z = Q (fun w => f r (z.1, w)) z.2) :
    Integrable (fun z : Phase => chi (x - z.1) * (G z * LinInv.inv a₀ b₀ d₀ z.2)) ∧
      (∫ z : Phase, chi (x - z.1) * (G z * LinInv.inv a₀ b₀ d₀ z.2)) = 0 := by
  have hp := h.hp
  obtain ⟨K, hK, near⟩ := h.near_ae hrab
  have gψ := gr_inv a₀ b₀ d₀
  set ψ := LinInv.inv a₀ b₀ d₀ with hψd
  set Ψ := |a₀| + (|b₀ 0| + |b₀ 1| + |b₀ 2|) + |d₀| with hΨd
  have hΨ : 0 ≤ Ψ := by positivity
  set I₀ := ∫ v : Vec3, ang v ^ (-(p - 3)) with hI₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have mG : Measurable G := by
    have h1 := MassCoordAux.measurable_Qf h.sol.meas
    have h2 : Measurable fun z : Phase => (r, z) := measurable_prodMk_left
    have h3 := h1.comp h2
    refine (congrArg Measurable (funext fun z => ?_)).mpr h3
    exact hG z
  have hm : Measurable fun z : Phase => G z * ψ z.2 := mG.mul (gψ.meas.comp measurable_snd)
  have hb : ∀ᵐ x' : ℝ, (∫⁻ v : Vec3, ‖G (x', v) * ψ v‖ₑ) ≤ ENNReal.ofReal (4 * Ψ * ((K * I₀) * (K * I₀))) := by
    filter_upwards [near] with x' hx'
    have h1 := Q_abs hx'.1 hp hΨ gψ.meas gψ.bd
    have h2 := hx'.1.wInt_le (k := 3) (by linarith)
    have h3 := wInt_nonneg 3 fun v => f r (x', v)
    have e : (fun v : Vec3 => ‖G (x', v) * ψ v‖ₑ) = fun v => ‖Q (fun v => f r (x', v)) v * ψ v‖ₑ := by
      funext v; rw [hG]
    rw [e]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have i1 : Integrable (fun z : Phase => chi (x - z.1) * (G z * ψ z.2)) := slice_int (φ := fun x' => chi (x - x')) ENNReal.ofReal_lt_top hm
    (chi_meas.comp (by fun_prop : Measurable fun x' : ℝ => x - x')) (chi_integrable.comp_sub_left x) hb
  refine ⟨i1, ?_⟩
  have i1' := i1
  rw [Measure.volume_eq_prod] at i1'
  rw [Measure.volume_eq_prod, integral_prod _ i1']
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [near] with x' hx'
  have e : (∫ v : Vec3, G (x', v) * ψ v) = 0 := by
    rw [← inv_orth hx'.1 hp a₀ b₀ d₀]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [hG, hψd])
  rw [integral_const_mul, e, mul_zero]

/-- The integral over the phase space at a fixed time. -/
lemma Gs.slice (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ x c d : ℝ) :
    (∫ z : Phase, (chi (x - z.1) * (Q (fun w => f r (z.1, w)) z.2 * (c * LinInv.inv a₀ b₀ d₀ z.2) +
      f r z * (-d * LinInv.inv a₀ b₀ d₀ z.2)) + z.2 0 * -deriv chi (x - z.1) * (f r z * (c * LinInv.inv a₀ b₀ d₀ z.2)))) =
      -(d * ((∫ v, stdGas v * LinInv.inv a₀ b₀ d₀ v) + ∫ x', chi (x - x') * qp a b f (LinInv.inv a₀ b₀ d₀) r x')) -
        c * ∫ x', deriv chi (x - x') * qp a b f (fun v => v 0 * LinInv.inv a₀ b₀ d₀ v) r x' := by
  obtain ⟨G, hG⟩ : ∃ G : Phase → ℝ, ∀ z, G z = Q (fun w => f r (z.1, w)) z.2 := ⟨_, fun _ => rfl⟩
  have pψ : Pg 2 (LinInv.inv a₀ b₀ d₀) := pg_inv a₀ b₀ d₀
  obtain ⟨i1, v1⟩ := h.slice_coll hrab a₀ b₀ d₀ x hG
  obtain ⟨i2, v2⟩ := h.slice_mom hrab ts_chi.smooth.continuous chi_integrable (pψ.up (show 2 ≤ 3 by norm_num)) x
  obtain ⟨i3, v3⟩ := h.slice_mom hrab ts_chi.deriv.smooth.continuous dchi_int ((pg_co 0).mul pψ) x
  rw [e1chi, one_mul] at v2
  rw [e2chi, zero_mul, zero_add] at v3
  simp only [← hG]
  have comb : (fun z : Phase => chi (x - z.1) * (G z * (c * LinInv.inv a₀ b₀ d₀ z.2) +
      f r z * (-d * LinInv.inv a₀ b₀ d₀ z.2)) + z.2 0 * -deriv chi (x - z.1) * (f r z * (c * LinInv.inv a₀ b₀ d₀ z.2))) =
      fun z => c * (chi (x - z.1) * (G z * LinInv.inv a₀ b₀ d₀ z.2)) - d * (chi (x - z.1) * (f r z * LinInv.inv a₀ b₀ d₀ z.2)) -
        c * (deriv chi (x - z.1) * (f r z * (z.2 0 * LinInv.inv a₀ b₀ d₀ z.2))) := by
    funext z; ring
  rw [comb]
  have j12 : Integrable fun z : Phase => c * (chi (x - z.1) * (G z * LinInv.inv a₀ b₀ d₀ z.2)) -
      d * (chi (x - z.1) * (f r z * LinInv.inv a₀ b₀ d₀ z.2)) := (i1.const_mul _).sub (i2.const_mul _)
  rw [integral_sub j12 (i3.const_mul _), integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, v1, v2, v3]
  ring

end Slice

/-- **The conservation laws in the weak form**, for a collision invariant `ψ`. -/
lemma Gs.cons_weak (h : Gs p ε a b f f₀) (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ : ℝ) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (x : ℝ) :
    Mol (deriv chi) chi (qp a b f (LinInv.inv a₀ b₀ d₀)) t x +
      Mol chi (deriv chi) (qp a b f fun v => v 0 * LinInv.inv a₀ b₀ d₀ v) t x = 0 := by
  have hp := h.hp
  have ha := h.ha
  set ψ := LinInv.inv a₀ b₀ d₀ with hψd
  have gψ := gr_inv a₀ b₀ d₀
  rw [← hψd] at gψ
  set Ψ := |a₀| + (|b₀ 0| + |b₀ 1| + |b₀ 2|) + |d₀| with hΨd
  have hΨ : 0 ≤ Ψ := by positivity
  have pψ : Pg 2 ψ := pg_inv a₀ b₀ d₀
  have pv : Pg 3 fun v => v 0 * ψ v := (pg_co 0).mul pψ
  obtain ⟨C₁, av1⟩ := h.qp_av (pψ.up (show 2 ≤ 3 by norm_num))
  obtain ⟨C₂, av2⟩ := h.qp_av pv
  have tc := ts_chi
  have td := ts_chi.deriv
  have cc := tc.smooth.continuous
  have cd := td.smooth.continuous
  have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
  have hsol : IsSolution 1 p 0 (Icc 0 t) f f₀ := ⟨h.sol.meas, fun s hs => h.sol.nonneg s hs.1, fun T hT => h.sol.bounded T hT.1, h.sol.init,
    h.sol.mild.mono fun z hz s hs => hz s hs.1⟩
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp ht0 hsol
  obtain ⟨B₁, hB₁, hb1⟩ := tc.bound
  obtain ⟨B₂, hB₂, hb2⟩ := td.bound
  have hχ : ContDiff ℝ 1 fun x' => chi (x - x') := (tc.smooth.of_le (by norm_cast)).comp (contDiff_const.sub contDiff_id)
  have hχs : HasCompactSupport fun x' => chi (x - x') := by
    refine HasCompactSupport.intro (isCompact_Icc (a := x - 1) (b := x)) fun x' hx' => tc.supp _ fun h1 => hx' ⟨?_, ?_⟩
    · linarith [h1.2]
    · linarith [h1.1]
  have dc : ∀ y s : ℝ, HasDerivAt (fun s => chi (y - s)) (-deriv chi (y - s)) s := fun y s => by
    have := HasDerivAt.comp_const_sub y s ((tc.smooth.differentiable (by simp)) (y - s)).hasDerivAt
    exact this
  have hψ2 : ∀ v, |ψ v| ≤ Ψ * ang v ^ 2 := fun v => by
    have := gψ.bd v
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have tb := test_balance hp ht0 hsol hy hχ hχs (k := fun r _ v => chi (t - r) * ψ v)
    (((cc.measurable.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => t - q.1.1))).mul (gψ.meas.comp measurable_snd))
    (fun r _ y' v => (((tc.smooth.of_le (by norm_cast)).comp (contDiff_const.sub contDiff_fst)).mul contDiff_const).contDiffAt)
    (Ck := (B₁ + B₂) * Ψ) (fun r _ y' v => by
      have hv := ang_pos v
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul]
        calc _ ≤ B₁ * (Ψ * ang v ^ 2) := mul_le_mul (hb1 _) (hψ2 v) (abs_nonneg _) hB₁.le
          _ ≤ (B₁ + B₂) * (Ψ * ang v ^ 2) := by gcongr; linarith
          _ = _ := by ring
      · rw [((dc t r).mul_const (ψ v)).deriv, abs_mul, abs_neg]
        calc _ ≤ B₂ * (Ψ * ang v ^ 2) := mul_le_mul (hb2 _) (hψ2 v) (abs_nonneg _) hB₂.le
          _ ≤ (B₁ + B₂) * (Ψ * ang v ^ 2) := by gcongr; linarith
          _ = _ := by ring
      · simp only [deriv_const, abs_zero]
        positivity) (s := t - 1) (t := t) (by linarith [ht.1]) (by linarith) le_rfl
  have z0 : chi 0 = 0 := tc.supp _ (by norm_num)
  have z1 : chi 1 = 0 := tc.supp _ (by norm_num)
  simp only [sub_self, sub_sub_cancel, z0, z1, zero_mul, mul_zero, integral_zero, deriv_const, add_zero] at tb
  have dψ : ∀ r v, deriv (fun s' => chi (t - s') * ψ v) r = -deriv chi (t - r) * ψ v := fun r v => ((dc t r).mul_const (ψ v)).deriv
  have dχ : ∀ x', deriv (fun x' => chi (x - x')) x' = -deriv chi (x - x') := fun x' => (dc x x').deriv
  simp only [dψ, dχ] at tb
  set A : ℝ → ℝ := fun r => ∫ x', chi (x - x') * qp a b f ψ r x' with hA
  set B : ℝ → ℝ := fun r => ∫ x', deriv chi (x - x') * qp a b f (fun v => v 0 * ψ v) r x' with hB
  set c₀ := ∫ v, stdGas v * ψ v with hc₀
  have id0 := dchi_int
  have e2 := e2chi
  have slice : ∀ r ∈ Ioc (t - 1) t, (∫ z : Phase, (chi (x - z.1) * (Q (fun w => f r (z.1, w)) z.2 * (chi (t - r) * ψ z.2) +
      f r z * (-deriv chi (t - r) * ψ z.2)) + z.2 0 * -deriv chi (x - z.1) * (f r z * (chi (t - r) * ψ z.2)))) =
      -(deriv chi (t - r) * (c₀ + A r)) - chi (t - r) * B r := fun r hr =>
    h.slice ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩ a₀ b₀ d₀ x (chi (t - r)) (deriv chi (t - r))
  -- the integral in the time
  have m1 := molI_int td tc av1 t x
  have m2 := molI_int tc td av2 t x
  rw [Measure.volume_eq_prod] at m1 m2
  have n1 : Mol (deriv chi) chi (qp a b f ψ) t x = ∫ r, deriv chi (t - r) * A r := by
    rw [mol_prod td tc av1, Measure.volume_eq_prod, integral_prod _ m1]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [hA]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have n2 : Mol chi (deriv chi) (qp a b f fun v => v 0 * ψ v) t x = ∫ r, chi (t - r) * B r := by
    rw [mol_prod tc td av2, Measure.volume_eq_prod, integral_prod _ m2]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [hB]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have k1 : Integrable fun r => deriv chi (t - r) * A r := by
    refine m1.integral_prod_left.congr (Eventually.of_forall fun r => ?_)
    simp only [hA]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have k2 : Integrable fun r => chi (t - r) * B r := by
    refine m2.integral_prod_left.congr (Eventually.of_forall fun r => ?_)
    simp only [hB]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have k3 : Integrable fun r => deriv chi (t - r) * c₀ := (id0.comp_sub_left t).mul_const _
  rw [n1, n2, ← integral_add k1 k2]
  have whole : ∫ r, (-(deriv chi (t - r) * (c₀ + A r)) - chi (t - r) * B r) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_fun measurableSet_Ioc slice] at tb
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (t - 1) t) fun r hr => ?_]
    · exact tb.symm
    · have h1 : t - r ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun h1 => hr ⟨by linarith [h1.2], by linarith [h1.1]⟩
      rw [tc.supp _ h1, td.supp _ h1]
      ring
  have e3 : ∀ r, -(deriv chi (t - r) * (c₀ + A r)) - chi (t - r) * B r =
      -(deriv chi (t - r) * c₀ + (deriv chi (t - r) * A r + chi (t - r) * B r)) := fun r => by ring
  simp only [e3] at whole
  have k12 : Integrable fun r => deriv chi (t - r) * A r + chi (t - r) * B r := k1.add k2
  rw [integral_neg, integral_add k3 k12, integral_mul_const, e2, zero_mul, zero_add] at whole
  have := neg_eq_zero.mp whole
  exact this

/-- Means of linear combinations. -/
lemma mol_lin {α β : ℝ → ℝ} {Q Q₁ Q₂ : ℝ → ℝ → ℝ} {C C₁ C₂ : ℝ} (hα : Ts α) (hβ : Ts β) (h : Av C Q) (h₁ : Av C₁ Q₁) (h₂ : Av C₂ Q₂)
    (c₁ c₂ : ℝ) (e : ∀ᵐ r : ℝ × ℝ, Q r.1 r.2 = c₁ * Q₁ r.1 r.2 + c₂ * Q₂ r.1 r.2) (t x : ℝ) :
    Mol α β Q t x = c₁ * Mol α β Q₁ t x + c₂ * Mol α β Q₂ t x := by
  rw [mol_prod hα hβ h, mol_prod hα hβ h₁, mol_prod hα hβ h₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((molI_int hα hβ h₁ t x).const_mul _) ((molI_int hα hβ h₂ t x).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [e] with r hr
  rw [hr]
  ring

lemma Gs.qp_two (h : Gs p ε a b f f₀) {P : Vec3 → ℝ} {i j : Fin 9} {c₁ c₂ : ℝ} (hP : ∀ v, P v = c₁ * phi i v + c₂ * phi j v) :
    ∀ᵐ r : ℝ × ℝ, qp a b f P r.1 r.2 = c₁ * qm a b f i r.1 r.2 + c₂ * qm a b f j r.1 r.2 := by
  have pP : Pg 3 P := by
    have := ((pg_phi i).smul c₁).add ((pg_phi j).smul c₂)
    rwa [show (fun v => c₁ * phi i v + c₂ * phi j v) = P from (funext hP).symm] at this
  obtain ⟨C, av⟩ := h.qp_av pP
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun t => ?_)
  · exact measurableSet_eq_fun av.meas (((qm_meas h.sol.meas i).const_mul c₁).add ((qm_meas h.sol.meas j).const_mul c₂))
  · filter_upwards [DD_pbd h.sol.meas (h.DD_bd t)] with x hx
    unfold qp qm mF
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((mF_int hx h.hp i).const_mul _) ((mF_int hx h.hp j).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hP]
    ring

/-- **The conservation laws** of mass, momentum and energy for the means. -/
lemma Gs.cons (h : Gs p ε a b f f₀) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (x : ℝ) :
    dt (mm a b f 0) t x + dy (mm a b f 1) t x = 0 ∧ dt (mm a b f 1) t x + (dy (mm a b f 5) t x + 1 / 3 * dy (mm a b f 4) t x) = 0 ∧
      dt (mm a b f 2) t x + dy (mm a b f 6) t x = 0 ∧ dt (mm a b f 3) t x + dy (mm a b f 7) t x = 0 ∧
      dt (mm a b f 4) t x + (2 * dy (mm a b f 8) t x + 5 * dy (mm a b f 1) t x) = 0 := by
  have tc := ts_chi
  have td := ts_chi.deriv
  have eT : ∀ k, dt (mm a b f k) = Mol (deriv chi) chi (qm a b f k) := fun k => mol_dt tc tc (h.qm_av k)
  have eX : ∀ k, dy (mm a b f k) = Mol chi (deriv chi) (qm a b f k) := fun k => mol_dy tc tc (h.qm_av k)
  have key : ∀ (k i j : Fin 9) (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ c₁ c₂ : ℝ), (∀ v, phi k v = LinInv.inv a₀ b₀ d₀ v) →
      (∀ v, v 0 * phi k v = c₁ * phi i v + c₂ * phi j v) →
      dt (mm a b f k) t x + (c₁ * dy (mm a b f i) t x + c₂ * dy (mm a b f j) t x) = 0 := by
    intro k i j a₀ b₀ d₀ c₁ c₂ h1 h2
    have h3 := h.cons_weak a₀ b₀ d₀ ht x
    have e1 : qp a b f (LinInv.inv a₀ b₀ d₀) = qm a b f k := by
      funext t x
      unfold qp qm mF
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [h1])
    have h4 : ∀ v, v 0 * LinInv.inv a₀ b₀ d₀ v = c₁ * phi i v + c₂ * phi j v := fun v => by rw [← h1, h2]
    have pP : Pg 3 fun v : Vec3 => v 0 * LinInv.inv a₀ b₀ d₀ v := (pg_co 0).mul (pg_inv _ _ _)
    obtain ⟨C, av⟩ := h.qp_av pP
    rw [e1, mol_lin tc td av (h.qm_av i) (h.qm_av j) c₁ c₂ (h.qp_two h4)] at h3
    rw [eT, eX, eX]
    exact h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := key 0 1 0 1 0 0 1 0 (fun v => by simp [(phi_vals v).1, LinInv.inv]) (fun v => by simp [(phi_vals v).1, (phi_vals v).2.1])
    simpa using this
  · have := key 1 5 4 0 ![1, 0, 0] 0 1 (1 / 3) (fun v => by simp [(phi_vals v).2.1, LinInv.inv]) (fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_vals v
      rw [p1, p4, p5]; ring)
    rwa [one_mul] at this
  · have := key 2 6 0 0 ![0, 1, 0] 0 1 0 (fun v => by simp [(phi_vals v).2.2.1, LinInv.inv]) (fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_vals v
      rw [p2, p6, p0]; ring)
    simpa using this
  · have := key 3 7 0 0 ![0, 0, 1] 0 1 0 (fun v => by simp [(phi_vals v).2.2.2.1, LinInv.inv]) (fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_vals v
      rw [p3, p7, p0]; ring)
    simpa using this
  · exact key 4 8 1 0 0 1 2 5 (fun v => by simp [(phi_vals v).2.2.2.2.1, LinInv.inv]) (fun v => by
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_vals v
      rw [p4, p8, p1]; ring)

end DiffusionWaves.FB
