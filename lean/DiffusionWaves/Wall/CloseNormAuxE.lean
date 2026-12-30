-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseNormAuxD

import Mathlib.Tactic

@[expose] public section

/-! # The derivative along the free paths, for bounded and for large velocities -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

/-- Between two points above the wall almost every free path stays above the wall. -/
theorem wcn_path_pos {z : Phase} {s b : ℝ} (hz : z.1 ≠ 0) (hs : 0 ≤ z.1 + s * z.2 0) (hb : 0 ≤ z.1 + b * z.2 0) (u : ℝ) (hu : u ∈ Ioo s b) :
    0 < z.1 + u * z.2 0 := by
  rcases lt_trichotomy (z.2 0 : ℝ) 0 with hv | hv | hv
  · have hmul : b * z.2 0 < u * z.2 0 := mul_lt_mul_of_neg_right hu.2 hv
    linarith
  · rw [hv, mul_zero, add_zero] at hs ⊢
    exact lt_of_le_of_ne hs (Ne.symm hz)
  · have hmul : s * z.2 0 < u * z.2 0 := mul_lt_mul_of_pos_right hu.1 hv
    linarith

theorem wcn_path_nonneg {z : Phase} {s b : ℝ} (hs : 0 ≤ z.1 + s * z.2 0) (hb : 0 ≤ z.1 + b * z.2 0) (u : ℝ) (hu : u ∈ Icc s b) :
    0 ≤ z.1 + z.2 0 * u := by
  rcases le_total 0 (z.2 0 : ℝ) with hv | hv
  · nlinarith [mul_le_mul_of_nonneg_right hu.1 hv]
  · nlinarith [mul_le_mul_of_nonpos_right hu.2 hv]

theorem wcn_ae_ne_wall : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae ae_space_ne

/-- For almost every time of a flight. -/
theorem wcn_flight {a t s b : ℝ} {R : ℝ → Prop} {z : Phase} (hz : z.1 ≠ 0) (has : a ≤ s) (hbt : b ≤ t) (hs : 0 ≤ z.1 + s * z.2 0)
    (hb : 0 ≤ z.1 + b * z.2 0) (h : ∀ᵐ u : ℝ ∂volume, u ∈ Icc a t → 0 < z.1 + u * z.2 0 → R u) : ∀ᵐ u ∂volume.restrict (Ioc s b), R u := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with u hu huI
  exact hu ⟨has.trans huI.1.le, huI.2.le.trans hbt⟩ (wcn_path_pos hz hs hb u huI)

/-- **Large velocities and small norm:** the difference to the Maxwellian is damped up to a part of its norm. -/
theorem wcn_high {p q ρ θ W ε : ℝ} (hp : 6 < p) (hq : 6 < q) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ ξ > (0 : ℝ), ∀ N ≥ ε, ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsWallSolution p α ρ θ (Ici 0) f f₀ →
      ∀ a t, 0 ≤ a → (∀ r ∈ Icc a t, mirrorNorm p (fun z => f r z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal W) →
        (∀ r ∈ Icc a t, mirrorNorm p (fun z => f r z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal N) →
        (∀ r ∈ Icc a t, mirrorNorm q (fun z => f r z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ξ) →
        ∀ᵐ z : Phase ∂volume, ∀ s b : ℝ, a ≤ s → b ≤ t → 0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
          ∀ᵐ u ∂volume.restrict (Ioc s b), |ang z.2 ^ p * Q (fun w => f u (z.1 + u * z.2 0, w)) z.2 +
            nu (maxwellian ρ 0 θ) z.2 * (ang z.2 ^ p * (f u (z.1 + u * z.2 0, z.2) - maxwellian ρ 0 θ z.2))| ≤
              nu (maxwellian ρ 0 θ) z.2 * ((1 - η) * N) := by
  obtain ⟨η, hη, ξ, hξ, H⟩ := wcn_high_velocity hp hq hρ hθ hW hε
  refine ⟨η, hη, ξ, hξ, ?_⟩
  intro N hN α f f₀ hf a t ha hbW hbN hbξ
  have hM : Measurable (maxwellian ρ 0 θ) := wcn_maxwellian_meas ρ θ
  have hνm : Measurable (nu (maxwellian ρ 0 θ)) := by
    have h1 : Measurable fun k : Vec3 × Vec3 => ‖k.1 - k.2‖ * maxwellian ρ 0 θ k.2 := by
      exact (measurable_fst.sub measurable_snd).norm.mul (hM.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3)) h1.stronglyMeasurable).measurable
  have hdm : Measurable fun k : ℝ × Phase => f k.1 k.2 - maxwellian ρ 0 θ k.2.2 := hf.meas.sub (hM.comp measurable_snd.snd)
  have hQm : Measurable fun k : ℝ × Phase => Q (fun w => f k.1 (k.2.1, w)) k.2.2 := measurable_Q_phase hf.meas
  have hwm : Measurable fun k : ℝ × Phase => ang k.2.2 ^ p := (wcn_ang_meas.comp measurable_snd.snd).pow_const p
  have hνm' : Measurable fun k : ℝ × Phase => nu (maxwellian ρ 0 θ) k.2.2 := hνm.comp measurable_snd.snd
  let P : ℝ × Phase → Prop := fun k => 0 < k.2.1 → |ang k.2.2 ^ p * Q (fun w => f k.1 (k.2.1, w)) k.2.2 +
    nu (maxwellian ρ 0 θ) k.2.2 * (ang k.2.2 ^ p * (f k.1 k.2 - maxwellian ρ 0 θ k.2.2))| ≤ nu (maxwellian ρ 0 θ) k.2.2 * ((1 - η) * N)
  have hPm : MeasurableSet {k | P k} := by
    have h1 : MeasurableSet {k : ℝ × Phase | 0 < k.2.1} := measurableSet_lt measurable_const measurable_snd.fst
    have h2 : MeasurableSet {k : ℝ × Phase | |ang k.2.2 ^ p * Q (fun w => f k.1 (k.2.1, w)) k.2.2 +
        nu (maxwellian ρ 0 θ) k.2.2 * (ang k.2.2 ^ p * (f k.1 k.2 - maxwellian ρ 0 θ k.2.2))| ≤ nu (maxwellian ρ 0 θ) k.2.2 * ((1 - η) * N)} :=
      measurableSet_le (continuous_abs.measurable.comp ((hwm.mul hQm).add (hνm'.mul (hwm.mul hdm)))) (hνm'.mul_const _)
    exact h1.imp h2
  have hP : ∀ u ∈ Icc a t, ∀ᵐ z : Phase ∂volume, P (u, z) := by
    intro u hu
    have h0 : ∀ᵐ z : Phase ∂volume, 0 < z.1 → ang z.2 ^ p * |f u z - maxwellian ρ 0 θ z.2| ≤ W ∧ ang z.2 ^ p * |f u z - maxwellian ρ 0 θ z.2| ≤ N ∧
        ang z.2 ^ q * |f u z - maxwellian ρ 0 θ z.2| ≤ ξ := by
      filter_upwards [norm_ae hW (hbW u hu), norm_ae (hε.le.trans hN) (hbN u hu), norm_ae hξ.le (hbξ u hu)] with z h1 h2 h3 hz
      exact ⟨h1 hz, h2 hz, h3 hz⟩
    filter_upwards [wcn_slices h0] with z hz hz0
    obtain ⟨h1, h2⟩ := hz hz0
    have h3 := H N hN (fun w => f u (z.1, w)) (hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun w => hf.nonneg u (ha.trans hu.1) _) h1 z.2 h2.1 h2.2.1 h2.2.2
    have hw : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
    change |ang z.2 ^ p * Q (fun w => f u (z.1, w)) z.2 + nu (maxwellian ρ 0 θ) z.2 * (ang z.2 ^ p * (f u z - maxwellian ρ 0 θ z.2))| ≤ _
    rw [show ang z.2 ^ p * Q (fun w => f u (z.1, w)) z.2 + nu (maxwellian ρ 0 θ) z.2 * (ang z.2 ^ p * (f u z - maxwellian ρ 0 θ z.2)) =
      ang z.2 ^ p * (Q (fun w => f u (z.1, w)) z.2 + nu (maxwellian ρ 0 θ) z.2 * (f u z - maxwellian ρ 0 θ z.2)) by ring, abs_mul, abs_of_nonneg hw]
    exact h3
  filter_upwards [wcn_path_lift hPm hP, wcn_ae_ne_wall] with z hz hz0
  intro s b has hbt hs hb
  exact wcn_flight hz0 has hbt hs hb hz

/-- **Bounded velocities:** the difference to the Maxwellian is damped up to a source with a small integral along each flight. -/
theorem wcn_low {p q ρ θ W : ℝ} (hp : 6 < p) (hq : 0 ≤ q) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) {S e R : ℝ} (hS : 1 ≤ S) (he : 0 < e) (hR : 1 ≤ R) :
    ∃ m > (0 : ℝ), ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsWallSolution p α ρ θ (Ici 0) f f₀ →
      ∀ a t, 0 ≤ a → (∀ r ∈ Icc a t, mirrorNorm p (fun z => f r z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal W) →
        (∀ r ∈ Icc a t, ∀ x₀ ≥ (0 : ℝ), (∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (ang z.2 ^ 2 * |f r z - eqGas ρ 0 θ z|)) ≤ ENNReal.ofReal m) →
        ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s b : ℝ, a ≤ s → s < b → b ≤ t → b ≤ s + S → 0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + b * z.2 0 →
          ∃ H : ℝ → ℝ, IntervalIntegrable H volume s b ∧ (∀ᵐ u ∂volume.restrict (Ioc s b), 0 ≤ H u) ∧
            (∀ᵐ u ∂volume.restrict (Ioc s b), |ang z.2 ^ q * Q (fun w => f u (z.1 + u * z.2 0, w)) z.2 +
              nu (maxwellian ρ 0 θ) z.2 * (ang z.2 ^ q * (f u (z.1 + u * z.2 0, z.2) - maxwellian ρ 0 θ z.2))| ≤ H u) ∧ (∫ u in s..b, H u) ≤ e := by
  have hR0 : 0 < 1 + R := by linarith
  let c := (1 + R) ^ q
  have hc : 0 < c := Real.rpow_pos_of_pos hR0 _
  let δ := e / (2 * c * S)
  have hS0 : 0 < S := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN, hrem⟩ := wcn_remainder hp hρ hθ hW (show 0 < R by linarith) hδ
  obtain ⟨K, hK, hflux⟩ := wcn_flux hp hρ hθ hW
  let Z := c * N * (K * (1 + R) * (1 + S))
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨e / 2 / (Z + 1), by positivity, ?_⟩
  intro α f f₀ hf a t ha hbW hmean
  obtain ⟨m, hmd⟩ : ∃ m, m = e / 2 / (Z + 1) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmd]; positivity
  have hZm : Z * m ≤ e / 2 := by
    calc Z * m ≤ (Z + 1) * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
      _ = e / 2 := by rw [hmd]; exact mul_div_cancel₀ _ (by positivity)
  rw [← hmd] at hmean
  have hM : Measurable (maxwellian ρ 0 θ) := wcn_maxwellian_meas ρ θ
  have hνm : Measurable (nu (maxwellian ρ 0 θ)) := by
    have h1 : Measurable fun k : Vec3 × Vec3 => ‖k.1 - k.2‖ * maxwellian ρ 0 θ k.2 := by
      exact (measurable_fst.sub measurable_snd).norm.mul (hM.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3)) h1.stronglyMeasurable).measurable
  have hdm : Measurable fun k : ℝ × Phase => f k.1 k.2 - maxwellian ρ 0 θ k.2.2 := hf.meas.sub (hM.comp measurable_snd.snd)
  have hQm : Measurable fun k : ℝ × Phase => Q (fun w => f k.1 (k.2.1, w)) k.2.2 := measurable_Q_phase hf.meas
  have hνm' : Measurable fun k : ℝ × Phase => nu (maxwellian ρ 0 θ) k.2.2 := hνm.comp measurable_snd.snd
  let L : ℝ × Phase → ℝ := fun k => ∫ w : Vec3, |w 0 - k.2.2 0| * (f k.1 (k.2.1, w) - maxwellian ρ 0 θ w) ^ 2
  have hLj : Measurable fun k : (ℝ × Phase) × Vec3 => |k.2 0 - k.1.2.2 0| * (f k.1.1 (k.1.2.1, k.2) - maxwellian ρ 0 θ k.2) ^ 2 := by
    have h1 : Measurable fun k : (ℝ × Phase) × Vec3 => f k.1.1 (k.1.2.1, k.2) :=
      hf.meas.comp (show Measurable fun k : (ℝ × Phase) × Vec3 => ((k.1.1, (k.1.2.1, k.2)) : ℝ × Phase) by fun_prop)
    have h2 : Measurable fun k : (ℝ × Phase) × Vec3 => |k.2 0 - k.1.2.2 0| := by fun_prop
    exact h2.mul ((h1.sub (hM.comp measurable_snd)).pow_const 2)
  have hLm : Measurable L := (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3)) hLj.stronglyMeasurable).measurable
  have hL0 : ∀ k, 0 ≤ L k := fun k => integral_nonneg fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  let P : ℝ × Phase → Prop := fun k => 0 < k.2.1 → ‖k.2.2‖ ≤ R → |Q (fun w => f k.1 (k.2.1, w)) k.2.2 +
    nu (maxwellian ρ 0 θ) k.2.2 * (f k.1 k.2 - maxwellian ρ 0 θ k.2.2)| ≤ δ + N * L k
  have hPm : MeasurableSet {k | P k} := by
    have h1 : MeasurableSet {k : ℝ × Phase | 0 < k.2.1} := measurableSet_lt measurable_const measurable_snd.fst
    have h2 : MeasurableSet {k : ℝ × Phase | ‖k.2.2‖ ≤ R} := measurableSet_le measurable_snd.snd.norm measurable_const
    have h3 : MeasurableSet {k : ℝ × Phase | |Q (fun w => f k.1 (k.2.1, w)) k.2.2 +
        nu (maxwellian ρ 0 θ) k.2.2 * (f k.1 k.2 - maxwellian ρ 0 θ k.2.2)| ≤ δ + N * L k} :=
      measurableSet_le (continuous_abs.measurable.comp (hQm.add (hνm'.mul hdm))) (measurable_const.add (hLm.const_mul N))
    exact h1.imp (h2.imp h3)
  have hP : ∀ u ∈ Icc a t, ∀ᵐ z : Phase ∂volume, P (u, z) := by
    intro u hu
    filter_upwards [wcn_slices (P := fun z => ang z.2 ^ p * |f u z - maxwellian ρ 0 θ z.2| ≤ W) (norm_ae hW (hbW u hu))] with z hz hz0 hzR
    obtain ⟨h1, h2⟩ := hz hz0
    exact hrem (fun w => f u (z.1, w)) (hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun w => hf.nonneg u (ha.trans hu.1) _) h1 z.2 hzR h2
  filter_upwards [wcn_path_lift hPm hP, wcn_ae_ne_wall] with z hz hz0
  intro hzR s b has hsb hbt hbS hs hb
  let g : ℝ → ℝ := fun u => L (u, (z.1 + u * z.2 0, z.2))
  have hgm : Measurable g := hLm.comp (show Measurable fun u : ℝ => ((u, (z.1 + u * z.2 0, z.2)) : ℝ × Phase) by fun_prop)
  have hg0 : ∀ u, 0 ≤ g u := fun u => hL0 _
  have hav : ang z.2 ≤ 1 + R := (wcn_ang_le z.2).trans (by linarith)
  have hint : (∫⁻ u in Icc s b, ENNReal.ofReal (g u)) ≤ ENNReal.ofReal (K * (1 + R) * (1 + S) * m) := by
    have h1 := hflux α f f₀ hf s b m (ha.trans has) hsb.le hm.le (fun r hr => hbW r ⟨has.trans hr.1, hr.2.trans hbt⟩)
      (fun r hr => hmean r ⟨has.trans hr.1, hr.2.trans hbt⟩) z (wcn_path_nonneg hs hb)
    refine le_trans (lintegral_mono fun u => ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hx : z.1 + u * z.2 0 = z.1 + z.2 0 * u := by ring
      change ENNReal.ofReal (∫ w : Vec3, |w 0 - z.2 0| * (f u (z.1 + u * z.2 0, w) - maxwellian ρ 0 θ w) ^ 2) ≤ _
      rw [hx]
      exact ofReal_integral_le fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · have hT : 1 + (b - s) ≤ 1 + S := by linarith
      have hT0 : 0 ≤ 1 + (b - s) := by linarith
      gcongr
  have hgi : IntegrableOn g (Icc s b) volume := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hint.trans_lt ENNReal.ofReal_lt_top
  have hgii : IntervalIntegrable g volume s b := (intervalIntegrable_iff_integrableOn_Icc_of_le hsb.le).2 hgi
  have hgint : (∫ u in s..b, g u) ≤ K * (1 + R) * (1 + S) * m := by
    rw [intervalIntegral.integral_of_le hsb.le, ← integral_Icc_eq_integral_Ioc]
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    exact hint
  refine ⟨fun u => c * (δ + N * g u), ((intervalIntegrable_const).add (hgii.const_mul N)).const_mul c,
    Eventually.of_forall fun u => mul_nonneg hc.le (add_nonneg hδ.le (mul_nonneg hN.le (hg0 u))), ?_, ?_⟩
  · have h1 : ∀ᵐ u : ℝ ∂volume, u ∈ Icc a t → 0 < z.1 + u * z.2 0 → |Q (fun w => f u (z.1 + u * z.2 0, w)) z.2 +
        nu (maxwellian ρ 0 θ) z.2 * (f u (z.1 + u * z.2 0, z.2) - maxwellian ρ 0 θ z.2)| ≤ δ + N * g u := by
      filter_upwards [hz] with u hu hu1 hu2 using hu hu1 hu2 hzR
    filter_upwards [wcn_flight hz0 has hbt hs hb h1] with u hu
    have hw : 0 ≤ ang z.2 ^ q := Real.rpow_nonneg (ang_pos _).le _
    rw [show ang z.2 ^ q * Q (fun w => f u (z.1 + u * z.2 0, w)) z.2 +
        nu (maxwellian ρ 0 θ) z.2 * (ang z.2 ^ q * (f u (z.1 + u * z.2 0, z.2) - maxwellian ρ 0 θ z.2)) =
      ang z.2 ^ q * (Q (fun w => f u (z.1 + u * z.2 0, w)) z.2 + nu (maxwellian ρ 0 θ) z.2 * (f u (z.1 + u * z.2 0, z.2) - maxwellian ρ 0 θ z.2)) by ring,
      abs_mul, abs_of_nonneg hw]
    exact mul_le_mul (Real.rpow_le_rpow (ang_pos _).le hav hq) hu (abs_nonneg _) hc.le
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const (hgii.const_mul N),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have h1 : (b - s) * δ ≤ S * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have h2 : c * (S * δ) = e / 2 := by unfold δ; field_simp
    have h3 : c * (N * ∫ u in s..b, g u) ≤ Z * m := by
      calc _ ≤ c * (N * (K * (1 + R) * (1 + S) * m)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgint hN.le) hc.le
        _ = _ := by unfold Z; ring
    calc c * ((b - s) * δ + N * ∫ u in s..b, g u) ≤ c * (S * δ + N * ∫ u in s..b, g u) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = c * (S * δ) + c * (N * ∫ u in s..b, g u) := by ring
      _ ≤ e := by linarith

end DiffusionWaves
