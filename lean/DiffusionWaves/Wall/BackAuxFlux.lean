-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.BackAuxSquare

import Mathlib.Tactic

@[expose] public section

/-! # The flux of the square through the paths above the wall is small -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

variable {p α ρ θ a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- `∫ |w₁ - v₁| (d/B)² dw` at the time `r` and the place `z.1`. -/
noncomputable def flx (ρ θ B : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * dn ρ θ B f r (z.1, w) ^ 2)

theorem flx_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (flx ρ θ B f)) := by
  have h : Measurable fun k : (ℝ × Phase) × Vec3 => ENNReal.ofReal (|k.2 0 - k.1.2.2 0| * dn ρ θ B f k.1.1 (k.1.2.1, k.2) ^ 2) := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ (Measurable.pow_const ?_ 2))
    · exact (show Measurable fun k : (ℝ × Phase) × Vec3 => k.2 0 - k.1.2.2 0 by fun_prop).abs
    · exact (dn_meas hf).comp (f := fun k : (ℝ × Phase) × Vec3 => (k.1.1, ((k.1.2.1, k.2) : Phase))) (by fun_prop)
  exact h.lintegral_prod_right'

/-- The integral of the weight `⟨w⟩^{-4}`. -/
noncomputable def I4 : ℝ := ∫ w : Vec3, ang w ^ (-4 : ℝ)

theorem I4_nn : 0 ≤ I4 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _

theorem Near.dn_slices (h : Near p α ρ θ a₀ t B f f₀) {r : ℝ} (hr : r ∈ Icc a₀ t) :
    ∀ᵐ x : ℝ ∂volume, 0 < x → ∀ᵐ v : Vec3 ∂volume, ang v ^ p * dn ρ θ B f r (x, v) ≤ 1 := by
  filter_upwards [Measure.ae_ae_of_ae_prod (h.dn_ae hr)] with x hx h0
  filter_upwards [hx] with v hv using hv h0

theorem dn_slice_meas (hf : Measurable (Function.uncurry f)) (r x : ℝ) : Measurable fun v : Vec3 => dn ρ θ B f r (x, v) :=
  (dn_meas hf).comp (f := fun v : Vec3 => (r, ((x, v) : Phase))) (by fun_prop)

theorem flx_paths (hp : 6 < p) (h : Near p α ρ θ a₀ t B f f₀) : ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a₀ t),
    0 < z.1 + r * z.2 0 → flx ρ θ B f r (z.1 + r * z.2 0, z.2) ≤ ENNReal.ofReal ((1 + |z.2 0|) * I4) := by
  have h1 : ∀ r ∈ Icc a₀ t, ∀ᵐ z : Phase ∂volume, 0 < z.1 → flx ρ θ B f r z ≤ ENNReal.ofReal ((1 + |z.2 0|) * I4) := fun r hr => by
    have hs := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3)) |>.ae (h.dn_slices hr)
    filter_upwards [hs] with z hz h0
    obtain ⟨h2, h3⟩ := GoodTimesAux.core_planar_flux_slice hp zero_le_one (dn_slice_meas h.sol.meas r z.1) (fun w => dn_nn h.B0 r _) (hz h0) (z.2 0)
    unfold flx
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal (h3.trans (le_of_eq ?_))
    unfold I4; ring
  have h2 := PacketAux.ae_time_paths (a := a₀) (b := t) (t₀ := 0) (P := fun r z => 0 < z.1 → flx ρ θ B f r z ≤ ENNReal.ofReal ((1 + |z.2 0|) * I4)) (by
    have hx : Measurable fun k : ℝ × Phase => k.2.1 + (k.1 - 0) * k.2.2 0 := by fun_prop
    have hq : Measurable fun k : ℝ × Phase => flx ρ θ B f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) :=
      (flx_meas h.sol.meas).comp (f := fun k : ℝ × Phase => (k.1, ((k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) : Phase)))
        (measurable_fst.prodMk (hx.prodMk measurable_snd.snd))
    have hc : Measurable fun k : ℝ × Phase => ENNReal.ofReal ((1 + |k.2.2 0|) * I4) :=
      ((measurable_const.add (show Measurable fun k : ℝ × Phase => k.2.2 0 by fun_prop).abs).mul_const _).ennreal_ofReal
    change MeasurableSet {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → flx ρ θ B f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) ≤ ENNReal.ofReal ((1 + |k.2.2 0|) * I4)}
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const hx).compl.union (measurableSet_le hq hc)) h1
  filter_upwards [h2] with z hz
  filter_upwards [hz] with r hr
  simpa only [PacketAux.transport, sub_zero] using hr

/-- The strip on the right side of `x`. -/
def strp (x : ℝ) : Set Phase := Icc x (x + 1) ×ˢ (univ : Set Vec3)

theorem strip_le (hf : Measurable (Function.uncurry f)) {r x D : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) {G : Phase → ℝ}
    (hG : ∀ᵐ z : Phase ∂volume, 0 < z.1 → G z ≤ D * dn ρ θ B f r z) :
    (∫⁻ z in strp x, ENNReal.ofReal (G z)) ≤ ENNReal.ofReal D * ∫⁻ z in strp x, ENNReal.ofReal (dn ρ θ B f r z) := by
  have hm : Measurable fun z : Phase => ENNReal.ofReal (dn ρ θ B f r z) := ((dn_meas hf).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono_ae ?_
  have hne : ∀ᵐ y : Phase ∂volume, y.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff, measure_singleton])
  filter_upwards [ae_restrict_of_ae hG, ae_restrict_of_ae hne, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz hzn hzI
  rw [← ENNReal.ofReal_mul hD]
  exact ENNReal.ofReal_le_ofReal (hz (lt_of_le_of_ne (hx.trans hzI.1.1) (Ne.symm hzn)))

/-- The flux between two times, by the masses in the strip. -/
theorem flux_two {K : ℝ} (hK : QBd p ρ θ K) (hK1 : 1 ≤ K) (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (h : Near p α ρ θ a₀ t B f f₀) {a b s₁ s₂ : ℝ}
    (h1 : a₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) (hpath : ∀ r ∈ Icc s₁ s₂, 0 ≤ a + b * r) :
    (∫⁻ r in Icc s₁ s₂, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * dn ρ θ B f r (a + b * r, w) ^ 2)) ≤
      ENNReal.ofReal (1 + |b|) * (∫⁻ r in Icc s₁ s₂, ∫⁻ z in strp (a + b * r), ENNReal.ofReal (dn ρ θ B f r z)) +
        ((∫⁻ z in strp (a + b * s₁), ENNReal.ofReal (dn ρ θ B f s₁ z)) + (∫⁻ z in strp (a + b * s₂), ENNReal.ofReal (dn ρ θ B f s₂ z)) +
          ENNReal.ofReal (2 * K) * ∫⁻ r in Icc s₁ s₂, ∫⁻ z in strp (a + b * r), ENNReal.ofReal (dn ρ θ B f r z)) := by
  have ht0 : 0 ≤ t := h.a0.trans h.at_
  have hI : ∀ r ∈ Icc s₁ s₂, r ∈ Icc a₀ t := fun r hr => ⟨h1.trans hr.1, hr.2.trans h2⟩
  have hsqm : Measurable (Function.uncurry fun r z => dn ρ θ B f r z ^ 2) := (dn_meas h.sol.meas).pow_const 2
  have hfl := wall_flux (T := t) (L := 1) one_pos hsqm (sqSource_meas (ρ := ρ) (θ := θ) (B := B) h.sol.meas) (fun r _ z => sq_nonneg _)
    (sq_wallMild hK hp hρ hθ h.sol ht0) b a s₁ s₂ (h.a0.trans h1) h12 h2 hpath
  have hpt : ∀ r ∈ Icc a₀ t, ∀ᵐ z : Phase ∂volume, 0 < z.1 → ang z.2 * |dn ρ θ B f r z| ≤ 1 ∧ dn ρ θ B f r z ≤ 1 := fun r hr => by
    filter_upwards [h.dn_ae hr] with z hz h0
    obtain ⟨h3, -, h4⟩ := GoodTimesAux.core_planar_weights hp zero_le_one z.2 (dn_nn h.B0 r z) (hz h0)
    exact ⟨by rwa [abs_of_nonneg (dn_nn h.B0 r z)], h4⟩
  have hsq : ∀ r ∈ Icc s₁ s₂, (∫⁻ z in strp (a + b * r), ENNReal.ofReal (dn ρ θ B f r z ^ 2)) ≤ ∫⁻ z in strp (a + b * r), ENNReal.ofReal (dn ρ θ B f r z) := fun r hr => by
    refine (strip_le (ρ := ρ) (θ := θ) (B := B) h.sol.meas zero_le_one (hpath r hr) ?_).trans (by rw [ENNReal.ofReal_one, one_mul])
    filter_upwards [hpt r (hI r hr)] with z hz h0
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hz h0).2 (dn_nn h.B0 r z)
  have hdm : Measurable fun k : ℝ × Phase => ENNReal.ofReal (dn ρ θ B f k.1 k.2) := (dn_meas h.sol.meas).ennreal_ofReal
  refine hfl.trans (add_le_add ?_ (add_le_add (add_le_add (hsq s₁ ⟨le_rfl, h12⟩) (hsq s₂ ⟨h12, le_rfl⟩)) ?_))
  · rw [div_one, ENNReal.ofReal_one, one_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => strip_le h.sol.meas (by positivity) (hpath r hr) ?_
    filter_upwards [hpt r (hI r hr)] with z hz h0
    refine (GoodTimesAux.core_planar_flux_point z.2 b (hz h0).1).trans (le_of_eq ?_)
    rw [abs_of_nonneg (dn_nn h.B0 r z), mul_one]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => strip_le h.sol.meas (by linarith) (hpath r hr) ?_
    have hr0 : 0 ≤ r := h.a0.trans (hI r hr).1
    have hbB : B * B ≤ B := mul_le_of_le_one_left h.B0.le h.B1
    filter_upwards [Q_ae hK h.B0 le_rfl hbB h.sol.meas (h.sol.nonneg r hr0) (norm_ae h.B0.le (h.bd r (hI r hr)))] with z hz h0
    have hB := h.B0
    unfold sqSource
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg B⁻¹)]
    calc 2 * (B⁻¹ ^ 2 * |f r z - maxwellian ρ 0 θ z.2|) * |Q (fun w => f r (z.1, w)) z.2|
        ≤ 2 * (B⁻¹ ^ 2 * |f r z - maxwellian ρ 0 θ z.2|) * (B * K) := mul_le_mul_of_nonneg_left (hz h0) (by positivity)
      _ = 2 * K * dn ρ θ B f r z := by unfold dn; field_simp

/-- In a short interval there is a time at which a small mean is small. -/
theorem good_time {G : ℝ → ℝ≥0∞} (hG : Measurable G) {a σ e : ℝ} (hσ : 0 < σ) (h : (∫⁻ r in Ioc a (a + σ), G r) ≤ ENNReal.ofReal e) :
    ∃ s ∈ Ioc a (a + σ), G s ≤ ENNReal.ofReal (e / σ) := by
  have h1 : volume (Ioc a (a + σ)) = ENNReal.ofReal σ := by rw [Real.volume_Ioc]; congr 1; ring
  obtain ⟨s, hs, hle⟩ := exists_le_setLAverage (μ := volume) (s := Ioc a (a + σ)) (f := G)
    (by rw [h1]; exact (ENNReal.ofReal_pos.2 hσ).ne') (by rw [h1]; exact ENNReal.ofReal_ne_top) hG.aemeasurable
  refine ⟨s, hs, hle.trans ?_⟩
  rw [setLAverage_eq, h1, ENNReal.ofReal_div_of_pos hσ]
  exact ENNReal.div_le_div_right h _

/-- The mean on unit squares is at most `κ`. -/
def MeanLe (ρ θ a₀ t B : ℝ) (f : ℝ → Phase → ℝ) (R₂ κ : ℝ) : Prop :=
  ∀ s ∈ Icc (a₀ + 1) t, ∀ x₀ ≥ (0 : ℝ), (∫⁻ r in Ioo (s - 1) s, ∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ Metric.ball (0 : Vec3) R₂,
    ENNReal.ofReal (dn ρ θ B f r z)) ≤ ENNReal.ofReal κ

set_option maxHeartbeats 1000000 in
/-- **The flux through the paths above the wall is small.** -/
theorem flux_small_wall (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (T : ℕ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ R₂ ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ {α a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Near p α ρ θ a₀ t B f f₀ → t = a₀ + T →
      MeanLe ρ θ a₀ t B f R₂ κ → ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s₁ s₂, a₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
        (∀ r ∈ Icc s₁ s₂, 0 ≤ z.1 + r * z.2 0) → (∫⁻ r in Ioc s₁ s₂, flx ρ θ B f r (z.1 + r * z.2 0, z.2)) ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK1, hK⟩ := Q_near hp hρ hθ
  let C₁ := (1 + R) * I4
  have hC₁ : 0 ≤ C₁ := mul_nonneg (by linarith) I4_nn
  let σ := ε / (4 * (C₁ + 1))
  have hσ : 0 < σ := by unfold σ; positivity
  have hσC : C₁ * (2 * σ) ≤ ε / 2 := by
    have h1 : σ * (4 * (C₁ + 1)) = ε := by unfold σ; field_simp
    have h2 : C₁ * (2 * σ) = (σ * (4 * (C₁ + 1)) - 4 * σ) / 2 := by ring
    linarith
  let D := (1 + R) + 2 / σ + 2 * K
  have hD : 0 < D := by unfold D; positivity
  let e := ε / 2 / D
  have he : 0 < e := by unfold e; positivity
  let N := ⌈R * T⌉₊ + 1
  have hN : R * T + 1 ≤ N := by unfold N; push_cast; linarith [Nat.le_ceil (R * T)]
  obtain ⟨R₂, hR₂, κ, hκ, hbox⟩ := box_mass hp T N he
  refine ⟨R₂, hR₂, κ, hκ, ?_⟩
  intro α a₀ t B f f₀ h ht hmean
  filter_upwards [flx_paths hp h, ae_phase_first_ne] with z hz hz0 hzR s₁ s₂ h1 h12 h2 hpath
  have hb : |z.2 0| ≤ R := (PiLp.norm_apply_le z.2 0).trans hzR
  -- the trivial bound
  have htriv : ∀ u₁ u₂, s₁ ≤ u₁ → u₂ ≤ s₂ → u₁ ≤ u₂ → (∫⁻ r in Ioc u₁ u₂, flx ρ θ B f r (z.1 + r * z.2 0, z.2)) ≤ ENNReal.ofReal (C₁ * (u₂ - u₁)) := by
    intro u₁ u₂ hu1 hu2 hu
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ -z.1 / z.2 0 := by simp [ae_iff, measure_singleton]
    calc _ ≤ ∫⁻ _r in Ioc u₁ u₂, ENNReal.ofReal C₁ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (h1.trans hu1) (hu2.trans h2)) hz, ae_restrict_of_ae hne,
            ae_restrict_mem measurableSet_Ioc] with r hr hrn hrI
          have h3 := hpath r ⟨hu1.trans hrI.1.le, hrI.2.trans hu2⟩
          have h4 : 0 < z.1 + r * z.2 0 := lt_of_le_of_ne h3 fun h0 => hrn (by field_simp; linarith)
          exact (hr h4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) I4_nn))
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul hC₁]
  by_cases hshort : s₂ - s₁ ≤ 2 * σ
  · refine (htriv s₁ s₂ le_rfl le_rfl h12).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left hshort hC₁
    linarith
  push Not at hshort
  -- the box that contains the strips
  have hpI : ∀ r ∈ Icc s₁ s₂, r ∈ Icc a₀ t := fun r hr => ⟨h1.trans hr.1, hr.2.trans h2⟩
  let x₁ := min (z.1 + s₁ * z.2 0) (z.1 + s₂ * z.2 0)
  have hx₁ : 0 ≤ x₁ := le_min (hpath _ ⟨le_rfl, h12⟩) (hpath _ ⟨h12, le_rfl⟩)
  have hT : s₂ - s₁ ≤ T := by linarith
  have hin : ∀ r ∈ Icc s₁ s₂, strp (z.1 + z.2 0 * r) ⊆ Icc x₁ (x₁ + N) ×ˢ (univ : Set Vec3) := by
    intro r hr
    refine prod_mono (Icc_subset_Icc ?_ ?_) le_rfl
    · rcases le_total 0 (z.2 0) with h0 | h0
      · exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hr.1 h0])
      · exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonpos_right hr.2 h0])
    · have h3 : ∀ u ∈ Icc s₁ s₂, z.1 + z.2 0 * r ≤ z.1 + u * z.2 0 + R * T := by
        intro u hu
        have h4 : |r - u| ≤ T := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hu.1, hu.2]
        have h5 : z.2 0 * (r - u) ≤ R * T := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hb h4 (abs_nonneg _) hR)
        linarith
      have h6 : z.1 + z.2 0 * r - R * T ≤ x₁ := le_min (by linarith [h3 s₁ ⟨le_rfl, h12⟩]) (by linarith [h3 s₂ ⟨h12, le_rfl⟩])
      linarith
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun r => ∫⁻ y in Icc x₁ (x₁ + N) ×ˢ (univ : Set Vec3), ENNReal.ofReal (dn ρ θ B f r y) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hGd]
    exact ((dn_meas h.sol.meas).ennreal_ofReal).lintegral_prod_right'
  have hGe : (∫⁻ r in Ioc a₀ t, G r) ≤ ENNReal.ofReal e := by rw [hGd]; exact hbox h ht hmean x₁ hx₁
  have hmG : ∀ r ∈ Icc s₁ s₂, (∫⁻ y in strp (z.1 + z.2 0 * r), ENNReal.ofReal (dn ρ θ B f r y)) ≤ G r := fun r hr => by
    rw [hGd]; exact lintegral_mono_set (hin r hr)
  obtain ⟨u₁, hu₁, hGu₁⟩ := good_time hGm hσ ((lintegral_mono_set (Ioc_subset_Ioc h1 (by linarith : s₁ + σ ≤ t))).trans hGe)
  obtain ⟨u₂, hu₂, hGu₂⟩ := good_time (a := s₂ - σ) hGm hσ ((lintegral_mono_set (Ioc_subset_Ioc (by linarith) (by linarith : s₂ - σ + σ ≤ t))).trans hGe)
  have hu₂' : u₂ ≤ s₂ := by linarith [hu₂.2]
  have hu : u₁ ≤ u₂ := by linarith [hu₁.2, hu₂.1]
  have huI : ∀ r ∈ Icc u₁ u₂, r ∈ Icc s₁ s₂ := fun r hr => ⟨hu₁.1.le.trans hr.1, hr.2.trans hu₂'⟩
  have hmid := flux_two hK hK1 hp hρ hθ h (a := z.1) (b := z.2 0) (h1.trans hu₁.1.le) hu (hu₂'.trans h2) (fun r hr => by
    have := hpath r (huI r hr); rwa [mul_comm] at this)
  have hint : (∫⁻ r in Icc u₁ u₂, ∫⁻ y in strp (z.1 + z.2 0 * r), ENNReal.ofReal (dn ρ θ B f r y)) ≤ ENNReal.ofReal e := by
    refine (setLIntegral_mono' measurableSet_Icc fun r hr => hmG r (huI r hr)).trans ((lintegral_mono_set ?_).trans hGe)
    exact fun r hr => ⟨h1.trans_lt (hu₁.1.trans_le hr.1), hr.2.trans (hu₂'.trans h2)⟩
  have hmid' : (∫⁻ r in Ioc u₁ u₂, flx ρ θ B f r (z.1 + r * z.2 0, z.2)) ≤ ENNReal.ofReal (ε / 2) := by
    have h3 : (∫⁻ r in Ioc u₁ u₂, flx ρ θ B f r (z.1 + r * z.2 0, z.2)) ≤
        ∫⁻ r in Icc u₁ u₂, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * dn ρ θ B f r (z.1 + z.2 0 * r, w) ^ 2) := by
      refine (lintegral_mono_set Ioc_subset_Icc_self).trans (le_of_eq ?_)
      refine lintegral_congr fun r => ?_
      unfold flx
      rw [mul_comm r]
    refine h3.trans (hmid.trans ?_)
    have h4 := add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (show 1 + |z.2 0| ≤ 1 + R by linarith)) hint)
      (add_le_add (add_le_add ((hmG u₁ (huI u₁ ⟨le_rfl, hu⟩)).trans hGu₁) ((hmG u₂ (huI u₂ ⟨hu, le_rfl⟩)).trans hGu₂))
        (mul_le_mul_right hint (ENNReal.ofReal (2 * K))))
    refine h4.trans ?_
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h5 : e * D = ε / 2 := by unfold e; field_simp
    rw [← h5]; unfold D; ring
  have hsplit : Ioc s₁ s₂ ⊆ (Ioc s₁ u₁ ∪ Ioc u₁ u₂) ∪ Ioc u₂ s₂ := by
    intro r hr
    rcases le_or_gt r u₁ with h' | h'
    · exact Or.inl (Or.inl ⟨hr.1, h'⟩)
    rcases le_or_gt r u₂ with h'' | h''
    · exact Or.inl (Or.inr ⟨h', h''⟩)
    · exact Or.inr ⟨h'', hr.2⟩
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ((add_le_add ((lintegral_union_le _ _ _).trans
    (add_le_add (htriv s₁ u₁ le_rfl (hu.trans hu₂') hu₁.1.le) hmid')) (htriv u₂ s₂ (hu₁.1.le.trans hu) le_rfl hu₂')).trans ?_))
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (by linarith [hu₁.1])) (by positivity), ← ENNReal.ofReal_add (by
    have := mul_nonneg hC₁ (show 0 ≤ u₁ - s₁ by linarith [hu₁.1]); positivity) (mul_nonneg hC₁ (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := mul_le_mul_of_nonneg_left (show u₁ - s₁ ≤ σ by linarith [hu₁.2]) hC₁
  have h7 := mul_le_mul_of_nonneg_left (show s₂ - u₂ ≤ σ by linarith [hu₂.1]) hC₁
  linarith

end DiffusionWaves.WallBack
