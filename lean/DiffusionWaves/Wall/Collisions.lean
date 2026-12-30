-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Entropy

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

open GasFollowsEuler.StripTools

set_option maxHeartbeats 1000000

/-! ### Integration above the wall -/

private noncomputable def halfSlab (s t : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc s t)).prod (volume.restrict (Ioi (0 : ℝ)))

private noncomputable def band (ℓ s t a b : ℝ) : Measure (ℝ × ℝ) :=
  (halfSlab s t).restrict {q | q.2 ∈ Icc (a + b * q.1) (a + b * q.1 + 2 * ℓ)}

private lemma band_le (ℓ s t a b : ℝ) : band ℓ s t a b ≤ halfSlab s t :=
  Measure.restrict_le_self

private lemma band_eq {ℓ s t a b : ℝ} {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    (∫⁻ q, F q ∂band ℓ s t a b) =
      ∫⁻ r in Icc s t, ∫⁻ x in Icc (a + b * r) (a + b * r + 2 * ℓ), F (r, x) := by
  let S := {q : ℝ × ℝ | q.2 ∈ Icc (a + b * q.1) (a + b * q.1 + 2 * ℓ)}
  have hS : MeasurableSet S := by
    change MeasurableSet
      ({q : ℝ × ℝ | a + b * q.1 ≤ q.2} ∩ {q : ℝ × ℝ | q.2 ≤ a + b * q.1 + 2 * ℓ})
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  change (∫⁻ q in S, F q ∂halfSlab s t) = _
  rw [← lintegral_indicator hS, halfSlab, lintegral_prod _ (hF.indicator hS).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  let J := Icc (a + b * r) (a + b * r + 2 * ℓ)
  have he : (fun x : ℝ => S.indicator F (r, x)) =
      J.indicator (fun x => F (r, x)) := by
    funext x
    by_cases hx : x ∈ J
    · rw [indicator_of_mem (show (r, x) ∈ S from hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (show (r, x) ∉ S from hx), indicator_of_notMem hx]
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff]
  have hj : J ∩ Ioi (0 : ℝ) =ᵐ[volume] J := by
    filter_upwards [hn] with x hx
    exact ⟨fun h => h.1, fun h =>
      ⟨h, lt_of_le_of_ne ((hab r hr).trans h.1) (Ne.symm hx)⟩⟩
  have hJ : MeasurableSet J := measurableSet_Icc
  rw [he, lintegral_indicator hJ, Measure.restrict_restrict hJ,
    Measure.restrict_congr_set hj]

private lemma band_coll {ℓ s t a b : ℝ} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry (sl f)))
    (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    stripColl ℓ 0 f s t a b = ∫⁻ q, collN (sl f q) ∂band ℓ s t a b := by
  rw [band_eq (meas_collN hf) hab]
  simp only [stripColl, sub_zero, collN, sl]

private lemma band_imb {ℓ s t a b : ℝ} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry (sl f)))
    (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    stripImbalance ℓ 0 f s t a b = ∫⁻ q, imb (sl f q) ∂band ℓ s t a b := by
  have hm : Measurable (fun q => imb (sl f q)) := by
    exact (meas_imbAt hf).lintegral_prod_right
  rw [band_eq hm hab]
  simp only [stripImbalance, sub_zero, imb, imbAt, sl]

private lemma half_ae (s t : ℝ) : ∀ᵐ q ∂halfSlab s t, q.1 ∈ Icc s t := by
  have h : halfSlab s t ≤ slab s t := by
    unfold halfSlab slab
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  exact ae_mono h (slab_ae s t)

private lemma above_eq {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in aboveMirror, F z) = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ v : Vec3, F (x, v) := by
  have ha : MeasurableSet aboveMirror :=
    measurableSet_Ioi.preimage measurable_fst
  rw [← lintegral_indicator ha]
  change (∫⁻ z, aboveMirror.indicator F z ∂((volume : Measure ℝ).prod volume)) = _
  rw [lintegral_prod _ (hF.indicator ha).aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
    exact lintegral_congr fun v =>
      indicator_of_mem (show (x, v) ∈ aboveMirror from hx) F
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    have he : (fun v : Vec3 => aboveMirror.indicator F (x, v)) = fun _ => 0 := by
      funext v
      exact indicator_of_notMem (show (x, v) ∉ aboveMirror from hx) F
    rw [he, lintegral_zero]

/-! ### Finite upper bounds for nonnegative integrals -/

private structure IntBound (μ : Measure (ℝ × ℝ)) (F : ℝ × ℝ → ℝ≥0∞) (c : ℝ) : Prop where
  meas : Measurable F
  nn : 0 ≤ c
  le : (∫⁻ q, F q ∂μ) ≤ ENNReal.ofReal c

namespace IntBound

variable {μ ν : Measure (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ≥0∞} {c d : ℝ}

private lemma add (u : IntBound μ F c) (v : IntBound μ G d) :
    IntBound μ (fun q => F q + G q) (c + d) := by
  refine ⟨u.meas.add v.meas, add_nonneg u.nn v.nn, ?_⟩
  rw [lintegral_add_left u.meas, ENNReal.ofReal_add u.nn v.nn]
  exact add_le_add u.le v.le

private lemma scale (u : IntBound μ F c) {a : ℝ} (ha : 0 ≤ a) :
    IntBound μ (fun q => ENNReal.ofReal a * F q) (a * c) := by
  refine ⟨measurable_const.mul u.meas, mul_nonneg ha u.nn, ?_⟩
  rw [lintegral_const_mul _ u.meas, ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_left u.le (by simp)

private lemma rmul (u : IntBound μ F c) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    IntBound μ (fun q => F q * a) (c * a.toReal) := by
  have h := u.scale (ENNReal.toReal_nonneg (a := a))
  rw [ENNReal.ofReal_toReal ha] at h
  simpa only [mul_comm] using h

private lemma submeasure (u : IntBound μ F c) (h : ν ≤ μ) :
    IntBound ν F c := by
  refine ⟨u.meas, u.nn, ?_⟩
  exact (lintegral_mono' h (fun _ => le_rfl)).trans u.le

private lemma dom (u : IntBound μ F c) (h : ∀ᵐ q ∂μ, G q ≤ F q) :
    (∫⁻ q, G q ∂μ) ≤ ENNReal.ofReal c :=
  (lintegral_mono_ae h).trans u.le

private lemma enlarge (u : IntBound μ F c) (h : c ≤ d) :
    IntBound μ F d :=
  ⟨u.meas, u.nn.trans h, u.le.trans (ENNReal.ofReal_le_ofReal h)⟩

end IntBound

private lemma band_one {ℓ s t a b : ℝ} (hℓ : 1 ≤ ℓ) (hst : s ≤ t)
    (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    IntBound (band ℓ s t a b) (fun _ => 1) (2 * ℓ * (t - s)) := by
  have h₁ : 0 ≤ 2 * ℓ := by linarith
  refine ⟨measurable_const, mul_nonneg h₁ (sub_nonneg.mpr hst), ?_⟩
  rw [band_eq measurable_const hab, ENNReal.ofReal_mul h₁]
  simp [Real.volume_Icc]

/-! ### The entropy and the Gaussian tail -/

private lemma gaussian_meas (B L : ℝ) : Measurable (tailGauss B L) := by
  unfold tailGauss
  fun_prop

private lemma gaussian_nn (B L : ℝ) (v : Vec3) : 0 ≤ tailGauss B L v := by
  unfold tailGauss
  positivity

private lemma gaussian_cons (B L : ℝ) (v w : Vec3) (σ : Sphere2) :
    tailGauss B L (vPost v w σ.1) * tailGauss B L (wPost v w σ.1) =
      tailGauss B L v * tailGauss B L w := by
  have h := norm_sq_vPost_add_wPost v w σ
  unfold tailGauss
  simp only [← Real.exp_add]
  congr 1
  have he : ‖vPost v w σ.1‖ ^ 2 / (8 * B) + ‖wPost v w σ.1‖ ^ 2 / (8 * B) =
      ‖v‖ ^ 2 / (8 * B) + ‖w‖ ^ 2 / (8 * B) := by
    rw [← add_div, ← add_div, h]
  linarith

private lemma velocity_moments {p B : ℝ} (hp : 6 < p) (hB : 1 ≤ B) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) ≠ ⊤ ∧
      ∀ L : ℝ, gM (tailGauss B L) ≠ ⊤ := by
  constructor
  · have hi := integrable_ang_rpow_neg (show 3 < p - 1 by linarith)
    have hn : ∀ᵐ v : Vec3 ∂volume, 0 ≤ ang v ^ (-(p - 1)) :=
      Eventually.of_forall fun v => Real.rpow_nonneg (ang_pos v).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_ne_top
  intro L
  set a : ℝ := 1 / (8 * B) with ha
  have ha0 : 0 < a := by positivity
  have h1 : ∀ v : Vec3, ang v * (2 * tailGauss B L v) ≤
      2 * Real.exp L * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2) := by
    intro v
    have h2 : ang v ≤ 1 + ‖v‖ ^ 2 := by
      nlinarith [ang_sq v, one_le_ang v]
    have h5 : 1 + ‖v‖ ^ 2 ≤ (1 + 2 / a) * Real.exp (a / 2 * ‖v‖ ^ 2) := by
      have h6 := Real.add_one_le_exp (a / 2 * ‖v‖ ^ 2)
      calc
        1 + ‖v‖ ^ 2 ≤ (1 + 2 / a) * (a / 2 * ‖v‖ ^ 2 + 1) := by
          have h7 : (1 + 2 / a) * (a / 2 * ‖v‖ ^ 2 + 1) =
              1 + ‖v‖ ^ 2 + (a / 2 * ‖v‖ ^ 2 + 2 / a) := by
            field_simp
            ring
          rw [h7]
          have : 0 ≤ a / 2 * ‖v‖ ^ 2 + 2 / a := by positivity
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 : tailGauss B L v = Real.exp L *
        (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by
      unfold tailGauss
      rw [← Real.exp_add (-(a / 2) * ‖v‖ ^ 2)]
      congr 2
      rw [ha]
      ring
    have h9 : Real.exp (a / 2 * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    rw [h8]
    calc
      ang v * (2 * (Real.exp L * (Real.exp (-(a / 2) * ‖v‖ ^ 2) *
          Real.exp (-(a / 2) * ‖v‖ ^ 2)))) ≤
          ((1 + 2 / a) * Real.exp (a / 2 * ‖v‖ ^ 2)) *
          (2 * (Real.exp L * (Real.exp (-(a / 2) * ‖v‖ ^ 2) *
            Real.exp (-(a / 2) * ‖v‖ ^ 2)))) :=
        mul_le_mul_of_nonneg_right (h2.trans h5) (by positivity)
      _ = 2 * Real.exp L * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2) *
          (Real.exp (a / 2 * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by ring
      _ = _ := by rw [h9, mul_one]
  have hint : Integrable (fun v : Vec3 =>
      2 * Real.exp L * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < a / 2)).const_mul _
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ v : Vec3,
    2 * Real.exp L * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2)))
    ENNReal.ofReal_ne_top ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun v => by positivity)]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (h1 v)

private noncomputable def gamma (B L : ℝ) := (gM (tailGauss B L)).toReal

private lemma gamma_nn (B L : ℝ) : 0 ≤ gamma B L :=
  ENNReal.toReal_nonneg

private lemma initial_entropy {p α ρ θ P h T : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (u : InClass p α ρ θ P h (Icc 0 T) f f₀) :
    mirrorEnt (f 0) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
  have he : mirrorEnt (f 0) (eqGas ρ 0 θ) = mirrorEnt f₀ (eqGas ρ 0 θ) := by
    unfold mirrorEnt
    refine lintegral_congr_ae ?_
    filter_upwards [u.sol.init] with z hz
    rw [hz]
  exact he.le.trans u.ent

private lemma entropy_bounds {p α ρ θ P h T : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hα : α ∈ Icc (0 : ℝ) 1) (u : InClass p α ρ θ P h (Icc 0 T) f f₀) :
    (∀ r ∈ Icc 0 T, mirrorEnt (f r) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → wallProd f s t ≤ ENNReal.ofReal h := by
  have he : ∀ r ∈ Icc 0 T, mirrorEnt (f r) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    intro r hr
    have h₁ := wall_entropy hp hρ hθ hα u.sol (le_refl 0) hr.1 hr.2
    exact (le_add_right le_rfl).trans (h₁.trans (initial_entropy u))
  refine ⟨he, ?_⟩
  intro s t hs hst ht
  have h₁ := wall_entropy hp hρ hθ hα u.sol hs hst ht
  exact (le_add_left le_rfl).trans (h₁.trans (he s ⟨hs, hst.trans ht⟩))

private lemma tail_constants {ρ θ h : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ B ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ k : Phase → ℝ, Measurable k →
      (∀ z, 0 ≤ k z) → mirrorEnt k (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
      ∀ L ≥ C, (∫⁻ z in aboveMirror, ENNReal.ofReal
        ((L + ‖z.2‖ ^ 2) * max (k z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C := by
  classical
  let m := min ρ θ
  let B := max 1 (max ρ θ)
  let H := max 1 h
  have hm : 0 < m := lt_min hρ hθ
  have hB : 1 ≤ B := le_max_left _ _
  have hH : 1 ≤ H := le_max_left _ _
  let S : State := ⟨ρ, 0, θ⟩
  have hS : S.InBox m B := by
    refine ⟨min_le_left _ _, (le_max_left ρ θ).trans (le_max_right _ _), ?_,
      min_le_right _ _, (le_max_right ρ θ).trans (le_max_right _ _)⟩
    change |(0 : ℝ)| ≤ B
    rw [abs_zero]
    linarith
  have hM : Measurable (eqGas ρ 0 θ) := by
    unfold eqGas maxwellian
    fun_prop
  have hMe : (fun z : Phase => S.gas z.2) = eqGas ρ 0 θ := by
    funext z
    simp [S, State.gas, eqGas]
  obtain ⟨_, _, C, hC, hc⟩ := gas_in_interval hm hB hH
  refine ⟨B, hB, C, hC, ?_⟩
  intro k hk hk0 hent L hL
  have ha : MeasurableSet aboveMirror :=
    measurableSet_Ioi.preimage measurable_fst
  let K := aboveMirror.piecewise k (eqGas ρ 0 θ)
  have hK : Measurable K := hk.piecewise ha hM
  have hK0 : ∀ z, 0 ≤ K z := by
    intro z
    by_cases hz : z ∈ aboveMirror
    · simpa [K, hz] using hk0 z
    · simpa [K, hz, eqGas] using (maxwellian_pos hρ hθ 0 z.2).le
  have hKe : relEnt K (eqGas ρ 0 θ) = mirrorEnt k (eqGas ρ 0 θ) := by
    unfold relEnt mirrorEnt
    rw [← lintegral_indicator ha]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ aboveMirror
    · simp [K, hz]
    · have hne : eqGas ρ 0 θ z ≠ 0 := (maxwellian_pos hρ hθ 0 z.2).ne'
      simp [K, hz, relDensity, hne]
  have hKe' : relEnt K (fun z : Phase => S.gas z.2) ≤ ENNReal.ofReal H := by
    rw [hMe, hKe]
    exact hent.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hkm : Measurable (fun z : Phase => S.gas z.2) := hMe.symm ▸ hM
  have hb := (hc K (fun _ => S) hK hK0 hkm (fun _ => hS) hKe').2.2 L hL
  refine le_trans ?_ hb
  rw [← lintegral_indicator ha]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ aboveMirror
  · simp [K, hz]
  · simp [hz]

/-! ### A time interval of a wall solution -/

private structure Win (p B C h s t : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hp : 6 < p
  hB : 1 ≤ B
  hC : 1 ≤ C
  hh : 0 ≤ h
  hs : 0 ≤ s
  hst : s ≤ t
  sol : ∃ (α ρ θ T : ℝ) (f₀ : Phase → ℝ), t ≤ T ∧
    IsWallSolution p α ρ θ (Icc 0 T) f f₀
  prod : wallProd f s t ≤ ENNReal.ofReal h
  tail : ∀ r ∈ Icc s t, ∀ L ≥ C, (∫⁻ z in aboveMirror, ENNReal.ofReal
    ((L + ‖z.2‖ ^ 2) * max (f r z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C

private lemma make_win {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hh : 0 ≤ h) :
    ∃ B ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (α P T : ℝ) (f : ℝ → Phase → ℝ)
      (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 T) f f₀ →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → Win p B C h s t f := by
  obtain ⟨B, hB, C, hC, ht⟩ := tail_constants (h := h) hρ hθ
  refine ⟨B, hB, C, hC, ?_⟩
  intro α P T f f₀ hα u s t hs hst htT
  obtain ⟨he, hd⟩ := entropy_bounds hp hρ hθ hα u
  refine ⟨hp, hB, hC, hh, hs, hst, ⟨α, ρ, θ, T, f₀, htT, u.sol⟩,
    hd s t hs hst htT, ?_⟩
  intro r hr L hL
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans htT⟩
  have hfr : Measurable (f r) :=
    u.sol.meas.comp (measurable_const.prodMk measurable_id)
  exact ht (f r) hfr (u.sol.nonneg r hr') (he r hr') L hL

namespace Win

variable {p B C h s t : ℝ} {f : ℝ → Phase → ℝ}

private lemma meas (w : Win p B C h s t f) :
    Measurable (Function.uncurry f) := by
  obtain ⟨_, _, _, _, _, _, hf⟩ := w.sol
  exact hf.meas

private lemma slices (w : Win p B C h s t f) :
    Measurable (Function.uncurry (sl f)) := by
  exact w.meas.comp (show Measurable
    (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))) by fun_prop)

private lemma time_meas (w : Win p B C h s t f) (r : ℝ) : Measurable (f r) :=
  w.meas.comp (measurable_const.prodMk measurable_id)

private lemma slice_meas (w : Win p B C h s t f) (q : ℝ × ℝ) :
    Measurable (sl f q) :=
  w.slices.comp (measurable_const.prodMk measurable_id)

private lemma nn (w : Win p B C h s t f) {q : ℝ × ℝ} (hq : q.1 ∈ Icc s t) :
    ∀ v, 0 ≤ sl f q v := by
  obtain ⟨α, ρ, θ, T, f₀, ht, hf⟩ := w.sol
  exact fun v => hf.nonneg q.1 ⟨w.hs.trans hq.1, hq.2.trans ht⟩ (q.2, v)

private lemma gfin (w : Win p B C h s t f) (L : ℝ) :
    gM (tailGauss B L) ≠ ⊤ :=
  (velocity_moments w.hp w.hB).2 L

private lemma diss_eq (w : Win p B C h s t f) :
    (∫⁻ q, entProd (sl f q) ∂halfSlab s t) = wallProd f s t := by
  unfold halfSlab
  rw [lintegral_prod _ (meas_entProd w.slices).aemeasurable]
  rfl

private lemma diss (w : Win p B C h s t f) :
    IntBound (halfSlab s t) (fun q => entProd (sl f q)) h :=
  ⟨meas_entProd w.slices, w.hh, w.diss_eq.le.trans w.prod⟩

private lemma ex_time (w : Win p B C h s t f) {r L : ℝ} (hr : r ∈ Icc s t)
    (hL : C ≤ L) :
    (∫⁻ x in Ioi (0 : ℝ), exMass (tailGauss B L) (fun v => f r (x, v))) ≤
      ENNReal.ofReal C := by
  let F : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (ang z.2 ^ 2 * max (f r z - tailGauss B L z.2) 0)
  have hm : Measurable F := by
    have hf := w.time_meas r
    have hg := gaussian_meas B L
    unfold F
    simp only [ang, angR]
    fun_prop
  change (∫⁻ x in Ioi (0 : ℝ), ∫⁻ v : Vec3, F (x, v)) ≤ _
  rw [← above_eq hm]
  refine le_trans ?_ (w.tail r hr L hL)
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
  rw [ang_sq]
  exact add_le_add_left (w.hC.trans hL) _

private lemma excess (w : Win p B C h s t f) {L : ℝ} (hL : C ≤ L) :
    IntBound (halfSlab s t) (fun q => exMass (tailGauss B L) (sl f q)) (C * (t - s)) := by
  have hm := meas_exMass (gaussian_meas B L) w.slices
  have hc : 0 ≤ C := le_trans zero_le_one w.hC
  refine ⟨hm, mul_nonneg hc (sub_nonneg.mpr w.hst), ?_⟩
  unfold halfSlab
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _r in Icc s t, ENNReal.ofReal C := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact w.ex_time hr hL
    _ = _ := by
      rw [ENNReal.ofReal_mul hc]
      simp [Real.volume_Icc]

private lemma mixed (w : Win p B C h s t f) {L : ℝ} (hL : C ≤ L) :
    IntBound (halfSlab s t)
      (fun q => exMass (tailGauss B L) (sl f q) * gM (tailGauss B L))
      (C * (t - s) * gamma B L) :=
  (w.excess hL).rmul (w.gfin L)

/-! ### Finiteness before removing the norm bound -/

private lemma slice_bound {k : Phase → ℝ} {W : ℝ}
    (hb : mirrorNorm p k ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      weightedSupENNVel p (fun v => k (x, v)) ≤ ENNReal.ofReal W := by
  classical
  have ha : MeasurableSet aboveMirror :=
    measurableSet_Ioi.preimage measurable_fst
  have h₁ : ∀ᵐ z : Phase ∂volume.restrict aboveMirror,
      ENNReal.ofReal (ang z.2 ^ p * |k z|) ≤ ENNReal.ofReal W := by
    have he : ∀ᵐ z : Phase ∂volume.restrict aboveMirror,
        ENNReal.ofReal (ang z.2 ^ p * |k z|) ≤ mirrorNorm p k := by
      unfold mirrorNorm
      exact ae_le_essSup
    exact he.mono fun z hz => hz.trans hb
  have h₂ : phaseNorm p (aboveMirror.indicator k) ≤ ENNReal.ofReal W := by
    unfold phaseNorm
    refine essSup_le_of_ae_le (ENNReal.ofReal W) ?_ ⟨⊥, fun _ _ => bot_le⟩
    filter_upwards [(ae_restrict_iff' ha).mp h₁] with z hz
    by_cases h : z ∈ aboveMirror
    · rw [indicator_of_mem h]
      exact hz h
    · simp [h]
  filter_upwards [ae_restrict_of_ae (ae_slice h₂),
    ae_restrict_mem measurableSet_Ioi] with x hx hx'
  have he : (fun v : Vec3 => aboveMirror.indicator k (x, v)) =
      (fun v => k (x, v)) := by
    funext v
    exact indicator_of_mem (show (x, v) ∈ aboveMirror from hx') k
  rw [he] at hx
  exact hx

private lemma finite_A (w : Win p B C h s t f) :
    ∃ A : ℝ, IntBound (halfSlab s t)
      (fun q => collN (pos (tailGauss B C) (sl f q))) A := by
  obtain ⟨α, ρ, θ, T, f₀, ht, hf⟩ := w.sol
  have ht0 := w.hs.trans w.hst
  obtain ⟨W₀, hW₀⟩ := hf.bounded t ⟨ht0, ht⟩
  let W := max 0 W₀
  have hW : 0 ≤ W := le_max_left _ _
  let Y := 2 * (ENNReal.ofReal W *
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1))))
  have hY : Y ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (velocity_moments w.hp w.hB).1)
  have hm := meas_collN (meas_pos (gaussian_meas B C) w.slices)
  have he := (w.excess (le_refl C)).rmul hY
  refine ⟨_, hm, he.nn, le_trans ?_ he.le⟩
  unfold halfSlab
  rw [lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ he.meas.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr' : r ∈ Icc 0 t := ⟨w.hs.trans hr.1, hr.2⟩
  have hb : mirrorNorm p (f r) ≤ ENNReal.ofReal W :=
    (hW₀ r hr').trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine lintegral_mono_ae ?_
  filter_upwards [slice_bound hb] with x hx
  exact collN_pos_finite (gaussian_meas B C) (w.slice_meas (r, x))
    (gaussian_nn B C) (w.nn (q := (r, x)) hr) hW hx

/-! ### The source and the directional collisions -/

private lemma source_estimate (w : Win p B C h s t f) {A lam : ℝ}
    (hA : IntBound (halfSlab s t)
      (fun q => collN (pos (tailGauss B C) (sl f q))) A)
    (hlam : 0 < lam) :
    IntBound (halfSlab s t) (fun q => imbOn (tailGauss B C) (sl f q))
      (lam / 2 * (A + 8 * (C * (t - s) * gamma B C)) + 2 / lam * h) := by
  have h₁ := (hA.add ((w.mixed (le_refl C)).scale (show (0 : ℝ) ≤ 8 by norm_num))).scale
    (show 0 ≤ lam / 2 by positivity)
  have h₂ := w.diss.scale (show 0 ≤ 2 / lam by positivity)
  have hb := h₁.add h₂
  refine ⟨meas_imbOn (gaussian_meas B C) w.slices, hb.nn, hb.dom ?_⟩
  filter_upwards [half_ae s t] with q hq
  have he := imbOn_le (gaussian_meas B C) (w.slice_meas q) (gaussian_nn B C)
    (w.nn hq) (gaussian_cons B C) hlam
  have h8 : ENNReal.ofReal 8 = 8 := by norm_num
  simpa only [h8] using he

private lemma source_finite (w : Win p B C h s t f) :
    ∃ k : ℝ, IntBound (halfSlab s t) (fun q => imbOn (tailGauss B C) (sl f q)) k ∧
      (∫⁻ q, imbOn (tailGauss B C) (sl f q) ∂halfSlab s t) = ENNReal.ofReal k := by
  obtain ⟨A, hA⟩ := w.finite_A
  have hb := w.source_estimate hA (show (0 : ℝ) < 1 by norm_num)
  let X := ∫⁻ q, imbOn (tailGauss B C) (sl f q) ∂halfSlab s t
  have hX : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.le
  have he := ENNReal.ofReal_toReal hX
  exact ⟨X.toReal, ⟨hb.meas, ENNReal.toReal_nonneg, he.symm.le⟩, he.symm⟩

private lemma gaussian_mono {L : ℝ} (hL : C ≤ L) (v : Vec3) :
    tailGauss B C v ≤ tailGauss B L v := by
  unfold tailGauss
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL) (Real.exp_pos _).le

private lemma source_mono (w : Win p B C h s t f) {k L : ℝ} (hL : C ≤ L)
    (hk : IntBound (halfSlab s t) (fun q => imbOn (tailGauss B C) (sl f q)) k) :
    IntBound (halfSlab s t) (fun q => imbOn (tailGauss B L) (sl f q)) k := by
  refine ⟨meas_imbOn (gaussian_meas B L) w.slices, hk.nn, hk.dom ?_⟩
  refine ae_of_all _ fun q => ?_
  unfold imbOn
  refine lintegral_mono fun v => ?_
  by_cases hv : 2 * tailGauss B L v ≤ sl f q v
  · have hv' : 2 * tailGauss B C v ≤ sl f q v :=
      (mul_le_mul_of_nonneg_left (gaussian_mono hL v) (by norm_num)).trans hv
    simp [hv, hv']
  · simp [hv]

/-! ### Excess mass on characteristics -/

open GasFollowsEuler.FluxTools

private noncomputable def fly (r : ℝ) (z : Phase) : Phase :=
  (z.1 + r * z.2 0, z.2)

private lemma fly_mp (r : ℝ) :
    MeasurePreserving (fly r) (volume : Measure Phase) volume := by
  have he : fly r = fun z => FluxTools.shift r z := by
    funext z
    exact (FluxTools.shift_apply r z).symm
  rw [he]
  exact FluxTools.shift_mp r

private lemma fly_integral (r : ℝ) {A : Phase → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ z : Phase, A (fly r z)) = ∫⁻ z : Phase, A z := by
  have hm := fly_mp r
  calc
    _ = ∫⁻ z, A z ∂Measure.map (fly r) volume := by
      rw [lintegral_map hA hm.measurable]
    _ = _ := by rw [hm.map_eq]

private lemma swap_integrals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (A : X → Y → ℝ≥0∞) (hA : Measurable (Function.uncurry A)) :
    (∫⁻ x, ∫⁻ y, A x y ∂ν ∂μ) = ∫⁻ y, ∫⁻ x, A x y ∂μ ∂ν := by
  exact (lintegral_prod (Function.uncurry A) hA.aemeasurable).symm.trans
    (lintegral_prod_symm (Function.uncurry A) hA.aemeasurable)

private noncomputable def elev (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ)
    (q : ℝ × Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (max (f q.1 q.2 - 2 * g q.2.2) 0)

private noncomputable def fee (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ)
    (q : ℝ × Phase) : ℝ≥0∞ :=
  {q : ℝ × Phase | 2 * g q.2.2 ≤ f q.1 q.2}.indicator
    (fun q => ENNReal.ofReal |Q (fun v => f q.1 (q.2.1, v)) q.2.2|) q

private noncomputable def along (A : ℝ × Phase → ℝ≥0∞) (r : ℝ) (z : Phase) :
    ℝ≥0∞ :=
  aboveMirror.indicator (fun y => A (r, y)) (fly r z)

private noncomputable def expense (A : ℝ × Phase → ℝ≥0∞) (u v : ℝ)
    (z : Phase) : ℝ≥0∞ :=
  ∫⁻ r in Icc u v, along A r z

private noncomputable def total (A : ℝ × Phase → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in aboveMirror, A (r, z)

private noncomputable def area (D : ℝ → ℝ≥0∞) (u v : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc u v, D r

private lemma above_meas : MeasurableSet aboveMirror :=
  measurableSet_Ioi.preimage measurable_fst

private lemma elev_meas (w : Win p B C h s t f) (L : ℝ) :
    Measurable (elev (tailGauss B L) f) := by
  have hf := w.meas
  have hg := gaussian_meas B L
  unfold elev
  change Measurable (fun q : ℝ × Phase =>
    ENNReal.ofReal (max (Function.uncurry f q - 2 * tailGauss B L q.2.2) 0))
  fun_prop

private lemma fee_meas (w : Win p B C h s t f) (L : ℝ) :
    Measurable (fee (tailGauss B L) f) := by
  have hg := gaussian_meas B L
  have hq := meas_Q w.meas
  have hs' : MeasurableSet {q : ℝ × Phase | 2 * tailGauss B L q.2.2 ≤ f q.1 q.2} :=
    measurableSet_le (by fun_prop) w.meas
  exact hq.abs.ennreal_ofReal.indicator hs'

private lemma along_meas {A : ℝ × Phase → ℝ≥0∞} (hA : Measurable A) :
    Measurable (Function.uncurry (along A)) := by
  let S := {q : ℝ × Phase | q.2 ∈ aboveMirror}
  have hS : MeasurableSet S := above_meas.preimage measurable_snd
  have he : Function.uncurry (along A) =
      fun q : ℝ × Phase => S.indicator A (q.1, fly q.1 q.2) := by
    funext q
    change aboveMirror.indicator (fun y => A (q.1, y)) (fly q.1 q.2) =
      S.indicator A (q.1, fly q.1 q.2)
    by_cases hq : fly q.1 q.2 ∈ aboveMirror
    · rw [indicator_of_mem hq,
        indicator_of_mem (show (q.1, fly q.1 q.2) ∈ S from hq)]
    · rw [indicator_of_notMem hq,
        indicator_of_notMem (show (q.1, fly q.1 q.2) ∉ S from hq)]
  rw [he]
  exact (hA.indicator hS).comp (show Measurable
    (fun q : ℝ × Phase => (q.1, fly q.1 q.2)) by unfold fly; fun_prop)

private lemma along_slice {A : ℝ × Phase → ℝ≥0∞} (hA : Measurable A) (r : ℝ) :
    Measurable (along A r) :=
  (along_meas hA).comp (measurable_const.prodMk measurable_id)

private lemma total_meas {A : ℝ × Phase → ℝ≥0∞} (hA : Measurable A) :
    Measurable (total A) := by
  have hm : Measurable (Function.uncurry (fun (r : ℝ) (z : Phase) => A (r, z))) :=
    hA
  unfold total
  exact hm.lintegral_prod_right

private lemma expense_meas {A : ℝ × Phase → ℝ≥0∞} (hA : Measurable A) (u v : ℝ) :
    Measurable (expense A u v) := by
  have hm : Measurable (fun q : Phase × ℝ => along A q.2 q.1) :=
    (along_meas hA).comp (measurable_snd.prodMk measurable_fst)
  exact hm.lintegral_prod_right

private lemma along_integral {A : ℝ × Phase → ℝ≥0∞} (hA : Measurable A) (r : ℝ) :
    (∫⁻ z : Phase, along A r z) = total A r := by
  have hm : Measurable (fun z : Phase => A (r, z)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  unfold along total
  rw [fly_integral r (hm.indicator above_meas), lintegral_indicator above_meas]

private lemma expense_integral {A : ℝ × Phase → ℝ≥0∞} (hA : Measurable A) (u v : ℝ) :
    (∫⁻ z : Phase, expense A u v z) = area (total A) u v := by
  unfold expense area
  rw [← swap_integrals (along A) (along_meas hA)]
  exact lintegral_congr fun r => along_integral hA r

private lemma elev_mass (w : Win p B C h s t f) {L r : ℝ} (hL : C ≤ L)
    (hr : r ∈ Icc s t) :
    total (elev (tailGauss B L) f) r ≤ ENNReal.ofReal (C / L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le (w.hC.trans hL)
  let H : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((L + ‖z.2‖ ^ 2) * max (f r z - tailGauss B L z.2) 0)
  have hm : Measurable H := by
    have hf := w.time_meas r
    have hg := gaussian_meas B L
    unfold H
    fun_prop
  calc
    _ ≤ ∫⁻ z in aboveMirror, ENNReal.ofReal L⁻¹ * H z := by
      refine lintegral_mono fun z => ?_
      unfold elev H
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL0.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      apply (le_inv_mul_iff₀ hL0).mpr
      have hg := gaussian_nn B L z.2
      exact mul_le_mul (by nlinarith) (max_le_max (by linarith) le_rfl)
        (le_max_right _ _) (by positivity)
    _ ≤ ENNReal.ofReal L⁻¹ * ENNReal.ofReal C := by
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul_of_nonneg_left (w.tail r hr L hL) (by simp)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL0.le), div_eq_mul_inv, mul_comm]

private lemma fee_bound (w : Win p B C h s t f) {L k : ℝ}
    (hk : IntBound (halfSlab s t) (fun q => imbOn (tailGauss B L) (sl f q)) k) :
    area (total (fee (tailGauss B L) f)) s t ≤ ENNReal.ofReal k := by
  obtain ⟨α, ρ, θ, T, f₀, ht, hf⟩ := w.sol
  obtain ⟨W₀, hW₀⟩ := hf.bounded t ⟨w.hs.trans w.hst, ht⟩
  let W := max 0 W₀
  have hW : 0 ≤ W := le_max_left _ _
  refine le_trans ?_ hk.le
  unfold area total halfSlab
  rw [lintegral_prod _ hk.meas.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hm : Measurable (fun z : Phase => fee (tailGauss B L) f (r, z)) :=
    (w.fee_meas L).comp (measurable_const.prodMk measurable_id)
  rw [above_eq hm]
  have hb : mirrorNorm p (f r) ≤ ENNReal.ofReal W :=
    (hW₀ r ⟨w.hs.trans hr.1, hr.2⟩).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine lintegral_mono_ae ?_
  filter_upwards [slice_bound hb] with x hx
  have hq := abs_Q_le w.hp (w.slice_meas (r, x))
    (w.nn (q := (r, x)) hr) hW hx
  unfold imbOn
  refine lintegral_mono_ae ?_
  filter_upwards [hq] with v hv
  by_cases hbig : 2 * tailGauss B L v ≤ f r (x, v)
  · simp [fee, sl, hbig]
    exact hv
  · simp [fee, sl, hbig]

/-! ### Subdivision by the integral of the source -/

private lemma area_add (D : ℝ → ℝ≥0∞) (hD : Measurable D)
    {u r v : ℝ} (hur : u ≤ r) (hrv : r ≤ v) :
    area D u v = area D u r + area D r v := by
  have he (a b : ℝ) : area D a b = ∫⁻ x, (Ioc a b).indicator D x := by
    unfold area
    rw [lintegral_indicator measurableSet_Ioc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [he, he, he, ← lintegral_add_left (hD.indicator measurableSet_Ioc)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ≤ r
  · have hn : x ∉ Ioc r v := fun h => (not_lt.mpr hx) h.1
    have hi : x ∈ Ioc u v ↔ x ∈ Ioc u r :=
      ⟨fun h => ⟨h.1, hx⟩, fun h => ⟨h.1, hx.trans hrv⟩⟩
    rw [indicator_of_notMem hn, add_zero]
    by_cases hm : x ∈ Ioc u r
    · rw [indicator_of_mem (hi.mpr hm), indicator_of_mem hm]
    · rw [indicator_of_notMem (mt hi.mp hm), indicator_of_notMem hm]
  · have hx' := lt_of_not_ge hx
    have hn : x ∉ Ioc u r := fun h => hx h.2
    have hi : x ∈ Ioc u v ↔ x ∈ Ioc r v :=
      ⟨fun h => ⟨hx', h.2⟩, fun h => ⟨hur.trans_lt hx', h.2⟩⟩
    rw [indicator_of_notMem hn, zero_add]
    by_cases hm : x ∈ Ioc r v
    · rw [indicator_of_mem (hi.mpr hm), indicator_of_mem hm]
    · rw [indicator_of_notMem (mt hi.mp hm), indicator_of_notMem hm]

private lemma area_split {D : ℝ → ℝ≥0∞} (hD : Measurable D)
    {u v M : ℝ} (huv : u ≤ v) (hM : 0 < M)
    (hfin : area D u v ≠ ⊤) (hlarge : ENNReal.ofReal M < area D u v) :
    ∃ r ∈ Icc u v, area D u r = ENNReal.ofReal M := by
  let d := fun r => (D r).toReal
  have htop : ∀ᵐ r ∂volume.restrict (Icc u v), D r < ⊤ :=
    ae_lt_top hD hfin
  have hi : IntegrableOn d (Icc u v) volume := by
    refine ⟨hD.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin)
    refine lintegral_mono fun r => ?_
    unfold d
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hi' : IntervalIntegrable d volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact hi.mono_set Ioc_subset_Icc_self
  let A := fun r => ∫ x in u..r, d x
  have ha : ∀ r ∈ Icc u v, A r = A u + ∫ x in u..r, d x := by
    intro r _
    simp [A]
  have hc := ac_continuousOn huv hi' ha
  have he : ∀ r ∈ Icc u v, area D u r = ENNReal.ofReal (A r) := by
    intro r hr
    have hir := (ac_restrict (le_refl u) hr.2 hr.1 hi' ha).1
    unfold A area
    rw [← setLIntegral_ofReal_eq hr.1 hir
      (fun x _ => show 0 ≤ d x from ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    have hsub : Icc u r ⊆ Icc u v := Icc_subset_Icc_right hr.2
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) htop] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hv : M ≤ A v := by
    by_contra! hlt
    rw [he v ⟨huv, le_rfl⟩] at hlarge
    exact (not_le_of_gt hlarge) (ENNReal.ofReal_le_ofReal hlt.le)
  have hu : A u ≤ M := by simpa [A] using hM.le
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc huv hc ⟨hu, hv⟩
  exact ⟨r, hr, (he r hr).trans (congrArg ENNReal.ofReal hr')⟩

private lemma subdivide {D J : ℝ → ℝ≥0∞} (hD : Measurable D) (hJ : Measurable J)
    {u v M k : ℝ} (huv : u ≤ v) (hM : 0 < M) (hk : 0 ≤ k)
    (hcost : area D u v ≤ ENNReal.ofReal k)
    (hlocal : ∀ a b, u ≤ a → a ≤ b → b ≤ v →
      area D a b ≤ ENNReal.ofReal M → area J a b ≤ ENNReal.ofReal (9 * M ^ 2)) :
    area J u v ≤ ENNReal.ofReal (9 * M ^ 2 + 9 * M * k) := by
  have hsmall : ∀ a b K, u ≤ a → a ≤ b → b ≤ v → 0 ≤ K →
      area D a b ≤ ENNReal.ofReal M →
      area J a b ≤ ENNReal.ofReal (9 * M ^ 2 + 9 * M * K) := by
    intro a b K ha hab hb hK hd
    exact (hlocal a b ha hab hb hd).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
  have hind : ∀ n : ℕ, ∀ a K : ℝ, u ≤ a → a ≤ v → 0 ≤ K →
      area D a v ≤ ENNReal.ofReal K → K ≤ n * M →
      area J a v ≤ ENNReal.ofReal (9 * M ^ 2 + 9 * M * K) := by
    intro n
    induction n with
    | zero =>
      intro a K ha hav hK hd hn
      simp only [Nat.cast_zero, zero_mul] at hn
      exact hsmall a v K ha hav le_rfl hK
        (hd.trans (ENNReal.ofReal_le_ofReal (hn.trans hM.le)))
    | succ n ih =>
      intro a K ha hav hK hd hn
      by_cases hle : area D a v ≤ ENNReal.ofReal M
      · exact hsmall a v K ha hav le_rfl hK hle
      have hgt := lt_of_not_ge hle
      have hMK : M ≤ K :=
        (ENNReal.ofReal_le_ofReal_iff hK).mp (hgt.le.trans hd)
      obtain ⟨r, hr, hr'⟩ := area_split hD hav hM
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hgt
      have hrem : area D r v ≤ ENNReal.ofReal (K - M) := by
        rw [area_add D hD hr.1 hr.2, hr'] at hd
        refine (ENNReal.add_le_add_iff_left
          (show ENNReal.ofReal M ≠ ⊤ from ENNReal.ofReal_ne_top)).mp ?_
        rw [← ENNReal.ofReal_add hM.le (sub_nonneg.mpr hMK),
          show M + (K - M) = K by ring]
        exact hd
      have hn' : K - M ≤ (n : ℝ) * M := by
        rw [Nat.cast_succ] at hn
        linarith
      have hj₁ := hlocal a r ha hr.1 hr.2 hr'.le
      have hj₂ := ih r (K - M) (ha.trans hr.1) hr.2
        (sub_nonneg.mpr hMK) hrem hn'
      rw [area_add J hJ hr.1 hr.2]
      refine (add_le_add hj₁ hj₂).trans ?_
      rw [← ENNReal.ofReal_add (by positivity)
        (by have := sub_nonneg.mpr hMK; positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt (k / M)
  exact hind n u k le_rfl huv hk hcost ((div_lt_iff₀ hM).mp hn).le

/-! ### The two ends of a free path -/

private lemma excursion {u v c : ℝ} {a q : ℝ → ℝ} {H : ℝ → ℝ≥0∞}
    (huv : u ≤ v)
    (hac : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y →
      IntervalIntegrable q volume x y ∧ a y = a x + ∫ r in x..y, q r)
    (hH : ∀ r ∈ Ioo u v, c ≤ a r → ENNReal.ofReal |q r| ≤ H r) :
    ENNReal.ofReal (max (a v - c) 0) ≤ ENNReal.ofReal (max (a u - c) 0) +
      (∫⁻ r in Icc u v, H r) ∧
    ENNReal.ofReal (max (a u - c) 0) ≤ ENNReal.ofReal (max (a v - c) 0) +
      (∫⁻ r in Icc u v, H r) := by
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  have hq := (hac u hu v hv huv).1
  have ha : ∀ r ∈ Icc u v, a r = a u + ∫ x in u..r, q x :=
    fun r hr => (hac u hu r hr hr.1).2
  have hc := ac_continuousOn huv hq ha
  have hdiff : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y →
      (∀ r ∈ Ioo x y, c ≤ a r) →
      ENNReal.ofReal |a y - a x| ≤ ∫⁻ r in Icc u v, H r := by
    intro x hx y hy hxy hpos
    obtain ⟨hi, he⟩ := hac x hx y hy hxy
    have habs : |∫ r in x..y, q r| ≤ ∫ r in x..y, |q r| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := q) hxy)
    rw [show a y - a x = ∫ r in x..y, q r by linarith]
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [← setLIntegral_ofReal_eq hxy hi.abs (fun r _ => abs_nonneg (q r))]
    have hsub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
    refine le_trans ?_ (lintegral_mono_set (f := H) hsub)
    refine lintegral_mono_ae ?_
    have hnx : ∀ᵐ r : ℝ ∂volume, r ≠ x := by simp [ae_iff]
    have hny : ∀ᵐ r : ℝ ∂volume, r ≠ y := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnx,
      ae_restrict_of_ae hny] with r hr hrx hry
    have hr' : r ∈ Ioo x y := ⟨lt_of_le_of_ne hr.1 hrx.symm, lt_of_le_of_ne hr.2 hry⟩
    exact hH r ⟨hx.1.trans_lt hr'.1, hr'.2.trans_le hy.2⟩ (hpos r hr')
  let S := Icc u v ∩ a ⁻¹' Iic c
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx, hxmax⟩ := hSc.exists_isGreatest hs
    obtain ⟨y, hy, hymin⟩ := hSc.exists_isLeast hs
    have h1 := hdiff x hx.1 v hv hx.1.2 (by
      intro r hr
      by_contra! hlt
      have hrS : r ∈ S := ⟨⟨hx.1.1.trans hr.1.le, hr.2.le⟩, hlt.le⟩
      exact (not_le_of_gt hr.1) (hxmax hrS))
    have h2 := hdiff u hu y hy.1 hy.1.1 (by
      intro r hr
      by_contra! hlt
      have hrS : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hy.1.2⟩, hlt.le⟩
      exact (not_le_of_gt hr.2) (hymin hrS))
    have hx' : a x ≤ c := hx.2
    have hy' : a y ≤ c := hy.2
    constructor
    · refine le_trans ?_ (le_add_left h1)
      exact ENNReal.ofReal_le_ofReal
        (max_le (by linarith [le_abs_self (a v - a x)]) (abs_nonneg _))
    · refine le_trans ?_ (le_add_left h2)
      exact ENNReal.ofReal_le_ofReal
        (max_le (by linarith [neg_le_abs (a y - a u)]) (abs_nonneg _))
  · have h1 := hdiff u hu v hv huv (by
      intro r hr
      by_contra! hlt
      exact hs ⟨r, ⟨hr.1.le, hr.2.le⟩, hlt.le⟩)
    constructor
    · refine le_trans ?_ (add_le_add le_rfl h1)
      rw [← ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact max_le (by linarith [le_max_left (a u - c) 0, le_abs_self (a v - a u)])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))
    · refine le_trans ?_ (add_le_add le_rfl h1)
      rw [← ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact max_le (by linarith [le_max_left (a v - c) 0, neg_le_abs (a v - a u)])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))

private def Travels (E U : ℝ × Phase → ℝ≥0∞) (s t : ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v →
    (0 < (fly u z).1 → 0 ≤ (fly v z).1 →
      E (v, fly v z) ≤ along E u z + expense U u v z) ∧
    (0 ≤ (fly u z).1 → 0 < (fly v z).1 →
      E (u, fly u z) ≤ along E v z + expense U u v z)

private lemma travels (w : Win p B C h s t f) (L : ℝ) :
    Travels (elev (tailGauss B L) f) (fee (tailGauss B L) f) s t := by
  obtain ⟨α, ρ, θ, T, f₀, ht, hf⟩ := w.sol
  filter_upwards [hf.mild] with z hz
  intro u hu v hv huv
  let a := fun r => f r (fly r z)
  let q := fun r => Q (fun y => f r ((fly r z).1, y)) z.2
  let c := 2 * tailGauss B L z.2
  have hsub : Icc u v ⊆ Icc 0 T :=
    Icc_subset_Icc (w.hs.trans hu.1) (hv.2.trans ht)
  have hpair (hu0 : 0 ≤ (fly u z).1) (hv0 : 0 ≤ (fly v z).1)
      (hne : 0 < (fly u z).1 ∨ 0 < (fly v z).1) :
      ENNReal.ofReal (max (a v - c) 0) ≤ ENNReal.ofReal (max (a u - c) 0) +
        expense (fee (tailGauss B L) f) u v z ∧
      ENNReal.ofReal (max (a u - c) 0) ≤ ENNReal.ofReal (max (a v - c) 0) +
        expense (fee (tailGauss B L) f) u v z := by
    have hi : ∀ r ∈ Ioo u v, 0 < (fly r z).1 := by
      intro r hr
      simp only [fly] at hu0 hv0 hne ⊢
      rcases lt_trichotomy (z.2 0) 0 with hn | he | hp
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hr.2) hn]
      · rw [he] at hne ⊢
        simpa using hne
      · nlinarith [mul_pos (sub_pos.mpr hr.1) hp]
    have hn : ∀ r ∈ Icc u v, 0 ≤ (fly r z).1 := by
      intro r hr
      rcases hr.1.eq_or_lt with he | h1
      · exact he ▸ hu0
      rcases hr.2.eq_or_lt with he | h2
      · exact he.symm ▸ hv0
      exact (hi r ⟨h1, h2⟩).le
    refine excursion (q := q) huv ?_ ?_
    · intro x hx y hy hxy
      exact hz x (hsub hx) y (hsub hy) hxy
        (fun r hr => hi r ⟨hx.1.trans_lt hr.1, hr.2.trans_le hy.2⟩)
        (hn x hx) (hn y hy)
    · intro r hr hbig
      unfold along
      rw [indicator_of_mem (show fly r z ∈ aboveMirror from hi r hr)]
      unfold fee
      rw [indicator_of_mem (show (r, fly r z) ∈
        {q : ℝ × Phase | 2 * tailGauss B L q.2.2 ≤ f q.1 q.2} from hbig)]
      exact le_rfl
  constructor
  · intro hu0 hv0
    unfold along
    rw [indicator_of_mem (show fly u z ∈ aboveMirror from hu0)]
    exact (hpair hu0.le hv0 (Or.inl hu0)).1
  · intro hu0 hv0
    unfold along
    rw [indicator_of_mem (show fly v z ∈ aboveMirror from hv0)]
    exact (hpair hu0 hv0.le (Or.inr hv0)).2

/-- The Jacobian of a straight path in one dimension. -/
private lemma speed_integral (F : ℝ → ℝ≥0∞) (x d : ℝ) :
    (∫⁻ r : ℝ, ENNReal.ofReal |d| * F (x + r * d)) ≤ ∫⁻ y : ℝ, F y := by
  by_cases hd : d = 0
  · simp [hd]
  let φ := fun r : ℝ => x + r * d
  have hφ : ∀ r ∈ (univ : Set ℝ), HasDerivWithinAt φ d univ r := by
    intro r _
    have he : HasDerivAt φ d r := by
      simpa [φ] using ((hasDerivAt_id' r).mul_const d).const_add x
    exact he.hasDerivWithinAt
  have hinj : InjOn φ univ := by
    intro r _ r' _ he
    exact mul_right_cancel₀ hd (add_left_cancel he)
  have hu : MeasurableSet (univ : Set ℝ) := by simp
  have he := lintegral_image_eq_lintegral_abs_deriv_mul hu hφ hinj F
  rw [Measure.restrict_univ] at he
  change (∫⁻ r : ℝ, ENNReal.ofReal |d| * F (φ r)) ≤ _
  rw [← he]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-! ### Incoming paths -/

private lemma incoming {E U : ℝ × Phase → ℝ≥0∞} (hE : Measurable E)
    (hU : Measurable U) (hpath : Travels E U s t) :
    (∫⁻ r in Icc s t, ∫⁻ v in {v : Vec3 | v 0 < 0},
      ENNReal.ofReal |v 0| * E (r, (0, v))) ≤ total E s + area (total U) s t := by
  let τ := fun z : Phase => -z.1 / z.2 0
  let S := {z : Phase | z.2 0 < 0 ∧ τ z ∈ Ioc s t}
  let H := S.indicator (fun z : Phase => E (τ z, (0, z.2)))
  have hτ : Measurable τ := by unfold τ; fun_prop
  have hS : MeasurableSet S := by
    have hn : MeasurableSet {z : Phase | z.2 0 < 0} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hi : MeasurableSet (τ ⁻¹' Ioc s t) :=
      measurableSet_Ioc.preimage hτ
    exact hn.inter hi
  have hH : Measurable H :=
    (hE.comp (show Measurable (fun z : Phase => (τ z, ((0, z.2) : Phase))) by
      fun_prop)).indicator hS
  have hdom : ∀ᵐ z : Phase ∂volume, H z ≤ along E s z + expense U s t z := by
    filter_upwards [hpath] with z hz
    by_cases h : z ∈ S
    · have hv : z.2 0 < 0 := h.1
      have hr : τ z ∈ Ioc s t := h.2
      have he : z.1 + τ z * z.2 0 = 0 := by
        unfold τ
        rw [div_mul_cancel₀ _ hv.ne]
        ring
      have hs0 : 0 < (fly s z).1 := by
        simp only [fly]
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hr.1) hv]
      have hf : fly (τ z) z = (0, z.2) := Prod.ext he rfl
      have h1 := (hz s ⟨le_rfl, hr.1.le.trans hr.2⟩
        (τ z) ⟨hr.1.le, hr.2⟩ hr.1.le).1 hs0 (by rw [hf])
      rw [hf] at h1
      unfold H
      rw [indicator_of_mem h]
      exact h1.trans (add_le_add le_rfl
        (lintegral_mono_set (Icc_subset_Icc_right hr.2)))
    · simp [H, h]
  have hbound : (∫⁻ z : Phase, H z) ≤ total E s + area (total U) s t := by
    refine (lintegral_mono_ae hdom).trans ?_
    rw [lintegral_add_left (along_slice hE s), along_integral hE,
      expense_integral hU]
  refine le_trans ?_ hbound
  have hm : Measurable (Function.uncurry
      (fun (r : ℝ) (v : Vec3) => ENNReal.ofReal |v 0| * E (r, (0, v)))) := by
    simp only [Function.uncurry]
    fun_prop
  rw [swap_integrals _ hm]
  change _ ≤ ∫⁻ z, H z ∂((volume : Measure ℝ).prod volume)
  rw [lintegral_prod_symm _ hH.aemeasurable]
  calc
    _ ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, ∫⁻ x : ℝ, H (x, v) := by
      refine lintegral_mono_ae ?_
      have hneg : MeasurableSet {v : Vec3 | v 0 < 0} :=
        measurableSet_lt (by fun_prop) measurable_const
      filter_upwards [ae_restrict_mem hneg] with v hv
      have hv' : v 0 < 0 := hv
      let F := fun r : ℝ =>
        ENNReal.ofReal |-(v 0)| * H (0 + r * -(v 0), v)
      have hres : (∫⁻ r in Icc s t, F r) ≤ ∫⁻ r : ℝ, F r :=
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      refine le_trans ?_ (hres.trans
        (speed_integral (fun x => H (x, v)) 0 (-(v 0))))
      refine lintegral_mono_ae ?_
      have hn : ∀ᵐ r : ℝ ∂volume, r ≠ s := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hn]
        with r hr hrs
      have he : τ (0 + r * -(v 0), v) = r := by
        simp only [τ, zero_add, mul_neg, neg_neg]
        exact mul_div_cancel_right₀ _ hv'.ne
      have hr' : τ (0 + r * -(v 0), v) ∈ Ioc s t := by
        rw [he]
        exact ⟨lt_of_le_of_ne hr.1 hrs.symm, hr.2⟩
      have hz : (0 + r * -(v 0), v) ∈ S := ⟨hv', hr'⟩
      unfold F H
      rw [indicator_of_mem hz, he, abs_neg]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

private lemma hit_estimate (w : Win p B C h s t f) {L k : ℝ} (hL : C ≤ L)
    (hk : 0 ≤ k)
    (hc : area (total (fee (tailGauss B L) f)) s t ≤ ENNReal.ofReal k) :
    (∫⁻ r in Icc s t, ENNReal.ofReal (hitFlux (fun v => f r (0, v)))) ≤
      ENNReal.ofReal (C + gamma B L * (t - s) + k) := by
  let g := tailGauss B L
  let E := elev g f
  let J := fun r => ∫⁻ v in {v : Vec3 | v 0 < 0},
    ENNReal.ofReal |v 0| * E (r, (0, v))
  have hE : Measurable E := w.elev_meas L
  have hG : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v * (2 * g v))) := by
    have hg : Measurable g := gaussian_meas B L
    simp only [ang, angR]
    fun_prop
  have hC0 : 0 ≤ C := zero_le_one.trans w.hC
  have hmass := w.elev_mass hL (show s ∈ Icc s t from ⟨le_rfl, w.hst⟩)
  have hJ : (∫⁻ r in Icc s t, J r) ≤ ENNReal.ofReal C + ENNReal.ofReal k :=
    (incoming hE (w.fee_meas L) (w.travels L)).trans
      (add_le_add (hmass.trans (ENNReal.ofReal_le_ofReal
        (div_le_self hC0 (w.hC.trans hL)))) hc)
  have hpoint : ∀ r ∈ Icc s t,
      ENNReal.ofReal (hitFlux (fun v => f r (0, v))) ≤ gM g + J r := by
    intro r hr
    let V := {v : Vec3 | v 0 < 0}
    let F := fun v : Vec3 => |v 0| * f r (0, v)
    change ENNReal.ofReal (∫ v in V, F v) ≤ _
    by_cases hi : IntegrableOn F V volume
    · have hn : ∀ᵐ v ∂volume.restrict V, 0 ≤ F v :=
        Eventually.of_forall fun v =>
          mul_nonneg (abs_nonneg _) (w.nn (q := (r, 0)) hr v)
      rw [ofReal_integral_eq_lintegral_ofReal hi hn]
      calc
        _ ≤ ∫⁻ v in V, (ENNReal.ofReal (ang v * (2 * g v)) +
            ENNReal.ofReal |v 0| * E (r, (0, v))) := by
          refine lintegral_mono fun v => ?_
          have hv : |v 0| ≤ ang v := by
            refine le_trans ?_ (norm_le_ang v)
            nlinarith [norm_sq_vec3 v, sq_nonneg (v 1), sq_nonneg (v 2),
              sq_abs (v 0), norm_nonneg v]
          have hg : 0 ≤ g v := gaussian_nn B L v
          have hp := le_add_pos (g := g) (h := fun y => f r (0, y)) v
          change ENNReal.ofReal (|v 0| * f r (0, v)) ≤
            ENNReal.ofReal (ang v * (2 * g v)) + ENNReal.ofReal |v 0| *
              ENNReal.ofReal (pos g (fun y => f r (0, y)) v)
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          refine le_trans ?_ ENNReal.ofReal_add_le
          apply ENNReal.ofReal_le_ofReal
          have h₁ := mul_le_mul_of_nonneg_left hp (abs_nonneg (v 0))
          have h₂ := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2 * g v by positivity)
          linarith
        _ ≤ _ := by
          rw [lintegral_add_left hG]
          exact add_le_add (lintegral_mono' Measure.restrict_le_self
            (fun _ => le_rfl)) le_rfl
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  calc
    _ ≤ ∫⁻ r in Icc s t, (gM g + J r) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hpoint r hr
    _ ≤ gM g * ENNReal.ofReal (t - s) + (ENNReal.ofReal C + ENNReal.ofReal k) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc]
      exact add_le_add le_rfl hJ
    _ = _ := by
      have hg : ENNReal.ofReal (gamma B L) = gM g :=
        ENNReal.ofReal_toReal (w.gfin L)
      have hg0 := gamma_nn B L
      have hd := sub_nonneg.mpr w.hst
      rw [← hg, ← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_add hC0 hk,
        ← ENNReal.ofReal_add (mul_nonneg hg0 hd) (add_nonneg hC0 hk)]
      congr 1
      ring

/-! ### Meetings of two free paths -/

private lemma meetings {P : Phase → ℝ≥0∞} (hP : Measurable P) :
    (∫⁻ r : ℝ, ∫⁻ z : Phase, ∫⁻ w : Vec3,
      ENNReal.ofReal |w 0 - z.2 0| *
        (P z * P (z.1 + r * (z.2 0 - w 0), w))) ≤
      (∫⁻ z : Phase, P z) * ∫⁻ z : Phase, P z := by
  let G := fun (r : ℝ) (z : Phase) (w : Vec3) =>
    ENNReal.ofReal |w 0 - z.2 0| * (P z * P (z.1 + r * (z.2 0 - w 0), w))
  have hm : Measurable (fun q : (ℝ × Phase) × Vec3 => G q.1.1 q.1.2 q.2) := by
    unfold G
    fun_prop
  have hm' : Measurable (Function.uncurry (fun r z => ∫⁻ w : Vec3, G r z w)) :=
    hm.lintegral_prod_right
  change (∫⁻ r : ℝ, ∫⁻ z : Phase, ∫⁻ w : Vec3, G r z w) ≤ _
  rw [swap_integrals _ hm', ← lintegral_mul_const _ hP]
  refine lintegral_mono fun z => ?_
  have hmz : Measurable (Function.uncurry (fun r w => G r z w)) := by
    simp only [Function.uncurry, G]
    fun_prop
  rw [swap_integrals _ hmz]
  have he : (∫⁻ y : Phase, P y) = ∫⁻ w : Vec3, ∫⁻ x : ℝ, P (x, w) :=
    lintegral_prod_symm _ hP.aemeasurable
  have hswap : Measurable (Function.uncurry
      (fun (w : Vec3) (x : ℝ) => P (x, w))) :=
    hP.comp (measurable_snd.prodMk measurable_fst)
  have hslice : Measurable (fun w : Vec3 => ∫⁻ x : ℝ, P (x, w)) :=
    hswap.lintegral_prod_right
  rw [he, ← lintegral_const_mul _ hslice]
  refine lintegral_mono fun w => ?_
  have h1 := speed_integral (fun x => P (x, w)) z.1 (z.2 0 - w 0)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ P z by simp)
  have h3 : Measurable (fun r : ℝ =>
      ENNReal.ofReal |z.2 0 - w 0| * P (z.1 + r * (z.2 0 - w 0), w)) := by
    fun_prop
  rw [← lintegral_const_mul _ h3] at h2
  refine le_trans ?_ h2
  refine lintegral_mono fun r => ?_
  unfold G
  rw [abs_sub_comm (w 0) (z.2 0), mul_left_comm]

private lemma meeting_bound {g : Vec3 → ℝ} {P : Phase → ℝ≥0∞}
    {u v : ℝ} (hP : Measurable P)
    (hpath : ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc u v, 0 < (fly r z).1 →
      elev g f (r, fly r z) ≤ P z) :
    area (fun r => ∫⁻ x in Ioi (0 : ℝ), coll1 (pos g (sl f (r, x)))) u v ≤
      (∫⁻ z : Phase, P z) * ∫⁻ z : Phase, P z := by
  refine le_trans ?_ (meetings hP)
  let G := fun (r : ℝ) (z : Phase) => ∫⁻ w : Vec3,
    ENNReal.ofReal |w 0 - z.2 0| * (P z * P (z.1 + r * (z.2 0 - w 0), w))
  refine le_trans ?_ (show (∫⁻ r in Icc u v, ∫⁻ z : Phase, G r z) ≤
    (∫⁻ r : ℝ, ∫⁻ z : Phase, G r z) from
      lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hG : Measurable (G r) := by
    have hm : Measurable (fun q : Phase × Vec3 =>
        ENNReal.ofReal |q.2 0 - q.1.2 0| *
        (P q.1 * P (q.1.1 + r * (q.1.2 0 - q.2 0), q.2))) := by
      fun_prop
    exact hm.lintegral_prod_right
  have hae : ∀ᵐ z : Phase ∂volume, 0 < z.1 →
      elev g f (r, z) ≤ P (fly (-r) z) := by
    filter_upwards [(fly_mp (-r)).quasiMeasurePreserving.ae hpath] with z hz
    have he : fly r (fly (-r) z) = z := by
      ext <;> simp [fly] <;> ring
    simpa only [he] using hz r hr
  have hax : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : Vec3 ∂volume, 0 < x →
      elev g f (r, (x, y)) ≤ P (fly (-r) (x, y)) :=
    Measure.ae_ae_of_ae_prod hae
  have he : (∫⁻ z : Phase, G r z) = ∫⁻ x : ℝ, ∫⁻ y : Vec3, G r (fly (-r) (x, y)) :=
    (fly_integral (-r) hG).symm.trans
      (lintegral_prod _ (hG.comp (fly_mp (-r)).measurable).aemeasurable)
  rw [he]
  refine le_trans ?_ (show
    (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y : Vec3, G r (fly (-r) (x, y))) ≤
      (∫⁻ x : ℝ, ∫⁻ y : Vec3, G r (fly (-r) (x, y))) from
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hax, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  unfold coll1
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  unfold G
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with w hw
  have hpos : 0 ≤ pos g (sl f (r, x)) y := pos_nonneg _
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hpos]
  have he' : ((fly (-r) (x, y)).1 + r * ((fly (-r) (x, y)).2 0 - w 0), w) =
      fly (-r) (x, w) := by
    apply Prod.ext
    · simp only [fly]
      ring
    · rfl
  rw [he']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul' (hy hx0) (hw hx0)) (by simp)

private lemma local_meetings {g : Vec3 → ℝ} {U : ℝ × Phase → ℝ≥0∞}
    {u v M : ℝ} (hE : Measurable (elev g f)) (hU : Measurable U)
    (hpath : Travels (elev g f) U s t)
    (hmass : ∀ r ∈ Icc s t, total (elev g f) r ≤ ENNReal.ofReal M)
    (hM : 0 < M) (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hc : area (total U) u v ≤ ENNReal.ofReal M) :
    area (fun r => ∫⁻ x in Ioi (0 : ℝ), coll1 (pos g (sl f (r, x)))) u v ≤
      ENNReal.ofReal (9 * M ^ 2) := by
  let E := elev g f
  let P := fun z => along E u z + along E v z + expense U u v z
  have hP : Measurable P :=
    ((along_slice hE u).add (along_slice hE v)).add (expense_meas hU u v)
  have hu : u ∈ Icc s t := ⟨hsu, huv.trans hvt⟩
  have hv : v ∈ Icc s t := ⟨hsu.trans huv, hvt⟩
  have hPint : (∫⁻ z : Phase, P z) ≤ ENNReal.ofReal (3 * M) := by
    have hsum : Measurable (fun z : Phase =>
        along (elev g f) u z + along (elev g f) v z) :=
      (along_slice hE u).add (along_slice hE v)
    unfold P E
    rw [lintegral_add_left hsum,
      lintegral_add_left (along_slice hE u), along_integral hE,
      along_integral hE, expense_integral hU]
    refine (add_le_add (add_le_add (hmass u hu) (hmass v hv)) hc).trans ?_
    rw [← ENNReal.ofReal_add hM.le hM.le,
      ← ENNReal.ofReal_add (by positivity) hM.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdom : ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc u v, 0 < (fly r z).1 →
      E (r, fly r z) ≤ P z := by
    filter_upwards [hpath] with z hz
    intro r hr hr0
    have hr' : r ∈ Icc s t := ⟨hsu.trans hr.1, hr.2.trans hvt⟩
    rcases le_total (z.2 0) 0 with hn | hp
    · have hu0 : 0 < (fly u z).1 := by
        simp only [fly] at hr0 ⊢
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1) hn]
      have h1 := (hz u hu r hr' hr.1).1 hu0 hr0.le
      exact h1.trans (add_le_add (le_add_right le_rfl)
        (lintegral_mono_set (Icc_subset_Icc_right hr.2)))
    · have hv0 : 0 < (fly v z).1 := by
        simp only [fly] at hr0 ⊢
        nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) hp]
      have h1 := (hz r hr' v hv hr.2).2 hr0.le hv0
      exact h1.trans (add_le_add (le_add_left le_rfl)
        (lintegral_mono_set (Icc_subset_Icc_left hr.1)))
  refine (meeting_bound hP hdom).trans ((mul_le_mul' hPint hPint).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

/-- Incoming characteristics and the interaction of the part above twice the Gaussian. -/
private lemma transport (w : Win p B C h s t f) {L k : ℝ} (hL : C ≤ L)
    (hk : IntBound (halfSlab s t) (fun q => imbOn (tailGauss B L) (sl f q)) k) :
    (∫⁻ r in Icc s t, ENNReal.ofReal (hitFlux (fun v => f r (0, v)))) ≤
      ENNReal.ofReal (C + gamma B L * (t - s) + k) ∧
    IntBound (halfSlab s t)
      (fun q => coll1 (pos (tailGauss B L) (sl f q)))
      (C / L * (10 * (C + k))) := by
  let g := tailGauss B L
  let E := elev g f
  let U := fee g f
  let D := total U
  let J := fun r => ∫⁻ x in Ioi (0 : ℝ), coll1 (pos g (sl f (r, x)))
  let M := C / L
  have hc : 0 < C := zero_lt_one.trans_le w.hC
  have hl : 0 < L := hc.trans_le hL
  have hM : 0 < M := div_pos hc hl
  have hMC : M ≤ C := div_le_self hc.le (w.hC.trans hL)
  have hE : Measurable E := w.elev_meas L
  have hU : Measurable U := w.fee_meas L
  have hD : Measurable D := total_meas hU
  have hm := meas_coll1 (meas_pos (gaussian_meas B L) w.slices)
  have hJ : Measurable J := hm.lintegral_prod_right
  have hd : area D s t ≤ ENNReal.ofReal k := w.fee_bound hk
  have hmass : ∀ r ∈ Icc s t, total E r ≤ ENNReal.ofReal M :=
    fun r hr => w.elev_mass hL hr
  have hpath : Travels E U s t := w.travels L
  refine ⟨w.hit_estimate hL hk.nn hd, hm, mul_nonneg hM.le
    (mul_nonneg (by norm_num) (add_nonneg hc.le hk.nn)), ?_⟩
  unfold halfSlab
  rw [lintegral_prod _ hm.aemeasurable]
  have hlocal : ∀ a b, s ≤ a → a ≤ b → b ≤ t →
      area D a b ≤ ENNReal.ofReal M → area J a b ≤ ENNReal.ofReal (9 * M ^ 2) :=
    fun a b ha hab hb hcost =>
      local_meetings hE hU hpath hmass hM ha hab hb hcost
  have hj := subdivide hD hJ w.hst hM hk.nn hd hlocal
  refine hj.trans (ENNReal.ofReal_le_ofReal ?_)
  change 9 * M ^ 2 + 9 * M * k ≤ M * (10 * (C + k))
  nlinarith [mul_le_mul_of_nonneg_left hMC hM.le, mul_nonneg hM.le hk.nn,
    mul_nonneg hM.le hc.le]

private lemma full_A (w : Win p B C h s t f) {k j : ℝ}
    (hk : IntBound (halfSlab s t) (fun q => imbOn (tailGauss B C) (sl f q)) k)
    (hj : IntBound (halfSlab s t) (fun q => coll1 (pos (tailGauss B C) (sl f q))) j) :
    IntBound (halfSlab s t) (fun q => collN (pos (tailGauss B C) (sl f q)))
      (2 * k + 2 * j + 16 * (C * (t - s) * gamma B C)) := by
  have h₂ : (0 : ℝ) ≤ 2 := by norm_num
  have hb := ((hk.scale h₂).add (hj.scale h₂)).add
    ((w.mixed (le_refl C)).scale (show (0 : ℝ) ≤ 16 by norm_num))
  refine ⟨meas_collN (meas_pos (gaussian_meas B C) w.slices), hb.nn, hb.dom ?_⟩
  filter_upwards [half_ae s t] with q hq
  have he := collN_pos_le (gaussian_meas B C) (w.slice_meas q)
    (gaussian_nn B C) (w.nn hq) (gaussian_cons B C)
  have he₂ : ENNReal.ofReal 2 = 2 := by norm_num
  have he₁₆ : ENNReal.ofReal 16 = 16 := by norm_num
  simpa only [he₂, he₁₆] using he

end Win

/-! ### Absorption of the source -/

private noncomputable def srcConst (B C h : ℝ) : ℝ :=
  2 * C + 2 * C * gamma B C + 88 * h

private lemma srcConst_nn {B C h : ℝ} (hC : 1 ≤ C) (hh : 0 ≤ h) :
    0 ≤ srcConst B C h := by
  have hc : 0 ≤ C := by linarith
  have hg := gamma_nn B C
  unfold srcConst
  positivity

private lemma absorb {C G d h k : ℝ} (hc : 0 ≤ C) (hg : 0 ≤ G)
    (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hu : k ≤ (1 / 22) / 2 *
      (2 * k + 2 * (10 * (C + k)) + 16 * (C * d * G) + 8 * (C * d * G)) +
      2 / (1 / 22) * h) :
    k ≤ (2 * C + 2 * C * G + 88 * h) * (1 + d) := by
  linarith only [hu, hc, mul_nonneg hc hd, mul_nonneg hc hg,
    mul_nonneg (mul_nonneg hc hg) hd, mul_nonneg hh hd]

namespace Win

variable {p B C h s t : ℝ} {f : ℝ → Phase → ℝ}

private lemma closed (w : Win p B C h s t f) :
    IntBound (halfSlab s t) (fun q => imbOn (tailGauss B C) (sl f q))
      (srcConst B C h * (1 + (t - s))) := by
  obtain ⟨k, hk, he⟩ := w.source_finite
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one w.hC
  have hj := (w.transport (le_refl C) hk).2
  rw [div_self hc.ne', one_mul] at hj
  have hA := w.full_A hk hj
  have hu := w.source_estimate hA (show (0 : ℝ) < 1 / 22 by norm_num)
  have hle := hu.le
  rw [he] at hle
  have hr := (ENNReal.ofReal_le_ofReal_iff hu.nn).mp hle
  exact hk.enlarge (absorb hc.le (gamma_nn B C) (sub_nonneg.mpr w.hst) w.hh hr)

private lemma hits (w : Win p B C h s t f) :
    (∫⁻ r in Icc s t, ENNReal.ofReal (hitFlux (fun v => f r (0, v)))) ≤
      ENNReal.ofReal ((C + gamma B C + srcConst B C h) * (1 + (t - s))) := by
  refine (w.transport (le_refl C) w.closed).1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hc : 0 ≤ C := le_trans zero_le_one w.hC
  have hd := sub_nonneg.mpr w.hst
  linarith only [gamma_nn B C, mul_nonneg hc hd]

end Win

/-! ### Directional collisions and exchange of velocities -/

private noncomputable def gaussianError (B C ℓ L : ℝ) : ℝ :=
  4 * C * gamma B L + 4 * gamma B L ^ 2 * ℓ

private lemma gaussianError_nn {B C ℓ L : ℝ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) :
    0 ≤ gaussianError B C ℓ L := by
  have hc : 0 ≤ C := by linarith
  have hl : 0 ≤ ℓ := by linarith
  have hg := gamma_nn B L
  unfold gaussianError
  positivity

namespace Win

variable {p B C h s t : ℝ} {f : ℝ → Phase → ℝ}

private lemma directional (w : Win p B C h s t f) {ℓ a b L : ℝ}
    (hℓ : 1 ≤ ℓ) (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) (hL : C ≤ L) :
    IntBound (band ℓ s t a b) (fun q => coll1 (sl f q))
      (C / L * (10 * (C + srcConst B C h * (1 + (t - s)))) +
        gaussianError B C ℓ L * (t - s)) := by
  have hμ := band_le ℓ s t a b
  have hj := (w.transport hL (w.source_mono hL w.closed)).2.submeasure hμ
  have hm := ((w.mixed hL).submeasure hμ).scale (show (0 : ℝ) ≤ 4 by norm_num)
  have hg : 0 ≤ 2 * gamma B L ^ 2 := by positivity
  have hg' := (band_one hℓ w.hst hab).scale hg
  have hu := (hj.add hm).add hg'
  have he : C / L * (10 * (C + srcConst B C h * (1 + (t - s)))) +
        gaussianError B C ℓ L * (t - s) =
      C / L * (10 * (C + srcConst B C h * (1 + (t - s)))) +
        4 * (C * (t - s) * gamma B L) + 2 * gamma B L ^ 2 * (2 * ℓ * (t - s)) := by
    unfold gaussianError
    ring
  rw [he]
  refine ⟨meas_coll1 w.slices, hu.nn, hu.dom ?_⟩
  filter_upwards [ae_mono hμ (half_ae s t)] with q hq
  have h₁ := coll1_le (gaussian_meas B L) (w.slice_meas q)
    (gaussian_nn B L) (w.nn hq)
  have h₄ : ENNReal.ofReal 4 = 4 := by norm_num
  have h₂ : ENNReal.ofReal 2 = 2 := by norm_num
  have hγ : ENNReal.ofReal (gamma B L) = gM (tailGauss B L) :=
    ENNReal.ofReal_toReal (w.gfin L)
  simpa only [h₄, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), h₂,
    ENNReal.ofReal_pow (gamma_nn B L), hγ, mul_one] using h₁

private lemma ratio_bound (w : Win p B C h s t f) {ℓ a b L A : ℝ}
    (hℓ : 1 ≤ ℓ) (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) (hL : C ≤ L)
    (hA : 2 ≤ A) :
    stripColl ℓ 0 f s t a b ≤
      ENNReal.ofReal (2 * A *
        (C / L * (10 * (C + srcConst B C h * (1 + (t - s)))) +
          gaussianError B C ℓ L * (t - s)) + 16 / Real.log A * h) := by
  have ha : 0 < A := by linarith
  have hl : 0 < Real.log A := Real.log_pos (by linarith)
  have h₁ := (w.directional hℓ hab hL).scale (show 0 ≤ 2 * A by positivity)
  have h₂ := (w.diss.submeasure (band_le ℓ s t a b)).scale
    (show 0 ≤ 16 / Real.log A by positivity)
  rw [band_coll w.slices hab]
  refine (h₁.add h₂).dom ?_
  filter_upwards [ae_mono (band_le ℓ s t a b) (half_ae s t)] with q hq
  exact collN_le_ratio (w.slice_meas q) (w.nn hq) hA

end Win

/-! ### The bound for the imbalance -/

private lemma optimize_real {R d D S : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hu : ∀ lam > 0, S ≤ lam / 2 * (R * d) + 2 / lam * D) :
    S ≤ (R + 1) * Real.sqrt (d * D) := by
  have hr : 0 < R := by linarith
  rcases eq_or_lt_of_le hD with h0 | hpos
  · subst D
    simp only [mul_zero, Real.sqrt_zero]
    by_contra! hs
    have he := hu (S / (R * d)) (by positivity)
    rw [mul_zero, add_zero] at he
    have hx : S / (R * d) / 2 * (R * d) = S / 2 := by
      field_simp
    rw [hx] at he
    linarith
  · let y := Real.sqrt (d * D)
    have hy : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hy2 : y ^ 2 = d * D := Real.sq_sqrt (by positivity)
    have he := hu (2 * y / d) (by positivity)
    have h₁ : 2 * y / d / 2 * (R * d) = R * y := by
      field_simp
    have h₂ : 2 / (2 * y / d) * D = y := by
      field_simp
      nlinarith [hy2]
    rw [h₁, h₂] at he
    change S ≤ (R + 1) * y
    linarith

private lemma optimize_ennreal {R d : ℝ} {D S : ℝ≥0∞} (hR : 1 ≤ R) (hd : 0 < d)
    (hD : D ≠ ⊤)
    (hu : ∀ lam > (0 : ℝ), S ≤ ENNReal.ofReal (lam / 2 * (R * d) + 2 / lam * D.toReal)) :
    S ≤ ENNReal.ofReal (R + 1) * (ENNReal.ofReal d * D) ^ (1 / 2 : ℝ) := by
  have hs : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu 1 zero_lt_one)
  have hr : 0 < R := by linarith
  have hreal : ∀ lam > (0 : ℝ), S.toReal ≤ lam / 2 * (R * d) + 2 / lam * D.toReal := by
    intro lam hlam
    have hn : 0 ≤ lam / 2 * (R * d) + 2 / lam * D.toReal := by positivity
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu lam hlam)
    rwa [ENNReal.toReal_ofReal hn] at he
  have hv := optimize_real hR hd ENNReal.toReal_nonneg ENNReal.toReal_nonneg hreal
  have he := ENNReal.ofReal_le_ofReal hv
  rw [ENNReal.ofReal_toReal hs, ENNReal.ofReal_mul (show 0 ≤ R + 1 by linarith),
    Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (show 0 ≤ d * D.toReal by positivity) (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    ENNReal.ofReal_mul hd.le, ENNReal.ofReal_toReal hD] at he
  exact he

private lemma Win.imbalance {p B C h s t ℓ a b R : ℝ} {f : ℝ → Phase → ℝ}
    (w : Win p B C h s t f) (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) (hR : 1 ≤ R)
    (hn : stripColl ℓ 0 f s t a b ≤ ENNReal.ofReal (R * (1 + (t - s)))) :
    stripImbalance ℓ 0 f s t a b ≤
      ENNReal.ofReal (R + 1) * (ENNReal.ofReal (1 + (t - s)) * wallProd f s t) ^ (1 / 2 : ℝ) := by
  have hd : 0 < 1 + (t - s) := by linarith [w.hst]
  have hr : 0 < R := by linarith
  have hD : wallProd f s t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top w.prod
  have hμ := band_le ℓ s t a b
  rw [band_coll w.slices hab] at hn
  have hN : IntBound (band ℓ s t a b) (fun q => collN (sl f q)) (R * (1 + (t - s))) :=
    ⟨meas_collN w.slices, by positivity, hn⟩
  have hE : IntBound (halfSlab s t) (fun q => entProd (sl f q)) (wallProd f s t).toReal := by
    refine ⟨meas_entProd w.slices, ENNReal.toReal_nonneg, ?_⟩
    rw [w.diss_eq, ENNReal.ofReal_toReal hD]
  apply optimize_ennreal hR hd hD
  intro lam hlam
  rw [band_imb w.slices hab]
  have hb := (hN.scale (show 0 ≤ lam / 2 by positivity)).add
    ((hE.submeasure hμ).scale (show 0 ≤ 2 / lam by positivity))
  refine hb.dom ?_
  filter_upwards [ae_mono hμ (half_ae s t)] with q hq
  exact imb_le (w.slice_meas q) (w.nn hq) hlam

/-! ### Uniform constants -/

private noncomputable def collConst (B C h ℓ : ℝ) : ℝ :=
  4 * (10 * (C + srcConst B C h) + gaussianError B C ℓ C) +
    16 / Real.log 2 * h

private lemma Win.collisions {p B C h s t ℓ a b : ℝ} {f : ℝ → Phase → ℝ}
    (w : Win p B C h s t f) (hℓ : 1 ≤ ℓ)
    (hab : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    stripColl ℓ 0 f s t a b ≤ ENNReal.ofReal (collConst B C h ℓ * (1 + (t - s))) := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one w.hC
  have he := w.ratio_bound hℓ hab (le_refl C) (le_refl (2 : ℝ))
  rw [div_self hc.ne', one_mul] at he
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd := sub_nonneg.mpr w.hst
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ 16 / Real.log 2 * h := mul_nonneg (by positivity) w.hh
  have hg := gaussianError_nn (B := B) (L := C) w.hC hℓ
  unfold collConst
  linarith only [mul_nonneg hc.le hd, hg, mul_nonneg hlog hd]

/-! ### Short intervals -/

private lemma large_parameter {b x y ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ L ≥ b, x / L * y ≤ ε := by
  let L := max b (x * y / ε)
  have hL : b ≤ L := le_max_left _ _
  have hL0 := hb.trans_le hL
  refine ⟨L, hL, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
  have he : x * y / ε ≤ L := le_max_right _ _
  have hu := (div_le_iff₀ hε).mp he
  simpa only [mul_comm] using hu

private lemma small_parameter {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, M * δ ≤ ε := by
  let δ := min (1 / 2 : ℝ) (ε / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 2 := min_le_left _ _
  have hδ'' : δ ≤ ε / (M + 1) := min_le_right _ _
  have hu := (le_div_iff₀ (show 0 < M + 1 by positivity)).mp hδ''
  exact ⟨δ, ⟨hδ, by linarith⟩, by linarith⟩

private lemma short_parameters {B C h ℓ ϑ : ℝ} (hC : 1 ≤ C) (hh : 0 ≤ h)
    (hℓ : 1 ≤ ℓ) (hϑ : 0 < ϑ) :
    ∃ A ≥ (2 : ℝ), ∃ L ≥ C, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) δ,
      2 * A * (C / L * (10 * (C + srcConst B C h * (1 + d))) +
        gaussianError B C ℓ L * d) + 16 / Real.log A * h ≤ ϑ := by
  have hc : 0 < C := by linarith
  obtain ⟨R, hR, hR'⟩ := large_parameter (x := 16) (y := h) zero_lt_one
    (show 0 < ϑ / 2 by positivity)
  let A := Real.exp R
  have hA : 2 ≤ A := by
    unfold A
    linarith [Real.add_one_le_exp R]
  have hA0 : 0 < A := by linarith
  have hl : 16 / Real.log A * h ≤ ϑ / 2 := by
    unfold A
    rwa [Real.log_exp]
  let η := ϑ / (4 * A)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L, hL, hL'⟩ := large_parameter (x := C)
    (y := 10 * (C + srcConst B C h * 2)) hc (show 0 < η / 2 by positivity)
  have hL0 := hc.trans_le hL
  have hg := gaussianError_nn (B := B) (L := L) hC hℓ
  obtain ⟨δ, hδ, hδ'⟩ := small_parameter hg (show 0 < η / 2 by positivity)
  refine ⟨A, hA, L, hL, δ, hδ, ?_⟩
  intro d hd
  have hd1 : 1 + d ≤ 2 := by linarith [hd.2, hδ.2]
  have hk := srcConst_nn (B := B) hC hh
  have hj : C / L * (10 * (C + srcConst B C h * (1 + d))) ≤ η / 2 := by
    refine le_trans ?_ hL'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd1 hk) _
  have hg' := (mul_le_mul_of_nonneg_left hd.2 hg).trans hδ'
  have hsum : C / L * (10 * (C + srcConst B C h * (1 + d))) +
      gaussianError B C ℓ L * d ≤ η := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * A by positivity)
  have he : 2 * A * η = ϑ / 2 := by
    unfold η
    field_simp <;> norm_num
  rw [he] at hmul
  linarith

/-- **Lemma 8.2:** the number of collisions in a strip and the number of particles that hit the wall. The path `a + b r` stays above the wall. -/
theorem wall_collisions {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {h ℓ : ℝ} (hh : 0 ≤ h) (hℓ : 1 ≤ ℓ) :
    ∃ C ≥ (1 : ℝ), (∀ (α P T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 T) f f₀ →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        (∫⁻ r in Icc s t, ENNReal.ofReal (hitFlux (fun w => f r (0, w)))) ≤ ENNReal.ofReal (C * (1 + (t - s))) ∧
        ∀ a b, (∀ r ∈ Icc s t, 0 ≤ a + b * r) → stripColl ℓ 0 f s t a b ≤ ENNReal.ofReal (C * (1 + (t - s))) ∧
          stripImbalance ℓ 0 f s t a b ≤ ENNReal.ofReal C * (ENNReal.ofReal (1 + (t - s)) * wallProd f s t) ^ (1 / 2 : ℝ)) ∧
      ∀ ϑ > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (α P T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 →
        InClass p α ρ θ P h (Icc 0 T) f f₀ → ∀ s t a b, 0 ≤ s → s ≤ t → t ≤ T → t ≤ s + δ → (∀ r ∈ Icc s t, 0 ≤ a + b * r) →
          stripColl ℓ 0 f s t a b ≤ ENNReal.ofReal ϑ := by
  obtain ⟨B, hB, C, hC, hw⟩ := make_win hp hρ hθ hh
  let R := max 1 (max (C + gamma B C + srcConst B C h) (collConst B C h ℓ))
  have hR : 1 ≤ R := le_max_left _ _
  have h₁ : C + gamma B C + srcConst B C h ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : collConst B C h ℓ ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R + 1, by linarith, ?_, ?_⟩
  · intro α P T f f₀ hα u s t hs hst ht
    have w := hw α P T f f₀ hα u s t hs hst ht
    have hd : 0 ≤ 1 + (t - s) := by linarith
    refine ⟨w.hits.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (show C + gamma B C + srcConst B C h ≤ R + 1 by linarith) hd)), ?_⟩
    intro a b hab
    have hn : stripColl ℓ 0 f s t a b ≤ ENNReal.ofReal (R * (1 + (t - s))) :=
      (w.collisions hℓ hab).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ hd))
    exact ⟨hn.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (show R ≤ R + 1 by linarith) hd)),
      w.imbalance hab hR hn⟩
  · intro ϑ hϑ
    obtain ⟨A, hA, L, hL, δ, hδ, hu⟩ :=
      short_parameters (B := B) hC hh hℓ hϑ
    refine ⟨δ, hδ, ?_⟩
    intro α P T f f₀ hα u s t a b hs hst ht hδ' hab
    have w := hw α P T f f₀ hα u s t hs hst ht
    exact (w.ratio_bound hℓ hab hL hA).trans
      (ENNReal.ofReal_le_ofReal (hu (t - s) ⟨sub_nonneg.mpr hst, by linarith⟩))

end DiffusionWaves
