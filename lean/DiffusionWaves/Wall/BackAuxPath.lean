-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.BackAuxFlux

public import DiffusionWaves.Wall.GrowthAuxWall

import Mathlib.Tactic

@[expose] public section

/-! # The difference along the parts of the paths above the wall -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

/-! ### An equation with a constant rate -/

theorem duhamel {y D : ℝ → ℝ} {a b Λ : ℝ} (r : ℝ) (hab : a ≤ b) (hD : IntervalIntegrable D volume a b)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc a b), |D s| ≤ Λ) (he : ∀ u ∈ Icc a b, y u = y a + ∫ s in a..u, D s) :
    IntervalIntegrable (fun s => Real.exp (r * s) * (D s + r * y s)) volume a b ∧
      Real.exp (r * b) * y b = Real.exp (r * a) * y a + ∫ s in a..b, Real.exp (r * s) * (D s + r * y s) := by
  have h := path_chain (K := fun q : ℝ × ℝ => Real.exp (r * q.1) * q.2) (Y := y) (β := D) hab (fun s _ y => by fun_prop) hD hb he
  have h3 : ∀ s x β : ℝ, fderiv ℝ (fun q : ℝ × ℝ => Real.exp (r * q.1) * q.2) (s, x) (1, β) = Real.exp (r * s) * (β + r * x) := by
    intro s x β
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (r * q.1)) (Real.exp (r * s) • (r • ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, x) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, x) : ℝ × ℝ))).const_mul r).exp
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (r * q.1) * q.2) _ (s, x) := h1.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, x) : ℝ × ℝ)))
    rw [h2.fderiv]
    simp
    ring
  simp only [h3] at h
  exact h

theorem duhamel_abs {y : ℝ → ℝ} {a b r J X : ℝ} (h : Real.exp (r * b) * y b = Real.exp (r * a) * y a + J) (hJ : |J| ≤ Real.exp (r * b) * X) :
    |y b| ≤ Real.exp (-(r * (b - a))) * |y a| + X := by
  have he := Real.exp_pos (r * b)
  have h1 : Real.exp (r * b) * |y b| ≤ Real.exp (r * b) * (Real.exp (-(r * (b - a))) * |y a| + X) := by
    calc Real.exp (r * b) * |y b| = |Real.exp (r * b) * y b| := by rw [abs_mul, abs_of_pos he]
      _ ≤ |Real.exp (r * a) * y a| + |J| := by rw [h]; exact abs_add_le _ _
      _ ≤ Real.exp (r * a) * |y a| + Real.exp (r * b) * X := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; linarith
      _ = _ := by
        rw [mul_add, ← mul_assoc, ← Real.exp_add]
        congr 3; ring
  exact le_of_mul_le_mul_left h1 he

theorem low_seg {y D : ℝ → ℝ} {a b Λ r X : ℝ} (hr : 0 ≤ r) (hX : 0 ≤ X) (hab : a ≤ b) (hD : IntervalIntegrable D volume a b)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc a b), |D s| ≤ Λ) (he : ∀ u ∈ Icc a b, y u = y a + ∫ s in a..u, D s)
    (h : (∫⁻ s in Ioc a b, ENNReal.ofReal |D s + r * y s|) ≤ ENNReal.ofReal X) : |y b| ≤ Real.exp (-(r * (b - a))) * |y a| + X := by
  obtain ⟨-, h2⟩ := duhamel r hab hD hb he
  refine duhamel_abs h2 ?_
  rw [intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  have hep := Real.exp_pos (r * b)
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal (Real.exp (r * b)) * ENNReal.ofReal |D s + r * y s| := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        rw [← ENNReal.ofReal_mul hep.le, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hr)) (abs_nonneg _))
    _ = ENNReal.ofReal (Real.exp (r * b)) * ∫⁻ s in Ioc a b, ENNReal.ofReal |D s + r * y s| := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by rw [ENNReal.ofReal_mul hep.le]; exact mul_le_mul_right h _

theorem high_seg {y D : ℝ → ℝ} {a b Λ r β : ℝ} (hab : a ≤ b) (hD : IntervalIntegrable D volume a b)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc a b), |D s| ≤ Λ) (he : ∀ u ∈ Icc a b, y u = y a + ∫ s in a..u, D s)
    (h : ∀ᵐ s ∂volume.restrict (Ioc a b), |D s + r * y s| ≤ r * β) :
    |y b| ≤ Real.exp (-(r * (b - a))) * |y a| + (1 - Real.exp (-(r * (b - a)))) * β := by
  obtain ⟨-, h2⟩ := duhamel r hab hD hb he
  refine duhamel_abs h2 ?_
  have h3 : ∫ s in a..b, Real.exp (r * s) * (r * β) = Real.exp (r * b) * β - Real.exp (r * a) * β := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (r * s) * β) (fun s _ => ?_) (by
      apply Continuous.intervalIntegrable; fun_prop)
    have h4 := (((hasDerivAt_id' s).const_mul r).exp).mul_const β
    convert h4 using 1
    ring
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => Real.exp (r * s) * (r * β)) hab ?_ (by
    apply Continuous.intervalIntegrable; fun_prop)).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioc).1 ?_
    filter_upwards [h] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
  · have h5 : Real.exp (r * b) * Real.exp (-(r * (b - a))) = Real.exp (r * a) := by rw [← Real.exp_add]; congr 1; ring
    rw [h3, ← h5]; ring

/-! ### Along the paths -/

variable {p α ρ θ a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

theorem paths_of_slices {P : ℝ → Phase → Prop} (hm : MeasurableSet {k : ℝ × Phase | P k.1 k.2}) (h : ∀ r ∈ Icc a₀ t, ∀ᵐ z : Phase ∂volume, P r z) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a₀ t), P r (z.1 + r * z.2 0, z.2) := by
  have h2 := PacketAux.ae_time_paths (a := a₀) (b := t) (t₀ := 0) (P := P) (by
    have hx : Measurable fun k : ℝ × Phase => ((k.1, ((k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) : Phase)) : ℝ × Phase) := by fun_prop
    exact hx hm) h
  filter_upwards [h2] with z hz
  filter_upwards [hz] with r hr
  simpa only [PacketAux.transport, sub_zero] using hr

/-- The difference along a path. -/
noncomputable def dy (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (z : Phase) (r : ℝ) : ℝ := f r (z.1 + r * z.2 0, z.2) - maxwellian ρ 0 θ z.2

/-- The collisions along a path. -/
noncomputable def qy (f : ℝ → Phase → ℝ) (z : Phase) (r : ℝ) : ℝ := Q (fun w => f r (z.1 + r * z.2 0, w)) z.2

/-- The part of the path between the times `s₁` and `s₂` is above the wall. -/
def Above (z : Phase) (s₁ s₂ : ℝ) : Prop := (∀ r ∈ Ioo s₁ s₂, 0 < z.1 + r * z.2 0) ∧ 0 ≤ z.1 + s₁ * z.2 0 ∧ 0 ≤ z.1 + s₂ * z.2 0

theorem Above.nn {z : Phase} {s₁ s₂ : ℝ} (h : Above z s₁ s₂) : ∀ r ∈ Icc s₁ s₂, 0 ≤ z.1 + r * z.2 0 := fun u hu => by
  rcases eq_or_lt_of_le hu.1 with h' | h'
  · rw [← h']; exact h.2.1
  rcases eq_or_lt_of_le hu.2 with h'' | h''
  · rw [h'']; exact h.2.2
  · exact (h.1 u ⟨h', h''⟩).le

theorem Above.sub {z : Phase} {s₁ s₂ u₁ u₂ : ℝ} (h : Above z s₁ s₂) (h1 : s₁ ≤ u₁) (h12 : u₁ ≤ u₂) (h2 : u₂ ≤ s₂) : Above z u₁ u₂ :=
  ⟨fun r hr => h.1 r ⟨h1.trans_lt hr.1, hr.2.trans_le h2⟩, h.nn u₁ ⟨h1, h12.trans h2⟩, h.nn u₂ ⟨h1.trans h12, h2⟩⟩

theorem ae_above {z : Phase} {s₁ s₂ : ℝ} (h : Above z s₁ s₂) {P : ℝ → Prop} (h1 : a₀ ≤ s₁) (h2 : s₂ ≤ t)
    (hP : ∀ᵐ r ∂volume.restrict (Ioc a₀ t), 0 < z.1 + r * z.2 0 → P r) : ∀ᵐ r ∂volume.restrict (Ioc s₁ s₂), P r := by
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ s₂ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h1 h2) hP, ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with r hr hrn hrI
  exact hr (h.1 r ⟨hrI.1, lt_of_le_of_ne hrI.2 hrn⟩)

/-- The equation for the difference along almost every path. -/
theorem dy_eq (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (h : Near p α ρ θ a₀ t B f f₀) :
    ∃ Λ : ℝ, ∀ᵐ z : Phase ∂volume, ∀ s₁ s₂, a₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → Above z s₁ s₂ → IntervalIntegrable (qy f z) volume s₁ s₂ ∧
      (∀ᵐ s ∂volume.restrict (Ioc s₁ s₂), |qy f z s| ≤ Λ) ∧ ∀ u ∈ Icc s₁ s₂, dy ρ θ f z u = dy ρ θ f z s₁ + ∫ s in s₁..u, qy f z s := by
  obtain ⟨K, -, hK⟩ := Q_near hp hρ hθ
  obtain ⟨Λ, hΛ⟩ := Q_paths hK hp hρ hθ h.sol (h.a0.trans h.at_)
  refine ⟨Λ, ?_⟩
  filter_upwards [path_eq h.sol, hΛ] with z hz hq s₁ s₂ h1 h12 h2 ha
  obtain ⟨hi, he⟩ := hz s₁ (h.a0.trans h1) s₂ h12 ha.1 ha.2.1 ha.2.2
  refine ⟨hi, ae_above ha (h.a0.trans h1) h2 hq, fun u hu => ?_⟩
  unfold dy qy
  rw [he u hu]; ring

theorem nuM_meas (ρ θ : ℝ) : Measurable (nu (maxwellian ρ 0 θ)) := by
  have h : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * maxwellian ρ 0 θ q.2 :=
    (show Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ by fun_prop).mul ((maxw_meas ρ θ).comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The left side of the equation with the loss. -/
noncomputable def lhsQ (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  Q (fun w => f r (z.1, w)) z.2 + nu (maxwellian ρ 0 θ) z.2 * (f r z - maxwellian ρ 0 θ z.2)

theorem lhsQ_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (lhsQ ρ θ f)) :=
  (Q_phase_meas hf).add (((nuM_meas ρ θ).comp measurable_snd.snd).mul (hf.sub ((maxw_meas ρ θ).comp measurable_snd.snd)))

/-- The collisions at almost every point, by the remainder. -/
theorem lhsQ_ae (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (h : Near p α ρ θ a₀ t B f f₀) {r : ℝ} (hr : r ∈ Icc a₀ t) :
    ∀ᵐ x : ℝ ∂volume, 0 < x → (∀ᵐ v : Vec3 ∂volume, ang v ^ p * dn ρ θ B f r (x, v) ≤ 1) ∧
      ∀ v : Vec3, |lhsQ ρ θ f r (x, v)| ≤ B * rem (maxwellian ρ 0 θ) (fun w => dn ρ θ B f r (x, w)) v := by
  filter_upwards [h.dn_slices hr, Measure.ae_ae_of_ae_prod (norm_ae h.B0.le (h.bd r hr))] with x hx hx2 h0
  refine ⟨hx h0, fun v => ?_⟩
  have h1 : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f r (x, w) - maxwellian ρ 0 θ w| ≤ B := by
    filter_upwards [hx2] with w hw using hw h0
  exact col_scaled hp hρ hθ h.B0 le_rfl (mul_le_of_le_one_left h.B0.le h.B1) (slice_meas h.sol.meas r x) (fun w => h.sol.nonneg r (h.a0.trans hr.1) _) h1 v

theorem ae_of_slices {G : Phase → Prop} (hm : MeasurableSet {z | G z}) (h : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, G (x, v)) : ∀ᵐ z : Phase ∂volume, G z :=
  (Measure.ae_prod_iff_ae_ae hm).2 h

/-- The difference with bounded velocities, along the parts of the paths above the wall. -/
theorem low_paths (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {c : ℝ} (hc : ∀ v, c ≤ nu (maxwellian ρ 0 θ) v) (T : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ R₂ ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ {α a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Near p α ρ θ a₀ t B f f₀ → t = a₀ + T →
      MeanLe ρ θ a₀ t B f R₂ κ → ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s₁ s₂, a₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → Above z s₁ s₂ →
        |dy ρ θ f z s₂| ≤ Real.exp (-(c * (s₂ - s₁))) * |dy ρ θ f z s₁| + ε * B := by
  let δ := ε / (2 * (T + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN, hlow⟩ := col_low hp hρ hθ hR hδ
  obtain ⟨R₂, hR₂, κ, hκ, hfl⟩ := flux_small_wall hp hρ hθ T hR.le (show 0 < ε / (2 * N) by positivity)
  refine ⟨R₂, hR₂, κ, hκ, ?_⟩
  intro α a₀ t B f f₀ h ht hmean
  obtain ⟨Λ, hΛ⟩ := dy_eq hp hρ hθ h
  have hB := h.B0
  have hrem : ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a₀ t), (0 < z.1 + r * z.2 0 → ‖z.2‖ ≤ R →
      ENNReal.ofReal |lhsQ ρ θ f r (z.1 + r * z.2 0, z.2)| ≤ ENNReal.ofReal (B * δ) + ENNReal.ofReal (B * N) * flx ρ θ B f r (z.1 + r * z.2 0, z.2)) := by
    have hm : MeasurableSet {k : ℝ × Phase | 0 < k.2.1 → ‖k.2.2‖ ≤ R →
        ENNReal.ofReal |lhsQ ρ θ f k.1 k.2| ≤ ENNReal.ofReal (B * δ) + ENNReal.ofReal (B * N) * flx ρ θ B f k.1 k.2} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_lt measurable_const measurable_snd.fst).compl.union ((measurableSet_le measurable_snd.snd.norm measurable_const).compl.union
        (measurableSet_le (lhsQ_meas h.sol.meas).abs.ennreal_ofReal (measurable_const.add ((flx_meas h.sol.meas).const_mul _))))
    refine paths_of_slices (P := fun r z => 0 < z.1 → ‖z.2‖ ≤ R → ENNReal.ofReal |lhsQ ρ θ f r z| ≤ ENNReal.ofReal (B * δ) + ENNReal.ofReal (B * N) * flx ρ θ B f r z)
      hm fun r hr => ?_
    refine ae_of_slices (hm.preimage (measurable_const.prodMk measurable_id)) ?_
    filter_upwards [lhsQ_ae hp hρ hθ h hr] with x hx
    by_cases h0 : 0 < x
    · obtain ⟨h1, h2⟩ := hx h0
      filter_upwards [h1] with v hv _ hvR
      have h3 := hlow (fun w => dn ρ θ B f r (x, w)) (dn_slice_meas h.sol.meas r x) (fun w => dn_nn hB r _) h1 v hvR hv
      obtain ⟨h4, -⟩ := GoodTimesAux.core_planar_flux_slice hp zero_le_one (dn_slice_meas (ρ := ρ) (θ := θ) (B := B) h.sol.meas r x) (fun w => dn_nn hB r _) h1 (v 0)
      have h5 : flx ρ θ B f r (x, v) = ENNReal.ofReal (∫ w : Vec3, |w 0 - v 0| * dn ρ θ B f r (x, w) ^ 2) := by
        unfold flx
        rw [ofReal_integral_eq_lintegral_ofReal h4 (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      have h6 : 0 ≤ ∫ w : Vec3, |w 0 - v 0| * dn ρ θ B f r (x, w) ^ 2 := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      rw [h5, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((h2 v).trans ((mul_le_mul_of_nonneg_left h3 hB.le).trans (le_of_eq ?_)))
      ring
    · exact Eventually.of_forall fun v h' => absurd h' h0
  filter_upwards [hΛ, hrem, hfl h ht hmean] with z hz hzr hzf hzR s₁ s₂ h1 h12 h2 ha
  obtain ⟨hi, hb, he⟩ := hz s₁ s₂ h1 h12 h2 ha
  have hν := hc z.2
  have hν0 : 0 ≤ nu (maxwellian ρ 0 θ) z.2 := nu_nn (fun w => (maxwellian_pos hρ hθ 0 w).le) _
  have h3 := low_seg (r := nu (maxwellian ρ 0 θ) z.2) (X := ε * B) hν0 (by positivity) h12 hi hb he (by
    have h4 : ∀ᵐ r ∂volume.restrict (Ioc s₁ s₂), ENNReal.ofReal |qy f z r + nu (maxwellian ρ 0 θ) z.2 * dy ρ θ f z r| ≤
        ENNReal.ofReal (B * δ) + ENNReal.ofReal (B * N) * flx ρ θ B f r (z.1 + r * z.2 0, z.2) := by
      filter_upwards [ae_above ha h1 h2 hzr] with r hr using hr hzR
    refine (lintegral_mono_ae h4).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (show s₂ - s₁ ≤ T by linarith)) _)
      (mul_le_mul_right (hzf hzR s₁ s₂ h1 h12 h2 ha.nn) _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : δ * (2 * (T + 1)) = ε := by unfold δ; field_simp
    have h6 : B * N * (ε / (2 * N)) = ε / 2 * B := by field_simp
    have h7 : B * δ * T = (δ * (2 * (T + 1))) / 2 * B - δ * B := by ring
    rw [h6, h7, h5]
    have : 0 ≤ δ * B := by positivity
    linarith)
  refine h3.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (abs_nonneg _)) le_rfl)
  have := mul_le_mul_of_nonneg_right hν (show 0 ≤ s₂ - s₁ by linarith)
  linarith

/-- The bound for the norm along the paths, at almost every time. -/
theorem norm_paths (h : Near p α ρ θ a₀ t B f f₀) : ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a₀ t),
    0 < z.1 + r * z.2 0 → ang z.2 ^ p * |dy ρ θ f z r| ≤ B := by
  have hm : MeasurableSet {k : ℝ × Phase | 0 < k.2.1 → ang k.2.2 ^ p * |f k.1 k.2 - maxwellian ρ 0 θ k.2.2| ≤ B} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const measurable_snd.fst).compl.union (measurableSet_le
      (((ang_meas.comp measurable_snd.snd).pow_const p).mul (h.sol.meas.sub ((maxw_meas ρ θ).comp measurable_snd.snd)).abs) measurable_const)
  exact paths_of_slices (P := fun r z => 0 < z.1 → ang z.2 ^ p * |f r z - maxwellian ρ 0 θ z.2| ≤ B) hm fun r hr => norm_ae h.B0.le (h.bd r hr)

/-- A time near the begin of a part of the path at which the bound for the norm holds. -/
theorem start_paths (h : Near p α ρ θ a₀ t B f f₀) : ∀ᵐ z : Phase ∂volume, ∀ s₁ s₂, a₀ ≤ s₁ → s₁ < s₂ → s₂ ≤ t → Above z s₁ s₂ →
    ∃ u ∈ Ioo s₁ ((s₁ + s₂) / 2), ang z.2 ^ p * |dy ρ θ f z u| ≤ B := by
  filter_upwards [norm_paths h] with z hz s₁ s₂ h1 h12 h2 ha
  have h3 := ae_above ha h1 h2 hz
  have hsub : Ioo s₁ ((s₁ + s₂) / 2) ⊆ Ioc s₁ s₂ := fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  have h4 := ae_restrict_of_ae_restrict_of_subset hsub h3
  have : (ae (volume.restrict (Ioo s₁ ((s₁ + s₂) / 2)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
    push Not; linarith
  obtain ⟨r, hr, hr'⟩ := (h4.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨r, hr', hr⟩

/-- The bound for the norm at the end of each part of a path. -/
theorem bound_at (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (h : Near p α ρ θ a₀ t B f f₀) : ∀ᵐ z : Phase ∂volume, ∀ s₁ s₂, a₀ ≤ s₁ → s₁ < s₂ → s₂ ≤ t →
    Above z s₁ s₂ → ang z.2 ^ p * |dy ρ θ f z s₂| ≤ B := by
  obtain ⟨Λ, hΛ⟩ := dy_eq hp hρ hθ h
  filter_upwards [norm_paths h, hΛ] with z hz hz2 s₁ s₂ h1 h12 h2 ha
  obtain ⟨hi, -, he⟩ := hz2 s₁ s₂ h1 h12.le h2 ha
  have hcont : ContinuousOn (dy ρ θ f z) (Icc s₁ s₂) := FluxTools.ac_continuousOn h12.le hi he
  exact le_of_ae_le (y := fun r => ang z.2 ^ p * |dy ρ θ f z r|) h12 (continuousOn_const.mul hcont.abs) (ae_above ha h1 h2 hz)

/-- Bounded velocities after a long part of the path above the wall. -/
theorem low_free (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {c L : ℝ} (hc0 : 0 < c) (hc : ∀ v, c ≤ nu (maxwellian ρ 0 θ) v) (T : ℕ) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hL0 : 0 < L) (hL : Real.exp (-(c * L)) ≤ ε) :
    ∃ R₂ ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ {α a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Near p α ρ θ a₀ t B f f₀ → t = a₀ + T →
      MeanLe ρ θ a₀ t B f R₂ κ → ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s₁ s₂, a₀ ≤ s₁ → s₂ ≤ t → Above z s₁ s₂ →
        (s₁ + 2 * L ≤ s₂ → |dy ρ θ f z s₂| ≤ 2 * ε * B) ∧ (s₁ ≤ s₂ → |dy ρ θ f z s₂| ≤ |dy ρ θ f z s₁| + ε * B) := by
  obtain ⟨R₂, hR₂, κ, hκ, hlow⟩ := low_paths hp hρ hθ hc T hR hε
  refine ⟨R₂, hR₂, κ, hκ, ?_⟩
  intro α a₀ t B f f₀ h ht hmean
  have hB := h.B0
  filter_upwards [hlow h ht hmean, start_paths h] with z hz hs hzR s₁ s₂ h1 h2 ha
  refine ⟨fun h12 => ?_, fun h12 => ?_⟩
  · obtain ⟨u, hu, hub⟩ := hs s₁ s₂ h1 (by linarith) h2 ha
    have h3 := hz hzR u s₂ (h1.trans hu.1.le) (by linarith [hu.2]) h2 (ha.sub hu.1.le (by linarith [hu.2]) le_rfl)
    have h4 : |dy ρ θ f z u| ≤ B := (GoodTimesAux.core_planar_weights hp hB.le z.2 (abs_nonneg _) hub).2.2
    have h5 : Real.exp (-(c * (s₂ - u))) ≤ ε := (Real.exp_le_exp.2 (by nlinarith [hu.2])).trans hL
    have h6 := mul_le_mul h5 h4 (abs_nonneg _) hε.le
    linarith
  · have h3 := hz hzR s₁ s₂ h1 h12 h2 ha
    have h5 : Real.exp (-(c * (s₂ - s₁))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (dy ρ θ f z s₁))
    linarith

end DiffusionWaves.WallBack
