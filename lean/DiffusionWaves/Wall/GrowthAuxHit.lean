-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.GrowthAuxNull

public import DiffusionWaves.Wall.GrowthAuxGain

public import DiffusionWaves.Wall.GrowthAuxSum

public import GasFollowsEuler.Steps.GrowthAux

import Mathlib.Tactic

@[expose] public section

/-! # The gain term on the paths that end at the wall, for a gas with a bounded norm -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Functions of the velocity -/

/-- `∫ ⟨v⟩^{-p} dv`. -/
noncomputable def angMass (p : ℝ) : ℝ := ∫ v : Vec3, ang v ^ (-p)

theorem angMass_nonneg (p : ℝ) : 0 ≤ angMass p := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _

theorem le_of_weight {p A : ℝ} {g : Vec3 → ℝ} {v : Vec3} (h : ang v ^ p * g v ≤ A) : g v ≤ A * ang v ^ (-p) := by
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p), mul_comm]
  exact h

theorem slice_mass_le {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {g : Vec3 → ℝ} (hb : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ A) :
    (∫⁻ v : Vec3, ENNReal.ofReal (g v)) ≤ ENNReal.ofReal (A * angMass p) := by
  have hi : Integrable (fun v : Vec3 => ang v ^ (-p)) := integrable_ang_rpow_neg (by linarith)
  calc _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (A * ang v ^ (-p)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb] with v hv using ENNReal.ofReal_le_ofReal (le_of_weight hv)
    _ = _ := by
        unfold angMass
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul A)
          (Eventually.of_forall fun v => mul_nonneg hA (Real.rpow_nonneg (ang_pos v).le _))]

theorem slice_pairs_le {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {g : Vec3 → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ A) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (g v * g w)) ≤ ENNReal.ofReal ((A * angMass p) ^ 2) := by
  have h1 := slice_mass_le hp hA hb
  have h2 : 0 ≤ A * angMass p := mul_nonneg hA (angMass_nonneg p)
  calc _ = ∫⁻ v : Vec3, ENNReal.ofReal (g v) * ∫⁻ w : Vec3, ENNReal.ofReal (g w) := by
        refine lintegral_congr fun v => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun w => ENNReal.ofReal_mul (hg0 v)
    _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (g v) * ENNReal.ofReal (A * angMass p) := by gcongr
    _ = (∫⁻ v : Vec3, ENNReal.ofReal (g v)) * ENNReal.ofReal (A * angMass p) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (A * angMass p) * ENNReal.ofReal (A * angMass p) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul h2, sq]

theorem small_ball {κ : ℝ} (hκ : 0 < κ) (v : Vec3) : volume (Metric.ball v κ) ≤ ENNReal.ofReal (5 * κ ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hκ.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := Real.pi_lt_d2
  have h2 : 0 < κ ^ 3 := by positivity
  nlinarith

/-- The pairs with a relative speed below `κ` are few. -/
theorem slice_pairs_split {p A κ : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hκ : 0 < κ) {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ A) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (g v * g w)) ≤
      ENNReal.ofReal κ⁻¹ * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w))) +
        ENNReal.ofReal (5 * A * κ ^ 3) * ∫⁻ v : Vec3, ENNReal.ofReal (g v) := by
  have hm : Measurable fun k : Vec3 × Vec3 => ENNReal.ofReal (‖k.1 - k.2‖ * (g k.1 * g k.2)) := by fun_prop
  have hgA : ∀ᵐ w : Vec3 ∂volume, g w ≤ A := by
    filter_upwards [hb] with w hw
    have h1 : 1 ≤ ang w ^ p := Real.one_le_rpow (one_le_ang w) (by linarith)
    nlinarith [hg0 w]
  have hv : ∀ v : Vec3, (∫⁻ w : Vec3, ENNReal.ofReal (g v * g w)) ≤
      ENNReal.ofReal κ⁻¹ * (∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w))) + ENNReal.ofReal (5 * A * κ ^ 3) * ENNReal.ofReal (g v) := fun v => by
    calc _ ≤ ∫⁻ w : Vec3, (ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (‖v - w‖ * (g v * g w)) +
            (Metric.ball v κ).indicator (fun _ => ENNReal.ofReal (g v) * ENNReal.ofReal A) w) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgA] with w hw
          by_cases h : w ∈ Metric.ball v κ
          · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (hg0 v)]
            exact le_add_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (hg0 v)))
          · rw [indicator_of_notMem h, add_zero, ← ENNReal.ofReal_mul (inv_pos.2 hκ).le]
            apply ENNReal.ofReal_le_ofReal
            have h1 : κ ≤ ‖v - w‖ := by
              rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at h; exact h
            have h2 : 1 ≤ κ⁻¹ * ‖v - w‖ := by rw [← div_eq_inv_mul, le_div_iff₀ hκ, one_mul]; exact h1
            rw [← mul_assoc]
            exact le_mul_of_one_le_left (mul_nonneg (hg0 v) (hg0 w)) h2
      _ = ENNReal.ofReal κ⁻¹ * (∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w))) + ENNReal.ofReal (g v) * ENNReal.ofReal A * volume (Metric.ball v κ) := by
          rw [lintegral_add_right _ (measurable_const.indicator measurableSet_ball), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator measurableSet_ball, setLIntegral_const]
      _ ≤ ENNReal.ofReal κ⁻¹ * (∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w))) + ENNReal.ofReal (g v) * ENNReal.ofReal A * ENNReal.ofReal (5 * κ ^ 3) := by
          gcongr; exact small_ball hκ v
      _ = _ := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hA, mul_comm (ENNReal.ofReal (g v)), show A * (5 * κ ^ 3) = 5 * A * κ ^ 3 by ring]
  refine (lintegral_mono hv).trans (le_of_eq ?_)
  rw [lintegral_add_left (hm.lintegral_prod_right'.const_mul _), lintegral_const_mul _ hm.lintegral_prod_right',
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### Functions of the time and the place -/

noncomputable def pairsAt (f : ℝ → Phase → ℝ) (k : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (f k.1 (k.2, v) * f k.1 (k.2, w))

noncomputable def collsAt (f : ℝ → Phase → ℝ) (k : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (f k.1 (k.2, v) * f k.1 (k.2, w)))

noncomputable def massAt (f : ℝ → Phase → ℝ) (k : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (f k.1 (k.2, v))

theorem slice_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (t x : ℝ) : Measurable fun v : Vec3 => f t (x, v) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem at_meas {X : Type*} [MeasurableSpace X] {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) {t x : X → ℝ} {v : X → Vec3}
    (ht : Measurable t) (hx : Measurable x) (hv : Measurable v) : Measurable fun k => f (t k) (x k, v k) :=
  hf.comp (ht.prodMk (hx.prodMk hv))

theorem pairsAt_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable (pairsAt f) := by
  have h : Measurable fun k : ((ℝ × ℝ) × Vec3) × Vec3 => ENNReal.ofReal (f k.1.1.1 (k.1.1.2, k.1.2) * f k.1.1.1 (k.1.1.2, k.2)) :=
    ((at_meas hf (by fun_prop) (by fun_prop) (by fun_prop)).mul (at_meas hf (by fun_prop) (by fun_prop) (by fun_prop))).ennreal_ofReal
  exact h.lintegral_prod_right'.lintegral_prod_right'

theorem collsAt_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable (collsAt f) := by
  have h : Measurable fun k : ((ℝ × ℝ) × Vec3) × Vec3 => ENNReal.ofReal (‖k.1.2 - k.2‖ * (f k.1.1.1 (k.1.1.2, k.1.2) * f k.1.1.1 (k.1.1.2, k.2))) :=
    ((show Measurable fun k : ((ℝ × ℝ) × Vec3) × Vec3 => ‖k.1.2 - k.2‖ by fun_prop).mul
      ((at_meas hf (by fun_prop) (by fun_prop) (by fun_prop)).mul (at_meas hf (by fun_prop) (by fun_prop) (by fun_prop)))).ennreal_ofReal
  exact h.lintegral_prod_right'.lintegral_prod_right'

theorem massAt_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable (massAt f) := by
  have h : Measurable fun k : (ℝ × ℝ) × Vec3 => ENNReal.ofReal (f k.1.1 (k.1.2, k.2)) := (at_meas hf (by fun_prop) (by fun_prop) (by fun_prop)).ennreal_ofReal
  exact h.lintegral_prod_right'

theorem gainAt_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun k : (ℝ × ℝ) × Vec3 => QplusENN (fun w => f k.1.1 (k.1.2, w)) (fun w => f k.1.1 (k.1.2, w)) k.2 := by
  have h1 : Measurable fun k : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => vPost k.1.1.2 k.1.2 k.2.1 := by unfold vPost; fun_prop
  have h2 : Measurable fun k : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => wPost k.1.1.2 k.1.2 k.2.1 := by unfold wPost; fun_prop
  have h : Measurable fun k : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => ENNReal.ofReal (‖k.1.1.2 - k.1.2‖ *
      (f k.1.1.1.1 (k.1.1.1.2, vPost k.1.1.2 k.1.2 k.2.1) * f k.1.1.1.1 (k.1.1.1.2, wPost k.1.1.2 k.1.2 k.2.1))) :=
    ((show Measurable fun k : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => ‖k.1.1.2 - k.1.2‖ by fun_prop).mul
      ((at_meas hf (by fun_prop) (by fun_prop) h1).mul (at_meas hf (by fun_prop) (by fun_prop) h2))).ennreal_ofReal
  exact h.lintegral_prod_right'.lintegral_prod_right'

/-- The times in `[a, b]` and the places above the wall at which the gas has the bound `A`. -/
def goodAt (p A a b : ℝ) (f : ℝ → Phase → ℝ) : Set (ℝ × ℝ) :=
  {k | volume {v : Vec3 | A < ang v ^ p * f k.1 (k.2, v)} = 0} ∩ (Icc a b ×ˢ Ioi 0)

theorem goodAt_meas {p A a b : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) : MeasurableSet (goodAt p A a b f) := by
  have h1 : MeasurableSet {k : (ℝ × ℝ) × Vec3 | A < ang k.2 ^ p * f k.1.1 (k.1.2, k.2)} := by
    refine measurableSet_lt measurable_const (Measurable.mul ?_ (at_meas hf (by fun_prop) (by fun_prop) (by fun_prop)))
    exact (show Measurable ang by unfold ang angR; fun_prop).comp measurable_snd |>.pow_const p
  exact ((measurable_measure_prodMk_left h1) (measurableSet_singleton 0)).inter (measurableSet_Icc.prod measurableSet_Ioi)

theorem goodAt_bound {p A a b : ℝ} {f : ℝ → Phase → ℝ} {k : ℝ × ℝ} (hk : k ∈ goodAt p A a b f) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f k.1 (k.2, v) ≤ A := by
  have h : volume {v : Vec3 | A < ang v ^ p * f k.1 (k.2, v)} = 0 := hk.1
  rw [ae_iff]; simpa only [not_le] using h

theorem goodAt_ae {p A a b : ℝ} (hA : 0 ≤ A) {f : ℝ → Phase → ℝ} (hf0 : ∀ t ∈ Icc a b, ∀ z, 0 ≤ f t z)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ ∂volume, 0 < x → (t, x) ∈ goodAt p A a b f := by
  intro t ht
  filter_upwards [Measure.ae_ae_of_ae_prod (norm_ae hA (hbd t ht))] with x hx h0
  refine ⟨?_, ht, h0⟩
  change volume {v : Vec3 | A < ang v ^ p * f t (x, v)} = 0
  have h1 : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f t (x, v) ≤ A := by
    filter_upwards [hx] with v hv
    have h2 := hv h0
    rwa [abs_of_nonneg (hf0 t ht _)] at h2
  rw [ae_iff] at h1
  simpa only [not_le] using h1

/-- Almost every path that ends at the wall meets only good places. -/
theorem goodAt_paths {p A a b : ℝ} (hA : 0 ≤ A) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (hf0 : ∀ t ∈ Icc a b, ∀ z, 0 ≤ f t z)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a b), 0 < -v 0 * (t - r) → (r, -v 0 * (t - r)) ∈ goodAt p A a b f := by
  have hG := goodAt_meas (p := p) (A := A) (a := a) (b := b) hf
  have h1 : ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a b),
      (fun (r : ℝ) (z : Phase) => 0 < z.1 → (r, z.1) ∈ goodAt p A a b f) r (PacketAux.transport (r - 0) z) := by
    refine PacketAux.ae_time_paths ?_ fun r hr => Measure.quasiMeasurePreserving_fst.ae (goodAt_ae hA hf0 hbd r hr)
    have hm : Measurable fun k : ℝ × Phase => k.2.1 + (k.1 - 0) * k.2.2 0 := by fun_prop
    have hset : {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → (k.1, k.2.1 + (k.1 - 0) * k.2.2 0) ∈ goodAt p A a b f} =
        {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0}ᶜ ∪ (fun k : ℝ × Phase => (k.1, k.2.1 + (k.1 - 0) * k.2.2 0)) ⁻¹' goodAt p A a b f := by
      ext k; exact imp_iff_not_or
    change MeasurableSet {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → (k.1, k.2.1 + (k.1 - 0) * k.2.2 0) ∈ goodAt p A a b f}
    rw [hset]
    exact (measurableSet_lt measurable_const hm).compl.union ((measurable_fst.prodMk hm) hG)
  have h2 := Measure.ae_ae_of_ae_prod (ae_time_of_path h1)
  filter_upwards [h2] with t ht
  filter_upwards [ht] with v hv
  filter_upwards [hv] with r hr h0
  have he : -(t * v 0) + (r - 0) * v 0 = -v 0 * (t - r) := by ring
  simp only [PacketAux.transport, he] at hr
  exact hr h0

/-- **The gain on the paths that end at the wall.** -/
theorem wall_gain_bound {p A R κ₀ β ℓ Cr ϑ a b : ℝ} (hp : 6 < p) (hA : 1 ≤ A) (hR : 0 ≤ R) (hκ₀ : 0 < κ₀) (hβ : 0 < β) (hCr : 0 ≤ Cr) (hϑ : 0 ≤ ϑ)
    (hRℓ : R ≤ 2 * ℓ) (hba : b ≤ a + 1) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (hf0 : ∀ t ∈ Icc a b, ∀ z, 0 ≤ f t z)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) (hcoll : stripColl ℓ 0 f a b 0 0 ≤ ENNReal.ofReal ϑ)
    (hmass : ∀ t ∈ Icc a b, (∫⁻ z in Ioc 0 R ×ˢ (univ : Set Vec3), ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal Cr) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Icc a b → (∫⁻ v in {v : Vec3 | v 0 ∈ Ico (-R) 0}, ∫⁻ r in Ioc a t,
      ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v) ≤
        ENNReal.ofReal (A * (R ^ 2 * angMass p ^ 2 * β + R * ϑ / (κ₀ * β) + 5 * R * κ₀ ^ 3 * Cr)) := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨Gd, hGd⟩ : ∃ Gd, Gd = goodAt p A a b f := ⟨_, rfl⟩
  have hGm : MeasurableSet Gd := by rw [hGd]; exact goodAt_meas hf
  have hGb : ∀ k ∈ Gd, ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f k.1 (k.2, v) ≤ A := fun k hk => goodAt_bound (by rwa [hGd] at hk)
  have hGI : ∀ k ∈ Gd, k.1 ∈ Icc a b ∧ 0 < k.2 := fun k hk => by rw [hGd] at hk; exact hk.2
  have hG : Measurable fun k : ℝ × ℝ × Vec3 => (fun τ x v => Gd.indicator (fun k => QplusENN (fun w => f k.1 (k.2, w)) (fun w => f k.1 (k.2, w)) v) (τ, x)) k.1 k.2.1 k.2.2 := by
    have h1 : Measurable (((Prod.fst : (ℝ × ℝ) × Vec3 → ℝ × ℝ) ⁻¹' Gd).indicator
        fun k : (ℝ × ℝ) × Vec3 => QplusENN (fun w => f k.1.1 (k.1.2, w)) (fun w => f k.1.1 (k.1.2, w)) k.2) :=
      (gainAt_meas hf).indicator (measurable_fst hGm)
    exact h1.comp (show Measurable fun k : ℝ × ℝ × Vec3 => ((k.1, k.2.1), k.2.2) by fun_prop)
  have hN := (pairsAt_meas hf).indicator hGm
  have hN₁ := (collsAt_meas hf).indicator hGm
  have hρ₁ := (massAt_meas hf).indicator hGm
  have hgain := gain_at_wall (R := R) (G := fun τ x v => Gd.indicator (fun k => QplusENN (fun w => f k.1 (k.2, w)) (fun w => f k.1 (k.2, w)) v) (τ, x)) hG (N := fun τ x => Gd.indicator (pairsAt f) (τ, x)) hN (Eventually.of_forall fun τ => Eventually.of_forall fun x _ φ hφ => by
    by_cases hk : (τ, x) ∈ Gd
    · simp only [indicator_of_mem hk]
      exact gain_marginal (slice_meas hf τ x) hφ
    · simp only [indicator_of_notMem hk, mul_zero]
      simp)
  filter_upwards [hgain, goodAt_paths hA0.le hf hf0 hbd] with t ht hpaths htI
  rw [← hGd] at hpaths
  have hsum := hit_sum (R := R) (κ₀ := κ₀) (s₁ := β / A) (K₂ := (A * angMass p) ^ 2) (c := 5 * A) (Cr := Cr) (ϑ := ϑ) (a := a) (t := t)
    hR hκ₀ (div_pos hβ hA0) (sq_nonneg _) (by positivity) hCr hϑ (htI.2.trans hba)
    (N := fun τ x => Gd.indicator (pairsAt f) (τ, x)) (N₁ := fun τ x => Gd.indicator (collsAt f) (τ, x)) (ρ₁ := fun τ x => Gd.indicator (massAt f) (τ, x))
    hN hN₁ hρ₁
    (fun τ x h => indicator_of_notMem (fun hk => absurd (hGI _ hk).1.1 (not_le.2 h)) _)
    (fun τ x => by
      by_cases hk : (τ, x) ∈ Gd
      · simp only [indicator_of_mem hk]
        exact slice_pairs_le hp hA0.le (fun v => hf0 τ (hGI _ hk).1 _) (hGb _ hk)
      · simp only [indicator_of_notMem hk]; exact bot_le)
    (fun τ x κ hκ => by
      by_cases hk : (τ, x) ∈ Gd
      · simp only [indicator_of_mem hk]
        exact slice_pairs_split hp hA0.le hκ (slice_meas hf τ x) (fun v => hf0 τ (hGI _ hk).1 _) (hGb _ hk)
      · simp only [indicator_of_notMem hk]; exact bot_le)
    (by
      refine le_trans ?_ hcoll
      unfold stripColl
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun τ => ?_
      by_cases hτ : τ ∈ Icc a b
      · rw [indicator_of_mem hτ]
        simp only [zero_mul, add_zero, zero_add]
        refine (lintegral_mono fun x => indicator_le_self Gd (collsAt f) (τ, x)).trans ?_
        exact lintegral_mono_set (Icc_subset_Icc_right hRℓ)
      · have hz : ∀ x, Gd.indicator (collsAt f) (τ, x) = 0 := fun x => indicator_of_notMem (fun hk => hτ (hGI _ hk).1) _
        simp only [hz, lintegral_zero]; exact bot_le)
    (fun τ => by
      by_cases hτ : τ ∈ Icc a b
      · refine le_trans ?_ (hmass τ hτ)
        have hm : Measurable fun z : Phase => ENNReal.ofReal (f τ z) := (hf.comp (measurable_prodMk_left (x := τ))).ennreal_ofReal
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, MeasureTheory.lintegral_prod _ hm.aemeasurable,
          ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Ioc 0 R
        · rw [indicator_of_mem hx, indicator_of_mem (Ioc_subset_Icc_self hx)]
          exact indicator_le_self Gd (massAt f) (τ, x)
        · by_cases hx' : x ∈ Icc 0 R
          · rw [indicator_of_mem hx', indicator_of_notMem (fun hk => hx ⟨(hGI _ hk).2, hx'.2⟩)]; exact bot_le
          · rw [indicator_of_notMem hx']; exact bot_le
      · have hz : ∀ x, Gd.indicator (massAt f) (τ, x) = 0 := fun x => indicator_of_notMem (fun hk => hτ (hGI _ hk).1) _
        simp only [hz, lintegral_zero]; exact bot_le)
  have hval : R ^ 2 * (A * angMass p) ^ 2 * (β / A) + R * ϑ / (κ₀ * (β / A)) + R * (5 * A) * κ₀ ^ 3 * Cr =
      A * (R ^ 2 * angMass p ^ 2 * β + R * ϑ / (κ₀ * β) + 5 * R * κ₀ ^ 3 * Cr) := by field_simp
  rw [hval] at hsum
  refine le_trans ?_ (ht.trans hsum)
  have hY : MeasurableSet {v : Vec3 | v 0 ∈ Ico (-R) 0} := (show Measurable fun v : Vec3 => v 0 by fun_prop) measurableSet_Ico
  refine setLIntegral_mono_ae' hY ?_
  filter_upwards [hpaths] with v hv hvR
  have hv0 : 0 < -v 0 := neg_pos.2 hvR.2
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ≥0∞, H = fun r => (Iio t).indicator (fun r => ENNReal.ofReal (-v 0) *
    Gd.indicator (fun k => QplusENN (fun w => f k.1 (k.2, w)) (fun w => f k.1 (k.2, w)) v) (r, -v 0 * (t - r))) r := ⟨_, rfl⟩
  have h1 : (∫⁻ r in Ioc a t, ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v) ≤ ∫⁻ r, H r := by
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioc a t) H)
    refine lintegral_mono_ae ?_
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htI.2) hv, ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with r hr hrt hrI
    have hrt' : r < t := lt_of_le_of_ne hrI.2 hrt
    have hk := hr (mul_pos hv0 (sub_pos.2 hrt'))
    rw [hH]
    simp only [indicator_of_mem (mem_Iio.2 hrt'), indicator_of_mem hk]
    exact le_rfl
  refine h1.trans (le_of_eq ?_)
  rw [← lintegral_sub_left_eq_self H t, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  rw [hH]
  by_cases hs : 0 < s
  · simp only [indicator_of_mem (mem_Ioi.2 hs), indicator_of_mem (show t - s ∈ Iio t from by simpa using hs), sub_sub_cancel]
  · rw [indicator_of_notMem (show s ∉ Ioi 0 from hs)]
    exact indicator_of_notMem (show t - s ∉ Iio t from by simpa using hs) _

end DiffusionWaves
