-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxF

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### The regularized inequality with the cut-off -/

lemma inside_cutEnt (ρ θ ε : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    wallInside (cutEnt ρ θ ε χ f) r z = χ z.1 * wallInside (regEnt ρ θ ε f) r z := by
  unfold wallInside cutEnt; split_ifs <;> simp

lemma inside_cutGain (ρ θ ε : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    wallInside (cutGain ρ θ ε χ f) r z = χ z.1 * collGain ρ θ ε (wallInside f) r z +
      deriv χ z.1 * (z.2 0 * wallInside (regEnt ρ θ ε f) r z) := by
  rw [← inside_collGain]
  unfold wallInside cutGain
  split_ifs
  · ring
  · simp

/-- The bounds for the regularized density above the wall. -/
lemma inside_bounds {p ρ θ W a b : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc a b, ∀ z, 0 ≤ f r z)
    (hb : ∀ r ∈ Icc a b, mirrorNorm p (f r) ≤ ENNReal.ofReal W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (∀ r ∈ Icc a b, ∀ᵐ z : Phase ∂volume,
        |wallInside (regEnt ρ θ ε f) r z| ≤ C * ang z.2 ^ (-(p - 2))) ∧
      ∀ᵐ q ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase)),
        |q.2.2 0 * wallInside (regEnt ρ θ ε f) q.1 q.2| ≤ C * ang q.2.2 ^ (-(p - 3)) := by
  obtain ⟨C, hC, hCb⟩ := regEnt_bound (p := p) hp hρ hθ hW
  refine ⟨C, hC, fun ε hε0 hε1 => ?_⟩
  have h1 : ∀ r ∈ Icc a b, ∀ᵐ z : Phase ∂volume,
      |wallInside (regEnt ρ θ ε f) r z| ≤ C * ang z.2 ^ (-(p - 2)) := by
    intro r hr
    filter_upwards [ec_ae_bound hW (inside_norm (hb r hr))] with z hz
    by_cases h : 0 < z.1
    · simp only [wallInside, h, ite_true] at hz ⊢
      rw [abs_of_nonneg (hf0 r hr z)] at hz
      have ha := Real.rpow_pos_of_pos (ang_pos z.2) p
      have hz' : ang z.2 ^ p * f r z ≤ W := by
        rw [Real.rpow_neg (ang_pos z.2).le, ← div_eq_mul_inv, le_div_iff₀ ha] at hz
        rwa [mul_comm]
      obtain ⟨h2, h3⟩ := hCb ε hε0 hε1 z.2 (f r z) (hf0 r hr z) hz'
      unfold regEnt
      rwa [abs_of_nonneg h2]
    · simp only [wallInside, h, ite_false, abs_zero]
      exact mul_nonneg hC (ec_rpow_nonneg _ _)
  refine ⟨h1, ?_⟩
  have hm := inside_meas (regEnt_meas ρ θ ε hfm)
  have hm' : Measurable fun q : ℝ × Phase => |wallInside (regEnt ρ θ ε f) q.1 q.2| :=
    continuous_abs.measurable.comp hm
  have h2 := ec_ae_prod (s := a) (t := b)
    (P := fun q => |wallInside (regEnt ρ θ ε f) q.1 q.2| ≤ C * ang q.2.2 ^ (-(p - 2)))
    (measurableSet_le hm' (((ec_ang_rpow_meas _).comp
      (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul C))
    (fun r hr => h1 r (Ioc_subset_Icc_self hr))
  filter_upwards [h2] with q hq
  have ha := ang_pos q.2.2
  rw [abs_mul]
  calc |q.2.2 0| * |wallInside (regEnt ρ θ ε f) q.1 q.2|
      ≤ ang q.2.2 * (C * ang q.2.2 ^ (-(p - 2))) :=
        mul_le_mul (ec_coord_le _ 0) hq (abs_nonneg _) ha.le
    _ = C * ang q.2.2 ^ (-(p - 3)) := by
        rw [show -(p - 3) = 1 + -(p - 2) by ring, Real.rpow_add ha, Real.rpow_one]; ring

lemma err_tendsto (C : ℝ) {e : ℕ → ℝ} (he0 : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => e n * (|Real.log (e n)| + C) * C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => |e n * Real.log (e n)|) atTop (𝓝 0) := by
    have := ((Real.continuous_mul_log.tendsto 0).comp helim).abs
    simpa using this
  have h2 : Tendsto (fun n => (|e n * Real.log (e n)| + e n * C) * C) atTop (𝓝 ((0 + 0 * C) * C)) :=
    (h1.add (helim.mul_const C)).mul_const C
  simp only [zero_mul, add_zero] at h2
  refine h2.congr fun n => ?_
  rw [abs_mul, abs_of_pos (he0 n)]; ring

/-- The inequality with the cut-off after the limit `ε → 0`. -/
lemma cut_limit {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hbound : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (htest : WallTestBound ρ θ f a b)
    {K : ℝ} {n : ℕ} {χ : ℝ → ℝ} (hχ : IsCut K n χ) :
    let R := wallInside (regEnt ρ θ 0 f)
    let B := (∫ z : Phase, χ z.1 * R a z) - (∫ z : Phase, χ z.1 * R b z) +
      ∫ q, deriv χ q.2.1 * (q.2.2 0 * R q.1 q.2) ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))
    (∀ r ∈ Icc a b, Integrable (fun z : Phase => χ z.1 * R r z) volume) ∧
    Integrable (fun q : ℝ × Phase => deriv χ q.2.1 * (q.2.2 0 * R q.1 q.2))
      ((volume.restrict (Ioc a b)).prod volume) ∧ 0 ≤ B ∧
    (∫⁻ q, ENNReal.ofReal (χ q.2) * entProd (fun v => wallInside f q.1 (q.2, v))
      ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ))) ≤ ENNReal.ofReal B := by
  intro R B
  have hI : ∀ r ∈ Icc a b, r ∈ Icc 0 T := fun r hr => ⟨ha.trans hr.1, hr.2.trans hb⟩
  have hf0 : ∀ r ∈ Icc a b, ∀ z, 0 ≤ f r z := fun r hr => hf.nonneg r (hI r hr)
  have hbd : ∀ r ∈ Icc a b, mirrorNorm p (f r) ≤ ENNReal.ofReal W := fun r hr => hbound r (hI r hr)
  have hfb0 : ∀ r ∈ Icc a b, ∀ z, 0 ≤ wallInside f r z := fun r hr => inside_nonneg (hf0 r hr)
  have hfbm := inside_meas hf.meas
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨C, hC, hCb⟩ := inside_bounds hp hρ hθ hW hf.meas hf0 hbd
  obtain ⟨C', hC'⟩ := gas_eps_ineq hp hρ hθ hW hfbm hfb0 (fun r hr => inside_norm (hbd r hr))
    hχ.smooth.continuous hχ.supp hχ.nonneg
  have w1 : EcW (volume : Measure Phase) (fun z => ang z.2 ^ (-(p - 2))) (fun z => χ z.1) := by
    simpa only [mul_one] using ecW_slice_gen (a := p - 2) (by linarith) hχ.smooth.continuous hχ.supp
      (continuous_const (y := (1 : ℝ)))
  have w2 : EcW ((volume.restrict (Ioc a b)).prod (volume : Measure Phase))
      (fun q => ang q.2.2 ^ (-(p - 3))) (fun q => deriv χ q.2.1) := by
    simpa only [mul_one] using ecW_prod_gen (a := p - 3) (by linarith) (s := a) (t := b)
      (hχ.smooth.continuous_deriv le_rfl) hχ.supp.deriv (c := fun _ => (1 : ℝ)) continuousOn_const
  have hRm : ∀ ε, Measurable (Function.uncurry (wallInside (regEnt ρ θ ε f))) :=
    fun ε => inside_meas (regEnt_meas ρ θ ε hf.meas)
  have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  have hvRm : ∀ ε, Measurable fun q : ℝ × Phase => q.2.2 0 * wallInside (regEnt ρ θ ε f) q.1 q.2 :=
    fun ε => hv0.mul (hRm ε)
  have i1 : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ r ∈ Icc a b,
      Integrable (fun z : Phase => χ z.1 * wallInside (regEnt ρ θ ε f) r z) volume := fun ε h0 h1 r hr =>
    w1.int (ec_meas_slice (hRm ε) r).aestronglyMeasurable ((hCb ε h0 h1).1 r hr)
  have i2 : ∀ ε, 0 ≤ ε → ε ≤ 1 → Integrable
      (fun q : ℝ × Phase => deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ ε f) q.1 q.2))
      ((volume.restrict (Ioc a b)).prod volume) := fun ε h0 h1 =>
    w2.int (hvRm ε).aestronglyMeasurable (hCb ε h0 h1).2
  let D : ℝ → ℝ := fun ε => (∫ z : Phase, χ z.1 * wallInside (regEnt ρ θ ε f) a z) -
      (∫ z : Phase, χ z.1 * wallInside (regEnt ρ θ ε f) b z) +
      (∫ q, deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ ε f) q.1 q.2)
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) + ε * (|Real.log ε| + C') * C'
  -- the inequality for a fixed `ε`
  have hε : ∀ ε, 0 < ε → ε ≤ 1 →
      (∫⁻ q, ENNReal.ofReal (χ q.2) * entProd (fun v => wallInside f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v)
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ))) ≤ ENNReal.ofReal (D ε) ∧ 0 ≤ D ε := by
    intro ε h0 h1
    obtain ⟨g1, g2, g3⟩ := hC' ε h0 h1
    have hS : (Function.uncurry (wallInside (cutGain ρ θ ε χ f))) = fun q : ℝ × Phase =>
        χ q.2.1 * collGain ρ θ ε (wallInside f) q.1 q.2 +
          deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ ε f) q.1 q.2) := by
      funext q; exact inside_cutGain ρ θ ε χ f q.1 q.2
    have hE : ∀ r, wallInside (cutEnt ρ θ ε χ f) r = fun z => χ z.1 * wallInside (regEnt ρ θ ε f) r z := by
      intro r; funext z; exact inside_cutEnt ρ θ ε χ f r z
    have hint : Integrable (Function.uncurry (wallInside (cutGain ρ θ ε χ f))) (wallSlab a b) := by
      rw [hS]; exact g1.add (i2 ε h0.le h1)
    have ht := htest ε h0 (cutEnt ρ θ ε χ f) (cutGain ρ θ ε χ f)
      (fun s v => by
        change χ 0 * _ = _
        rw [hχ.one 0 le_rfl (Nat.cast_nonneg n), one_mul]; rfl)
      (by rw [hE]; exact i1 ε h0.le h1 a haI) (by rw [hE]; exact i1 ε h0.le h1 b hbI) hint
      (cut_path hρ hθ h0 hf hχ.smooth ha hb)
    have hsum : (∫ q, wallInside (cutGain ρ θ ε χ f) q.1 q.2 ∂wallSlab a b) =
        (∫ q, χ q.2.1 * collGain ρ θ ε (wallInside f) q.1 q.2
          ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) +
        ∫ q, deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ ε f) q.1 q.2)
          ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase)) := by
      rw [← integral_add g1 (i2 ε h0.le h1)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      exact inside_cutGain ρ θ ε χ f q.1 q.2
    rw [hsum, hE, hE] at ht
    have hle : -(∫ q, χ q.2.1 * collGain ρ θ ε (wallInside f) q.1 q.2
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) + ε * (|Real.log ε| + C') * C' ≤ D ε := by
      simp only [D]; linarith
    exact ⟨g2.trans (ENNReal.ofReal_le_ofReal hle), g3.trans hle⟩
  -- the limit
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have he1 : ∀ k, e k ≤ 1 := fun k => by
    simp only [e]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRlim : ∀ r z, Tendsto (fun k => wallInside (regEnt ρ θ (e k) f) r z) atTop (𝓝 (R r z)) := by
    intro r z
    by_cases h : 0 < z.1
    · simp only [R, wallInside, h, ite_true]
      exact regEnt_tendsto hρ hθ f helim r z
    · simp only [R, wallInside, h, ite_false]
      exact tendsto_const_nhds
  have l1 : ∀ r ∈ Icc a b, Tendsto (fun k => ∫ z : Phase, χ z.1 * wallInside (regEnt ρ θ (e k) f) r z) atTop
      (𝓝 (∫ z : Phase, χ z.1 * R r z)) := fun r hr =>
    w1.tendsto (C := C) (fun k => (ec_meas_slice (hRm (e k)) r).aestronglyMeasurable)
      (fun k => (hCb (e k) (he0 k).le (he1 k)).1 r hr) (Eventually.of_forall fun z => hRlim r z)
  have l2 : Tendsto (fun k => ∫ q, deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ (e k) f) q.1 q.2)
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) atTop
      (𝓝 (∫ q, deriv χ q.2.1 * (q.2.2 0 * R q.1 q.2)
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase)))) :=
    w2.tendsto (C := C) (hn := fun k q => q.2.2 0 * wallInside (regEnt ρ θ (e k) f) q.1 q.2)
      (h := fun q => q.2.2 0 * R q.1 q.2) (fun k => (hvRm (e k)).aestronglyMeasurable)
      (fun k => (hCb (e k) (he0 k).le (he1 k)).2)
      (Eventually.of_forall fun q => (hRlim q.1 q.2).const_mul _)
  have hDlim : Tendsto (fun k => D (e k)) atTop (𝓝 B) := by
    have h := (((l1 a haI).sub (l1 b hbI)).add l2).add (err_tendsto C' he0 helim)
    rw [add_zero] at h
    exact h
  refine ⟨i1 0 le_rfl zero_le_one, i2 0 le_rfl zero_le_one,
    ge_of_tendsto' hDlim fun k => (hε (e k) (he0 k) (he1 k)).2, ?_⟩
  have hEm : ∀ ε, Measurable fun q : ℝ × ℝ =>
      entProd (fun v => wallInside f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v) := by
    intro ε
    refine ec_entProd_meas (X := ℝ × ℝ)
      (g := fun q v => wallInside f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v) ?_
    exact (gas_eps_meas ρ θ ε hfbm).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
  have hcm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2)) :=
    ENNReal.measurable_ofReal.comp (hχ.smooth.continuous.measurable.comp measurable_snd)
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ)), q.1 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  calc (∫⁻ q, ENNReal.ofReal (χ q.2) * entProd (fun v => wallInside f q.1 (q.2, v))
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ)))
      ≤ ∫⁻ q, liminf (fun k => ENNReal.ofReal (χ q.2) *
          entProd (fun v => wallInside f q.1 (q.2, v) + e k * maxwellian ρ 0 θ v)) atTop
            ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmem] with q hq
        refine le_trans ?_ (ec_liminf_mul _ _)
        gcongr
        exact gas_entProd_fatou hρ hθ ((ec_meas_slice hfbm q.1).comp (measurable_const.prodMk measurable_id))
          (fun v => hfb0 q.1 (Ioc_subset_Icc_self hq) _) he0 helim
    _ ≤ liminf (fun k => ∫⁻ q, ENNReal.ofReal (χ q.2) *
          entProd (fun v => wallInside f q.1 (q.2, v) + e k * maxwellian ρ 0 θ v)
            ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ))) atTop :=
        lintegral_liminf_le fun k => hcm.mul (hEm (e k))
    _ ≤ liminf (fun k => ENNReal.ofReal (D (e k))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => (hε (e k) (he0 k) (he1 k)).1)
    _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hDlim).liminf_eq

/-! ### The estimate with the cut-off -/

lemma regEnt_zero (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    regEnt ρ θ 0 f r z = relDensity (f r z) (eqGas ρ 0 θ z) := by
  simp only [regEnt, zero_mul, add_zero, eqGas]

lemma wall_bulk_cutoff {p ρ θ W : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀)
    (hbound : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (htest : WallTestBound ρ θ f a b)
    {K : ℝ} (hK : 0 ≤ K) (hcut : ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, IsCut K n χ) :
    CutoffEstimate K ρ θ f a b := by
  intro n hn
  obtain ⟨χ, hχ⟩ := hcut n hn
  obtain ⟨i1, i2, hB, hE⟩ := cut_limit hp hρ hθ hW hf hbound ha hab hb htest hχ
  have ham : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hf0 : ∀ r ∈ Icc a b, ∀ z, 0 ≤ f r z := fun r hr => hf.nonneg r ⟨ha.trans hr.1, hr.2.trans hb⟩
  have hR0 : ∀ r ∈ Icc a b, ∀ z, 0 ≤ wallInside (regEnt ρ θ 0 f) r z := fun r hr =>
    inside_nonneg fun z => by
      rw [regEnt_zero]; exact density_nonneg (hf0 r hr z) (maxwellian_pos hρ hθ 0 z.2)
  set Ia := ∫ z : Phase, χ z.1 * wallInside (regEnt ρ θ 0 f) a z with hIa
  set Ib := ∫ z : Phase, χ z.1 * wallInside (regEnt ρ θ 0 f) b z with hIb
  set F := ∫ q, deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ 0 f) q.1 q.2)
    ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase)) with hF
  have hIbe : ENNReal.ofReal Ib = ∫⁻ z : Phase, ENNReal.ofReal (χ z.1 * wallInside (regEnt ρ θ 0 f) b z) :=
    ofReal_integral_eq_lintegral_ofReal (i1 b hbI)
      (Eventually.of_forall fun z => mul_nonneg (hχ.nonneg _) (hR0 b hbI z))
  have hIae : ENNReal.ofReal Ia = ∫⁻ z : Phase, ENNReal.ofReal (χ z.1 * wallInside (regEnt ρ θ 0 f) a z) :=
    ofReal_integral_eq_lintegral_ofReal (i1 a haI)
      (Eventually.of_forall fun z => mul_nonneg (hχ.nonneg _) (hR0 a haI z))
  -- the entropy at the end
  have s1 : window (volume.restrict aboveMirror) Prod.fst (entDens ρ θ (f b)) n ≤ ENNReal.ofReal Ib := by
    rw [hIbe]
    unfold window
    rw [← lintegral_indicator ham]
    refine lintegral_mono fun z => ?_
    by_cases h : 0 < z.1
    · by_cases h' : z.1 ≤ (n : ℝ)
      · simp only [indicator, aboveMirror, mem_setOf_eq, h, h', ite_true, wallInside, regEnt_zero, entDens]
        rw [hχ.one _ h.le h', one_mul]
      · simp only [indicator, aboveMirror, mem_setOf_eq, h, h', ite_true, ite_false]
        exact bot_le
    · simp only [indicator, aboveMirror, mem_setOf_eq, h, ite_false]
      exact bot_le
  -- the entropy at the beginning
  have s2 : ENNReal.ofReal Ia ≤ mirrorEnt (f a) (eqGas ρ 0 θ) := by
    rw [hIae]
    unfold mirrorEnt
    rw [← lintegral_indicator ham]
    refine lintegral_mono fun z => ?_
    by_cases h : 0 < z.1
    · simp only [indicator, aboveMirror, mem_setOf_eq, h, ite_true, wallInside, regEnt_zero]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (density_nonneg (hf0 a haI z) (maxwellian_pos hρ hθ 0 z.2)) (hχ.le_one _)
    · simp [indicator, aboveMirror, h, wallInside]
  -- the entropy production
  have s3 : window (prodMeasure a b) Prod.snd (fun q => entProd (StripTools.sl f q)) n ≤
      ENNReal.ofReal (Ia - Ib + F) := by
    refine le_trans ?_ hE
    have hP : prodMeasure a b =
        ((volume.restrict (Ioc a b)).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rfl
    unfold window
    rw [hP, ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine lintegral_mono fun q => ?_
    by_cases h : 0 < q.2
    · by_cases h' : q.2 ≤ (n : ℝ)
      · have h1 : (fun v => wallInside f q.1 (q.2, v)) = StripTools.sl f q := by
          funext v; simp only [wallInside, h, ite_true, StripTools.sl]
        rw [h1, hχ.one _ h.le h', ENNReal.ofReal_one, one_mul]
        exact (indicator_le_self _ _ _).trans (indicator_le_self _ _ _)
      · have h1 : q ∉ {z : ℝ × ℝ | z.2 ≤ (n : ℝ)} := h'
        refine le_trans (indicator_le_self _ _ _) ?_
        rw [indicator_of_notMem h1]
        exact bot_le
    · have h1 : q ∉ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := fun hq => h hq.2
      rw [indicator_of_notMem h1]
      exact bot_le
  -- the flux through the cut-off
  have s4 : ENNReal.ofReal F ≤ ENNReal.ofReal (K * (n : ℝ)⁻¹) * ∫⁻ s in Icc a b, cutoffFlux ρ θ (f s) n := by
    have hKn : 0 ≤ K * (n : ℝ)⁻¹ := by positivity
    have h1 : ENNReal.ofReal F ≤ ∫⁻ q, ENNReal.ofReal
        ‖deriv χ q.2.1 * (q.2.2 0 * wallInside (regEnt ρ θ 0 f) q.1 q.2)‖
          ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal i2.norm (Eventually.of_forall fun q => norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((le_abs_self F).trans ?_)
      rw [← Real.norm_eq_abs, hF]
      exact norm_integral_le_integral_norm _
    refine h1.trans ?_
    rw [lintegral_prod _ i2.norm.aemeasurable.ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := a) (b := b))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsI := Ioc_subset_Icc_self hs
    unfold cutoffFlux
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (spatialBox_meas _)]
    refine lintegral_mono fun z => ?_
    by_cases h : z.1 ∈ Ioc (0 : ℝ) (2 * n)
    · have h' : z ∈ spatialBox (n : ℝ) := h
      rw [indicator_of_mem h']
      have hd := density_nonneg (hf0 s hsI z) (maxwellian_pos hρ hθ 0 z.2)
      have h2 : wallInside (regEnt ρ θ 0 f) s z = relDensity (f s z) (eqGas ρ 0 θ z) := by
        simp only [wallInside, h.1, ite_true, regEnt_zero]
      dsimp only
      rw [h2]
      unfold entDens
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hKn]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ relDensity (f s z) (eqGas ρ 0 θ z) from hd)]
      exact mul_le_mul_of_nonneg_right (hχ.slope _) (mul_nonneg (abs_nonneg _) hd)
    · have h' : z ∉ spatialBox (n : ℝ) := h
      rw [indicator_of_notMem h']
      have h2 : deriv χ z.1 * (z.2 0 * wallInside (regEnt ρ θ 0 f) s z) = 0 := by
        by_cases h0 : 0 < z.1
        · rw [hχ.far _ (by by_contra! h3; exact h ⟨h0, h3⟩), zero_mul]
        · simp only [wallInside, h0, ite_false, mul_zero]
      dsimp only
      rw [h2]; simp
  have hIb0 : 0 ≤ Ib := integral_nonneg fun z => mul_nonneg (hχ.nonneg _) (hR0 b hbI z)
  unfold localEntropy
  calc _ ≤ ENNReal.ofReal Ib + ENNReal.ofReal (Ia - Ib + F) := add_le_add s1 s3
    _ = ENNReal.ofReal (Ia + F) := by
        rw [← ENNReal.ofReal_add hIb0 hB]; congr 1; ring
    _ ≤ ENNReal.ofReal Ia + ENNReal.ofReal F := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add s2 s4

end DiffusionWaves.WallEnt
