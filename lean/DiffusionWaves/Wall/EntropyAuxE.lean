-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxA

public import GasFollowsEuler.Steps.EntropyCutoffAuxE

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### The logarithm relative to the Maxwellian of the wall -/

lemma gas_meas (ρ θ : ℝ) : Measurable (maxwellian ρ 0 θ) := by unfold maxwellian; fun_prop

lemma gas_bound {p ρ θ : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ KM : ℝ, 0 < KM ∧ ∀ v, ang v ^ p * maxwellian ρ 0 θ v ≤ KM :=
  maxwellian_weighted_bound p ρ θ 0 hp hρ hθ

/-- The logarithm of `(a + ε M) / M` grows at most like `⟨v⟩²`. -/
lemma gas_log_bound {ρ θ W : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (v : Vec3) (a : ℝ), 0 ≤ a → a ≤ W →
      |Real.log ((a + ε * maxwellian ρ 0 θ v) / maxwellian ρ 0 θ v)| ≤ (|Real.log ε| + C) * ang v ^ 2 := by
  let L := Real.log (maxwellian ρ 0 θ 0)
  refine ⟨W / maxwellian ρ 0 θ 0 + 1 + 1 / (2 * θ) + |L| + Real.log (W + maxwellian ρ 0 θ 0 + 1), ?_, ?_⟩
  · have h0 := maxwellian_pos hρ hθ (0 : Vec3) 0
    have := Real.log_nonneg (by linarith : 1 ≤ W + maxwellian ρ 0 θ 0 + 1)
    positivity
  intro ε hε0 hε1 v a ha0 haW
  have h0 := maxwellian_pos hρ hθ (0 : Vec3) 0
  have hs := maxwellian_pos hρ hθ (0 : Vec3) v
  have hpos : 0 < a + ε * maxwellian ρ 0 θ v := by positivity
  have hlv := wall_gas_log hρ hθ v
  have hq : 0 ≤ ‖v‖ ^ 2 / (2 * θ) := by positivity
  have hle : maxwellian ρ 0 θ v ≤ maxwellian ρ 0 θ 0 := by
    rw [← Real.log_le_log_iff hs h0, hlv]; linarith
  have h1 : 1 ≤ ang v ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
  have hl : 0 ≤ Real.log (W + maxwellian ρ 0 θ 0 + 1) := Real.log_nonneg (by linarith)
  have hup : Real.log (a + ε * maxwellian ρ 0 θ v) ≤ Real.log (W + maxwellian ρ 0 θ 0 + 1) := by
    refine Real.log_le_log hpos ?_
    have : ε * maxwellian ρ 0 θ v ≤ maxwellian ρ 0 θ 0 := (mul_le_of_le_one_left hs.le hε1).trans hle
    linarith
  have hlo : Real.log ε ≤ Real.log ((a + ε * maxwellian ρ 0 θ v) / maxwellian ρ 0 θ v) := by
    refine Real.log_le_log hε0 ((le_div_iff₀ hs).mpr (by linarith))
  have hw : 0 ≤ W / maxwellian ρ 0 θ 0 + 1 := by positivity
  have hq' : ‖v‖ ^ 2 / (2 * θ) ≤ 1 / (2 * θ) * ang v ^ 2 := by
    rw [ang_sq, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : |Real.log ε| ≤ |Real.log ε| * ang v ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1
  have e2 : |L| ≤ |L| * ang v ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1
  have e3 := le_mul_of_one_le_right hl h1
  have e4 := le_mul_of_one_le_right hw h1
  have e5 := neg_abs_le (Real.log ε)
  have e6 := neg_abs_le L
  have e7 : 0 ≤ |Real.log ε| := abs_nonneg _
  have e8 : 0 ≤ |L| := abs_nonneg _
  have e9 : 0 ≤ 1 / (2 * θ) * ang v ^ 2 := by positivity
  rw [abs_le]
  constructor
  · linarith
  · rw [Real.log_div hpos.ne' hs.ne', hlv]
    change _ - (L - _) ≤ _
    linarith

/-! ### The estimate at a fixed point -/

/-- The entropy production of `g + ε M` controls the change of the entropy by the collisions of `g`. -/
lemma gas_slice_log {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ C C₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧ ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      entProd (fun v => g v + ε * maxwellian ρ 0 θ v) < ⊤ ∧
      ∫ v : Vec3, Real.log ((g v + ε * maxwellian ρ 0 θ v) / maxwellian ρ 0 θ v) * Q g v ≤
        -(entProd (fun v => g v + ε * maxwellian ρ 0 θ v)).toReal + ε * (|Real.log ε| + C) * C₁ := by
  obtain ⟨KM, hKM, hKM1⟩ := gas_bound (p := p) (by linarith) hρ hθ
  obtain ⟨C, hC, hCb⟩ := gas_log_bound hρ hθ hW
  set Ip := (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))).toReal with hIp
  have hIp0 : 0 ≤ Ip := ENNReal.toReal_nonneg
  refine ⟨C, 8 * W * KM * Ip * Ip, hC, by positivity, fun g hg ε hε0 hε1 => ?_⟩
  have hCn : 0 ≤ |Real.log ε| + C := by positivity
  have hgW : ∀ᵐ v ∂volume, g v ≤ W := by
    filter_upwards [ec_ae_vel hW hg.bound] with v hv
    rw [abs_of_nonneg (hg.nonneg v)] at hv
    exact hv.trans (mul_le_of_le_one_right hW
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)))
  have hlog1 : ∀ᵐ v ∂volume,
      |Real.log ((g v + ε * maxwellian ρ 0 θ v) / maxwellian ρ 0 θ v)| ≤ (|Real.log ε| + C) * ang v ^ 2 := by
    filter_upwards [hgW] with v hv using hCb ε hε0 hε1 v (g v) (hg.nonneg v) hv
  obtain ⟨h1, h2⟩ := ec_vel_slice (m0 := ρ) (temp := θ) (u := 0) hp hW hKM hCn hρ hθ hε0 hε1 hKM1
    hg.meas hg.nonneg hg.bound hlog1
  have hE : entProd (fun v => g v + ε * maxwellian ρ 0 θ v) = (1 / 4 : ℝ≥0∞) *
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
        dissipTerm ((g v + ε * maxwellian ρ 0 θ v) * (g w + ε * maxwellian ρ 0 θ w))
          ((g (vPost v w σ.1) + ε * maxwellian ρ 0 θ (vPost v w σ.1)) *
            (g (wPost v w σ.1) + ε * maxwellian ρ 0 θ (wPost v w σ.1))) ∂sphereProb := rfl
  have hEtop : entProd (fun v => g v + ε * maxwellian ρ 0 θ v) < ⊤ := by
    rw [hE]; exact ENNReal.mul_lt_top (by norm_num) h1
  have hEreal : (entProd (fun v => g v + ε * maxwellian ρ 0 θ v)).toReal = (1 / 4 : ℝ) *
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
        dissipTerm ((g v + ε * maxwellian ρ 0 θ v) * (g w + ε * maxwellian ρ 0 θ w))
          ((g (vPost v w σ.1) + ε * maxwellian ρ 0 θ (vPost v w σ.1)) *
            (g (wPost v w σ.1) + ε * maxwellian ρ 0 θ (wPost v w σ.1))) ∂sphereProb).toReal := by
    rw [hE, ENNReal.toReal_mul]; norm_num
  refine ⟨hEtop, ?_⟩
  rw [hEreal]
  exact h2

/-- Fatou's lemma for the entropy production of `g + ε M`. -/
lemma gas_entProd_fatou {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) {g : Vec3 → ℝ} (hg : Measurable g)
    (hg0 : ∀ v, 0 ≤ g v) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hlim : Tendsto e atTop (𝓝 0)) :
    entProd g ≤ liminf (fun n => entProd (fun v => g v + e n * maxwellian ρ 0 θ v)) atTop := by
  have hE : ∀ h : Vec3 → ℝ, Measurable h → entProd h = (1 / 4 : ℝ≥0∞) * ∫⁻ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * dissipTerm (h q.1.1 * h q.1.2)
        (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure ∧
      Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * dissipTerm (h q.1.1 * h q.1.2)
          (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)) := by
    intro h hh
    have hm := (ec_entProd_integrand_meas (X := Unit) (g := fun _ v => h v) (hh.comp measurable_snd)).comp
      (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ((((), q.1.1), q.1.2), q.2))
    have hm' : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * dissipTerm (h q.1.1 * h q.1.2)
          (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)) := hm
    refine ⟨?_, hm'⟩
    unfold entProd collMeasure
    rw [lintegral_prod _ hm'.aemeasurable, lintegral_prod _ hm'.lintegral_prod_right'.aemeasurable]
  have hmn : ∀ n, Measurable fun v => g v + e n * maxwellian ρ 0 θ v :=
    fun n => hg.add ((gas_meas ρ θ).const_mul _)
  rw [(hE g hg).1]
  simp_rw [fun n => (hE _ (hmn n)).1]
  refine le_trans ?_ (ec_liminf_mul _ _)
  gcongr
  refine le_trans (lintegral_mono fun q => ?_) (lintegral_liminf_le fun n => (hE _ (hmn n)).2)
  refine le_trans ?_ (ec_liminf_mul _ _)
  gcongr
  have hp : ∀ v n, 0 < g v + e n * maxwellian ρ 0 θ v := fun v n =>
    add_pos_of_nonneg_of_pos (hg0 v) (mul_pos (he n) (maxwellian_pos hρ hθ 0 v))
  have hl : ∀ v, Tendsto (fun n => g v + e n * maxwellian ρ 0 θ v) atTop (𝓝 (g v)) := fun v => by
    simpa using tendsto_const_nhds.add (hlim.mul_const (maxwellian ρ 0 θ v))
  exact dissipTerm_lsc (mul_nonneg (hg0 _) (hg0 _)) (mul_nonneg (hg0 _) (hg0 _))
    (fun n => mul_pos (hp _ n) (hp _ n)) (fun n => mul_pos (hp _ n) (hp _ n))
    ((hl _).mul (hl _)) ((hl _).mul (hl _))

/-! ### The estimate with a cut-off in space -/

/-- `log ((f + ε M) / M) Q(f, f)`, the change of the regularized entropy by the collisions. -/
noncomputable def collGain (ρ θ ε : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  Real.log ((f r z + ε * maxwellian ρ 0 θ z.2) / maxwellian ρ 0 θ z.2) * Q (fun w => f r (z.1, w)) z.2

lemma gas_eps_meas (ρ θ ε : ℝ) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × Phase => f q.1 q.2 + ε * maxwellian ρ 0 θ q.2.2 :=
  Measurable.add hf (((gas_meas ρ θ).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul ε)

/-- The collisions with a cut-off, for a function on the whole line. -/
lemma gas_eps_ineq {p ρ θ W a b : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc a b, ∀ z, 0 ≤ f r z)
    (hb : ∀ r ∈ Icc a b, phaseNorm p (f r) ≤ ENNReal.ofReal W)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun q : ℝ × Phase => χ q.2.1 * collGain ρ θ ε f q.1 q.2)
        ((volume.restrict (Ioc a b)).prod volume) ∧
      (∫⁻ q, ENNReal.ofReal (χ q.2) * entProd (fun v => f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v)
        ∂((volume.restrict (Ioc a b)).prod (volume : Measure ℝ))) ≤
        ENNReal.ofReal (-(∫ q, χ q.2.1 * collGain ρ θ ε f q.1 q.2
          ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) + ε * (|Real.log ε| + C) * C) ∧
      0 ≤ -(∫ q, χ q.2.1 * collGain ρ θ ε f q.1 q.2
          ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) + ε * (|Real.log ε| + C) * C := by
  obtain ⟨C, C₁, hC, hC₁, hslice⟩ := gas_slice_log hp hρ hθ hW
  obtain ⟨CL, hCL, hlog⟩ := gas_log_bound hρ hθ hW
  set ν2 := (volume.restrict (Ioc a b)).prod (volume : Measure ℝ) with hν2
  have hmem : ∀ᵐ q ∂ν2, q.1 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hχc : Integrable (fun q : ℝ × ℝ => χ q.2) ν2 := by
    have h1 := (integrable_const (μ := volume.restrict (Ioc a b)) (1 : ℝ)).mul_prod
      (hχ.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) hχs)
    simpa only [one_mul] using h1
  set X := ∫ q, χ q.2 ∂ν2 with hX
  have hX0 : 0 ≤ X := integral_nonneg fun q => hχ0 _
  refine ⟨C + X * C₁, fun ε hε0 hε1 => ?_⟩
  have hN : 0 ≤ |Real.log ε| := abs_nonneg _
  have hψm : Measurable fun q : ℝ × Phase =>
      Real.log ((f q.1 q.2 + ε * maxwellian ρ 0 θ q.2.2) / maxwellian ρ 0 θ q.2.2) :=
    Real.measurable_log.comp ((gas_eps_meas ρ θ ε hfm).div
      ((gas_meas ρ θ).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)))
  have hH : Integrable (fun q : ℝ × Phase => χ q.2.1 * collGain ρ θ ε f q.1 q.2)
      ((volume.restrict (Ioc a b)).prod volume) := by
    have h1 := ec_joint_Q (C := |Real.log ε| + CL) (c := fun _ => (1 : ℝ)) hp hW (by positivity) hfm hf0 hb
      hχ hχs continuousOn_const hψm (by
        intro r hr
        filter_upwards [ec_ae_bound hW (hb r hr)] with z hz
        rw [abs_of_nonneg (hf0 r hr z)] at hz
        have hzW : f r z ≤ W := hz.trans (mul_le_of_le_one_right hW
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang _) (by linarith)))
        exact hlog ε hε0 hε1 z.2 (f r z) (hf0 r hr z) hzW)
    simp only [one_mul] at h1
    exact h1
  refine ⟨hH, ?_⟩
  obtain ⟨hA1, hA2⟩ := ec_assoc hH
  set R := ε * (|Real.log ε| + C) * C₁ with hR
  set g : ℝ × ℝ → ℝ := fun q => -(∫ v : Vec3, χ q.2 * collGain ρ θ ε f q.1 (q.2, v)) + χ q.2 * R with hg
  have hgint : Integrable g ν2 := hA1.neg.add (hχc.mul_const R)
  have hkey : ∀ᵐ q ∂ν2, ENNReal.ofReal (χ q.2) *
        entProd (fun v => f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v) ≤ ENNReal.ofReal (g q) ∧ 0 ≤ g q := by
    filter_upwards [ec_ae_velAdm_prod hfm hf0 hb] with q hq
    obtain ⟨h2, h3⟩ := hslice _ hq.2 ε hε0 hε1
    have ha := hχ0 q.2
    have hJ : (∫ v : Vec3, χ q.2 * collGain ρ θ ε f q.1 (q.2, v)) =
        χ q.2 * ∫ v : Vec3, Real.log ((f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v) / maxwellian ρ 0 θ v) *
          Q (fun w => f q.1 (q.2, w)) v := by
      rw [← integral_const_mul]
      rfl
    set E := entProd (fun v => f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v) with hE
    have hle : χ q.2 * E.toReal ≤ g q := by
      simp only [hg]; rw [hJ]
      have := mul_le_mul_of_nonneg_left h3 ha
      linarith
    refine ⟨?_, (mul_nonneg ha ENNReal.toReal_nonneg).trans hle⟩
    rw [← ENNReal.ofReal_toReal h2.ne, ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal hle
  have e1 : (∫ q, g q ∂ν2) = -(∫ q, χ q.2.1 * collGain ρ θ ε f q.1 q.2
      ∂((volume.restrict (Ioc a b)).prod (volume : Measure Phase))) + X * R := by
    rw [← hA2, ← integral_neg, hX, ← integral_mul_const]
    exact integral_add hA1.neg (hχc.mul_const R)
  have e2 : X * R ≤ ε * (|Real.log ε| + (C + X * C₁)) * (C + X * C₁) := by
    have hXC : 0 ≤ X * C₁ := mul_nonneg hX0 hC₁
    calc X * R = ε * (|Real.log ε| + C) * (X * C₁) := by rw [hR]; ring
      _ ≤ ε * (|Real.log ε| + (C + X * C₁)) * (C + X * C₁) := by
          gcongr
          · linarith
          · linarith
  have e3 : 0 ≤ ∫ q, g q ∂ν2 :=
    integral_nonneg_of_ae (by filter_upwards [hkey] with q hq using hq.2)
  refine ⟨?_, by linarith⟩
  calc (∫⁻ q, ENNReal.ofReal (χ q.2) * entProd (fun v => f q.1 (q.2, v) + ε * maxwellian ρ 0 θ v) ∂ν2)
      ≤ ∫⁻ q, ENNReal.ofReal (g q) ∂ν2 := lintegral_mono_ae (by filter_upwards [hkey] with q hq using hq.1)
    _ = ENNReal.ofReal (∫ q, g q ∂ν2) :=
        (ofReal_integral_eq_lintegral_ofReal hgint (by filter_upwards [hkey] with q hq using hq.2)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end DiffusionWaves.WallEnt
