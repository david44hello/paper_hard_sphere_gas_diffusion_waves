-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.Shift

public import DiffusionWaves.Line.Bound

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.TestBalance

public import DiffusionWaves.Line.ShearBalance

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

section Private

open scoped Classical

private noncomputable def lcBall : Set Vec3 :=
  Metric.closedBall (stdBasis 1) (1 / 2)

private lemma lcBall_compact : IsCompact lcBall :=
  isCompact_closedBall _ _

private lemma lcBall_nonempty : lcBall.Nonempty :=
  ⟨stdBasis 1, Metric.mem_closedBall_self (by norm_num)⟩

private lemma lcBall_pos : 0 < volume lcBall := by
  have h : (Metric.ball (stdBasis 1) (1 / 2 : ℝ)).Nonempty :=
    ⟨stdBasis 1, Metric.mem_ball_self (by norm_num)⟩
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume h)
    (measure_mono Metric.ball_subset_closedBall)

private lemma lcBall_coord {v : Vec3} (hv : v ∈ lcBall) : 1 / 2 ≤ v 1 := by
  have hd : ‖v - stdBasis 1‖ ≤ 1 / 2 := by
    simpa [lcBall, Metric.mem_closedBall, dist_eq_norm] using hv
  have hs : (v - stdBasis 1) 1 ^ 2 ≤ ‖v - stdBasis 1‖ ^ 2 := by
    rw [norm_sq_vec3]
    nlinarith [sq_nonneg ((v - stdBasis 1) 0), sq_nonneg ((v - stdBasis 1) 2)]
  have he : (v - stdBasis 1) 1 = v 1 - 1 := by
    simp [stdBasis_apply]
  rw [he] at hs
  nlinarith [norm_nonneg (v - stdBasis 1)]

private noncomputable def lcMass : ℝ := ∫ v in lcBall, v 1

private lemma lcMass_pos : 0 < lcMass := by
  have hc : Continuous (fun v : Vec3 => v 1) := by fun_prop
  have hi : IntegrableOn (fun v : Vec3 => v 1) lcBall volume := hc.continuousOn.integrableOn_compact lcBall_compact
  have hconst : IntegrableOn (fun _ : Vec3 => (1 / 2 : ℝ)) lcBall volume :=
    continuousOn_const.integrableOn_compact lcBall_compact
  have hle : (∫ _v : Vec3 in lcBall, (1 / 2 : ℝ)) ≤ lcMass := by
    exact setIntegral_mono_on hconst hi lcBall_compact.measurableSet
      (fun _ hv => lcBall_coord hv)
  apply lt_of_lt_of_le _ hle
  rw [setIntegral_const, smul_eq_mul, measureReal_def]
  exact mul_pos (ENNReal.toReal_pos lcBall_pos.ne' lcBall_compact.measure_lt_top.ne)
    (by norm_num)

private lemma lc_max_cont (ρ θ : ℝ) (U : Vec3) :
    Continuous (maxwellian ρ U θ) := by
  unfold maxwellian
  fun_prop

private lemma lc_max_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U v : Vec3) :
    0 < maxwellian ρ U θ v := by
  unfold maxwellian
  positivity

private lemma lc_eq_meas (ρ θ : ℝ) (U : Vec3) :
    Measurable (eqGas ρ U θ) :=
  (lc_max_cont ρ θ U).measurable.comp measurable_snd

private noncomputable def lcDatum (ρ θ : ℝ) (U : Vec3) (r δ : ℝ) (z : Phase) : ℝ :=
  eqGas ρ U θ z +
    if z.1 ∈ Icc (-r) r ∧ z.2 - U ∈ lcBall then δ else 0

private lemma lcDatum_meas (ρ θ : ℝ) (U : Vec3) (r δ : ℝ) :
    Measurable (lcDatum ρ θ U r δ) := by
  have hs : MeasurableSet {z : Phase | z.1 ∈ Icc (-r) r ∧ z.2 - U ∈ lcBall} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (lcBall_compact.measurableSet.preimage (measurable_snd.sub measurable_const))
  exact (lc_eq_meas ρ θ U).add (Measurable.ite hs measurable_const measurable_const)

private lemma lcDatum_ge (ρ θ : ℝ) (U : Vec3) (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (z : Phase) :
    eqGas ρ U θ z ≤ lcDatum ρ θ U r δ z := by
  unfold lcDatum
  split_ifs <;> linarith

private lemma lcDatum_nonneg {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U : Vec3) (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (z : Phase) :
    0 ≤ lcDatum ρ θ U r δ z :=
  (lc_max_pos hρ hθ U z.2).le.trans (lcDatum_ge ρ θ U r hδ z)

private lemma lcDatum_shift (ρ θ : ℝ) (U : Vec3) (r δ : ℝ) :
    (fun z : Phase => lcDatum ρ θ U r δ (z.1, z.2 + U)) =
      lcDatum ρ θ 0 r δ := by
  funext z
  simp [lcDatum, eqGas, maxwellian_shift]

private lemma lc_eq_shift (ρ θ : ℝ) (U : Vec3) (a : ℝ) :
    (fun z : Phase => eqGas ρ U θ (z.1 + a, z.2 + U)) = eqGas ρ 0 θ := by
  funext z
  exact maxwellian_shift ρ θ U z.2

private lemma lc_rel_add {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    relDensity (a + d) a ≤ d ^ 2 / a := by
  have hp : 0 < (a + d) / a := div_pos (by linarith) ha
  have hl := Real.log_le_sub_one_of_pos hp
  unfold relDensity
  calc
    _ ≤ (a + d) * ((a + d) / a - 1) - (a + d) + a := by
      gcongr
    _ = d ^ 2 / a := by field_simp; ring

private lemma lc_entropy_const {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ E > (0 : ℝ), ∀ r δ : ℝ, 0 ≤ r → 0 ≤ δ →
      relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal (E * r * δ ^ 2) := by
  obtain ⟨v₀, hv₀, hmin⟩ := lcBall_compact.exists_isMinOn lcBall_nonempty
    (lc_max_cont ρ θ 0).continuousOn
  let m := maxwellian ρ 0 θ v₀
  have hm : 0 < m := lc_max_pos hρ hθ 0 v₀
  have hV : 0 < (volume lcBall).toReal :=
    ENNReal.toReal_pos lcBall_pos.ne' lcBall_compact.measure_lt_top.ne
  refine ⟨2 * (volume lcBall).toReal / m, by positivity, ?_⟩
  intro r δ hr hδ
  let S : Set Phase := Icc (-r) r ×ˢ lcBall
  have hS : MeasurableSet S :=
    measurableSet_Icc.prod lcBall_compact.measurableSet
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (relDensity (lcDatum ρ θ 0 r δ z) (eqGas ρ 0 θ z)) ≤
        S.indicator (fun _ => ENNReal.ofReal (δ ^ 2 / m)) z := by
    intro z
    have ha : 0 < eqGas ρ 0 θ z := lc_max_pos hρ hθ 0 z.2
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hz' : z.1 ∈ Icc (-r) r ∧ z.2 - (0 : Vec3) ∈ lcBall := by
        simpa [S] using hz
      rw [lcDatum, if_pos hz']
      apply ENNReal.ofReal_le_ofReal
      apply (lc_rel_add ha hδ).trans
      have hma : m ≤ eqGas ρ 0 θ z := hmin hz.2
      exact div_le_div_of_nonneg_left (sq_nonneg δ) hm hma
    · rw [indicator_of_notMem hz]
      have hz' : ¬(z.1 ∈ Icc (-r) r ∧ z.2 - (0 : Vec3) ∈ lcBall) := by
        simpa [S] using hz
      have h1 : relDensity (eqGas ρ 0 θ z) (eqGas ρ 0 θ z) = 0 := by
        unfold relDensity; rw [div_self ha.ne', Real.log_one]; ring
      rw [lcDatum, if_neg hz', add_zero, h1, ENNReal.ofReal_zero]
  have hvol : volume S = ENNReal.ofReal (2 * r) * volume lcBall := by
    change (volume.prod volume) (Icc (-r) r ×ˢ lcBall) = _
    rw [Measure.prod_prod, Real.volume_Icc]
    congr 2
    ring
  unfold relEnt
  calc
    _ ≤ ∫⁻ z : Phase, S.indicator (fun _ => ENNReal.ofReal (δ ^ 2 / m)) z :=
      lintegral_mono hpt
    _ = ENNReal.ofReal (δ ^ 2 / m) * (ENNReal.ofReal (2 * r) * volume lcBall) := by
      rw [lintegral_indicator hS, setLIntegral_const, hvol]
    _ = ENNReal.ofReal (2 * (volume lcBall).toReal / m * r * δ ^ 2) := by
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal lcBall_compact.measure_lt_top.ne]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ ^ 2 / m)]
      congr 1
      ring

private lemma lc_entropy_shift (ρ θ : ℝ) (U : Vec3) (r δ : ℝ) :
    relEnt (lcDatum ρ θ U r δ) (eqGas ρ U θ) =
      relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) := by
  have h := relEnt_shift _ _ (lcDatum_meas ρ θ U r δ) (lc_eq_meas ρ θ U) 0 U
  rw [lc_eq_shift] at h
  simp only [add_zero, lcDatum_shift] at h
  exact h.symm

private lemma lc_norm_const (p ρ θ : ℝ) (U : Vec3) :
    ∃ B > (0 : ℝ), ∀ r δ : ℝ, 0 ≤ δ →
      phaseNorm p (lcDatum ρ θ U r δ) ≤
        phaseNorm p (eqGas ρ U θ) + ENNReal.ofReal (B * δ) := by
  have hc : Continuous (fun v : Vec3 => ang (v + U)) := by
    unfold ang angR
    fun_prop
  have hpw : Continuous (fun v : Vec3 => ang (v + U) ^ p) :=
    hc.rpow_const (fun v => Or.inl (ang_pos _).ne')
  obtain ⟨w, hw, hmax⟩ := lcBall_compact.exists_isMaxOn lcBall_nonempty hpw.continuousOn
  let B := ang (w + U) ^ p
  have hB : 0 < B := Real.rpow_pos_of_pos (ang_pos _) _
  refine ⟨B, hB, ?_⟩
  intro r δ hδ
  unfold phaseNorm
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ENNReal.ae_le_essSup (μ := volume)
    (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |eqGas ρ U θ z|))] with z hz
  have hwgt : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  refine le_trans ?_ (add_le_add hz le_rfl)
  rw [← ENNReal.ofReal_add (mul_nonneg hwgt (abs_nonneg _)) (mul_nonneg hB.le hδ)]
  apply ENNReal.ofReal_le_ofReal
  unfold lcDatum
  split_ifs with h
  · have he : ang z.2 ^ p ≤ B := by
      have e := hmax h.2
      simpa [B] using e
    calc
      _ ≤ ang z.2 ^ p * (|eqGas ρ U θ z| + |δ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hwgt
      _ ≤ _ := by
        rw [abs_of_nonneg hδ, mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he hδ)
  · rw [add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hB.le hδ)

private lemma lc_init_finite {p ρ θ r δ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hδ : 0 ≤ δ) {f : ℝ → Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f (lcDatum ρ θ 0 r δ)) :
    phaseNorm p (eqGas ρ 0 θ) ≠ ⊤ := by
  obtain ⟨W, hW⟩ := hf.bounded 0 (le_refl 0)
  have hle : phaseNorm p (eqGas ρ 0 θ) ≤ phaseNorm p (f 0) := by
    unfold phaseNorm
    refine essSup_mono_ae ?_
    filter_upwards [hf.init] with z hz
    rw [hz]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (ang_pos _).le _)
    rw [abs_of_nonneg (show 0 ≤ eqGas ρ 0 θ z from (lc_max_pos hρ hθ 0 z.2).le),
      abs_of_nonneg (lcDatum_nonneg hρ hθ 0 r hδ z)]
    exact lcDatum_ge ρ θ 0 r hδ z
  exact ne_of_lt (lt_of_le_of_lt (hle.trans (hW 0 ⟨le_rfl, le_rfl⟩))
    ENNReal.ofReal_lt_top)

private lemma lc_uniform (H : CitedInputs) {p ρ θ : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ W > (0 : ℝ), ∀ r δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal 1 →
      ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f (lcDatum ρ θ 0 r δ) →
        ∀ s ≥ 0, phaseNorm p (f s) ≤ ENNReal.ofReal W := by
  obtain ⟨B, hB, hb⟩ := lc_norm_const p ρ θ 0
  obtain ⟨C, hC, Cinf, _, hbound⟩ := theorem_2_2 H hp hρ hθ (show (0 : ℝ) ≤ 1 by norm_num)
  let M := phaseNorm p (eqGas ρ 0 θ)
  let P := 1 + M.toReal + B
  have hP : 1 ≤ P := by
    dsimp [P]
    linarith [ENNReal.toReal_nonneg (a := M)]
  have hC0 : 0 < C := by linarith
  have hP0 : 0 < P := by linarith
  refine ⟨C * P, mul_pos hC0 hP0, ?_⟩
  intro r δ hδ hδ1 he f hf s hs
  have hfin : M ≠ ⊤ := lc_init_finite hρ hθ hδ hf
  have hinit : phaseNorm p (lcDatum ρ θ 0 r δ) ≤ ENNReal.ofReal P := by
    apply (hb r δ hδ).trans
    change M + _ ≤ _
    calc
      _ = ENNReal.ofReal (M.toReal + B * δ) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hfin]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [P]
        nlinarith
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal P := by
    simpa using ENNReal.ofReal_le_ofReal hP
  apply ((hbound f _ hf he).1 s hs).trans
  rw [ENNReal.ofReal_mul hC0.le]
  exact mul_le_mul_right (max_le hone hinit) _

private lemma lc_initial_coord {p W T r : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {K : NNReal}
    (hK : ∀ (t₀ T x₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
      (y : ℝ → ℝ → ℝ), t₀ ≤ T →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
      (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      IsMassCoord t₀ x₀ (Icc t₀ T) f y →
      LipschitzOnWith K (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    (hT : 0 ≤ T) (hr : 0 ≤ r)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    (hb : ∀ s ∈ Icc 0 T, phaseNorm p (f s) ≤ ENNReal.ofReal W)
    (hy : IsMassCoord 0 0 (Icc 0 T) f y) :
    ∀ x ∈ Icc (-r) r, |y 0 x| ≤ ((K : ℝ) + 1) * r := by
  intro x hx
  have hlip := hK 0 T 0 f f₀ y hT hf hb hy
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hd := hlip.dist_le_mul _
    (show ((0, x) : ℝ × ℝ) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨h0, mem_univ _⟩) _
    (show ((0, 0) : ℝ × ℝ) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨h0, mem_univ _⟩)
  have hx' : |x| ≤ r := abs_le.mpr hx
  have he : |y 0 x| ≤ (K : ℝ) * |x| := by
    simpa [Function.uncurry, hy.base, Prod.dist_eq, Real.dist_eq, abs_nonneg] using hd
  calc
    _ ≤ (K : ℝ) * |x| := he
    _ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hx' K.coe_nonneg
    _ ≤ _ := by nlinarith

private lemma lc_opt {x b h : ℝ} (hh : 0 < h) (hx : ∀ u > (0 : ℝ), |x| ≤ b / u + u * h) : x ^ 2 ≤ 4 * b * h := by
  have hb : 0 ≤ b := by
    by_contra! hneg
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (-b / h) := ⟨_, rfl⟩
    have h1 : 0 < -b / h := div_pos (by linarith) hh
    have h2 : 0 < s := hs ▸ Real.sqrt_pos.2 h1
    have h3 : s ^ 2 = -b / h := by rw [hs, Real.sq_sqrt h1.le]
    have h4 := hx (s / 2) (by positivity)
    have h5 : b = -(s ^ 2 * h) := by rw [h3]; field_simp <;> ring
    have h6 : b / (s / 2) + s / 2 * h = -(3 / 2 * (s * h)) := by rw [h5]; field_simp; ring
    rw [h6] at h4
    have := abs_nonneg x
    have : 0 < s * h := mul_pos h2 hh
    linarith
  by_cases h0 : x = 0
  · have h1 : 0 ≤ 4 * b * h := by positivity
    calc x ^ 2 = 0 := by rw [h0]; ring
      _ ≤ _ := h1
  have h1 : 0 < |x| := abs_pos.2 h0
  have h2 := hx (|x| / (2 * h)) (by positivity)
  have h3 : b / (|x| / (2 * h)) + |x| / (2 * h) * h = 2 * b * h / |x| + |x| / 2 := by field_simp
  rw [h3] at h2
  have h4 : |x| / 2 ≤ 2 * b * h / |x| := by linarith
  rw [le_div_iff₀ h1] at h4
  rw [← sq_abs]
  nlinarith

private lemma lc_initial {ρ θ r δ R B : ℝ} (hr : 0 ≤ r) (hR : 0 < R) {χ Y : ℝ → ℝ} (hχ : ShearCut χ B)
    (hY : ∀ x ∈ Icc (-r) r, |Y x| ≤ R) :
    sbMom χ 1 R Y (fun z => lcDatum ρ θ 0 r δ z - eqGas ρ 0 θ z) = 2 * lcMass * r * δ := by
  have he : (fun z : ℝ × Vec3 => χ (Y z.1 / R) * (z.2 1 * (lcDatum ρ θ 0 r δ z - eqGas ρ 0 θ z))) =
      (Icc (-r) r ×ˢ lcBall).indicator (fun z : ℝ × Vec3 => δ * z.2 1) := by
    funext z
    by_cases hz : z ∈ Icc (-r) r ×ˢ lcBall
    · have hz' : z.1 ∈ Icc (-r) r ∧ z.2 - (0 : Vec3) ∈ lcBall := by simpa using hz
      have h1 : |Y z.1 / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hY _ hz.1
      rw [indicator_of_mem hz, hχ.one _ h1, lcDatum, if_pos hz']
      ring
    · have hz' : ¬(z.1 ∈ Icc (-r) r ∧ z.2 - (0 : Vec3) ∈ lcBall) := by simpa using hz
      rw [indicator_of_notMem hz, lcDatum, if_neg hz']
      ring
  have h2 : sbMom χ 1 R Y (fun z => lcDatum ρ θ 0 r δ z - eqGas ρ 0 θ z) =
      ∫ z : ℝ × Vec3, χ (Y z.1 / R) * (z.2 1 * (lcDatum ρ θ 0 r δ z - eqGas ρ 0 θ z)) ∂((volume : Measure ℝ).prod (volume : Measure Vec3)) := rfl
  rw [h2, he, integral_indicator (measurableSet_Icc.prod lcBall_compact.measurableSet),
    setIntegral_prod_mul (fun _ : ℝ => δ) (fun v : Vec3 => v 1), setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r)]
  change (r - -r) * δ * lcMass = _
  ring

private lemma lc_persistence (H : CitedInputs) {p ρ θ : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ r δ h T : ℝ,
      1 ≤ r → 0 ≤ δ → δ ≤ 1 → 0 < h → h ≤ 1 → 1 ≤ T →
      relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
      ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f (lcDatum ρ θ 0 r δ) →
      ∀ N : ℝ, 0 ≤ N →
      phaseNorm p (fun z => f T z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal N →
      ∃ u : ℝ, |u| ≤ A * r * N ∧
        (u - 2 * lcMass * r * δ) ^ 2 * r ≤ B * T * h := by
  obtain ⟨W, hW, hunif⟩ := lc_uniform H hp hρ hθ
  obtain ⟨K, hK⟩ := massCoord_lipschitz hp W hW.le
  obtain ⟨D, hD, hlength⟩ := gas_length hρ hθ 1
  obtain ⟨χ, B, hχ⟩ := sb_cut_exists
  obtain ⟨A, hA, hS⟩ := shearFlux_young (i := 1) hp hW.le (by decide)
  have hB := hχ.pos
  set L := 10 * D with hLd
  have hL : 0 < L := by positivity
  obtain ⟨C, hC, hnorm⟩ := sb_mom_norm hp hL hχ 1
  set k : ℝ := (K : ℝ) + 1 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith [K.coe_nonneg]
  have hk0 : 0 < k := by linarith
  refine ⟨C * k, by positivity, 4 * (B ^ 2 * A * L), by positivity, ?_⟩
  intro r δ h T hr hδ hδ1 hh hh1 hT he f hf N hN hn
  have hr0 : 0 < r := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hR : 1 ≤ k * r := one_le_mul_of_one_le_of_one_le hk1 hr
  have hR0 : 0 < k * r := by linarith
  have hfin : relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) < ⊤ := he.trans_lt ENNReal.ofReal_lt_top
  have hw : ∀ s ≥ 0, phaseNorm p (f s) ≤ ENNReal.ofReal W := hunif r δ hδ hδ1 (he.trans (ENNReal.ofReal_le_ofReal hh1)) f hf
  have hsol := sb_restrict (T := T) hf
  have hb : MassCoordAux.Bdd p W 0 T f (lcDatum ρ θ 0 r δ) := ⟨hp, hW.le, hT0, hsol, fun s hs => hw s hs.1⟩
  have hE0 : sbEntropy ρ θ f 0 ≤ h := by
    unfold sbEntropy
    rw [sb_entropy_init hf]
    exact ENNReal.toReal_le_of_le_ofReal hh.le he
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hT0 hsol
  have hdiam : ∀ s ∈ Icc 0 T, ∀ a b, |b - a| ≤ D * (1 + |y s b - y s a|) := by
    intro s hs a b
    rw [hy.space s hs a b]
    refine hlength p W (f s) hp hW.le (MassCoordAux.measurable_time hf.meas s) (hf.nonneg s hs.1) (hw s hs.1) ?_ a b
    have hfs := sb_entropy_finite hp hρ hθ hf hfin hs.1
    rw [← ENNReal.ofReal_toReal hfs.ne]
    exact ENNReal.ofReal_le_ofReal (((sb_entropy_drop hp hρ hθ hf hfin le_rfl hs.1).1.trans hE0).trans hh1)
  have hcover : ∀ s ∈ Icc 0 T, ∃ a : ℝ, ∀ x, |y s x| ≤ 2 * (k * r) → x ∈ Icc a (a + L * (k * r)) :=
    fun s hs => sb_cover hD hR (hdiam s hs)
  obtain ⟨φ, hφ, hφs, hφy⟩ := sb_spatial_cut hD hR hT0 hy.cont hdiam
  have hinit : sbMom χ 1 (k * r) (y 0) (fun z => f 0 z - eqGas ρ 0 θ z) = 2 * lcMass * r * δ := by
    rw [sb_mom_init hf]
    exact lc_initial hr0.le hR0 hχ (lc_initial_coord hp hW.le hK hT0 hr0.le hsol (fun s hs => hw s hs.1) hy)
  refine ⟨sbMom χ 1 (k * r) (y T) (fun z => f T z - eqGas ρ 0 θ z), ?_, ?_⟩
  · have h1 := (hnorm (k * r) hR (y T) _ (hcover T ⟨hT0, le_rfl⟩)).trans (mul_le_mul_right hn _)
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    calc _ ≤ C * (k * r) * N := h2
      _ = _ := by ring
  · have h1 := lc_opt (x := sbMom χ 1 (k * r) (y T) (fun z => f T z - eqGas ρ 0 θ z) - 2 * lcMass * r * δ)
      (b := B ^ 2 * A * L * T / (k * r)) hh (fun u hu => by
        have h2 := sb_change hp hρ hθ hf hfin hb hy hχ hR hφ hφs hφy hA hL 1 hS hcover le_rfl hT0 le_rfl hu
        rw [hinit, sub_zero] at h2
        have h3 : 0 ≤ sbEntropy ρ θ f T := ENNReal.toReal_nonneg
        have h4 : u * (sbEntropy ρ θ f 0 - sbEntropy ρ θ f T) ≤ u * h := mul_le_mul_of_nonneg_left (by linarith) hu.le
        have h5 : B ^ 2 * A * L * T / (u * (k * r)) = B ^ 2 * A * L * T / (k * r) / u := by field_simp
        rw [h5] at h2
        linarith)
    have h6 : 4 * (B ^ 2 * A * L * T / (k * r)) * h * r ≤ 4 * (B ^ 2 * A * L) * T * h := by
      have h7 : 4 * (B ^ 2 * A * L * T / (k * r)) * h * r = 4 * (B ^ 2 * A * L) * T * h / k := by field_simp
      rw [h7]
      exact div_le_self (by positivity) hk1
    exact (mul_le_mul_of_nonneg_right h1 hr0.le).trans h6

private lemma lc_scale {h t K : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (ht : 1 ≤ t) (hK : 1 ≤ K) :
    let q := h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)
    let r := K * t ^ (1 / 2 : ℝ)
    let δ := q / K
    1 ≤ r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ ^ 2 = h / K ∧
      r ^ 3 * δ ^ 2 = K * t * h := by
  let q := h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)
  let s := t ^ (1 / 2 : ℝ)
  have ht0 : 0 < t := by linarith
  have hK0 : 0 < K := by linarith
  have hs : 1 ≤ s := Real.one_le_rpow ht (by norm_num)
  have hs0 : 0 < s := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hs2 : s ^ 2 = t := by
    unfold s
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hq2 : q ^ 2 * s = h := by
    unfold q s
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_mul ht0.le,
      mul_assoc, ← Real.rpow_add ht0]
    norm_num
  have hq1 : q ≤ 1 := by
    have hle : q ^ 2 ≤ h := by
      rw [← hq2]
      exact le_mul_of_one_le_right (sq_nonneg _) hs
    nlinarith
  change 1 ≤ K * s ∧ 0 < q / K ∧ q / K ≤ 1 ∧
    K * s * (q / K) ^ 2 = h / K ∧ (K * s) ^ 3 * (q / K) ^ 2 = K * t * h
  refine ⟨one_le_mul_of_one_le_of_one_le hK hs, div_pos hq hK0,
    (div_le_one hK0).mpr (hq1.trans hK), ?_, ?_⟩
  · rw [← hq2]
    field_simp
    <;> ring
  · rw [← hs2, ← hq2]
    field_simp
    <;> ring

private lemma lc_scalar_lower {A B K r δ t h N u : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (ht : 0 < t) (hh : 0 < h)
    (hK : B ≤ lcMass ^ 2 * K) (hscale : r ^ 3 * δ ^ 2 = K * t * h)
    (hu : |u| ≤ A * r * N) (hd : (u - 2 * lcMass * r * δ) ^ 2 * r ≤ B * t * h) :
    lcMass * δ ≤ A * N := by
  have hb := lcMass_pos
  have he : (u - 2 * lcMass * r * δ) ^ 2 ≤ (lcMass * r * δ) ^ 2 := by
    apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ B * t * h := hd
      _ ≤ lcMass ^ 2 * K * t * h := by gcongr
      _ = lcMass ^ 2 * (r ^ 3 * δ ^ 2) := by rw [hscale]; ring
      _ = _ := by ring
  have hl : lcMass * r * δ ≤ u := by
    have hpos : 0 < lcMass * r * δ := by positivity
    by_contra! hlt
    have hneg : 0 < (lcMass * r * δ - u) * (3 * (lcMass * r * δ) - u) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  apply le_of_mul_le_mul_right _ hr
  calc
    lcMass * δ * r = lcMass * r * δ := by ring
    _ ≤ u := hl
    _ ≤ |u| := le_abs_self _
    _ ≤ A * r * N := hu
    _ = A * N * r := by ring

private lemma lc_centered_lower {p ρ θ A B K r δ t h : ℝ}
    (hA : 0 < A) (hr : 1 ≤ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht : 1 ≤ t) (hh : 0 < h) (hh1 : h ≤ 1)
    (hK : B ≤ lcMass ^ 2 * K) (hscale : r ^ 3 * δ ^ 2 = K * t * h)
    (he : relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h)
    (hpersist : ∀ r δ h T : ℝ,
      1 ≤ r → 0 ≤ δ → δ ≤ 1 → 0 < h → h ≤ 1 → 1 ≤ T →
      relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
      ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f (lcDatum ρ θ 0 r δ) →
      ∀ N : ℝ, 0 ≤ N →
      phaseNorm p (fun z => f T z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal N →
      ∃ u : ℝ, |u| ≤ A * r * N ∧
        (u - 2 * lcMass * r * δ) ^ 2 * r ≤ B * T * h)
    {f : ℝ → Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f (lcDatum ρ θ 0 r δ)) :
    ENNReal.ofReal (lcMass * δ / A) ≤ phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) := by
  let N := phaseNorm p (fun z => f t z - eqGas ρ 0 θ z)
  change _ ≤ N
  by_cases htop : N = ⊤
  · rw [htop]
    exact le_top
  have hn : N ≤ ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal htop).symm.le
  obtain ⟨u, hu, hd⟩ := hpersist r δ h t hr hδ.le hδ1 hh hh1 ht he f hf
    N.toReal ENNReal.toReal_nonneg hn
  have hl := lc_scalar_lower (by linarith : 0 < r) hδ (by linarith : 0 < t)
    hh hK hscale hu hd
  have hdiv : lcMass * δ / A ≤ N.toReal := (div_le_iff₀ hA).mpr (by linarith [mul_comm A N.toReal])
  exact (ENNReal.ofReal_le_ofReal hdiv).trans (ENNReal.ofReal_toReal htop).le

private lemma lc_unshift_lower {p ρ θ t d : ℝ} (hp : 0 ≤ p) (U : Vec3)
    (f : ℝ → Phase → ℝ)
    (hl : ENNReal.ofReal d ≤ phaseNorm p
      (fun z => f t (z.1 + (t - 0) * U 0, z.2 + U) - eqGas ρ 0 θ z)) :
    ENNReal.ofReal (d / ((Real.sqrt 2 * ang U) ^ p)) ≤
      phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
  let F := (Real.sqrt 2 * ang U) ^ p
  have hF : 0 < F := Real.rpow_pos_of_pos (mul_pos (by positivity) (ang_pos U)) _
  let N := phaseNorm p (fun z => f t z - eqGas ρ U θ z)
  have hs := phaseNorm_shift_le hp (fun z => f t z - eqGas ρ U θ z) ((t - 0) * U 0) U
  have hle : ENNReal.ofReal d ≤ ENNReal.ofReal F * N := by
    refine hl.trans (le_trans (le_of_eq ?_) hs)
    congr 1
    funext z
    simp only [eqGas, maxwellian_shift]
  change ENNReal.ofReal (d / F) ≤ N
  by_cases hn : N = ⊤
  · rw [hn]
    exact le_top
  have he : ENNReal.ofReal d ≤ ENNReal.ofReal (F * N.toReal) := by
    rw [ENNReal.ofReal_mul hF.le, ENNReal.ofReal_toReal hn]
    exact hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hF.le ENNReal.toReal_nonneg)).mp he
  have hd : d / F ≤ N.toReal := (div_le_iff₀ hF).mpr (by rwa [mul_comm])
  exact (ENNReal.ofReal_le_ofReal hd).trans (ENNReal.ofReal_toReal hn).le

end Private

set_option maxHeartbeats 800000 in
/-- **Proposition 4.1, (i):** the exponent `1/4` is the best possible for a class of data. The datum depends on `t`. -/
theorem lower_rate_class (H : CitedInputs) {p ρ θ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ≥ (1 : ℝ), ∃ f₀ : Phase → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h ∧
      phaseNorm p f₀ ≤ phaseNorm p (eqGas ρ U θ) + ENNReal.ofReal (C * h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)) ∧
      ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ →
        ENNReal.ofReal (c * h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ U θ z) := by
  obtain ⟨E, hE, hent⟩ := lc_entropy_const hρ hθ
  obtain ⟨P, hP, hnorm⟩ := lc_norm_const p ρ θ U
  obtain ⟨A, hA, B, hB, hpersist⟩ := lc_persistence H hp hρ hθ
  have hm := lcMass_pos
  let K := max 1 (max E (B / lcMass ^ 2))
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKE : E ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKB : B ≤ lcMass ^ 2 * K := by
    have hk : B / lcMass ^ 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < lcMass ^ 2)).mp hk
  let F := (Real.sqrt 2 * ang U) ^ p
  have hF : 0 < F := Real.rpow_pos_of_pos (mul_pos (by positivity) (ang_pos U)) _
  refine ⟨lcMass / (K * A * F), by positivity, P / K, by positivity, ?_⟩
  intro h hh t ht
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2
  let q := h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)
  let r := K * t ^ (1 / 2 : ℝ)
  let δ := q / K
  obtain ⟨hr, hδ, hδ1, hscale, hscale'⟩ := lc_scale hh0 hh1 ht hK
  have hr' : 1 ≤ r := hr
  have hδ' : 0 < δ := hδ
  have hδ1' : δ ≤ 1 := hδ1
  have hscale₁ : r * δ ^ 2 = h / K := hscale
  have hscale₂ : r ^ 3 * δ ^ 2 = K * t * h := hscale'
  have he : relEnt (lcDatum ρ θ 0 r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    apply (hent r δ (by linarith) hδ'.le).trans
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, hscale₁]
    calc
      _ ≤ K * (h / K) := mul_le_mul_of_nonneg_right hKE (by positivity)
      _ = h := by field_simp
  refine ⟨lcDatum ρ θ U r δ, lcDatum_meas _ _ _ _ _,
    lcDatum_nonneg hρ hθ U r hδ'.le, ?_, ?_, ?_⟩
  · rw [lc_entropy_shift]
    exact he
  · have heq : P / K * h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ) = P * δ := by
      unfold δ q
      ring
    rw [heq]
    exact hnorm r δ hδ'.le
  · intro f hf
    have hp0 : 0 ≤ p := by linarith
    have hf' := solution_shift hp0 hf U
    rw [lcDatum_shift] at hf'
    have hl := lc_centered_lower hA hr' hδ' hδ1' ht hh0 hh1 hKB hscale₂ he hpersist hf'
    have hl' := lc_unshift_lower hp0 U f hl
    have heq :
        lcMass / (K * A * F) * h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ) =
          lcMass * δ / A / F := by
      unfold δ q
      ring
    rw [heq]
    exact hl'

end DiffusionWaves
