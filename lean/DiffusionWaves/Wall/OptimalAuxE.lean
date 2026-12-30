-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.OptimalAuxC

public import DiffusionWaves.Wall.OptimalAuxD

public import DiffusionWaves.Wall.Growth
public import DiffusionWaves.Wall.UniformBound
public import DiffusionWaves.Wall.Global

public import DiffusionWaves.Wall.Entropy

public import DiffusionWaves.Wall.Restart

import Mathlib

@[expose] public section

/-!
# A layer far away from the wall
-/

namespace DiffusionWaves.WallOpt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

section Layer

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

private lemma lc_eq_meas (ρ θ : ℝ) : Measurable (eqGas ρ 0 θ) :=
  (lc_max_cont ρ θ 0).measurable.comp measurable_snd

/-- The Maxwellian with a layer around `X` that has a momentum parallel to the wall. -/
private noncomputable def lcDatum (ρ θ X r δ : ℝ) (z : Phase) : ℝ :=
  eqGas ρ 0 θ z +
    if z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall then δ else 0

private lemma lcDatum_meas (ρ θ X r δ : ℝ) :
    Measurable (lcDatum ρ θ X r δ) := by
  have hs : MeasurableSet {z : Phase | z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (lcBall_compact.measurableSet.preimage measurable_snd)
  exact (lc_eq_meas ρ θ).add (Measurable.ite hs measurable_const measurable_const)

private lemma lcDatum_nonneg {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (X r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (z : Phase) :
    0 ≤ lcDatum ρ θ X r δ z := by
  have h := (lc_max_pos hρ hθ 0 z.2).le
  unfold lcDatum eqGas
  split_ifs <;> linarith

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
    ∃ E > (0 : ℝ), ∀ X r δ : ℝ, 0 ≤ r → 0 ≤ δ →
      relEnt (lcDatum ρ θ X r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal (E * r * δ ^ 2) := by
  obtain ⟨v₀, hv₀, hmin⟩ := lcBall_compact.exists_isMinOn lcBall_nonempty
    (lc_max_cont ρ θ 0).continuousOn
  let m := maxwellian ρ 0 θ v₀
  have hm : 0 < m := lc_max_pos hρ hθ 0 v₀
  have hV : 0 < (volume lcBall).toReal :=
    ENNReal.toReal_pos lcBall_pos.ne' lcBall_compact.measure_lt_top.ne
  refine ⟨2 * (volume lcBall).toReal / m, by positivity, ?_⟩
  intro X r δ hr hδ
  let S : Set Phase := Icc (X - r) (X + r) ×ˢ lcBall
  have hS : MeasurableSet S :=
    measurableSet_Icc.prod lcBall_compact.measurableSet
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (relDensity (lcDatum ρ θ X r δ z) (eqGas ρ 0 θ z)) ≤
        S.indicator (fun _ => ENNReal.ofReal (δ ^ 2 / m)) z := by
    intro z
    have ha : 0 < eqGas ρ 0 θ z := lc_max_pos hρ hθ 0 z.2
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hz' : z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall := by
        simpa only [S, mem_prod] using hz
      rw [lcDatum, if_pos hz']
      apply ENNReal.ofReal_le_ofReal
      apply (lc_rel_add ha hδ).trans
      have hma : m ≤ eqGas ρ 0 θ z := hmin hz.2
      exact div_le_div_of_nonneg_left (sq_nonneg δ) hm hma
    · rw [indicator_of_notMem hz]
      have hz' : ¬(z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall) := by
        simpa only [S, mem_prod] using hz
      have h1 : relDensity (eqGas ρ 0 θ z) (eqGas ρ 0 θ z) = 0 := by
        unfold relDensity; rw [div_self ha.ne', Real.log_one]; ring
      rw [lcDatum, if_neg hz', add_zero, h1, ENNReal.ofReal_zero]
  have hvol : volume S = ENNReal.ofReal (2 * r) * volume lcBall := by
    change (volume.prod volume) (Icc (X - r) (X + r) ×ˢ lcBall) = _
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

private lemma lc_norm_const (p ρ θ : ℝ) :
    ∃ B > (0 : ℝ), ∀ X r δ : ℝ, 0 ≤ δ →
      mirrorNorm p (lcDatum ρ θ X r δ) ≤
        mirrorNorm p (eqGas ρ 0 θ) + ENNReal.ofReal (B * δ) := by
  have hc : Continuous (fun v : Vec3 => ang v) := by
    unfold ang angR
    fun_prop
  have hpw : Continuous (fun v : Vec3 => ang v ^ p) :=
    hc.rpow_const (fun v => Or.inl (ang_pos _).ne')
  obtain ⟨w, hw, hmax⟩ := lcBall_compact.exists_isMaxOn lcBall_nonempty hpw.continuousOn
  let B := ang w ^ p
  have hB : 0 < B := Real.rpow_pos_of_pos (ang_pos _) _
  refine ⟨B, hB, ?_⟩
  intro X r δ hδ
  unfold mirrorNorm
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict aboveMirror)
    (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |eqGas ρ 0 θ z|))] with z hz
  have hwgt : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  refine le_trans ?_ (add_le_add hz le_rfl)
  rw [← ENNReal.ofReal_add (mul_nonneg hwgt (abs_nonneg _)) (mul_nonneg hB.le hδ)]
  apply ENNReal.ofReal_le_ofReal
  unfold lcDatum
  split_ifs with h
  · have he : ang z.2 ^ p ≤ B := hmax h.2
    calc
      _ ≤ ang z.2 ^ p * (|eqGas ρ 0 θ z| + |δ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hwgt
      _ ≤ _ := by
        rw [abs_of_nonneg hδ, mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he hδ)
  · rw [add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hB.le hδ)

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

private lemma lc_initial {ρ θ X r δ R B : ℝ} (hr : 0 ≤ r) (hR : 0 < R) {χ Y : ℝ → ℝ} (hχ : ShearCut χ B)
    (hY : ∀ x ∈ Icc (X - r) (X + r), |Y x| ≤ R) :
    sbMom χ 1 R Y (fun z => lcDatum ρ θ X r δ z - eqGas ρ 0 θ z) = 2 * lcMass * r * δ := by
  have he : (fun z : ℝ × Vec3 => χ (Y z.1 / R) * (z.2 1 * (lcDatum ρ θ X r δ z - eqGas ρ 0 θ z))) =
      (Icc (X - r) (X + r) ×ˢ lcBall).indicator (fun z : ℝ × Vec3 => δ * z.2 1) := by
    funext z
    by_cases hz : z ∈ Icc (X - r) (X + r) ×ˢ lcBall
    · have hz' : z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall := by simpa only [mem_prod] using hz
      have h1 : |Y z.1 / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hY _ hz.1
      rw [indicator_of_mem hz, hχ.one _ h1, lcDatum, if_pos hz']
      ring
    · have hz' : ¬(z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall) := by simpa only [mem_prod] using hz
      rw [indicator_of_notMem hz, lcDatum, if_neg hz']
      ring
  have h2 : sbMom χ 1 R Y (fun z => lcDatum ρ θ X r δ z - eqGas ρ 0 θ z) =
      ∫ z : ℝ × Vec3, χ (Y z.1 / R) * (z.2 1 * (lcDatum ρ θ X r δ z - eqGas ρ 0 θ z)) ∂((volume : Measure ℝ).prod (volume : Measure Vec3)) := rfl
  rw [h2, he, integral_indicator (measurableSet_Icc.prod lcBall_compact.measurableSet),
    setIntegral_prod_mul (fun _ : ℝ => δ) (fun v : Vec3 => v 1), setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ X + r - (X - r))]
  change (X + r - (X - r)) * δ * lcMass = _
  ring

/-- The solution above the wall has a bound that depends only on `p` and `M`. -/
private lemma lc_uniform {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ W ≥ (0 : ℝ), (∀ v, ang v ^ p * maxwellian ρ 0 θ v ≤ W) ∧ ∀ X r δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      relEnt (lcDatum ρ θ X r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal 1 → ∀ α ∈ Icc (0 : ℝ) 1,
      ∀ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f (lcDatum ρ θ X r δ) →
        ∀ s ≥ 0, mirrorNorm p (f s) ≤ ENNReal.ofReal W := by
  obtain ⟨K, hK, hKb⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  obtain ⟨B, hB, hn⟩ := lc_norm_const p ρ θ
  obtain ⟨C, hC, _, _, hbound⟩ := wall_bound hp hρ hθ (h := 1) zero_le_one
  have hM : mirrorNorm p (eqGas ρ 0 θ) ≤ ENNReal.ofReal K := by
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
    unfold eqGas
    rw [abs_of_pos (maxwellian_pos hρ hθ 0 z.2)]
    exact hKb _
  have hC0 : 0 ≤ C := by linarith
  have hKB : 1 ≤ 1 + K + B := by linarith
  refine ⟨C * (1 + K + B) + K, by positivity, fun v => (hKb v).trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro X r δ hδ hδ1 he α hα f hf s hs
  have hf0 : mirrorNorm p (lcDatum ρ θ X r δ) ≤ ENNReal.ofReal (1 + K + B) := by
    refine (hn X r δ hδ).trans ((add_le_add hM le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add hK.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_of_le_one_right hB.le hδ1
    linarith
  have hent : mirrorEnt (lcDatum ρ θ X r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal 1 :=
    (setLIntegral_le_lintegral _ _).trans he
  refine ((hbound α (1 + K + B) f _ hα ⟨hf, hf0, hent⟩).1 s hs).trans ?_
  calc ENNReal.ofReal C * max 1 (mirrorNorm p (lcDatum ρ θ X r δ)) ≤ ENNReal.ofReal C * ENNReal.ofReal (1 + K + B) := by
        refine mul_le_mul_right (max_le ?_ hf0) _
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hKB
    _ = ENNReal.ofReal (C * (1 + K + B)) := (ENNReal.ofReal_mul hC0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hK.le)

/-- The momentum of the layer stays near its value at the time zero. -/
private lemma lc_persistence {p ρ θ : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ r δ h T : ℝ,
      1 ≤ r → 0 ≤ δ → δ ≤ 1 → 0 < h → h ≤ 1 → 1 ≤ T → ∃ X : ℝ,
      relEnt (lcDatum ρ θ X r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f (lcDatum ρ θ X r δ) →
      ∀ s ∈ Icc 0 T, ∀ N : ℝ, 0 ≤ N →
      mirrorNorm p (fun z => f s z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal N →
      ∃ u : ℝ, |u| ≤ A * r * N ∧
        (u - 2 * lcMass * r * δ) ^ 2 * r ≤ B * T * h := by
  obtain ⟨W, hW, hWM, hunif⟩ := lc_uniform hp hρ hθ
  obtain ⟨D, hD, hlength⟩ := gas_length hρ hθ 1
  obtain ⟨χ, B, hχ⟩ := sb_cut_exists
  obtain ⟨A, hA, hS⟩ := shearFlux_young (i := 1) hp hW (by decide)
  have hB := hχ.pos
  set L := 10 * D with hLd
  have hL : 0 < L := by positivity
  obtain ⟨C, hC, hnorm⟩ := sb_mom_norm hp hL hχ 1
  obtain ⟨K, hKd⟩ : ∃ K : NNReal, K = MassCoordAux.momC p W + MassCoordAux.momC p W := ⟨_, rfl⟩
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  set k : ℝ := (K : ℝ) + 1 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith
  have hk0 : 0 < k := by linarith
  refine ⟨C * k, by positivity, 4 * (B ^ 2 * A * L), by positivity, ?_⟩
  intro r δ h T hr hδ hδ1 hh hh1 hT
  have hr0 : 0 < r := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hR : 1 ≤ k * r := one_le_mul_of_one_le_of_one_le hk1 hr
  have hR0 : 0 < k * r := by linarith
  set E : ℝ := D * (1 + (2 * (k * r) + K * T)) with hE
  have hE0 : 0 < E := by positivity
  set X : ℝ := E + 2 + r with hX
  refine ⟨X, ?_⟩
  intro he α hα f hf s hs N hN hn
  have hw : ∀ s ≥ 0, mirrorNorm p (f s) ≤ ENNReal.ofReal W :=
    hunif X r δ hδ hδ1 (he.trans (ENNReal.ofReal_le_ofReal hh1)) α hα f hf
  have hsol : IsWallSolution p α ρ θ (Icc 0 T) f (lcDatum ρ θ X r δ) := hf.restrict fun u hu => hu.1
  have hb : HalfGas p W 0 T (wallExt ρ θ f) := ext_half hp hρ hθ hT0 hWM hsol fun u hu => hw u hu.1
  have hent0 : mirrorEnt (f 0) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    have h1 : mirrorEnt (f 0) (eqGas ρ 0 θ) = mirrorEnt (lcDatum ρ θ X r δ) (eqGas ρ 0 θ) := by
      unfold mirrorEnt
      refine lintegral_congr_ae ?_
      filter_upwards [hf.init] with z hz
      rw [hz]
    rw [h1]
    exact (setLIntegral_le_lintegral _ _).trans he
  have hent : ∀ u ∈ Icc 0 T, mirrorEnt (f u) (eqGas ρ 0 θ) + wallProd f 0 u ≤ ENNReal.ofReal h := fun u hu =>
    (wall_entropy hp hρ hθ hα hsol le_rfl hu.1 hu.2).trans hent0
  obtain ⟨y, hy⟩ := half_massCoord (x₀ := X) hb
  have hlip := half_lipschitz hb hy
  rw [← hKd] at hlip
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hdiam : ∀ u ∈ Icc 0 T, ∀ a b, |b - a| ≤ D * (1 + |y u b - y u a|) := by
    intro u hu a b
    rw [hy.space u hu a b]
    refine hlength p W (wallExt ρ θ f u) hp hW (MassCoordAux.measurable_time hb.meas u) (hb.nonneg u hu) (hb.bd u hu) ?_ a b
    rw [ext_ent hρ hθ]
    exact (le_self_add.trans (hent u hu)).trans (ENNReal.ofReal_le_ofReal hh1)
  have hcover : ∀ u ∈ Icc 0 T, ∃ a : ℝ, ∀ x, |y u x| ≤ 2 * (k * r) → x ∈ Icc a (a + L * (k * r)) :=
    fun u hu => sb_cover hD hR (hdiam u hu)
  have hyX : ∀ u ∈ Icc 0 T, |y u X| ≤ K * T := by
    intro u hu
    have h1 := hlip.dist_le_mul _ (show ((u, X) : ℝ × ℝ) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨hu, mem_univ _⟩) _
      (show ((0, X) : ℝ × ℝ) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨h0, mem_univ _⟩)
    have h2 : |y u X| ≤ (K : ℝ) * |u| := by
      simpa [Function.uncurry, hy.base, Prod.dist_eq, Real.dist_eq, abs_nonneg] using h1
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [abs_of_nonneg hu.1]
    exact hu.2
  have hin : ∀ u ∈ Icc 0 T, ∀ x, |y u x| ≤ 2 * (k * r) → x ∈ Icc 2 (X + E + 2) := by
    intro u hu x hx
    have h1 : |x - X| ≤ E := (hdiam u hu X x).trans (mul_le_mul_of_nonneg_left
      (by linarith [abs_sub (y u x) (y u X), hyX u hu]) hD.le)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor <;> linarith
  obtain ⟨φ, hφ, hφs, hφ0, hφ1⟩ := half_cut (U := X + E + 2) (by linarith)
  have hφy : ∀ u ∈ Icc 0 T, ∀ x, |y u x| ≤ 2 * (k * r) → φ x = 1 ∧ deriv φ x = 0 :=
    fun u hu x hx => hφ1 x (hin u hu x hx)
  have hinit : sbMom χ 1 (k * r) (y 0) (fun z => wallExt ρ θ f 0 z - eqGas ρ 0 θ z) = 2 * lcMass * r * δ := by
    have h1 : sbMom χ 1 (k * r) (y 0) (fun z => wallExt ρ θ f 0 z - eqGas ρ 0 θ z) =
        sbMom χ 1 (k * r) (y 0) (fun z => lcDatum ρ θ X r δ z - eqGas ρ 0 θ z) := by
      unfold sbMom
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' above_meas).mp hf.init] with z hz
      have h2 : wallExt ρ θ f 0 z = lcDatum ρ θ X r δ z := by
        unfold wallExt
        by_cases hz0 : 0 < z.1
        · rw [if_pos hz0]; exact hz hz0
        · have hz1 : ¬(z.1 ∈ Icc (X - r) (X + r) ∧ z.2 ∈ lcBall) := fun h3 => hz0 (by linarith [h3.1.1])
          rw [if_neg hz0, lcDatum, if_neg hz1, add_zero]
          rfl
      rw [h2]
    rw [h1]
    refine lc_initial hr0.le hR0 hχ fun x hx => ?_
    have h2 := hlip.dist_le_mul _ (show ((0, x) : ℝ × ℝ) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨h0, mem_univ _⟩) _
      (show ((0, X) : ℝ × ℝ) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨h0, mem_univ _⟩)
    have h3 : |y 0 x| ≤ (K : ℝ) * |x - X| := by
      simpa [Function.uncurry, hy.base, Prod.dist_eq, Real.dist_eq, abs_nonneg] using h2
    have h4 : |x - X| ≤ r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc _ ≤ (K : ℝ) * |x - X| := h3
      _ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left h4 hK0
      _ ≤ _ := by rw [hk]; nlinarith
  refine ⟨sbMom χ 1 (k * r) (y s) (fun z => wallExt ρ θ f s z - eqGas ρ 0 θ z), ?_, ?_⟩
  · have h1 := (hnorm (k * r) hR (y s) _ (hcover s hs)).trans (mul_le_mul_right ((ext_norm (ρ := ρ) (θ := θ) f s).trans hn) _)
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    calc _ ≤ C * (k * r) * N := h2
      _ = _ := by ring
  · have h1 := lc_opt (x := sbMom χ 1 (k * r) (y s) (fun z => wallExt ρ θ f s z - eqGas ρ 0 θ z) - 2 * lcMass * r * δ)
      (b := B ^ 2 * A * L * T / (k * r)) hh (fun u hu => by
        have h2 := half_change hρ hθ hb hy hχ hR hφ hφs one_pos hφ0 hφy hA hL 1 hS hcover hs hh.le
          (by rw [ext_prod]; exact le_add_self.trans (hent s hs)) hu
        rw [hinit, sub_zero] at h2
        have h5 : B ^ 2 * A * L * T / (u * (k * r)) = B ^ 2 * A * L * T / (k * r) / u := by field_simp
        have h6 : B ^ 2 * A * L * s / (u * (k * r)) ≤ B ^ 2 * A * L * T / (u * (k * r)) := by
          have := hs.2
          gcongr
        rw [h5] at h6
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

end Layer

set_option maxHeartbeats 800000 in
/-- For every time `t` there is a datum whose solution stays away from `M` until the time `t`. The numbers `c` and `C`
do not depend on `α`, `h` and `t`. -/
theorem wall_rate_class {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ≥ (1 : ℝ), ∃ f₀ : Phase → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
      mirrorEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h ∧
      mirrorNorm p f₀ ≤ mirrorNorm p (eqGas ρ 0 θ) + ENNReal.ofReal (C * (h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ))) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f f₀ → ∀ s ∈ Icc 0 t,
        ENNReal.ofReal (c * (h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ))) ≤ mirrorNorm p (fun z => f s z - eqGas ρ 0 θ z) := by
  obtain ⟨E, hE, hent⟩ := lc_entropy_const hρ hθ
  obtain ⟨P, hP, hnorm⟩ := lc_norm_const p ρ θ
  obtain ⟨A, hA, B, hB, hpersist⟩ := lc_persistence hp hρ hθ
  have hm := lcMass_pos
  let K := max 1 (max E (B / lcMass ^ 2))
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKE : E ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKB : B ≤ lcMass ^ 2 * K := by
    have hk : B / lcMass ^ 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < lcMass ^ 2)).mp hk
  refine ⟨lcMass / (K * A), by positivity, P / K, by positivity, ?_⟩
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
  obtain ⟨X, hX⟩ := hpersist r δ h t hr' hδ'.le hδ1' hh0 hh1 ht
  have he : relEnt (lcDatum ρ θ X r δ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    apply (hent X r δ (by linarith) hδ'.le).trans
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, hscale₁]
    calc
      _ ≤ K * (h / K) := mul_le_mul_of_nonneg_right hKE (by positivity)
      _ = h := by field_simp
  refine ⟨lcDatum ρ θ X r δ, lcDatum_meas _ _ _ _ _,
    lcDatum_nonneg hρ hθ X r hδ'.le, (setLIntegral_le_lintegral _ _).trans he, ?_, ?_⟩
  · have heq : P / K * (h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)) = P * δ := by
      unfold δ q
      ring
    rw [heq]
    exact hnorm X r δ hδ'.le
  · intro α hα f hf s hs
    have heq : lcMass / (K * A) * (h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)) = lcMass * δ / A := by
      unfold δ q
      ring
    rw [heq]
    by_cases htop : mirrorNorm p (fun z => f s z - eqGas ρ 0 θ z) = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨u, hu, hd⟩ := hX he α hα f hf s hs _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal htop).symm.le
    have hl := lc_scalar_lower (by linarith : 0 < r) hδ' (by linarith : 0 < t) hh0 hKB hscale₂ hu hd
    refine (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hA).mpr ?_)).trans (ENNReal.ofReal_toReal htop).le
    linarith

end DiffusionWaves.WallOpt
