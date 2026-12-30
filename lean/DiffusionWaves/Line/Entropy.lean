-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.TimeShift

public import GasFollowsEuler.Steps.EntropyCutoff

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.Restart

public import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def lineRef (ρ θ : ℝ) : Ref where
  τ := fun _ _ => ρ⁻¹
  u := fun _ _ => 0
  θ := fun _ _ => θ

private noncomputable def lineConst (ρ θ : ℝ) : RefConst where
  m := min 1 (min ρ⁻¹ θ)
  B := max 1 (max ρ⁻¹ θ)
  C := 1
  α := 1
  l₀ := 2
  Cl := fun _ => 0

private lemma lineConst_good {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    (lineConst ρ θ).Good := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min zero_lt_one (lt_min (inv_pos.mpr hρ) hθ)
  · exact min_le_left _ _
  · exact le_max_left _ _
  · exact le_rfl
  · exact zero_lt_one
  · norm_num [lineConst]
  · intro l
    exact le_rfl

private lemma lineRef_a (ρ θ t y : ℝ) : (lineRef ρ θ).a t y = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) y = 0
  simp

private lemma lineRef_b (ρ θ t y : ℝ) : (lineRef ρ θ).b t y = 0 := by
  change deriv (fun _ : ℝ => θ) y = 0
  simp

private lemma lineRef_r₀ (ρ θ t y : ℝ) : (lineRef ρ θ).r₀ t y = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) t + deriv (fun _ : ℝ => θ / ρ⁻¹) y = 0
  simp

private lemma second_const (c t y : ℝ) :
    Ref.second (fun _ _ => c) t y = 0 := by
  have hd : deriv (fun _ : ℝ => c) = fun _ => 0 := by
    funext x
    simp
  simp [Ref.second, hd]

private lemma lineRef_isRef {a T : ℝ} (ha : 1 ≤ a) (ρ θ : ℝ) :
    IsRef (lineConst ρ θ) a T (lineRef ρ θ) (fun _ _ => 0) (fun _ _ => 0) := by
  refine
    { smooth_τ := ?_
      smooth_u := ?_
      smooth_θ := ?_
      box_τ := ?_
      box_u := ?_
      box_θ := ?_
      mass := ?_
      energy := ?_
      A_meas := ?_
      A_nonneg := ?_
      slopes := ?_
      A_le := ?_
      A_int := ?_
      r_meas := ?_
      r_lower := ?_
      r₀_le := ?_
      r_le := ?_
      r_int₁ := ?_
      r_sup := ?_
      r_int := ?_ }
  · intro t ht y
    exact contDiffAt_const
  · intro t ht y
    exact contDiffAt_const
  · intro t ht y
    exact contDiffAt_const
  · intro t ht y
    exact ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩
  · intro t ht y
    change |(0 : ℝ)| ≤ max 1 (max ρ⁻¹ θ)
    rw [abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · intro t ht y
    exact ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  · intro t ht y
    rw [lineRef_a]
    simp [lineRef]
  · intro t ht y
    rw [lineRef_a]
    simp [lineRef]
  · exact measurable_const
  · intro t ht y
    exact le_rfl
  · intro t ht y
    rw [lineRef_a, lineRef_b]
    simp [lineRef]
  · intro t ht y
    exact div_nonneg zero_le_one (zero_le_one.trans (ha.trans ht.1))
  · intro t ht l hl
    have hl' : l ≠ 0 := ne_of_gt (zero_lt_one.trans_le hl)
    simp [lineConst, Real.zero_rpow hl']
  · exact measurable_const
  · intro t ht y
    rw [lineRef_r₀]
    change 0 ^ 2 + |(0 : ℝ)| + Ref.second (fun _ _ => ρ⁻¹) t y +
      Ref.second (fun _ _ => 0) t y + Ref.second (fun _ _ => θ) t y ≤ 0
    simp [second_const]
  · intro t ht y
    simp [lineRef_r₀]
  · intro t ht y
    exact zero_le_one
  · intro t ht
    simp
  · refine ⟨fun _ => 0, measurable_const, fun _ _ _ => le_rfl, ?_⟩
    simp
  · intro l hl
    have hl' : 0 < l := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hl
    have hi : 0 < 1 / l := one_div_pos.mpr hl'
    simp [lineConst, Real.zero_rpow hl'.ne', ENNReal.zero_rpow_of_pos hi, hl']

private lemma lineRef_balance (ρ θ t y : ℝ) (g : Vec3 → ℝ) :
    balance (lineRef ρ θ) t y g = 0 := by
  simp [balance, lineRef_a, lineRef_b, lineRef_r₀]

private lemma lineRef_gas (ρ θ : ℝ) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) :
    refGas (lineRef ρ θ) y t z = eqGas ρ 0 θ z := by
  simp [refGas, Ref.gas, Ref.state, State.gas, lineRef, eqGas]

private noncomputable def lineD (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  relDensity (f t z) (eqGas ρ 0 θ z)

private lemma lineRef_wEnt (ρ θ : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (z : Phase) :
    wEnt (lineRef ρ θ) y f t z = θ * lineD ρ θ f t z := by
  unfold wEnt
  rw [lineRef_gas]
  rfl

private lemma lineD_meas {ρ θ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable (lineD ρ θ f t) := by
  have hm : Measurable (eqGas ρ 0 θ) := by
    unfold eqGas maxwellian
    fun_prop
  have hg := MassCoordAux.measurable_time hf t
  unfold lineD relDensity
  fun_prop

private lemma lineD_nonneg {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {t : ℝ} (hf : ∀ z, 0 ≤ f t z) (z : Phase) :
    0 ≤ lineD ρ θ f t z := by
  apply relEntropy_integrand_nonneg (hf z)
  unfold eqGas maxwellian
  positivity

private lemma line_ang_one (v : Vec3) : 1 ≤ ang v := by
  have h := (ec_pow_le3 v).1
  rw [← (ec_pow_le3 v).2.2.2] at h
  have hv := ang_pos v
  by_contra! h'
  have h'' : 0 < ang v ^ 2 + ang v + 1 := by positivity
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h') h'']

private lemma line_decay {p W A x : ℝ} (hA : 0 < A) (hW : 0 ≤ W)
    (hx : 0 ≤ x) (hb : ENNReal.ofReal (A ^ p * |x|) ≤ ENNReal.ofReal W) :
    x ≤ W * A ^ (-p) := by
  have h := (ENNReal.ofReal_le_ofReal_iff hW).mp hb
  rw [abs_of_nonneg hx] at h
  rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hA p)]
  exact (mul_comm x _).le.trans h

private lemma line_density_upper {ρ θ W : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Vec3) (x : ℝ), 0 ≤ x → x ≤ W →
      relDensity x (maxwellian ρ 0 θ v) ≤ x * (K * ang v ^ 2) + maxwellian ρ 0 θ v := by
  let L := Real.log ρ - 3 / 2 * Real.log (2 * Real.pi) - 3 / 2 * Real.log θ
  let B := (2 * ang 0) ^ 2 / (2 * θ)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨W + |L| + B, by positivity, ?_⟩
  intro v x hx hxW
  have hm : 0 < maxwellian ρ 0 θ v := by
    unfold maxwellian
    positivity
  have hv := line_ang_one v
  have hv2 : 1 ≤ ang v ^ 2 := by nlinarith
  have hvn : ‖v‖ ≤ 2 * ang 0 * ang v := by
    simpa [sub_zero, mul_assoc, mul_left_comm, mul_comm] using norm_sub_le_two_ang_mul v 0
  have hvn2 : ‖v‖ ^ 2 ≤ (2 * ang 0) ^ 2 * ang v ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hvn 2
  have hq : ‖v‖ ^ 2 / (2 * θ) ≤ B * ang v ^ 2 := by
    unfold B
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hvn2 (by positivity)
  have hxlog : x * Real.log x ≤ x * W := by
    rcases hx.eq_or_lt with rfl | hx'
    · simp
    · exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hx').trans (by linarith)) hx'.le
  have hcoef : W - L + ‖v‖ ^ 2 / (2 * θ) ≤ (W + |L| + B) * ang v ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ W + |L| by positivity)
    nlinarith [neg_le_abs L]
  rw [ec_relDensity hx hm, ec_log_max hρ hθ, sub_zero]
  change x * Real.log x - x * (L - ‖v‖ ^ 2 / (2 * θ)) - x + _ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hcoef hx]

set_option maxHeartbeats 1000000 in
private lemma line_majorant {p ρ θ a T : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (haT : a ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀) :
    ∃ G : Vec3 → ℝ, Integrable G volume ∧ (∀ v, 0 ≤ G v) ∧
      ∀ s ∈ Icc a T, ∀ᵐ z : Phase ∂volume,
        lineD ρ θ f s z ≤ G z.2 ∧ |z.2 0| * lineD ρ θ f s z ≤ G z.2 := by
  obtain ⟨W, hW⟩ := MassCoordAux.Bdd.exists hp haT hf
  obtain ⟨K, hK, hK'⟩ := line_density_upper hρ hθ hW.hW
  obtain ⟨M, hM, hM'⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  let G : Vec3 → ℝ := fun v => (W * K + M) * ang v ^ (-(p - 3))
  have hW0 := hW.hW
  refine ⟨G, (integrable_ang_rpow_neg (α := p - 3) (by linarith)).const_mul _, ?_, ?_⟩
  · intro v
    have hv := ang_pos v
    unfold G
    positivity
  intro s hs
  have hb := hW.bd s hs
  unfold phaseNorm at hb
  have hae : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |f s z|) ≤
      essSup (fun w : Phase => ENNReal.ofReal (ang w.2 ^ p * |f s w|)) volume := by
    apply ae_le_essSup
    all_goals exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [hae] with z hz
  have hA := ang_pos z.2
  have hA1 := line_ang_one z.2
  have hx := hf.nonneg s hs z
  have hd := line_decay hA hW0 hx (hz.trans hb)
  have hxp : f s z ≤ W := by
    have hpow : ang z.2 ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)
    exact hd.trans ((mul_le_mul_of_nonneg_left hpow hW0).trans (mul_one W).le)
  have hm : maxwellian ρ 0 θ z.2 ≤ M * ang z.2 ^ (-p) := by
    rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hA p)]
    exact (mul_comm _ _).le.trans (hM' z.2)
  have hA2 : 1 ≤ ang z.2 ^ 2 := by nlinarith
  have hpw : 0 ≤ ang z.2 ^ (-p) := Real.rpow_nonneg hA.le _
  have hD : lineD ρ θ f s z ≤ (W * K + M) * (ang z.2 ^ (-p) * ang z.2 ^ 2) := by
    have h₁ := hK' z.2 (f s z) hx hxp
    have h₂ := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ K * ang z.2 ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hA2
      (show 0 ≤ M * ang z.2 ^ (-p) by positivity)
    unfold lineD eqGas
    nlinarith
  have hpow : ang z.2 ^ (-p) * ang z.2 ^ 2 * ang z.2 = ang z.2 ^ (-(p - 3)) := by
    rw [mul_assoc, ← pow_succ, (ec_pow_le3 z.2).2.2.2, ← Real.rpow_add hA]
    congr 1
    ring
  have hDG : ang z.2 * lineD ρ θ f s z ≤ G z.2 := by
    calc
      _ ≤ ang z.2 * ((W * K + M) * (ang z.2 ^ (-p) * ang z.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hD hA.le
      _ = (W * K + M) * (ang z.2 ^ (-p) * ang z.2 ^ 2 * ang z.2) := by ring
      _ = G z.2 := by rw [hpow]
  have hnn := lineD_nonneg hρ hθ (hf.nonneg s hs) z
  exact ⟨(by simpa using (mul_le_mul_of_nonneg_right hA1 hnn).trans hDG),
    (mul_le_mul_of_nonneg_right (MassCoordAux.abs_v0_le z.2) hnn).trans hDG⟩

private lemma line_shift_solution {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) :
    IsSolution 1 p 1 (Icc 1 (T + 1)) (fun s => f (s - 1)) f₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hf.meas.comp
      (show Measurable (fun q : ℝ × Phase => (q.1 - 1, q.2)) by fun_prop)
  · intro s hs z
    exact hf.nonneg (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ z
  · intro b hb
    obtain ⟨W, hW⟩ := hf.bounded (b - 1)
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨W, ?_⟩
    intro s hs
    exact hW (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simpa using hf.init
  · filter_upwards [hf.mild] with z hz
    intro s hs
    obtain ⟨hi, he⟩ := hz (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [sub_zero] at hi he
    let g : ℝ → ℝ := fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2
    have hi' : IntervalIntegrable g volume 0 (s - 1) := hi
    have hshift : IntervalIntegrable (fun r => g (r - 1)) volume 1 s := by
      simpa only [sub_neg_eq_add, zero_add, sub_add_cancel, ← sub_eq_add_neg] using
        hi'.comp_add_right (-1)
    have heq : (∫ r in (1 : ℝ)..s, g (r - 1)) = ∫ r in (0 : ℝ)..(s - 1), g r := by
      simpa only [sub_self] using
        (intervalIntegral.integral_comp_sub_right (a := (1 : ℝ)) (b := s) g 1)
    refine ⟨hshift, ?_⟩
    change f (s - 1) (z.1 + (s - 1) * z.2 0, z.2) =
      f (1 - 1) z + (1 : ℝ)⁻¹ * ∫ r in (1 : ℝ)..s, g (r - 1)
    rw [heq, sub_self]
    exact he

private lemma line_shift_prod (f : ℝ → Phase → ℝ) (a t : ℝ) :
    totalProd (fun s => f (s - 1)) (a + 1) (t + 1) = totalProd f a t := by
  let d : ℝ → ℝ≥0∞ := fun s => ∫⁻ x : ℝ, entProd (fun v => f s (x, v))
  have he :
      (Icc (a + 1) (t + 1)).indicator (fun s => d (s - 1)) =
        fun s => (Icc a t).indicator d (s + (-1)) := by
    funext s
    have hm : s ∈ Icc (a + 1) (t + 1) ↔ s - 1 ∈ Icc a t := by
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp only [Set.indicator, hm, ← sub_eq_add_neg]
  change (∫⁻ s in Icc (a + 1) (t + 1), d (s - 1)) = ∫⁻ s in Icc a t, d s
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    he, lintegral_add_right_eq_self]

private lemma line_cutoff_exists :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ χ : ℝ → ℝ,
      ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x, |x| ≤ R → χ x = 1) ∧
      (∀ x, 2 * R < |x| → χ x = 0) ∧
      (∀ x, |deriv χ x| ≤ C / R) ∧
      (∀ x, 2 * R < |x| → deriv χ x = 0) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ 1 ⇑φ := φ.contDiff
  have hφ0 (x : ℝ) (hx : 2 < |x|) : φ x = 0 := by
    apply φ.zero_of_le_dist
    change 2 ≤ dist x 0
    simpa [Real.dist_eq] using hx.le
  have hd0 (x : ℝ) (hx : 2 < |x|) : deriv (⇑φ) x = 0 := by
    have he : (⇑φ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact hφ0 y hy
    rw [he.deriv_eq]
    simp
  have hd : Continuous (deriv (⇑φ)) := hφ.continuous_deriv le_rfl
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hd.abs.continuousOn
  let C := |deriv (⇑φ) x₀|
  have hC : 0 ≤ C := abs_nonneg _
  have hbd (x : ℝ) : |deriv (⇑φ) x| ≤ C := by
    by_cases hx : |x| ≤ 2
    · exact hmax (abs_le.mp hx)
    · rw [hd0 x (lt_of_not_ge hx), abs_zero]
      exact hC
  refine ⟨C, hC, ?_⟩
  intro R hR
  let χ : ℝ → ℝ := fun x => φ (x / R)
  have hzero (x : ℝ) (hx : 2 * R < |x|) : χ x = 0 := by
    apply hφ0
    rw [abs_div, abs_of_pos hR]
    exact (lt_div_iff₀ hR).mpr hx
  have hder (x : ℝ) : deriv χ x = deriv (⇑φ) (x / R) * (1 / R) := by
    exact ((hφ.differentiable one_ne_zero (x / R)).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const R)).deriv
  refine ⟨χ, hφ.comp (contDiff_id.div_const R), ?_, fun x => φ.nonneg, fun x => φ.le_one,
    ?_, hzero, ?_, ?_⟩
  · change IsCompact (tsupport χ)
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ)
      (s := Icc (-(2 * R)) (2 * R))
    apply closure_minimal _ isClosed_Icc
    intro x hx
    apply abs_le.mp
    by_contra! h
    exact hx (hzero x h)
  · intro x hx
    apply φ.one_of_mem_closedBall
    change dist (x / R) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
    exact hx
  · intro x
    rw [hder, abs_mul, abs_of_pos (one_div_pos.mpr hR), ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hbd _) hR.le
  · intro x hx
    have hu : 2 < |x / R| := by
      rw [abs_div, abs_of_pos hR]
      exact (lt_div_iff₀ hR).mpr hx
    rw [hder, hd0 _ hu, zero_mul]

private noncomputable def lineBox (R : ℝ) : ℝ → ℝ :=
  (Icc (-(2 * R)) (2 * R)).indicator (fun _ => 1)

private lemma lineBox_nonneg (R x : ℝ) : 0 ≤ lineBox R x := by
  unfold lineBox
  by_cases hx : x ∈ Icc (-(2 * R)) (2 * R) <;> simp [hx]

private lemma lineBox_int (R : ℝ) : Integrable (lineBox R) volume := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(2 * R)) (2 * R)) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  unfold lineBox
  exact (integrable_indicator_iff measurableSet_Icc).mpr hi

private lemma lineBox_integral {R : ℝ} (hR : 0 < R) :
    (∫ x, lineBox R x) = 4 * R := by
  unfold lineBox
  rw [integral_indicator measurableSet_Icc, setIntegral_const]
  simp only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith :
    0 ≤ 2 * R - -(2 * R)), smul_eq_mul, mul_one]
  ring

private lemma lineBox_prod {G : Vec3 → ℝ} (hG : Integrable G volume) (R : ℝ) :
    Integrable (fun z : Phase => lineBox R z.1 * G z.2) volume := by
  exact (lineBox_int R).mul_prod hG

private lemma lineBox_prod_integral {G : Vec3 → ℝ} (hG : Integrable G volume)
    {R : ℝ} (hR : 0 < R) :
    (∫ z : Phase, lineBox R z.1 * G z.2) = 4 * R * ∫ v, G v := by
  change (∫ z : ℝ × Vec3, lineBox R z.1 * G z.2
    ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) = _
  rw [integral_prod_mul, lineBox_integral hR]

private lemma line_endpoint_int {R : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχs : ∀ x, 2 * R < |x| → χ x = 0)
    {d : Phase → ℝ} (hd : Measurable d) (hd0 : ∀ z, 0 ≤ d z)
    {G : Vec3 → ℝ} (hG : Integrable G volume) (hG0 : ∀ v, 0 ≤ G v)
    (hb : ∀ᵐ z : Phase ∂volume, d z ≤ G z.2) :
    Integrable (fun z : Phase => χ z.1 * d z) volume := by
  apply (lineBox_prod hG R).mono'
    ((hχ.measurable.comp measurable_fst).mul hd).aestronglyMeasurable
  filter_upwards [hb] with z hz
  change ‖χ z.1 * d z‖ ≤ lineBox R z.1 * G z.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ0 _) (hd0 _))]
  by_cases hx : |z.1| ≤ 2 * R
  · have hm : z.1 ∈ Icc (-(2 * R)) (2 * R) := abs_le.mp hx
    simp only [lineBox, Set.indicator_of_mem hm, one_mul]
    exact (mul_le_of_le_one_left (hd0 _) (hχ1 _)).trans hz
  · rw [hχs _ (lt_of_not_ge hx), zero_mul]
    exact mul_nonneg (lineBox_nonneg _ _) (hG0 _)

private lemma line_integral_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u w : Ω → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x)
    (h : ∀ᵐ x ∂μ, u x ≤ w x) : (∫ x, u x ∂μ) ≤ ∫ x, w x ∂μ := by
  by_cases hu : Integrable u μ
  · exact integral_mono_ae hu hw h
  · rw [integral_undef hu]
    exact integral_nonneg hw0

private lemma line_flux_bound {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {χ : ℝ → ℝ} (hχd : ∀ x, |deriv χ x| ≤ C / R)
    (hχs : ∀ x, 2 * R < |x| → deriv χ x = 0)
    {d A : Phase → ℝ} (hd : ∀ z, 0 ≤ d z)
    (hA : Integrable A volume) (hA0 : ∀ z, 0 ≤ A z)
    {G : Vec3 → ℝ} (hG : Integrable G volume) (hG0 : ∀ v, 0 ≤ G v)
    (hb : ∀ᵐ z : Phase ∂volume, |z.2 0| * d z ≤ A z + G z.2) :
    (∫ z : Phase, z.2 0 * deriv χ z.1 * d z) ≤
      C / R * (∫ z, A z) + 4 * C * ∫ v, G v := by
  let w : Phase → ℝ := fun z => C / R * (A z + lineBox R z.1 * G z.2)
  have hw : Integrable w volume :=
    (hA.add (lineBox_prod hG R)).const_mul _
  have hw0 (z : Phase) : 0 ≤ w z :=
    mul_nonneg (div_nonneg hC hR.le)
      (add_nonneg (hA0 _) (mul_nonneg (lineBox_nonneg _ _) (hG0 _)))
  have hle : ∀ᵐ z : Phase ∂volume, z.2 0 * deriv χ z.1 * d z ≤ w z := by
    filter_upwards [hb] with z hz
    by_cases hx : |z.1| ≤ 2 * R
    · have hm : z.1 ∈ Icc (-(2 * R)) (2 * R) := abs_le.mp hx
      have h₁ := mul_le_mul_of_nonneg_right (hχd z.1)
        (mul_nonneg (abs_nonneg (z.2 0)) (hd z))
      have h₂ := mul_le_mul_of_nonneg_left hz (div_nonneg hC hR.le)
      unfold w
      simp only [lineBox, Set.indicator_of_mem hm, one_mul]
      calc
        _ ≤ |z.2 0 * deriv χ z.1 * d z| := le_abs_self _
        _ = |deriv χ z.1| * (|z.2 0| * d z) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hd z)]
          ring
        _ ≤ _ := h₁.trans h₂
    · rw [hχs _ (lt_of_not_ge hx), mul_zero, zero_mul]
      exact hw0 z
  refine (line_integral_upper hw hw0 hle).trans_eq ?_
  unfold w
  rw [integral_const_mul, integral_add hA (lineBox_prod hG R),
    lineBox_prod_integral hG hR]
  field_simp
  <;> ring

private lemma line_time_bound {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : ∀ s ∈ Icc a b, g s ≤ B) :
    (∫ s in a..b, g s) ≤ (b - a) * B := by
  rw [intervalIntegral.integral_of_le hab]
  have hi : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc a b)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hle : ∀ᵐ s ∂volume.restrict (Ioc a b), g s ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hg s ⟨hs.1.le, hs.2⟩
  refine (line_integral_upper hi (fun _ => hB) hle).trans_eq ?_
  rw [setIntegral_const]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma line_raw_cutoff {p ρ θ a T : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (ha : 1 ≤ a) (haT : a ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x) {b : ℝ} (hb : b ∈ Icc a T) :
    (∫⁻ q in Icc a b, ∫⁻ x : ℝ, ENNReal.ofReal (χ x) *
      entProd (fun v => f q (x, v))) ≤
      ENNReal.ofReal ((∫ z : Phase, χ z.1 * lineD ρ θ f a z) -
        (∫ z : Phase, χ z.1 * lineD ρ θ f b z) +
        ∫ q in a..b, ∫ z : Phase, z.2 0 * deriv χ z.1 * lineD ρ θ f q z) := by
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp haT hf
  let ψ : ℝ → ℝ := fun x => χ x / θ
  have hψ : ContDiff ℝ 1 ψ := hχ.div_const θ
  have hψ0 (x : ℝ) : 0 ≤ ψ x := div_nonneg (hχ0 x) hθ.le
  have hψs : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    apply (show IsCompact (tsupport χ) from hχs).of_isClosed_subset (isClosed_tsupport ψ)
    apply closure_mono
    intro x hx
    change χ x ≠ 0
    intro he
    apply hx
    simp [ψ, he]
  have hd (x : ℝ) : deriv ψ x = deriv χ x / θ :=
    ((hχ.differentiable one_ne_zero x).hasDerivAt.div_const θ).deriv
  have he (x : ℝ) : ψ x * θ = χ x := div_mul_cancel₀ _ hθ.ne'
  have hw (x d : ℝ) : ψ x * (θ * d) = χ x * d := by
    rw [← mul_assoc, he]
  have hv (x v d : ℝ) : v * deriv ψ x * (θ * d) = v * deriv χ x * d := by
    rw [hd]
    field_simp
  have hc := entropy_cutoff (lineConst_good hρ hθ) hp ha haT
    (lineRef_isRef ha ρ θ) hf hy hψ hψs hψ0 (le_refl a) hb.1 hb.2
  have ht (q x : ℝ) : (lineRef ρ θ).θ q (y q x) = θ := rfl
  simp only [ht, he, lineRef_wEnt, hw, hv, lineRef_balance, mul_zero,
    integral_zero, intervalIntegral.integral_zero, add_zero] at hc
  exact hc

private noncomputable def lineRad (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma lineRad_pos (n : ℕ) : 0 < lineRad n := by
  unfold lineRad
  positivity

private lemma lineRad_tendsto : Tendsto lineRad atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop n] with m hm
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
  unfold lineRad
  linarith

private noncomputable def lineWindow {Ω : Type*} (x : Ω → ℝ) (u : Ω → ℝ≥0∞)
    (n : ℕ) (w : Ω) : ℝ≥0∞ :=
  if |x w| ≤ lineRad n then u w else 0

private lemma lineWindow_meas {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℝ} {u : Ω → ℝ≥0∞} (hx : Measurable x) (hu : Measurable u) (n : ℕ) :
    Measurable (lineWindow x u n) := by
  unfold lineWindow
  exact hu.ite (measurableSet_le (continuous_abs.measurable.comp hx) measurable_const)
    measurable_const

private lemma lineWindow_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Ω → ℝ} {u : Ω → ℝ≥0∞} (hx : Measurable x) (hu : Measurable u) :
    Tendsto (fun n => ∫⁻ w, lineWindow x u n w ∂μ) atTop (𝓝 (∫⁻ w, u w ∂μ)) := by
  have hm : Monotone (lineWindow x u) := by
    intro m n hmn w
    have hr : lineRad m ≤ lineRad n := by
      unfold lineRad
      gcongr
    unfold lineWindow
    split_ifs with h h'
    · exact le_rfl
    · exact False.elim (h' (h.trans hr))
    · exact bot_le
    · exact le_rfl
  have he : (⨆ n, ∫⁻ w, lineWindow x u n w ∂μ) = ∫⁻ w, u w ∂μ := by
    rw [← lintegral_iSup (lineWindow_meas hx hu) hm]
    apply lintegral_congr_ae
    filter_upwards with w
    apply le_antisymm
    · apply iSup_le
      intro n
      unfold lineWindow
      split <;> simp
    · obtain ⟨n, hn⟩ := (lineRad_tendsto.eventually (eventually_ge_atTop |x w|)).exists
      exact le_iSup_of_le n (by simp [lineWindow, hn])
  have hmi : Monotone (fun n => ∫⁻ w, lineWindow x u n w ∂μ) :=
    fun _ _ h => lintegral_mono (hm h)
  rw [← he]
  exact tendsto_atTop_iSup hmi

private noncomputable def lineProdFun (f : ℝ → Phase → ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  entProd (fun v => f q.1 (q.2, v))

private lemma lineProdFun_meas {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (lineProdFun f) := by
  apply ec_entProd_meas (g := fun q : ℝ × ℝ => fun v => f q.1 (q.2, v))
  exact hf.comp
    (show Measurable (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))) by fun_prop)

private noncomputable def lineLocalProd (f : ℝ → Phase → ℝ) (a b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ q, lineWindow Prod.snd (lineProdFun f) n q
    ∂((volume.restrict (Icc a b)).prod (volume : Measure ℝ))

private lemma lineLocalProd_tendsto {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Tendsto (lineLocalProd f a b) atTop (𝓝 (totalProd f a b)) := by
  have h := lineWindow_tendsto
    (μ := (volume.restrict (Icc a b)).prod (volume : Measure ℝ))
    (x := Prod.snd) measurable_snd (lineProdFun_meas hf)
  rw [lintegral_prod _ (lineProdFun_meas hf).aemeasurable] at h
  exact h

private lemma lineLocalProd_le {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (a b : ℝ) (n : ℕ)
    {χ : ℝ → ℝ} (hχ : ∀ x, |x| ≤ lineRad n → χ x = 1) :
    lineLocalProd f a b n ≤
      ∫⁻ q in Icc a b, ∫⁻ x : ℝ, ENNReal.ofReal (χ x) *
        entProd (fun v => f q (x, v)) := by
  unfold lineLocalProd
  rw [lintegral_prod _ (lineWindow_meas measurable_snd (lineProdFun_meas hf) n).aemeasurable]
  apply lintegral_mono
  intro q
  apply lintegral_mono
  intro x
  by_cases hx : |x| ≤ lineRad n
  · simp [lineWindow, lineProdFun, hx, hχ x hx]
  · simp [lineWindow, hx]

private lemma line_local_entropy_le {d : Phase → ℝ} (hd : ∀ z, 0 ≤ d z)
    (n : ℕ) {χ : ℝ → ℝ} (hχ : ∀ x, |x| ≤ lineRad n → χ x = 1)
    (hi : Integrable (fun z : Phase => χ z.1 * d z) volume)
    (hχ0 : ∀ x, 0 ≤ χ x) :
    (∫⁻ z : Phase, lineWindow Prod.fst (fun z => ENNReal.ofReal (d z)) n z) ≤
      ENNReal.ofReal (∫ z : Phase, χ z.1 * d z) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => mul_nonneg (hχ0 z.1) (hd z))]
  apply lintegral_mono
  intro z
  by_cases hz : |z.1| ≤ lineRad n
  · simp [lineWindow, hz, hχ _ hz]
  · simp [lineWindow, hz]

private lemma line_initial_entropy_le {d : Phase → ℝ} (hd : ∀ z, 0 ≤ d z)
    {χ : ℝ → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hi : Integrable (fun z : Phase => χ z.1 * d z) volume) :
    ENNReal.ofReal (∫ z : Phase, χ z.1 * d z) ≤ ∫⁻ z : Phase, ENNReal.ofReal (d z) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => mul_nonneg (hχ0 z.1) (hd z))]
  exact lintegral_mono fun z =>
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hd z) (hχ1 _))

private lemma line_cutoff_algebra {A B E L : ℝ} {H D J : ℝ≥0∞}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hH : H ≤ ENNReal.ofReal B) (hJ : ENNReal.ofReal A ≤ J)
    (hD : 0 < D) (hc : D ≤ ENNReal.ofReal (A - B + E)) (he : E ≤ L) :
    H + D ≤ J + ENNReal.ofReal L := by
  have hp : 0 < A - B + E := ENNReal.ofReal_pos.mp (hD.trans_le hc)
  calc
    H + D ≤ ENNReal.ofReal B + ENNReal.ofReal (A - B + E) := add_le_add hH hc
    _ = ENNReal.ofReal (B + (A - B + E)) := (ENNReal.ofReal_add hB hp.le).symm
    _ ≤ ENNReal.ofReal (A + L) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal A + ENNReal.ofReal L := ENNReal.ofReal_add hA hL
    _ ≤ J + ENNReal.ofReal L := add_le_add_left hJ _

private lemma line_pass_cutoff {p ρ θ a T b : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (ha : 1 ≤ a)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀) (hb : b ∈ Icc a T)
    (hprod : 0 < totalProd f a b)
    {G : Vec3 → ℝ} (hG : Integrable G volume) (hG0 : ∀ v, 0 ≤ G v)
    (hgb : ∀ s ∈ Icc a T, ∀ᵐ z : Phase ∂volume, lineD ρ θ f s z ≤ G z.2)
    {χ : ℕ → ℝ → ℝ}
    (hχ : ∀ n, ContDiff ℝ 1 (χ n))
    (hχs : ∀ n, HasCompactSupport (χ n))
    (hχ0 : ∀ n x, 0 ≤ χ n x)
    (hχ1 : ∀ n x, χ n x ≤ 1)
    (hχin : ∀ n x, |x| ≤ lineRad n → χ n x = 1)
    (hχout : ∀ n x, 2 * lineRad n < |x| → χ n x = 0)
    {B : ℕ → ℝ} {L : ℝ} (hB : ∀ n, 0 ≤ B n)
    (hlim : Tendsto B atTop (𝓝 L))
    (hflux : ∀ n s, s ∈ Icc a b →
      (∫ z : Phase, z.2 0 * deriv (χ n) z.1 * lineD ρ θ f s z) ≤ B n) :
    relEnt (f b) (eqGas ρ 0 θ) + totalProd f a b ≤
      relEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal ((b - a) * L) := by
  have haT := hb.1.trans hb.2
  have haa : a ∈ Icc a T := ⟨le_rfl, haT⟩
  have hda := lineD_nonneg hρ hθ (hf.nonneg a haa)
  have hdb := lineD_nonneg hρ hθ (hf.nonneg b hb)
  have hdma := lineD_meas (ρ := ρ) (θ := θ) hf.meas a
  have hdmb := lineD_meas (ρ := ρ) (θ := θ) hf.meas b
  have hp' := lineLocalProd_tendsto hf.meas a b
  have hh := lineWindow_tendsto (μ := (volume : Measure Phase))
    (x := Prod.fst) measurable_fst hdmb.ennreal_ofReal
  have hl : Tendsto
      (fun n => (∫⁻ z : Phase, lineWindow Prod.fst
        (fun z => ENNReal.ofReal (lineD ρ θ f b z)) n z) + lineLocalProd f a b n)
      atTop (𝓝 (relEnt (f b) (eqGas ρ 0 θ) + totalProd f a b)) :=
    hh.add hp'
  have hr : Tendsto
      (fun n => relEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal ((b - a) * B n))
      atTop (𝓝 (relEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal ((b - a) * L))) :=
    tendsto_const_nhds.add
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hlim))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hp'.eventually (lt_mem_nhds hprod)] with n hn
  have hia := line_endpoint_int (hχ n).continuous (hχ0 n) (hχ1 n) (hχout n)
    hdma hda hG hG0 (hgb a haa)
  have hib := line_endpoint_int (hχ n).continuous (hχ0 n) (hχ1 n) (hχout n)
    hdmb hdb hG hG0 (hgb b hb)
  have hcut := line_raw_cutoff hp hρ hθ ha haT hf (hχ n) (hχs n) (hχ0 n) hb
  have hdis := (lineLocalProd_le hf.meas a b n (hχin n)).trans hcut
  have he := line_time_bound hb.1 (hB n) (hflux n)
  exact line_cutoff_algebra
    (integral_nonneg fun z => mul_nonneg (hχ0 n z.1) (hda z))
    (integral_nonneg fun z => mul_nonneg (hχ0 n z.1) (hdb z))
    (mul_nonneg (sub_nonneg.mpr hb.1) (hB n))
    (line_local_entropy_le hdb n (hχin n) hib (hχ0 n))
    (line_initial_entropy_le hda (hχ0 n) (hχ1 n) hia) hn hdis he

private lemma line_dissip_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : dissipTerm x y = 0) : x = y := by
  by_contra hne
  rcases hx.eq_or_lt with hx0 | hxp
  · subst x
    have hp : 0 < y := lt_of_le_of_ne hy hne
    simp [dissipTerm, hp, hp.ne', hp.ne, hp.not_ge, hp.le.not_gt] at h
  rcases hy.eq_or_lt with hy0 | hyp
  · subst y
    simp [dissipTerm, hxp, hxp.ne', hxp.ne, hxp.not_ge, hxp.le.not_gt] at h
  have hpos : 0 < (x - y) * (Real.log x - Real.log y) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
        (sub_neg.mpr (Real.log_lt_log hxp hlt))
    · exact mul_pos (sub_pos.mpr hgt)
        (sub_pos.mpr (Real.log_lt_log hyp hgt))
  have hpos' : 0 < (y - x) * (Real.log y - Real.log x) := by
    nlinarith
  simp [dissipTerm, hxp, hyp, hxp.ne', hyp.ne', hxp.not_ge, hyp.not_ge,
    hne, Ne.symm hne, Real.log_div hxp.ne' hyp.ne', Real.log_div hyp.ne' hxp.ne',
    ENNReal.ofReal_eq_zero, hpos.not_ge, hpos'.not_ge] at h
  <;> nlinarith

set_option maxHeartbeats 1600000 in
private lemma line_collision_zero {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : entProd g = 0) :
    ∀ᵐ v : Vec3 ∂volume, Q g v = 0 := by
  let L : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2)
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))
  have hL : Measurable L := by
    have hg' : Measurable (Function.uncurry (fun _ : ℝ => g)) :=
      hg.meas.comp measurable_snd
    have hm := ec_entProd_integrand_meas (X := ℝ) (g := fun _ => g) hg'
    let k : (Vec3 × Vec3) × Sphere2 → ((ℝ × Vec3) × Vec3) × Sphere2 :=
      fun q => (((0, q.1.1), q.1.2), q.2)
    have hk : Measurable k := by
      unfold k
      fun_prop
    have hcomp := hm.comp hk
    exact hcomp
  have hLu : Measurable (Function.uncurry
      (fun p : Vec3 × Vec3 => fun σ : Sphere2 => L (p, σ))) := hL
  have hLi : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ, L (p, σ) ∂sphereProb) :=
    hLu.lintegral_prod_right
  have hL0 : (∫⁻ q, L q ∂collMeasure) = 0 := by
    change (∫⁻ q, L q ∂(((volume : Measure Vec3).prod
      (volume : Measure Vec3)).prod sphereProb)) = 0
    rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hLi.aemeasurable]
    unfold entProd at hd
    exact (mul_eq_zero.mp hd).resolve_left (by norm_num)
  have hLae : ∀ᵐ q ∂collMeasure, L q = 0 :=
    (lintegral_eq_zero_iff hL).mp hL0
  let ψ : Vec3 → ℝ := fun v => if 0 ≤ Q g v then 1 else -1
  have hψm : Measurable ψ := by
    exact measurable_const.ite (measurableSet_le measurable_const (ec_Q_meas_vel hg.meas))
      measurable_const
  have hψb (v : Vec3) : |ψ v| ≤ 1 * ang v ^ 2 := by
    have h := line_ang_one v
    have h₂ : 1 ≤ ang v ^ 2 := by nlinarith
    unfold ψ
    split <;> simp only [abs_neg, abs_one, one_mul] <;> exact h₂
  obtain ⟨hi, _, he⟩ := integral_mul_Q_eq_quarter hp hW zero_le_one
    hg.meas hψm hg.nonneg hg.bound hψb
  have hz : (∫ q : (Vec3 × Vec3) × Sphere2,
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) -
          ψ (wPost q.1.1 q.1.2 q.2.1)) *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) -
          g q.1.1 * g q.1.2) ∂collMeasure) = 0 := by
    rw [← integral_zero (μ := collMeasure) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [hLae] with q hq
    unfold L at hq
    rcases mul_eq_zero.mp hq with hn | hd'
    · have hn' : ‖q.1.1 - q.1.2‖ = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hn) (norm_nonneg _)
      simp [hn']
    · have hprod := line_dissip_zero
        (mul_nonneg (hg.nonneg _) (hg.nonneg _))
        (mul_nonneg (hg.nonneg _) (hg.nonneg _)) hd'
      rw [hprod, sub_self, mul_zero]
  rw [hz, mul_zero] at he
  have habs : (fun v => ψ v * Q g v) = fun v => |Q g v| := by
    funext v
    unfold ψ
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  rw [habs] at hi he
  have hnn : 0 ≤ (fun v : Vec3 => |Q g v|) := fun v => abs_nonneg _
  have hae := (integral_eq_zero_iff_of_nonneg hnn hi).mp he
  filter_upwards [hae] with v hv
  exact abs_eq_zero.mp hv

open MeasureTheory.Measure in
private lemma line_phase_zero {k : Phase → ℝ} (hk : Measurable k)
    (h : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, k (x, v) = 0) :
    ∀ᵐ z : Phase ∂volume, k z = 0 := by
  have hs : MeasurableSet {z : Phase | k z = 0} :=
    measurableSet_eq_fun hk measurable_const
  exact (ae_prod_iff_ae_ae (μ := (volume : Measure ℝ))
    (ν := (volume : Measure Vec3)) (p := fun z => k z = 0) hs).mpr h

open MeasureTheory.Measure in
private lemma line_shift_ae {a b : ℝ} {k : ℝ × Phase → ℝ}
    (hk : Measurable k)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ᵐ z : Phase ∂volume, k (s, z) = 0) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s ∂volume.restrict (Icc a b),
      k (s, (z.1 + (s - a) * z.2 0, z.2)) = 0 := by
  have hv : Measurable (fun q : Phase × ℝ => q.1.2 0) :=
    MassCoordAux.measurable_v0.comp (measurable_snd.comp measurable_fst)
  have hmap : Measurable (fun q : Phase × ℝ =>
      (q.2, (q.1.1 + (q.2 - a) * q.1.2 0, q.1.2))) := by
    fun_prop
  have hm : Measurable (fun q : Phase × ℝ =>
      k (q.2, (q.1.1 + (q.2 - a) * q.1.2 0, q.1.2))) :=
    hk.comp hmap
  have hs : MeasurableSet {q : Phase × ℝ |
      k (q.2, (q.1.1 + (q.2 - a) * q.1.2 0, q.1.2)) = 0} :=
    measurableSet_eq_fun hm measurable_const
  refine (ae_ae_comm (μ := (volume : Measure Phase))
    (ν := volume.restrict (Icc a b))
    (p := fun (z : Phase) (s : ℝ) =>
      k (s, (z.1 + (s - a) * z.2 0, z.2)) = 0) hs).mpr ?_
  filter_upwards [h] with s hsj
  have hz : ∀ᵐ z : Phase ∂volume, k (s, MassCoordAux.shift (s - a) z) = 0 :=
    (MassCoordAux.shift_mp (s - a)).quasiMeasurePreserving.ae hsj
  simpa only [MassCoordAux.shift_apply] using hz

private lemma line_interval_zero {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), g s = 0) :
    (∫ s in a..b, g s) = 0 := by
  have h' : g =ᵐ[volume.restrict (Ioc a b)] fun _ => 0 :=
    h.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  rw [intervalIntegral.integral_of_le hab, integral_congr_ae h', integral_zero]

set_option maxHeartbeats 1600000 in
private lemma line_free_paths {p a T b : ℝ} (hp : 6 < p)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀) (hb : b ∈ Icc a T)
    (hz : totalProd f a b = 0) :
    ∀ᵐ z : Phase ∂volume, f b (MassCoordAux.shift (b - a) z) = f a z := by
  obtain ⟨W, hW⟩ := MassCoordAux.Bdd.exists hp (hb.1.trans hb.2) hf
  have hm := lineProdFun_meas hf.meas
  have hmu : Measurable (Function.uncurry
      (fun s x : ℝ => lineProdFun f (s, x))) := hm
  have hmi : Measurable (fun s : ℝ => ∫⁻ x : ℝ, lineProdFun f (s, x)) :=
    hmu.lintegral_prod_right
  have hD : ∀ᵐ s ∂volume.restrict (Icc a b),
      (∫⁻ x, lineProdFun f (s, x)) = 0 :=
    (lintegral_eq_zero_iff (μ := volume.restrict (Icc a b)) hmi).mp hz
  have hQ : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ᵐ z : Phase ∂volume,
      Q (fun w => f s (z.1, w)) z.2 = 0 := by
    filter_upwards [hD, ae_restrict_mem measurableSet_Icc] with s hs hst
    have hsa : s ∈ Icc a T := ⟨hst.1, hst.2.trans hb.2⟩
    have hmx := hm.comp (show Measurable (fun x : ℝ => (s, x)) by fun_prop)
    have hx : ∀ᵐ x : ℝ ∂volume, lineProdFun f (s, x) = 0 :=
      (lintegral_eq_zero_iff (μ := (volume : Measure ℝ)) hmx).mp hs
    have hmq := MassCoordAux.measurable_Qf hf.meas
    have hmcomp := hmq.comp (show Measurable (fun z : Phase => (s, z)) by fun_prop)
    have hm' : Measurable (fun z : Phase => Q (fun w => f s (z.1, w)) z.2) :=
      hmcomp
    refine line_phase_zero hm' ?_
    filter_upwards [hx, hW.slice hsa] with x hdx hg
    exact line_collision_zero hp hW.hW hg hdx
  have hpath := line_shift_ae (a := a) (b := b)
    (MassCoordAux.measurable_Qf hf.meas) hQ
  filter_upwards [hf.mild, hpath] with z hmild hz'
  obtain ⟨_, he⟩ := hmild b hb
  have hint := line_interval_zero hb.1
    (g := fun s => Q (fun w => f s (z.1 + (s - a) * z.2 0, w)) z.2) hz'
  rw [hint, mul_zero, add_zero] at he
  rw [MassCoordAux.shift_apply]
  exact he

private lemma line_zero_prod {p ρ θ a T b : ℝ} (hp : 6 < p)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀) (hb : b ∈ Icc a T)
    (hz : totalProd f a b = 0) :
    relEnt (f b) (eqGas ρ 0 θ) + totalProd f a b ≤ relEnt (f a) (eqGas ρ 0 θ) := by
  rw [hz, add_zero]
  let e := MassCoordAux.shift (b - a)
  have hmp := MassCoordAux.shift_mp (b - a)
  have hm := (lineD_meas (ρ := ρ) (θ := θ) hf.meas b).ennreal_ofReal
  have he := lintegral_map (μ := (volume : Measure Phase)) hm hmp.measurable
  rw [hmp.map_eq] at he
  change (∫⁻ z : Phase, ENNReal.ofReal (lineD ρ θ f b z)) ≤ _
  rw [he]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [line_free_paths hp hf hb hz] with z h
  unfold lineD
  rw [h]
  simp [eqGas, MassCoordAux.shift_apply]

private lemma line_finite_integral {d : Phase → ℝ} (hm : Measurable d)
    (hn : ∀ z, 0 ≤ d z) (h : (∫⁻ z, ENNReal.ofReal (d z)) < ⊤) :
    Integrable d volume := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he (z : Phase) : ‖d z‖ₑ = ENNReal.ofReal (d z) := by
    change (↑‖d z‖₊ : ℝ≥0∞) = ENNReal.ofReal (d z)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg (hn z)]
  simp_rw [he]
  exact h

private noncomputable def lineTail (G : Vec3 → ℝ) (V : ℝ) (v : Vec3) : ℝ :=
  if V < |v 0| then G v else 0

private lemma lineTail_nonneg {G : Vec3 → ℝ} (hG : ∀ v, 0 ≤ G v) (V : ℝ) (v : Vec3) :
    0 ≤ lineTail G V v := by
  unfold lineTail
  split
  · exact hG _
  · exact le_rfl

private lemma lineTail_int {G : Vec3 → ℝ} (hG : Integrable G volume) (V : ℝ) :
    Integrable (lineTail G V) volume := by
  have hs : MeasurableSet {v : Vec3 | V < |v 0|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp MassCoordAux.measurable_v0)
  have he : lineTail G V = {v : Vec3 | V < |v 0|}.indicator G := by
    funext v
    by_cases hv : V < |v 0| <;> simp [lineTail, hv]
  rw [he]
  exact hG.indicator hs

private lemma lineTail_tendsto {G : Vec3 → ℝ} (hG : Integrable G volume)
    (hG0 : ∀ v, 0 ≤ G v) :
    Tendsto (fun n => ∫ v, lineTail G (lineRad n) v) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (lineTail G (lineRad n)) volume :=
    (lineTail_int hG _).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ v ∂volume, ‖lineTail G (lineRad n) v‖ ≤ G v := by
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (lineTail_nonneg hG0 _ _)]
    unfold lineTail
    split
    · exact le_rfl
    · exact hG0 _
  have hlim : ∀ᵐ v ∂volume,
      Tendsto (fun n => lineTail G (lineRad n) v) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with v
    apply tendsto_const_nhds.congr'
    filter_upwards [lineRad_tendsto.eventually (eventually_ge_atTop |v 0|)] with n hn
    simp [lineTail, not_lt.mpr hn]
  have h := tendsto_integral_of_dominated_convergence G hmeas hG hbound hlim
  simpa using h

set_option maxHeartbeats 1200000 in
private lemma line_entropy_on {p ρ θ a T : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (ha : 1 ≤ a) (haT : a ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀)
    (hfin : relEnt (f a) (eqGas ρ 0 θ) < ⊤) :
    relEnt (f T) (eqGas ρ 0 θ) + totalProd f a T ≤ relEnt (f a) (eqGas ρ 0 θ) := by
  obtain ⟨G, hG, hG0, hGb⟩ := line_majorant hp hρ hθ haT hf
  obtain ⟨C, hC, hc⟩ := line_cutoff_exists
  choose χ hχ hχs hχ0 hχ1 hχin hχout hχd hχds using
    fun n : ℕ => hc (lineRad n) (lineRad_pos n)
  have hgb : ∀ s ∈ Icc a T, ∀ᵐ z : Phase ∂volume, lineD ρ θ f s z ≤ G z.2 :=
    fun s hs => (hGb s hs).mono fun _ h => h.1
  let K := 4 * C * ∫ v, G v
  have hK : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg hG0)
  have hfirst (b : ℝ) (hb : b ∈ Icc a T) :
      relEnt (f b) (eqGas ρ 0 θ) + totalProd f a b ≤
        relEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal ((b - a) * K) := by
    rcases eq_or_lt_of_le (show 0 ≤ totalProd f a b from bot_le) with hz | hpos
    · exact (line_zero_prod hp hf hb hz.symm).trans (le_add_right le_rfl)
    apply line_pass_cutoff hp hρ hθ ha hf hb hpos hG hG0 hgb
      hχ hχs hχ0 hχ1 hχin hχout (B := fun _ => K) (fun _ => hK) tendsto_const_nhds
    intro n s hs
    have hs' : s ∈ Icc a T := ⟨hs.1, hs.2.trans hb.2⟩
    have hnn := lineD_nonneg hρ hθ (hf.nonneg s hs')
    have hb' : ∀ᵐ z : Phase ∂volume, |z.2 0| * lineD ρ θ f s z ≤ 0 + G z.2 := by
      filter_upwards [hGb s hs'] with z hz
      simpa using hz.2
    simpa [K] using line_flux_bound (lineRad_pos n) hC (hχd n) (hχds n)
      hnn (A := fun _ => 0) (by simp) (fun _ => le_rfl) hG hG0 hb'
  let H := relEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal ((T - a) * K)
  have hH : H < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩
  have hbound (s : ℝ) (hs : s ∈ Icc a T) : relEnt (f s) (eqGas ρ 0 θ) ≤ H := by
    calc
      _ ≤ relEnt (f s) (eqGas ρ 0 θ) + totalProd f a s := le_add_right le_rfl
      _ ≤ _ := hfirst s hs
      _ ≤ H := by
        unfold H
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 a) hK))
  have hint (s : ℝ) (hs : s ∈ Icc a T) :
      Integrable (lineD ρ θ f s) volume ∧ (∫ z, lineD ρ θ f s z) ≤ H.toReal := by
    have hn := lineD_nonneg hρ hθ (hf.nonneg s hs)
    have hi := line_finite_integral (lineD_meas hf.meas s) hn
      ((hbound s hs).trans_lt hH)
    refine ⟨hi, ?_⟩
    have he : ENNReal.ofReal (∫ z, lineD ρ θ f s z) = relEnt (f s) (eqGas ρ 0 θ) :=
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
    have ht := ENNReal.toReal_mono hH.ne (hbound s hs)
    rw [← he, ENNReal.toReal_ofReal (integral_nonneg hn)] at ht
    exact ht
  have hTT : T ∈ Icc a T := ⟨haT, le_rfl⟩
  rcases eq_or_lt_of_le (show 0 ≤ totalProd f a T from bot_le) with hz | hd
  · exact line_zero_prod hp hf hTT hz.symm
  have hrefined (V : ℝ) (hV : 0 ≤ V) :
      relEnt (f T) (eqGas ρ 0 θ) + totalProd f a T ≤
        relEnt (f a) (eqGas ρ 0 θ) +
          ENNReal.ofReal ((T - a) * (4 * C * ∫ v, lineTail G V v)) := by
    let B : ℕ → ℝ := fun n =>
      C / lineRad n * (V * H.toReal) + 4 * C * ∫ v, lineTail G V v
    have htail := lineTail_int hG V
    have htail0 := lineTail_nonneg hG0 V
    have hB (n : ℕ) : 0 ≤ B n := by
      have hr := lineRad_pos n
      have ht : 0 ≤ ∫ v : Vec3, lineTail G V v := integral_nonneg htail0
      unfold B
      positivity
    have hdiv : Tendsto (fun n => C / lineRad n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop lineRad_tendsto
    have hlim : Tendsto B atTop (𝓝 (4 * C * ∫ v, lineTail G V v)) := by
      simpa [B] using
        ((hdiv.mul (tendsto_const_nhds (x := V * H.toReal))).add
          (tendsto_const_nhds (x := 4 * C * ∫ v, lineTail G V v)))
    apply line_pass_cutoff hp hρ hθ ha hf hTT hd hG hG0 hgb
      hχ hχs hχ0 hχ1 hχin hχout hB hlim
    intro n s hs
    have hnn := lineD_nonneg hρ hθ (hf.nonneg s hs)
    have hi := hint s hs
    let A : Phase → ℝ := fun z => V * lineD ρ θ f s z
    have hA : Integrable A volume := hi.1.const_mul _
    have hA0 (z : Phase) : 0 ≤ A z := mul_nonneg hV (hnn z)
    have hsplit : ∀ᵐ z : Phase ∂volume,
        |z.2 0| * lineD ρ θ f s z ≤ A z + lineTail G V z.2 := by
      filter_upwards [hGb s hs] with z hz
      by_cases hv : V < |z.2 0|
      · simp only [lineTail, if_pos hv]
        exact hz.2.trans (le_add_of_nonneg_left (hA0 z))
      · simp only [lineTail, if_neg hv, add_zero, A]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt hv) (hnn z)
    have hfl := line_flux_bound (lineRad_pos n) hC (hχd n) (hχds n) hnn
      hA hA0 htail htail0 hsplit
    refine hfl.trans ?_
    unfold B A
    rw [integral_const_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi.2 hV)
        (div_nonneg hC (lineRad_pos n).le)) le_rfl
  have htail := lineTail_tendsto hG hG0
  have hlim : Tendsto (fun n =>
      relEnt (f a) (eqGas ρ 0 θ) +
        ENNReal.ofReal ((T - a) * (4 * C * ∫ v, lineTail G (lineRad n) v)))
      atTop (𝓝 (relEnt (f a) (eqGas ρ 0 θ))) := by
    have h₁ := (tendsto_const_nhds (x := 4 * C)).mul htail
    have h₂ := (tendsto_const_nhds (x := T - a)).mul h₁
    have h₃ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₂
    simpa using (tendsto_const_nhds (x := relEnt (f a) (eqGas ρ 0 θ))).add h₃
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hrefined _ (lineRad_pos n).le)

private lemma line_restrict {p a b T : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f f₀) (hb : b ≤ T) :
    IsSolution 1 p a (Icc a b) f f₀ := by
  refine ⟨hf.meas, ?_, ?_, hf.init, ?_⟩
  · intro s hs
    exact hf.nonneg s ⟨hs.1, hs.2.trans hb⟩
  · intro s hs
    exact hf.bounded s ⟨hs.1, hs.2.trans hb⟩
  · filter_upwards [hf.mild] with z hz
    intro s hs
    exact hz s ⟨hs.1, hs.2.trans hb⟩

/-- **Lemma 2.1:** the entropy relative to `M` does not increase, and it controls the entropy production. -/
theorem entropy_line {p ρ θ T : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    relEnt (f t) (eqGas ρ 0 θ) + totalProd f a t ≤ relEnt (f a) (eqGas ρ 0 θ) := by
  by_cases hfin : relEnt (f a) (eqGas ρ 0 θ) = ⊤
  · rw [hfin]
    exact le_top
  have hs := line_shift_solution hf
  have ha' : 1 ≤ a + 1 := by linarith
  have hat' : a + 1 ≤ t + 1 := by linarith
  have ht' : t + 1 ≤ T + 1 := by linarith
  have hr := solution_restart hp ha' (hat'.trans ht') hs
  have hr' := line_restrict hr ht'
  have hfin' : relEnt (f (a + 1 - 1)) (eqGas ρ 0 θ) < ⊤ := by
    simpa using lt_top_iff_ne_top.mpr hfin
  have h := line_entropy_on hp hρ hθ ha' hat' hr' hfin'
  rw [line_shift_prod] at h
  simpa only [add_sub_cancel_right] using h

end DiffusionWaves
