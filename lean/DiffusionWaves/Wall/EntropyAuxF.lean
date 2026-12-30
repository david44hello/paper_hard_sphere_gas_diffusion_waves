-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxC

public import DiffusionWaves.Wall.EntropyAuxE

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### A smooth cut-off -/

/-- The properties of a smooth cut-off at the distance `n` from the wall, with the slope at most `K / n`. -/
structure IsCut (K : ℝ) (n : ℕ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  supp : HasCompactSupport χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  one : ∀ x : ℝ, 0 ≤ x → x ≤ (n : ℝ) → χ x = 1
  slope : ∀ x, |deriv χ x| ≤ K * (n : ℝ)⁻¹
  far : ∀ x, 2 * (n : ℝ) < x → deriv χ x = 0

lemma exists_cut : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, IsCut K n χ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff
  have hφs : HasCompactSupport (φ : ℝ → ℝ) := φ.hasCompactSupport
  obtain ⟨K, hK⟩ := hφs.deriv.exists_bound_of_continuous (hφ.continuous_deriv le_rfl)
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hz : ∀ x : ℝ, 2 * (n : ℝ) ≤ |x| → φ ((n : ℝ)⁻¹ * x) = 0 := by
    intro x hx
    apply φ.zero_of_le_dist
    change (2 : ℝ) ≤ _
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hn'), inv_mul_eq_div]
    exact (le_div_iff₀ hn').mpr hx
  refine ⟨fun x => φ ((n : ℝ)⁻¹ * x), ?_, ?_, fun x => φ.nonneg, fun x => φ.le_one, ?_, ?_, ?_⟩
  · exact hφ.comp (contDiff_const.mul contDiff_id)
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * (n : ℝ))) (b := 2 * n)) fun x hx => ?_
    apply hz
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  · intro x hx0 hx
    apply φ.one_of_mem_closedBall
    change _ ∈ Metric.closedBall (0 : ℝ) 1
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    exact (div_le_one hn').mpr hx
  · intro x
    rw [deriv_comp_mul_left (n : ℝ)⁻¹ (φ : ℝ → ℝ) x, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hn'), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _) (inv_pos.mpr hn').le
  · intro x hx
    have h1 : (fun x => φ ((n : ℝ)⁻¹ * x)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact hz y (hy.le.trans (le_abs_self _))
    rw [h1.deriv_eq, deriv_const]

/-! ### The regularized density of the entropy -/

/-- The density of the entropy of `f + ε M` relative to `M`. -/
noncomputable def regEnt (ρ θ ε : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  relDensity (f r z + ε * maxwellian ρ 0 θ z.2) (maxwellian ρ 0 θ z.2)

lemma regEnt_meas (ρ θ ε : ℝ) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (regEnt ρ θ ε f)) := by
  have h1 := gas_eps_meas ρ θ ε hf
  have h2 : Measurable fun q : ℝ × Phase => maxwellian ρ 0 θ q.2.2 :=
    (gas_meas ρ θ).comp (by fun_prop)
  exact ((h1.mul (Real.measurable_log.comp (h1.div h2))).sub h1).add h2

lemma density_nonneg {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) : 0 ≤ relDensity x m := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [relDensity, hm.le]
  · exact wall_density_nonneg h hm

/-- The density of the entropy is at most `C ⟨v⟩^(2-p)`, uniformly in `ε ≤ 1`. -/
lemma regEnt_bound {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ (v : Vec3) (x : ℝ), 0 ≤ x → ang v ^ p * x ≤ W →
      0 ≤ relDensity (x + ε * maxwellian ρ 0 θ v) (maxwellian ρ 0 θ v) ∧
      relDensity (x + ε * maxwellian ρ 0 θ v) (maxwellian ρ 0 θ v) ≤ C * ang v ^ (-(p - 2)) := by
  obtain ⟨D, hD, hDb⟩ := wall_gas_weight (p := p) (by linarith) hρ hθ
  have hB : 0 ≤ W + D := by positivity
  obtain ⟨C, hC, hCb⟩ := wall_density_weight (p := p) (by linarith) hρ hθ hB
  refine ⟨C, hC, fun ε hε0 hε1 v x hx0 hx => ?_⟩
  have hm := maxwellian_pos hρ hθ (0 : Vec3) v
  have hy : 0 ≤ x + ε * maxwellian ρ 0 θ v := by positivity
  refine ⟨density_nonneg hy hm, ?_⟩
  have ha := Real.rpow_pos_of_pos (ang_pos v) p
  have ha1 : 1 ≤ ang v ^ p := Real.one_le_rpow (one_le_ang v) (by linarith)
  have hxb : ang v ^ p * (x + ε * maxwellian ρ 0 θ v) ≤ W + D := by
    have h1 := mul_le_of_le_one_left (mul_nonneg ha.le hm.le) hε1
    linarith [hDb v]
  have hxb' : x + ε * maxwellian ρ 0 θ v ≤ W + D := (le_mul_of_one_le_left hy ha1).trans hxb
  have hxd : x + ε * maxwellian ρ 0 θ v ≤ (W + D) / ang v ^ p :=
    (le_div_iff₀ ha).mpr (by rwa [mul_comm])
  have h1 := (density_upper hy hm hB hxb').trans
    (add_le_add (mul_le_mul_of_nonneg_right hxd (abs_nonneg _)) le_rfl)
  have ha2 := Real.rpow_pos_of_pos (ang_pos v) (p - 2)
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha2, mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 ha2.le).trans (hCb v)

/-- The regularized density converges for `ε → 0`. -/
lemma regEnt_tendsto {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (f : ℝ → Phase → ℝ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (r : ℝ) (z : Phase) :
    Tendsto (fun n => regEnt ρ θ (e n) f r z) atTop (𝓝 (regEnt ρ θ 0 f r z)) := by
  have hm := maxwellian_pos hρ hθ (0 : Vec3) z.2
  set m := maxwellian ρ 0 θ z.2 with hmd
  have hc : Continuous fun x : ℝ => m * (x / m * Real.log (x / m)) - x + m :=
    ((continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const m))).sub continuous_id).add
      continuous_const
  have heq : ∀ x, relDensity x m = m * (x / m * Real.log (x / m)) - x + m := by
    intro x
    unfold relDensity
    rw [← mul_assoc, mul_div_cancel₀ x hm.ne']
  have h1 : Tendsto (fun n => f r z + e n * m) atTop (𝓝 (f r z + 0 * m)) :=
    tendsto_const_nhds.add (he.mul_const m)
  have h2 := (hc.tendsto (f r z + 0 * m)).comp h1
  unfold regEnt
  rw [← hmd]
  simp only [heq]
  exact h2

/-! ### The balance along a free path -/

/-- The chain rule for the density of the entropy. -/
lemma density_ac {l r m ε : ℝ} (hlr : l ≤ r) (hm : 0 < m) (hε : 0 < ε) {F q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume l r) (hF : ∀ u ∈ Icc l r, F u = F l + ∫ s in l..u, q s)
    (hF0 : ∀ u ∈ Icc l r, 0 ≤ F u) :
    IntervalIntegrable (fun u => Real.log ((F u + ε * m) / m) * q u) volume l r ∧
      ∀ u ∈ Icc l r, relDensity (F u + ε * m) m =
        relDensity (F l + ε * m) m + ∫ s in l..u, Real.log ((F s + ε * m) / m) * q s := by
  set c := ε * m with hc
  have hcpos : 0 < c := mul_pos hε hm
  set φ : ℝ → ℝ := fun u => F u + c with hφ
  have hφ_eq : ∀ u ∈ Icc l r, φ u = φ l + ∫ s in l..u, q s := by
    intro u hu
    simp only [hφ]; rw [hF u hu]; ring
  have hφ_cont : ContinuousOn φ (Icc l r) := by
    have hon : IntegrableOn q (uIcc l r) volume := by
      rw [uIcc_of_le hlr]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp hq
    have h1 : ContinuousOn (fun u => φ l + ∫ s in l..u, q s) (uIcc l r) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hon)
    rw [uIcc_of_le hlr] at h1
    exact h1.congr hφ_eq
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hφ_lo : ∀ u ∈ Icc l r, c ≤ φ u := fun u hu => by
    have := hF0 u hu
    simp only [hφ]; linarith
  have hφ_pos : ∀ u ∈ Icc l r, φ u / m ≠ 0 := fun u hu => (div_pos (hcpos.trans_le (hφ_lo u hu)) hm).ne'
  refine ⟨?_, fun u hu => ?_⟩
  · refine hq.continuousOn_mul ?_
    rw [uIcc_of_le hlr]
    exact (hφ_cont.div_const m).log hφ_pos
  have hsub : ∀ s ∈ Icc l u, s ∈ Icc l r := fun s hs => ⟨hs.1, hs.2.trans hu.2⟩
  have hder : ∀ x, 0 < x → HasDerivAt (fun x => relDensity x m) (Real.log (x / m)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => x * Real.log x - Real.log m * x - x + m)
        (Real.log x + 1 - Real.log m * 1 - 1) x :=
      (((Real.hasDerivAt_mul_log hx.ne').sub ((hasDerivAt_id x).const_mul (Real.log m))).sub (hasDerivAt_id x)).add_const m
    have h2 : (fun x => relDensity x m) =ᶠ[𝓝 x] fun x => x * Real.log x - Real.log m * x - x + m := by
      filter_upwards [lt_mem_nhds hx] with y hy
      unfold relDensity
      rw [Real.log_div hy.ne' hm.ne']; ring
    rw [Real.log_div hx.ne' hm.ne']
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    ring
  have hcomp := ac_comp_sub_eq_integral (a := l) (t := u) (c := c) (B := max B c) (g := φ) (q := q)
    (Ψ := fun x => relDensity x m) (Ψ' := fun x => Real.log (x / m)) hu.1 hcpos (le_max_right _ _)
    (hq.mono_set (by rw [uIcc_of_le hlr, uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2))
    (fun s hs => hφ_eq s (hsub s hs))
    (fun s hs => ⟨hφ_lo s (hsub s hs), ((le_abs_self _).trans (hB s (hsub s hs))).trans (le_max_left _ _)⟩)
    (fun x hx => hder x ((half_pos hcpos).trans_le hx.1))
    (by
      refine ContinuousOn.log (continuousOn_id.div_const m) fun x hx => ?_
      exact (div_pos ((half_pos hcpos).trans_le hx.1) hm).ne')
  linarith [hcomp]

/-- The density of the entropy with the cut-off. -/
noncomputable def cutEnt (ρ θ ε : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  χ z.1 * regEnt ρ θ ε f r z

/-- The derivative of the density of the entropy with the cut-off, along a free path. -/
noncomputable def cutGain (ρ θ ε : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  χ z.1 * collGain ρ θ ε f r z + z.2 0 * deriv χ z.1 * regEnt ρ θ ε f r z

lemma cut_path {p α ρ θ T ε : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hε : 0 < ε) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    ∀ᵐ z : Phase ∂volume, WallPath a b (cutEnt ρ θ ε χ f) (cutGain ρ θ ε χ f) z := by
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  filter_upwards [hf.mild] with z hz
  intro l r hl hlr hr hpos hxl hxr
  have hm := maxwellian_pos hρ hθ (0 : Vec3) z.2
  have hI : ∀ u ∈ Icc l r, u ∈ Icc 0 T := fun u hu => ⟨ha.trans (hl.trans hu.1), hu.2.trans (hr.trans hb)⟩
  have hx : ∀ u ∈ Icc l r, 0 ≤ z.1 + u * z.2 0 := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h; exact hxl
    rcases hu.2.eq_or_lt with h' | h'
    · subst h'; exact hxr
    exact (hpos u ⟨h, h'⟩).le
  have hmild := fun u (hu : u ∈ Icc l r) => hz l (hI l ⟨le_rfl, hlr.le⟩) u (hI u hu) hu.1
    (fun s hs => hpos s ⟨hs.1, hs.2.trans_le hu.2⟩) hxl (hx u hu)
  obtain ⟨h1, h2⟩ := density_ac (F := fun u => f u (z.1 + u * z.2 0, z.2)) hlr.le hm hε
    (hmild r ⟨hlr.le, le_rfl⟩).1 (fun u hu => (hmild u hu).2) (fun u hu => hf.nonneg u (hI u hu) _)
  have hchar : ∀ u, HasDerivAt (fun u => χ (z.1 + u * z.2 0)) (z.2 0 * deriv χ (z.1 + u * z.2 0)) u := by
    intro u
    have h3 : HasDerivAt (fun u => z.1 + u * z.2 0) (z.2 0) u := by
      simpa using ((hasDerivAt_id u).mul_const (z.2 0)).const_add z.1
    have h4 := ((hχ.differentiable one_ne_zero) (z.1 + u * z.2 0)).hasDerivAt.comp u h3
    rw [mul_comm]; exact h4
  have hcont : Continuous fun u => z.2 0 * deriv χ (z.1 + u * z.2 0) := by fun_prop
  have h := ec_prod_ac (A := fun u => χ (z.1 + u * z.2 0))
    (B := fun u => relDensity (f u (z.1 + u * z.2 0, z.2) + ε * maxwellian ρ 0 θ z.2) (maxwellian ρ 0 θ z.2))
    hlr.le (hcont.intervalIntegrable l r) h1
    (fun u hu => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hchar x) (hcont.intervalIntegrable l u)]
      ring) h2
  have h5 := h.2
  have h6 : (∫ u in l..r, cutGain ρ θ ε χ f u (ecShift u z)) =
      ∫ u in l..r, (z.2 0 * deriv χ (z.1 + u * z.2 0) *
          relDensity (f u (z.1 + u * z.2 0, z.2) + ε * maxwellian ρ 0 θ z.2) (maxwellian ρ 0 θ z.2) +
        χ (z.1 + u * z.2 0) * (Real.log ((f u (z.1 + u * z.2 0, z.2) + ε * maxwellian ρ 0 θ z.2) /
          maxwellian ρ 0 θ z.2) * Q (fun w => f u (z.1 + u * z.2 0, w)) z.2)) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [cutGain, collGain, regEnt, ecShift]; ring
  rw [h6]
  simp only [cutEnt, regEnt, ecShift]
  linarith

/-! ### The extension by zero -/

lemma inside_meas {F : ℝ → Phase → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (wallInside F)) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop : Measurable fun q : ℝ × Phase => q.2.1))
    hF measurable_const

lemma inside_nonneg {F : ℝ → Phase → ℝ} {r : ℝ} (hF : ∀ z, 0 ≤ F r z) (z : Phase) : 0 ≤ wallInside F r z := by
  unfold wallInside; split_ifs <;> simp [hF z]

lemma inside_norm {p W : ℝ} {f : ℝ → Phase → ℝ} {r : ℝ} (hb : mirrorNorm p (f r) ≤ ENNReal.ofReal W) :
    phaseNorm p (wallInside f r) ≤ ENNReal.ofReal W := by
  have ham : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst
  have he : ∀ᵐ z ∂(volume.restrict aboveMirror), ENNReal.ofReal (ang z.2 ^ p * |f r z|) ≤ mirrorNorm p (f r) := by
    unfold mirrorNorm
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [(ae_restrict_iff' ham).mp he] with z hz
  by_cases h : 0 < z.1
  · simp only [wallInside, h, ite_true]; exact (hz h).trans hb
  · simp [wallInside, h]

lemma Q_zero (v : Vec3) : Q (fun _ => (0 : ℝ)) v = 0 := by
  simp [Q, Qplus, nu]

lemma inside_collGain (ρ θ ε : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    wallInside (collGain ρ θ ε f) r z = collGain ρ θ ε (wallInside f) r z := by
  by_cases h : 0 < z.1
  · simp only [wallInside, collGain, h, ite_true]
  · simp only [wallInside, collGain, h, ite_false, Q_zero, mul_zero]

end DiffusionWaves.WallEnt
