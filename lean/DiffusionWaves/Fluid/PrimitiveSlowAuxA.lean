-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-! A test of an equation for a primitive with a density that runs backward: the identity on a box and its limit. -/

theorem slowbox_integrable {T t a b : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc T t ×ˢ Icc a b)) :
    Integrable (Function.uncurry g)
      ((volume.restrict (Ioc T t)).prod (volume.restrict (Ioc a b))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Fubini and the fundamental theorem of calculus on a box. -/
theorem slowbox_identity {T t a b : ℝ} (hT : T ≤ t) (hab : a ≤ b)
    {g gs h hy : ℝ → ℝ → ℝ}
    (hg : ∀ s ∈ Icc T t, ∀ y ∈ Icc a b, HasDerivAt (fun s => g s y) (gs s y) s)
    (hh : ∀ s ∈ Icc T t, ∀ y ∈ Icc a b, HasDerivAt (h s) (hy s y) y)
    (hgs : ContinuousOn (Function.uncurry gs) (Icc T t ×ˢ Icc a b))
    (hhy : ContinuousOn (Function.uncurry hy) (Icc T t ×ˢ Icc a b))
    (hgt : ContinuousOn (g t) (Icc a b)) (hgT : ContinuousOn (g T) (Icc a b)) :
    (∫ y in a..b, g t y) - ∫ y in a..b, g T y =
      (∫ s in T..t, (h s b - h s a)) + ∫ s in T..t, ∫ y in a..b, (gs s y - hy s y) := by
  have slice₁ : ∀ s ∈ Icc T t, ∀ k : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry k) (Icc T t ×ˢ Icc a b) →
        IntervalIntegrable (k s) volume a b := by
    intro s hs k hk
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hk.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy' => ⟨hs, hy'⟩)
  have slice₂ : ∀ y ∈ Icc a b, IntervalIntegrable (fun s => gs s y) volume T t := by
    intro y hy'
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact hgs.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hy'⟩)
  have h₁ : (∫ y in a..b, g t y) - ∫ y in a..b, g T y =
      ∫ y in a..b, ∫ s in T..t, gs s y := by
    rw [← intervalIntegral.integral_sub (hgt.intervalIntegrable_of_Icc hab)
      (hgT.intervalIntegrable_of_Icc hab)]
    apply intervalIntegral.integral_congr
    intro y hy'
    rw [uIcc_of_le hab] at hy'
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (slice₂ y hy')
    intro s hs
    rw [uIcc_of_le hT] at hs
    exact hg s hs y hy'
  have h₂ : (∫ y in a..b, ∫ s in T..t, gs s y) = ∫ s in T..t, ∫ y in a..b, gs s y := by
    simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hab]
    exact (integral_integral_swap (slowbox_integrable hgs)).symm
  have i₁ : IntervalIntegrable (fun s => ∫ y in a..b, gs s y) volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    simp only [intervalIntegral.integral_of_le hab]
    exact (slowbox_integrable hgs).integral_prod_left
  have i₂ : IntervalIntegrable (fun s => ∫ y in a..b, hy s y) volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    simp only [intervalIntegral.integral_of_le hab]
    exact (slowbox_integrable hhy).integral_prod_left
  have h₃ : (∫ s in T..t, (h s b - h s a)) = ∫ s in T..t, ∫ y in a..b, hy s y := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT] at hs
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (slice₁ s hs hy hhy)
    intro y hy'
    rw [uIcc_of_le hab] at hy'
    exact hh s hs y hy'
  have h₄ : (∫ s in T..t, ∫ y in a..b, (gs s y - hy s y)) =
      ∫ s in T..t, ((∫ y in a..b, gs s y) - ∫ y in a..b, hy s y) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT] at hs
    exact intervalIntegral.integral_sub (slice₁ s hs gs hgs) (slice₁ s hs hy hhy)
  rw [h₁, h₂, h₃, h₄, intervalIntegral.integral_sub i₁ i₂]
  ring

theorem slowbox_lintegral {T t a b : ℝ} (hT : T ≤ t) (hab : a ≤ b)
    {g E : ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hle : ∀ s ∈ Icc T t, ∀ y, |g s y| ≤ E s y)
    (hE : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (E s y)) ≤ ENNReal.ofReal R) :
    |∫ s in T..t, ∫ y in a..b, g s y| ≤ R := by
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hR, ofReal_norm,
    intervalIntegral.integral_of_le hT]
  refine le_trans ?_ hE
  calc
    _ ≤ ∫⁻ s in Ioc T t, ‖∫ y in a..b, g s y‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s in Icc T t, ‖∫ y in a..b, g s y‖ₑ := lintegral_mono_set Ioc_subset_Icc_self
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [intervalIntegral.integral_of_le hab]
      calc
        _ ≤ ∫⁻ y in Ioc a b, ‖g s y‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y, ‖g s y‖ₑ := setLIntegral_le_lintegral _ _
        _ ≤ _ := by
          apply lintegral_mono
          intro y
          beta_reduce
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hle s hs y)

/-- The test of `∂_s Q = e`, `∂_y Q = U + Vy` with the density `ψ`. -/
theorem slowbox_core {D T t A M B R G : ℝ} (hD : 0 < D) (hT : T ≤ t)
    (_hA : 0 ≤ A) (_hM : 0 ≤ M) (hB : 0 ≤ B) (hR : 0 ≤ R) (hG : 0 ≤ G)
    {ψ ψ₁ ψ₂ Q e U Uy Vy b b₁ : ℝ → ℝ → ℝ}
    (cψ : ContinuousOn (Function.uncurry ψ) (Icc T t ×ˢ univ))
    (cψ₁ : ContinuousOn (Function.uncurry ψ₁) (Icc T t ×ˢ univ))
    (cψ₂ : ContinuousOn (Function.uncurry ψ₂) (Icc T t ×ˢ univ))
    (cQ : ContinuousOn (Function.uncurry Q) (Icc T t ×ˢ univ))
    (ce : ContinuousOn (Function.uncurry e) (Icc T t ×ˢ univ))
    (cU : ContinuousOn (Function.uncurry U) (Icc T t ×ˢ univ))
    (cUy : ContinuousOn (Function.uncurry Uy) (Icc T t ×ˢ univ))
    (cVy : ContinuousOn (Function.uncurry Vy) (Icc T t ×ˢ univ))
    (cb : ContinuousOn (Function.uncurry b) (Icc T t ×ˢ univ))
    (cb₁ : ContinuousOn (Function.uncurry b₁) (Icc T t ×ˢ univ))
    (dψ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun s => ψ s y) (-D * ψ₂ s y) s)
    (dψ₁ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (ψ s) (ψ₁ s y) y)
    (dψ₂ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (ψ₁ s) (ψ₂ s y) y)
    (dQ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun s => Q s y) (e s y) s)
    (dQy : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (Q s) (U s y + Vy s y) y)
    (dU : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (U s) (Uy s y) y)
    (db : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (b s) (b₁ s y) y)
    (hψ : ∀ s ∈ Icc T t, ∀ y, |ψ s y| + |ψ₁ s y| ≤ B * Real.exp (-|y|))
    (hQ : ∀ s ∈ Icc T t, ∀ y, |Q s y| ≤ A * (1 + |y|))
    (hU : ∀ s ∈ Icc T t, ∀ y, |U s y| ≤ M ∧ |b s y| ≤ M)
    (iψ : ∀ s ∈ Icc T t, Integrable (fun y => ψ s y * Q s y) volume)
    (hres : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
      |ψ s y * (e s y - D * Uy s y - b₁ s y)|) ≤ ENNReal.ofReal R)
    (hflux : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
      |ψ₁ s y * (b s y - D * Vy s y)|) ≤ ENNReal.ofReal G) :
    |(∫ y, ψ t y * Q t y) - ∫ y, ψ T y * Q T y| ≤ R + G := by
  let g := fun s y => ψ s y * Q s y
  let gs := fun s y => -D * ψ₂ s y * Q s y + ψ s y * e s y
  let h := fun s y => ψ s y * (D * U s y + b s y) - D * (ψ₁ s y * Q s y)
  let hy := fun s y => ψ₁ s y * (D * U s y + b s y) + ψ s y * (D * Uy s y + b₁ s y) -
    D * (ψ₂ s y * Q s y + ψ₁ s y * (U s y + Vy s y))
  have cgs : ContinuousOn (Function.uncurry gs) (Icc T t ×ˢ univ) :=
    ((continuousOn_const.mul cψ₂).mul cQ).add (cψ.mul ce)
  have chy : ContinuousOn (Function.uncurry hy) (Icc T t ×ˢ univ) :=
    ((cψ₁.mul ((continuousOn_const.mul cU).add cb)).add
      (cψ.mul ((continuousOn_const.mul cUy).add cb₁))).sub
      (continuousOn_const.mul ((cψ₂.mul cQ).add (cψ₁.mul (cU.add cVy))))
  have dg : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun s => g s y) (gs s y) s :=
    fun s hs y => (dψ s hs y).mul (dQ s hs y)
  have dh : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (h s) (hy s y) y := by
    intro s hs y
    exact ((dψ₁ s hs y).mul (((dU s hs y).const_mul D).add (db s hs y))).sub
      (((dψ₂ s hs y).mul (dQy s hs y)).const_mul D)
  let ε := fun k : ℝ => (2 * (B * Real.exp (-k) * ((D + 1) * M + D * (A * (1 + k))))) * (t - T)
  have hh : ∀ s ∈ Icc T t, ∀ y, |h s y| ≤
      B * Real.exp (-|y|) * ((D + 1) * M + D * (A * (1 + |y|))) := by
    intro s hs y
    have h₁ := hψ s hs y
    have h₂ := hQ s hs y
    obtain ⟨h₃, h₄⟩ := hU s hs y
    have e₀ : 0 ≤ B * Real.exp (-|y|) := by positivity
    have e₁ : |ψ s y| ≤ B * Real.exp (-|y|) := by linarith [abs_nonneg (ψ₁ s y)]
    have e₂ : |ψ₁ s y| ≤ B * Real.exp (-|y|) := by linarith [abs_nonneg (ψ s y)]
    have e₃ : |D * U s y + b s y| ≤ (D + 1) * M := by
      calc
        _ ≤ |D * U s y| + |b s y| := abs_add_le _ _
        _ = D * |U s y| + |b s y| := by rw [abs_mul, abs_of_pos hD]
        _ ≤ D * M + M := add_le_add (mul_le_mul_of_nonneg_left h₃ hD.le) h₄
        _ = _ := by ring
    calc
      _ ≤ |ψ s y * (D * U s y + b s y)| + |D * (ψ₁ s y * Q s y)| := abs_sub _ _
      _ = |ψ s y| * |D * U s y + b s y| + D * (|ψ₁ s y| * |Q s y|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hD]
      _ ≤ (B * Real.exp (-|y|)) * ((D + 1) * M) +
          D * ((B * Real.exp (-|y|)) * (A * (1 + |y|))) := by
        apply add_le_add
        · exact mul_le_mul e₁ e₃ (abs_nonneg _) e₀
        · exact mul_le_mul_of_nonneg_left (mul_le_mul e₂ h₂ (abs_nonneg _) e₀) hD.le
      _ = _ := by ring
  have hbox : ∀ k ≥ (0 : ℝ),
      |(∫ y in (-k)..k, g t y) - ∫ y in (-k)..k, g T y| ≤ ε k + (R + G) := by
    intro k hk
    have hkk : -k ≤ k := by linarith
    have hsub : Icc T t ×ˢ Icc (-k) k ⊆ Icc T t ×ˢ univ :=
      prod_mono subset_rfl (subset_univ _)
    have cg : ∀ s ∈ Icc T t, ContinuousOn (g s) (Icc (-k) k) := by
      intro s hs
      exact (cψ.mul cQ).comp (continuousOn_const.prodMk continuousOn_id)
        (fun y _ => ⟨hs, mem_univ y⟩)
    have hid := slowbox_identity hT hkk (fun s hs y _ => dg s hs y) (fun s hs y _ => dh s hs y)
      (cgs.mono hsub) (chy.mono hsub) (cg t (right_mem_Icc.2 hT)) (cg T (left_mem_Icc.2 hT))
    let r := fun s y => ψ s y * (e s y - D * Uy s y - b₁ s y)
    let j := fun s y => ψ₁ s y * (b s y - D * Vy s y)
    have cr : ContinuousOn (Function.uncurry r) (Icc T t ×ˢ univ) :=
      cψ.mul ((ce.sub (continuousOn_const.mul cUy)).sub cb₁)
    have cj : ContinuousOn (Function.uncurry j) (Icc T t ×ˢ univ) :=
      cψ₁.mul (cb.sub (continuousOn_const.mul cVy))
    have slice : ∀ s ∈ Icc T t, ∀ q : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry q) (Icc T t ×ˢ univ) →
          IntervalIntegrable (q s) volume (-k) k := by
      intro s hs q hq
      apply ContinuousOn.intervalIntegrable_of_Icc hkk
      exact hq.comp (continuousOn_const.prodMk continuousOn_id) (fun y _ => ⟨hs, mem_univ y⟩)
    have hint : ∀ q : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry q) (Icc T t ×ˢ univ) →
        IntervalIntegrable (fun s => ∫ y in (-k)..k, q s y) volume T t := by
      intro q hq
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      simp only [intervalIntegral.integral_of_le hkk]
      exact (slowbox_integrable (hq.mono hsub)).integral_prod_left
    have hsplit : (∫ s in T..t, ∫ y in (-k)..k, (gs s y - hy s y)) =
        (∫ s in T..t, ∫ y in (-k)..k, r s y) - ∫ s in T..t, ∫ y in (-k)..k, j s y := by
      rw [← intervalIntegral.integral_sub (hint r cr) (hint j cj)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hT] at hs
      beta_reduce
      rw [← intervalIntegral.integral_sub (slice s hs r cr) (slice s hs j cj)]
      apply intervalIntegral.integral_congr
      intro y _
      simp only [gs, hy, r, j]
      ring
    have hr' : |∫ s in T..t, ∫ y in (-k)..k, r s y| ≤ R :=
      slowbox_lintegral hT hkk hR (fun s _ y => le_refl |r s y|) hres
    have hj' : |∫ s in T..t, ∫ y in (-k)..k, j s y| ≤ G :=
      slowbox_lintegral hT hkk hG (fun s _ y => le_refl |j s y|) hflux
    have hb' : |∫ s in T..t, (h s k - h s (-k))| ≤ ε k := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := t)
        (f := fun s => h s k - h s (-k))
        (C := 2 * (B * Real.exp (-k) * ((D + 1) * M + D * (A * (1 + k))))) (by
          intro s hs
          rw [uIoc_of_le hT] at hs
          have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2⟩
          have h₁ := hh s hs' k
          have h₂ := hh s hs' (-k)
          rw [abs_neg] at h₂
          rw [abs_of_nonneg hk] at h₁ h₂
          rw [Real.norm_eq_abs]
          linarith [abs_sub (h s k) (h s (-k))])
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hT)] at hn
      exact hn
    rw [hid, hsplit]
    obtain ⟨a₁, a₂⟩ := abs_le.1 hr'
    obtain ⟨a₃, a₄⟩ := abs_le.1 hj'
    obtain ⟨a₅, a₆⟩ := abs_le.1 hb'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hε : Tendsto ε atTop (𝓝 0) := by
    have e₁ : Tendsto (fun k : ℝ => Real.exp (-k)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have e₂ : Tendsto (fun k : ℝ => k * Real.exp (-k)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have e₃ := (((e₁.const_mul ((D + 1) * M + D * A)).add (e₂.const_mul (D * A))).const_mul
      (2 * B)).mul_const (t - T)
    simp only [mul_zero, add_zero, zero_mul] at e₃
    refine e₃.congr (fun k => ?_)
    simp only [ε]
    ring
  have ht := intervalIntegral_tendsto_integral (iψ t (right_mem_Icc.2 hT))
    tendsto_neg_atTop_atBot tendsto_id
  have ht' := intervalIntegral_tendsto_integral (iψ T (left_mem_Icc.2 hT))
    tendsto_neg_atTop_atBot tendsto_id
  have hl := (ht.sub ht').abs
  have hu : Tendsto (fun k => ε k + (R + G)) atTop (𝓝 (R + G)) := by
    simpa using hε.add_const (R + G)
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
  exact hbox k hk

end DiffusionWaves
