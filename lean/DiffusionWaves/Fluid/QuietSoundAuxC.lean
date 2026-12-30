-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietSoundAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace QuietSoundAux

noncomputable section

/-! The dual equation of the corrected wave, integrated over a time interval. -/

lemma qsVertical {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsCont a b f) (y : ℝ) :
    ContinuousOn (fun s => f s y) (Icc a b) := by
  let g : ℝ → ℝ × ℝ := fun s => (s, y)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hm : MapsTo g (Icc a b) (Icc a b ×ˢ (univ : Set ℝ)) :=
    fun _ hs => ⟨hs, mem_univ _⟩
  exact hf.comp hg.continuousOn hm

lemma qsClosedDy {a b : ℝ} {f : ℝ → ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Icc a b ×ˢ (univ : Set ℝ))) {s : ℝ} (hs : s ∈ Icc a b) (y : ℝ) :
    HasDerivAt (f s) (dy f s y) y := by
  let U := Icc a b ×ˢ (univ : Set ℝ)
  have hU : UniqueDiffOn ℝ U :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hd := ((contDiffOn_infty_iff_fderivWithin hU).mp hf).1
  have hi : HasDerivAt (fun x : ℝ => (s, x)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have hm : MapsTo (fun x : ℝ => (s, x)) univ U :=
    fun _ _ => ⟨hs, mem_univ _⟩
  have h := (hd (s, y) ⟨hs, mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    y hi.hasDerivWithinAt hm
  exact (hasDerivWithinAt_univ.mp h).differentiableAt.hasDerivAt

lemma qsInteriorDt {a b : ℝ} {f : ℝ → ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Icc a b ×ˢ (univ : Set ℝ))) {s : ℝ} (hs : s ∈ Ioo a b) (y : ℝ) :
    HasDerivAt (fun r => f r y) (dt f s y) s := by
  let U := Icc a b ×ˢ (univ : Set ℝ)
  have hU : UniqueDiffOn ℝ U :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hd := ((contDiffOn_infty_iff_fderivWithin hU).mp hf).1
  have hxy : (s, y) ∈ U := ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
  have hn : U ∈ 𝓝 (s, y) :=
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
  have hi : HasDerivAt (fun r : ℝ => (r, y)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have h := ((hd (s, y) hxy).differentiableAt hn).hasFDerivAt.comp_hasDerivAt s hi
  exact h.differentiableAt.hasDerivAt

lemma qsRectInt {a b l r : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsCont a b f) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc l r))) := by
  rw [Measure.prod_restrict]
  have hm : Icc a b ×ˢ Icc l r ⊆ Icc a b ×ˢ (univ : Set ℝ) :=
    Set.prod_mono (Subset.refl _) (subset_univ _)
  exact (hf.mono hm).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma qsFTCtime {a b : ℝ} {f g : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hf : qsCont a b f) (hg : qsCont a b g)
    (hd : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => f r y) (g s y) s)
    (y : ℝ) :
    (∫ s in Icc a b, g s y) = f b y - f a y := by
  have hi : IntervalIntegrable (fun s => g s y) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (qsVertical hg y).integrableOn_compact isCompact_Icc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (qsVertical hf y) (fun s hs => hd s hs y) hi
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h
  exact h

lemma qsFTCspace {a b l r : ℝ} {f g : ℝ → ℝ → ℝ}
    (hlr : l ≤ r) (hg : qsCont a b g)
    (hd : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (f s) (g s y) y)
    {s : ℝ} (hs : s ∈ Icc a b) :
    (∫ y in Icc l r, g s y) = f s r - f s l := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y (_ : y ∈ uIcc l r) => hd s hs y)
    ((qsSlice hg hs).intervalIntegrable l r)
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc] at h
  exact h

lemma qsRectCost {a b l r B : ℝ} {H v : ℝ → ℝ → ℝ}
    (hB : 0 ≤ B)
    (hH : ∀ s ∈ Icc a b, ∀ y, |H s y| ≤ v s y)
    (hv : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (v s y)) ≤ ENNReal.ofReal B) :
    |∫ s in Icc a b, ∫ y in Icc l r, H s y| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine le_trans (qsIntegral (Eventually.of_forall fun s => norm_nonneg _))
    (le_trans ?_ hv)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine le_trans (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _))
    (le_trans (qsIntegral (Eventually.of_forall fun y => norm_nonneg _)) ?_)
  apply lintegral_mono' Measure.restrict_le_self
  intro y
  change ENNReal.ofReal ‖H s y‖ ≤ ENNReal.ofReal (v s y)
  rw [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hH s hs y)

lemma qsRectIdentity {a b l r : ℝ} {f G H Z : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hlr : l ≤ r)
    (hf : qsCont a b f) (hG : qsCont a b G)
    (hH : qsCont a b H) (hZ : qsCont a b Z)
    (ht : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun u => f u y) (H s y - Z s y) s)
    (hy : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (G s) (Z s y) y) :
    (∫ y in Icc l r, (f b y - f a y)) +
      (∫ s in Icc a b, (G s r - G s l)) =
      ∫ s in Icc a b, ∫ y in Icc l r, H s y := by
  let Y := fun s y => H s y - Z s y
  have hY : qsCont a b Y := hH.sub hZ
  have hi := qsRectInt (l := l) (r := r) hY
  have hswap : (∫ s in Icc a b, ∫ y in Icc l r, Y s y) =
      ∫ y in Icc l r, ∫ s in Icc a b, Y s y :=
    integral_integral_swap hi
  have heq : (∫ y in Icc l r, (f b y - f a y)) =
      ∫ s in Icc a b, ∫ y in Icc l r, Y s y := by
    rw [hswap]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => (qsFTCtime hab hf hY ht y).symm
  have hiY : IntegrableOn (fun s => ∫ y in Icc l r, Y s y) (Icc a b) volume := by
    exact hi.integral_prod_left
  have hiG : IntegrableOn (fun s => G s r - G s l) (Icc a b) volume :=
    ((qsVertical hG r).sub (qsVertical hG l)).integrableOn_compact isCompact_Icc
  rw [heq, ← integral_add hiY hiG]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hiH : IntegrableOn (H s) (Icc l r) volume :=
    (qsSlice hH hs).continuousOn.integrableOn_compact isCompact_Icc
  have hiZ : IntegrableOn (Z s) (Icc l r) volume :=
    (qsSlice hZ hs).continuousOn.integrableOn_compact isCompact_Icc
  change (∫ y in Icc l r, (H s y - Z s y)) + (G s r - G s l) =
    ∫ y in Icc l r, H s y
  rw [integral_sub hiH hiZ, qsFTCspace hlr hZ hy hs, sub_add_cancel]

lemma qsExpanding {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n : ℕ => ∫ y in Icc (-(n : ℝ)) n, f y) atTop
      (𝓝 (∫ y, f y)) := by
  let g : ℕ → ℝ → ℝ := fun n => (Icc (-(n : ℝ)) n).indicator f
  have hg (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    hf.aestronglyMeasurable.indicator measurableSet_Icc
  have hbound (n : ℕ) : ∀ᵐ y ∂volume, ‖g n y‖ ≤ ‖f y‖ := by
    refine Eventually.of_forall fun y => ?_
    unfold g
    by_cases hy : y ∈ Icc (-(n : ℝ)) n
    · simp [hy]
    · simp [hy]
  have hlim : ∀ᵐ y ∂volume, Tendsto (fun n => g n y) atTop (𝓝 (f y)) := by
    refine Eventually.of_forall fun y => ?_
    have hn : ∀ᶠ n : ℕ in atTop, |y| ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)
    apply tendsto_const_nhds.congr'
    filter_upwards [hn] with n h
    have hy : y ∈ Icc (-(n : ℝ)) n := abs_le.mp h
    simp [g, hy]
  have h := tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
    hg hf.norm hbound hlim
  simpa only [g, integral_indicator measurableSet_Icc] using h

lemma qsSideLimit {a b : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ}
    (hG : ∀ s ∈ Icc a b, ∀ y, |G s y| ≤ M * Real.exp (-|y|)) :
    Tendsto (fun n : ℕ => ∫ s in Icc a b, (G s n - G s (-(n : ℝ))))
      atTop (𝓝 0) := by
  have hex : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ =>
      (volume (Icc a b)).toReal * (2 * M * Real.exp (-(n : ℝ))))
      atTop (𝓝 0) := by
    simpa using (hex.const_mul (2 * M)).const_mul (volume (Icc a b)).toReal
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
  intro n
  have hc : Integrable (fun _ : ℝ => 2 * M * Real.exp (-(n : ℝ)))
      (volume.restrict (Icc a b)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hle : ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖G s n - G s (-(n : ℝ))‖ ≤ 2 * M * Real.exp (-(n : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    have h := qsAbsSub (hG s hs n) (hG s hs (-(n : ℝ)))
    simp only [abs_neg, Nat.abs_cast] at h
    linarith
  refine (norm_integral_le_of_norm_le hc hle).trans ?_
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  exact le_rfl

lemma qsDivergence {a b B M : ℝ} {f G H Z v : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hf : qsCont a b f) (hG : qsCont a b G)
    (hH : qsCont a b H) (hZ : qsCont a b Z)
    (ha : Integrable (f a) volume) (hb : Integrable (f b) volume)
    (ht : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun u => f u y) (H s y - Z s y) s)
    (hy : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (G s) (Z s y) y)
    (hdec : ∀ s ∈ Icc a b, ∀ y, |G s y| ≤ M * Real.exp (-|y|))
    (hcost : ∀ s ∈ Icc a b, ∀ y, |H s y| ≤ v s y)
    (hv : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (v s y)) ≤ ENNReal.ofReal B) :
    |(∫ y, f b y) - ∫ y, f a y| ≤ B := by
  have hi : Integrable (fun y => f b y - f a y) volume := hb.sub ha
  have hl := ((qsExpanding hi).add (qsSideLimit hdec)).abs
  rw [add_zero, integral_sub hb ha] at hl
  refine le_of_tendsto hl (Eventually.of_forall fun n => ?_)
  have hn : -(n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [qsRectIdentity hab hn hf hG hH hZ ht hy]
  exact qsRectCost hB hcost hv

def qsCurrent (P : FluidPar) (F : Flow) (ψ : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  (Real.sqrt P.γ + F.betaW P s y) * ψ s y * qsW P F s y +
  P.D * (dy ψ s y * qsW P F s y - ψ s y * dy (qsW P F) s y) -
  ψ s y * qsFlux P F s y

lemma qsCurrentDecay (P : FluidPar) {C T a b y₀ : ℝ} {F : Flow}
    {Jst ψ : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hTa : T ≤ a) (hab : a < b)
    (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ) :
    ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ y,
      |qsCurrent P F ψ s y| ≤ M * Real.exp (-|y|) := by
  obtain ⟨hw, hf⟩ := qsWaveExpr P (b := b) hF hTa
  have hb := (qsExpr.const (Real.sqrt P.γ)).add (qsBetaExpr P (b := b) hF hTa)
  obtain ⟨V, hV⟩ := hb.bound hTa hab
  obtain ⟨W, hW⟩ := hw.bound hTa hab
  obtain ⟨D, hD⟩ := hw.step.2.bound hTa hab
  obtain ⟨Q, hQ⟩ := hf.bound hTa hab
  obtain ⟨R, hR⟩ := hψ.decay
  refine ⟨V * R * W + |P.D| * (R * W + R * D) + R * Q, ?_⟩
  intro s hs y
  have h₁ : |ψ s y| ≤ R * Real.exp (-|y|) := by
    rw [abs_of_pos (hψ.pos s hs y)]
    linarith [hR s hs y, abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
  have h₂ : |dy ψ s y| ≤ R * Real.exp (-|y|) := by
    linarith [hR s hs y, hψ.pos s hs y, abs_nonneg ((dy^[2] ψ) s y)]
  unfold qsCurrent
  refine (qsAbsSub (qsAbsAdd (qsAbsMul (qsAbsMul (hV s hs y) h₁) (hW s hs y))
    (qsAbsScale P.D (qsAbsSub (qsAbsMul h₂ (hW s hs y))
      (qsAbsMul h₁ (hD s hs y))))) (qsAbsMul h₁ (hQ s hs y))).trans ?_
  exact le_of_eq (by ring)

lemma qsCurrentEquation (P : FluidPar) {C T a b y₀ : ℝ} {F : Flow}
    {Jst ψ : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hTa : T ≤ a) (hab : a < b)
    (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ)
    (s : ℝ) (hs : s ∈ Ioo a b) (y : ℝ) :
    HasDerivAt (fun r => ψ r y * qsW P F r y)
      (ψ s y * qsRem P F s y - dy ψ s y * qsFlux P F s y -
        dy (qsCurrent P F ψ) s y) s := by
  have hs₀ : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
  have hs' := qsTimeSub hTa hs₀
  obtain ⟨hw, hf⟩ := qsWaveExpr P (b := b) hF hTa
  have hw' := qsOpenDeriv hw.smooth hs' y
  have hwy := (qsOpenDeriv hw.step.2.smooth hs' y).2
  have hfy := (qsOpenDeriv hf.smooth hs' y).2
  have hpy := qsClosedDy hab hψ.smooth hs₀ y
  have hpyy := qsClosedDy hab (qsDySmooth hab hψ.smooth) hs₀ y
  have hpt := qsInteriorDt hab hψ.smooth hs y
  have hb := (qsExpr.const (Real.sqrt P.γ)).add (qsBetaExpr P (b := b) hF hTa)
  let B := fun r z => (Real.sqrt P.γ + F.betaW P r z) * ψ r z
  have hby : HasDerivAt (B s) (dy B s y) y :=
    (((qsOpenDeriv hb.smooth hs' y).2.mul hpy).differentiableAt.hasDerivAt)
  have hg := ((hby.mul hw'.2).add
    (((hpyy.mul hw'.2).sub (hpy.mul hwy)).const_mul P.D)).sub (hpy.mul hfy)
  have hg' : dy (qsCurrent P F ψ) s y =
      dy B s y * qsW P F s y + B s y * dy (qsW P F) s y +
      P.D * (dy (dy ψ) s y * qsW P F s y +
        dy ψ s y * dy (qsW P F) s y -
        (dy ψ s y * dy (qsW P F) s y + ψ s y * dy (dy (qsW P F)) s y)) -
      (dy ψ s y * qsFlux P F s y + ψ s y * dy (qsFlux P F) s y) :=
    hg.deriv
  have heq : dt ψ s y + dy B s y + P.D * dy (dy ψ) s y = 0 :=
    hψ.eq s hs y
  convert hpt.mul hw'.1 using 1
  rw [hg']
  unfold qsRem
  change ψ s y * (dt (qsW P F) s y +
    (Real.sqrt P.γ + F.betaW P s y) * dy (qsW P F) s y -
    P.D * dy (dy (qsW P F)) s y - dy (qsFlux P F) s y) -
    dy ψ s y * qsFlux P F s y - _ = _
  have hB : B s y = (Real.sqrt P.γ + F.betaW P s y) * ψ s y := rfl
  rw [hB]
  linear_combination -qsW P F s y * heq

/-- The integrated dual equation for the corrected wave. -/
lemma qsDual (P : FluidPar) {C T a b y₀ B : ℝ} {F : Flow}
    {Jst ψ : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hTa : T ≤ a) (hab : a < b)
    (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ)
    (hB : 0 ≤ B)
    (h : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal
      (ψ s y * |qsRem P F s y| + |dy ψ s y| * |qsFlux P F s y|)) ≤
      ENNReal.ofReal B) :
    Integrable (fun y => ψ b y * qsW P F b y) volume ∧
    |(∫ y, ψ b y * qsW P F b y) - ∫ y, ψ a y * qsW P F a y| ≤ B := by
  let f := fun s y => ψ s y * qsW P F s y
  let G := qsCurrent P F ψ
  let H := fun s y => ψ s y * qsRem P F s y - dy ψ s y * qsFlux P F s y
  let v := fun s y => ψ s y * |qsRem P F s y| + |dy ψ s y| * |qsFlux P F s y|
  let U := Icc a b ×ˢ (univ : Set ℝ)
  have hsub : U ⊆ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    Set.prod_mono (qsTimeSub hTa) (Subset.refl _)
  obtain ⟨hw, hflux⟩ := qsWaveExpr P (b := b) hF hTa
  have hwc := hw.smooth.mono hsub
  have hfc := hflux.smooth.mono hsub
  have hrc := (qsRemExpr P (b := b) hF hTa).smooth.mono hsub
  have hbc := ((qsExpr.const (Real.sqrt P.γ)).add
    (qsBetaExpr P (b := b) hF hTa)).smooth.mono hsub
  have hdyψ := qsDySmooth hab hψ.smooth
  have hdyw := qsDySmooth hab hwc
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => P.D) U :=
    contDiffOn_const
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) U :=
    (((hbc.mul hψ.smooth).mul hwc).add
      (hD.mul ((hdyψ.mul hwc).sub (hψ.smooth.mul hdyw)))).sub
      (hψ.smooth.mul hfc)
  have hf : qsCont a b f := (hψ.smooth.mul hwc).continuousOn
  have hH : qsCont a b H :=
    ((hψ.smooth.mul hrc).sub (hdyψ.mul hfc)).continuousOn
  have hZ : qsCont a b (dy G) := (qsDySmooth hab hG).continuousOn
  obtain ⟨W, hW⟩ := hw.bound hTa hab
  have hi (s : ℝ) (hs : s ∈ Icc a b) : Integrable (f s) volume := by
    apply ((hψ.mass s hs).1.mul_const W).mono'
      (qsSlice hf hs).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    change ‖ψ s y * qsW P F s y‖ ≤ ψ s y * W
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos s hs y)]
    exact mul_le_mul_of_nonneg_left (hW s hs y) (hψ.pos s hs y).le
  have hcost (s : ℝ) (hs : s ∈ Icc a b) (y : ℝ) : |H s y| ≤ v s y := by
    unfold H v
    refine (qsAbsSub (le_refl _) (le_refl _)).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hψ.pos s hs y)]
  obtain ⟨M, hM⟩ := qsCurrentDecay P hF hTa hab hψ
  have ha := hi a ⟨le_rfl, hab.le⟩
  have hb := hi b ⟨hab.le, le_rfl⟩
  refine ⟨hb, ?_⟩
  exact qsDivergence hab.le hB hf hG.continuousOn hH hZ ha hb
    (qsCurrentEquation P hF hTa hab hψ)
    (fun _ hs y => qsClosedDy hab hG hs y) hM hcost h

end

end QuietSoundAux

end DiffusionWaves
