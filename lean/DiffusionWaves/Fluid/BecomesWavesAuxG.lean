-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxC

public import DiffusionWaves.Fluid.BecomesWavesAuxD

public import DiffusionWaves.Fluid.WaveMass

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- The dual equation for a function `Z` with the source `R + ∂_y Φ`. -/
lemma bwDual {D bs a b y₀ B : ℝ} {β ψ Z R Φ Φ' : ℝ → ℝ → ℝ} (hab : a < b)
    (hψ : BackDensity D bs a b y₀ β ψ)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ (univ : Set ℝ)))
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (Icc a b ×ˢ (univ : Set ℝ)))
    (hR : qsCont a b R) (hΦ : qsCont a b Φ) (hΦ' : qsCont a b Φ')
    (hd : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (Φ s) (Φ' s y) y)
    (hb : ∃ M, ∀ s ∈ Icc a b, ∀ y, |β s y| ≤ M ∧ |Z s y| ≤ M ∧ |dy Z s y| ≤ M ∧ |Φ s y| ≤ M)
    (heq : ∀ s ∈ Ioo a b, ∀ y,
      dt Z s y + (bs + β s y) * dy Z s y - D * dy (dy Z) s y = R s y + Φ' s y)
    (h : qsPaid a b (fun s y => ψ s y * |R s y| + |dy ψ s y| * |Φ s y|) B) :
    Integrable (fun y => ψ a y * Z a y) volume ∧
    Integrable (fun y => ψ b y * Z b y) volume ∧
    |(∫ y, ψ b y * Z b y) - ∫ y, ψ a y * Z a y| ≤ B := by
  obtain ⟨M, hM⟩ := hb
  have hyZ := qsDySmooth hab hZ
  have hyyZ := qsDySmooth hab hyZ
  have hyψ := qsDySmooth hab hψ.smooth
  have hyyψ := qsDySmooth hab hyψ
  let E := fun s y => (bs + β s y) * ψ s y
  have hE : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry E) (Icc a b ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_const.add hβ).mul hψ.smooth
  have hyE := qsDySmooth hab hE
  let f := fun s y => ψ s y * Z s y
  let G := fun s y => E s y * Z s y + D * (dy ψ s y * Z s y - ψ s y * dy Z s y) - ψ s y * Φ s y
  let G' := fun s y => (dy E s y * Z s y + E s y * dy Z s y) +
    D * ((dy (dy ψ) s y * Z s y + dy ψ s y * dy Z s y) -
      (dy ψ s y * dy Z s y + ψ s y * dy (dy Z) s y)) -
    (dy ψ s y * Φ s y + ψ s y * Φ' s y)
  let H := fun s y => ψ s y * R s y - dy ψ s y * Φ s y
  have cψ := hψ.smooth.continuousOn
  have cyψ := hyψ.continuousOn
  have cyyψ := hyyψ.continuousOn
  have cZ := hZ.continuousOn
  have cyZ := hyZ.continuousOn
  have cyyZ := hyyZ.continuousOn
  have cE := hE.continuousOn
  have cyE := hyE.continuousOn
  have cD : ContinuousOn (fun _ : ℝ × ℝ => D) (Icc a b ×ˢ (univ : Set ℝ)) := continuousOn_const
  have hf : qsCont a b f := cψ.mul cZ
  have hG : qsCont a b G :=
    ((cE.mul cZ).add (cD.mul ((cyψ.mul cZ).sub (cψ.mul cyZ)))).sub (cψ.mul hΦ)
  have hG' : qsCont a b G' :=
    (((cyE.mul cZ).add (cE.mul cyZ)).add (cD.mul (((cyyψ.mul cZ).add (cyψ.mul cyZ)).sub
      ((cyψ.mul cyZ).add (cψ.mul cyyZ))))).sub ((cyψ.mul hΦ).add (cψ.mul hΦ'))
  have hH : qsCont a b H := (cψ.mul hR).sub (cyψ.mul hΦ)
  have hi (s : ℝ) (hs : s ∈ Icc a b) : Integrable (f s) volume := by
    apply ((hψ.mass s hs).1.mul_const M).mono' (qsSlice hf hs).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    change ‖ψ s y * Z s y‖ ≤ ψ s y * M
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos s hs y)]
    exact mul_le_mul_of_nonneg_left (hM s hs y).2.1 (hψ.pos s hs y).le
  have hcost (s : ℝ) (hs : s ∈ Icc a b) (y : ℝ) :
      |H s y| ≤ ψ s y * |R s y| + |dy ψ s y| * |Φ s y| := by
    refine (qsAbsSub (le_refl _) (le_refl _)).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hψ.pos s hs y)]
  have hy (s : ℝ) (hs : s ∈ Icc a b) (y : ℝ) : HasDerivAt (G s) (G' s y) y :=
    ((((qsClosedDy hab hE hs y).mul (qsClosedDy hab hZ hs y)).add
      ((((qsClosedDy hab hyψ hs y).mul (qsClosedDy hab hZ hs y)).sub
        ((qsClosedDy hab hψ.smooth hs y).mul (qsClosedDy hab hyZ hs y))).const_mul D)).sub
      ((qsClosedDy hab hψ.smooth hs y).mul (hd s hs y)))
  have ht (s : ℝ) (hs : s ∈ Ioo a b) (y : ℝ) :
      HasDerivAt (fun u => f u y) (H s y - G' s y) s := by
    have h₁ := (qsInteriorDt hab hψ.smooth hs y).mul (qsInteriorDt hab hZ hs y)
    convert h₁ using 1
    have h₂ : dt ψ s y + dy E s y + D * dy (dy ψ) s y = 0 := hψ.eq s hs y
    have h₃ := heq s hs y
    simp only [H, G']
    have h₄ : E s y = (bs + β s y) * ψ s y := rfl
    rw [h₄]
    linear_combination -Z s y * h₂ - ψ s y * h₃
  obtain ⟨Q, hQ⟩ := hψ.decay
  have hdec : ∀ s ∈ Icc a b, ∀ y,
      |G s y| ≤ ((|bs| + M) * Q * M + |D| * (Q * M + Q * M) + Q * M) * Real.exp (-|y|) := by
    intro s hs y
    obtain ⟨m₁, m₂, m₃, m₄⟩ := hM s hs y
    have h₁ : |ψ s y| ≤ Q * Real.exp (-|y|) := by
      rw [abs_of_pos (hψ.pos s hs y)]
      linarith [hQ s hs y, abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
    have h₂ : |dy ψ s y| ≤ Q * Real.exp (-|y|) := by
      linarith [hQ s hs y, hψ.pos s hs y, abs_nonneg ((dy^[2] ψ) s y)]
    refine (qsAbsSub (qsAbsAdd (qsAbsMul (qsAbsMul (qsAbsAdd (le_refl |bs|) m₁) h₁) m₂)
      (qsAbsScale D (qsAbsSub (qsAbsMul h₂ m₂) (qsAbsMul h₁ m₃))))
      (qsAbsMul h₁ m₄)).trans ?_
    exact le_of_eq (by ring)
  have ha' := hi a ⟨le_rfl, hab.le⟩
  have hb' := hi b ⟨hab.le, le_rfl⟩
  exact ⟨ha', hb', qsDivergence hab.le h.1 hf hG hH hG' ha' hb' ht hy hdec hcost h.bound⟩

lemma bwHeatMass (y : ℝ) : Integrable (heatOne y) volume ∧ ∫ z, heatOne y z = 1 := by
  have he : heatOne y = fun z => heatWave 1 1 1 (z - y) := by
    funext z
    unfold heatOne heatWave
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp only [mul_one, one_div]
  rw [he]
  exact ⟨(heatWave_integrable one_pos one_pos).comp_sub_right y,
    (integral_sub_right_eq_self (fun z => heatWave 1 1 1 z) y).trans
      (heatWave_mass one_pos one_pos)⟩

/-- At the last time the weight is a heat kernel. -/
lemma bwTerminal {y₀ x e : ℝ} {Z : ℝ → ℝ} (he : 0 ≤ e)
    (hi : Integrable (fun y => heatOne y₀ y * Z y) volume)
    (h : ∀ y, |Z y - x| ≤ e * (1 + |y - y₀|)) :
    |x - ∫ y, heatOne y₀ y * Z y| ≤ 4 * e := by
  obtain ⟨hi₀, hm₀⟩ := bwHeatMass y₀
  obtain ⟨hi₁, hm₁⟩ := bwHeatMass (y₀ + 1)
  obtain ⟨hi₂, hm₂⟩ := bwHeatMass (y₀ - 1)
  have hg := ((hi₁.const_mul 2).add (hi₂.const_mul 2)).const_mul e
  have heq : x - (∫ y, heatOne y₀ y * Z y) =
      ∫ y, (heatOne y₀ y * x - heatOne y₀ y * Z y) := by
    rw [integral_sub (hi₀.mul_const _) hi, integral_mul_const, hm₀, one_mul]
  have hmaj : ∀ z, ‖heatOne y₀ z * x - heatOne y₀ z * Z z‖ ≤
      e * (2 * heatOne (y₀ + 1) z + 2 * heatOne (y₀ - 1) z) := by
    intro z
    have hp : 0 < heatOne y₀ z := by unfold heatOne; positivity
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (h z) hp.le).trans ?_
    calc
      _ = e * (heatOne y₀ z * (1 + |z - y₀|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (qsGaussian y₀ z) he
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hmaj)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hi₁.const_mul 2) (hi₂.const_mul 2),
    integral_const_mul, integral_const_mul, hm₁, hm₂]
  exact le_of_eq (by ring)

/-- At the first time a bounded primitive is enough. -/
lemma bwStart {ψ dψ Z f : ℝ → ℝ} {K N e M : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hd : ∀ y, HasDerivAt ψ (dψ y) y) (hdc : Continuous dψ)
    (hpos : ∀ y, 0 < ψ y) (hi : Integrable ψ volume) (hm : ∫ y, ψ y = 1)
    (hZc : Continuous Z) (hZ : ∀ y, |Z y| ≤ M) (hf : Continuous f)
    (hfK : ∀ u v, |∫ y in u..v, f y| ≤ K)
    (hψN : (∫⁻ y, ENNReal.ofReal |dψ y|) ≤ ENNReal.ofReal N)
    (he : ∀ y, |Z y - f y| ≤ e) :
    |∫ y, ψ y * Z y| ≤ K * N + e := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hdi : Integrable dψ volume := by
    refine ⟨hdc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt hψN ENNReal.ofReal_lt_top
  have hbd (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : ∀ y, |g y| ≤ L) :
      Integrable (fun y => ψ y * g y) volume := by
    apply (hi.mul_const L).mono' (hψc.mul hg).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    change ‖ψ y * g y‖ ≤ ψ y * L
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos y)]
    exact mul_le_mul_of_nonneg_left (hL y) (hpos y).le
  let V := fun y => ∫ x in (0 : ℝ)..y, f x
  have hV (y : ℝ) : HasDerivAt V (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun y => (hV y).continuousAt
  have hfb (y : ℝ) : |f y| ≤ M + e := by
    have h := qsAbsSub (hZ y) (he y)
    rwa [show Z y - (Z y - f y) = f y by ring] at h
  have h₁ := hbd f hf _ hfb
  have h₂ := hbd V hVc K (fun y => hfK 0 y)
  have h₃ : Integrable (fun y => dψ y * V y) volume := by
    apply (hdi.norm.mul_const K).mono' (hdc.mul hVc).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    change ‖dψ y * V y‖ ≤ ‖dψ y‖ * K
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hfK 0 y) (norm_nonneg _)
  have hibp : (∫ y, ψ y * f y) = -∫ y, dψ y * V y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := ψ) (v := V) (u' := dψ) (v' := f)
      (fun y _ => hd y) (fun y _ => hV y) h₁ h₃ h₂
  have hdN : (∫ y, ‖dψ y‖) ≤ N := by
    apply (ENNReal.ofReal_le_ofReal_iff hN).mp
    exact (qsIntegral (Eventually.of_forall fun y => norm_nonneg _)).trans hψN
  have hA : |∫ y, ψ y * f y| ≤ K * N := by
    rw [hibp, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hdi.norm.mul_const K)
      (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hfK 0 y) (norm_nonneg _)
    · rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left hdN hK
  have h₄ := hbd (fun y => Z y - f y) (hZc.sub hf) e he
  have hB : |∫ y, ψ y * (Z y - f y)| ≤ e := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.mul_const e)
      (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos y)]
      exact mul_le_mul_of_nonneg_left (he y) (hpos y).le
    · rw [integral_mul_const, hm, one_mul]
  have hsum : (∫ y, ψ y * Z y) = (∫ y, ψ y * f y) + ∫ y, ψ y * (Z y - f y) := by
    rw [← integral_add h₁ h₄]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hsum]
  exact qsAbsAdd hA hB

/-- The value at the last time from the primitive at the first time and the sources. -/
lemma bwCore {D bs a b y₀ B K N e₁ e₂ x : ℝ} {β ψ Z R Φ Φ' : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hψ : BackDensity D bs a b y₀ β ψ)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ (univ : Set ℝ)))
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (Icc a b ×ˢ (univ : Set ℝ)))
    (hR : qsCont a b R) (hΦ : qsCont a b Φ) (hΦ' : qsCont a b Φ')
    (hd : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (Φ s) (Φ' s y) y)
    (hb : ∃ M, ∀ s ∈ Icc a b, ∀ y, |β s y| ≤ M ∧ |Z s y| ≤ M ∧ |dy Z s y| ≤ M ∧ |Φ s y| ≤ M)
    (heq : ∀ s ∈ Ioo a b, ∀ y,
      dt Z s y + (bs + β s y) * dy Z s y - D * dy (dy Z) s y = R s y + Φ' s y)
    (h : qsPaid a b (fun s y => ψ s y * |R s y| + |dy ψ s y| * |Φ s y|) B)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hf : Continuous f)
    (hfK : ∀ u v, |∫ y in u..v, f y| ≤ K)
    (hψN : (∫⁻ y, ENNReal.ofReal |dy ψ a y|) ≤ ENNReal.ofReal N)
    (he₁ : ∀ y, |Z a y - f y| ≤ e₁) (he : 0 ≤ e₂)
    (he₂ : ∀ y, |Z b y - x| ≤ e₂ * (1 + |y - y₀|)) :
    |x| ≤ 4 * e₂ + B + (K * N + e₁) := by
  obtain ⟨_, hib, hmain⟩ := bwDual hab hψ hβ hZ hR hΦ hΦ' hd hb heq h
  obtain ⟨M, hM⟩ := hb
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have h₁ := bwStart hK hN (fun y => qsClosedDy hab hψ.smooth ha' y)
    (qsSlice (qsDySmooth hab hψ.smooth).continuousOn ha') (hψ.pos a ha')
    (hψ.mass a ha').1 (hψ.mass a ha').2 (qsSlice hZ.continuousOn ha')
    (fun y => (hM a ha' y).2.1) hf hfK hψN he₁
  rw [hψ.final] at hib hmain
  have h₂ := bwTerminal he hib he₂
  have h₃ := qsAbsAdd (qsAbsAdd h₂ hmain) h₁
  ring_nf at h₃ ⊢
  exact h₃

end

end BecomesWavesAux

end DiffusionWaves
