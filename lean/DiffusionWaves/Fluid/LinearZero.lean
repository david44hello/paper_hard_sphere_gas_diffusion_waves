-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

private noncomputable def lzL₁ (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (f s y)

private noncomputable def lzL₂ (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (f s y ^ 2)

private noncomputable def lzWeight (s : ℝ) : ℝ :=
  s ^ (-(3 / 2) : ℝ)

private noncomputable def lzCost (B ε : ℝ) (J ζ₁ ζ₂ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + B ^ 2) / ε + B) * lzL₂ J s +
    (ENNReal.ofReal B * lzL₁ ζ₁ s +
      (ENNReal.ofReal (B + 1) * (lzL₂ ζ₂ s) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (B + 1 + 2 * ε) * ENNReal.ofReal (lzWeight s)))

private lemma lz_section_meas {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (s : ℝ) : Measurable (f s) := by
  exact hf.comp (show Measurable (fun y : ℝ => (s, y)) by fun_prop)

private lemma lzL₁_meas {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (lzL₁ f) := by
  have h : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Function.uncurry f p)) :=
    hf.ennreal_ofReal
  exact h.lintegral_prod_right

private lemma lzL₂_meas {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (lzL₂ f) := by
  have h : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Function.uncurry f p ^ 2)) :=
    (hf.pow_const (2 : ℕ)).ennreal_ofReal
  exact h.lintegral_prod_right

private lemma lz_J_parts {P : FluidPar} {C T : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F J) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    0 ≤ J s y ∧ 0 ≤ F.absDU 1 s y ∧ F.absDU 1 s y ≤ J s y ∧
      0 ≤ F.J s y ∧ F.J s y ≤ J s y := by
  have h₁ : 0 ≤ F.absDU 1 s y := by
    unfold Flow.absDU
    positivity
  have h₂ : 0 ≤ F.absDU 2 s y := by
    unfold Flow.absDU
    positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by
    unfold Flow.absDR
    positivity
  have h := hF.J_le s hs y
  unfold Flow.J
  exact ⟨by linarith, h₁, by linarith, by linarith, by linarith⟩

private lemma lz_J_finite {P : FluidPar} {C T : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F J) :
    (∫⁻ s in Ici T, lzL₂ J s) < ⊤ := by
  refine lt_of_le_of_lt (le_trans ?_ hF.J_total) ENNReal.ofReal_lt_top
  apply lintegral_mono
  intro s
  unfold lzL₂
  apply lintegral_mono
  intro y
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

private lemma lz_weight_eq {s : ℝ} (hs : 0 < s) :
    lzWeight s = 1 / (Real.sqrt s * s) := by
  unfold lzWeight
  rw [Real.rpow_neg hs.le, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private lemma lz_weight_finite {T : ℝ} (hT : 1 ≤ T) :
    (∫⁻ s in Ici T, ENNReal.ofReal (lzWeight s)) < ⊤ := by
  have hi : IntegrableOn (fun s : ℝ => s ^ (-(3 / 2) : ℝ)) (Ioi (1 / 2 : ℝ)) := by
    apply integrableOn_Ioi_rpow_of_lt <;> norm_num
  have hi' : IntegrableOn lzWeight (Ici T) :=
    hi.mono_set (by
      intro s hs
      have hs' : T ≤ s := hs
      exact show (1 / 2 : ℝ) < s by linarith)
  have hn : 0 ≤ᵐ[volume.restrict (Ici T)] lzWeight := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs' : T ≤ s := hs
    have hs₀ : 0 < s := by linarith
    change 0 ≤ lzWeight s
    rw [lz_weight_eq hs₀]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn]
  exact ENNReal.ofReal_lt_top

private lemma lz_cost_finite {P : FluidPar} {C T : ℝ} {F : Flow}
    {J ζ₁ ζ₂ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hm₁ : Measurable (Function.uncurry ζ₁)) (hm₂ : Measurable (Function.uncurry ζ₂))
    (h₁ : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ s y)) < ⊤)
    (h₂ : (∫⁻ s in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ)) < ⊤)
    (B ε : ℝ) :
    Measurable (lzCost B ε J ζ₁ ζ₂) ∧ (∫⁻ s in Ici T, lzCost B ε J ζ₁ ζ₂ s) < ⊤ := by
  have hJ := lzL₂_meas hF.meas_J
  have hz₁ := lzL₁_meas hm₁
  have hz₂ : Measurable (fun s => (lzL₂ ζ₂ s) ^ (1 / 2 : ℝ)) :=
    (lzL₂_meas hm₂).pow_const _
  have hw : Measurable (fun s => ENNReal.ofReal (lzWeight s)) := by
    unfold lzWeight
    fun_prop
  have ha : Measurable (fun s => ENNReal.ofReal ((1 + B ^ 2) / ε + B) * lzL₂ J s) :=
    measurable_const.mul hJ
  have hb : Measurable (fun s => ENNReal.ofReal B * lzL₁ ζ₁ s) :=
    measurable_const.mul hz₁
  have hc : Measurable (fun s => ENNReal.ofReal (B + 1) * (lzL₂ ζ₂ s) ^ (1 / 2 : ℝ)) :=
    measurable_const.mul hz₂
  have hd : Measurable (fun s => ENNReal.ofReal (B + 1 + 2 * ε) *
      ENNReal.ofReal (lzWeight s)) := measurable_const.mul hw
  constructor
  · exact ha.add (hb.add (hc.add hd))
  · unfold lzCost
    rw [lintegral_add_left ha, lintegral_add_left hb, lintegral_add_left hc,
      lintegral_const_mul _ hJ, lintegral_const_mul _ hz₁,
      lintegral_const_mul _ hz₂, lintegral_const_mul _ hw]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lz_J_finite hF),
       ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁,
         ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lz_weight_finite hF.one_le)⟩⟩⟩

private lemma lz_tail {H : ℝ → ℝ≥0∞} {T δ : ℝ}
    (hm : Measurable H) (hi : (∫⁻ s in Ici T, H s) < ⊤) (hδ : 0 < δ) :
    ∃ T₁ ≥ T, ∀ a ≥ T₁, ∀ b : ℝ, (∫⁻ s in Icc a b, H s) ≤ ENNReal.ofReal δ := by
  let μ := volume.restrict (Ici T)
  let G : ℕ → ℝ → ℝ≥0∞ := fun n => (Ici (n : ℝ)).indicator H
  have ht : Tendsto (fun n => ∫⁻ s, G n s ∂μ) atTop
      (𝓝 (∫⁻ _s : ℝ, (0 : ℝ≥0∞) ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence H
    · intro n
      exact hm.indicator measurableSet_Ici
    · intro n
      filter_upwards with s
      by_cases hs : s ∈ Ici (n : ℝ)
      · exact le_of_eq (Set.indicator_of_mem hs H)
      · change (Ici (n : ℝ)).indicator H s ≤ H s
        rw [Set.indicator_of_notMem hs]
        exact bot_le
    · exact hi.ne
    · filter_upwards with s
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop s)] with n hn
      have hn' : s ∉ Ici (n : ℝ) := not_le.mpr hn
      exact (Set.indicator_of_notMem hn' H).symm
  simp only [lintegral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  change (∫⁻ s, (Ici (n : ℝ)).indicator H s ∂volume.restrict (Ici T)) <
    ENNReal.ofReal δ at hn
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici] at hn
  refine ⟨max T (n : ℝ), le_max_left _ _, ?_⟩
  intro a ha b
  refine le_trans (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl) hn.le
  intro s hs
  exact ⟨(le_max_right _ _).trans (ha.trans hs.1),
    (le_max_left _ _).trans (ha.trans hs.1)⟩

private lemma lz_slice_smooth {D b a t y₀ : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ) {s : ℝ} (hs : s ∈ Icc a t) :
    ContDiff ℝ (⊤ : ℕ∞) (ψ s) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      ((Function.uncurry ψ) ∘ (fun y : ℝ => (s, y))) univ := by
    apply hψ.smooth.comp
    · fun_prop
    · intro y _
      exact ⟨hs, mem_univ _⟩
  exact contDiffOn_univ.mp hc

private lemma lz_time_smooth {D b a t y₀ : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ) (y : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s => ψ s y) (Icc a t) := by
  change ContDiffOn ℝ (⊤ : ℕ∞)
    ((Function.uncurry ψ) ∘ (fun s : ℝ => (s, y))) (Icc a t)
  apply hψ.smooth.comp
  · fun_prop
  · intro s hs
    exact ⟨hs, mem_univ _⟩

open Real in
private lemma lz_exp_integrable :
    Integrable (fun y : ℝ => Real.exp (-|y|)) volume := by
  have hl : IntegrableOn Real.exp (Iic (0 : ℝ)) := by
    first
    | exact integrableOn_exp_Iic 0
    | exact exp_integrableOn_Iic 0
    | simpa using integrableOn_exp_mul_Iic (show (0 : ℝ) < 1 by norm_num) 0
  have hr : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi 0) := by
    first
    | exact integrableOn_exp_neg_Ioi 0
    | exact exp_neg_integrableOn_Ioi 0
    | simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
  have hl' : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Iic 0) := by
    refine Integrable.congr hl ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    simp [abs_of_nonpos (show y ≤ 0 from hy)]
  have hr' : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Ioi 0) := by
    refine Integrable.congr hr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp [abs_of_pos (show 0 < y from hy)]
  have hu : Iic (0 : ℝ) ∪ Ioi 0 = univ := by
    ext y
    simp [le_or_gt]
  simpa only [hu, integrableOn_univ] using hl'.union hr'

private lemma lz_product_bound {K x u v : ℝ}
    (hu : |u| ≤ K * Real.exp (-|x|)) (hv : |v| ≤ K * Real.exp (-|x|)) :
    ‖u * v‖ ≤ K ^ 2 * Real.exp (-|x|) := by
  have he : Real.exp (-|x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (K * Real.exp (-|x|)) * (K * Real.exp (-|x|)) :=
      mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
    _ = K ^ 2 * Real.exp (-|x|) * Real.exp (-|x|) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) he

private lemma lz_domination {D b a t y₀ : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ) :
    ∃ G : ℝ → ℝ, Integrable G volume ∧ ∀ s ∈ Icc a t, ∀ y,
      ‖ψ s y ^ 2‖ ≤ G y ∧ ‖dy ψ s y ^ 2‖ ≤ G y ∧
      ‖ψ s y * dy ψ s y‖ ≤ G y ∧
      ‖ψ s y * dy (dy ψ) s y‖ ≤ G y := by
  obtain ⟨K, hK⟩ := hψ.decay
  refine ⟨fun y => K ^ 2 * Real.exp (-|y|), lz_exp_integrable.const_mul _, ?_⟩
  intro s hs y
  have h := hK s hs y
  change ψ s y + |dy ψ s y| + |dy (dy ψ) s y| ≤ K * Real.exp (-|y|) at h
  have hp := hψ.pos s hs y
  have h₁ : |ψ s y| ≤ K * Real.exp (-|y|) := by
    rw [abs_of_pos hp]
    linarith [abs_nonneg (dy ψ s y), abs_nonneg (dy (dy ψ) s y)]
  have h₂ : |dy ψ s y| ≤ K * Real.exp (-|y|) := by
    linarith [abs_nonneg (dy (dy ψ) s y)]
  have h₃ : |dy (dy ψ) s y| ≤ K * Real.exp (-|y|) := by
    linarith [abs_nonneg (dy ψ s y)]
  exact ⟨by simpa only [pow_two] using lz_product_bound h₁ h₁,
    by simpa only [pow_two] using lz_product_bound h₂ h₂,
    lz_product_bound h₁ h₂, lz_product_bound h₁ h₃⟩

private noncomputable def lzFlux (D b : ℝ) (ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  (-2 * b) * (ψ s y * dy ψ s y) +
    (-2 * D) * (ψ s y * dy (dy ψ) s y)

private lemma lz_flux_deriv {D b a t y₀ : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ)
    {s : ℝ} (hs : s ∈ Ioo a t) (y : ℝ) :
    HasDerivAt (fun r => ψ r y ^ 2) (lzFlux D b ψ s y) s := by
  have hs' : s ∈ Icc a t := ⟨hs.1.le, hs.2.le⟩
  have ht : DifferentiableAt ℝ (fun r => ψ r y) s :=
    ((lz_time_smooth hψ y).differentiableOn (by simp) s hs').differentiableAt
      (Icc_mem_nhds hs.1 hs.2)
  have hy := (lz_slice_smooth hψ hs').differentiable (by simp) y
  have hm : HasDerivAt (fun x => b * ψ s x) (b * dy ψ s y) y :=
    hy.hasDerivAt.const_mul b
  have he := hψ.eq s hs y
  change dt ψ s y + deriv (fun x => (b + 0) * ψ s x) y +
    D * dy (dy ψ) s y = 0 at he
  rw [add_zero, hm.deriv] at he
  have hf : lzFlux D b ψ s y =
      dt ψ s y * ψ s y + ψ s y * dt ψ s y := by
    unfold lzFlux
    linear_combination -2 * ψ s y * he
  rw [hf]
  have ht' : HasDerivAt (fun r => ψ r y) (dt ψ s y) s := ht.hasDerivAt
  simpa only [pow_two] using! ht'.mul ht'

private lemma lz_ibp {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h₁ : Integrable (fun y => u y * deriv v y) volume)
    (h₂ : Integrable (fun y => deriv u y * v y) volume)
    (h₃ : Integrable (fun y => u y * v y) volume) :
    (∫ y, u y * deriv v y) = -(∫ y, deriv u y * v y) := by
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (v := v) (u' := deriv u) (v' := deriv v)
    (fun y _ => (hu y).hasDerivAt)
    (fun y _ => (hv y).hasDerivAt) h₁ h₂ h₃

private lemma lz_flux_integral {D b s : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (ψ s)) (hv : Differentiable ℝ (dy ψ s))
    (hi₀ : Integrable (fun y => ψ s y ^ 2) volume)
    (hi₁ : Integrable (fun y => dy ψ s y ^ 2) volume)
    (hi₂ : Integrable (fun y => ψ s y * dy ψ s y) volume)
    (hi₃ : Integrable (fun y => ψ s y * dy (dy ψ) s y) volume) :
    (∫ y, lzFlux D b ψ s y) = sq (dy ψ) s * (2 * D) := by
  have hi₂' : Integrable (fun y => dy ψ s y * ψ s y) volume := by
    simpa only [mul_comm] using hi₂
  have hi₀' : Integrable (fun y => ψ s y * ψ s y) volume := by
    simpa only [pow_two] using hi₀
  have hi₁' : Integrable (fun y => dy ψ s y * dy ψ s y) volume := by
    simpa only [pow_two] using hi₁
  have h₁ := lz_ibp hu hu hi₂ hi₂' hi₀'
  change (∫ y, ψ s y * dy ψ s y) = -(∫ y, dy ψ s y * ψ s y) at h₁
  have hcomm : (∫ y, dy ψ s y * ψ s y) = ∫ y, ψ s y * dy ψ s y := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _
  rw [hcomm] at h₁
  have hzero : (∫ y, ψ s y * dy ψ s y) = 0 := by linarith
  have h₂ := lz_ibp hu hv hi₃ hi₁' hi₂
  change (∫ y, ψ s y * dy (dy ψ) s y) =
    -(∫ y, dy ψ s y * dy ψ s y) at h₂
  unfold lzFlux sq
  rw [integral_add (hi₂.const_mul _) (hi₃.const_mul _),
    integral_const_mul, integral_const_mul, hzero, h₂]
  simp only [pow_two]
  ring

private lemma lz_energy_ftc {a t D K : ℝ} {u v : ℝ → ℝ}
    (hD : 0 < D) (hat : a < t) (hu : ContinuousOn u (Icc a t))
    (hd : ∀ s ∈ Ioo a t, HasDerivAt u (v s * (2 * D)) s)
    (hv : ∀ s ∈ Icc a t, 0 ≤ v s ∧ v s ≤ K) :
    IntegrableOn v (Icc a t) ∧
      (∫ s in Icc a t, v s) * (2 * D) = u t - u a := by
  have hne : 2 * D ≠ 0 := by positivity
  have hm : Measurable (fun s => deriv u s / (2 * D)) :=
    (measurable_deriv u).div_const _
  have hi₀ : Integrable (fun _ : ℝ => K) (volume.restrict (Ioo a t)) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi : IntegrableOn v (Ioo a t) := by
    refine hi₀.mono' ?_ ?_
    · refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      change deriv u s / (2 * D) = v s
      rw [(hd s hs).deriv, mul_div_cancel_right₀ _ hne]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      obtain ⟨hp, hb⟩ := hv s ⟨hs.1.le, hs.2.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact hb
  have hit : IntegrableOn v (Icc a t) := by
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hi
  have hint : IntervalIntegrable (fun s => v s * (2 * D)) volume a t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mpr
    exact (hit.mono_set Ioc_subset_Icc_self).mul_const (2 * D)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le hu hd hint
  rw [intervalIntegral.integral_of_le hat.le, integral_mul_const] at he
  refine ⟨hit, ?_⟩
  rw [integral_Icc_eq_integral_Ioc]
  exact he

-- The energy identity for the constant-coefficient backward equation.

private lemma lz_energy_identity {D b a t y₀ : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hat : a < t)
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ) :
    (∀ s ∈ Icc a t, Integrable (fun y => dy ψ s y ^ 2) volume) ∧
    IntegrableOn (sq (dy ψ)) (Icc a t) ∧
    (∫ s in Icc a t, sq (dy ψ) s) * (2 * D) = sq ψ t - sq ψ a := by
  obtain ⟨G, hG, hg⟩ := lz_domination hψ
  have hc₀ : ∀ s ∈ Icc a t, Continuous (ψ s) :=
    fun s hs => (lz_slice_smooth hψ hs).continuous
  have hc₁ : ∀ s ∈ Icc a t, ContDiff ℝ 1 (dy ψ s) := by
    intro s hs
    change ContDiff ℝ 1 (deriv (ψ s))
    have h₂ : ContDiff ℝ (1 + 1) (ψ s) :=
      (lz_slice_smooth hψ hs).of_le
        (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + 1 ≤ ⊤ from le_top))
    have h := contDiff_succ_iff_deriv.mp h₂
    first
    | exact h.2.2
    | exact h.2
  have hc₂ : ∀ s ∈ Icc a t, Continuous (dy (dy ψ) s) :=
    fun s hs => (hc₁ s hs).continuous_deriv (by simp)
  have hi₀ : ∀ s ∈ Icc a t, Integrable (fun y => ψ s y ^ 2) volume := by
    intro s hs
    exact hG.mono' ((hc₀ s hs).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => (hg s hs y).1)
  have hi₁ : ∀ s ∈ Icc a t, Integrable (fun y => dy ψ s y ^ 2) volume := by
    intro s hs
    exact hG.mono' ((hc₁ s hs).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => (hg s hs y).2.1)
  have hi₂ : ∀ s ∈ Icc a t, Integrable (fun y => ψ s y * dy ψ s y) volume := by
    intro s hs
    exact hG.mono' ((hc₀ s hs).mul (hc₁ s hs).continuous).aestronglyMeasurable
      (Eventually.of_forall fun y => (hg s hs y).2.2.1)
  have hi₃ : ∀ s ∈ Icc a t, Integrable (fun y => ψ s y * dy (dy ψ) s y) volume := by
    intro s hs
    exact hG.mono' ((hc₀ s hs).mul (hc₂ s hs)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hg s hs y).2.2.2)
  have hu : ContinuousOn (sq ψ) (Icc a t) := by
    intro s hs
    change Tendsto (fun r => ∫ y, ψ r y ^ 2) (𝓝[Icc a t] s)
      (𝓝 (∫ y, ψ s y ^ 2))
    apply tendsto_integral_filter_of_dominated_convergence G
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hi₀ r hr).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Eventually.of_forall fun y => (hg r hr y).1
    · exact hG
    · filter_upwards with y
      exact ((lz_time_smooth hψ y).continuousOn s hs).pow 2
  have hb : ∀ s ∈ Icc a t, 0 ≤ sq (dy ψ) s ∧ sq (dy ψ) s ≤ ∫ y, G y := by
    intro s hs
    constructor
    · exact integral_nonneg fun _ => sq_nonneg _
    · refine integral_mono (hi₁ s hs) hG ?_
      intro y
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact (hg s hs y).2.1)
  have hd : ∀ s ∈ Ioo a t, HasDerivAt (sq ψ) (sq (dy ψ) s * (2 * D)) s := by
    intro s hs
    have hs' : s ∈ Icc a t := ⟨hs.1.le, hs.2.le⟩
    have hneigh : Ioo a t ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hm : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (fun y => ψ r y ^ 2) volume := by
      filter_upwards [hneigh] with r hr
      exact (hi₀ r ⟨hr.1.le, hr.2.le⟩).aestronglyMeasurable
    have hfi : Integrable (lzFlux D b ψ s) volume :=
      ((hi₂ s hs').const_mul (-2 * b)).add ((hi₃ s hs').const_mul (-2 * D))
    let H := fun y => (|-2 * b| + |-2 * D|) * G y
    have hH : Integrable H volume := hG.const_mul _
    have hbound : ∀ᵐ y ∂volume, ∀ r ∈ Ioo a t, ‖lzFlux D b ψ r y‖ ≤ H y := by
      filter_upwards with y
      intro r hr
      have h := hg r ⟨hr.1.le, hr.2.le⟩ y
      unfold lzFlux H
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (-2 * b) _, norm_mul (-2 * D) _,
        Real.norm_eq_abs (-2 * b), Real.norm_eq_abs (-2 * D), add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left h.2.2.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h.2.2.2 (abs_nonneg _))
    have hdiff : ∀ᵐ y ∂volume, ∀ r ∈ Ioo a t,
        HasDerivAt (fun x => ψ x y ^ 2) (lzFlux D b ψ r y) r := by
      filter_upwards with y
      intro r hr
      exact lz_flux_deriv hψ hr y
    have hder : HasDerivAt (sq ψ) (∫ y, lzFlux D b ψ s y) s :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun r y => ψ r y ^ 2) (F' := lzFlux D b ψ)
        hneigh hm (hi₀ s hs') hfi.aestronglyMeasurable hbound hH hdiff).2
    have he := lz_flux_integral (D := D) (b := b) (ψ := ψ) (s := s)
      ((lz_slice_smooth hψ hs').differentiable (by simp))
      ((hc₁ s hs').differentiable (by simp))
      (hi₀ s hs') (hi₁ s hs') (hi₂ s hs') (hi₃ s hs')
    rw [he] at hder
    exact hder
  exact ⟨hi₁, lz_energy_ftc hD hat hu hd hb⟩

private lemma lz_energy_bound {D b a t y₀ B : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hat : a < t)
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ)
    (hB : ∀ s ∈ Icc a t, ∀ y, ψ s y ≤ B) :
    (∀ s ∈ Icc a t, Integrable (fun y => dy ψ s y ^ 2) volume) ∧
    (∫⁻ s in Icc a t, lzL₂ (dy ψ) s) ≤ ENNReal.ofReal (B / (2 * D)) := by
  obtain ⟨hi, hit, he⟩ := lz_energy_identity hD hat hψ
  refine ⟨hi, ?_⟩
  have ht : t ∈ Icc a t := ⟨hat.le, le_rfl⟩
  have hm := hψ.mass t ht
  have hc := (lz_slice_smooth hψ ht).continuous
  have hp : ∀ y, ψ t y ^ 2 ≤ B * ψ t y := by
    intro y
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hB t ht y) (hψ.pos t ht y).le
  have hi₂ : Integrable (fun y => ψ t y ^ 2) volume := by
    refine (hm.1.const_mul B).mono' ?_ ?_
    · exact (hc.pow 2).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hp y
  have hfinal : sq ψ t ≤ B := by
    unfold sq
    calc
      _ ≤ ∫ y, B * ψ t y :=
        integral_mono hi₂ (hm.1.const_mul B) hp
      _ = B := by rw [integral_const_mul, hm.2, mul_one]
  have hstart : 0 ≤ sq ψ a := by
    unfold sq
    exact integral_nonneg fun _ => sq_nonneg _
  have hreal : (∫ s in Icc a t, sq (dy ψ) s) ≤ B / (2 * D) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * D)).mpr
    rw [he]
    linarith
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc a t)] sq (dy ψ) := by
    filter_upwards with s
    exact integral_nonneg fun _ => sq_nonneg _
  calc
    _ = ∫⁻ s in Icc a t, ENNReal.ofReal (sq (dy ψ) s) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      unfold lzL₂ sq
      exact (ofReal_integral_eq_lintegral_ofReal (hi s hs)
        (Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ s in Icc a t, sq (dy ψ) s) :=
      (ofReal_integral_eq_lintegral_ofReal hit hnonneg).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

private lemma lz_young {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    x * y ≤ x ^ 2 / r + r * y ^ 2 := by
  field_simp
  nlinarith [sq_nonneg (x - r * y), sq_nonneg x, sq_nonneg (r * y)]

-- Average the fundamental theorem of calculus over an interval of length √s.

private lemma lz_spatial {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ y, 0 ≤ f y)
    (hfi : Integrable f volume) (hm : ∫ y, f y = 1)
    (hdi : Integrable (fun y => deriv f y ^ 2) volume) (y : ℝ) :
    f y ≤ 2 / Real.sqrt s + s * (∫ x, deriv f x ^ 2) := by
  let L := Real.sqrt s
  let d := ∫ x, deriv f x ^ 2
  have hL : 0 < L := Real.sqrt_pos.2 hs
  have hLs : L ^ 2 = s := Real.sq_sqrt hs.le
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdif : Differentiable ℝ f := hf.differentiable (by simp)
  have hlow : ∀ z ∈ Ioc y (y + L), f y - 1 / L - s * d ≤ f z := by
    intro z hz
    have hyz : y ≤ z := hz.1.le
    have hft : (∫ x in y..z, deriv f x) = f z - f y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hdif x).hasDerivAt) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hyz] at hft
    have hi₁ : IntegrableOn (deriv f) (Ioc y z) :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi₂ : IntegrableOn (fun _ : ℝ => 1 / s) (Ioc y z) :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi₃ : IntegrableOn (fun x => s * deriv f x ^ 2) (Ioc y z) :=
      (hdi.const_mul s).integrableOn
    have hcmp : (∫ x in Ioc y z, -deriv f x) ≤
        ∫ x in Ioc y z, (1 / s + s * deriv f x ^ 2) := by
      refine integral_mono_ae hi₁.neg (hi₂.add hi₃) ?_
      filter_upwards with x
      simpa using lz_young hs (-1) (deriv f x)
    rw [integral_neg, hft, integral_add hi₂ hi₃, setIntegral_const,
      integral_const_mul] at hcmp
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hyz),
      smul_eq_mul] at hcmp
    have hsub : (∫ x in Ioc y z, deriv f x ^ 2) ≤ d :=
      setIntegral_le_integral hdi (Eventually.of_forall fun _ => sq_nonneg _)
    have hlen : (z - y) * (1 / s) ≤ 1 / L := by
      calc
        _ ≤ L * (1 / s) :=
          mul_le_mul_of_nonneg_right (by linarith [hz.2]) (by positivity)
        _ = 1 / L := by
          field_simp
          nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsub hs.le
    linarith
  have hi₄ : IntegrableOn (fun _ : ℝ => f y - 1 / L - s * d) (Ioc y (y + L)) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have havg : (∫ _x in Ioc y (y + L), f y - 1 / L - s * d) ≤
      ∫ x in Ioc y (y + L), f x := by
    refine integral_mono_ae hi₄ hfi.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hlow x hx
  have hmass : (∫ x in Ioc y (y + L), f x) ≤ 1 := by
    rw [← hm]
    exact setIntegral_le_integral hfi (Eventually.of_forall hp)
  have hprod := havg.trans hmass
  rw [setIntegral_const] at hprod
  simp only [Measure.real, Real.volume_Ioc, add_sub_cancel_left,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul] at hprod
  have hdiv : f y - 1 / L - s * d ≤ 1 / L := by
    apply (le_div_iff₀ hL).mpr
    linarith
  change f y ≤ 2 / L + s * d
  rw [show (2 : ℝ) / L = 1 / L + 1 / L by ring]
  linarith

private lemma lz_algebra {B ε s p u j v z₁ z₂ a d : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hs : 0 < s) (hp : 0 ≤ p) (hpB : p ≤ B)
    (hj : 0 ≤ j) (hu : u ≤ B / Real.sqrt s)
    (hz₁ : 0 ≤ z₁) (ha : 0 < a)
    (hps : p ≤ 2 / Real.sqrt s + s * d) :
    |v| * j + p * u * j + p * j ^ 2 + p * (z₁ + z₂) ≤
      ((1 + B ^ 2) / ε + B) * j ^ 2 +
        (B * z₁ + (B / a * z₂ ^ 2 +
          ((a + ε * (2 * lzWeight s + d)) * p + ε * v ^ 2))) := by
  have hL : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h₁ := lz_young hε j |v|
  rw [sq_abs] at h₁
  have h₂ : p * u * j ≤ (B * j) * (p / Real.sqrt s) := by
    calc
      _ ≤ p * (B / Real.sqrt s) * j := by gcongr
      _ = _ := by ring
  have h₃ := lz_young hε (B * j) (p / Real.sqrt s)
  rw [div_pow, Real.sq_sqrt hs.le] at h₃
  have h₄ : p ^ 2 / s ≤ (2 * lzWeight s + d) * p := by
    calc
      _ ≤ (2 / Real.sqrt s + s * d) * p / s := by
        rw [pow_two]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hps hp) hs.le
      _ = _ := by
        rw [lz_weight_eq hs]
        field_simp
        <;> ring
  have h₅ := mul_le_mul_of_nonneg_left h₄ hε.le
  have h₆ := mul_le_mul_of_nonneg_right hpB (sq_nonneg j)
  have h₇ := mul_le_mul_of_nonneg_right hpB hz₁
  have h₈ : z₂ ≤ z₂ ^ 2 / a + a := by
    simpa using lz_young ha z₂ 1
  have h₉ := mul_le_mul_of_nonneg_left h₈ hp
  have h₁₀ := mul_le_mul_of_nonneg_right hpB
    (show 0 ≤ z₂ ^ 2 / a by positivity)
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₅ h₉ h₁₀ ⊢
  linarith only [h₁, h₂, h₃, h₅, h₆, h₇, h₉, h₁₀]

private lemma lz_remainder {B ε w d : ℝ} {Z : ℝ≥0∞}
    (hB : 0 ≤ B) (hε : 0 < ε) (hw : 0 < w) (hd : 0 ≤ d)
    (hZ : Z ≠ ⊤) :
    let z := Real.sqrt Z.toReal
    let a := z + w
    ENNReal.ofReal (B / a) * Z +
      (ENNReal.ofReal (a + ε * (2 * w + d)) + ENNReal.ofReal ε * ENNReal.ofReal d) ≤
    ENNReal.ofReal (B + 1) * Z ^ (1 / 2 : ℝ) +
      (ENNReal.ofReal (B + 1 + 2 * ε) * ENNReal.ofReal w +
       ENNReal.ofReal (2 * ε) * ENNReal.ofReal d) := by
  let z := Real.sqrt Z.toReal
  let a := z + w
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have ha : 0 < a := add_pos_of_nonneg_of_pos hz hw
  have hroot : ENNReal.ofReal z = Z ^ (1 / 2 : ℝ) := by
    unfold z
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      ENNReal.ofReal_toReal hZ]
  have hsq : Z = ENNReal.ofReal (z ^ 2) := by
    unfold z
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hZ]
  have hza : z ≤ a := le_add_of_nonneg_right hw.le
  have hterm : B / a * z ^ 2 ≤ B * a := by
    calc
      _ ≤ B / a * a ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hza 2) (by positivity)
      _ = _ := by field_simp
  change ENNReal.ofReal (B / a) * Z +
      (ENNReal.ofReal (a + ε * (2 * w + d)) + ENNReal.ofReal ε * ENNReal.ofReal d) ≤ _
  rw [← hroot, hsq]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  dsimp [a] at hterm ⊢
  linarith

private lemma lz_slice_estimate {P : FluidPar} {C T : ℝ} {F : Flow}
    {J ζ₁ ζ₂ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hm₁ : Measurable (Function.uncurry ζ₁)) (hm₂ : Measurable (Function.uncurry ζ₂))
    (hz : ∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y)
    {D b a t y₀ B ε s : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b a t y₀ (fun _ _ => 0) ψ)
    (hB : 1 ≤ B) (hCB : C ≤ B) (hε : 0 < ε)
    (hsT : T ≤ s) (hst : s ∈ Icc a t) (hbound : ∀ y, ψ s y ≤ B)
    (hi : Integrable (fun y => dy ψ s y ^ 2) volume) :
    (∫⁻ y, ENNReal.ofReal (|dy ψ s y| * J s y + ψ s y * F.absU s y * J s y +
      ψ s y * J s y ^ 2 + ψ s y * (ζ₁ s y + ζ₂ s y))) ≤
    lzCost B ε J ζ₁ ζ₂ s + ENNReal.ofReal (2 * ε) * lzL₂ (dy ψ) s := by
  have hB₀ : 0 ≤ B := by linarith
  have hs₀ : 0 < s := by linarith [hF.one_le]
  have hw : 0 < lzWeight s := by
    rw [lz_weight_eq hs₀]
    positivity
  by_cases hZ : lzL₂ ζ₂ s = ⊤
  · have hp : ENNReal.ofReal (B + 1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp [lzCost, hZ, ENNReal.top_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), hp]
  let d := sq (dy ψ) s
  let z := Real.sqrt (lzL₂ ζ₂ s).toReal
  let r := z + lzWeight s
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hr : 0 < r := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hw
  have hc := lz_slice_smooth hψ hst
  have hm := hψ.mass s hst
  have hp : ∀ y, 0 ≤ ψ s y := fun y => (hψ.pos s hst y).le
  have hD : lzL₂ (dy ψ) s = ENNReal.ofReal d := by
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hmass : (∫⁻ y, ENNReal.ofReal (ψ s y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hm.1 (Eventually.of_forall hp),
      hm.2, ENNReal.ofReal_one]
  have hJm : Measurable (fun y => ENNReal.ofReal (J s y ^ 2)) :=
    ((lz_section_meas hF.meas_J s).pow_const (2 : ℕ)).ennreal_ofReal
  have h₁m : Measurable (fun y => ENNReal.ofReal (ζ₁ s y)) :=
    (lz_section_meas hm₁ s).ennreal_ofReal
  have h₂m : Measurable (fun y => ENNReal.ofReal (ζ₂ s y ^ 2)) :=
    ((lz_section_meas hm₂ s).pow_const (2 : ℕ)).ennreal_ofReal
  have hpm : Measurable (fun y => ENNReal.ofReal (ψ s y)) :=
    hc.continuous.measurable.ennreal_ofReal
  let A := (1 + B ^ 2) / ε + B
  let R := r + ε * (2 * lzWeight s + d)
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hR : 0 ≤ R := by
    unfold R
    positivity
  have hpoint : ∀ y,
      ENNReal.ofReal (|dy ψ s y| * J s y + ψ s y * F.absU s y * J s y +
        ψ s y * J s y ^ 2 + ψ s y * (ζ₁ s y + ζ₂ s y)) ≤
      ENNReal.ofReal A * ENNReal.ofReal (J s y ^ 2) +
        (ENNReal.ofReal B * ENNReal.ofReal (ζ₁ s y) +
          (ENNReal.ofReal (B / r) * ENNReal.ofReal (ζ₂ s y ^ 2) +
            (ENNReal.ofReal R * ENNReal.ofReal (ψ s y) +
             ENNReal.ofReal ε * ENNReal.ofReal (dy ψ s y ^ 2)))) := by
    intro y
    have hj := (lz_J_parts hF hsT y).1
    have hu : F.absU s y ≤ B / Real.sqrt s := by
      calc
        _ ≤ F.absU s y + J s y := le_add_of_nonneg_right hj
        _ ≤ C * s ^ (-(1 / 2) : ℝ) := hs s hsT y
        _ ≤ B * s ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hs₀.le _)
        _ = _ := by rw [Real.rpow_neg hs₀.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hps : ψ s y ≤ 2 / Real.sqrt s + s * d :=
      lz_spatial hs₀ hc hp hm.1 hm.2 hi y
    have hz₁ := (hz s hsT y).1
    have hreal :
        |dy ψ s y| * J s y + ψ s y * F.absU s y * J s y + ψ s y * J s y ^ 2 +
          ψ s y * (ζ₁ s y + ζ₂ s y) ≤
        A * J s y ^ 2 + (B * ζ₁ s y + (B / r * ζ₂ s y ^ 2 +
          (R * ψ s y + ε * dy ψ s y ^ 2))) :=
      lz_algebra hB₀ hε hs₀ (hp y) (hbound y) hj hu hz₁ hr hps
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    have hpy := hp y
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, le_refl]
  refine (lintegral_mono hpoint).trans ?_
  have hmA : Measurable (fun y => ENNReal.ofReal A * ENNReal.ofReal (J s y ^ 2)) :=
    measurable_const.mul hJm
  have hmB : Measurable (fun y => ENNReal.ofReal B * ENNReal.ofReal (ζ₁ s y)) :=
    measurable_const.mul h₁m
  have hmZ : Measurable (fun y => ENNReal.ofReal (B / r) * ENNReal.ofReal (ζ₂ s y ^ 2)) :=
    measurable_const.mul h₂m
  have hmR : Measurable (fun y => ENNReal.ofReal R * ENNReal.ofReal (ψ s y)) :=
    measurable_const.mul hpm
  rw [lintegral_add_left hmA, lintegral_add_left hmB,
    lintegral_add_left hmZ, lintegral_add_left hmR,
    lintegral_const_mul _ hJm, lintegral_const_mul _ h₁m,
    lintegral_const_mul _ h₂m, lintegral_const_mul _ hpm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]
  change ENNReal.ofReal A * lzL₂ J s +
      (ENNReal.ofReal B * lzL₁ ζ₁ s +
        (ENNReal.ofReal (B / r) * lzL₂ ζ₂ s +
          (ENNReal.ofReal R + ENNReal.ofReal ε * lzL₂ (dy ψ) s))) ≤ _
  rw [hD]
  have hrem :
      ENNReal.ofReal (B / r) * lzL₂ ζ₂ s +
        (ENNReal.ofReal R + ENNReal.ofReal ε * ENNReal.ofReal d) ≤
      ENNReal.ofReal (B + 1) * (lzL₂ ζ₂ s) ^ (1 / 2 : ℝ) +
        (ENNReal.ofReal (B + 1 + 2 * ε) * ENNReal.ofReal (lzWeight s) +
          ENNReal.ofReal (2 * ε) * ENNReal.ofReal d) :=
    lz_remainder hB₀ hε hw hd hZ
  refine (add_le_add (le_refl _) (add_le_add (le_refl _) hrem)).trans ?_
  simp only [lzCost, A, add_assoc, le_refl]

private lemma lz_src_estimate {P : FluidPar} {C T : ℝ} {F : Flow}
    {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (ζ₁ ζ₂ : ℝ → ℝ → ℝ) {B ε s : ℝ} (hB : 1 ≤ B) (hCB : C ≤ B)
    (hε : 0 < ε) (hs : T ≤ s) :
    (∫⁻ y, ENNReal.ofReal |F.src s y|) ≤ lzCost B ε J ζ₁ ζ₂ s := by
  let A := (1 + B ^ 2) / ε + B
  have hBA : B ≤ A := le_add_of_nonneg_left (by positivity)
  have hA : 0 ≤ A := by linarith
  have hm : Measurable (fun y => ENNReal.ofReal (J s y ^ 2)) :=
    ((lz_section_meas hF.meas_J s).pow_const (2 : ℕ)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal A * ENNReal.ofReal (J s y ^ 2) := by
      apply lintegral_mono
      intro y
      obtain ⟨hj, h₁, h₂, h₃, h₄⟩ := lz_J_parts hF hs y
      change ENNReal.ofReal |F.src s y| ≤ ENNReal.ofReal A * ENNReal.ofReal (J s y ^ 2)
      rw [← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ C * (F.absDU 1 s y * F.J s y) := hF.src_le s hs y
        _ ≤ A * (F.absDU 1 s y * F.J s y) :=
          mul_le_mul_of_nonneg_right (hCB.trans hBA) (mul_nonneg h₁ h₃)
        _ ≤ A * J s y ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₄ h₃ hj) hA
    _ = ENNReal.ofReal A * lzL₂ J s := lintegral_const_mul _ hm
    _ ≤ _ := le_add_of_nonneg_right (by exact bot_le)

/-- **Lemma 7.4 (ii):** for late times the linear terms are small, for a heat kernel `ψ` that moves with a constant speed. -/
theorem linear_zero {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) {Ds bs : ℝ} (hD : 0 < Ds)
    {ζ₁ ζ₂ : ℝ → ℝ → ℝ} (hm₁ : Measurable (Function.uncurry ζ₁)) (hm₂ : Measurable (Function.uncurry ζ₂)) (hz : ∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y)
    (h₁ : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ s y)) < ⊤) (h₂ : (∫⁻ s in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ)) < ⊤) :
    ∀ η > (0 : ℝ), ∃ T₁ ≥ T, ∀ T' ≥ T₁, ∀ t > T', ∀ (y₀ : ℝ) (ψ : ℝ → ℝ → ℝ), BackDensity Ds bs T' t y₀ (fun _ _ => 0) ψ →
      (∫⁻ s in Icc T' t, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * Jst s y + ψ s y * F.absU s y * Jst s y + ψ s y * Jst s y ^ 2 +
        ψ s y * (ζ₁ s y + ζ₂ s y))) ≤ ENNReal.ofReal η ∧
      (∫⁻ s in Icc T' t, ∫⁻ y, ENNReal.ofReal |F.src s y|) ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨κ, hκ, K, hK, hb⟩ := backDensity_bounds hD
  let B := max K C
  have hB : 1 ≤ B := hK.trans (le_max_left _ _)
  have hCB : C ≤ B := le_max_right _ _
  have hB₀ : 0 < B := by linarith
  let M := B / (2 * Ds)
  have hM : 0 < M := by
    unfold M
    positivity
  let ε := η / (4 * (M + 1))
  have hε : 0 < ε := by
    unfold ε
    positivity
  have hεM : 2 * ε * M ≤ η / 2 := by
    unfold ε
    have hmp : 0 < M + 1 := by positivity
    field_simp
    <;> nlinarith
  obtain ⟨hm, hfin⟩ := lz_cost_finite hF hm₁ hm₂ h₁ h₂ B ε
  obtain ⟨T₁, hT₁, htail⟩ := lz_tail hm hfin (half_pos hη)
  refine ⟨T₁, hT₁, ?_⟩
  intro T' hT' t ht y₀ ψ hψ
  have hTT' : T ≤ T' := hT₁.trans hT'
  have hsmall := htail T' hT' t
  have hbound : ∀ s ∈ Icc T' t, ∀ y, ψ s y ≤ B := by
    have hzero : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry (fun _ _ : ℝ => (0 : ℝ))) (Icc T' t ×ˢ univ) :=
      contDiffOn_const
    have hb₀ := hb bs T' t y₀ 0 (fun _ _ => 0) ψ ht hzero
      (by
        intro s _ y
        simpa using hκ.le)
      hψ (by simp) le_rfl
    intro s hs' y
    exact (hb₀.1 s hs' y).trans (le_max_left _ _)
  obtain ⟨hdi, henergy⟩ := lz_energy_bound hD ht hψ hbound
  have herror : ENNReal.ofReal (2 * ε) *
      (∫⁻ s in Icc T' t, lzL₂ (dy ψ) s) ≤ ENNReal.ofReal (η / 2) := by
    calc
      _ ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal M :=
        mul_le_mul_right henergy _
      _ = ENNReal.ofReal (2 * ε * M) :=
        (ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hεM
  constructor
  · calc
      _ ≤ ∫⁻ s in Icc T' t, (lzCost B ε Jst ζ₁ ζ₂ s +
            ENNReal.ofReal (2 * ε) * lzL₂ (dy ψ) s) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
        exact lz_slice_estimate hF hs hm₁ hm₂ hz hψ hB hCB hε
          (hTT'.trans hs'.1) hs' (hbound s hs') (hdi s hs')
      _ = (∫⁻ s in Icc T' t, lzCost B ε Jst ζ₁ ζ₂ s) +
          ENNReal.ofReal (2 * ε) * (∫⁻ s in Icc T' t, lzL₂ (dy ψ) s) := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add hsmall herror
      _ = _ := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
  · calc
      _ ≤ ∫⁻ s in Icc T' t, lzCost B ε Jst ζ₁ ζ₂ s := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
        exact lz_src_estimate hF ζ₁ ζ₂ hB hCB hε (hTT'.trans hs'.1)
      _ ≤ ENNReal.ofReal (η / 2) := hsmall
      _ ≤ _ := ENNReal.ofReal_le_ofReal (half_le_self hη.le)

end DiffusionWaves
