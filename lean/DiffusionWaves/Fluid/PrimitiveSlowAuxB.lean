-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitiveSlowAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-! The primitive `∫₀ʸ U + V` of a conservation law, tested with a density that runs backward. -/

/-- Continuously differentiable near the times `s ≥ T`. -/
def SlowReg (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (T - 1) ×ˢ univ)

theorem slowreg_open (T : ℝ) : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
  isOpen_Ioi.prod isOpen_univ

theorem slowreg_mem {T s : ℝ} (hs : T ≤ s) (y : ℝ) : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
  ⟨show T - 1 < s by linarith, mem_univ _⟩

theorem slowreg_dy {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SlowReg T f) :
    (∀ s ≥ T, ∀ y, HasDerivAt (f s) (dy f s y) y) ∧
      ContinuousOn (Function.uncurry (dy f)) (Ioi (T - 1) ×ˢ univ) := by
  have key : ∀ p ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ),
      HasDerivAt (f p.1) (fderiv ℝ (Function.uncurry f) p (0, 1)) p.2 := by
    intro p hp
    have h := (hf.contDiffAt ((slowreg_open T).mem_nhds hp)).differentiableAt (by norm_num)
    have hg : HasDerivAt (fun x : ℝ => (p.1, x)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact h.hasFDerivAt.comp_hasDerivAt p.2 hg
  constructor
  · intro s hs y
    have h := key (s, y) (slowreg_mem hs y)
    have he : dy f s y = fderiv ℝ (Function.uncurry f) (s, y) (0, 1) := h.deriv
    rw [he]
    exact h
  · have hd : ContinuousOn (fderiv ℝ (Function.uncurry f)) (Ioi (T - 1) ×ˢ univ) :=
      hf.continuousOn_fderiv_of_isOpen (slowreg_open T) le_rfl
    refine (hd.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
    intro p hp
    exact (key p hp).deriv

theorem slowreg_dt {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SlowReg T f) :
    (∀ s ≥ T, ∀ y, HasDerivAt (fun s => f s y) (dt f s y) s) ∧
      ContinuousOn (Function.uncurry (dt f)) (Ioi (T - 1) ×ˢ univ) := by
  have key : ∀ p ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ),
      HasDerivAt (fun s => f s p.2) (fderiv ℝ (Function.uncurry f) p (1, 0)) p.1 := by
    intro p hp
    have h := (hf.contDiffAt ((slowreg_open T).mem_nhds hp)).differentiableAt (by norm_num)
    have hg : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact h.hasFDerivAt.comp_hasDerivAt p.1 hg
  constructor
  · intro s hs y
    have h := key (s, y) (slowreg_mem hs y)
    have he : dt f s y = fderiv ℝ (Function.uncurry f) (s, y) (1, 0) := h.deriv
    rw [he]
    exact h
  · have hd : ContinuousOn (fderiv ℝ (Function.uncurry f)) (Ioi (T - 1) ×ˢ univ) :=
      hf.continuousOn_fderiv_of_isOpen (slowreg_open T) le_rfl
    refine (hd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    intro p hp
    exact (key p hp).deriv

/-- The extension of a function by its value at the time `T`. -/
theorem slowclamp {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi (T - 1) ×ˢ univ)) :
    Continuous (fun p : ℝ × ℝ => g (max T p.1) p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => (max T p.1, p.2)) := by fun_prop
  exact hg.comp_continuous hc (fun p => slowreg_mem (le_max_left T p.1) p.2)

theorem slowslice {T s : ℝ} (hs : T ≤ s) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi (T - 1) ×ˢ univ)) : Continuous (g s) := by
  have h := (slowclamp hg).comp (continuous_const.prodMk continuous_id : Continuous fun y : ℝ => (s, y))
  simpa [Function.comp_def, max_eq_right hs] using h

theorem slowprim_cont {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi (T - 1) ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun s y => ∫ w in (0 : ℝ)..y, g s w) (Ici T ×ˢ univ) := by
  have h₁ : Continuous (Function.uncurry fun (p : ℝ × ℝ) (w : ℝ) => g (max T p.1) w) :=
    (slowclamp hg).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))
  have h₂ : Continuous fun p : ℝ × ℝ => ∫ w in (0 : ℝ)..p.2, g (max T p.1) w :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h₁ continuous_snd
  refine h₂.continuousOn.congr ?_
  intro p hp
  have : max T p.1 = p.1 := max_eq_right hp.1
  simp only [Function.uncurry, this]

theorem slowprim_dt {T s : ℝ} (hs : T ≤ s) {U : ℝ → ℝ → ℝ} (hU : SlowReg T U) (y : ℝ) :
    HasDerivAt (fun s => ∫ w in (0 : ℝ)..y, U s w) (∫ w in (0 : ℝ)..y, dt U s w) s := by
  have hu : Ioi (T - 1) ∈ 𝓝 s := isOpen_Ioi.mem_nhds (show T - 1 < s by linarith)
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := 0) (b := y) hu
    (hU.mono (prod_mono subset_rfl (subset_univ _)))
  have h' := h.hasDerivAt
  have hd := slowreg_dt hU
  have he : ∀ w, fderiv ℝ (fun x => U x w) s = ContinuousLinearMap.toSpanSingleton ℝ (dt U s w) :=
    fun w => (hd.1 s hs w).hasFDerivAt.fderiv
  have hc : Continuous fun w => fderiv ℝ (fun x => U x w) s := by
    simp only [he]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp (slowslice hs hd.2)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)] at h'
  convert h' using 1
  apply intervalIntegral.integral_congr
  intro w _
  simp [he]

theorem slowexp_integrable : Integrable (fun x : ℝ => (1 + |x|) * Real.exp (-|x|)) volume := by
  have h₀ : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
    have h₁ : Integrable ((Iic (0 : ℝ)).indicator Real.exp) volume :=
      (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
    have h₂ := h₁.comp_neg
    apply (h₁.add h₂).mono' (by fun_prop)
    refine Eventually.of_forall fun x => ?_
    have hn : ∀ x, 0 ≤ (Iic (0 : ℝ)).indicator Real.exp x :=
      fun x => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change _ ≤ (Iic (0 : ℝ)).indicator Real.exp x + (Iic (0 : ℝ)).indicator Real.exp (-x)
    rcases le_total x 0 with hx | hx
    · have he : (Iic (0 : ℝ)).indicator Real.exp x = Real.exp x :=
        indicator_of_mem (mem_Iic.2 hx) _
      rw [abs_of_nonpos hx, neg_neg, he]
      exact le_add_of_nonneg_right (hn _)
    · have he : (Iic (0 : ℝ)).indicator Real.exp (-x) = Real.exp (-x) :=
        indicator_of_mem (mem_Iic.2 (neg_nonpos.2 hx)) _
      rw [abs_of_nonneg hx, he]
      exact le_add_of_nonneg_left (hn _)
  have h₁ := (h₀.comp_mul_left' (R := 1 / 2) (by norm_num)).const_mul 2
  apply h₁.mono' (by fun_prop)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h₂ := Real.add_one_le_exp (1 / 2 * |x|)
  have h₃ : Real.exp (-|x|) = Real.exp (-(1 / 2 * |x|)) * Real.exp (-(1 / 2 * |x|)) := by
    rw [← Real.exp_add]
    ring_nf
  have h₄ : Real.exp (1 / 2 * |x|) * Real.exp (-(1 / 2 * |x|)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h₅ := Real.exp_pos (-(1 / 2 * |x|))
  rw [h₃]
  have h₆ : (1 + |x|) * Real.exp (-(1 / 2 * |x|)) ≤ 2 := by
    calc
      _ ≤ (2 * Real.exp (1 / 2 * |x|)) * Real.exp (-(1 / 2 * |x|)) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) h₅.le
      _ = 2 := by rw [mul_assoc, h₄, mul_one]
  calc
    _ = ((1 + |x|) * Real.exp (-(1 / 2 * |x|))) * Real.exp (-(1 / 2 * |x|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₆ h₅.le

/-- The part of the sources is at most their total mass, since the density has the mass one. -/
theorem slowsource {T t R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) {ψ r q : ℝ → ℝ → ℝ}
    (hpos : ∀ s ∈ Icc T t, ∀ y, 0 ≤ ψ s y)
    (hmass : ∀ s ∈ Icc T t, Integrable (ψ s) volume ∧ ∫ y, ψ s y = 1)
    (cq : ContinuousOn (Function.uncurry q) (Ioi (T - 1) ×ˢ univ))
    (hsrc : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal S)
    (hres : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) ≤ ENNReal.ofReal R) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |ψ s y * (r s y + ∫ w in (0 : ℝ)..y, q s w)|) ≤
      ENNReal.ofReal (R + S) := by
  let m := fun s => ∫⁻ y, ENNReal.ofReal |q (max T s) y|
  have hm : Measurable m := by
    have h := (slowclamp cq).abs.measurable.ennreal_ofReal
    exact h.lintegral_prod_right'
  have hme : ∀ s ∈ Icc T t, m s = ∫⁻ y, ENNReal.ofReal |q s y| := by
    intro s hs
    simp only [m, max_eq_right hs.1]
  have hq : ∀ s ∈ Icc T t, ∀ y, ENNReal.ofReal |∫ w in (0 : ℝ)..y, q s w| ≤ m s := by
    intro s hs y
    rw [hme s hs, ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
    calc
      _ ≤ ∫⁻ w in uIoc 0 y, ‖q s w‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ w, ‖q s w‖ₑ := setLIntegral_le_lintegral _ _
      _ = _ := by
        apply lintegral_congr
        intro w
        beta_reduce
        rw [← ofReal_norm, Real.norm_eq_abs]
  rw [ENNReal.ofReal_add hR hS]
  calc
    _ ≤ ∫⁻ s in Icc T t, ((∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) + m s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h₁ : (∫⁻ y, ENNReal.ofReal (ψ s y) * m s) = m s := by
        rw [lintegral_mul_const'' _ (hmass s hs).1.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal (hmass s hs).1 (ae_of_all _ (hpos s hs)),
          (hmass s hs).2, ENNReal.ofReal_one, one_mul]
      have h₂ : AEMeasurable (fun y => ENNReal.ofReal (ψ s y) * m s) volume :=
        (hmass s hs).1.aemeasurable.ennreal_ofReal.mul_const _
      calc
        _ ≤ ∫⁻ y, (ENNReal.ofReal (ψ s y * |r s y|) + ENNReal.ofReal (ψ s y) * m s) := by
          apply lintegral_mono
          intro y
          have hp := hpos s hs y
          calc
            _ ≤ ENNReal.ofReal (ψ s y * |r s y| + ψ s y * |∫ w in (0 : ℝ)..y, q s w|) := by
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul, abs_of_nonneg hp, ← mul_add]
              exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hp
            _ = ENNReal.ofReal (ψ s y * |r s y|) +
                ENNReal.ofReal (ψ s y) * ENNReal.ofReal |∫ w in (0 : ℝ)..y, q s w| := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hp (q := |∫ w in (0 : ℝ)..y, q s w|)]
            _ ≤ _ := by
              beta_reduce
              gcongr
              exact hq s hs y
        _ = _ := by rw [lintegral_add_right' _ h₂, h₁]
    _ = (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * |r s y|)) + ∫⁻ s in Icc T t, m s :=
      lintegral_add_right _ hm
    _ ≤ _ := by
      apply add_le_add hres
      refine le_trans (le_of_eq ?_) hsrc
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hme s hs

/-- The balance of the primitive `∫₀ʸ U + V`. -/
theorem slowprim_balance {D T t M R G S B : ℝ} (hD : 0 < D) (hT : T ≤ t)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hG : 0 ≤ G) (hS : 0 ≤ S) (hB : 0 ≤ B)
    {U V f b q ψ ψ₁ ψ₂ : ℝ → ℝ → ℝ}
    (hU : SlowReg T U) (hV : SlowReg T V) (hf : SlowReg T f) (hb : SlowReg T b)
    (hq : SlowReg T q)
    (heq : ∀ s ≥ T, ∀ y, dt U s y = dy f s y + q s y)
    (hsize : ∀ s ∈ Icc T t, ∀ y, |U s y| ≤ M ∧ |V s y| ≤ M ∧ |b s y| ≤ M)
    (cψ : ContinuousOn (Function.uncurry ψ) (Icc T t ×ˢ univ))
    (cψ₁ : ContinuousOn (Function.uncurry ψ₁) (Icc T t ×ˢ univ))
    (cψ₂ : ContinuousOn (Function.uncurry ψ₂) (Icc T t ×ˢ univ))
    (dψ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun s => ψ s y) (-D * ψ₂ s y) s)
    (dψ₁ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (ψ s) (ψ₁ s y) y)
    (dψ₂ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (ψ₁ s) (ψ₂ s y) y)
    (hpos : ∀ s ∈ Icc T t, ∀ y, 0 ≤ ψ s y)
    (hmass : ∀ s ∈ Icc T t, Integrable (ψ s) volume ∧ ∫ y, ψ s y = 1)
    (hψ : ∀ s ∈ Icc T t, ∀ y, |ψ s y| + |ψ₁ s y| ≤ B * Real.exp (-|y|))
    (hsrc : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal S)
    (hres : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
      (ψ s y * |f s y + dt V s y - D * dy U s y - dy b s y|)) ≤ ENNReal.ofReal R)
    (hflux : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
      (|ψ₁ s y| * |b s y - D * dy V s y|)) ≤ ENNReal.ofReal G) :
    |(∫ y, ψ t y * ((∫ w in (0 : ℝ)..y, U t w) + V t y)) -
      (∫ y, ψ T y * ((∫ w in (0 : ℝ)..y, U T w) + V T y)) +
        ∫ σ in T..t, f (max T σ) 0| ≤ R + G + S := by
  have hsub : Icc T t ×ˢ (univ : Set ℝ) ⊆ Ioi (T - 1) ×ˢ univ :=
    prod_mono (fun s hs => show T - 1 < s by linarith [hs.1]) subset_rfl
  have hsub' : Icc T t ×ˢ (univ : Set ℝ) ⊆ Ici T ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  let H := fun s => ∫ σ in T..s, f (max T σ) 0
  have cH₀ : Continuous fun σ => f (max T σ) 0 :=
    (slowclamp hf.continuousOn).comp (continuous_id.prodMk continuous_const : Continuous fun σ : ℝ => (σ, (0 : ℝ)))
  have dH : ∀ s ≥ T, HasDerivAt H (f s 0) s := by
    intro s hs
    have h := (cH₀.integral_hasStrictDerivAt T s).hasDerivAt
    simpa only [max_eq_right hs] using h
  have cH : ContinuousOn H (Icc T t) := fun s hs => (dH s hs.1).continuousAt.continuousWithinAt
  obtain ⟨h₀, hh₀⟩ := isCompact_Icc.exists_bound_of_continuousOn cH
  have hh₀' : 0 ≤ h₀ := (norm_nonneg _).trans (hh₀ T (left_mem_Icc.2 hT))
  let Q := fun s y => ((∫ w in (0 : ℝ)..y, U s w) + V s y) + H s
  let r := fun s y => f s y + dt V s y - D * dy U s y - dy b s y
  let e := fun s y => f s y + dt V s y + ∫ w in (0 : ℝ)..y, q s w
  have cQ : ContinuousOn (Function.uncurry Q) (Icc T t ×ˢ univ) :=
    (((slowprim_cont hU.continuousOn).mono hsub').add (hV.continuousOn.mono hsub)).add
      (cH.comp continuousOn_fst (fun p hp => hp.1))
  have ce : ContinuousOn (Function.uncurry e) (Icc T t ×ˢ univ) :=
    ((hf.continuousOn.mono hsub).add ((slowreg_dt hV).2.mono hsub)).add
      ((slowprim_cont hq.continuousOn).mono hsub')
  have dQ : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (fun s => Q s y) (e s y) s := by
    intro s hs y
    have h := ((slowprim_dt hs.1 hU y).add ((slowreg_dt hV).1 s hs.1 y)).add (dH s hs.1)
    have hi : (∫ w in (0 : ℝ)..y, dt U s w) = f s y - f s 0 + ∫ w in (0 : ℝ)..y, q s w := by
      have h₁ : (∫ w in (0 : ℝ)..y, dt U s w) = ∫ w in (0 : ℝ)..y, (dy f s w + q s w) :=
        intervalIntegral.integral_congr (fun w _ => heq s hs.1 w)
      have c₁ := slowslice hs.1 (slowreg_dy hf).2
      have c₂ := slowslice hs.1 hq.continuousOn
      rw [h₁, intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => (slowreg_dy hf).1 s hs.1 w)
          (c₁.intervalIntegrable _ _)]
    convert h using 1
    rw [hi]
    simp only [e]
    ring
  have dQy : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (Q s) (U s y + dy V s y) y := by
    intro s hs y
    have h := ((slowslice hs.1 hU.continuousOn).integral_hasStrictDerivAt 0 y).hasDerivAt
    exact (h.add ((slowreg_dy hV).1 s hs.1 y)).add_const (H s)
  have hQ : ∀ s ∈ Icc T t, ∀ y, |Q s y| ≤ (M + h₀) * (1 + |y|) := by
    intro s hs y
    have h₁ : |∫ w in (0 : ℝ)..y, U s w| ≤ M * |y| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
        (f := U s) (C := M) (fun w _ => (hsize s hs w).1)
      simpa using h
    have h₂ := (hsize s hs y).2.1
    have h₃ : |H s| ≤ h₀ := hh₀ s hs
    calc
      _ ≤ |(∫ w in (0 : ℝ)..y, U s w) + V s y| + |H s| := abs_add_le _ _
      _ ≤ (|∫ w in (0 : ℝ)..y, U s w| + |V s y|) + |H s| := by gcongr; exact abs_add_le _ _
      _ ≤ M * |y| + M + h₀ := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg hh₀' (abs_nonneg y)]
  have iQ : ∀ s ∈ Icc T t, Integrable (fun y => ψ s y * Q s y) volume := by
    intro s hs
    have c₁ : Continuous fun y => ψ s y * Q s y := by
      rw [← continuousOn_univ]
      exact (cψ.mul cQ).comp (continuousOn_const.prodMk continuousOn_id) (fun y _ => ⟨hs, mem_univ y⟩)
    apply (slowexp_integrable.const_mul (B * (M + h₀))).mono' c₁.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h₁ : |ψ s y| ≤ B * Real.exp (-|y|) := by linarith [hψ s hs y, abs_nonneg (ψ₁ s y)]
    calc
      _ ≤ (B * Real.exp (-|y|)) * ((M + h₀) * (1 + |y|)) :=
        mul_le_mul h₁ (hQ s hs y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hres' : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
      |ψ s y * (e s y - D * dy U s y - dy b s y)|) ≤ ENNReal.ofReal (R + S) := by
    have h := slowsource (r := r) hR hS hpos hmass hq.continuousOn hsrc hres
    refine le_trans (le_of_eq ?_) h
    congr 1
    funext s
    congr 1
    funext y
    simp only [e, r]
    congr 3
    ring
  have hflux' : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
      |ψ₁ s y * (b s y - D * dy V s y)|) ≤ ENNReal.ofReal G := by
    simpa only [abs_mul] using hflux
  have hcore := slowbox_core hD hT (by positivity : 0 ≤ M + h₀) hM hB (by positivity : 0 ≤ R + S) hG
    cψ cψ₁ cψ₂ cQ ce (hU.continuousOn.mono hsub) ((slowreg_dy hU).2.mono hsub)
    ((slowreg_dy hV).2.mono hsub) (hb.continuousOn.mono hsub) ((slowreg_dy hb).2.mono hsub)
    dψ dψ₁ dψ₂ dQ dQy (fun s hs y => (slowreg_dy hU).1 s hs.1 y)
    (fun s hs y => (slowreg_dy hb).1 s hs.1 y) hψ hQ
    (fun s hs y => ⟨(hsize s hs y).1, (hsize s hs y).2.2⟩) iQ hres' hflux'
  have hshift : ∀ s ∈ Icc T t, (∫ y, ψ s y * Q s y) =
      (∫ y, ψ s y * ((∫ w in (0 : ℝ)..y, U s w) + V s y)) + H s := by
    intro s hs
    have h₁ : (fun y => ψ s y * ((∫ w in (0 : ℝ)..y, U s w) + V s y)) =
        fun y => ψ s y * Q s y - ψ s y * H s := by
      funext y
      simp only [Q]
      ring
    rw [h₁, integral_sub (iQ s hs) ((hmass s hs).1.mul_const _), integral_mul_const, (hmass s hs).2]
    ring
  rw [hshift t (right_mem_Icc.2 hT), hshift T (left_mem_Icc.2 hT)] at hcore
  have hHT : H T = 0 := by simp [H]
  rw [hHT] at hcore
  have hfin : R + S + G = R + G + S := by ring
  rw [← hfin]
  convert hcore using 2
  simp only [H]
  ring

end DiffusionWaves
