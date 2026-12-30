-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxA

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

lemma back_second_deriv_nonneg {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMin f x) (hf : Differentiable ℝ f)
    (hd : DifferentiableAt ℝ (deriv f) x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! hneg
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hsub : 𝓝[>] x ≤ 𝓝[≠] x :=
    nhdsWithin_mono _ (fun _ hy => ne_of_gt hy)
  have hlt : ∀ᶠ z in 𝓝[>] x, deriv f z < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (hlim.mono_left hsub).eventually (gt_mem_nhds hneg)] with z hz hh
    change x < z at hz
    change slope (deriv f) x z < 0 at hh
    rw [slope_def_field, hm.deriv_eq_zero, sub_zero] at hh
    simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hz)).mp hh
  have hmin : ∀ᶠ z in 𝓝[>] x, f x ≤ f z :=
    hm.filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hxb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlt.and hmin)
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hxy
    hf.continuous.continuousOn hf.differentiableOn
  have hn := (hb (show z ∈ Ioo x b from ⟨hz.1, hz.2.trans hyb⟩)).1
  have hle := (hb (show y ∈ Ioo x b from ⟨hxy, hyb⟩)).2
  rw [he] at hn
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hle)
    (sub_nonneg.mpr hxy.le))) hn

lemma back_comparison {T t L C : ℝ} (hT : T < t) (hL : 0 ≤ L)
    (hC : 0 ≤ C) {F : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, -(C * Real.exp (-|y|)) ≤ F s y)
    (ht : ∀ y, 0 ≤ F t y)
    (hd : ∀ s ∈ Ioo T t, ∀ y, F s y < 0 → IsLocalMin (F s) y →
      DifferentiableAt ℝ (fun r => F r y) s ∧ dt F s y + L * F s y ≤ 0) :
    ∀ s ∈ Icc T t, ∀ y, 0 ≤ F s y := by
  let a : ℝ → ℝ := fun s => (s - T) * Real.exp (L * (s - t))
  let Z : BackPoint → ℝ := fun p => a p.1 * F p.1 p.2
  have ha : Continuous a := by unfold a; fun_prop
  have hz : ContinuousOn Z (Icc T t ×ˢ univ) :=
    (ha.comp continuous_fst).continuousOn.mul hc
  have hapos : ∀ s : ℝ, T < s → 0 < a s := by
    intro s hs
    exact mul_pos (sub_pos.mpr hs) (Real.exp_pos _)
  have hab : ∀ s ∈ Icc T t, 0 ≤ a s ∧ a s ≤ t - T := by
    intro s hs
    have h₁ := sub_nonneg.mpr hs.1
    have h₂ : Real.exp (L * (s - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr hs.2))
    refine ⟨mul_nonneg h₁ (Real.exp_pos _).le, ?_⟩
    exact (mul_le_of_le_one_right h₁ h₂).trans (sub_le_sub_right hs.2 T)
  have hZ : ∀ s ∈ Icc T t, ∀ y, 0 ≤ Z (s, y) := by
    intro s₀ hs₀ y₀
    by_contra! hn
    have hlim : Tendsto (fun r : ℝ => -((t - T) * C) * Real.exp (-r))
        atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (-((t - T) * C))
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hn))
    have hfar : ∀ s ∈ Icc T t, ∀ y, R ≤ |y| → Z (s₀, y₀) < Z (s, y) := by
      intro s hs y hy
      have h₁ := (hab s hs).1
      have h₂ := (hab s hs).2
      have h₃ := mul_le_mul_of_nonneg_left (hb s hs y) h₁
      have h₄ := mul_le_mul_of_nonneg_right h₂
        (mul_nonneg hC (Real.exp_pos (-|y|)).le)
      apply (hR |y| hy).trans_le
      change _ ≤ a s * F s y
      nlinarith
    have hy₀ : |y₀| < R := lt_of_not_ge (fun h => (hfar s₀ hs₀ y₀ h).false)
    let K : Set BackPoint := Icc T t ×ˢ Icc (-R) R
    have hK : K.Nonempty :=
      ⟨(s₀, y₀), hs₀, (abs_le.mp hy₀.le)⟩
    have hsub : K ⊆ Icc T t ×ˢ (univ : Set ℝ) :=
      fun _ hp => ⟨hp.1, mem_univ _⟩
    obtain ⟨⟨s, y⟩, hp, hmin⟩ :=
      (show IsCompact K from isCompact_Icc.prod isCompact_Icc).exists_isMinOn
        hK (hz.mono hsub)
    have hs : s ∈ Icc T t := hp.1
    have hm₀ : Z (s, y) ≤ Z (s₀, y₀) := hmin ⟨hs₀, abs_le.mp hy₀.le⟩
    have hneg : a s * F s y < 0 := hm₀.trans_lt hn
    have hTs : T < s := by
      refine lt_of_le_of_ne hs.1 ?_
      intro he
      subst s
      simp [a] at hneg
    have hst : s < t := by
      refine lt_of_le_of_ne hs.2 ?_
      intro he
      subst s
      exact (not_lt_of_ge (mul_nonneg (hab t hs).1 (ht y))) hneg
    have hap := hapos s hTs
    have hF : F s y < 0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg hap.le h)) hneg
    have hmy : IsLocalMin (F s) y := by
      filter_upwards with z
      apply le_of_mul_le_mul_left _ hap
      by_cases hz' : |z| ≤ R
      · exact hmin (show (s, z) ∈ K from ⟨hs, abs_le.mp hz'⟩)
      · exact hm₀.trans (hfar s hs z (le_of_not_ge hz')).le
    obtain ⟨hdf, hineq⟩ := hd s ⟨hTs, hst⟩ y hF hmy
    have hms : IsLocalMin (fun r => a r * F r y) s := by
      filter_upwards [Ioo_mem_nhds hTs hst] with r hr
      exact hmin (show (r, y) ∈ K from ⟨⟨hr.1.le, hr.2.le⟩, hp.2⟩)
    have hda : HasDerivAt a
        (Real.exp (L * (s - t)) + a s * L) s := by
      unfold a
      convert ((hasDerivAt_id' s).sub_const T).mul
        (((hasDerivAt_id' s).sub_const t).const_mul L).exp using 1 <;> ring
    have hzero := hms.deriv_eq_zero.symm.trans (hda.mul hdf.hasDerivAt).deriv
    change dt F s y + L * F s y ≤ 0 at hineq
    have he : 0 = Real.exp (L * (s - t)) * F s y +
        a s * (dt F s y + L * F s y) := by
      unfold dt
      rw [hzero]
      ring
    have h₁ := mul_neg_of_pos_of_neg (Real.exp_pos (L * (s - t))) hF
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hap.le hineq
    linarith
  have hpos : ∀ s ∈ Ioc T t, ∀ y, 0 ≤ F s y := by
    intro s hs y
    exact nonneg_of_mul_nonneg_right (hZ s ⟨hs.1.le, hs.2⟩ y) (hapos s hs.1)
  intro s hs y
  rcases hs.1.eq_or_lt with he | hlt
  · subst s
    have hcont : ContinuousOn (fun r => F r y) (Icc T t) := by
      exact hc.comp (show ContinuousOn (fun r : ℝ => (r, y)) (Icc T t) by fun_prop)
        (fun r hr => ⟨hr, mem_univ _⟩)
    have hlim : Tendsto (fun r => F r y) (𝓝[>] T) (𝓝 (F T y)) := by
      apply (hcont T ⟨le_rfl, hT.le⟩).mono_left
      apply nhdsWithin_le_iff.mpr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds hT)] with r hr hr'
      exact ⟨le_of_lt hr, le_of_lt hr'⟩
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hT)] with r hr hr'
    exact hpos r ⟨hr, le_of_lt hr'⟩ y
  · exact hpos s ⟨hlt, hs.2⟩ y

def backLower (K t y₀ s y : ℝ) : ℝ :=
  Real.exp (K * (s - t)) * heatOne y₀ y

lemma backLower_time (K t y₀ s y : ℝ) :
    HasDerivAt (fun r => backLower K t y₀ r y) (K * backLower K t y₀ s y) s := by
  unfold backLower
  convert ((((hasDerivAt_id' s).sub_const t).const_mul K).exp).mul_const
    (heatOne y₀ y) using 1 <;> ring

lemma backLower_space (K t y₀ s y : ℝ) :
    HasDerivAt (backLower K t y₀ s)
      (-(y - y₀) / 2 * backLower K t y₀ s y) y := by
  unfold backLower
  convert (heatOne_deriv y₀ y).const_mul (Real.exp (K * (s - t))) using 1 <;> ring

lemma backLower_space₂ (K t y₀ s y : ℝ) :
    HasDerivAt (deriv (backLower K t y₀ s))
      (((y - y₀) ^ 2 / 4 - 1 / 2) * backLower K t y₀ s y) y := by
  rw [show deriv (backLower K t y₀ s) =
    fun z => -(z - y₀) / 2 * backLower K t y₀ s z from
      funext (fun z => (backLower_space K t y₀ s z).deriv)]
  convert (((hasDerivAt_id' y).sub_const y₀).neg.div_const 2).mul
    (backLower_space K t y₀ s y) using 1 <;> simp only [Pi.neg_apply] <;> ring

lemma backLower_ineq {D B B' b b' : ℝ}
    (hD : 0 < D) (hb : |b| ≤ B) (hb' : |b'| ≤ B') (x : ℝ) :
    0 ≤ (B' + D / 2 + B ^ 2 / (4 * D)) + b' +
      b * (-x / 2) + D * (x ^ 2 / 4 - 1 / 2) := by
  have h₁ : b ^ 2 ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) hb 2
    simpa only [sq_abs] using h
  have h₂ : 0 ≤ B' + b' := by linarith [(abs_le.mp hb').1]
  have h₃ : D * (B ^ 2 / (4 * D)) = B ^ 2 / 4 := by
    field_simp
  apply nonneg_of_mul_nonneg_right _ hD
  nlinarith only [h₁, h₃, mul_nonneg hD.le h₂, sq_nonneg (D * x - b)]

lemma back_strict_pos {D bs T t y₀ : ℝ} (hD : 0 < D) (hT : T < t)
    {β ψ : ℝ → ℝ → ℝ}
    (hβ : ∀ s ∈ Icc T t, Differentiable ℝ (β s))
    {B B' C : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hC : 0 < C)
    (hb : ∀ s ∈ Icc T t, ∀ y, |bs + β s y| ≤ B)
    (hb' : ∀ s ∈ Icc T t, ∀ y, |dy β s y| ≤ B')
    (hc : ContinuousOn (Function.uncurry ψ) (Icc T t ×ˢ univ))
    (hw : ∀ s ∈ Icc T t, ∀ y, |ψ s y| ≤ C * Real.exp (-|y|))
    (ht : ψ t = heatOne y₀)
    (he : ∀ s ∈ Ioo T t, ∀ y,
      DifferentiableAt ℝ (fun r => ψ r y) s ∧
      DifferentiableAt ℝ (ψ s) y ∧
      DifferentiableAt ℝ (dy ψ s) y ∧
      dt ψ s y + dy (fun r x => (bs + β r x) * ψ r x) s y +
        D * (dy^[2] ψ) s y = 0) :
    ∀ s ∈ Icc T t, ∀ y, 0 < ψ s y := by
  let K := B' + D / 2 + B ^ 2 / (4 * D)
  let g := backLower K t y₀
  let F : ℝ → ℝ → ℝ := fun s y => ψ s y - g s y
  have hK : 0 ≤ K := by unfold K; positivity
  have hg : ∀ s y, 0 < g s y :=
    fun s y => mul_pos (Real.exp_pos _) (heatOne_pos y₀ y)
  have hgc : Continuous (Function.uncurry g) := by
    unfold g backLower Function.uncurry heatOne
    fun_prop
  have hFc : ContinuousOn (Function.uncurry F) (Icc T t ×ˢ univ) :=
    hc.sub hgc.continuousOn
  have hFt : ∀ y, 0 ≤ F t y := by
    intro y
    simp [F, g, backLower, ht]
  have hFb : ∀ s ∈ Icc T t, ∀ y, -(2 * C * Real.exp (-|y|)) ≤ F s y := by
    intro s hs y
    have h₁ : g s y ≤ heatOne y₀ y := by
      have hll : Real.exp (K * (s - t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr hs.2))
      exact mul_le_of_le_one_left (heatOne_pos y₀ y).le hll
    have h₂ := hw t ⟨hT.le, le_rfl⟩ y
    rw [ht, abs_of_pos (heatOne_pos y₀ y)] at h₂
    have h₃ := (abs_le.mp (hw s hs y)).1
    unfold F
    linarith
  have hFd : ∀ s ∈ Ioo T t, ∀ y, F s y < 0 → IsLocalMin (F s) y →
      DifferentiableAt ℝ (fun r => F r y) s ∧ dt F s y + B' * F s y ≤ 0 := by
    intro s hs y hneg hm
    have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hψt, hψy, hψyy, hpde⟩ := he s hs y
    have htime : HasDerivAt (fun r => F r y) (dt ψ s y - K * g s y) s :=
      hψt.hasDerivAt.sub (backLower_time K t y₀ s y)
    refine ⟨htime.differentiableAt, ?_⟩
    have hf : Differentiable ℝ (F s) := by
      intro z
      exact (he s hs z).2.1.sub (backLower_space K t y₀ s z).differentiableAt
    have hder : deriv (F s) = fun z => dy ψ s z - deriv (g s) z := by
      funext z
      exact ((he s hs z).2.1.hasDerivAt.sub
        (backLower_space K t y₀ s z).differentiableAt.hasDerivAt).deriv
    have hspace : HasDerivAt (F s) (dy ψ s y - (-(y - y₀) / 2 * g s y)) y :=
      hψy.hasDerivAt.sub (backLower_space K t y₀ s y)
    have hspace₂ : HasDerivAt (deriv (F s))
        ((dy^[2] ψ) s y - ((y - y₀) ^ 2 / 4 - 1 / 2) * g s y) y := by
      rw [hder]
      exact hψyy.hasDerivAt.sub (backLower_space₂ K t y₀ s y)
    have hfirst := hspace.deriv
    rw [hm.deriv_eq_zero] at hfirst
    have hsecond := back_second_deriv_nonneg hm hf hspace₂.differentiableAt
    rw [hspace₂.deriv] at hsecond
    have hprod : dy (fun r x => (bs + β r x) * ψ r x) s y =
        dy β s y * ψ s y + (bs + β s y) * dy ψ s y := by
      exact (((hβ s hs' y).hasDerivAt.const_add bs).mul hψy.hasDerivAt).deriv
    rw [hprod] at hpde
    have hlow : 0 ≤ K + dy β s y + (bs + β s y) * (-(y - y₀) / 2) +
        D * ((y - y₀) ^ 2 / 4 - 1 / 2) :=
      backLower_ineq hD (hb s hs' y) (hb' s hs' y) (y - y₀)
    have hcoeff : 0 ≤ B' - dy β s y :=
      sub_nonneg.mpr (abs_le.mp (hb' s hs' y)).2
    have hrem := mul_nonpos_of_nonneg_of_nonpos hcoeff hneg.le
    have hdt : dt F s y = dt ψ s y - K * g s y := htime.deriv
    rw [hdt]
    change (B' - dy β s y) * (ψ s y - g s y) ≤ 0 at hrem
    change dt ψ s y - K * g s y + B' * (ψ s y - g s y) ≤ 0
    have hcancel : (bs + β s y) * 0 =
        (bs + β s y) * (dy ψ s y - (-(y - y₀) / 2 * g s y)) :=
      congrArg (fun z : ℝ => (bs + β s y) * z) hfirst
    nlinarith only [hpde, hcancel, hrem, mul_nonneg hD.le hsecond,
      mul_nonneg hlow (hg s y).le]
  have h := back_comparison hT hB' (by positivity : 0 ≤ 2 * C) hFc hFb hFt hFd
  intro s hs y
  exact (hg s y).trans_le (sub_nonneg.mp (h s hs y))

lemma back_beta_differentiable {T t : ℝ} {β : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIT : Icc T t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ)) :
    ∀ s ∈ Icc T t, Differentiable ℝ (β s) := by
  intro s hs y
  have hmem : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hIT hs, mem_univ _⟩
  have hd := (hβ.contDiffAt ((hI.prod isOpen_univ).mem_nhds hmem)).differentiableAt
    (by simp)
  have hin : Differentiable ℝ (fun x : ℝ => (s, x)) := by fun_prop
  exact hd.comp y (hin y)

lemma back_extend {bs T t : ℝ} (hT : T < t) {β : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hIT : Icc T t ⊆ I)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (I ×ˢ univ))
    {B : ℝ} (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ B) :
    ∃ b : BackPoint → ℝ, Continuous b ∧ (∀ p, |b p| ≤ |bs| + B) ∧
      ∀ s ∈ Icc T t, ∀ y, b (s, y) = bs + β s y := by
  let r : ℝ → ℝ := fun s => max T (min t s)
  have hr : Continuous r := by unfold r; fun_prop
  have hrm : ∀ s, r s ∈ Icc T t := by
    intro s
    exact ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  let P : BackPoint → BackPoint := fun p => (r p.1, p.2)
  have hP : Continuous P := (hr.comp continuous_fst).prodMk continuous_snd
  have hPm : ∀ p, P p ∈ I ×ˢ (univ : Set ℝ) :=
    fun p => ⟨hIT (hrm p.1), mem_univ _⟩
  refine ⟨fun p => bs + β (r p.1) p.2, ?_, ?_, ?_⟩
  · exact continuous_const.add (hβ.continuousOn.comp_continuous hP hPm)
  · intro p
    exact (abs_add_le _ _).trans (add_le_add_right (hb _ (hrm _) _) _)
  · intro s hs y
    simp only [r, min_eq_right hs.2, max_eq_right hs.1]

end

end DiffusionWaves.BackExists
