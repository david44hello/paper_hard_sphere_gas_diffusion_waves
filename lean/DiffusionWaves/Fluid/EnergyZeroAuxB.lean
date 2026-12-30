-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Defs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private noncomputable def window (L x : ℝ) : ℝ := 1 - (x / L) ^ 2

private noncomputable def window' (L x : ℝ) : ℝ := -2 * x / L ^ 2

private noncomputable def windowMass (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Icc (-L) L, window L x * f x

private lemma window_continuous (L : ℝ) : Continuous (window L) := by
  unfold window
  fun_prop

private lemma window'_continuous (L : ℝ) : Continuous (window' L) := by
  unfold window'
  fun_prop

private lemma window_deriv (L x : ℝ) :
    HasDerivAt (window L) (window' L x) x := by
  unfold window window'
  convert (((hasDerivAt_id' x).div_const L).pow 2).const_sub 1 using 1 <;> ring

private lemma window_bounds {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc (-L) L) :
    0 ≤ window L x ∧ window L x ≤ 1 ∧ |window' L x| ≤ 2 / L := by
  have habs : |x| ≤ L := abs_le.mpr hx
  have hdiv : |x / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    simpa using habs
  have hsq : (x / L) ^ 2 ≤ 1 := by
    calc
      (x / L) ^ 2 = |x / L| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      _ = 1 := by norm_num
  refine ⟨sub_nonneg.mpr hsq, sub_le_self _ (sq_nonneg _), ?_⟩
  unfold window'
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hL)]
  norm_num
  rw [div_le_div_iff₀ (sq_pos_of_pos hL) hL]
  nlinarith [mul_le_mul_of_nonneg_right habs hL.le]

private lemma window_endpoints {L : ℝ} (hL : 0 < L) :
    window L (-L) = 0 ∧ window L L = 0 := by
  simp [window, neg_div, hL.ne']

private lemma windowMass_limit {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun L => windowMass L f) atTop (𝓝 (∫ x, f x)) := by
  let g : ℝ → ℝ → ℝ :=
    fun L => (Icc (-L) L).indicator (fun x => window L x * f x)
  have hg : Tendsto (fun L => ∫ x, g L x) atTop (𝓝 (∫ x, f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · filter_upwards with L
      exact ((window_continuous L).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).indicator measurableSet_Icc
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      filter_upwards with x
      by_cases hx : x ∈ Icc (-L) L
      · obtain ⟨h₀, h₁, _⟩ := window_bounds hL hx
        simp only [g, indicator_of_mem hx, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg h₀]
        exact mul_le_of_le_one_left (abs_nonneg _) h₁
      · simp [g, hx]
    · exact hf.norm
    · filter_upwards with x
      have hx : Tendsto (fun L : ℝ => x / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hw : Tendsto (fun L => window L x * f x) atTop (𝓝 (f x)) := by
        simpa [window] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.pow 2)).mul
            (tendsto_const_nhds (x := f x)))
      refine hw.congr' ?_
      filter_upwards [eventually_ge_atTop |x|] with L hL
      have hmem : x ∈ Icc (-L) L := abs_le.mp hL
      simp [g, hmem]
  simpa only [g, integral_indicator measurableSet_Icc, windowMass] using hg

private lemma windowMass_bound {L K t : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (ht : 0 < t) (hK : 0 ≤ K)
    (hf : Continuous f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ K / t) :
    windowMass L f ≤ 2 * L * (K / t) := by
  have hi : IntegrableOn (fun x => window L x * f x) (Icc (-L) L) volume :=
    ((window_continuous L).mul hf).continuousOn.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ : ℝ => K / t) (Icc (-L) L) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  calc
    windowMass L f ≤ ∫ _x in Icc (-L) L, K / t := by
      apply integral_mono_ae hi hc
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (mul_le_of_le_one_left (hb x).1 (window_bounds hL hx).2.1).trans
        (hb x).2
    _ = 2 * L * (K / t) := by
      rw [setIntegral_const, smul_eq_mul]
      have h : 0 ≤ L - -L := by linarith
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal h]
      ring

private lemma compact_ftc {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    (∫ x in Icc a b, g x) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa only [uIcc_of_le hab] using hd
  · exact hg.intervalIntegrable_of_Icc hab

private lemma compact_fubini {a b c d : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∫ s in Icc a b, ∫ x in Icc c d, f s x) =
      (∫ x in Icc c d, ∫ s in Icc a b, f s x) ∧
    IntegrableOn (fun s => ∫ x in Icc c d, f s x) (Icc a b) volume := by
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  constructor
  · exact integral_integral_swap hi
  · first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right

private lemma continuous_slice_time {f : ℝ → ℝ → ℝ} {a b c d x : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hx : x ∈ Icc c d) :
    ContinuousOn (fun s => f s x) (Icc a b) := by
  have hc : Continuous (fun s : ℝ => (s, x)) := by fun_prop
  exact hf.comp hc.continuousOn (fun _ hs => ⟨hs, hx⟩)

/-- The conservation law in coordinates moving with the wave. -/
structure MovingBalance (A K : ℝ) (q g h : ℝ → ℝ → ℝ) : Prop where
  start : 1 ≤ A
  constant : 0 < K
  mass : ∀ s ≥ A, Integrable (q s) volume
  size : ∀ s ≥ A, ∀ x, 0 ≤ q s x ∧ q s x ≤ K / s
  continuous_q : ∀ s ≥ A, Continuous (q s)
  continuous_g : ContinuousOn (Function.uncurry g) (Ici A ×ˢ univ)
  continuous_dg : ContinuousOn (Function.uncurry (dy g)) (Ici A ×ˢ univ)
  continuous_h : ContinuousOn (Function.uncurry h) (Ici A ×ˢ univ)
  space : ∀ s ≥ A, ∀ x, HasDerivAt (g s) (dy g s x) x
  time : ∀ s ≥ A, ∀ x, HasDerivAt (fun r => q r x) (h s x - dy g s x) s
  error : ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t ≥ a, ∀ L > (0 : ℝ), ∀ k ≥ (0 : ℝ),
    (∫ s in Icc a t, ∫ x in Icc (-L) L, (|h s x| + k * |g s x|)) ≤
      ε + k * (ε * t)

private lemma transport_space {A K : ℝ} {q g h : ℝ → ℝ → ℝ}
    (H : MovingBalance A K q g h) {s L : ℝ} (hs : A ≤ s) (hL : 0 < L) :
    (∫ x in Icc (-L) L, window L x * (dy g s x - h s x)) ≤
      ∫ x in Icc (-L) L, (|h s x| + (2 / L) * |g s x|) := by
  let I := Icc (-L) L
  have hc : Continuous (fun x : ℝ => (s, x)) := by fun_prop
  have hm : MapsTo (fun x : ℝ => (s, x)) I (Ici A ×ˢ (univ : Set ℝ)) :=
    fun _ _ => ⟨hs, mem_univ _⟩
  have cg : ContinuousOn (g s) I :=
    H.continuous_g.comp hc.continuousOn hm
  have cd : ContinuousOn (dy g s) I :=
    H.continuous_dg.comp hc.continuousOn hm
  have ch : ContinuousOn (h s) I :=
    H.continuous_h.comp hc.continuousOn hm
  have cw : ContinuousOn (window L) I := (window_continuous L).continuousOn
  have cw' : ContinuousOn (window' L) I := (window'_continuous L).continuousOn
  let b : ℝ → ℝ := fun x => window' L x * g s x + window L x * dy g s x
  let e : ℝ → ℝ := fun x => |h s x| + (2 / L) * |g s x|
  have cb : ContinuousOn b I := (cw'.mul cg).add (cw.mul cd)
  have ce : ContinuousOn e I := ch.abs.add (continuousOn_const.mul cg.abs)
  have ib : IntegrableOn b I volume := cb.integrableOn_compact isCompact_Icc
  have ie : IntegrableOn e I volume := ce.integrableOn_compact isCompact_Icc
  have iz : (∫ x in I, b x) = 0 := by
    have hz := compact_ftc (show -L ≤ L by linarith) cb
      (f := fun x => window L x * g s x)
      (fun x _ => (window_deriv L x).mul (H.space s hs x))
    obtain ⟨hm', hp'⟩ := window_endpoints hL
    simpa [hm', hp'] using hz
  have il : IntegrableOn (fun x => window L x * (dy g s x - h s x)) I volume :=
    (cw.mul (cd.sub ch)).integrableOn_compact isCompact_Icc
  calc
    (∫ x in I, window L x * (dy g s x - h s x)) ≤
        ∫ x in I, (b x + e x) := by
      apply integral_mono_ae il (ib.add ie)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      obtain ⟨hw₀, hw₁, hd⟩ := window_bounds hL hx
      have h₁ : -(window L x * h s x) ≤ |h s x| := by
        calc
          -(window L x * h s x) ≤ |window L x * h s x| := neg_le_abs _
          _ = window L x * |h s x| := by rw [abs_mul, abs_of_nonneg hw₀]
          _ ≤ |h s x| := mul_le_of_le_one_left (abs_nonneg _) hw₁
      have h₂ : -(window' L x * g s x) ≤ 2 / L * |g s x| := by
        calc
          -(window' L x * g s x) ≤ |window' L x * g s x| := neg_le_abs _
          _ = |window' L x| * |g s x| := abs_mul _ _
          _ ≤ 2 / L * |g s x| :=
            mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      dsimp [b, e]
      linarith
    _ = ∫ x in I, e x := by rw [integral_add ib ie, iz, zero_add]

private lemma transport_rectangle {A K : ℝ} {q g h : ℝ → ℝ → ℝ}
    (H : MovingBalance A K q g h) {a t L : ℝ}
    (ha : A ≤ a) (hat : a ≤ t) (hL : 0 < L) :
    windowMass L (q a) - windowMass L (q t) ≤
      ∫ s in Icc a t, ∫ x in Icc (-L) L,
        (|h s x| + (2 / L) * |g s x|) := by
  let I := Icc a t
  let J := Icc (-L) L
  have hsub : I ×ˢ J ⊆ Ici A ×ˢ (univ : Set ℝ) :=
    fun _ hz => ⟨ha.trans hz.1.1, mem_univ _⟩
  have cg := H.continuous_g.mono hsub
  have cd := H.continuous_dg.mono hsub
  have ch := H.continuous_h.mono hsub
  let f : ℝ → ℝ → ℝ := fun s x => window L x * (dy g s x - h s x)
  let e : ℝ → ℝ → ℝ := fun s x => |h s x| + (2 / L) * |g s x|
  have cw : ContinuousOn (fun z : ℝ × ℝ => window L z.2) (I ×ˢ J) :=
    ((window_continuous L).comp continuous_snd).continuousOn
  have cf : ContinuousOn (Function.uncurry f) (I ×ˢ J) :=
    cw.mul (cd.sub ch)
  have ce : ContinuousOn (Function.uncurry e) (I ×ˢ J) :=
    ch.abs.add (continuousOn_const.mul cg.abs)
  obtain ⟨hswap, hf⟩ := compact_fubini f cf
  have he := (compact_fubini e ce).2
  have hid :
      windowMass L (q a) - windowMass L (q t) =
        ∫ x in J, ∫ s in I, f s x := by
    have ia : IntegrableOn (fun x => window L x * q a x) J volume :=
      ((window_continuous L).mul (H.continuous_q a ha)).continuousOn.integrableOn_compact
        isCompact_Icc
    have it : IntegrableOn (fun x => window L x * q t x) J volume :=
      ((window_continuous L).mul (H.continuous_q t (ha.trans hat))).continuousOn.integrableOn_compact
        isCompact_Icc
    unfold windowMass
    rw [← integral_sub ia it]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have ht : ContinuousOn (fun s => f s x) I :=
      continuous_slice_time cf hx
    have hd : ∀ s ∈ I, HasDerivAt (fun r => -(window L x * q r x)) (f s x) s := by
      intro s hs
      have hd' := ((H.time s (ha.trans hs.1) x).const_mul (window L x)).neg
      unfold f
      convert hd' using 1 <;> ring
    change window L x * q a x - window L x * q t x =
      ∫ s in Icc a t, f s x
    rw [compact_ftc hat ht hd]
    ring
  rw [hid, ← hswap]
  apply integral_mono_ae hf he
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact transport_space H (ha.trans hs.1) hL

theorem movingBalance_decay {A K : ℝ} {q g h : ℝ → ℝ → ℝ}
    (H : MovingBalance A K q g h) :
    Tendsto (fun t => ∫ x, q t x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [eventually_ge_atTop A] with a ha
    exact hb.trans_le (integral_nonneg (fun x => (H.size a ha x).1))
  · intro ε hε
    let R := 8 * K / ε
    have hR : 0 < R := div_pos (mul_pos (by norm_num) H.constant) hε
    let η := ε / (4 * (1 + 2 * R))
    have hη : 0 < η := by
      unfold η
      positivity
    filter_upwards [eventually_ge_atTop A, H.error η hη] with a ha herr
    have hlim := windowMass_limit (H.mass a ha)
    have hbound : (∫ x, q a x) ≤ 2 * K / R + η + 2 * η * R := by
      apply le_of_tendsto hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (a / R)]
        with L hL hLa
      have hat : a ≤ L * R := (div_le_iff₀ hR).mp hLa
      have ht : 0 < L * R := mul_pos hL hR
      have hw := windowMass_bound hL ht H.constant.le
        (H.continuous_q (L * R) (ha.trans hat)) (H.size (L * R) (ha.trans hat))
      have he := (transport_rectangle H ha hat hL).trans
        (herr (L * R) hat L hL (2 / L) (by positivity))
      have h₁ : 2 * L * (K / (L * R)) = 2 * K / R := by
        field_simp
      have h₂ : 2 / L * (η * (L * R)) = 2 * η * R := by
        field_simp
      rw [h₁] at hw
      rw [h₂] at he
      linarith
    have h₁ : 2 * K / R = ε / 4 := by
      have hK := H.constant
      unfold R
      field_simp
      <;> ring
    have h₂ : η + 2 * η * R = ε / 4 := by
      have hn : 0 < 1 + 2 * R := by positivity
      unfold η
      field_simp
      <;> ring
    linarith

end DiffusionWaves
