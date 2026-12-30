-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxD

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- The logarithmic equation on a free path. -/

lemma nineLogPrimitive {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    {g d : ℝ → ℝ} (hd : IntervalIntegrable d volume a b)
    (hg : ∀ t ∈ Icc a b, g t = g a + ∫ u in a..t, d u)
    (hb : ∀ t ∈ Icc a b, m / 2 ≤ g t ∧ g t ≤ 2 * m) :
    Real.log (g b / m) - Real.log (g a / m) =
      ∫ t in a..b, d t / g t := by
  have ha₀ : 0 < g a := by linarith [(hb a ⟨le_rfl, hab⟩).1]
  have hb₀ : 0 < g b := by linarith [(hb b ⟨hab, le_rfl⟩).1]
  have hlog := ac_comp_sub_eq_integral
    (c := m / 2) (B := 2 * m) (Ψ := Real.log) (Ψ' := fun y => y⁻¹)
    hab (by positivity) (by linarith) hd hg hb
    (by
      intro y hy
      exact Real.hasDerivAt_log (show y ≠ 0 by linarith [hy.1]))
    (by
      apply continuousOn_id.inv₀
      intro y hy
      change y ≠ 0
      linarith [hy.1])
  rw [Real.log_div hb₀.ne' hm.ne', Real.log_div ha₀.ne' hm.ne']
  have he : (fun t => (g t)⁻¹ * d t) = fun t => d t / g t := by
    funext t
    rw [div_eq_mul_inv, mul_comm]
  rw [he] at hlog
  linarith only [hlog]

lemma ninePathPrimitive {p ρ θ α s x r : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀)
    (hs : 0 ≤ s - r) (hx : 0 ≤ x) :
    ∀ᵐ z : Phase ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, ninePath z t ∈ nineSquare s x r) →
      let g := fun t => nineSlice f (ninePath z t) z.2
      let d := fun t => Q (nineSlice f (ninePath z t)) z.2
      let m := maxwellian ρ 0 θ z.2
      IntervalIntegrable d volume a b ∧
      (∀ t ∈ Icc a b, g t = g a + ∫ u in a..t, d u) ∧
      ((∀ t ∈ Icc a b, m / 2 ≤ g t ∧ g t ≤ 2 * m) →
        Real.log (g b / m) - Real.log (g a / m) =
          ∫ t in a..b, d t / g t) := by
  filter_upwards [hf.mild] with z hz
  intro a b hab hpath
  let g := fun t => nineSlice f (ninePath z t) z.2
  let d := fun t => Q (nineSlice f (ninePath z t)) z.2
  have ht (t : ℝ) (h : t ∈ Icc a b) : 0 ≤ t := by
    have h₁ : s - r < t := (hpath t h).1.1
    linarith
  have hy (t : ℝ) (h : t ∈ Icc a b) : 0 < z.1 + t * z.2 0 := by
    have h₁ : x < z.1 + t * z.2 0 := (hpath t h).2.1
    linarith
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hseg (t : ℝ) (h : t ∈ Icc a b) :
      IntervalIntegrable d volume a t ∧
      g t = g a + ∫ u in a..t, d u := by
    exact hz a (ht a ha) t (ht t h) h.1
      (fun u hu => hy u ⟨hu.1.le, hu.2.le.trans h.2⟩)
      (hy a ha).le (hy t h).le
  have hi := (hseg b ⟨hab, le_rfl⟩).1
  have he := fun t h => (hseg t h).2
  exact ⟨hi, he, nineLogPrimitive hab (maxwellian_pos hρ hθ 0 z.2) hi he⟩

lemma nineQuotientBound {p ρ θ R : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ F : NineVel, Measurable F → (∀ v, 0 ≤ F v) →
      NineNear p ρ θ R F →
      ∀ᵐ v ∂nineBall R, |Q F v / F v| ≤ C := by
  obtain ⟨m, hm, hmin⟩ := nineMaxwellianLower hρ hθ hR
  obtain ⟨K, hK, hmax⟩ :=
    maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  let W := fun w : Vec3 => ((R + 1) * (K + 1) ^ 2) * ang w ^ (-(5 : ℝ))
  let L := ∫ w, W w
  have hR₀ : 0 < R := by linarith
  have hL : 0 ≤ L := by
    apply integral_nonneg
    intro w
    change 0 ≤ ((R + 1) * (K + 1) ^ 2) * ang w ^ (-(5 : ℝ))
    have hw := ang_pos w
    positivity
  refine ⟨L / (m / 2), by positivity, ?_⟩
  intro F hF hF₀ hn
  have h6 := nineWeightedSix hp hρ hθ hmax hF₀ hn
  have hy := nineYoungSlice hR (by positivity : 0 < K + 1) hF hF₀ h6
  filter_upwards [hy, ae_restrict_of_ae hn,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hv' hball
  have hvR : ‖v‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  have hlow : m / 2 ≤ F v :=
    (div_le_div_of_nonneg_right (hmin v hvR)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (hv'.2 hvR).1
  have hpos : 0 < F v := by linarith
  have h₁ : 0 ≤ F v * nu F v := hv.1
  have h₂ : F v * nu F v ≤ L := hv.2.1
  have h₃ : 0 ≤ Qplus F F v := hv.2.2.1
  have h₄ : Qplus F F v ≤ L := hv.2.2.2.1
  have hq : |Q F v| ≤ L := by
    unfold Q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right hq hpos.le).trans
    (div_le_div_of_nonneg_left hL (by positivity) hlow)

lemma nineRect {Y : Type} [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    (I : Set ℝ) (J : Set Y) {F : ℝ × Y → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q in I ×ˢ J, F q) = ∫⁻ t in I, ∫⁻ y in J, F (t, y) := by
  change (∫⁻ q, F q ∂(((volume : Measure ℝ).prod (volume : Measure Y)).restrict
    (I ×ˢ J))) = _
  rw [← Measure.prod_restrict]
  exact lintegral_prod _ hF.aemeasurable

lemma nineAbove :
    (volume : Measure Phase).restrict aboveMirror =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Vec3) := by
  have he : aboveMirror = Ioi (0 : ℝ) ×ˢ (univ : Set Vec3) := by
    ext z
    simp [aboveMirror]
  rw [he]
  change ((volume : Measure ℝ).prod (volume : Measure Vec3)).restrict
    (Ioi (0 : ℝ) ×ˢ univ) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

lemma nineLift {s x r A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {u : NinePoint → ℝ} (hu : Measurable u)
    (W : ℝ → ℝ → ℝ≥0∞)
    (hw : ∀ τ ∈ Ioo (s - r) s, ∀ᵐ y ∂(volume.restrict (Ioo x (x + r))),
      ENNReal.ofReal (u (τ, y) ^ 2) ≤ ENNReal.ofReal A * W τ y)
    (hW : (∫⁻ τ in Ioo (s - r) s, ∫⁻ y in Ioo x (x + r), W τ y) ≤
      ENNReal.ofReal B) :
    MemLp u 2 (volume.restrict (nineSquare s x r)) ∧
      nineMass (nineSquare s x r) u ≤ A * B := by
  have hm : Measurable (fun q => ENNReal.ofReal (u q ^ 2)) := by fun_prop
  have hl : (∫⁻ q in nineSquare s x r, ENNReal.ofReal (u q ^ 2)) ≤
      ENNReal.ofReal (A * B) := by
    unfold nineSquare
    rw [nineRect _ _ hm, ENNReal.ofReal_mul hA]
    calc
      _ ≤ ∫⁻ τ in Ioo (s - r) s,
          ENNReal.ofReal A * ∫⁻ y in Ioo x (x + r), W τ y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono_ae (hw τ hτ)
      _ = ENNReal.ofReal A *
          (∫⁻ τ in Ioo (s - r) s, ∫⁻ y in Ioo x (x + r), W τ y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (show 0 ≤ ENNReal.ofReal A from bot_le)
  have hi : Integrable (fun q => u q ^ 2)
      (volume.restrict (nineSquare s x r)) := by
    refine ⟨(show Measurable (fun q => u q ^ 2) by fun_prop).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun q => sq_nonneg (u q))] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).mp hl

lemma nineIntegralMeas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {F : X → Y → ℝ}
    (h : Measurable (fun p : X × Y => F p.1 p.2)) :
    Measurable (fun x => ∫ y, F x y ∂μ) := by
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma nineSliceMeas {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f))
    {X : Type} [MeasurableSpace X] {q : X → NinePoint} {v : X → Vec3}
    (hq : Measurable q) (hv : Measurable v) :
    Measurable (fun a => nineSlice f (q a) (v a)) := by
  exact hf.comp (hq.fst.prodMk (hq.snd.prodMk hv))

lemma nineMomentMeas (ρ θ R : ℝ) {ψ : NineVel} (hψ : Continuous ψ)
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q => nineMoment ρ θ R ψ (nineSlice f q)) := by
  unfold nineMoment
  apply nineIntegralMeas
  apply Measurable.mul (hψ.measurable.comp measurable_snd)
  apply Measurable.log
  apply Measurable.div
  · exact nineSliceMeas hf measurable_fst measurable_snd
  · unfold maxwellian
    fun_prop

lemma nineJointQMeas {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a : NinePoint × Vec3 => Q (nineSlice f a.1) a.2) := by
  unfold Q Qplus nu
  apply Measurable.sub
  · apply nineIntegralMeas
    apply nineIntegralMeas
    apply Measurable.mul (by fun_prop)
    apply Measurable.mul
    · apply nineSliceMeas hf
      · fun_prop
      · unfold vPost
        fun_prop
    · apply nineSliceMeas hf
      · fun_prop
      · unfold wPost
        fun_prop
  · apply Measurable.mul (nineSliceMeas hf measurable_fst measurable_snd)
    apply nineIntegralMeas
    apply Measurable.mul (by fun_prop)
    apply nineSliceMeas hf <;> fun_prop

lemma nineSourceMeas (R : ℝ) {ψ : NineVel} (hψ : Continuous ψ)
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q => nineSource R ψ (nineSlice f q)) := by
  unfold nineSource
  apply nineIntegralMeas
  exact (hψ.measurable.comp measurable_snd).mul
    ((nineJointQMeas hf).div (nineSliceMeas hf measurable_fst measurable_snd))

lemma nineJointAe {s x r R : ℝ} {P : NinePoint × Vec3 → Prop}
    (hm : MeasurableSet {a | P a})
    (h : ∀ t ∈ Ioo (s - r) s, ∀ᵐ y ∂(volume.restrict (Ioo x (x + r))),
      ∀ᵐ v ∂nineBall R, P ((t, y), v)) :
    ∀ᵐ a ∂nineJoint s x r R, P a := by
  classical
  let U := {a | P a}ᶜ
  let Z : NinePoint × Vec3 → ℝ≥0∞ := U.indicator (fun _ => 1)
  have hz : Measurable Z := measurable_const.indicator hm.compl
  have hz' : Measurable (fun q : NinePoint => ∫⁻ v, Z (q, v) ∂nineBall R) :=
    hz.lintegral_prod_right'
  have he : (∫⁻ a, Z a ∂nineJoint s x r R) = 0 := by
    unfold nineJoint
    rw [lintegral_prod _ hz.aemeasurable]
    unfold nineSquare
    rw [nineRect _ _ hz']
    calc
      _ = ∫⁻ _t in Ioo (s - r) s, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        calc
          _ = ∫⁻ _y in Ioo x (x + r), (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            filter_upwards [h t ht] with y hy
            calc
              _ = ∫⁻ _v, (0 : ℝ≥0∞) ∂nineBall R := by
                apply lintegral_congr_ae
                filter_upwards [hy] with v hv
                have hn : ((t, y), v) ∉ U := fun hu => hu hv
                exact Set.indicator_of_notMem hn _
              _ = 0 := lintegral_zero
          _ = 0 := lintegral_zero
      _ = 0 := lintegral_zero
  have hzero := (lintegral_eq_zero_iff hz).mp he
  filter_upwards [hzero] with a ha
  by_contra hn
  have hu : a ∈ U := hn
  change Z a = 0 at ha
  unfold Z at ha
  rw [Set.indicator_of_mem hu] at ha
  exact one_ne_zero ha

lemma nineTestIntegral {s x r R C : ℝ}
    {F : NinePoint × Vec3 → ℝ} (hm : Measurable F)
    (hb : ∀ᵐ a ∂nineJoint s x r R, |F a| ≤ C)
    {ψ : NineVel} (hψ : Continuous ψ)
    {ζ : NinePoint → ℝ} (hζ : Continuous ζ) :
    Integrable (fun a : NinePoint × Vec3 => ψ a.2 * F a * ζ a.1)
      (nineJoint s x r R) ∧
    (∫ a, ψ a.2 * F a * ζ a.1 ∂nineJoint s x r R) =
      ∫ q in nineSquare s x r, (∫ v, ψ v * F (q, v) ∂nineBall R) * ζ q := by
  let D := fun a : NinePoint × Vec3 => |ψ a.2| * C * |ζ a.1|
  have hDc : Continuous D :=
    (((hψ.comp continuous_snd).abs.mul continuous_const).mul
      (hζ.comp continuous_fst).abs)
  have hDi : Integrable D (nineJoint s x r R) := by
    let T := Icc (s - r) s ×ˢ Icc x (x + r)
    have hT : IsCompact T := isCompact_Icc.prod isCompact_Icc
    have hi : IntegrableOn D (T ×ˢ Metric.closedBall (0 : Vec3) R) :=
      hDc.continuousOn.integrableOn_compact
        (hT.prod (isCompact_closedBall _ _))
    unfold nineJoint nineBall
    rw [Measure.prod_restrict]
    apply hi.mono_set
    rintro ⟨q, v⟩ ⟨⟨⟨ha, hb'⟩, ⟨hc, hd⟩⟩, hv⟩
    exact ⟨⟨⟨ha.le, hb'.le⟩, ⟨hc.le, hd.le⟩⟩,
      Metric.ball_subset_closedBall hv⟩
  have hi : Integrable (fun a : NinePoint × Vec3 => ψ a.2 * F a * ζ a.1)
      (nineJoint s x r R) := by
    have hme : Measurable (fun a : NinePoint × Vec3 => ψ a.2 * F a * ζ a.1) :=
      ((hψ.measurable.comp measurable_snd).mul hm).mul
        (hζ.measurable.comp measurable_fst)
    apply hDi.mono' hme.aestronglyMeasurable
    filter_upwards [hb] with a ha
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (abs_nonneg _)
  refine ⟨hi, ?_⟩
  unfold nineJoint at hi ⊢
  rw [integral_prod _ hi]
  simp only [integral_mul_const]

end DiffusionWaves
