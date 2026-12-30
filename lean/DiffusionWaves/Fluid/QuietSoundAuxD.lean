-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietSoundAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace QuietSoundAux

noncomputable section

/-! The cost of the errors, and the wave at the first and at the last time. -/

lemma qsYoung {ε x : ℝ} (hx : 0 < x) (he : ε ^ 2 ≤ x)
    (u d z : ℝ) :
    ε * u * d + u * |z| ≤ x * u ^ 2 + x⁻¹ * z ^ 2 + d ^ 2 := by
  have h1 : 2 * (ε * u * d) ≤ x * u ^ 2 + d ^ 2 := by
    nlinarith [sq_nonneg (ε * u - d), mul_le_mul_of_nonneg_right he (sq_nonneg u)]
  have h2 : 2 * (u * |z|) ≤ x * u ^ 2 + x⁻¹ * z ^ 2 := by
    apply le_of_mul_le_mul_left _ hx
    rw [mul_add, ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx.ne', one_mul]
    nlinarith [sq_nonneg (x * u - |z|), sq_abs z]
  have h3 := mul_nonneg (inv_nonneg.mpr hx.le) (sq_nonneg z)
  linarith [sq_nonneg d]

lemma qsCost {P : FluidPar} {F : Flow} {a b L κ ε r x A B : ℝ}
    {ψ : ℝ → ℝ → ℝ} (hL : 1 ≤ L) (hx : 0 < x) (hε : 0 < ε)
    (hxe : x = r * ε) (he : ε ^ 2 ≤ x)
    (hpos : ∀ s ∈ Icc a b, ∀ y, 0 < ψ s y)
    (hp : ∀ s ∈ Icc a b, qsPoint P F L κ ε s)
    (hu : qsPaid a b (fun s y => ψ s y * F.absU s y ^ 2) A)
    (hst : qsPaid a b (fun s y => ψ s y * dy (F.St P) s y ^ 2) ((B + 1) * x ^ 2))
    (hd : qsPaid a b (fun s y => ψ s y * F.absDU 1 s y ^ 2) x)
    (hsrc : qsPaid a b (fun s y => ψ s y * |F.src s y|) x)
    (hq : qsPaid a b (fun s y => ψ s y * |qsQ F ε s y|) r)
    (hR : qsPaid a b (fun s y => ψ s y * |F.absDR 1 s y|) r)
    (hdq : qsPaid a b (fun s y => |dy ψ s y| * |qsQ F ε s y|) x)
    (hdR : qsPaid a b (fun s y => |dy ψ s y| * |F.absDR 1 s y|) x) :
    qsPaid a b (fun s y =>
      ψ s y * |qsRem P F s y| + |dy ψ s y| * |qsFlux P F s y|)
      (L * (A + B + 7) * x) := by
  have hL0 : 0 ≤ L := by linarith
  have hsum := (((((((hu.scale hx.le).add (hst.scale (inv_nonneg.mpr hx.le))).add hd).add
    hsrc).add (hq.scale hε.le)).add (hR.scale hε.le)).add hdq).add hdR
  refine (hsum.scale hL0).mono ?_ ?_
  · intro s hs y
    have hrem := (hp s hs).rem y
    have hflux := (hp s hs).flux y
    have hy := qsYoung hx he (F.absU s y) (F.absDU 1 s y) (dy (F.St P) s y)
    have hy' := mul_le_mul_of_nonneg_left hy hL0
    have hrem' :
        |qsRem P F s y| ≤ L * (x * F.absU s y ^ 2 +
          x⁻¹ * dy (F.St P) s y ^ 2 + F.absDU 1 s y ^ 2 +
          |F.src s y| + ε * |qsQ F ε s y| + ε * |F.absDR 1 s y|) := by
      linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left hrem' (hpos s hs y).le)
      (mul_le_mul_of_nonneg_left hflux (abs_nonneg (dy ψ s y)))).trans ?_
    exact le_of_eq (by ring)
  · have hi : x⁻¹ * ((B + 1) * x ^ 2) = (B + 1) * x := by
      field_simp
    rw [hi, show ε * r = x by rw [hxe]; ring]
    exact le_of_eq (by ring)

lemma qsGaussian (y z : ℝ) :
    heatOne y z * (1 + |z - y|) ≤
      2 * heatOne (y + 1) z + 2 * heatOne (y - 1) z := by
  have hshift (d : ℝ) (hd : d ^ 2 = 1) (habs : |z - y| = d * (z - y)) :
      heatOne y z * (1 + |z - y|) ≤ 2 * heatOne (y + d) z := by
    have he : 1 + |z - y| ≤ 2 * Real.exp (d * (z - y) / 2 - 1 / 4) := by
      rw [habs]
      linarith [Real.add_one_le_exp (d * (z - y) / 2 - 1 / 4)]
    have heq : -(z - (y + d)) ^ 2 / 4 =
        -(z - y) ^ 2 / 4 + (d * (z - y) / 2 - 1 / 4) := by
      nlinarith
    unfold heatOne
    rw [heq, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ (4 * Real.pi) ^ (-(1 / 2) : ℝ) * Real.exp (-(z - y) ^ 2 / 4))).trans ?_
    exact le_of_eq (by ring)
  by_cases h : 0 ≤ z - y
  · have hs := hshift 1 (by norm_num) (by rw [abs_of_nonneg h]; ring)
    exact hs.trans (le_add_of_nonneg_right (by unfold heatOne; positivity))
  · have hs := hshift (-1) (by norm_num) (by rw [abs_of_neg (lt_of_not_ge h)]; ring)
    rw [← sub_eq_add_neg] at hs
    exact hs.trans (le_add_of_nonneg_left (by unfold heatOne; positivity))

lemma qsInitial {P : FluidPar} {F : Flow} {ψ : ℝ → ℝ → ℝ}
    {C a b y₀ L κ ε x A : ℝ} (hL : 1 ≤ L) (hx : 0 < x) (hA : 0 ≤ A)
    (he : ε * Real.sqrt ε ≤ x) (hab : a ≤ b)
    (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ)
    (hp : qsPoint P F L κ ε a) (hc : Continuous (F.absU a))
    (hu : ∀ y, F.absU a y ≤ C * ε)
    (hs : (∫⁻ y, ENNReal.ofReal (ψ a y * F.absU a y ^ 2)) ≤
      ENNReal.ofReal (8 * (A + 1) * x ^ 2)) :
    |∫ y, ψ a y * qsW P F a y| ≤ L * (8 * (A + 1) + 2) * x := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨hi, hm⟩ := hψ.mass a ha
  have hL0 : 0 ≤ L := by linarith
  have hψc : Continuous (ψ a) := qsSlice hψ.smooth.continuousOn ha
  have hu0 (y : ℝ) : 0 ≤ F.absU a y := by
    unfold Flow.absU
    positivity
  have hiu : Integrable (fun y => ψ a y * F.absU a y ^ 2) volume := by
    apply (hi.mul_const ((C * ε) ^ 2)).mono'
      (hψc.mul (hc.pow 2)).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    change ‖ψ a y * F.absU a y ^ 2‖ ≤ ψ a y * (C * ε) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ.pos a ha y).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu0 y) (hu y) 2)
      (hψ.pos a ha y).le
  have hs' : (∫ y, ψ a y * F.absU a y ^ 2) ≤ 8 * (A + 1) * x ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ 8 * (A + 1) * x ^ 2)).mp
    exact (qsIntegral (Eventually.of_forall fun y =>
      mul_nonneg (hψ.pos a ha y).le (sq_nonneg _))).trans hs
  have hlin (u : ℝ) : u ≤ x⁻¹ * u ^ 2 + x := by
    apply le_of_mul_le_mul_left _ hx
    rw [mul_add, ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx.ne', one_mul]
    nlinarith [sq_nonneg (x - u), sq_nonneg x, sq_nonneg u]
  have hg := (hiu.mul_const (L * x⁻¹)).add (hi.mul_const (2 * L * x))
  have hmaj : ∀ y, ‖ψ a y * qsW P F a y‖ ≤
      ψ a y * F.absU a y ^ 2 * (L * x⁻¹) + ψ a y * (2 * L * x) := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos a ha y)]
    have hw := (hp.start y).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hlin _) he) hL0)
    refine (mul_le_mul_of_nonneg_left hw (hψ.pos a ha y).le).trans ?_
    exact le_of_eq (by ring)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hmaj)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hiu.mul_const (L * x⁻¹)) (hi.mul_const (2 * L * x)),
    integral_mul_const, integral_mul_const, hm]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hs'
    (mul_nonneg hL0 (inv_nonneg.mpr hx.le))) _).trans ?_
  exact le_of_eq (by field_simp)

lemma qsFinal {P : FluidPar} {F : Flow} {ψ : ℝ → ℝ → ℝ}
    {a b y₀ L κ ε x : ℝ} (hL : 1 ≤ L) (hx : 0 < x)
    (he : ε * Real.sqrt ε ≤ x) (hab : a ≤ b)
    (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ)
    (hp : qsPoint P F L κ ε b)
    (hw : Integrable (fun y => ψ b y * qsW P F b y) volume)
    (hmass : ∀ y, Integrable (heatOne y) volume ∧ ∫ z, heatOne y z = 1) :
    |F.rp P b y₀ - ∫ y, ψ b y * qsW P F b y| ≤ 4 * L * x := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨hi, hm⟩ := hψ.mass b hb
  obtain ⟨hi₁, hm₁⟩ := hmass (y₀ + 1)
  obtain ⟨hi₂, hm₂⟩ := hmass (y₀ - 1)
  have hL0 : 0 ≤ L := by linarith
  have hg := ((hi₁.const_mul 2).add (hi₂.const_mul 2)).const_mul (L * x)
  have heq : F.rp P b y₀ - (∫ y, ψ b y * qsW P F b y) =
      ∫ y, (ψ b y * F.rp P b y₀ - ψ b y * qsW P F b y) := by
    rw [integral_sub (hi.mul_const _) hw, integral_mul_const, hm, one_mul]
  have hmaj : ∀ z, ‖ψ b z * F.rp P b y₀ - ψ b z * qsW P F b z‖ ≤
      L * x * (2 * heatOne (y₀ + 1) z + 2 * heatOne (y₀ - 1) z) := by
    intro z
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos b hb z)]
    have h1 := (hp.finish y₀ z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hL0)
        (by positivity : 0 ≤ 1 + |z - y₀|))
    refine (mul_le_mul_of_nonneg_left h1 (hψ.pos b hb z).le).trans ?_
    rw [hψ.final]
    calc
      _ = L * x * (heatOne y₀ z * (1 + |z - y₀|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (qsGaussian y₀ z) (by positivity)
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hmaj)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hi₁.const_mul 2) (hi₂.const_mul 2),
    integral_const_mul, integral_const_mul, hm₁, hm₂]
  exact le_of_eq (by ring)

lemma qsHeatMass (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a)
    (hab : a < b) (y : ℝ) :
    Integrable (heatOne y) volume ∧ ∫ z, heatOne y z = 1 := by
  obtain ⟨ψ, hψ⟩ := qsDensity P hF hTa hab y
  rw [← hψ.final]
  exact hψ.mass b ⟨hab.le, le_rfl⟩

lemma qsTime {Λ ε t b : ℝ} (hΛ : 1 ≤ Λ) (hε : 0 < ε) (he : ε < 1 / 8)
    (hb : b ∈ Icc (t - ε⁻¹) t) :
    0 < Λ * ε ^ (-2 : ℝ) ∧ t - Λ * ε ^ (-2 : ℝ) / 8 < b := by
  have hΛ0 : 0 < Λ := by linarith
  have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg hε.le, Real.rpow_two]
  have hlt : ε⁻¹ < Λ * ε ^ (-2 : ℝ) / 8 := by
    rw [hpow]
    field_simp
    linarith
  exact ⟨by positivity, by linarith [hb.1]⟩

lemma qsScale {Λ ε : ℝ} (hΛ : 1 ≤ Λ) (hε : 0 < ε) :
    (Λ ^ (-(1 / 2) : ℝ)) ^ 2 = Λ⁻¹ ∧
    Λ * ε ^ (-2 : ℝ) * (Λ ^ (-(1 / 2) : ℝ) * ε) ^ 2 = 1 := by
  have hΛ0 : 0 < Λ := by linarith
  have hr : (Λ ^ (-(1 / 2) : ℝ)) ^ 2 = Λ⁻¹ := by
    rw [pow_two, ← Real.rpow_add hΛ0,
      show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  refine ⟨hr, ?_⟩
  rw [mul_pow, hr, Real.rpow_neg hε.le, Real.rpow_two]
  field_simp

lemma qsSmallApply {D c κ A Λ ε t a b y₀ r : ℝ}
    {β ψ q : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hc : qsCont a b q)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ univ))
    (hκ : ∀ s ∈ Icc a b, ∀ y, |β s y| ≤ κ)
    (hψ : BackDensity D c a b y₀ β ψ)
    (he : ∫ s in a..b, ∫ y, ψ s y * β s y ^ 2 ≤ A)
    (ha : a ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8))
    (hb : b ∈ Icc (t - ε⁻¹) t)
    (hq : (∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
      ENNReal.ofReal (A * ε ^ 4)) ∨
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
        ENNReal.ofReal (A * Λ * ε ^ 3))
    (hs : ∀ t : ℝ, ∀ t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4)
        (t - Λ * ε ^ (-2 : ℝ) / 8), ∀ t' ∈ Icc (t - ε⁻¹) t,
        ∀ (bs y₀ : ℝ) (β ψ q : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc t₁ t' ×ˢ univ) →
      (∀ s ∈ Icc t₁ t', ∀ y, |β s y| ≤ κ) → BackDensity D bs t₁ t' y₀ β ψ →
      ∫ s in t₁..t', ∫ y, ψ s y * β s y ^ 2 ≤ A → Measurable (Function.uncurry q) →
        (((∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
            ENNReal.ofReal (A * ε ^ 4)) ∨
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
            ENNReal.ofReal (A * Λ * ε ^ 3)) →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
            ENNReal.ofReal (r * ε) ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤
            ENNReal.ofReal r ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * q s y ^ 2)) ≤
            ENNReal.ofReal (r * ε)) ∧
        ((∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
            ENNReal.ofReal (A * ε ^ 2)) →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
            ENNReal.ofReal r)) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
      ENNReal.ofReal (r * ε) ∧
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤
      ENNReal.ofReal r := by
  let q' := qsExt a b q
  have heq (s : ℝ) (hs' : s ∈ Icc a b) (y : ℝ) : q' s y = q s y :=
    qsExt_eq hs' y
  have hq' : (∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (q' s y ^ 2)) ≤
      ENNReal.ofReal (A * ε ^ 4)) ∨
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (q' s y ^ 2)) ≤
        ENNReal.ofReal (A * Λ * ε ^ 3) := by
    rcases hq with hq | hq
    · left
      intro s hs'
      simpa only [heq s hs'] using hq s hs'
    · right
      refine le_trans (le_of_eq ?_) hq
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
      simp only [heq s hs']
  have h := (hs t a ha b hb c y₀ β ψ q' hβ hκ hψ he (qsExt_meas hab hc)).1 hq'
  constructor
  · refine le_trans (le_of_eq ?_) h.1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    simp only [heq s hs']
  · refine le_trans (le_of_eq ?_) h.2.1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    simp only [heq s hs']

end

end QuietSoundAux

end DiffusionWaves
