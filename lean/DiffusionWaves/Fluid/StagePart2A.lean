-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart1

public import DiffusionWaves.Fluid.Meetings

public import DiffusionWaves.Fluid.Supremum

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

/- Step 2. Products of waves. -/

inductive StageKind
  | grad
  | mixed
  | pure

def stageSign (w : Bool) : ℝ := if w then 1 else -1

namespace StageSlab

def wave (I : StageSlab P C₀) (w : Bool) : ℝ → ℝ → ℝ :=
  if w then I.F.rp P else I.F.rm P

def weight (I : StageSlab P C₀) (w : Bool) (t y : ℝ) : ℝ :=
  Real.exp (-(if w then ∫ x in Iic y, I.z t x ^ 2
    else ∫ x in Ici y, I.z t x ^ 2))

lemma weight_pos (I : StageSlab P C₀) (w : Bool) (t y : ℝ) :
    0 < I.weight w t y := Real.exp_pos _

lemma weight_le_one (I : StageSlab P C₀) (w : Bool) (t y : ℝ) :
    I.weight w t y ≤ 1 := by
  unfold weight
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  split
  · exact integral_nonneg (fun x => sq_nonneg _)
  · exact integral_nonneg (fun x => sq_nonneg _)

lemma weight_lower (I : StageSlab P C₀) {C : ℝ}
    (hs : I.SmoothBound C) {t : ℝ} (ht : t ∈ I.times)
    (w : Bool) (y : ℝ) :
    Real.exp (-C) ≤ I.weight w t y := by
  have hi := (I.z_L2 ht).2
  have h : ∀ s : Set ℝ, MeasurableSet s →
      (∫ x in s, I.z t x ^ 2) ≤ C := by
    intro s hsm
    apply le_trans _ (I.z_mass hs ht)
    rw [← integral_indicator hsm]
    apply integral_mono (hi.indicator hsm) hi
    intro x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, sq_nonneg]
  unfold weight
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  split
  · exact h _ measurableSet_Iic
  · exact h _ measurableSet_Ici

lemma weight_measurable (I : StageSlab P C₀)
    {t : ℝ} (ht : t ∈ I.times) (w : Bool) :
    Measurable (I.weight w t) := by
  have hi := (I.z_L2 ht).2
  have hmono : ∀ s u : Set ℝ, MeasurableSet s → MeasurableSet u → s ⊆ u →
      (∫ x in s, I.z t x ^ 2) ≤ ∫ x in u, I.z t x ^ 2 := by
    intro s u hs hu hsu
    rw [← integral_indicator hs, ← integral_indicator hu]
    apply integral_mono (hi.indicator hs) (hi.indicator hu)
    intro x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsu hx)]
    · by_cases hx' : x ∈ u
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hx', sq_nonneg]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  cases w with
  | false =>
    have h : Antitone (fun y => ∫ x in Ici y, I.z t x ^ 2) := by
      intro a b hab
      exact hmono _ _ measurableSet_Ici measurableSet_Ici (Ici_subset_Ici.mpr hab)
    have he : I.weight false t = fun y => Real.exp (-∫ x in Ici y, I.z t x ^ 2) := by
      funext y
      simp [weight]
    rw [he]
    exact h.measurable.neg.exp
  | true =>
    have h : Monotone (fun y => ∫ x in Iic y, I.z t x ^ 2) := by
      intro a b hab
      exact hmono _ _ measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr hab)
    have he : I.weight true t = fun y => Real.exp (-∫ x in Iic y, I.z t x ^ 2) := by
      funext y
      simp [weight]
    rw [he]
    exact h.measurable.neg.exp

def K (I : StageSlab P C₀) (j : StageKind) (w : Bool) (t : ℝ) : ℝ :=
  ∫ y, I.wave w t y ^ 19 * I.weight w t y *
    (match j with
    | .grad => dy (I.wave (!w)) t y
    | .mixed => I.wave (!w) t y * I.F.S t y
    | .pure => I.wave w t y * I.F.S t y)

def cross (I : StageSlab P C₀) (w : Bool) (t : ℝ) : ℝ :=
  ∫ y, I.wave w t y ^ 18 * dy (I.F.rp P) t y *
    dy (I.F.rm P) t y * I.weight w t y

def reflection (I : StageSlab P C₀) (w : Bool) (t : ℝ) : ℝ :=
  ∫ y, I.wave w t y ^ 19 * dy (I.wave (!w)) t y *
    I.F.S t y * I.weight w t y

def selfTerm (I : StageSlab P C₀) (w : Bool) (t : ℝ) : ℝ :=
  ∫ y, I.wave w t y ^ 19 * dy (I.wave w) t y *
    I.F.S t y * I.weight w t y

def leading (I : StageSlab P C₀) (j : StageKind) (w : Bool) (t : ℝ) : ℝ :=
  match j with
  | .grad => -stageSign w * (38 * Real.sqrt P.γ) * I.cross w t
  | .mixed => stageSign w * (2 * Real.sqrt P.γ) * I.reflection w t
  | .pure => -stageSign w * (20 * Real.sqrt P.γ) * I.selfTerm w t

end StageSlab

namespace StageSetup

def A (B : StageSetup P C₀) := (2 ^ 23 + P.μ₁⁻¹) * Real.exp B.Cs

def coeff (B : StageSetup P C₀) (j : StageKind) (w : Bool) : ℝ :=
  match j with
  | .grad => -stageSign w * B.A *
      (20 * (P.μ₁ - (P.γ - 1) * P.α) / (4 * Real.sqrt P.γ))
  | .mixed => -B.A * (20 / (4 * P.cp))
  | .pure => B.A * (1 / (2 * P.cp))

def correction (B : StageSetup P C₀) (I : StageSlab P C₀)
    (j : StageKind) (w : Bool) (t : ℝ) :=
  B.coeff j w * I.K j w t

def main (B : StageSetup P C₀) (I : StageSlab P C₀)
    (j : StageKind) (w : Bool) (t : ℝ) :=
  B.coeff j w * I.leading j w t

def Expansion (B : StageSetup P C₀) (j : StageKind) (w : Bool)
    (L : ℝ) (I : StageSlab P C₀) : Prop :=
  ∀ t ∈ I.times,
    DifferentiableAt ℝ (I.K j w) t ∧
    |B.coeff j w| * |I.K j w t| ≤ L * (I.X + I.n * I.Y t) ∧
    |B.coeff j w| * |deriv (I.K j w) t - I.leading j w t| ≤ L * I.cost t

end StageSetup

def StageControl (I : StageSlab P C₀) (L : ℝ)
    (f g : ℝ → ℝ) : Prop :=
  ∀ t ∈ I.times,
    DifferentiableAt ℝ f t ∧
    |f t| ≤ L * (I.X + I.n * I.Y t) ∧
    deriv f t ≤ g t + L * I.cost t

lemma stageControl_add {I : StageSlab P C₀} {L M : ℝ}
    {f g u v : ℝ → ℝ} (hf : StageControl I L f g) (hu : StageControl I M u v) :
    StageControl I (L + M) (f + u) (g + v) := by
  intro t ht
  obtain ⟨hfd, hfb, hfe⟩ := hf t ht
  obtain ⟨hud, hub, hue⟩ := hu t ht
  refine ⟨hfd.add hud, ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hfb hub)
  · rw [deriv_add hfd hud, Pi.add_apply, add_mul]
    linarith only [hfe, hue]

lemma stageControl_of_expansion (B : StageSetup P C₀)
    (I : StageSlab P C₀) (j : StageKind) (w : Bool) (L : ℝ)
    (h : B.Expansion j w L I) :
    StageControl I L (B.correction I j w) (B.main I j w) := by
  intro t ht
  obtain ⟨hd, hb, he⟩ := h t ht
  have hder : HasDerivAt (B.correction I j w)
      (B.coeff j w * deriv (I.K j w) t) t := by
    exact hd.hasDerivAt.const_mul _
  refine ⟨hder.differentiableAt, ?_, ?_⟩
  · unfold StageSetup.correction
    rw [abs_mul]
    exact hb
  · rw [hder.deriv]
    unfold StageSetup.main
    rw [← abs_mul, mul_sub] at he
    linarith only [(abs_le.mp he).2]

def stageAmp (P : FluidPar) (x : ℝ) :=
  2 * Real.sqrt P.γ / (P.γ - 1) *
    ((x + 1) ^ ((P.γ - 1) / (2 * P.γ)) - 1)

lemma stage_amp_local (P : FluidPar) :
    ∃ M > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x : ℝ, |x| < r →
      DifferentiableAt ℝ (stageAmp P) x ∧
      |stageAmp P x| ≤ M * |x| ∧ |deriv (stageAmp P) x| ≤ M := by
  let e := (P.γ - 1) / (2 * P.γ)
  let c := 2 * Real.sqrt P.γ / (P.γ - 1)
  let D := fun x : ℝ => c * (e * (x + 1) ^ (e - 1))
  have hd : ∀ x : ℝ, x + 1 ≠ 0 →
      HasDerivAt (stageAmp P) (D x) x := by
    intro x hx
    have hbase : HasDerivAt (fun y : ℝ => y + 1) 1 x :=
      (hasDerivAt_id' x).add_const 1
    have hpow := hbase.rpow_const (show x + 1 ≠ 0 ∨ 1 ≤ e from Or.inl hx)
    have h := (hpow.sub_const 1).const_mul c
    have h' : HasDerivAt (stageAmp P) (c * (1 * e * (x + 1) ^ (e - 1))) x := h
    simpa only [D, one_mul] using h'
  have hD : ContinuousAt D 0 := by
    unfold D
    fun_prop (disch := norm_num)
  let M := |D 0| + 1
  have hM : 0 < M := by unfold M; positivity
  have hM' : |D 0| < M := by unfold M; linarith
  have h₀ := hd 0 (by norm_num)
  have hs : Tendsto (slope (stageAmp P) 0) (𝓝[≠] 0) (𝓝 (D 0)) :=
    hasDerivAt_iff_tendsto_slope.mp h₀
  have hsl : ∀ᶠ x : ℝ in 𝓝[≠] 0, |slope (stageAmp P) 0 x| < M :=
    hs.eventually ((isOpen_lt continuous_abs continuous_const).mem_nhds hM')
  rw [eventually_nhdsWithin_iff] at hsl
  have hder : ∀ᶠ x : ℝ in 𝓝 0, |D x| < M :=
    hD.eventually ((isOpen_lt continuous_abs continuous_const).mem_nhds hM')
  have hadd : ∀ᶠ x : ℝ in 𝓝 0, x + 1 ≠ 0 := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsl.and (hder.and hadd))
  refine ⟨M, hM, r, hr, ?_⟩
  intro x hx
  obtain ⟨hsl', hder', hadd'⟩ := hball (by simpa [Real.dist_eq] using hx)
  have hdx := hd x hadd'
  refine ⟨hdx.differentiableAt, ?_, by rw [hdx.deriv]; exact hder'.le⟩
  have hz : stageAmp P 0 = 0 := by simp [stageAmp]
  by_cases hx₀ : x = 0
  · simp [hx₀, hz]
  · have h := hsl' (show x ∈ ({0} : Set ℝ)ᶜ from hx₀)
    rw [slope_def_field, hz, sub_zero, sub_zero, abs_div] at h
    exact ((div_lt_iff₀ (abs_pos.mpr hx₀)).mp h).le

lemma stage_linear_bound {u v x U M σ : ℝ}
    (hM : 0 ≤ M) (hσ : |σ| = 1) (hu : |u| ≤ U)
    (hx : |x| ≤ U) (hv : |v| ≤ M * |x|) :
    |u + σ * v| ≤ (M + 1) * U := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, hσ, one_mul]
  have h := mul_le_mul_of_nonneg_left hx hM
  linarith only [hu, hv, h]

namespace StageSlab

def Waves (I : StageSlab P C₀) (D : ℝ) : Prop :=
  ∀ t ∈ I.times, ∀ w : Bool,
    Continuous (I.wave w t) ∧ ∀ y : ℝ,
      |I.wave w t y| ≤ D * I.F.absU t y ∧
      |I.wave w t y| ≤ D * I.n ∧
      |dy (I.wave w) t y| ≤ D * I.F.absDU 1 t y

lemma wave_eq (I : StageSlab P C₀) (w : Bool) (t : ℝ) :
    I.wave w t = fun y =>
      I.F.u t y + stageSign w * stageAmp P (I.F.p' t y) := by
  funext y
  cases w <;> simp [wave, stageSign, stageAmp, Flow.rp, Flow.rm, Flow.p'] <;> ring

lemma waves_of_amp (I : StageSlab P C₀) (hC : 1 ≤ C₀)
    {M r : ℝ} (hM : 0 < M)
    (hamp : ∀ x : ℝ, |x| < r →
      DifferentiableAt ℝ (stageAmp P) x ∧
      |stageAmp P x| ≤ M * |x| ∧ |deriv (stageAmp P) x| ≤ M)
    (hn : C₀ * I.n < r) :
    I.Waves ((M + 1) * C₀) := by
  intro t ht w
  have hC₀ : 0 ≤ C₀ := by linarith
  have hσ : |stageSign w| = 1 := by cases w <;> norm_num [stageSign]
  have hu := stage_tame_diff I.h.solves.isOpen I.h.solves.tame_u (I.mem_open ht)
  have hp := stage_tame_diff I.h.solves.isOpen I.h.solves.tame_p (I.mem_open ht)
  have hb : ∀ y : ℝ, |I.F.p' t y| ≤ I.F.absU t y ∧
      |I.F.u t y| ≤ I.F.absU t y := by
    intro y
    unfold Flow.absU
    constructor <;> linarith [abs_nonneg (I.F.p' t y), abs_nonneg (I.F.u t y),
      abs_nonneg (I.F.w₁ t y), abs_nonneg (I.F.w₂ t y), abs_nonneg (I.F.S t y)]
  have ha : ∀ y : ℝ, |I.F.p' t y| < r := by
    intro y
    exact ((hb y).1.trans (I.U_bound hC₀ ht y).1).trans_lt hn
  have hd : ∀ y : ℝ, HasDerivAt (I.wave w t)
      (dy I.F.u t y + stageSign w *
        (deriv (stageAmp P) (I.F.p' t y) * dy I.F.p' t y)) y := by
    intro y
    rw [I.wave_eq]
    exact (hu y).hasDerivAt.add
      (((hamp _ (ha y)).1.hasDerivAt.comp y (hp y).hasDerivAt).const_mul _)
  refine ⟨continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt), ?_⟩
  intro y
  obtain ⟨_, hval, hder⟩ := hamp _ (ha y)
  have huv := hb y
  have hval' : |I.wave w t y| ≤ (M + 1) * I.F.absU t y := by
    rw [I.wave_eq]
    exact stage_linear_bound hM.le hσ huv.2 huv.1 hval
  have hM₁ : 0 ≤ M + 1 := by positivity
  have hD : M + 1 ≤ (M + 1) * C₀ := le_mul_of_one_le_right hM₁ hC
  have hU : 0 ≤ I.F.absU t y := (abs_nonneg _).trans huv.1
  refine ⟨hval'.trans (mul_le_mul_of_nonneg_right hD hU), ?_, ?_⟩
  · apply hval'.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (I.U_bound hC₀ ht y).1 hM₁
  · have hdu : |dy I.F.u t y| ≤ I.F.absDU 1 t y ∧
        |dy I.F.p' t y| ≤ I.F.absDU 1 t y := by
      simp only [Flow.absDU, Function.iterate_one]
      constructor <;> linarith [abs_nonneg (dy I.F.p' t y),
        abs_nonneg (dy I.F.u t y), abs_nonneg (dy I.F.w₁ t y),
        abs_nonneg (dy I.F.w₂ t y), abs_nonneg (dy I.F.S t y)]
    have hdU : 0 ≤ I.F.absDU 1 t y := (abs_nonneg _).trans hdu.1
    have heq : dy (I.wave w) t y = dy I.F.u t y + stageSign w *
        (deriv (stageAmp P) (I.F.p' t y) * dy I.F.p' t y) := (hd y).deriv
    rw [heq]
    apply le_trans _ (mul_le_mul_of_nonneg_right hD hdU)
    apply stage_linear_bound hM.le hσ hdu.1 hdu.2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hder (abs_nonneg _)

end StageSlab

lemma stage_waves (B : StageSetup P C₀) :
    ∃ D > (0 : ℝ), B.Uniform (fun _ I => I.Waves D) := by
  obtain ⟨M, hM, r, hr, hamp⟩ := stage_amp_local P
  have hC : 0 < C₀ := by linarith [B.one]
  refine ⟨(M + 1) * C₀, by positivity, ?_⟩
  unfold StageSetup.Uniform
  filter_upwards [eventually_gt_atTop (C₀ / r),
    eventually_gt_atTop (0 : ℝ)] with L hL hL₀
  intro I _ hn
  apply I.waves_of_amp B.one hM hamp
  have h₁ := (div_lt_iff₀ hr).mp hL
  have h₂ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hn
  have h₃ := mul_lt_mul_of_pos_right h₁ I.n_pos
  have h₄ := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₅ : 0 ≤ r * L * I.n := by
    have := I.n_pos
    positivity
  nlinarith only [h₃, h₄, h₅, hr]

end StageWork

end

end DiffusionWaves
