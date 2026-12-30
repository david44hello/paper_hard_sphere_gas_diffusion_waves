-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetingsPart2

public import DiffusionWaves.Fluid.Smooth

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

def MeetCont (a b : ℝ) (v : MeetField) : Prop :=
  ∀ t ∈ Icc a b, ∀ y, ContinuousAt (Function.uncurry v) (t, y)

def MeetSmooth (I : Set ℝ) (v : MeetField) : Prop :=
  ∀ t ∈ I, ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry v) (t, y)

def MeetL2 (a b : ℝ) (v : MeetField) : Prop :=
  ∃ M : ℝ, ∃ w : MeetField, MeetMass a b w M ∧
    ∀ t ∈ Icc a b, ∀ y, v t y ^ 2 ≤ w t y

lemma MeetCont.slice {a b : ℝ} {v : MeetField}
    (hv : MeetCont a b v) {t : ℝ} (ht : t ∈ Icc a b) :
    Continuous (v t) := by
  rw [continuous_iff_continuousAt]
  intro y
  have he : ContinuousAt (fun x : ℝ => (t, x)) y :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact (hv t ht y).comp he

lemma MeetCont.add {a b : ℝ} {v w : MeetField}
    (hv : MeetCont a b v) (hw : MeetCont a b w) :
    MeetCont a b (fun t y => v t y + w t y) :=
  fun t ht y => (hv t ht y).add (hw t ht y)

lemma MeetCont.mul {a b : ℝ} {v w : MeetField}
    (hv : MeetCont a b v) (hw : MeetCont a b w) :
    MeetCont a b (fun t y => v t y * w t y) :=
  fun t ht y => (hv t ht y).mul (hw t ht y)

lemma MeetCont.abs {a b : ℝ} {v : MeetField}
    (hv : MeetCont a b v) :
    MeetCont a b (fun t y => |v t y|) :=
  fun t ht y => (hv t ht y).abs

lemma MeetCont.square {a b : ℝ} {v : MeetField}
    (hv : MeetCont a b v) : MeetCont a b (meetSq v) :=
  fun t ht y => (hv t ht y).pow 2

lemma MeetSmooth.cont {I : Set ℝ} {v : MeetField} {a b : ℝ}
    (hv : MeetSmooth I v) (hi : Icc a b ⊆ I) : MeetCont a b v :=
  fun t ht y => (hv t (hi ht) y).continuousAt

lemma MeetSmooth.add {I : Set ℝ} {v w : MeetField}
    (hv : MeetSmooth I v) (hw : MeetSmooth I w) :
    MeetSmooth I (fun t y => v t y + w t y) :=
  fun t ht y => (hv t ht y).add (hw t ht y)

lemma MeetSmooth.sub {I : Set ℝ} {v w : MeetField}
    (hv : MeetSmooth I v) (hw : MeetSmooth I w) :
    MeetSmooth I (fun t y => v t y - w t y) :=
  fun t ht y => (hv t ht y).sub (hw t ht y)

lemma MeetSmooth.scale {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) (c : ℝ) :
    MeetSmooth I (fun t y => c * v t y) :=
  fun t ht y => contDiffAt_const.mul (hv t ht y)

lemma meet_partial_y {v : MeetField} {t y : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, y)) :
    HasDerivAt (v t) (fderiv ℝ (Function.uncurry v) (t, y) (0, 1)) y := by
  have he : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  exact hv.hasFDerivAt.comp_hasDerivAt y he

lemma meet_partial_t {v : MeetField} {t y : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, y)) :
    HasDerivAt (fun s => v s y)
      (fderiv ℝ (Function.uncurry v) (t, y) (1, 0)) t := by
  have he : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  exact hv.hasFDerivAt.comp_hasDerivAt t he

lemma MeetSmooth.diff_y {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) {t : ℝ} (ht : t ∈ I) :
    Differentiable ℝ (v t) :=
  fun y => (meet_partial_y
    ((hv t ht y).differentiableAt (by simp))).differentiableAt

lemma MeetSmooth.diff_t {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    DifferentiableAt ℝ (fun s => v s y) t :=
  (meet_partial_t ((hv t ht y).differentiableAt (by simp))).differentiableAt

lemma MeetSmooth.space {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) (ho : IsOpen I) :
    MeetSmooth I (dy v) := by
  intro t ht y
  have hf : ContDiffAt ℝ (⊤ : ℕ∞)
      (fderiv ℝ (Function.uncurry v)) (t, y) :=
    (hv t ht y).fderiv_right (by simp)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (Function.uncurry v) z (0, 1)) (t, y) :=
    hf.clm_apply contDiffAt_const
  refine hc.congr_of_eventuallyEq ?_
  have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, y), z.1 ∈ I :=
    continuous_fst.continuousAt (ho.mem_nhds ht)
  filter_upwards [hn] with z hz
  exact (meet_partial_y
    ((hv z.1 hz z.2).differentiableAt (by simp))).deriv

lemma MeetSmooth.time {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) (ho : IsOpen I) :
    MeetSmooth I (dt v) := by
  intro t ht y
  have hf : ContDiffAt ℝ (⊤ : ℕ∞)
      (fderiv ℝ (Function.uncurry v)) (t, y) :=
    (hv t ht y).fderiv_right (by simp)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (Function.uncurry v) z (1, 0)) (t, y) :=
    hf.clm_apply contDiffAt_const
  refine hc.congr_of_eventuallyEq ?_
  have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, y), z.1 ∈ I :=
    continuous_fst.continuousAt (ho.mem_nhds ht)
  filter_upwards [hn] with z hz
  exact (meet_partial_t
    ((hv z.1 hz z.2).differentiableAt (by simp))).deriv

lemma MeetSmooth.iter_space {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) (ho : IsOpen I) (j : ℕ) :
    MeetSmooth I (dy^[j] v) := by
  induction j with
  | zero => exact hv
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.space ho

lemma MeetSmooth.commute {I : Set ℝ} {v : MeetField}
    (hv : MeetSmooth I v) (ho : IsOpen I)
    {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (dy v) t y = dy (dt v) t y := by
  let V := Function.uncurry v
  let B := fderiv ℝ V
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) B (t, y) :=
    (hv t ht y).fderiv_right (by simp)
  have hb := (hf.differentiableAt (by simp)).hasFDerivAt
  have he₁ : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have he₂ : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have h₁ : HasDerivAt (fun s => B (s, y) (0, 1))
      (fderiv ℝ B (t, y) (1, 0) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      t (hb.comp_hasDerivAt t he₁)
  have h₂ : HasDerivAt (fun x => B (t, x) (1, 0))
      (fderiv ℝ B (t, y) (0, 1) (1, 0)) y :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
      y (hb.comp_hasDerivAt y he₂)
  have hy : (fun s => dy v s y) =ᶠ[𝓝 t] fun s => B (s, y) (0, 1) := by
    filter_upwards [ho.mem_nhds ht] with s hs
    exact (meet_partial_y
      ((hv s hs y).differentiableAt (by simp))).deriv
  have ht' : dt v t =ᶠ[𝓝 y] fun x => B (t, x) (1, 0) :=
    Eventually.of_forall fun x =>
      (meet_partial_t ((hv t ht x).differentiableAt (by simp))).deriv
  unfold dt dy at *
  rw [(h₁.congr_of_eventuallyEq hy).deriv,
    (h₂.congr_of_eventuallyEq ht').deriv]
  exact (hv t ht y).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

lemma _root_.DiffusionWaves.Tame.meet_smooth {I : Set ℝ} {v : MeetField}
    (hv : Tame I v) (ho : IsOpen I) : MeetSmooth I v := by
  intro t ht y
  exact hv.1.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (t, y) ∈ I ×ˢ (univ : Set ℝ) from ⟨ht, mem_univ _⟩))

lemma _root_.DiffusionWaves.Tame.meet_l2 {I : Set ℝ} {v : MeetField} {a b : ℝ}
    (hv : Tame I v) (hi : Icc a b ⊆ I) (m j : ℕ) :
    MeetL2 a b (dt^[m] (dy^[j] v)) := by
  obtain ⟨M, hM⟩ := hv.2 m j (Icc a b) hi isCompact_Icc
  exact ⟨M, meetSq (dt^[m] (dy^[j] v)), hM, fun _ _ _ => le_rfl⟩

lemma MeetMass.add {a b A B : ℝ} {v w : MeetField}
    (hv : MeetMass a b v A) (hw : MeetMass a b w B) :
    MeetMass a b (fun t y => v t y + w t y) (A + B) := by
  intro t ht
  obtain ⟨hi, hA⟩ := hv t ht
  obtain ⟨hj, hB⟩ := hw t ht
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj]
  exact add_le_add hA hB

lemma MeetMass.scale {a b A : ℝ} {v : MeetField}
    (hv : MeetMass a b v A) (c : ℝ) (hc : 0 ≤ c) :
    MeetMass a b (fun t y => c * v t y) (c * A) := by
  intro t ht
  obtain ⟨hi, hA⟩ := hv t ht
  refine ⟨hi.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hA hc

lemma MeetMass.dom {a b A : ℝ} {v w : MeetField}
    (hw : MeetMass a b w A)
    (hc : ∀ t ∈ Icc a b, Continuous (v t))
    (hle : ∀ t ∈ Icc a b, ∀ y, |v t y| ≤ w t y) :
    MeetMass a b v A := by
  intro t ht
  obtain ⟨hi, hA⟩ := hw t ht
  have hv : Integrable (v t) volume := by
    refine hi.mono' (hc t ht).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact hle t ht y
  exact ⟨hv, (integral_mono hv hi fun y =>
    (le_abs_self _).trans (hle t ht y)).trans hA⟩

lemma MeetMass.budget {a b A : ℝ} {v : MeetField}
    (hv : MeetMass a b v A) :
    ∃ D : ℝ, MeetBudget a b v D := by
  exact ⟨∫ _t in a..b, A, fun _ => A, intervalIntegrable_const,
    le_rfl, hv⟩

lemma MeetMass.finite {a b A : ℝ} {v : MeetField}
    (hv : MeetMass a b v A) (hab : a ≤ b) (hc : MeetCont a b v)
    (hn : ∀ t ∈ Icc a b, ∀ y, 0 ≤ v t y) :
    MeetFinite a b v := by
  refine ⟨fun t ht => (hv t ht).1, ?_⟩
  let c : ℝ → ℝ := fun t => max a (min t b)
  have hc₁ : Continuous c :=
    continuous_const.max (continuous_id.min continuous_const)
  have hc₂ : ∀ t, c t ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hc₃ : ∀ t ∈ Icc a b, c t = t := by
    intro t ht
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  have hcont : Continuous (fun z : ℝ × ℝ => v (c z.1) z.2) := by
    rw [continuous_iff_continuousAt]
    intro z
    have he : ContinuousAt (fun p : ℝ × ℝ => (c p.1, p.2)) z :=
      ((hc₁.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (c p.1, p.2)) (hc _ (hc₂ z.1) z.2) he
  have hm : StronglyMeasurable (fun t => ∫ y, v (c t) y) :=
    hcont.stronglyMeasurable.integral_prod_right'
  have hi : IntervalIntegrable (fun _ : ℝ => A) volume a b :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
  have hcl : IntegrableOn (fun t => ∫ y, v (c t) y) (Ioc a b) volume := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hn _ (hc₂ t)))]
      exact (hv _ (hc₂ t)).2
  refine hcl.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change (∫ y, v (c t) y) = ∫ y, v t y
  rw [hc₃ t ⟨ht.1.le, ht.2⟩]

lemma MeetL2.mono {a b : ℝ} {v w : MeetField}
    (hw : MeetL2 a b w)
    (hle : ∀ t ∈ Icc a b, ∀ y, |v t y| ≤ |w t y|) :
    MeetL2 a b v := by
  obtain ⟨M, G, hG, hwG⟩ := hw
  refine ⟨M, G, hG, ?_⟩
  intro t ht y
  refine le_trans ?_ (hwG t ht y)
  have h := mul_self_le_mul_self (abs_nonneg _) (hle t ht y)
  simpa only [← pow_two, sq_abs] using h

lemma MeetL2.abs {a b : ℝ} {v : MeetField}
    (hv : MeetL2 a b v) : MeetL2 a b (fun t y => |v t y|) :=
  hv.mono fun _ _ _ => by rw [abs_abs]

lemma MeetL2.add {a b : ℝ} {v w : MeetField}
    (hv : MeetL2 a b v) (hw : MeetL2 a b w) :
    MeetL2 a b (fun t y => v t y + w t y) := by
  obtain ⟨A, G, hG, hvG⟩ := hv
  obtain ⟨B, H, hH, hwH⟩ := hw
  refine ⟨_, _, (hG.add hH).scale 2 (by norm_num), ?_⟩
  intro t ht y
  change (v t y + w t y) ^ 2 ≤ 2 * (G t y + H t y)
  nlinarith only [hvG t ht y, hwH t ht y, sq_nonneg (v t y - w t y)]

lemma MeetL2.sub {a b : ℝ} {v w : MeetField}
    (hv : MeetL2 a b v) (hw : MeetL2 a b w) :
    MeetL2 a b (fun t y => v t y - w t y) := by
  obtain ⟨A, G, hG, hvG⟩ := hv
  obtain ⟨B, H, hH, hwH⟩ := hw
  refine ⟨_, _, (hG.add hH).scale 2 (by norm_num), ?_⟩
  intro t ht y
  change (v t y - w t y) ^ 2 ≤ 2 * (G t y + H t y)
  nlinarith only [hvG t ht y, hwH t ht y, sq_nonneg (v t y + w t y)]

lemma MeetL2.scale {a b : ℝ} {v : MeetField}
    (hv : MeetL2 a b v) (c : ℝ) :
    MeetL2 a b (fun t y => c * v t y) := by
  obtain ⟨A, G, hG, hvG⟩ := hv
  refine ⟨_, _, hG.scale (c ^ 2) (sq_nonneg _), ?_⟩
  intro t ht y
  change (c * v t y) ^ 2 ≤ c ^ 2 * G t y
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hvG t ht y) (sq_nonneg _)

lemma MeetL2.mass {a b : ℝ} {v : MeetField}
    (hv : MeetL2 a b v) (hc : MeetCont a b v) :
    ∃ M : ℝ, MeetMass a b (meetSq v) M := by
  obtain ⟨M, G, hG, hvG⟩ := hv
  refine ⟨M, hG.dom (fun _ ht => hc.square.slice ht) ?_⟩
  intro t ht y
  change |v t y ^ 2| ≤ G t y
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hvG t ht y

lemma MeetL2.finite {a b : ℝ} {v : MeetField}
    (hv : MeetL2 a b v) (hab : a ≤ b) (hc : MeetCont a b v) :
    MeetFinite a b (meetSq v) := by
  obtain ⟨_, hm⟩ := hv.mass hc
  exact hm.finite hab hc.square fun _ _ _ => sq_nonneg _

lemma meet_sobolev {v : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hd : Continuous (deriv v))
    (hi : Integrable (fun y => v y ^ 2) volume)
    (hj : Integrable (fun y => deriv v y ^ 2) volume) (y : ℝ) :
    v y ^ 2 ≤ 2 * (∫ x, v x ^ 2) + ∫ x, deriv v x ^ 2 := by
  let G := fun x => v x ^ 2 + deriv v x ^ 2
  let H := fun x => -(deriv v x * v x + v x * deriv v x)
  have hG : Integrable G volume := hi.add hj
  have hG₀ : ∀ x, 0 ≤ G x :=
    fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hH : ∀ x, |H x| ≤ G x := by
    intro x
    unfold H G
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (v x - deriv v x)]
    · nlinarith only [sq_nonneg (v x + deriv v x)]
  have hc : Continuous H :=
    ((hd.mul hv.continuous).add (hv.continuous.mul hd)).neg
  have hHi : Integrable H volume := by
    refine hG.mono' hc.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hH x
  have hder : ∀ x, HasDerivAt (fun r => -(v r * v r)) (H x) x :=
    fun x => ((hv x).hasDerivAt.mul (hv x).hasDerivAt).neg
  have hp : ∀ x ∈ Icc y (y + 1), v y ^ 2 - (∫ r, G r) ≤ v x ^ 2 := by
    intro x hx
    have hft : (∫ r in y..x, H r) = -(v x * v x) - -(v y * v y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hder r) hHi.intervalIntegrable
    have hle : (∫ r in y..x, H r) ≤ ∫ r, G r := by
      calc
        _ ≤ ∫ r in y..x, G r :=
          intervalIntegral.integral_mono_on hx.1 hHi.intervalIntegrable
            hG.intervalIntegrable fun r _ => (le_abs_self _).trans (hH r)
        _ ≤ ∫ r, G r := by
          rw [intervalIntegral.integral_of_le hx.1]
          exact setIntegral_le_integral hG (Eventually.of_forall hG₀)
    linarith only [hft, hle]
  have hy : y ≤ y + 1 := by linarith
  have hle : (∫ _r in y..y + 1, v y ^ 2 - (∫ r, G r)) ≤
      ∫ r, v r ^ 2 := by
    calc
      _ ≤ ∫ r in y..y + 1, v r ^ 2 :=
        intervalIntegral.integral_mono_on hy intervalIntegrable_const
          hi.intervalIntegrable hp
      _ ≤ ∫ r, v r ^ 2 := by
        rw [intervalIntegral.integral_of_le hy]
        exact setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show y + 1 - y = 1 by ring, one_mul] at hle
  have he : (∫ r, G r) = (∫ r, v r ^ 2) + ∫ r, deriv v r ^ 2 :=
    integral_add hi hj
  linarith only [hle, he]

lemma meet_abs_fields {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hi : Icc a b ⊆ I) (j : ℕ) :
    (MeetL2 a b (F.absDU j) ∧ MeetCont a b (F.absDU j)) ∧
    (MeetL2 a b (F.absDR j) ∧ MeetCont a b (F.absDR j)) := by
  have ho := h.isOpen
  have hp := h.tame_p.meet_l2 hi 0 j
  have hu := h.tame_u.meet_l2 hi 0 j
  have hw₁ := h.tame_w₁.meet_l2 hi 0 j
  have hw₂ := h.tame_w₂.meet_l2 hi 0 j
  have hs := h.tame_S.meet_l2 hi 0 j
  have hr := h.tame_Ru.meet_l2 hi 0 j
  have hr₁ := h.tame_R₁.meet_l2 hi 0 j
  have hr₂ := h.tame_R₂.meet_l2 hi 0 j
  have hrs := h.tame_RS.meet_l2 hi 0 j
  have cp := ((h.tame_p.meet_smooth ho).iter_space ho j).cont hi
  have cu := ((h.tame_u.meet_smooth ho).iter_space ho j).cont hi
  have cw₁ := ((h.tame_w₁.meet_smooth ho).iter_space ho j).cont hi
  have cw₂ := ((h.tame_w₂.meet_smooth ho).iter_space ho j).cont hi
  have cs := ((h.tame_S.meet_smooth ho).iter_space ho j).cont hi
  have cr := ((h.tame_Ru.meet_smooth ho).iter_space ho j).cont hi
  have cr₁ := ((h.tame_R₁.meet_smooth ho).iter_space ho j).cont hi
  have cr₂ := ((h.tame_R₂.meet_smooth ho).iter_space ho j).cont hi
  have crs := ((h.tame_RS.meet_smooth ho).iter_space ho j).cont hi
  exact ⟨⟨((((hp.abs.add hu.abs).add hw₁.abs).add hw₂.abs).add hs.abs),
    ((((cp.abs.add cu.abs).add cw₁.abs).add cw₂.abs).add cs.abs)⟩,
    ⟨(((hr.abs.add hr₁.abs).add hr₂.abs).add hrs.abs),
      (((cr.abs.add cr₁.abs).add cr₂.abs).add crs.abs)⟩⟩

lemma meet_pressure_smooth {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) :
    MeetSmooth I F.p ∧ ∀ t ∈ I, ∀ y, dy F.p t y = dy F.p' t y := by
  have hp' := h.tame_p.meet_smooth h.isOpen
  have hp : MeetSmooth I F.p := by
    have he : F.p = fun t y => F.p' t y + 1 := by
      funext t y
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact fun t ht y => (hp' t ht y).add contDiffAt_const
  refine ⟨hp, ?_⟩
  intro t ht y
  exact (((hp.diff_y ht y).hasDerivAt.sub_const 1).deriv).symm

lemma meet_entropy_flux_smooth {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) : MeetSmooth I (meetEntropyFlux P F) := by
  have ho := h.isOpen
  have hp := (meet_pressure_smooth h).1
  have hs := (h.tame_S.meet_smooth ho).space ho
  have hr := h.tame_RS.meet_smooth ho
  have hd : MeetSmooth I (fun t y => dy F.p t y / F.p t y) := by
    intro t ht y
    exact ((hp.space ho) t ht y).div (hp t ht y) (h.p_pos t ht y).ne'
  exact ((hs.add hd).scale P.α).add hr

lemma meet_st_smooth {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) : MeetSmooth I (F.St P) :=
  (h.tame_S.meet_smooth h.isOpen).add
    (((h.tame_u.meet_smooth h.isOpen).space h.isOpen).scale P.α)

lemma meet_st_time {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (F.St P) t y = dt F.S t y + P.α * dt (dy F.u) t y := by
  have hs := (h.tame_S.meet_smooth h.isOpen).diff_t ht y
  have hu := ((h.tame_u.meet_smooth h.isOpen).space h.isOpen).diff_t ht y
  exact (hs.hasDerivAt.add (hu.hasDerivAt.const_mul P.α)).deriv

lemma meet_st_space {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dy (F.St P) t y = dy F.S t y + P.α * dy (dy F.u) t y := by
  have hs := (h.tame_S.meet_smooth h.isOpen).diff_y ht y
  have hu := ((h.tame_u.meet_smooth h.isOpen).space h.isOpen).diff_y ht y
  exact (hs.hasDerivAt.add (hu.hasDerivAt.const_mul P.α)).deriv

lemma meet_st_space_two {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dy (dy (F.St P)) t y =
      dy (dy F.S) t y + P.α * dy (dy (dy F.u)) t y := by
  have hs := ((h.tame_S.meet_smooth h.isOpen).space h.isOpen).diff_y ht y
  have hu := (((h.tame_u.meet_smooth h.isOpen).space h.isOpen).space
    h.isOpen).diff_y ht y
  have he : dy (F.St P) t = fun x =>
      dy F.S t x + P.α * dy (dy F.u) t x :=
    funext (meet_st_space h ht)
  change deriv (dy (F.St P) t) y = _
  rw [he]
  exact (hs.hasDerivAt.add (hu.hasDerivAt.const_mul P.α)).deriv

lemma meet_st_flux_identity {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) :
    F.Ft P t = fun y => meetEntropyFlux P F t y +
      P.α * dt F.u t y - P.α * dy (F.St P) t y := by
  funext y
  have hu := ((h.tame_u.meet_smooth h.isOpen).space h.isOpen).diff_y ht y
  have hr := (h.tame_Ru.meet_smooth h.isOpen).diff_y ht y
  have hj : dy (fun s x => P.μ₁ * dy F.u s x + F.Ru s x) t y =
      P.μ₁ * dy (dy F.u) t y + dy F.Ru t y :=
    ((hu.hasDerivAt.const_mul P.μ₁).add hr.hasDerivAt).deriv
  have he := h.eq_u t ht y
  rw [hj] at he
  have he' : dt F.u t y = P.μ₁ * dy (dy F.u) t y + dy F.Ru t y -
      dy F.p t y := by linarith only [he]
  rw [he', meet_st_space h ht y]
  unfold Flow.Ft meetEntropyFlux
  change P.α * ((F.p t y)⁻¹ - 1) * dy F.p t y + F.RS t y +
      P.α * (P.μ₁ - P.α) * dy (dy F.u) t y + P.α * dy F.Ru t y = _
  rw [div_eq_mul_inv]
  ring

lemma meet_st_equation {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) (y : ℝ) :
    dt (F.St P) t y =
      P.α * (dy^[2] (F.St P)) t y + dy (F.Ft P) t y + F.src t y := by
  have ho := h.isOpen
  have hu := h.tame_u.meet_smooth ho
  have hj := (meet_entropy_flux_smooth h).diff_y ht y
  have ht' := (hu.time ho).diff_y ht y
  have hs := ((meet_st_smooth h).space ho).diff_y ht y
  have hf : dy (F.Ft P) t y = dy (meetEntropyFlux P F) t y +
      P.α * dy (dt F.u) t y - P.α * dy (dy (F.St P)) t y := by
    change deriv (F.Ft P t) y = _
    rw [meet_st_flux_identity h ht]
    exact ((hj.hasDerivAt.add (ht'.hasDerivAt.const_mul P.α)).sub
      (hs.hasDerivAt.const_mul P.α)).deriv
  have he : dt F.S t y = dy (meetEntropyFlux P F) t y + F.src t y :=
    h.eq_S t ht y
  rw [meet_st_time h ht y, hu.commute ho ht y, he, hf]
  change _ = P.α * dy (dy (F.St P)) t y + _ + _
  ring

lemma meet_st_l2 {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hi : Icc a b ⊆ I) :
    MeetL2 a b (dy (F.St P)) ∧
    MeetL2 a b (dy (dy (F.St P))) ∧
    MeetL2 a b (dt (F.St P)) ∧
    MeetL2 a b (dy (F.Ft P)) := by
  have hv : MeetL2 a b (dy (F.St P)) := by
    have hl := (h.tame_S.meet_l2 hi 0 1).add
      ((h.tame_u.meet_l2 hi 0 2).scale P.α)
    refine hl.mono ?_
    intro t ht y
    rw [meet_st_space h (hi ht) y]
    exact le_rfl
  have hd : MeetL2 a b (dy (dy (F.St P))) := by
    have hl := (h.tame_S.meet_l2 hi 0 2).add
      ((h.tame_u.meet_l2 hi 0 3).scale P.α)
    refine hl.mono ?_
    intro t ht y
    rw [meet_st_space_two h (hi ht) y]
    exact le_rfl
  have hj : MeetL2 a b (dt (F.St P)) := by
    have hl := (h.tame_S.meet_l2 hi 1 0).add
      ((h.tame_u.meet_l2 hi 1 1).scale P.α)
    refine hl.mono ?_
    intro t ht y
    rw [meet_st_time h (hi ht) y]
    exact le_rfl
  refine ⟨hv, hd, hj, ?_⟩
  have hl := (hj.sub (hd.scale P.α)).sub (h.tame_src.meet_l2 hi 0 0)
  refine hl.mono ?_
  intro t ht y
  change |dy (F.Ft P) t y| ≤
    |dt (F.St P) t y - P.α * dy (dy (F.St P)) t y - F.src t y|
  have he := meet_st_equation h (hi ht) y
  change dt (F.St P) t y =
    P.α * dy (dy (F.St P)) t y + dy (F.Ft P) t y + F.src t y at he
  rw [he, show P.α * dy (dy (F.St P)) t y + dy (F.Ft P) t y +
    F.src t y - P.α * dy (dy (F.St P)) t y - F.src t y =
    dy (F.Ft P) t y by ring]

lemma meet_Ft_cont {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hi : Icc a b ⊆ I) :
    MeetCont a b (dy (F.Ft P)) := by
  have ho := h.isOpen
  have hp := (meet_pressure_smooth h).1
  have hu := h.tame_u.meet_smooth ho
  have hr := h.tame_Ru.meet_smooth ho
  have hs := h.tame_RS.meet_smooth ho
  have hf : MeetSmooth I (F.Ft P) := by
    intro t ht y
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => (F.p z.1 z.2)⁻¹ - 1) (t, y) :=
      ((hp t ht y).inv (h.p_pos t ht y).ne').sub contDiffAt_const
    have h₁ : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => P.α * ((F.p z.1 z.2)⁻¹ - 1) *
          dy F.p z.1 z.2) (t, y) :=
      (contDiffAt_const.mul hinv).mul ((hp.space ho) t ht y)
    have h₂ := ((hu.iter_space ho 2).scale (P.α * (P.μ₁ - P.α))) t ht y
    have h₃ := ((hr.space ho).scale P.α) t ht y
    exact ((h₁.add (hs t ht y)).add h₂).add h₃
  exact (hf.space ho).cont hi

lemma meet_rpow_difference (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    |p ^ ((P.γ - 1) / (2 * P.γ)) - 1| ≤ |p - 1| := by
  have hγ := P.one_lt_γ
  have hg : 0 < P.γ := by linarith
  let q := (P.γ - 1) / (2 * P.γ)
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  have hq' : q ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (by positivity : 0 < 2 * P.γ)).mpr
    linarith
  change |p ^ q - 1| ≤ |p - 1|
  rcases le_total 1 p with h | h
  · have h₁ : 1 ≤ p ^ q := Real.one_le_rpow h hq
    have h₂ : p ^ q ≤ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le h hq'
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub_right h₂ _
  · have h₁ : p ^ q ≤ 1 := by
      simpa using Real.rpow_le_rpow hp.le h hq
    have h₂ : p ≤ p ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp h hq'
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    exact neg_le_neg (sub_le_sub_right h₂ _)

noncomputable def meetRConstant (P : FluidPar) : ℝ :=
  1 + |2 * Real.sqrt P.γ / (P.γ - 1)|

lemma meet_r_bound (P : FluidPar) (F : Flow) {t y : ℝ}
    (hp : 0 < F.p t y) :
    |F.rp P t y| ≤ meetRConstant P * F.absU t y ∧
    |F.rm P t y| ≤ meetRConstant P * F.absU t y := by
  let c := 2 * Real.sqrt P.γ / (P.γ - 1)
  let x := F.p t y ^ ((P.γ - 1) / (2 * P.γ)) - 1
  have hu : |F.u t y| ≤ F.absU t y := by
    unfold Flow.absU
    linarith only [abs_nonneg (F.p' t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  have hp' : |F.p t y - 1| ≤ F.absU t y := by
    unfold Flow.absU Flow.p'
    linarith only [abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  have hx : |x| ≤ F.absU t y := (meet_rpow_difference P hp).trans hp'
  have hc : |F.u t y| + |c * x| ≤ meetRConstant P * F.absU t y := by
    rw [abs_mul]
    change _ ≤ (1 + |c|) * F.absU t y
    linarith only [hu, mul_le_mul_of_nonneg_left hx (abs_nonneg c)]
  exact ⟨(abs_add_le _ _).trans hc, (abs_sub _ _).trans hc⟩

lemma meet_weight_bound (P : FluidPar) (F : Flow) {t y : ℝ}
    (hp : 0 < F.p t y) :
    0 ≤ meetWaveWeight P F t y ∧
    meetWaveWeight P F t y ≤ 2 * meetRConstant P ^ 2 * F.absU t y ^ 2 := by
  obtain ⟨h₁, h₂⟩ := meet_r_bound P F hp
  have h₃ := mul_self_le_mul_self (abs_nonneg _) h₁
  have h₄ := mul_self_le_mul_self (abs_nonneg _) h₂
  change 0 ≤ F.rp P t y ^ 2 + F.rm P t y ^ 2 ∧
    F.rp P t y ^ 2 + F.rm P t y ^ 2 ≤ _
  refine ⟨by positivity, ?_⟩
  nlinarith only [h₃, h₄, sq_abs (F.rp P t y), sq_abs (F.rm P t y)]

lemma meet_weight_cont {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hi : Icc a b ⊆ I) :
    MeetCont a b (meetWaveWeight P F) := by
  intro t ht y
  have hp := ((meet_pressure_smooth h).1 t (hi ht) y).continuousAt
  have hu := ((h.tame_u.meet_smooth h.isOpen) t (hi ht) y).continuousAt
  have hx : ContinuousAt (fun z : ℝ × ℝ =>
      2 * Real.sqrt P.γ / (P.γ - 1) *
        (F.p z.1 z.2 ^ ((P.γ - 1) / (2 * P.γ)) - 1)) (t, y) :=
    continuousAt_const.mul
      ((hp.rpow_const (Or.inl (h.p_pos t (hi ht) y).ne')).sub continuousAt_const)
  exact ((hu.add hx).pow 2).add ((hu.sub hx).pow 2)

lemma meet_weight_uniform {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc t₀ t, ∀ y,
      0 ≤ meetWaveWeight P F s y ∧ meetWaveWeight P F s y ≤ B := by
  let L := |C₀| * N t
  have hn : 0 ≤ N t := h.N₀_pos.le.trans (h.N₀_le t ht)
  refine ⟨2 * meetRConstant P ^ 2 * L ^ 2, by positivity, ?_⟩
  intro s hs y
  have hs' : s ∈ Ico t₀ b := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hs'' : s ∈ Ioo (t₀ - 1) b := ⟨by linarith only [hs.1], hs'.2⟩
  have hu₀ : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
  have hu : F.absU s y ≤ L := by
    refine (h.U_le s hs' y).1.trans ?_
    exact mul_le_mul (le_abs_self C₀) (h.N_mono hs' ht hs.2)
      (h.N₀_pos.le.trans (h.N₀_le s hs')) (abs_nonneg _)
  obtain ⟨h₁, h₂⟩ := meet_weight_bound P F (h.solves.p_pos s hs'' y)
  refine ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact pow_le_pow_left₀ hu₀ hu 2

lemma meet_idle_regular_of_l2 {I : Set ℝ} {a b : ℝ}
    {v j w : MeetField} (ho : IsOpen I) (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hv : MeetSmooth I v) (hj : MeetSmooth I j)
    (hlv : MeetL2 a b v) (hld : MeetL2 a b (dy v))
    (hlj : MeetL2 a b j)
    (hlr : MeetL2 a b (fun t y => dt v t y - dy j t y))
    (hw : MeetCont a b w)
    (hwb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ y,
      0 ≤ w t y ∧ w t y ≤ B) :
    MeetIdleRegular a b v j w := by
  let r := fun t y => dt v t y - dy j t y
  have hc := hv.cont hi
  have hd := (hv.space ho).cont hi
  have hjc := hj.cont hi
  have hrc : MeetCont a b r := ((hv.time ho).sub (hj.space ho)).cont hi
  obtain ⟨A, hA⟩ := hlv.mass hc
  obtain ⟨D, hD⟩ := hld.mass hd
  obtain ⟨J, hJ⟩ := hlj.mass hjc
  obtain ⟨R, hR⟩ := hlr.mass hrc
  obtain ⟨B, hB, hwb⟩ := hwb
  have hsm : MeetSmooth I (meetSq v) :=
    fun t ht y => (hv t ht y).pow 2
  have hsf : MeetSmooth I (meetIdleFlux v j) :=
    fun t ht y => (((hv.scale 2) t ht y).mul (hj t ht y)).neg
  have hflux : MeetMass a b (fun t y => |meetIdleFlux v j t y|) (A + J) := by
    refine (hA.add hJ).dom (fun _ ht => (hsf.cont hi).abs.slice ht) ?_
    intro t ht y
    change abs (abs (-(2 * v t y * j t y))) ≤ v t y ^ 2 + j t y ^ 2
    rw [abs_abs, abs_neg]
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (v t y + j t y)]
    · nlinarith only [sq_nonneg (v t y - j t y)]
  have hm : MeetMass a b (meetSq v * w) (B * A) := by
    refine (hA.scale B hB).dom
      (fun _ ht => (hc.square.mul hw).slice ht) ?_
    intro t ht y
    change |v t y ^ 2 * w t y| ≤ B * v t y ^ 2
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hwb t ht y).1), mul_comm]
    exact mul_le_mul_of_nonneg_right (hwb t ht y).2 (sq_nonneg _)
  have hb : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y, meetSq v t y ≤ C := by
    refine ⟨2 * A + D, ?_⟩
    intro t ht y
    have hs := meet_sobolev (hv.diff_y (hi ht))
      (hd.slice ht) (hA t ht).1 (hD t ht).1 y
    have ha : (∫ x, v t x ^ 2) ≤ A := (hA t ht).2
    have hd' : (∫ x, deriv (v t) x ^ 2) ≤ D := (hD t ht).2
    change v t y ^ 2 ≤ _
    linarith only [hs, ha, hd']
  have hsource : ∀ t ∈ Icc a b,
      Integrable (fun y => |dt (meetSq v) t y +
        dy (meetIdleFlux v j) t y|) volume := by
    intro t ht
    have hs := (((hD.add hJ).add hA).add hR t ht).1
    have hsc := (((hsm.time ho).add (hsf.space ho)).cont hi).abs.slice ht
    refine hs.mono' hsc.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    have hvt := (hv.diff_t (hi ht) y).hasDerivAt
    have hvy := (hv.diff_y (hi ht) y).hasDerivAt
    have hjy := (hj.diff_y (hi ht) y).hasDerivAt
    have he₁ : dt (meetSq v) t y =
        dt v t y * v t y + v t y * dt v t y := by
      unfold dt meetSq
      simp only [pow_two]
      exact (hvt.mul hvt).deriv
    have he₂ : dy (meetIdleFlux v j) t y =
        -(2 * dy v t y * j t y + 2 * v t y * dy j t y) :=
      (((hvy.const_mul 2).mul hjy).neg).deriv
    rw [Real.norm_eq_abs, abs_abs, he₁, he₂]
    change |dt v t y * v t y + v t y * dt v t y +
      -(2 * dy v t y * j t y + 2 * v t y * dy j t y)| ≤
      dy v t y ^ 2 + j t y ^ 2 + v t y ^ 2 +
        (dt v t y - dy j t y) ^ 2
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (dy v t y - j t y),
        sq_nonneg (v t y + (dt v t y - dy j t y))]
    · nlinarith only [sq_nonneg (dy v t y + j t y),
        sq_nonneg (v t y - (dt v t y - dy j t y))]
  refine ⟨?_, fun _ ht y => hv.diff_t (hi ht) y,
    fun _ ht => hv.diff_y (hi ht), fun _ ht => hj.diff_y (hi ht),
    fun t ht => (hJ t ht).1.const_mul 8, ?_⟩
  · exact ⟨fun t ht y => (hsm t (hi ht) y).of_le (by simp),
      fun t ht y => (hsf t (hi ht) y).of_le (by simp),
      fun t ht => (hA t ht).1, hb, hflux.budget, hsource⟩
  · exact hm.finite hab (hc.square.mul hw)
      fun t ht y => mul_nonneg (sq_nonneg _) (hwb t ht y).1

theorem meet_stationary_regular {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow}
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b)
    (hp : ∀ s ∈ Icc t₀ t, ∀ y, 1 / 2 ≤ F.p s y) :
    MeetStationaryRegular P F t₀ t := by
  let I := Ioo (t₀ - 1) b
  have hs : F.Solves P I := h.solves
  have ho := hs.isOpen
  have hi : Icc t₀ t ⊆ I := by
    intro s hs'
    exact ⟨by linarith only [hs'.1], hs'.2.trans_lt ht.2⟩
  have h₀ := meet_abs_fields hs hi 0
  have h₁ := meet_abs_fields hs hi 1
  have h₂ := meet_abs_fields hs hi 2
  have hS := hs.tame_S.meet_smooth ho
  have hSt := meet_st_smooth hs
  have hsrc := hs.tame_src.meet_smooth ho
  have hflux := meet_entropy_flux_smooth hs
  have hw := meet_weight_cont hs hi
  have hwb := meet_weight_uniform h ht
  have hpress := (meet_pressure_smooth hs).2
  have hJ : MeetL2 t₀ t (F.J) := h₁.1.1.add h₀.2.1
  have hj : MeetL2 t₀ t (meetEntropyFlux P F) := by
    refine (hJ.scale (2 * P.α + 1)).mono ?_
    intro s hs' y
    exact (meet_entropy_flux_bound P F s y (hp s hs' y)
      (hpress s (hi hs') y)).2.trans (le_abs_self _)
  have hr : MeetL2 t₀ t (fun s y =>
      dt F.S s y - dy (meetEntropyFlux P F) s y) := by
    refine (hs.tame_src.meet_l2 hi 0 0).mono ?_
    intro s hs' y
    have he : dt F.S s y = dy (meetEntropyFlux P F) s y + F.src s y :=
      hs.eq_S s (hi hs') y
    rw [he, add_sub_cancel_left]
    exact le_rfl
  obtain ⟨hlv, hld, hlt, hlf⟩ := meet_st_l2 hs hi
  have hr' : MeetL2 t₀ t (fun s y =>
      dt (dy (F.St P)) s y - dy (dt (F.St P)) s y) := by
    refine (hs.tame_src.meet_l2 hi 0 0).mono ?_
    intro s hs' y
    rw [hSt.commute ho (hi hs') y, sub_self, abs_zero]
    exact abs_nonneg _
  have hU : MeetL2 t₀ t F.absU := h₀.1.1
  have hcU : MeetCont t₀ t F.absU := h₀.1.2
  obtain ⟨_, hUm⟩ := hU.mass hcU
  refine ⟨meet_idle_regular_of_l2 ho ht.1 hi hS hflux
      (hs.tame_S.meet_l2 hi 0 0) (hs.tame_S.meet_l2 hi 0 1)
      hj hr hw hwb,
    meet_idle_regular_of_l2 ho ht.1 hi (hSt.space ho) (hSt.time ho)
      hlv hld hlt hr' hw hwb,
    fun s hs' => (hUm s hs').1,
    h₁.1.1.finite ht.1 h₁.1.2,
    h₂.1.1.finite ht.1 h₂.1.2,
    h₀.2.1.finite ht.1 h₀.2.2,
    h₁.2.1.finite ht.1 h₁.2.2,
    hld.finite ht.1 (((hSt.space ho).space ho).cont hi),
    hlf.finite ht.1 (meet_Ft_cont hs hi),
    (hs.tame_src.meet_l2 hi 0 0).finite ht.1 (hsrc.cont hi),
    fun s hs' y => hpress s (hi hs') y,
    fun s hs' y => hSt.commute ho (hi hs') y,
    fun s hs' y => meet_st_equation hs (hi hs') y⟩

end MeetWork

end DiffusionWaves
