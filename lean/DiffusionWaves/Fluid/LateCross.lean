-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

public import DiffusionWaves.Fluid.Goursat

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private abbrev WaveFn := ℝ → ℝ → ℝ

private abbrev OnStrip (T t : ℝ) (g : WaveFn) :=
  ContinuousOn (Function.uncurry g) (Icc T t ×ˢ (univ : Set ℝ))

private noncomputable def box (T t a b : ℝ) (g : WaveFn) : ℝ :=
  ∫ s in Icc T t, ∫ y in Icc a b, g s y

private lemma strip_slice {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    {s : ℝ} (hs : s ∈ Icc T t) : Continuous (g s) := by
  apply continuousOn_univ.mp
  exact hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun y _ => ⟨hs, mem_univ y⟩)

private lemma strip_time {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (y : ℝ) : ContinuousOn (fun s => g s y) (Icc T t) := by
  exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun s hs => ⟨hs, mem_univ y⟩)

private lemma strip_int {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (a b : ℝ) :
    Integrable (Function.uncurry g)
      ((volume.restrict (Icc T t)).prod (volume.restrict (Icc a b))) := by
  rw [Measure.prod_restrict]
  have hs : Icc T t ×ˢ Icc a b ⊆ Icc T t ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  exact (hg.mono hs).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma strip_int_outer {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (a b : ℝ) : IntegrableOn (fun s => ∫ y in Icc a b, g s y) (Icc T t) := by
  have hi := strip_int hg a b
  first
  | exact hi.integral_prod_left
  | exact hi.integral_prod_right

private lemma box_mono {T t a b : ℝ} {g h : WaveFn}
    (hg : OnStrip T t g) (hh : OnStrip T t h)
    (hle : ∀ s ∈ Icc T t, ∀ y ∈ Icc a b, g s y ≤ h s y) :
    box T t a b g ≤ box T t a b h := by
  apply setIntegral_mono_on (strip_int_outer hg a b) (strip_int_outer hh a b)
    measurableSet_Icc
  intro s hs
  exact setIntegral_mono_on
    ((strip_slice hg hs).continuousOn.integrableOn_compact isCompact_Icc)
    ((strip_slice hh hs).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (hle s hs)

private lemma box_add {T t : ℝ} (a b : ℝ) {g h : WaveFn}
    (hg : OnStrip T t g) (hh : OnStrip T t h) :
    box T t a b (fun s y => g s y + h s y) =
      box T t a b g + box T t a b h := by
  unfold box
  rw [← integral_add (strip_int_outer hg a b) (strip_int_outer hh a b)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  exact integral_add
    ((strip_slice hg hs).continuousOn.integrableOn_compact isCompact_Icc)
    ((strip_slice hh hs).continuousOn.integrableOn_compact isCompact_Icc)

private lemma box_mul (T t a b k : ℝ) (g : WaveFn) :
    box T t a b (fun s y => k * g s y) = k * box T t a b g := by
  simp only [box, integral_const_mul]

private lemma box_swap {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (a b : ℝ) :
    box T t a b g = ∫ y in Icc a b, ∫ s in Icc T t, g s y := by
  exact integral_integral_swap (strip_int hg a b)

private lemma box_ofReal {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ g s y) (a b : ℝ) :
    ENNReal.ofReal (box T t a b g) =
      ∫⁻ s in Icc T t, ∫⁻ y in Icc a b, ENNReal.ofReal (g s y) := by
  unfold box
  rw [ofReal_integral_eq_lintegral_ofReal (strip_int_outer hg a b)]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ofReal_integral_eq_lintegral_ofReal
      ((strip_slice hg hs).continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall (hn s hs))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact integral_nonneg (fun y => hn s hs y)

private lemma box_budget {T t C : ℝ} {g h : WaveFn} (hg : OnStrip T t g)
    (hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ g s y)
    (hle : ∀ s ∈ Icc T t, ∀ y, g s y ≤ h s y)
    (hC : 0 ≤ C)
    (hb : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (h s y)) ≤ ENNReal.ofReal C)
    (a b : ℝ) : box T t a b g ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [box_ofReal hg hn]
  calc
    _ ≤ ∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (h s y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hle s hs y))).trans
        (setLIntegral_le_lintegral _ _)
    _ ≤ ∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (h s y) :=
      lintegral_mono_set Icc_subset_Ici_self
    _ ≤ _ := hb

private lemma box_exhaust {T t A : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ g s y)
    (hb : ∀ a b : ℝ, a ≤ b → box T t a b g ≤ A) :
    (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (g s y)) ≤ ENNReal.ofReal A := by
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Icc T t)).prod volume
  let f : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (g z.1 z.2)
  have hm : AEMeasurable f μ := by
    have hu : μ = (volume.prod volume).restrict (Icc T t ×ˢ (univ : Set ℝ)) := by
      unfold μ
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hu]
    exact (hg.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).aemeasurable.ennreal_ofReal
  let E : ℕ → Set (ℝ × ℝ) := fun n => univ ×ˢ Icc (-(n : ℝ)) n
  have hE : ∀ n, MeasurableSet (E n) :=
    fun _ => MeasurableSet.univ.prod measurableSet_Icc
  have hmono : Monotone (fun n => (E n).indicator f) := by
    intro m n hmn z
    have hsub : E m ⊆ E n := by
      intro p hp
      have hcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact ⟨hp.1, (neg_le_neg hcast).trans hp.2.1, hp.2.2.trans hcast⟩
    by_cases hz : z ∈ E m
    · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub hz)]
    · simp [Set.indicator_of_notMem hz]
  have heq : f = ⨆ n, (E n).indicator f := by
    funext z
    rw [iSup_apply]
    apply le_antisymm
    · obtain ⟨n, hn'⟩ := exists_nat_gt |z.2|
      have hz : z ∈ E n := ⟨mem_univ _, abs_le.mp hn'.le⟩
      exact le_iSup_of_le n (by rw [Set.indicator_of_mem hz])
    · apply iSup_le
      intro n
      by_cases hz : z ∈ E n <;> simp [hz]
  change (∫⁻ s in Icc T t, ∫⁻ y, f (s, y)) ≤ _
  rw [← lintegral_prod f hm]
  change (∫⁻ z, f z ∂μ) ≤ _
  conv_lhs => rw [heq]
  have hmono' : ∀ᵐ z ∂μ, Monotone (fun n => (E n).indicator f z) :=
    Eventually.of_forall (fun z _ _ hmn => hmono hmn z)
  have hs := lintegral_iSup' (f := fun n => (E n).indicator f)
    (fun n => hm.indicator (hE n)) hmono'
  simp only [iSup_apply] at hs ⊢
  rw [hs]
  apply iSup_le
  intro n
  rw [lintegral_indicator (hE n)]
  have hμ : μ.restrict (E n) =
      (volume.restrict (Icc T t)).prod (volume.restrict (Icc (-(n : ℝ)) n)) := by
    unfold μ E
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ]
  have hm' : AEMeasurable f
      ((volume.restrict (Icc T t)).prod (volume.restrict (Icc (-(n : ℝ)) n))) :=
    (strip_int hg (-(n : ℝ)) n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_prod f hm']
  change (∫⁻ s in Icc T t, ∫⁻ y in Icc (-(n : ℝ)) n, ENNReal.ofReal (g s y)) ≤ _
  rw [← box_ofReal hg hn]
  exact ENNReal.ofReal_le_ofReal
    (hb _ _ (neg_le_self (by positivity : 0 ≤ (n : ℝ))))

private lemma tame_slice {I : Set ℝ} {g : WaveFn} (hg : Tame I g)
    {s : ℝ} (hs : s ∈ I) :
    Continuous (fun y => |g s y|) ∧ Integrable (fun y => |g s y| ^ 2) volume := by
  obtain ⟨B, hB⟩ := hg.2 0 0 {s} (singleton_subset_iff.mpr hs) isCompact_singleton
  have hi := (hB s (mem_singleton s)).1
  constructor
  · apply Continuous.abs
    apply continuousOn_univ.mp
    exact hg.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨hs, mem_univ y⟩)
  · simpa only [Function.iterate_zero, id_eq, sq_abs] using hi

private lemma slice_add {f g : ℝ → ℝ}
    (hf : Continuous f ∧ Integrable (fun y => f y ^ 2) volume)
    (hg : Continuous g ∧ Integrable (fun y => g y ^ 2) volume) :
    Continuous (fun y => f y + g y) ∧
      Integrable (fun y => (f y + g y) ^ 2) volume := by
  refine ⟨hf.1.add hg.1, ?_⟩
  apply ((hf.2.add hg.2).const_mul 2).mono'
    (((hf.1.add hg.1).pow 2).aestronglyMeasurable)
  filter_upwards with y
  change ‖(f y + g y) ^ 2‖ ≤ 2 * (f y ^ 2 + g y ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f y - g y)]

private lemma absU_slice {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) {s : ℝ} (hs : T ≤ s) :
    Integrable (fun y => F.absU s y ^ 2) volume := by
  have h : s ∈ Ioi (T - 1) := by
    show T - 1 < s
    linarith
  exact (slice_add
    (slice_add
      (slice_add
        (slice_add (tame_slice hF.solves.tame_p h) (tame_slice hF.solves.tame_u h))
        (tame_slice hF.solves.tame_w₁ h))
      (tame_slice hF.solves.tame_w₂ h))
    (tame_slice hF.solves.tame_S h)).2

private lemma absU_box {P : FluidPar} {C T t : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) (hT : T ≤ t)
    (hu : OnStrip T t (fun s y => F.absU s y ^ 2)) (a b : ℝ) :
    box T t a b (fun s y => F.absU s y ^ 2) ≤ (t - T) * C := by
  calc
    _ ≤ ∫ _s in Icc T t, C := by
      apply setIntegral_mono_on (strip_int_outer hu a b)
        (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc
      intro s hs
      exact (setIntegral_le_integral (absU_slice hF hs.1)
        (Eventually.of_forall (fun y => sq_nonneg (F.absU s y)))).trans
          (hF.U_sq s hs.1)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hT)]

private noncomputable def diss (F : Flow) (s y : ℝ) : ℝ :=
  (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) ^ 2 + F.absDR 1 s y ^ 2

private noncomputable def meeting (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) +
    F.rp P s y ^ 2 * F.rm P s y ^ 2

private noncomputable def cost (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  diss F s y + meeting P F s y

private lemma diss_nonneg (F : Flow) (s y : ℝ) : 0 ≤ diss F s y := by
  unfold diss
  positivity

private lemma meeting_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ meeting P F s y := by
  unfold meeting
  positivity

private lemma cost_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ cost P F s y :=
  add_nonneg (diss_nonneg F s y) (meeting_nonneg P F s y)

private lemma cost_box {P : FluidPar} {C T t : ℝ} {F : Flow} {Jst : WaveFn}
    (hC : 0 ≤ C) (hF : LateFlow P C T F Jst)
    (hd : OnStrip T t (diss F)) (hm : OnStrip T t (meeting P F)) (a b : ℝ) :
    box T t a b (cost P F) ≤ 2 * C := by
  have h₁ : box T t a b (diss F) ≤ C := by
    apply box_budget hd (fun s _ y => diss_nonneg F s y) _ hC hF.J_total
    intro s hs y
    have hn : 0 ≤ F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y := by
      unfold Flow.absDU Flow.absDR
      positivity
    exact add_le_add_left (pow_le_pow_left₀ hn (hF.J_le s hs.1 y) 2) _
  have h₂ : box T t a b (meeting P F) ≤ C :=
    box_budget hm (fun s _ y => meeting_nonneg P F s y)
      (fun _ _ _ => le_rfl) hC hF.meet a b
  unfold cost
  rw [box_add a b hd hm]
  linarith

private lemma source_le_diss {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hC : 0 ≤ C) (hF : LateFlow P C T F Jst) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    |F.src s y| ≤ C * diss F s y := by
  have h₁ : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  apply (hF.src_le s hs y).trans
  apply mul_le_mul_of_nonneg_left _ hC
  unfold Flow.J diss
  calc
    _ ≤ (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) *
        (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) := by
      apply mul_le_mul <;> linarith
    _ ≤ _ := by rw [← pow_two]; exact le_add_of_nonneg_right (sq_nonneg _)

private lemma product_le_cost (P : FluidPar) (F : Flow) (s y : ℝ) :
    (|F.rp P s y| + |F.rm P s y|) * |F.S s y| * |dy F.u s y| ≤ cost P F s y := by
  have hu : |dy F.u s y| ≤ F.absDU 1 s y := by
    simp only [Flow.absDU, Function.iterate_one]
    linarith [abs_nonneg (dy F.p' s y), abs_nonneg (dy F.w₁ s y),
      abs_nonneg (dy F.w₂ s y), abs_nonneg (dy F.S s y)]
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have hx : |dy F.u s y| ^ 2 ≤ diss F s y := by
    unfold diss
    exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith :
      |dy F.u s y| ≤ F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
  have hxy : (|F.rp P s y| * |F.S s y|) ^ 2 +
      (|F.rm P s y| * |F.S s y|) ^ 2 ≤ meeting P F s y := by
    simp only [mul_pow, sq_abs, meeting]
    nlinarith [mul_nonneg (sq_nonneg (F.rp P s y)) (sq_nonneg (F.rm P s y))]
  unfold cost
  nlinarith [sq_nonneg (|F.rp P s y| * |F.S s y| - |dy F.u s y|),
    sq_nonneg (|F.rm P s y| * |F.S s y| - |dy F.u s y|),
    meeting_nonneg P F s y]

private structure SmoothPair (T t : ℝ) (q f : WaveFn) : Prop where
  cq : OnStrip T t q
  cf : OnStrip T t f
  ctq : OnStrip T t (dt q)
  cyq : OnStrip T t (dy q)
  cyf : OnStrip T t (dy f)
  tq : ∀ s ∈ Icc T t, ∀ y, DifferentiableAt ℝ (fun v => q v y) s
  yq : ∀ s ∈ Icc T t, Differentiable ℝ (q s)
  yf : ∀ s ∈ Icc T t, Differentiable ℝ (f s)

private noncomputable def drift (Ds bs : ℝ) (β q f : WaveFn) (s y : ℝ) : ℝ :=
  (bs + β s y) * q s y - f s y - Ds * dy q s y

private noncomputable def residual (q f : WaveFn) (s y : ℝ) : ℝ :=
  |dt q s y + dy f s y|

private lemma drift_cont {Ds bs T t : ℝ} {β q f : WaveFn}
    (hβ : OnStrip T t β) (h : SmoothPair T t q f) :
    OnStrip T t (drift Ds bs β q f) := by
  exact (((continuousOn_const.add hβ).mul h.cq).sub h.cf).sub
    (continuousOn_const.mul h.cyq)

private lemma residual_cont {T t : ℝ} {q f : WaveFn} (h : SmoothPair T t q f) :
    OnStrip T t (residual q f) := by
  exact (h.ctq.add h.cyf).abs

private noncomputable def cutPrim (a : ℝ) (g : WaveFn) (s y : ℝ) : ℝ :=
  ∫ x in a..y, g s x

private lemma cutPrim_eq (a : ℝ) (g : WaveFn) (s : ℝ) {y : ℝ} (hay : a ≤ y) :
    cutPrim a g s y = ∫ x in Icc a y, g s x := by
  rw [cutPrim, intervalIntegral.integral_of_le hay, integral_Icc_eq_integral_Ioc]

private lemma cutPrim_deriv {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (a : ℝ) {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :
    HasDerivAt (cutPrim a g s) (g s y) y := by
  have hc := strip_slice hg hs
  unfold cutPrim
  apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a y)
  · first
    | exact hc.stronglyMeasurableAtFilter
    | exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
    | exact ⟨univ, univ_mem, hc.stronglyMeasurable⟩
  · exact hc.continuousAt

private lemma cutPrim_cont {T t : ℝ} {g : WaveFn} (hg : OnStrip T t g)
    (a : ℝ) : OnStrip T t (cutPrim a g) := by
  intro p hp
  let l := min a (p.2 - 1)
  let r := max a (p.2 + 1)
  have hsub : Icc T t ×ˢ Icc l r ⊆ Icc T t ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  have hu : UniformContinuousOn (Function.uncurry g) (Icc T t ×ˢ Icc l r) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hg.mono hsub)
  have hc : Continuous (cutPrim a g p.1) :=
    continuous_iff_continuousAt.mpr
      (fun y => (cutPrim_deriv hg a hp.1 y).continuousAt)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let B := |p.2 - a| + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu
    (ε / 2 / B) (by positivity)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := p.2)) (ε / 2) (by positivity)
  refine ⟨min 1 (min δ η), by positivity, ?_⟩
  intro z hz hdist
  rw [Prod.dist_eq] at hdist
  have hx := (max_lt_iff.mp hdist).1
  have hy := (max_lt_iff.mp hdist).2
  have hy₁ : |z.2 - p.2| < 1 := by
    rw [← Real.dist_eq]
    exact hy.trans_le (min_le_left _ _)
  have hxδ : dist z.1 p.1 < δ :=
    hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyη : dist z.2 p.2 < η :=
    hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzB : |z.2 - a| ≤ B := by
    unfold B
    apply abs_le.mpr
    constructor <;> linarith [(abs_lt.mp hy₁).1, (abs_lt.mp hy₁).2,
      le_abs_self (p.2 - a), neg_le_abs (p.2 - a)]
  have hbound : ∀ x ∈ uIcc a z.2,
      ‖g z.1 x - g p.1 x‖ ≤ ε / 2 / B := by
    intro x hxx
    have hzlo : l ≤ z.2 := by
      exact (min_le_right _ _).trans (by linarith [(abs_lt.mp hy₁).1])
    have hzhi : z.2 ≤ r := by
      exact le_trans (by linarith [(abs_lt.mp hy₁).2]) (le_max_right _ _)
    have hx' : x ∈ Icc l r :=
      ⟨(le_min (min_le_left _ _) hzlo).trans hxx.1,
        hxx.2.trans (max_le (le_max_left _ _) hzhi)⟩
    have hzx : (z.1, x) ∈ Icc T t ×ˢ Icc l r := ⟨hz.1, hx'⟩
    have hpx : (p.1, x) ∈ Icc T t ×ˢ Icc l r := ⟨hp.1, hx'⟩
    have hd : dist (z.1, x) (p.1, x) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hxδ hδ
    rw [← dist_eq_norm]
    first
    | exact (hδ' _ hzx _ hpx hd).le
    | exact (hδ' hzx hpx hd).le
  have hdiff : dist (cutPrim a g z.1 z.2) (cutPrim a g p.1 z.2) ≤ ε / 2 := by
    rw [dist_eq_norm, cutPrim, cutPrim,
      ← intervalIntegral.integral_sub
        ((strip_slice hg hz.1).intervalIntegrable _ _)
        ((strip_slice hg hp.1).intervalIntegrable _ _)]
    calc
      _ ≤ ε / 2 / B * |z.2 - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x => g z.1 x - g p.1 x)
          (fun x hx => hbound x ⟨hx.1.le, hx.2⟩)
      _ ≤ ε / 2 / B * B :=
        mul_le_mul_of_nonneg_left hzB (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ hB.ne'
  change dist (cutPrim a g z.1 z.2) (cutPrim a g p.1 p.2) < ε
  apply lt_of_le_of_lt (dist_triangle _ (cutPrim a g p.1 z.2) _)
  have hlast : dist (cutPrim a g p.1 z.2) (cutPrim a g p.1 p.2) < ε / 2 :=
    hη' hyη
  linarith

private lemma closed_ftc {a b : ℝ} {u v : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x) :
    (∫ x in Icc a b, v x) = u b - u a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hu
  · exact fun x hx => (hd x hx).hasDerivWithinAt
  · exact (show ContinuousOn v (uIcc a b) by
      rw [uIcc_of_le hab]
      exact hv).intervalIntegrable

private lemma strip_time_deriv {T t : ℝ} {g : WaveFn} (ht : T < t)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ)) :
    ∃ U : WaveFn, OnStrip T t U ∧ ∀ s ∈ Ioo T t, ∀ y,
      HasDerivAt (fun r => g r y) (U s y) s := by
  let E := Icc T t ×ˢ (univ : Set ℝ)
  have hE : UniqueDiffOn ℝ E :=
    (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  let U : WaveFn := fun s y =>
    fderivWithin ℝ (Function.uncurry g) E (s, y) (1, 0)
  refine ⟨U, ?_, ?_⟩
  · have hf : ContinuousOn (fderivWithin ℝ (Function.uncurry g) E) E := by
      first
      | exact hg.continuousOn_fderivWithin hE (by simp)
      | exact hg.continuousOn_fderivWithin (by simp) hE
    exact hf.clm_apply continuousOn_const
  · intro s hs y
    have hmem : (s, y) ∈ E := ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩
    have hn : E ∈ 𝓝 (s, y) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
    have hf := ((hg.differentiableOn (by simp)) (s, y) hmem).hasFDerivWithinAt
    have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
    exact (hf.hasFDerivAt hn).comp_hasDerivAt s hp

private lemma strip_smooth_slice {T t : ℝ} {g : WaveFn}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Icc T t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc T t) : ContDiff ℝ (⊤ : ℕ∞) (g s) := by
  apply contDiffOn_univ.mp
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨hs, mem_univ y⟩)

private lemma mass_weight {Ds bs T t y₀ M a b s : ℝ} {β ψ : WaveFn}
    (hψ : BackDensity Ds bs T t y₀ β ψ) (hs : s ∈ Icc T t)
    (hab : a ≤ b) {v : ℝ → ℝ} (hv : Continuous v)
    (hm : ∀ y ∈ Icc a b, |v y| ≤ M) :
    |∫ y in Icc a b, ψ s y * v y| ≤ M := by
  have hM := (abs_nonneg _).trans (hm a ⟨le_rfl, hab⟩)
  have hp := strip_slice hψ.smooth.continuousOn hs
  calc
    _ ≤ ∫ y in Icc a b, |ψ s y * v y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Icc a b, ψ s y * M := by
      apply setIntegral_mono_on
        ((hp.mul hv).abs.continuousOn.integrableOn_compact isCompact_Icc)
        ((hψ.mass s hs).1.mul_const M).integrableOn measurableSet_Icc
      intro y hy
      change |ψ s y * v y| ≤ ψ s y * M
      rw [abs_mul, abs_of_pos (hψ.pos s hs y)]
      exact mul_le_mul_of_nonneg_left (hm y hy) (hψ.pos s hs y).le
    _ ≤ ∫ y, ψ s y * M :=
      setIntegral_le_integral ((hψ.mass s hs).1.mul_const M)
        (Eventually.of_forall (fun y => mul_nonneg (hψ.pos s hs y).le hM))
    _ = M := by rw [integral_mul_const, (hψ.mass s hs).2, one_mul]

private noncomputable def timeTerm (a : ℝ) (U ψ q : WaveFn) (s y : ℝ) : ℝ :=
  U s y * cutPrim a q s y + ψ s y * cutPrim a (dt q) s y

private lemma timeTerm_cont {T t : ℝ} {U ψ q f : WaveFn}
    (hU : OnStrip T t U) (hp : OnStrip T t ψ) (h : SmoothPair T t q f)
    (a : ℝ) : OnStrip T t (timeTerm a U ψ q) :=
  (hU.mul (cutPrim_cont h.cq a)).add (hp.mul (cutPrim_cont h.ctq a))

private lemma timeTerm_integral {T t a y : ℝ} {U ψ q f : WaveFn}
    (ht : T < t) (hay : a ≤ y) (hU : OnStrip T t U) (hp : OnStrip T t ψ)
    (hd : ∀ s ∈ Ioo T t, ∀ x, HasDerivAt (fun r => ψ r x) (U s x) s)
    (h : SmoothPair T t q f) :
    (∫ s in Icc T t, timeTerm a U ψ q s y) =
      ψ t y * cutPrim a q t y - ψ T y * cutPrim a q T y := by
  let w : WaveFn := fun s x => U s y * q s x + ψ s y * dt q s x
  have hfix : ∀ g : WaveFn, OnStrip T t g → OnStrip T t (fun s _ => g s y) := by
    intro g hg
    exact hg.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hw : OnStrip T t w :=
    ((hfix U hU).mul h.cq).add ((hfix ψ hp).mul h.ctq)
  have heq : (∫ s in Icc T t, timeTerm a U ψ q s y) = box T t a y w := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change U s y * cutPrim a q s y + ψ s y * cutPrim a (dt q) s y =
      ∫ x in Icc a y, U s y * q s x + ψ s y * dt q s x
    rw [cutPrim_eq a q s hay, cutPrim_eq a (dt q) s hay,
      integral_add
        (((strip_slice h.cq hs).continuousOn.integrableOn_compact
          isCompact_Icc).const_mul (U s y))
        (((strip_slice h.ctq hs).continuousOn.integrableOn_compact
          isCompact_Icc).const_mul (ψ s y)),
      integral_const_mul, integral_const_mul]
  have ht' : t ∈ Icc T t := ⟨ht.le, le_rfl⟩
  have hT' : T ∈ Icc T t := ⟨le_rfl, ht.le⟩
  rw [heq, box_swap hw, cutPrim_eq a q t hay, cutPrim_eq a q T hay,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub
      (((strip_slice h.cq ht').continuousOn.integrableOn_compact
        isCompact_Icc).const_mul (ψ t y))
      (((strip_slice h.cq hT').continuousOn.integrableOn_compact
        isCompact_Icc).const_mul (ψ T y))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  apply closed_ftc (u := fun s => ψ s y * q s x) ht.le
    ((strip_time hp y).mul (strip_time h.cq x)) (strip_time hw x)
  intro s hs
  exact (hd s hs y).mul (h.tq s ⟨hs.1.le, hs.2.le⟩ x).hasDerivAt

private lemma timeTerm_bound {Ds bs T t y₀ M a b : ℝ} {β ψ q f U : WaveFn}
    (ht : T < t) (hab : a ≤ b) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hU : OnStrip T t U)
    (hd : ∀ s ∈ Ioo T t, ∀ x, HasDerivAt (fun r => ψ r x) (U s x) s)
    (h : SmoothPair T t q f)
    (hM : ∀ s ∈ Icc T t, ∀ a b : ℝ, a ≤ b → |∫ y in Icc a b, q s y| ≤ M) :
    |box T t a b (timeTerm a U ψ q)| ≤ 2 * M := by
  have hp : OnStrip T t ψ := hψ.smooth.continuousOn
  have hc := cutPrim_cont h.cq a
  have hv : ∀ s ∈ Icc T t, |∫ y in Icc a b, ψ s y * cutPrim a q s y| ≤ M := by
    intro s hs
    apply mass_weight hψ hs hab (strip_slice hc hs)
    intro y hy
    rw [cutPrim_eq a q s hy.1]
    exact hM s hs a y hy.1
  have ht' : t ∈ Icc T t := ⟨ht.le, le_rfl⟩
  have hT' : T ∈ Icc T t := ⟨le_rfl, ht.le⟩
  have hi : ∀ s ∈ Icc T t,
      IntegrableOn (fun y => ψ s y * cutPrim a q s y) (Icc a b) := by
    intro s hs
    exact ((strip_slice hp hs).mul (strip_slice hc hs)).continuousOn.integrableOn_compact
      isCompact_Icc
  have he : box T t a b (timeTerm a U ψ q) =
      (∫ y in Icc a b, ψ t y * cutPrim a q t y) -
      ∫ y in Icc a b, ψ T y * cutPrim a q T y := by
    rw [box_swap (timeTerm_cont hU hp h a), ← integral_sub (hi t ht') (hi T hT')]
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun y hy => timeTerm_integral ht hy.1 hU hp hd h
  rw [he]
  have h₁ := abs_le.mp (hv t ht')
  have h₂ := abs_le.mp (hv T hT')
  apply abs_le.mpr
  constructor <;> linarith

private noncomputable def current (D v a : ℝ) (β ψ q : WaveFn) (s y : ℝ) : ℝ :=
  ((v + β s y) * ψ s y + D * dy ψ s y) * cutPrim a q s y -
    D * ψ s y * q s y

private lemma current_deriv {Ds bs T t y₀ a s : ℝ} {β ψ q f U : WaveFn}
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hψ : BackDensity Ds bs T t y₀ β ψ) (h : SmoothPair T t q f)
    (hs : s ∈ Ioo T t)
    (hd : ∀ y, HasDerivAt (fun r => ψ r y) (U s y) s) (y : ℝ) :
    HasDerivAt (current Ds bs a β ψ q s)
      (ψ s y * drift Ds bs β q f s y - timeTerm a U ψ q s y +
        ψ s y * (cutPrim a (dt q) s y + f s y)) y := by
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  have hp := strip_smooth_slice hψ.smooth hs'
  have hp' : Differentiable ℝ (ψ s) := hp.differentiable (by simp)
  have hp₂ : Differentiable ℝ (dy ψ s) := by
    have h' : ContDiff ℝ (⊤ : ℕ∞) (deriv (ψ s)) :=
      ContDiff.deriv' (by simpa using hp)
    exact h'.differentiable (by simp)
  let k : ℝ → ℝ := fun x => (bs + β s x) * ψ s x
  have hk : Differentiable ℝ k := by
    intro x
    have hv := (strip_smooth_slice hβ hs').differentiable (by simp) x
    exact (hv.const_add bs).mul (hp' x)
  have hrel : deriv k y + Ds * deriv (dy ψ s) y = -U s y := by
    have he := hψ.eq s hs y
    change deriv (fun r => ψ r y) s + deriv k y + Ds * deriv (dy ψ s) y = 0 at he
    rw [(hd y).deriv] at he
    linarith
  have h₁ := (hk y).hasDerivAt.add ((hp₂ y).hasDerivAt.const_mul Ds)
  rw [hrel] at h₁
  have h₂ := (h₁.mul (cutPrim_deriv h.cq a hs' y)).sub
    (((hp' y).hasDerivAt.const_mul Ds).mul (h.yq s hs' y).hasDerivAt)
  convert h₂ using 1
  · rfl
  · simp only [Pi.add_apply, k, timeTerm, drift, dy]
    ring

private lemma cut_source_bound {T t a b s : ℝ} {q f : WaveFn}
    (h : SmoothPair T t q f) (hs : s ∈ Icc T t)
    (y : ℝ) (hy : y ∈ Icc a b) :
    |cutPrim a (dt q) s y + f s y| ≤
      |f s a| + ∫ x in Icc a b, residual q f s x := by
  have hf : (∫ x in Icc a y, dy f s x) = f s y - f s a := by
    apply closed_ftc hy.1 (strip_slice h.cf hs).continuousOn
      (strip_slice h.cyf hs).continuousOn
    exact fun x _ => (h.yf s hs x).hasDerivAt
  have he : cutPrim a (dt q) s y + f s y =
      f s a + ∫ x in Icc a y, dt q s x + dy f s x := by
    rw [cutPrim_eq a (dt q) s hy.1,
      integral_add
        ((strip_slice h.ctq hs).continuousOn.integrableOn_compact isCompact_Icc)
        ((strip_slice h.cyf hs).continuousOn.integrableOn_compact isCompact_Icc), hf]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (abs_integral_le_integral_abs).trans
  apply setIntegral_mono_set
    ((strip_slice (residual_cont h) hs).continuousOn.integrableOn_compact isCompact_Icc)
  · exact Eventually.of_forall (fun x => abs_nonneg _)
  · exact Eventually.of_forall (fun x hx => ⟨hx.1, hx.2.trans hy.2⟩)

private lemma current_bound {Ds bs T t y₀ M Q k B : ℝ} {β ψ q : WaveFn}
    (hD : 0 < Ds) (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ k)
    (hdec : ∀ s ∈ Icc T t, ∀ y,
      ψ s y + |dy ψ s y| + |(dy^[2] ψ) s y| ≤ B * Real.exp (-|y|))
    (hM : ∀ s ∈ Icc T t, ∀ a b : ℝ, a ≤ b → |∫ y in Icc a b, q s y| ≤ M)
    (hQ : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ Q)
    (a s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) (hay : a ≤ y) :
    |current Ds bs a β ψ q s y| ≤
      (((|bs| + |k|) + Ds) * |M| + Ds * |Q|) * |B| * Real.exp (-|y|) := by
  have hp := hψ.pos s hs y
  have hd := hdec s hs y
  have hB := mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos (-|y|)).le
  have hp' : |ψ s y| ≤ |B| * Real.exp (-|y|) := by
    rw [abs_of_pos hp]
    linarith [abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
  have hd' : |dy ψ s y| ≤ |B| * Real.exp (-|y|) := by
    linarith [abs_nonneg ((dy^[2] ψ) s y)]
  have hm : |cutPrim a q s y| ≤ |M| := by
    rw [cutPrim_eq a q s hay]
    exact (hM s hs a y hay).trans (le_abs_self _)
  have hv : |bs + β s y| ≤ |bs| + |k| :=
    (abs_add_le _ _).trans (add_le_add le_rfl ((hb s hs y).trans (le_abs_self _)))
  have hq := (hQ s hs y).trans (le_abs_self Q)
  have hj : |(bs + β s y) * ψ s y + Ds * dy ψ s y| ≤
      (|bs| + |k|) * (|B| * Real.exp (-|y|)) +
        Ds * (|B| * Real.exp (-|y|)) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hD]
    exact add_le_add (mul_le_mul hv hp' (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hd' hD.le)
  unfold current
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_mul (Ds * ψ s y), abs_mul Ds, abs_of_pos hD]
  calc
    _ ≤ ((|bs| + |k|) * (|B| * Real.exp (-|y|)) +
          Ds * (|B| * Real.exp (-|y|))) * |M| +
          Ds * (|B| * Real.exp (-|y|)) * |Q| := by
      exact add_le_add (mul_le_mul hj hm (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hp' hD.le) hq
          (abs_nonneg _) (by positivity))
    _ = _ := by ring

private lemma space_balance {Ds bs T t y₀ a b s : ℝ} {β ψ q f U : WaveFn}
    (hab : a ≤ b) (hs : s ∈ Ioo T t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hψ : BackDensity Ds bs T t y₀ β ψ) (h : SmoothPair T t q f)
    (hU : OnStrip T t U)
    (hd : ∀ y, HasDerivAt (fun r => ψ r y) (U s y) s) :
    |(∫ y in Icc a b, ψ s y * drift Ds bs β q f s y) -
      ∫ y in Icc a b, timeTerm a U ψ q s y| ≤
      |f s a| + (|current Ds bs a β ψ q s a| + |current Ds bs a β ψ q s b|) +
        ∫ y in Icc a b, residual q f s y := by
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  have hp : OnStrip T t ψ := hψ.smooth.continuousOn
  let X : ℝ → ℝ := fun y => ψ s y * drift Ds bs β q f s y
  let Y := timeTerm a U ψ q s
  let V : ℝ → ℝ := fun y => cutPrim a (dt q) s y + f s y
  let Z : ℝ → ℝ := fun y => ψ s y * V y
  let G := current Ds bs a β ψ q s
  have hx : Continuous X :=
    (strip_slice hp hs').mul (strip_slice (drift_cont hβ.continuousOn h) hs')
  have hy : Continuous Y := strip_slice (timeTerm_cont hU hp h a) hs'
  have hv : Continuous V :=
    (strip_slice (cutPrim_cont h.ctq a) hs').add (strip_slice h.cf hs')
  have hz : Continuous Z := (strip_slice hp hs').mul hv
  have hg : ∀ y, HasDerivAt G (X y - Y y + Z y) y :=
    current_deriv hβ hψ h hs hd
  have hc : Continuous G :=
    continuous_iff_continuousAt.mpr (fun y => (hg y).continuousAt)
  have he : (∫ y in Icc a b, X y - Y y + Z y) = G b - G a :=
    closed_ftc hab hc.continuousOn ((hx.sub hy).add hz).continuousOn
      (fun y _ => hg y)
  have hi : ∀ v : ℝ → ℝ, Continuous v → IntegrableOn v (Icc a b) :=
    fun _ h' => h'.continuousOn.integrableOn_compact isCompact_Icc
  have hxy : IntegrableOn (fun y => X y - Y y) (Icc a b) :=
    hi _ (hx.sub hy)
  rw [integral_add hxy (hi _ hz), integral_sub (hi _ hx) (hi _ hy)] at he
  have hw : |∫ y in Icc a b, Z y| ≤
      |f s a| + ∫ y in Icc a b, residual q f s y :=
    mass_weight hψ hs' hab hv (cut_source_bound h hs')
  change |(∫ y in Icc a b, X y) - ∫ y in Icc a b, Y y| ≤
    |f s a| + (|G a| + |G b|) + ∫ y in Icc a b, residual q f s y
  apply abs_le.mpr
  constructor <;> linarith only [he, (abs_le.mp hw).1, (abs_le.mp hw).2,
    le_abs_self (G a), neg_le_abs (G a), le_abs_self (G b), neg_le_abs (G b)]

private lemma integrate_balance {T t a b M L : ℝ} {X Y R f : WaveFn}
    (ht : T < t) (hX : OnStrip T t X) (hY : OnStrip T t Y)
    (hR : OnStrip T t R) (hf : OnStrip T t f)
    (hM : |box T t a b Y| ≤ 2 * M)
    (hb : ∀ s ∈ Ioo T t,
      |(∫ y in Icc a b, X s y) - ∫ y in Icc a b, Y s y| ≤
        |f s a| + L + ∫ y in Icc a b, R s y) :
    |box T t a b X| ≤ 2 * M + (∫ s in Icc T t, |f s a|) +
      (t - T) * L + box T t a b R := by
  have hi := strip_int_outer hX a b
  have hj := strip_int_outer hY a b
  have hr := strip_int_outer hR a b
  have hf' : IntegrableOn (fun s => |f s a|) (Icc T t) :=
    (strip_time hf a).abs.integrableOn_compact isCompact_Icc
  have hl : IntegrableOn (fun _ : ℝ => L) (Icc T t) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hae : ∀ᵐ s ∂volume.restrict (Icc T t), s ∈ Ioo T t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hdiff : |box T t a b X - box T t a b Y| ≤
      (∫ s in Icc T t, |f s a|) + (t - T) * L + box T t a b R := by
    unfold box
    rw [← integral_sub hi hj]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ s in Icc T t, |f s a| + L + ∫ y in Icc a b, R s y := by
        apply integral_mono_ae (hi.sub hj).abs ((hf'.add hl).add hr)
        filter_upwards [hae] with s hs
        exact hb s hs
      _ = _ := by
        have hfl : IntegrableOn (fun s => |f s a| + L) (Icc T t) := hf'.add hl
        rw [integral_add hfl hr, integral_add hf' hl, setIntegral_const,
          smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2,
    (abs_le.mp hM).1, (abs_le.mp hM).2]

/-- The boundary terms from the primitive with lower endpoint `a`. -/
private lemma primitive_test {Ds bs T t y₀ M : ℝ} {β ψ q f : WaveFn}
    (hT : T < t) (hD : 0 < Ds)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∃ k : ℝ, ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ k)
    (hψ : BackDensity Ds bs T t y₀ β ψ) (h : SmoothPair T t q f)
    (hM : ∀ s ∈ Icc T t, ∀ a b : ℝ, a ≤ b → |∫ y in Icc a b, q s y| ≤ M)
    (hQ : ∃ Q : ℝ, ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ Q) :
    ∃ L ≥ (0 : ℝ), ∀ a b : ℝ, a ≤ b →
      |box T t a b (fun s y => ψ s y * drift Ds bs β q f s y)| ≤
        2 * M + (∫ s in Icc T t, |f s a|) +
        (t - T) * L * (Real.exp (-|a|) + Real.exp (-|b|)) +
        box T t a b (residual q f) := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨B, hdec⟩ := hψ.decay
  obtain ⟨U, hU, hd⟩ := strip_time_deriv hT hψ.smooth
  let L := (((|bs| + |k|) + Ds) * |M| + Ds * |Q|) * |B|
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L, hL, ?_⟩
  intro a b hab
  have hp : OnStrip T t ψ := hψ.smooth.continuousOn
  have hx : OnStrip T t (fun s y => ψ s y * drift Ds bs β q f s y) :=
    hp.mul (drift_cont hβ.continuousOn h)
  have hy := timeTerm_cont hU hp h a
  have hm := timeTerm_bound hT hab hψ hU hd h hM
  have hc : ∀ s ∈ Icc T t, ∀ y, a ≤ y →
      |current Ds bs a β ψ q s y| ≤ L * Real.exp (-|y|) :=
    current_bound hD hψ hk hdec hM hQ a
  rw [mul_assoc (t - T) L]
  apply integrate_balance hT hx hy (residual_cont h) h.cf hm
  intro s hs
  have hs' : s ∈ Icc T t := ⟨hs.1.le, hs.2.le⟩
  apply (space_balance hab hs hβ hψ h hU (hd s hs)).trans
  rw [mul_add]
  exact add_le_add (add_le_add le_rfl
    (add_le_add (hc s hs' a le_rfl) (hc s hs' b hab))) le_rfl

private lemma find_left_endpoint {T t A : ℝ} {f : WaveFn}
    (hf : OnStrip T t f)
    (hb : ∀ a b : ℝ, box T t a b (fun s y => |f s y|) ≤ A)
    (x : ℝ) : ∃ a ≤ x, (∫ s in Icc T t, |f s a|) ≤ 1 := by
  let z := x - (|A| + 1)
  have hz : z ≤ x := by
    unfold z
    linarith [abs_nonneg A]
  by_contra! h
  have hfa : OnStrip T t (fun s y => |f s y|) := hf.abs
  have hi : IntegrableOn (fun y => ∫ s in Icc T t, |f s y|) (Icc z x) := by
    have h' := strip_int hfa z x
    first
    | exact h'.integral_prod_right
    | exact h'.integral_prod_left
  have hh : (∫ _y in Icc z x, (1 : ℝ)) ≤
      ∫ y in Icc z x, ∫ s in Icc T t, |f s y| := by
    apply setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
      hi measurableSet_Icc
    intro y hy
    exact (h y hy.2).le
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hz), mul_one] at hh
  have hh' := hb z x
  rw [box_swap hfa] at hh'
  unfold z at hh hh'
  linarith [le_abs_self A]

private lemma exp_boundary {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ |y|) :
    x * Real.exp (-|y|) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [one_mul]
  linarith [Real.add_one_le_exp |y|]

private lemma q_mass {P : FluidPar} {C T t K : ℝ} {F : Flow} {Jst q : WaveFn}
    (hF : LateFlow P C T F Jst) (hK : 0 ≤ K) (hq : OnStrip T t q)
    (hsize : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ K * F.absU s y ^ 2)
    (s : ℝ) (hs : s ∈ Icc T t) (a b : ℝ) :
    |∫ y in Icc a b, q s y| ≤ K * C := by
  have hi := absU_slice hF hs.1
  calc
    _ ≤ ∫ y in Icc a b, |q s y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Icc a b, K * F.absU s y ^ 2 := by
      apply setIntegral_mono_on
        ((strip_slice hq hs).abs.continuousOn.integrableOn_compact isCompact_Icc)
        (hi.const_mul K).integrableOn measurableSet_Icc
      exact fun y _ => hsize s hs y
    _ ≤ ∫ y, K * F.absU s y ^ 2 :=
      setIntegral_le_integral (hi.const_mul K)
        (Eventually.of_forall (fun y => mul_nonneg hK (sq_nonneg _)))
    _ ≤ K * C := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hF.U_sq s hs.1) hK

private lemma q_uniform {P : FluidPar} {C T t K : ℝ} {F : Flow} {Jst q : WaveFn}
    (hC : 0 ≤ C) (hF : LateFlow P C T F Jst) (hK : 0 ≤ K)
    (hsize : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ K * F.absU s y ^ 2) :
    ∃ Q : ℝ, ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ Q := by
  refine ⟨K * C ^ 2, ?_⟩
  intro s hs y
  have hJ : 0 ≤ Jst s y := by
    apply le_trans _ (hF.J_le s hs.1 y)
    unfold Flow.absDU Flow.absDR
    positivity
  have hp : s ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hF.one_le.trans hs.1) (by norm_num)
  have hu : F.absU s y ≤ C := by
    have h := hF.size s hs.1 y
    have h' := mul_le_mul_of_nonneg_left hp hC
    linarith
  have hu' : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
  exact (hsize s hs y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' hu 2) hK)

private structure CrossingPair (P : FluidPar) (Ds bs T t K c σ : ℝ)
    (F : Flow) (W q f : WaveFn) : Prop where
  smooth : SmoothPair T t q f
  cW : OnStrip T t W
  cU : OnStrip T t (fun s y => F.absU s y ^ 2)
  cdiss : OnStrip T t (diss F)
  cmeet : OnStrip T t (meeting P F)
  W_nonneg : ∀ s ∈ Icc T t, ∀ y, 0 ≤ W s y
  sign : |σ| = 1
  size : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ K * F.absU s y ^ 2
  compare : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ 2 * W s y
  flux : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ K * (F.absU s y ^ 2 + cost P F s y)
  source : ∀ s ∈ Icc T t, ∀ y, residual q f s y ≤ K * cost P F s y
  separation : ∀ s ∈ Icc T t, ∀ y,
    c / 2 * W s y ≤ σ * (bs * q s y - f s y - Ds * dy q s y) + K * cost P F s y

private lemma separation_beta {c σ W q f qy Ds bs β K R : ℝ}
    (hc : 0 < c) (hσ : |σ| = 1) (hW : 0 ≤ W) (hq : |q| ≤ 2 * W)
    (hb : |β| ≤ c / 8)
    (h : c / 2 * W ≤ σ * (bs * q - f - Ds * qy) + K * R) :
    c / 4 * W ≤ σ * ((bs + β) * q - f - Ds * qy) + K * R := by
  have he : |σ * (β * q)| ≤ c / 8 * (2 * W) := by
    rw [abs_mul, hσ, one_mul, abs_mul]
    exact mul_le_mul hb hq (abs_nonneg _) (by positivity)
  have he' := (abs_le.mp he).1
  nlinarith

private lemma flux_budget {P : FluidPar} {C Ds bs T t K c σ : ℝ}
    {F : Flow} {Jst W q f : WaveFn}
    (hC : 0 ≤ C) (hT : T ≤ t) (hK : 0 ≤ K)
    (hF : LateFlow P C T F Jst)
    (h : CrossingPair P Ds bs T t K c σ F W q f) (a b : ℝ) :
    box T t a b (fun s y => |f s y|) ≤ K * ((t - T) * C + 2 * C) := by
  have hr : OnStrip T t (cost P F) := h.cdiss.add h.cmeet
  have hu := h.cU
  have hk : OnStrip T t (fun _ _ => K) := continuousOn_const
  have hsum : OnStrip T t (fun s y => F.absU s y ^ 2 + cost P F s y) :=
    hu.add hr
  have hmul : OnStrip T t (fun s y => K * (F.absU s y ^ 2 + cost P F s y)) :=
    hk.mul hsum
  calc
    _ ≤ box T t a b (fun s y => K * (F.absU s y ^ 2 + cost P F s y)) :=
      box_mono (g := fun s y => |f s y|)
        (h := fun s y => K * (F.absU s y ^ 2 + cost P F s y))
        h.smooth.cf.abs hmul
        (fun s hs y _ => h.flux s hs y)
    _ = K * (box T t a b (fun s y => F.absU s y ^ 2) + box T t a b (cost P F)) := by
      rw [box_mul, box_add a b hu hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (absU_box hF hT hu a b) (cost_box hC hF h.cdiss h.cmeet a b)) hK

private lemma residual_budget {P : FluidPar} {C Ds bs T t K c σ : ℝ}
    {F : Flow} {Jst W q f : WaveFn}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hF : LateFlow P C T F Jst)
    (h : CrossingPair P Ds bs T t K c σ F W q f) (a b : ℝ) :
    box T t a b (residual q f) ≤ K * (2 * C) := by
  have hr : OnStrip T t (cost P F) := h.cdiss.add h.cmeet
  calc
    _ ≤ box T t a b (fun s y => K * cost P F s y) :=
      box_mono (residual_cont h.smooth) (continuousOn_const.mul hr)
        (fun s hs y _ => h.source s hs y)
    _ = K * box T t a b (cost P F) := box_mul _ _ _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (cost_box hC hF h.cdiss h.cmeet a b) hK

private lemma weighted_separation {P : FluidPar} {C Ds bs T t K c σ B y₀ : ℝ}
    {F : Flow} {Jst β ψ W q f : WaveFn}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hF : LateFlow P C T F Jst)
    (hβ : OnStrip T t β) (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ c / 8)
    (hψ : BackDensity Ds bs T t y₀ β ψ) (hsup : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (h : CrossingPair P Ds bs T t K c σ F W q f) (a b : ℝ) :
    c / 4 * box T t a b (fun s y => ψ s y * W s y) ≤
      |box T t a b (fun s y => ψ s y * drift Ds bs β q f s y)| + B * K * (2 * C) := by
  have hp : OnStrip T t ψ := hψ.smooth.continuousOn
  have hd : OnStrip T t (fun s y => ψ s y * drift Ds bs β q f s y) :=
    hp.mul (drift_cont hβ h.smooth)
  have hr : OnStrip T t (cost P F) := h.cdiss.add h.cmeet
  have h₁ : OnStrip T t (fun s y => σ * (ψ s y * drift Ds bs β q f s y)) :=
    continuousOn_const.mul hd
  have h₂ : OnStrip T t (fun s y => B * K * cost P F s y) :=
    continuousOn_const.mul hr
  calc
    _ = box T t a b (fun s y => c / 4 * (ψ s y * W s y)) :=
      (box_mul _ _ _ _ _ _).symm
    _ ≤ box T t a b (fun s y =>
        σ * (ψ s y * drift Ds bs β q f s y) + B * K * cost P F s y) := by
      apply box_mono
        (g := fun s y => c / 4 * (ψ s y * W s y))
        (h := fun s y =>
          σ * (ψ s y * drift Ds bs β q f s y) + B * K * cost P F s y)
        (continuousOn_const.mul (hp.mul h.cW)) (h₁.add h₂)
      intro s hs y _
      have he := separation_beta hc h.sign (h.W_nonneg s hs y) (h.compare s hs y)
        (hb s hs y) (h.separation s hs y)
      have he' := mul_le_mul_of_nonneg_left he (hψ.pos s hs y).le
      have hr' := mul_le_mul_of_nonneg_right (hsup s hs y)
        (mul_nonneg hK (cost_nonneg P F s y))
      unfold drift
      nlinarith
    _ = σ * box T t a b (fun s y => ψ s y * drift Ds bs β q f s y) +
        B * K * box T t a b (cost P F) := by
      rw [box_add a b h₁ h₂, box_mul, box_mul]
    _ ≤ _ := by
      apply add_le_add
      · exact (le_abs_self _).trans (by rw [abs_mul, h.sign, one_mul])
      · exact mul_le_mul_of_nonneg_left (cost_box hC hF h.cdiss h.cmeet a b)
          (mul_nonneg hB hK)

private noncomputable def crossingBound (C K B c : ℝ) : ℝ :=
  (2 * (K * C) + 1 + 2 + K * (2 * C) + B * K * (2 * C)) / (c / 4)

private lemma crossing_box {P : FluidPar} {C Ds bs T t K c σ B y₀ : ℝ}
    {F : Flow} {Jst β ψ W q f : WaveFn}
    (hC : 0 ≤ C) (hD : 0 < Ds) (hT : T < t) (hK : 0 ≤ K)
    (hc : 0 < c) (hB : 0 ≤ B) (hF : LateFlow P C T F Jst)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ c / 8)
    (hψ : BackDensity Ds bs T t y₀ β ψ) (hsup : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (h : CrossingPair P Ds bs T t K c σ F W q f)
    (l r : ℝ) (hlr : l ≤ r) :
    box T t l r (fun s y => ψ s y * W s y) ≤ crossingBound C K B c := by
  obtain ⟨L, hL, htest⟩ := primitive_test hT hD hβ ⟨c / 8, hb⟩ hψ h.smooth
    (M := K * C) (fun s hs a b _ => q_mass hF hK h.smooth.cq h.size s hs a b)
    (q_uniform hC hF hK h.size)
  let X := (t - T) * L
  have hX : 0 ≤ X := mul_nonneg (sub_nonneg.mpr hT.le) hL
  obtain ⟨a, ha, hfa⟩ := find_left_endpoint h.smooth.cf
    (flux_budget hC hT.le hK hF h) (min l (-X))
  let b := max r X
  have hal : a ≤ l := ha.trans (min_le_left _ _)
  have hrb : r ≤ b := le_max_left _ _
  have hab : a ≤ b := hal.trans (hlr.trans hrb)
  have hxa : X ≤ |a| := by
    have ha' := ha.trans (min_le_right _ _)
    linarith [neg_le_abs a]
  have hxb : X ≤ |b| := (le_max_right r X).trans (le_abs_self _)
  have he : (t - T) * L * (Real.exp (-|a|) + Real.exp (-|b|)) ≤ 2 := by
    change X * _ ≤ _
    rw [mul_add]
    linarith [exp_boundary hX hxa, exp_boundary hX hxb]
  have hd := htest a b hab
  have hs := weighted_separation hC hK hc hB hF hβ.continuousOn hb hψ hsup h a b
  have hres := residual_budget hC hK hF h a b
  have hlarge : box T t a b (fun s y => ψ s y * W s y) ≤ crossingBound C K B c := by
    unfold crossingBound
    apply (le_div_iff₀ (by positivity : 0 < c / 4)).mpr
    linarith
  apply le_trans _ hlarge
  have hg : OnStrip T t (fun s y => ψ s y * W s y) :=
    hψ.smooth.continuousOn.mul h.cW
  apply setIntegral_mono_on (strip_int_outer hg l r) (strip_int_outer hg a b)
    measurableSet_Icc
  intro s hs'
  apply setIntegral_mono_set
    ((strip_slice hg hs').continuousOn.integrableOn_compact isCompact_Icc)
  · exact Eventually.of_forall
      (fun y => mul_nonneg (hψ.pos s hs' y).le (h.W_nonneg s hs' y))
  · exact Eventually.of_forall (fun y hy => ⟨hal.trans hy.1, hy.2.trans hrb⟩)

private noncomputable def front (P : FluidPar) (F : Flow) (d : ℝ) (s y : ℝ) : ℝ :=
  if d = 1 then F.rp P s y else -F.rm P s y

private noncomputable def stationary (F : Flow) (s y : ℝ) : ℝ :=
  F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2

private noncomputable def target (P : FluidPar) (F : Flow) (d e : ℝ) (s y : ℝ) : ℝ :=
  front P F d s y ^ 2 + e * stationary F s y

private noncomputable def entropyQ (P : FluidPar) (F : Flow) (η : WaveFn)
    (d e : ℝ) (s y : ℝ) : ℝ :=
  η (front P F d s y) (-front P F (-d) s y) + e * stationary F s y

private lemma target_nonneg (P : FluidPar) (F : Flow) {d e : ℝ} (he : e = 0 ∨ e = 1)
    (s y : ℝ) : 0 ≤ target P F d e s y := by
  unfold target stationary
  rcases he with rfl | rfl <;> positivity

private lemma entropy_algebra {c A a z u v d e f D qy R K : ℝ}
    (hc : 0 < c) (hz : 0 ≤ z)
    (hd : d = 1 ∨ d = -1) (he : e = 0 ∨ e = 1)
    (hA : A ≤ min (1 / 4) (c / 4))
    (hu : |u - a ^ 2| ≤ A * a ^ 2)
    (hv : |v - c * a ^ 2| ≤ A * a ^ 2)
    (hf : |f + D * qy - d * v| ≤ c / 4 * (a ^ 2 + e * z) + K * R) :
    |u + e * z| ≤ 2 * (a ^ 2 + e * z) ∧
      c / 2 * (a ^ 2 + e * z) ≤
        -d * ((-d * e * c) * (u + e * z) - f - D * qy) + K * R := by
  have ha := mul_le_mul_of_nonneg_right (hA.trans (min_le_left _ _)) (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_right (hA.trans (min_le_right _ _)) (sq_nonneg a)
  have hul : 3 / 4 * a ^ 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have huu : u ≤ 5 / 4 * a ^ 2 := by linarith [(abs_le.mp hu).2]
  have hvl : 3 / 4 * c * a ^ 2 ≤ v := by linarith [(abs_le.mp hv).1]
  have hez : 0 ≤ e * z := by rcases he with rfl | rfl <;> positivity
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [sq_nonneg a]
  · have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
    have herr : -(c / 4 * (a ^ 2 + e * z) + K * R) ≤ d * (f + D * qy - d * v) := by
      apply (abs_le.mp _).1
      rw [abs_mul, hd', one_mul]
      exact hf
    have hid : -d * ((-d * e * c) * (u + e * z) - f - D * qy) =
        v + e * c * (u + e * z) + d * (f + D * qy - d * v) := by
      rcases hd with rfl | rfl <;> ring
    rw [hid]
    have hcu := mul_le_mul_of_nonneg_left hul hc.le
    have hcz := mul_nonneg hc.le hz
    have hca := mul_nonneg hc.le (sq_nonneg a)
    rcases he with rfl | rfl <;> nlinarith

/-- Flux after moving the differentiated viscous terms to the left. -/
private structure EntropyLaw (P : FluidPar) (Ds T t K ρ A d e : ℝ)
    (F : Flow) (η ξ f : WaveFn) : Prop where
  smooth : SmoothPair T t (entropyQ P F η d e) f
  cW : OnStrip T t (target P F d e)
  cU : OnStrip T t (fun s y => F.absU s y ^ 2)
  cdiss : OnStrip T t (diss F)
  cmeet : OnStrip T t (meeting P F)
  inside : ∀ s ∈ Icc T t, ∀ y,
    front P F d s y ∈ Ioo (-ρ) ρ ∧ -front P F (-d) s y ∈ Ioo (-ρ) ρ
  small : ∀ s ∈ Icc T t, ∀ y,
    A * (|front P F d s y| + |-front P F (-d) s y|) ≤
      min (1 / 4) (Real.sqrt P.γ / 4)
  size : ∀ s ∈ Icc T t, ∀ y, |entropyQ P F η d e s y| ≤ K * F.absU s y ^ 2
  flux : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ K * (F.absU s y ^ 2 + cost P F s y)
  source : ∀ s ∈ Icc T t, ∀ y,
    residual (entropyQ P F η d e) f s y ≤ K * cost P F s y
  correction : ∀ s ∈ Icc T t, ∀ y,
    |f s y + Ds * dy (entropyQ P F η d e) s y -
      d * ξ (front P F d s y) (-front P F (-d) s y)| ≤
      Real.sqrt P.γ / 4 * target P F d e s y + K * cost P F s y

private lemma pressure_power {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    |p ^ r - 1| ≤ |p - 1| := by
  rcases le_total 1 p with h | h
  · have h₁ := Real.one_le_rpow h hr
    have h₂ : p ^ r ≤ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le h hr'
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have h₁ := Real.rpow_le_one hp.le h hr
    have h₂ : p ≤ p ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp h hr'
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

private lemma front_control (P : FluidPar) :
    ∃ L ≥ (1 : ℝ), ∀ (F : Flow) (s y d : ℝ), 0 < F.p s y →
      |front P F d s y| + |-front P F (-d) s y| ≤ L * F.absU s y := by
  let k := 2 * Real.sqrt P.γ / (P.γ - 1)
  have hγ := P.one_lt_γ
  have hγ' : 0 < P.γ := by linarith
  have hk : 0 ≤ k := by
    unfold k
    exact div_nonneg (by positivity) (by linarith)
  refine ⟨2 * (1 + k), by linarith, ?_⟩
  intro F s y d hp
  let r := (P.γ - 1) / (2 * P.γ)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by positivity)
  have hr' : r ≤ 1 := by
    unfold r
    apply (div_le_iff₀ (by positivity : 0 < 2 * P.γ)).mpr
    linarith
  have hu : |F.u s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hp' : |F.p s y ^ r - 1| ≤ F.absU s y := by
    apply (pressure_power hp hr hr').trans
    change |F.p' s y| ≤ F.absU s y
    unfold Flow.absU
    linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hm : |k * (F.p s y ^ r - 1)| ≤ k * F.absU s y := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hp' hk
  have hfront : ∀ d', |front P F d' s y| ≤ (1 + k) * F.absU s y := by
    intro d'
    unfold front
    split
    · change |F.u s y + k * (F.p s y ^ r - 1)| ≤ _
      apply (abs_add_le _ _).trans
      linarith
    · rw [abs_neg]
      change |F.u s y - k * (F.p s y ^ r - 1)| ≤ _
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linarith
  rw [abs_neg]
  linarith [hfront d, hfront (-d)]

private lemma stationary_control (F : Flow) (s y : ℝ) :
    stationary F s y ≤ 3 * F.absU s y ^ 2 := by
  have hs : |F.S s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have hw : |F.w₁ s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hv : |F.w₂ s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.S s y)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h₁ h₂ h₃
  unfold stationary
  linarith

private lemma late_small {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ T₀ ≥ (1 : ℝ), ∀ s ≥ T₀, C * s ^ (-(1 / 4) : ℝ) ≤ ε := by
  have hC' : 0 < C := by linarith
  refine ⟨max 1 ((C / ε) ^ 4), le_max_left _ _, ?_⟩
  intro s hs
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
  have hx : (C / ε) ^ 4 ≤ s := (le_max_right _ _).trans hs
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (C / ε) ^ 4) hx
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ C / ε)] at hr
  norm_num at hr
  rw [Real.rpow_neg hs'.le, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity : 0 < s ^ (1 / 4 : ℝ))]
  have he := (div_le_iff₀ hε).mp hr
  linarith

private lemma entropy_values {L a v u x z e d c A U : ℝ}
    (hc : 0 < c) (hd : d = 1 ∨ d = -1) (he : e = 0 ∨ e = 1)
    (hz : 0 ≤ z) (hz' : z ≤ 3 * U ^ 2)
    (hL : |a| + |v| ≤ L * U) (hA : A * (|a| + |v|) ≤ 1)
    (hu : |u - a ^ 2| ≤ A * (|a| + |v|) ^ 3)
    (hx : |x - c * a ^ 2| ≤ A * (|a| + |v|) ^ 3) :
    |u + e * z| ≤ (2 * L ^ 2 + 3) * U ^ 2 ∧
    |d * x| ≤ (c + 1) * L ^ 2 * U ^ 2 ∧
    a ^ 2 + e * z ≤ (L ^ 2 + 3) * U ^ 2 := by
  have hr : (|a| + |v|) ^ 2 ≤ L ^ 2 * U ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hL 2
  have ha : a ^ 2 ≤ L ^ 2 * U ^ 2 := by
    rw [← sq_abs a]
    exact (pow_le_pow_left₀ (abs_nonneg a)
      (le_add_of_nonneg_right (abs_nonneg v)) 2).trans hr
  have hrem : A * (|a| + |v|) ^ 3 ≤ L ^ 2 * U ^ 2 := by
    calc
      _ = A * (|a| + |v|) * (|a| + |v|) ^ 2 := by ring
      _ ≤ 1 * (|a| + |v|) ^ 2 :=
        mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ ≤ _ := by simpa using hr
  have hez : 0 ≤ e * z ∧ e * z ≤ 3 * U ^ 2 := by
    rcases he with rfl | rfl
    · simp [sq_nonneg]
    · simpa using And.intro hz hz'
  have hu' := abs_le.mp (hu.trans hrem)
  have hx' := abs_le.mp (hx.trans hrem)
  have hca := mul_le_mul_of_nonneg_left ha hc.le
  have hc₀ := mul_nonneg hc.le (sq_nonneg a)
  have hdc : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith [sq_nonneg a, sq_nonneg U]
  · rw [abs_mul, hdc, one_mul]
    apply abs_le.mpr
    constructor <;> linarith
  · linarith

private lemma absorb_flux {c D H f v q W R : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hf : |f - v| + |q| ≤ H * (Real.sqrt W * Real.sqrt R)) :
    |f + D * q - v| ≤ c / 4 * W + ((1 + D) * H) ^ 2 / c * R ∧
    |f| ≤ c / 4 * W + ((1 + D) * H) ^ 2 / c * R + |v| := by
  let J := (1 + D) * H
  have hy : J * (Real.sqrt W * Real.sqrt R) ≤ c / 4 * W + J ^ 2 / c * R := by
    have hsq := sq_nonneg (c * Real.sqrt W - 2 * J * Real.sqrt R)
    rw [sub_sq, mul_pow c, Real.sq_sqrt hW, mul_pow (2 * J),
      Real.sq_sqrt hR] at hsq
    have hid : c * (J ^ 2 / c) = J ^ 2 := by field_simp
    apply le_of_mul_le_mul_left _ hc
    rw [mul_add, ← mul_assoc c (J ^ 2 / c), hid]
    linarith
  have hb : |f - v| + D * |q| ≤ c / 4 * W + J ^ 2 / c * R := by
    apply le_trans _ hy
    have h := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1 + D)
    unfold J
    linarith [mul_nonneg hD.le (abs_nonneg (f - v)), abs_nonneg q]
  constructor
  · rw [show f + D * q - v = f - v + D * q by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hD]
    exact hb
  · have h := abs_add_le (f - v) v
    rw [sub_add_cancel] at h
    change |f| ≤ c / 4 * W + J ^ 2 / c * R + |v|
    linarith [mul_nonneg hD.le (abs_nonneg q)]

private abbrev Regular (g : WaveFn) (s y : ℝ) :=
  ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (s, y)

private lemma regular_const (k s y : ℝ) :
    Regular (fun _ _ => k) s y := contDiffAt_const

private lemma regular_time {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (fun r => g r y) (dt g s y) s := by
  have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hp).differentiableAt.hasDerivAt

private lemma regular_space {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (g s) (dy g s y) y := by
  have hp : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hp).differentiableAt.hasDerivAt

private lemma regular_axes {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    dt g s y = fderiv ℝ (Function.uncurry g) (s, y) (1, 0) ∧
    dy g s y = fderiv ℝ (Function.uncurry g) (s, y) (0, 1) := by
  have hf := (h.differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hq : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have ht := hf.comp_hasDerivAt s hp
  have hy := hf.comp_hasDerivAt y hq
  exact ⟨ht.deriv, hy.deriv⟩

private lemma open_partials {g : WaveFn} {E : Set (ℝ × ℝ)}
    (ho : IsOpen E) (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dt g)) E ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy g)) E := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry g)) E :=
    hg.fderiv_of_isOpen ho (by simp)
  have hreg : ∀ z ∈ E, Regular g z.1 z.2 := by
    intro z hz
    exact hg.contDiffAt (ho.mem_nhds hz)
  constructor
  · have ht : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => fderiv ℝ (Function.uncurry g) z (1, 0)) E :=
      hf.clm_apply contDiffOn_const
    apply ht.congr
    intro z hz
    exact (regular_axes (hreg z hz)).1
  · have hy : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => fderiv ℝ (Function.uncurry g) z (0, 1)) E :=
      hf.clm_apply contDiffOn_const
    apply hy.congr
    intro z hz
    exact (regular_axes (hreg z hz)).2

private lemma tame_regular {I : Set ℝ} {g : WaveFn} (ho : IsOpen I)
    (hg : Tame I g) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    Regular g s y ∧ Regular (dy g) s y ∧ Regular (dy (dy g)) s y := by
  have hE := ho.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hn := hE.mem_nhds (show (s, y) ∈ I ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩)
  have h₁ := (open_partials hE hg.1).2
  have h₂ := (open_partials hE h₁).2
  exact ⟨hg.1.contDiffAt hn, h₁.contDiffAt hn, h₂.contDiffAt hn⟩

private lemma regular_strip {T t : ℝ} {g : WaveFn}
    (h : ∀ s ∈ Icc T t, ∀ y, Regular g s y) : OnStrip T t g := by
  intro z hz
  exact (h z.1 hz.1 z.2).continuousAt.continuousWithinAt

private lemma regular_pair {T t : ℝ} {q f : WaveFn}
    (hq : ∀ s ∈ Icc T t, ∀ y, Regular q s y)
    (hf : ∀ s ∈ Icc T t, ∀ y, Regular f s y) : SmoothPair T t q f := by
  have hder : ∀ g : WaveFn, (∀ s ∈ Icc T t, ∀ y, Regular g s y) →
      OnStrip T t (dt g) ∧ OnStrip T t (dy g) := by
    intro g hg
    let E := Icc T t ×ˢ (univ : Set ℝ)
    have hc : ContinuousOn (fderiv ℝ (Function.uncurry g)) E := by
      intro z hz
      exact ((hg z.1 hz.1 z.2).continuousAt_fderiv (by simp)).continuousWithinAt
    constructor
    · have ht : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z (1, 0)) E :=
        hc.clm_apply continuousOn_const
      exact ht.congr (fun z hz => (regular_axes (hg z.1 hz.1 z.2)).1)
    · have hy : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z (0, 1)) E :=
        hc.clm_apply continuousOn_const
      exact hy.congr (fun z hz => (regular_axes (hg z.1 hz.1 z.2)).2)
  exact {
    cq := regular_strip hq
    cf := regular_strip hf
    ctq := (hder q hq).1
    cyq := (hder q hq).2
    cyf := (hder f hf).2
    tq := fun s hs y => (regular_time (hq s hs y)).differentiableAt
    yq := fun s hs y => (regular_space (hq s hs y)).differentiableAt
    yf := fun s hs y => (regular_space (hf s hs y)).differentiableAt
  }

private noncomputable def composeWave (g a v : WaveFn) (s y : ℝ) : ℝ :=
  g (a s y) (v s y)

private lemma regular_compose {g a v : WaveFn} {s y : ℝ}
    (hg : Regular g (a s y) (v s y)) (ha : Regular a s y) (hv : Regular v s y) :
    Regular (composeWave g a v) s y := by
  let k : ℝ × ℝ → ℝ × ℝ := fun z => (a z.1 z.2, v z.1 z.2)
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k (s, y) := ha.prodMk hv
  have hg' : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (k (s, y)) := hg
  have h := hg'.comp (s, y) hk
  exact h

private lemma chain_two {g : WaveFn} {a v : ℝ → ℝ} {x a' v' : ℝ}
    (hg : Regular g (a x) (v x))
    (ha : HasDerivAt a a' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun r => g (a r) (v r))
      (dt g (a x) (v x) * a' + dy g (a x) (v x) * v') x := by
  let L := fderiv ℝ (Function.uncurry g) (a x, v x)
  have h := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (ha.prodMk hv)
  have he : L (a', v') = dt g (a x) (v x) * a' + dy g (a x) (v x) * v' := by
    rw [(regular_axes hg).1, (regular_axes hg).2]
    change L (a', v') = L (1, 0) * a' + L (0, 1) * v'
    rw [show (a', v') = a' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← he]
  exact h

private lemma compose_derivs {g a v : WaveFn} {s y : ℝ}
    (hg : Regular g (a s y) (v s y)) (ha : Regular a s y) (hv : Regular v s y) :
    dt (composeWave g a v) s y =
      dt g (a s y) (v s y) * dt a s y + dy g (a s y) (v s y) * dt v s y ∧
    dy (composeWave g a v) s y =
      dt g (a s y) (v s y) * dy a s y + dy g (a s y) (v s y) * dy v s y := by
  have ht := chain_two (g := g) (a := fun r => a r y) (v := fun r => v r y)
    (x := s) hg (regular_time ha) (regular_time hv)
  have hy := chain_two (g := g) (a := a s) (v := v s)
    (x := y) hg (regular_space ha) (regular_space hv)
  exact ⟨ht.deriv, hy.deriv⟩

private lemma mul_control {x y A B r j : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * j) :
    |x * y| ≤ A * B * (r * j) := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq
    (by ring)

private lemma add_control {x y A B r : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * r) :
    |x + y| ≤ (A + B) * r := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private lemma sub_control {x y A B r : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * r) :
    |x - y| ≤ (A + B) * r := by
  rw [sub_eq_add_neg]
  exact add_control hx (by rw [abs_neg]; exact hy)

private lemma const_control {x y A B r : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ B * r) :
    |x * y| ≤ A * B * r := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma enlarge_control {x A B r : ℝ}
    (hx : |x| ≤ A * r) (h : A ≤ B) (hr : 0 ≤ r) : |x| ≤ B * r :=
  hx.trans (mul_le_mul_of_nonneg_right h hr)

private noncomputable def uFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.μ₁ * dy F.u s y + F.Ru s y

private noncomputable def heatFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y

private noncomputable def shearFlux (P : FluidPar) (w R : WaveFn) (s y : ℝ) : ℝ :=
  P.μ₂ * dy w s y + R s y

private noncomputable def gradSize (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  Real.sqrt (cost P F s y)

private lemma gradSize_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ gradSize P F s y := Real.sqrt_nonneg _

private lemma gradSize_sq (P : FluidPar) (F : Flow) (s y : ℝ) :
    gradSize P F s y * gradSize P F s y = cost P F s y := by
  rw [← pow_two, gradSize, Real.sq_sqrt (cost_nonneg P F s y)]

private lemma component_gradients (P : FluidPar) (F : Flow) (s y : ℝ) :
    |dy F.p' s y| ≤ gradSize P F s y ∧ |dy F.u s y| ≤ gradSize P F s y ∧
    |dy F.S s y| ≤ gradSize P F s y ∧ |dy F.w₁ s y| ≤ gradSize P F s y ∧
    |dy F.w₂ s y| ≤ gradSize P F s y ∧ |F.Ru s y| ≤ gradSize P F s y ∧
    |F.RS s y| ≤ gradSize P F s y ∧ |F.R₁ s y| ≤ gradSize P F s y ∧
    |F.R₂ s y| ≤ gradSize P F s y := by
  have h : F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y ≤ gradSize P F s y := by
    apply Real.le_sqrt_of_sq_le
    unfold cost diss
    linarith [sq_nonneg (F.absDR 1 s y), meeting_nonneg P F s y]
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have hh : F.absDU 1 s y + F.absDR 0 s y ≤ gradSize P F s y := by linarith
  simp only [Flow.absDU, Flow.absDR, Function.iterate_one, Function.iterate_zero,
    id_eq] at hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hh, abs_nonneg (dy F.p' s y), abs_nonneg (dy F.u s y),
      abs_nonneg (dy F.S s y), abs_nonneg (dy F.w₁ s y), abs_nonneg (dy F.w₂ s y),
      abs_nonneg (F.Ru s y), abs_nonneg (F.RS s y), abs_nonneg (F.R₁ s y),
      abs_nonneg (F.R₂ s y)]

private lemma pressure_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    Regular F.p s y ∧ Regular (dy F.p) s y ∧ dy F.p s y = dy F.p' s y := by
  have he : Function.uncurry F.p =
      (fun z : ℝ × ℝ => Function.uncurry F.p' z + 1) := by
    funext z
    simp [Function.uncurry, Flow.p']
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F.p) (I ×ˢ univ) := by
    rw [he]
    exact h.tame_p.1.add contDiffOn_const
  have ho := h.isOpen.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hn := ho.mem_nhds (show (s, y) ∈ I ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩)
  have hp : Regular F.p s y := hc.contDiffAt hn
  refine ⟨hp, (open_partials ho hc).2.contDiffAt hn, ?_⟩
  exact ((regular_space hp).sub_const 1).deriv.symm

private lemma fluid_continuity {P : FluidPar} {C T t : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) :
    OnStrip T t (fun s y => F.absU s y ^ 2) ∧ OnStrip T t (diss F) := by
  have hr : ∀ g : WaveFn, Tame (Ioi (T - 1)) g →
      OnStrip T t (fun s y => |g s y|) ∧
      OnStrip T t (fun s y => |dy g s y|) ∧
      OnStrip T t (fun s y => |dy (dy g) s y|) := by
    intro g hg
    have h : ∀ s ∈ Icc T t, ∀ y,
        Regular g s y ∧ Regular (dy g) s y ∧ Regular (dy (dy g)) s y :=
      fun s hs y => tame_regular isOpen_Ioi hg
        (show T - 1 < s by linarith [hs.1]) y
    exact ⟨(regular_strip (fun s hs y => (h s hs y).1)).abs,
      (regular_strip (fun s hs y => (h s hs y).2.1)).abs,
      (regular_strip (fun s hs y => (h s hs y).2.2)).abs⟩
  obtain ⟨p, p₁, p₂⟩ := hr _ hF.solves.tame_p
  obtain ⟨u, u₁, u₂⟩ := hr _ hF.solves.tame_u
  obtain ⟨w, w₁, w₂⟩ := hr _ hF.solves.tame_w₁
  obtain ⟨v, v₁, v₂⟩ := hr _ hF.solves.tame_w₂
  obtain ⟨z, z₁, z₂⟩ := hr _ hF.solves.tame_S
  obtain ⟨r, r₁, _⟩ := hr _ hF.solves.tame_Ru
  obtain ⟨a, a₁, _⟩ := hr _ hF.solves.tame_R₁
  obtain ⟨b, b₁, _⟩ := hr _ hF.solves.tame_R₂
  obtain ⟨c, c₁, _⟩ := hr _ hF.solves.tame_RS
  have h₁ : OnStrip T t (F.absDU 1) :=
    (((p₁.add u₁).add w₁).add v₁).add z₁
  have h₂ : OnStrip T t (F.absDU 2) :=
    (((p₂.add u₂).add w₂).add v₂).add z₂
  have h₃ : OnStrip T t (F.absDR 0) := ((r.add a).add b).add c
  have h₄ : OnStrip T t (F.absDR 1) := ((r₁.add a₁).add b₁).add c₁
  exact ⟨((((p.add u).add w).add v).add z).pow 2,
    (((h₁.add h₂).add h₃).pow 2).add (h₄.pow 2)⟩

private noncomputable def viscBound (P : FluidPar) : ℝ :=
  1 + |P.μ₁| + |P.μ₂| + 3 * |P.α|

private structure ViscousPoint (P : FluidPar) (F : Flow) (s y : ℝ) : Prop where
  S : Regular F.S s y
  w₁ : Regular F.w₁ s y
  w₂ : Regular F.w₂ s y
  ju : Regular (uFlux P F) s y
  js : Regular (heatFlux P F) s y
  j₁ : Regular (shearFlux P F.w₁ F.R₁) s y
  j₂ : Regular (shearFlux P F.w₂ F.R₂) s y
  bu : |uFlux P F s y| ≤ viscBound P * gradSize P F s y
  bs : |heatFlux P F s y| ≤ viscBound P * gradSize P F s y
  b₁ : |shearFlux P F.w₁ F.R₁ s y| ≤ viscBound P * gradSize P F s y
  b₂ : |shearFlux P F.w₂ F.R₂ s y| ≤ viscBound P * gradSize P F s y
  eqS : dt F.S s y = dy (heatFlux P F) s y + F.src s y
  eq₁ : dt F.w₁ s y = dy (shearFlux P F.w₁ F.R₁) s y
  eq₂ : dt F.w₂ s y = dy (shearFlux P F.w₂ F.R₂) s y

private lemma viscous_point {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ)
    (hu : F.absU s y ≤ 1 / 2) : ViscousPoint P F s y := by
  obtain ⟨hp, hpy, he⟩ := pressure_regular h hs y
  obtain ⟨_, huy, _⟩ := tame_regular h.isOpen h.tame_u hs y
  obtain ⟨hS, hSy, _⟩ := tame_regular h.isOpen h.tame_S hs y
  obtain ⟨hw, hwy, _⟩ := tame_regular h.isOpen h.tame_w₁ hs y
  obtain ⟨hv, hvy, _⟩ := tame_regular h.isOpen h.tame_w₂ hs y
  have hRu := (tame_regular h.isOpen h.tame_Ru hs y).1
  have hRS := (tame_regular h.isOpen h.tame_RS hs y).1
  have hR₁ := (tame_regular h.isOpen h.tame_R₁ hs y).1
  have hR₂ := (tame_regular h.isOpen h.tame_R₂ hs y).1
  have hp₀ := h.p_pos s hs y
  have hp₁ : 1 / 2 ≤ F.p s y := by
    unfold Flow.absU Flow.p' at hu
    linarith [neg_le_abs (F.p s y - 1), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  obtain ⟨hpg, hug, hsg, hwg, hvg, hru, hrs, hrw, hrv⟩ :=
    component_gradients P F s y
  rw [← he] at hpg
  have hj := gradSize_nonneg P F s y
  have hd : |dy F.p s y / F.p s y| ≤ 2 * gradSize P F s y := by
    rw [abs_div, abs_of_pos hp₀, div_le_iff₀ hp₀]
    nlinarith
  have hb : ∀ μ x r : ℝ, |μ| + 1 ≤ viscBound P →
      |x| ≤ gradSize P F s y → |r| ≤ gradSize P F s y →
      |μ * x + r| ≤ viscBound P * gradSize P F s y := by
    intro μ x r hm hx hr
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hx (abs_nonneg μ)
    linarith [mul_le_mul_of_nonneg_right hm hj]
  have hm₁ : |P.μ₁| + 1 ≤ viscBound P := by
    unfold viscBound
    linarith [abs_nonneg P.μ₂, abs_nonneg P.α]
  have hm₂ : |P.μ₂| + 1 ≤ viscBound P := by
    unfold viscBound
    linarith [abs_nonneg P.μ₁, abs_nonneg P.α]
  refine {
    S := hS
    w₁ := hw
    w₂ := hv
    ju := ((regular_const P.μ₁ s y).mul huy).add hRu
    js := ((regular_const P.α s y).mul (hSy.add (hpy.div hp hp₀.ne'))).add hRS
    j₁ := ((regular_const P.μ₂ s y).mul hwy).add hR₁
    j₂ := ((regular_const P.μ₂ s y).mul hvy).add hR₂
    bu := hb _ _ _ hm₁ hug hru
    bs := ?_
    b₁ := hb _ _ _ hm₂ hwg hrw
    b₂ := hb _ _ _ hm₂ hvg hrv
    eqS := h.eq_S s hs y
    eq₁ := h.eq_w₁ s hs y
    eq₂ := h.eq_w₂ s hs y
  }
  unfold heatFlux
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hx : |dy F.S s y + dy F.p s y / F.p s y| ≤ 3 * gradSize P F s y := by
    apply (abs_add_le _ _).trans
    linarith
  have hm : 3 * |P.α| + 1 ≤ viscBound P := by
    unfold viscBound
    linarith [abs_nonneg P.μ₁, abs_nonneg P.μ₂]
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg P.α),
    mul_le_mul_of_nonneg_right hm hj]

private noncomputable def acousticQ (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) : WaveFn :=
  composeWave η (front P F d) (fun s y => -front P F (-d) s y)

private noncomputable def acousticV (P : FluidPar) (F : Flow) (ξ : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  d * acousticQ P F ξ d s y

private noncomputable def gain (P : FluidPar) (p : ℝ) : ℝ :=
  (P.γ - 1) * p / P.sound p

private noncomputable def coeffU (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  d * (acousticQ P F (dt η) d s y + acousticQ P F (dy η) d s y)

private noncomputable def coeffS (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  gain P (F.p s y) * (acousticQ P F (dt η) d s y - acousticQ P F (dy η) d s y)

private structure AcousticPoint (P : FluidPar) (F : Flow) (η ξ : WaveFn)
    (d K s y : ℝ) : Prop where
  q : Regular (acousticQ P F η d) s y
  v : Regular (acousticV P F ξ d) s y
  x : Regular (coeffU P F η d) s y
  z : Regular (coeffS P F η d) s y
  a : Regular (front P F d) s y
  b : Regular (front P F (-d)) s y
  bx : |coeffU P F η d s y| ≤ K * |front P F d s y|
  bz : |coeffS P F η d s y| ≤ K * |front P F d s y|
  bz₀ : |coeffS P F η d s y| ≤ K
  dx : |dy (coeffU P F η d) s y| ≤ K * gradSize P F s y
  dz : |dy (coeffS P F η d) s y| ≤ K * gradSize P F s y
  dq : |dy (acousticQ P F η d) s y| ≤
    K * (|front P F d s y| * gradSize P F s y)
  eq : |dt (acousticQ P F η d) s y + dy (acousticV P F ξ d) s y -
      coeffU P F η d s y * dy (uFlux P F) s y -
      coeffS P F η d s y * dt F.S s y| ≤ K * cost P F s y

private structure RiemannPoint (P : FluidPar) (F : Flow) (d B s y : ℝ) : Prop where
  a : Regular (front P F d) s y
  b : Regular (front P F (-d)) s y
  g : Regular (fun r x => gain P (F.p r x)) s y
  ay : |dy (front P F d) s y| ≤ B * gradSize P F s y
  by' : |dy (fun r x => -front P F (-d) r x) s y| ≤ B * gradSize P F s y
  bg : |gain P (F.p s y)| ≤ B
  gy : |dy (fun r x => gain P (F.p r x)) s y| ≤ B * gradSize P F s y
  eq : ∃ E : ℝ, |E| ≤ B * (|F.S s y| * |dy F.u s y|) ∧
    dt (front P F d) s y +
        d * P.chat (front P F d s y - -front P F (-d) s y) * dy (front P F d) s y =
      d * dy (uFlux P F) s y + gain P (F.p s y) * dt F.S s y + E ∧
    dt (fun r x => -front P F (-d) r x) s y -
        d * P.chat (front P F d s y - -front P F (-d) s y) *
          dy (fun r x => -front P F (-d) r x) s y =
      d * dy (uFlux P F) s y - gain P (F.p s y) * dt F.S s y - E

private noncomputable def soundShift (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

private lemma sound_pos (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    0 < P.sound p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  unfold FluidPar.sound
  positivity

private lemma sound_shift_deriv (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (soundShift P) (P.sound p)⁻¹ p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  let r := (P.γ - 1) / (2 * P.γ)
  have hr : r - 1 = -((P.γ + 1) / (2 * P.γ)) := by
    unfold r
    field_simp
    ring
  have hd := ((Real.hasDerivAt_rpow_const (x := p) (p := r)
    (Or.inl hp.ne')).sub_const 1).const_mul (2 * Real.sqrt P.γ / (P.γ - 1))
  have he : 2 * Real.sqrt P.γ / (P.γ - 1) * (r * p ^ (r - 1)) =
      (P.sound p)⁻¹ := by
    rw [hr, Real.rpow_neg hp.le]
    unfold FluidPar.sound r
    have hs := Real.sq_sqrt hγ.le
    have hp' : 0 < p ^ ((P.γ + 1) / (2 * P.γ)) := by positivity
    field_simp
    nlinarith
  rw [he] at hd
  exact hd

private lemma chat_shift (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    P.chat (2 * soundShift P p) = P.sound p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  let r := (P.γ - 1) / (2 * P.γ)
  have he : 1 + (P.γ - 1) / (4 * Real.sqrt P.γ) * (2 * soundShift P p) =
      p ^ r := by
    unfold soundShift r
    field_simp
    ring
  unfold FluidPar.chat FluidPar.sound
  rw [he, ← Real.rpow_mul hp.le]
  have hr : r * ((P.γ + 1) / (P.γ - 1)) = (P.γ + 1) / (2 * P.γ) := by
    unfold r
    field_simp
  rw [hr]

private lemma pressure_equation {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    dt F.p s y = (P.γ - 1) * F.p s y * dt F.S s y -
      P.sound (F.p s y) ^ 2 * Real.exp (-(F.S s y / P.cp)) * dy F.u s y := by
  have hp := h.p_pos s hs y
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  let r := -(1 / P.γ)
  let p := F.p s y
  let z := F.S s y / P.cp
  have hp' : 0 < p := hp
  have hpw : 0 < p ^ r := by positivity
  have hz := Real.exp_pos z
  have hpt := regular_time (pressure_regular h hs y).1
  have hst := regular_time (tame_regular h.isOpen h.tame_S hs y).1
  have ht := ((Real.hasDerivAt_rpow_const (x := p) (p := r)
    (Or.inl hp.ne')).comp s hpt).mul ((hst.div_const P.cp).exp)
  have he : r * p ^ (r - 1) * dt F.p s y * Real.exp z +
      p ^ r * (Real.exp z * (dt F.S s y / P.cp)) = dy F.u s y := by
    exact ht.deriv.symm.trans (h.eq_τ s hs y)
  have hpow : p ^ (r - 1) = p ^ r / p := by
    rw [Real.rpow_sub hp', Real.rpow_one]
  rw [hpow] at he
  have hc : P.sound p ^ 2 = P.γ * p / p ^ r := by
    unfold FluidPar.sound
    rw [mul_pow, Real.sq_sqrt hγ.le, pow_two, ← Real.rpow_add hp']
    have hi : (P.γ + 1) / (2 * P.γ) + (P.γ + 1) / (2 * P.γ) = 1 - r := by
      unfold r
      field_simp <;> ring
    rw [hi, Real.rpow_sub hp', Real.rpow_one]
    ring
  change dt F.p s y = (P.γ - 1) * p * dt F.S s y -
    P.sound p ^ 2 * Real.exp (-z) * dy F.u s y
  rw [hc, Real.exp_neg, ← he]
  have hr : r = -(1 / P.γ) := rfl
  have hcp : P.cp = P.γ / (P.γ - 1) := rfl
  generalize p ^ r = w at hpw ⊢
  rw [hr, hcp]
  field_simp
  ring

private lemma exponential_error (P : FluidPar) {S : ℝ} (hs : |S| ≤ 1) :
    |1 - Real.exp (-(S / P.cp))| ≤
      ((1 + Real.exp |P.cp⁻¹|) * |P.cp⁻¹|) * |S| := by
  let x := -(S / P.cp)
  have hx : |x| = |P.cp⁻¹| * |S| := by
    unfold x
    rw [abs_neg, div_eq_mul_inv, abs_mul, mul_comm]
  have hx' : x ≤ |P.cp⁻¹| := by
    apply (le_abs_self _).trans
    rw [hx]
    simpa using mul_le_mul_of_nonneg_left hs (abs_nonneg P.cp⁻¹)
  have he := Real.exp_le_exp.mpr hx'
  have h₁ := Real.add_one_le_exp x
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x))
    (Real.exp_pos x).le
  rw [Real.exp_neg x, mul_inv_cancel₀ (Real.exp_pos x).ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self x) (Real.exp_pos x).le
  have h₄ := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  change |1 - Real.exp x| ≤ _
  rw [mul_assoc, ← hx]
  apply abs_le.mpr
  constructor <;> linarith [neg_le_abs x, abs_nonneg x,
    mul_nonneg (Real.exp_pos |P.cp⁻¹|).le (abs_nonneg x)]

private lemma acoustic_coefficients (P : FluidPar) :
    ∃ B ≥ (1 : ℝ), ∀ p ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ContDiffAt ℝ (⊤ : ℕ∞) (soundShift P) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (gain P) p ∧
      |(P.sound p)⁻¹| ≤ B ∧ |P.sound p| ≤ B ∧
      |gain P p| ≤ B ∧ |deriv (gain P) p| ≤ B := by
  have hc : ∀ p : ℝ, 0 < p → ContDiffAt ℝ (⊤ : ℕ∞) (P.sound) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (soundShift P) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (gain P) p := by
    intro p hp
    have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x) p := contDiffAt_id
    have hr : ∀ r : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ r) p := by
      intro r
      first
      | exact hi.rpow_const_of_ne hp.ne'
      | exact hi.rpow_const_of_ne (p := r) hp.ne'
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (P.sound) p :=
      contDiffAt_const.mul (hr ((P.γ + 1) / (2 * P.γ)))
    exact ⟨hs, contDiffAt_const.mul
      ((hr ((P.γ - 1) / (2 * P.γ))).sub contDiffAt_const),
      (contDiffAt_const.mul hi).div hs (sound_pos P hp).ne'⟩
  let k : ℝ → ℝ := fun p =>
    |(P.sound p)⁻¹| + |P.sound p| + |gain P p| + |deriv (gain P) p|
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (gain P) (Ioi 0) :=
    fun p hp => (hc p hp).2.2.contDiffWithinAt
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (gain P)) (Ioi 0) :=
    hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hk : ContinuousOn k (Icc (1 / 2 : ℝ) (3 / 2)) := by
    intro p hp
    have hp' : 0 < p := by linarith [hp.1]
    obtain ⟨hs, _, hg'⟩ := hc p hp'
    have h₁ := hs.continuousAt
    have h₂ := (hd.contDiffAt (isOpen_Ioi.mem_nhds hp')).continuousAt
    exact ((((h₁.inv₀ (sound_pos P hp').ne').abs.add h₁.abs).add
      hg'.continuousAt.abs).add h₂.abs).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro p hp
  have hp' : 0 < p := by linarith [hp.1]
  have h := (le_abs_self (k p)).trans (by
    simpa only [Real.norm_eq_abs] using (hB p hp).trans (le_max_right 1 B))
  unfold k at h
  refine ⟨(hc p hp').2.1, (hc p hp').2.2, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg ((P.sound p)⁻¹), abs_nonneg (P.sound p),
      abs_nonneg (gain P p), abs_nonneg (deriv (gain P) p)]

private lemma oriented_front (P : FluidPar) (F : Flow) {d : ℝ}
    (hd : d = 1 ∨ d = -1) :
    front P F d = (fun s y => d * F.u s y + soundShift P (F.p s y)) ∧
    (fun s y => -front P F (-d) s y) =
      (fun s y => d * F.u s y - soundShift P (F.p s y)) := by
  rcases hd with rfl | rfl <;> constructor <;> funext s y <;>
    norm_num [front, Flow.rp, Flow.rm, soundShift] <;> ring

private lemma oriented_equations {c d u p U S g E k : ℝ}
    (hc : 0 < c) (hd : d = 1 ∨ d = -1)
    (hk : k = 1 - E) :
    d * (U - p) + c⁻¹ * (c * g * S - c ^ 2 * E * u) +
        d * c * (d * u + c⁻¹ * p) = d * U + g * S + c * k * u ∧
    d * (U - p) - c⁻¹ * (c * g * S - c ^ 2 * E * u) -
        d * c * (d * u - c⁻¹ * p) = d * U - g * S - c * k * u := by
  subst k
  rcases hd with rfl | rfl <;> constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
private lemma riemann_points (P : FluidPar) :
    ∃ B ≥ (1 : ℝ), ∀ (F : Flow) (I : Set ℝ) (d s y : ℝ),
      F.Solves P I → s ∈ I → (d = 1 ∨ d = -1) → F.absU s y ≤ 1 / 2 →
      RiemannPoint P F d B s y := by
  obtain ⟨M, hM, hcoef⟩ := acoustic_coefficients P
  let L := (1 + Real.exp |P.cp⁻¹|) * |P.cp⁻¹|
  let B := 1 + M + M * L
  have hM₀ : 0 ≤ M := by linarith
  have hL : 0 ≤ L := by unfold L; positivity
  have hB : 1 + M ≤ B := le_add_of_nonneg_right (mul_nonneg hM₀ hL)
  have hB' : M ≤ B := by linarith
  refine ⟨B, by linarith, ?_⟩
  intro F I d s y h hs hd hu
  have hp := h.p_pos s hs y
  have hpI : F.p s y ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    unfold Flow.absU Flow.p' at hu
    constructor <;> linarith [le_abs_self (F.p s y - 1), neg_le_abs (F.p s y - 1),
      abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y),
      abs_nonneg (F.S s y)]
  have hS : |F.S s y| ≤ 1 := by
    unfold Flow.absU at hu
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  obtain ⟨hsh, hg, hi, hc, hbg, hdg⟩ := hcoef _ hpI
  obtain ⟨hrp, _, hep⟩ := pressure_regular h hs y
  have hru := (tame_regular h.isOpen h.tame_u hs y).1
  have hrs : Regular (fun r x => soundShift P (F.p r x)) s y :=
    hsh.comp (s, y) hrp
  have hrg : Regular (fun r x => gain P (F.p r x)) s y :=
    hg.comp (s, y) hrp
  have hdu : Regular (fun r x => d * F.u r x) s y :=
    (regular_const d s y).mul hru
  obtain ⟨ha, hv⟩ := oriented_front P F hd
  have hra : Regular (front P F d) s y := by
    rw [ha]
    exact hdu.add hrs
  have hrb : Regular (front P F (-d)) s y := by
    have he : front P F (-d) =
        (fun r x => -(d * F.u r x - soundShift P (F.p r x))) := by
      funext r x
      have hx := congrFun (congrFun hv r) x
      change -front P F (-d) r x = d * F.u r x - soundShift P (F.p r x) at hx
      linarith
    rw [he]
    exact (hdu.sub hrs).neg
  have hpt := (sound_shift_deriv P hp).comp s (regular_time hrp)
  have hpy := (sound_shift_deriv P hp).comp y (regular_space hrp)
  have hut := (regular_time hru).const_mul d
  have huy := (regular_space hru).const_mul d
  let c := P.sound (F.p s y)
  let v : WaveFn := fun r x => -front P F (-d) r x
  have hat : dt (front P F d) s y = d * dt F.u s y + c⁻¹ * dt F.p s y := by
    rw [ha]
    exact (hut.add hpt).deriv
  have hay : dy (front P F d) s y = d * dy F.u s y + c⁻¹ * dy F.p s y := by
    rw [ha]
    exact (huy.add hpy).deriv
  have hvt : dt v s y = d * dt F.u s y - c⁻¹ * dt F.p s y := by
    unfold v
    rw [hv]
    exact (hut.sub hpt).deriv
  have hvy : dy v s y = d * dy F.u s y - c⁻¹ * dy F.p s y := by
    unfold v
    rw [hv]
    exact (huy.sub hpy).deriv
  have hchat : P.chat (front P F d s y - -front P F (-d) s y) = c := by
    have hx : front P F d s y - -front P F (-d) s y =
        2 * soundShift P (F.p s y) := by
      have h₁ := congrFun (congrFun ha s) y
      have h₂ := congrFun (congrFun hv s) y
      change front P F d s y = d * F.u s y + soundShift P (F.p s y) at h₁
      change -front P F (-d) s y = d * F.u s y - soundShift P (F.p s y) at h₂
      linarith
    rw [hx]
    exact chat_shift P hp
  have hdabs : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  obtain ⟨hpg, hug, _⟩ := component_gradients P F s y
  rw [← hep] at hpg
  have hj := gradSize_nonneg P F s y
  have hx : |d * dy F.u s y| ≤ 1 * gradSize P F s y := by
    rw [abs_mul, hdabs, one_mul, one_mul]
    exact hug
  have hy : |c⁻¹ * dy F.p s y| ≤ M * gradSize P F s y := by
    rw [abs_mul]
    exact mul_le_mul hi hpg (abs_nonneg _) hM₀
  have hgy : dy (fun r x => gain P (F.p r x)) s y =
      deriv (gain P) (F.p s y) * dy F.p s y :=
    ((hg.differentiableAt (by simp)).hasDerivAt.comp y (regular_space hrp)).deriv
  refine {
    a := hra
    b := hrb
    g := hrg
    ay := ?_
    by' := ?_
    bg := hbg.trans hB'
    gy := ?_
    eq := ?_
  }
  · rw [hay]
    exact enlarge_control (add_control hx hy) hB hj
  · change |dy v s y| ≤ _
    rw [hvy]
    exact enlarge_control (sub_control hx hy) hB hj
  · rw [hgy, abs_mul]
    exact mul_le_mul (hdg.trans hB') hpg (abs_nonneg _) (by linarith)
  · let E := Real.exp (-(F.S s y / P.cp))
    refine ⟨c * (1 - E) * dy F.u s y, ?_, ?_⟩
    · have he : |1 - E| ≤ L * |F.S s y| := exponential_error P hS
      have hb : |c * (1 - E)| ≤ M * L * |F.S s y| :=
        const_control hc he
      rw [abs_mul]
      have hml : M * L ≤ B := by unfold B; linarith
      calc
        _ ≤ M * L * |F.S s y| * |dy F.u s y| :=
          mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = M * L * (|F.S s y| * |dy F.u s y|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hml (by positivity)
    · have hu' : dt F.u s y = dy (uFlux P F) s y - dy F.p s y := by
        have he : dt F.u s y + dy F.p s y = dy (uFlux P F) s y := h.eq_u s hs y
        linarith
      have hc₀ : 0 < c := sound_pos P hp
      have hg' : c * gain P (F.p s y) = (P.γ - 1) * F.p s y := by
        change c * ((P.γ - 1) * F.p s y / c) = _
        field_simp
      have hp' : dt F.p s y =
          c * gain P (F.p s y) * dt F.S s y - c ^ 2 * E * dy F.u s y := by
        rw [hg']
        exact pressure_equation h hs y
      change dt (front P F d) s y + d * _ * dy (front P F d) s y = _ ∧
        dt v s y - d * _ * dy v s y = _
      rw [hchat, hat, hay, hvt, hvy, hu', hp']
      exact oriented_equations hc₀ hd rfl

set_option maxHeartbeats 2000000 in
private lemma entropy_mixed {ρ a v : ℝ} {η : WaveFn}
    (hη : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry η)
      (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ))
    (ha : a ∈ Ioo (-ρ) ρ) (hv : v ∈ Ioo (-ρ) ρ) :
    dy (dt η) a v = dt (dy η) a v := by
  let E := Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ
  let G := fderiv ℝ (Function.uncurry η)
  have ho : IsOpen E := isOpen_Ioo.prod isOpen_Ioo
  have hn : E ∈ 𝓝 (a, v) := ho.mem_nhds ⟨ha, hv⟩
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G E :=
    hη.fderiv_of_isOpen ho (by simp)
  have hd := ((hG.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have ht : dt η a =ᶠ[𝓝 v] fun r => G (a, r) (1, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with r hr
    have h : Regular η a r :=
      hη.contDiffAt (ho.mem_nhds (show (a, r) ∈ E from ⟨ha, hr⟩))
    exact (regular_axes h).1
  have hy : (fun r => dy η r v) =ᶠ[𝓝 a] fun r => G (r, v) (0, 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with r hr
    have h : Regular η r v :=
      hη.contDiffAt (ho.mem_nhds (show (r, v) ∈ E from ⟨hr, hv⟩))
    exact (regular_axes h).2
  have hp : HasDerivAt (fun r : ℝ => (r, v)) ((1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a v)
  have hq : HasDerivAt (fun r : ℝ => (a, r)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v a).prodMk (hasDerivAt_id' v)
  have h₁ : deriv (fun r => G (a, r) (1, 0)) v =
      fderiv ℝ G (a, v) (0, 1) (1, 0) := by
    have h := (hd.comp_hasDerivAt v hq).clm_apply
      (hasDerivAt_const v ((1 : ℝ), (0 : ℝ)))
    simpa only [Function.comp_apply, map_zero, add_zero, zero_add] using h.deriv
  have h₂ : deriv (fun r => G (r, v) (0, 1)) a =
      fderiv ℝ G (a, v) (1, 0) (0, 1) := by
    have h := (hd.comp_hasDerivAt a hp).clm_apply
      (hasDerivAt_const a ((0 : ℝ), (1 : ℝ)))
    simpa only [Function.comp_apply, map_zero, add_zero, zero_add] using h.deriv
  have hsym : IsSymmSndFDerivAt ℝ (Function.uncurry η) (a, v) :=
    (hη.contDiffAt hn).isSymmSndFDerivAt (by simp)
  change deriv (dt η a) v = deriv (fun r => dy η r v) a
  rw [ht.deriv_eq, hy.deriv_eq, h₁, h₂]
  exact hsym (0, 1) (1, 0)

private lemma entropy_partial_bounds {P : FluidPar} {ρ A : ℝ} {η ξ : WaveFn}
    (hη : IsPlusEntropy P 2 ρ A η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r|)
    {a v : ℝ} (ha : a ∈ Ioo (-ρ) ρ) (hv : v ∈ Ioo (-ρ) ρ) :
    let H := 2 + |A| * (1 + 2 * ρ)
    |dt η a v| ≤ H * |a| ∧ |dy η a v| ≤ H * |a| ∧
    |dt (dt η) a v| ≤ H ∧ |dy (dt η) a v| ≤ H ∧
    |dt (dy η) a v| ≤ H ∧ |dy (dy η) a v| ≤ H := by
  have ha' := (abs_lt.mpr ha).le
  have hv' := (abs_lt.mpr hv).le
  have hρ := (abs_nonneg a).trans ha'
  have hA : A ≤ 2 + |A| * (1 + 2 * ρ) := by
    nlinarith [le_abs_self A, mul_nonneg (abs_nonneg A) hρ]
  obtain ⟨hm, hp⟩ := hder a ha v hv
  obtain ⟨h₁, h₂, h₃⟩ := hη.second a ha v hv
  norm_num at h₁ h₂ h₃
  have hb : A * (|a| + |v|) ≤ |A| * (2 * ρ) :=
    mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
  have h₄ : |dt (dt η) a v| ≤ 2 + |A| * (1 + 2 * ρ) := by
    change |deriv (fun x => deriv (fun x' => η x' v) x) a| ≤ _
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2, abs_nonneg A]
  have h₅ : |dt (dy η) a v| ≤ 2 + |A| * (1 + 2 * ρ) := by
    change |deriv (fun x => deriv (η x) v) a| ≤ _
    linarith [abs_nonneg A]
  have h₆ : |dy (dy η) a v| ≤ 2 + |A| * (1 + 2 * ρ) := by
    change |deriv (deriv (η a)) v| ≤ _
    linarith [abs_nonneg A]
  refine ⟨enlarge_control hp hA (abs_nonneg _), ?_, h₄, ?_, h₅, h₆⟩
  · apply hm.trans
    rw [← sq_abs a, pow_two, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh := mul_le_mul (le_abs_self A) ha' (abs_nonneg a) (abs_nonneg A)
    nlinarith [abs_nonneg A, mul_nonneg (abs_nonneg A) hρ]
  · rw [entropy_mixed hη.smooth_η ha hv]
    exact h₅

private lemma acoustic_identity {m n d c at' vt ay vy U S g E : ℝ}
    (ha : at' + d * c * ay = d * U + g * S + E)
    (hv : vt - d * c * vy = d * U - g * S - E) :
    m * at' + n * vt + d * (c * m * ay + -(c * n) * vy) -
      d * (m + n) * U - g * (m - n) * S = (m - n) * E := by
  linear_combination m * ha + n * hv

set_option maxHeartbeats 1000000 in
private lemma acoustic_points (P : FluidPar) {ρ A : ℝ}
    (hρ : 0 < ρ) {η ξ : WaveFn} (hη : IsPlusEntropy P 2 ρ A η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r|) :
    ∃ K ≥ (1 : ℝ), ∀ (F : Flow) (I : Set ℝ) (d s y : ℝ),
      F.Solves P I → s ∈ I → (d = 1 ∨ d = -1) → F.absU s y ≤ 1 / 2 →
      front P F d s y ∈ Ioo (-ρ) ρ → -front P F (-d) s y ∈ Ioo (-ρ) ρ →
      (|F.rp P s y| + |F.rm P s y|) * |F.S s y| * |dy F.u s y| ≤ cost P F s y →
      AcousticPoint P F η ξ d K s y := by
  obtain ⟨B, hB, hR⟩ := riemann_points P
  let H := 2 + |A| * (1 + 2 * ρ)
  let D := H * B + H * B
  let K := 1 + (H + H) + B * (H + H) + B * (H + H) * ρ +
    (D + D) + (B * ((H + H) * ρ) + B * (D + D)) + D + (H + H) * B
  have hH : 0 ≤ H := by unfold H; positivity
  have hB₀ : 0 ≤ B := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hn₁ : 0 ≤ B * (H + H) := by positivity
  have hn₂ : 0 ≤ B * (H + H) * ρ := by positivity
  have hn₃ : 0 ≤ B * ((H + H) * ρ) + B * (D + D) := by positivity
  have hn₄ : 0 ≤ (H + H) * B := by positivity
  have hK : 1 ≤ K := by unfold K; linarith
  have hK₁ : H + H ≤ K := by unfold K; linarith
  have hK₂ : B * (H + H) ≤ K := by unfold K; linarith
  have hK₃ : B * (H + H) * ρ ≤ K := by unfold K; linarith
  have hK₄ : D + D ≤ K := by unfold K; linarith
  have hK₅ : B * ((H + H) * ρ) + B * (D + D) ≤ K := by unfold K; linarith
  have hK₆ : D ≤ K := by linarith
  have hK₇ : (H + H) * B ≤ K := by unfold K; linarith
  refine ⟨K, hK, ?_⟩
  intro F I d s y h hs hd hu ha hv hprod
  have hr := hR F I d s y h hs hd hu
  let a := front P F d
  let v : WaveFn := fun r x => -front P F (-d) r x
  let m := composeWave (dt η) a v
  let n := composeWave (dy η) a v
  let g : WaveFn := fun r x => gain P (F.p r x)
  have hvreg : Regular v s y := hr.b.neg
  have hareg : Regular a s y := hr.a
  have hn : Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ∈ 𝓝 (a s y, v s y) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ha, hv⟩
  have hη' : Regular η (a s y) (v s y) := hη.smooth_η.contDiffAt hn
  have hξ' : Regular ξ (a s y) (v s y) := hη.smooth_ξ.contDiffAt hn
  obtain ⟨hmp, hnp⟩ := open_partials (isOpen_Ioo.prod isOpen_Ioo) hη.smooth_η
  have hmreg : Regular (dt η) (a s y) (v s y) := hmp.contDiffAt hn
  have hnreg : Regular (dy η) (a s y) (v s y) := hnp.contDiffAt hn
  have hm : Regular m s y := regular_compose hmreg hareg hvreg
  have hn' : Regular n s y := regular_compose hnreg hareg hvreg
  have hg : Regular g s y := hr.g
  have hq := compose_derivs hη' hareg hvreg
  have hx := compose_derivs hξ' hareg hvreg
  have hmd := (compose_derivs hmreg hareg hvreg).2
  have hnd := (compose_derivs hnreg hareg hvreg).2
  obtain ⟨hmb, hnb, hpp, hpm, hmp', hmm⟩ :=
    entropy_partial_bounds hη hder ha hv
  have hmb' : |m s y| ≤ H * |a s y| := hmb
  have hnb' : |n s y| ≤ H * |a s y| := hnb
  have hay : |dy a s y| ≤ B * gradSize P F s y := hr.ay
  have hvy : |dy v s y| ≤ B * gradSize P F s y := hr.by'
  have hm' : |dy m s y| ≤ D * gradSize P F s y := by
    unfold m
    rw [hmd]
    exact add_control (const_control hpp hay) (const_control hpm hvy)
  have hn'' : |dy n s y| ≤ D * gradSize P F s y := by
    unfold n
    rw [hnd]
    exact add_control (const_control hmp' hay) (const_control hmm hvy)
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hj := gradSize_nonneg P F s y
  have har : |a s y| ≤ ρ := (abs_lt.mpr ha).le
  have hmn := sub_control hmb' hnb'
  have hmn' : |m s y - n s y| ≤ (H + H) * ρ :=
    hmn.trans (mul_le_mul_of_nonneg_left har (by positivity))
  have hg' : |g s y| ≤ B := hr.bg
  have hgy : |dy g s y| ≤ B * gradSize P F s y := hr.gy
  have hu' : dy (coeffU P F η d) s y = d * (dy m s y + dy n s y) :=
    (((regular_space hm).add (regular_space hn')).const_mul d).deriv
  have hs' : dy (coeffS P F η d) s y =
      dy g s y * (m s y - n s y) + g s y * (dy m s y - dy n s y) :=
    ((regular_space hg).mul ((regular_space hm).sub (regular_space hn'))).deriv
  refine {
    q := regular_compose hη' hareg hvreg
    v := (regular_const d s y).mul (regular_compose hξ' hareg hvreg)
    x := (regular_const d s y).mul (hm.add hn')
    z := hg.mul (hm.sub hn')
    a := hr.a
    b := hr.b
    bx := ?_
    bz := ?_
    bz₀ := ?_
    dx := ?_
    dz := ?_
    dq := ?_
    eq := ?_
  }
  · change |d * (m s y + n s y)| ≤ K * |a s y|
    rw [abs_mul, hd', one_mul]
    exact enlarge_control (add_control hmb' hnb') hK₁ (abs_nonneg _)
  · exact enlarge_control (const_control hg' hmn) hK₂ (abs_nonneg _)
  · exact (const_control hg' hmn).trans
      ((mul_le_mul_of_nonneg_left har hn₁).trans hK₃)
  · rw [hu', abs_mul, hd', one_mul]
    exact enlarge_control (add_control hm' hn'') hK₄ hj
  · rw [hs']
    have h₁ : |dy g s y * (m s y - n s y)| ≤
        B * ((H + H) * ρ) * gradSize P F s y := by
      rw [abs_mul]
      exact (mul_le_mul hgy hmn' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact enlarge_control (add_control h₁
      (const_control hg' (sub_control hm' hn''))) hK₅ hj
  · change |dy (composeWave η a v) s y| ≤ K * (|a s y| * gradSize P F s y)
    rw [hq.2]
    exact enlarge_control (add_control (mul_control hmb' hay)
      (mul_control hnb' hvy)) hK₆ (by positivity)
  · obtain ⟨E, hE, he₁, he₂⟩ := hr.eq
    have hp : dt ξ (a s y) (v s y) =
        P.chat (a s y - v s y) * m s y := hη.flux_p _ ha _ hv
    have hmflux : dy ξ (a s y) (v s y) =
        -(P.chat (a s y - v s y) * n s y) := hη.flux_m _ ha _ hv
    have hdv : dy (acousticV P F ξ d) s y =
        d * dy (composeWave ξ a v) s y :=
      ((regular_space (regular_compose hξ' hareg hvreg)).const_mul d).deriv
    have hid : dt (acousticQ P F η d) s y + dy (acousticV P F ξ d) s y -
        coeffU P F η d s y * dy (uFlux P F) s y -
        coeffS P F η d s y * dt F.S s y = (m s y - n s y) * E := by
      change dt (composeWave η a v) s y + dy (acousticV P F ξ d) s y -
        d * (m s y + n s y) * dy (uFlux P F) s y -
        g s y * (m s y - n s y) * dt F.S s y = _
      rw [hq.1, hdv, hx.2, hp, hmflux]
      exact acoustic_identity he₁ he₂
    rw [hid]
    have haf : |a s y| ≤ |F.rp P s y| + |F.rm P s y| := by
      unfold a front
      split
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · rw [abs_neg]
        exact le_add_of_nonneg_left (abs_nonneg _)
    have hcost : |a s y| * (|F.S s y| * |dy F.u s y|) ≤ cost P F s y := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haf (abs_nonneg _)) (abs_nonneg _)).trans hprod
    exact (mul_control hmn hE).trans
      (mul_le_mul hK₇ hcost (by positivity) (by linarith))

private noncomputable def stationaryCoeff (e : ℝ) (w : WaveFn) (s y : ℝ) : ℝ :=
  2 * e * w s y

private noncomputable def correctedFlux (P : FluidPar) (F : Flow) (η ξ : WaveFn)
    (d e : ℝ) (s y : ℝ) : ℝ :=
  acousticV P F ξ d s y -
    (coeffU P F η d s y * uFlux P F s y +
      (coeffS P F η d s y + stationaryCoeff e F.S s y) * heatFlux P F s y +
      stationaryCoeff e F.w₁ s y * shearFlux P F.w₁ F.R₁ s y +
      stationaryCoeff e F.w₂ s y * shearFlux P F.w₂ F.R₂ s y)

private lemma square_chain {q S w v : ℝ → ℝ} {q' S' w' v' x : ℝ}
    (e : ℝ) (hq : HasDerivAt q q' x) (hS : HasDerivAt S S' x)
    (hw : HasDerivAt w w' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun r => q r + e * (S r ^ 2 + w r ^ 2 + v r ^ 2))
      (q' + 2 * e * S x * S' + 2 * e * w x * w' + 2 * e * v x * v') x := by
  have h := hq.add ((((hS.pow 2).add (hw.pow 2)).add (hv.pow 2)).const_mul e)
  convert h using 1 <;> first | rfl | norm_num <;> ring

private lemma four_products {x z w v j k l m A B r q : ℝ}
    (hx : |x| ≤ A * r) (hz : |z| ≤ A * r)
    (hw : |w| ≤ A * r) (hv : |v| ≤ A * r)
    (hj : |j| ≤ B * q) (hk : |k| ≤ B * q)
    (hl : |l| ≤ B * q) (hm : |m| ≤ B * q) :
    |x * j + z * k + w * l + v * m| ≤ 4 * (A * B) * (r * q) := by
  have h := add_control (add_control (add_control (mul_control hx hj)
    (mul_control hz hk)) (mul_control hw hl)) (mul_control hv hm)
  exact h.trans_eq (by ring)

private lemma stationary_size (F : Flow) {e : ℝ} (he : e = 0 ∨ e = 1)
    (a s y : ℝ) :
    let w := Real.sqrt (a ^ 2 + e * stationary F s y)
    |a| ≤ w ∧ |stationaryCoeff e F.S s y| ≤ 2 * w ∧
    |stationaryCoeff e F.w₁ s y| ≤ 2 * w ∧ |stationaryCoeff e F.w₂ s y| ≤ 2 * w := by
  have hz : 0 ≤ stationary F s y := by unfold stationary; positivity
  have ha : |a| ≤ Real.sqrt (a ^ 2 + e * stationary F s y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (by rcases he with rfl | rfl <;> positivity)
  refine ⟨ha, ?_⟩
  rcases he with rfl | rfl
  · simp [stationaryCoeff, Real.sqrt_nonneg]
  · have h : ∀ x : ℝ, x ^ 2 ≤ stationary F s y →
        |2 * 1 * x| ≤ 2 * Real.sqrt (a ^ 2 + 1 * stationary F s y) := by
      intro x hx
      rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      linarith [sq_nonneg a]
    refine ⟨h _ ?_, h _ ?_, h _ ?_⟩ <;> unfold stationary <;>
      linarith [sq_nonneg (F.S s y), sq_nonneg (F.w₁ s y), sq_nonneg (F.w₂ s y)]

private lemma stationary_coeff_deriv {e s y j : ℝ} {w : WaveFn}
    (he : e = 0 ∨ e = 1) (hw : Regular w s y) (hb : |dy w s y| ≤ j) :
    Regular (stationaryCoeff e w) s y ∧
    |dy (stationaryCoeff e w) s y| ≤ 2 * j := by
  refine ⟨(regular_const (2 * e) s y).mul hw, ?_⟩
  have hd : dy (stationaryCoeff e w) s y = 2 * e * dy w s y :=
    ((regular_space hw).const_mul (2 * e)).deriv
  rw [hd, abs_mul]
  exact mul_le_mul (by rcases he with rfl | rfl <;> norm_num) hb
    (abs_nonneg _) (by norm_num)

private lemma residual_identity
    (qt vy x z a b c xt zt at' bt ct j k l m jy ky ly my S' w' v' src : ℝ)
    (hS : S' = ky + src) (hw : w' = ly) (hv : v' = my) :
    qt + a * S' + b * w' + c * v' +
      (vy - (xt * j + x * jy + ((zt + at') * k + (z + a) * ky) +
        (bt * l + b * ly) + (ct * m + c * my))) =
      (qt + vy - x * jy - z * S') + (z + a) * src -
        (xt * j + (zt + at') * k + bt * l + ct * m) := by
  rw [hS, hw, hv]
  ring

private lemma acoustic_continuity {P : FluidPar} {F : Flow} {η ξ : WaveFn}
    {d K s y : ℝ} (hd : d = 1 ∨ d = -1)
    (ha : AcousticPoint P F η ξ d K s y)
    (hv : ViscousPoint P F s y) :
    Regular (meeting P F) s y := by
  have h : Regular (F.rp P) s y ∧ Regular (F.rm P) s y := by
    have hp : front P F 1 = F.rp P := by
      funext r x
      simp [front]
    have hm : (fun r x => -front P F (-1) r x) = F.rm P := by
      funext r x
      norm_num [front]
    have hr : Regular (front P F 1) s y ∧ Regular (front P F (-1)) s y := by
      have h₁ := ha.a
      have h₂ := ha.b
      rcases hd with rfl | rfl
      · exact ⟨h₁, h₂⟩
      · rw [neg_neg] at h₂
        exact ⟨h₂, h₁⟩
    rw [← hp, ← hm]
    exact ⟨hr.1, hr.2.neg⟩
  exact ((hv.S.pow 2).mul ((h.1.pow 2).add (h.2.pow 2))).add
    ((h.1.pow 2).mul (h.2.pow 2))

private lemma entropy_regular {P : FluidPar} {F : Flow} {η ξ : WaveFn}
    {d e K s y : ℝ} (ha : AcousticPoint P F η ξ d K s y)
    (hv : ViscousPoint P F s y) :
    Regular (entropyQ P F η d e) s y ∧ Regular (target P F d e) s y ∧
    Regular (correctedFlux P F η ξ d e) s y := by
  have hz : Regular (stationary F) s y :=
    ((hv.S.pow 2).add (hv.w₁.pow 2)).add (hv.w₂.pow 2)
  have hk := regular_const e s y
  have h₂ := regular_const (2 * e) s y
  have hS : Regular (stationaryCoeff e F.S) s y := h₂.mul hv.S
  have hw : Regular (stationaryCoeff e F.w₁) s y := h₂.mul hv.w₁
  have hu : Regular (stationaryCoeff e F.w₂) s y := h₂.mul hv.w₂
  exact ⟨ha.q.add (hk.mul hz), (ha.a.pow 2).add (hk.mul hz),
    ha.v.sub ((((ha.x.mul hv.ju).add ((ha.z.add hS).mul hv.js)).add
      (hw.mul hv.j₁)).add (hu.mul hv.j₂))⟩

private noncomputable def fullBound (P : FluidPar) (C K : ℝ) : ℝ :=
  K + (K + 2) * C + 4 * ((K + 2) * viscBound P) + 6

set_option maxHeartbeats 1000000 in
private lemma full_estimates {P : FluidPar} {F : Flow} {η ξ : WaveFn}
    {C K d e s y : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (he : e = 0 ∨ e = 1) (hu : F.absU s y ≤ 1 / 2)
    (hsrc : |F.src s y| ≤ C * diss F s y)
    (ha : AcousticPoint P F η ξ d K s y) (hv : ViscousPoint P F s y) :
    residual (entropyQ P F η d e) (correctedFlux P F η ξ d e) s y ≤
      fullBound P C K * cost P F s y ∧
    |correctedFlux P F η ξ d e s y - acousticV P F ξ d s y| +
      |dy (entropyQ P F η d e) s y| ≤
      fullBound P C K * (Real.sqrt (target P F d e s y) * gradSize P F s y) := by
  let q := acousticQ P F η d
  let V := acousticV P F ξ d
  let X := coeffU P F η d
  let Z := coeffS P F η d
  let a := stationaryCoeff e F.S
  let b := stationaryCoeff e F.w₁
  let c := stationaryCoeff e F.w₂
  let j := uFlux P F
  let k := heatFlux P F
  let l := shearFlux P F.w₁ F.R₁
  let m := shearFlux P F.w₂ F.R₂
  let W := Real.sqrt (target P F d e s y)
  let J := gradSize P F s y
  let R := cost P F s y
  let L := viscBound P
  have hK₀ : 0 ≤ K := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hL : 0 ≤ L := by unfold L viscBound; positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := gradSize_nonneg P F s y
  have hR : 0 ≤ R := cost_nonneg P F s y
  have hJJ : J * J = R := gradSize_sq P F s y
  have hSR : |F.src s y| ≤ C * R :=
    hsrc.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (meeting_nonneg P F s y)) hC₀)
  obtain ⟨_, _, hS, hw, hv', _⟩ := component_gradients P F s y
  obtain ⟨hra, hda⟩ := stationary_coeff_deriv he hv.S hS
  obtain ⟨hrb, hdb⟩ := stationary_coeff_deriv he hv.w₁ hw
  obtain ⟨hrc, hdc⟩ := stationary_coeff_deriv he hv.w₂ hv'
  obtain ⟨haf, hab, hbb, hcb⟩ := stationary_size F he (front P F d s y) s y
  have hX : |X s y| ≤ K * W := ha.bx.trans (mul_le_mul_of_nonneg_left haf hK₀)
  have hZ : |Z s y| ≤ K * W := ha.bz.trans (mul_le_mul_of_nonneg_left haf hK₀)
  have hXa : |X s y| ≤ (K + 2) * W := enlarge_control hX (by linarith) hW
  have hZa : |Z s y + a s y| ≤ (K + 2) * W := add_control hZ hab
  have hB : |b s y| ≤ (K + 2) * W := enlarge_control hbb (by linarith) hW
  have hD : |c s y| ≤ (K + 2) * W := enlarge_control hcb (by linarith) hW
  have hXa' : |dy X s y| ≤ (K + 2) * J := enlarge_control ha.dx (by linarith) hJ
  have hZa' : |dy Z s y + dy a s y| ≤ (K + 2) * J := add_control ha.dz hda
  have hB' : |dy b s y| ≤ (K + 2) * J := enlarge_control hdb (by linarith) hJ
  have hD' : |dy c s y| ≤ (K + 2) * J := enlarge_control hdc (by linarith) hJ
  have hval : |X s y * j s y + (Z s y + a s y) * k s y +
      b s y * l s y + c s y * m s y| ≤ 4 * ((K + 2) * L) * (W * J) :=
    four_products hXa hZa hB hD hv.bu hv.bs hv.b₁ hv.b₂
  have hgrad : |dy X s y * j s y + (dy Z s y + dy a s y) * k s y +
      dy b s y * l s y + dy c s y * m s y| ≤ 4 * ((K + 2) * L) * R := by
    rw [← hJJ]
    exact four_products hXa' hZa' hB' hD' hv.bu hv.bs hv.b₁ hv.b₂
  have hS₀ : |F.S s y| ≤ 1 := by
    unfold Flow.absU at hu
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have ha₀ : |a s y| ≤ 2 := by
    change |2 * e * F.S s y| ≤ 2
    rw [abs_mul]
    simpa using mul_le_mul (show |2 * e| ≤ 2 by
      rcases he with rfl | rfl <;> norm_num) hS₀ (abs_nonneg _) (by norm_num)
  have hZa₀ : |Z s y + a s y| ≤ K + 2 :=
    (abs_add_le _ _).trans (add_le_add ha.bz₀ ha₀)
  have hsource : |(Z s y + a s y) * F.src s y| ≤ (K + 2) * C * R :=
    const_control hZa₀ hSR
  have hqt : dt (entropyQ P F η d e) s y =
      dt q s y + a s y * dt F.S s y + b s y * dt F.w₁ s y +
        c s y * dt F.w₂ s y :=
    (square_chain e (regular_time ha.q) (regular_time hv.S)
      (regular_time hv.w₁) (regular_time hv.w₂)).deriv
  have hqy : dy (entropyQ P F η d e) s y =
      dy q s y + a s y * dy F.S s y + b s y * dy F.w₁ s y +
        c s y * dy F.w₂ s y :=
    (square_chain e (regular_space ha.q) (regular_space hv.S)
      (regular_space hv.w₁) (regular_space hv.w₂)).deriv
  have hfy : dy (correctedFlux P F η ξ d e) s y =
      dy V s y - (dy X s y * j s y + X s y * dy j s y +
        ((dy Z s y + dy a s y) * k s y + (Z s y + a s y) * dy k s y) +
        (dy b s y * l s y + b s y * dy l s y) +
        (dy c s y * m s y + c s y * dy m s y)) :=
    ((regular_space ha.v).sub
      (((((regular_space ha.x).mul (regular_space hv.ju)).add
        (((regular_space ha.z).add (regular_space hra)).mul (regular_space hv.js))).add
        ((regular_space hrb).mul (regular_space hv.j₁))).add
        ((regular_space hrc).mul (regular_space hv.j₂)))).deriv
  constructor
  · unfold residual
    rw [hqt, hfy]
    have hid := residual_identity (dt q s y) (dy V s y) (X s y) (Z s y)
      (a s y) (b s y) (c s y) (dy X s y) (dy Z s y) (dy a s y) (dy b s y)
      (dy c s y) (j s y) (k s y) (l s y) (m s y) (dy j s y) (dy k s y)
      (dy l s y) (dy m s y) (dt F.S s y) (dt F.w₁ s y) (dt F.w₂ s y)
      (F.src s y) hv.eqS hv.eq₁ hv.eq₂
    rw [hid]
    have hbase : |dt q s y + dy V s y - X s y * dy j s y -
        Z s y * dt F.S s y| ≤ K * R := ha.eq
    apply (sub_control (add_control hbase hsource) hgrad).trans
    apply mul_le_mul_of_nonneg_right _ hR
    unfold fullBound L
    linarith
  · have hflux : |correctedFlux P F η ξ d e s y - acousticV P F ξ d s y| ≤
        4 * ((K + 2) * L) * (W * J) := by
      change |V s y - (X s y * j s y + (Z s y + a s y) * k s y +
        b s y * l s y + c s y * m s y) - V s y| ≤ _
      rw [sub_right_comm, sub_self, zero_sub, abs_neg]
      exact hval
    have hdq : |dy q s y| ≤ K * (W * J) :=
      ha.dq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right haf hJ) hK₀)
    have hsg : |dy F.S s y| ≤ 1 * J := by simpa only [one_mul] using hS
    have hwg : |dy F.w₁ s y| ≤ 1 * J := by simpa only [one_mul] using hw
    have hvg : |dy F.w₂ s y| ≤ 1 * J := by simpa only [one_mul] using hv'
    have hdy : |dy (entropyQ P F η d e) s y| ≤ (K + 6) * (W * J) := by
      rw [hqy]
      have h' := add_control (add_control (add_control hdq (mul_control hab hsg))
        (mul_control hbb hwg)) (mul_control hcb hvg)
      exact h'.trans_eq (by ring)
    apply (add_le_add hflux hdy).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hW hJ)
    unfold fullBound L
    linarith [mul_nonneg (by linarith : 0 ≤ K + 2) hC₀]

/-- The viscous flux is linear in the gradients and vanishes with the wave. -/
private lemma local_entropy_flux (P : FluidPar) {C ρ A : ℝ} (hC : 1 ≤ C)
    (hρ : 0 < ρ) {η ξ : WaveFn} (hη : IsPlusEntropy P 2 ρ A η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r|) :
    ∃ H ≥ (1 : ℝ), ∀ (T t d e : ℝ) (F : Flow) (Jst : WaveFn),
      T < t → LateFlow P C T F Jst → (d = 1 ∨ d = -1) → (e = 0 ∨ e = 1) →
      (∀ s ≥ T, ∀ y, |F.src s y| ≤ C * diss F s y) →
      (∀ s ≥ T, ∀ y,
        (|F.rp P s y| + |F.rm P s y|) * |F.S s y| * |dy F.u s y| ≤ cost P F s y) →
      (∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2) →
      (∀ s ∈ Icc T t, ∀ y,
        front P F d s y ∈ Ioo (-ρ) ρ ∧ -front P F (-d) s y ∈ Ioo (-ρ) ρ) →
      ∃ f : WaveFn,
        SmoothPair T t (entropyQ P F η d e) f ∧
        OnStrip T t (target P F d e) ∧
        OnStrip T t (fun s y => F.absU s y ^ 2) ∧
        OnStrip T t (diss F) ∧ OnStrip T t (meeting P F) ∧
        ∀ s ∈ Icc T t, ∀ y,
          residual (entropyQ P F η d e) f s y ≤ H * cost P F s y ∧
          |f s y - d * ξ (front P F d s y) (-front P F (-d) s y)| +
            |dy (entropyQ P F η d e) s y| ≤
            H * (Real.sqrt (target P F d e s y) * Real.sqrt (cost P F s y)) := by
  obtain ⟨K, hK, hac⟩ := acoustic_points P hρ hη hder
  have hK₀ : 0 ≤ K := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hvb : 0 ≤ viscBound P := by unfold viscBound; positivity
  have hH : 1 ≤ fullBound P C K := by
    unfold fullBound
    linarith [mul_nonneg (by linarith : 0 ≤ K + 2) hC₀,
      mul_nonneg (by linarith : 0 ≤ K + 2) hvb]
  refine ⟨fullBound P C K, hH, ?_⟩
  intro T t d e F Jst ht hF hd he hsrc hprod hu hin
  have hsI : ∀ s ∈ Icc T t, s ∈ Ioi (T - 1) := by
    intro s hs
    show T - 1 < s
    linarith [hs.1]
  have ha : ∀ s ∈ Icc T t, ∀ y, AcousticPoint P F η ξ d K s y := by
    intro s hs y
    exact hac F _ d s y hF.solves (hsI s hs) hd (hu s hs y)
      (hin s hs y).1 (hin s hs y).2 (hprod s hs.1 y)
  have hv : ∀ s ∈ Icc T t, ∀ y, ViscousPoint P F s y :=
    fun s hs y => viscous_point hF.solves (hsI s hs) y (hu s hs y)
  have hr : ∀ s ∈ Icc T t, ∀ y,
      Regular (entropyQ P F η d e) s y ∧ Regular (target P F d e) s y ∧
      Regular (correctedFlux P F η ξ d e) s y :=
    fun s hs y => entropy_regular (ha s hs y) (hv s hs y)
  obtain ⟨hcU, hdi⟩ := fluid_continuity (t := t) hF
  refine ⟨correctedFlux P F η ξ d e,
    regular_pair (fun s hs y => (hr s hs y).1) (fun s hs y => (hr s hs y).2.2),
    regular_strip (fun s hs y => (hr s hs y).2.1), hcU, hdi,
    regular_strip (fun s hs y => acoustic_continuity hd (ha s hs y) (hv s hs y)), ?_⟩
  intro s hs y
  exact full_estimates hC hK he (hu s hs y) (hsrc s hs.1 y) (ha s hs y) (hv s hs y)

/-- The equations for the quadratic entropy and the three stationary components. -/
private lemma entropy_law (P : FluidPar) {C Ds ρ A : ℝ} (hC : 1 ≤ C) (hD : 0 < Ds)
    (hρ : 0 < ρ) {η ξ : WaveFn} (hη : IsPlusEntropy P 2 ρ A η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r|) :
    ∃ T₀ ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ), ∀ (T t d e : ℝ) (F : Flow) (Jst : WaveFn),
      T₀ ≤ T → T < t → LateFlow P C T F Jst → (d = 1 ∨ d = -1) → (e = 0 ∨ e = 1) →
      (∀ s ≥ T, ∀ y, |F.src s y| ≤ C * diss F s y) →
      (∀ s ≥ T, ∀ y,
        (|F.rp P s y| + |F.rm P s y|) * |F.S s y| * |dy F.u s y| ≤ cost P F s y) →
      ∃ f : WaveFn, EntropyLaw P Ds T t K ρ A d e F η ξ f := by
  obtain ⟨L, hL, hfront⟩ := front_control P
  obtain ⟨H, hH, hlocal⟩ := local_entropy_flux P hC hρ hη hder
  let c := Real.sqrt P.γ
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith [P.one_lt_γ])
  have hL' : 0 < L := by linarith
  let m := min (1 / 4) (c / 4)
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  let ε := min (1 / 2) (min (ρ / (2 * L)) (m / ((|A| + 1) * L)))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨T₀, hT₀, hlate⟩ := late_small hC hε
  let E := ((1 + Ds) * H) ^ 2 / c
  let G := c / 4 * (L ^ 2 + 3) + (c + 1) * L ^ 2
  let K := max (max H (2 * L ^ 2 + 3)) (max E G)
  have hHK : H ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hQK : 2 * L ^ 2 + 3 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hEK : E ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hGK : G ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T₀, hT₀, K, hH.trans hHK, ?_⟩
  intro T t d e F Jst hT ht hF hd he hsrc hprod
  have hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ ε := by
    intro s hs y
    have hj : 0 ≤ Jst s y := by
      apply le_trans _ (hF.J_le s hs.1 y)
      unfold Flow.absDU Flow.absDR
      positivity
    exact (le_add_of_nonneg_right hj).trans
      ((hF.size s hs.1 y).trans (hlate s (hT.trans hs.1)))
  have hsum : ∀ s ∈ Icc T t, ∀ y,
      |front P F d s y| + |-front P F (-d) s y| ≤ L * F.absU s y := by
    intro s hs y
    exact hfront F s y d
      (hF.solves.p_pos s (show T - 1 < s by linarith [hs.1]) y)
  have hin : ∀ s ∈ Icc T t, ∀ y,
      front P F d s y ∈ Ioo (-ρ) ρ ∧ -front P F (-d) s y ∈ Ioo (-ρ) ρ := by
    intro s hs y
    have hε' : ε ≤ ρ / (2 * L) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hx := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp
      ((hu s hs y).trans hε')
    have hr := hsum s hs y
    have ha : |front P F d s y| < ρ := by
      linarith [abs_nonneg (-front P F (-d) s y)]
    have hb : |-front P F (-d) s y| < ρ := by
      linarith [abs_nonneg (front P F d s y)]
    exact ⟨abs_lt.mp ha, abs_lt.mp hb⟩
  have hsmall : ∀ s ∈ Icc T t, ∀ y,
      A * (|front P F d s y| + |-front P F (-d) s y|) ≤ m := by
    intro s hs y
    have hε' : ε ≤ m / ((|A| + 1) * L) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hx := (le_div_iff₀ (by positivity : 0 < (|A| + 1) * L)).mp
      ((hu s hs y).trans hε')
    calc
      _ ≤ (|A| + 1) * (|front P F d s y| + |-front P F (-d) s y|) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (by positivity)
      _ ≤ (|A| + 1) * (L * F.absU s y) :=
        mul_le_mul_of_nonneg_left (hsum s hs y) (by positivity)
      _ ≤ m := by linarith
  obtain ⟨f, hf, hw, hu', hdi, hme, hest⟩ :=
    hlocal T t d e F Jst ht hF hd he hsrc hprod
      (fun s hs y => (hu s hs y).trans (min_le_left _ _)) hin
  have hval : ∀ s ∈ Icc T t, ∀ y,
      |entropyQ P F η d e s y| ≤ (2 * L ^ 2 + 3) * F.absU s y ^ 2 ∧
      |d * ξ (front P F d s y) (-front P F (-d) s y)| ≤
        (c + 1) * L ^ 2 * F.absU s y ^ 2 ∧
      target P F d e s y ≤ (L ^ 2 + 3) * F.absU s y ^ 2 := by
    intro s hs y
    obtain ⟨ha, hv⟩ := hin s hs y
    obtain ⟨hq, hx⟩ := hη.main _ ha _ hv
    have hz : 0 ≤ stationary F s y := by unfold stationary; positivity
    have hm' : m ≤ 1 := (min_le_left _ _).trans (by norm_num)
    exact entropy_values hc hd he hz (stationary_control F s y) (hsum s hs y)
      ((hsmall s hs y).trans hm') hq hx
  refine ⟨f, {
    smooth := hf
    cW := hw
    cU := hu'
    cdiss := hdi
    cmeet := hme
    inside := hin
    small := hsmall
    size := ?_
    flux := ?_
    source := ?_
    correction := ?_
  }⟩
  · intro s hs y
    exact (hval s hs y).1.trans (mul_le_mul_of_nonneg_right hQK (sq_nonneg _))
  · intro s hs y
    have hR := cost_nonneg P F s y
    have hW := target_nonneg P F he (d := d) s y
    have hb := (absorb_flux hc hD hW hR (hest s hs y).2).2
    obtain ⟨_, hx, hw'⟩ := hval s hs y
    have hw'' := mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ c / 4)
    have h₁ := mul_le_mul_of_nonneg_right hGK (sq_nonneg (F.absU s y))
    have h₂ := mul_le_mul_of_nonneg_right hEK hR
    unfold G at h₁
    unfold E at h₂
    linarith only [hb, hx, hw'', h₁, h₂]
  · intro s hs y
    exact (hest s hs y).1.trans
      (mul_le_mul_of_nonneg_right hHK (cost_nonneg P F s y))
  · intro s hs y
    have hR := cost_nonneg P F s y
    have hW := target_nonneg P F he (d := d) s y
    have hb := (absorb_flux hc hD hW hR (hest s hs y).2).1
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hEK hR))

private lemma entropy_pair {P : FluidPar} {Ds T t K ρ A d e : ℝ}
    {F : Flow} {η ξ f : WaveFn}
    (hc : 0 < Real.sqrt P.γ) (hd : d = 1 ∨ d = -1) (he : e = 0 ∨ e = 1)
    (happrox : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |η r v - r ^ 2| ≤ A * (|r| + |v|) * r ^ 2 ∧
      |ξ r v - Real.sqrt P.γ * r ^ 2| ≤ A * (|r| + |v|) * r ^ 2)
    (h : EntropyLaw P Ds T t K ρ A d e F η ξ f) :
    CrossingPair P Ds (-d * e * Real.sqrt P.γ) T t K (Real.sqrt P.γ) (-d)
      F (target P F d e) (entropyQ P F η d e) f := by
  have ha : ∀ s ∈ Icc T t, ∀ y,
      |entropyQ P F η d e s y| ≤ 2 * target P F d e s y ∧
      Real.sqrt P.γ / 2 * target P F d e s y ≤
        -d * ((-d * e * Real.sqrt P.γ) * entropyQ P F η d e s y -
          f s y - Ds * dy (entropyQ P F η d e) s y) + K * cost P F s y := by
    intro s hs y
    obtain ⟨hr, hv⟩ := h.inside s hs y
    obtain ⟨hu, hx⟩ := happrox _ hr _ hv
    have hz : 0 ≤ stationary F s y := by unfold stationary; positivity
    exact entropy_algebra hc hz hd he (h.small s hs y) hu hx (h.correction s hs y)
  exact {
    smooth := h.smooth
    cW := h.cW
    cU := h.cU
    cdiss := h.cdiss
    cmeet := h.cmeet
    W_nonneg := fun s _ y => target_nonneg P F he s y
    sign := by rcases hd with rfl | rfl <;> norm_num
    size := h.size
    compare := fun s hs y => (ha s hs y).1
    flux := h.flux
    source := h.source
    separation := fun s hs y => (ha s hs y).2
  }

private lemma exists_crossing_pair (P : FluidPar) {C Ds : ℝ}
    (hC : 1 ≤ C) (hD : 0 < Ds) :
    ∃ T₀ ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ), ∀ (T t d e : ℝ) (F : Flow) (Jst : WaveFn),
      T₀ ≤ T → T < t → LateFlow P C T F Jst → (d = 1 ∨ d = -1) → (e = 0 ∨ e = 1) →
      ∃ q f : WaveFn, CrossingPair P Ds (-d * e * Real.sqrt P.γ) T t K
        (Real.sqrt P.γ) (-d) F (target P F d e) q f := by
  obtain ⟨ρ, hρ, A, η, ξ, hη, haux⟩ := exists_quadraticEntropy P
  have hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r| := by
    intro r hr v hv
    have h := haux r hr v hv
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  have happ : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |η r v - r ^ 2| ≤ A * (|r| + |v|) * r ^ 2 ∧
      |ξ r v - Real.sqrt P.γ * r ^ 2| ≤ A * (|r| + |v|) * r ^ 2 := by
    intro r hr v hv
    exact ⟨(haux r hr v hv).1, (haux r hr v hv).2.1⟩
  obtain ⟨T₀, hT₀, K, hK, hbuild⟩ := entropy_law P hC hD hρ hη hder
  refine ⟨T₀, hT₀, K, hK, ?_⟩
  intro T t d e F Jst hT ht hF hd he
  obtain ⟨f, hf⟩ := hbuild T t d e F Jst hT ht hF hd he
    (fun _ hs y => source_le_diss (by linarith) hF hs y)
    (fun s _ y => product_le_cost P F s y)
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.2 (by linarith [P.one_lt_γ])
  exact ⟨entropyQ P F η d e, f, entropy_pair hc hd he happ hf⟩

private lemma density_sup {Ds : ℝ} (hD : 0 < Ds) :
    ∃ κ > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ (bs T t y₀ : ℝ) (β ψ : WaveFn),
      T < t →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) →
      (∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ) →
      BackDensity Ds bs T t y₀ β ψ → ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B := by
  obtain ⟨κ, hκ, B, hB, h⟩ := backDensity_bounds hD
  refine ⟨κ, hκ, B, hB, ?_⟩
  intro bs T t y₀ β ψ ht hβ hb hψ
  let E := ∫ s in T..t, ∫ y, ψ s y * β s y ^ 2
  exact (h bs T t y₀ (max 0 E) β ψ ht hβ hb hψ
    (le_max_right _ _) (le_max_left _ _)).1

/-- **Lemma 6.6 (crossing):** in the mean with the weight `ψ` each wave crosses the way of `ψ` only once. The bound does not depend on the length of the time
interval. -/
theorem late_cross (P : FluidPar) {C Ds : ℝ} (hC : 1 ≤ C) (hD : 0 < Ds) : ∃ κ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ),
    ∀ (T t bs y₀ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → T < t →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) → (∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ) → BackDensity Ds bs T t y₀ β ψ →
        (bs = Real.sqrt P.γ → (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
          (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤ ENNReal.ofReal C') ∧
        (bs = -Real.sqrt P.γ → (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
          (ψ s y * (F.rp P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤ ENNReal.ofReal C') ∧
        (bs = 0 → (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * (F.rp P s y ^ 2 + F.rm P s y ^ 2))) ≤ ENNReal.ofReal C') := by
  obtain ⟨κ, hκ, B, hB, hsup⟩ := density_sup hD
  obtain ⟨T₀, hT₀, K, hK, hpairs⟩ := exists_crossing_pair P hC hD
  let c := Real.sqrt P.γ
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith [P.one_lt_γ])
  let A := crossingBound C K B c
  have hC₀ : 0 ≤ C := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hA : 0 ≤ A := by
    unfold A crossingBound
    positivity
  refine ⟨min κ (c / 8), lt_min hκ (by positivity), T₀, hT₀,
    max 1 (2 * A), le_max_left _ _, ?_⟩
  intro T t bs y₀ F Jst β ψ hT hF ht hβ hb hψ
  have hb₁ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ :=
    fun s hs y => (hb s hs y).trans (min_le_left _ _)
  have hb₂ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ c / 8 :=
    fun s hs y => (hb s hs y).trans (min_le_right _ _)
  have hψB := hsup bs T t y₀ β ψ ht hβ hb₁ hψ
  have single : ∀ d e : ℝ, (d = 1 ∨ d = -1) → (e = 0 ∨ e = 1) →
      bs = -d * e * c →
      OnStrip T t (fun s y => ψ s y * target P F d e s y) ∧
      (∀ s ∈ Icc T t, ∀ y, 0 ≤ ψ s y * target P F d e s y) ∧
      (∀ a b : ℝ, a ≤ b →
        box T t a b (fun s y => ψ s y * target P F d e s y) ≤ A) := by
    intro d e hd he hbs
    obtain ⟨q, f, hp⟩ := hpairs T t d e F Jst hT ht hF hd he
    have hp' : CrossingPair P Ds bs T t K c (-d) F (target P F d e) q f := by
      rw [hbs]
      exact hp
    refine ⟨hψ.smooth.continuousOn.mul hp'.cW, ?_, ?_⟩
    · exact fun s hs y => mul_nonneg (hψ.pos s hs y).le (hp'.W_nonneg s hs y)
    · exact crossing_box hC₀ hD ht hK₀ hc hB₀ hF hβ hb₂ hψ hψB hp'
  have hA' : A ≤ max 1 (2 * A) := by
    exact le_trans (by linarith : A ≤ 2 * A) (le_max_right _ _)
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  constructor
  · intro hbs
    obtain ⟨hg, hn, hi⟩ := single (-1) 1 (Or.inr rfl) (Or.inr rfl)
      (by change bs = -(-1 : ℝ) * 1 * Real.sqrt P.γ; simpa using hbs)
    have h := box_exhaust hg hn (fun a b hab => (hi a b hab).trans hA')
    simpa [target, front, stationary, hneg, ← add_assoc] using h
  constructor
  · intro hbs
    obtain ⟨hg, hn, hi⟩ := single 1 1 (Or.inl rfl) (Or.inr rfl)
      (by change bs = -(1 : ℝ) * 1 * Real.sqrt P.γ; simpa using hbs)
    have h := box_exhaust hg hn (fun a b hab => (hi a b hab).trans hA')
    simpa [target, front, stationary, ← add_assoc] using h
  · intro hbs
    obtain ⟨hgp, hnp, hip⟩ := single 1 0 (Or.inl rfl) (Or.inl rfl) (by simp [hbs])
    obtain ⟨hgm, hnm, him⟩ := single (-1) 0 (Or.inr rfl) (Or.inl rfl) (by simp [hbs])
    let g : WaveFn := fun s y =>
      ψ s y * target P F 1 0 s y + ψ s y * target P F (-1) 0 s y
    have hg : OnStrip T t g := hgp.add hgm
    have hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ g s y :=
      fun s hs y => add_nonneg (hnp s hs y) (hnm s hs y)
    have hi : ∀ a b : ℝ, a ≤ b → box T t a b g ≤ max 1 (2 * A) := by
      intro a b hab
      unfold g
      rw [box_add a b hgp hgm]
      exact (show _ ≤ 2 * A by linarith [hip a b hab, him a b hab]).trans
        (le_max_right _ _)
    have h := box_exhaust hg hn hi
    simpa [g, target, front, hneg, mul_add] using h

end DiffusionWaves
