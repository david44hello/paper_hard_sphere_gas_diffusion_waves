-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.EnergyZeroAuxA

public import DiffusionWaves.Fluid.EnergyZeroAuxB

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
  exact hi.integral_prod_left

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

/-- The energy of the fluid is integrable at each late time. -/
theorem absU_sq_integrable {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ}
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

private abbrev Regular (g : WaveFn) (s y : ℝ) :=
  ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (s, y)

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

private lemma regular_space {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (g s) (dy g s y) y := by
  have hp : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hp).differentiableAt.hasDerivAt

private lemma regular_line {g : WaveFn} {s x v : ℝ} (h : Regular g s (x + v * s)) :
    HasDerivAt (fun r => g r (x + v * r)) (dt g s (x + v * s) + v * dy g s (x + v * s)) s := by
  have hp : HasDerivAt (fun r : ℝ => (r, x + v * r)) ((1 : ℝ), v) s := by
    refine (hasDerivAt_id' s).prodMk ?_
    simpa using ((hasDerivAt_id' s).const_mul v).const_add x
  have hd := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry g) s
    (h.differentiableAt (by simp)).hasFDerivAt hp
  have he : fderiv ℝ (Function.uncurry g) (s, x + v * s) ((1 : ℝ), v) =
      dt g s (x + v * s) + v * dy g s (x + v * s) := by
    rw [(regular_axes h).1, (regular_axes h).2]
    rw [show ((1 : ℝ), v) = ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, smul_eq_mul]
  rw [← he]
  exact hd

private lemma regular_conts {E : Set (ℝ × ℝ)} {g : WaveFn}
    (hg : ∀ z ∈ E, Regular g z.1 z.2) :
    ContinuousOn (Function.uncurry g) E ∧ ContinuousOn (Function.uncurry (dt g)) E ∧
      ContinuousOn (Function.uncurry (dy g)) E := by
  have hc : ContinuousOn (fderiv ℝ (Function.uncurry g)) E := by
    intro z hz
    exact ((hg z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  refine ⟨fun z hz => (hg z hz).continuousAt.continuousWithinAt, ?_, ?_⟩
  · have ht : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z (1, 0)) E :=
      hc.clm_apply continuousOn_const
    exact ht.congr (fun z hz => (regular_axes (hg z hz)).1)
  · have hy : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z (0, 1)) E :=
      hc.clm_apply continuousOn_const
    exact hy.congr (fun z hz => (regular_axes (hg z hz)).2)

/-- A function in the coordinates that move with the speed `v`. -/
private def moved (v : ℝ) (f : WaveFn) (s x : ℝ) : ℝ := f s (x + v * s)

private lemma moved_cont {v : ℝ} {f : WaveFn} {I J : Set ℝ} (hIJ : J ⊆ I)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) :
    ContinuousOn (Function.uncurry (moved v f)) (J ×ˢ univ) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, z.2 + v * z.1)) := by fun_prop
  exact hf.comp hc.continuousOn (fun _ hz => ⟨hIJ hz.1, mem_univ _⟩)

private lemma moved_lintegral (v : ℝ) (f : WaveFn) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal (moved v f s x)) = ∫⁻ y, ENNReal.ofReal (f s y) :=
  lintegral_add_right_eq_self (fun y => ENNReal.ofReal (f s y)) (v * s)

/-- The tail of a finite integral is small. -/
private lemma small_tail {T C : ℝ} {φ : ℝ → ENNReal}
    (h : (∫⁻ s in Ici T, φ s) ≤ ENNReal.ofReal C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in atTop, (∫⁻ s in Ici a, φ s) ≤ ENNReal.ofReal η := by
  let ν : Measure ℝ := volume.withDensity φ
  have hν : ∀ a, ν (Ici a) = ∫⁻ s in Ici a, φ s := fun a => withDensity_apply φ measurableSet_Ici
  have ht : Tendsto (ν ∘ fun a : ℝ => Ici a) atTop (𝓝 (ν (⋂ a : ℝ, Ici a))) := by
    apply tendsto_measure_iInter_atTop (fun a => measurableSet_Ici.nullMeasurableSet)
      (fun a b hab => Ici_subset_Ici.mpr hab)
    refine ⟨T, ?_⟩
    rw [hν]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have he : (⋂ a : ℝ, Ici a) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have := mem_iInter.mp hx (x + 1)
    simp only [mem_Ici] at this
    linarith
  rw [he, measure_empty] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with a ha
  rw [← hν]
  exact ha.le

private lemma energyDiss_nonneg (F : Flow) (s y : ℝ) : 0 ≤ energyDiss F s y := by
  unfold energyDiss
  positivity

private lemma energyMeet_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) : 0 ≤ energyMeet P F s y := by
  unfold energyMeet
  positivity

private lemma energyDiss_le {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    energyDiss F s y ≤ Jst s y ^ 2 + F.absDR 1 s y ^ 2 := by
  have hn : 0 ≤ F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y := by
    unfold Flow.absDU Flow.absDR
    positivity
  have := pow_le_pow_left₀ hn (hF.J_le s hs y) 2
  unfold energyDiss
  linarith

private lemma absU_box {P : FluidPar} {C T a t v : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) (ha : T ≤ a) (hat : a ≤ t)
    (hu : OnStrip a t (moved v (fun s y => F.absU s y ^ 2))) (c d : ℝ) :
    box a t c d (moved v (fun s y => F.absU s y ^ 2)) ≤ (t - a) * C := by
  calc
    _ ≤ ∫ _s in Icc a t, C := by
      apply setIntegral_mono_on (strip_int_outer hu c d)
        (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc
      intro s hs
      have hsT : T ≤ s := ha.trans hs.1
      have hi : Integrable (moved v (fun s y => F.absU s y ^ 2) s) volume :=
        (absU_sq_integrable hF hsT).comp_add_right (v * s)
      have he : (∫ x, moved v (fun s y => F.absU s y ^ 2) s x) = sq F.absU s :=
        integral_add_right_eq_self (fun y => F.absU s y ^ 2) (v * s)
      exact (setIntegral_le_integral hi
        (Eventually.of_forall (fun y => sq_nonneg (F.absU s (y + v * s))))).trans
          (he.le.trans (hF.U_sq s hsT))
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hat)]

/-- The flux and the source are small in the mean for late times. -/
private lemma law_error {P : FluidPar} {C T A v : ℝ} {F : Flow} {Jst q f g h : WaveFn}
    (hF : LateFlow P C T F Jst) (hA : T ≤ A)
    (hd : ∀ t, OnStrip A t (energyDiss F)) (hm : ∀ t, OnStrip A t (energyMeet P F))
    (hu : ∀ t, OnStrip A t (fun s y => F.absU s y ^ 2)) (hl : WaveLaw P F A v q f)
    (cg : ContinuousOn (Function.uncurry g) (Ici A ×ˢ univ))
    (ch : ContinuousOn (Function.uncurry h) (Ici A ×ˢ univ))
    (eg : ∀ s x, g s x = f s (x + v * s) - v * q s (x + v * s))
    (eh : ∀ s x, h s x = dt q s (x + v * s) + dy f s (x + v * s)) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t ≥ a, ∀ L > (0 : ℝ), ∀ k ≥ (0 : ℝ),
      (∫ s in Icc a t, ∫ x in Icc (-L) L, (|h s x| + k * |g s x|)) ≤ ε + k * (ε * t) := by
  intro ε hε
  have hC : 0 ≤ C := le_trans (integral_nonneg (fun y => sq_nonneg _)) (hF.U_sq T le_rfl)
  obtain ⟨H, hH, hsrc⟩ := hl.source
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδC : δ * C ≤ ε / 2 := by
    have : δ * (2 * (C + 1)) = ε := by unfold δ; field_simp
    linarith
  obtain ⟨K, hK, A', hA', hflux⟩ := hl.flux δ hδ
  let η := ε / (4 * (H + K + 1))
  have hη : 0 < η := by unfold η; positivity
  have hηe : 4 * (H + K + 1) * η = ε := by unfold η; field_simp
  have hηH : 2 * H * η ≤ ε := by nlinarith [mul_nonneg hK hη.le, mul_nonneg hH hη.le]
  have hηK : 2 * K * η ≤ ε / 2 := by nlinarith [mul_nonneg hK hη.le, mul_nonneg hH hη.le]
  filter_upwards [eventually_ge_atTop A', small_tail hF.J_total hη, small_tail hF.meet hη]
    with a ha hJ hM
  intro t hat L _ k hk
  have haA : A ≤ a := le_trans hA' ha
  have haT : T ≤ a := hA.trans haA
  have ha1 : 1 ≤ a := hF.one_le.trans haT
  have hsub : Icc a t ⊆ Icc A t := Icc_subset_Icc_left haA
  have hsub' : Icc a t ×ˢ (univ : Set ℝ) ⊆ Ici A ×ˢ univ :=
    fun z hz => ⟨haA.trans hz.1.1, mem_univ _⟩
  have cd : OnStrip a t (moved v (energyDiss F)) := moved_cont hsub (hd t)
  have cm : OnStrip a t (moved v (energyMeet P F)) := moved_cont hsub (hm t)
  have cu : OnStrip a t (moved v (fun s y => F.absU s y ^ 2)) := moved_cont hsub (hu t)
  have bd : box a t (-L) L (moved v (energyDiss F)) ≤ η := by
    apply box_budget (h := moved v (fun s y => Jst s y ^ 2 + F.absDR 1 s y ^ 2)) cd
      (fun s _ y => energyDiss_nonneg F s _)
      (fun s hs y => energyDiss_le hF (haT.trans hs.1) _) hη.le
    simpa only [moved_lintegral] using hJ
  have bm : box a t (-L) L (moved v (energyMeet P F)) ≤ η := by
    apply box_budget (h := moved v (energyMeet P F)) cm
      (fun s _ y => energyMeet_nonneg P F s _) (fun _ _ _ => le_rfl) hη.le
    simp only [moved_lintegral]
    exact hM
  have bu := absU_box hF haT hat cu (-L) L
  let c := H + k * K
  have hc : 0 ≤ c := by unfold c; positivity
  have c₁ : OnStrip a t (fun s x => c * moved v (energyDiss F) s x) := continuousOn_const.mul cd
  have c₂ : OnStrip a t (fun s x => c * moved v (energyMeet P F) s x) := continuousOn_const.mul cm
  have c₃ : OnStrip a t (fun s x => (k * δ) * moved v (fun s y => F.absU s y ^ 2) s x) :=
    continuousOn_const.mul cu
  have c₁₂ : OnStrip a t (fun s x => c * moved v (energyDiss F) s x +
      c * moved v (energyMeet P F) s x) := c₁.add c₂
  have c₁₂₃ : OnStrip a t (fun s x => (c * moved v (energyDiss F) s x +
      c * moved v (energyMeet P F) s x) + (k * δ) * moved v (fun s y => F.absU s y ^ 2) s x) :=
    c₁₂.add c₃
  have c₄ : OnStrip a t (fun s x => |h s x| + k * |g s x|) :=
    (ch.mono hsub').abs.add (continuousOn_const.mul (cg.mono hsub').abs)
  have hmono := box_mono (a := -L) (b := L) c₄ c₁₂₃ (by
    intro s hs x _
    have hsA' : s ≥ A' := le_trans ha hs.1
    have h₁ := hsrc s (haA.trans hs.1) (x + v * s)
    have h₂ := mul_le_mul_of_nonneg_left (hflux s hsA' (x + v * s)) hk
    rw [← eh] at h₁
    rw [← eg] at h₂
    change |h s x| + k * |g s x| ≤ c * energyDiss F s (x + v * s) +
      c * energyMeet P F s (x + v * s) + k * δ * F.absU s (x + v * s) ^ 2
    unfold energyCost at h₁ h₂
    unfold c
    linarith)
  change box a t (-L) L (fun s x => |h s x| + k * |g s x|) ≤ _
  refine hmono.trans ?_
  have e₁ := box_add (-L) L c₁₂ c₃
  have e₂ := box_add (-L) L c₁ c₂
  have hle : box a t (-L) L (fun s x => (c * moved v (energyDiss F) s x +
      c * moved v (energyMeet P F) s x) + (k * δ) * moved v (fun s y => F.absU s y ^ 2) s x) ≤
      c * η + c * η + k * δ * ((t - a) * C) := by
    refine (e₁.trans (congrArg (· + _) e₂)).le.trans ?_
    simp only [box_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left bd hc)
      (mul_le_mul_of_nonneg_left bm hc)) (mul_le_mul_of_nonneg_left bu (by positivity))
  refine hle.trans ?_
  have ht1 : 1 ≤ t := ha1.trans hat
  have h₁ : c * η + c * η = 2 * H * η + k * (2 * K * η) := by unfold c; ring
  have h₂ : k * (2 * K * η) ≤ k * (ε / 2 * t) := by
    apply mul_le_mul_of_nonneg_left _ hk
    nlinarith
  have h₃ : k * δ * ((t - a) * C) ≤ k * (ε / 2 * t) := by
    rw [show k * δ * ((t - a) * C) = k * (δ * C * (t - a)) by ring]
    apply mul_le_mul_of_nonneg_left _ hk
    exact mul_le_mul hδC (by linarith) (by linarith) (by linarith)
  rw [h₁]
  linarith

private lemma absU_sq_rate {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) {s : ℝ} (h : T ≤ s) (y : ℝ) :
    F.absU s y ^ 2 ≤ C ^ 2 / s := by
  have hs₀ : 0 < s := lt_of_lt_of_le one_pos (hF.one_le.trans h)
  have hj : 0 ≤ Jst s y := by
    apply le_trans _ (hF.J_le s h y)
    unfold Flow.absDU Flow.absDR
    positivity
  have hu : 0 ≤ F.absU s y := by
    unfold Flow.absU
    positivity
  have h₁ : F.absU s y ≤ C * s ^ (-(1 / 2) : ℝ) := by linarith [hs s h y]
  have h₂ := pow_le_pow_left₀ hu h₁ 2
  refine h₂.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 2) : ℝ)) 2, ← Real.rpow_mul hs₀.le]
  norm_num
  rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- **The mass of a density with a wave law tends to zero.** -/
theorem waveLaw_tendsto {P : FluidPar} {C T A v : ℝ} {F : Flow} {Jst q f : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) (hA : T ≤ A)
    (hd : ∀ t, ContinuousOn (Function.uncurry (energyDiss F)) (Icc A t ×ˢ (univ : Set ℝ)))
    (hm : ∀ t, ContinuousOn (Function.uncurry (energyMeet P F)) (Icc A t ×ˢ (univ : Set ℝ)))
    (hu : ∀ t, ContinuousOn (Function.uncurry (fun s y => F.absU s y ^ 2)) (Icc A t ×ˢ (univ : Set ℝ)))
    (hl : WaveLaw P F A v q f) :
    Tendsto (fun t => ∫ y, q t y) atTop (𝓝 0) ∧ ∀ t ≥ A, Integrable (q t) volume := by
  let E : Set (ℝ × ℝ) := Ici A ×ˢ univ
  have rq : ∀ z ∈ E, Regular q z.1 z.2 := fun z hz => hl.reg_q z.1 hz.1 z.2
  have rf : ∀ z ∈ E, Regular f z.1 z.2 := fun z hz => hl.reg_f z.1 hz.1 z.2
  obtain ⟨cq, ctq, cyq⟩ := regular_conts rq
  obtain ⟨cf, _, cyf⟩ := regular_conts rf
  obtain ⟨M, hM, hsize⟩ := hl.size
  have hqc : ∀ s ≥ A, Continuous (q s) := by
    intro s hsA
    apply continuousOn_univ.mp
    exact cq.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨hsA, mem_univ y⟩)
  have hqi : ∀ s ≥ A, Integrable (q s) volume := by
    intro s hsA
    apply ((absU_sq_integrable hF (hA.trans hsA)).const_mul M).mono'
      (hqc s hsA).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hsize s hsA y).1]
    exact (hsize s hsA y).2
  refine ⟨?_, hqi⟩
  let g : WaveFn := fun s x => f s (x + v * s) - v * q s (x + v * s)
  let h : WaveFn := fun s x => dt q s (x + v * s) + dy f s (x + v * s)
  have hgy : ∀ s ≥ A, ∀ x, HasDerivAt (g s) (dy f s (x + v * s) - v * dy q s (x + v * s)) x := by
    intro s hsA x
    have e₁ := (regular_space (hl.reg_f s hsA (x + v * s))).comp_add_const x (v * s)
    have e₂ := (regular_space (hl.reg_q s hsA (x + v * s))).comp_add_const x (v * s)
    exact e₁.sub (e₂.const_mul v)
  have hdg : ∀ s ≥ A, ∀ x, dy g s x = dy f s (x + v * s) - v * dy q s (x + v * s) :=
    fun s hsA x => (hgy s hsA x).deriv
  have mv : ∀ {k : WaveFn}, ContinuousOn (Function.uncurry k) E →
      ContinuousOn (Function.uncurry (moved v k)) E := fun hk => moved_cont Subset.rfl hk
  have cg : ContinuousOn (Function.uncurry g) E := (mv cf).sub (continuousOn_const.mul (mv cq))
  have ch : ContinuousOn (Function.uncurry h) E := (mv ctq).add (mv cyf)
  have cdg : ContinuousOn (Function.uncurry (dy g)) E := by
    have hc : ContinuousOn (fun z : ℝ × ℝ => moved v (dy f) z.1 z.2 - v * moved v (dy q) z.1 z.2) E :=
      (mv cyf).sub (continuousOn_const.mul (mv cyq))
    exact hc.congr (fun z hz => hdg z.1 hz.1 z.2)
  have hbal : MovingBalance A (M * C ^ 2 + 1) (moved v q) g h := {
    start := hF.one_le.trans hA
    constant := by positivity
    mass := fun s hsA => (hqi s hsA).comp_add_right (v * s)
    size := by
      intro s hsA x
      have hs₀ : 0 < s := lt_of_lt_of_le one_pos (hF.one_le.trans (hA.trans hsA))
      obtain ⟨h₀, h₁⟩ := hsize s hsA (x + v * s)
      refine ⟨h₀, h₁.trans ?_⟩
      have h₂ := mul_le_mul_of_nonneg_left
        (absU_sq_rate hF hs (hA.trans hsA) (x + v * s)) hM
      refine h₂.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hs₀.le
    continuous_q := fun s hsA => (hqc s hsA).comp (continuous_id.add continuous_const)
    continuous_g := cg
    continuous_dg := cdg
    continuous_h := ch
    space := fun s hsA x => by
      rw [hdg s hsA x]
      exact hgy s hsA x
    time := fun s hsA x => by
      rw [hdg s hsA x]
      have hid : h s x - (dy f s (x + v * s) - v * dy q s (x + v * s)) =
          dt q s (x + v * s) + v * dy q s (x + v * s) := by
        unfold h
        ring
      rw [hid]
      exact regular_line (hl.reg_q s hsA (x + v * s))
    error := law_error hF hA hd hm hu hl cg ch (fun _ _ => rfl) (fun _ _ => rfl)
  }
  refine (movingBalance_decay hbal).congr' ?_
  filter_upwards with t
  exact integral_add_right_eq_self (q t) (v * t)

end DiffusionWaves
