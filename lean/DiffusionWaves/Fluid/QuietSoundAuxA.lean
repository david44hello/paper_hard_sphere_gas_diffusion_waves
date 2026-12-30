-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietCross

public import DiffusionWaves.Fluid.LateSquare

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace QuietSoundAux

noncomputable section

/-! The corrected sound wave `W`, its flux and its remainder, and the smoothness and the bounds of expressions in the fluid on compact sets of times. -/

def qsQ (F : Flow) (ε s y : ℝ) : ℝ :=
  F.absDU 2 s y + F.absDR 0 s y + ε * F.absDU 1 s y

def qsA (P : FluidPar) : ℝ :=
  (P.μ₁ - P.D) / Real.sqrt P.γ

def qsK (P : FluidPar) : ℝ :=
  (P.γ - 1) / Real.sqrt P.γ

def qsB (P : FluidPar) : ℝ :=
  qsK P * P.α / Real.sqrt P.γ

/-- The entropy-dependent factor cancels the first-order reflection. -/
def qsW (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  F.u s y + 2 / (1 + Real.exp (-(F.S s y / P.cp))) *
    (F.rp P s y - F.u s y) - qsA P * dy F.u s y - qsB P * dy F.S s y

def qsFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.μ₁ * dy F.u s y + F.Ru s y +
    qsK P * (P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y) -
    qsA P * dt F.u s y - qsB P * dt F.S s y -
    Real.sqrt P.γ * (qsA P * dy F.u s y + qsB P * dy F.S s y) -
    P.D * dy (qsW P F) s y

def qsRem (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  dt (qsW P F) s y +
    (Real.sqrt P.γ + F.betaW P s y) * dy (qsW P F) s y -
    P.D * (dy^[2] (qsW P F)) s y - dy (qsFlux P F) s y

abbrev qsCont (a b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (Icc a b ×ˢ (univ : Set ℝ))

def qsExt (a b : ℝ) (f : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  f (min (max s a) b) y

lemma qsExt_eq {a b s : ℝ} {f : ℝ → ℝ → ℝ} (hs : s ∈ Icc a b) (y : ℝ) :
    qsExt a b f s y = f s y := by
  simp [qsExt, max_eq_left hs.1, min_eq_left hs.2]

lemma qsExt_meas {a b : ℝ} {f : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hf : qsCont a b f) : Measurable (Function.uncurry (qsExt a b f)) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun z => (min (max z.1 a) b, z.2)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hm : MapsTo g univ (Icc a b ×ˢ (univ : Set ℝ)) := by
    intro z _
    exact ⟨⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩, mem_univ _⟩
  have hc : Continuous (Function.uncurry f ∘ g) :=
    continuousOn_univ.mp (hf.comp hg.continuousOn hm)
  exact hc.measurable

lemma qsSlice {a b s : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsCont a b f)
    (hs : s ∈ Icc a b) : Continuous (f s) := by
  let g : ℝ → ℝ × ℝ := fun y => (s, y)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hm : MapsTo g univ (Icc a b ×ˢ (univ : Set ℝ)) := by
    intro y _
    exact ⟨hs, mem_univ _⟩
  exact continuousOn_univ.mp (hf.comp hg.continuousOn hm)

/-- A measurable majorant of a space-time integral. -/
def qsPaid (a b : ℝ) (v : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ w : ℝ × ℝ → ℝ≥0∞, Measurable w ∧
    (∀ s ∈ Icc a b, ∀ y, ENNReal.ofReal (v s y) ≤ w (s, y)) ∧
    (∫⁻ s in Icc a b, ∫⁻ y, w (s, y)) ≤ ENNReal.ofReal B

lemma qsPaid.of_bound {a b B : ℝ} {v : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B) (hv : qsCont a b v)
    (h : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (v s y)) ≤ ENNReal.ofReal B) :
    qsPaid a b v B := by
  refine ⟨hB, fun z => ENNReal.ofReal (Function.uncurry (qsExt a b v) z),
    ENNReal.measurable_ofReal.comp (qsExt_meas hab hv), ?_, ?_⟩
  · intro s hs y
    simp only [Function.uncurry_apply_pair, qsExt_eq hs]
    exact le_rfl
  · refine le_trans (le_of_eq ?_) h
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply lintegral_congr
    intro y
    simp only [Function.uncurry_apply_pair, qsExt_eq hs]

lemma qsPaid.bound {a b B : ℝ} {v : ℝ → ℝ → ℝ}
    (h : qsPaid a b v B) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (v s y)) ≤ ENNReal.ofReal B := by
  obtain ⟨_, w, _, hw, hB⟩ := h
  refine le_trans ?_ hB
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact lintegral_mono (hw s hs)

lemma qsPaid.mono {a b B B' : ℝ} {u v : ℝ → ℝ → ℝ}
    (h : qsPaid a b v B) (hu : ∀ s ∈ Icc a b, ∀ y, u s y ≤ v s y)
    (hB : B ≤ B') : qsPaid a b u B' := by
  obtain ⟨h0, w, hw, hw', hw''⟩ := h
  exact ⟨h0.trans hB, w, hw,
    fun s hs y => (ENNReal.ofReal_le_ofReal (hu s hs y)).trans (hw' s hs y),
    hw''.trans (ENNReal.ofReal_le_ofReal hB)⟩

lemma qsPaid.add {a b B D : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : qsPaid a b u B) (hv : qsPaid a b v D) :
    qsPaid a b (fun s y => u s y + v s y) (B + D) := by
  obtain ⟨hB, f, hf, hf', hf''⟩ := hu
  obtain ⟨hD, g, hg, hg', hg''⟩ := hv
  refine ⟨add_nonneg hB hD, fun z => f z + g z, hf.add hg, ?_, ?_⟩
  · intro s hs y
    exact ENNReal.ofReal_add_le.trans (add_le_add (hf' s hs y) (hg' s hs y))
  · have hm : Measurable (fun s => ∫⁻ y, f (s, y)) := hf.lintegral_prod_right'
    calc
      _ = ∫⁻ s in Icc a b, ((∫⁻ y, f (s, y)) + ∫⁻ y, g (s, y)) := by
        apply lintegral_congr
        intro s
        have hms : Measurable (fun y => f (s, y)) :=
          hf.comp (measurable_const.prodMk measurable_id)
        exact lintegral_add_left hms _
      _ = (∫⁻ s in Icc a b, ∫⁻ y, f (s, y)) +
          (∫⁻ s in Icc a b, ∫⁻ y, g (s, y)) := lintegral_add_left hm _
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal D := add_le_add hf'' hg''
      _ = ENNReal.ofReal (B + D) := (ENNReal.ofReal_add hB hD).symm

lemma qsPaid.scale {a b B c : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : qsPaid a b v B) (hc : 0 ≤ c) :
    qsPaid a b (fun s y => c * v s y) (c * B) := by
  obtain ⟨hB, f, hf, hf', hf''⟩ := hv
  refine ⟨mul_nonneg hc hB, fun z => ENNReal.ofReal c * f z,
    measurable_const.mul hf, ?_, ?_⟩
  · intro s hs y
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_right (hf' s hs y) _
  · have hm : Measurable (fun s => ∫⁻ y, f (s, y)) := hf.lintegral_prod_right'
    calc
      _ = ∫⁻ s in Icc a b, ENNReal.ofReal c * (∫⁻ y, f (s, y)) := by
        apply lintegral_congr
        intro s
        have hms : Measurable (fun y => f (s, y)) :=
          hf.comp (measurable_const.prodMk measurable_id)
        exact lintegral_const_mul _ hms
      _ = ENNReal.ofReal c * (∫⁻ s in Icc a b, ∫⁻ y, f (s, y)) :=
        lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (c * B) := (ENNReal.ofReal_mul hc).symm

lemma qsIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi hf).le
  · simp [integral_undef hi]

lemma qsEnergy {D c a b y₀ A : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hψ : BackDensity D c a b y₀ β ψ)
    (h : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * β s y ^ 2)) ≤
      ENNReal.ofReal A) :
    ∫ s in a..b, ∫ y, ψ s y * β s y ^ 2 ≤ A := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply (ENNReal.ofReal_le_ofReal_iff hA).mp
  refine le_trans (qsIntegral ?_) (le_trans ?_ h)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact integral_nonneg fun y => mul_nonneg (hψ.pos s hs y).le (sq_nonneg _)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact qsIntegral (Eventually.of_forall fun y =>
      mul_nonneg (hψ.pos s hs y).le (sq_nonneg _))

lemma qsSquare {P : FluidPar} {C K A T₀ T a b y₀ : ℝ}
    {F : Flow} {Jst ψ : ℝ → ℝ → ℝ}
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hT₀ : T₀ ≤ T) (hTa : T ≤ a)
    (hF : LateFlow P C T F Jst) (hab : a < b)
    (hz : ∀ s ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K)
    (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ)
    (hsq : ∀ K ≥ (1 : ℝ), ∀ (T t y₀ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ),
      T₀ ≤ T → LateFlow P C T F Jst → T < t →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      (β = fun _ _ => 0) ∨ β = F.betaW P →
      BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ →
      (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
        (ψ s y * (F.absU s y ^ 2 + β s y ^ 2))) ≤ ENNReal.ofReal (A * K)) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * F.absU s y ^ 2)) ≤
      ENNReal.ofReal (A * K) ∧
    ∫ s in a..b, ∫ y, ψ s y * F.betaW P s y ^ 2 ≤ A * K := by
  have h := hsq K hK a b y₀ F Jst (F.betaW P) ψ (hT₀.trans hTa)
    (hF.later hTa) hab (fun s hs => hz s (hTa.trans hs.1)) (Or.inr rfl) hψ
  constructor
  · refine le_trans ?_ h
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (hψ.pos s hs y).le
  · have hAK : 0 ≤ A * K :=
      mul_nonneg (by linarith : 0 ≤ A) (by linarith : 0 ≤ K)
    apply qsEnergy hab.le hAK hψ
    refine le_trans ?_ h
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
      (hψ.pos s hs y).le

/-- Averaging over an interval of length `H/8`. -/
lemma qsChoose {a d b A x : ℝ} {v : ℝ → ℝ≥0∞}
    (_had : a ≤ d) (hdb : d ≤ b) (hA : 0 ≤ A) (hx : 0 < x)
    (hlen : (d - a) * x ^ 2 = 1 / 8)
    (hv : (∫⁻ s in Icc a b, v s) ≤ ENNReal.ofReal A) :
    ∃ s ∈ Icc a d, v s ≤ ENNReal.ofReal (8 * (A + 1) * x ^ 2) := by
  by_contra! hn
  have hsub : Icc a d ⊆ Icc a b := Icc_subset_Icc le_rfl hdb
  have hle :
      (∫⁻ _s in Icc a d, ENNReal.ofReal (8 * (A + 1) * x ^ 2)) ≤
        ENNReal.ofReal A := by
    have hv' : (∫⁻ s in Icc a d, v s) ≤ ENNReal.ofReal A := by
      refine le_trans ?_ hv
      exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    refine le_trans ?_ hv'
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hn s hs).le
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (A + 1) * x ^ 2)] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff hA).mp hle
  have heq : 8 * (A + 1) * x ^ 2 * (d - a) = A + 1 := by
    calc
      _ = 8 * (A + 1) * ((d - a) * x ^ 2) := by ring
      _ = A + 1 := by rw [hlen]; ring
  linarith

lemma qsRestrict {D c a u b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D c a b y₀ β ψ) (hau : a ≤ u) :
    BackDensity D c u b y₀ β ψ := by
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hau le_rfl
  refine ⟨hψ.smooth.mono (Set.prod_mono hsub (Subset.refl _)),
    fun s hs => hψ.pos s (hsub hs), fun s hs => hψ.mass s (hsub hs),
    ?_, ?_, hψ.final⟩
  · obtain ⟨B, hB⟩ := hψ.decay
    exact ⟨B, fun s hs => hB s (hsub hs)⟩
  · intro s hs y
    exact hψ.eq s ⟨lt_of_le_of_lt hau hs.1, hs.2⟩ y

lemma qsDpos (P : FluidPar) : 0 < P.D := by
  have hγ := sub_pos.mpr P.one_lt_γ
  have hμ := P.μ₁_pos
  have hα := P.α_pos
  unfold FluidPar.D
  positivity

abbrev qsSmooth (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
    (Ioi (T - 1) ×ˢ (univ : Set ℝ))

lemma qsOpenGrad {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsSmooth T f)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => f r y)
      (fderiv ℝ (Function.uncurry f) (s, y) (1, 0)) s ∧
    HasDerivAt (f s) (fderiv ℝ (Function.uncurry f) (s, y) (0, 1)) y := by
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf
  have hxy : (s, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    ⟨hs, mem_univ _⟩
  have h := (hd.1 (s, y) hxy).differentiableAt (ho.mem_nhds hxy)
  have ht : HasDerivAt (fun r : ℝ => (r, y)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hy : HasDerivAt (fun z : ℝ => (s, z)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have h₁ := h.hasFDerivAt.comp_hasDerivAt s ht
  have h₂ := h.hasFDerivAt.comp_hasDerivAt y hy
  exact ⟨h₁, h₂⟩

lemma qsOpenAxes {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsSmooth T f) :
    qsSmooth T (dt f) ∧ qsSmooth T (dy f) := by
  have ho : IsOpen (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf).2
  have h (v : ℝ × ℝ) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (Function.uncurry f) z v)
      (Ioi (T - 1) ×ˢ (univ : Set ℝ)) :=
    hd.clm_apply contDiffOn_const
  constructor
  · apply (h (1, 0)).congr
    rintro ⟨s, y⟩ hs
    exact (qsOpenGrad hf hs.1 y).1.deriv
  · apply (h (0, 1)).congr
    rintro ⟨s, y⟩ hs
    exact (qsOpenGrad hf hs.1 y).2.deriv

lemma qsOpenDeriv {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsSmooth T f)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => f r y) (dt f s y) s ∧
    HasDerivAt (f s) (dy f s y) y := by
  obtain ⟨ht, hy⟩ := qsOpenGrad hf hs y
  exact ⟨ht.differentiableAt.hasDerivAt, hy.differentiableAt.hasDerivAt⟩

lemma qsCommute {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsSmooth T f)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    dy (dt f) s y = dt (dy f) s y := by
  let U := Ioi (T - 1) ×ˢ (univ : Set ℝ)
  let G := fderiv ℝ (Function.uncurry f)
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hxy : (s, y) ∈ U := ⟨hs, mem_univ _⟩
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf).2
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hG).1
  have hd' := ((hd (s, y) hxy).differentiableAt (ho.mem_nhds hxy)).hasFDerivAt
  have ht : HasDerivAt (fun r : ℝ => (r, y)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hy : HasDerivAt (fun z : ℝ => (s, z)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have h₁ : HasDerivAt (fun z => G (s, z) (1, 0))
      (fderiv ℝ G (s, y) (0, 1) (1, 0)) y :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt y
      (hd'.comp_hasDerivAt y hy)
  have h₂ : HasDerivAt (fun r => G (r, y) (0, 1))
      (fderiv ℝ G (s, y) (1, 0) (0, 1)) s :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      (hd'.comp_hasDerivAt s ht)
  have e₁ : HasDerivAt (dt f s)
      (fderiv ℝ G (s, y) (0, 1) (1, 0)) y := by
    apply h₁.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (qsOpenGrad hf hs z).1.deriv
  have e₂ : HasDerivAt (fun r => dy f r y)
      (fderiv ℝ G (s, y) (1, 0) (0, 1)) s := by
    apply h₂.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    exact (qsOpenGrad hf hr y).2.deriv
  have hsym := (hf.contDiffAt (ho.mem_nhds hxy)).isSymmSndFDerivAt (by simp)
  exact e₁.deriv.trans ((hsym (0, 1) (1, 0)).trans e₂.deriv.symm)

lemma qsMixedSmooth {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (m j : ℕ) :
    qsSmooth T (dt^[m] (dy^[j] f)) := by
  have hy : qsSmooth T (dy^[j] f) := by
    induction j with
    | zero => exact hf.1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (qsOpenAxes ih).2
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (qsOpenAxes ih).1

lemma qsMixedY {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (m j : ℕ)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    dy (dt^[m] (dy^[j] f)) s y = (dt^[m] (dy^[j + 1] f)) s y := by
  induction m generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
  | succ m ih =>
    rw [Function.iterate_succ_apply' dt, Function.iterate_succ_apply' dt]
    rw [qsCommute (qsMixedSmooth hf m j) hs y]
    unfold dt
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    exact ih hr

lemma qsSmoothSlice {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsSmooth T f) {s : ℝ} (hs : s ∈ Ioi (T - 1)) :
    Continuous (f s) :=
  continuous_iff_continuousAt.mpr fun y =>
    (qsOpenDeriv hf hs y).2.continuousAt

/-- A local form of the one-dimensional Sobolev inequality. -/
lemma qsLocalSq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ y, HasDerivAt f (g y) y) (x : ℝ) :
    f x ^ 2 ≤ ∫ y in Icc x (x + 1), (2 * f y ^ 2 + g y ^ 2) := by
  let w : ℝ → ℝ := fun y => (y - (x + 1)) * f y ^ 2
  let v : ℝ → ℝ := fun y => f y ^ 2 + (y - (x + 1)) * (2 * f y * g y)
  have hw (y : ℝ) : HasDerivAt w (v y) y := by
    have h := ((hasDerivAt_id' y).sub_const (x + 1)).mul ((hd y).pow 2)
    convert h using 1
    simp [v]
  have hv : Continuous v := by
    unfold v
    fun_prop
  have hc : Continuous (fun y => 2 * f y ^ 2 + g y ^ 2) := by fun_prop
  have hxx : x ≤ x + 1 := by linarith
  have hle : ∀ y ∈ Icc x (x + 1), v y ≤ 2 * f y ^ 2 + g y ^ 2 := by
    intro y hy
    have hq : (y - (x + 1)) ^ 2 ≤ 1 := by
      nlinarith [hy.1, hy.2]
    unfold v
    nlinarith [sq_nonneg (f y - (y - (x + 1)) * g y),
      mul_le_mul_of_nonneg_right hq (sq_nonneg (g y))]
  have h := intervalIntegral.integral_mono_on (μ := volume) hxx
    (hv.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hw y) (hv.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hxx, ← integral_Icc_eq_integral_Ioc] at h
  unfold w at h
  linarith

lemma qsMixedBound {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hTa : T ≤ a) (m j : ℕ) :
    ∃ B : ℝ, ∀ s ∈ Icc a b, ∀ y, |(dt^[m] (dy^[j] f)) s y| ≤ B := by
  have hsub : Icc a b ⊆ Ioi (T - 1) := by
    intro s hs
    exact show T - 1 < s by linarith [hs.1]
  obtain ⟨M, hM⟩ := hf.2 m j (Icc a b) hsub isCompact_Icc
  obtain ⟨N, hN⟩ := hf.2 m (j + 1) (Icc a b) hsub isCompact_Icc
  refine ⟨2 * M + N + 1, ?_⟩
  intro s hs y
  let u := (dt^[m] (dy^[j] f)) s
  let v := (dt^[m] (dy^[j + 1] f)) s
  have hu : Continuous u := qsSmoothSlice (qsMixedSmooth hf m j) (hsub hs)
  have hv : Continuous v := qsSmoothSlice (qsMixedSmooth hf m (j + 1)) (hsub hs)
  have hd (z : ℝ) : HasDerivAt u (v z) z := by
    have h := (qsOpenDeriv (qsMixedSmooth hf m j) (hsub hs) z).2
    rw [qsMixedY hf m j (hsub hs) z] at h
    exact h
  obtain ⟨hi, hm⟩ := hM s hs
  obtain ⟨hj, hn⟩ := hN s hs
  have hi' : Integrable (fun z => 2 * u z ^ 2 + v z ^ 2) volume :=
    (hi.const_mul 2).add hj
  have hs' : u y ^ 2 ≤ 2 * M + N := by
    refine (qsLocalSq hu hv hd y).trans ?_
    refine (setIntegral_le_integral hi'
      (Eventually.of_forall fun z => by positivity)).trans ?_
    rw [integral_add (hi.const_mul 2) hj, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) hn
  change |u y| ≤ 2 * M + N + 1
  nlinarith [sq_nonneg (|u y| - 1), sq_abs (u y)]

/-- An integrable nonnegative function has small mass on distant unit intervals. -/
lemma qsTail {g : ℝ → ℝ} (hg : Integrable g volume)
    (hn : ∀ y, 0 ≤ g y) :
    ∃ R > (0 : ℝ), ∀ x, R ≤ |x| →
      (∫ y in Icc x (x + 1), g y) < 1 / 4 := by
  let m : ℝ → ℝ := fun r => ∫ y in Icc (-r) r, g y
  have hb : BddAbove (range m) := by
    refine ⟨∫ y, g y, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact setIntegral_le_integral hg (Eventually.of_forall hn)
  obtain ⟨u, hu, hlt⟩ := exists_lt_of_lt_csSup (range_nonempty m)
    (show sSup (range m) - 1 / 4 < sSup (range m) by linarith)
  obtain ⟨r, rfl⟩ := hu
  refine ⟨|r| + 2, by positivity, ?_⟩
  intro x hx
  let R := |r| + |x| + 2
  have hdis : Disjoint (Icc (-r) r) (Icc x (x + 1)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases le_total 0 x with hx' | hx'
    · rw [abs_of_nonneg hx'] at hx
      linarith [hz.2, hz'.1, le_abs_self r]
    · rw [abs_of_nonpos hx'] at hx
      linarith [hz.1, hz'.2, le_abs_self r]
  have hsub : Icc (-r) r ∪ Icc x (x + 1) ⊆ Icc (-R) R := by
    intro z hz
    unfold R
    rcases hz with hz | hz
    · constructor <;> linarith [hz.1, hz.2, le_abs_self r, abs_nonneg x]
    · constructor <;>
        linarith [hz.1, hz.2, le_abs_self x, neg_le_abs x, abs_nonneg r]
  have hle : (∫ y in Icc (-r) r ∪ Icc x (x + 1), g y) ≤ m R := by
    exact setIntegral_mono_set hg.integrableOn
      (Eventually.of_forall hn) (Eventually.of_forall hsub)
  rw [setIntegral_union hdis measurableSet_Icc hg.integrableOn hg.integrableOn] at hle
  have hr := le_csSup hb (mem_range_self R : m R ∈ range m)
  change m r + (∫ y in Icc x (x + 1), g y) ≤ m R at hle
  linarith

lemma qsSliceLower {T s : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hs : s ∈ Ioi (T - 1))
    (hp : ∀ y, 0 < f s y + 1) :
    ∃ d > (0 : ℝ), ∀ y, d ≤ f s y + 1 := by
  have hsub : ({s} : Set ℝ) ⊆ Ioi (T - 1) := singleton_subset_iff.mpr hs
  obtain ⟨_, h₀⟩ := hf.2 0 0 {s} hsub isCompact_singleton
  obtain ⟨_, h₁⟩ := hf.2 0 1 {s} hsub isCompact_singleton
  have hi : Integrable (fun y => f s y ^ 2) volume :=
    (h₀ s (mem_singleton s)).1
  have hj : Integrable (fun y => dy f s y ^ 2) volume :=
    (h₁ s (mem_singleton s)).1
  have hu : Continuous (f s) := qsSmoothSlice hf.1 hs
  have hv : Continuous (dy f s) := qsSmoothSlice (qsOpenAxes hf.1).2 hs
  have hg : Integrable (fun y => 2 * f s y ^ 2 + dy f s y ^ 2) volume :=
    (hi.const_mul 2).add hj
  obtain ⟨R, hR, htail⟩ := qsTail hg (fun y => by positivity)
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
      (nonempty_Icc.mpr (by linarith)) (hu.add continuous_const :
        Continuous (fun y => f s y + 1)).continuousOn
  refine ⟨min (f s z + 1) (1 / 2), lt_min (hp z) (by norm_num), ?_⟩
  intro y
  by_cases hy : |y| < R
  · have hy' := abs_lt.mp hy
    exact (min_le_left _ _).trans (hmin ⟨hy'.1.le, hy'.2.le⟩)
  · have hq := (qsLocalSq hu hv (fun x => (qsOpenDeriv hf.1 hs x).2) y).trans_lt
      (htail y (le_of_not_gt hy))
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (f s y + 1 / 2)])

lemma qsUniformLower {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioi (T - 1)) f) (hTa : T ≤ a)
    (hp : ∀ s ∈ Ioi (T - 1), ∀ y, 0 < f s y + 1) :
    ∃ d > (0 : ℝ), ∀ s ∈ Icc a b, ∀ y, d ≤ f s y + 1 := by
  have hsub : Icc a b ⊆ Ioi (T - 1) := by
    intro s hs
    exact show T - 1 < s by linarith [hs.1]
  obtain ⟨M, hM⟩ := qsMixedBound (b := b) hf hTa 1 0
  have hLip (s : Icc a b) (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) :
      |f r y - f s y| ≤ M * |r - s| := by
    have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun z => f z y)
        (dt f x y) (Icc a b) x :=
      fun x hx => (qsOpenDeriv hf.1 (hsub hx) y).1.hasDerivWithinAt
    have hb : ∀ x ∈ Icc a b, ‖dt f x y‖ ≤ M := by
      intro x hx
      rw [Real.norm_eq_abs]
      exact hM x hx y
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb s.property hr
  have hlocal : ∀ s : Icc a b, ∃ d > (0 : ℝ), ∀ y, d ≤ f s y + 1 :=
    fun s => qsSliceLower hf (hsub s.property) (hp s (hsub s.property))
  choose δ hδ hmin using hlocal
  let U : Icc a b → Set ℝ := fun s => {r | M * |r - s| < δ s / 2}
  have ho (s : Icc a b) : IsOpen (U s) := by
    exact isOpen_lt (by fun_prop) continuous_const
  have hc : Icc a b ⊆ ⋃ s, U s := by
    intro r hr
    refine mem_iUnion.mpr ⟨⟨r, hr⟩, ?_⟩
    change M * |r - r| < δ ⟨r, hr⟩ / 2
    simpa using half_pos (hδ ⟨r, hr⟩)
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  have hfin : ∃ d > (0 : ℝ), ∀ s ∈ S, d ≤ δ s / 2 := by
    clear hS
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert s S _ ih =>
      obtain ⟨d, hd, hds⟩ := ih
      refine ⟨min d (δ s / 2), lt_min hd (half_pos (hδ s)), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hds z hz)
  obtain ⟨d, hd, hds⟩ := hfin
  refine ⟨d, hd, ?_⟩
  intro r hr y
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hS hr)
  obtain ⟨hsS, hrs⟩ := mem_iUnion.mp hs
  change M * |r - s| < δ s / 2 at hrs
  have hl := (abs_le.mp (hLip s r hr y)).1
  linarith [hds s hsS, hmin s y]

/-- Expressions generated by the mixed derivatives on a compact time strip. -/
inductive qsExpr (T a b : ℝ) : (ℝ → ℝ → ℝ) → Prop where
  | jet {f : ℝ → ℝ → ℝ} (hf : Tame (Ioi (T - 1)) f) (m j : ℕ) :
      qsExpr T a b (dt^[m] (dy^[j] f))
  | const (c : ℝ) : qsExpr T a b (fun _ _ => c)
  | add {f g : ℝ → ℝ → ℝ} (hf : qsExpr T a b f) (hg : qsExpr T a b g) :
      qsExpr T a b (fun s y => f s y + g s y)
  | mul {f g : ℝ → ℝ → ℝ} (hf : qsExpr T a b f) (hg : qsExpr T a b g) :
      qsExpr T a b (fun s y => f s y * g s y)
  | exp {f : ℝ → ℝ → ℝ} (hf : qsExpr T a b f) :
      qsExpr T a b (fun s y => Real.exp (f s y))
  | powR {f : ℝ → ℝ → ℝ} (hf : qsExpr T a b f)
      (hp : ∀ s ∈ Ioi (T - 1), ∀ y, 0 < f s y)
      (hl : ∃ d > (0 : ℝ), ∀ s ∈ Icc a b, ∀ y, d ≤ f s y) (r : ℝ) :
      qsExpr T a b (fun s y => f s y ^ r)
  | congr {f g : ℝ → ℝ → ℝ} (hf : qsExpr T a b f)
      (he : ∀ s ∈ Ioi (T - 1), ∀ y, g s y = f s y) :
      qsExpr T a b g

lemma qsExpr.smooth {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsExpr T a b f) : qsSmooth T f := by
  induction hf with
  | jet hf m j => exact qsMixedSmooth hf m j
  | const c => exact contDiffOn_const
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | exp _ ih => exact ih.exp
  | powR _ hp _ r ih =>
    have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => r)
        (Ioi (T - 1) ×ˢ (univ : Set ℝ)) := contDiffOn_const
    exact ih.rpow hr (fun z hz => (hp z.1 hz.1 z.2).ne')
  | congr _ he ih =>
    apply ih.congr
    rintro ⟨s, y⟩ hs
    exact he s hs.1 y

lemma qsExpr.bound {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsExpr T a b f) (hTa : T ≤ a) (hab : a < b) :
    ∃ B : ℝ, ∀ s ∈ Icc a b, ∀ y, |f s y| ≤ B := by
  induction hf with
  | jet hf m j => exact qsMixedBound hf hTa m j
  | const c => exact ⟨|c|, fun _ _ _ => le_rfl⟩
  | add _ _ ih ig =>
    obtain ⟨M, hm⟩ := ih
    obtain ⟨N, hn⟩ := ig
    exact ⟨M + N, fun s hs y =>
      (abs_add_le _ _).trans (add_le_add (hm s hs y) (hn s hs y))⟩
  | mul _ _ ih ig =>
    obtain ⟨M, hm⟩ := ih
    obtain ⟨N, hn⟩ := ig
    refine ⟨M * N, ?_⟩
    intro s hs y
    rw [abs_mul]
    exact mul_le_mul (hm s hs y) (hn s hs y) (abs_nonneg _)
      ((abs_nonneg _).trans (hm s hs y))
  | exp _ ih =>
    obtain ⟨M, hm⟩ := ih
    refine ⟨Real.exp M, ?_⟩
    intro s hs y
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hm s hs y))
  | @powR f _ _ hl r ih =>
    obtain ⟨M, hm⟩ := ih
    obtain ⟨d, hd, hlow⟩ := hl
    have hmem (s : ℝ) (hs : s ∈ Icc a b) (y : ℝ) : f s y ∈ Icc d M :=
      ⟨hlow s hs y, (le_abs_self _).trans (hm s hs y)⟩
    have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => z) (Icc d M) :=
      contDiffOn_id
    have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ => r) (Icc d M) :=
      contDiffOn_const
    have hc : ContinuousOn (fun z : ℝ => |z ^ r|) (Icc d M) :=
      (hi.rpow hr (fun z hz => (hd.trans_le hz.1).ne')).continuousOn.abs
    obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn
      ⟨f a 0, hmem a ⟨le_rfl, hab.le⟩ 0⟩ hc
    exact ⟨|z ^ r|, fun s hs y => hz (hmem s hs y)⟩
  | congr _ he ih =>
    obtain ⟨M, hm⟩ := ih
    refine ⟨M, ?_⟩
    intro s hs y
    have hs' : s ∈ Ioi (T - 1) := by
      exact show T - 1 < s by linarith [hs.1]
    rw [he s hs' y]
    exact hm s hs y

lemma qsHasPow {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x)
    (hp : 0 < f x) (r : ℝ) :
    HasDerivAt (fun z => f z ^ r) (d * r * f x ^ (r - 1)) x := by
  convert h.rpow_const (p := r) (Or.inl hp.ne') using 1

lemma qsExpr.step {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsExpr T a b f) : qsExpr T a b (dt f) ∧ qsExpr T a b (dy f) := by
  induction hf with
  | @jet f hf m j =>
    constructor
    · have h : qsExpr T a b (dt^[m + 1] (dy^[j] f)) := .jet hf (m + 1) j
      rw [Function.iterate_succ_apply'] at h
      exact h
    · exact (qsExpr.jet (a := a) (b := b) hf m (j + 1)).congr
        (fun _ hs y => qsMixedY hf m j hs y)
  | const c =>
    constructor
    · refine (qsExpr.const (T := T) (a := a) (b := b) 0).congr ?_
      intro s _ y
      exact (hasDerivAt_const s c).deriv
    · refine (qsExpr.const (T := T) (a := a) (b := b) 0).congr ?_
      intro s _ y
      exact (hasDerivAt_const y c).deriv
  | add hf hg ih ig =>
    constructor
    · refine (ih.1.add ig.1).congr ?_
      intro s hs y
      exact ((qsOpenDeriv hf.smooth hs y).1.add
        (qsOpenDeriv hg.smooth hs y).1).deriv
    · refine (ih.2.add ig.2).congr ?_
      intro s hs y
      exact ((qsOpenDeriv hf.smooth hs y).2.add
        (qsOpenDeriv hg.smooth hs y).2).deriv
  | mul hf hg ih ig =>
    constructor
    · refine ((ih.1.mul hg).add (hf.mul ig.1)).congr ?_
      intro s hs y
      exact ((qsOpenDeriv hf.smooth hs y).1.mul
        (qsOpenDeriv hg.smooth hs y).1).deriv
    · refine ((ih.2.mul hg).add (hf.mul ig.2)).congr ?_
      intro s hs y
      exact ((qsOpenDeriv hf.smooth hs y).2.mul
        (qsOpenDeriv hg.smooth hs y).2).deriv
  | exp hf ih =>
    constructor
    · refine (hf.exp.mul ih.1).congr ?_
      intro s hs y
      exact (qsOpenDeriv hf.smooth hs y).1.exp.deriv
    · refine (hf.exp.mul ih.2).congr ?_
      intro s hs y
      exact (qsOpenDeriv hf.smooth hs y).2.exp.deriv
  | powR hf hp hl r ih =>
    have hpow := hf.powR hp hl (r - 1)
    constructor
    · refine ((ih.1.mul (.const r)).mul hpow).congr ?_
      intro s hs y
      exact (qsHasPow (qsOpenDeriv hf.smooth hs y).1 (hp s hs y) r).deriv
    · refine ((ih.2.mul (.const r)).mul hpow).congr ?_
      intro s hs y
      exact (qsHasPow (qsOpenDeriv hf.smooth hs y).2 (hp s hs y) r).deriv
  | congr hf he ih =>
    constructor
    · refine ih.1.congr ?_
      intro s hs y
      unfold dt
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
      exact he r hr y
    · refine ih.2.congr ?_
      intro s hs y
      unfold dy
      apply Filter.EventuallyEq.deriv_eq
      exact Eventually.of_forall (he s hs)

lemma qsExpr.iterate {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : qsExpr T a b f) (m j : ℕ) :
    qsExpr T a b (dt^[m] (dy^[j] f)) := by
  have hy : qsExpr T a b (dy^[j] f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.step.2
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step.1

lemma qsPressureExpr {P : FluidPar} {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b F.p ∧
    ∀ r : ℝ, qsExpr T a b (fun s y => F.p s y ^ r) := by
  have hp' : qsExpr T a b F.p' := .jet hF.solves.tame_p 0 0
  have hp : qsExpr T a b F.p := by
    refine (hp'.add (.const 1)).congr ?_
    intro s _ y
    simp [Flow.p']
  have hpos : ∀ s ∈ Ioi (T - 1), ∀ y, 0 < F.p' s y + 1 := by
    intro s hs y
    simpa [Flow.p'] using hF.solves.p_pos s hs y
  obtain ⟨d, hd, hlow⟩ :=
    qsUniformLower (b := b) hF.solves.tame_p hTa hpos
  have hl : ∃ d > (0 : ℝ), ∀ s ∈ Icc a b, ∀ y, d ≤ F.p s y := by
    refine ⟨d, hd, ?_⟩
    intro s hs y
    simpa [Flow.p'] using hlow s hs y
  exact ⟨hp, fun r => hp.powR hF.solves.p_pos hl r⟩

lemma qsEntropyExp {P : FluidPar} {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    qsExpr T a b (fun s y => Real.exp (-(F.S s y / P.cp))) := by
  have hs : qsExpr T a b F.S := .jet hF.solves.tame_S 0 0
  refine (hs.mul (.const (-(P.cp)⁻¹))).exp.congr ?_
  intro s _ y
  rw [div_eq_mul_inv, mul_neg]

lemma qsBetaExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b (F.betaW P) := by
  have hp := (qsPressureExpr (b := b) hF hTa).2 ((P.γ + 1) / (2 * P.γ))
  have he := qsEntropyExp (a := a) (b := b) hF
  have hc : qsExpr T a b (fun s y => P.sound (F.p s y)) :=
    (qsExpr.const (Real.sqrt P.γ)).mul hp
  refine (((hc.mul ((qsExpr.const 1).add he)).mul (.const (2 : ℝ)⁻¹)).add
    (.const (-Real.sqrt P.γ))).congr ?_
  intro s _ y
  simp only [Flow.betaW, div_eq_mul_inv, sub_eq_add_neg]

lemma qsSpeed (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a)
    (hab : a < b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.betaW P))
      (Ioi (T - 1) ×ˢ univ) ∧
    ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc a b, ∀ y,
      |(dt^[m] (dy^[j] (F.betaW P))) s y| ≤ B := by
  have he := qsBetaExpr P (b := b) hF hTa
  exact ⟨he.smooth, fun m j => (he.iterate m j).bound hTa hab⟩

lemma qsDensity (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a)
    (hab : a < b) (y₀ : ℝ) :
    ∃ ψ, BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ := by
  obtain ⟨hs, hb⟩ := qsSpeed P hF hTa hab
  have hsub : Icc a b ⊆ Ioi (T - 1) := by
    intro s hs'
    exact show T - 1 < s by linarith [hs'.1]
  exact exists_backDensity (qsDpos P) hab isOpen_Ioi hsub hs hb

lemma qsTimeSub {T a b : ℝ} (hTa : T ≤ a) :
    Icc a b ⊆ Ioi (T - 1) := by
  intro s hs
  exact show T - 1 < s by linarith [hs.1]

lemma qsTameSmooth {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hTa : T ≤ a) (hf : Tame (Ioi (T - 1)) f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Icc a b ×ˢ (univ : Set ℝ)) :=
  hf.1.mono (Set.prod_mono (qsTimeSub hTa) (Subset.refl _))

lemma qsDySmooth {a b : ℝ} {f : ℝ → ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Icc a b ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy f))
      (Icc a b ×ˢ (univ : Set ℝ)) := by
  let U := Icc a b ×ˢ (univ : Set ℝ)
  have hU : UniqueDiffOn ℝ U :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  obtain ⟨hd, hc⟩ := (contDiffOn_infty_iff_fderivWithin hU).mp hf
  have h' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => fderivWithin ℝ (Function.uncurry f) U z (0, 1)) U :=
    hc.clm_apply contDiffOn_const
  apply h'.congr
  rintro ⟨s, y⟩ hs
  have hi : HasDerivAt (fun x : ℝ => (s, x)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have hm : MapsTo (fun x : ℝ => (s, x)) univ U := by
    intro x _
    exact ⟨hs.1, mem_univ _⟩
  have hcomp := (hd (s, y) hs).hasFDerivWithinAt.comp_hasDerivWithinAt y
    hi.hasDerivWithinAt hm
  exact (hasDerivWithinAt_univ.mp hcomp).deriv

structure qsL2 (a b : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  cont : qsCont a b f
  bound : ∃ M : ℝ, ∀ s ∈ Icc a b,
    Integrable (fun y => f s y ^ 2) volume ∧ sq f s ≤ M

lemma qsL2.of_tame {T a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hTa : T ≤ a) (hab : a < b) (hf : Tame (Ioi (T - 1)) f) (j : ℕ) :
    qsL2 a b (dy^[j] f) := by
  have hs : ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (dy^[n] f)) (Icc a b ×ˢ (univ : Set ℝ)) := by
    intro n
    induction n with
    | zero => exact qsTameSmooth hTa hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact qsDySmooth hab ih
  refine ⟨(hs j).continuousOn, ?_⟩
  exact hf.2 0 j (Icc a b) (qsTimeSub hTa) isCompact_Icc

lemma qsL2.integ {a b : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsL2 a b f)
    (s : ℝ) (hs : s ∈ Icc a b) :
    Integrable (fun y => f s y ^ 2) volume := by
  obtain ⟨M, hM⟩ := hf.bound
  exact (hM s hs).1

lemma qsL2.absVal {a b : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsL2 a b f) :
    qsL2 a b (fun s y => |f s y|) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨hf.cont.abs, M, ?_⟩
  intro s hs
  change Integrable (fun y => |f s y| ^ 2) volume ∧
    (∫ y, |f s y| ^ 2) ≤ M
  simp only [sq_abs]
  exact hM s hs

lemma qsL2.add {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : qsL2 a b f) (hg : qsL2 a b g) :
    qsL2 a b (fun s y => f s y + g s y) := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨N, hN⟩ := hg.bound
  have hc : qsCont a b (fun s y => f s y + g s y) := hf.cont.add hg.cont
  refine ⟨hc, 2 * (M + N), ?_⟩
  intro s hs
  obtain ⟨hi, hmi⟩ := hM s hs
  obtain ⟨hj, hmj⟩ := hN s hs
  have hsum : Integrable (fun y => f s y ^ 2 + g s y ^ 2) volume := hi.add hj
  have hm : Integrable (fun y => 2 * (f s y ^ 2 + g s y ^ 2)) volume :=
    hsum.const_mul 2
  have hle (y : ℝ) :
      (f s y + g s y) ^ 2 ≤ 2 * (f s y ^ 2 + g s y ^ 2) := by
    nlinarith [sq_nonneg (f s y - g s y)]
  have hcont : Continuous (fun y => (f s y + g s y) ^ 2) :=
    (qsSlice hc hs).pow 2
  have hi' : Integrable (fun y => (f s y + g s y) ^ 2) volume := by
    apply hm.mono' hcont.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle y
  refine ⟨hi', ?_⟩
  change (∫ y, (f s y + g s y) ^ 2) ≤ 2 * (M + N)
  refine (integral_mono hi' hm hle).trans ?_
  rw [integral_const_mul, integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hmi hmj) (by norm_num)

lemma qsL2.time {a b : ℝ} {f : ℝ → ℝ → ℝ} (hf : qsL2 a b f)
    (hab : a ≤ b) : IntegrableOn (sq f) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := hf.bound
  let w : ℝ → ℝ := fun s =>
    (∫⁻ y, ENNReal.ofReal (qsExt a b f s y ^ 2)).toReal
  have he := qsExt_meas hab hf.cont
  have hm : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (Function.uncurry (qsExt a b f) z ^ 2)) := by
    simp only [pow_two]
    exact ENNReal.measurable_ofReal.comp (he.mul he)
  have hm' : Measurable (fun s => ∫⁻ y, ENNReal.ofReal (qsExt a b f s y ^ 2)) :=
    hm.lintegral_prod_right'
  have hw : Measurable w := hm'.ennreal_toReal
  have hn (s : ℝ) : 0 ≤ sq f s := integral_nonneg fun y => sq_nonneg _
  have heq (s : ℝ) (hs : s ∈ Icc a b) : w s = sq f s := by
    unfold w
    simp only [qsExt_eq hs]
    rw [← ofReal_integral_eq_lintegral_ofReal (hM s hs).1
      (Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.toReal_ofReal (hn s)
  have hc : Integrable (fun _ : ℝ => M) (volume.restrict (Icc a b)) :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hi : Integrable w (volume.restrict (Icc a b)) := by
    apply hc.mono' hw.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, heq s hs, abs_of_nonneg (hn s)]
    exact (hM s hs).2
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact heq s hs

lemma qsUL2 {P : FluidPar} {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hTa : T ≤ a) (hab : a < b) (j : ℕ) :
    qsL2 a b (F.absDU j) := by
  have hp := (qsL2.of_tame hTa hab hF.solves.tame_p j).absVal
  have hu := (qsL2.of_tame hTa hab hF.solves.tame_u j).absVal
  have hw₁ := (qsL2.of_tame hTa hab hF.solves.tame_w₁ j).absVal
  have hw₂ := (qsL2.of_tame hTa hab hF.solves.tame_w₂ j).absVal
  have hS := (qsL2.of_tame hTa hab hF.solves.tame_S j).absVal
  exact (((hp.add hu).add hw₁).add hw₂).add hS

lemma qsRL2 {P : FluidPar} {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hTa : T ≤ a) (hab : a < b) (j : ℕ) :
    qsL2 a b (F.absDR j) := by
  have hu := (qsL2.of_tame hTa hab hF.solves.tame_Ru j).absVal
  have h₁ := (qsL2.of_tame hTa hab hF.solves.tame_R₁ j).absVal
  have h₂ := (qsL2.of_tame hTa hab hF.solves.tame_R₂ j).absVal
  have hS := (qsL2.of_tame hTa hab hF.solves.tame_RS j).absVal
  exact ((hu.add h₁).add h₂).add hS

structure qsRegular (P : FluidPar) (F : Flow) (ε a b : ℝ)
    (ψ : ℝ → ℝ → ℝ) : Prop where
  u : qsCont a b F.absU
  du : qsCont a b (F.absDU 1)
  st : qsCont a b (dy (F.St P))
  src : qsCont a b F.src
  q : qsCont a b (qsQ F ε)
  dr : qsCont a b (F.absDR 1)
  dψ : qsCont a b (dy ψ)

lemma qsRegularity (P : FluidPar) {C T ε a b y₀ : ℝ} {F : Flow}
    {Jst ψ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a)
    (hab : a < b) (hψ : BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ) :
    qsRegular P F ε a b ψ := by
  have hu := qsDySmooth hab (qsTameSmooth hTa hF.solves.tame_u)
  have hS := qsTameSmooth (b := b) hTa hF.solves.tame_S
  have hα : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => P.α)
      (Icc a b ×ˢ (univ : Set ℝ)) := contDiffOn_const
  have hSt : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.St P))
      (Icc a b ×ˢ (univ : Set ℝ)) :=
    hS.add (hα.mul hu)
  have hdu := (qsUL2 hF hTa hab 1).cont
  have hdu₂ := (qsUL2 hF hTa hab 2).cont
  have hdR := (qsRL2 hF hTa hab 0).cont
  have he : ContinuousOn (fun _ : ℝ × ℝ => ε)
      (Icc a b ×ˢ (univ : Set ℝ)) := continuousOn_const
  exact ⟨(qsUL2 hF hTa hab 0).cont, hdu,
    (qsDySmooth hab hSt).continuousOn,
    (qsTameSmooth hTa hF.solves.tame_src).continuousOn,
    (hdu₂.add hdR).add (he.mul hdu),
    (qsRL2 hF hTa hab 1).cont,
    (qsDySmooth hab hψ.smooth).continuousOn⟩

lemma qsTameSq (P : FluidPar) {C T l t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTl : T ≤ l) (hlt : l ≤ t) :
    (∀ s ∈ Icc l t,
      Integrable (fun y => F.absDU 1 s y ^ 2) volume ∧
      Integrable (fun y => F.absDU 2 s y ^ 2) volume ∧
      Integrable (fun y => F.absDR 0 s y ^ 2) volume ∧
      Integrable (fun y => F.absDR 1 s y ^ 2) volume) ∧
    IntegrableOn (sq (F.absDR 1)) (Icc l t) volume := by
  have hlt' : l < t + 1 := by linarith
  have hsub : Icc l t ⊆ Icc l (t + 1) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hu₁ := qsUL2 hF hTl hlt' 1
  have hu₂ := qsUL2 hF hTl hlt' 2
  have hr₀ := qsRL2 hF hTl hlt' 0
  have hr₁ := qsRL2 hF hTl hlt' 1
  refine ⟨?_, (hr₁.time hlt'.le).mono_set hsub⟩
  intro s hs
  exact ⟨hu₁.integ s (hsub hs), hu₂.integ s (hsub hs),
    hr₀.integ s (hsub hs), hr₁.integ s (hsub hs)⟩

lemma qsThree (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

lemma qsQbound {P : FluidPar} {C T Λ ε t s : ℝ} {F : Flow}
    (_hC : 1 ≤ C) (hQ : QuietFlow P C T Λ ε t F)
    (hs : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t)
    (hc : Continuous (qsQ F ε s))
    (h1 : Integrable (fun y => F.absDU 1 s y ^ 2) volume)
    (h2 : Integrable (fun y => F.absDU 2 s y ^ 2) volume)
    (hR : Integrable (fun y => F.absDR 0 s y ^ 2) volume) :
    (∫⁻ y, ENNReal.ofReal (qsQ F ε s y ^ 2)) ≤ ENNReal.ofReal (6 * C * ε ^ 4) := by
  let g : ℝ → ℝ := fun y =>
    3 * (F.absDU 2 s y ^ 2 + F.absDR 0 s y ^ 2 + ε ^ 2 * F.absDU 1 s y ^ 2)
  have hg : Integrable g volume :=
    ((h2.add hR).add (h1.const_mul (ε ^ 2))).const_mul 3
  have hle : ∀ y, qsQ F ε s y ^ 2 ≤ g y := by
    intro y
    unfold qsQ g
    simpa only [mul_pow] using
      qsThree (F.absDU 2 s y) (F.absDR 0 s y) (ε * F.absDU 1 s y)
  have hi : Integrable (fun y => qsQ F ε s y ^ 2) volume := by
    apply hg.mono' (hc.pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle y
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono hi hg hle).trans ?_
  have hf := hQ.first s hs
  have h3 : 0 ≤ sq (F.absDU 3) s := integral_nonneg fun _ => sq_nonneg _
  have h23 : sq (F.absDU 2) s + sq (F.absDR 0) s ≤ C * ε ^ 4 := by
    linarith [hf.2]
  have h11 := mul_le_mul_of_nonneg_left hf.1 (sq_nonneg ε)
  have h2R : Integrable
      (fun y => F.absDU 2 s y ^ 2 + F.absDR 0 s y ^ 2) volume := h2.add hR
  unfold g
  rw [integral_const_mul, integral_add h2R (h1.const_mul (ε ^ 2)),
    integral_add h2 hR, integral_const_mul]
  unfold sq at h23 h11
  linarith

lemma qsRbound {P : FluidPar} {C T Λ ε t a b : ℝ} {F : Flow}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hQ : QuietFlow P C T Λ ε t F)
    (hsub : Icc a b ⊆ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t)
    (hlt : t - Λ * ε ^ (-2 : ℝ) / 2 ≤ t)
    (hi : ∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t,
      Integrable (fun y => F.absDR 1 s y ^ 2) volume)
    (htime : IntegrableOn (sq (F.absDR 1)) (Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) volume) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (F.absDR 1 s y ^ 2)) ≤
      ENNReal.ofReal (C * Λ * ε ^ 3) := by
  let l := t - Λ * ε ^ (-2 : ℝ) / 2
  have h3 := hQ.third
  rw [intervalIntegral.integral_of_le hlt, ← integral_Icc_eq_integral_Ioc] at h3
  have hn : ∀ᵐ s ∂volume.restrict (Icc l t), 0 ≤ sq (F.absDR 1) s :=
    Eventually.of_forall fun s => integral_nonneg fun y => sq_nonneg _
  have hΛ' : Λ ^ (1 / 2 : ℝ) ≤ Λ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hΛ (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hC0 : 0 ≤ C := by linarith
  calc
    _ ≤ ∫⁻ s in Icc l t, ∫⁻ y, ENNReal.ofReal (F.absDR 1 s y ^ 2) :=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ∫⁻ s in Icc l t, ENNReal.ofReal (sq (F.absDR 1) s) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (ofReal_integral_eq_lintegral_ofReal (hi s hs)
        (Eventually.of_forall fun y => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ s in Icc l t, sq (F.absDR 1) s) :=
      (ofReal_integral_eq_lintegral_ofReal htime hn).symm
    _ ≤ ENNReal.ofReal (C * Λ * ε ^ 3) := by
      apply ENNReal.ofReal_le_ofReal
      exact h3.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΛ' hC0) (by positivity))

structure qsPoint (P : FluidPar) (F : Flow) (L κ ε s : ℝ) : Prop where
  beta : ∀ y, |F.betaW P s y| ≤ κ
  start : ∀ y, |qsW P F s y| ≤ L * (F.absU s y + ε * Real.sqrt ε)
  finish : ∀ y z, |F.rp P s y - qsW P F s z| ≤
    L * (ε * Real.sqrt ε) * (1 + |z - y|)
  flux : ∀ y, |qsFlux P F s y| ≤ L * (|qsQ F ε s y| + |F.absDR 1 s y|)
  rem : ∀ y, |qsRem P F s y| ≤ L *
    (ε * F.absU s y * F.absDU 1 s y + F.absU s y * |dy (F.St P) s y| +
      |F.src s y| + ε * |qsQ F ε s y| + ε * |F.absDR 1 s y|)

lemma qsAbsAdd {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

lemma qsAbsSub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x - y| ≤ a + b := by
  rw [sub_eq_add_neg]
  exact qsAbsAdd hx (by rwa [abs_neg])

lemma qsAbsMul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma qsAbsScale (c : ℝ) {x a : ℝ} (hx : |x| ≤ a) :
    |c * x| ≤ |c| * a :=
  qsAbsMul le_rfl hx

lemma qsExpr.sub {T a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : qsExpr T a b f) (hg : qsExpr T a b g) :
    qsExpr T a b (fun s y => f s y - g s y) := by
  refine (hf.add ((qsExpr.const (-1)).mul hg)).congr ?_
  intro s _ y
  ring

lemma qsWaveExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b (qsW P F) ∧ qsExpr T a b (qsFlux P F) := by
  obtain ⟨hp, hpow⟩ := qsPressureExpr (b := b) hF hTa
  have hu : qsExpr T a b F.u := .jet hF.solves.tame_u 0 0
  have hs : qsExpr T a b F.S := .jet hF.solves.tame_S 0 0
  have hru : qsExpr T a b F.Ru := .jet hF.solves.tame_Ru 0 0
  have hrs : qsExpr T a b F.RS := .jet hF.solves.tame_RS 0 0
  have hrp : qsExpr T a b (F.rp P) :=
    hu.add ((qsExpr.const (2 * Real.sqrt P.γ / (P.γ - 1))).mul
      ((hpow ((P.γ - 1) / (2 * P.γ))).sub (.const 1)))
  have he := qsEntropyExp (a := a) (b := b) hF
  have hz := (qsExpr.const 1).add he
  have hi := hz.powR
    (fun s _ y => add_pos one_pos (Real.exp_pos _))
    ⟨1, one_pos, fun s _ y => le_add_of_nonneg_right (Real.exp_pos _).le⟩ (-1)
  have hq : qsExpr T a b
      (fun s y => 2 / (1 + Real.exp (-(F.S s y / P.cp)))) := by
    refine ((qsExpr.const 2).mul hi).congr ?_
    intro s _ y
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hA := (qsExpr.const (qsA P)).mul hu.step.2
  have hB := (qsExpr.const (qsB P)).mul hs.step.2
  have hw : qsExpr T a b (qsW P F) :=
    ((hu.add (hq.mul (hrp.sub hu))).sub hA).sub hB
  have hpy : qsExpr T a b (fun s y => dy F.p s y / F.p s y) := by
    refine (hp.step.2.mul (hpow (-1))).congr ?_
    intro s _ y
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hJu := ((qsExpr.const P.μ₁).mul hu.step.2).add hru
  have hJs := ((qsExpr.const P.α).mul (hs.step.2.add hpy)).add hrs
  have h₁ := hJu.add ((qsExpr.const (qsK P)).mul hJs)
  have h₂ := h₁.sub ((qsExpr.const (qsA P)).mul hu.step.1)
  have h₃ := h₂.sub ((qsExpr.const (qsB P)).mul hs.step.1)
  have h₄ := h₃.sub ((qsExpr.const (Real.sqrt P.γ)).mul (hA.add hB))
  exact ⟨hw, h₄.sub ((qsExpr.const P.D).mul hw.step.2)⟩

lemma qsRemExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b (qsRem P F) := by
  obtain ⟨hw, hf⟩ := qsWaveExpr P (b := b) hF hTa
  have hb := (qsExpr.const (Real.sqrt P.γ)).add (qsBetaExpr P (b := b) hF hTa)
  have hyy : qsExpr T a b (dy^[2] (qsW P F)) := hw.iterate 0 2
  exact ((hw.step.1.add (hb.mul hw.step.2)).sub
    ((qsExpr.const P.D).mul hyy)).sub hf.step.2

def qsRiem (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

def qsE (P : FluidPar) (S : ℝ) : ℝ :=
  Real.exp (-(S / P.cp))

def qsH (P : FluidPar) (S : ℝ) : ℝ :=
  2 / (1 + qsE P S)

def qsH' (P : FluidPar) (S : ℝ) : ℝ :=
  2 * qsE P S / P.cp / (1 + qsE P S) ^ 2

def qsVel (P : FluidPar) (p S : ℝ) : ℝ :=
  P.sound p * (1 + qsE P S) / 2

def qsG (P : FluidPar) (p S : ℝ) : ℝ :=
  qsH P S / P.sound p

def qsV (P : FluidPar) (p S : ℝ) : ℝ :=
  qsH' P S * qsRiem P p

def qsTC (P : FluidPar) (p S : ℝ) : ℝ :=
  qsG P p S * ((P.γ - 1) * p) + qsV P p S

def qsPC (P : FluidPar) (p S : ℝ) : ℝ :=
  qsK P * P.α / p + qsA P - P.D * qsG P p S

lemma qsGamma (P : FluidPar) : 0 < P.γ :=
  lt_trans zero_lt_one P.one_lt_γ

lemma qsSoundPos (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    0 < P.sound p := by
  have := qsGamma P
  unfold FluidPar.sound
  positivity

end

end QuietSoundAux

end DiffusionWaves
