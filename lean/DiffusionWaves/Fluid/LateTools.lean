-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs
public import DiffusionWaves.Fluid.BackExists
public import DiffusionWaves.Fluid.BackBounds

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private theorem tame_restrict {I I' : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Tame I f) (hI : I' ⊆ I) : Tame I' f := by
  exact ⟨hf.1.mono (fun _ hx => ⟨hI hx.1, hx.2⟩),
    fun m j K hK hc => hf.2 m j K (hK.trans hI) hc⟩

private theorem solves_restrict {P : FluidPar} {F : Flow} {I I' : Set ℝ}
    (h : F.Solves P I) (hI : I' ⊆ I) (ho : IsOpen I') :
    F.Solves P I' := by
  exact {
    isOpen := ho
    p_pos := fun t ht => h.p_pos t (hI ht)
    tame_p := tame_restrict h.tame_p hI
    tame_u := tame_restrict h.tame_u hI
    tame_w₁ := tame_restrict h.tame_w₁ hI
    tame_w₂ := tame_restrict h.tame_w₂ hI
    tame_S := tame_restrict h.tame_S hI
    tame_Ru := tame_restrict h.tame_Ru hI
    tame_R₁ := tame_restrict h.tame_R₁ hI
    tame_R₂ := tame_restrict h.tame_R₂ hI
    tame_RS := tame_restrict h.tame_RS hI
    tame_src := tame_restrict h.tame_src hI
    eq_τ := fun t ht => h.eq_τ t (hI ht)
    eq_u := fun t ht => h.eq_u t (hI ht)
    eq_w₁ := fun t ht => h.eq_w₁ t (hI ht)
    eq_w₂ := fun t ht => h.eq_w₂ t (hI ht)
    eq_S := fun t ht => h.eq_S t (hI ht)
  }

private theorem tail_lintegral_le {T T' : ℝ} {f : ℝ → ENNReal} {c : ENNReal}
    (hT : T ≤ T') (h : (∫⁻ t in Ici T, f t) ≤ c) :
    (∫⁻ t in Ici T', f t) ≤ c := by
  have hs : Ici T' ⊆ Ici T := fun _ ht => hT.trans ht
  have hm : volume.restrict (Ici T') ≤ volume.restrict (Ici T) :=
    Measure.restrict_mono hs le_rfl
  exact (lintegral_mono' hm (le_refl f)).trans h

private theorem error_later {P : FluidPar} {C T T' : ℝ} {F : Flow}
    {Jst R : ℝ → ℝ → ℝ} (h : ErrorForm P C T F Jst R) (hT : T ≤ T') :
    ErrorForm P C T' F Jst R := by
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', hζ₁, hζ₂, hb, h₁, h₂⟩ := h
  have hi : Ioi (T' - 1) ⊆ Ioi (T - 1) :=
    fun _ ht => lt_of_le_of_lt (sub_le_sub_right hT 1) ht
  exact ⟨n, n', ζ₁, ζ₂, tame_restrict hn hi, tame_restrict hn' hi,
    hζ₁, hζ₂, fun t ht => hb t (hT.trans ht),
    tail_lintegral_le hT h₁, tail_lintegral_le hT h₂⟩

/-- What is known from the time `T` on is known from each later time on. -/
theorem LateFlow.later {P : FluidPar} {C T T' : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hT : T ≤ T') : LateFlow P C T' F Jst := by
  have hi : Ioi (T' - 1) ⊆ Ioi (T - 1) :=
    fun _ ht => lt_of_le_of_lt (sub_le_sub_right hT 1) ht
  exact {
    one_le := hF.one_le.trans hT
    solves := solves_restrict hF.solves hi isOpen_Ioi
    meas_J := hF.meas_J
    J_le := fun t ht => hF.J_le t (hT.trans ht)
    size := fun t ht => hF.size t (hT.trans ht)
    U_sq := fun t ht => hF.U_sq t (hT.trans ht)
    src_le := fun t ht => hF.src_le t (hT.trans ht)
    J_total := tail_lintegral_le hT hF.J_total
    J_split := fun t ht => hF.J_split t (hT.trans ht)
    meet := tail_lintegral_le hT hF.meet
    err_u := error_later hF.err_u hT
    err_S := error_later hF.err_S hT
    err_1 := error_later hF.err_1 hT
    err_2 := error_later hF.err_2 hT
  }

/-- The reflection `y ↦ -y`, `u ↦ -u`. It exchanges the two sound waves. -/
def Flow.mirror (F : Flow) : Flow where
  u := fun t y => -F.u t (-y)
  w₁ := fun t y => F.w₁ t (-y)
  w₂ := fun t y => F.w₂ t (-y)
  p := fun t y => F.p t (-y)
  S := fun t y => F.S t (-y)
  Ru := fun t y => F.Ru t (-y)
  R₁ := fun t y => -F.R₁ t (-y)
  R₂ := fun t y => -F.R₂ t (-y)
  RS := fun t y => -F.RS t (-y)
  src := fun t y => F.src t (-y)

private def revY (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := f t (-y)

private def oddY (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := -f t (-y)

private theorem deriv_reflect_arg (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => f (-y)) x = -deriv f (-x) := by
  have aux (g : ℝ → ℝ) (a : ℝ) (hg : DifferentiableAt ℝ g (-a)) :
      HasDerivAt (fun y => g (-y)) (-deriv g (-a)) a := by
    have hn : HasDerivAt (fun y : ℝ => -y) (-1) a :=
      (hasDerivAt_id a).neg
    have hc : HasDerivAt (fun y => g (-y)) (deriv g (-a) * (-1)) a :=
      hg.hasDerivAt.comp a hn
    simpa only [mul_neg, mul_one] using hc
  by_cases h : DifferentiableAt ℝ f (-x)
  · exact (aux f x h).deriv
  · have hn : ¬ DifferentiableAt ℝ (fun y => f (-y)) x := by
      intro hd
      apply h
      have hh := (aux (fun y => f (-y)) (-x) (by simpa only [neg_neg] using hd)).differentiableAt
      simpa only [neg_neg] using hh
    rw [deriv_zero_of_not_differentiableAt hn,
      deriv_zero_of_not_differentiableAt h, neg_zero]

private theorem deriv_reflect_value (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => -f y) x = -deriv f x := by
  by_cases h : DifferentiableAt ℝ f x
  · exact h.hasDerivAt.neg.deriv
  · have hn : ¬ DifferentiableAt ℝ (fun y => -f y) x := by
      intro hd
      apply h
      have hh : DifferentiableAt ℝ (fun y => - -f y) x := hd.neg
      simpa only [neg_neg] using hh
    rw [deriv_zero_of_not_differentiableAt hn,
      deriv_zero_of_not_differentiableAt h, neg_zero]

private theorem dy_revY (f : ℝ → ℝ → ℝ) :
    dy (revY f) = oddY (dy f) := by
  funext t y
  exact deriv_reflect_arg (f t) y

private theorem dy_oddY (f : ℝ → ℝ → ℝ) :
    dy (oddY f) = revY (dy f) := by
  funext t y
  change deriv (fun x => -f t (-x)) y = deriv (f t) (-y)
  rw [deriv_reflect_value (fun x => f t (-x)), deriv_reflect_arg, neg_neg]

private theorem dt_revY (f : ℝ → ℝ → ℝ) :
    dt (revY f) = revY (dt f) := by
  rfl

private theorem dt_oddY (f : ℝ → ℝ → ℝ) :
    dt (oddY f) = oddY (dt f) := by
  funext t y
  exact deriv_reflect_value (fun s => f s (-y)) t

private theorem mirror_absU (F : Flow) (t y : ℝ) :
    F.mirror.absU t y = F.absU t (-y) := by
  simp only [Flow.absU, Flow.p', Flow.mirror, abs_neg]

private theorem neg_wave_pair (a b : ℝ) :
    -a + b = -(a - b) ∧ -a - b = -(a + b) := by
  constructor <;> ring

theorem Flow.mirror_waves (P : FluidPar) (F : Flow) (t y : ℝ) : F.mirror.rp P t y = -F.rm P t (-y) ∧ F.mirror.rm P t y = -F.rp P t (-y) ∧
    F.mirror.z P 0 t y = -F.z P 1 t (-y) ∧ F.mirror.z P 1 t y = -F.z P 0 t (-y) ∧ F.mirror.z P 2 t y = F.z P 2 t (-y) ∧
    F.mirror.z P 3 t y = F.z P 3 t (-y) ∧ F.mirror.z P 4 t y = F.z P 4 t (-y) ∧ F.mirror.absU t y = F.absU t (-y) := by
  let a := 2 * Real.sqrt P.γ / (P.γ - 1) * (F.p t (-y) ^ ((P.γ - 1) / (2 * P.γ)) - 1)
  let b := Real.sqrt P.γ * (F.S t (-y) / P.cp - (F.τ P t (-y) - 1))
  refine ⟨(neg_wave_pair (F.u t (-y)) a).1, (neg_wave_pair (F.u t (-y)) a).2,
    (neg_wave_pair (F.u t (-y)) b).1, (neg_wave_pair (F.u t (-y)) b).2,
    ?_, rfl, rfl, mirror_absU F t y⟩
  change F.S t (-y) + P.α * dy (oddY F.u) t y =
    F.S t (-y) + P.α * dy F.u t (-y)
  simp only [dy_oddY, revY]

private theorem integral_rev (f : ℝ → ℝ) :
    (∫ y, f (-y)) = ∫ y, f y := by
  apply integral_neg_eq_self

private theorem lintegral_rev (f : ℝ → ENNReal) :
    (∫⁻ y, f (-y)) = ∫⁻ y, f y := by
  apply lintegral_neg_eq_self

private theorem neg_preserves_volume :
    MeasurePreserving (fun y : ℝ => -y) volume volume := by
  have hn : Measurable (fun y : ℝ => -y) := measurable_id.neg
  refine ⟨hn, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hn hs]
  have h := lintegral_rev (s.indicator (fun _ => (1 : ENNReal)))
  change (∫⁻ y : ℝ, ((fun x : ℝ => -x) ⁻¹' s).indicator (fun _ => (1 : ENNReal)) y) =
    (∫⁻ y : ℝ, s.indicator (fun _ => (1 : ENNReal)) y) at h
  rw [lintegral_indicator (hs.preimage hn), lintegral_indicator hs] at h
  simpa [lintegral_const] using h

private theorem integrable_rev {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun y => f (-y)) volume := by
  have hm : Integrable f (Measure.map (fun y : ℝ => -y) volume) := by
    rw [neg_preserves_volume.map_eq]
    exact hf
  exact (integrable_map_measure hm.aestronglyMeasurable
    neg_preserves_volume.measurable.aemeasurable).mp hm

private theorem measurable_revY {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (revY f)) := by
  have hm : Measurable (fun z : ℝ × ℝ => (z.1, -z.2)) := by
    fun_prop
  exact hf.comp hm

private theorem lintegral_revY (f : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (revY f t y)) = ∫⁻ y, ENNReal.ofReal (f t y) :=
  lintegral_rev (fun y => ENNReal.ofReal (f t y))

private theorem lintegral_sq_revY (f : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (revY f t y ^ 2)) = ∫⁻ y, ENNReal.ofReal (f t y ^ 2) :=
  lintegral_rev (fun y => ENNReal.ofReal (f t y ^ 2))

private def YReflection (g f : ℝ → ℝ → ℝ) : Prop :=
  g = revY f ∨ g = oddY f

private theorem reflection_dy (g f : ℝ → ℝ → ℝ) (h : YReflection g f) :
    YReflection (dy g) (dy f) := by
  rcases h with rfl | rfl
  · exact Or.inr (dy_revY f)
  · exact Or.inl (dy_oddY f)

private theorem reflection_dt (g f : ℝ → ℝ → ℝ) (h : YReflection g f) :
    YReflection (dt g) (dt f) := by
  rcases h with rfl | rfl
  · exact Or.inl (dt_revY f)
  · exact Or.inr (dt_oddY f)

private theorem reflection_iter
    (D : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ))
    (hD : ∀ g f, YReflection g f → YReflection (D g) (D f))
    {g f : ℝ → ℝ → ℝ} (h : YReflection g f) (j : ℕ) :
    YReflection (D^[j] g) (D^[j] f) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact hD _ _ ih

private theorem reflection_sq {g f : ℝ → ℝ → ℝ} (h : YReflection g f) (t : ℝ) :
    (fun y => g t y ^ 2) = (fun y => f t (-y) ^ 2) := by
  rcases h with rfl | rfl
  · rfl
  · funext y
    exact neg_sq _

private theorem sq_reflection {g f : ℝ → ℝ → ℝ} (h : YReflection g f) (t : ℝ) :
    sq g t = sq f t := by
  unfold sq
  rw [reflection_sq h t]
  exact integral_rev (fun y => f t y ^ 2)

private theorem tame_reflection {I : Set ℝ} {g f : ℝ → ℝ → ℝ}
    (hf : Tame I f) (hr : YReflection g f) : Tame I g := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (revY f)) (I ×ˢ univ) := by
    have he : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (z.1, -z.2)) (I ×ˢ univ) := by
      fun_prop
    exact hf.1.comp he (fun _ hz => ⟨hz.1, mem_univ _⟩)
  constructor
  · rcases hr with rfl | rfl
    · exact hs
    · exact hs.neg
  · intro m j K hK hc
    obtain ⟨C, hC⟩ := hf.2 m j K hK hc
    refine ⟨C, ?_⟩
    intro t ht
    obtain ⟨hi, hb⟩ := hC t ht
    have hd := reflection_iter dt reflection_dt (reflection_iter dy reflection_dy hr j) m
    constructor
    · rw [reflection_sq hd t]
      exact integrable_rev hi
    · rw [sq_reflection hd t]
      exact hb

private theorem tame_revY {I : Set ℝ} {f : ℝ → ℝ → ℝ} (h : Tame I f) :
    Tame I (revY f) :=
  tame_reflection h (Or.inl rfl)

private theorem tame_oddY {I : Set ℝ} {f : ℝ → ℝ → ℝ} (h : Tame I f) :
    Tame I (oddY f) :=
  tame_reflection h (Or.inr rfl)

private theorem abs_dy_reflection {g f : ℝ → ℝ → ℝ} (h : YReflection g f)
    (j : ℕ) (t y : ℝ) : |(dy^[j] g) t y| = |(dy^[j] f) t (-y)| := by
  rcases reflection_iter dy reflection_dy h j with he | he
  · simp only [he, revY]
  · simp only [he, oddY, abs_neg]

private theorem mirror_absDU (F : Flow) (j : ℕ) (t y : ℝ) :
    F.mirror.absDU j t y = F.absDU j t (-y) := by
  unfold Flow.absDU
  rw [abs_dy_reflection (g := F.mirror.p') (f := F.p') (Or.inl rfl) j t y,
    abs_dy_reflection (g := F.mirror.u) (f := F.u) (Or.inr rfl) j t y,
    abs_dy_reflection (g := F.mirror.w₁) (f := F.w₁) (Or.inl rfl) j t y,
    abs_dy_reflection (g := F.mirror.w₂) (f := F.w₂) (Or.inl rfl) j t y,
    abs_dy_reflection (g := F.mirror.S) (f := F.S) (Or.inl rfl) j t y]

private theorem mirror_absDR (F : Flow) (j : ℕ) (t y : ℝ) :
    F.mirror.absDR j t y = F.absDR j t (-y) := by
  unfold Flow.absDR
  rw [abs_dy_reflection (g := F.mirror.Ru) (f := F.Ru) (Or.inl rfl) j t y,
    abs_dy_reflection (g := F.mirror.R₁) (f := F.R₁) (Or.inr rfl) j t y,
    abs_dy_reflection (g := F.mirror.R₂) (f := F.R₂) (Or.inr rfl) j t y,
    abs_dy_reflection (g := F.mirror.RS) (f := F.RS) (Or.inr rfl) j t y]

private theorem mirror_J (F : Flow) (t y : ℝ) :
    F.mirror.J t y = F.J t (-y) := by
  simp only [Flow.J, mirror_absDU, mirror_absDR]

private theorem shear_flux_reflection (a : ℝ) (w R : ℝ → ℝ → ℝ) :
    (fun s x => a * dy (revY w) s x + oddY R s x) =
      oddY (fun s x => a * dy w s x + R s x) := by
  funext s x
  rw [dy_revY]
  simp only [oddY]
  ring

private theorem entropy_flux_reflection (P : FluidPar) (F : Flow) :
    (fun s x => P.α * (dy F.mirror.S s x + dy F.mirror.p s x / F.mirror.p s x) +
      F.mirror.RS s x) =
    oddY (fun s x => P.α * (dy F.S s x + dy F.p s x / F.p s x) + F.RS s x) := by
  funext s x
  change P.α * (dy (revY F.S) s x + dy (revY F.p) s x / F.p s (-x)) +
    oddY F.RS s x = - (P.α * (dy F.S s (-x) + dy F.p s (-x) / F.p s (-x)) + F.RS s (-x))
  rw [dy_revY F.S, dy_revY F.p]
  simp only [oddY, neg_div]
  ring

private theorem solves_mirror {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) : F.mirror.Solves P I := by
  refine {
    isOpen := h.isOpen
    p_pos := fun t ht y => h.p_pos t ht (-y)
    tame_p := tame_revY h.tame_p
    tame_u := tame_oddY h.tame_u
    tame_w₁ := tame_revY h.tame_w₁
    tame_w₂ := tame_revY h.tame_w₂
    tame_S := tame_revY h.tame_S
    tame_Ru := tame_revY h.tame_Ru
    tame_R₁ := tame_oddY h.tame_R₁
    tame_R₂ := tame_oddY h.tame_R₂
    tame_RS := tame_oddY h.tame_RS
    tame_src := tame_revY h.tame_src
    eq_τ := ?_
    eq_u := ?_
    eq_w₁ := ?_
    eq_w₂ := ?_
    eq_S := ?_
  }
  · intro t ht y
    change dt (revY (F.τ P)) t y = dy (oddY F.u) t y
    rw [dt_revY, dy_oddY]
    exact h.eq_τ t ht (-y)
  · intro t ht y
    change dt (oddY F.u) t y + dy (revY F.p) t y =
      dy (fun s x => P.μ₁ * dy (oddY F.u) s x + revY F.Ru s x) t y
    rw [dt_oddY F.u, dy_revY F.p, dy_oddY F.u]
    change -dt F.u t (-y) + -dy F.p t (-y) =
      dy (revY (fun s x => P.μ₁ * dy F.u s x + F.Ru s x)) t y
    rw [dy_revY]
    simp only [oddY]
    rw [← h.eq_u t ht (-y)]
    ring
  · intro t ht y
    change dt (revY F.w₁) t y =
      dy (fun s x => P.μ₂ * dy (revY F.w₁) s x + oddY F.R₁ s x) t y
    rw [dt_revY, shear_flux_reflection, dy_oddY]
    exact h.eq_w₁ t ht (-y)
  · intro t ht y
    change dt (revY F.w₂) t y =
      dy (fun s x => P.μ₂ * dy (revY F.w₂) s x + oddY F.R₂ s x) t y
    rw [dt_revY, shear_flux_reflection, dy_oddY]
    exact h.eq_w₂ t ht (-y)
  · intro t ht y
    rw [entropy_flux_reflection, dy_oddY]
    exact h.eq_S t ht (-y)

private theorem abs_three_neg (a b c : ℝ) :
    |(-a) - (-b) - (-c)| = |a - b - c| := by
  rw [show (-a) - (-b) - (-c) = -(a - b - c) by ring, abs_neg]

private theorem error_mirror {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst R R' : ℝ → ℝ → ℝ} (h : ErrorForm P C T F Jst R)
    (hr : YReflection R' R) : ErrorForm P C T F.mirror (revY Jst) R' := by
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', hζ₁, hζ₂, hb, h₁, h₂⟩ := h
  have hi₁ : (∫⁻ t in Ici T, ∫⁻ y, ENNReal.ofReal (revY ζ₁ t y)) ≤
      ENNReal.ofReal C := by
    simpa only [lintegral_revY] using h₁
  have hi₂ : (∫⁻ t in Ici T, (∫⁻ y, ENNReal.ofReal (revY ζ₂ t y ^ 2)) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal C := by
    simpa only [lintegral_sq_revY] using h₂
  rcases hr with rfl | rfl
  · refine ⟨revY n, oddY n', revY ζ₁, revY ζ₂, tame_revY hn, tame_oddY hn',
      measurable_revY hζ₁, measurable_revY hζ₂, ?_, hi₁, hi₂⟩
    intro t ht y
    rw [dt_revY n, dy_revY n, dy_oddY n', mirror_absU]
    simpa only [revY, oddY, abs_neg] using hb t ht (-y)
  · refine ⟨oddY n, revY n', revY ζ₁, revY ζ₂, tame_oddY hn, tame_revY hn',
      measurable_revY hζ₁, measurable_revY hζ₂, ?_, hi₁, hi₂⟩
    intro t ht y
    rw [dt_oddY n, dy_oddY n, dy_revY n', mirror_absU]
    simpa only [revY, oddY, abs_neg, abs_three_neg] using hb t ht (-y)

private theorem mirror_total_integral (F : Flow) (Jst : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (revY Jst t y ^ 2 + F.mirror.absDR 1 t y ^ 2)) =
    ∫⁻ y, ENNReal.ofReal (Jst t y ^ 2 + F.absDR 1 t y ^ 2) := by
  simp only [mirror_absDR]
  exact lintegral_rev (fun y => ENNReal.ofReal (Jst t y ^ 2 + F.absDR 1 t y ^ 2))

private theorem mirror_meet_integral (P : FluidPar) (F : Flow) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (F.mirror.S t y ^ 2 *
      (F.mirror.rp P t y ^ 2 + F.mirror.rm P t y ^ 2) +
      F.mirror.rp P t y ^ 2 * F.mirror.rm P t y ^ 2)) =
    ∫⁻ y, ENNReal.ofReal (F.S t y ^ 2 * (F.rp P t y ^ 2 + F.rm P t y ^ 2) +
      F.rp P t y ^ 2 * F.rm P t y ^ 2) := by
  have hp (y : ℝ) :
      F.mirror.S t y ^ 2 * (F.mirror.rp P t y ^ 2 + F.mirror.rm P t y ^ 2) +
        F.mirror.rp P t y ^ 2 * F.mirror.rm P t y ^ 2 =
      F.S t (-y) ^ 2 * (F.rp P t (-y) ^ 2 + F.rm P t (-y) ^ 2) +
        F.rp P t (-y) ^ 2 * F.rm P t (-y) ^ 2 := by
    rw [(F.mirror_waves P t y).1, (F.mirror_waves P t y).2.1,
      show F.mirror.S t y = F.S t (-y) from rfl]
    ring
  simp only [hp]
  exact lintegral_rev (fun y => ENNReal.ofReal
    (F.S t y ^ 2 * (F.rp P t y ^ 2 + F.rm P t y ^ 2) +
      F.rp P t y ^ 2 * F.rm P t y ^ 2))

theorem LateFlow.mirror {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    LateFlow P C T F.mirror (fun t y => Jst t (-y)) := by
  change LateFlow P C T F.mirror (revY Jst)
  refine {
    one_le := hF.one_le
    solves := solves_mirror hF.solves
    meas_J := measurable_revY hF.meas_J
    J_le := ?_
    size := ?_
    U_sq := ?_
    src_le := ?_
    J_total := ?_
    J_split := ?_
    meet := ?_
    err_u := error_mirror hF.err_u (Or.inl rfl)
    err_S := error_mirror hF.err_S (Or.inr rfl)
    err_1 := error_mirror hF.err_1 (Or.inr rfl)
    err_2 := error_mirror hF.err_2 (Or.inr rfl)
  }
  · intro t ht y
    simp only [mirror_absDU, mirror_absDR]
    exact hF.J_le t ht (-y)
  · intro t ht y
    rw [mirror_absU]
    exact hF.size t ht (-y)
  · intro t ht
    have hr : YReflection F.mirror.absU F.absU :=
      Or.inl (funext fun s => funext fun y => mirror_absU F s y)
    rw [sq_reflection hr t]
    exact hF.U_sq t ht
  · intro t ht y
    rw [mirror_absDU, mirror_J]
    exact hF.src_le t ht (-y)
  · simpa only [mirror_total_integral] using hF.J_total
  · intro t ht
    obtain ⟨J₁, J₂, hm₁, hm₂, hp, h₁, h₂⟩ := hF.J_split t ht
    refine ⟨revY J₁, revY J₂, measurable_revY hm₁, measurable_revY hm₂,
      fun s hs y => hp s hs (-y), ?_, ?_⟩
    · intro s hs
      rw [lintegral_sq_revY]
      exact h₁ s hs
    · simpa only [lintegral_sq_revY] using h₂
  · simpa only [mirror_meet_integral] using hF.meet

/-- The number `β = c (1 + e^{-S/c_p}) / 2 - c_*`, by which the speed of the wave `r_+` differs from `c_*`. -/
noncomputable def Flow.betaW (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  P.sound (F.p t y) * (1 + Real.exp (-(F.S t y / P.cp))) / 2 - Real.sqrt P.γ

end DiffusionWaves
