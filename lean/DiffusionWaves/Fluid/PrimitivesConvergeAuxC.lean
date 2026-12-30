-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxB

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

lemma val_abs_bound {T t H : ℝ} {f g : ℝ → ℝ → ℝ} (hH : 0 ≤ H)
    (hp : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ g s y)
    (hg : lsqMass T t g ≤ ENNReal.ofReal H) : |lsqVal T t f| ≤ H := by
  have h₁ : lsqVal T t f ≤ H :=
    lsq_val_le hH (fun s hs y => (le_abs_self _).trans (hp s hs y)) hg
  have h₂ : lsqVal T t (fun s y => -f s y) ≤ H :=
    lsq_val_le hH (fun s hs y => (neg_le_abs _).trans (hp s hs y)) hg
  have h₃ : lsqVal T t (fun s y => -f s y) = -lsqVal T t f := by
    unfold lsqVal
    simp only [integral_neg]
  rw [h₃] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

section Alg

variable {P : FluidPar} {T t : ℝ} {F : Flow} {f g : ℝ → ℝ → ℝ}

lemma alg_cont (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) :
    ContinuousOn (Function.uncurry f) (Ioi (T - 1) ×ˢ univ) := by
  induction hf with
  | const a => exact continuousOn_const
  | jet k hk m j => exact (lsq_jet_smooth isOpen_Ioi hk m j).continuousOn
  | power a =>
    have hp : ContinuousOn (Function.uncurry F.p) (Ioi (T - 1) ×ˢ univ) := by
      have h := hF.tame_p.1.continuousOn.add
        (continuousOn_const (c := (1 : ℝ)) (s := Ioi (T - 1) ×ˢ univ))
      refine h.congr ?_
      rintro ⟨s, y⟩ _
      simp [Function.uncurry, Flow.p']
    exact hp.rpow_const (fun x hx => Or.inl (hF.p_pos x.1 hx.1 x.2).ne')
  | expo a =>
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF.tame_S.1.continuousOn)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | congr _ he h => exact h.congr (fun x hx => he x.1 hx.1 x.2)

lemma mem_open {s : ℝ} (hs : s ∈ Icc T t) : s ∈ Ioi (T - 1) :=
  show T - 1 < s by linarith [hs.1]

lemma alg_slab (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) :
    ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ) :=
  (alg_cont hF hf).mono lsq_slab

lemma alg_slice (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) {s : ℝ}
    (hs : s ∈ Ioi (T - 1)) : Continuous (f s) :=
  continuous_iff_continuousAt.mpr fun x => (psd_alg_d hF hf hs x).2.continuousAt

/-- The primitive with the value `k` at the point zero and at the time `T`. -/
noncomputable def hat (U f : ℝ → ℝ → ℝ) (T k s y : ℝ) : ℝ :=
  psdPrim U s y + (k + ∫ σ in T..s, f σ 0)

lemma drift_deriv (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) {s : ℝ}
    (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => ∫ σ in T..r, f σ y) (f s y) s := by
  have hc : ContinuousOn (fun σ => f σ y) (Ioi (T - 1)) :=
    fun r hr => (psd_alg_d hF hf hr y).1.continuousAt.continuousWithinAt
  have hT : T ∈ Ioi (T - 1) := show T - 1 < T by linarith
  have hsub : uIcc T s ⊆ Ioi (T - 1) := fun r hr => lt_of_lt_of_le (lt_min hT hs) hr.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hc.continuousAt (isOpen_Ioi.mem_nhds hs))

lemma prim_time {U f q : ℝ → ℝ → ℝ} (hF : F.Solves P (Ioi (T - 1)))
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hU : lsqAlg P T F U) (hf : lsqAlg P T F f) (hq : lsqAlg P T F q)
    (heq : ∀ s ∈ Ioi (T - 1), ∀ y, dt U s y = dy f s y + q s y)
    {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun r => psdPrim U r y) (f s y - f s 0 + psdPrim q s y) s := by
  have hs' := Ioo_subset_Icc_self hs
  have hdf := (lsq_alg_closed hF hf).2
  have hg : lsqAlg P T F (fun s y => dy f s y + q s y) := .add hdf hq
  obtain ⟨B, hB⟩ := lsq_alg_bound hu hg
  have h := psd_prim_time (f := U) (g := fun s y => dy f s y + q s y)
    (fun r hr => alg_slice hF hU (mem_open hr)) (fun r hr => alg_slice hF hg (mem_open hr))
    (fun r hr x => by
      have h := (psd_alg_d hF hU (mem_open hr) x).1
      rwa [heq r (mem_open hr) x] at h) hB hs y
  have he : psdPrim (fun s y => dy f s y + q s y) s y = f s y - f s 0 + psdPrim q s y := by
    have i₁ : IntervalIntegrable (dy f s) volume 0 y :=
      (alg_slice hF hdf (mem_open hs')).intervalIntegrable _ _
    have i₂ : IntervalIntegrable (q s) volume 0 y :=
      (alg_slice hF hq (mem_open hs')).intervalIntegrable _ _
    change (∫ x in (0 : ℝ)..y, (dy f s x + q s x)) = _
    rw [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (psd_alg_d hF hf (mem_open hs') x).2) i₁]
    rfl
  rwa [he] at h

lemma prim_space {U : ℝ → ℝ → ℝ} (hF : F.Solves P (Ioi (T - 1))) (hU : lsqAlg P T F U)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) : HasDerivAt (psdPrim U s) (U s y) y :=
  ((alg_slice hF hU hs).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma hat_cont {U f : ℝ → ℝ → ℝ} (hF : F.Solves P (Ioi (T - 1))) (htt : T < t)
    (hU : lsqAlg P T F U) (hf : lsqAlg P T F f) (k : ℝ) :
    ContinuousOn (Function.uncurry (hat U f T k)) (Icc T t ×ˢ univ) := by
  have h₁ := psd_prim_cont htt (alg_slab (t := t) hF hU)
  have h₂ : ContinuousOn (fun s => k + ∫ σ in T..s, f σ 0) (Icc T t) := fun s hs =>
    ((drift_deriv hF hf (mem_open hs) 0).const_add k).continuousAt.continuousWithinAt
  exact h₁.add (h₂.comp continuousOn_fst (fun x hx => hx.1))

/-- A smooth function of the corrected primitive, tested with the density. -/
theorem wave_dual {D b x N k ε : ℝ} (hF : F.Solves P (Ioi (T - 1))) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    {ψ U f q V W E : ℝ → ℝ → ℝ} (hψ : BackDensity D b T t x (fun _ _ => 0) ψ)
    (hU : lsqAlg P T F U) (hf : lsqAlg P T F f) (hq : lsqAlg P T F q)
    (hV : lsqAlg P T F V) (hW : lsqAlg P T F W)
    (heq : ∀ s ∈ Ioi (T - 1), ∀ y, dt U s y = dy f s y + q s y)
    {G G₁ G₂ : ℝ → ℝ} (hG : ∀ w, HasDerivAt G (G₁ w) w) (hG₁ : ∀ w, HasDerivAt G₁ (G₂ w) w)
    (hG₂ : Continuous G₂)
    (hw : ∀ s ∈ Icc T t, ∀ y, |hat U f T k s y + V s y| ≤ N) (hε : 0 ≤ ε)
    (hE : ∀ s ∈ Icc T t, ∀ y,
      |ψ s y * (G₁ (hat U f T k s y + V s y) *
          (f s y + psdPrim q s y + dt V s y + b * (U s y + dy V s y) -
            D * (dy U s y + dy (dy V) s y) - dy W s y) -
          D * (G₂ (hat U f T k s y + V s y) * (U s y + dy V s y) ^ 2) -
          G₂ (hat U f T k s y + V s y) * (U s y + dy V s y) * W s y) -
        dy ψ s y * (G₁ (hat U f T k s y + V s y) * W s y)| ≤ E s y)
    (hEi : lsqMass T t E ≤ ENNReal.ofReal ε) :
    |(∫ y, ψ t y * G (hat U f T k t y + V t y)) -
      ∫ y, ψ T y * G (hat U f T k T y + V T y)| ≤ ε := by
  let w : ℝ → ℝ → ℝ := fun s y => hat U f T k s y + V s y
  have hTT : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
  have hN : 0 ≤ N := (abs_nonneg _).trans (hw T hTT 0)
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt
  have cG₁ : Continuous G₁ := continuous_iff_continuousAt.mpr fun r => (hG₁ r).continuousAt
  have bd : ∀ g : ℝ → ℝ, Continuous g → ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc T t, ∀ y, |g (w s y)| ≤ B := by
    intro g hg
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨|B|, abs_nonneg _, fun s hs y => ?_⟩
    exact (hB _ (abs_le.mp (hw s hs y))).trans (le_abs_self B)
  obtain ⟨g₀, hg₀, bG⟩ := bd G cG
  obtain ⟨g₁, hg₁, bG₁⟩ := bd G₁ cG₁
  obtain ⟨g₂, hg₂, bG₂⟩ := bd G₂ hG₂
  have ab : ∀ {h : ℝ → ℝ → ℝ}, lsqAlg P T F h → ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc T t, ∀ y, |h s y| ≤ B := by
    intro h hh
    obtain ⟨B, hB⟩ := lsq_alg_bound hu hh
    exact ⟨|B|, abs_nonneg _, fun s hs y => (hB s hs y).trans (le_abs_self B)⟩
  obtain ⟨hVt, hVy⟩ := lsq_alg_closed hF hV
  have hVyy := (lsq_alg_closed hF hVy).2
  have hUy := (lsq_alg_closed hF hU).2
  have hWy := (lsq_alg_closed hF hW).2
  obtain ⟨Bf, hBf, bf⟩ := ab hf
  obtain ⟨Bq, hBq, bq⟩ := ab hq
  obtain ⟨Bs, hBs, bs⟩ := ab hVt
  obtain ⟨B₁, hB₁, b₁⟩ := ab (.add hU hVy)
  obtain ⟨B₂, hB₂, b₂⟩ := ab (.add hUy hVyy)
  obtain ⟨B₃, hB₃, b₃⟩ := ab hW
  obtain ⟨B₄, hB₄, b₄⟩ := ab hWy
  have cw : ContinuousOn (Function.uncurry w) (Icc T t ×ˢ univ) :=
    (hat_cont hF htt hU hf k).add (alg_slab hF hV)
  let Q := fun s y => G (w s y)
  let Qt := fun s y => G₁ (w s y) * (f s y + psdPrim q s y + dt V s y)
  let Qy := fun s y => G₁ (w s y) * (U s y + dy V s y)
  let Qyy := fun s y => G₂ (w s y) * (U s y + dy V s y) * (U s y + dy V s y) +
    G₁ (w s y) * (dy U s y + dy (dy V) s y)
  let L := fun s y => G₁ (w s y) * W s y
  let Ly := fun s y => G₂ (w s y) * (U s y + dy V s y) * W s y + G₁ (w s y) * dy W s y
  have dwt : ∀ s ∈ Ioo T t, ∀ y,
      HasDerivAt (fun r => w r y) (f s y + psdPrim q s y + dt V s y) s := by
    intro s hs y
    have hs' := mem_open (Ioo_subset_Icc_self hs)
    have h := ((prim_time hF hu hU hf hq heq hs y).add
      ((drift_deriv hF hf hs' 0).const_add k)).add (psd_alg_d hF hV hs' y).1
    have he : f s y + psdPrim q s y + dt V s y =
        f s y - f s 0 + psdPrim q s y + f s 0 + dt V s y := by ring
    rw [he]
    exact h
  have dwy : ∀ s ∈ Icc T t, ∀ y, HasDerivAt (w s) (U s y + dy V s y) y := by
    intro s hs y
    exact ((prim_space hF hU (mem_open hs) y).add_const _).add (psd_alg_d hF hV (mem_open hs) y).2
  have cp : ContinuousOn (Function.uncurry (psdPrim q)) (Icc T t ×ˢ univ) :=
    psd_prim_cont htt (alg_slab hF hq)
  have cQt : ContinuousOn (Function.uncurry Qt) (Icc T t ×ˢ univ) :=
    (cG₁.comp_continuousOn cw).mul (((alg_slab hF hf).add cp).add (alg_slab hF hVt))
  have cQy : ContinuousOn (Function.uncurry Qy) (Icc T t ×ˢ univ) :=
    (cG₁.comp_continuousOn cw).mul ((alg_slab hF hU).add (alg_slab hF hVy))
  have cQyy : ContinuousOn (Function.uncurry Qyy) (Icc T t ×ˢ univ) :=
    (((hG₂.comp_continuousOn cw).mul ((alg_slab hF hU).add (alg_slab hF hVy))).mul
      ((alg_slab hF hU).add (alg_slab hF hVy))).add
      ((cG₁.comp_continuousOn cw).mul ((alg_slab hF hUy).add (alg_slab hF hVyy)))
  have cL : ContinuousOn (Function.uncurry L) (Icc T t ×ˢ univ) :=
    (cG₁.comp_continuousOn cw).mul (alg_slab hF hW)
  have cLy : ContinuousOn (Function.uncurry Ly) (Icc T t ×ˢ univ) :=
    (((hG₂.comp_continuousOn cw).mul ((alg_slab hF hU).add (alg_slab hF hVy))).mul
      (alg_slab hF hW)).add ((cG₁.comp_continuousOn cw).mul (alg_slab hF hWy))
  have bQt : ∀ s ∈ Icc T t, ∀ y, |Qt s y| ≤ g₁ * (Bf + Bq + Bs) * (1 + |y|) := by
    intro s hs y
    have h₁ := psd_prim_bound (f := q) (fun z => bq s hs z) y
    have h₂ : |f s y + psdPrim q s y + dt V s y| ≤ (Bf + Bq + Bs) * (1 + |y|) := by
      refine (abs_add_le _ _).trans ?_
      have h₃ := abs_add_le (f s y) (psdPrim q s y)
      have h₄ := bf s hs y
      have h₅ := bs s hs y
      nlinarith [abs_nonneg y, mul_nonneg hBf (abs_nonneg y), mul_nonneg hBs (abs_nonneg y)]
    change |G₁ (w s y) * _| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (bG₁ s hs y) h₂ (abs_nonneg _) hg₁
  have bQy : ∀ s ∈ Icc T t, ∀ y, |Qy s y| ≤ g₁ * B₁ := by
    intro s hs y
    change |G₁ (w s y) * _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (bG₁ s hs y) (b₁ s hs y) (abs_nonneg _) hg₁
  have bQyy : ∀ s ∈ Icc T t, ∀ y, |Qyy s y| ≤ g₂ * B₁ * B₁ + g₁ * B₂ := by
    intro s hs y
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h₁ := bG₁ s hs y
    have h₂ := bG₂ s hs y
    have h₃ := b₁ s hs y
    have h₄ := b₂ s hs y
    exact add_le_add (mul_le_mul (mul_le_mul h₂ h₃ (abs_nonneg _) hg₂) h₃ (abs_nonneg _)
      (by positivity)) (mul_le_mul h₁ h₄ (abs_nonneg _) hg₁)
  have bL : ∀ s ∈ Icc T t, ∀ y, |L s y| ≤ g₁ * B₃ := by
    intro s hs y
    change |G₁ (w s y) * _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (bG₁ s hs y) (b₃ s hs y) (abs_nonneg _) hg₁
  have bLy : ∀ s ∈ Icc T t, ∀ y, |Ly s y| ≤ g₂ * B₁ * B₃ + g₁ * B₄ := by
    intro s hs y
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h₁ := bG₁ s hs y
    have h₂ := bG₂ s hs y
    have h₃ := b₁ s hs y
    exact add_le_add (mul_le_mul (mul_le_mul h₂ h₃ (abs_nonneg _) hg₂) (b₃ s hs y) (abs_nonneg _)
      (by positivity)) (mul_le_mul h₁ (b₄ s hs y) (abs_nonneg _) hg₁)
  obtain ⟨B, hB⟩ := hψ.decay
  let K₀ := g₁ * (Bf + Bq + Bs) + |b| * (g₁ * B₁) + |D| * (g₂ * B₁ * B₁ + g₁ * B₂) +
    (g₂ * B₁ * B₃ + g₁ * B₄)
  have hR : lsqInt T t (psdDual D b (fun _ _ => 0) ψ Qt Qy Qyy L Ly) := by
    apply psd_tail_lsqInt (M := B * K₀ + B * (g₁ * B₃)) htt
    · exact (hψ.smooth.continuousOn.mul (((cQt.add ((continuousOn_const.add
        continuousOn_const).mul cQy)).sub (continuousOn_const.mul cQyy)).sub cLy)).sub
        ((psd_dy_slab htt hψ.smooth).mul cL)
    · intro s hs y
      have hd := hB s hs y
      have p₀ := (hψ.pos s hs y).le
      have d₂ := abs_nonneg ((dy^[2] ψ) s y)
      have d₁ := abs_nonneg (dy ψ s y)
      have e₀ : ψ s y ≤ B * Real.exp (-|y|) := by linarith
      have e₁ : |dy ψ s y| ≤ B * Real.exp (-|y|) := by linarith
      have e₂ : 0 ≤ B * Real.exp (-|y|) := p₀.trans e₀
      have hy : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
      have hfac : |Qt s y + (b + 0) * Qy s y - D * Qyy s y - Ly s y| ≤ K₀ * (1 + |y|) := by
        have h₁ := bQt s hs y
        have h₂ : |(b + 0) * Qy s y| ≤ |b| * (g₁ * B₁) := by
          rw [add_zero, abs_mul]
          exact mul_le_mul_of_nonneg_left (bQy s hs y) (abs_nonneg _)
        have h₃ : |D * Qyy s y| ≤ |D| * (g₂ * B₁ * B₁ + g₁ * B₂) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (bQyy s hs y) (abs_nonneg _)
        have h₄ := bLy s hs y
        have h₅ : 0 ≤ |b| * (g₁ * B₁) + |D| * (g₂ * B₁ * B₁ + g₁ * B₂) +
          (g₂ * B₁ * B₃ + g₁ * B₄) := by positivity
        have h₆ := mul_le_mul_of_nonneg_left hy h₅
        have h₇ : |Qt s y + (b + 0) * Qy s y - D * Qyy s y - Ly s y| ≤
            |Qt s y| + |(b + 0) * Qy s y| + |D * Qyy s y| + |Ly s y| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_add_le _ _
        unfold K₀
        linarith
      unfold psdDual
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg p₀]
      have h₁ := mul_le_mul e₀ hfac (abs_nonneg _) e₂
      have h₂ := mul_le_mul e₁ (bL s hs y) (abs_nonneg _) e₂
      have h₃ : B * Real.exp (-|y|) * (g₁ * B₃) ≤ B * Real.exp (-|y|) * (g₁ * B₃) * (1 + |y|) :=
        le_mul_of_one_le_right (by positivity) hy
      have h₄ : (B * K₀ + B * (g₁ * B₃)) * psdTail y =
          B * Real.exp (-|y|) * (K₀ * (1 + |y|)) + B * Real.exp (-|y|) * (g₁ * B₃) * (1 + |y|) := by
        unfold psdTail
        ring
      rw [h₄]
      linarith
  have hM : ∃ M : ℝ, g₁ * (Bf + Bq + Bs) ≤ M ∧ g₁ * B₁ ≤ M ∧ g₁ * B₃ ≤ M :=
    ⟨max (g₁ * (Bf + Bq + Bs)) (max (g₁ * B₁) (g₁ * B₃)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨M, m₁, m₂, m₃⟩ := hM
  have hdual := psd_duality (N := g₀) (M := M) (Q := Q) (Qt := Qt) (Qy := Qy) (Qyy := Qyy)
    (L := L) (Ly := Ly) htt hψ contDiffOn_const (fun s _ y => by simp)
    ⟨0, fun s _ y => by simp [dy]⟩ (cG.comp_continuousOn cw) bG
    (fun s hs y => (hG _).comp s (dwt s hs y))
    (fun s hs y => (hG _).comp y (dwy s (Ioo_subset_Icc_self hs) y))
    (fun s hs y => by
      have hs' := Ioo_subset_Icc_self hs
      exact ((hG₁ _).comp y (dwy s hs' y)).mul ((psd_alg_d hF hU (mem_open hs') y).2.add
        (psd_alg_d hF hVy (mem_open hs') y).2))
    (fun s hs y => by
      have hs' := Ioo_subset_Icc_self hs
      exact ((hG₁ _).comp y (dwy s hs' y)).mul (psd_alg_d hF hW (mem_open hs') y).2)
    (fun s hs => cQt.comp_continuous (f := fun y : ℝ => (s, y)) (by fun_prop)
      (fun _ => ⟨Ioo_subset_Icc_self hs, mem_univ _⟩))
    (fun s hs y => (bQt s (Ioo_subset_Icc_self hs) y).trans
      (mul_le_mul_of_nonneg_right m₁ (by positivity)))
    (fun s hs y => (bQy s (Ioo_subset_Icc_self hs) y).trans m₂)
    (fun s hs y => (bL s (Ioo_subset_Icc_self hs) y).trans m₃) hR
  change |(∫ y, ψ t y * Q t y) - ∫ y, ψ T y * Q T y| ≤ ε
  rw [← hdual]
  refine val_abs_bound hε (fun s hs y => ?_) hEi
  refine le_trans (le_of_eq ?_) (hE s hs y)
  congr 1
  simp only [psdDual, Qt, Qy, Qyy, L, Ly, w]
  ring

end Alg

end PConv

end DiffusionWaves
