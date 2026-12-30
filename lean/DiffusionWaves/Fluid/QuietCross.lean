-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietSmall

public import DiffusionWaves.Fluid.LateCross

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

private lemma qc_D_pos (P : FluidPar) : 0 < P.D := by
  have hγ : 0 < P.γ - 1 := sub_pos.mpr P.one_lt_γ
  have hμ := P.μ₁_pos
  have hα := P.α_pos
  unfold FluidPar.D
  positivity

private lemma qc_H {Λ ε : ℝ} (hΛ : 1 ≤ Λ) (he : 0 < ε) :
    0 < Λ * ε ^ (-2 : ℝ) := by
  have : 0 < Λ := by linarith
  positivity

private lemma qc_times {P : FluidPar} {C T Λ ε t t₁ t' : ℝ} {F : Flow}
    (hΛ : 1 ≤ Λ) (he : 0 < ε) (he' : ε < 1 / 8)
    (hq : QuietFlow P C T Λ ε t F)
    (h₁ : t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8))
    (ht : t' ∈ Icc (t - ε⁻¹) t) :
    T ≤ t₁ ∧ t₁ < t' ∧
      Icc t₁ t' ⊆ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t := by
  have hH := qc_H hΛ he
  have hgap : ε⁻¹ < Λ * ε ^ (-2 : ℝ) / 8 := by
    rw [Real.rpow_neg he.le, Real.rpow_two]
    field_simp
    nlinarith
  refine ⟨by linarith [hq.early, h₁.1], by linarith [h₁.2, ht.1], ?_⟩
  intro s hs
  exact ⟨by linarith [h₁.1, hs.1], hs.2.trans ht.2⟩

private lemma qc_early_time {P : FluidPar} {C T Λ ε t : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (he : 0 < ε)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F) :
    ∃ s₃ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) (t - Λ * ε ^ (-2 : ℝ) / 4),
      (∫⁻ y, ENNReal.ofReal (Jst s₃ y ^ 2)) ≤
        ENNReal.ofReal (8 * C * Λ⁻¹ * ε ^ 2) := by
  let a := t - Λ * ε ^ (-2 : ℝ) / 2
  let b := t - Λ * ε ^ (-2 : ℝ) / 4
  let B := 8 * C * Λ⁻¹ * ε ^ 2
  have hΛ' : 0 < Λ := by linarith
  have hC' : 0 < C := by linarith
  have hH := qc_H hΛ he
  have hB : 0 ≤ B := by unfold B; positivity
  have hsub : Icc a b ⊆ Ici T := by
    intro s hs
    change T ≤ s
    have ha : a ≤ s := hs.1
    unfold a at ha
    linarith [hq.early]
  have htot : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2)) ≤
      ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ s in Icc a b, ∫⁻ y,
          ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2) := by
            apply lintegral_mono
            intro s
            apply lintegral_mono
            intro y
            exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ ∫⁻ s in Ici T, ∫⁻ y,
          ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2) :=
            lintegral_mono_set hsub
      _ ≤ _ := hf.J_total
  by_contra hn
  have hpoint : ∀ s ∈ Icc a b, ENNReal.ofReal B ≤
      ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2) := by
    intro s hs
    exact le_of_not_ge (fun h => hn ⟨s, hs, h⟩)
  have hi : (∫⁻ _s in Icc a b, ENNReal.ofReal B) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ htot
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hpoint s hs
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hB] at hi
  have hid : B * (b - a) = 2 * C := by
    unfold B a b
    rw [Real.rpow_neg he.le, Real.rpow_two]
    field_simp
    <;> ring
  rw [hid] at hi
  exact (not_le.mpr (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC'.le |>.mpr
    (by linarith : C < 2 * C))) hi

private lemma qc_beta_small (P : FluidPar) {C κ : ℝ}
    (hC : 1 ≤ C) (hk : 0 < κ) :
    ∃ r > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) r, ∀ (F : Flow) (s y : ℝ),
      F.absU s y ≤ C * ε → |F.betaW P s y| ≤ κ := by
  let f : ℝ × ℝ → ℝ := fun z =>
    P.sound (1 + z.1) * (1 + Real.exp (-(z.2 / P.cp))) / 2 - Real.sqrt P.γ
  have hc : ContinuousAt f (0, 0) := by
    unfold f FluidPar.sound
    fun_prop (disch := norm_num)
  have hz : f (0, 0) = 0 := by
    simp [f, FluidPar.sound]
    <;> ring
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc κ hk
  have hC' : 0 < C := by linarith
  refine ⟨δ / C, div_pos hδ hC', ?_⟩
  intro ε he F s y hu
  have hε : C * ε < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC').mp he.2
  have hp : |F.p' s y| < δ := by
    unfold Flow.absU at hu
    linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hs : |F.S s y| < δ := by
    unfold Flow.absU at hu
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have hdist : dist (F.p' s y, F.S s y) ((0, 0) : ℝ × ℝ) < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using max_lt hp hs
  have hh := hd hdist
  rw [hz, Real.dist_eq, sub_zero] at hh
  have hval : f (F.p' s y, F.S s y) = F.betaW P s y := by
    simp [f, Flow.p', Flow.betaW]
  rw [hval] at hh
  exact hh.le

private lemma qc_beta_smooth {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) {a b : ℝ} (hab : Icc a b ⊆ I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.betaW P)) (Icc a b ×ˢ univ) := by
  have hsub : Icc a b ×ˢ (univ : Set ℝ) ⊆ I ×ˢ univ :=
    prod_mono hab (Subset.refl _)
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F.p) (Icc a b ×ˢ univ) := by
    have h := (hf.tame_p.1.mono hsub).add
      (contDiffOn_const (c := (1 : ℝ)))
    apply h.congr
    intro z _
    change F.p z.1 z.2 = F.p' z.1 z.2 + 1
    simp [Flow.p']
  have hs := hf.tame_S.1.mono hsub
  have hp' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ => F.p z.1 z.2 ^ ((P.γ + 1) / (2 * P.γ)))
      (Icc a b ×ˢ univ) := by
    have hl := hp.log (fun z hz => (hf.p_pos z.1 (hab hz.1) z.2).ne')
    apply (hl.mul (contDiffOn_const
      (c := (P.γ + 1) / (2 * P.γ)))).exp.congr
    intro z hz
    exact Real.rpow_def_of_pos (hf.p_pos z.1 (hab hz.1) z.2) _
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : ℝ × ℝ =>
      Real.sqrt P.γ * (F.p z.1 z.2 ^ ((P.γ + 1) / (2 * P.γ))) *
        (1 + Real.exp (-(F.S z.1 z.2 / P.cp))) / 2 - Real.sqrt P.γ)
    (Icc a b ×ˢ univ)
  exact (((contDiffOn_const.mul hp').mul
    (contDiffOn_const.add ((hs.div_const P.cp).neg.exp))).div_const 2).sub
      contDiffOn_const

private lemma qc_slice {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I) : ContDiff ℝ (⊤ : ℕ∞) (k s) := by
  rw [← contDiffOn_univ]
  have hmap : MapsTo (fun y : ℝ => (s, y)) univ (I ×ˢ univ) :=
    fun _ _ => ⟨hs, mem_univ _⟩
  exact hk.comp (f := fun y : ℝ => (s, y))
    (contDiffOn_const.prodMk contDiffOn_id) hmap

private lemma qc_smooth_dy {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy k)) (I ×ˢ univ) := by
  have hu := ho.prod (isOpen_univ (X := ℝ))
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry k))
      (I ×ˢ univ) :=
    hk.fderiv_of_isOpen hu (by simp)
  have he : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry k) z (0, 1))
      (I ×ˢ univ) :=
    hd.clm_apply contDiffOn_const
  apply he.congr
  intro z hz
  have h := ((hk.differentiableOn (by simp) z hz).differentiableAt
    (hu.mem_nhds hz)).hasFDerivAt
  have h' : HasDerivAt (fun y : ℝ => (z.1, y)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  exact (h.comp_hasDerivAt z.2 h').deriv

private lemma qc_tame_sq {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame I k) {s : ℝ} (hs : s ∈ I) (j : ℕ) :
    Integrable (fun y => (dy^[j] k) s y ^ 2) volume := by
  obtain ⟨_, h⟩ := hk.2 0 j {s} (singleton_subset_iff.mpr hs) isCompact_singleton
  simpa using (h s (mem_singleton s)).1

private lemma qc_add_sq {f g : ℝ → ℝ}
    (hf : Integrable (fun y => f y ^ 2) volume)
    (hg : Integrable (fun y => g y ^ 2) volume)
    (hfm : Continuous f) (hgm : Continuous g) :
    Integrable (fun y => (f y + g y) ^ 2) volume := by
  refine ((hf.add hg).const_mul 2).mono'
    ((hfm.add hgm).pow 2).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖(f y + g y) ^ 2‖ ≤ 2 * (f y ^ 2 + g y ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f y + g y))]
  nlinarith [sq_nonneg (f y - g y)]

private def QCReg (I : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry k) (I ×ˢ univ) ∧
    ∀ s ∈ I, Integrable (fun y => k s y ^ 2) volume

private lemma qc_reg_abs {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : QCReg I k) : QCReg I (fun s y => |k s y|) := by
  refine ⟨hk.1.abs, ?_⟩
  intro s hs
  simpa only [sq_abs] using hk.2 s hs

private lemma qc_reg_add {I : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : QCReg I k) (hl : QCReg I l) :
    QCReg I (fun s y => k s y + l s y) := by
  refine ⟨hk.1.add hl.1, ?_⟩
  intro s hs
  have hm : ∀ y : ℝ, (s, y) ∈ I ×ˢ (univ : Set ℝ) :=
    fun y => ⟨hs, mem_univ y⟩
  have hc : Continuous (fun y : ℝ => (s, y)) :=
    continuous_const.prodMk continuous_id
  exact qc_add_sq (hk.2 s hs) (hl.2 s hs)
    (hk.1.comp_continuous hc hm) (hl.1.comp_continuous hc hm)

private lemma qc_reg_tame {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I) (hk : Tame I k) (j : ℕ) :
    QCReg I (dy^[j] k) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy^[j] k))
      (I ×ˢ univ) := by
    induction j with
    | zero => exact hk.1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact qc_smooth_dy ho ih
  exact ⟨h.continuousOn, fun _ hs => qc_tame_sq hk hs j⟩

private lemma qc_reg_U {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) (j : ℕ) : QCReg I (F.absDU j) := by
  have h := hf.isOpen
  exact qc_reg_add (qc_reg_add (qc_reg_add (qc_reg_add
    (qc_reg_abs (qc_reg_tame h hf.tame_p j))
    (qc_reg_abs (qc_reg_tame h hf.tame_u j)))
    (qc_reg_abs (qc_reg_tame h hf.tame_w₁ j)))
    (qc_reg_abs (qc_reg_tame h hf.tame_w₂ j)))
    (qc_reg_abs (qc_reg_tame h hf.tame_S j))

private lemma qc_reg_R {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) (j : ℕ) : QCReg I (F.absDR j) := by
  have h := hf.isOpen
  exact qc_reg_add (qc_reg_add (qc_reg_add
    (qc_reg_abs (qc_reg_tame h hf.tame_Ru j))
    (qc_reg_abs (qc_reg_tame h hf.tame_R₁ j)))
    (qc_reg_abs (qc_reg_tame h hf.tame_R₂ j)))
    (qc_reg_abs (qc_reg_tame h hf.tame_RS j))

private noncomputable def qc_q (F : Flow) (s y : ℝ) : ℝ :=
  F.absDU 2 s y + F.absDR 0 s y

private lemma qc_reg_q {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) : QCReg I (qc_q F) :=
  qc_reg_add (qc_reg_U hf 2) (qc_reg_R hf 0)

private lemma qc_sq_nonneg (k : ℝ → ℝ → ℝ) (s : ℝ) : 0 ≤ sq k s := by
  unfold sq
  exact integral_nonneg (fun _ => sq_nonneg _)

private lemma qc_sq_real {k : ℝ → ℝ → ℝ} {s : ℝ}
    (hi : Integrable (fun y => k s y ^ 2) volume) :
    (∫⁻ y, ENNReal.ofReal (k s y ^ 2)) = ENNReal.ofReal (sq k s) := by
  unfold sq
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => sq_nonneg _)).symm

private lemma qc_sq_q {P : FluidPar} {C T Λ ε t s : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hs : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) (hTs : T ≤ s) :
    (∫⁻ y, ENNReal.ofReal (qc_q F s y ^ 2)) ≤
      ENNReal.ofReal (2 * C * ε ^ 4) := by
  have hi : s ∈ Ioi (T - 1) := by
    change T - 1 < s
    linarith
  have h₂ := (qc_reg_U hf.solves 2).2 s hi
  have hR := (qc_reg_R hf.solves 0).2 s hi
  have hq' := (qc_reg_q hf.solves).2 s hi
  rw [qc_sq_real hq']
  apply ENNReal.ofReal_le_ofReal
  calc
    sq (qc_q F) s ≤ ∫ y, 2 * (F.absDU 2 s y ^ 2 + F.absDR 0 s y ^ 2) := by
      apply integral_mono hq' ((h₂.add hR).const_mul 2)
      intro y
      simp only [qc_q, Pi.add_apply]
      nlinarith [sq_nonneg (F.absDU 2 s y - F.absDR 0 s y)]
    _ = 2 * (sq (F.absDU 2) s + sq (F.absDR 0) s) := by
      rw [integral_const_mul, integral_add h₂ hR]
      rfl
    _ ≤ _ := by
      linarith [(hq.first s hs).2, qc_sq_nonneg (F.absDU 3) s]

private noncomputable def qc_clip (a b : ℝ) (k : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  k (max a (min s b)) y

private lemma qc_clip_eq {a b s : ℝ} (hs : s ∈ Icc a b) (k : ℝ → ℝ → ℝ) :
    qc_clip a b k s = k s := by
  funext y
  simp [qc_clip, min_eq_left hs.2, max_eq_right hs.1]

private lemma qc_clip_meas {a b : ℝ} (hab : a ≤ b) {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ univ)) :
    Measurable (Function.uncurry (qc_clip a b k)) := by
  have hc : Continuous (fun z : ℝ × ℝ => (max a (min z.1 b), z.2)) := by
    fun_prop
  have hm : ∀ z : ℝ × ℝ, (max a (min z.1 b), z.2) ∈
      Icc a b ×ˢ (univ : Set ℝ) := by
    intro z
    exact ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, mem_univ _⟩
  exact (hk.comp_continuous hc hm).measurable

private lemma qc_scalar_ibp {p k v w a b : ℝ → ℝ} {B M : ℝ}
    (hB : 0 < B) (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hpos : ∀ y, 0 < p y)
    (hdec : ∀ y, p y ≤ M * Real.exp (-|y|))
    (hk : ∀ y, HasDerivAt k (v y) y)
    (hv : ∀ y, HasDerivAt v (w y) y)
    (hvi : Integrable (fun y => v y ^ 2) volume)
    (ha : Continuous a) (hb : Continuous b)
    (hsize : ∀ y, |k y| ≤ B ∧ |v y| ≤ B ∧ |v y| ≤ |a y| ∧ |w y| ≤ |b y|) :
    (∫⁻ y, ENNReal.ofReal (p y * v y ^ 2)) ≤
      ENNReal.ofReal B * (∫⁻ y, ENNReal.ofReal
        (p y * |b y| + |deriv p y| * |a y|)) := by
  let f : ℝ → ℝ := fun y => p y * v y ^ 2
  let g : ℝ → ℝ := fun y => p y * |b y| + |deriv p y| * |a y|
  let d : ℝ → ℝ := fun y =>
    deriv p y * (k y * v y) + p y * (v y * v y + k y * w y)
  have hf0 : ∀ y, 0 ≤ f y := fun y => mul_nonneg (hpos y).le (sq_nonneg _)
  have hg0 : ∀ y, 0 ≤ g y := by
    intro y
    exact add_nonneg (mul_nonneg (hpos y).le (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hp' : Differentiable ℝ p := hp.differentiable (by simp)
  have hd : ∀ y, HasDerivAt (fun x => p x * (k x * v x)) (d y) y := by
    intro y
    exact (hp' y).hasDerivAt.mul ((hk y).mul (hv y))
  have hbound : ∀ y, |d y - f y| ≤ B * g y := by
    intro y
    obtain ⟨hkB, _, hva, hwb⟩ := hsize y
    calc
      |d y - f y| = |p y * (k y * w y) + deriv p y * (k y * v y)| := by
        unfold d f
        congr 1
        ring
      _ ≤ |p y * (k y * w y)| + |deriv p y * (k y * v y)| :=
        abs_add_le _ _
      _ ≤ p y * (B * |b y|) + |deriv p y| * (B * |a y|) := by
        simp only [abs_mul, abs_of_pos (hpos y)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hkB hwb (abs_nonneg _) hB.le) (hpos y).le)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hkB hva (abs_nonneg _) hB.le) (abs_nonneg _))
      _ = B * g y := by unfold g; ring
  change (∫⁻ y, ENNReal.ofReal (f y)) ≤
    ENNReal.ofReal B * (∫⁻ y, ENNReal.ofReal (g y))
  by_cases htop : (∫⁻ y, ENNReal.ofReal (g y)) = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hB)]
    exact le_top
  have hpc : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have hgc : Continuous g :=
    (hp.continuous.mul hb.abs).add (hpc.abs.mul ha.abs)
  have hgi : Integrable g volume := by
    refine ⟨hgc.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hg0)).mpr (lt_top_iff_ne_top.mpr htop)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr
    (fun y => (hv y).continuousAt)
  have hfi : Integrable f volume := by
    refine (hvi.const_mul |M|).mono'
      (hp.continuous.mul (hvc.pow 2)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    have hpy : p y ≤ |M| := by
      calc
        p y ≤ M * Real.exp (-|y|) := hdec y
        _ ≤ |M| * Real.exp (-|y|) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))) (abs_nonneg _)
        _ = |M| := mul_one _
    exact mul_le_mul_of_nonneg_right hpy (sq_nonneg _)
  have hkc : Continuous k := continuous_iff_continuousAt.mpr
    (fun y => (hk y).continuousAt)
  have hdm : AEStronglyMeasurable d volume := by
    have hwd : w = deriv v := funext fun y => (hv y).deriv.symm
    unfold d
    rw [hwd]
    exact ((hpc.measurable.mul (hkc.measurable.mul hvc.measurable)).add
      (hp.continuous.measurable.mul ((hvc.measurable.mul hvc.measurable).add
        (hkc.measurable.mul (measurable_deriv v))))).aestronglyMeasurable
  have hdi : Integrable d volume := by
    refine (hfi.add (hgi.const_mul B)).mono' hdm ?_
    filter_upwards with y
    change ‖d y‖ ≤ f y + B * g y
    rw [Real.norm_eq_abs]
    calc
      |d y| = |f y + (d y - f y)| := by ring_nf
      _ ≤ |f y| + |d y - f y| := abs_add_le _ _
      _ ≤ f y + B * g y := by
        rw [abs_of_nonneg (hf0 y)]
        exact add_le_add le_rfl (hbound y)
  have hlim : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => |y|) l atTop →
      Tendsto (fun y => p y * (k y * v y)) l (𝓝 0) := by
    intro l hl
    have hexp : Tendsto (fun y : ℝ => Real.exp (-|y|)) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)
    have hlim' : Tendsto (fun y : ℝ => |M| * Real.exp (-|y|) * (B * B))
        l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |M|) |>.mul hexp).mul
        (tendsto_const_nhds (x := B * B))
    refine squeeze_zero_norm (fun y => ?_) hlim'
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hpos y)]
    have hpy : p y ≤ |M| * Real.exp (-|y|) :=
      (hdec y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    exact mul_le_mul hpy
      (mul_le_mul (hsize y).1 (hsize y).2.1 (abs_nonneg _) hB.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hbot : Tendsto (fun y : ℝ => |y|) atBot atTop :=
    tendsto_atTop_mono (fun y => neg_le_abs y) tendsto_neg_atBot_atTop
  have htop' : Tendsto (fun y : ℝ => |y|) atTop atTop :=
    tendsto_atTop_mono (fun y => le_abs_self y) tendsto_id
  have hd0 : ∫ y, d y = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hd hdi
      (hlim atBot hbot) (hlim atTop htop')
  have hle : ∫ y, f y ≤ B * ∫ y, g y := by
    calc
      _ ≤ ∫ y, d y + B * g y := by
        apply integral_mono hfi (hdi.add (hgi.const_mul B))
        intro y
        change f y ≤ d y + B * g y
        linarith [(abs_le.mp (hbound y)).1]
      _ = _ := by
        rw [integral_add hdi (hgi.const_mul B), integral_const_mul, hd0, zero_add]
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0),
    ← ENNReal.ofReal_mul hB.le]
  exact ENNReal.ofReal_le_ofReal hle

private lemma qc_five {p a b c d e : ℝ → ℝ} {L : ℝ≥0∞}
    (hp : Continuous p) (hp0 : ∀ y, 0 ≤ p y)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e)
    (h₁ : (∫⁻ y, ENNReal.ofReal (p y * a y ^ 2)) ≤ L)
    (h₂ : (∫⁻ y, ENNReal.ofReal (p y * b y ^ 2)) ≤ L)
    (h₃ : (∫⁻ y, ENNReal.ofReal (p y * c y ^ 2)) ≤ L)
    (h₄ : (∫⁻ y, ENNReal.ofReal (p y * d y ^ 2)) ≤ L)
    (h₅ : (∫⁻ y, ENNReal.ofReal (p y * e y ^ 2)) ≤ L) :
    (∫⁻ y, ENNReal.ofReal
      (p y * (|a y| + |b y| + |c y| + |d y| + |e y|) ^ 2)) ≤
        25 * L := by
  let f := fun (v : ℝ → ℝ) (y : ℝ) => ENNReal.ofReal (p y * v y ^ 2)
  have hm : ∀ v : ℝ → ℝ, Continuous v → Measurable (f v) :=
    fun _ hv => (hp.mul (hv.pow 2)).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ y, (5 : ℝ≥0∞) * (f a y + (f b y + (f c y + (f d y + f e y)))) := by
      apply lintegral_mono
      intro y
      have hsq : (|a y| + |b y| + |c y| + |d y| + |e y|) ^ 2 ≤
          5 * (a y ^ 2 + (b y ^ 2 + (c y ^ 2 + (d y ^ 2 + e y ^ 2)))) := by
        have hh : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ,
            (x₁ + x₂ + x₃ + x₄ + x₅) ^ 2 ≤
              5 * (x₁ ^ 2 + (x₂ ^ 2 + (x₃ ^ 2 + (x₄ ^ 2 + x₅ ^ 2)))) := by
          intro x₁ x₂ x₃ x₄ x₅
          nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃),
            sq_nonneg (x₁ - x₄), sq_nonneg (x₁ - x₅),
            sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₂ - x₅),
            sq_nonneg (x₃ - x₄), sq_nonneg (x₃ - x₅), sq_nonneg (x₄ - x₅)]
        simpa only [sq_abs] using hh |a y| |b y| |c y| |d y| |e y|
      have hx := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hsq (hp0 y))
      have hpy := hp0 y
      unfold f
      rw [show p y * (5 * (a y ^ 2 + (b y ^ 2 + (c y ^ 2 + (d y ^ 2 + e y ^ 2))))) =
        5 * (p y * a y ^ 2 + (p y * b y ^ 2 +
          (p y * c y ^ 2 + (p y * d y ^ 2 + p y * e y ^ 2)))) by ring] at hx
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)] at hx
      simpa using hx
    _ = 5 * ((∫⁻ y, f a y) + ((∫⁻ y, f b y) + ((∫⁻ y, f c y) +
        ((∫⁻ y, f d y) + (∫⁻ y, f e y))))) := by
      rw [lintegral_const_mul' _ _ (by norm_num : (5 : ℝ≥0∞) ≠ ∞),
        lintegral_add_left (hm a ha), lintegral_add_left (hm b hb),
        lintegral_add_left (hm c hc), lintegral_add_left (hm d hd)]
    _ ≤ 5 * (L + (L + (L + (L + L)))) :=
      mul_le_mul_right (add_le_add h₁ (add_le_add h₂
        (add_le_add h₃ (add_le_add h₄ h₅)))) _
    _ = 25 * L := by ring

private lemma qc_U_nonneg (F : Flow) (j : ℕ) (s y : ℝ) :
    0 ≤ F.absDU j s y := by
  unfold Flow.absDU
  positivity

private lemma qc_R_nonneg (F : Flow) (j : ℕ) (s y : ℝ) :
    0 ≤ F.absDR j s y := by
  unfold Flow.absDR
  positivity

private lemma qc_components (F : Flow) (j : ℕ) (s y : ℝ) :
    |(dy^[j] F.p') s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.u) s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.w₁) s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.w₂) s y| ≤ F.absDU j s y ∧
    |(dy^[j] F.S) s y| ≤ F.absDU j s y := by
  unfold Flow.absDU
  have h₁ := abs_nonneg ((dy^[j] F.p') s y)
  have h₂ := abs_nonneg ((dy^[j] F.u) s y)
  have h₃ := abs_nonneg ((dy^[j] F.w₁) s y)
  have h₄ := abs_nonneg ((dy^[j] F.w₂) s y)
  have h₅ := abs_nonneg ((dy^[j] F.S) s y)
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma qc_cont_slice {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : QCReg I k) {s : ℝ} (hs : s ∈ I) : Continuous (k s) := by
  exact hk.1.comp_continuous (f := fun y : ℝ => (s, y))
    (continuous_const.prodMk continuous_id) (fun y => ⟨hs, mem_univ y⟩)

private noncomputable def qc_g (F : Flow) (ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ψ s y * |qc_q F s y| + |dy ψ s y| * |F.absDU 1 s y|

set_option maxHeartbeats 800000 in
private lemma qc_spatial {P : FluidPar} {C T Λ ε t s Ds bs a b y₀ : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (he : 0 < ε) (he' : ε < 1)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hψ : BackDensity Ds bs a b y₀ β ψ)
    (hs : s ∈ Icc a b) (hTs : T ≤ s)
    (hs' : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) :
    (∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤
      ENNReal.ofReal (26 * C * (C * ε)) *
        (∫⁻ y, ENNReal.ofReal (qc_g F ψ s y)) ∧
    (∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤
      ENNReal.ofReal (26 * C * (C * ε)) *
        (∫⁻ y, ENNReal.ofReal (qc_g F ψ s y)) := by
  have hC' : 0 < C := by linarith
  have hB : 0 < C * ε := mul_pos hC' he
  have hi : s ∈ Ioi (T - 1) := by
    change T - 1 < s
    linarith
  have ho := hf.solves.isOpen
  have hp := qc_slice hψ.smooth hs
  have hp0 := hψ.pos s hs
  obtain ⟨M, hM⟩ := hψ.decay
  have hdec : ∀ y, ψ s y ≤ M * Real.exp (-|y|) := by
    intro y
    linarith [hM s hs y, abs_nonneg (dy ψ s y), abs_nonneg ((dy^[2] ψ) s y)]
  have hU := qc_cont_slice (qc_reg_U hf.solves 1) hi
  have hqC := qc_cont_slice (qc_reg_q hf.solves) hi
  have hsize : ∀ y, F.absU s y ≤ C * ε ∧ F.absDU 1 s y ≤ C * ε := by
    intro y
    obtain ⟨hu, hv⟩ := hq.size s hs' y
    refine ⟨hu, hv.trans (mul_le_mul_of_nonneg_left ?_ hC'.le)⟩
    simpa using Real.rpow_le_rpow_of_exponent_ge he he'.le
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
  let G := ∫⁻ y, ENNReal.ofReal (qc_g F ψ s y)
  let L := ENNReal.ofReal (C * ε) * G
  have hscalar : ∀ k : ℝ → ℝ → ℝ, Tame (Ioi (T - 1)) k →
      (∀ y, |k s y| ≤ F.absU s y) →
      (∀ y, |dy k s y| ≤ F.absDU 1 s y) →
      (∀ y, |dy (dy k) s y| ≤ F.absDU 2 s y) →
      (∫⁻ y, ENNReal.ofReal (ψ s y * dy k s y ^ 2)) ≤ L := by
    intro k hk hk₀ hk₁ hk₂
    have hk' := qc_slice hk.1 hi
    have hv' := qc_slice (qc_smooth_dy ho hk.1) hi
    have hkD : ∀ y, HasDerivAt (k s) (dy k s y) y :=
      fun y => (hk'.differentiable (by simp) y).hasDerivAt
    have hvD : ∀ y, HasDerivAt (dy k s) (dy (dy k) s y) y :=
      fun y => (hv'.differentiable (by simp) y).hasDerivAt
    refine qc_scalar_ibp hB hp hp0 hdec hkD hvD
      (qc_tame_sq hk hi 1) hU hqC ?_
    intro y
    refine ⟨(hk₀ y).trans (hsize y).1, (hk₁ y).trans (hsize y).2,
      (hk₁ y).trans (le_abs_self _), ?_⟩
    exact (hk₂ y).trans ((le_add_of_nonneg_right
      (qc_R_nonneg F 0 s y)).trans (le_abs_self _))
  have h₁ := hscalar F.p' hf.solves.tame_p
    (fun y => (qc_components F 0 s y).1)
    (fun y => (qc_components F 1 s y).1)
    (fun y => (qc_components F 2 s y).1)
  have h₂ := hscalar F.u hf.solves.tame_u
    (fun y => (qc_components F 0 s y).2.1)
    (fun y => (qc_components F 1 s y).2.1)
    (fun y => (qc_components F 2 s y).2.1)
  have h₃ := hscalar F.w₁ hf.solves.tame_w₁
    (fun y => (qc_components F 0 s y).2.2.1)
    (fun y => (qc_components F 1 s y).2.2.1)
    (fun y => (qc_components F 2 s y).2.2.1)
  have h₄ := hscalar F.w₂ hf.solves.tame_w₂
    (fun y => (qc_components F 0 s y).2.2.2.1)
    (fun y => (qc_components F 1 s y).2.2.2.1)
    (fun y => (qc_components F 2 s y).2.2.2.1)
  have h₅ := hscalar F.S hf.solves.tame_S
    (fun y => (qc_components F 0 s y).2.2.2.2)
    (fun y => (qc_components F 1 s y).2.2.2.2)
    (fun y => (qc_components F 2 s y).2.2.2.2)
  have hDU : (∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤ 25 * L := by
    exact qc_five hp.continuous (fun y => (hp0 y).le)
      (qc_cont_slice (qc_reg_tame ho hf.solves.tame_p 1) hi)
      (qc_cont_slice (qc_reg_tame ho hf.solves.tame_u 1) hi)
      (qc_cont_slice (qc_reg_tame ho hf.solves.tame_w₁ 1) hi)
      (qc_cont_slice (qc_reg_tame ho hf.solves.tame_w₂ 1) hi)
      (qc_cont_slice (qc_reg_tame ho hf.solves.tame_S 1) hi)
      h₁ h₂ h₃ h₄ h₅
  have hcoef : ENNReal.ofReal (26 * C * (C * ε)) * G =
      ENNReal.ofReal C * (25 * L + L) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 26 * C),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 26)]
    unfold L
    norm_num
    <;> ring
  constructor
  · refine hDU.trans ?_
    change 25 * L ≤ ENNReal.ofReal (26 * C * (C * ε)) * G
    rw [hcoef]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      simpa using ENNReal.ofReal_le_ofReal hC
    calc
      25 * L ≤ 25 * L + L := le_add_right le_rfl
      _ = 1 * (25 * L + L) := (one_mul _).symm
      _ ≤ _ := by gcongr
  · change _ ≤ ENNReal.ofReal (26 * C * (C * ε)) * G
    rw [hcoef]
    have hgm : Measurable (fun y => ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) :=
      (hp.continuous.mul (hU.pow 2)).measurable.ennreal_ofReal
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal C *
          (ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2) +
           ENNReal.ofReal (C * ε) * ENNReal.ofReal (qc_g F ψ s y)) := by
        apply lintegral_mono
        intro y
        have hu := qc_U_nonneg F 1 s y
        have hr := qc_R_nonneg F 0 s y
        have hq0 : F.absDR 0 s y ≤ |qc_q F s y| :=
          (le_add_of_nonneg_left (qc_U_nonneg F 2 s y)).trans (le_abs_self _)
        have hg0 : 0 ≤ qc_g F ψ s y :=
          add_nonneg (mul_nonneg (hp0 y).le (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have hgr : ψ s y * F.absDR 0 s y ≤ qc_g F ψ s y :=
          (mul_le_mul_of_nonneg_left hq0 (hp0 y).le).trans
            (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        change ENNReal.ofReal (ψ s y * |F.src s y|) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2) +
              ENNReal.ofReal (C * ε) * ENNReal.ofReal (qc_g F ψ s y))
        rw [← ENNReal.ofReal_mul hB.le,
          ← ENNReal.ofReal_add (mul_nonneg (hp0 y).le (sq_nonneg (F.absDU 1 s y)))
            (mul_nonneg hB.le hg0),
          ← ENNReal.ofReal_mul hC'.le]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ψ s y * (C * (F.absDU 1 s y * F.J s y)) :=
            mul_le_mul_of_nonneg_left (hf.src_le s hTs y) (hp0 y).le
          _ = C * (ψ s y * F.absDU 1 s y ^ 2 +
              F.absDU 1 s y * (ψ s y * F.absDR 0 s y)) := by
            unfold Flow.J
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hC'.le
            exact add_le_add le_rfl (mul_le_mul (hsize y).2 hgr
              (mul_nonneg (hp0 y).le hr) hB.le)
      _ = ENNReal.ofReal C *
          ((∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) + L) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hgm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr

private lemma qc_integrate_spatial {P : FluidPar} {C T Λ ε t Ds bs a b y₀ δ : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (he : 0 < ε) (he' : ε < 1) (hδ : 0 < δ)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hψ : BackDensity Ds bs a b y₀ β ψ)
    (ha : T ≤ a) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t)
    (h₁ : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal
      (|dy ψ s y| * |F.absDU 1 s y|)) ≤ ENNReal.ofReal δ)
    (h₂ : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal
      (ψ s y * |qc_q F s y|)) ≤ ENNReal.ofReal δ) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤
      ENNReal.ofReal (26 * C * (C * ε) * (δ + δ)) ∧
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤
      ENNReal.ofReal (26 * C * (C * ε) * (δ + δ)) := by
  have hC' : 0 < C := by linarith
  have hI : Icc a b ⊆ Ioi (T - 1) := by
    intro s hs
    change T - 1 < s
    linarith [hs.1]
  have hqreg := qc_reg_q hf.solves
  have hmψ := qc_clip_meas hab hψ.smooth.continuousOn
  have hmq := qc_clip_meas hab
    (hqreg.1.mono (prod_mono hI (Subset.refl (univ : Set ℝ))))
  let f : ℝ → ℝ → ℝ≥0∞ := fun s y =>
    ENNReal.ofReal (qc_clip a b ψ s y * |qc_clip a b (qc_q F) s y|)
  let g : ℝ → ℝ → ℝ≥0∞ := fun s y =>
    ENNReal.ofReal (|dy ψ s y| * |F.absDU 1 s y|)
  have hfm : Measurable (Function.uncurry f) :=
    (hmψ.mul hmq.abs).ennreal_ofReal
  have hfint : Measurable (fun s => ∫⁻ y, f s y) :=
    hfm.lintegral_prod_right'
  have hfb : (∫⁻ s in Icc a b, ∫⁻ y, f s y) ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ h₂
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [f, qc_clip_eq hs]
    exact le_rfl
  have hg : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (qc_g F ψ s y)) ≤
      ENNReal.ofReal (δ + δ) := by
    calc
      _ ≤ ∫⁻ s in Icc a b, ((∫⁻ y, f s y) + (∫⁻ y, g s y)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hfs : Measurable (f s) :=
          hfm.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_add_left hfs]
        apply lintegral_mono
        intro y
        simp only [f, g, qc_g, qc_clip_eq hs]
        rw [ENNReal.ofReal_add
          (mul_nonneg (hψ.pos s hs y).le (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ _ := by
        rw [lintegral_add_left hfint, ENNReal.ofReal_add hδ.le hδ.le]
        exact add_le_add hfb h₁
  have hbound := mul_le_mul_right hg (ENNReal.ofReal (26 * C * (C * ε)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 26 * C * (C * ε)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hbound
  constructor
  · refine le_trans ?_ hbound
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (qc_spatial hC he he' hf hq hψ hs (ha.trans hs.1) (hsub hs)).1
  · refine le_trans ?_ hbound
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (qc_spatial hC he he' hf hq hψ hs (ha.trans hs.1) (hsub hs)).2

private def QCConclusion (F : Flow) (ψ : ℝ → ℝ → ℝ) (a b η ε : ℝ) : Prop :=
  (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤
    ENNReal.ofReal (η * ε) ∧
  (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤
    ENNReal.ofReal (η * ε)

private lemma qc_small_derivatives (P : FluidPar) {C A Ds : ℝ}
    (hC : 1 ≤ C) (hA : 1 ≤ A) (hD : 0 < Ds)
    {Λ η : ℝ} (hΛ : 1 ≤ Λ) (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) r, ∀ (T t : ℝ) (F : Flow)
      (Jst : ℝ → ℝ → ℝ), LateFlow P C T F Jst → QuietFlow P C T Λ ε t F →
      ∀ t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8),
      ∀ t' ∈ Icc (t - ε⁻¹) t, ∀ (bs y₀ : ℝ) (β ψ : ℝ → ℝ → ℝ),
      (β = F.betaW P ∨ β = fun _ _ => 0) →
      BackDensity Ds bs t₁ t' y₀ β ψ →
      (∫ s in t₁..t', ∫ y, ψ s y * β s y ^ 2) ≤ A →
      QCConclusion F ψ t₁ t' η ε := by
  have hC' : 0 < C := by linarith
  let B := max A (2 * C)
  have hAB : A ≤ B := le_max_left _ _
  have hCB : 2 * C ≤ B := le_max_right _ _
  have hB : 1 ≤ B := hA.trans hAB
  let δ := η / (52 * C * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨κ, hk, hsmall⟩ := quiet_small hD hB
  obtain ⟨r₁, hr₁, hβ⟩ := qc_beta_small P hC hk
  obtain ⟨r₂, hr₂, hqsmall⟩ := hsmall Λ hΛ δ hδ
  refine ⟨min (1 / 8) (min r₁ r₂),
    lt_min (by norm_num) (lt_min hr₁ hr₂.1), ?_⟩
  intro ε he T t F Jst hf hq t₁ h₁ t' ht bs y₀ β ψ hb hψ henergy
  have he₈ : ε < 1 / 8 := lt_of_lt_of_le he.2 (min_le_left _ _)
  have her : ε < min r₁ r₂ := lt_of_lt_of_le he.2 (min_le_right _ _)
  have he₁ : ε < r₁ := lt_of_lt_of_le her (min_le_left _ _)
  have he₂ : ε < r₂ := lt_of_lt_of_le her (min_le_right _ _)
  obtain ⟨ha, hab, hsub⟩ := qc_times hΛ he.1 he₈ hq h₁ ht
  have hI : Icc t₁ t' ⊆ Ioi (T - 1) := by
    intro s hs
    change T - 1 < s
    linarith [hs.1]
  have hbs : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β)
      (Icc t₁ t' ×ˢ univ) := by
    rcases hb with rfl | rfl
    · exact qc_beta_smooth hf.solves hI
    · exact contDiffOn_const
  have hbk : ∀ s ∈ Icc t₁ t', ∀ y, |β s y| ≤ κ := by
    intro s hs y
    rcases hb with rfl | rfl
    · exact hβ ε ⟨he.1, he₁⟩ F s y (hq.size s (hsub hs) y).1
    · simpa using hk.le
  have hclip : ∀ k : ℝ → ℝ → ℝ, QCReg (Ioi (T - 1)) k →
      Measurable (Function.uncurry (qc_clip t₁ t' k)) := by
    intro k h
    exact qc_clip_meas hab.le (h.1.mono
      (prod_mono hI (Subset.refl (univ : Set ℝ))))
  have happly := hqsmall ε ⟨he.1, he₂⟩ t t₁ h₁ t' ht bs y₀ β ψ
  have hu := happly (qc_clip t₁ t' (F.absDU 1)) hbs hbk hψ
    (henergy.trans hAB) (hclip _ (qc_reg_U hf.solves 1))
  have hv := happly (qc_clip t₁ t' (qc_q F)) hbs hbk hψ
    (henergy.trans hAB) (hclip _ (qc_reg_q hf.solves))
  have hdu : ∀ s ∈ Icc t₁ t',
      (∫⁻ y, ENNReal.ofReal (qc_clip t₁ t' (F.absDU 1) s y ^ 2)) ≤
        ENNReal.ofReal (B * ε ^ 2) := by
    intro s hs
    rw [qc_clip_eq hs, qc_sq_real ((qc_reg_U hf.solves 1).2 s (hI hs))]
    apply ENNReal.ofReal_le_ofReal
    exact (hq.first s (hsub hs)).1.trans (mul_le_mul_of_nonneg_right
      (by linarith : C ≤ B) (sq_nonneg _))
  have hdq : ∀ s ∈ Icc t₁ t',
      (∫⁻ y, ENNReal.ofReal (qc_clip t₁ t' (qc_q F) s y ^ 2)) ≤
        ENNReal.ofReal (B * ε ^ 4) := by
    intro s hs
    rw [qc_clip_eq hs]
    refine (qc_sq_q hf hq (hsub hs) (ha.trans hs.1)).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCB (by positivity))
  have hu' : (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal
      (|dy ψ s y| * |F.absDU 1 s y|)) ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ (hu.2 hdu)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [qc_clip_eq hs]
  have hv' : (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal
      (ψ s y * |qc_q F s y|)) ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ (hv.1 (Or.inl hdq)).2.1
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [qc_clip_eq hs]
  have result := qc_integrate_spatial hC he.1 (by linarith : ε < 1) hδ
    hf hq hψ ha hab.le hsub hu' hv'
  have hid : 26 * C * (C * ε) * (δ + δ) = η * ε := by
    unfold δ
    field_simp
    <;> ring
  rw [hid] at result
  exact result

private lemma qc_slice_deriv {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I) (hk : Tame I k) {s : ℝ} (hs : s ∈ I)
    (j : ℕ) (y : ℝ) :
    HasDerivAt ((dy^[j] k) s) ((dy^[j + 1] k) s y) y := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy^[j] k))
      (I ×ˢ univ) := by
    induction j with
    | zero => exact hk.1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact qc_smooth_dy ho ih
  rw [Function.iterate_succ_apply']
  exact ((qc_slice hc hs).differentiable (by simp) y).hasDerivAt

private lemma qc_initial_entropy {P : FluidPar} {C T s B : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hf : LateFlow P C T F Jst) (hs : T ≤ s)
    (hi : (∫⁻ y, ENNReal.ofReal (Jst s y ^ 2)) ≤ ENNReal.ofReal B) :
    (∫⁻ y, ENNReal.ofReal (dy (F.St P) s y ^ 2)) ≤
      ENNReal.ofReal ((1 + P.α) ^ 2 * B) := by
  have hα := P.α_pos
  have hs' : s ∈ Ioi (T - 1) := by
    change T - 1 < s
    linarith
  rw [ENNReal.ofReal_mul (sq_nonneg (1 + P.α))]
  refine le_trans ?_ (mul_le_mul_right hi (ENNReal.ofReal ((1 + P.α) ^ 2)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (dy (F.St P) s y ^ 2) ≤
    ENNReal.ofReal ((1 + P.α) ^ 2) * ENNReal.ofReal (Jst s y ^ 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg (1 + P.α)), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have hD : dy (F.St P) s y = dy F.S s y + P.α * (dy^[2] F.u) s y := by
    exact ((qc_slice_deriv hf.solves.isOpen hf.solves.tame_S hs' 0 y).add
      ((qc_slice_deriv hf.solves.isOpen hf.solves.tame_u hs' 1 y).const_mul
        P.α)).deriv
  have hJ := hf.J_le s hs y
  have hJ₁ : F.absDU 1 s y ≤ Jst s y := by
    linarith [qc_U_nonneg F 2 s y, qc_R_nonneg F 0 s y]
  have hJ₂ : F.absDU 2 s y ≤ Jst s y := by
    linarith [qc_U_nonneg F 1 s y, qc_R_nonneg F 0 s y]
  have hS : |dy F.S s y| ≤ Jst s y :=
    (qc_components F 1 s y).2.2.2.2.trans hJ₁
  have hu : |(dy^[2] F.u) s y| ≤ Jst s y :=
    (qc_components F 2 s y).2.1.trans hJ₂
  have hle : |dy (F.St P) s y| ≤ (1 + P.α) * Jst s y := by
    rw [hD]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hα, add_mul, one_mul]
    exact add_le_add hS (mul_le_mul_of_nonneg_left hu hα.le)
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) hle 2

private noncomputable def qc_residual (α : ℝ) (S u : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  dt S s y + α * dy (dt u) s y -
    α * ((dy^[2] S) s y + α * (dy^[3] u) s y)

private lemma qc_residual_eq {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    qc_residual P.α F.S F.u s y =
      P.α * ((1 - F.p s y) / F.p s y) * (dy^[2] F.p') s y -
      P.α * (dy F.p' s y / F.p s y) ^ 2 +
      dy F.RS s y + P.α * (P.μ₁ - P.α) * (dy^[3] F.u) s y +
      P.α * (dy^[2] F.Ru) s y + F.src s y := by
  have hp : ∀ x, HasDerivAt (F.p s) (dy F.p' s x) x := by
    intro x
    have h := (qc_slice_deriv hf.isOpen hf.tame_p hs 0 x).add_const (1 : ℝ)
    have he : (fun z => F.p' s z + 1) = F.p s := by
      funext z
      simp [Flow.p']
    change HasDerivAt (fun z => F.p' s z + 1) (dy F.p' s x) x at h
    rw [he] at h
    exact h
  have hp' : dy F.p s = dy F.p' s :=
    funext fun x => (hp x).deriv
  have hu : dt F.u s = fun x =>
      P.μ₁ * (dy^[2] F.u) s x + dy F.Ru s x - dy F.p' s x := by
    funext x
    have h := hf.eq_u s hs x
    have hd : dy (fun r z => P.μ₁ * dy F.u r z + F.Ru r z) s x =
        P.μ₁ * (dy^[2] F.u) s x + dy F.Ru s x :=
      (((qc_slice_deriv hf.isOpen hf.tame_u hs 1 x).const_mul P.μ₁).add
        (qc_slice_deriv hf.isOpen hf.tame_Ru hs 0 x)).deriv
    rw [hd, hp'] at h
    exact eq_sub_of_add_eq h
  have hud : dy (dt F.u) s y =
      P.μ₁ * (dy^[3] F.u) s y + (dy^[2] F.Ru) s y -
        (dy^[2] F.p') s y := by
    change deriv (dt F.u s) y = _
    rw [hu]
    exact ((((qc_slice_deriv hf.isOpen hf.tame_u hs 2 y).const_mul P.μ₁).add
      (qc_slice_deriv hf.isOpen hf.tame_Ru hs 1 y)).sub
      (qc_slice_deriv hf.isOpen hf.tame_p hs 1 y)).deriv
  have hpd := (qc_slice_deriv hf.isOpen hf.tame_p hs 1 y).div
    (hp y) (hf.p_pos s hs y).ne'
  have hS : dt F.S s y =
      P.α * ((dy^[2] F.S) s y +
        ((dy^[2] F.p') s y * F.p s y - dy F.p' s y * dy F.p' s y) /
          F.p s y ^ 2) + dy F.RS s y + F.src s y := by
    rw [hf.eq_S s hs y]
    congr 1
    change deriv (fun z => P.α * (dy F.S s z + dy F.p s z / F.p s z) +
      F.RS s z) y = _
    rw [hp']
    exact ((((qc_slice_deriv hf.isOpen hf.tame_S hs 1 y).add hpd).const_mul
      P.α).add (qc_slice_deriv hf.isOpen hf.tame_RS hs 0 y)).deriv
  have hpos := (hf.p_pos s hs y).ne'
  unfold qc_residual
  rw [hS, hud]
  field_simp
  <;> ring

private lemma qc_error_components (F : Flow) (j : ℕ) (s y : ℝ) :
    |(dy^[j] F.Ru) s y| ≤ F.absDR j s y ∧
    |(dy^[j] F.RS) s y| ≤ F.absDR j s y := by
  unfold Flow.absDR
  have h₁ := abs_nonneg ((dy^[j] F.Ru) s y)
  have h₂ := abs_nonneg ((dy^[j] F.R₁) s y)
  have h₃ := abs_nonneg ((dy^[j] F.R₂) s y)
  have h₄ := abs_nonneg ((dy^[j] F.RS) s y)
  constructor <;> linarith

private noncomputable def qc_coeff (P : FluidPar) (C : ℝ) : ℝ :=
  2 * P.α * C + 4 * P.α * C + 1 +
    P.α * |P.μ₁ - P.α| + P.α + C * C

private noncomputable def qc_load (F : Flow) (ε s y : ℝ) : ℝ :=
  ε ^ 3 * F.absDU 1 s y ^ 2 + ε ^ 2 * qc_q F s y ^ 2 +
    F.absDR 1 s y ^ 2 + 2 * (F.absDU 3 s y ^ 2 + F.absDR 2 s y ^ 2)

private lemma qc_sum_sq (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤
      4 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (d ^ 2 + e ^ 2)) := by
  have h : ∀ x y z w : ℝ, (x + y + z + w) ^ 2 ≤
      4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
    intro x y z w
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w),
      sq_nonneg (y - z), sq_nonneg (y - w), sq_nonneg (z - w)]
  nlinarith [h a b c (d + e), sq_nonneg (d - e)]

set_option maxHeartbeats 1000000 in
private lemma qc_residual_point {P : FluidPar} {C T Λ ε t s : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (he : 0 < ε) (he₁ : ε < 1) (hCe : C * ε ≤ 1 / 2)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hs : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) (hTs : T ≤ s)
    (y : ℝ) :
    qc_residual P.α F.S F.u s y ^ 2 ≤
      4 * qc_coeff P C ^ 2 * qc_load F ε s y := by
  have hα := P.α_pos
  have hC' : 0 < C := by linarith
  have hi : s ∈ Ioi (T - 1) := by
    change T - 1 < s
    linarith
  let w := ε ^ (3 / 2 : ℝ)
  let X := w * F.absDU 1 s y + ε * qc_q F s y + F.absDR 1 s y +
    F.absDU 3 s y + F.absDR 2 s y
  have hw : 0 < w := by unfold w; positivity
  have hwe : w ≤ ε := by
    simpa [w] using Real.rpow_le_rpow_of_exponent_ge he he₁.le
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hu := qc_U_nonneg F 1 s y
  have hu₂ := qc_U_nonneg F 2 s y
  have hu₃ := qc_U_nonneg F 3 s y
  have hr := qc_R_nonneg F 0 s y
  have hr₁ := qc_R_nonneg F 1 s y
  have hr₂ := qc_R_nonneg F 2 s y
  have hq₀ : 0 ≤ qc_q F s y := add_nonneg hu₂ hr
  have hwu := mul_nonneg hw.le hu
  have heq := mul_nonneg he.le hq₀
  have hx₁ : w * F.absDU 1 s y ≤ X := by unfold X; linarith
  have hx₂ : ε * qc_q F s y ≤ X := by unfold X; linarith
  have hx₃ : F.absDR 1 s y ≤ X := by unfold X; linarith
  have hx₄ : F.absDU 3 s y ≤ X := by unfold X; linarith
  have hx₅ : F.absDR 2 s y ≤ X := by unfold X; linarith
  have hx₀ : 0 ≤ X := hwu.trans hx₁
  have hsize := hq.size s hs y
  have hp' : |F.p s y - 1| ≤ C * ε :=
    (qc_components F 0 s y).1.trans hsize.1
  have hp : 1 / 2 ≤ F.p s y := by linarith [(abs_le.mp hp').1]
  have hp₀ : 0 < F.p s y := by linarith
  have hfrac : |(1 - F.p s y) / F.p s y| ≤ 2 * (C * ε) := by
    rw [abs_div, abs_sub_comm, abs_of_pos hp₀, div_le_iff₀ hp₀]
    have hm := mul_nonneg (mul_nonneg hC'.le he.le) (sub_nonneg.mpr hp)
    exact hp'.trans (by nlinarith only [hm])
  have hdp : |dy F.p' s y / F.p s y| ≤ 2 * F.absDU 1 s y := by
    rw [abs_div, abs_of_pos hp₀, div_le_iff₀ hp₀]
    have hd : |dy F.p' s y| ≤ F.absDU 1 s y := (qc_components F 1 s y).1
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hp)]
  have hdpsq : (dy F.p' s y / F.p s y) ^ 2 ≤ 4 * C * X := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hdp 2
    rw [sq_abs] at hh
    have hu' : F.absDU 1 s y ≤ C * w := hsize.2
    calc
      _ ≤ (2 * F.absDU 1 s y) ^ 2 := hh
      _ = 4 * (F.absDU 1 s y * F.absDU 1 s y) := by ring
      _ ≤ 4 * (C * w * F.absDU 1 s y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' hu)
          (by norm_num)
      _ = 4 * C * (w * F.absDU 1 s y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx₁ (by positivity)
  have hterm₁ :
      |P.α * ((1 - F.p s y) / F.p s y) * (dy^[2] F.p') s y| ≤
        2 * P.α * C * X := by
    have hd : |(dy^[2] F.p') s y| ≤ qc_q F s y :=
      (qc_components F 2 s y).1.trans (le_add_of_nonneg_right hr)
    rw [abs_mul, abs_mul, abs_of_pos hα]
    calc
      _ ≤ P.α * (2 * (C * ε)) * qc_q F s y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac hα.le) hd
          (abs_nonneg _) (by positivity)
      _ = 2 * P.α * C * (ε * qc_q F s y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx₂ (by positivity)
  have hterm₂ :
      |P.α * (dy F.p' s y / F.p s y) ^ 2| ≤ 4 * P.α * C * X := by
    rw [abs_mul, abs_of_pos hα,
      abs_of_nonneg (sq_nonneg (dy F.p' s y / F.p s y))]
    calc
      _ ≤ P.α * (4 * C * X) := mul_le_mul_of_nonneg_left hdpsq hα.le
      _ = _ := by ring
  have hterm₃ : |dy F.RS s y| ≤ X :=
    (qc_error_components F 1 s y).2.trans hx₃
  have hterm₄ :
      |P.α * (P.μ₁ - P.α) * (dy^[3] F.u) s y| ≤
        P.α * |P.μ₁ - P.α| * X := by
    rw [abs_mul, abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left ((qc_components F 3 s y).2.1.trans hx₄)
      (by positivity)
  have hterm₅ : |P.α * (dy^[2] F.Ru) s y| ≤ P.α * X := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left
      ((qc_error_components F 2 s y).1.trans hx₅) hα.le
  have hterm₆ : |F.src s y| ≤ C * C * X := by
    have hwJ : w * F.J s y ≤ X := by
      have hh : w * F.absDR 0 s y ≤ ε * qc_q F s y :=
        mul_le_mul hwe (le_add_of_nonneg_left hu₂) hr he.le
      unfold Flow.J X
      rw [mul_add]
      linarith
    calc
      _ ≤ C * (F.absDU 1 s y * F.J s y) := hf.src_le s hTs y
      _ ≤ C * (C * w * F.J s y) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsize.2 (add_nonneg hu hr)) hC'.le
      _ = C * C * (w * F.J s y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwJ (by positivity)
  have habs : |qc_residual P.α F.S F.u s y| ≤ qc_coeff P C * X := by
    have htri : ∀ a b c d e f : ℝ,
        |a - b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
      intro a b c d e f
      have h : |a - b| ≤ |a| + |b| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
      linarith [abs_add_le (a - b) c, abs_add_le (a - b + c) d,
        abs_add_le (a - b + c + d) e, abs_add_le (a - b + c + d + e) f]
    rw [qc_residual_eq hf.solves hi]
    refine (htri _ _ _ _ _ _).trans ?_
    unfold qc_coeff
    linarith only [hterm₁, hterm₂, hterm₃, hterm₄, hterm₅, hterm₆]
  have hw₂ : w ^ 2 = ε ^ 3 := by
    unfold w
    rw [pow_two, ← Real.rpow_add he,
      show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hX : X ^ 2 ≤ 4 * qc_load F ε s y := by
    have hh := qc_sum_sq (w * F.absDU 1 s y) (ε * qc_q F s y)
      (F.absDR 1 s y) (F.absDU 3 s y) (F.absDR 2 s y)
    rw [mul_pow, mul_pow, hw₂] at hh
    exact hh
  calc
    _ = |qc_residual P.α F.S F.u s y| ^ 2 := (sq_abs _).symm
    _ ≤ (qc_coeff P C * X) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = qc_coeff P C ^ 2 * X ^ 2 := mul_pow _ _ _
    _ ≤ qc_coeff P C ^ 2 * (4 * qc_load F ε s y) :=
      mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    _ = _ := by ring

private lemma qc_load_slice {P : FluidPar} {C T Λ ε t s : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (he : 0 < ε) (he₁ : ε < 1)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hs : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) (hTs : T ≤ s) :
    (∫⁻ y, ENNReal.ofReal (qc_load F ε s y)) ≤
      ENNReal.ofReal (3 * C * ε ^ 5 + sq (F.absDR 1) s +
        2 * (sq (F.absDU 3) s + sq (F.absDR 2) s)) := by
  have hi : s ∈ Ioi (T - 1) := by
    change T - 1 < s
    linarith
  have hu := (qc_reg_U hf.solves 1).2 s hi
  have hv := (qc_reg_q hf.solves).2 s hi
  have hr := (qc_reg_R hf.solves 1).2 s hi
  have hu₃ := (qc_reg_U hf.solves 3).2 s hi
  have hr₂ := (qc_reg_R hf.solves 2).2 s hi
  have hload : Integrable (qc_load F ε s) volume :=
    (((hu.const_mul (ε ^ 3)).add (hv.const_mul (ε ^ 2))).add hr).add
      ((hu₃.add hr₂).const_mul 2)
  have hnn : 0 ≤ᵐ[volume] qc_load F ε s := by
    filter_upwards with y
    change 0 ≤ qc_load F ε s y
    unfold qc_load
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hload hnn]
  apply ENNReal.ofReal_le_ofReal
  have hvb : sq (qc_q F) s ≤ 2 * C * ε ^ 4 := by
    have hh := qc_sq_q hf hq hs hTs
    rw [qc_sq_real hv] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have : 0 < C := by linarith
      positivity)).mp hh
  have hub := (hq.first s hs).1
  have hmain : ε ^ 3 * sq (F.absDU 1) s + ε ^ 2 * sq (qc_q F) s ≤
      3 * C * ε ^ 5 := by
    calc
      _ ≤ ε ^ 3 * (C * ε ^ 2) + ε ^ 2 * (2 * C * ε ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hub (by positivity))
          (mul_le_mul_of_nonneg_left hvb (sq_nonneg _))
      _ = C * ε ^ 5 + 2 * C * ε ^ 6 := by ring
      _ ≤ 3 * C * ε ^ 5 := by
        have hC' : 0 < C := by linarith
        have hh : ε ^ 6 ≤ ε ^ 5 := by
          rw [show (6 : ℕ) = 5 + 1 by norm_num, pow_succ]
          exact mul_le_of_le_one_right (by positivity) he₁.le
        nlinarith [mul_le_mul_of_nonneg_left hh hC'.le]
  have hi₁ : Integrable (fun y =>
      ε ^ 3 * F.absDU 1 s y ^ 2 + ε ^ 2 * qc_q F s y ^ 2) volume :=
    (hu.const_mul (ε ^ 3)).add (hv.const_mul (ε ^ 2))
  have hi₂ : Integrable (fun y =>
      ε ^ 3 * F.absDU 1 s y ^ 2 + ε ^ 2 * qc_q F s y ^ 2 +
        F.absDR 1 s y ^ 2) volume := hi₁.add hr
  have hi₃ : Integrable (fun y =>
      2 * (F.absDU 3 s y ^ 2 + F.absDR 2 s y ^ 2)) volume :=
    (hu₃.add hr₂).const_mul 2
  unfold qc_load
  rw [integral_add hi₂ hi₃, integral_add hi₁ hr,
    integral_add (hu.const_mul (ε ^ 3)) (hv.const_mul (ε ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add hu₃ hr₂]
  exact add_le_add (add_le_add hmain le_rfl) le_rfl

private lemma qc_residual_slice {P : FluidPar} {C T Λ ε t s : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (he : 0 < ε) (he₁ : ε < 1) (hCe : C * ε ≤ 1 / 2)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hs : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t) (hTs : T ≤ s) :
    (∫⁻ y, ENNReal.ofReal (qc_residual P.α F.S F.u s y ^ 2)) ≤
      ENNReal.ofReal (4 * qc_coeff P C ^ 2 *
        (3 * C * ε ^ 5 + sq (F.absDR 1) s +
          2 * (sq (F.absDU 3) s + sq (F.absDR 2) s))) := by
  have hk : 0 ≤ 4 * qc_coeff P C ^ 2 := by positivity
  rw [ENNReal.ofReal_mul hk]
  refine le_trans ?_ (mul_le_mul_right
    (qc_load_slice hC he he₁ hf hq hs hTs) (ENNReal.ofReal (4 * qc_coeff P C ^ 2)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (qc_residual P.α F.S F.u s y ^ 2) ≤
    ENNReal.ofReal (4 * qc_coeff P C ^ 2) * ENNReal.ofReal (qc_load F ε s y)
  rw [← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal
    (qc_residual_point hC he he₁ hCe hf hq hs hTs y)

private def QCL2 (K : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ s ∈ K, Continuous (k s) ∧
    Integrable (fun y => k s y ^ 2) volume ∧ sq k s ≤ B

private lemma qc_l2_tame {I K : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I) (hk : Tame I k) (hK : K ⊆ I) (hc : IsCompact K)
    (j : ℕ) : QCL2 K (dy^[j] k) := by
  obtain ⟨B, hB⟩ := hk.2 0 j K hK hc
  refine ⟨B, ?_⟩
  intro s hs
  refine ⟨qc_cont_slice (qc_reg_tame ho hk j) (hK hs), ?_⟩
  simpa using hB s hs

private lemma qc_l2_abs {K : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : QCL2 K k) : QCL2 K (fun s y => |k s y|) := by
  obtain ⟨B, hB⟩ := hk
  refine ⟨B, ?_⟩
  intro s hs
  obtain ⟨hc, hi, hb⟩ := hB s hs
  refine ⟨hc.abs, ?_, ?_⟩
  · simpa only [sq_abs] using hi
  · simpa only [sq, sq_abs] using hb

private lemma qc_l2_add {K : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : QCL2 K k) (hl : QCL2 K l) :
    QCL2 K (fun s y => k s y + l s y) := by
  obtain ⟨A, hA⟩ := hk
  obtain ⟨B, hB⟩ := hl
  refine ⟨2 * (A + B), ?_⟩
  intro s hs
  obtain ⟨hkc, hki, hkb⟩ := hA s hs
  obtain ⟨hlc, hli, hlb⟩ := hB s hs
  have hi := qc_add_sq hki hli hkc hlc
  refine ⟨hkc.add hlc, hi, ?_⟩
  calc
    _ ≤ ∫ y, 2 * (k s y ^ 2 + l s y ^ 2) := by
      apply integral_mono hi ((hki.add hli).const_mul 2)
      intro y
      change (k s y + l s y) ^ 2 ≤ 2 * (k s y ^ 2 + l s y ^ 2)
      nlinarith [sq_nonneg (k s y - l s y)]
    _ = 2 * (sq k s + sq l s) := by
      rw [integral_const_mul, integral_add hki hli]
      rfl
    _ ≤ _ := by linarith

private lemma qc_l2_mul {K : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hk : QCL2 K k) (c : ℝ) : QCL2 K (fun s y => c * k s y) := by
  obtain ⟨B, hB⟩ := hk
  refine ⟨c ^ 2 * B, ?_⟩
  intro s hs
  obtain ⟨hc, hi, hb⟩ := hB s hs
  refine ⟨continuous_const.mul hc, ?_, ?_⟩
  · simpa only [mul_pow] using hi.const_mul (c ^ 2)
  · unfold sq
    simp only [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

private lemma qc_l2_congr {K : Set ℝ} {k l : ℝ → ℝ → ℝ}
    (hk : QCL2 K k) (heq : ∀ s ∈ K, l s = k s) : QCL2 K l := by
  obtain ⟨B, hB⟩ := hk
  refine ⟨B, ?_⟩
  intro s hs
  unfold sq
  rw [heq s hs]
  exact hB s hs

private lemma qc_l2_U {P : FluidPar} {F : Flow} {I K : Set ℝ}
    (hf : F.Solves P I) (hK : K ⊆ I) (hc : IsCompact K) (j : ℕ) :
    QCL2 K (F.absDU j) := by
  have h := hf.isOpen
  exact qc_l2_add (qc_l2_add (qc_l2_add (qc_l2_add
    (qc_l2_abs (qc_l2_tame h hf.tame_p hK hc j))
    (qc_l2_abs (qc_l2_tame h hf.tame_u hK hc j)))
    (qc_l2_abs (qc_l2_tame h hf.tame_w₁ hK hc j)))
    (qc_l2_abs (qc_l2_tame h hf.tame_w₂ hK hc j)))
    (qc_l2_abs (qc_l2_tame h hf.tame_S hK hc j))

private lemma qc_l2_R {P : FluidPar} {F : Flow} {I K : Set ℝ}
    (hf : F.Solves P I) (hK : K ⊆ I) (hc : IsCompact K) (j : ℕ) :
    QCL2 K (F.absDR j) := by
  have h := hf.isOpen
  exact qc_l2_add (qc_l2_add (qc_l2_add
    (qc_l2_abs (qc_l2_tame h hf.tame_Ru hK hc j))
    (qc_l2_abs (qc_l2_tame h hf.tame_R₁ hK hc j)))
    (qc_l2_abs (qc_l2_tame h hf.tame_R₂ hK hc j)))
    (qc_l2_abs (qc_l2_tame h hf.tame_RS hK hc j))

private lemma qc_sq_integrable {a b : ℝ} {k : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hk : QCL2 (Icc a b) k)
    (hc : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ univ)) :
    Integrable (sq k) (volume.restrict (Icc a b)) := by
  obtain ⟨B, hB⟩ := hk
  have hm := qc_clip_meas hab hc
  have hm' : Measurable (fun s => ∫⁻ y,
      ENNReal.ofReal (qc_clip a b k s y ^ 2)) := by
    have hh : Measurable (Function.uncurry (fun s y =>
        ENNReal.ofReal (qc_clip a b k s y ^ 2))) :=
      (hm.pow_const 2).ennreal_ofReal
    exact hh.lintegral_prod_right'
  have hmeas : AEStronglyMeasurable (sq k) (volume.restrict (Icc a b)) := by
    refine hm'.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change (∫⁻ y, ENNReal.ofReal (qc_clip a b k s y ^ 2)).toReal = sq k s
    rw [qc_clip_eq hs, qc_sq_real (hB s hs).2.1,
      ENNReal.toReal_ofReal (qc_sq_nonneg k s)]
  have hi : Integrable (fun _ : ℝ => B) (volume.restrict (Icc a b)) :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  refine hi.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (qc_sq_nonneg k s)]
  exact (hB s hs).2.2

private lemma qc_load_time {P : FluidPar} {C T Λ ε t : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (he : 0 < ε) (he₁ : ε < 1)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F) :
    (∫⁻ s in Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t, ENNReal.ofReal
      (3 * C * ε ^ 5 + sq (F.absDR 1) s +
        2 * (sq (F.absDU 3) s + sq (F.absDR 2) s))) ≤
          ENNReal.ofReal (6 * C * (1 + Λ) * ε ^ 3) := by
  let a := t - Λ * ε ^ (-2 : ℝ) / 2
  have hH := qc_H hΛ he
  have hC' : 0 < C := by linarith
  have hΛ' : 0 < Λ := by linarith
  have hat : a ≤ t := by unfold a; linarith
  have hK : Icc a t ⊆ Ioi (T - 1) := by
    intro s hs
    have has : a ≤ s := hs.1
    unfold a at has
    change T - 1 < s
    linarith [hq.early]
  have hsub := prod_mono hK (Subset.refl (univ : Set ℝ))
  have hu := qc_sq_integrable hat (qc_l2_U hf.solves hK isCompact_Icc 3)
    ((qc_reg_U hf.solves 3).1.mono hsub)
  have hr := qc_sq_integrable hat (qc_l2_R hf.solves hK isCompact_Icc 1)
    ((qc_reg_R hf.solves 1).1.mono hsub)
  have hr' := qc_sq_integrable hat (qc_l2_R hf.solves hK isCompact_Icc 2)
    ((qc_reg_R hf.solves 2).1.mono hsub)
  let G := fun s => sq (F.absDU 3) s + sq (F.absDR 2) s
  let H := fun s => 3 * C * ε ^ 5 + sq (F.absDR 1) s + 2 * G s
  have hGi : Integrable G (volume.restrict (Icc a t)) := hu.add hr'
  have hci : Integrable (fun _ : ℝ => 3 * C * ε ^ 5)
      (volume.restrict (Icc a t)) :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hri : Integrable (fun s => 3 * C * ε ^ 5 + sq (F.absDR 1) s)
      (volume.restrict (Icc a t)) := hci.add hr
  have hHi : Integrable H (volume.restrict (Icc a t)) :=
    hri.add (hGi.const_mul 2)
  have hH0 : 0 ≤ᵐ[volume.restrict (Icc a t)] H := by
    filter_upwards with s
    change 0 ≤ H s
    unfold H G
    have h₁ := qc_sq_nonneg (F.absDR 1) s
    have h₂ := qc_sq_nonneg (F.absDU 3) s
    have h₃ := qc_sq_nonneg (F.absDR 2) s
    positivity
  have hG : (∫ s in Icc a t, G s) ≤ C * ε ^ 4 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat]
    exact hq.second
  have hR : (∫ s in Icc a t, sq (F.absDR 1) s) ≤
      C * Λ ^ (1 / 2 : ℝ) * ε ^ 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat]
    exact hq.third
  have hc : (∫ _s in Icc a t, 3 * C * ε ^ 5) =
      3 / 2 * C * Λ * ε ^ 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold a
    rw [Real.rpow_neg he.le, Real.rpow_two]
    field_simp
    <;> ring
  have hΛ₂ : Λ ^ (1 / 2 : ℝ) ≤ Λ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hΛ
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hR' : (∫ s in Icc a t, sq (F.absDR 1) s) ≤ C * Λ * ε ^ 3 := by
    exact hR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΛ₂ hC'.le) (by positivity))
  have hG' : (∫ s in Icc a t, G s) ≤ C * ε ^ 3 := by
    refine hG.trans (mul_le_mul_of_nonneg_left ?_ hC'.le)
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ]
    exact mul_le_of_le_one_right (by positivity) he₁.le
  change (∫⁻ s in Icc a t, ENNReal.ofReal (H s)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hHi hH0]
  apply ENNReal.ofReal_le_ofReal
  have hG₂ : (∫ s in Icc a t, 2 * G s) = 2 * ∫ s in Icc a t, G s :=
    integral_const_mul _ _
  unfold H
  rw [integral_add hri (hGi.const_mul 2), integral_add hci hr, hc, hG₂]
  have hp : 0 ≤ C * Λ * ε ^ 3 := by positivity
  have hp' : 0 ≤ C * ε ^ 3 := by positivity
  linarith only [hR', hG', hp, hp']

private lemma qc_residual_total {P : FluidPar} {C T Λ ε t d b : ℝ}
    {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (he : 0 < ε) (he₁ : ε < 1)
    (hCe : C * ε ≤ 1 / 2)
    (hf : LateFlow P C T F Jst) (hq : QuietFlow P C T Λ ε t F)
    (hd : t - Λ * ε ^ (-2 : ℝ) / 2 ≤ d) (hb : b ≤ t) :
    (∫⁻ s in Icc d b, ∫⁻ y,
      ENNReal.ofReal (qc_residual P.α F.S F.u s y ^ 2)) ≤
        ENNReal.ofReal ((24 * qc_coeff P C ^ 2 * C) * ((1 + Λ) * ε ^ 3)) := by
  let a := t - Λ * ε ^ (-2 : ℝ) / 2
  have hsub : Icc d b ⊆ Icc a t :=
    fun _ hs => ⟨hd.trans hs.1, hs.2.trans hb⟩
  have hH := qc_H hΛ he
  have hK : 0 ≤ 4 * qc_coeff P C ^ 2 := by positivity
  have htime := qc_load_time hC hΛ he he₁ hf hq
  have hbound := mul_le_mul_right htime (ENNReal.ofReal (4 * qc_coeff P C ^ 2))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hK] at hbound
  rw [show 24 * qc_coeff P C ^ 2 * C * ((1 + Λ) * ε ^ 3) =
    4 * qc_coeff P C ^ 2 * (6 * C * (1 + Λ) * ε ^ 3) by ring]
  refine le_trans (lintegral_mono_set hsub) (le_trans ?_ hbound)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have has : a ≤ s := hs.1
  unfold a at has
  have hTs : T ≤ s := by linarith [hq.early]
  have h := qc_residual_slice hC he he₁ hCe hf hq hs hTs
  rw [ENNReal.ofReal_mul hK] at h
  exact h

private lemma qc_eval_deriv {f : ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    {f' : ℝ × ℝ →L[ℝ] ℝ} {s : ℝ} (h : HasDerivAt f f' s)
    (e : ℝ × ℝ) : HasDerivAt (fun r => f r e) (f' e) s := by
  simpa only [map_zero, add_zero, zero_add] using
    h.clm_apply (hasDerivAt_const s e)

set_option maxHeartbeats 1600000 in
private lemma qc_mixed {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    dt (dy k) s y = dy (dt k) s y := by
  let f := Function.uncurry k
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hu := ho.prod (isOpen_univ (X := ℝ))
  have hs' : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) f (s, y) :=
    hk.contDiffAt (hu.mem_nhds hs')
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) (I ×ˢ univ) :=
    hk.fderiv_of_isOpen hu (by simp)
  have hd := ((hdf.differentiableOn (by simp) (s, y) hs').differentiableAt
    (hu.mem_nhds hs')).hasFDerivAt
  have ht : HasDerivAt (fun r : ℝ => (r, y)) e₁ s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hx : HasDerivAt (fun x : ℝ => (s, x)) e₂ y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have hdy : ∀ r ∈ I, dy k r y = fderiv ℝ f (r, y) e₂ := by
    intro r hr
    have hm : (r, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hr, mem_univ _⟩
    have h := ((hk.differentiableOn (by simp) (r, y) hm).differentiableAt
      (hu.mem_nhds hm)).hasFDerivAt
    have h' : HasDerivAt (fun x : ℝ => (r, x)) e₂ y :=
      (hasDerivAt_const y r).prodMk (hasDerivAt_id' y)
    exact (h.comp_hasDerivAt y h').deriv
  have hdt : ∀ x, dt k s x = fderiv ℝ f (s, x) e₁ := by
    intro x
    have hm : (s, x) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
    have h := ((hk.differentiableOn (by simp) (s, x) hm).differentiableAt
      (hu.mem_nhds hm)).hasFDerivAt
    have h' : HasDerivAt (fun r : ℝ => (r, x)) e₁ s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    exact (h.comp_hasDerivAt s h').deriv
  have h₁ : HasDerivAt (fun r => fderiv ℝ f (r, y) e₂)
      (fderiv ℝ (fderiv ℝ f) (s, y) e₁ e₂) s :=
    qc_eval_deriv (hd.comp_hasDerivAt s ht) e₂
  have h₂ : HasDerivAt (fun x => fderiv ℝ f (s, x) e₁)
      (fderiv ℝ (fderiv ℝ f) (s, y) e₂ e₁) y :=
    qc_eval_deriv (hd.comp_hasDerivAt y hx) e₁
  have h₁' : HasDerivAt (fun r => dy k r y)
      (fderiv ℝ (fderiv ℝ f) (s, y) e₁ e₂) s := by
    apply h₁.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hs] with r hr
    exact hdy r hr
  have h₂' : HasDerivAt (dt k s)
      (fderiv ℝ (fderiv ℝ f) (s, y) e₂ e₁) y := by
    apply h₂.congr_of_eventuallyEq
    exact Eventually.of_forall hdt
  exact h₁'.deriv.trans ((hc.isSymmSndFDerivAt (by simp) e₁ e₂).trans
    h₂'.deriv.symm)

private lemma qc_st_smooth {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.St P)) (I ×ˢ univ) :=
  hf.tame_S.1.add (contDiffOn_const.mul (qc_smooth_dy hf.isOpen hf.tame_u.1))

private lemma qc_st_first {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) {s : ℝ} (hs : s ∈ I) :
    dy (F.St P) s = fun y => dy F.S s y + P.α * (dy^[2] F.u) s y := by
  funext y
  exact ((qc_slice_deriv hf.isOpen hf.tame_S hs 0 y).add
    ((qc_slice_deriv hf.isOpen hf.tame_u hs 1 y).const_mul P.α)).deriv

private lemma qc_st_second {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) {s : ℝ} (hs : s ∈ I) :
    dy (dy (F.St P)) s =
      fun y => (dy^[2] F.S) s y + P.α * (dy^[3] F.u) s y := by
  funext y
  change deriv (dy (F.St P) s) y = _
  rw [qc_st_first hf hs]
  exact ((qc_slice_deriv hf.isOpen hf.tame_S hs 1 y).add
    ((qc_slice_deriv hf.isOpen hf.tame_u hs 2 y).const_mul P.α)).deriv

private lemma qc_st_residual {P : FluidPar} {F : Flow} {I : Set ℝ}
    (hf : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    dt (F.St P) s y - P.α * dy (dy (F.St P)) s y =
      qc_residual P.α F.S F.u s y := by
  have hu := hf.isOpen.prod (isOpen_univ (X := ℝ))
  have hm : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have htime : ∀ k : ℝ → ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ) →
      HasDerivAt (fun r => k r y) (dt k s y) s := by
    intro k hk
    have h := ((hk.differentiableOn (by simp) (s, y) hm).differentiableAt
      (hu.mem_nhds hm)).hasFDerivAt
    have h' : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
    exact (h.comp_hasDerivAt s h').differentiableAt.hasDerivAt
  have ht : dt (F.St P) s y = dt F.S s y + P.α * dt (dy F.u) s y :=
    ((htime F.S hf.tame_S.1).add
      ((htime (dy F.u) (qc_smooth_dy hf.isOpen hf.tame_u.1)).const_mul P.α)).deriv
  rw [ht, qc_mixed hf.isOpen hf.tame_u.1 hs, qc_st_second hf hs]
  rfl

private lemma qc_st_l2 {P : FluidPar} {F : Flow} {I K : Set ℝ}
    (hf : F.Solves P I) (hK : K ⊆ I) (hc : IsCompact K) :
    QCL2 K (dy (F.St P)) ∧ QCL2 K (dy (dy (F.St P))) := by
  have hS := qc_l2_tame hf.isOpen hf.tame_S hK hc
  have hu := qc_l2_tame hf.isOpen hf.tame_u hK hc
  constructor
  · exact qc_l2_congr (qc_l2_add (hS 1) (qc_l2_mul (hu 2) P.α))
      (fun s hs => qc_st_first hf (hK hs))
  · exact qc_l2_congr (qc_l2_add (hS 2) (qc_l2_mul (hu 3) P.α))
      (fun s hs => qc_st_second hf (hK hs))

private lemma qc_time_data {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ)) :
    ContinuousOn (Function.uncurry (dt k)) (I ×ˢ univ) ∧
      ∀ s ∈ I, ∀ y, HasDerivAt (fun r => k r y) (dt k s y) s := by
  have hu := ho.prod (isOpen_univ (X := ℝ))
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry k))
      (I ×ˢ univ) :=
    hk.fderiv_of_isOpen hu (by simp)
  have hder : ∀ s ∈ I, ∀ y, HasDerivAt (fun r => k r y)
      (fderiv ℝ (Function.uncurry k) (s, y) (1, 0)) s := by
    intro s hs y
    have hm : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
    have h := ((hk.differentiableOn (by simp) (s, y) hm).differentiableAt
      (hu.mem_nhds hm)).hasFDerivAt
    have h' : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
    exact h.comp_hasDerivAt s h'
  constructor
  · have he : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry k) z (1, 0))
        (I ×ˢ univ) := hd.clm_apply contDiffOn_const
    apply he.continuousOn.congr
    intro z hz
    exact (hder z.1 hz.1 z.2).deriv
  · intro s hs y
    exact (hder s hs y).differentiableAt.hasDerivAt

private lemma qc_space_cont {I : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I) : Continuous (f s) :=
  hf.comp_continuous (f := fun y : ℝ => (s, y))
    (continuous_const.prodMk continuous_id) (fun y => ⟨hs, mem_univ y⟩)

private lemma qc_param_deriv {a b s : ℝ} {f g : ℝ → ℝ → ℝ}
    (hs : s ∈ Ioo a b)
    (hf : ContinuousOn (Function.uncurry f) (Ioo a b ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ioo a b ×ˢ univ))
    (hd : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun u => f u y) (g r y) r)
    (l x : ℝ) :
    HasDerivAt (fun r => ∫ y in l..x, f r y) (∫ y in l..x, g s y) s := by
  let u := (a + s) / 2
  let v := (s + b) / 2
  have hus : u < s := by unfold u; linarith [hs.1]
  have hsv : s < v := by unfold v; linarith [hs.2]
  have huv : Icc u v ⊆ Ioo a b := by
    intro r hr
    have h₁ : a < u := by unfold u; linarith [hs.1]
    have h₂ : v < b := by unfold v; linarith [hs.2]
    exact ⟨h₁.trans_le hr.1, hr.2.trans_lt h₂⟩
  have hn : Icc u v ∈ 𝓝 s := Icc_mem_nhds hus hsv
  have hsub : Icc u v ×ˢ Icc (min l x) (max l x) ⊆
      Ioo a b ×ˢ (univ : Set ℝ) :=
    prod_mono huv (subset_univ _)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono hsub)
  have hfm : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (f r)
      (volume.restrict (Set.uIoc l x)) := by
    filter_upwards [hn] with r hr
    exact (qc_space_cont hf (huv hr)).aestronglyMeasurable
  have hb : ∀ᵐ y ∂volume, y ∈ Set.uIoc l x →
      ∀ r ∈ Icc u v, ‖g r y‖ ≤ (fun _ : ℝ => B) y := by
    filter_upwards with y
    intro hy r hr
    have hy' : y ∈ Ioc (min l x) (max l x) := hy
    exact hB (r, y) ⟨hr, hy'.1.le, hy'.2⟩
  have hd' : ∀ᵐ y ∂volume, y ∈ Set.uIoc l x →
      ∀ r ∈ Icc u v, HasDerivAt (fun u => f u y) (g r y) r := by
    filter_upwards with y
    intro _ r hr
    exact hd r (huv hr) y
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => B) hn hfm
    ((qc_space_cont hf hs).intervalIntegrable l x)
    (qc_space_cont hg hs).aestronglyMeasurable hb
    intervalIntegrable_const hd').2

private lemma qc_primitive_cont {a b : ℝ} {p : ℝ → ℝ → ℝ}
    (hp : ContinuousOn (Function.uncurry p) (Icc a b ×ˢ univ))
    (l : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ y in l..z.2, p z.1 y)
      (Icc a b ×ˢ univ) := by
  intro z hz
  let K := Icc (min l (z.2 - 1)) (max l (z.2 + 1))
  have hc : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc a b ×ˢ K ⊆ Icc a b ×ˢ (univ : Set ℝ) :=
    prod_mono (Subset.refl _) (subset_univ _)
  have huc := hc.uniformContinuousOn_of_continuous (hp.mono hsub)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hp.mono hsub)
  have hK : ∀ y : ℝ, |y - z.2| ≤ 1 → y ∈ K := by
    intro y hy
    exact ⟨(min_le_right _ _).trans (by linarith [(abs_le.mp hy).1]),
      le_trans (by linarith [(abs_le.mp hy).2]) (le_max_right _ _)⟩
  have hK' : ∀ y ∈ Set.uIcc l z.2, y ∈ K := by
    intro y hy
    exact ⟨(min_le_min le_rfl (by linarith : z.2 - 1 ≤ z.2)).trans hy.1,
      hy.2.trans (max_le_max le_rfl (by linarith : z.2 ≤ z.2 + 1))⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let η := ε / (2 * (|z.2 - l| + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let ρ := ε / (2 * (|B| + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨min 1 (min δ ρ), lt_min zero_lt_one (lt_min hδ hρ), ?_⟩
  intro w hw hdist
  have h₁ : dist w.1 z.1 < δ := by
    rw [Prod.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_left _ _)
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h₂ : |w.2 - z.2| < min 1 ρ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    exact lt_min ((le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _)))
      ((le_max_right _ _).trans_lt
        (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hpw := qc_space_cont hp hw.1
  have hpz := qc_space_cont hp hz.1
  have hnear : ‖∫ y in z.2..w.2, p w.1 y‖ ≤ |B| * |w.2 - z.2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' : |y - z.2| ≤ 1 := by
      have hww := abs_le.mp (h₂.le.trans (min_le_left _ _))
      have hlow : z.2 - 1 ≤ min z.2 w.2 := le_min (by linarith) (by linarith)
      have hupp : max z.2 w.2 ≤ z.2 + 1 := max_le (by linarith) (by linarith)
      exact abs_le.mpr ⟨by linarith [hlow.trans hy.1.le],
        by linarith [hy.2.trans hupp]⟩
    exact (hB (w.1, y) ⟨hw.1, hK y hy'⟩).trans (le_abs_self _)
  have hfar : ‖∫ y in l..z.2, (p w.1 y - p z.1 y)‖ ≤ η * |z.2 - l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' : y ∈ Set.uIcc l z.2 := ⟨hy.1.le, hy.2⟩
    have hdist' : dist (w.1, y) (z.1, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact h₁
    have hh := hd (x := (w.1, y)) ⟨hw.1, hK' y hy'⟩
      (y := (z.1, y)) ⟨hz.1, hK' y hy'⟩ hdist'
    exact (show ‖p w.1 y - p z.1 y‖ < η by
      simpa only [Function.uncurry_apply_pair, dist_eq_norm] using hh).le
  have hsmall₁ : η * |z.2 - l| < ε / 2 := by
    have hh : η * (2 * (|z.2 - l| + 1)) = ε := by
      unfold η
      field_simp
    linarith
  have hsmall₂ : |B| * |w.2 - z.2| < ε / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (|B| + 1))).mp
      (show |w.2 - z.2| < ε / (2 * (|B| + 1)) from
        h₂.trans_le (min_le_right _ _))
    linarith [abs_nonneg (w.2 - z.2)]
  rw [dist_eq_norm]
  change ‖(∫ y in l..w.2, p w.1 y) - (∫ y in l..z.2, p z.1 y)‖ < ε
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hpw.intervalIntegrable l z.2) (hpw.intervalIntegrable z.2 w.2),
    add_sub_right_comm, ← intervalIntegral.integral_sub
      (hpw.intervalIntegrable l z.2) (hpz.intervalIntegrable l z.2)]
  exact (norm_add_le _ _).trans_lt (by linarith)

private noncomputable def qc_band (a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (f s y)

private lemma qc_band_mul {a b L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ) :
    qc_band a b (fun s y => L * f s y) = ENNReal.ofReal L * qc_band a b f := by
  unfold qc_band
  simp only [ENNReal.ofReal_mul hL,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma qc_band_add {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf₀ : ∀ s ∈ Icc a b, ∀ y, 0 ≤ f s y)
    (hg₀ : ∀ s ∈ Icc a b, ∀ y, 0 ≤ g s y) :
    qc_band a b (fun s y => f s y + g s y) =
      qc_band a b f + qc_band a b g := by
  let F := fun s y => ENNReal.ofReal (qc_clip a b f s y)
  have hm : Measurable (Function.uncurry F) :=
    (qc_clip_meas hab hf).ennreal_ofReal
  have heq : qc_band a b f = ∫⁻ s in Icc a b, ∫⁻ y, F s y := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [F, qc_clip_eq hs]
  rw [heq]
  unfold qc_band
  have hm' : Measurable (fun s => ∫⁻ y, F s y) :=
    hm.lintegral_prod_right'
  rw [← lintegral_add_left hm']
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hms : Measurable (F s) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hms]
  apply lintegral_congr
  intro y
  simp only [F, qc_clip_eq hs, ENNReal.ofReal_add (hf₀ s hs y) (hg₀ s hs y)]

private lemma qc_band_sq_finite {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hf : QCL2 (Icc a b) f) :
    qc_band a b (fun s y => f s y ^ 2) ≠ ∞ := by
  obtain ⟨B, hB⟩ := hf
  have hle : qc_band a b (fun s y => f s y ^ 2) ≤
      ∫⁻ _s in Icc a b, ENNReal.ofReal B := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [qc_sq_real (hB s hs).2.1]
    exact ENNReal.ofReal_le_ofReal (hB s hs).2.2
  rw [setLIntegral_const, Real.volume_Icc] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hle

private lemma qc_band_sq_mono {a b d : ℝ} (hda : d ≤ a)
    (f : ℝ → ℝ → ℝ) :
    qc_band a b (fun s y => f s y ^ 2) ≤
      qc_band d b (fun s y => f s y ^ 2) :=
  lintegral_mono_set (show Icc a b ⊆ Icc d b from
    fun _ hs => ⟨hda.trans hs.1, hs.2⟩)

private lemma qc_compare {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d s ∧ d ≤ g s) :
    f b - f a ≤ ∫ s in Icc a b, g s := by
  let p := fun s : ℝ => max a (min s b)
  let u := fun s => g (p s)
  let G := fun s => ∫ r in a..s, u r
  have hp : Continuous p := by unfold p; fun_prop
  have hu : Continuous u :=
    hg.comp_continuous hp (fun s =>
      ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩)
  have heq : ∀ s ∈ Icc a b, u s = g s := by
    intro s hs
    simp [u, p, min_eq_left hs.2, max_eq_right hs.1]
  have hG : ∀ s, HasDerivAt G (u s) s := by
    intro s
    exact intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable a s)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hGc : Continuous G :=
    continuous_iff_continuousAt.mpr (fun s => (hG s).continuousAt)
  have hanti : AntitoneOn (fun s => f s - G s) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hf.sub hGc.continuousOn) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d, hds, _⟩ := hd s hs
      exact (hds.sub (hG s)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d, hds, hle⟩ := hd s hs
      have hsub : HasDerivAt (fun r => f r - G r) (d - u s) s :=
        hds.sub (hG s)
      rw [hsub.deriv, heq s (Ioo_subset_Icc_self hs)]
      exact sub_nonpos.mpr hle
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h := hanti ha hb hab.le
  have hGa : G a = 0 := by simp [G]
  have hGb : G b = ∫ s in Icc a b, g s := by
    unfold G
    rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact heq s ⟨hs.1.le, hs.2⟩
  change f b - G b ≤ f a - G a at h
  rw [hGa, hGb] at h
  linarith

private noncomputable def qc_boxInt (l r : ℝ) (f : ℝ → ℝ → ℝ) :
    ℝ → ℝ := fun s => ∫ y in Icc l r, f s y

private lemma qc_box_cont {a b l r : ℝ} {f : ℝ → ℝ → ℝ}
    (hlr : l ≤ r)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    ContinuousOn (qc_boxInt l r f) (Icc a b) := by
  have hm : MapsTo (fun s : ℝ => (s, r)) (Icc a b)
      (Icc a b ×ˢ (univ : Set ℝ)) :=
    fun _ hs => ⟨hs, mem_univ _⟩
  have hc : ContinuousOn (fun s => ∫ y in l..r, f s y) (Icc a b) :=
    (qc_primitive_cont hf l).comp
      (continuous_id.prodMk continuous_const).continuousOn hm
  simp only [intervalIntegral.integral_of_le hlr] at hc
  unfold qc_boxInt
  simp only [integral_Icc_eq_integral_Ioc]
  exact hc

private lemma qc_edge_cont {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : ℝ) : ContinuousOn (fun s => f s y) (Icc a b) := by
  have hm : MapsTo (fun s : ℝ => (s, y)) (Icc a b)
      (Icc a b ×ˢ (univ : Set ℝ)) :=
    fun _ hs => ⟨hs, mem_univ _⟩
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn hm

private lemma qc_box_deriv {a b l r s : ℝ}
    {E H e h X Y W : ℝ → ℝ → ℝ}
    (hlr : l ≤ r) (hs : s ∈ Ioo a b)
    (hE : ContinuousOn (Function.uncurry E) (Icc a b ×ˢ univ))
    (he : ContinuousOn (Function.uncurry e) (Ioo a b ×ˢ univ))
    (hh : ∀ t ∈ Ioo a b, Continuous (h t))
    (hX : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ))
    (hY : ContinuousOn (Function.uncurry Y) (Icc a b ×ˢ univ))
    (hW : ∀ t ∈ Icc a b, ∀ y, |H t y| ≤ W t y)
    (hder : ∀ t ∈ Ioo a b, ∀ y,
      HasDerivAt (fun u => E u y) (e t y) t ∧
      HasDerivAt (H t) (h t y) y ∧
      e t y + X t y ≤ h t y + Y t y) :
    HasDerivAt (qc_boxInt l r E) (qc_boxInt l r e s) s ∧
      qc_boxInt l r e s ≤ qc_boxInt l r Y s - qc_boxInt l r X s +
        (W s l + W s r) := by
  have hs' := Ioo_subset_Icc_self hs
  have hsub : Ioo a b ×ˢ (univ : Set ℝ) ⊆ Icc a b ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self (Subset.refl _)
  constructor
  · have hd := qc_param_deriv hs (hE.mono hsub) he
      (fun t ht y => (hder t ht y).1) l r
    simp only [intervalIntegral.integral_of_le hlr] at hd
    unfold qc_boxInt
    simp only [integral_Icc_eq_integral_Ioc]
    exact hd
  · have hei : IntegrableOn (e s) (Icc l r) :=
      (qc_space_cont he hs).continuousOn.integrableOn_compact isCompact_Icc
    have hxi : IntegrableOn (X s) (Icc l r) :=
      (qc_space_cont hX hs').continuousOn.integrableOn_compact isCompact_Icc
    have hyi : IntegrableOn (Y s) (Icc l r) :=
      (qc_space_cont hY hs').continuousOn.integrableOn_compact isCompact_Icc
    have hhi : IntegrableOn (h s) (Icc l r) :=
      (hh s hs).continuousOn.integrableOn_compact isCompact_Icc
    have hi : (∫ y in Icc l r, e s y + X s y) ≤
        ∫ y in Icc l r, h s y + Y s y := by
      apply integral_mono (hei.add hxi) (hhi.add hyi)
      intro y
      exact (hder s hs y).2.2
    rw [integral_add hei hxi, integral_add hhi hyi] at hi
    have hflux : (∫ y in Icc l r, h s y) = H s r - H s l := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hder s hs y).2.1) ((hh s hs).intervalIntegrable l r)
    rw [hflux] at hi
    have hleft := (abs_le.mp (hW s hs' l)).1
    have hright := (abs_le.mp (hW s hs' r)).2
    unfold qc_boxInt
    linarith only [hi, hleft, hright]

private lemma qc_box_real {a b l r : ℝ} (hab : a < b) (hlr : l ≤ r)
    {E H e h X Y W : ℝ → ℝ → ℝ}
    (hE : ContinuousOn (Function.uncurry E) (Icc a b ×ˢ univ))
    (he : ContinuousOn (Function.uncurry e) (Ioo a b ×ˢ univ))
    (hh : ∀ s ∈ Ioo a b, Continuous (h s))
    (hX : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ))
    (hY : ContinuousOn (Function.uncurry Y) (Icc a b ×ˢ univ))
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ univ))
    (hbound : ∀ s ∈ Icc a b, ∀ y, |H s y| ≤ W s y)
    (hder : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun u => E u y) (e s y) s ∧
      HasDerivAt (H s) (h s y) y ∧
      e s y + X s y ≤ h s y + Y s y) :
    qc_boxInt l r E b + (∫ s in Icc a b, qc_boxInt l r X s) ≤
      (qc_boxInt l r E a + (∫ s in Icc a b, qc_boxInt l r Y s)) +
        ((∫ s in Icc a b, W s l) + (∫ s in Icc a b, W s r)) := by
  let G := fun s => qc_boxInt l r Y s - qc_boxInt l r X s +
    (W s l + W s r)
  have hEc := qc_box_cont hlr hE
  have hXc := qc_box_cont hlr hX
  have hYc := qc_box_cont hlr hY
  have hLc := qc_edge_cont hW l
  have hRc := qc_edge_cont hW r
  have hGc : ContinuousOn G (Icc a b) :=
    (hYc.sub hXc).add (hLc.add hRc)
  have hd : ∀ s ∈ Ioo a b, ∃ d : ℝ,
      HasDerivAt (qc_boxInt l r E) d s ∧ d ≤ G s := by
    intro s hs
    exact ⟨qc_boxInt l r e s,
      qc_box_deriv hlr hs hE he hh hX hY hbound hder⟩
  have hcomp := qc_compare hab hEc hGc hd
  have hXi : IntegrableOn (qc_boxInt l r X) (Icc a b) volume :=
    hXc.integrableOn_compact isCompact_Icc
  have hYi : IntegrableOn (qc_boxInt l r Y) (Icc a b) volume :=
    hYc.integrableOn_compact isCompact_Icc
  have hLi : IntegrableOn (fun s => W s l) (Icc a b) volume :=
    hLc.integrableOn_compact isCompact_Icc
  have hRi : IntegrableOn (fun s => W s r) (Icc a b) volume :=
    hRc.integrableOn_compact isCompact_Icc
  have hYX : IntegrableOn (fun s => qc_boxInt l r Y s - qc_boxInt l r X s)
      (Icc a b) := hYi.sub hXi
  have hLR : IntegrableOn (fun s => W s l + W s r) (Icc a b) :=
    hLi.add hRi
  unfold G at hcomp
  rw [integral_add hYX hLR, integral_sub hYi hXi,
    integral_add hLi hRi] at hcomp
  linarith only [hcomp]

private lemma qc_value {l r : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l r))
    (hn : ∀ y ∈ Icc l r, 0 ≤ f y) :
    0 ≤ (∫ y in Icc l r, f y) ∧
      (∫⁻ y in Icc l r, ENNReal.ofReal (f y)) =
        ENNReal.ofReal (∫ y in Icc l r, f y) := by
  have hi : IntegrableOn f (Icc l r) volume :=
    hf.integrableOn_compact isCompact_Icc
  have ha : 0 ≤ᵐ[volume.restrict (Icc l r)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hn y hy
  exact ⟨integral_nonneg_of_ae ha,
    (ofReal_integral_eq_lintegral_ofReal hi ha).symm⟩

private lemma qc_value_box {a b l r : ℝ} {f : ℝ → ℝ → ℝ}
    (hlr : l ≤ r)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hn : ∀ s ∈ Icc a b, ∀ y, 0 ≤ f s y) :
    0 ≤ (∫ s in Icc a b, qc_boxInt l r f s) ∧
      (∫⁻ s in Icc a b, ∫⁻ y in Icc l r, ENNReal.ofReal (f s y)) =
        ENNReal.ofReal (∫ s in Icc a b, qc_boxInt l r f s) := by
  have hslice : ∀ s ∈ Icc a b,
      0 ≤ qc_boxInt l r f s ∧
      (∫⁻ y in Icc l r, ENNReal.ofReal (f s y)) =
        ENNReal.ofReal (qc_boxInt l r f s) := by
    intro s hs
    exact qc_value (qc_space_cont hf hs).continuousOn
      (fun y _ => hn s hs y)
  obtain ⟨h₁, h₂⟩ := qc_value (qc_box_cont hlr hf)
    (fun s hs => (hslice s hs).1)
  refine ⟨h₁, Eq.trans ?_ h₂⟩
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (hslice s hs).2

private noncomputable def qc_edge (a b : ℝ) (W : ℝ → ℝ → ℝ)
    (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc a b, ENNReal.ofReal (W s y)

set_option maxHeartbeats 800000 in
private lemma qc_box {a b l r : ℝ} (hab : a < b) (hlr : l ≤ r)
    {E H e h X Y W : ℝ → ℝ → ℝ}
    (hE : ContinuousOn (Function.uncurry E) (Icc a b ×ˢ univ))
    (he : ContinuousOn (Function.uncurry e) (Ioo a b ×ˢ univ))
    (hh : ∀ s ∈ Ioo a b, Continuous (h s))
    (hX : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ))
    (hY : ContinuousOn (Function.uncurry Y) (Icc a b ×ˢ univ))
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ univ))
    (h₀ : ∀ s ∈ Icc a b, ∀ y,
      0 ≤ E s y ∧ 0 ≤ X s y ∧ 0 ≤ Y s y ∧ |H s y| ≤ W s y)
    (hder : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun u => E u y) (e s y) s ∧
      HasDerivAt (H s) (h s y) y ∧
      e s y + X s y ≤ h s y + Y s y) :
    (∫⁻ y in Icc l r, ENNReal.ofReal (E b y)) +
      (∫⁻ s in Icc a b, ∫⁻ y in Icc l r, ENNReal.ofReal (X s y)) ≤
    ((∫⁻ y in Icc l r, ENNReal.ofReal (E a y)) +
      (∫⁻ s in Icc a b, ∫⁻ y in Icc l r, ENNReal.ofReal (Y s y))) +
      (qc_edge a b W l + qc_edge a b W r) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hW₀ : ∀ s ∈ Icc a b, ∀ y, 0 ≤ W s y :=
    fun s hs y => (abs_nonneg _).trans (h₀ s hs y).2.2.2
  obtain ⟨na, ea⟩ := qc_value (l := l) (r := r)
    (qc_space_cont hE ha).continuousOn (fun y _ => (h₀ a ha y).1)
  obtain ⟨nb, eb⟩ := qc_value (l := l) (r := r)
    (qc_space_cont hE hb).continuousOn (fun y _ => (h₀ b hb y).1)
  obtain ⟨nx, ex⟩ := qc_value_box hlr hX
    (fun s hs y => (h₀ s hs y).2.1)
  obtain ⟨ny, ey⟩ := qc_value_box hlr hY
    (fun s hs y => (h₀ s hs y).2.2.1)
  obtain ⟨nl, el⟩ := qc_value (qc_edge_cont hW l)
    (fun s hs => hW₀ s hs l)
  obtain ⟨nr, er⟩ := qc_value (qc_edge_cont hW r)
    (fun s hs => hW₀ s hs r)
  unfold qc_edge
  rw [eb, ex, ea, ey, el, er,
    ← ENNReal.ofReal_add nb nx, ← ENNReal.ofReal_add na ny,
    ← ENNReal.ofReal_add nl nr,
    ← ENNReal.ofReal_add (add_nonneg na ny) (add_nonneg nl nr)]
  apply ENNReal.ofReal_le_ofReal
  exact qc_box_real hab hlr hE he hh hX hY hW
    (fun s hs y => (h₀ s hs y).2.2.2) hder

private lemma qc_edge_finite {a b : ℝ} {W : ℝ → ℝ → ℝ}
    (hab : a ≤ b)
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ univ))
    (hfin : qc_band a b W ≠ ∞) :
    (∫⁻ y, qc_edge a b W y) ≠ ∞ := by
  let F := fun s y => ENNReal.ofReal (qc_clip a b W s y)
  have hm : Measurable (Function.uncurry F) :=
    (qc_clip_meas hab hW).ennreal_ofReal
  have hswap : (∫⁻ s in Icc a b, ∫⁻ y, F s y) =
      ∫⁻ y, ∫⁻ s in Icc a b, F s y := by
    first
    | exact lintegral_lintegral_swap hm
    | exact lintegral_lintegral_swap hm.aemeasurable
  have hleft : qc_band a b W = ∫⁻ s in Icc a b, ∫⁻ y, F s y := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [F, qc_clip_eq hs]
  have hright : (∫⁻ y, qc_edge a b W y) =
      ∫⁻ y, ∫⁻ s in Icc a b, F s y := by
    apply lintegral_congr
    intro y
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [F, qc_clip_eq hs]
  rw [hright, ← hswap, ← hleft]
  exact hfin

private lemma qc_restrict_le (S : Set ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in S, f y) ≤ ∫⁻ y, f y := by
  have h : (∫⁻ y in S, f y) ≤ ∫⁻ y in (univ : Set ℝ), f y :=
    lintegral_mono_set (subset_univ _)
  simpa only [Measure.restrict_univ] using h

private lemma qc_small_edge {G : ℝ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hfin : (∫⁻ y, G y) ≠ ∞) (hδ : δ ≠ 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hvol : volume S = ∞) :
    ∃ y ∈ S, G y ≤ δ := by
  by_contra hn
  have hle : (∫⁻ _y in S, δ) ≤ ∫⁻ y in S, G y := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with y hy
    exact le_of_not_ge (fun h => hn ⟨y, hy, h⟩)
  have h := hle.trans (qc_restrict_le S G)
  rw [setLIntegral_const, hvol, ENNReal.mul_top hδ] at h
  exact hfin (top_unique h)

private def qc_window (n : ℕ) : Set ℝ :=
  Icc (-(n : ℝ)) (n : ℝ)

private lemma qc_window_meas (n : ℕ) : MeasurableSet (qc_window n) :=
  measurableSet_Icc

private lemma qc_window_mono : Monotone qc_window := by
  intro n m hnm
  have h : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  intro y hy
  exact ⟨(neg_le_neg h).trans hy.1, hy.2.trans h⟩

private lemma qc_exhaust_one (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y) = ⨆ n : ℕ, ∫⁻ y in qc_window n, f y := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n => (qc_window n).indicator f
  have hm : ∀ n, Measurable (F n) :=
    fun n => hf.indicator (qc_window_meas n)
  have hmono : Monotone F := by
    intro n m hnm y
    by_cases hy : y ∈ qc_window n
    · have hy' := qc_window_mono hnm hy
      simp [F, hy, hy']
    · simp [F, hy]
  have heq : (fun y => ⨆ n, F n y) = f := by
    funext y
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hy : y ∈ qc_window n <;> simp [F, hy]
    · obtain ⟨n, hn⟩ := exists_nat_gt |y|
      have hy : y ∈ qc_window n :=
        ⟨(abs_le.mp hn.le).1, (abs_le.mp hn.le).2⟩
      refine le_trans ?_ (le_iSup (fun m => F m y) n)
      simp [F, hy]
  have hi := lintegral_iSup (μ := volume) hm hmono
  rw [heq] at hi
  simpa only [F, lintegral_indicator (qc_window_meas _)] using hi

private lemma qc_exhaust_two {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    qc_band a b f =
      ⨆ n : ℕ, ∫⁻ s in Icc a b, ∫⁻ y in qc_window n,
        ENNReal.ofReal (f s y) := by
  let F := fun s y => ENNReal.ofReal (qc_clip a b f s y)
  let G := fun (n : ℕ) (s : ℝ) => ∫⁻ y in qc_window n, F s y
  have hm : Measurable (Function.uncurry F) :=
    (qc_clip_meas hab hf).ennreal_ofReal
  have hgm : ∀ n, Measurable (G n) := by
    intro n
    exact hm.lintegral_prod_right'
  have hmono : Monotone G := by
    intro n m hnm s
    exact lintegral_mono_set (qc_window_mono hnm)
  calc
    qc_band a b f = ∫⁻ s in Icc a b, ⨆ n, G n s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hms : Measurable (F s) :=
        hm.comp (measurable_const.prodMk measurable_id)
      refine Eq.trans ?_ (qc_exhaust_one (F s) hms)
      simp only [F, qc_clip_eq hs]
    _ = ⨆ n, ∫⁻ s in Icc a b, G n s := lintegral_iSup hgm hmono
    _ = _ := by
      apply iSup_congr
      intro n
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [G, F, qc_clip_eq hs]

set_option maxHeartbeats 1200000 in
private lemma qc_strip {a b : ℝ} (hab : a < b)
    {E H e h X Y W : ℝ → ℝ → ℝ}
    (hE : ContinuousOn (Function.uncurry E) (Icc a b ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ))
    (he : ContinuousOn (Function.uncurry e) (Ioo a b ×ˢ univ))
    (hh : ∀ s ∈ Ioo a b, Continuous (h s))
    (hX : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ))
    (hY : ContinuousOn (Function.uncurry Y) (Icc a b ×ˢ univ))
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ univ))
    (h₀ : ∀ s ∈ Icc a b, ∀ y,
      0 ≤ E s y ∧ 0 ≤ X s y ∧ 0 ≤ Y s y ∧ |H s y| ≤ W s y)
    (hder : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun r => E r y) (e s y) s ∧
      HasDerivAt (H s) (h s y) y ∧
      e s y + X s y ≤ h s y + Y s y)
    (hfin : qc_band a b W ≠ ∞) :
    (∫⁻ y, ENNReal.ofReal (E b y)) + qc_band a b X ≤
      (∫⁻ y, ENNReal.ofReal (E a y)) + qc_band a b Y := by
  let A := fun n : ℕ =>
    ∫⁻ y in qc_window n, ENNReal.ofReal (E b y)
  let B := fun n : ℕ =>
    ∫⁻ s in Icc a b, ∫⁻ y in qc_window n, ENNReal.ofReal (X s y)
  let R := (∫⁻ y, ENNReal.ofReal (E a y)) + qc_band a b Y
  have hA : Monotone A := by
    intro n m hnm
    exact lintegral_mono_set (qc_window_mono hnm)
  have hB : Monotone B := by
    intro n m hnm
    apply lintegral_mono
    intro s
    exact lintegral_mono_set (qc_window_mono hnm)
  have hEdge := qc_edge_finite hab.le hW hfin
  have hwin : ∀ n : ℕ, A n + B n ≤ R := by
    intro n
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have he' : 0 < (ε : ℝ) := by exact_mod_cast hε
    let δ := ENNReal.ofReal ((ε : ℝ) / 2)
    have hδ : δ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (half_pos he')
    have hsum : δ + δ = (ε : ℝ≥0∞) := by
      unfold δ
      rw [← ENNReal.ofReal_add (half_pos he').le (half_pos he').le,
        add_halves]
      simp
    obtain ⟨l, hl, hEl⟩ := qc_small_edge hEdge hδ
      (S := Iic (-(n : ℝ))) measurableSet_Iic (by simp)
    obtain ⟨r, hr, hEr⟩ := qc_small_edge hEdge hδ
      (S := Ici (n : ℝ)) measurableSet_Ici (by simp)
    have hl' : l ≤ -(n : ℝ) := hl
    have hr' : (n : ℝ) ≤ r := hr
    have hlr : l ≤ r := by
      have hn : 0 ≤ (n : ℝ) := by positivity
      linarith
    have hsub : qc_window n ⊆ Icc l r :=
      fun _ hy => ⟨hl'.trans hy.1, hy.2.trans hr'⟩
    have hleft : A n ≤ ∫⁻ y in Icc l r, ENNReal.ofReal (E b y) :=
      lintegral_mono_set hsub
    have hleft' : B n ≤
        ∫⁻ s in Icc a b, ∫⁻ y in Icc l r, ENNReal.ofReal (X s y) := by
      apply lintegral_mono
      intro s
      exact lintegral_mono_set hsub
    have hright : (∫⁻ y in Icc l r, ENNReal.ofReal (E a y)) ≤
        ∫⁻ y, ENNReal.ofReal (E a y) :=
      qc_restrict_le _ _
    have hright' : (∫⁻ s in Icc a b, ∫⁻ y in Icc l r,
        ENNReal.ofReal (Y s y)) ≤ qc_band a b Y := by
      apply lintegral_mono
      intro s
      exact qc_restrict_le _ _
    have hboundary : qc_edge a b W l + qc_edge a b W r ≤
        (ε : ℝ≥0∞) := by
      rw [← hsum]
      exact add_le_add hEl hEr
    refine (add_le_add hleft hleft').trans ?_
    refine (qc_box hab hlr hE he hh hX hY hW h₀ hder).trans ?_
    exact add_le_add (add_le_add hright hright') hboundary
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hm : Measurable (fun y => ENNReal.ofReal (E b y)) :=
    (qc_space_cont hE hb).measurable.ennreal_ofReal
  have hEA : (∫⁻ y, ENNReal.ofReal (E b y)) = ⨆ n, A n :=
    qc_exhaust_one _ hm
  have hXB : qc_band a b X = ⨆ n, B n :=
    qc_exhaust_two hab.le hX
  rw [hEA, hXB]
  have hlim : Tendsto (fun n => A n + B n) atTop
      (𝓝 ((⨆ n, A n) + (⨆ n, B n))) :=
    (tendsto_atTop_iSup hA).add (tendsto_atTop_iSup hB)
  exact le_of_tendsto hlim (Eventually.of_forall hwin)

private noncomputable def qc_K (α D c M : ℝ) : ℝ :=
  1 + 8 * M * (D - α) ^ 2 / (c * α)

private noncomputable def qc_N (α D c M : ℝ) : ℝ :=
  (qc_K α D c M + 3) / α + 8 * M / c

private lemma qc_K_bound {α D c M : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hM : 1 ≤ M) :
    1 ≤ qc_K α D c M ∧ 0 < qc_N α D c M := by
  have hM' : 0 < M := by linarith
  have hk : 1 ≤ qc_K α D c M := by
    unfold qc_K
    exact le_add_of_nonneg_right (by positivity)
  have hk' : 0 < qc_K α D c M := by linarith
  exact ⟨hk, by unfold qc_N; positivity⟩

set_option maxHeartbeats 800000 in
private lemma qc_heat_algebra {α D c M m p v z w mt py : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hM : 1 ≤ M)
    (hm : qc_K α D c M ≤ m) (hm' : m ≤ qc_K α D c M + 3)
    (hp : 0 ≤ p) (hp' : p ≤ M)
    (hmt : mt + D * py ≤ -(c / 2) * p) :
    mt * v ^ 2 + c / 4 * (p * v ^ 2) ≤
      2 * (p * v * w + m * z * w) -
        D * (py * v ^ 2 + p * (2 * v * z)) +
      qc_N α D c M * (w - α * z) ^ 2 := by
  let f := w - α * z
  let q := (D - α) * z - f
  have hw : w = α * z + f := by unfold f; ring
  have hM' : 0 < M := by linarith
  have hm₀ : 0 ≤ m := by
    have hk := (qc_K_bound (D := D) hα hc hM).1
    linarith
  have hq : q ^ 2 ≤ 2 * ((D - α) ^ 2 * z ^ 2 + f ^ 2) := by
    unfold q
    nlinarith only [sq_nonneg ((D - α) * z + f)]
  have hcross :
      2 * p * v * q ≤ c / 4 * (p * v ^ 2) +
        8 * M / c * ((D - α) ^ 2 * z ^ 2 + f ^ 2) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    have heq : c * (8 * M / c) = 8 * M := by field_simp
    have hh := mul_nonneg hp (sq_nonneg (c / 2 * v - 2 * q))
    have hh' := mul_le_mul_of_nonneg_right hp' (sq_nonneg q)
    have hh'' := mul_le_mul_of_nonneg_left hq hM'.le
    rw [mul_add, ← mul_assoc c (8 * M / c), heq]
    linarith only [hh, hh', hh'']
  have hdiff : -2 * m * z * w ≤
      -(m * α * z ^ 2) + (qc_K α D c M + 3) / α * f ^ 2 := by
    have hsq := mul_nonneg hm₀ (sq_nonneg (α * z + f))
    have hu := mul_le_mul_of_nonneg_right hm' (sq_nonneg f)
    apply (mul_le_mul_iff_right₀ hα).mp
    rw [hw, mul_add α, ← mul_assoc α ((qc_K α D c M + 3) / α),
      show α * ((qc_K α D c M + 3) / α) = qc_K α D c M + 3 by field_simp]
    linarith only [hsq, hu]
  have habsorb : 8 * M / c * ((D - α) ^ 2 * z ^ 2) ≤ m * α * z ^ 2 := by
    have hk : 8 * M / c * (D - α) ^ 2 ≤ m * α := by
      have h := mul_le_mul_of_nonneg_right hm hα.le
      have heq : qc_K α D c M * α = α + 8 * M / c * (D - α) ^ 2 := by
        unfold qc_K
        field_simp
        <;> ring
      rw [heq] at h
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have htime := mul_le_mul_of_nonneg_right hmt (sq_nonneg v)
  have hq' : q = D * z - w := by unfold q f; ring
  rw [hq'] at hcross
  unfold qc_N
  change _ ≤ _ + _ * f ^ 2
  linarith only [hcross, hdiff, habsorb, htime]

private lemma qc_flux_algebra {α D M K m p v z w : ℝ}
    (hD : 0 < D) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hm : K ≤ m) (hm' : m ≤ K + 3)
    (hp : 0 ≤ p) (hp' : p ≤ M) :
    |2 * m * v * w - D * p * v ^ 2| ≤
      (K + 3 + D * M) * v ^ 2 +
        (2 * (K + 3) * α ^ 2 * z ^ 2 +
          2 * (K + 3) * (w - α * z) ^ 2) := by
  have hm₀ : 0 ≤ m := by linarith
  have hk₀ : 0 ≤ K + 3 := by linarith
  have h₁ : 2 * |v| * |w| ≤ v ^ 2 + w ^ 2 := by
    have h := sq_nonneg (|v| - |w|)
    nlinarith [sq_abs v, sq_abs w]
  have h₂ : w ^ 2 ≤ 2 * (α ^ 2 * z ^ 2 + (w - α * z) ^ 2) := by
    nlinarith only [sq_nonneg (w - 2 * α * z)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ hm₀
  have h₄ := mul_le_mul_of_nonneg_right hm'
    (add_nonneg (sq_nonneg v) (sq_nonneg w))
  have h₅ := mul_le_mul_of_nonneg_left h₂ hk₀
  have h₆ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' hD.le) (sq_nonneg v)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm₀,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ D * p * v ^ 2)]
  linarith only [h₃, h₄, h₅, h₆]

private lemma qc_flux_finite {a b A B C : ℝ} {v z f : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hv : QCL2 (Icc a b) v) (hz : QCL2 (Icc a b) z)
    (hvc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hzc : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ univ))
    (hf : qc_band a b (fun s y => f s y ^ 2) ≠ ∞) :
    qc_band a b (fun s y => A * v s y ^ 2 +
      (B * z s y ^ 2 + C * f s y ^ 2)) ≠ ∞ := by
  have h₁ := qc_band_sq_finite hab hv
  have h₂ := qc_band_sq_finite hab hz
  have h₃ : ContinuousOn (Function.uncurry (fun s y => A * v s y ^ 2))
      (Icc a b ×ˢ univ) := continuousOn_const.mul (hvc.pow 2)
  have h₄ : ContinuousOn (Function.uncurry (fun s y => B * z s y ^ 2))
      (Icc a b ×ˢ univ) := continuousOn_const.mul (hzc.pow 2)
  rw [qc_band_add hab h₃ (fun _ _ _ => by positivity)
      (fun _ _ _ => by positivity),
    qc_band_add hab h₄ (fun _ _ _ => by positivity)
      (fun _ _ _ => by positivity),
    qc_band_mul hA, qc_band_mul hB, qc_band_mul hC]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁,
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩⟩

set_option maxHeartbeats 1800000 in
private lemma qc_heat_part {α D c M a b : ℝ} {I : Set ℝ}
    {k m p : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hD : 0 < D) (hc : 0 < c) (hM : 1 ≤ M)
    (hab : a < b) (ho : IsOpen I) (hI : Icc a b ⊆ I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ))
    (hv : QCL2 (Icc a b) (dy k)) (hz : QCL2 (Icc a b) (dy (dy k)))
    (hm : ContinuousOn (Function.uncurry m) (Icc a b ×ˢ univ))
    (hp : ContinuousOn (Function.uncurry p) (Icc a b ×ˢ univ))
    (hmt : ContinuousOn (Function.uncurry (dt m)) (Ioo a b ×ˢ univ))
    (hsize : ∀ s ∈ Icc a b, ∀ y,
      qc_K α D c M ≤ m s y ∧ m s y ≤ qc_K α D c M + 3 ∧
        0 ≤ p s y ∧ p s y ≤ M)
    (hder : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun r => m r y) (dt m s y) s ∧
      HasDerivAt (m s) (p s y) y ∧
      HasDerivAt (p s) (dy p s y) y ∧
      dt m s y + D * dy p s y ≤ -(c / 2) * p s y)
    (hpy : ∀ s ∈ Ioo a b, Continuous (dy p s))
    (hfin : qc_band a b (fun s y =>
      (dt k s y - α * dy (dy k) s y) ^ 2) ≠ ∞) :
    (∫⁻ y, ENNReal.ofReal (m b y * dy k b y ^ 2)) +
      ENNReal.ofReal (c / 4) * qc_band a b
        (fun s y => p s y * dy k s y ^ 2) ≤
    (∫⁻ y, ENNReal.ofReal (m a y * dy k a y ^ 2)) +
      ENNReal.ofReal (qc_N α D c M) * qc_band a b
        (fun s y => (dt k s y - α * dy (dy k) s y) ^ 2) := by
  let v := dy k
  let z := dy (dy k)
  let w := dt k
  let f := fun s y => w s y - α * z s y
  let K := qc_K α D c M
  let N := qc_N α D c M
  let E := fun s y => m s y * v s y ^ 2
  let H := fun s y => 2 * m s y * v s y * w s y - D * p s y * v s y ^ 2
  let e := fun s y => dt m s y * v s y ^ 2 +
    m s y * (2 * v s y * dt v s y)
  let h := fun s y =>
    2 * (p s y * v s y * w s y + m s y * z s y * w s y +
      m s y * v s y * dt v s y) -
      D * (dy p s y * v s y ^ 2 + p s y * (2 * v s y * z s y))
  let X := fun s y => c / 4 * (p s y * v s y ^ 2)
  let Y := fun s y => N * f s y ^ 2
  let W := fun s y => (K + 3 + D * M) * v s y ^ 2 +
    (2 * (K + 3) * α ^ 2 * z s y ^ 2 + 2 * (K + 3) * f s y ^ 2)
  have hK : 1 ≤ K := (qc_K_bound (D := D) hα hc hM).1
  have hN : 0 < N := (qc_K_bound (D := D) hα hc hM).2
  have hK' : 0 < K := by linarith
  have hM' : 0 < M := by linarith
  have hsub := prod_mono hI (Subset.refl (univ : Set ℝ))
  have hint : Ioo a b ×ˢ (univ : Set ℝ) ⊆ Icc a b ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self (Subset.refl _)
  have hvs := qc_smooth_dy ho hk
  have hzs := qc_smooth_dy ho hvs
  have hvc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    hvs.continuousOn.mono hsub
  have hzc : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ univ) :=
    hzs.continuousOn.mono hsub
  have hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ) :=
    (qc_time_data ho hk).1.mono hsub
  have hvt := qc_time_data ho hvs
  have hvtc : ContinuousOn (Function.uncurry (dt v)) (Icc a b ×ˢ univ) :=
    hvt.1.mono hsub
  have hfc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) :=
    hwc.sub (continuousOn_const.mul hzc)
  have hEc : ContinuousOn (Function.uncurry E) (Icc a b ×ˢ univ) :=
    hm.mul (hvc.pow 2)
  have hHc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ) :=
    (((continuousOn_const.mul hm).mul hvc).mul hwc).sub
      ((continuousOn_const.mul hp).mul (hvc.pow 2))
  have hec : ContinuousOn (Function.uncurry e) (Ioo a b ×ˢ univ) :=
    (hmt.mul ((hvc.mono hint).pow 2)).add
      ((hm.mono hint).mul ((continuousOn_const.mul (hvc.mono hint)).mul
        (hvtc.mono hint)))
  have hhc : ∀ s ∈ Ioo a b, Continuous (h s) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hm' := qc_space_cont hm hs'
    have hp' := qc_space_cont hp hs'
    have hv' := qc_space_cont hvc hs'
    have hw' := qc_space_cont hwc hs'
    have hz' := qc_space_cont hzc hs'
    have ht' := qc_space_cont hvtc hs'
    have hpy' := hpy s hs
    unfold h
    fun_prop
  have hXc : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ univ) :=
    continuousOn_const.mul (hp.mul (hvc.pow 2))
  have hYc : ContinuousOn (Function.uncurry Y) (Icc a b ×ˢ univ) :=
    continuousOn_const.mul (hfc.pow 2)
  have hWc : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ univ) :=
    (continuousOn_const.mul (hvc.pow 2)).add
      ((continuousOn_const.mul (hzc.pow 2)).add
        (continuousOn_const.mul (hfc.pow 2)))
  have hWfin : qc_band a b W ≠ ∞ :=
    qc_flux_finite (f := f) hab.le (by positivity) (by positivity)
      (by positivity) hv hz hvc hzc hfin
  have h₀ : ∀ s ∈ Icc a b, ∀ y,
      0 ≤ E s y ∧ 0 ≤ X s y ∧ 0 ≤ Y s y ∧ |H s y| ≤ W s y := by
    intro s hs y
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hsize s hs y
    have hm₀ : 0 ≤ m s y := (show 0 ≤ K by positivity).trans h₁
    refine ⟨?_, ?_, ?_, qc_flux_algebra hD hM hK h₁ h₂ h₃ h₄⟩
    · unfold E
      positivity
    · unfold X
      positivity
    · unfold Y
      positivity
  have hd : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun r => E r y) (e s y) s ∧
      HasDerivAt (H s) (h s y) y ∧ e s y + X s y ≤ h s y + Y s y := by
    intro s hs y
    have hs' := Ioo_subset_Icc_self hs
    have hsi := hI hs'
    obtain ⟨hmt', hmy, hpy', hdrift⟩ := hder s hs y
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hsize s hs' y
    have hvy : HasDerivAt (v s) (z s y) y :=
      ((qc_slice hvs hsi).differentiable (by simp) y).hasDerivAt
    have hwy : HasDerivAt (w s) (dt v s y) y := by
      have hdiff : DifferentiableAt ℝ (w s) y := by
        have hu := ho.prod (isOpen_univ (X := ℝ))
        have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry k))
            (I ×ˢ univ) := hk.fderiv_of_isOpen hu (by simp)
        have he' : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ => fderiv ℝ (Function.uncurry k) u (1, 0))
            (I ×ˢ univ) := hdf.clm_apply contDiffOn_const
        have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry w)
            (I ×ˢ univ) := by
          apply he'.congr
          intro u hu'
          have h' := ((hk.differentiableOn (by simp) u hu').differentiableAt
            (hu.mem_nhds hu')).hasFDerivAt
          have ht : HasDerivAt (fun r : ℝ => (r, u.2)) (1, 0) u.1 :=
            (hasDerivAt_id' u.1).prodMk (hasDerivAt_const u.1 u.2)
          exact (h'.comp_hasDerivAt u.1 ht).deriv
        exact (qc_slice hsmooth hsi).differentiable (by simp) y
      change HasDerivAt (dt k s) (dt (dy k) s y) y
      rw [qc_mixed ho hk hsi]
      exact hdiff.hasDerivAt
    constructor
    · have h := hmt'.mul ((hvt.2 s hsi y).pow 2)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] at h
      exact h
    constructor
    · have hd₁ := (((hmy.const_mul 2).mul hvy).mul hwy).sub
        ((hpy'.const_mul D).mul (hvy.pow 2))
      convert hd₁ using 1
      unfold h
      norm_num
      <;> ring
    · have hh := qc_heat_algebra hα hc hM h₁ h₂ h₃ h₄ hdrift
        (v := v s y) (z := z s y) (w := w s y)
      unfold e X h Y N f
      linarith only [hh]
  have hh' := qc_strip hab hEc hHc hec hhc hXc hYc hWc h₀ hd hWfin
  unfold X Y at hh'
  rw [qc_band_mul (by positivity : 0 ≤ c / 4), qc_band_mul hN.le] at hh'
  exact hh'

private noncomputable def qc_current (D c : ℝ) (β ψ : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  (c + β s y) * ψ s y + D * dy ψ s y

private lemma qc_current_small {D c a b y₀ δ : ℝ}
    {β ψ : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hc : 0 < c) (hδ : 0 < δ)
    (hb : ∀ s ∈ Icc a b, ∀ y, |β s y| ≤ c / 2)
    (hψ : BackDensity D c a b y₀ β ψ) :
    ∃ l : ℝ, ∀ s ∈ Icc a b, qc_current D c β ψ s l ≤ δ := by
  obtain ⟨B, hB⟩ := hψ.decay
  have ht : Tendsto (fun x : ℝ => (2 * c + D) * (|B| * Real.exp (-x)))
      atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := 2 * c + D)).mul
        ((tendsto_const_nhds (x := |B|)).mul h)
  obtain ⟨l, hl, hle⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds hδ))).exists
  refine ⟨l, ?_⟩
  intro s hs
  have hdec := hB s hs l
  rw [abs_of_nonneg hl] at hdec
  have h₁ := hψ.pos s hs l
  have h₂ := abs_nonneg (dy ψ s l)
  have h₃ := abs_nonneg ((dy^[2] ψ) s l)
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos (-l)).le
  have hu : ψ s l ≤ |B| * Real.exp (-l) := by linarith
  have hv : dy ψ s l ≤ |B| * Real.exp (-l) := by
    linarith [le_abs_self (dy ψ s l)]
  have hβ : c + β s l ≤ 2 * c := by
    linarith [(abs_le.mp (hb s hs l)).2]
  unfold qc_current
  calc
    _ ≤ 2 * c * (|B| * Real.exp (-l)) + D * (|B| * Real.exp (-l)) :=
      add_le_add (mul_le_mul hβ hu h₁.le (by positivity))
        (mul_le_mul_of_nonneg_left hv hD.le)
    _ = (2 * c + D) * (|B| * Real.exp (-l)) := by ring
    _ ≤ _ := hle.le

private lemma qc_current_deriv {D c a b y₀ s : ℝ}
    {β ψ : ℝ → ℝ → ℝ}
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ univ))
    (hψ : BackDensity D c a b y₀ β ψ) (hs : s ∈ Ioo a b) (y : ℝ) :
    HasDerivAt (qc_current D c β ψ s) (-dt ψ s y) y := by
  have hs' := Ioo_subset_Icc_self hs
  have h₁ := qc_slice hβ hs'
  have h₂ := qc_slice hψ.smooth hs'
  have h₃ : DifferentiableAt ℝ
      (fun x => (c + β s x) * ψ s x) y :=
    ((differentiableAt_const _).add
      (h₁.differentiable (by simp) y)).mul (h₂.differentiable (by simp) y)
  have h₄ : DifferentiableAt ℝ (dy ψ s) y := by
    have hsub : Ioo a b ×ˢ (univ : Set ℝ) ⊆ Icc a b ×ˢ univ :=
      prod_mono Ioo_subset_Icc_self (Subset.refl _)
    have hd := qc_smooth_dy isOpen_Ioo (hψ.smooth.mono hsub)
    exact (qc_slice hd hs).differentiable (by simp) y
  have heq : -dt ψ s y =
      deriv (fun x => (c + β s x) * ψ s x) y +
        D * deriv (dy ψ s) y := by
    have h := hψ.eq s hs y
    change dt ψ s y + deriv (fun x => (c + β s x) * ψ s x) y +
      D * deriv (dy ψ s) y = 0 at h
    linarith
  rw [heq]
  exact h₃.hasDerivAt.add (h₄.hasDerivAt.const_mul D)

private lemma qc_mass_interval {D c a b y₀ s : ℝ}
    {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D c a b y₀ β ψ) (hs : s ∈ Icc a b) (l y : ℝ) :
    |∫ x in l..y, ψ s x| ≤ 1 := by
  obtain ⟨hi, hm⟩ := hψ.mass s hs
  have hn : ∀ x, 0 ≤ ψ s x := fun x => (hψ.pos s hs x).le
  have h : ∀ u v : ℝ, u ≤ v → 0 ≤ (∫ x in u..v, ψ s x) ∧
      (∫ x in u..v, ψ s x) ≤ 1 := by
    intro u v huv
    rw [intervalIntegral.integral_of_le huv]
    refine ⟨integral_nonneg hn, ?_⟩
    rw [← hm]
    exact setIntegral_le_integral hi (Eventually.of_forall hn)
  rcases le_total l y with hly | hyl
  · rw [abs_of_nonneg (h l y hly).1]
    exact (h l y hly).2
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg (h y l hyl).1]
    exact (h y l hyl).2

set_option maxHeartbeats 1200000 in
private lemma qc_multiplier {D c a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hc : 0 < c) (hab : a < b)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ univ))
    (hb : ∀ s ∈ Icc a b, ∀ y, |β s y| ≤ c / 2)
    (hψ : BackDensity D c a b y₀ β ψ) (K : ℝ) :
    ∃ m : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry m) (Icc a b ×ˢ univ) ∧
      ContinuousOn (Function.uncurry (dt m)) (Ioo a b ×ˢ univ) ∧
      (∀ s ∈ Icc a b, ∀ y, K ≤ m s y ∧ m s y ≤ K + 3) ∧
      (∀ s ∈ Ioo a b, ∀ y,
        HasDerivAt (fun r => m r y) (dt m s y) s ∧
        HasDerivAt (m s) (ψ s y) y ∧
        HasDerivAt (ψ s) (dy ψ s y) y ∧
        dt m s y + D * dy ψ s y ≤ -(c / 2) * ψ s y) := by
  let δ := 1 / (b - a)
  have hδ : 0 < δ := one_div_pos.mpr (sub_pos.mpr hab)
  obtain ⟨l, hl⟩ := qc_current_small hD hc hδ hb hψ
  let m := fun s y => K + 2 + (∫ x in l..y, ψ s x) - δ * (s - a)
  let J := qc_current D c β ψ
  have hsub : Ioo a b ×ˢ (univ : Set ℝ) ⊆ Icc a b ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self (Subset.refl _)
  have hps := hψ.smooth.mono hsub
  have hpt := qc_time_data isOpen_Ioo hps
  have hpy := qc_smooth_dy isOpen_Ioo hps
  have hJ : ContinuousOn (Function.uncurry J) (Ioo a b ×ˢ univ) :=
    ((continuousOn_const.add (hβ.continuousOn.mono hsub)).mul
      hps.continuousOn).add (continuousOn_const.mul hpy.continuousOn)
  have hmd : ∀ s ∈ Ioo a b, ∀ y,
      HasDerivAt (fun r => m r y) (J s l - J s y - δ) s := by
    intro s hs y
    have hd := qc_param_deriv hs hps.continuousOn hpt.1 hpt.2 l y
    have hcurr : ∀ x, HasDerivAt (fun z => -J s z) (dt ψ s x) x := by
      intro x
      have hx := (qc_current_deriv hβ hψ hs x).neg
      rw [neg_neg] at hx
      exact hx
    have hg := qc_space_cont hpt.1 hs
    have heq : (∫ x in l..y, dt ψ s x) = J s l - J s y := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hcurr x) (hg.intervalIntegrable l y)]
      ring
    rw [heq] at hd
    have hd' := ((hasDerivAt_const s (K + 2)).add hd).sub
      (((hasDerivAt_id' s).sub_const a).const_mul δ)
    simp only [zero_add, mul_one] at hd'
    exact hd'
  have hmeq : ∀ s ∈ Ioo a b, ∀ y, dt m s y = J s l - J s y - δ :=
    fun s hs y => (hmd s hs y).deriv
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · have hp := qc_primitive_cont hψ.smooth.continuousOn l
    exact (continuousOn_const.add hp).sub
      (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
  · have hcJ : ContinuousOn (fun z : ℝ × ℝ => J z.1 l) (Ioo a b ×ˢ univ) := by
      have hm : MapsTo (fun z : ℝ × ℝ => (z.1, l))
          (Ioo a b ×ˢ univ) (Ioo a b ×ˢ univ) :=
        fun _ hz => ⟨hz.1, mem_univ _⟩
      exact hJ.comp (continuous_fst.prodMk continuous_const).continuousOn hm
    apply ((hcJ.sub hJ).sub continuousOn_const).congr
    intro z hz
    exact hmeq z.1 hz.1 z.2
  · intro s hs y
    have hi := abs_le.mp (qc_mass_interval hψ hs l y)
    have hlower := mul_nonneg hδ.le (sub_nonneg.mpr hs.1)
    have hupper : δ * (s - a) ≤ 1 := by
      calc
        _ ≤ δ * (b - a) := mul_le_mul_of_nonneg_left
          (sub_le_sub_right hs.2 a) hδ.le
        _ = 1 := one_div_mul_cancel (sub_pos.mpr hab).ne'
    unfold m
    constructor <;> linarith
  · intro s hs y
    have hs' := Ioo_subset_Icc_self hs
    have hps' := qc_slice hψ.smooth hs'
    have hi : HasDerivAt (fun z => ∫ x in l..z, ψ s x) (ψ s y) y :=
      intervalIntegral.integral_hasDerivAt_right
        (hps'.continuous.intervalIntegrable l y)
        hps'.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hps'.continuous.continuousAt
    refine ⟨(hmd s hs y).differentiableAt.hasDerivAt, ?_,
      (hps'.differentiable (by simp) y).hasDerivAt, ?_⟩
    · exact (hi.const_add (K + 2)).sub_const (δ * (s - a))
    · rw [hmeq s hs y]
      have hlow := (abs_le.mp (hb s hs' y)).1
      have hpos := hψ.pos s hs' y
      have hle : -(c / 2) * ψ s y ≤ β s y * ψ s y :=
        mul_le_mul_of_nonneg_right hlow hpos.le
      have hl' : J s l ≤ δ := hl s hs'
      change J s l - ((c + β s y) * ψ s y + D * dy ψ s y) - δ +
        D * dy ψ s y ≤ _
      linarith only [hle, hl']

private lemma qc_l2_restrict {A B : Set ℝ} {k : ℝ → ℝ → ℝ}
    (h : QCL2 B k) (hs : A ⊆ B) : QCL2 A k := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun s hmem => hL s (hs hmem)⟩

private lemma qc_heat_before {α D c M d a : ℝ} {I : Set ℝ}
    {k : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hD : 0 < D) (hc : 0 < c) (hM : 1 ≤ M)
    (hda : d ≤ a) (ho : IsOpen I) (hI : Icc d a ⊆ I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ))
    (hv : QCL2 (Icc d a) (dy k)) (hz : QCL2 (Icc d a) (dy (dy k)))
    (hfin : qc_band d a (fun s y =>
      (dt k s y - α * dy (dy k) s y) ^ 2) ≠ ∞) :
    (∫⁻ y, ENNReal.ofReal ((qc_K α D c M + 3) * dy k a y ^ 2)) ≤
      (∫⁻ y, ENNReal.ofReal ((qc_K α D c M + 3) * dy k d y ^ 2)) +
      ENNReal.ofReal (qc_N α D c M) *
        qc_band d a (fun s y => (dt k s y - α * dy (dy k) s y) ^ 2) := by
  rcases hda.eq_or_lt with rfl | hda'
  · exact le_add_right le_rfl
  let m := fun (_ _ : ℝ) => qc_K α D c M + 3
  let p := fun (_ _ : ℝ) => (0 : ℝ)
  have hmt : dt m = p := by
    funext s y
    exact (hasDerivAt_const s (qc_K α D c M + 3)).deriv
  have hpy : dy p = p := by
    funext s y
    exact (hasDerivAt_const y (0 : ℝ)).deriv
  have hmc : ContinuousOn (Function.uncurry (dt m)) (Ioo d a ×ˢ univ) := by
    rw [hmt]
    exact continuousOn_const
  have hsize : ∀ s ∈ Icc d a, ∀ y,
      qc_K α D c M ≤ m s y ∧ m s y ≤ qc_K α D c M + 3 ∧
        0 ≤ p s y ∧ p s y ≤ M := by
    intro s _ y
    exact ⟨le_add_of_nonneg_right (by norm_num), le_rfl, le_rfl, by
      unfold p
      linarith⟩
  have hder : ∀ s ∈ Ioo d a, ∀ y,
      HasDerivAt (fun r => m r y) (dt m s y) s ∧
      HasDerivAt (m s) (p s y) y ∧
      HasDerivAt (p s) (dy p s y) y ∧
      dt m s y + D * dy p s y ≤ -(c / 2) * p s y := by
    intro s _ y
    rw [hmt, hpy]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
      by simp [p]⟩
  have hpy' : ∀ s ∈ Ioo d a, Continuous (dy p s) := by
    rw [hpy]
    exact fun _ _ => continuous_const
  have hh := qc_heat_part (m := m) (p := p) hα hD hc hM hda' ho hI hk hv hz
    continuousOn_const continuousOn_const hmc hsize hder hpy' hfin
  exact le_trans (le_add_right le_rfl) hh

set_option maxHeartbeats 1200000 in
private lemma qc_heat_cross {α D c M : ℝ}
    (hα : 0 < α) (hD : 0 < D) (hc : 0 < c) (hM : 1 ≤ M) :
    ∃ L ≥ (1 : ℝ), ∀ (d a b y₀ : ℝ) (I : Set ℝ)
      (k β ψ : ℝ → ℝ → ℝ), d ≤ a → a < b → IsOpen I → Icc d b ⊆ I →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ) →
      QCL2 (Icc d b) (dy k) → QCL2 (Icc d b) (dy (dy k)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ y, |β s y| ≤ c / 2) →
      BackDensity D c a b y₀ β ψ →
      (∀ s ∈ Icc a b, ∀ y, ψ s y ≤ M) →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * dy k s y ^ 2)) ≤
        ENNReal.ofReal L * ((∫⁻ y, ENNReal.ofReal (dy k d y ^ 2)) +
          (∫⁻ s in Icc d b, ∫⁻ y,
            ENNReal.ofReal ((dt k s y - α * dy (dy k) s y) ^ 2))) := by
  let K := qc_K α D c M
  let N := qc_N α D c M
  let B := K + 3 + 2 * N
  let L := 1 + B / (c / 4)
  have hK : 1 ≤ K := (qc_K_bound (D := D) hα hc hM).1
  have hN : 0 < N := (qc_K_bound (D := D) hα hc hM).2
  have hK' : 0 < K := by linarith
  have hB : 0 < B := by unfold B; positivity
  have hc' : 0 < c / 4 := by positivity
  have hL : 1 ≤ L := by
    unfold L
    exact le_add_of_nonneg_right (by positivity)
  have hL' : 0 < L := by linarith
  refine ⟨L, hL, ?_⟩
  intro d a b y₀ I k β ψ hda hab ho hI hk hv hz hβ hb hψ hMψ
  let f := fun s y => dt k s y - α * dy (dy k) s y
  let R := qc_band d b (fun s y => f s y ^ 2)
  let V := ∫⁻ y, ENNReal.ofReal (dy k d y ^ 2)
  let X := qc_band a b (fun s y => ψ s y * dy k s y ^ 2)
  change X ≤ ENNReal.ofReal L * (V + R)
  by_cases hR : R = ∞
  · rw [hR, add_top, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hL')]
    exact le_top
  have hsub₁ : Icc d a ⊆ Icc d b :=
    fun _ hs => ⟨hs.1, hs.2.trans hab.le⟩
  have hsub₂ : Icc a b ⊆ Icc d b :=
    fun _ hs => ⟨hda.trans hs.1, hs.2⟩
  have hR₁ : qc_band d a (fun s y => f s y ^ 2) ≤ R :=
    lintegral_mono_set hsub₁
  have hR₂ : qc_band a b (fun s y => f s y ^ 2) ≤ R :=
    qc_band_sq_mono hda f
  have hbefore := qc_heat_before hα hD hc hM hda ho (hsub₁.trans hI) hk
    (qc_l2_restrict hv hsub₁) (qc_l2_restrict hz hsub₁)
    (ne_top_of_le_ne_top hR hR₁)
  obtain ⟨m, hmc, hmt, hms, hmd⟩ :=
    qc_multiplier hD hc hab hβ hb hψ K
  have hsize : ∀ s ∈ Icc a b, ∀ y, K ≤ m s y ∧ m s y ≤ K + 3 ∧
      0 ≤ ψ s y ∧ ψ s y ≤ M := by
    intro s hs y
    exact ⟨(hms s hs y).1, (hms s hs y).2, (hψ.pos s hs y).le,
      hMψ s hs y⟩
  have hpy : ∀ s ∈ Ioo a b, Continuous (dy ψ s) := by
    intro s hs
    exact (qc_slice hψ.smooth (Ioo_subset_Icc_self hs)).continuous_deriv (by simp)
  have hafter := qc_heat_part hα hD hc hM hab ho (hsub₂.trans hI) hk
    (qc_l2_restrict hv hsub₂) (qc_l2_restrict hz hsub₂)
    hmc hψ.smooth.continuousOn hmt hsize hmd hpy
    (ne_top_of_le_ne_top hR hR₂)
  have hinit : (∫⁻ y, ENNReal.ofReal (m a y * dy k a y ^ 2)) ≤
      ENNReal.ofReal (K + 3) * V + ENNReal.ofReal N * R := by
    have hle : (∫⁻ y, ENNReal.ofReal (m a y * dy k a y ^ 2)) ≤
        ∫⁻ y, ENNReal.ofReal ((K + 3) * dy k a y ^ 2) := by
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hms a ⟨le_rfl, hab.le⟩ y).2 (sq_nonneg _))
    refine hle.trans (hbefore.trans ?_)
    have heq : (∫⁻ y, ENNReal.ofReal ((K + 3) * dy k d y ^ 2)) =
        ENNReal.ofReal (K + 3) * V := by
      simp only [V, ENNReal.ofReal_mul (by positivity : 0 ≤ K + 3),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change (∫⁻ y, ENNReal.ofReal ((K + 3) * dy k d y ^ 2)) +
      ENNReal.ofReal N * qc_band d a (fun s y => f s y ^ 2) ≤ _
    rw [heq]
    exact add_le_add le_rfl (mul_le_mul_right hR₁ _)
  have hmain : ENNReal.ofReal (c / 4) * X ≤
      ENNReal.ofReal (K + 3) * V + ENNReal.ofReal N * R +
        ENNReal.ofReal N * R := by
    refine le_trans (le_add_left le_rfl) (hafter.trans ?_)
    exact add_le_add hinit (mul_le_mul_right hR₂ _)
  have hcoef : ENNReal.ofReal (K + 3) * V + ENNReal.ofReal N * R +
      ENNReal.ofReal N * R ≤ ENNReal.ofReal B * (V + R) := by
    rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add hN.le hN.le, mul_add]
    have h₁ : K + 3 ≤ B := by unfold B; linarith
    have h₂ : N + N ≤ B := by unfold B; linarith
    exact add_le_add
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _)
  have hfinal : B ≤ c / 4 * L := by
    unfold L
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc'.ne']
    linarith
  have hscaled : ENNReal.ofReal (c / 4) * X ≤
      ENNReal.ofReal (c / 4) * (ENNReal.ofReal L * (V + R)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc'.le]
    exact hmain.trans (hcoef.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hfinal) _))
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_ne_zero_iff.mpr hc') ENNReal.ofReal_ne_top).mp hscaled

private lemma qc_entropy_transport (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K ≥ (1 : ℝ), ∃ r > (0 : ℝ),
      ∀ Λ ≥ (1 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) r, ∀ (T t s₃ : ℝ)
      (F : Flow) (Jst : ℝ → ℝ → ℝ), LateFlow P C T F Jst →
      QuietFlow P C T Λ ε t F →
      s₃ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) (t - Λ * ε ^ (-2 : ℝ) / 4) →
      (∫⁻ y, ENNReal.ofReal (Jst s₃ y ^ 2)) ≤
        ENNReal.ofReal (8 * C * Λ⁻¹ * ε ^ 2) →
      ∀ t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8),
      ∀ t' ∈ Icc (t - ε⁻¹) t, ∀ (y₀ : ℝ) (ψ : ℝ → ℝ → ℝ),
      BackDensity P.D (Real.sqrt P.γ) t₁ t' y₀ (F.betaW P) ψ →
      (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * dy (F.St P) s y ^ 2)) ≤
        ENNReal.ofReal (K * (8 * C * Λ⁻¹ + (1 + Λ) * ε) * ε ^ 2) := by
  have hC' : 0 < C := by linarith
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  have hD := qc_D_pos P
  obtain ⟨κ, hκ, M, hM, hback⟩ := backDensity_bounds hD
  obtain ⟨r, hr, hsmall⟩ := qc_beta_small P hC
    (lt_min hκ (half_pos hc))
  obtain ⟨L, hL, hcross⟩ := qc_heat_cross P.α_pos hD hc hM
  let U := (1 + P.α) ^ 2
  let V := 24 * qc_coeff P C ^ 2 * C
  have hU : 1 ≤ U := by
    unfold U
    nlinarith [P.α_pos]
  have hV : 0 ≤ V := by unfold V; positivity
  have hL' : 0 < L := by linarith
  have hU' : 0 < U := by linarith
  have hK : 1 ≤ L * (U + V) := by
    have huv : 1 ≤ U + V := by linarith
    exact one_le_mul_of_one_le_of_one_le hL huv
  refine ⟨L * (U + V), hK, min (1 / 8) (min r ((1 / 2) / C)),
    lt_min (by norm_num) (lt_min hr (by positivity)), ?_⟩
  intro Λ hΛ ε he T t d F Jst hf hq hd hinit a ha b hb y₀ ψ hψ
  have hε := he.1
  have hΛ' : 0 < Λ := by linarith
  have he' := he.2
  rw [lt_min_iff, lt_min_iff] at he'
  obtain ⟨he₈, her, heC⟩ := he'
  have he₁ : ε < 1 := by linarith
  have hCe : C * ε ≤ 1 / 2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC').mp heC).le
  obtain ⟨hTa, hab, hsub⟩ := qc_times hΛ hε he₈ hq ha hb
  have hH := qc_H hΛ hε
  have hTd : T ≤ d := by linarith [hq.early, hd.1]
  have hda : d ≤ a := hd.2.trans ha.1
  have hI : Icc d b ⊆ Ioi (T - 1) := by
    intro s hs
    change T - 1 < s
    linarith [hs.1]
  have hI' : Icc a b ⊆ Ioi (T - 1) := by
    intro s hs
    exact hI ⟨hda.trans hs.1, hs.2⟩
  have hβ := qc_beta_smooth hf.solves hI'
  have hβ' : ∀ s ∈ Icc a b, ∀ y,
      |F.betaW P s y| ≤ min κ (Real.sqrt P.γ / 2) := by
    intro s hs y
    exact hsmall ε ⟨hε, her⟩ F s y (hq.size s (hsub hs) y).1
  let E := ∫ s in a..b, ∫ y, ψ s y * F.betaW P s y ^ 2
  have hψM : ∀ s ∈ Icc a b, ∀ y, ψ s y ≤ M :=
    (hback (Real.sqrt P.γ) a b y₀ (max E 0) (F.betaW P) ψ hab hβ
      (fun s hs y => (hβ' s hs y).trans (min_le_left _ _)) hψ
      (le_max_left _ _) (le_max_right _ _)).1
  obtain ⟨hl₁, hl₂⟩ := qc_st_l2 hf.solves hI isCompact_Icc
  have hmain := hcross d a b y₀ (Ioi (T - 1)) (F.St P) (F.betaW P) ψ
    hda hab hf.solves.isOpen hI (qc_st_smooth hf.solves) hl₁ hl₂ hβ
    (fun s hs y => (hβ' s hs y).trans (min_le_right _ _)) hψ hψM
  have h₀ : (∫⁻ y, ENNReal.ofReal (dy (F.St P) d y ^ 2)) ≤
      ENNReal.ofReal (U * (8 * C * Λ⁻¹ * ε ^ 2)) :=
    qc_initial_entropy hf hTd hinit
  have hres : (∫⁻ s in Icc d b, ∫⁻ y,
      ENNReal.ofReal ((dt (F.St P) s y -
        P.α * dy (dy (F.St P)) s y) ^ 2)) ≤
        ENNReal.ofReal (V * ((1 + Λ) * ε ^ 3)) := by
    refine le_trans ?_
      (qc_residual_total hC hΛ hε he₁ hCe hf hq hd.1 hb.2)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply lintegral_mono
    intro y
    change ENNReal.ofReal ((dt (F.St P) s y -
      P.α * dy (dy (F.St P)) s y) ^ 2) ≤
        ENNReal.ofReal (qc_residual P.α F.S F.u s y ^ 2)
    rw [qc_st_residual hf.solves (hI hs) y]
  refine hmain.trans ((mul_le_mul_right (add_le_add h₀ hres)
    (ENNReal.ofReal L)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hL'.le]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : 0 ≤ L * V * (8 * C * Λ⁻¹ * ε ^ 2) := by positivity
  have h₂ : 0 ≤ L * U * ((1 + Λ) * ε ^ 3) := by positivity
  linarith only [h₁, h₂]

/-- **Lemma 6.11:** the derivatives of the fluid in the mean with the weight `ψ`, for the density that moves with the wave `r_+` and for the one that stays. The
constant `C'` does not depend on `Λ`. -/
theorem quiet_cross (P : FluidPar) {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) : ∃ C' ≥ (1 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ η > (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
    ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → QuietFlow P C T Λ ε t F →
      ∀ t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8), ∀ t' ∈ Icc (t - ε⁻¹) t, ∀ (y₀ : ℝ) (ψ : ℝ → ℝ → ℝ),
        (BackDensity P.D (Real.sqrt P.γ) t₁ t' y₀ (F.betaW P) ψ → ∫ s in t₁..t', ∫ y, ψ s y * F.betaW P s y ^ 2 ≤ A →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * dy (F.St P) s y ^ 2)) ≤ ENNReal.ofReal ((C' * Λ⁻¹ + η) * ε ^ 2) ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤ ENNReal.ofReal (η * ε) ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤ ENNReal.ofReal (η * ε)) ∧
        ∀ Ds : ℝ, Ds = P.α ∨ Ds = P.μ₂ → BackDensity Ds 0 t₁ t' y₀ (fun _ _ => 0) ψ →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤ ENNReal.ofReal (η * ε) ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤ ENNReal.ofReal (η * ε) := by
  obtain ⟨K, hK, r, hr, hent⟩ := qc_entropy_transport P hC
  have hK' : 0 < K := by linarith
  have hC' : 0 < C := by linarith
  refine ⟨K * (8 * C), ?_, 1, le_rfl, ?_⟩
  · nlinarith
  intro Λ hΛ η hη
  have hΛ' : 0 < Λ := by linarith
  obtain ⟨rD, hrD, hD⟩ := qc_small_derivatives P hC hA (qc_D_pos P) hΛ hη
  obtain ⟨rα, hrα, hα⟩ := qc_small_derivatives P hC hA P.α_pos hΛ hη
  obtain ⟨rμ, hrμ, hμ⟩ := qc_small_derivatives P hC hA P.μ₂_pos hΛ hη
  let rη := η / (K * (1 + Λ))
  have hrη : 0 < rη := by unfold rη; positivity
  let ε₀ := min (1 / 8) (min r (min rη (min rD (min rα rμ))))
  have hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_min (by norm_num)
        (lt_min hr (lt_min hrη (lt_min hrD (lt_min hrα hrμ))))
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε he T t F Jst _ hf hq t₁ h₁ t' ht y₀ ψ
  have hsmall := he.2
  simp only [ε₀, lt_min_iff] at hsmall
  obtain ⟨_, her, heη, heD, heα, heμ⟩ := hsmall
  constructor
  · intro hψ henergy
    obtain ⟨s₃, hs₃, hinit⟩ := qc_early_time hC hΛ he.1 hf hq
    refine ⟨?_, hD ε ⟨he.1, heD⟩ T t F Jst hf hq t₁ h₁ t' ht
      (Real.sqrt P.γ) y₀ (F.betaW P) ψ (Or.inl rfl) hψ henergy⟩
    refine (hent Λ hΛ ε ⟨he.1, her⟩ T t s₃ F Jst hf hq hs₃ hinit
      t₁ h₁ t' ht y₀ ψ hψ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have herr : ε * (K * (1 + Λ)) < η :=
      (lt_div_iff₀ (by positivity : 0 < K * (1 + Λ))).mp heη
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
    linarith
  · intro Ds hDs hψ
    have hzero : (∫ s in t₁..t', ∫ y, ψ s y * (0 : ℝ) ^ 2) ≤ A := by
      simpa using (show (0 : ℝ) ≤ A by linarith)
    rcases hDs with rfl | rfl
    · exact hα ε ⟨he.1, heα⟩ T t F Jst hf hq t₁ h₁ t' ht 0 y₀
        (fun _ _ => 0) ψ (Or.inr rfl) hψ hzero
    · exact hμ ε ⟨he.1, heμ⟩ T t F Jst hf hq t₁ h₁ t' ht 0 y₀
        (fun _ _ => 0) ψ (Or.inr rfl) hψ hzero

end DiffusionWaves
