-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupremumPart2

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

lemma smooth_space {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (t, y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (dy g)) (t, y) := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.2) ((t, y), y) :=
    ContDiffAt.comp (g := Function.uncurry g) (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) ((t, y), y) h
      (show ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) ((t, y), y) by fun_prop)
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => fderiv ℝ (g p.1) p.2) (t, y) :=
    ContDiffAt.fderiv (f := fun p : ℝ × ℝ => g p.1)
      (g := fun p : ℝ × ℝ => p.2) hc (by fun_prop) (by simp)
  change ContDiffAt ℝ (⊤ : ℕ∞)
    (fun p : ℝ × ℝ => (fderiv ℝ (g p.1) p.2) 1) (t, y)
  exact hd.clm_apply contDiffAt_const

lemma smooth_time {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (t, y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (dt g)) (t, y) := by
  let k : ℝ → ℝ → ℝ := fun x v => g v x
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry k) (y, t) :=
    ContDiffAt.comp (g := Function.uncurry g) (f := fun p : ℝ × ℝ => (p.2, p.1)) (y, t) h
      (show ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (p.2, p.1)) (y, t) by fun_prop)
  exact (smooth_space hk).comp (t, y)
    (show ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (p.2, p.1)) (t, y) by fun_prop)

lemma tame_jet {J : Set ℝ} {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (hJ : IsOpen J) (hg : Tame J g) (ht : t ∈ J) (j : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (dy^[j] g)) (t, y) := by
  induction j with
  | zero =>
    exact hg.1.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_space ih

def SliceL2 (g : ℝ → ℝ → ℝ) (r s : ℝ) : Prop :=
  ContinuousOn (Function.uncurry g) (Icc r s ×ˢ univ) ∧
  ∃ C : ℝ, ∀ t ∈ Icc r s,
    Integrable (fun y => g t y ^ 2) volume ∧ sq g t ≤ C

lemma tame_sliceL2 {g : ℝ → ℝ → ℝ} {J : Set ℝ} {r s : ℝ}
    (hJ : IsOpen J) (hg : Tame J g) (hI : Icc r s ⊆ J) (j : ℕ) :
    SliceL2 (dy^[j] g) r s := by
  constructor
  · rintro ⟨t, y⟩ ht
    exact (tame_jet (y := y) hJ hg (hI ht.1) j).continuousAt.continuousWithinAt
  · obtain ⟨C, hC⟩ := hg.2 0 j (Icc r s) hI isCompact_Icc
    exact ⟨C, hC⟩

lemma SliceL2.abs {g : ℝ → ℝ → ℝ} {r s : ℝ}
    (hg : SliceL2 g r s) :
    SliceL2 (fun t y => |g t y|) r s := by
  obtain ⟨hc, C, hC⟩ := hg
  refine ⟨hc.abs, C, ?_⟩
  intro t ht
  simpa only [sq, sq_abs] using hC t ht

lemma SliceL2.append {g k : ℝ → ℝ → ℝ} {r s : ℝ}
    (hg : SliceL2 g r s) (hk : SliceL2 k r s)
    (hn : ∀ t y, 0 ≤ g t y) :
    SliceL2 (fun t y => g t y + |k t y|) r s := by
  obtain ⟨hc, C, hC⟩ := hg
  obtain ⟨hd, D, hD⟩ := hk
  refine ⟨hc.add hd.abs, 2 * (C + D), ?_⟩
  intro t ht
  obtain ⟨hi, h₁⟩ := hC t ht
  obtain ⟨hj, h₂⟩ := hD t ht
  have hsum := square_add_abs hi hj (hn t)
  refine ⟨hsum, ?_⟩
  unfold sq at h₁ h₂ ⊢
  calc
    _ ≤ ∫ y, 2 * (g t y ^ 2 + k t y ^ 2) := by
      apply integral_mono hsum ((hi.add hj).const_mul 2)
      intro y
      change (g t y + |k t y|) ^ 2 ≤ 2 * (g t y ^ 2 + k t y ^ 2)
      nlinarith [sq_nonneg (g t y - |k t y|), sq_abs (k t y)]
    _ ≤ 2 * (C + D) := by
      rw [integral_const_mul, integral_add hi hj]
      linarith

lemma fluid_sliceL2 {P : FluidPar} {F : Flow} {J : Set ℝ}
    {r s : ℝ} (h : F.Solves P J) (hI : Icc r s ⊆ J) (j : ℕ) :
    SliceL2 (F.absDU j) r s ∧ SliceL2 (F.absDR j) r s := by
  have hp := (tame_sliceL2 h.isOpen h.tame_p hI j).abs
  have hu := hp.append (tame_sliceL2 h.isOpen h.tame_u hI j)
    (fun _ _ => abs_nonneg _)
  have hw₁ := hu.append (tame_sliceL2 h.isOpen h.tame_w₁ hI j)
    (fun _ _ => by positivity)
  have hw₂ := hw₁.append (tame_sliceL2 h.isOpen h.tame_w₂ hI j)
    (fun _ _ => by positivity)
  have hS := hw₂.append (tame_sliceL2 h.isOpen h.tame_S hI j)
    (fun _ _ => by positivity)
  have hRu := (tame_sliceL2 h.isOpen h.tame_Ru hI j).abs
  have hR₁ := hRu.append (tame_sliceL2 h.isOpen h.tame_R₁ hI j)
    (fun _ _ => abs_nonneg _)
  have hR₂ := hR₁.append (tame_sliceL2 h.isOpen h.tame_R₂ hI j)
    (fun _ _ => by positivity)
  have hRS := hR₂.append (tame_sliceL2 h.isOpen h.tame_RS hI j)
    (fun _ _ => by positivity)
  exact ⟨hS, hRS⟩

lemma strip_measure (r s : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Icc r s ×ˢ (univ : Set ℝ)) =
      ((volume : Measure ℝ).restrict (Icc r s)).prod (volume : Measure ℝ) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
    (Icc r s ×ˢ (univ : Set ℝ)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

lemma SliceL2.integrable_sq {g : ℝ → ℝ → ℝ} {r s : ℝ}
    (hg : SliceL2 g r s) : IntegrableOn (sq g) (Icc r s) volume := by
  obtain ⟨hc, C, hC⟩ := hg
  have hm : AEStronglyMeasurable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Icc r s)).prod (volume : Measure ℝ)) := by
    rw [← strip_measure]
    exact hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hs : AEStronglyMeasurable (sq g) (volume.restrict (Icc r s)) :=
    (hm.pow 2).integral_prod_right'
  have hi : IntegrableOn (fun _ : ℝ => C) (Icc r s) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine hi.mono' hs ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hn : 0 ≤ sq g t := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (hC t ht).2

theorem rate_integral {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {r s a K : ℝ} (hrs : r ≤ s) (hI : Icc r s ⊆ J)
    (ha : 0 ≤ a) (hK : 0 ≤ K) :
    (∫⁻ p in Icc r s ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (K * fluidRate F a p.1 p.2)) ≤
      ENNReal.ofReal (K * (a * (∫ t in r..s, sq (F.absDU 1) t) +
        ∫ t in r..s, (sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t))) := by
  have hu := (fluid_sliceL2 h hI 1).1
  have hd := (fluid_sliceL2 h hI 2).1
  have he := (fluid_sliceL2 h hI 0).2
  have hf := (fluid_sliceL2 h hI 1).2
  let μ : Measure ℝ := volume.restrict (Icc r s)
  let cost : ℝ → ℝ := fun t => K * (a * sq (F.absDU 1) t +
    (sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t))
  have hi₁ : Integrable (sq (F.absDU 1)) μ := hu.integrable_sq
  have hi₂ : Integrable (fun t =>
      sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t) μ :=
    (hd.integrable_sq.add he.integrable_sq).add hf.integrable_sq
  have hi : Integrable cost μ :=
    ((hi₁.const_mul a).add hi₂).const_mul K
  have hn (g : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ sq g t :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hcost : ∀ᵐ t ∂μ, 0 ≤ cost t := by
    filter_upwards with t
    exact mul_nonneg hK (add_nonneg (mul_nonneg ha (hn _ _))
      (add_nonneg (add_nonneg (hn _ _) (hn _ _)) (hn _ _)))
  have hc : ContinuousOn
      (fun p : ℝ × ℝ => K * fluidRate F a p.1 p.2)
      (Icc r s ×ˢ (univ : Set ℝ)) :=
    continuousOn_const.mul ((continuousOn_const.mul (hu.1.pow 2)).add
      (((hd.1.pow 2).add (he.1.pow 2)).add (hf.1.pow 2)))
  have hm : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal (K * fluidRate F a p.1 p.2))
      (μ.prod (volume : Measure ℝ)) := by
    dsimp only [μ]
    rw [← strip_measure]
    exact (hc.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).aemeasurable.ennreal_ofReal
  have hslice (t : ℝ) (ht : t ∈ Icc r s) :
      (∫⁻ y, ENNReal.ofReal (K * fluidRate F a t y)) = ENNReal.ofReal (cost t) := by
    have h₁ := (fluid_squares h (hI ht) 1).1
    have h₂ := (fluid_squares h (hI ht) 2).1
    have h₃ := (fluid_squares h (hI ht) 0).2
    have h₄ := (fluid_squares h (hI ht) 1).2
    have hsum : Integrable (fun y => K * fluidRate F a t y) volume :=
      ((h₁.const_mul a).add ((h₂.add h₃).add h₄)).const_mul K
    have hpos : ∀ᵐ y : ℝ, 0 ≤ K * fluidRate F a t y := by
      filter_upwards with y
      unfold fluidRate
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hsum hpos]
    unfold fluidRate
    have e₁ := integral_add (h₁.const_mul a) ((h₂.add h₃).add h₄)
    have e₂ := integral_add (h₂.add h₃) h₄
    have e₃ := integral_add h₂ h₃
    simp only [Pi.add_apply] at e₁ e₂ e₃
    rw [integral_const_mul, e₁, integral_const_mul, e₂, e₃]
    rfl
  have hid : (∫ t, cost t ∂μ) =
      K * (a * (∫ t in r..s, sq (F.absDU 1) t) +
        ∫ t in r..s, (sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t)) := by
    dsimp only [cost]
    rw [integral_const_mul, integral_add (hi₁.const_mul a) hi₂, integral_const_mul,
      intervalIntegral.integral_of_le hrs, intervalIntegral.integral_of_le hrs]
    dsimp only [μ]
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  rw [strip_measure, ← hid, ofReal_integral_eq_lintegral_ofReal hi hcost]
  change (∫⁻ p, ENNReal.ofReal (K * fluidRate F a p.1 p.2)
    ∂μ.prod (volume : Measure ℝ)) ≤ _
  rw [lintegral_prod _ hm]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hslice t ht

end SupWork

end DiffusionWaves
