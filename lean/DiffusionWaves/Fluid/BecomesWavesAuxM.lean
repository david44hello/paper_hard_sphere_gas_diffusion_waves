-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxD

public import DiffusionWaves.Fluid.BecomesWavesAuxH

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- The statement of the small integrals for one `ε`, one constant and one diffusion. -/
def bwSm (D κ A r ε : ℝ) : Prop :=
  ∀ t : ℝ, ∀ t₁ ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4)
        (t - 1 * ε ^ (-2 : ℝ) / 8), ∀ t' ∈ Icc (t - ε⁻¹) t,
        ∀ (bs y₀ : ℝ) (β ψ q : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc t₁ t' ×ˢ univ) →
      (∀ s ∈ Icc t₁ t', ∀ y, |β s y| ≤ κ) → BackDensity D bs t₁ t' y₀ β ψ →
      ∫ s in t₁..t', ∫ y, ψ s y * β s y ^ 2 ≤ A → Measurable (Function.uncurry q) →
        (((∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
            ENNReal.ofReal (A * ε ^ 4)) ∨
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
            ENNReal.ofReal (A * 1 * ε ^ 3)) →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
            ENNReal.ofReal (r * ε) ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤
            ENNReal.ofReal r ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * q s y ^ 2)) ≤
            ENNReal.ofReal (r * ε)) ∧
        ((∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
            ENNReal.ofReal (A * ε ^ 2)) →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
            ENNReal.ofReal r)

lemma bwDR2 {P : FluidPar} {C T ε t a b : ℝ} {F : Flow}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hQ : QuietFlow P C T 1 ε t F)
    (hsub : Icc a b ⊆ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t)
    (hlt : t - 1 * ε ^ (-2 : ℝ) / 2 ≤ t)
    (h₂ : qsL2 (t - 1 * ε ^ (-2 : ℝ) / 2) t (F.absDR 2))
    (h₃ : qsL2 (t - 1 * ε ^ (-2 : ℝ) / 2) t (F.absDU 3)) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (F.absDR 2 s y ^ 2)) ≤
      ENNReal.ofReal (C * 1 * ε ^ 3) := by
  let l := t - 1 * ε ^ (-2 : ℝ) / 2
  have h := hQ.second
  rw [intervalIntegral.integral_of_le hlt, ← integral_Icc_eq_integral_Ioc] at h
  have hn (f : ℝ → ℝ → ℝ) (s : ℝ) : 0 ≤ sq f s := integral_nonneg fun y => sq_nonneg _
  have t₂ := h₂.time hlt
  have t₃ := h₃.time hlt
  calc
    _ ≤ ∫⁻ s in Icc l t, ∫⁻ y, ENNReal.ofReal (F.absDR 2 s y ^ 2) :=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ∫⁻ s in Icc l t, ENNReal.ofReal (sq (F.absDR 2) s) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (ofReal_integral_eq_lintegral_ofReal (h₂.integ s hs)
        (Eventually.of_forall fun y => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ s in Icc l t, sq (F.absDR 2) s) :=
      (ofReal_integral_eq_lintegral_ofReal t₂ (Eventually.of_forall (hn _))).symm
    _ ≤ ENNReal.ofReal (C * 1 * ε ^ 3) := by
      apply ENNReal.ofReal_le_ofReal
      have h₄ : (∫ s in Icc l t, sq (F.absDR 2) s) ≤
          ∫ s in Icc l t, (sq (F.absDU 3) s + sq (F.absDR 2) s) :=
        integral_mono t₂ (t₃.add t₂) fun s => le_add_of_nonneg_left (hn _ s)
      refine h₄.trans (h.trans ?_)
      have h₅ : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε₁ (by norm_num)
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left h₅ hC

/-- The second derivatives and the errors are small in the mean with the weights `ψ` and `|∂_y ψ|`. -/
lemma bwPaidN {P : FluidPar} {C T Tq ε t a b y₀ D bs A κ r : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hF : LateFlow P C T F Jst) (hQ : QuietFlow P C Tq 1 ε t F)
    (hTl : T ≤ t - 1 * ε ^ (-2 : ℝ) / 2)
    (ha : a ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8))
    (hb : b ∈ Icc (t - ε⁻¹) t) (hab : a < b) (hA : 6 * C ≤ A) (hr : 0 ≤ r)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc a b ×ˢ univ))
    (hκ : ∀ s ∈ Icc a b, ∀ y, |β s y| ≤ κ)
    (hψ : BackDensity D bs a b y₀ β ψ)
    (he : ∫ s in a..b, ∫ y, ψ s y * β s y ^ 2 ≤ A) (hs : bwSm D κ A r ε) :
    qsPaid a b (fun s y => ψ s y * (|qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| +
      |F.absDR 2 s y|)) (4 * r) ∧
    qsPaid a b (fun s y => |dy ψ s y| * (|qsQ F ε s y| + |F.absDR 1 s y|)) (2 * r * ε) := by
  have hp : 0 < ε ^ (-2 : ℝ) := by positivity
  have hlt : t - 1 * ε ^ (-2 : ℝ) / 2 < t := by linarith
  have hla : t - 1 * ε ^ (-2 : ℝ) / 2 ≤ a := by linarith [ha.1]
  have hTa := hTl.trans hla
  have hsub : Icc a b ⊆ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t := Icc_subset_Icc hla hb.2
  have hC₀ : 0 ≤ C := by linarith
  have u (j : ℕ) := qsUL2 hF hTa hab j
  have v (j : ℕ) := qsRL2 hF hTa hab j
  have V (j : ℕ) := qsRL2 hF hTl hlt j
  have cq : qsCont a b (qsQ F ε) :=
    ((u 2).cont.add (v 0).cont).add (continuousOn_const.mul (u 1).cont)
  have cψ : qsCont a b ψ := hψ.smooth.continuousOn
  have cdψ : qsCont a b (dy ψ) := (qsDySmooth hab hψ.smooth).continuousOn
  have b₁ : ∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (qsQ F ε s y ^ 2)) ≤
      ENNReal.ofReal (A * ε ^ 4) := by
    intro s hs'
    refine (qsQbound hC hQ (hsub hs') (qsSlice cq hs') ((u 1).integ s hs')
      ((u 2).integ s hs') ((v 0).integ s hs')).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hCA : C ≤ A := by linarith
  have b₂ : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (F.absDR 1 s y ^ 2)) ≤
      ENNReal.ofReal (A * 1 * ε ^ 3) := by
    refine (qsRbound hC le_rfl hε hQ hsub hlt.le (V 1).integ ((V 1).time hlt.le)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b₃ : ∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (F.absDU 3 s y ^ 2)) ≤
      ENNReal.ofReal (A * ε ^ 4) := by
    intro s hs'
    rw [← ofReal_integral_eq_lintegral_ofReal ((u 3).integ s hs')
      (Eventually.of_forall fun y => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := (hQ.first s (hsub hs')).2
    have h₂ : 0 ≤ sq (F.absDU 2) s := integral_nonneg fun y => sq_nonneg _
    have h₀ : 0 ≤ sq (F.absDR 0) s := integral_nonneg fun y => sq_nonneg _
    change sq (F.absDU 3) s ≤ _
    refine le_trans (by linarith) (h.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
  have b₄ : (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (F.absDR 2 s y ^ 2)) ≤
      ENNReal.ofReal (A * 1 * ε ^ 3) := by
    refine (bwDR2 hε hε₁ hC₀ hQ hsub hlt.le (V 2) (qsUL2 hF hTl hlt 3)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨d₁, m₁⟩ := qsSmallApply hab.le cq hβ hκ hψ he ha hb (Or.inl b₁) hs
  obtain ⟨d₂, m₂⟩ := qsSmallApply hab.le (v 1).cont hβ hκ hψ he ha hb (Or.inr b₂) hs
  obtain ⟨_, m₃⟩ := qsSmallApply hab.le (u 3).cont hβ hκ hψ he ha hb (Or.inl b₃) hs
  obtain ⟨_, m₄⟩ := qsSmallApply hab.le (v 2).cont hβ hκ hψ he ha hb (Or.inr b₄) hs
  have hre : 0 ≤ r * ε := by positivity
  have P₁ : qsPaid a b (fun s y => ψ s y * |qsQ F ε s y|) r := qsPaid.of_bound hab.le hr (cψ.mul cq.abs) m₁
  have P₂ : qsPaid a b (fun s y => ψ s y * |F.absDR 1 s y|) r := qsPaid.of_bound hab.le hr (cψ.mul (v 1).cont.abs) m₂
  have P₃ : qsPaid a b (fun s y => ψ s y * |F.absDU 3 s y|) r := qsPaid.of_bound hab.le hr (cψ.mul (u 3).cont.abs) m₃
  have P₄ : qsPaid a b (fun s y => ψ s y * |F.absDR 2 s y|) r := qsPaid.of_bound hab.le hr (cψ.mul (v 2).cont.abs) m₄
  have P₅ : qsPaid a b (fun s y => |dy ψ s y| * |qsQ F ε s y|) (r * ε) := qsPaid.of_bound hab.le hre (cdψ.abs.mul cq.abs) d₁
  have P₆ : qsPaid a b (fun s y => |dy ψ s y| * |F.absDR 1 s y|) (r * ε) := qsPaid.of_bound hab.le hre (cdψ.abs.mul (v 1).cont.abs) d₂
  constructor
  · refine (((P₁.add P₂).add P₃).add P₄).mono (fun s _ y => le_of_eq (by ring)) (by linarith)
  · refine (P₅.add P₆).mono (fun s _ y => le_of_eq (by ring)) (by linarith)

/-- The weight has the mass one at each time. -/
lemma bwPaidOne {D bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hψ : BackDensity D bs a b y₀ β ψ) : qsPaid a b ψ (b - a) := by
  refine qsPaid.of_bound hab (sub_nonneg.2 hab) hψ.smooth.continuousOn ?_
  calc
    _ ≤ ∫⁻ _s in Icc a b, 1 := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (ll_mass hψ hs).le
    _ = _ := by simp

lemma bwPrimitive_cont {a b : ℝ} {p : ℝ → ℝ → ℝ} (hab : a ≤ b) (hp : qsCont a b p) :
    qsCont a b (fun s y => ∫ x in (0 : ℝ)..y, p s x) := by
  let g : ℝ → ℝ → ℝ := qsExt a b p
  have hg : Continuous (Function.uncurry g) := by
    let e : ℝ × ℝ → ℝ × ℝ := fun z => (min (max z.1 a) b, z.2)
    have he : Continuous e := by unfold e; fun_prop
    have hm : MapsTo e univ (Icc a b ×ˢ (univ : Set ℝ)) := by
      intro z _
      exact ⟨⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩, mem_univ _⟩
    exact continuousOn_univ.mp (hp.comp he.continuousOn hm)
  have hc : Continuous (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..z.2, g z.1 x) := by
    have h : Continuous (Function.uncurry fun (z : ℝ × ℝ) (x : ℝ) => g z.1 x) :=
      hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_snd
  refine hc.continuousOn.congr ?_
  rintro ⟨s, y⟩ ⟨hs, _⟩
  simp only [Function.uncurry_apply_pair]
  apply intervalIntegral.integral_congr
  intro x _
  exact (qsExt_eq hs x).symm

end

end BecomesWavesAux

end DiffusionWaves
