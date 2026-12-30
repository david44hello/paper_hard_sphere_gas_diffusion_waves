-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Defs

public import DiffusionWaves.Fluid.QuietDefs

import Mathlib.Tactic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Interpolation at one time, and the zero of the mass coordinate
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma sq_pair {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (iu : Integrable fun x => u x ^ 2) (iv : Integrable fun x => v x ^ 2) :
    Integrable fun x => u x * v x := by
  refine (iu.add iv).mono' (hu.mul hv).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u x + v x), sq_nonneg (u x - v x), sq_nonneg (u x), sq_nonneg (v x)]

lemma young {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : 2 * (x * y) ≤ δ * x ^ 2 + δ⁻¹ * y ^ 2 := by
  have h : 0 ≤ δ⁻¹ * (δ * x - y) ^ 2 := by positivity
  have e : δ⁻¹ * (δ * x - y) ^ 2 = δ * x ^ 2 + δ⁻¹ * y ^ 2 - 2 * (x * y) := by field_simp; ring
  linarith

/-- The size at a point. -/
lemma sup_one {u v : ℝ → ℝ} (d : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) (iu : Integrable fun x => u x ^ 2) (iv : Integrable fun x => v x ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : u x ^ 2 ≤ δ * (∫ y, u y ^ 2) + δ⁻¹ * ∫ y, v y ^ 2 := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have ip := (sq_pair hu hv iu iv).const_mul 2
  have d2 : ∀ y ∈ Iic x, HasDerivAt (fun y => u y ^ 2) (2 * (u y * v y)) y := fun y _ => by
    have := (d y).pow 2
    refine this.congr_deriv ?_
    norm_num; ring
  have h0 := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic d2 ip.integrableOn iu.integrableOn
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto' d2 ip.integrableOn h0
  rw [sub_zero] at h1
  rw [← h1]
  have iw : Integrable fun y => δ * u y ^ 2 + δ⁻¹ * v y ^ 2 := (iu.const_mul δ).add (iv.const_mul δ⁻¹)
  calc _ ≤ ∫ y in Iic x, (δ * u y ^ 2 + δ⁻¹ * v y ^ 2) := integral_mono ip.integrableOn iw.integrableOn fun y => young hδ _ _
    _ ≤ ∫ y, (δ * u y ^ 2 + δ⁻¹ * v y ^ 2) := setIntegral_le_integral iw (Eventually.of_forall fun y => by simp only [Pi.zero_apply]; positivity)
    _ = _ := by rw [integral_add (iu.const_mul δ) (iv.const_mul δ⁻¹), integral_const_mul, integral_const_mul]

/-- The derivative of the first order between the ones of the orders zero and two. -/
lemma mid_one {u v w : ℝ → ℝ} (d : ∀ x, HasDerivAt u (v x) x) (d' : ∀ x, HasDerivAt v (w x) x) (hw : Continuous w) (iu : Integrable fun x => u x ^ 2)
    (iv : Integrable fun x => v x ^ 2) (iw : Integrable fun x => w x ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    (∫ y, v y ^ 2) ≤ δ * (∫ y, u y ^ 2) + δ⁻¹ * ∫ y, w y ^ 2 := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun x => (d' x).continuousAt
  have iuw := sq_pair hu hw iu iw
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := v) (u' := v) (v' := w) (fun x _ => d x) (fun x _ => d' x) iuw
    (sq_pair hv hv iv iv) (sq_pair hu hv iu iv)
  have iz : Integrable fun y => δ * u y ^ 2 + δ⁻¹ * w y ^ 2 := (iu.const_mul δ).add (iw.const_mul δ⁻¹)
  have n0 : 0 ≤ ∫ y, (δ * u y ^ 2 + δ⁻¹ * w y ^ 2) := integral_nonneg fun y => by positivity
  have h2 : ∫ y, -(2 * (u y * w y)) ≤ ∫ y, (δ * u y ^ 2 + δ⁻¹ * w y ^ 2) := integral_mono (iuw.const_mul 2).neg iz fun y => by
    have := young hδ (-u y) (w y)
    simp only
    rw [neg_sq] at this
    linarith
  have e : ∫ y, v y ^ 2 = ∫ y, v y * v y := integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  rw [integral_neg, integral_const_mul, h, ← e] at h2
  have e2 : ∫ y, (δ * u y ^ 2 + δ⁻¹ * w y ^ 2) = δ * (∫ y, u y ^ 2) + δ⁻¹ * ∫ y, w y ^ 2 := by
    rw [integral_add (iu.const_mul δ) (iw.const_mul δ⁻¹), integral_const_mul, integral_const_mul]
  rw [e2] at h2 n0
  linarith

/-! ### Several functions -/

lemma dyj_eq (k : ℝ → ℝ → ℝ) (t : ℝ) : ∀ j : ℕ, (dy^[j] k) t = deriv^[j] (k t)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← dyj_eq k t j]; rfl

section Tm

variable {J : Set ℝ} {k : ℝ → ℝ → ℝ} (h : Tame J k) {t : ℝ} (ht : t ∈ J)

include h ht

lemma tame_int (j : ℕ) : Integrable fun y => (dy^[j] k) t y ^ 2 := by
  obtain ⟨C, hC⟩ := h.2 0 j {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  exact (hC t rfl).1

lemma tame_cd (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) ((dy^[j] k) t) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (k t) := by
    have := h.1.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (t, x)).contDiffOn (s := univ) fun x _ => ⟨ht, mem_univ x⟩
    exact contDiffOn_univ.mp this
  rw [dyj_eq]
  exact h1.iterate_deriv j

lemma tame_d (j : ℕ) (y : ℝ) : HasDerivAt ((dy^[j] k) t) ((dy^[j + 1] k) t y) y := by
  have := ((tame_cd h ht j).differentiable (by simp) y).hasDerivAt
  rw [Function.iterate_succ_apply']
  exact this

end Tm

/-- The sum of the absolute values of the derivatives of several functions. -/
noncomputable def sA {n : ℕ} (K : Fin n → ℝ → ℝ → ℝ) (j : ℕ) (t y : ℝ) : ℝ := ∑ i, |(dy^[j] (K i)) t y|

section Sev

variable {n : ℕ} {K : Fin n → ℝ → ℝ → ℝ} {J : Set ℝ} (h : ∀ i, Tame J (K i)) {t : ℝ} (ht : t ∈ J)

include h ht

lemma sA_int (j : ℕ) : Integrable fun y => sA K j t y ^ 2 := by
  have i1 : Integrable fun y => (n : ℝ) * ∑ i, (dy^[j] (K i)) t y ^ 2 := (integrable_finsetSum _ fun i _ => tame_int (h i) ht j).const_mul _
  have c1 : Continuous fun y => sA K j t y := continuous_finsetSum _ fun i _ => (tame_cd (h i) ht j).continuous.abs
  refine i1.mono' (c1.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |(dy^[j] (K i)) t y|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h3
  exact h3

lemma sA_each (j : ℕ) (i : Fin n) : (∫ y, (dy^[j] (K i)) t y ^ 2) ≤ sq (sA K j) t := by
  refine integral_mono (tame_int (h i) ht j) (sA_int h ht j) fun y => ?_
  simp only
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Finset.single_le_sum (f := fun i => |(dy^[j] (K i)) t y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) 2

lemma sA_sup {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : sA K 1 t y ^ 2 ≤ (n : ℝ) ^ 2 * (δ * sq (sA K 1) t + δ⁻¹ * sq (sA K 2) t) := by
  have h1 : ∀ i, |(dy^[1] (K i)) t y| ^ 2 ≤ δ * sq (sA K 1) t + δ⁻¹ * sq (sA K 2) t := fun i => by
    rw [sq_abs]
    refine (sup_one (tame_d (h i) ht 1) (tame_cd (h i) ht 2).continuous (tame_int (h i) ht 1) (tame_int (h i) ht 2) hδ y).trans ?_
    gcongr
    · exact sA_each h ht 1 i
    · exact sA_each h ht 2 i
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |(dy^[1] (K i)) t y|)
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  calc _ ≤ (n : ℝ) * ∑ i, |(dy^[1] (K i)) t y| ^ 2 := h3
    _ ≤ (n : ℝ) * ∑ _i : Fin n, (δ * sq (sA K 1) t + δ⁻¹ * sq (sA K 2) t) := by gcongr with i; exact h1 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma sA_mid {δ : ℝ} (hδ : 0 < δ) : sq (sA K 1) t ≤ (n : ℝ) ^ 2 * (δ * sq (sA K 0) t + δ⁻¹ * sq (sA K 2) t) := by
  have h1 : ∀ i, (∫ y, (dy^[1] (K i)) t y ^ 2) ≤ δ * sq (sA K 0) t + δ⁻¹ * sq (sA K 2) t := fun i => by
    refine (mid_one (tame_d (h i) ht 0) (tame_d (h i) ht 1) (tame_cd (h i) ht 2).continuous (tame_int (h i) ht 0) (tame_int (h i) ht 1)
      (tame_int (h i) ht 2) hδ).trans ?_
    gcongr
    · exact sA_each h ht 0 i
    · exact sA_each h ht 2 i
  have i1 : Integrable fun y => (n : ℝ) * ∑ i, (dy^[1] (K i)) t y ^ 2 := (integrable_finsetSum _ fun i _ => tame_int (h i) ht 1).const_mul _
  calc _ ≤ ∫ y, (n : ℝ) * ∑ i, (dy^[1] (K i)) t y ^ 2 := integral_mono (sA_int h ht 1) i1 fun y => by
        have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |(dy^[1] (K i)) t y|)
        simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h3
        exact h3
    _ = (n : ℝ) * ∑ i, ∫ y, (dy^[1] (K i)) t y ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => tame_int (h i) ht 1]
    _ ≤ (n : ℝ) * ∑ _i : Fin n, (δ * sq (sA K 0) t + δ⁻¹ * sq (sA K 2) t) := by gcongr with i; exact h1 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Sev

/-- The size of the first derivatives of a flow. -/
lemma flow_sup {P : FluidPar} {F : Flow} {J : Set ℝ} (h : F.Solves P J) {t : ℝ} (ht : t ∈ J) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    F.absDU 1 t y ^ 2 ≤ 25 * (δ * sq (F.absDU 1) t + δ⁻¹ * sq (F.absDU 2) t) := by
  have e : ∀ j, F.absDU j = sA ![F.p', F.u, F.w₁, F.w₂, F.S] j := fun j => by
    funext t y
    unfold Flow.absDU sA
    rw [Fin.sum_univ_five]; rfl
  have hK : ∀ i, Tame J (![F.p', F.u, F.w₁, F.w₂, F.S] i) := fun i => by
    fin_cases i
    exacts [h.tame_p, h.tame_u, h.tame_w₁, h.tame_w₂, h.tame_S]
  have := sA_sup hK ht hδ y
  rw [e, e]
  refine this.trans (le_of_eq ?_)
  norm_num

/-- The first derivatives of the errors. -/
lemma flow_mid {P : FluidPar} {F : Flow} {J : Set ℝ} (h : F.Solves P J) {t : ℝ} (ht : t ∈ J) {δ : ℝ} (hδ : 0 < δ) :
    sq (F.absDR 1) t ≤ 16 * (δ * sq (F.absDR 0) t + δ⁻¹ * sq (F.absDR 2) t) := by
  have e : ∀ j, F.absDR j = sA ![F.Ru, F.R₁, F.R₂, F.RS] j := fun j => by
    funext t y
    unfold Flow.absDR sA
    rw [Fin.sum_univ_four]; rfl
  have hK : ∀ i, Tame J (![F.Ru, F.R₁, F.R₂, F.RS] i) := fun i => by
    fin_cases i
    exacts [h.tame_Ru, h.tame_R₁, h.tame_R₂, h.tame_RS]
  have := sA_mid hK ht hδ
  rw [e, e, e]
  refine this.trans (le_of_eq ?_)
  norm_num

/-! ### The zero of the mass coordinate -/

lemma dy_shift {k k' : ℝ → ℝ → ℝ} {s c : ℝ} (h : ∀ y, k s y = k' s (y + c)) (j : ℕ) (y : ℝ) : (dy^[j] k) s y = (dy^[j] k') s (y + c) := by
  rw [dyj_eq, dyj_eq, show k s = fun y => k' s (y + c) from funext h]
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', show deriv^[j] (fun y => k' s (y + c)) = fun y => deriv^[j] (k' s) (y + c) from funext ih,
      deriv_comp_add_const]

open Classical in
lemma choose_congr {A B : ℝ → Prop} (h : A = B) :
    (if h : ∃ x, A x then h.choose else Classical.arbitrary ℝ) = if h : ∃ x, B x then h.choose else Classical.arbitrary ℝ := by
  subst h; rfl

/-- Another zero of the mass coordinate shifts the flow at each time. -/
lemma gas_shift (V : FluidPar) (ts ts' : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) : ∃ c : ℝ, (∀ y, (gasFlow V ts f).absU s y = (gasFlow V ts' f).absU s (y + c)) ∧
    (∀ j y, (gasFlow V ts f).absDU j s y = (gasFlow V ts' f).absDU j s (y + c)) ∧
    ∀ j y, (gasFlow V ts f).absDR j s y = (gasFlow V ts' f).absDR j s (y + c) := by
  set c := (∫ r in ts..s, massFlux (fun v => moll f r (0, v))) - ∫ r in ts'..s, massFlux (fun v => moll f r (0, v)) with hc
  have e1 : ∀ x, massY ts f s x = massY ts' f s x - c := fun x => by unfold massY; rw [hc]; ring
  have e2 : ∀ y, posX ts f s y = posX ts' f s (y + c) := fun y => by
    unfold posX Function.invFun
    have e3 : ∀ x, (massY ts f s x = y) = (massY ts' f s x = y + c) := fun x => by rw [e1]; exact propext sub_eq_iff_eq_add
    exact choose_congr (A := fun x => massY ts f s x = y) (B := fun x => massY ts' f s x = y + c) (funext e3)
  have e4
 : ∀ y, gasAt ts f s y = gasAt ts' f s (y + c) := fun y => by funext v; unfold gasAt; rw [e2]
  have hu : ∀ i : Fin 3, ∀ j y, (dy^[j] fun t y => meanV (gasAt ts f t y) i) s y = (dy^[j] fun t y => meanV (gasAt ts' f t y) i) s (y + c) := fun i =>
    dy_shift fun y => by simp only [e4]
  have hS : ∀ j y, (dy^[j] (gasFlow V ts f).S) s y = (dy^[j] (gasFlow V ts' f).S) s (y + c) := dy_shift fun y => by simp only [gasFlow, e4]
  have hp : ∀ j y, (dy^[j] (gasFlow V ts f).p) s y = (dy^[j] (gasFlow V ts' f).p) s (y + c) := dy_shift fun y => by simp only [gasFlow, e4]
  have hp' : ∀ j y, (dy^[j] (gasFlow V ts f).p') s y = (dy^[j] (gasFlow V ts' f).p') s (y + c) := dy_shift fun y => by simp only [Flow.p', gasFlow, e4]
  have du : ∀ (i : Fin 3) y, dy (fun t y => meanV (gasAt ts f t y) i) s y = dy (fun t y => meanV (gasAt ts' f t y) i) s (y + c) := fun i y => hu i 1 y
  have hR0 : ∀ j y, (dy^[j] (gasFlow V ts f).Ru) s y = (dy^[j] (gasFlow V ts' f).Ru) s (y + c) := dy_shift fun y => by simp only [gasFlow, e4, du]
  have hR1 : ∀ j y, (dy^[j] (gasFlow V ts f).R₁) s y = (dy^[j] (gasFlow V ts' f).R₁) s (y + c) := dy_shift fun y => by simp only [gasFlow, e4, du]
  have hR2 : ∀ j y, (dy^[j] (gasFlow V ts f).R₂) s y = (dy^[j] (gasFlow V ts' f).R₂) s (y + c) := dy_shift fun y => by simp only [gasFlow, e4, du]
  have hR3 : ∀ j y, (dy^[j] (gasFlow V ts f).RS) s y = (dy^[j] (gasFlow V ts' f).RS) s (y + c) := dy_shift fun y => by
    have h1 := hS 1 y
    have h2 := hp 1 y
    simp only [Function.iterate_one, gasFlow] at h1 h2
    simp only [gasFlow, h1, h2, e4]
  refine ⟨c, fun y => ?_, fun j y => ?_, fun j y => ?_⟩
  · have h0 := hp' 0 y
    have h1 := hS 0 y
    have h2 := hu 0 0 y
    have h3 := hu 1 0 y
    have h4 := hu 2 0 y
    simp only [Function.iterate_zero, id] at h0 h1 h2 h3 h4
    unfold Flow.absU
    rw [h0, h1, show (gasFlow V ts f).u s y = (gasFlow V ts' f).u s (y + c) from h2, show (gasFlow V ts f).w₁ s y = (gasFlow V ts' f).w₁ s (y + c) from h3,
      show (gasFlow V ts f).w₂ s y = (gasFlow V ts' f).w₂ s (y + c) from h4]
  · unfold Flow.absDU
    rw [hp', hS, show (dy^[j] (gasFlow V ts f).u) s y = (dy^[j] (gasFlow V ts' f).u) s (y + c) from hu 0 j y,
      show (dy^[j] (gasFlow V ts f).w₁) s y = (dy^[j] (gasFlow V ts' f).w₁) s (y + c) from hu 1 j y,
      show (dy^[j] (gasFlow V ts f).w₂) s y = (dy^[j] (gasFlow V ts' f).w₂) s (y + c) from hu 2 j y]
  · unfold Flow.absDR
    rw [hR0, hR1, hR2, hR3]

lemma sq_shift {k k' : ℝ → ℝ → ℝ} {s c : ℝ} (h : ∀ y, k s y = k' s (y + c)) : sq k s = sq k' s := by
  unfold sq
  simp only [h]
  exact integral_add_right_eq_self (fun y => k' s y ^ 2) c

/-- An integral from the integral in `[0, ∞]`. -/
lemma int_of_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} (h0 : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B) : ∫ x, F x ∂μ ≤ B := by
  by_cases hi : Integrable F μ
  · rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)]
    exact h
  · rw [integral_undef hi]; exact hB

end DiffusionWaves.GQ
