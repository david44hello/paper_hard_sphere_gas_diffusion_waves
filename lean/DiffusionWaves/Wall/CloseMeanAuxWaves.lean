-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.GoodTimesAuxRigid

import Mathlib.Tactic

@[expose] public section

/-!
# Travelling waves on a half line

A finite sum of travelling waves with different speeds that is zero for large `x`, and whose terms vanish at `+∞`, has only terms that are zero for
large arguments.
-/

namespace DiffusionWaves.CloseMean

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.GoodTimesAux

open scoped ENNReal Topology

/-- A function that vanishes at `+∞`, seen from `Y` on. -/
def VanishR (g : ℝ → ℝ) (Y : ℝ) : Prop := ∀ ε > (0 : ℝ), volume {y : ℝ | Y < y ∧ ε < |g y|} < ⊤

lemma VanishR.mono {g : ℝ → ℝ} {Y Y' : ℝ} (h : VanishR g Y) (hY : Y ≤ Y') : VanishR g Y' := fun ε hε =>
  lt_of_le_of_lt (measure_mono (show {y : ℝ | Y' < y ∧ ε < |g y|} ⊆ {y : ℝ | Y < y ∧ ε < |g y|} from
    fun _ hy => ⟨hY.trans_lt hy.1, hy.2⟩)) (h ε hε)

private lemma half_shift_pos {g : ℝ → ℝ} (hg : Measurable g) {Y c : ℝ} (hv : VanishR g Y) (hc : 0 < c)
    (h : ∀ᵐ y : ℝ ∂volume, Y < y → g (y + c) = g y) : ∀ᵐ y : ℝ ∂volume, Y < y → g y = 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ y : ℝ ∂volume, Y < y → g (y + n * c) = g y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih, ae_add_right h (n * c)] with y h1 h2 hy
      have h3 : 0 ≤ (n : ℝ) * c := by positivity
      rw [← h1 hy, ← h2 (by linarith)]
      congr 1
      push_cast; ring
  have hS : ∀ ε > (0 : ℝ), ∀ M : ℕ, volume ({y : ℝ | Y < y ∧ ε < |g y|} ∩ Icc (-(M : ℝ)) M) = 0 := by
    intro ε hε M
    let S : Set ℝ := {y : ℝ | Y < y ∧ ε < |g y|}
    have hSm : MeasurableSet S := (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hg))
    have hfar : Tendsto (fun n : ℕ => volume (S ∩ Ici ((n : ℝ) * c - M))) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (μ := (volume : Measure ℝ)) (s := fun n : ℕ => S ∩ Ici ((n : ℝ) * c - M))
        (fun n => (hSm.inter measurableSet_Ici).nullMeasurableSet)
        (fun n m hnm => inter_subset_inter_right _ (Ici_subset_Ici.mpr (by
          have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
          nlinarith)))
        ⟨0, ((measure_mono inter_subset_left).trans_lt (hv ε hε)).ne⟩
      have h2 : ⋂ n : ℕ, S ∩ Ici ((n : ℝ) * c - M) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_iInter] at hy
        obtain ⟨n, hn⟩ := exists_nat_gt ((y + M) / c)
        have h3 := (hy n).2
        rw [div_lt_iff₀ hc] at hn
        simp only [mem_Ici] at h3
        linarith
      rw [h2, measure_empty] at h1
      exact h1
    have hle : ∀ n : ℕ, volume (S ∩ Icc (-(M : ℝ)) M) ≤ volume (S ∩ Ici ((n : ℝ) * c - M)) := by
      intro n
      have h1 := (measurePreserving_add_right (volume : Measure ℝ) (n * c)).measure_preimage
        (hSm.inter measurableSet_Ici : MeasurableSet (S ∩ Ici ((n : ℝ) * c - M))).nullMeasurableSet
      rw [← h1]
      refine measure_mono_ae ?_
      filter_upwards [hn n] with y hy hyS
      have h3 : 0 ≤ (n : ℝ) * c := by positivity
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change Y < y + n * c
        linarith [hyS.1.1]
      · change ε < |g (y + n * c)|
        rw [hy hyS.1.1]; exact hyS.1.2
      · change (n : ℝ) * c - M ≤ y + n * c
        linarith [hyS.2.1]
    exact le_antisymm (ge_of_tendsto' hfar hle) bot_le
  have h0 : volume {y : ℝ | ¬ (Y < y → g y = 0)} = 0 := by
    have hsub : {y : ℝ | ¬ (Y < y → g y = 0)} ⊆
        ⋃ k : ℕ, ⋃ M : ℕ, ({y : ℝ | Y < y ∧ (1 / ((k : ℝ) + 1)) < |g y|} ∩ Icc (-(M : ℝ)) M) := by
      intro y hy
      simp only [mem_setOf_eq, Classical.not_imp] at hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hy.2)
      obtain ⟨M, hM⟩ := exists_nat_ge |y|
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨M, ⟨hy.1, hk⟩, abs_le.mp hM⟩⟩
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]
    intro k
    rw [measure_iUnion_null_iff]
    exact fun M => hS _ (by positivity) M
  exact ae_iff.mpr h0

/-- A periodic function that vanishes at `+∞` is zero. -/
lemma half_shift {g : ℝ → ℝ} (hg : Measurable g) {Y c : ℝ} (hv : VanishR g Y) (hc : c ≠ 0)
    (h : ∀ᵐ y : ℝ ∂volume, Y < y → g (y + c) = g y) : ∀ᵐ y : ℝ ∂volume, Y < y → g y = 0 := by
  rcases lt_or_gt_of_ne hc with h1 | h1
  · refine half_shift_pos hg hv (neg_pos.mpr h1) ?_
    filter_upwards [ae_add_right h (-c)] with y hy hY
    rw [← hy (by linarith)]; congr 1; ring
  · exact half_shift_pos hg hv h1 h

lemma half_diff {g : ℝ → ℝ} (hg : Measurable g) {Y Y' c : ℝ} (hv : VanishR g Y) (h0 : Y ≤ Y') (h1 : Y ≤ Y' + c) :
    VanishR (fun y => g (y + c) - g y) Y' := by
  intro ε hε
  have hSm : MeasurableSet {y : ℝ | Y < y ∧ ε / 2 < |g y|} := (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hg))
  have h2 : volume ((fun y : ℝ => y + c) ⁻¹' {y : ℝ | Y < y ∧ ε / 2 < |g y|}) < ⊤ := by
    rw [(measurePreserving_add_right (volume : Measure ℝ) c).measure_preimage hSm.nullMeasurableSet]
    exact hv _ (by positivity)
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_)
    (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨h2, hv (ε / 2) (by positivity)⟩))
  obtain ⟨hy1, hy2⟩ := hy
  by_cases h : ε / 2 < |g y|
  · exact Or.inr ⟨h0.trans_lt hy1, h⟩
  · refine Or.inl ⟨?_, ?_⟩
    · change Y < y + c
      linarith
    · change ε / 2 < |g (y + c)|
      have h3 := abs_sub (g (y + c)) (g y)
      have h4 : ε < |g (y + c) - g y| := hy2
      linarith [not_lt.mp h]

/-- **Independence of travelling waves** on a half line. -/
theorem waves_half {A : ℝ} (hA : 0 ≤ A) : ∀ (n : ℕ) (τ₀ τ₁ X : ℝ), 0 ≤ τ₀ → τ₀ < τ₁ → τ₁ ≤ 1 → ∀ (α : Fin n → ℝ), Function.Injective α →
    (∀ i, |α i| ≤ A) → ∀ g : Fin n → ℝ → ℝ, (∀ i, Measurable (g i)) → (∀ i, VanishR (g i) X) →
    (∀ᵐ t : ℝ ∂volume, t ∈ Ioo τ₀ τ₁ → ∀ᵐ x : ℝ ∂volume, X < x → ∑ i, g i (x - t * α i) = 0) →
      ∀ i, ∀ᵐ y : ℝ ∂volume, X + 3 * n * A < y → g i y = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ i; exact i.elim0
  | succ n ih =>
    intro τ₀ τ₁ X h00 hτ h01 α hα hαA g hg hv hsum
    let l : ℝ := α (Fin.last n)
    let h : ℝ := (τ₁ - τ₀) / 2
    have hh : 0 < h := by unfold h; linarith
    have hh2 : h ≤ 1 / 2 := by unfold h; linarith
    have hl : |l| ≤ A := hαA _
    have hhl : |h * l| ≤ A := by
      rw [abs_mul, abs_of_pos hh]
      nlinarith [abs_nonneg l]
    have hdiff : ∀ i, |h * (l - α i)| ≤ A := fun i => by
      rw [abs_mul, abs_of_pos hh]
      have h1 : |l - α i| ≤ 2 * A := (abs_sub _ _).trans (by linarith [hαA i])
      nlinarith [abs_nonneg (l - α i)]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = X + A + 3 * n * A := ⟨_, rfl⟩
    have hnA : 0 ≤ 3 * (n : ℝ) * A := by positivity
    have hfirst : ∀ i : Fin n, ∀ᵐ y : ℝ ∂volume, Y < y → g i.castSucc y = 0 := by
      have h1 := ih τ₀ (τ₁ - h) (X + A) h00 (by unfold h; linarith) (by linarith) (fun i => α i.castSucc)
        (fun i j hij => Fin.castSucc_injective n (hα hij)) (fun i => hαA _)
        (fun i y => g i.castSucc (y + h * (l - α i.castSucc)) - g i.castSucc y)
        (fun i => ((hg _).comp (measurable_id.add_const _)).sub (hg _))
        (fun i => half_diff (hg _) (hv _) (by linarith) (by linarith [(abs_le.mp (hdiff i.castSucc)).1])) ?_
      · intro i
        have hne : h * (l - α i.castSucc) ≠ 0 := by
          refine mul_ne_zero hh.ne' (sub_ne_zero.mpr fun heq => ?_)
          exact (Fin.castSucc_lt_last i).ne' (hα heq)
        refine half_shift (hg _) ((hv _).mono (by linarith)) hne ?_
        filter_upwards [h1 i] with y hy hyY
        linarith [hy (by rw [← hY]; exact hyY)]
      · filter_upwards [hsum, ae_add_right hsum h] with t ht hth htI
        have h2 := ht ⟨htI.1, by linarith [htI.2]⟩
        have h3 := hth ⟨by linarith [htI.1], by linarith [htI.2]⟩
        filter_upwards [h2, ae_add_right h3 (h * l)] with x hx hxh hX
        replace hx := hx (by linarith)
        replace hxh := hxh (by linarith [(abs_le.mp hhl).1])
        rw [Fin.sum_univ_castSucc] at hx hxh
        have h4 : g (Fin.last n) (x + h * l - (t + h) * α (Fin.last n)) = g (Fin.last n) (x - t * α (Fin.last n)) := by
          congr 1; change x + h * l - (t + h) * l = x - t * l; ring
        rw [h4] at hxh
        rw [Finset.sum_sub_distrib]
        have h5 : ∑ i : Fin n, g i.castSucc (x - t * α i.castSucc + h * (l - α i.castSucc)) =
            ∑ i : Fin n, g i.castSucc (x + h * l - (t + h) * α i.castSucc) :=
          Finset.sum_congr rfl fun i _ => by congr 1; ring
        rw [h5]
        linarith
    intro i
    have hYi : ∀ y : ℝ, X + 3 * ((n + 1 : ℕ) : ℝ) * A < y → Y + 2 * A < y := fun y hy => by
      push_cast at hy; rw [hY]; linarith
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hpos : (volume : Measure ℝ) (Ioo τ₀ τ₁) ≠ 0 := by
        rw [Real.volume_Ioo]; simpa using hτ
      obtain ⟨t, htI, ht⟩ : ∃ t ∈ Ioo τ₀ τ₁, ∀ᵐ x : ℝ ∂volume, X < x → ∑ i, g i (x - t * α i) = 0 := by
        have h1 : ∃ᶠ t in ae (volume : Measure ℝ), t ∈ Ioo τ₀ τ₁ := frequently_ae_mem_iff.mpr hpos
        obtain ⟨t, h2, h3⟩ := (h1.and_eventually hsum).exists
        exact ⟨t, h2, h3 h2⟩
      have ht0 : 0 ≤ t := h00.trans htI.1.le
      have ht1 : t ≤ 1 := htI.2.le.trans h01
      have htα : ∀ i, |t * α i| ≤ A := fun i => by
        rw [abs_mul, abs_of_nonneg ht0]
        nlinarith [abs_nonneg (α i), hαA i]
      have h2 : ∀ᵐ x : ℝ ∂volume, Y + A < x → g (Fin.last n) (x - t * l) = 0 := by
        have h3 : ∀ᵐ x : ℝ ∂volume, ∀ i : Fin n, Y < x + -(t * α i.castSucc) → g i.castSucc (x + -(t * α i.castSucc)) = 0 :=
          ae_all_iff.mpr fun i => ae_add_right (hfirst i) _
        filter_upwards [ht, h3] with x hx hx3 hxY
        replace hx := hx (by rw [hY] at hxY; linarith)
        rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add] at hx
        · exact hx
        · intro i _
          rw [sub_eq_add_neg]; exact hx3 i (by linarith [(abs_le.mp (htα i.castSucc)).2])
      filter_upwards [ae_add_right h2 (t * l)] with y hy hyX
      have := hy (by linarith [hYi y hyX, (abs_le.mp (htα (Fin.last n))).1])
      rwa [add_sub_cancel_right] at this
    · filter_upwards [hfirst i] with y hy hyX
      exact hy (by linarith [hYi y hyX])

end DiffusionWaves.CloseMean
