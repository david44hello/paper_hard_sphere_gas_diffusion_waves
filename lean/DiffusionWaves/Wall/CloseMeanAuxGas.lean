-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Growth
public import DiffusionWaves.Wall.UniformBound
public import DiffusionWaves.Wall.Global

public import DiffusionWaves.Wall.CloseMeanAuxSeq

public import GasFollowsEuler.Steps.GoodTimesAuxMeans

import Mathlib.Tactic

@[expose] public section

/-!
# The gas above the wall in a small box

A solution above the wall, seen from the point `x₀ ≥ 0` in the time interval `[τ - l, τ]`, in the variables `(τ - l + l t, x₀ + l x)`. Only `x > 0` is
seen, so the wall does not matter.
-/

namespace DiffusionWaves.CloseMean

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.GoodTimesAux

open scoped ENNReal Topology

/-! ### The change of the variables -/

lemma line_emb {l : ℝ} (hl : 0 < l) (a : ℝ) : MeasurableEmbedding (fun x : ℝ => a + l * x) :=
  (measurableEmbedding_addLeft a).comp (measurableEmbedding_mulLeft₀ hl.ne')

lemma line_mp {l : ℝ} (hl : 0 < l) (a : ℝ) :
    MeasurePreserving (fun x : ℝ => a + l * x) volume (ENNReal.ofReal l⁻¹ • (volume : Measure ℝ)) := by
  have hm : Measurable (fun x : ℝ => a + l * x) := by fun_prop
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Measure.smul_apply, smul_eq_mul]
  have h1 : (fun x : ℝ => a + l * x) ⁻¹' S = (fun x : ℝ => l * x) ⁻¹' ((fun x : ℝ => a + x) ⁻¹' S) := rfl
  rw [h1, Real.volume_preimage_mul_left hl.ne', measure_preimage_add, abs_of_pos (inv_pos.mpr hl)]

lemma line_int {l : ℝ} (hl : 0 < l) (a : ℝ) (F : ℝ → ℝ≥0∞) : (∫⁻ x : ℝ, F (a + l * x)) = ENNReal.ofReal l⁻¹ * ∫⁻ x : ℝ, F x := by
  rw [(line_mp hl a).lintegral_comp_emb (line_emb hl a), lintegral_smul_measure, smul_eq_mul]

lemma time_int {l : ℝ} (hl : 0 < l) (τ : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in Icc (0 : ℝ) 1, F (τ - l + l * s)) = ENNReal.ofReal l⁻¹ * ∫⁻ r in Icc (τ - l) τ, F r := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← line_int hl (τ - l)]
  refine lintegral_congr fun s => ?_
  have h1 : s ∈ Icc (0 : ℝ) 1 ↔ τ - l + l * s ∈ Icc (τ - l) τ := by
    simp only [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by by_contra hc; nlinarith [not_le.mp hc], by by_contra hc; nlinarith [not_le.mp hc]⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hs, indicator_of_mem (h1.mp hs)]
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (h1.mpr h))]

/-- The change of the space variable. -/
def scal (x₀ l : ℝ) (z : Phase) : Phase := (x₀ + l * z.1, z.2)

lemma scal_meas (x₀ l : ℝ) : Measurable (scal x₀ l) :=
  ((measurable_fst.const_mul l).const_add x₀).prodMk measurable_snd

lemma scal_mp {l : ℝ} (hl : 0 < l) (x₀ : ℝ) :
    MeasurePreserving (scal x₀ l) (volume : Measure Phase) (ENNReal.ofReal l⁻¹ • (volume : Measure Phase)) := by
  have h := (line_mp hl x₀).prod (MeasurePreserving.id (volume : Measure Vec3))
  rw [Measure.prod_smul_left] at h
  exact h

lemma scal_int {l : ℝ} (hl : 0 < l) (x₀ : ℝ) {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Phase, F (scal x₀ l z)) = ENNReal.ofReal l⁻¹ * ∫⁻ z : Phase, F z := by
  rw [(scal_mp hl x₀).lintegral_comp hF, lintegral_smul_measure, smul_eq_mul]

lemma scal_ae {l : ℝ} (hl : 0 < l) (x₀ : ℝ) {P : Phase → Prop} (h : ∀ᵐ z : Phase ∂volume, P z) : ∀ᵐ z : Phase ∂volume, P (scal x₀ l z) :=
  (scal_mp hl x₀).quasiMeasurePreserving.ae (Measure.ae_smul_measure h _)

/-- The solution in the new variables, for `x > 0`. -/
noncomputable def cut (f : ℝ → Phase → ℝ) (τ l x₀ : ℝ) (t : ℝ) (z : Phase) : ℝ :=
  if 0 < z.1 then max (f (τ - l + l * t) (scal x₀ l z)) 0 else 0

lemma cut_nonneg (f : ℝ → Phase → ℝ) (τ l x₀ t : ℝ) (z : Phase) : 0 ≤ cut f τ l x₀ t z := by
  unfold cut
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma cut_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (τ l x₀ : ℝ) : Measurable (Function.uncurry (cut f τ l x₀)) := by
  have h1 : Measurable (fun q : ℝ × Phase => (τ - l + l * q.1, scal x₀ l q.2)) :=
    ((measurable_fst.const_mul l).const_add (τ - l)).prodMk ((scal_meas x₀ l).comp measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst) ((hf.comp h1).max measurable_const) measurable_const

lemma Q_zero (v : Vec3) : Q (fun _ => 0) v = 0 := by simp [Q, Qplus, nu]

lemma entProd_zero : entProd (fun _ => 0) = 0 := by simp [entProd, dissipTerm]

lemma cut_below (f : ℝ → Phase → ℝ) (τ l x₀ t : ℝ) {x : ℝ} (hx : ¬ 0 < x) : (fun v : Vec3 => cut f τ l x₀ t (x, v)) = fun _ => 0 := by
  funext v; simp [cut, hx]

lemma cut_Qat_below (f : ℝ → Phase → ℝ) (τ l x₀ t : ℝ) {z : Phase} (hz : ¬ 0 < z.1) : Qat (cut f τ l x₀) t z = 0 := by
  unfold Qat
  rw [cut_below f τ l x₀ t hz, Q_zero]

section OneSolution

variable {p α ρ θ W τ l x₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma time_mem (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : τ - l + l * t ∈ Ici (0 : ℝ) := by
  have : 0 ≤ l * t := mul_nonneg hl.le ht.1
  exact mem_Ici.mpr (by linarith)

lemma cut_eq (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : Phase} (hz : 0 < z.1) : cut f τ l x₀ t z = f (τ - l + l * t) (scal x₀ l z) := by
  unfold cut
  rw [if_pos hz]
  exact max_eq_left (hf.nonneg _ (time_mem hl1 hl hτ ht) _)

lemma cut_above (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : 0 < x) : (fun v : Vec3 => cut f τ l x₀ t (x, v)) = fun v => f (τ - l + l * t) (x₀ + l * x, v) := by
  funext v
  exact cut_eq hf hl1 hl hτ ht (z := (x, v)) hx

lemma cut_Qat (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : Phase} (hz : 0 < z.1) : Qat (cut f τ l x₀) t z = Qat f (τ - l + l * t) (scal x₀ l z) := by
  unfold Qat
  rw [cut_above hf hl1 hl hτ ht hz]
  rfl

lemma cut_bound (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) (hx₀ : 0 ≤ x₀) (hW0 : 0 ≤ W)
    (hW : ∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * cut f τ l x₀ t z ≤ W := by
  have hr := time_mem hl1 hl hτ ht
  filter_upwards [scal_ae hl x₀ (norm_ae hW0 (hW _ hr))] with z hz
  by_cases hx : 0 < z.1
  · have h1 := hz (show 0 < x₀ + l * z.1 by have := mul_pos hl hx; linarith)
    rw [cut_eq hf hl1 hl hτ ht hx]
    rwa [abs_of_nonneg (hf.nonneg _ hr _)] at h1
  · unfold cut
    rw [if_neg hx, mul_zero]
    exact hW0

lemma cut_path (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) (hx₀ : 0 ≤ x₀) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, 0 < (sh t z).1 → 0 < (sh t' z).1 →
      ENNReal.ofReal |cut f τ l x₀ t (sh t z) - cut f τ l x₀ t' (sh t' z)| ≤
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |Qat (cut f τ l x₀) s (sh s z)| := by
  filter_upwards [scal_ae hl x₀ (ae_sh (-(τ - l)) hf.mild)] with z hz
  have hconv : ∀ a b c v x : ℝ, a < b → b < c → 0 < x + a * v → 0 < x + c * v → 0 < x + b * v := by
    intro a b c v x h1 h2 h3 h4
    rcases le_total 0 v with hv | hv
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) hv]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (neg_nonneg.mpr hv)]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t ≤ t' → 0 < (sh t z).1 → 0 < (sh t' z).1 →
      ENNReal.ofReal |cut f τ l x₀ t' (sh t' z) - cut f τ l x₀ t (sh t z)| ≤
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |Qat (cut f τ l x₀) s (sh s z)| := by
    intro t ht t' ht' htt h1 h2
    obtain ⟨y, hy⟩ : ∃ y : Phase, y = sh (-(τ - l)) (scal x₀ l z) := ⟨_, rfl⟩
    have hy2 : y.2 = z.2 := by rw [hy]; rfl
    have hpos : ∀ s : ℝ, y.1 + (τ - l + l * s) * z.2 0 = x₀ + l * (sh s z).1 := fun s => by
      rw [hy]; simp only [sh, scal]; ring
    have hlt : ∀ s : ℝ, 0 < (sh s z).1 → 0 < y.1 + (τ - l + l * s) * z.2 0 := fun s hs => by
      rw [hpos]; have := mul_pos hl hs; linarith
    rw [← hy] at hz
    have hz' := hz (τ - l + l * t) (time_mem hl1 hl hτ ht) (τ - l + l * t') (time_mem hl1 hl hτ ht')
      (by nlinarith) (fun r hr => by
        rw [hy2]
        exact hconv _ _ _ _ _ hr.1 hr.2 (hlt t h1) (hlt t' h2)) (by rw [hy2]; exact (hlt t h1).le) (by rw [hy2]; exact (hlt t' h2).le)
    have he := hz'.2
    rw [hy2] at he
    let D : ℝ → ℝ := fun r => Q (fun w => f r (y.1 + r * z.2 0, w)) z.2
    have hD : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (sh s z).1 → D (τ - l + l * s) = Qat (cut f τ l x₀) s (sh s z) := by
      intro s hs hs0
      rw [cut_Qat hf hl1 hl hτ hs hs0]
      simp only [D, Qat]
      rw [hpos]
      rfl
    have hval : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (sh s z).1 → f (τ - l + l * s) (y.1 + (τ - l + l * s) * z.2 0, z.2) = cut f τ l x₀ s (sh s z) := by
      intro s hs hs0
      rw [cut_eq hf hl1 hl hτ hs hs0, hpos]
      rfl
    rw [hval t ht h1, hval t' ht' h2] at he
    have hsub : (∫ r in (τ - l + l * t)..(τ - l + l * t'), D r) = l * ∫ s in t..t', D (τ - l + l * s) := by
      have := intervalIntegral.smul_integral_comp_add_mul (a := t) (b := t') D l (τ - l)
      rw [← this, smul_eq_mul]
    have hin : ∀ s ∈ Ioc t t', s ∈ Icc (0 : ℝ) 1 ∧ 0 < (sh s z).1 := fun s hs => by
      refine ⟨⟨ht.1.trans hs.1.le, hs.2.trans ht'.2⟩, ?_⟩
      rcases hs.2.eq_or_lt with h3 | h3
      · rw [h3]; exact h2
      · exact hconv _ _ _ _ _ hs.1 h3 h1 h2
    calc ENNReal.ofReal |cut f τ l x₀ t' (sh t' z) - cut f τ l x₀ t (sh t z)|
        = ENNReal.ofReal |l * ∫ s in t..t', D (τ - l + l * s)| := by
          rw [← hsub, he, add_sub_cancel_left]
      _ ≤ ENNReal.ofReal |∫ s in t..t', D (τ - l + l * s)| := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul, abs_of_pos hl]
          exact mul_le_of_le_one_left (abs_nonneg _) hl1
      _ = ‖∫ s in Ioc t t', D (τ - l + l * s)‖ₑ := by
          rw [← Real.enorm_eq_ofReal_abs, intervalIntegral.integral_of_le htt]
      _ ≤ ∫⁻ s in Ioc t t', ‖D (τ - l + l * s)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ s in Ioc t t', ENNReal.ofReal |Qat (cut f τ l x₀) s (sh s z)| := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          rw [Real.enorm_eq_ofReal_abs, hD s (hin s hs).1 (hin s hs).2]
      _ ≤ _ := lintegral_mono_set fun s hs => (hin s hs).1
  intro t ht t' ht' h1 h2
  rcases le_total t t' with h | h
  · rw [abs_sub_comm]; exact key t ht t' ht' h h1 h2
  · exact key t' ht' t ht h h2 h1

lemma cut_diss (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) (hx₀ : 0 ≤ x₀) :
    (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x : ℝ, entProd (fun v => cut f τ l x₀ s (x, v))) ≤
      ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l⁻¹ * wallProd f (τ - 1) τ) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, (∫⁻ x : ℝ, entProd (fun v => cut f τ l x₀ s (x, v))) ≤
      ENNReal.ofReal l⁻¹ * ∫⁻ x in Ioi (0 : ℝ), entProd (fun v => f (τ - l + l * s) (x, v)) := by
    intro s hs
    rw [← lintegral_indicator measurableSet_Ioi, ← line_int hl x₀]
    refine lintegral_mono fun x => ?_
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x₀ + l * x ∈ Ioi (0 : ℝ) from by have := mul_pos hl hx; exact mem_Ioi.mpr (by linarith)),
        cut_above hf hl1 hl hτ hs hx]
    · rw [cut_below f τ l x₀ s hx, entProd_zero]
      exact bot_le
  refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    time_int hl τ (fun r => ∫⁻ x in Ioi (0 : ℝ), entProd (fun v => f r (x, v)))]
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  exact lintegral_mono_set (Icc_subset_Icc_left (by linarith))

lemma cut_ent (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) (hx₀ : 0 ≤ x₀) {h : ℝ}
    (hent : ∀ t ≥ 0, mirrorEnt (f t) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫⁻ z in Ioi (0 : ℝ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (relDensity (cut f τ l x₀ t z) (maxwellian ρ 0 θ z.2))) ≤
      ENNReal.ofReal l⁻¹ * ENNReal.ofReal h := by
  have hr := time_mem hl1 hl hτ ht
  have ha : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set Vec3)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (f (τ - l + l * t) z) (eqGas ρ 0 θ z))) :=
    (measurable_relDensity.comp ((meas_f_time hf.meas _).prodMk (eqGas_meas ρ θ))).ennreal_ofReal
  refine le_trans ?_ (mul_le_mul_right (hent _ hr) _)
  unfold mirrorEnt
  rw [← lintegral_indicator ha, ← scal_int hl x₀ (hm.indicator ha), ← lintegral_indicator hS]
  refine lintegral_mono fun z => ?_
  by_cases hz : 0 < z.1
  · rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Vec3) from ⟨hz, mem_univ _⟩),
      indicator_of_mem (show scal x₀ l z ∈ aboveMirror from by
        have := mul_pos hl hz
        change 0 < x₀ + l * z.1
        linarith), cut_eq hf hl1 hl hτ ht hz]
    exact le_rfl
  · rw [indicator_of_notMem (show z ∉ Ioi (0 : ℝ) ×ˢ (univ : Set Vec3) from fun h => hz h.1)]
    exact bot_le

lemma cut_coll (hp : 6 < p) (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (hl1 : l ≤ 1) (hl : 0 < l) (hτ : 1 ≤ τ) (hx₀ : 0 ≤ x₀) (hW0 : 0 ≤ W)
    (hW : ∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W) {L ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hL : L ≤ ℓ) :
    (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (cut f τ l x₀) s z|) ≤
      ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l⁻¹ * stripImbalance ℓ 0 f (τ - l) τ x₀ 0) := by
  let J : ℝ → ℝ → ℝ≥0∞ := fun r x => ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ * |f r (x, vPost v w σ.1) * f r (x, wPost v w σ.1) - f r (x, v) * f r (x, w)|) ∂sphereProb
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, (∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (cut f τ l x₀) s z|) ≤
      ENNReal.ofReal l⁻¹ * ∫⁻ x in Icc x₀ (x₀ + 2 * ℓ), J (τ - l + l * s) x := by
    intro s hs
    have hr := time_mem hl1 hl hτ hs
    obtain ⟨r, hrd⟩ : ∃ r, r = τ - l + l * s := ⟨_, rfl⟩
    rw [← hrd] at hr ⊢
    let S : Set Phase := {z : Phase | 0 < z.1} ∩ (Icc x₀ (x₀ + 2 * ℓ) ×ˢ (univ : Set Vec3))
    have hSm : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_Icc.prod MeasurableSet.univ)
    have hE : MeasurableSet (Icc (-L) L ×ˢ (univ : Set Vec3)) := measurableSet_Icc.prod MeasurableSet.univ
    let K : Phase → ℝ≥0∞ := S.indicator (fun z => ENNReal.ofReal |Qat f r z|)
    have hK : Measurable K := (Qat_meas_time hf.meas r).indicator hSm
    have h2 : (∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (cut f τ l x₀) s z|) ≤ ∫⁻ z, K (scal x₀ l z) := by
      rw [← lintegral_indicator hE]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ Icc (-L) L ×ˢ (univ : Set Vec3)
      · rw [indicator_of_mem hz]
        by_cases hx : 0 < z.1
        · have h3 := mul_pos hl hx
          have h4 : l * z.1 ≤ 2 * ℓ := by nlinarith [hz.1.2]
          have h5 : scal x₀ l z ∈ S := ⟨show 0 < x₀ + l * z.1 by linarith, ⟨show x₀ ≤ x₀ + l * z.1 by linarith,
            show x₀ + l * z.1 ≤ x₀ + 2 * ℓ by linarith⟩, mem_univ _⟩
          have h6 : K (scal x₀ l z) = ENNReal.ofReal |Qat f r (scal x₀ l z)| := indicator_of_mem h5 _
          rw [h6, cut_Qat hf hl1 hl hτ hs hx, hrd]
        · rw [cut_Qat_below f τ l x₀ s hx, abs_zero, ENNReal.ofReal_zero]
          exact bot_le
      · rw [indicator_of_notMem hz]; exact bot_le
    refine h2.trans ?_
    rw [scal_int hl x₀ hK]
    refine mul_le_mul_right ?_ _
    rw [Measure.volume_eq_prod, lintegral_prod _ hK.aemeasurable, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono_ae ?_
    filter_upwards [wall_slices hW0 (hW r hr)] with x hx
    by_cases hxS : 0 < x ∧ x ∈ Icc x₀ (x₀ + 2 * ℓ)
    · rw [indicator_of_mem hxS.2]
      have h3 : ∀ v : Vec3, K (x, v) = ENNReal.ofReal |Q (fun w => f r (x, w)) v| := fun v =>
        indicator_of_mem (show (x, v) ∈ S from ⟨hxS.1, hxS.2, mem_univ _⟩) _
      simp_rw [h3]
      exact lintegral_abs_Q_slice_le (g := fun v => f r (x, v)) hp hW0 (meas_f_slice hf.meas r x) (fun v => hf.nonneg r hr _) (hx hxS.1)
    · have h3 : ∀ v : Vec3, K (x, v) = 0 := fun v => indicator_of_notMem (show (x, v) ∉ S from fun h => hxS ⟨h.1, h.2.1⟩) _
      simp_rw [h3]
      rw [lintegral_zero]
      exact bot_le
  refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time_int hl τ (fun r => ∫⁻ x in Icc x₀ (x₀ + 2 * ℓ), J r x)]
  refine mul_le_mul_right (mul_le_mul_right (le_of_eq ?_) _) _
  unfold stripImbalance
  simp only [zero_mul, add_zero]
  rfl

end OneSolution

/-- The sequence in the small boxes. -/
theorem cut_seq {p ρ θ h l W P : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) (hl1 : l ≤ 1) (hl : 0 < l) (hW0 : 0 ≤ W)
    {α τ x₀ : ℕ → ℝ} {f : ℕ → ℝ → Phase → ℝ} {f₀ : ℕ → Phase → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hf : ∀ n, InClass p (α n) ρ θ P h (Ici 0) (f n) (f₀ n)) (hτ : ∀ n, 1 ≤ τ n) (hx₀ : ∀ n, 0 ≤ x₀ n)
    (hW : ∀ n, ∀ t ≥ 0, mirrorNorm p (f n t) ≤ ENNReal.ofReal W)
    (hD : Tendsto (fun n => wallProd (f n) (τ n - 1) (τ n)) atTop (𝓝 0)) : HalfSeq p W (fun n => cut (f n) (τ n) l (x₀ n)) := by
  refine ⟨fun n => cut_meas (hf n).sol.meas _ _ _, fun n t z => cut_nonneg _ _ _ _ _ _,
    fun n t ht => cut_bound (hf n).sol hl1 hl (hτ n) (hx₀ n) hW0 (hW n) ht, fun n => cut_path (hf n).sol hl1 hl (hτ n) (hx₀ n), fun L => ?_, ?_⟩
  · obtain ⟨C, hC, hcoll, -⟩ := wall_collisions hp hρ hθ hh (le_max_left 1 L)
    have hbd : ∀ n, (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (cut (f n) (τ n) l (x₀ n)) s z|) ≤
        ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l⁻¹ *
          (ENNReal.ofReal C * (ENNReal.ofReal 2 * wallProd (f n) (τ n - 1) (τ n)) ^ (1 / 2 : ℝ))) := by
      intro n
      refine (cut_coll hp (hf n).sol hl1 hl (hτ n) (hx₀ n) hW0 (hW n) (le_max_left 1 L) (le_max_right 1 L)).trans ?_
      refine mul_le_mul_right (mul_le_mul_right ?_ _) _
      have hcl : InClass p (α n) ρ θ P h (Icc 0 (τ n)) (f n) (f₀ n) :=
        ⟨(hf n).sol.restrict Icc_subset_Ici_self, (hf n).norm, (hf n).ent⟩
      have h1 := ((hcoll (α n) P (τ n) (f n) (f₀ n) (hα n) hcl (τ n - l) (τ n) (by linarith [hτ n]) (by linarith) le_rfl).2 (x₀ n) 0
        (fun r _ => by rw [zero_mul, add_zero]; exact hx₀ n)).2
      refine h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (lintegral_mono_set (Icc_subset_Icc_left (by linarith)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbd
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) hD (Or.inr ENNReal.ofReal_ne_top)
    have h4 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp h3
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h4 (Or.inr ENNReal.ofReal_ne_top)
    have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal l⁻¹) h5 (Or.inr ENNReal.ofReal_ne_top)
    have h7 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal l⁻¹) h6 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, mul_zero, mul_zero] at h7
    exact h7
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      (fun n => cut_diss (hf n).sol hl1 hl (hτ n) (hx₀ n))
    have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal l⁻¹) hD (Or.inr ENNReal.ofReal_ne_top)
    have h7 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal l⁻¹) h6 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero, mul_zero] at h7
    exact h7

end DiffusionWaves.CloseMean
