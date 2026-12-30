-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Nine

public import DiffusionWaves.Wall.Theorem81

public import DiffusionWaves.Wall.Back

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private def ttGood (f : ℝ → Phase → ℝ) (μ t : ℝ) : Prop :=
  1 / μ ≤ t ∧ ∀ r ∈ Ioc 0 t, wallProd f (t - r) t ≤ ENNReal.ofReal (μ * r)

private lemma tt_restrict {p α ρ θ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (T : ℝ) :
    IsWallSolution p α ρ θ (Icc 0 T) f f₀ := by
  refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1, fun t ht => hf.bounded t ht.1,
    hf.init, ?_, ?_⟩
  · filter_upwards [hf.mild] with z hz
    exact fun s hs t ht => hz s hs.1 t ht.1
  · filter_upwards [hf.wall] with t ht
    exact fun hT => ht hT.1

private lemma tt_entropy {p ρ θ α P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h)
    (hα : α ∈ Icc (0 : ℝ) 1) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) :
    ∃ F : ℝ → ℝ, F 0 ≤ h ∧ (∀ t, 0 ≤ F t) ∧ AntitoneOn F (Ici 0) ∧
      ∀ a b, 0 ≤ a → a ≤ b → wallProd f a b ≤ ENNReal.ofReal (F a - F b) := by
  let E := fun t => mirrorEnt (f t) (eqGas ρ 0 θ)
  have hzero : E 0 ≤ ENNReal.ofReal h := by
    have he : mirrorEnt (f 0) (eqGas ρ 0 θ) = mirrorEnt f₀ (eqGas ρ 0 θ) := by
      unfold mirrorEnt
      apply lintegral_congr_ae
      filter_upwards [hf.sol.init] with z hz
      simp only [hz]
    exact he.le.trans hf.ent
  have hdrop (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      E b + wallProd f a b ≤ E a :=
    wall_entropy hp hρ hθ hα (tt_restrict hf.sol b) ha hab le_rfl
  have hmono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : E b ≤ E a := by
    calc
      E b = E b + 0 := (add_zero _).symm
      _ ≤ E b + wallProd f a b := add_le_add le_rfl bot_le
      _ ≤ E a := hdrop a b ha hab
  have hfin (a : ℝ) (ha : 0 ≤ a) : E a ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt ((hmono 0 a le_rfl ha).trans hzero) ENNReal.ofReal_lt_top)
  refine ⟨fun t => (E t).toReal, ?_, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal hh] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hzero
  · intro a ha b hb hab
    exact ENNReal.toReal_mono (hfin a ha) (hmono a b ha hab)
  · intro a b ha hab
    have hd := hdrop a b ha hab
    have hpf : wallProd f a b ≠ ⊤ := by
      apply ne_top_of_le_ne_top (hfin a ha)
      calc
        wallProd f a b = 0 + wallProd f a b := (zero_add _).symm
        _ ≤ E b + wallProd f a b := add_le_add bot_le le_rfl
        _ ≤ E a := hd
    have hr := ENNReal.toReal_mono (hfin a ha) hd
    rw [ENNReal.toReal_add (hfin b (ha.trans hab)) hpf] at hr
    calc
      wallProd f a b = ENNReal.ofReal (wallProd f a b).toReal :=
        (ENNReal.ofReal_toReal hpf).symm
      _ ≤ ENNReal.ofReal ((E a).toReal - (E b).toReal) :=
        ENNReal.ofReal_le_ofReal (by linarith only [hr])

-- A longest interval covers all the intersecting intervals after tripling.

set_option maxHeartbeats 800000 in
private lemma tt_finite_cover {ι : Type*} (a b : ι → ℝ) (G : ℝ → ℝ)
    (hlen : ∀ i, a i < b i)
    (hpay : ∀ i, 3 * (b i - a i) ≤ G (a i) - G (b i))
    (hG : AntitoneOn G (Ici 0))
    (s : Finset ι) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hs : ∀ i ∈ s, x ≤ a i ∧ b i ≤ y) :
    volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤ ENNReal.ofReal (G x - G y) := by
  classical
  induction s using Finset.strongInductionOn generalizing x y with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => b i - a i) hn
      obtain ⟨hxa, hby⟩ := hs j hj
      have hab := hlen j
      have ha : 0 ≤ a j := hx.trans hxa
      have hb : 0 ≤ b j := ha.trans hab.le
      let L := s.filter (fun i => b i ≤ a j)
      let R := s.filter (fun i => b j ≤ a i)
      have hL : L ⊂ s := by
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        exact (not_le.mpr hab) (Finset.mem_filter.mp (h hj)).2
      have hR : R ⊂ s := by
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        exact (not_le.mpr hab) (Finset.mem_filter.mp (h hj)).2
      have hleft := ih L hL x (a j) hx hxa (by
        intro i hi
        obtain ⟨hi', hi''⟩ := Finset.mem_filter.mp hi
        exact ⟨(hs i hi').1, hi''⟩)
      have hright := ih R hR (b j) y hb hby (by
        intro i hi
        obtain ⟨hi', hi''⟩ := Finset.mem_filter.mp hi
        exact ⟨hi'', (hs i hi').2⟩)
      let V := Ioo (a j - (b j - a j)) (b j + (b j - a j))
      have hmid : volume V ≤ ENNReal.ofReal (G (a j) - G (b j)) := by
        dsimp only [V]
        rw [Real.volume_Ioo]
        apply ENNReal.ofReal_le_ofReal
        linarith only [hpay j]
      have hsub : (⋃ i ∈ s, Ioo (a i) (b i)) ⊆
          ((⋃ i ∈ L, Ioo (a i) (b i)) ∪ V) ∪ (⋃ i ∈ R, Ioo (a i) (b i)) := by
        intro z hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        obtain ⟨his, hzi⟩ := mem_iUnion.mp hi
        by_cases hl : b i ≤ a j
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨i,
            mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨his, hl⟩, hzi⟩⟩))
        by_cases hr : b j ≤ a i
        · exact Or.inr (mem_iUnion.mpr ⟨i,
            mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨his, hr⟩, hzi⟩⟩)
        have hi' : b i - a i ≤ b j - a j := hmax i his
        left
        right
        change z ∈ Ioo (a j - (b j - a j)) (b j + (b j - a j))
        exact ⟨by linarith only [hi', hzi.1, hl],
          by linarith only [hi', hzi.2, hr]⟩
      have hg₁ : 0 ≤ G x - G (a j) := sub_nonneg.mpr (hG hx ha hxa)
      have hg₂ : 0 ≤ G (a j) - G (b j) := sub_nonneg.mpr (hG ha hb hab.le)
      have hg₃ : 0 ≤ G (b j) - G y :=
        sub_nonneg.mpr (hG hb (hx.trans hxy) hby)
      calc
        volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤
            volume (((⋃ i ∈ L, Ioo (a i) (b i)) ∪ V) ∪
              (⋃ i ∈ R, Ioo (a i) (b i))) := measure_mono hsub
        _ ≤ volume ((⋃ i ∈ L, Ioo (a i) (b i)) ∪ V) +
            volume (⋃ i ∈ R, Ioo (a i) (b i)) := measure_union_le _ _
        _ ≤ (volume (⋃ i ∈ L, Ioo (a i) (b i)) + volume V) +
            volume (⋃ i ∈ R, Ioo (a i) (b i)) :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ (ENNReal.ofReal (G x - G (a j)) + ENNReal.ofReal (G (a j) - G (b j))) +
            ENNReal.ofReal (G (b j) - G y) :=
          add_le_add (add_le_add hleft hmid) hright
        _ = ENNReal.ofReal (G x - G y) := by
          rw [← ENNReal.ofReal_add hg₁ hg₂,
            ← ENNReal.ofReal_add (add_nonneg hg₁ hg₂) hg₃]
          congr 1
          ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private lemma tt_cover {ι : Type*} (a b : ι → ℝ) (G : ℝ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hlen : ∀ i, a i < b i)
    (hpay : ∀ i, 3 * (b i - a i) ≤ G (a i) - G (b i))
    (hG : AntitoneOn G (Ici 0)) (hGn : ∀ t, 0 ≤ G t) :
    volume (⋃ i, Ioo (a i) (b i)) ≤ ENNReal.ofReal (G 0) := by
  classical
  have hfin (s : Finset ι) :
      volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤ ENNReal.ofReal (G 0) := by
    by_cases hn : s.Nonempty
    · obtain ⟨j, hj, hmax⟩ := s.exists_max_image b hn
      have hb : 0 ≤ b j := (ha j).trans (hlen j).le
      exact (tt_finite_cover a b G hlen hpay hG s 0 (b j) le_rfl hb
        (fun i hi => ⟨ha i, hmax i hi⟩)).trans
          (ENNReal.ofReal_le_ofReal (sub_le_self _ (hGn _)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have ho : IsOpen (⋃ i, Ioo (a i) (b i)) :=
    isOpen_iUnion (fun _ => isOpen_Ioo)
  have hcomp (K : Set ℝ) (hk : IsCompact K) (hs : K ⊆ ⋃ i, Ioo (a i) (b i)) :
      volume K ≤ ENNReal.ofReal (G 0) := by
    obtain ⟨s, hs'⟩ := hk.elim_finite_subcover (fun i => Ioo (a i) (b i))
      (fun _ => isOpen_Ioo) hs
    exact (measure_mono hs').trans (hfin s)
  first
  | rw [ho.measure_eq_iSup_isCompact]
  | rw [ho.measurableSet.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  exact hcomp K (by assumption) (by assumption)

-- A failed backward average gives an open interval of twice its length.

private lemma tt_bad_cover {f : ℝ → Phase → ℝ} {μ h : ℝ} (hμ : 0 < μ)
    (F : ℝ → ℝ) (hF0 : F 0 ≤ h) (hFn : ∀ t, 0 ≤ F t)
    (hF : AntitoneOn F (Ici 0))
    (hprod : ∀ a b, 0 ≤ a → a ≤ b →
      wallProd f a b ≤ ENNReal.ofReal (F a - F b)) :
    volume {t : ℝ | 0 ≤ t ∧ ¬ttGood f μ t} ≤ ENNReal.ofReal ((1 + 6 * h) / μ) := by
  let G := fun t => 6 * F t / μ
  have hG : AntitoneOn G (Ici 0) := by
    intro a ha b hb hab
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF ha hb hab) (by norm_num : (0 : ℝ) ≤ 6)) hμ.le
  have hGn (t : ℝ) : 0 ≤ G t :=
    div_nonneg (mul_nonneg (by norm_num) (hFn t)) hμ.le
  let J := {q : ℝ × ℝ // 0 ≤ q.1 ∧ q.1 < q.2 ∧
    3 * (q.2 - q.1) ≤ G q.1 - G q.2}
  let a : J → ℝ := fun q => q.val.1
  let b : J → ℝ := fun q => q.val.2
  have hc := tt_cover a b G (fun i => i.property.1) (fun i => i.property.2.1)
    (fun i => i.property.2.2) hG hGn
  have hs : {t : ℝ | 0 ≤ t ∧ ¬ttGood f μ t} ⊆
      Icc 0 (1 / μ) ∪ ⋃ i, Ioo (a i) (b i) := by
    rintro t ⟨ht, hbad⟩
    by_cases ht' : t ≤ 1 / μ
    · exact Or.inl ⟨ht, ht'⟩
    right
    have hex : ∃ r ∈ Ioc 0 t, ENNReal.ofReal (μ * r) < wallProd f (t - r) t := by
      by_contra! hn
      exact hbad ⟨(lt_of_not_ge ht').le, hn⟩
    obtain ⟨r, hr, hd⟩ := hex
    have ha : 0 ≤ t - r := sub_nonneg.mpr hr.2
    have hb : t ≤ t + r := by linarith only [hr.1]
    have hgap : μ * r ≤ F (t - r) - F t := by
      by_contra! hn
      exact (not_le.mpr hd) ((hprod (t - r) t ha (by linarith only [hr.1])).trans
        (ENNReal.ofReal_le_ofReal hn.le))
    have hm : F (t + r) ≤ F t := hF ht (ht.trans hb) hb
    have hpay : 3 * ((t + r) - (t - r)) ≤ G (t - r) - G (t + r) := by
      dsimp only [G]
      rw [← sub_div, le_div_iff₀ hμ]
      nlinarith only [hgap, hm]
    let i : J := ⟨(t - r, t + r), ha, by linarith only [hr.1], hpay⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change t ∈ Ioo (t - r) (t + r)
    exact ⟨by linarith only [hr.1], by linarith only [hr.1]⟩
  calc
    volume {t : ℝ | 0 ≤ t ∧ ¬ttGood f μ t} ≤
        volume (Icc 0 (1 / μ) ∪ ⋃ i, Ioo (a i) (b i)) := measure_mono hs
    _ ≤ volume (Icc 0 (1 / μ)) + volume (⋃ i, Ioo (a i) (b i)) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / μ) + ENNReal.ofReal (G 0) := by
      rw [Real.volume_Icc, sub_zero]
      exact add_le_add le_rfl hc
    _ ≤ ENNReal.ofReal ((1 + 6 * h) / μ) := by
      rw [← ENNReal.ofReal_add (by positivity) (hGn 0)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [G]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hF0]) hμ.le

private lemma tt_exceptional {p ρ θ α P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h)
    (hα : α ∈ Icc (0 : ℝ) 1) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) {μ : ℝ} (hμ : 0 < μ) :
    volume {t : ℝ | 0 ≤ t ∧ ¬ttGood f μ t} ≤ ENNReal.ofReal ((1 + 6 * h) / μ) := by
  obtain ⟨F, hF0, hFn, hF, hprod⟩ := tt_entropy hp hρ hθ hh hα hf
  exact tt_bad_cover hμ F hF0 hFn hF hprod

private lemma tt_subprod {f : ℝ → Phase → ℝ} {μ t a b : ℝ}
    (hg : ttGood f μ t) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    wallProd f a b ≤ ENNReal.ofReal (μ * (t - a)) := by
  have hr := hg.2 (t - a) ⟨by linarith only [hab, hb], by linarith only [ha]⟩
  rw [sub_sub_cancel] at hr
  refine le_trans ?_ hr
  unfold wallProd
  apply lintegral_mono'
  · exact Measure.restrict_mono (Icc_subset_Icc le_rfl hb) le_rfl
  · exact le_rfl

-- The parameter u is the fourth root of the threshold for the averages.

private lemma tt_parameters {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ u ∈ Ioc (0 : ℝ) η,
      let D := (u ^ 4) ^ (-(1 / 2) : ℝ)
      u ^ 4 ∈ Ioc (0 : ℝ) 1 ∧ (u ^ 4) ^ (1 / 4 : ℝ) = u ∧
        0 < D ∧ 1 ≤ D * u ∧ u ^ 4 * D = u ^ 2 ∧ u ^ 4 * (3 * D + Λ) ≤ δ := by
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨min 1 (δ / (3 + Λ)), lt_min zero_lt_one (by positivity), ?_⟩
  intro u hu
  have hu0 := hu.1
  have hu1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
  have huδ : u * (3 + Λ) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 3 + Λ)).mp (hu.2.trans (min_le_right _ _))
  have h2 : u ^ 2 ≤ u := by nlinarith only [hu0, hu1]
  have h4 : u ^ 4 ≤ u := by
    have hm := mul_le_mul h2 h2 (sq_nonneg u) hu0.le
    nlinarith only [hm, h2]
  have h4p : 0 < u ^ 4 := by positivity
  have hq : (u ^ 4) ^ (1 / 4 : ℝ) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have hs : (u ^ 4) ^ (1 / 2 : ℝ) = u ^ 2 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (sq_nonneg u)]
  let D := (u ^ 4) ^ (-(1 / 2) : ℝ)
  have hD0 : 0 < D := Real.rpow_pos_of_pos h4p _
  have hD : u ^ 2 * D = 1 := by
    dsimp only [D]
    rw [Real.rpow_neg h4p.le, hs, mul_inv_cancel₀ (by positivity)]
  have hDu : 1 ≤ D * u := by
    nlinarith only [hD, mul_le_mul_of_nonneg_right h2 hD0.le]
  have h4D : u ^ 4 * D = u ^ 2 := by
    calc
      u ^ 4 * D = u ^ 2 * (u ^ 2 * D) := by ring
      _ = u ^ 2 := by rw [hD, mul_one]
  refine ⟨⟨h4p, h4.trans hu1⟩, hq, hD0, hDu, h4D, ?_⟩
  change u ^ 4 * (3 * D + Λ) ≤ δ
  nlinarith only [h4D, h2, huδ, mul_le_mul_of_nonneg_right h4 hΛ0.le]

-- An affine majorant absorbs the error in the backward contraction.

private lemma tt_coefficients {S c C K : ℝ}
    (hS : 1 ≤ S) (hc : c ∈ Ioo (0 : ℝ) 1) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∃ A > (0 : ℝ), ∃ B ≥ (1 : ℝ), B * S ≤ A ∧
      ∀ x ≥ (0 : ℝ), (1 - c) * (A + B * (x + S)) + C * (K * (1 + x + S)) ≤
        A + B * x := by
  have hc0 := hc.1
  have hc1 := hc.2
  have hS0 : 0 < S := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  let B := C * K / c
  let A := (B * S + C * K * (1 + S)) / c
  have hB : 1 ≤ B := by
    dsimp only [B]
    rw [le_div_iff₀ hc0]
    nlinarith only [hC, hK, hc1]
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by
    dsimp only [A]
    positivity
  have heB : c * B = C * K := by
    dsimp only [B]
    field_simp
  have heA : c * A = B * S + C * K * (1 + S) := by
    dsimp only [A]
    field_simp
  have hAS : B * S ≤ A := by
    have hn : 0 ≤ C * K * (1 + S) := by positivity
    have hl := mul_le_mul_of_nonneg_right hc1.le hA0.le
    nlinarith only [heA, hn, hl]
  refine ⟨A, hA0, B, hB, hAS, ?_⟩
  intro x hx
  have heBx : c * B * x = C * K * x := congrArg (fun z : ℝ => z * x) heB
  have hn : 0 ≤ c * B * S := by positivity
  nlinarith only [heA, heBx, hn]

set_option maxHeartbeats 800000 in
private lemma tt_barrier {N : ℝ → ℝ≥0∞} {A B S c C K ε u D t : ℝ}
    (hA : 0 < A) (hB : 1 ≤ B) (hS : 1 ≤ S) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (hD : 0 < D) (hDu : 1 ≤ D * u)
    (hAS : B * S ≤ A)
    (hlin : ∀ x ≥ (0 : ℝ), (1 - c) * (A + B * (x + S)) +
      C * (K * (1 + x + S)) ≤ A + B * x)
    (hinit : ∀ s ∈ Icc (t - D) t, N s ≤ ENNReal.ofReal ε)
    (hstep : ∀ s ∈ Icc (t - D) t, t - s + S ≤ D →
      ∀ b : ℝ, 0 ≤ b → b ≤ ε →
        (∀ v ∈ Icc (s - S) s, N v ≤ ENNReal.ofReal b) →
          N s ≤ ENNReal.ofReal ((1 - c) * b + C * (K * (1 + (t - s) + S) * u))) :
    N t ≤ ENNReal.ofReal (A * u) := by
  have hB0 : 0 < B := by linarith
  have hS0 : 0 < S := by linarith
  have hq0 : 0 ≤ 1 - c := by linarith only [hc.2]
  have hq1 : 1 - c < 1 := by linarith only [hc.1]
  have hall : ∀ n : ℕ, ∀ s ∈ Icc (t - D) t,
      N s ≤ ENNReal.ofReal ((A + B * (t - s)) * u + (1 - c) ^ n) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hx : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hn : 0 ≤ (A + B * (t - s)) * u := by positivity
      refine (hinit s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [pow_zero]
      linarith only [hε.2, hn]
    | succ n ih =>
      intro s hs
      have hx : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hpow : 0 ≤ (1 - c) ^ n := pow_nonneg hq0 _
      by_cases hw : t - s + S ≤ D
      · let b := (A + B * (t - s + S)) * u + (1 - c) ^ n
        have hb : 0 ≤ b := by
          dsimp only [b]
          positivity
        have hprev : ∀ v ∈ Icc (s - S) s, N v ≤ ENNReal.ofReal (min ε b) := by
          intro v hv
          have hv' : v ∈ Icc (t - D) t :=
            ⟨by linarith only [hv.1, hw], hv.2.trans hs.2⟩
          rcases le_total ε b with heb | hbe
          · rw [min_eq_left heb]
            exact hinit v hv'
          · rw [min_eq_right hbe]
            refine (ih v hv').trans (ENNReal.ofReal_le_ofReal ?_)
            dsimp only [b]
            have hvs : t - v ≤ t - s + S := by linarith only [hv.1]
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvs hB0.le)) hu.le)
              le_rfl
        have hk := hstep s hs hw (min ε b) (le_min hε.1.le hb)
          (min_le_left _ _) hprev
        refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          (1 - c) * min ε b + C * (K * (1 + (t - s) + S) * u) ≤
              (1 - c) * b + C * (K * (1 + (t - s) + S) * u) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0) le_rfl
          _ = ((1 - c) * (A + B * (t - s + S)) +
                C * (K * (1 + (t - s) + S))) * u + (1 - c) ^ (n + 1) := by
            dsimp only [b]
            rw [pow_succ]
            ring
          _ ≤ (A + B * (t - s)) * u + (1 - c) ^ (n + 1) :=
            add_le_add (mul_le_mul_of_nonneg_right (hlin _ hx) hu.le) le_rfl
      · have hbound : D ≤ A + B * (t - s) := by
          have h₁ : t - s ≤ B * (t - s) := by nlinarith only [hB, hx]
          have h₂ : S ≤ B * S := by nlinarith only [hB, hS0]
          linarith only [hw, h₁, h₂, hAS]
        have hbig := hDu.trans (mul_le_mul_of_nonneg_right hbound hu.le)
        have hpn : 0 ≤ (1 - c) ^ (n + 1) := pow_nonneg hq0 _
        refine (hinit s hs).trans (ENNReal.ofReal_le_ofReal ?_)
        linarith only [hε.2, hbig, hpn]
  have ht : t ∈ Icc (t - D) t := ⟨by linarith, le_rfl⟩
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto (fun n : ℕ => (A + B * (t - t)) * u + (1 - c) ^ n)
      atTop (𝓝 ((A + B * (t - t)) * u)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (A + B * (t - t)) * u)).add hpow
  have hlim' := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  have hfinal : N t ≤ ENNReal.ofReal ((A + B * (t - t)) * u) := by
    apply ge_of_tendsto hlim'
    exact Eventually.of_forall (fun n => hall n t ht)
  simpa only [sub_self, mul_zero, add_zero] using hfinal

private lemma tt_window {f : ℝ → Phase → ℝ} {μ t D Λ δ : ℝ}
    (hg : ttGood f μ t) (hμ : 0 < μ) (hΛ : 1 ≤ Λ)
    (hδ : δ < 1) (hmass : μ * (3 * D + Λ) ≤ δ) :
    3 * D + Λ ≤ t ∧
      ∀ s ∈ Icc (t - 3 * D) t, Λ ≤ s ∧ wallProd f (s - Λ) s ≤ ENNReal.ofReal δ := by
  have ht : 3 * D + Λ ≤ t := by
    refine le_trans ?_ hg.1
    rw [le_div_iff₀ hμ, mul_comm]
    exact hmass.trans hδ.le
  refine ⟨ht, ?_⟩
  intro s hs
  have hsΛ : Λ ≤ s := by linarith only [ht, hs.1]
  refine ⟨hsΛ, ?_⟩
  have hp := tt_subprod hg (sub_nonneg.mpr hsΛ)
    (show s - Λ < s by linarith only [hΛ]) hs.2
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left
    (show t - (s - Λ) ≤ 3 * D + Λ by linarith only [hs.1]) hμ.le).trans hmass

private lemma tt_root_bound {t s v S : ℝ} (hvt : v ≤ t)
    (hv : s - S + 1 ≤ v) :
    (1 + (t - v)) ^ (1 / 2 : ℝ) ≤ 1 + (t - s) + S := by
  rw [← Real.sqrt_eq_rpow]
  have hx : 0 ≤ 1 + (t - v) := by linarith
  have hs := Real.sq_sqrt hx
  have hn := sq_nonneg (Real.sqrt (1 + (t - v)) - 1)
  nlinarith only [hs, hn, hvt, hv]

set_option maxHeartbeats 1000000 in
private lemma tt_good_rate {p ρ θ P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ A > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        InClass p α ρ θ P h (Ici 0) f f₀ →
        ∀ u ∈ Ioc (0 : ℝ) η, ∀ t : ℝ, ttGood f (u ^ 4) t →
          mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal (A * u) := by
  obtain ⟨S, hS, R, hR, ε, hε, c, hc, C, hC, hback⟩ :=
    wall_back hp hρ hθ hP hh
  obtain ⟨εR, hεR, K, hK, hscale⟩ := wall_scales hp hρ hθ hP hh hR
  obtain ⟨Λ, hΛ, δ, hδ, hclose⟩ :=
    wall_close hp hρ hθ hP hh (lt_min hε.1 hεR.1)
  obtain ⟨η, hη, hpar⟩ := tt_parameters hΛ hδ.1
  obtain ⟨A, hA, B, hB, hAS, hlin⟩ := tt_coefficients hS hc hC hK
  refine ⟨A, hA, η, hη, ?_⟩
  intro α hα f f₀ hf u hu t hg
  let D := (u ^ 4) ^ (-(1 / 2) : ℝ)
  let N := fun s => mirrorNorm p (fun z => f s z - eqGas ρ 0 θ z)
  obtain ⟨hμ, hroot, hD, hDu, h4D, hmass⟩ := hpar u hu
  have hD' : 0 < D := hD
  have hu0 := hu.1
  have hK0 : 0 < K := by linarith
  have hS0 : 0 < S := by linarith
  have htwin := tt_window (D := D) hg hμ.1 hΛ hδ.2 hmass
  have ht : 3 * D + Λ ≤ t := htwin.1
  have hnear : ∀ s ∈ Icc (t - 3 * D) t,
      N s ≤ ENNReal.ofReal (min ε εR) := by
    intro s hs
    obtain ⟨hsΛ, hp'⟩ := htwin.2 s hs
    exact hclose α f f₀ hα hf s hsΛ hp'
  have hnearR : ∀ s ∈ Icc (t - 3 * D) t, N s ≤ ENNReal.ofReal εR :=
    fun s hs => (hnear s hs).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hsc := hscale α f f₀ hα hf (u ^ 4) hμ t
    (show 3 * D ≤ t by linarith only [ht, hΛ]) hg.2 hnearR
  have hinit : ∀ s ∈ Icc (t - D) t, N s ≤ ENNReal.ofReal ε := by
    intro s hs
    have hs' : s ∈ Icc (t - 3 * D) t :=
      ⟨by linarith only [hs.1, hD'], hs.2⟩
    exact (hnear s hs').trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  refine tt_barrier (N := N) (D := D) hA hB hS hc hε hu0 hD' hDu hAS hlin hinit ?_
  intro s hs hw b hb hbe hprev
  have hsS : S ≤ s := by linarith only [hw, ht, hD', hΛ]
  have hxs : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hfactor : 1 ≤ K * (1 + (t - s) + S) := by
    have hx : 1 ≤ 1 + (t - s) + S := by linarith only [hxs, hS]
    nlinarith only [hx, hK]
  have hE : u ≤ K * (1 + (t - s) + S) * u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hu0.le
  refine hback α f f₀ hα hf s hsS b (K * (1 + (t - s) + S) * u)
    hb hbe (hu0.le.trans hE) hprev ?_ ?_
  · have hp' := tt_subprod hg (sub_nonneg.mpr hsS)
      (show s - S < s by linarith only [hS]) hs.2
    refine hp'.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      u ^ 4 * (t - (s - S)) ≤ u ^ 4 * D :=
        mul_le_mul_of_nonneg_left (by linarith only [hw]) hμ.1.le
      _ = u ^ 2 := h4D
      _ ≤ (K * (1 + (t - s) + S) * u) ^ 2 :=
        pow_le_pow_left₀ hu0.le hE 2
  · intro v hv x₀ hx₀
    have hvt := hv.2.trans hs.2
    have hvD : t - v ≤ D := by linarith only [hv.1, hw]
    have hm := hsc v hvt hvD x₀ hx₀
    rw [hroot] at hm
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tt_root_bound hvt hv.1) hK0.le) hu0.le

private lemma tt_uniform {p ρ θ P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ W > (0 : ℝ), ∀ α ∈ Icc (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      InClass p α ρ θ P h (Ici 0) f f₀ → ∀ t ≥ 0,
        mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal W := by
  obtain ⟨L, hL, _, _, hbound⟩ := wall_bound hp hρ hθ hh
  obtain ⟨M, hM, hmax⟩ :=
    maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  have hL0 : 0 < L := by linarith
  refine ⟨L * (1 + P) + M, by positivity, ?_⟩
  intro α hα f f₀ hf t ht
  have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + P) := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + P by linarith)
  have h₂ : mirrorNorm p f₀ ≤ ENNReal.ofReal (1 + P) :=
    hf.norm.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hn : mirrorNorm p (f t) ≤ ENNReal.ofReal (L * (1 + P)) := by
    refine ((hbound α P f f₀ hα hf).1 t ht).trans ?_
    rw [ENNReal.ofReal_mul hL0.le]
    exact mul_le_mul_of_nonneg_left (max_le h₁ h₂) bot_le
  have hae : ∀ᵐ z : Phase ∂volume.restrict aboveMirror,
      ENNReal.ofReal (ang z.2 ^ p * |f t z|) ≤ mirrorNorm p (f t) := by
    unfold mirrorNorm
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
  unfold mirrorNorm
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hae] with z hz
  have hfz : ang z.2 ^ p * |f t z| ≤ L * (1 + P) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hz.trans hn)
  have hweight : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  have hgas : ang z.2 ^ p * |eqGas ρ 0 θ z| ≤ M := by
    unfold eqGas
    rw [abs_of_pos (maxwellian_pos hρ hθ 0 z.2)]
    exact hmax z.2
  apply ENNReal.ofReal_le_ofReal
  calc
    ang z.2 ^ p * |f t z - eqGas ρ 0 θ z| ≤
        ang z.2 ^ p * (|f t z| + |eqGas ρ 0 θ z|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hweight
    _ = ang z.2 ^ p * |f t z| + ang z.2 ^ p * |eqGas ρ 0 θ z| := mul_add _ _ _
    _ ≤ L * (1 + P) + M := add_le_add hfz hgas

private lemma tt_rescale {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) (h : ℝ) :
    (1 + 6 * h) / (lam / K) ^ 4 =
      (1 + 6 * h) * K ^ 4 * lam ^ (-4 : ℝ) := by
  have hr : lam ^ (4 : ℝ) = lam ^ 4 := by norm_num
  rw [Real.rpow_neg hlam.le, hr, div_pow]
  field_simp

/-- **Theorem 8.5.** The total time that the gas above the wall is far from `M`, with one constant for all data of a class and all `α ∈ [0, 1]`. -/
theorem theorem_8_5 {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {P h : ℝ} (hP : 0 < P) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ α ∈ Icc (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), InClass p α ρ θ P h (Ici 0) f f₀ → ∀ lam > (0 : ℝ),
      volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam < mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} ≤ ENNReal.ofReal (C * lam ^ (-4 : ℝ)) := by
  obtain ⟨A, hA, η, hη, hrate⟩ := tt_good_rate hp hρ hθ hP hh.le
  obtain ⟨W, hW, hunif⟩ := tt_uniform hp hρ hθ hP hh.le
  let K := max A (W / η)
  have hAK : A ≤ K := le_max_left _ _
  have hK : 0 < K := hA.trans_le hAK
  have hWK : W ≤ K * η := (div_le_iff₀ hη).mp (le_max_right _ _)
  refine ⟨(1 + 6 * h) * K ^ 4, by positivity, ?_⟩
  intro α hα f f₀ hf lam hlam
  by_cases hlarge : W < lam
  · have hempty : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam <
        mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_le.mpr ht.2) ((hunif α hα f f₀ hf t ht.1).trans
        (ENNReal.ofReal_le_ofReal hlarge.le))
    rw [hempty, measure_empty]
    exact bot_le
  · let u := lam / K
    have hu0 : 0 < u := div_pos hlam hK
    have huη : u ≤ η := by
      apply (div_le_iff₀ hK).mpr
      rw [mul_comm]
      exact (le_of_not_gt hlarge).trans hWK
    have hAu : A * u ≤ lam := by
      calc
        A * u ≤ K * u := mul_le_mul_of_nonneg_right hAK hu0.le
        _ = lam := by
          dsimp only [u]
          field_simp
    have hsub : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam <
          mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} ⊆
        {t : ℝ | 0 ≤ t ∧ ¬ttGood f (u ^ 4) t} := by
      rintro t ⟨ht, hd⟩
      refine ⟨ht, ?_⟩
      intro hg
      exact (not_le.mpr hd) ((hrate α hα f f₀ hf u ⟨hu0, huη⟩ t hg).trans
        (ENNReal.ofReal_le_ofReal hAu))
    refine (measure_mono hsub).trans ?_
    have he := tt_exceptional hp hρ hθ hh.le hα hf (μ := u ^ 4) (by positivity)
    dsimp only [u] at he
    rw [tt_rescale hK hlam h] at he
    exact he

end DiffusionWaves
