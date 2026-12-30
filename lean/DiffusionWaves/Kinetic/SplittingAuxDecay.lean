-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxMol

public import DiffusionWaves.Kinetic.SplittingAuxCut

import Mathlib.Tactic

@[expose] public section

/-! # Exponential decay of the rough part, for the linear equation -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The rest of the kernel -/

noncomputable def kRE (B : ℝ) (v w : Vec3) : ℝ≥0∞ := ENNReal.ofReal (kR B v w)

lemma kRE_meas (B : ℝ) : Measurable (Function.uncurry (kRE B)) := (kR_meas B).ennreal_ofReal

lemma kRE_le (B : ℝ) (v w : Vec3) : kRE B v w ≤ kbE v w := ENNReal.ofReal_le_ofReal (kR_le B v w)

/-- The rest of the kernel, for bounded velocities. -/
noncomputable def kRB (B₀ B : ℝ) (v w : Vec3) : ℝ≥0∞ := bx B₀ v * kRE B v w

lemma kRB_meas (B₀ B : ℝ) : Measurable (Function.uncurry (kRB B₀ B)) := by
  have h1 := kRE_meas B
  have h2 := bx_meas B₀
  have h : Measurable fun q : Vec3 × Vec3 => bx B₀ q.1 * Function.uncurry (kRE B) q := (h2.comp measurable_fst).mul h1
  exact h

/-- For bounded velocities the rest is small. -/
lemma near_norm (H : CitedInputs) {p : ℝ} (hp : 6 < p) {B₀ s : ℝ} (hB₀ : 0 < B₀) (hs : 0 < s) :
    ∃ B₁ : ℝ, 1 ≤ B₁ ∧ ∀ B ≥ B₁, ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
      ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (kop (kRB B₀ B)) G) ≤ ENNReal.ofReal s * N G := by
  obtain ⟨C, hC, hcol⟩ := column H.carleman
  have hn := nu0_pos
  set r := min s (s ^ 2 / (1 + C)) with hr
  have hr0 : 0 < r := by positivity
  have hP : 0 < (1 + B₀) ^ p := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨B₁, hB₁, h⟩ := cut_rest H hp hB₀ (ϱ := r * (nu0 * ((1 + B₀) ^ p)⁻¹)) (by positivity)
  refine ⟨B₁, hB₁, fun B hB {a b γ N N'} hN {G} hG => ?_⟩
  refine hN.schur (kRB_meas B₀ B) hr0.le (by positivity : 0 ≤ 1 + C) hs (min_le_left _ _) ?_ (fun v => ?_) (fun G hG => ?_) hG
  · calc r * (1 + C) ≤ s ^ 2 / (1 + C) * (1 + C) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = s ^ 2 := by field_simp
  · by_cases hv : ‖v‖ ≤ B₀
    · unfold kop kRB
      simp only [bx_one hv, one_mul]
      refine (h B hB v hv).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (mul_le_mul (nu0_le v) ?_ (inv_pos.mpr hP).le (nuM_pos v).le) hr0.le
      unfold wt
      rw [Real.rpow_neg (ang_pos v).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (ang_pos v) _) (Real.rpow_le_rpow (ang_pos v).le (ang_le_box hv) (by linarith))
    · unfold kop kRB
      simp only [bx_zero hv, zero_mul, lintegral_zero]; exact bot_le
  · have h1 := hcol 1 univ zero_le_one MeasurableSet.univ (fun v _ => by rw [one_mul]; exact one_le_pow₀ (one_le_ang v)) G hG
    rw [Measure.restrict_univ, mul_one] at h1
    refine le_trans (lintegral_mono fun v => mul_le_mul_right (kop_mono_ker fun w => ?_) _) h1
    unfold kRB
    exact (mul_le_of_le_one_left bot_le (bx_le _ _)).trans (kRE_le B v w)

/-- The rest of the kernel has a norm less than one. -/
lemma rest_norm (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ η B : ℝ, 0 < η ∧ η < 1 ∧ 1 ≤ B ∧ ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
      ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (kop (kRE B)) G) ≤ ENNReal.ofReal (1 - η) * N G := by
  obtain ⟨η, R, hη, hη4, hR, hrow⟩ := row_far H hp
  obtain ⟨C, hC, hcol⟩ := column H.carleman
  set R' := max R (Real.sqrt (C / η ^ 2)) with hR'
  have hR'1 : 1 ≤ R' := hR.trans (le_max_left _ _)
  have hR'0 : 0 < R' := by linarith
  have hsq : C / η ^ 2 ≤ R' ^ 2 := by
    have h1 : Real.sqrt (C / η ^ 2) ≤ R' := le_max_right _ _
    calc C / η ^ 2 = Real.sqrt (C / η ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hc0 : C * (1 / R' ^ 2) ≤ η ^ 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsq
    linarith
  obtain ⟨B, hB, hnear⟩ := near_norm H hp hR'0 (half_pos hη)
  refine ⟨η / 2, B, by positivity, by linarith, hB, fun {a b γ N N'} hN {G} hG => ?_⟩
  let S : Set Vec3 := {v | R' ≤ ‖v‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  let k₁ : Vec3 → Vec3 → ℝ≥0∞ := fun v w => S.indicator 1 v * kRE B v w
  have hk₁ : Measurable (Function.uncurry k₁) := by
    have h : Measurable fun q : Vec3 × Vec3 => S.indicator (1 : Vec3 → ℝ≥0∞) q.1 * Function.uncurry (kRE B) q :=
      ((measurable_one.indicator hS).comp measurable_fst).mul (kRE_meas B)
    exact h
  have hfar : N' (lft (kop k₁) G) ≤ ENNReal.ofReal (1 - η) * N G := by
    refine hN.schur hk₁ (by linarith : 0 ≤ 1 - 2 * η) (by positivity : 0 ≤ 1 + C * (1 / R' ^ 2)) (by linarith) (by linarith) ?_
      (fun v => ?_) (fun G hG => ?_) hG
    · calc (1 - 2 * η) * (1 + C * (1 / R' ^ 2)) ≤ (1 - 2 * η) * (1 + η ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ _ := by nlinarith [pow_pos hη 3]
    · by_cases hv : v ∈ S
      · refine le_trans (kop_mono_ker fun w => ?_) (hrow v ((le_max_left _ _).trans hv))
        simp only [k₁, indicator_of_mem hv, Pi.one_apply, one_mul]; exact kRE_le B v w
      · unfold kop
        simp only [k₁, indicator_of_notMem hv, zero_mul, lintegral_zero]; exact bot_le
    · have h1 := hcol (1 / R' ^ 2) S (by positivity) hS (fun v hv => by
        rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hR'0.le ((show R' ≤ ‖v‖ from hv).trans (norm_le_ang v)) 2) G hG
      refine le_trans ?_ h1
      rw [← lintegral_indicator hS]
      refine lintegral_mono fun v => ?_
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv]
        refine mul_le_mul_right (kop_mono_ker fun w => ?_) _
        simp only [k₁, indicator_of_mem hv, Pi.one_apply, one_mul]; exact kRE_le B v w
      · rw [indicator_of_notMem hv]
        have : kop k₁ G v = 0 := by unfold kop; simp only [k₁, indicator_of_notMem hv, zero_mul, lintegral_zero]
        rw [this, mul_zero]
  have hpt : ∀ z : STV, z.1 ∈ Ico a b → lft (kop (kRE B)) G z ≤ lft (kop k₁) G z + lft (kop (kRB R' B)) G z := fun z _ => by
    by_cases hv : z.2.2 ∈ S
    · refine le_add_right (kop_mono_ker fun w => ?_)
      simp only [k₁, indicator_of_mem hv, Pi.one_apply, one_mul]; exact le_rfl
    · refine le_add_left (kop_mono_ker fun w => ?_)
      have : ‖z.2.2‖ ≤ R' := (not_le.mp hv).le
      unfold kRB; rw [bx_one this, one_mul]
  calc _ ≤ _ := hN.mono' hpt
    _ ≤ _ := hN.add' (lft_kop_meas hk₁ hG) (lft_kop_meas (kRB_meas R' B) hG)
    _ ≤ ENNReal.ofReal (1 - η) * N G + ENNReal.ofReal (η / 2) * N G := add_le_add hfar (hnear B le_rfl hN hG)
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 2; ring

/-! ### The operator `𝒦` on functions of the size `⟨v⟩^{-p}` -/

/-- `g` is measurable and `|g| ≤ A ⟨v⟩^{-p}` at every point. -/
def PB (p A : ℝ) (g : STV → ℝ) : Prop := Measurable g ∧ ∀ z, |g z| ≤ A * wt p z.2.2

lemma PB.nonneg {p A : ℝ} {g : STV → ℝ} (h : PB p A g) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.2 (0, 0, 0))) (wt_pos p _)

lemma PB.bd {p A : ℝ} (hp : 0 ≤ p) {g : STV → ℝ} (h : PB p A g) : Bd g :=
  ⟨h.1, A, h.nonneg, fun z => (h.2 z).trans (mul_le_of_le_one_right h.nonneg (wt_le_one hp _))⟩

lemma PB.slice {p A : ℝ} {g : STV → ℝ} (h : PB p A g) (t x : ℝ) : VB p A fun w => g (t, x, w) :=
  ⟨h.1.comp (by fun_prop), fun w => h.2 (t, x, w)⟩

lemma kap_int (H : CitedInputs) {p : ℝ} (hp : 6 < p) {A : ℝ} {g : Vec3 → ℝ} (hg : VB p A g) (v : Vec3) :
    Integrable fun w => kap v w * g w := by
  obtain ⟨C, hC, hrow⟩ := row_all H hp
  have hm := sec_meas kap_meas v
  refine ⟨(hm.mul hg.1).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (g := fun w => ENNReal.ofReal A * (kbE v w * wE p w)) fun w => ?_) ?_
  · change ‖kap v w * g w‖ₑ ≤ ENNReal.ofReal A * (kbE v w * wE p w)
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    calc _ ≤ kbE v w * (ENNReal.ofReal A * wE p w) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (kap_abs v w)) ?_
          unfold wE; rw [← ENNReal.ofReal_mul hg.nonneg]; exact ENNReal.ofReal_le_ofReal (hg.2 w)
      _ = _ := by ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hrow v).trans_lt ENNReal.ofReal_lt_top)

lemma kS_int (H : CitedInputs) {p : ℝ} (hp : 6 < p) {A : ℝ} {g : Vec3 → ℝ} (hg : VB p A g) (B : ℝ) (v : Vec3) :
    Integrable fun w => kS B v w * g w := by
  have h := (kap_int H hp hg v).bdd_mul (c := 1) (f := fun w => chiC B v w)
    ((sec_meas (chiC_cont B).measurable v).aestronglyMeasurable)
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (chiC_nonneg B v w)]; exact chiC_le B v w)
  refine h.congr (Eventually.of_forall fun w => ?_)
  unfold kS; ring

lemma kap_rest (H : CitedInputs) {p : ℝ} (hp : 6 < p) {A : ℝ} {g : STV → ℝ} (hg : PB p A g) (B : ℝ) (z : STV) :
    ENNReal.ofReal |opR kap g z - opR (kS B) g z| ≤ lft (kop (kRE B)) (aE g) z := by
  unfold opR lft kop aE
  rw [← integral_sub (kap_int H hp (hg.slice z.1 z.2.1) z.2.2) (kS_int H hp (hg.slice z.1 z.2.1) B z.2.2), ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← sub_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (rest_abs B _ _)) _

lemma kap_bd (H : CitedInputs) {p : ℝ} (hp : 6 < p) {A : ℝ} {g : STV → ℝ} (hg : PB p A g) : Bd (opR kap g) := by
  obtain ⟨C, hC, hrow⟩ := row_all H hp
  have hA := hg.nonneg
  have hn1 := nu1_pos
  refine ⟨opR_meas kap_meas hg.1, A * (C * nu1), by positivity, fun z => ?_⟩
  have h1 : ENNReal.ofReal |opR kap g z| ≤ ENNReal.ofReal (A * (C * nu1)) := by
    refine (opR_abs (l := kbE) (fun v w => ENNReal.ofReal_le_ofReal (kap_abs v w)) g z).trans ?_
    calc lft (kop kbE) (aE g) z ≤ kop kbE (fun w => ENNReal.ofReal A * wE p w) z.2.2 := kop_mono (fun w => by
          unfold wE aE; rw [← ENNReal.ofReal_mul hA]; exact ENNReal.ofReal_le_ofReal (hg.2 _)) _
      _ = ENNReal.ofReal A * kop kbE (wE p) z.2.2 := kop_const ENNReal.ofReal_ne_top _ _
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (C * (nuM z.2.2 * wt p z.2.2)) := mul_le_mul_right (hrow _) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hA]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) hA)
          have h2 := nuM_le z.2.2
          have h3 : ang z.2.2 * wt p z.2.2 ≤ 1 := by
            calc _ = wt (-1) z.2.2 * wt p z.2.2 := by unfold wt; rw [neg_neg, Real.rpow_one]
              _ = wt (-1 + p) z.2.2 := wt_mul _ _ _
              _ ≤ 1 := wt_le_one (by linarith) _
          calc _ ≤ nu1 * ang z.2.2 * wt p z.2.2 := mul_le_mul_of_nonneg_right h2 (wt_pos p _).le
            _ = nu1 * (ang z.2.2 * wt p z.2.2) := by ring
            _ ≤ nu1 * 1 := mul_le_mul_of_nonneg_left h3 hn1.le
            _ = nu1 := mul_one _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

lemma NK.mono {B Cb B' Cb' : ℝ} {k : Vec3 → Vec3 → ℝ} (h : NK B Cb k) (hB : B ≤ B') (hC : Cb ≤ Cb') : NK B' Cb' k :=
  ⟨h.cont, fun v w => (h.bdd v w).trans hC, fun v w hvw => h.supp v w (hvw.imp hB.trans_lt hB.trans_lt)⟩

lemma kS_nk {B : ℝ} (hB : 0 < B) : ∃ Cb : ℝ, 0 < Cb ∧ NK (2 * B) Cb (kS B) := by
  obtain ⟨C, hC, h⟩ := kS_bdd hB
  exact ⟨C, hC, kS_cont hB, h, fun v w hvw => kS_supp hB (hvw.imp le_of_lt le_of_lt)⟩

lemma Mol.mono {ε ε' : ℝ} {φ : ℝ → ℝ} (h : Mol ε φ) (hε : ε ≤ ε') : Mol ε' φ :=
  ⟨h.meas, h.nonneg, h.int, h.one, fun y hy => h.supp y (hε.trans_lt hy)⟩

lemma aE_add (F G : STV → ℝ) (z : STV) : aE (fun y => F y + G y) z ≤ aE F z + aE G z := by
  unfold aE; rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

/-- A quantity that is at most a constant plus a part of itself. -/
lemma absorb {x A : ℝ≥0∞} {θ : ℝ} (hx : x ≠ ⊤) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (h : x ≤ A + ENNReal.ofReal θ * x) :
    x ≤ ENNReal.ofReal (1 - θ)⁻¹ * A := by
  by_cases hA : A = ⊤
  · rw [hA, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.mpr (by linarith))]; exact le_top
  have h1 : x.toReal ≤ A.toReal + θ * x.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx⟩) h
    rwa [ENNReal.toReal_add hA (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx), ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] at this
  have h2 : x.toReal ≤ (1 - θ)⁻¹ * A.toReal := by
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (inv_pos.mpr (by linarith)).le]
  exact ENNReal.ofReal_le_ofReal h2

lemma expK_mass_le {γ : ℝ} (hγ : γ < nu0) (v : Vec3) : (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (γ * s))) ≤
    ENNReal.ofReal (max 1 (1 - γ / nu0)⁻¹) * ENNReal.ofReal (nuM v)⁻¹ := by
  have hn := nu0_pos
  have hv := nu0_le v
  have hvp := nuM_pos v
  have h1 : 0 < 1 - γ / nu0 := by rw [sub_pos, div_lt_one hn]; exact hγ
  rw [expK_mass (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < nuM v - γ := by linarith
  rcases le_total γ 0 with h0 | h0
  · calc (nuM v - γ)⁻¹ ≤ 1 * (nuM v)⁻¹ := by rw [one_mul]; exact inv_anti₀ hvp (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.mpr hvp).le
  · calc (nuM v - γ)⁻¹ ≤ (1 - γ / nu0)⁻¹ * (nuM v)⁻¹ := by
          rw [← mul_inv]
          refine inv_anti₀ (by positivity) ?_
          have : γ ≤ γ / nu0 * nuM v := by rw [div_mul_eq_mul_div, le_div_iff₀ hn]; exact mul_le_mul_of_nonneg_left hv h0
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_pos.mpr hvp).le

/-! ### The decay -/

section Main

variable {p : ℝ} {B B₂ : ℝ} {g g0 q : STV → ℝ} {φ : ℝ → ℝ} {a b A ε : ℝ}

/-- The right side of the linear equation. -/
noncomputable def linR (B : ℝ) (φ : ℝ → ℝ) (g q : STV → ℝ) (z : STV) : ℝ := opR kap g z - cvR φ (opR (kS B) g) z + q z

/-- The first piece of the average: it is small or known. -/
noncomputable def tP (B B₂ : ℝ) (g g0 q : STV → ℝ) (a : ℝ) : STV → ℝ :=
  opR (kS B) (fun y => g0 y + duh a (fun y => opR kap g y - opR (kS B₂) g y + q y) y)

/-- The decomposition of the average at the times in `[a, b)`. -/
lemma av_split (H : CitedInputs) (hp : 6 < p) (hB : 0 < B) (hB₂ : 0 < B₂) (hφ : Mol ε φ) (hg : PB p A g) (hg0 : Bd g0) (hq : Bd q)
    (heq : ∀ z : STV, z.1 ∈ Ico a b → g z = g0 z + duh a (linR B φ g q) z) {z : STV} (hz : z.1 ∈ Ico a b) :
    opR (kS B) g z = tP B B₂ g g0 q a z + opR (kS B) (duh a (opR (kS B₂) g)) z - opR (kS B) (duh a (opR (kS B) (cvR φ g))) z := by
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB
  obtain ⟨Cb₂, hCb₂, hk₂⟩ := kS_nk hB₂
  have hgb := hg.bd (by linarith : 0 ≤ p)
  have hL := kap_bd H hp hg
  have hK := Bd.opR hk hgb
  have hK₂ := Bd.opR hk₂ hgb
  have hcK := Bd.cvR hφ hK
  have hrest : Bd fun y => opR kap g y - opR (kS B₂) g y + q y := (hL.sub hK₂).add hq
  have hcg := Bd.cvR hφ hgb
  have hKc := Bd.opR hk hcg
  have e1 : opR (kS B) g z = opR (kS B) (fun y => g0 y + duh a (linR B φ g q) y) z := by
    unfold opR
    exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [heq (z.1, z.2.1, w) hz])
  have e2 : ∀ y, duh a (linR B φ g q) y = duh a (fun y => opR kap g y - opR (kS B₂) g y + q y) y +
      duh a (opR (kS B₂) g) y - duh a (opR (kS B) (cvR φ g)) y := fun y => by
    rw [← duh_add hrest hK₂, ← duh_sub (hrest.add hK₂) hKc]
    congr 1
    funext z
    unfold linR
    rw [opR_cvR hφ hk hgb z]; ring
  rw [e1]
  have e3 : (fun y => g0 y + duh a (linR B φ g q) y) = fun y => (g0 y + duh a (fun y => opR kap g y - opR (kS B₂) g y + q y) y +
      duh a (opR (kS B₂) g) y) - duh a (opR (kS B) (cvR φ g)) y := by funext y; rw [e2]; ring
  rw [e3, opR_sub hk ((hg0.add (hrest.duh a)).add (hK₂.duh a)) (hKc.duh a), opR_add hk (hg0.add (hrest.duh a)) (hK₂.duh a)]
  rfl

/-- The size of the first piece. -/
lemma tP_abs (H : CitedInputs) (hp : 6 < p) {Cb : ℝ} (hk : NK (2 * B) Cb (kS B)) (hB₂ : 0 < B₂) (hg : PB p A g) (hq : Bd q) (z : STV) :
    aE (tP B B₂ g g0 q a) z ≤ ENNReal.ofReal Cb * lft (kop (kBx (2 * B)))
      (fun y => aE g0 y + duK expK a (fun y => lft (kop (kRB (2 * B) B₂)) (aE g) y + aE q y) y) z := by
  have h1 := opR_abs (hk.le le_rfl) (fun y => g0 y + duh a (fun y => opR kap g y - opR (kS B₂) g y + q y) y) z
  refine h1.trans ?_
  unfold lft kop
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases hw : ‖w‖ ≤ 2 * B
  · refine mul_le_mul_right ?_ _
    refine (aE_add _ _ _).trans (add_le_add le_rfl ?_)
    refine (duh_abs a _ _).trans (duK_mono fun r _ => ?_)
    refine (aE_add (fun y => opR kap g y - opR (kS B₂) g y) q _).trans (add_le_add ?_ le_rfl)
    refine (kap_rest H hp hg B₂ _).trans (kop_mono_ker fun u => ?_)
    unfold kRB; rw [bx_one hw, one_mul]
  · unfold kBx; rw [bx_zero hw, mul_zero, zero_mul]; exact bot_le

end Main

/-- The difference of a sum and its convolution. -/
lemma cv_split {ε : ℝ} {φ : ℝ → ℝ} (hφ : Mol ε φ) {K T J J' : STV → ℝ} (hT : Bd T) (hJ : Bd J) (hJ' : Bd J') {z : STV}
    (h : ∀ x : ℝ, K (z.1, x, z.2.2) = T (z.1, x, z.2.2) + J (z.1, x, z.2.2) - J' (z.1, x, z.2.2)) :
    K z - cvR φ K z = (T z - cvR φ T z) + (J z - cvR φ J z) - (J' z - cvR φ J' z) := by
  have e : cvR φ K z = cvR φ T z + cvR φ J z - cvR φ J' z := by
    have hi : Integrable fun y => φ y * T (z.1, z.2.1 - y, z.2.2) + φ y * J (z.1, z.2.1 - y, z.2.2) :=
      (cvR_int hφ.int hT z).add (cvR_int hφ.int hJ z)
    unfold cvR
    rw [← integral_add (cvR_int hφ.int hT z) (cvR_int hφ.int hJ z), ← integral_sub hi (cvR_int hφ.int hJ' z)]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [h]; ring)
  have e' : K z = T z + J z - J' z := h z.2.1
  rw [e, e']; ring

lemma ofReal_abs3 (x y z w : ℝ) : ENNReal.ofReal |(x - y) + z - w| ≤ ENNReal.ofReal |x| + ENNReal.ofReal |y| + ENNReal.ofReal |z| + ENNReal.ofReal |w| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |(x - y) + z - w| ≤ |(x - y) + z| + |w| := abs_sub _ _
    _ ≤ (|x - y| + |z|) + |w| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by gcongr; exact abs_sub _ _

/-- The averages at all orders of the argument: the bound in the second norm of each pair. -/
lemma avg_norm {p a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞} (hN : NP p a b γ N N') {ε : ℝ} {φ : ℝ → ℝ} (hφ : Mol ε φ) {B D κ : ℝ}
    (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hEE : ∀ {θ : ℝ → ℝ≥0∞}, Measurable θ → (∫⁻ s in Ici (0 : ℝ), θ s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal κ →
      ∀ {H : STV → ℝ≥0∞}, Measurable H → N' (EE B θ a H) ≤ ENNReal.ofReal (D * κ) * N H)
    {θ₁ θ₂ : ℝ → ℝ≥0∞} (h1 : Measurable θ₁) (h2 : Measurable θ₂)
    (hM1 : (∫⁻ s in Ici (0 : ℝ), θ₁ s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal κ)
    (hM2 : (∫⁻ s in Ici (0 : ℝ), θ₂ s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal κ)
    {J : STV → ℝ} (hJ : Bd J) {G : STV → ℝ≥0∞} (hG : Measurable G)
    (hd : ∀ (t x y : ℝ) (v : Vec3), |y| ≤ ε → ENNReal.ofReal |J (t, x, v) - J (t, x - y, v)| ≤
      EE B θ₁ a G (t, x, v) + EE B θ₂ a G (t, x, v) + EE B θ₂ a G (t, x - y, v)) :
    N' (fun z => ENNReal.ofReal |J z - cvR φ J z|) ≤ ENNReal.ofReal (3 * (D * κ)) * N G := by
  have m1 := EE_meas B h1 a hG
  have m2 := EE_meas B h2 a hG
  have hφm : Measurable fun y => ENNReal.ofReal (φ y) := hφ.meas.ennreal_ofReal
  have hmass : (∫⁻ y, ENNReal.ofReal (φ y)) ≠ ⊤ := by rw [hφ.mass]; exact ENNReal.one_ne_top
  have hDκ : 0 ≤ D * κ := mul_nonneg hD hκ
  calc _ ≤ N' (fun z => (EE B θ₁ a G z + EE B θ₂ a G z) + cnv (fun y => ENNReal.ofReal (φ y)) (EE B θ₂ a G) z) :=
        hN.mono' fun z _ => avg_cnv hφ hJ (P := fun z => EE B θ₁ a G z + EE B θ₂ a G z) (R := EE B θ₂ a G) (m1.add m2) hd z
    _ ≤ N' (fun z => EE B θ₁ a G z + EE B θ₂ a G z) + N' (cnv (fun y => ENNReal.ofReal (φ y)) (EE B θ₂ a G)) :=
        hN.add' (m1.add m2) (cnv_meas hφm m2)
    _ ≤ (N' (EE B θ₁ a G) + N' (EE B θ₂ a G)) + 1 * N' (EE B θ₂ a G) := by
        refine add_le_add (hN.add' m1 m2) ((hN.conv' hφm hmass m2).trans (le_of_eq ?_))
        rw [hφ.mass]
    _ ≤ (ENNReal.ofReal (D * κ) * N G + ENNReal.ofReal (D * κ) * N G) + 1 * (ENNReal.ofReal (D * κ) * N G) := by
        gcongr
        · exact hEE h1 hM1 hG
        · exact hEE h2 hM2 hG
        · exact hEE h2 hM2 hG
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), show ENNReal.ofReal 3 = 3 by simp]; ring

lemma decay_arith {η E s₂ D κ x y z : ℝ} (hη : 0 < η) (hη1 : η < 1) (hE0 : 0 ≤ E) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (a1 : E * s₂ = η / 32) (a2 : D * κ = η / 48)
    (hall : x ≤ y + (1 + η / 4) * ((1 - η) * x + (E * (y + (1 + η / 4) * (s₂ * x + z)) + E * (y + (1 + η / 4) * (s₂ * x + z)) +
      3 * (D * κ) * x + 3 * (D * κ) * x) + z)) : x ≤ 4 / η * (2 + 4 * E) * (y + z) := by
  rw [a2] at hall
  set c := 1 + η / 4 with hc
  have hc1 : 1 ≤ c := by linarith
  have hc2 : c ≤ 5 / 4 := by linarith
  have b1 : x ≤ y + c * ((1 - η) * x) + c * (2 * (E * y)) + c * (2 * c * (η / 32 * x)) + c * (2 * c * (E * z)) +
      c * (2 * (3 * (η / 48)) * x) + c * z := by
    have : E * (y + c * (s₂ * x + z)) = E * y + c * (E * s₂) * x + c * (E * z) := by ring
    rw [this, a1] at hall
    linarith
  have b2 : c * ((1 - η) * x) ≤ (1 - 3 / 4 * η) * x := by
    have h : c * (1 - η) ≤ 1 - 3 / 4 * η := by rw [hc]; nlinarith
    calc c * ((1 - η) * x) = c * (1 - η) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hx0
  have hcc : c * c ≤ 2 := by nlinarith
  have hηx : 0 ≤ η * x := by positivity
  have hEy : 0 ≤ E * y := by positivity
  have hEz : 0 ≤ E * z := by positivity
  have b3 : c * (2 * c * (η / 32 * x)) ≤ η * x / 8 := by
    calc c * (2 * c * (η / 32 * x)) = c * c * (η * x / 16) := by ring
      _ ≤ 2 * (η * x / 16) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = _ := by ring
  have b4 : c * (2 * (3 * (η / 48)) * x) ≤ η * x / 4 := by
    calc c * (2 * (3 * (η / 48)) * x) = c * (η * x / 8) := by ring
      _ ≤ 2 * (η * x / 8) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have b5 : c * (2 * (E * y)) ≤ 4 * (E * y) := by
    calc c * (2 * (E * y)) ≤ 2 * (2 * (E * y)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have b6 : c * (2 * c * (E * z)) ≤ 4 * (E * z) := by
    calc c * (2 * c * (E * z)) = c * c * (2 * (E * z)) := by ring
      _ ≤ 2 * (2 * (E * z)) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = _ := by ring
  have b7 : c * z ≤ 2 * z := mul_le_mul_of_nonneg_right (by linarith) hz0
  have b8 : η / 4 * x ≤ (2 + 4 * E) * (y + z) := by
    have : (2 + 4 * E) * (y + z) = 2 * y + 2 * z + 4 * (E * y) + 4 * (E * z) := by ring
    rw [this]; linarith
  have b9 : x = 4 / η * (η / 4 * x) := by field_simp
  rw [b9, mul_assoc]
  exact mul_le_mul_of_nonneg_left b8 (by positivity)

set_option maxHeartbeats 1000000 in
/-- **Decay of the solutions of the linear equation**, in both norms. -/
theorem decay (H : CitedInputs) {p : ℝ} (hp : 6 < p) {η B : ℝ} (hη : 0 < η) (hη1 : η < 1) (hB : 1 ≤ B)
    (hrest : ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
      ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (kop (kRE B)) G) ≤ ENNReal.ofReal (1 - η) * N G) :
    ∃ γ ε C : ℝ, 0 < γ ∧ γ < 1 ∧ γ ≤ nu0 / 4 ∧ 0 < ε ∧ 1 ≤ C ∧ ∀ φ, Mol ε φ → ∀ {a b : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
      ∀ (g g0 q : STV → ℝ) (A : ℝ), PB p A g → Bd g0 → Bd q → (∀ z : STV, z.1 ∈ Ico a b → g z = g0 z + duh a (linR B φ g q) z) →
        N (aE g) ≠ ⊤ → N (aE g) ≤ ENNReal.ofReal C * (N (aE g0) + N' (aE q)) := by
  have hn := nu0_pos
  have hn1 := nu0_le_one
  have hB0 : 0 < B := by linarith
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB0
  obtain ⟨s, hs, hbox⟩ := box_schur hp0 (by linarith : 0 ≤ 2 * B)
  set E := Cb * s with hE
  have hE0 : 0 < E := by positivity
  set γ := nu0 * (η / 8) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ4 : γ ≤ nu0 / 4 := by rw [hγ]; nlinarith
  have hγν : γ / nu0 = η / 8 := by rw [hγ]; field_simp
  have hcγ : max 1 (1 - γ / nu0)⁻¹ ≤ 1 + η / 4 := by
    refine max_le (by linarith) ?_
    rw [hγν, inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have hmass : ∀ v, (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal (1 + η / 4) * ENNReal.ofReal (nuM v)⁻¹ :=
    fun v => (expK_mass_le (by linarith) v).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcγ) _)
  set s₂ := η / (32 * E) with hs₂
  have hs₂0 : 0 < s₂ := by positivity
  obtain ⟨B₂, hB₂, hnear⟩ := near_norm H hp (by linarith : 0 < 2 * B) hs₂0
  have hB₂0 : 0 < B₂ := by linarith
  obtain ⟨Cb₂, hCb₂, hk₂⟩ := kS_nk hB₂0
  set Bh := 2 * max B B₂ with hBh
  have hk' : NK Bh (max Cb Cb₂) (kS B) := hk.mono (by rw [hBh]; linarith [le_max_left B B₂]) (le_max_left _ _)
  have hk₂' : NK Bh (max Cb Cb₂) (kS B₂) := hk₂.mono (by rw [hBh]; linarith [le_max_right B B₂]) (le_max_right _ _)
  have hBh0 : 0 ≤ Bh + 1 := by rw [hBh]; linarith [le_max_left B B₂]
  obtain ⟨D, hD, hEE⟩ := EE_norm hp0 hBh0
  set κ := η / (48 * D) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨θ₁, θ₂, m1, m2, M1, M2, ε₁, hε₁, hd₁⟩ := avg_diff hk' hk₂' hγ0.le hγ4 hκ0
  obtain ⟨θ₃, θ₄, m3, m4, M3, M4, ε₂, hε₂, hd₂⟩ := avg_diff hk' hk' hγ0.le hγ4 hκ0
  refine ⟨γ, min ε₁ ε₂, 4 / η * (2 + 4 * E), hγ0, by nlinarith, hγ4, lt_min hε₁ hε₂, ?_, ?_⟩
  · have h1 : 1 ≤ 4 / η := by rw [one_le_div hη]; linarith
    nlinarith
  intro φ hφ a b N N' hN g g0 q A hg hg0 hq heq hfin
  have hφ₁ := hφ.mono (min_le_left ε₁ ε₂)
  have hφ₂ := hφ.mono (min_le_right ε₁ ε₂)
  have hgb := hg.bd hp0
  have hcg := Bd.cvR hφ hgb
  have hL := kap_bd H hp hg
  have hK := Bd.opR hk hgb
  have hK₂ := Bd.opR hk₂ hgb
  have hKc := Bd.opR hk hcg
  have hrb : Bd fun y => opR kap g y - opR (kS B₂) g y + q y := (hL.sub hK₂).add hq
  have hTb : Bd (tP B B₂ g g0 q a) := Bd.opR hk (hg0.add (hrb.duh a))
  have hJ₂ : Bd (opR (kS B) (duh a (opR (kS B₂) g))) := Bd.opR hk (hK₂.duh a)
  have hJ₃ : Bd (opR (kS B) (duh a (opR (kS B) (cvR φ g)))) := Bd.opR hk (hKc.duh a)
  have hφm : Measurable fun y => ENNReal.ofReal (φ y) := hφ.meas.ennreal_ofReal
  have hmassφ : (∫⁻ y, ENNReal.ofReal (φ y)) ≠ ⊤ := by rw [hφ.mass]; exact ENNReal.one_ne_top
  have hEm : Measurable (Function.uncurry expK) := expK_meas
  have hagm := aE_meas hg.1
  have hqm := aE_meas hq.1
  have hg0m := aE_meas hg0.1
  set X := N (aE g) with hX
  set Y := N (aE g0) with hY
  set Z := N' (aE q) with hZ
  -- the first piece of the average
  have hT : N' (aE (tP B B₂ g g0 q a)) ≤ ENNReal.ofReal E * (Y + ENNReal.ofReal (1 + η / 4) * (ENNReal.ofReal s₂ * X + Z)) := by
    have hm0 := lft_kop_meas (kRB_meas (2 * B) B₂) hagm
    have hm := hm0.add hqm
    have hmd := duK_meas hEm a hm
    calc _ ≤ N' (fun z => ENNReal.ofReal Cb * lft (kop (kBx (2 * B)))
          (fun y => aE g0 y + duK expK a (fun y => lft (kop (kRB (2 * B) B₂)) (aE g) y + aE q y) y) z) :=
          hN.mono' fun z _ => tP_abs H hp hk hB₂0 hg hq z
      _ ≤ ENNReal.ofReal Cb * (ENNReal.ofReal s * (Y + ENNReal.ofReal (1 + η / 4) * (ENNReal.ofReal s₂ * X + Z))) := by
          refine (hN.smul' ENNReal.ofReal_ne_top).trans (mul_le_mul_right ((hbox hN (hg0m.add hmd)).trans (mul_le_mul_right ?_ _)) _)
          refine (hN.add hg0m hmd).trans (add_le_add le_rfl ?_)
          refine (hN.duh hEm ENNReal.ofReal_ne_top hmass hm).trans (mul_le_mul_right ?_ _)
          exact (hN.add' hm0 hqm).trans (add_le_add (hnear B₂ le_rfl hN hagm) le_rfl)
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCb.le]
  -- the averages
  have hP₂ := avg_norm hN hφ₁ hD.le hκ0.le (fun {_} hθ hM {_} hH => hEE hN hθ hκ0.le hM hH) m1 m2 M1 M2 hJ₂ hagm (hd₁ a g hgb)
  have hP₃ := avg_norm hN hφ₂ hD.le hκ0.le (fun {_} hθ hM {_} hH => hEE hN hθ hκ0.le hM hH) m3 m4 M3 M4 hJ₃ (aE_meas hcg.1) (hd₂ a (cvR φ g) hcg)
  have hcgN : N (aE (cvR φ g)) ≤ X := by
    calc _ ≤ N (cnv (fun y => ENNReal.ofReal (φ y)) (aE g)) := hN.mono fun z _ => cvR_abs hφ.nonneg g z
      _ ≤ 1 * X := by rw [← hφ.mass]; exact hN.conv hφm hmassφ hagm
      _ = X := one_mul X
  -- the part of the average that is not smooth
  set K := opR (kS B) g with hKdef
  have hPbd : N' (fun z => ENNReal.ofReal |K z - cvR φ K z|) ≤ N' (aE (tP B B₂ g g0 q a)) + N' (aE (tP B B₂ g g0 q a)) +
      ENNReal.ofReal (3 * (D * κ)) * X + ENNReal.ofReal (3 * (D * κ)) * X := by
    have hdm : ∀ {J : STV → ℝ}, Bd J → Measurable fun z => ENNReal.ofReal |J z - cvR φ J z| := fun {J} hJ =>
      aE_meas (hJ.1.sub (Bd.cvR hφ hJ).1)
    have hTm := aE_meas hTb.1
    have hcT := cnv_meas hφm hTm
    calc _ ≤ N' (fun z => ((aE (tP B B₂ g g0 q a) z + cnv (fun y => ENNReal.ofReal (φ y)) (aE (tP B B₂ g g0 q a)) z) +
          ENNReal.ofReal |opR (kS B) (duh a (opR (kS B₂) g)) z - cvR φ (opR (kS B) (duh a (opR (kS B₂) g))) z|) +
          ENNReal.ofReal |opR (kS B) (duh a (opR (kS B) (cvR φ g))) z - cvR φ (opR (kS B) (duh a (opR (kS B) (cvR φ g)))) z|) := by
          refine hN.mono' fun z hz => ?_
          rw [cv_split hφ hTb hJ₂ hJ₃ (fun x => av_split H hp hB0 hB₂0 hφ hg hg0 hq heq (z := (z.1, x, z.2.2)) hz)]
          refine (ofReal_abs3 _ _ _ _).trans ?_
          gcongr
          · exact le_rfl
          · exact cvR_abs hφ.nonneg _ z
      _ ≤ _ := hN.add' ((hTm.add hcT).add (hdm hJ₂)) (hdm hJ₃)
      _ ≤ _ := by
          refine add_le_add ((hN.add' (hTm.add hcT) (hdm hJ₂)).trans (add_le_add ((hN.add' hTm hcT).trans (add_le_add le_rfl ?_)) hP₂))
            (hP₃.trans (mul_le_mul_right hcgN _))
          refine (hN.conv' hφm hmassφ hTm).trans (le_of_eq ?_)
          rw [hφ.mass, one_mul]
  -- the whole inequality
  have hPm : Measurable fun z => ENNReal.ofReal |K z - cvR φ K z| := aE_meas (hK.1.sub (Bd.cvR hφ hK).1)
  have hRm := lft_kop_meas (kRE_meas B) hagm
  have hmain : X ≤ Y + ENNReal.ofReal (1 + η / 4) * ((ENNReal.ofReal (1 - η) * X + N' (fun z => ENNReal.ofReal |K z - cvR φ K z|)) + Z) := by
    have hsum := (hRm.add hPm).add hqm
    calc X ≤ N (fun z => aE g0 z + duK expK a (fun y => (lft (kop (kRE B)) (aE g) y + ENNReal.ofReal |K y - cvR φ K y|) + aE q y) z) := by
          refine hN.mono fun z hz => ?_
          have h1 : aE g z ≤ aE g0 z + aE (duh a (linR B φ g q)) z := by
            refine le_trans (le_of_eq ?_) (aE_add g0 (duh a (linR B φ g q)) z)
            unfold aE; rw [heq z hz]
          refine h1.trans (add_le_add le_rfl ((duh_abs a _ z).trans (duK_mono fun r _ => ?_)))
          have h2 : linR B φ g q = fun y => ((opR kap g y - K y) + (K y - cvR φ K y)) + q y := by
            funext y; unfold linR; ring
          rw [h2]
          refine (aE_add (fun y => (opR kap g y - K y) + (K y - cvR φ K y)) q _).trans (add_le_add ?_ le_rfl)
          exact (aE_add (fun y => opR kap g y - K y) (fun y => K y - cvR φ K y) _).trans (add_le_add (kap_rest H hp hg B _) le_rfl)
      _ ≤ _ := hN.add hg0m (duK_meas hEm a hsum)
      _ ≤ _ := by
          refine add_le_add le_rfl ((hN.duh hEm ENNReal.ofReal_ne_top hmass hsum).trans (mul_le_mul_right ?_ _))
          refine (hN.add' (hRm.add hPm) hqm).trans (add_le_add ((hN.add' hRm hPm).trans (add_le_add (hrest hN hagm) le_rfl)) le_rfl)
  -- arithmetic
  have hCpos : 0 < 4 / η * (2 + 4 * E) := by positivity
  by_cases hYt : Y = ⊤
  · rw [hYt, top_add, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hCpos)]; exact le_top
  by_cases hZt : Z = ⊤
  · rw [hZt, add_top, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hCpos)]; exact le_top
  have hall := hmain.trans (add_le_add le_rfl (mul_le_mul_right (add_le_add (add_le_add le_rfl (hPbd.trans
    (add_le_add (add_le_add (add_le_add hT hT) le_rfl) le_rfl))) le_rfl) _))
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hYt, ← ENNReal.ofReal_toReal hZt] at hall ⊢
  set x := X.toReal
  set y := Y.toReal
  set z := Z.toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have h1η : 0 ≤ 1 - η := by linarith
  have hDκ : 0 ≤ 3 * (D * κ) := by positivity
  have e1 : ENNReal.ofReal s₂ * ENNReal.ofReal x + ENNReal.ofReal z = ENNReal.ofReal (s₂ * x + z) := by
    rw [← ENNReal.ofReal_mul hs₂0.le, ← ENNReal.ofReal_add (by positivity) hz0]
  have e2 : ENNReal.ofReal E * (ENNReal.ofReal y + ENNReal.ofReal (1 + η / 4) * ENNReal.ofReal (s₂ * x + z)) =
      ENNReal.ofReal (E * (y + (1 + η / 4) * (s₂ * x + z))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hy0 (by positivity), ← ENNReal.ofReal_mul hE0.le]
  rw [e1, e2, ← ENNReal.ofReal_mul hDκ, ← ENNReal.ofReal_mul h1η, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hz0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hy0 (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hall
  rw [← ENNReal.ofReal_add hy0 hz0, ← ENNReal.ofReal_mul hCpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 : E * s₂ = η / 32 := by rw [hs₂]; field_simp
  have a2 : D * κ = η / 48 := by rw [hκ]; field_simp
  exact decay_arith hη hη1 hE0.le hx0 hy0 hz0 a1 a2 hall

end DiffusionWaves.SplitAux
