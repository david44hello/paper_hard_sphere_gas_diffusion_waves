-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Rate.LocalNormalized
public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Fluid.WavesDefs
public import DiffusionWaves.Fluid.WaveMass
public import DiffusionWaves.Fluid.WaveEquation
public import DiffusionWaves.Fluid.BecomesWaves

public import DiffusionWaves.Line.Theorem11

public import DiffusionWaves.Rate.IntegrableEntropy

public import DiffusionWaves.Rate.TheoremFive

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def clWeight (p : ℝ) (f : Phase → ℝ) (z : Phase) : ℝ :=
  ang z.2 ^ p * f z

private noncomputable def clSize (F : Phase → ℝ) : ℝ≥0∞ :=
  ⨆ z : Phase, ENNReal.ofReal |F z|

private lemma cl_point (F : Phase → ℝ) (z : Phase) :
    ENNReal.ofReal |F z| ≤ clSize F :=
  le_iSup (fun y : Phase => ENNReal.ofReal |F y|) z

private lemma cl_norm (p : ℝ) (f : Phase → ℝ) :
    phaseNorm p f = essSup (fun z : Phase => ENNReal.ofReal |clWeight p f z|) volume := by
  have he :
      (fun z : Phase => ENNReal.ofReal |clWeight p f z|) =
        (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f z|)) := by
    funext z
    rw [clWeight, abs_mul, abs_of_nonneg (ec_rpow_nonneg p z.2)]
  rw [he]
  rfl

private lemma cl_ae (p : ℝ) (f : Phase → ℝ) :
    ∀ᵐ z : Phase ∂volume, ENNReal.ofReal |clWeight p f z| ≤ phaseNorm p f := by
  rw [cl_norm]
  apply ae_le_essSup
  exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩

private lemma cl_triangle (p : ℝ) (f g : Phase → ℝ) :
    phaseNorm p f ≤ phaseNorm p g + phaseNorm p (fun z => f z - g z) := by
  rw [cl_norm p f]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [cl_ae p g, cl_ae p (fun z => f z - g z)] with z hg hd
  have he : clWeight p f z =
      clWeight p g z + clWeight p (fun y => f y - g y) z := by
    unfold clWeight
    ring
  calc
    ENNReal.ofReal |clWeight p f z| ≤
        ENNReal.ofReal (|clWeight p g z| + |clWeight p (fun y => f y - g y) z|) := by
      apply ENNReal.ofReal_le_ofReal
      rw [he]
      exact abs_add_le _ _
    _ = ENNReal.ofReal |clWeight p g z| +
        ENNReal.ofReal |clWeight p (fun y => f y - g y) z| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add hg hd

private lemma cl_sub_comm (p : ℝ) (f g : Phase → ℝ) :
    phaseNorm p (fun z => g z - f z) = phaseNorm p (fun z => f z - g z) := by
  rw [cl_norm, cl_norm]
  have he :
      (fun z : Phase => ENNReal.ofReal |clWeight p (fun y => g y - f y) z|) =
        (fun z : Phase => ENNReal.ofReal |clWeight p (fun y => f y - g y) z|) := by
    funext z
    simp only [clWeight, abs_mul]
    rw [abs_sub_comm (g z) (f z)]
  rw [he]

private lemma cl_ess {F : Phase → ℝ} (hc : Continuous F) :
    essSup (fun z : Phase => ENNReal.ofReal |F z|) volume = clSize F := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    exact ae_of_all _ (cl_point F)
  · let a := essSup (fun z : Phase => ENNReal.ofReal |F z|) volume
    have ha : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal |F z| ≤ a := by
      apply ae_le_essSup
      exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    refine iSup_le fun z => ?_
    change ENNReal.ofReal |F z| ≤ a
    by_contra! hz
    have ho : IsOpen {y : Phase | a < ENNReal.ofReal |F y|} :=
      isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hc.abs)
    have hn : volume {y : Phase | a < ENNReal.ofReal |F y|} = 0 := by
      apply measure_mono_null _ (ae_iff.mp ha)
      intro y hy
      exact not_le.mpr hy
    exact (ho.measure_pos volume ⟨z, hz⟩).ne' hn

private lemma cl_size_scale (F : Phase → ℝ) {s : ℝ} (hs : 0 < s) :
    clSize (fun z => F (z.1 / s, z.2)) = clSize F := by
  apply le_antisymm
  · exact iSup_le fun z => cl_point F (z.1 / s, z.2)
  · refine iSup_le fun z => ?_
    have h := cl_point (fun y : Phase => F (y.1 / s, y.2)) (z.1 * s, z.2)
    have he : z.1 * s / s = z.1 := by field_simp
    simpa only [he, Prod.mk.eta] using h

private lemma cl_norm_scale (p : ℝ) (f F : Phase → ℝ) {s : ℝ} (hs : 0 < s)
    (hc : Continuous F) (he : ∀ z : Phase, s * clWeight p f z = F (z.1 / s, z.2)) :
    ENNReal.ofReal s * phaseNorm p f = clSize F := by
  have hw : Continuous (clWeight p f) := by
    have he' : clWeight p f = fun z : Phase => F (z.1 / s, z.2) / s := by
      funext z
      rw [← he z]
      field_simp
    rw [he']
    exact (hc.comp ((continuous_fst.div_const s).prodMk continuous_snd)).div_const s
  rw [cl_norm, cl_ess hw, ← cl_size_scale F hs]
  unfold clSize
  rw [ENNReal.mul_iSup]
  apply iSup_congr
  intro z
  change ENNReal.ofReal s * ENNReal.ofReal |clWeight p f z| =
    ENNReal.ofReal |F (z.1 / s, z.2)|
  rw [← he z, abs_mul, abs_of_pos hs, ENNReal.ofReal_mul hs.le]

private lemma cl_size_zero {F : Phase → ℝ} (h : clSize F = 0) :
    ∀ z, F z = 0 := by
  intro z
  have hz := cl_point F z
  rw [h] at hz
  have he : ENNReal.ofReal |F z| = 0 := le_antisymm hz bot_le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (abs_nonneg _))

private def ClGood (F : Phase → ℝ) : Prop :=
  Continuous F ∧ (∃ B : ℝ, ∀ z, |F z| ≤ B) ∧
    ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ z : Phase, R ≤ |z.1| → |F z| ≤ ε

private lemma cl_good_finite {F : Phase → ℝ} (h : ClGood F) : clSize F < ⊤ := by
  obtain ⟨B, hB⟩ := h.2.1
  exact lt_of_le_of_lt
    (show clSize F ≤ ENNReal.ofReal B from
      iSup_le fun z => ENNReal.ofReal_le_ofReal (hB z))
    ENNReal.ofReal_lt_top

private lemma cl_good_add {F G : Phase → ℝ} (hf : ClGood F) (hg : ClGood G) :
    ClGood (fun z => F z + G z) := by
  refine ⟨hf.1.add hg.1, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := hf.2.1
    obtain ⟨B, hB⟩ := hg.2.1
    exact ⟨A + B, fun z => (abs_add_le _ _).trans (add_le_add (hA z) (hB z))⟩
  · intro ε hε
    obtain ⟨R, hR⟩ := hf.2.2 (ε / 2) (by positivity)
    obtain ⟨S, hS⟩ := hg.2.2 (ε / 2) (by positivity)
    refine ⟨max R S, fun z hz => ?_⟩
    have hr := hR z ((le_max_left _ _).trans hz)
    have hs := hS z ((le_max_right _ _).trans hz)
    exact (abs_add_le _ _).trans (by linarith)

private lemma cl_good_gauss {F : Phase → ℝ} {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hc : Continuous F)
    (hb : ∀ z : Phase, |F z| ≤ B * Real.exp (-z.1 ^ 2 / (4 * q))) :
    ClGood F := by
  have hq' : 0 < 4 * q := by positivity
  refine ⟨hc, ⟨B, ?_⟩, ?_⟩
  · intro z
    apply (hb z).trans
    have he : Real.exp (-z.1 ^ 2 / (4 * q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) hq'.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hB
  · intro ε hε
    refine ⟨max 1 (4 * q * (B / ε)), fun z hz => ?_⟩
    have hx : 1 ≤ |z.1| := (le_max_left _ _).trans hz
    have hy : 4 * q * (B / ε) ≤ |z.1| := (le_max_right _ _).trans hz
    have hs : |z.1| ≤ z.1 ^ 2 := by
      nlinarith [sq_abs z.1]
    have hd : B / ε ≤ z.1 ^ 2 / (4 * q) := by
      rw [le_div_iff₀ hq']
      nlinarith
    have he : B / ε ≤ Real.exp (z.1 ^ 2 / (4 * q)) := by
      linarith [Real.add_one_le_exp (z.1 ^ 2 / (4 * q))]
    apply (hb z).trans
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at he
    linarith

private noncomputable def clShift (F : Phase → ℝ) (d : ℝ) (z : Phase) : ℝ :=
  F (z.1 + d, z.2)

private noncomputable def clLarger (F G : Phase → ℝ) (z : Phase) : ℝ :=
  max |F z| |G z|

private noncomputable def clSum (A B C : Phase → ℝ) (d : ℝ) (z : Phase) : ℝ :=
  A (z.1 - d, z.2) + B (z.1 + d, z.2) + C z

private noncomputable def clPeak (A B C : Phase → ℝ) (d : ℝ) : Phase → ℝ :=
  clLarger (clLarger (clShift A (-d)) (clShift B d)) C

private noncomputable def clMax (A B C : Phase → ℝ) : ℝ≥0∞ :=
  max (max (clSize A) (clSize B)) (clSize C)

private lemma cl_size_shift (F : Phase → ℝ) (d : ℝ) :
    clSize (clShift F d) = clSize F := by
  apply le_antisymm
  · exact iSup_le fun z => cl_point F (z.1 + d, z.2)
  · refine iSup_le fun z => ?_
    have h := cl_point (clShift F d) (z.1 - d, z.2)
    simpa only [clShift, sub_add_cancel, Prod.mk.eta] using h

private lemma cl_larger_abs (F G : Phase → ℝ) (z : Phase) :
    |clLarger F G z| = max |F z| |G z| := by
  exact abs_of_nonneg ((abs_nonneg (F z)).trans (le_max_left _ _))

private lemma cl_size_larger (F G : Phase → ℝ) :
    clSize (clLarger F G) = max (clSize F) (clSize G) := by
  apply le_antisymm
  · refine iSup_le fun z => ?_
    rw [cl_larger_abs]
    rcases le_total |F z| |G z| with h | h
    · rw [max_eq_right h]
      exact (cl_point G z).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (cl_point F z).trans (le_max_left _ _)
  · apply max_le
    · refine iSup_le fun z => ?_
      apply le_trans _ (cl_point (clLarger F G) z)
      rw [cl_larger_abs]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · refine iSup_le fun z => ?_
      apply le_trans _ (cl_point (clLarger F G) z)
      rw [cl_larger_abs]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma cl_size_peak (A B C : Phase → ℝ) (d : ℝ) :
    clSize (clPeak A B C d) = clMax A B C := by
  simp only [clPeak, clMax, cl_size_larger, cl_size_shift]

private lemma cl_peak_abs (A B C : Phase → ℝ) (d : ℝ) (z : Phase) :
    |clPeak A B C d z| =
      max (max |A (z.1 - d, z.2)| |B (z.1 + d, z.2)|) |C z| := by
  simp only [clPeak, cl_larger_abs, clShift, sub_eq_add_neg]

private lemma cl_sum_cont {A B C : Phase → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (d : ℝ) :
    Continuous (clSum A B C d) := by
  unfold clSum
  exact ((ha.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).add
    (hb.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))).add hc

private lemma cl_three_aux (a b c : ℝ) :
    |a| ≤ |a + b + c| + |b| + |c| := by
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (a + b + c), le_abs_self b, le_abs_self c]
  · linarith [le_abs_self (a + b + c), neg_le_abs b, neg_le_abs c]

private lemma cl_three {a b c ε : ℝ} (hε : 0 < ε)
    (h : (|a| ≤ ε ∧ |b| ≤ ε) ∨ (|a| ≤ ε ∧ |c| ≤ ε) ∨ (|b| ≤ ε ∧ |c| ≤ ε)) :
    |a + b + c| ≤ max (max |a| |b|) |c| + 2 * ε ∧
      max (max |a| |b|) |c| ≤ |a + b + c| + 2 * ε := by
  have hu : |a + b + c| ≤ |a| + |b| + |c| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ha := cl_three_aux a b c
  have hb := cl_three_aux b a c
  have hc := cl_three_aux c a b
  rw [show b + a + c = a + b + c by ring] at hb
  rw [show c + a + b = a + b + c by ring] at hc
  have hma : |a| ≤ max (max |a| |b|) |c| :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hmb : |b| ≤ max (max |a| |b|) |c| :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hmc : |c| ≤ max (max |a| |b|) |c| := le_max_right _ _
  have hn := abs_nonneg (a + b + c)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  all_goals
    refine ⟨by linarith, max_le (max_le ?_ ?_) ?_⟩ <;> linarith

private lemma cl_apart {R d : ℝ} (hd : 2 * R ≤ d) (x : ℝ) :
    (R ≤ |x - d| ∧ R ≤ |x + d|) ∨
      (R ≤ |x - d| ∧ R ≤ |x|) ∨ (R ≤ |x + d| ∧ R ≤ |x|) := by
  by_cases hx : R ≤ |x|
  · by_cases hm : R ≤ |x - d|
    · exact Or.inr (Or.inl ⟨hm, hx⟩)
    · have ht := abs_lt.mp (lt_of_not_ge hm)
      exact Or.inr (Or.inr ⟨by linarith [le_abs_self (x + d)], hx⟩)
  · have ht := abs_lt.mp (lt_of_not_ge hx)
    exact Or.inl ⟨by linarith [neg_le_abs (x - d)], by linarith [le_abs_self (x + d)]⟩

private lemma cl_size_compare {F G : Phase → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, |F z| ≤ |G z| + δ) :
    clSize F ≤ clSize G + ENNReal.ofReal δ := by
  refine iSup_le fun z => ?_
  calc
    ENNReal.ofReal |F z| ≤ ENNReal.ofReal (|G z| + δ) :=
      ENNReal.ofReal_le_ofReal (h z)
    _ = ENNReal.ofReal |G z| + ENNReal.ofReal δ :=
      ENNReal.ofReal_add (abs_nonneg _) hδ
    _ ≤ _ := add_le_add (cl_point G z) le_rfl

private lemma cl_separate {A B C : Phase → ℝ}
    (ha : ClGood A) (hb : ClGood B) (hc : ClGood C) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ d ≥ R,
      clSize (clSum A B C d) ≤ clMax A B C + ENNReal.ofReal (2 * ε) ∧
      clMax A B C ≤ clSize (clSum A B C d) + ENNReal.ofReal (2 * ε) := by
  obtain ⟨R₁, h₁⟩ := ha.2.2 ε hε
  obtain ⟨R₂, h₂⟩ := hb.2.2 ε hε
  obtain ⟨R₃, h₃⟩ := hc.2.2 ε hε
  let R := max (max R₁ R₂) R₃
  have hr₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hr₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hr₃ : R₃ ≤ R := le_max_right _ _
  refine ⟨2 * R, fun d hd => ?_⟩
  have hpt (z : Phase) :
      |clSum A B C d z| ≤ |clPeak A B C d z| + 2 * ε ∧
      |clPeak A B C d z| ≤ |clSum A B C d z| + 2 * ε := by
    rw [cl_peak_abs]
    unfold clSum
    apply cl_three hε
    rcases cl_apart hd z.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨h₁ (z.1 - d, z.2) (hr₁.trans hx),
        h₂ (z.1 + d, z.2) (hr₂.trans hy)⟩
    · exact Or.inr (Or.inl ⟨h₁ (z.1 - d, z.2) (hr₁.trans hx),
        h₃ z (hr₃.trans hy)⟩)
    · exact Or.inr (Or.inr ⟨h₂ (z.1 + d, z.2) (hr₂.trans hx),
        h₃ z (hr₃.trans hy)⟩)
  rw [← cl_size_peak A B C d]
  exact ⟨cl_size_compare (by positivity) (fun z => (hpt z).1),
    cl_size_compare (by positivity) (fun z => (hpt z).2)⟩

private lemma cl_small_add {a b : ℝ≥0∞} (h : a < b) :
    ∃ ε > (0 : ℝ), a + ENNReal.ofReal (2 * ε) < b := by
  have hc : Continuous (fun r : ℝ => a + ENNReal.ofReal (2 * r)) :=
    continuous_const.add
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have ht : Tendsto (fun r : ℝ => a + ENNReal.ofReal (2 * r)) (𝓝[>] 0) (𝓝 a) := by
    have ht' : Tendsto (fun r : ℝ => a + ENNReal.ofReal (2 * r)) (𝓝[>] 0)
        (𝓝 (a + ENNReal.ofReal (2 * 0))) :=
      hc.continuousWithinAt
    simpa using ht'
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (hp.and ((tendsto_order.1 ht).2 b h)).exists

private lemma cl_sum_tendsto {A B C : Phase → ℝ}
    (ha : ClGood A) (hb : ClGood B) (hc : ClGood C)
    {d : ℝ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun t => clSize (clSum A B C (d t))) atTop (𝓝 (clMax A B C)) := by
  apply tendsto_order.2
  constructor
  · intro a h
    obtain ⟨ε, hε, he⟩ := cl_small_add h
    obtain ⟨R, hR⟩ := cl_separate ha hb hc hε
    filter_upwards [hd.eventually (eventually_ge_atTop R)] with t ht
    by_contra! hle
    exact (not_le.mpr he) ((hR (d t) ht).2.trans (add_le_add hle le_rfl))
  · intro b h
    obtain ⟨ε, hε, he⟩ := cl_small_add h
    obtain ⟨R, hR⟩ := cl_separate ha hb hc hε
    filter_upwards [hd.eventually (eventually_ge_atTop R)] with t ht
    exact lt_of_le_of_lt (hR (d t) ht).1 he

private lemma cl_transfer {a b e : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hab : ∀ t, a t ≤ b t + e t) (hba : ∀ t, b t ≤ a t + e t) :
    Tendsto b atTop (𝓝 L) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨u, hru, hu⟩ := exists_between hr
    have ht : Tendsto (fun t => r + e t) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add he
    filter_upwards [(tendsto_order.1 ha).1 u hu,
      (tendsto_order.1 ht).2 u hru] with t hat het
    by_contra! h
    exact (not_le.mpr hat) ((hab t).trans ((add_le_add h le_rfl).trans het.le))
  · intro r hr
    have ht : Tendsto (fun t => a t + e t) atTop (𝓝 L) := by
      simpa using ha.add he
    filter_upwards [(tendsto_order.1 ht).2 r hr] with t ht'
    exact lt_of_le_of_lt (hba t) ht'

private lemma cl_ang_pos (v : Vec3) : 0 < ang v := by
  have h : 1 ≤ ang v := by
    simpa using ec_rpow_mono (show (0 : ℝ) ≤ 1 by norm_num) v
  exact zero_lt_one.trans_le h

private lemma cl_gas_pos (v : Vec3) : 0 < stdGas v := by
  change 0 < maxwellian 1 0 1 v
  rw [ErrDenseAux.exp_logM (by norm_num) (by norm_num)]
  exact Real.exp_pos _

private lemma cl_gas_cont : Continuous stdGas := by
  have he : stdGas = fun v => Real.exp (ErrDenseAux.logM 1 0 1 v) := by
    funext v
    exact ErrDenseAux.exp_logM (by norm_num) (by norm_num) 0 v
  rw [he]
  unfold ErrDenseAux.logM
  fun_prop

private noncomputable def clFactor (p : ℝ) (v : Vec3) : ℝ :=
  ang v ^ p * stdGas v

private lemma cl_factor_pos (p : ℝ) (v : Vec3) : 0 < clFactor p v :=
  mul_pos (Real.rpow_pos_of_pos (cl_ang_pos v) p) (cl_gas_pos v)

private lemma cl_factor_cont (p : ℝ) : Continuous (clFactor p) := by
  have hw : Continuous (fun v : Vec3 => ang v ^ p) :=
    ec_ang_cont.rpow_const (fun v => Or.inl (cl_ang_pos v).ne')
  exact hw.mul cl_gas_cont

private lemma cl_factor_bound {p : ℝ} (hp : 6 < p) {P : Vec3 → ℝ}
    (hP : QuadWeight P) :
    ∃ K ≥ (0 : ℝ), ∀ v, |clFactor p v * P v| ≤ K := by
  obtain ⟨Φ, hΦ, hP'⟩ := hP.2
  obtain ⟨K, hK, hk⟩ := ErrDenseAux.maxwellian_le_ang
    (P := 1) (by norm_num) (q := p + 2) (by linarith)
  have hbox : ErrDenseAux.ParBox 1 1 0 1 := by
    constructor <;> norm_num
  have hK' : 0 ≤ K := by linarith
  refine ⟨K * Φ, mul_nonneg hK' hΦ, fun v => ?_⟩
  have ha := cl_ang_pos v
  have hg : stdGas v ≤ K * ang v ^ (-(p + 2)) := hk 1 0 1 hbox v
  have hw := ec_rpow_nonneg p v
  calc
    |clFactor p v * P v| = ang v ^ p * stdGas v * |P v| := by
      rw [abs_mul, abs_of_pos (cl_factor_pos p v)]
      rfl
    _ ≤ ang v ^ p * (K * ang v ^ (-(p + 2))) * (Φ * ang v ^ (2 : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hg hw) (hP' v) (abs_nonneg _)
      exact mul_nonneg hw (mul_nonneg hK' (ec_rpow_nonneg _ _))
    _ = K * Φ * (ang v ^ p * ang v ^ (-(p + 2)) * ang v ^ (2 : ℝ)) := by ring
    _ = K * Φ := by
      rw [← Real.rpow_add ha, ← Real.rpow_add ha,
        show p + -(p + 2) + 2 = 0 by ring, Real.rpow_zero, mul_one]

private def ClKernel (q : ℝ) (k : ℝ → ℝ) : Prop :=
  Continuous k ∧ ∃ M ≥ (0 : ℝ), ∀ x, |k x| ≤ M * Real.exp (-x ^ 2 / (4 * q))

private lemma cl_heat_abs (q m x : ℝ) :
    |heatWave q m 1 x| =
      |m / Real.sqrt (4 * Real.pi * q)| * Real.exp (-x ^ 2 / (4 * q)) := by
  simp only [heatWave, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma cl_heat_kernel (q m : ℝ) : ClKernel q (heatWave q m 1) := by
  constructor
  · unfold heatWave
    fun_prop
  · exact ⟨|m / Real.sqrt (4 * Real.pi * q)|, abs_nonneg _,
      fun x => (cl_heat_abs q m x).le⟩

private lemma cl_sound_kernel {D : ℝ} (hD : 0 < D) (m : ℝ) :
    ClKernel D (soundWave (5 / 3) D m 1) := by
  let a : ℝ := -(8 * D / ((5 : ℝ) / 3 + 1))
  let b := hopfQ (5 / 3) D m
  let φ := hopfPhi (5 / 3) D m 1
  have hf : soundWave (5 / 3) D m 1 =
      fun x => a * (b * heatWave D 1 1 x / φ x) := by
    funext x
    exact soundWave_formula hD (by norm_num) x
  have hc : Continuous φ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hopfPhi_hasDerivAt (γ := 5 / 3) (m := m) hD (by norm_num : (0 : ℝ) < 1) x).continuousAt
  have hφ : ∀ x, 0 < φ x := fun x => hopfPhi_pos (5 / 3) D m 1 x
  obtain ⟨δ, hδ, hlow⟩ := hopfPhi_lower (5 / 3) D m
  rw [hf]
  constructor
  · exact continuous_const.mul
      ((continuous_const.mul (cl_heat_kernel D 1).1).div hc (fun x => (hφ x).ne'))
  · refine ⟨|a| * (|b| * |1 / Real.sqrt (4 * Real.pi * D)| / δ),
      by positivity, fun x => ?_⟩
    rw [abs_mul, abs_div, abs_mul, cl_heat_abs, abs_of_pos (hφ x)]
    calc
      _ ≤ |a| * (|b| * (|1 / Real.sqrt (4 * Real.pi * D)| *
          Real.exp (-x ^ 2 / (4 * D))) / δ) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact div_le_div_of_nonneg_left (by positivity) hδ (hlow 1 x)
      _ = _ := by ring

private noncomputable def clTerm (p a : ℝ) (P : Vec3 → ℝ) (k : ℝ → ℝ)
    (z : Phase) : ℝ :=
  clFactor p z.2 * (a * P z.2 * k z.1)

private lemma cl_term_good {p q : ℝ} (hp : 6 < p) (hq : 0 < q) (a : ℝ)
    {P : Vec3 → ℝ} (hP : QuadWeight P) (hc : Continuous P)
    {k : ℝ → ℝ} (hk : ClKernel q k) :
    ClGood (clTerm p a P k) := by
  obtain ⟨K, hK, hb⟩ := cl_factor_bound hp hP
  obtain ⟨M, hM, hm⟩ := hk.2
  apply cl_good_gauss (B := |a| * K * M) hq (by positivity)
  · unfold clTerm
    exact ((cl_factor_cont p).comp continuous_snd).mul
      ((continuous_const.mul (hc.comp continuous_snd)).mul (hk.1.comp continuous_fst))
  · intro z
    have he : clTerm p a P k z = a * (clFactor p z.2 * P z.2) * k z.1 := by
      unfold clTerm
      ring
    rw [he, abs_mul, abs_mul]
    calc
      _ ≤ |a| * K * (M * Real.exp (-z.1 ^ 2 / (4 * q))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb z.2) (abs_nonneg _))
          (hm z.1) (abs_nonneg _) (by positivity)
      _ = _ := by ring

private noncomputable def clRight (p : ℝ) (V : FluidPar) (m : Fin 5 → ℝ) :
    Phase → ℝ :=
  clTerm p (1 / 2)
    (fun v => v 0 + (1 / (3 * Real.sqrt (5 / 3))) * ‖v‖ ^ 2)
    (soundWave (5 / 3) V.D (m 0) 1)

private noncomputable def clLeft (p : ℝ) (V : FluidPar) (m : Fin 5 → ℝ) :
    Phase → ℝ :=
  clTerm p (1 / 2)
    (fun v => v 0 + (-(1 / (3 * Real.sqrt (5 / 3)))) * ‖v‖ ^ 2)
    (soundWave (5 / 3) V.D (m 1) 1)

private noncomputable def clRest (p : ℝ) (V : FluidPar) (m : Fin 5 → ℝ)
    (z : Phase) : ℝ :=
  clTerm p (1 / 5) (fun v => ‖v‖ ^ 2 + (-5) * 1) (heatWave V.α (m 2) 1) z +
    clTerm p 1 (fun v => v 1) (heatWave V.μ₂ (m 3) 1) z +
    clTerm p 1 (fun v => v 2) (heatWave V.μ₂ (m 4) 1) z

private noncomputable def clLimit (p : ℝ) (V : FluidPar) (m : Fin 5 → ℝ) : ℝ≥0∞ :=
  clMax (clRight p V m) (clLeft p V m) (clRest p V m)

private lemma cl_coord_cont (i : Fin 3) : Continuous (fun v : Vec3 => v i) := by
  fun_prop

private lemma cl_par {V : FluidPar} (hV : IsGasPar V) :
    0 < V.D ∧ 0 < V.α ∧ 0 < V.μ₂ := by
  have hg := hV.γ_eq
  unfold FluidPar.D
  try rw [hg]
  cases V
  try dsimp only at *
  refine ⟨?_, ?_, ?_⟩ <;> first | assumption | positivity | (norm_num <;> positivity)

private lemma cl_profiles {p : ℝ} (hp : 6 < p) {V : FluidPar} (hV : IsGasPar V)
    (m : Fin 5 → ℝ) :
    ClGood (clRight p V m) ∧ ClGood (clLeft p V m) ∧ ClGood (clRest p V m) := by
  obtain ⟨hD, hα, hμ⟩ := cl_par hV
  have hn : Continuous (fun v : Vec3 => ‖v‖ ^ 2) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact cl_term_good hp hD (1 / 2)
      ((quad_coord 0).lin quad_sq (1 / (3 * Real.sqrt (5 / 3))))
      ((cl_coord_cont 0).add (continuous_const.mul hn))
      (cl_sound_kernel hD (m 0))
  · exact cl_term_good hp hD (1 / 2)
      ((quad_coord 0).lin quad_sq (-(1 / (3 * Real.sqrt (5 / 3)))))
      ((cl_coord_cont 0).add (continuous_const.mul hn))
      (cl_sound_kernel hD (m 1))
  · exact cl_good_add
      (cl_good_add
        (cl_term_good hp hα (1 / 5) (quad_sq.lin quad_one (-5))
          (hn.add (continuous_const.mul continuous_const)) (cl_heat_kernel V.α (m 2)))
        (cl_term_good hp hμ 1 (quad_coord 1) (cl_coord_cont 1)
          (cl_heat_kernel V.μ₂ (m 3))))
      (cl_term_good hp hμ 1 (quad_coord 2) (cl_coord_cont 2)
        (cl_heat_kernel V.μ₂ (m 4)))

private lemma cl_limit_finite {p : ℝ} (hp : 6 < p) {V : FluidPar}
    (hV : IsGasPar V) (m : Fin 5 → ℝ) : clLimit p V m < ⊤ := by
  obtain ⟨ha, hb, hc⟩ := cl_profiles hp hV m
  exact max_lt (max_lt (cl_good_finite ha) (cl_good_finite hb)) (cl_good_finite hc)

private lemma cl_heat_scale {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (m x : ℝ) :
    heatWave q m t x =
      (t ^ (1 / 2 : ℝ))⁻¹ * heatWave q m 1 (x / t ^ (1 / 2 : ℝ)) := by
  have hs : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hr : 0 < Real.sqrt (4 * Real.pi * q) := by positivity
  have he : -x ^ 2 / (4 * q * t) =
      -(x / t ^ (1 / 2 : ℝ)) ^ 2 / (4 * q) := by
    rw [div_pow, sqrt_sq_eq ht]
    field_simp <;> ring
  simp only [heatWave, mul_one]
  rw [Real.sqrt_mul (show 0 ≤ 4 * Real.pi * q by positivity),
    Real.sqrt_eq_rpow t, he]
  field_simp <;> ring

private lemma cl_scaled_coord {t : ℝ} (ht : 0 < t) (x c : ℝ) :
    t ^ (-(1 / 2) : ℝ) * (x - c * t) =
        x / t ^ (1 / 2 : ℝ) - c * t ^ (1 / 2 : ℝ) ∧
    t ^ (-(1 / 2) : ℝ) * (x + c * t) =
        x / t ^ (1 / 2 : ℝ) + c * t ^ (1 / 2 : ℝ) := by
  let s := t ^ (1 / 2 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hs2 : s ^ 2 = t := sqrt_sq_eq ht
  rw [Real.rpow_neg ht.le]
  change s⁻¹ * (x - c * t) = x / s - c * s ∧
    s⁻¹ * (x + c * t) = x / s + c * s
  rw [← hs2]
  constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
private lemma cl_wave_identity (p : ℝ) {V : FluidPar} (hV : IsGasPar V)
    (m : Fin 5 → ℝ) {t : ℝ} (ht : 0 < t) (z : Phase) :
    t ^ (1 / 2 : ℝ) * clWeight p (fiveWaves V m t) z =
      clSum (clRight p V m) (clLeft p V m) (clRest p V m)
        (Real.sqrt (5 / 3) * t ^ (1 / 2 : ℝ)) (z.1 / t ^ (1 / 2 : ℝ), z.2) := by
  obtain ⟨hD, hα, hμ⟩ := cl_par hV
  have hγ : (1 : ℝ) < 5 / 3 := by norm_num
  have hs : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  obtain ⟨hm, hp⟩ := cl_scaled_coord ht z.1 (Real.sqrt (5 / 3))
  apply mul_left_cancel₀ (inv_ne_zero hs.ne')
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  unfold clWeight fiveWaves
  rw [soundWave_scale (m := m 0) hγ hD ht,
    soundWave_scale (m := m 1) hγ hD ht, hm, hp, Real.rpow_neg ht.le]
  rw [cl_heat_scale hα ht (m 2), cl_heat_scale hμ ht (m 3),
    cl_heat_scale hμ ht (m 4)]
  simp only [clSum, clRight, clLeft, clRest, clTerm, clFactor]
  ring

private lemma cl_distance :
    Tendsto (fun t : ℝ => Real.sqrt (5 / 3) * t ^ (1 / 2 : ℝ)) atTop atTop := by
  let c := Real.sqrt (5 / 3)
  have hc : 0 < c := by unfold c; positivity
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop ((b / c) ^ 2)] with t ht hb
  have hs : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hsq := sqrt_sq_eq ht
  have hle : b / c ≤ t ^ (1 / 2 : ℝ) := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < b / c + t ^ (1 / 2 : ℝ) by linarith)]
  rw [div_le_iff₀ hc] at hle
  change b ≤ c * t ^ (1 / 2 : ℝ)
  linarith

private lemma cl_waves_tendsto {p : ℝ} (hp : 6 < p) {V : FluidPar}
    (hV : IsGasPar V) (m : Fin 5 → ℝ) :
    Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
      phaseNorm p (fiveWaves V m t)) atTop (𝓝 (clLimit p V m)) := by
  obtain ⟨ha, hb, hc⟩ := cl_profiles hp hV m
  have h := cl_sum_tendsto ha hb hc cl_distance
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  symm
  exact cl_norm_scale p (fiveWaves V m t) _
    (Real.rpow_pos_of_pos ht _) (cl_sum_cont ha.1 hb.1 hc.1 _)
    (cl_wave_identity p hV m ht)

private lemma cl_sound_mass_zero {D m : ℝ} (hD : 0 < D)
    (h : ∀ x, soundWave (5 / 3) D m 1 x = 0) : m = 0 := by
  have he := soundWave_mass (γ := 5 / 3) (m := m) (by norm_num) hD
    (by norm_num : (0 : ℝ) < 1)
  simpa [h] using he.symm

private lemma cl_heat_mass_zero {q m : ℝ} (hq : 0 < q)
    (h : ∀ x, heatWave q m 1 x = 0) : m = 0 := by
  have he := heatWave_mass (m := m) hq (by norm_num : (0 : ℝ) < 1)
  simpa [h] using he.symm

private lemma cl_sound_detect (p : ℝ) {D m d : ℝ} (hD : 0 < D) (hd : d ≠ 0)
    (h : ∀ z, clTerm p (1 / 2) (fun v => v 0 + d * ‖v‖ ^ 2)
      (soundWave (5 / 3) D m 1) z = 0) : m = 0 := by
  let v : Vec3 := WithLp.toLp 2 ![(0 : ℝ), 1, 0]
  have hv₀ : v 0 = 0 := by rfl
  have hv₁ : v 1 = 1 := by rfl
  have hv : v ≠ 0 := by
    intro he
    have hz : v 1 = 0 := by rw [he]; rfl
    linarith
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hP : v 0 + d * ‖v‖ ^ 2 ≠ 0 := by
    rw [hv₀, zero_add]
    exact mul_ne_zero hd (pow_ne_zero _ hn)
  apply cl_sound_mass_zero hD
  intro x
  have hx := h (x, v)
  change clFactor p v * (1 / 2 * (v 0 + d * ‖v‖ ^ 2) *
    soundWave (5 / 3) D m 1 x) = 0 at hx
  have hx' := (mul_eq_zero.mp hx).resolve_left (cl_factor_pos p v).ne'
  exact (mul_eq_zero.mp hx').resolve_left (mul_ne_zero (by norm_num) hP)

private lemma cl_rest_detect (p : ℝ) {V : FluidPar} (hα : 0 < V.α) (hμ : 0 < V.μ₂)
    (m : Fin 5 → ℝ) (h : ∀ z, clRest p V m z = 0) :
    m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 := by
  have he (x : ℝ) (v : Vec3) :
      1 / 5 * (‖v‖ ^ 2 + (-5) * 1) * heatWave V.α (m 2) 1 x +
        1 * v 1 * heatWave V.μ₂ (m 3) 1 x +
        1 * v 2 * heatWave V.μ₂ (m 4) 1 x = 0 := by
    apply (mul_eq_zero.mp (show clFactor p v *
      (1 / 5 * (‖v‖ ^ 2 + (-5) * 1) * heatWave V.α (m 2) 1 x +
        1 * v 1 * heatWave V.μ₂ (m 3) 1 x +
        1 * v 2 * heatWave V.μ₂ (m 4) 1 x) = 0 from ?_)).resolve_left
      (cl_factor_pos p v).ne'
    rw [mul_add, mul_add]
    exact h (x, v)
  have h₂ (x : ℝ) : heatWave V.α (m 2) 1 x = 0 := by
    have hx := he x 0
    norm_num at hx
    linarith
  let v : Vec3 := WithLp.toLp 2 ![(0 : ℝ), 1, 0]
  let w : Vec3 := WithLp.toLp 2 ![(0 : ℝ), 0, 1]
  have hv₁ : v 1 = 1 := by rfl
  have hv₂ : v 2 = 0 := by rfl
  have hw₁ : w 1 = 0 := by rfl
  have hw₂ : w 2 = 1 := by rfl
  have h₃ (x : ℝ) : heatWave V.μ₂ (m 3) 1 x = 0 := by
    simpa only [h₂ x, hv₁, hv₂, mul_zero, zero_mul, one_mul, zero_add, add_zero]
      using he x v
  have h₄ (x : ℝ) : heatWave V.μ₂ (m 4) 1 x = 0 := by
    simpa only [h₂ x, hw₁, hw₂, mul_zero, zero_mul, one_mul, zero_add, add_zero]
      using he x w
  exact ⟨cl_heat_mass_zero hα h₂, cl_heat_mass_zero hμ h₃, cl_heat_mass_zero hμ h₄⟩

private lemma cl_limit_detect (p : ℝ) {V : FluidPar} (hV : IsGasPar V)
    (m : Fin 5 → ℝ) (h : clLimit p V m = 0) : m = 0 := by
  obtain ⟨hD, hα, hμ⟩ := cl_par hV
  have hmax : max (max (clSize (clRight p V m)) (clSize (clLeft p V m)))
      (clSize (clRest p V m)) ≤ 0 := h.le
  obtain ⟨hab, hc⟩ := max_le_iff.mp hmax
  obtain ⟨ha, hb⟩ := max_le_iff.mp hab
  have ha' := cl_size_zero (le_antisymm ha bot_le)
  have hb' := cl_size_zero (le_antisymm hb bot_le)
  have hc' := cl_size_zero (le_antisymm hc bot_le)
  have h₀ : m 0 = 0 := cl_sound_detect p hD
    (d := 1 / (3 * Real.sqrt (5 / 3))) (by positivity) ha'
  have h₁ : m 1 = 0 := cl_sound_detect p hD
    (d := -(1 / (3 * Real.sqrt (5 / 3)))) (neg_ne_zero.mpr (by positivity)) hb'
  obtain ⟨h₂, h₃, h₄⟩ := cl_rest_detect p hα hμ m hc'
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

private lemma cl_limit_zero (p : ℝ) {V : FluidPar} (hV : IsGasPar V) :
    clLimit p V 0 = 0 := by
  have hD := (cl_par hV).1
  have hs (x : ℝ) : soundWave (5 / 3) V.D 0 1 x = 0 := by
    rw [soundWave_formula hD (by norm_num)]
    simp [hopfQ]
  simp [clLimit, clMax, clSize, clRight, clLeft, clRest, clTerm, hs, heatWave]

private lemma cl_solution_tendsto (H : CitedInputs) {p : ℝ} (hp : 6 < p)
    {V : FluidPar} (hV : IsGasPar V) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
      phaseNorm p (fun z => f t z - eqGas 1 0 1 z)) atTop
        (𝓝 (clLimit p V (fiveMasses f₀))) := by
  obtain ⟨g, hg, hu, ht⟩ := theorem_1_3 H hV hp hm h0 hn hi
  let W := fiveWaves V (fiveMasses f₀)
  let F := fun (t : ℝ) (z : Phase) => f t z - eqGas 1 0 1 z
  let s := fun t : ℝ => ENNReal.ofReal (t ^ (1 / 2 : ℝ))
  have he : Tendsto (fun t => s t * phaseNorm p (fun z => F t z - W t z))
      atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t htp
    apply congrArg (fun a : ℝ≥0∞ => s t * a)
    apply rate_norm_congr
    filter_upwards [hu f hf t htp] with z hz
    simp only [F, W, hz]
  have hw : Tendsto (fun t => s t * phaseNorm p (W t)) atTop
      (𝓝 (clLimit p V (fiveMasses f₀))) :=
    cl_waves_tendsto hp hV (fiveMasses f₀)
  change Tendsto (fun t => s t * phaseNorm p (F t)) atTop _
  apply cl_transfer hw he
  · intro t
    rw [← mul_add]
    have h := cl_triangle p (W t) (F t)
    rw [cl_sub_comm p (F t) (W t)] at h
    exact mul_le_mul_of_nonneg_left h (show 0 ≤ s t from bot_le)
  · intro t
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (cl_triangle p (F t) (W t))
      (show 0 ≤ s t from bot_le)

/-- **Corollary 7.2.** The limit of `t^{1/2} ‖f(t) - M‖_p` exists. It is a function of `p` and of the five numbers only, and it is zero only if all five are zero. -/
theorem corollary_7_2 (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ G : (Fin 5 → ℝ) → ℝ≥0∞, (∀ m, G m < ⊤ ∧ (G m = 0 ↔ m = 0)) ∧
    ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume →
        Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * phaseNorm p (fun z => f t z - eqGas 1 0 1 z)) atTop (𝓝 (G (fiveMasses f₀))) := by
  obtain ⟨V, hV⟩ := exists_gasPar H
  refine ⟨clLimit p V, ?_, ?_⟩
  · intro m
    refine ⟨cl_limit_finite hp hV m, cl_limit_detect p hV m, ?_⟩
    intro hm
    subst m
    exact cl_limit_zero p hV
  · intro f f₀ hf hm h0 hn hi
    exact cl_solution_tendsto H hp hV hf hm h0 hn hi

end DiffusionWaves
