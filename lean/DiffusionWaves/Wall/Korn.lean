-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.MeasureTheory.Integral.Prod

public import Mathlib.MeasureTheory.Function.L2Space

public import DiffusionWaves.Wall.KornAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The partial derivatives in the plane of `(t, x)`: `0` stands for `t` and `1` for `x`. -/
noncomputable def pd (k : Fin 2) (ζ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ζ q (if k = 0 then (1, 0) else (0, 1))

/-- `∂_i ψ + ∂_j φ = g₀ + ∂_t g₁ + ∂_x g₂` on the open set `A` in the sense of distributions. -/
def WeakSum (A : Set (ℝ × ℝ)) (ψ φ : ℝ × ℝ → ℝ) (i j : Fin 2) (g : Fin 3 → ℝ × ℝ → ℝ) : Prop :=
  ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → tsupport ζ ⊆ A →
    (∫ q in A, g 0 q * ζ q) - (∫ q in A, g 1 q * pd 0 ζ q) - (∫ q in A, g 2 q * pd 1 ζ q) =
      -(∫ q in A, ψ q * pd i ζ q) - ∫ q in A, φ q * pd j ζ q

private abbrev KPoint := ℝ × ℝ

local notation "KFun" => (KPoint → ℝ)

private abbrev KData := Fin 3 → KFun

private def kBox (p : KPoint) (r : ℝ) : Set KPoint :=
  Ioo p.1 (p.1 + r) ×ˢ Ioo p.2 (p.2 + r)

private def kUnit : Set KPoint :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private noncomputable abbrev kμ : Measure KPoint :=
  volume.restrict kUnit

private noncomputable def kPair (f z : KFun) : ℝ :=
  ∫ q, f q * z q ∂kμ

private noncomputable def kMass (z : KFun) : ℝ :=
  ∫ q, z q ∂kμ

private noncomputable def kEnergy (z : KFun) : ℝ :=
  ∫ q, z q ^ 2 ∂kμ

private noncomputable def kH (z : KFun) : ℝ :=
  kEnergy z + kEnergy (pd 0 z) + kEnergy (pd 1 z)

private noncomputable def kD (g : KData) : ℝ :=
  ∑ i, kEnergy (g i)

private lemma kEnergy_nonneg (f : KFun) : 0 ≤ kEnergy f := by
  exact integral_nonneg (fun _ => sq_nonneg _)

private lemma kH_nonneg (z : KFun) : 0 ≤ kH z := by
  unfold kH
  exact add_nonneg (add_nonneg (kEnergy_nonneg _) (kEnergy_nonneg _))
    (kEnergy_nonneg _)

private lemma kD_nonneg (g : KData) : 0 ≤ kD g := by
  exact Finset.sum_nonneg (fun _ _ => kEnergy_nonneg _)

private lemma k_mem_continuous {f : KFun} (hf : Continuous f) :
    MemLp f 2 kμ := by
  have h : MemLp f 2
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
  apply h.mono_measure
  apply Measure.restrict_mono _ le_rfl
  intro q hq
  exact ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩

private lemma k_pair_sub {f g z : KFun}
    (hf : MemLp f 2 kμ) (hg : MemLp g 2 kμ) (hz : MemLp z 2 kμ) :
    kPair (fun q => f q - g q) z = kPair f z - kPair g z := by
  unfold kPair
  simp_rw [sub_mul]
  exact integral_sub (hf.integrable_mul hz) (hg.integrable_mul hz)

private lemma k_pair_const (c : ℝ) (z : KFun) :
    kPair (fun _ => c) z = c * kMass z := by
  unfold kPair kMass
  exact integral_const_mul _ _

private lemma k_pair_const_mul (c : ℝ) (f z : KFun) :
    kPair (fun q => c * f q) z = c * kPair f z := by
  unfold kPair
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

private lemma k_pair_split {f z u v w : KFun} {c : ℝ}
    (hf : MemLp f 2 kμ) (hu : MemLp u 2 kμ)
    (hv : MemLp v 2 kμ) (hw : MemLp w 2 kμ)
    (he : z = fun q => u q + v q + c * w q) :
    kPair f z = kPair f u + kPair f v + c * kPair f w := by
  rw [he]
  unfold kPair
  have h₁ : Integrable (fun q => f q * u q) kμ := hf.integrable_mul hu
  have h₂ : Integrable (fun q => f q * v q) kμ := hf.integrable_mul hv
  have h₃ : Integrable (fun q => c * (f q * w q)) kμ :=
    (hf.integrable_mul hw).const_mul c
  have h₁₂ : Integrable (fun q => f q * u q + f q * v q) kμ := h₁.add h₂
  simp_rw [mul_add, mul_left_comm (f _) c]
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul]

private lemma k_pair_zero (z : KFun) :
    kPair (fun _ => 0) z = 0 := by
  simp [kPair]

private lemma k_energy_const_mul (c : ℝ) (f : KFun) :
    kEnergy (fun q => c * f q) = c ^ 2 * kEnergy f := by
  unfold kEnergy
  simp_rw [mul_pow]
  exact integral_const_mul _ _

private lemma k_energy_sub {f z : KFun}
    (hf : MemLp f 2 kμ) (hz : MemLp z 2 kμ) :
    kEnergy (fun q => f q - z q) =
      kEnergy f + kEnergy z - 2 * kPair f z := by
  unfold kEnergy kPair
  have h₁ := hf.integrable_sq
  have h₂ := hz.integrable_sq
  have h₃ : Integrable (fun q => 2 * (f q * z q)) kμ :=
    (hf.integrable_mul hz).const_mul (2 : ℝ)
  have h₁₂ : Integrable (fun q => f q ^ 2 + z q ^ 2) kμ := h₁.add h₂
  have he : (fun q => (f q - z q) ^ 2) =
      fun q => f q ^ 2 + z q ^ 2 - 2 * (f q * z q) := by
    funext q
    ring
  rw [he, integral_sub h₁₂ h₃, integral_add h₁ h₂, integral_const_mul]

private lemma k_young {f z : KFun} (hf : MemLp f 2 kμ)
    (hz : MemLp z 2 kμ) (L : ℝ) :
    2 * L * |kPair f z| ≤ L ^ 2 * kEnergy f + kEnergy z := by
  have h (a : ℝ) :
      2 * a * kPair f z ≤ a ^ 2 * kEnergy f + kEnergy z := by
    unfold kPair kEnergy
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf.integrable_sq.const_mul (a ^ 2)) hz.integrable_sq]
    apply integral_mono ((hf.integrable_mul hz).const_mul (2 * a))
      ((hf.integrable_sq.const_mul (a ^ 2)).add hz.integrable_sq)
    intro q
    change 2 * a * (f q * z q) ≤ a ^ 2 * f q ^ 2 + z q ^ 2
    nlinarith [sq_nonneg (a * f q - z q)]
  rcases le_total 0 (kPair f z) with hp | hn
  · rw [abs_of_nonneg hp]
    exact h L
  · rw [abs_of_nonpos hn]
    nlinarith only [h (-L)]

private lemma k_abs_three (a b c : ℝ) :
    |a + b - c| ≤ |a| + |b| + |c| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) (le_of_eq (abs_neg _)))

private lemma k_abs_diff (a b : ℝ) :
    |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private structure KTest (z : KFun) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) z
  compact : HasCompactSupport z
  inside : tsupport z ⊆ kUnit
  lp : MemLp z 2 kμ
  dlp : ∀ i, MemLp (pd i z) 2 kμ

private structure KTest₂ (z : KFun) : Prop where
  test : KTest z
  deriv : ∀ i, KTest (pd i z)
  mixed : pd 1 (pd 0 z) = pd 0 (pd 1 z)

/-- A regular divergence inverse on the unit square, with its first moments. -/
private def KLifting (K m n : ℝ) (η : KFun) : Prop :=
  KTest η ∧ ∀ z : KFun, KTest z →
    ∃ u v : KFun, KTest₂ u ∧ KTest₂ v ∧
      z = (fun q => pd 0 u q + pd 1 v q + kMass z * η q) ∧
      kMass u = m * kMass z - kPair Prod.fst z ∧
      kMass v = n * kMass z - kPair Prod.snd z ∧
      kH u + kH v ≤ K * kEnergy z ∧
      kH (pd 1 u) + kH (pd 1 v) + kH (pd 0 v) ≤ K * kH z

private lemma k_mk_test {z : KFun} (hz : ContDiff ℝ (⊤ : ℕ∞) z)
    (hc : HasCompactSupport z) (hs : tsupport z ⊆ kUnit) :
    KTest z := by
  refine ⟨hz, hc, hs, k_mem_continuous hz.continuous, ?_⟩
  intro i
  apply k_mem_continuous
  unfold pd
  exact (hz.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma k_test_deriv {z : KFun} (hz : KTest z) (i : Fin 2) :
    KTest (pd i z) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ z) :=
    hz.smooth.fderiv_right (by simp)
  have hs : tsupport (pd i z) ⊆ tsupport z := by
    apply closure_minimal _ (isClosed_tsupport z)
    intro q hq
    by_contra hn
    have he : z =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport z).isOpen_compl.mem_nhds hn] with y hy
      by_contra hne
      exact hy (subset_closure (show y ∈ Function.support z from hne))
    have he' : fderiv ℝ z q = 0 := by
      rw [he.fderiv_eq]
      simp
    exact hq (by simp [pd, he'])
  apply k_mk_test _ (hz.compact.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans hz.inside)
  unfold pd
  exact hd.clm_apply contDiff_const

private lemma k_test_second {z : KFun} (hz : KTest z) : KTest₂ z := by
  refine ⟨hz, k_test_deriv hz, ?_⟩
  funext q
  let e : Fin 2 → KPoint := fun i => if i = 0 then (1, 0) else (0, 1)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ z) :=
    hz.smooth.fderiv_right (by simp)
  have h (i j : Fin 2) :
      pd j (pd i z) q = fderiv ℝ (fderiv ℝ z) q (e j) (e i) := by
    let L : (KPoint →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
    change fderiv ℝ (L ∘ fderiv ℝ z) q (e j) = _
    rw [(L.hasFDerivAt.comp q (hd.differentiable (by simp) q).hasFDerivAt).fderiv]
    rfl
  rw [h, h]
  have hsym : IsSymmSndFDerivAt ℝ z q :=
    hz.smooth.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hsym _ _

private lemma k_smooth_dense {f : KFun} (hf : MemLp f 2 kμ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : KFun, ContDiff ℝ (⊤ : ℕ∞) g ∧
      kEnergy (fun q => f q - g q) < ε := by
  let F := hf.toLp f
  obtain ⟨G, hd, hG⟩ := Metric.dense_iff.mp
    (Lp.dense_hasCompactSupport_contDiff (μ := kμ) (p := 2) (by norm_num))
    F (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨g, he, _, hg⟩ := hG
  refine ⟨g, hg, ?_⟩
  have hnorm : kEnergy (fun q => f q - g q) = ‖F - G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    unfold kEnergy
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub F G, hf.coeFn_toLp, he] with q hq hfq hgq
    change F q = f q at hfq
    rw [hq, Pi.sub_apply, hfq, hgq]
    simp [sq, Real.inner_apply]
  rw [hnorm]
  have hd' : ‖F - G‖ < Real.sqrt ε := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm_sub] at hd
    exact hd
  nlinarith [Real.sq_sqrt hε.le, norm_nonneg (F - G)]

private noncomputable def kCut (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((n : ℝ) * (x * (1 - x)) - 1)

private lemma k_cut_bounds (n : ℕ) (x : ℝ) :
    0 ≤ kCut n x ∧ kCut n x ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma k_cut_eventually {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, kCut n x = 1 := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (x * (1 - x)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := (div_lt_iff₀ hp).mp (hN.trans_le hnn)
  exact Real.smoothTransition.one_of_one_le (by linarith)

private noncomputable def kTrunc (n : ℕ) (g : KFun) (q : KPoint) : ℝ :=
  g q * (kCut n q.1 * kCut n q.2)

private lemma k_trunc_test {g : KFun} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (n : ℕ) : KTest (kTrunc n g) := by
  let A : Set KPoint :=
    {q | 1 ≤ (n : ℝ) * (q.1 * (1 - q.1))} ∩
    {q | 1 ≤ (n : ℝ) * (q.2 * (1 - q.2))}
  have hA : IsClosed A := by
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  have hs : tsupport (kTrunc n g) ⊆ A := by
    apply closure_minimal _ hA
    intro q hq
    change g q * (kCut n q.1 * kCut n q.2) ≠ 0 at hq
    constructor
    · change 1 ≤ (n : ℝ) * (q.1 * (1 - q.1))
      by_contra! h
      have he : kCut n q.1 = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hq (by rw [he, zero_mul, mul_zero])
    · change 1 ≤ (n : ℝ) * (q.2 * (1 - q.2))
      by_contra! h
      have he : kCut n q.2 = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hq (by rw [he, mul_zero, mul_zero])
  have hi {x : ℝ} (h : 1 ≤ (n : ℝ) * (x * (1 - x))) :
      x ∈ Ioo (0 : ℝ) 1 := by
    have hp : 0 < x * (1 - x) := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hn
      linarith
    exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg (x - 1)]⟩
  have hin : tsupport (kTrunc n g) ⊆ kUnit := by
    intro q hq
    exact ⟨hi (hs hq).1, hi (hs hq).2⟩
  have hc : HasCompactSupport (kTrunc n g) := by
    apply (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset
      (isClosed_tsupport _)
    intro q hq
    have h := hin hq
    exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (kCut n) := by
    unfold kCut
    exact Real.smoothTransition.contDiff.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ =>
        (n : ℝ) * (x * (1 - x)) - 1) by fun_prop)
  exact k_mk_test (hg.mul ((hcut.comp contDiff_fst).mul
    (hcut.comp contDiff_snd))) hc hin

private lemma k_trunc_limit {f g : KFun} (hf : MemLp f 2 kμ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Tendsto (fun n => kEnergy (fun q => f q - kTrunc n g q)) atTop
      (𝓝 (kEnergy (fun q => f q - g q))) := by
  have hg' := k_mem_continuous hg.continuous
  unfold kEnergy
  refine tendsto_integral_of_dominated_convergence
    (fun q => 2 * (f q ^ 2 + g q ^ 2))
    (fun n => (hf.sub (k_trunc_test hg n).lp).integrable_sq.aestronglyMeasurable)
    ((hf.integrable_sq.add hg'.integrable_sq).const_mul 2) ?_ ?_
  · intro n
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    let a := kCut n q.1 * kCut n q.2
    have h₁ := k_cut_bounds n q.1
    have h₂ := k_cut_bounds n q.2
    have ha : 0 ≤ a := mul_nonneg h₁.1 h₂.1
    have ha' : a ≤ 1 :=
      (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans (by norm_num)
    have hb : (g q * a) ^ 2 ≤ g q ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    change (f q - g q * a) ^ 2 ≤ _
    nlinarith only [hb, sq_nonneg (f q + g q * a)]
  · filter_upwards [ae_restrict_mem
      (show MeasurableSet kUnit from measurableSet_Ioo.prod measurableSet_Ioo)]
      with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [k_cut_eventually hq.1, k_cut_eventually hq.2] with n h₁ h₂
    simp [kTrunc, h₁, h₂]

/-- Density of smooth compactly supported tests in the open square. -/
private lemma k_test_dense {f : KFun} (hf : MemLp f 2 kμ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : KFun, KTest z ∧ kEnergy (fun q => f q - z q) ≤ ε := by
  obtain ⟨g, hg, hsmall⟩ := k_smooth_dense hf hε
  obtain ⟨n, hn⟩ := ((k_trunc_limit hf hg).eventually
    (gt_mem_nhds hsmall)).exists
  exact ⟨kTrunc n g, k_trunc_test hg n, hn.le⟩

private lemma k_normalized_test :
    ∃ η : KFun, KTest η ∧ kMass η = 1 := by
  have h₁ : MemLp (fun _ : KPoint => (1 : ℝ)) 2 kμ :=
    k_mem_continuous continuous_const
  have he : kEnergy (fun _ => 1) = 1 := by
    change (∫ _q : KPoint in kUnit, (1 : ℝ) ^ 2
      ∂((volume : Measure ℝ).prod volume)) = 1
    simp [kUnit, Measure.real, Measure.prod_prod, Real.volume_Ioo]
  obtain ⟨z, hz, hsmall⟩ := k_test_dense h₁
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [k_energy_sub h₁ hz.lp, he, k_pair_const] at hsmall
  have hm : kMass z ≠ 0 := by
    intro h
    rw [h] at hsmall
    linarith [kEnergy_nonneg z]
  let η : KFun := fun q => (kMass z)⁻¹ * z q
  have hs : tsupport η ⊆ tsupport z := by
    apply closure_minimal _ (isClosed_tsupport z)
    intro q hq
    apply subset_closure
    show z q ≠ 0
    intro h
    exact hq (by simp [η, h])
  refine ⟨η, k_mk_test (contDiff_const.mul hz.smooth)
    (hz.compact.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans hz.inside), ?_⟩
  unfold kMass η
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hm

private def kCylinder : Set (ℝ × KPoint) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- Integration on the segments from the source to the averaging bump. -/
private noncomputable def kFlux (i : Fin 2) (η z : KFun) (q : KPoint) : ℝ :=
  ∫ p in kCylinder,
    (if i = 0 then p.2.1 else p.2.2) *
      η (q + (1 - p.1) • p.2) * z (q - p.1 • p.2)

private lemma k_flux_support {η z : KFun} (hη : KTest η) (hz : KTest z)
    (i : Fin 2) :
    HasCompactSupport (kFlux i η z) ∧ tsupport (kFlux i η z) ⊆ kUnit := by
  let S : Set (ℝ × KPoint × KPoint) :=
    Icc (0 : ℝ) 1 ×ˢ (tsupport η ×ˢ tsupport z)
  let L : ℝ × KPoint × KPoint → KPoint :=
    fun p => p.1 • p.2.1 + (1 - p.1) • p.2.2
  have hS : IsCompact S := isCompact_Icc.prod
    ((show IsCompact (tsupport η) from hη.compact).prod hz.compact)
  have hc : IsCompact (L '' S) := hS.image (by unfold L; fun_prop)
  have hs : tsupport (kFlux i η z) ⊆ L '' S := by
    apply closure_minimal _ hc.isClosed
    intro q hq
    by_contra hn
    apply hq
    unfold kFlux
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    have hm : MeasurableSet kCylinder :=
      measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [ae_restrict_mem hm] with p hp
    let a := q + (1 - p.1) • p.2
    let b := q - p.1 • p.2
    by_cases ha : η a = 0
    · change _ * η a * z b = 0
      rw [ha, mul_zero, zero_mul]
    by_cases hb : z b = 0
    · change _ * η a * z b = 0
      rw [hb, mul_zero]
    exfalso
    apply hn
    refine ⟨(p.1, a, b), ⟨hp.1, subset_closure ha, subset_closure hb⟩, ?_⟩
    change p.1 • a + (1 - p.1) • b = q
    unfold a b
    ext <;> simp <;> ring
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hconv : Convex ℝ kUnit :=
    (convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)
  exact hconv (hη.inside hp.2.1) (hz.inside hp.2.2)
    hp.1.1 (sub_nonneg.mpr hp.1.2) (by ring)

private abbrev KParam := ℝ × KPoint

private def kDirections : Set KPoint :=
  Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

private lemma k_cylinder_compact : IsCompact kCylinder :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma k_directions_compact : IsCompact kDirections :=
  isCompact_Icc.prod isCompact_Icc

private lemma k_test_zero {z : KFun} (hz : KTest z) {q : KPoint}
    (hq : q ∉ kUnit) : z q = 0 := by
  by_contra hn
  exact hq (hz.inside (subset_closure (show q ∈ Function.support z from hn)))

private lemma k_mass_global {z : KFun} (hz : KTest z) :
    kMass z = ∫ q, z q := by
  unfold kMass kμ
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ h => k_test_zero hz h)

private lemma k_pair_global {f z : KFun} (hf : Continuous f) (hz : KTest z) :
    Integrable (fun q => f q * z q) volume ∧
      kPair f z = ∫ q, f q * z q := by
  have hs : tsupport (fun q => f q * z q) ⊆ tsupport z := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro q hq
    apply subset_closure
    show z q ≠ 0
    intro h
    exact hq (by simp [h])
  have hc : HasCompactSupport (fun q => f q * z q) :=
    hz.compact.of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨(hf.mul hz.smooth.continuous).integrable_of_hasCompactSupport hc, ?_⟩
  unfold kPair kμ
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  rw [k_test_zero hz hq, mul_zero]

private lemma k_first_moment (L : KPoint →L[ℝ] ℝ)
    {z : KFun} (hz : KTest z) (i : Fin 2) :
    kPair L (pd i z) =
      -(L (if i = 0 then (1, 0) else (0, 1)) * kMass z) := by
  let e : KPoint := if i = 0 then (1, 0) else (0, 1)
  have hL (q : KPoint) : fderiv ℝ L q = L := L.hasFDerivAt.fderiv
  have h₁ : Integrable (fun q => fderiv ℝ L q e * z q) volume := by
    simp only [hL]
    exact (k_pair_global (f := fun _ => L e) continuous_const hz).1
  have h₂ := k_pair_global L.continuous (k_test_deriv hz i)
  have h₃ := k_pair_global L.continuous hz
  rw [h₂.2]
  change (∫ q, L q * fderiv ℝ z q e) = -(L e * kMass z)
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := ⇑L) (g := z) (v := e) h₁ h₂.1 h₃.1
    (fun _ _ => L.differentiableAt)
    (fun q _ => hz.smooth.differentiable (by simp) q)]
  simp only [hL, integral_const_mul, k_mass_global hz]

private lemma k_div_moments {u v η z : KFun}
    (hu : KTest u) (hv : KTest v) (hη : KTest η) (hz : KTest z)
    (hd : ∀ q, pd 0 u q + pd 1 v q = kMass η * z q - kMass z * η q)
    (L : KPoint →L[ℝ] ℝ) :
    L (1, 0) * kMass u + L (0, 1) * kMass v =
      kPair L η * kMass z - kMass η * kPair L z := by
  have he : (fun q => kMass η * z q) =
      fun q => pd 0 u q + pd 1 v q + kMass z * η q := by
    funext q
    rw [hd q, sub_add_cancel]
  have h := k_pair_split (k_mem_continuous L.continuous)
    (hu.dlp 0) (hv.dlp 1) hη.lp he
  have hm : kPair L (fun q => kMass η * z q) =
      kMass η * kPair L z := by
    unfold kPair
    simp_rw [mul_left_comm (L _) (kMass η)]
    exact integral_const_mul _ _
  rw [hm, k_first_moment L hu 0, k_first_moment L hv 1] at h
  norm_num at h
  linarith

private noncomputable def kCylD {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : KPoint × KParam → E)
    (a : KPoint × KParam) : KPoint →L[ℝ] E :=
  (fderiv ℝ F a).comp (ContinuousLinearMap.inl ℝ KPoint KParam)

private lemma k_cyl_slice {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : KPoint × KParam → E}
    (hF : Continuous F) (q : KPoint) :
    Integrable (fun p => F (q, p)) (volume.restrict kCylinder) := by
  have hc : Continuous (fun p => F (q, p)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  exact hc.continuousOn.integrableOn_compact k_cylinder_compact

private lemma k_cyl_D_smooth {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : KPoint × KParam → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (kCylD F) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by simp)
  unfold kCylD
  exact hd.clm_comp contDiff_const

private lemma k_cyl_partial {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : KPoint × KParam → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (q : KPoint) (p : KParam) :
    HasFDerivAt (fun x => F (x, p)) (kCylD F (q, p)) q := by
  let L := ContinuousLinearMap.inl ℝ KPoint KParam
  have he : (fun x : KPoint => (x, p)) =
      (fun x => L x + ((0 : KPoint), p)) := by
    funext x
    ext <;> simp [L]
  have hh : HasFDerivAt (fun x : KPoint => (x, p)) L q := by
    rw [he]
    exact L.hasFDerivAt.add_const _
  exact (hF.differentiable (by simp) (q, p)).hasFDerivAt.comp q hh

private lemma k_cyl_hasDeriv {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : KPoint × KParam → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (q : KPoint) :
    HasFDerivAt (fun x => ∫ p in kCylinder, F (x, p))
      (∫ p in kCylinder, kCylD F (q, p)) q := by
  have hd := k_cyl_D_smooth hF
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall q 1).prod k_cylinder_compact).exists_bound_of_continuousOn
      hd.continuous.continuousOn
  have hbound : ∀ᵐ p ∂volume.restrict kCylinder,
      ∀ x ∈ Metric.ball q 1, ‖kCylD F (x, p)‖ ≤ M := by
    filter_upwards [ae_restrict_mem k_cylinder_compact.measurableSet] with p hp
    intro x hx
    exact hM (x, p) ⟨Metric.ball_subset_closedBall hx, hp⟩
  have hi : Integrable (fun _ : KParam => M) (volume.restrict kCylinder) :=
    (show Continuous (fun _ : KParam => M) from continuous_const).continuousOn.integrableOn_compact
      k_cylinder_compact
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x p => F (x, p)) (F' := fun x p => kCylD F (x, p))
    (bound := fun _ => M) (Metric.ball_mem_nhds q zero_lt_one)
    ?_ (k_cyl_slice hF.continuous q)
    (k_cyl_slice hd.continuous q).aestronglyMeasurable hbound hi ?_
  · exact Eventually.of_forall
      (fun x => (k_cyl_slice hF.continuous x).aestronglyMeasurable)
  · exact Eventually.of_forall (fun p x _ => k_cyl_partial hF x p)

private lemma k_cyl_smooth {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : KPoint × KParam → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ p in kCylinder, F (x, p)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    have hd : Differentiable ℝ (fun x => ∫ p in kCylinder, F (x, p)) :=
      fun x => (k_cyl_hasDeriv hF x).differentiableAt
    simpa only [Nat.cast_zero, contDiff_zero] using hd.continuous
  | succ n ih =>
    have hd : Differentiable ℝ (fun x => ∫ p in kCylinder, F (x, p)) :=
      fun x => (k_cyl_hasDeriv hF x).differentiableAt
    have he : fderiv ℝ (fun x => ∫ p in kCylinder, F (x, p)) =
        fun x => ∫ p in kCylinder, kCylD F (x, p) := by
      funext x
      exact (k_cyl_hasDeriv hF x).fderiv
    have hc : ContDiff ℝ n
        (fderiv ℝ (fun x => ∫ p in kCylinder, F (x, p))) := by
      rw [he]
      exact ih (k_cyl_D_smooth hF)
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_fderiv.mpr
    refine ⟨hd, ?_⟩
    first | exact hc | exact ⟨by simp, hc⟩

private noncomputable def kKernel (i : Fin 2) (η z : KFun)
    (a : KPoint × KParam) : ℝ :=
  (if i = 0 then a.2.2.1 else a.2.2.2) *
    η (a.1 + (1 - a.2.1) • a.2.2) * z (a.1 - a.2.1 • a.2.2)

private lemma k_kernel_smooth {η z : KFun} (hη : KTest η)
    (hz : KTest z) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (kKernel i η z) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : KPoint × KParam => a.1 + (1 - a.2.1) • a.2.2) := by
    fun_prop
  have hB : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : KPoint × KParam => a.1 - a.2.1 • a.2.2) := by
    fun_prop
  have hw : ContDiff ℝ (⊤ : ℕ∞)
      (fun a : KPoint × KParam => if i = 0 then a.2.2.1 else a.2.2.2) := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      fun_prop
    · simp only [if_neg hi]
      fun_prop
  exact (hw.mul (hη.smooth.comp hA)).mul (hz.smooth.comp hB)

private lemma k_flux_smooth {η z : KFun} (hη : KTest η)
    (hz : KTest z) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (kFlux i η z) :=
  k_cyl_smooth (k_kernel_smooth hη hz i)

private lemma k_kernel_pd {η z : KFun} (hη : KTest η)
    (hz : KTest z) (i j : Fin 2) (q : KPoint) (p : KParam) :
    kCylD (kKernel i η z) (q, p) (if j = 0 then (1, 0) else (0, 1)) =
      kKernel i (pd j η) z (q, p) + kKernel i η (pd j z) (q, p) := by
  let w := if i = 0 then p.2.1 else p.2.2
  have ha := (hη.smooth.differentiable (by simp)
    (q + (1 - p.1) • p.2)).hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).add_const ((1 - p.1) • p.2))
  have hb := (hz.smooth.differentiable (by simp)
    (q - p.1 • p.2)).hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const (p.1 • p.2))
  have he := (k_cyl_partial (k_kernel_smooth hη hz i) q p).unique
    ((ha.const_mul w).mul hb)
  rw [he]
  by_cases hi : i = 0 <;>
    simp [kKernel, pd, w, hi, ContinuousLinearMap.comp_apply] <;> ring

private lemma k_flux_pd {η z : KFun} (hη : KTest η)
    (hz : KTest z) (i j : Fin 2) :
    pd j (kFlux i η z) =
      fun q => kFlux i (pd j η) z q + kFlux i η (pd j z) q := by
  funext q
  let e : KPoint := if j = 0 then (1, 0) else (0, 1)
  let F := kKernel i η z
  have hF := k_kernel_smooth hη hz i
  have hD := k_cyl_D_smooth hF
  have h₁ := k_cyl_slice (k_kernel_smooth (k_test_deriv hη j) hz i).continuous q
  have h₂ := k_cyl_slice (k_kernel_smooth hη (k_test_deriv hz j) i).continuous q
  have hev : (∫ p in kCylinder, kCylD F (q, p)) e =
      ∫ p in kCylinder, kCylD F (q, p) e := by
    exact ((ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm
      (k_cyl_slice hD.continuous q)).symm
  change fderiv ℝ (fun x => ∫ p in kCylinder, F (x, p)) q e =
    (∫ p in kCylinder, kKernel i (pd j η) z (q, p)) +
      ∫ p in kCylinder, kKernel i η (pd j z) (q, p)
  rw [(k_cyl_hasDeriv hF q).fderiv, hev, ← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with p
  exact k_kernel_pd hη hz i j q p

private noncomputable def kDivKernel (η z : KFun) (q : KPoint)
    (p : KParam) : ℝ :=
  (kKernel 0 (pd 0 η) z (q, p) + kKernel 0 η (pd 0 z) (q, p)) +
  (kKernel 1 (pd 1 η) z (q, p) + kKernel 1 η (pd 1 z) (q, p))

private lemma k_div_kernel_continuous {η z : KFun}
    (hη : KTest η) (hz : KTest z) (q : KPoint) :
    Continuous (kDivKernel η z q) := by
  have hc {f g : KFun} (hf : KTest f) (hg : KTest g) (i : Fin 2) :
      Continuous (fun p => kKernel i f g (q, p)) :=
    (k_kernel_smooth hf hg i).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact ((hc (k_test_deriv hη 0) hz 0).add
    (hc hη (k_test_deriv hz 0) 0)).add
    ((hc (k_test_deriv hη 1) hz 1).add (hc hη (k_test_deriv hz 1) 1))

private lemma k_linear_neg (L : KPoint →L[ℝ] ℝ) (y : KPoint) :
    L (-y) = -(y.1 * L (1, 0) + y.2 * L (0, 1)) := by
  have he : y.1 • ((1, 0) : KPoint) + y.2 • ((0, 1) : KPoint) = y := by
    ext <;> simp
  calc
    L (-y) = -L (y.1 • ((1, 0) : KPoint) + y.2 • ((0, 1) : KPoint)) := by
      rw [he, map_neg]
    _ = _ := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma k_segment_deriv {η z : KFun}
    (hη : KTest η) (hz : KTest z) (q y : KPoint) (s : ℝ) :
    HasDerivAt (fun t : ℝ => η (q + (1 - t) • y) * z (q - t • y))
      (-kDivKernel η z q (s, y)) s := by
  let a := q + (1 - s) • y
  let b := q - s • y
  have ha : HasDerivAt (fun t : ℝ => q + (1 - t) • y) (-y) s := by
    simpa using (((hasDerivAt_id' s).const_sub (1 : ℝ)).smul_const y).const_add q
  have hb : HasDerivAt (fun t : ℝ => q - t • y) (-y) s := by
    simpa using ((hasDerivAt_id' s).smul_const y).const_sub q
  have h : HasDerivAt (fun t : ℝ => η (q + (1 - t) • y) * z (q - t • y))
      (fderiv ℝ η a (-y) * z b + η a * fderiv ℝ z b (-y)) s :=
    ((hη.smooth.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt s ha).mul
      ((hz.smooth.differentiable (by simp) b).hasFDerivAt.comp_hasDerivAt s hb)
  have he : fderiv ℝ η a (-y) * z b + η a * fderiv ℝ z b (-y) =
      -kDivKernel η z q (s, y) := by
    rw [k_linear_neg, k_linear_neg]
    simp [kDivKernel, kKernel, pd, a, b]
    <;> ring
  rw [he] at h
  exact h

private lemma k_segment_ftc {η z : KFun}
    (hη : KTest η) (hz : KTest z) (q y : KPoint) :
    (∫ s in Icc (0 : ℝ) 1, kDivKernel η z q (s, y)) =
      η (q + y) * z q - η q * z (q - y) := by
  have hc : Continuous (fun s : ℝ => -kDivKernel η z q (s, y)) :=
    ((k_div_kernel_continuous hη hz q).comp
      (continuous_id.prodMk continuous_const)).neg
  have h : (∫ s in (0 : ℝ)..1, -kDivKernel η z q (s, y)) =
      η (q + (1 - (1 : ℝ)) • y) * z (q - (1 : ℝ) • y) -
        η (q + (1 - (0 : ℝ)) • y) * z (q - (0 : ℝ) • y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => η (q + (1 - t) • y) * z (q - t • y))
      (fun s _ => k_segment_deriv hη hz q y s) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  simp only [sub_self, zero_smul, one_smul, add_zero, sub_zero] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  linarith

private lemma k_direction_sub {a b : KPoint}
    (ha : a ∈ kUnit) (hb : b ∈ kUnit) : a - b ∈ kDirections := by
  rcases ha with ⟨⟨ha₁, ha₂⟩, ⟨ha₃, ha₄⟩⟩
  rcases hb with ⟨⟨hb₁, hb₂⟩, ⟨hb₃, hb₄⟩⟩
  change (a.1 - b.1 ∈ Icc (-1 : ℝ) 1) ∧
    (a.2 - b.2 ∈ Icc (-1 : ℝ) 1)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma k_endpoint_integrals {η z : KFun}
    (hη : KTest η) (hz : KTest z) (q : KPoint) :
    (∫ y in kDirections, η (q + y) * z q - η q * z (q - y)) =
      kMass η * z q - kMass z * η q := by
  have ha : Continuous (fun y => η (q + y)) :=
    hη.smooth.continuous.comp (continuous_const.add continuous_id)
  have hb : Continuous (fun y => z (q - y)) :=
    hz.smooth.continuous.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => η (q + y)) (volume.restrict kDirections) :=
    ha.continuousOn.integrableOn_compact k_directions_compact
  have hj : Integrable (fun y => z (q - y)) (volume.restrict kDirections) :=
    hb.continuousOn.integrableOn_compact k_directions_compact
  rw [integral_sub (hi.mul_const (z q)) (hj.const_mul (η q)),
    integral_mul_const, integral_const_mul]
  by_cases hq : q ∈ kUnit
  · have he₁ : (∫ y in kDirections, η (q + y)) = ∫ y, η (q + y) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      apply k_test_zero hη
      intro h
      exact hy (by simpa using k_direction_sub h hq)
    have he₂ : (∫ y in kDirections, z (q - y)) = ∫ y, z (q - y) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      apply k_test_zero hz
      intro h
      exact hy (by simpa using k_direction_sub hq h)
    rw [he₁, he₂, integral_add_left_eq_self, integral_sub_left_eq_self,
      k_mass_global hη, k_mass_global hz]
    ring
  · rw [k_test_zero hη hq, k_test_zero hz hq]
    ring

private lemma k_div_kernel_integral {η z : KFun}
    (hη : KTest η) (hz : KTest z) (q : KPoint) :
    (∫ p in kCylinder, kDivKernel η z q p) =
      kMass η * z q - kMass z * η q := by
  have hi : Integrable (kDivKernel η z q)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict kDirections)) := by
    rw [Measure.prod_restrict]
    exact (k_div_kernel_continuous hη hz q).continuousOn.integrableOn_compact
      k_cylinder_compact
  change (∫ p in Icc (0 : ℝ) 1 ×ˢ kDirections, kDivKernel η z q p
    ∂((volume : Measure ℝ).prod volume)) = _
  rw [← Measure.prod_restrict, integral_prod_symm _ hi]
  simp_rw [k_segment_ftc hη hz q]
  exact k_endpoint_integrals hη hz q

private lemma k_flux_div {η z : KFun} (hη : KTest η)
    (hz : KTest z) (q : KPoint) :
    pd 0 (kFlux 0 η z) q + pd 1 (kFlux 1 η z) q =
      kMass η * z q - kMass z * η q := by
  have hi (i : Fin 2) := k_cyl_slice
    (k_kernel_smooth (k_test_deriv hη i) hz i).continuous q
  have hj (i : Fin 2) := k_cyl_slice
    (k_kernel_smooth hη (k_test_deriv hz i) i).continuous q
  rw [k_flux_pd hη hz 0 0, k_flux_pd hη hz 1 1,
    ← k_div_kernel_integral hη hz q]
  have hij (i : Fin 2) :
      Integrable (fun p => kKernel i (pd i η) z (q, p) +
        kKernel i η (pd i z) (q, p)) (volume.restrict kCylinder) :=
    (hi i).add (hj i)
  unfold kDivKernel
  rw [integral_add (hij 0) (hij 1),
    integral_add (hi 0) (hj 0), integral_add (hi 1) (hj 1)]
  <;> rfl

/-- Differentiation along the segments and the first moment identities. -/
private lemma k_flux_calculus {η z : KFun} (hη : KTest η) (hz : KTest z) :
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (kFlux i η z)) ∧
    (∀ i j, pd j (kFlux i η z) =
      fun q => kFlux i (pd j η) z q + kFlux i η (pd j z) q) ∧
    (∀ q, pd 0 (kFlux 0 η z) q + pd 1 (kFlux 1 η z) q =
      kMass η * z q - kMass z * η q) ∧
    kMass (kFlux 0 η z) =
      kPair Prod.fst η * kMass z - kMass η * kPair Prod.fst z ∧
    kMass (kFlux 1 η z) =
      kPair Prod.snd η * kMass z - kMass η * kPair Prod.snd z := by
  have ht (i : Fin 2) : KTest (kFlux i η z) := by
    obtain ⟨hc, hs⟩ := k_flux_support hη hz i
    exact k_mk_test (k_flux_smooth hη hz i) hc hs
  have hm := k_div_moments (ht 0) (ht 1) hη hz (k_flux_div hη hz)
  refine ⟨k_flux_smooth hη hz, k_flux_pd hη hz, k_flux_div hη hz, ?_, ?_⟩
  · simpa using hm (ContinuousLinearMap.fst ℝ ℝ ℝ)
  · simpa using hm (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma k_flux_test {η z : KFun} (hη : KTest η) (hz : KTest z)
    (i : Fin 2) : KTest (kFlux i η z) := by
  obtain ⟨hc, hs⟩ := k_flux_support hη hz i
  exact k_mk_test ((k_flux_calculus hη hz).1 i) hc hs

private noncomputable def kAxis (i : Fin 2) (q : KPoint) : ℝ :=
  if i = 0 then q.1 else q.2

private noncomputable def kMoment (i : Fin 2) (f : KFun) (q : KPoint) : ℝ :=
  kAxis i q * f q

private lemma k_axis_smooth (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (kAxis i) := by
  by_cases hi : i = 0
  · have he : kAxis i = Prod.fst := by
      funext q
      simp [kAxis, hi]
    rw [he]
    exact contDiff_fst
  · have he : kAxis i = Prod.snd := by
      funext q
      simp [kAxis, hi]
    rw [he]
    exact contDiff_snd

private lemma k_moment_test {f : KFun} (hf : KTest f) (i : Fin 2) :
    KTest (kMoment i f) := by
  have hs : tsupport (kMoment i f) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro q hq
    apply subset_closure
    show f q ≠ 0
    intro he
    exact hq (by simp [kMoment, he])
  exact k_mk_test ((k_axis_smooth i).mul hf.smooth)
    (hf.compact.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans hf.inside)

private lemma k_moment_energy {f : KFun} (hf : KTest f) (i : Fin 2) :
    kEnergy (kMoment i f) ≤ kEnergy f := by
  apply integral_mono_ae (k_moment_test hf i).lp.integrable_sq
    hf.lp.integrable_sq
  filter_upwards [ae_restrict_mem
    (show MeasurableSet kUnit from measurableSet_Ioo.prod measurableSet_Ioo)]
    with q hq
  have ha : kAxis i q ∈ Ioo (0 : ℝ) 1 := by
    unfold kAxis
    split
    · exact hq.1
    · exact hq.2
  have hs : kAxis i q ^ 2 ≤ 1 := by
    nlinarith [ha.1, ha.2]
  change (kAxis i q * f q) ^ 2 ≤ f q ^ 2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hs

private noncomputable def kWave (ξ q : KPoint) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * (q.1 * ξ.1 + q.2 * ξ.2)) : ℂ) * Complex.I)

private noncomputable def kFourier (f : KFun) (ξ : KPoint) : ℂ :=
  ∫ q, kWave ξ q * (f q : ℂ)

private lemma k_wave_cont (ξ : KPoint) : Continuous (kWave ξ) := by
  unfold kWave
  fun_prop

private lemma k_wave_norm (ξ q : KPoint) : ‖kWave ξ q‖ = 1 := by
  simp [kWave, Complex.norm_exp]

private lemma k_wave_split (ξ a b : KPoint) (s : ℝ) :
    kWave ξ (s • a + (1 - s) • b) =
      kWave (s • ξ) a * kWave ((1 - s) • ξ) b := by
  unfold kWave
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  push_cast
  ring

private lemma k_wave_integrable {f : KFun} (hf : KTest f) (ξ : KPoint) :
    Integrable (fun q => kWave ξ q * (f q : ℂ)) volume := by
  have hs : tsupport (fun q => kWave ξ q * (f q : ℂ)) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro q hq
    apply subset_closure
    show f q ≠ 0
    intro he
    exact hq (by simp [he])
  have hc : Continuous (fun q => kWave ξ q * (f q : ℂ)) :=
    (k_wave_cont ξ).mul (Complex.continuous_ofReal.comp hf.smooth.continuous)
  exact hc.integrable_of_hasCompactSupport
    (hf.compact.of_isClosed_subset (isClosed_tsupport _) hs)

private lemma k_fourier_uniform {f : KFun} (hf : KTest f) (ξ : KPoint) :
    ‖kFourier f ξ‖ ^ 2 ≤ kEnergy f := by
  let g : KFun := fun q => ‖f q‖
  have hg : MemLp g 2 kμ := hf.lp.norm
  have hvol : kMass (fun _ => 1) = 1 := by
    change (∫ _q : KPoint in kUnit, (1 : ℝ)
      ∂((volume : Measure ℝ).prod volume)) = 1
    simp [kUnit, Measure.real, Measure.prod_prod, Real.volume_Ioo]
  have he : kEnergy g = kEnergy f := by
    simp [kEnergy, g, Real.norm_eq_abs, sq_abs]
  have hv : kMass g ^ 2 ≤ kEnergy f := by
    have hc : MemLp (fun _ : KPoint => kMass g) 2 kμ :=
      k_mem_continuous continuous_const
    have h := kEnergy_nonneg (fun q => kMass g - g q)
    rw [k_energy_sub hc hg, k_pair_const, he] at h
    have hc' : kEnergy (fun _ => kMass g) = kMass g ^ 2 := by
      have h' := k_energy_const_mul (kMass g) (fun _ => 1)
      have h₁ : kEnergy (fun _ => 1) = 1 := by
        simpa only [kEnergy, kMass, one_pow] using hvol
      simpa only [mul_one, h₁] using h'
    rw [hc'] at h
    nlinarith
  have hn : ‖kFourier f ξ‖ ≤ kMass g := by
    unfold kFourier
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, k_wave_norm, one_mul, Complex.norm_real]
    have hh : kMass g = ∫ q, g q := by
      unfold kMass kμ
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro q hq
      simp [g, k_test_zero hf hq]
    rw [hh]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hv

private noncomputable def kSpectrum (f : KFun) (ξ : KPoint) : ℝ :=
  ((1 + ‖ξ‖) * ‖kFourier f ξ‖) ^ 2

private structure KFourierInfo (f : KFun) : Prop where
  cont : Continuous (kFourier f)
  decay : ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, (1 + ‖ξ‖) ^ 2 * ‖kFourier f ξ‖ ≤ M
  finite : Integrable (fun ξ => ‖kFourier f ξ‖ ^ 2) volume
  plancherel : (∫ ξ, ‖kFourier f ξ‖ ^ 2) = kEnergy f
  weighted : Integrable (kSpectrum f) volume
  grad : kH f ≤ 100 * ∫ ξ, kSpectrum f ξ

/-- Plancherel and differentiation for compactly supported smooth functions. -/
private lemma k_fourier_info {f : KFun} (hf : KTest f) :
    KFourierInfo f := by
  have he {u : KFun} (hu : KTest u) : kEnergy u = ∫ q, u q ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      rw [k_test_zero hu hq]
      norm_num
  obtain ⟨h₁, h₂⟩ := KornAux.ftrans_sq f hf.smooth hf.compact
  obtain ⟨h₃, h₄⟩ := KornAux.ftrans_grad f hf.smooth hf.compact
  refine ⟨KornAux.ftrans_cont f hf.smooth hf.compact,
    KornAux.ftrans_decay f hf.smooth hf.compact, h₁, ?_, h₃, ?_⟩
  · rw [he hf]
    exact h₂
  · unfold kH
    rw [he hf, he (k_test_deriv hf 0), he (k_test_deriv hf 1)]
    exact h₄

private noncomputable def kAmp (i : Fin 2) (f : KFun) (ξ : KPoint) : ℝ :=
  ‖kFourier (kMoment i f) ξ‖ + ‖kFourier f ξ‖

private lemma k_amp_nonneg (i : Fin 2) (f : KFun) (ξ : KPoint) :
    0 ≤ kAmp i f ξ :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma k_amp_cont {f : KFun} (hf : KTest f) (i : Fin 2) :
    Continuous (kAmp i f) :=
  (k_fourier_info (k_moment_test hf i)).cont.norm.add
    (k_fourier_info hf).cont.norm

private lemma k_amp_decay {f : KFun} (hf : KTest f) (i : Fin 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, (1 + ‖ξ‖) ^ 2 * kAmp i f ξ ≤ M := by
  obtain ⟨A, hA, ha⟩ := (k_fourier_info (k_moment_test hf i)).decay
  obtain ⟨B, hB, hb⟩ := (k_fourier_info hf).decay
  refine ⟨A + B, add_nonneg hA hB, fun ξ => ?_⟩
  unfold kAmp
  rw [mul_add]
  exact add_le_add (ha ξ) (hb ξ)

private lemma k_amp_uniform {f : KFun} (hf : KTest f) (i : Fin 2)
    (ξ : KPoint) :
    kAmp i f ξ ^ 2 ≤ 4 * kEnergy f := by
  unfold kAmp
  nlinarith only [k_fourier_uniform hf ξ,
    k_fourier_uniform (k_moment_test hf i) ξ, k_moment_energy hf i,
    sq_nonneg (‖kFourier (kMoment i f) ξ‖ - ‖kFourier f ξ‖)]

private lemma k_sq_sum_global {a b : KFun} (ha : Continuous a)
    (hb : Continuous b) (hia : Integrable (fun x => a x ^ 2) volume)
    (hib : Integrable (fun x => b x ^ 2) volume) :
    Integrable (fun x => (a x + b x) ^ 2) volume ∧
      (∫ x, (a x + b x) ^ 2) ≤
        2 * ((∫ x, a x ^ 2) + ∫ x, b x ^ 2) := by
  have h₁ := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2 hia
  have h₂ := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).2 hib
  have hi : Integrable (fun x => (a x + b x) ^ 2) volume :=
    (h₁.add h₂).integrable_sq
  refine ⟨hi, ?_⟩
  rw [← integral_add hia hib, ← integral_const_mul]
  apply integral_mono hi ((hia.add hib).const_mul 2)
  intro x
  change (a x + b x) ^ 2 ≤ 2 * (a x ^ 2 + b x ^ 2)
  nlinarith [sq_nonneg (a x - b x)]

private lemma k_amp_energy {f : KFun} (hf : KTest f) (i : Fin 2) :
    Integrable (fun ξ => kAmp i f ξ ^ 2) volume ∧
      (∫ ξ, kAmp i f ξ ^ 2) ≤ 4 * kEnergy f := by
  have ha := k_fourier_info (k_moment_test hf i)
  have hb := k_fourier_info hf
  obtain ⟨hi, he⟩ := k_sq_sum_global ha.cont.norm hb.cont.norm
    ha.finite hb.finite
  refine ⟨hi, ?_⟩
  rw [ha.plancherel, hb.plancherel] at he
  unfold kAmp
  linarith only [he, k_moment_energy hf i]

private lemma k_amp_weighted {f : KFun} (hf : KTest f) (i : Fin 2) :
    Integrable (fun ξ => ((1 + ‖ξ‖) * kAmp i f ξ) ^ 2) volume := by
  have ha := k_fourier_info (k_moment_test hf i)
  have hb := k_fourier_info hf
  have hc : Continuous (fun ξ : KPoint => 1 + ‖ξ‖) :=
    continuous_const.add continuous_id.norm
  have h := k_sq_sum_global (hc.mul ha.cont.norm) (hc.mul hb.cont.norm)
    ha.weighted hb.weighted
  simpa only [kAmp, mul_add, Pi.mul_apply] using h.1

private lemma k_shear_integral (s : ℝ) (H : KPoint → KPoint → ℂ)
    (hc : Continuous (Function.uncurry H))
    (hs : ∀ a b, H a b ≠ 0 → a ∈ kUnit ∧ b ∈ kUnit) :
    (∫ y in kDirections, ∫ q, H (q + (1 - s) • y) (q - s • y)) =
      ∫ b, ∫ a, H a b := by
  let F : KPoint × KPoint → ℂ := fun p => H (p.1 + p.2) p.1
  have hF : Continuous F :=
    hc.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst)
  have hu : kUnit ⊆ kDirections := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], hq.1.2.le⟩,
      ⟨by linarith [hq.2.1], hq.2.2.le⟩⟩
  have hsup : tsupport F ⊆ kDirections ×ˢ kDirections := by
    apply closure_minimal _ (k_directions_compact.prod k_directions_compact).isClosed
    intro p hp
    obtain ⟨ha, hb⟩ := hs (p.1 + p.2) p.1 hp
    exact ⟨hu hb, by simpa using k_direction_sub ha hb⟩
  have hi : Integrable F ((volume : Measure KPoint).prod volume) :=
    hF.integrable_of_hasCompactSupport
      ((k_directions_compact.prod k_directions_compact).of_isClosed_subset
        (isClosed_tsupport _) hsup)
  have he (y : KPoint) :
      (∫ q, H (q + (1 - s) • y) (q - s • y)) =
        ∫ b, F (b, y) := by
    let G : KPoint → ℂ := fun q => H (q + (1 - s) • y) (q - s • y)
    change (∫ q, G q) = _
    rw [← integral_add_right_eq_self G (s • y)]
    apply integral_congr_ae
    filter_upwards with b
    have he₁ : b + s • y + (1 - s) • y = b + y := by
      rw [add_assoc, ← add_smul]
      simp
    simp only [G, F, he₁, add_sub_cancel_right]
  simp_rw [he]
  have he' : (∫ y in kDirections, ∫ b, F (b, y)) =
      ∫ y, ∫ b, F (b, y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hzero (b : KPoint) : F (b, y) = 0 := by
      by_contra hn
      obtain ⟨ha, hb⟩ := hs (b + y) b hn
      exact hy (by simpa using k_direction_sub ha hb)
    simp [hzero]
  rw [he', ← integral_prod_symm F hi, integral_prod F hi]
  apply integral_congr_ae
  filter_upwards with b
  exact integral_add_left_eq_self (fun a => H a b) b

private lemma k_flux_frequency_slice {η z : KFun}
    (hη : KTest η) (hz : KTest z) (i : Fin 2) (ξ : KPoint) (s : ℝ) :
    (∫ y in kDirections, ∫ q, kWave ξ q *
      (kKernel i η z (q, s, y) : ℂ)) =
      kFourier (kMoment i η) (s • ξ) * kFourier z ((1 - s) • ξ) -
        kFourier η (s • ξ) * kFourier (kMoment i z) ((1 - s) • ξ) := by
  let H : KPoint → KPoint → ℂ := fun a b =>
    kWave ξ (s • a + (1 - s) • b) *
      (↑((kAxis i a - kAxis i b) * η a * z b) : ℂ)
  have hc : Continuous (Function.uncurry H) := by
    have ha := (k_axis_smooth i).continuous
    have hb := hη.smooth.continuous
    have hd := hz.smooth.continuous
    have hw := k_wave_cont ξ
    unfold H Function.uncurry
    fun_prop
  have hs : ∀ a b, H a b ≠ 0 → a ∈ kUnit ∧ b ∈ kUnit := by
    intro a b hn
    constructor
    · by_contra he
      exact hn (by simp [H, k_test_zero hη he])
    · by_contra he
      exact hn (by simp [H, k_test_zero hz he])
  have hpoint (q y : KPoint) :
      kWave ξ q * (kKernel i η z (q, s, y) : ℂ) =
        H (q + (1 - s) • y) (q - s • y) := by
    have he : s • (q + (1 - s) • y) + (1 - s) • (q - s • y) = q := by
      ext <;> simp <;> ring
    have ha : kAxis i (q + (1 - s) • y) - kAxis i (q - s • y) =
        kAxis i y := by
      by_cases hi : i = 0 <;> simp [kAxis, hi] <;> ring
    unfold H
    rw [he, ha]
    rfl
  simp_rw [hpoint]
  rw [k_shear_integral s H hc hs]
  let A : KPoint → ℂ := fun a => kWave (s • ξ) a * (kMoment i η a : ℂ)
  let B : KPoint → ℂ := fun a => kWave (s • ξ) a * (η a : ℂ)
  let C : KPoint → ℂ := fun b => kWave ((1 - s) • ξ) b * (z b : ℂ)
  let D : KPoint → ℂ := fun b => kWave ((1 - s) • ξ) b * (kMoment i z b : ℂ)
  have hA : Integrable A volume := k_wave_integrable (k_moment_test hη i) _
  have hB : Integrable B volume := k_wave_integrable hη _
  have hC : Integrable C volume := k_wave_integrable hz _
  have hD : Integrable D volume := k_wave_integrable (k_moment_test hz i) _
  have he (a b : KPoint) : H a b = A a * C b - B a * D b := by
    unfold H A B C D kMoment
    rw [k_wave_split]
    push_cast
    ring
  have hi (b : KPoint) :
      (∫ a, H a b) = (∫ a, A a) * C b - (∫ a, B a) * D b := by
    simp_rw [he]
    rw [integral_sub (hA.mul_const _) (hB.mul_const _),
      integral_mul_const, integral_mul_const]
  simp_rw [hi]
  rw [integral_sub (hC.const_mul _) (hD.const_mul _),
    integral_const_mul, integral_const_mul]
  <;> rfl

private lemma k_kernel_inside {η z : KFun} (hη : KTest η) (hz : KTest z)
    (i : Fin 2) (q : KPoint) (p : KParam) (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hn : kKernel i η z (q, p) ≠ 0) : q ∈ kUnit := by
  let a := q + (1 - p.1) • p.2
  let b := q - p.1 • p.2
  have ha : a ∈ kUnit := by
    by_contra he
    have h := k_test_zero hη he
    change kAxis i p.2 * η a * z b ≠ 0 at hn
    exact hn (by rw [h, mul_zero, zero_mul])
  have hb : b ∈ kUnit := by
    by_contra he
    have h := k_test_zero hz he
    change kAxis i p.2 * η a * z b ≠ 0 at hn
    exact hn (by rw [h, mul_zero])
  have he : p.1 • a + (1 - p.1) • b = q := by
    unfold a b
    ext <;> simp <;> ring
  have hconv : Convex ℝ kUnit :=
    (convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)
  rw [← he]
  exact hconv ha hb hp.1 (sub_nonneg.mpr hp.2) (by ring)

/-- The two endpoints separate after the Fourier transform. -/
private lemma k_flux_fourier {η z : KFun} (hη : KTest η) (hz : KTest z)
    (i : Fin 2) (ξ : KPoint) :
    kFourier (kFlux i η z) ξ =
      ∫ s in Icc (0 : ℝ) 1,
        kFourier (kMoment i η) (s • ξ) * kFourier z ((1 - s) • ξ) -
          kFourier η (s • ξ) * kFourier (kMoment i z) ((1 - s) • ξ) := by
  let F : KPoint × KParam → ℂ :=
    fun a => kWave ξ a.1 * (kKernel i η z a : ℂ)
  have hc : Continuous F :=
    ((k_wave_cont ξ).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (k_kernel_smooth hη hz i).continuous)
  have hi : Integrable F
      ((volume.restrict kDirections).prod (volume.restrict kCylinder)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact
      (k_directions_compact.prod k_cylinder_compact)
  have hu : kUnit ⊆ kDirections := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], hq.1.2.le⟩,
      ⟨by linarith [hq.2.1], hq.2.2.le⟩⟩
  have he : kFourier (kFlux i η z) ξ =
      ∫ q in kDirections, ∫ p in kCylinder, F (q, p) := by
    have hr : kFourier (kFlux i η z) ξ =
        ∫ q in kDirections, kWave ξ q * (kFlux i η z q : ℂ) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro q hq
      simp [k_test_zero (k_flux_test hη hz i) (fun h => hq (hu h))]
    rw [hr]
    apply integral_congr_ae
    filter_upwards with q
    change kWave ξ q * (↑(∫ p in kCylinder, kKernel i η z (q, p)) : ℂ) =
      ∫ p in kCylinder, kWave ξ q * (kKernel i η z (q, p) : ℂ)
    rw [integral_const_mul]
    congr 1
    exact (Complex.ofRealLI.integral_comp_comm
      (μ := volume.restrict kCylinder) (fun p => kKernel i η z (q, p))).symm
  rw [he, ← integral_prod F hi, integral_prod_symm F hi]
  let G : KParam → ℂ := fun p => ∫ q in kDirections, F (q, p)
  have hg : Integrable G ((volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict kDirections)) := by
    rw [Measure.prod_restrict]
    first
    | exact hi.integral_prod_right
    | exact hi.swap.integral_prod_left
  change (∫ p in Icc (0 : ℝ) 1 ×ˢ kDirections, G p
    ∂((volume : Measure ℝ).prod volume)) = _
  rw [← Measure.prod_restrict, integral_prod G hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [← k_flux_frequency_slice hη hz i ξ s]
  apply integral_congr_ae
  filter_upwards with y
  unfold G
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hn : kKernel i η z (q, s, y) = 0 := by
    by_contra h
    exact hq (hu (k_kernel_inside hη hz i q (s, y) hs h))
  simp [F, hn]

private noncomputable def kWeight (s : ℝ) (ξ : KPoint) : ℝ :=
  (1 + ‖ξ‖) / (1 + |s| * ‖ξ‖) ^ 2

private lemma k_weight_nonneg (s : ℝ) (ξ : KPoint) :
    0 ≤ kWeight s ξ := by
  unfold kWeight
  positivity

private lemma k_weight_cont :
    Continuous (Function.uncurry kWeight) := by
  unfold Function.uncurry kWeight
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
  positivity

private lemma k_weight_integral (ξ : KPoint) :
    (∫ s in Icc (0 : ℝ) 1, kWeight s ξ) = 1 := by
  let r := ‖ξ‖
  have hr : 0 ≤ r := norm_nonneg _
  let F : ℝ → ℝ := fun s => s * (1 + r) / (1 + s * r)
  have hd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt F (kWeight s ξ) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hp : 0 < 1 + s * r := by
      have := hs.1
      positivity
    have h := ((hasDerivAt_id' s).mul_const (1 + r)).div
      (((hasDerivAt_id' s).mul_const r).const_add 1) hp.ne'
    change HasDerivAt F ((1 + r) / (1 + |s| * r) ^ 2) s
    rw [abs_of_nonneg hs.1]
    unfold F
    convert h using 1 <;> ring
  have hc : Continuous (fun s => kWeight s ξ) :=
    k_weight_cont.comp (continuous_id.prodMk continuous_const)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have hp : 1 + r ≠ 0 := by positivity
  simp [F, hp]

private lemma k_weight_scale (s c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ξ : KPoint) :
    c ^ 2 * kWeight s ξ ≤ kWeight s (c • ξ) := by
  have hr := norm_nonneg ξ
  have h₁ : c * ‖ξ‖ ≤ ‖ξ‖ :=
    mul_le_of_le_one_left hr hc'
  have h₂ : c ^ 2 * (1 + ‖ξ‖) ≤ 1 + c * ‖ξ‖ := by
    have hcc : c ^ 2 ≤ c := by nlinarith
    have h := mul_le_mul_of_nonneg_right hcc hr
    nlinarith
  unfold kWeight
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h₂ (sq_nonneg _)).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))) 2

private noncomputable def kDilate (c : ℝ) (D : KFun) (ξ : KPoint) : ℝ :=
  c ^ 2 * D (c • ξ)

open scoped Pointwise in
private lemma k_dilate_mass (c : ℝ) (hc : 0 ≤ c) (D : KFun)
    (hD : Continuous D) :
    (∫⁻ ξ, ENNReal.ofReal (kDilate c D ξ)) ≤ ∫⁻ ξ, ENNReal.ofReal (D ξ) := by
  by_cases hz : c = 0
  · simp [hz, kDilate]
  let e : KPoint → KPoint := fun x => c • x
  have hm : Measurable e := measurable_const_smul c
  have hs : Function.Surjective e := by
    intro y
    exact ⟨c⁻¹ • y, by simp [e, smul_smul, hz]⟩
  have he : Measure.map e
      (ENNReal.ofReal (c ^ 2) • (volume : Measure KPoint)) = volume := by
    ext S hS
    rw [Measure.map_apply hm hS, Measure.smul_apply, smul_eq_mul]
    calc
      ENNReal.ofReal (c ^ 2) * volume (e ⁻¹' S) =
          volume (c • (e ⁻¹' S)) := by
        rw [Measure.addHaar_smul]
        simp [KPoint, Module.finrank_prod, abs_of_nonneg hc]
      _ = volume S := congrArg volume (Set.image_preimage_eq S hs)
  have hmeas : Measurable (fun ξ => ENNReal.ofReal (D ξ)) :=
    hD.measurable.ennreal_ofReal
  apply le_of_eq
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (D (e ξ))
        ∂(ENNReal.ofReal (c ^ 2) • (volume : Measure KPoint)) := by
      simp only [kDilate, ENNReal.ofReal_mul (sq_nonneg c)]
      have hmeas' : Measurable (fun ξ => ENNReal.ofReal (D (c • ξ))) := hmeas.comp hm
      rw [lintegral_const_mul _ hmeas', lintegral_smul_measure]
      rfl
    _ = ∫⁻ ξ, ENNReal.ofReal (D ξ)
        ∂Measure.map e (ENNReal.ofReal (c ^ 2) • (volume : Measure KPoint)) :=
      (lintegral_map hmeas hm).symm
    _ = _ := by rw [he]

private noncomputable def kAvg (F : ℝ → KFun) (ξ : KPoint) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, F s ξ

private lemma k_avg_mass (F : ℝ → KFun)
    (hc : Continuous (Function.uncurry F))
    (hn : ∀ s ξ, 0 ≤ F s ξ) :
    (∫⁻ ξ, ENNReal.ofReal (kAvg F ξ)) =
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ ξ, ENNReal.ofReal (F s ξ) := by
  let H : KParam → ℝ≥0∞ := fun p => ENNReal.ofReal (F p.1 p.2)
  have hm : AEMeasurable H
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) :=
    hc.measurable.ennreal_ofReal.aemeasurable
  calc
    _ = ∫⁻ p, H p ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
      rw [lintegral_prod_symm H hm]
      apply lintegral_congr_ae
      filter_upwards with ξ
      have hc' : Continuous (fun s => F s ξ) :=
        hc.comp (continuous_id.prodMk continuous_const)
      have hi : Integrable (fun s => F s ξ) (volume.restrict (Icc (0 : ℝ) 1)) :=
        hc'.continuousOn.integrableOn_compact isCompact_Icc
      exact ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun s => hn s ξ))
    _ = _ := lintegral_prod H hm

private noncomputable def kTrans (D G : KFun) (s : ℝ) (ξ : KPoint) : ℝ :=
  kDilate (1 - s) (fun y => kWeight s y * D y) ξ + kDilate s G ξ

private lemma k_trans_cont {D G : KFun} (hd : Continuous D)
    (hg : Continuous G) :
    Continuous (Function.uncurry (kTrans D G)) := by
  have hw := k_weight_cont
  change Continuous (fun p : KParam =>
    (1 - p.1) ^ 2 * (Function.uncurry kWeight (p.1, (1 - p.1) • p.2) *
      D ((1 - p.1) • p.2)) + p.1 ^ 2 * G (p.1 • p.2))
  fun_prop

private lemma k_mass_add {D G : KFun} (hd : Continuous D)
    (hd₀ : ∀ ξ, 0 ≤ D ξ) (hg₀ : ∀ ξ, 0 ≤ G ξ) :
    (∫⁻ ξ, ENNReal.ofReal (D ξ + G ξ)) =
      (∫⁻ ξ, ENNReal.ofReal (D ξ)) + ∫⁻ ξ, ENNReal.ofReal (G ξ) := by
  simp_rw [ENNReal.ofReal_add (hd₀ _) (hg₀ _)]
  exact lintegral_add_left hd.measurable.ennreal_ofReal _

private lemma k_trans_mass {D G U : KFun}
    (hd : Continuous D) (hg : Continuous G)
    (hd₀ : ∀ ξ, 0 ≤ D ξ) (hg₀ : ∀ ξ, 0 ≤ G ξ)
    (hdi : Integrable D volume) (hgi : Integrable G volume)
    (hui : Integrable U volume) (hu₀ : ∀ ξ, 0 ≤ U ξ)
    (hu : ∀ ξ, U ξ ≤ kAvg (kTrans D G) ξ) :
    (∫ ξ, U ξ) ≤ (∫ ξ, D ξ) + ∫ ξ, G ξ := by
  let F : ℝ → KFun := fun s ξ => kWeight s ξ * D ξ + G ξ
  have hc : Continuous (Function.uncurry F) :=
    (k_weight_cont.mul (hd.comp continuous_snd)).add (hg.comp continuous_snd)
  have hn (s : ℝ) (ξ : KPoint) : 0 ≤ F s ξ :=
    add_nonneg (mul_nonneg (k_weight_nonneg _ _) (hd₀ _)) (hg₀ _)
  have ht (s : ℝ) (ξ : KPoint) : 0 ≤ kTrans D G s ξ :=
    add_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (k_weight_nonneg _ _) (hd₀ _)))
      (mul_nonneg (sq_nonneg _) (hg₀ _))
  have he (ξ : KPoint) : kAvg F ξ = D ξ + G ξ := by
    have hw : Continuous (fun s => kWeight s ξ) :=
      k_weight_cont.comp (continuous_id.prodMk continuous_const)
    have hi : Integrable (fun s => kWeight s ξ * D ξ)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      (hw.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    have hj : Integrable (fun _ : ℝ => G ξ)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    unfold kAvg F
    rw [integral_add hi hj, integral_mul_const, k_weight_integral]
    simp [Measure.real, Real.volume_Icc]
  have hmass : (∫⁻ ξ, ENNReal.ofReal (U ξ)) ≤
      ∫⁻ ξ, ENNReal.ofReal (D ξ + G ξ) := by
    calc
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (kAvg (kTrans D G) ξ) :=
        lintegral_mono (fun ξ => ENNReal.ofReal_le_ofReal (hu ξ))
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (kAvg F ξ) := by
        rw [k_avg_mass _ (k_trans_cont hd hg) ht, k_avg_mass _ hc hn]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        let W : KFun := fun y => kWeight s y * D y
        have hw : Continuous W :=
          (k_weight_cont.comp (continuous_const.prodMk continuous_id)).mul hd
        have hw₀ (y : KPoint) : 0 ≤ W y :=
          mul_nonneg (k_weight_nonneg _ _) (hd₀ _)
        have hd' : Continuous (kDilate (1 - s) W) := by
          unfold kDilate
          fun_prop
        change (∫⁻ ξ, ENNReal.ofReal
            (kDilate (1 - s) W ξ + kDilate s G ξ)) ≤
          ∫⁻ ξ, ENNReal.ofReal (W ξ + G ξ)
        rw [k_mass_add (G := kDilate s G) hd' (fun _ => mul_nonneg (sq_nonneg _) (hw₀ _))
          (fun _ => mul_nonneg (sq_nonneg _) (hg₀ _)), k_mass_add hw hw₀ hg₀]
        exact add_le_add (k_dilate_mass _ (sub_nonneg.mpr hs.2) W hw)
          (k_dilate_mass _ hs.1 G hg)
      _ = _ := by simp_rw [he]
  have hsum : Integrable (fun ξ => D ξ + G ξ) volume := hdi.add hgi
  rw [← ofReal_integral_eq_lintegral_ofReal hui (Eventually.of_forall hu₀),
    ← ofReal_integral_eq_lintegral_ofReal hsum
      (Eventually.of_forall (fun ξ => add_nonneg (hd₀ ξ) (hg₀ ξ))),
    integral_add hdi hgi] at hmass
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (integral_nonneg hd₀) (integral_nonneg hg₀))).mp hmass

private lemma k_schur_algebra {X P c s w v M B H E : ℝ}
    (hx : 0 ≤ X) (hp : 0 ≤ P) (hw : 0 ≤ w)
    (hcs : 1 ≤ 2 * (c ^ 2 + s ^ 2))
    (h₁ : c ^ 2 * P ≤ w * (M * c ^ 2 * B))
    (h₂ : s ^ 2 * P ≤ s * H * B)
    (hv : c ^ 2 * w ≤ v) (he : B ^ 2 ≤ E) :
    4 * X * P ≤ w * X ^ 2 + X ^ 2 +
      (c ^ 2 * (v * (16 * M ^ 2 * B ^ 2)) +
        s ^ 2 * (16 * E * H ^ 2)) := by
  have h₃ := mul_le_mul_of_nonneg_right hcs (mul_nonneg hx hp)
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hx
  have h₅ := mul_nonneg hw (sq_nonneg (X - 4 * M * c ^ 2 * B))
  have h₆ := sq_nonneg (X - 4 * s * H * B)
  have h₇ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ c ^ 2 * M ^ 2 * B ^ 2 by positivity)
  have h₈ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ s ^ 2 * H ^ 2 by positivity)
  linarith only [h₃, h₄, h₅, h₆, h₇, h₈]

private lemma k_schur_point {A B : KFun} {M E X : ℝ}
    (ha : ∀ y, 0 ≤ A y) (hb : ∀ y, 0 ≤ B y)
    (hm : ∀ y, (1 + ‖y‖) ^ 2 * A y ≤ M)
    (he : ∀ y, B y ^ 2 ≤ E)
    (hx : 0 ≤ X) (ξ : KPoint) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    4 * X * ((1 + ‖ξ‖) * A (s • ξ) * B ((1 - s) • ξ)) ≤
      kWeight s ξ * X ^ 2 + X ^ 2 +
        kTrans (fun y => 16 * M ^ 2 * B y ^ 2)
          (fun y => 16 * E * ((1 + ‖y‖) * A y) ^ 2) s ξ := by
  let c := 1 - s
  have hc : 0 ≤ c := sub_nonneg.mpr hs.2
  have hc' : c ≤ 1 := by unfold c; linarith [hs.1]
  have hs₀ := hs.1
  have hnorm : ‖s • ξ‖ = s * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀]
  have hsmall : (1 + ‖ξ‖) * A (s • ξ) ≤ kWeight s ξ * M := by
    have h := hm (s • ξ)
    rw [hnorm] at h
    unfold kWeight
    rw [abs_of_nonneg hs₀, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1 + ‖ξ‖ by positivity)]
  have hlarge : s * (1 + ‖ξ‖) ≤ 1 + ‖s • ξ‖ := by
    rw [hnorm]
    linarith [hs.2]
  have hp : 0 ≤ (1 + ‖ξ‖) * A (s • ξ) * B (c • ξ) :=
    mul_nonneg (mul_nonneg (by positivity) (ha _)) (hb _)
  apply k_schur_algebra (c := c) (s := s) (w := kWeight s ξ)
    (v := kWeight s (c • ξ)) (M := M) (B := B (c • ξ))
    (H := (1 + ‖s • ξ‖) * A (s • ξ)) (E := E)
    hx hp (k_weight_nonneg _ _) _ _ _ (k_weight_scale s c hc hc' ξ) (he _)
  · unfold c
    nlinarith [sq_nonneg (2 * s - 1)]
  · have h := mul_le_mul_of_nonneg_right hsmall
      (mul_nonneg (sq_nonneg c) (hb (c • ξ)))
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_right hlarge
      (mul_nonneg (mul_nonneg hs₀ (ha (s • ξ))) (hb (c • ξ)))
    linarith only [h]

private lemma k_schur_average {A B : KFun} {M E X : ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (ha : ∀ y, 0 ≤ A y) (hb : ∀ y, 0 ≤ B y)
    (hm : ∀ y, (1 + ‖y‖) ^ 2 * A y ≤ M)
    (he : ∀ y, B y ^ 2 ≤ E)
    (hx : 0 ≤ X) (ξ : KPoint)
    (h : X ≤ ∫ s in Icc (0 : ℝ) 1,
      (1 + ‖ξ‖) * A (s • ξ) * B ((1 - s) • ξ)) :
    X ^ 2 ≤ kAvg (kTrans (fun y => 16 * M ^ 2 * B y ^ 2)
      (fun y => 16 * E * ((1 + ‖y‖) * A y) ^ 2)) ξ := by
  let D : KFun := fun y => 16 * M ^ 2 * B y ^ 2
  let G : KFun := fun y => 16 * E * ((1 + ‖y‖) * A y) ^ 2
  let P : ℝ → ℝ := fun s => (1 + ‖ξ‖) * A (s • ξ) * B ((1 - s) • ξ)
  let W : ℝ → ℝ := fun s => kWeight s ξ * X ^ 2
  let T : ℝ → ℝ := fun s => kTrans D G s ξ
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hp : Integrable P μ := hi (by unfold P; fun_prop)
  have hw : Integrable W μ := hi
    ((k_weight_cont.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const)
  have hc : Integrable (fun _ : ℝ => X ^ 2) μ := hi continuous_const
  have ht : Integrable T μ := hi
    ((k_trans_cont (D := D) (G := G) (by unfold D; fun_prop)
      (by unfold G; fun_prop)).comp (continuous_id.prodMk continuous_const))
  have hsum : Integrable (fun s => W s + X ^ 2) μ := hw.add hc
  have htot : Integrable (fun s => W s + X ^ 2 + T s) μ := hsum.add ht
  have hle : (∫ s, 4 * X * P s ∂μ) ≤ ∫ s, W s + X ^ 2 + T s ∂μ := by
    apply integral_mono_ae (hp.const_mul _) htot
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact k_schur_point ha hb hm he hx ξ s hs
  have hw' : (∫ s, W s ∂μ) = X ^ 2 := by
    unfold W μ
    rw [integral_mul_const, k_weight_integral, one_mul]
  have hc' : (∫ _s, X ^ 2 ∂μ) = X ^ 2 := by
    simp [μ, Measure.real, Real.volume_Icc]
  rw [integral_const_mul, integral_add hsum ht, integral_add hw hc,
    hw', hc'] at hle
  change X ≤ ∫ s, P s ∂μ at h
  change X ^ 2 ≤ ∫ s, T s ∂μ
  linarith only [hle, mul_le_mul_of_nonneg_left h hx, sq_nonneg X]

private lemma k_flux_frequency_bound {η z : KFun}
    (hη : KTest η) (hz : KTest z) (i : Fin 2) (ξ : KPoint) :
    (1 + ‖ξ‖) * ‖kFourier (kFlux i η z) ξ‖ ≤
      ∫ s in Icc (0 : ℝ) 1,
        (1 + ‖ξ‖) * kAmp i η (s • ξ) * kAmp i z ((1 - s) • ξ) := by
  let F : ℝ → ℂ := fun s =>
    kFourier (kMoment i η) (s • ξ) * kFourier z ((1 - s) • ξ) -
      kFourier η (s • ξ) * kFourier (kMoment i z) ((1 - s) • ξ)
  have hc : Continuous F := by
    have h₁ := (k_fourier_info (k_moment_test hη i)).cont
    have h₂ := (k_fourier_info (k_moment_test hz i)).cont
    have h₃ := (k_fourier_info hη).cont
    have h₄ := (k_fourier_info hz).cont
    unfold F
    fun_prop
  have hd : Continuous (fun s : ℝ =>
      (1 + ‖ξ‖) * kAmp i η (s • ξ) * kAmp i z ((1 - s) • ξ)) := by
    have h₁ := k_amp_cont hη i
    have h₂ := k_amp_cont hz i
    fun_prop
  rw [k_flux_fourier hη hz]
  change (1 + ‖ξ‖) * ‖∫ s in Icc (0 : ℝ) 1, F s‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (show 0 ≤ 1 + ‖ξ‖ by positivity)).trans ?_
  rw [← integral_const_mul]
  apply integral_mono
    ((continuous_const.mul hc.norm).continuousOn.integrableOn_compact isCompact_Icc)
    (hd.continuousOn.integrableOn_compact isCompact_Icc)
  intro s
  change (1 + ‖ξ‖) * ‖F s‖ ≤
    (1 + ‖ξ‖) * kAmp i η (s • ξ) * kAmp i z ((1 - s) • ξ)
  rw [mul_assoc (1 + ‖ξ‖)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold F kAmp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_nonneg (norm_nonneg (kFourier (kMoment i η) (s • ξ)))
    (norm_nonneg (kFourier (kMoment i z) ((1 - s) • ξ)))
  have h₂ := mul_nonneg (norm_nonneg (kFourier η (s • ξ)))
    (norm_nonneg (kFourier z ((1 - s) • ξ)))
  linarith only [h₁, h₂]

private lemma k_flux_bound_one {η : KFun} (hη : KTest η) (i : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : KFun, KTest z →
      kH (kFlux i η z) ≤ C * kEnergy z := by
  obtain ⟨M, hM, hm⟩ := k_amp_decay hη i
  let J : KFun := fun y => ((1 + ‖y‖) * kAmp i η y) ^ 2
  have hj : Integrable J volume := k_amp_weighted hη i
  have hj₀ : 0 ≤ ∫ y, J y := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨100 * (64 * M ^ 2 + 64 * ∫ y, J y), by positivity, ?_⟩
  intro z hz
  let E := 4 * kEnergy z
  let D : KFun := fun y => 16 * M ^ 2 * kAmp i z y ^ 2
  let G : KFun := fun y => 16 * E * J y
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (kEnergy_nonneg _)
  have hA := k_amp_cont hη i
  have hB := k_amp_cont hz i
  have hd : Continuous D := by unfold D; fun_prop
  have hg : Continuous G := by unfold G J; fun_prop
  have hd₀ (y : KPoint) : 0 ≤ D y := by unfold D; positivity
  have hg₀ (y : KPoint) : 0 ≤ G y := by unfold G J; positivity
  obtain ⟨hi, he⟩ := k_amp_energy hz i
  have hdi : Integrable D volume := hi.const_mul _
  have hgi : Integrable G volume := hj.const_mul _
  have hf := k_fourier_info (k_flux_test hη hz i)
  have hbound (ξ : KPoint) :
      kSpectrum (kFlux i η z) ξ ≤ kAvg (kTrans D G) ξ := by
    exact k_schur_average hA hB (k_amp_nonneg _ _) (k_amp_nonneg _ _)
      hm (k_amp_uniform hz i) (by positivity) ξ
      (k_flux_frequency_bound hη hz i ξ)
  have h := k_trans_mass hd hg hd₀ hg₀ hdi hgi hf.weighted
    (fun _ => sq_nonneg _) hbound
  unfold D G at h
  rw [integral_const_mul, integral_const_mul] at h
  unfold E at h
  have h' := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 16 * M ^ 2 by positivity)
  linarith only [h, h', hf.grad]

/-- The first-order estimate for the averaged segment integral. -/
private lemma k_flux_bound {η : KFun} (hη : KTest η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : KFun, KTest z →
      ∀ i, kH (kFlux i η z) ≤ C * kEnergy z := by
  obtain ⟨A, hA, ha⟩ := k_flux_bound_one hη 0
  obtain ⟨B, hB, hb⟩ := k_flux_bound_one hη 1
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro z hz i
  fin_cases i
  · exact (ha z hz).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB) (kEnergy_nonneg _))
  · exact (hb z hz).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA) (kEnergy_nonneg _))

private lemma k_energy_add_le {u v : KFun}
    (hu : MemLp u 2 kμ) (hv : MemLp v 2 kμ) :
    kEnergy (fun q => u q + v q) ≤ 2 * (kEnergy u + kEnergy v) := by
  unfold kEnergy
  rw [← integral_add hu.integrable_sq hv.integrable_sq, ← integral_const_mul]
  apply integral_mono (hu.add hv).integrable_sq
    ((hu.integrable_sq.add hv.integrable_sq).const_mul 2)
  intro q
  change (u q + v q) ^ 2 ≤ 2 * (u q ^ 2 + v q ^ 2)
  nlinarith [sq_nonneg (u q - v q)]

private lemma k_H_add_le {u v : KFun} (hu : KTest u) (hv : KTest v) :
    kH (fun q => u q + v q) ≤ 2 * (kH u + kH v) := by
  have hd (i : Fin 2) :
      pd i (fun q => u q + v q) = fun q => pd i u q + pd i v q := by
    funext q
    have hu' := (hu.smooth.differentiable (by simp) q).hasFDerivAt
    have hv' := (hv.smooth.differentiable (by simp) q).hasFDerivAt
    unfold pd
    erw [(hu'.add hv').fderiv]
    simp
  unfold kH
  rw [hd 0, hd 1]
  linarith only [k_energy_add_le hu.lp hv.lp,
    k_energy_add_le (hu.dlp 0) (hv.dlp 0),
    k_energy_add_le (hu.dlp 1) (hv.dlp 1)]

private lemma k_flux_uniform {η : KFun} (hη : KTest η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : KFun, KTest z →
      ∀ i, kH (kFlux i η z) ≤ C * kEnergy z ∧
        ∀ j, kH (pd j (kFlux i η z)) ≤ 2 * C * kH z := by
  obtain ⟨A, hA, ha⟩ := k_flux_bound hη
  obtain ⟨B, hB, hb⟩ := k_flux_bound (k_test_deriv hη 0)
  obtain ⟨D, hD, hd⟩ := k_flux_bound (k_test_deriv hη 1)
  let C := 1 + A + B + D
  have hC : 1 ≤ C := by unfold C; linarith
  have hac : A ≤ C := by unfold C; linarith
  have hbc : B ≤ C := by unfold C; linarith
  have hdc : D ≤ C := by unfold C; linarith
  refine ⟨C, hC, ?_⟩
  intro z hz i
  refine ⟨(ha z hz i).trans
    (mul_le_mul_of_nonneg_right hac (kEnergy_nonneg z)), ?_⟩
  intro j
  have hfirst : kH (kFlux i (pd j η) z) ≤ C * kEnergy z := by
    fin_cases j
    · exact (hb z hz i).trans
        (mul_le_mul_of_nonneg_right hbc (kEnergy_nonneg z))
    · exact (hd z hz i).trans
        (mul_le_mul_of_nonneg_right hdc (kEnergy_nonneg z))
  have hsecond : kH (kFlux i η (pd j z)) ≤ C * kEnergy (pd j z) :=
    (ha _ (k_test_deriv hz j) i).trans
      (mul_le_mul_of_nonneg_right hac (kEnergy_nonneg _))
  have hsum : kEnergy z + kEnergy (pd j z) ≤ kH z := by
    unfold kH
    fin_cases j
    · exact le_add_of_nonneg_right (kEnergy_nonneg _)
    · change kEnergy z + kEnergy (pd 1 z) ≤ _
      linarith [kEnergy_nonneg (pd 0 z)]
  rw [(k_flux_calculus hη hz).2.1 i j]
  have ht := k_H_add_le
    (k_flux_test (k_test_deriv hη j) hz i)
    (k_flux_test hη (k_test_deriv hz j) i)
  have he := mul_le_mul_of_nonneg_left hsum (show 0 ≤ C by linarith)
  linarith only [ht, he, hfirst, hsecond]

private lemma k_unit_lifting :
    ∃ (K m n : ℝ) (η : KFun), 1 ≤ K ∧ KLifting K m n η := by
  obtain ⟨η, hη, hm⟩ := k_normalized_test
  obtain ⟨C, hC, hbound⟩ := k_flux_uniform hη
  refine ⟨6 * C, kPair Prod.fst η, kPair Prod.snd η, η,
    by linarith, hη, ?_⟩
  intro z hz
  obtain ⟨_, _, hdiv, hu, hv⟩ := k_flux_calculus hη hz
  rw [hm, one_mul] at hu hv
  refine ⟨kFlux 0 η z, kFlux 1 η z,
    k_test_second (k_flux_test hη hz 0),
    k_test_second (k_flux_test hη hz 1), ?_, hu, hv, ?_, ?_⟩
  · funext q
    rw [hdiv q, hm, one_mul, sub_add_cancel]
  · have hp := mul_nonneg (show 0 ≤ C by linarith) (kEnergy_nonneg z)
    linarith only [(hbound z hz 0).1, (hbound z hz 1).1, hp]
  · linarith only [(hbound z hz 0).2 1, (hbound z hz 1).2 1,
      (hbound z hz 1).2 0]

private lemma k_duality {f : KFun} {L B : ℝ}
    (hf : MemLp f 2 kμ) (hL : 0 < L)
    (h : ∀ z : KFun, KTest z →
      2 * L * |kPair f z| ≤ B + L * kEnergy z) :
    L * kEnergy f ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨z, hz, hsmall⟩ := k_test_dense hf (div_pos hε hL)
  rw [k_energy_sub hf hz.lp, le_div_iff₀ hL] at hsmall
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (kPair f z))
    (show 0 ≤ 2 * L by positivity)
  linarith only [h z hz, hsmall, hp]

private lemma k_weak_estimate {f h : KFun} {i j : Fin 2} {g : KData}
    (hg : ∀ l, MemLp (g l) 2 kμ)
    (hw : WeakSum kUnit f h i j g) {L : ℝ} (hL : 0 ≤ L)
    {z : KFun} (hz : KTest z) :
    2 * L * |kPair f (pd i z) + kPair h (pd j z)| ≤
      L ^ 2 * kD g + kH z := by
  have he : kPair f (pd i z) + kPair h (pd j z) =
      kPair (g 1) (pd 0 z) + kPair (g 2) (pd 1 z) - kPair (g 0) z := by
    have hw' := hw z hz.smooth hz.compact hz.inside
    change kPair (g 0) z - kPair (g 1) (pd 0 z) - kPair (g 2) (pd 1 z) =
      -kPair f (pd i z) - kPair h (pd j z) at hw'
    linarith
  rw [he]
  have h₀ := k_young (hg 0) hz.lp L
  have h₁ := k_young (hg 1) (hz.dlp 0) L
  have h₂ := k_young (hg 2) (hz.dlp 1) L
  have ht := mul_le_mul_of_nonneg_left
    (k_abs_three (kPair (g 1) (pd 0 z)) (kPair (g 2) (pd 1 z))
      (kPair (g 0) z)) (show 0 ≤ 2 * L by positivity)
  unfold kD kH
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change _ ≤ L ^ 2 * (kEnergy (g 0) + (kEnergy (g 1) + kEnergy (g 2))) +
    (kEnergy z + kEnergy (pd 0 z) + kEnergy (pd 1 z))
  linarith only [h₀, h₁, h₂, ht]

private lemma k_weak_single {f : KFun} {i : Fin 2} {g : KData}
    (hg : ∀ l, MemLp (g l) 2 kμ)
    (hw : WeakSum kUnit f (fun _ => 0) i 0 g)
    {L : ℝ} (hL : 0 ≤ L) {z : KFun} (hz : KTest z) :
    2 * L * |kPair f (pd i z)| ≤ L ^ 2 * kD g + kH z := by
  simpa only [k_pair_zero, add_zero] using k_weak_estimate hg hw hL hz

private noncomputable def kPlane (c s t : ℝ) (q : KPoint) : ℝ :=
  c - s * q.1 - t * q.2

private lemma k_plane_mem (c s t : ℝ) :
    MemLp (kPlane c s t) 2 kμ := by
  apply k_mem_continuous
  unfold kPlane
  fun_prop

private lemma k_plane_pair {z : KFun} (hz : KTest z) (c s t : ℝ) :
    kPair (kPlane c s t) z =
      c * kMass z - s * kPair Prod.fst z - t * kPair Prod.snd z := by
  have hc : MemLp (fun _ : KPoint => c) 2 kμ :=
    k_mem_continuous continuous_const
  have hs : MemLp (fun q : KPoint => s * q.1) 2 kμ :=
    k_mem_continuous (by fun_prop)
  have ht : MemLp (fun q : KPoint => t * q.2) 2 kμ :=
    k_mem_continuous (by fun_prop)
  have hcs : MemLp (fun q : KPoint => c - s * q.1) 2 kμ :=
    k_mem_continuous (by fun_prop)
  unfold kPlane
  rw [k_pair_sub hcs ht hz.lp, k_pair_sub hc hs hz.lp,
    k_pair_const, k_pair_const_mul, k_pair_const_mul]

private def KControl (f : KFun) (i : Fin 2) (s L B J : ℝ) : Prop :=
  ∀ z : KFun, KTest z →
    2 * L * |kPair f (pd i z) - s * kMass z| ≤ B + J * kH z

private lemma k_control_mono {f : KFun} {i : Fin 2} {s L B B' J J' : ℝ}
    (h : KControl f i s L B J) (hB : B ≤ B') (hJ : J ≤ J') :
    KControl f i s L B' J' := by
  intro z hz
  exact (h z hz).trans
    (add_le_add hB (mul_le_mul_of_nonneg_right hJ (kH_nonneg z)))

private lemma k_control_zero {f : KFun} {i : Fin 2} {g : KData}
    (hg : ∀ l, MemLp (g l) 2 kμ)
    (hw : WeakSum kUnit f (fun _ => 0) i 0 g)
    {L : ℝ} (hL : 0 ≤ L) :
    KControl f i 0 L (L ^ 2 * kD g) 1 := by
  intro z hz
  simpa only [zero_mul, sub_zero, one_mul] using k_weak_single hg hw hL hz

/-- The first moments of the inverse divergence determine the affine part. -/
private lemma k_affine_estimate {K m n L B J s t : ℝ} {η f : KFun}
    (hlift : KLifting K m n η) (hL : 0 < L)
    (hJ : 0 ≤ J) (hJK : J * K ≤ L)
    (hf : MemLp f 2 kμ)
    (h₀ : KControl f 0 s L B J) (h₁ : KControl f 1 t L B J) :
    ∃ c : ℝ, L * kEnergy (fun q => f q - kPlane c s t q) ≤ 2 * B := by
  let c := kPair f η + s * m + t * n
  refine ⟨c, ?_⟩
  have hres : MemLp (fun q => f q - kPlane c s t q) 2 kμ :=
    hf.sub (k_plane_mem c s t)
  apply k_duality hres hL
  intro z hz
  obtain ⟨u, v, hu, hv, he, hmu, hmv, hbound, _⟩ := hlift.2 z hz
  have hpair := k_pair_split hf (hu.test.dlp 0) (hv.test.dlp 1)
    hlift.1.lp he
  have hid : kPair (fun q => f q - kPlane c s t q) z =
      (kPair f (pd 0 u) - s * kMass u) +
      (kPair f (pd 1 v) - t * kMass v) := by
    rw [k_pair_sub hf (k_plane_mem c s t) hz.lp, k_plane_pair hz,
      hpair, hmu, hmv]
    dsimp [c]
    ring
  rw [hid]
  have ht := mul_le_mul_of_nonneg_left
    (abs_add_le (kPair f (pd 0 u) - s * kMass u)
      (kPair f (pd 1 v) - t * kMass v))
    (show 0 ≤ 2 * L by positivity)
  have hb := mul_le_mul_of_nonneg_left hbound hJ
  have hc := mul_le_mul_of_nonneg_right hJK (kEnergy_nonneg z)
  linarith only [ht, hb, hc, h₀ u hu.test, h₁ v hv.test]

private lemma k_pd_split {z u v η : KFun} {c : ℝ}
    (hu : KTest u) (hv : KTest v) (hη : KTest η)
    (he : z = fun q => u q + v q + c * η q) (i : Fin 2) :
    pd i z = fun q => pd i u q + pd i v q + c * pd i η q := by
  funext q
  rw [he]
  have hu' := (hu.smooth.differentiable (by simp) q).hasFDerivAt
  have hv' := (hv.smooth.differentiable (by simp) q).hasFDerivAt
  have hη' := (hη.smooth.differentiable (by simp) q).hasFDerivAt
  unfold pd
  erw [((hu'.add hv').add (hη'.const_mul c)).fderiv]
  simp

/-- The mixed derivative cancels after lifting the skew component. -/
private lemma k_skew_control {K m n L : ℝ} {η a b : KFun}
    {g g' g'' : KData}
    (hlift : KLifting K m n η) (hL : 0 ≤ L)
    (ha : MemLp a 2 kμ)
    (hg : ∀ i, MemLp (g i) 2 kμ)
    (hg' : ∀ i, MemLp (g' i) 2 kμ)
    (hg'' : ∀ i, MemLp (g'' i) 2 kμ)
    (hwa : WeakSum kUnit a (fun _ => 0) 0 0 g)
    (hwb : WeakSum kUnit b (fun _ => 0) 1 0 g')
    (hwm : WeakSum kUnit b a 0 1 g'') :
    KControl a 1 (kPair a (pd 1 η)) L
      (L ^ 2 * (kD g + kD g' + kD g'')) K := by
  intro z hz
  obtain ⟨u, v, hu, hv, he, _, _, _, hbound⟩ := hlift.2 z hz
  have hd := k_pd_split (hu.deriv 0) (hv.deriv 1) hlift.1 he 1
  have hp := k_pair_split ha ((hu.deriv 0).dlp 1) ((hv.deriv 1).dlp 1)
    (hlift.1.dlp 1) hd
  rw [hu.mixed] at hp
  have hid :
      kPair a (pd 1 z) - kPair a (pd 1 η) * kMass z =
      kPair a (pd 0 (pd 1 u)) +
        (kPair b (pd 0 (pd 1 v)) + kPair a (pd 1 (pd 1 v))) -
        kPair b (pd 1 (pd 0 v)) := by
    rw [hv.mixed, hp]
    ring
  rw [hid]
  have h₀ := k_weak_single hg hwa hL (hu.deriv 1)
  have h₁ := k_weak_single hg' hwb hL (hv.deriv 0)
  have h₂ := k_weak_estimate hg'' hwm hL (hv.deriv 1)
  have ht := mul_le_mul_of_nonneg_left
    (k_abs_three (kPair a (pd 0 (pd 1 u)))
      (kPair b (pd 0 (pd 1 v)) + kPair a (pd 1 (pd 1 v)))
      (kPair b (pd 1 (pd 0 v))))
    (show 0 ≤ 2 * L by positivity)
  linarith only [ht, h₀, h₁, h₂, hbound]

private lemma k_other_skew {K L B s : ℝ} {a b : KFun} {g : KData}
    (hL : 0 ≤ L)
    (hs : KControl a 1 s L B K)
    (hg : ∀ i, MemLp (g i) 2 kμ)
    (hw : WeakSum kUnit b a 0 1 g)
    (hB : L ^ 2 * kD g ≤ B) :
    KControl b 0 (-s) L (2 * B) (K + 1) := by
  intro z hz
  have he :
      kPair b (pd 0 z) - -s * kMass z =
        (kPair b (pd 0 z) + kPair a (pd 1 z)) -
        (kPair a (pd 1 z) - s * kMass z) := by
    ring
  rw [he]
  have ht := mul_le_mul_of_nonneg_left
    (k_abs_diff (kPair b (pd 0 z) + kPair a (pd 1 z))
      (kPair a (pd 1 z) - s * kMass z))
    (show 0 ≤ 2 * L by positivity)
  have hm := k_weak_estimate hg hw hL hz
  linarith only [ht, hm, hB, hs z hz]

private lemma k_unit_scalar {K m n : ℝ} {η : KFun}
    (hK : 1 ≤ K) (hlift : KLifting K m n η)
    {ψ : KFun} {g g' : KData}
    (hψ : MemLp ψ 2 kμ)
    (hg : ∀ i, MemLp (g i) 2 kμ)
    (hg' : ∀ i, MemLp (g' i) 2 kμ)
    (hw : WeakSum kUnit ψ (fun _ => 0) 0 0 g)
    (hw' : WeakSum kUnit ψ (fun _ => 0) 1 0 g') :
    ∃ c : ℝ, kEnergy (fun q => ψ q - c) ≤
      8 * ((K + 1) * K) * (kD g + kD g') := by
  let L := (K + 1) * K
  let D := kD g + kD g'
  have hK₀ : 0 < K := by linarith
  have hL : 0 < L := mul_pos (by linarith) hK₀
  have hD : 0 ≤ D := add_nonneg (kD_nonneg _) (kD_nonneg _)
  have h₀ : KControl ψ 0 0 L (L ^ 2 * D) (K + 1) := by
    apply k_control_mono (k_control_zero hg hw hL.le)
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact le_add_of_nonneg_right (kD_nonneg _)
    · linarith
  have h₁ : KControl ψ 1 0 L (L ^ 2 * D) (K + 1) := by
    apply k_control_mono (k_control_zero hg' hw' hL.le)
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact le_add_of_nonneg_left (kD_nonneg _)
    · linarith
  obtain ⟨c, hc⟩ := k_affine_estimate hlift hL
    (show 0 ≤ K + 1 by linarith) (le_refl L) hψ h₀ h₁
  simp only [kPlane, zero_mul, sub_zero] at hc
  refine ⟨c, ?_⟩
  change kEnergy (fun q => ψ q - c) ≤ 8 * L * D
  apply (mul_le_mul_iff_right₀ hL).mp
  have hpos : 0 ≤ L ^ 2 * D := mul_nonneg (sq_nonneg _) hD
  linarith only [hc, hpos]

set_option maxHeartbeats 600000 in
private lemma k_unit_vector {K m n : ℝ} {η : KFun}
    (hK : 1 ≤ K) (hlift : KLifting K m n η)
    {a b : KFun} {g g' g'' : KData}
    (ha : MemLp a 2 kμ) (hb : MemLp b 2 kμ)
    (hg : ∀ i, MemLp (g i) 2 kμ)
    (hg' : ∀ i, MemLp (g' i) 2 kμ)
    (hg'' : ∀ i, MemLp (g'' i) 2 kμ)
    (hwa : WeakSum kUnit a (fun _ => 0) 0 0 g)
    (hwb : WeakSum kUnit b (fun _ => 0) 1 0 g')
    (hwm : WeakSum kUnit b a 0 1 g'') :
    ∃ c₁ c₂ k : ℝ,
      (∫ q, ((a q - (c₁ + k * q.2)) ^ 2 +
        (b q - (c₂ - k * q.1)) ^ 2) ∂kμ) ≤
      8 * ((K + 1) * K) * (kD g + kD g' + kD g'') := by
  let L := (K + 1) * K
  let D := kD g + kD g' + kD g''
  let B := L ^ 2 * D
  let s := kPair a (pd 1 η)
  have hK₀ : 0 < K := by linarith
  have hL : 0 < L := mul_pos (by linarith) hK₀
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (kD_nonneg _) (kD_nonneg _)) (kD_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) hD
  have hd₀ : L ^ 2 * kD g ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    dsimp [D]
    linarith [kD_nonneg g', kD_nonneg g'']
  have hd₁ : L ^ 2 * kD g' ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    dsimp [D]
    linarith [kD_nonneg g, kD_nonneg g'']
  have hd₂ : L ^ 2 * kD g'' ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    dsimp [D]
    linarith [kD_nonneg g, kD_nonneg g']
  have hs : KControl a 1 s L B K :=
    k_skew_control hlift hL.le ha hg hg' hg'' hwa hwb hwm
  have ha₀ : KControl a 0 0 L (2 * B) (K + 1) :=
    k_control_mono (k_control_zero hg hwa hL.le)
      (by linarith) (by linarith)
  have ha₁ : KControl a 1 s L (2 * B) (K + 1) :=
    k_control_mono hs (by linarith) (by linarith)
  have hb₀ : KControl b 0 (-s) L (2 * B) (K + 1) :=
    k_other_skew hL.le hs hg'' hwm hd₂
  have hb₁ : KControl b 1 0 L (2 * B) (K + 1) :=
    k_control_mono (k_control_zero hg' hwb hL.le)
      (by linarith) (by linarith)
  obtain ⟨c₁, hc₁⟩ := k_affine_estimate hlift hL
    (show 0 ≤ K + 1 by linarith) (le_refl L) ha ha₀ ha₁
  obtain ⟨c₂, hc₂⟩ := k_affine_estimate hlift hL
    (show 0 ≤ K + 1 by linarith) (le_refl L) hb hb₀ hb₁
  refine ⟨c₁, c₂, -s, ?_⟩
  have he₁ : (fun q : KPoint => a q - (c₁ + -s * q.2)) =
      (fun q => a q - kPlane c₁ 0 s q) := by
    funext q
    unfold kPlane
    ring
  have he₂ : (fun q : KPoint => b q - (c₂ - -s * q.1)) =
      (fun q => b q - kPlane c₂ (-s) 0 q) := by
    funext q
    unfold kPlane
    ring
  have hi₁ : Integrable (fun q => (a q - (c₁ + -s * q.2)) ^ 2) kμ := by
    have h : MemLp (fun q => a q - (c₁ + -s * q.2)) 2 kμ := by
      rw [he₁]
      exact ha.sub (k_plane_mem _ _ _)
    exact h.integrable_sq
  have hi₂ : Integrable (fun q => (b q - (c₂ - -s * q.1)) ^ 2) kμ := by
    have h : MemLp (fun q => b q - (c₂ - -s * q.1)) 2 kμ := by
      rw [he₂]
      exact hb.sub (k_plane_mem _ _ _)
    exact h.integrable_sq
  rw [integral_add hi₁ hi₂]
  change kEnergy (fun q => a q - (c₁ + -s * q.2)) +
    kEnergy (fun q => b q - (c₂ - -s * q.1)) ≤ 8 * L * D
  rw [he₁, he₂]
  apply (mul_le_mul_iff_right₀ hL).mp
  dsimp [B] at hc₁ hc₂
  linarith only [hc₁, hc₂]

/-! ### Change of scale -/

private noncomputable def kChart (p : KPoint) (r : ℝ) (hr : 0 < r) :
    KPoint ≃ₜ KPoint where
  toFun := fun q => r • q + p
  invFun := fun y => r⁻¹ • (y - p)
  left_inv := by
    intro q
    simp [smul_smul, hr.ne']
  right_inv := by
    intro y
    simp [smul_smul, hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma k_chart_image (p : KPoint) (r : ℝ) (hr : 0 < r) :
    kChart p r hr '' kUnit = kBox p r := by
  let e := kChart p r hr
  have hmem (y : KPoint) : e.symm y ∈ kUnit ↔ y ∈ kBox p r := by
    change ((r⁻¹ * (y.1 - p.1) ∈ Ioo (0 : ℝ) 1) ∧
      (r⁻¹ * (y.2 - p.2) ∈ Ioo (0 : ℝ) 1)) ↔
      (y.1 ∈ Ioo p.1 (p.1 + r) ∧ y.2 ∈ Ioo p.2 (p.2 + r))
    simp only [mem_Ioo, inv_mul_eq_div, lt_div_iff₀ hr, div_lt_iff₀ hr,
      zero_mul, one_mul]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  ext y
  change y ∈ e '' kUnit ↔ _
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hmem (e q)).mp (by simpa using hq)
  · intro hy
    exact ⟨e.symm y, (hmem y).mpr hy, e.apply_symm_apply y⟩

open scoped Pointwise in
private lemma k_chart_volume (p : KPoint) (r : ℝ) (hr : 0 < r)
    (s : Set KPoint) :
    volume (kChart p r hr '' s) = ENNReal.ofReal (r ^ 2) * volume s := by
  have he : kChart p r hr '' s =
      (fun y : KPoint => y + -p) ⁻¹' (r • s) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      change r • q + p + -p ∈ r • s
      exact ⟨q, hq, by simp⟩
    · rintro ⟨q, hq, heq⟩
      refine ⟨q, hq, ?_⟩
      change r • q + p = y
      change r • q = y + -p at heq
      rw [heq]
      simp
  rw [he, measure_preimage_add_right, Measure.addHaar_smul]
  simp [KPoint, Module.finrank_prod, abs_of_pos hr]

private lemma k_chart_mp (p : KPoint) (r : ℝ) (hr : 0 < r) :
    MeasurePreserving (kChart p r hr)
      (ENNReal.ofReal (r ^ 2) • kμ) (volume.restrict (kBox p r)) := by
  let e := kChart p r hr
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  have he : e '' (e ⁻¹' s ∩ kUnit) = s ∩ kBox p r := by
    rw [Set.image_inter e.injective, Set.image_preimage_eq s e.surjective]
    exact congrArg (fun t => s ∩ t) (k_chart_image p r hr)
  rw [Measure.map_apply e.continuous.measurable hs, Measure.smul_apply,
    Measure.restrict_apply (e.continuous.measurable hs),
    Measure.restrict_apply hs, ← he]
  exact (k_chart_volume p r hr (e ⁻¹' s ∩ kUnit)).symm

private lemma k_chart_integral (p : KPoint) (r : ℝ) (hr : 0 < r)
    (f : KFun) :
    (∫ y in kBox p r, f y) = r ^ 2 * ∫ q, f (kChart p r hr q) ∂kμ := by
  let e := kChart p r hr
  have hm := k_chart_mp p r hr
  have he : MeasurableEmbedding (kChart p r hr) :=
    e.toMeasurableEquiv.measurableEmbedding
  rw [← hm.map_eq, he.integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg r)]
  <;> rfl

private lemma k_chart_mem (p : KPoint) (r : ℝ) (hr : 0 < r)
    {f : KFun} (hf : MemLp f 2 (volume.restrict (kBox p r))) :
    MemLp (f ∘ kChart p r hr) 2 kμ := by
  have h := hf.comp_measurePreserving (k_chart_mp p r hr)
  have hc : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have h' : MemLp (f ∘ kChart p r hr) 2
      ((ENNReal.ofReal (r ^ 2))⁻¹ • (ENNReal.ofReal (r ^ 2) • kμ)) :=
    h.smul_measure (ENNReal.inv_ne_top.mpr hc)
  rw [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul] at h'
  exact h'

private lemma k_chart_support (p : KPoint) (r : ℝ) (hr : 0 < r)
    {z : KFun} (hc : HasCompactSupport z) (hs : tsupport z ⊆ kUnit) :
    HasCompactSupport (z ∘ (kChart p r hr).symm) ∧
      tsupport (z ∘ (kChart p r hr).symm) ⊆ kBox p r := by
  let e := kChart p r hr
  have hk : IsCompact (e '' tsupport z) := hc.image e.continuous
  have hsub : tsupport (z ∘ e.symm) ⊆ e '' tsupport z := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    exact ⟨e.symm y, subset_closure (show e.symm y ∈ Function.support z from hy),
      e.apply_symm_apply y⟩
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  rw [← k_chart_image p r hr]
  exact hsub.trans (Set.image_mono hs)

private lemma k_chart_pd (p : KPoint) (r : ℝ) (hr : 0 < r)
    {z : KFun} (hz : ContDiff ℝ (⊤ : ℕ∞) z) (i : Fin 2) (q : KPoint) :
    pd i (z ∘ (kChart p r hr).symm) (kChart p r hr q) = r⁻¹ * pd i z q := by
  let e := kChart p r hr
  have hd : HasFDerivAt e.symm
      (r⁻¹ • ContinuousLinearMap.id ℝ KPoint) (e q) := by
    change HasFDerivAt (fun y : KPoint => r⁻¹ • (y - p)) _ _
    exact ((hasFDerivAt_id (𝕜 := ℝ) (e q)).sub_const p).const_smul r⁻¹
  have hz' := (hz.differentiable (by simp) (e.symm (e q))).hasFDerivAt
  change pd i (z ∘ e.symm) (e q) = _
  unfold pd
  rw [(hz'.comp (e q) hd).fderiv]
  simp [ContinuousLinearMap.comp_apply]

private noncomputable def kScaleData (e : KPoint ≃ₜ KPoint) (r : ℝ)
    (g : KData) (i : Fin 3) (q : KPoint) : ℝ :=
  (if i = 0 then r else 1) * g i (e q)

private lemma k_scale_mem (p : KPoint) (r : ℝ) (hr : 0 < r)
    {g : KData} (hg : ∀ i, MemLp (g i) 2 (volume.restrict (kBox p r))) :
    ∀ i, MemLp (kScaleData (kChart p r hr) r g i) 2 kμ := by
  intro i
  exact (k_chart_mem p r hr (hg i)).const_mul (if i = 0 then r else 1)

private lemma k_scale_energy (p : KPoint) (r : ℝ) (hr : 0 < r)
    (hr₁ : 1 ≤ r) (g : KData) :
    kD (kScaleData (kChart p r hr) r g) ≤
      ∑ i, ∫ q in kBox p r, g i q ^ 2 := by
  unfold kD
  apply Finset.sum_le_sum
  intro i _
  let e := kChart p r hr
  let c : ℝ := if i = 0 then r else 1
  have hc : c ^ 2 ≤ r ^ 2 := by
    dsimp [c]
    split
    · exact le_rfl
    · nlinarith
  change kEnergy (fun q => c * (g i ∘ e) q) ≤ _
  rw [k_energy_const_mul, k_chart_integral p r hr]
  exact mul_le_mul_of_nonneg_right hc (kEnergy_nonneg (g i ∘ e))

private lemma k_chart_deriv_integral (p : KPoint) (r : ℝ) (hr : 0 < r)
    (f : KFun) {z : KFun} (hz : ContDiff ℝ (⊤ : ℕ∞) z) (i : Fin 2) :
    (∫ y in kBox p r, f y * pd i (z ∘ (kChart p r hr).symm) y) =
      r * kPair (f ∘ kChart p r hr) (pd i z) := by
  rw [k_chart_integral p r hr]
  have he : (fun q => f (kChart p r hr q) *
      pd i (z ∘ (kChart p r hr).symm) (kChart p r hr q)) =
      fun q => r⁻¹ * ((f ∘ kChart p r hr) q * pd i z q) := by
    funext q
    rw [k_chart_pd p r hr hz]
    simp only [Function.comp_apply]
    ring
  rw [he, integral_const_mul]
  unfold kPair
  rw [← mul_assoc, show r ^ 2 * r⁻¹ = r by
    rw [sq, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]]

private lemma k_chart_source_integral (p : KPoint) (r : ℝ) (hr : 0 < r)
    (g : KData) (z : KFun) :
    (∫ y in kBox p r, g 0 y * (z ∘ (kChart p r hr).symm) y) =
      r * kPair (kScaleData (kChart p r hr) r g 0) z := by
  rw [k_chart_integral p r hr]
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply,
    kPair, kScaleData, if_pos rfl, ite_true, mul_assoc, integral_const_mul, sq]

private lemma k_scale_weak (p : KPoint) (r : ℝ) (hr : 0 < r)
    {ψ φ : KFun} {i j : Fin 2} {g : KData}
    (hw : WeakSum (kBox p r) ψ φ i j g) :
    WeakSum kUnit (ψ ∘ kChart p r hr) (φ ∘ kChart p r hr) i j
      (kScaleData (kChart p r hr) r g) := by
  intro z hz hc hs
  let e := kChart p r hr
  obtain ⟨hc', hs'⟩ := k_chart_support p r hr hc hs
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) e.symm := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y : KPoint => r⁻¹ • (y - p))
    fun_prop
  have h := hw (z ∘ e.symm) (hz.comp hdiff) hc' hs'
  rw [k_chart_source_integral p r hr g z,
    k_chart_deriv_integral p r hr (g 1) hz 0,
    k_chart_deriv_integral p r hr (g 2) hz 1,
    k_chart_deriv_integral p r hr ψ hz i,
    k_chart_deriv_integral p r hr φ hz j] at h
  have h₁ : kScaleData e r g 1 = g 1 ∘ e := by
    funext q
    simp [kScaleData]
  have h₂ : kScaleData e r g 2 = g 2 ∘ e := by
    funext q
    simp [kScaleData]
  change kPair (kScaleData e r g 0) z -
      kPair (kScaleData e r g 1) (pd 0 z) -
      kPair (kScaleData e r g 2) (pd 1 z) =
    -kPair (ψ ∘ e) (pd i z) - kPair (φ ∘ e) (pd j z)
  rw [h₁, h₂]
  apply mul_left_cancel₀ hr.ne'
  rw [mul_sub, mul_sub, mul_sub, mul_neg]
  exact h

private lemma k_unscale_scalar (p : KPoint) (r : ℝ) (hr : 0 < r)
    (ψ : KFun) (c : ℝ) :
    (∫ q in kBox p r, (ψ q - c) ^ 2) =
      r ^ 2 * kEnergy (fun q => (ψ ∘ kChart p r hr) q - c) := by
  exact k_chart_integral p r hr (fun q => (ψ q - c) ^ 2)

private lemma k_unscale_vector (p : KPoint) (r : ℝ) (hr : 0 < r)
    (a b : KFun) (c₁ c₂ k : ℝ) :
    (∫ q in kBox p r,
      ((a q - ((c₁ - k / r * p.2) + k / r * q.2)) ^ 2 +
       (b q - ((c₂ + k / r * p.1) - k / r * q.1)) ^ 2)) =
    r ^ 2 * ∫ q,
      (((a ∘ kChart p r hr) q - (c₁ + k * q.2)) ^ 2 +
       ((b ∘ kChart p r hr) q - (c₂ - k * q.1)) ^ 2) ∂kμ := by
  rw [k_chart_integral p r hr]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [Function.comp_apply]
  have h₁ : (c₁ - k / r * p.2) + k / r * (kChart p r hr q).2 =
      c₁ + k * q.2 := by
    change (c₁ - k / r * p.2) + k / r * (r * q.2 + p.2) = _
    field_simp
    <;> ring
  have h₂ : (c₂ + k / r * p.1) - k / r * (kChart p r hr q).1 =
      c₂ - k * q.1 := by
    change (c₂ + k / r * p.1) - k / r * (r * q.1 + p.1) = _
    field_simp
    <;> ring
  rw [h₁, h₂]

private lemma k_scale_bound {C r E S T : ℝ} (hC : 0 ≤ C)
    (he : E ≤ C * S) (hs : S ≤ T) :
    r ^ 2 * E ≤ C * r ^ 2 * T := by
  calc
    r ^ 2 * E ≤ r ^ 2 * (C * T) :=
      mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left hs hC)) (sq_nonneg _)
    _ = C * r ^ 2 * T := by ring

set_option maxHeartbeats 600000 in
private lemma k_scalar_square {K m n : ℝ} {η : KFun}
    (hK : 1 ≤ K) (hlift : KLifting K m n η)
    (p : KPoint) (r : ℝ) (hr₁ : 1 ≤ r)
    (ψ : KFun) (g g' : KData)
    (hψ : MemLp ψ 2 (volume.restrict (kBox p r)))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (kBox p r)))
    (hg' : ∀ i, MemLp (g' i) 2 (volume.restrict (kBox p r)))
    (hw : WeakSum (kBox p r) ψ (fun _ => 0) 0 0 g)
    (hw' : WeakSum (kBox p r) ψ (fun _ => 0) 1 0 g') :
    ∃ c : ℝ, (∫ q in kBox p r, (ψ q - c) ^ 2) ≤
      8 * ((K + 1) * K) * r ^ 2 *
        ∑ i, ((∫ q in kBox p r, g i q ^ 2) +
          ∫ q in kBox p r, g' i q ^ 2) := by
  have hr : 0 < r := by linarith
  have hK₀ : 0 < K := by linarith
  have hC : 0 ≤ 8 * ((K + 1) * K) := by positivity
  obtain ⟨c, hc⟩ := k_unit_scalar hK hlift
    (k_chart_mem p r hr hψ)
    (k_scale_mem p r hr hg) (k_scale_mem p r hr hg')
    (k_scale_weak p r hr hw) (k_scale_weak p r hr hw')
  refine ⟨c, ?_⟩
  rw [k_unscale_scalar p r hr, Finset.sum_add_distrib]
  exact k_scale_bound hC hc
    (add_le_add (k_scale_energy p r hr hr₁ g) (k_scale_energy p r hr hr₁ g'))

set_option maxHeartbeats 800000 in
private lemma k_vector_square {K m n : ℝ} {η : KFun}
    (hK : 1 ≤ K) (hlift : KLifting K m n η)
    (p : KPoint) (r : ℝ) (hr₁ : 1 ≤ r)
    (a b : KFun) (g g' g'' : KData)
    (ha : MemLp a 2 (volume.restrict (kBox p r)))
    (hb : MemLp b 2 (volume.restrict (kBox p r)))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (kBox p r)))
    (hg' : ∀ i, MemLp (g' i) 2 (volume.restrict (kBox p r)))
    (hg'' : ∀ i, MemLp (g'' i) 2 (volume.restrict (kBox p r)))
    (hwa : WeakSum (kBox p r) a (fun _ => 0) 0 0 g)
    (hwb : WeakSum (kBox p r) b (fun _ => 0) 1 0 g')
    (hwm : WeakSum (kBox p r) b a 0 1 g'') :
    ∃ c₁ c₂ k : ℝ, (∫ q in kBox p r,
      ((a q - (c₁ + k * q.2)) ^ 2 + (b q - (c₂ - k * q.1)) ^ 2)) ≤
        8 * ((K + 1) * K) * r ^ 2 *
          ∑ i, ((∫ q in kBox p r, g i q ^ 2) +
            (∫ q in kBox p r, g' i q ^ 2) +
            ∫ q in kBox p r, g'' i q ^ 2) := by
  have hr : 0 < r := by linarith
  have hK₀ : 0 < K := by linarith
  have hC : 0 ≤ 8 * ((K + 1) * K) := by positivity
  obtain ⟨c₁, c₂, k, hc⟩ := k_unit_vector hK hlift
    (k_chart_mem p r hr ha) (k_chart_mem p r hr hb)
    (k_scale_mem p r hr hg) (k_scale_mem p r hr hg')
    (k_scale_mem p r hr hg'')
    (k_scale_weak p r hr hwa) (k_scale_weak p r hr hwb)
    (k_scale_weak p r hr hwm)
  refine ⟨c₁ - k / r * p.2, c₂ + k / r * p.1, k / r, ?_⟩
  rw [k_unscale_vector p r hr, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  exact k_scale_bound hC hc
    (add_le_add
      (add_le_add (k_scale_energy p r hr hr₁ g) (k_scale_energy p r hr hr₁ g'))
      (k_scale_energy p r hr hr₁ g''))

/-- **Lemma 8.7, a weak form of Korn's inequality** on squares with sides `r ≥ 1`. For one function whose two derivatives are controlled, and for a vector
field `(a, b)` whose symmetric gradient is controlled. The kernel of the latter consists of the infinitesimal rigid motions `(c₁ + k x, c₂ - k t)`. -/
theorem korn_square : ∃ C > (0 : ℝ), ∀ (t₀ x₀ r : ℝ), 1 ≤ r →
    let A := Ioo t₀ (t₀ + r) ×ˢ Ioo x₀ (x₀ + r)
    (∀ (ψ : ℝ × ℝ → ℝ) (g g' : Fin 3 → ℝ × ℝ → ℝ), MemLp ψ 2 (volume.restrict A) → (∀ i, MemLp (g i) 2 (volume.restrict A)) →
      (∀ i, MemLp (g' i) 2 (volume.restrict A)) → WeakSum A ψ (fun _ => 0) 0 0 g → WeakSum A ψ (fun _ => 0) 1 0 g' →
        ∃ c : ℝ, ∫ q in A, (ψ q - c) ^ 2 ≤ C * r ^ 2 * ∑ i, ((∫ q in A, g i q ^ 2) + ∫ q in A, g' i q ^ 2)) ∧
    ∀ (a b : ℝ × ℝ → ℝ) (g g' g'' : Fin 3 → ℝ × ℝ → ℝ), MemLp a 2 (volume.restrict A) → MemLp b 2 (volume.restrict A) →
      (∀ i, MemLp (g i) 2 (volume.restrict A)) → (∀ i, MemLp (g' i) 2 (volume.restrict A)) → (∀ i, MemLp (g'' i) 2 (volume.restrict A)) →
      WeakSum A a (fun _ => 0) 0 0 g → WeakSum A b (fun _ => 0) 1 0 g' → WeakSum A b a 0 1 g'' →
        ∃ c₁ c₂ k : ℝ, ∫ q in A, ((a q - (c₁ + k * q.2)) ^ 2 + (b q - (c₂ - k * q.1)) ^ 2) ≤
          C * r ^ 2 * ∑ i, ((∫ q in A, g i q ^ 2) + (∫ q in A, g' i q ^ 2) + ∫ q in A, g'' i q ^ 2) := by
  obtain ⟨K, m, n, η, hK, hlift⟩ := k_unit_lifting
  have hK₀ : 0 < K := by linarith
  refine ⟨8 * ((K + 1) * K), by positivity, ?_⟩
  intro t₀ x₀ r hr
  constructor
  · exact k_scalar_square hK hlift (t₀, x₀) r hr
  · exact k_vector_square hK hlift (t₀, x₀) r hr

end DiffusionWaves
