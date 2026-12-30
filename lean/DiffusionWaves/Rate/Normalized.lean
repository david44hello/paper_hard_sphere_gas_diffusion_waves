-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Splitting

public import DiffusionWaves.Kinetic.FluidBounds

public import DiffusionWaves.Kinetic.GasParExists

public import DiffusionWaves.Fluid.Stages

public import DiffusionWaves.Fluid.Steep

public import DiffusionWaves.Line.Close

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 2000000

private noncomputable def distanceM (p : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  phaseNorm p (fun z => f t z - eqGas 1 0 1 z)

private structure RateData (p P h : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  sol : IsSolution 1 p 0 (Ici 0) f f₀
  norm : phaseNorm p f₀ ≤ ENNReal.ofReal P
  ent : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h

private noncomputable def fourth (V : FluidPar) (F : Flow) (t : ℝ) : ℝ :=
  ∫ y, (F.rp V t y ^ 4 + F.rm V t y ^ 4)

private lemma fourth_nonneg (V : FluidPar) (F : Flow) (t : ℝ) :
    0 ≤ fourth V F t := by
  unfold fourth
  exact integral_nonneg fun y => by positivity

private lemma smaller_radius {K e κ : ℝ} (hK : 1 ≤ K) (he : 0 < e) (hκ : 0 < κ) :
    ∃ ε ∈ Ioo (0 : ℝ) κ, ε ≤ e ∧ K * ε ≤ κ := by
  have hK' : 0 < K := by linarith
  refine ⟨min e (κ / (2 * K)), ⟨by positivity, ?_⟩, min_le_left _ _, ?_⟩
  · apply lt_of_le_of_lt (min_le_right _ _)
    rw [div_lt_iff₀ (by positivity : 0 < 2 * K)]
    nlinarith
  · calc
      _ ≤ K * (κ / (2 * K)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK'.le
      _ = κ / 2 := by field_simp
      _ ≤ κ := by linarith

private lemma no_jump_of_unit {p K e ε κ t₀ b n : ℝ} {f : ℝ → Phase → ℝ}
    {N : ℝ → ℝ} (ht₀ : 0 ≤ t₀) (hε : ε ∈ Ioo (0 : ℝ) κ)
    (he : ε ≤ e) (hK : K * ε ≤ κ)
    (hunit : ∀ a ≥ (0 : ℝ), ∀ u : ℝ, 0 ≤ u → u ≤ e →
      distanceM p f a ≤ ENNReal.ofReal u →
      ∀ t ∈ Icc a (a + 1), distanceM p f t ≤ ENNReal.ofReal (K * u))
    (hstart : N t₀ = n)
    (hbound : ∀ t ∈ Ico t₀ b, distanceM p f t ≤ ENNReal.ofReal (N t))
    (hleast : ∀ t ∈ Ico t₀ b, ∀ B ≥ n,
      (∀ r ∈ Icc t₀ t, distanceM p f r ≤ ENNReal.ofReal B) → N t ≤ B) :
    NoJump ε κ t₀ b N := by
  intro hinit T hT hbefore
  have hn : n ≤ ε := hstart ▸ hinit
  have hT₀ := hT.1
  have hTb := hT.2
  let r := max t₀ (T - 1 / 2)
  have hr₀ : t₀ ≤ r := le_max_left _ _
  have hrT : r ≤ T := max_le hT₀ (by linarith)
  have hrb : r < b := hrT.trans_lt hTb
  have hrN : N r ≤ ε := by
    rcases eq_or_lt_of_le hr₀ with h | h
    · rw [← h]
      exact hinit
    · apply hbefore r
      refine ⟨hr₀, ?_⟩
      have ht : t₀ < T := h.trans_le hrT
      exact max_lt ht (by linarith)
  have hrD : distanceM p f r ≤ ENNReal.ofReal ε :=
    (hbound r ⟨hr₀, hrb⟩).trans (ENNReal.ofReal_le_ofReal hrN)
  have hstay := hunit r (ht₀.trans hr₀) ε hε.1.le he hrD
  refine ⟨T + 1 / 2, by linarith, ?_⟩
  intro s hs
  have hs₀ := hs.1
  have hs₁ := (lt_min_iff.mp hs.2).1
  have hsb := (lt_min_iff.mp hs.2).2
  apply hleast s ⟨hs₀, hsb⟩ κ (hn.trans hε.2.le)
  intro q hq
  by_cases hqr : q < r
  · have hqT : q < T := hqr.trans_le hrT
    exact (hbound q ⟨hq.1, hqT.trans hTb⟩).trans
      (ENNReal.ofReal_le_ofReal ((hbefore q ⟨hq.1, hqT⟩).trans hε.2.le))
  · have hr' : T - 1 / 2 ≤ r := le_max_right _ _
    have hqs := hq.2
    exact (hstay q ⟨le_of_not_gt hqr, by linarith⟩).trans
      (ENNReal.ofReal_le_ofReal hK)

private lemma prod_mono {f : ℝ → Phase → ℝ} {a b s t : ℝ}
    (has : a ≤ s) (htb : t ≤ b) :
    totalProd f s t ≤ totalProd f a b := by
  unfold totalProd
  exact lintegral_mono_set (Icc_subset_Icc has htb)

private lemma solution_finite_interval {p T : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hT : 0 ≤ T) :
    IsSolution 1 p 0 (Icc 0 T) f f₀ := by
  refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1,
    fun t ht => hf.bounded t ht.1, hf.init, ?_⟩
  filter_upwards [hf.mild] with z hz
  exact fun t ht => hz t ht.1

private lemma initial_entropy {p h : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h) :
    relEnt (f 0) (eqGas 1 0 1) ≤ ENNReal.ofReal h := by
  have h₀ : relEnt (f 0) (eqGas 1 0 1) = relEnt f₀ (eqGas 1 0 1) := by
    unfold relEnt
    apply lintegral_congr_ae
    filter_upwards [hf.init] with z hz
    rw [hz]
  exact h₀.le.trans he

private lemma production_drop {p h : ℝ} (hp : 6 < p) (hh : 0 ≤ h)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (relEnt (f b) (eqGas 1 0 1)).toReal + (totalProd f a b).toReal ≤
      (relEnt (f a) (eqGas 1 0 1)).toReal ∧
      totalProd f a b ≠ ⊤ := by
  have hb := ha.trans hab
  have hf' := solution_finite_interval hf hb
  have h₀ := entropy_line hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hf' (a := 0) (t := a) le_rfl ha hab
  have h₁ := entropy_line hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hf' ha hab le_rfl
  have hfin : relEnt (f a) (eqGas 1 0 1) < ⊤ :=
    lt_of_le_of_lt ((le_self_add.trans h₀).trans (initial_entropy hf he))
      ENNReal.ofReal_lt_top
  have hsum := lt_of_le_of_lt h₁ hfin
  have hleft : relEnt (f b) (eqGas 1 0 1) ≠ ⊤ :=
    (lt_of_le_of_lt le_self_add hsum).ne
  have hright : totalProd f a b ≠ ⊤ :=
    (lt_of_le_of_lt le_add_self hsum).ne
  refine ⟨?_, hright⟩
  have hm := ENNReal.toReal_mono hfin.ne h₁
  rwa [ENNReal.toReal_add hleft hright] at hm

private lemma small_production_interval {p h d δ : ℝ} (hp : 6 < p)
    (hh : 0 ≤ h) (hd : 0 < d) (hδ : 0 < δ)
    (k : ℕ) (hk : h < (k : ℝ) * δ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h) :
    ∃ i : ℕ, i < k ∧ totalProd f (i * d) ((i + 1 : ℕ) * d) ≤ ENNReal.ofReal δ := by
  by_contra! hbad
  have hdec : ∀ i : ℕ, i ≤ k →
      (relEnt (f (i * d)) (eqGas 1 0 1)).toReal + (i : ℝ) * δ ≤ h := by
    intro i hi
    induction i with
    | zero =>
        have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top (initial_entropy hf he)
        simpa [ENNReal.toReal_ofReal hh] using hv
    | succ i ih =>
        have hik : i < k := hi
        have hprev := ih (Nat.le_of_lt hik)
        have ha : 0 ≤ (i : ℝ) * d := by positivity
        have hab : (i : ℝ) * d ≤ ((i + 1 : ℕ) : ℝ) * d := by
          push_cast
          nlinarith
        obtain ⟨hd', hfin⟩ := production_drop hp hh hf he ha hab
        have hlarge := ENNReal.toReal_mono hfin (hbad i hik).le
        rw [ENNReal.toReal_ofReal hδ.le] at hlarge
        push_cast at hd' hlarge ⊢
        linarith
  have ht := hdec k le_rfl
  have hnn := ENNReal.toReal_nonneg (a := relEnt (f (k * d)) (eqGas 1 0 1))
  linarith

private lemma long_close (H : CitedInputs) {p P h ε d : ℝ} (hp : 6 < p)
    (hP : 0 < P) (hh : 0 ≤ h) (hε : 0 < ε) (hd : 0 < d) :
    ∃ T ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), RateData p P h f f₀ →
      ∃ a ≥ (0 : ℝ), a + d ≤ T ∧
        ∀ t ∈ Icc a (a + d), distanceM p f t ≤ ENNReal.ofReal ε := by
  obtain ⟨L, hL, δ, hδ, hclose⟩ := close_of_little_production H hp
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hP hh hε
  obtain ⟨k, hk⟩ := exists_nat_gt (h / δ)
  have hk' := (div_lt_iff₀ hδ.1).mp hk
  have hD : 0 < L + d := by linarith
  refine ⟨(k : ℝ) * (L + d), by positivity, ?_⟩
  intro f f₀ hf
  obtain ⟨i, hi, hsmall⟩ :=
    small_production_interval hp hh hD hδ.1 k hk' hf.sol hf.ent
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
  have htop := mul_le_mul_of_nonneg_right hi' hD.le
  have hbase : 0 ≤ (i : ℝ) * (L + d) := by positivity
  push_cast at htop hsmall
  refine ⟨(i : ℝ) * (L + d) + L, by linarith, by linarith, ?_⟩
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := ht
  apply hclose f f₀ hf.sol hf.norm hf.ent t (by linarith)
  exact (prod_mono (by linarith : (i : ℝ) * (L + d) ≤ t - L)
    (by linarith : t ≤ ((i : ℝ) + 1) * (L + d))).trans hsmall

private structure Budget (m : ℝ → ℝ) (a b M : ℝ) : Prop where
  nonneg : ∀ t ∈ Ico a b, 0 ≤ m t
  integrable : ∀ t ∈ Ico a b, IntervalIntegrable m volume a t
  bound : ∀ t ∈ Ico a b, (∫ s in a..t, m s) ≤ M

private lemma del_nonneg (g : ℝ → ℝ → Vec3 → ℝ) (t : ℝ) :
    0 ≤ Del g t := by
  unfold Del psq
  apply integral_nonneg
  intro z
  apply mul_nonneg _ (sq_nonneg _)
  rw [pow_one]
  unfold nuM nu
  apply integral_nonneg
  intro w
  unfold stdGas maxwellian
  positivity

private lemma exp_kernel_integral {c u v : ℝ} (hc : 0 < c) (huv : u ≤ v) :
    (∫ s in u..v, Real.exp (-(c * (s - u)))) ≤ 1 / c := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun x => Real.exp (-(c * (x - u))) / (-c))
      (Real.exp (-(c * (s - u)))) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => -(c * (x - u))) (-c) s := by
      simpa only [neg_mul, mul_one] using!
        ((hasDerivAt_id' s).sub_const u).const_mul (-c)
    convert hlin.exp.div_const (-c) using 1 <;> field_simp <;> ring
  have hi : IntervalIntegrable (fun s => Real.exp (-(c * (s - u))))
      volume u v := (by fun_prop : Continuous
        (fun s : ℝ => Real.exp (-(c * (s - u))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, div_neg]
  have h := div_nonneg (Real.exp_pos (-(c * (v - u)))).le hc.le
  linarith

private lemma convolution_budget {c a t : ℝ} (hc : 0 < c) (hat : a ≤ t)
    {D : ℝ → ℝ} (hn : ∀ r, 0 ≤ D r)
    (hi : IntervalIntegrable D volume a t) :
    IntervalIntegrable (fun s => ∫ r in a..s,
      Real.exp (-(c * (s - r))) * D r) volume a t ∧
    (∫ s in a..t, ∫ r in a..s, Real.exp (-(c * (s - r))) * D r) ≤
      (1 / c) * ∫ r in a..t, D r := by
  let μ := volume.restrict (Ioc a t)
  haveI : IsFiniteMeasure μ := by
    unfold μ
    infer_instance
  have hD : Integrable D μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hi
  let K : ℝ × ℝ → ℝ := fun q =>
    if q.2 ≤ q.1 then Real.exp (-(c * (q.1 - q.2))) * D q.2 else 0
  have hbase : Integrable (fun q : ℝ × ℝ => D q.2) (μ.prod μ) := by
    simpa only [one_mul] using
      ((integrable_const (μ := μ) (1 : ℝ)).mul_prod hD)
  have hK : Integrable K (μ.prod μ) := by
    have he : Continuous (fun q : ℝ × ℝ =>
        Real.exp (-(c * (q.1 - q.2)))) := by fun_prop
    have hs : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hm : AEStronglyMeasurable K (μ.prod μ) := by
      exact (he.aestronglyMeasurable.mul hbase.aestronglyMeasurable).indicator hs
    apply hbase.mono' hm
    filter_upwards with q
    unfold K
    split_ifs with hq
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (hn _))]
      have hle : Real.exp (-(c * (q.1 - q.2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hc.le (sub_nonneg.mpr hq)))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (hn q.2)
    · simpa using hn q.2
  have hrow : ∀ s ∈ Ioc a t, (∫ r, K (s, r) ∂μ) =
      ∫ r in a..s, Real.exp (-(c * (s - r))) * D r := by
    intro s hs
    change (∫ r in Ioc a t, (Iic s).indicator
      (fun r => Real.exp (-(c * (s - r))) * D r) r) = _
    rw [setIntegral_indicator measurableSet_Iic,
      intervalIntegral.integral_of_le hs.1.le]
    have he : Ioc a t ∩ Iic s = Ioc a s := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [he]
  have hcol : ∀ r ∈ Ioc a t, (∫ s, K (s, r) ∂μ) ≤ (1 / c) * D r := by
    intro r hr
    change (∫ s in Ioc a t, (Ici r).indicator
      (fun s => Real.exp (-(c * (s - r))) * D r) s) ≤ _
    rw [setIntegral_indicator measurableSet_Ici]
    have he : Ioc a t ∩ Ici r = Icc r t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [he, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (exp_kernel_integral hc hr.2) (hn r)
  have hi₁ : Integrable (fun s => ∫ r, K (s, r) ∂μ) μ := by
    first
    | exact hK.integral_prod_left
    | exact hK.integral_prod_right
  have hi₂ : Integrable (fun r => ∫ s, K (s, r) ∂μ) μ := by
    first
    | exact hK.integral_prod_right
    | exact hK.integral_prod_left
  have hae : (fun s => ∫ r, K (s, r) ∂μ) =ᵐ[μ]
      (fun s => ∫ r in a..s, Real.exp (-(c * (s - r))) * D r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hrow s hs
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr
    (hi₁.congr hae), ?_⟩
  rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
  calc
    _ = ∫ s, ∫ r, K (s, r) ∂μ ∂μ := (integral_congr_ae hae).symm
    _ = ∫ r, ∫ s, K (s, r) ∂μ ∂μ := by
      exact integral_integral_swap (f := fun s r => K (s, r)) hK
    _ ≤ ∫ r, (1 / c) * D r ∂μ := by
      apply integral_mono_ae hi₂ (hD.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hcol r hr
    _ = _ := integral_const_mul _ _

private lemma mean_budget {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ M > (0 : ℝ), ∀ (a b : ℝ) (g : ℝ → ℝ → Vec3 → ℝ), a < b →
      (∀ t ∈ Ico a b, IntervalIntegrable (Del g) volume a t ∧
        (∫ r in a..t, Del g r) ≤ C) →
      Budget (mBar c a g) a b M := by
  have hC' : 0 < C := by linarith
  refine ⟨1 / c + (1 / c) * C, by positivity, ?_⟩
  intro a b g hab hD
  have he : Continuous (fun s : ℝ => Real.exp (-(c * (s - a)))) := by
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    unfold mBar
    refine add_nonneg (Real.exp_pos _).le ?_
    apply intervalIntegral.integral_nonneg ht.1
    intro r _
    exact mul_nonneg (Real.exp_pos _).le (del_nonneg g r)
  · intro t ht
    exact (he.intervalIntegrable a t).add
      (convolution_budget hc ht.1 (del_nonneg g) (hD t ht).1).1
  · intro t ht
    obtain ⟨hi, hle⟩ := convolution_budget hc ht.1 (del_nonneg g) (hD t ht).1
    unfold mBar
    rw [intervalIntegral.integral_add (he.intervalIntegrable a t) hi]
    exact add_le_add (exp_kernel_integral hc ht.1)
      (hle.trans (mul_le_mul_of_nonneg_left (hD t ht).2 (by positivity)))

private lemma Budget.between {m : ℝ → ℝ} {a b M : ℝ}
    (hm : Budget m a b M) {r s : ℝ} (hr : r ∈ Ico a b) (hs : s ∈ Ico a b) :
    IntervalIntegrable m volume r s ∧
      (∫ t in r..s, m t) = (∫ t in a..s, m t) - ∫ t in a..r, m t := by
  have hi := (hm.integrable r hr).symm.trans (hm.integrable s hs)
  refine ⟨hi, ?_⟩
  have he := intervalIntegral.integral_add_adjacent_intervals (hm.integrable r hr) hi
  linarith

private lemma Budget.mono {m : ℝ → ℝ} {a b M : ℝ}
    (hm : Budget m a b M) {r s : ℝ} (hr : r ∈ Ico a b)
    (hs : s ∈ Ico a b) (hrs : r ≤ s) :
    (∫ t in a..r, m t) ≤ ∫ t in a..s, m t := by
  have hn : 0 ≤ ∫ t in r..s, m t := by
    apply intervalIntegral.integral_nonneg hrs
    intro t ht
    exact hm.nonneg t ⟨hr.1.trans ht.1, ht.2.trans_lt hs.2⟩
  rw [(hm.between hr hs).2] at hn
  linarith

private lemma Budget.subwindow {m : ℝ → ℝ} {a b M : ℝ}
    (hm : Budget m a b M) {r s t u : ℝ}
    (hr : a ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (hu : u < b) :
    (∫ x in s..t, m x) ≤ ∫ x in r..u, m x := by
  have hr' : r ∈ Ico a b := ⟨hr, by linarith⟩
  have hs' : s ∈ Ico a b := ⟨by linarith, by linarith⟩
  have ht' : t ∈ Ico a b := ⟨by linarith, by linarith⟩
  have hu' : u ∈ Ico a b := ⟨by linarith, hu⟩
  rw [(hm.between hs' ht').2, (hm.between hr' hu').2]
  exact sub_le_sub (hm.mono ht' hu' htu) (hm.mono hr' hs' hrs)

private lemma two_averages {m R : ℝ → ℝ} {r d A B : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hB : 0 < B)
    (hmi : IntervalIntegrable m volume r (r + d))
    (hRi : IntervalIntegrable R volume r (r + d))
    (hm : ∀ s ∈ Icc r (r + d), 0 ≤ m s)
    (hR : ∀ s ∈ Icc r (r + d), 0 ≤ R s)
    (hm' : (∫ s in r..r + d, m s) ≤ d * A / 4)
    (hR' : (∫ s in r..r + d, R s) ≤ d * B / 2) :
    ∃ s ∈ Icc r (r + d), m s ≤ A ∧ R s ≤ B := by
  by_contra h
  have hpoint : ∀ s ∈ Icc r (r + d), A * B ≤ B * m s + A * R s := by
    intro s hs
    by_cases hms : m s ≤ A
    · have hrs : B < R s := lt_of_not_ge (fun hr => h ⟨s, hs, hms, hr⟩)
      have h₁ := mul_le_mul_of_nonneg_left hrs.le hA.le
      have h₂ := mul_nonneg hB.le (hm s hs)
      linarith
    · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_ge hms) hB.le
      have h₂ := mul_nonneg hA.le (hR s hs)
      linarith
  have hmi' := hmi.const_mul B
  have hRi' := hRi.const_mul A
  have hlower : (∫ _s in r..r + d, A * B) ≤
      ∫ s in r..r + d, (B * m s + A * R s) := by
    exact intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hmi'.add hRi') hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hmi' hRi',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    smul_eq_mul] at hlower
  have hm'' := mul_le_mul_of_nonneg_left hm' hB.le
  have hR'' := mul_le_mul_of_nonneg_left hR' hA.le
  have hpos : 0 < d * A * B := by positivity
  linarith

private lemma one_average {m : ℝ → ℝ} {r d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hi : IntervalIntegrable m volume r (r + d))
    (hn : ∀ s ∈ Icc r (r + d), 0 ≤ m s)
    (hm : (∫ s in r..r + d, m s) ≤ d * A / 4) :
    ∃ s ∈ Icc r (r + d), m s ≤ A := by
  obtain ⟨s, hs, hms, _⟩ := two_averages (R := fun _ => 0) hd hA
    (by norm_num : (0 : ℝ) < 1) hi intervalIntegrable_const hn
    (fun _ _ => le_rfl) hm (by simp; linarith)
  exact ⟨s, hs, hms⟩

private lemma sq_add_abs_integrable {f g : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hf : Integrable (fun x => f x ^ 2) volume)
    (hg : Integrable (fun x => g x ^ 2) volume) :
    Integrable (fun x => (f x + |g x|) ^ 2) volume := by
  have hfm : AEMeasurable f volume := by
    have he : (fun x => Real.sqrt (f x ^ 2)) = f := by
      funext x
      rw [Real.sqrt_sq (hn x)]
    rw [← he]
    exact hf.aestronglyMeasurable.aemeasurable.sqrt
  have hgm : AEMeasurable (fun x => |g x|) volume := by
    simpa only [Real.sqrt_sq_eq_abs] using
      hg.aestronglyMeasurable.aemeasurable.sqrt
  apply ((hf.add hg).const_mul 2).mono'
    ((hfm.add hgm).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f x + |g x|) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2)
  nlinarith only [sq_nonneg (f x - |g x|), sq_abs (g x)]

private lemma tame_sq_int {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    {s : ℝ} (hs : s ∈ I) (j : ℕ) :
    Integrable (fun y => (dy^[j] k) s y ^ 2) volume := by
  obtain ⟨B, hB⟩ := hk.2 0 j {s} (singleton_subset_iff.mpr hs) isCompact_singleton
  simpa only [Function.iterate_zero, id_eq] using
    (hB s (mem_singleton s)).1

private lemma absU_sq_int {V : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves V I) {s : ℝ} (hs : s ∈ I) (j : ℕ) :
    Integrable (fun y => F.absDU j s y ^ 2) volume := by
  have hp : Integrable (fun y => |(dy^[j] F.p') s y| ^ 2) volume := by
    simpa only [sq_abs] using tame_sq_int h.tame_p hs j
  have hu := sq_add_abs_integrable (fun _ => abs_nonneg _) hp
    (tame_sq_int h.tame_u hs j)
  have hw₁ := sq_add_abs_integrable (fun _ => by positivity) hu
    (tame_sq_int h.tame_w₁ hs j)
  have hw₂ := sq_add_abs_integrable (fun _ => by positivity) hw₁
    (tame_sq_int h.tame_w₂ hs j)
  exact sq_add_abs_integrable (fun _ => by positivity) hw₂
    (tame_sq_int h.tame_S hs j)

private noncomputable def waveA (V : FluidPar) : ℝ :=
  2 * Real.sqrt V.γ / (V.γ - 1)

private noncomputable def waveβ (V : FluidPar) : ℝ :=
  (V.γ - 1) / (2 * V.γ)

private noncomputable def waveK (V : FluidPar) : ℝ := 1 + 2 * waveA V

private lemma waveA_pos (V : FluidPar) : 0 < waveA V := by
  have hγ := V.one_lt_γ
  have hγ' : 0 < V.γ := by linarith
  have hd : 0 < V.γ - 1 := by linarith
  unfold waveA
  positivity

private lemma waveK_pos (V : FluidPar) : 0 < waveK V := by
  have h := waveA_pos V
  unfold waveK
  positivity

private lemma waveβ_bounds (V : FluidPar) :
    0 < waveβ V ∧ waveβ V ≤ 1 := by
  have hγ := V.one_lt_γ
  have hγ' : 0 < V.γ := by linarith
  have hd : 0 < V.γ - 1 := by linarith
  unfold waveβ
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma wave_linear (V : FluidPar) (p u w₁ w₂ S q : ℝ)
    (hq : |q| ≤ 2 * waveA V * |p|) :
    |u + q| ≤ waveK V * (|p| + |u| + |w₁| + |w₂| + |S|) ∧
    |u - q| ≤ waveK V * (|p| + |u| + |w₁| + |w₂| + |S|) := by
  have hA := waveA_pos V
  have h : |u| + |q| ≤
      waveK V * (|p| + |u| + |w₁| + |w₂| + |S|) := by
    unfold waveK
    have h₁ : 0 ≤ 2 * waveA V * (|u| + |w₁| + |w₂| + |S|) := by positivity
    have h₂ : 0 ≤ |p| + |w₁| + |w₂| + |S| := by positivity
    linarith
  refine ⟨(abs_add_le _ _).trans h, ?_⟩
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rwa [abs_neg])

private lemma wave_pointwise {V : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves V I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    |F.rp V s y| ≤ waveK V * F.absU s y ∧
    |F.rm V s y| ≤ waveK V * F.absU s y := by
  have hp := h.p_pos s hs y
  obtain ⟨hβ, hβ'⟩ := waveβ_bounds V
  have hpow : |F.p s y ^ waveβ V - 1| ≤ |F.p s y - 1| := by
    rcases le_total (F.p s y) 1 with hx | hx
    · have h₁ := Real.rpow_le_one hp.le hx hβ.le
      have h₂ : F.p s y ≤ F.p s y ^ waveβ V := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hp hx hβ'
      rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr hx)]
      linarith
    · have h₁ := Real.one_le_rpow hx hβ.le
      have h₂ : F.p s y ^ waveβ V ≤ F.p s y := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx hβ'
      rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr hx)]
      linarith
  have hA := waveA_pos V
  have hq : |waveA V * (F.p s y ^ waveβ V - 1)| ≤
      2 * waveA V * |F.p' s y| := by
    rw [abs_mul, abs_of_pos hA]
    have hm := mul_le_mul_of_nonneg_left hpow hA.le
    have hn := mul_nonneg hA.le (abs_nonneg (F.p s y - 1))
    unfold Flow.p'
    linarith
  exact wave_linear V (F.p' s y) (F.u s y) (F.w₁ s y) (F.w₂ s y)
    (F.S s y) _ hq

private lemma tame_section {I : Set ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame I k)
    (ho : IsOpen I) {s : ℝ} (hs : s ∈ I) : Differentiable ℝ (k s) := by
  intro y
  have hmem : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := (hk.1.differentiableOn (by simp)).differentiableAt
    ((ho.prod isOpen_univ).mem_nhds hmem)
  exact hd.comp y (show DifferentiableAt ℝ (fun x : ℝ => (s, x)) y by fun_prop)

private lemma wave_power_deriv_bound (V : FluidPar) {x : ℝ} (hx : 1 / 2 ≤ x) :
    |waveβ V * x ^ (waveβ V - 1)| ≤ 2 := by
  have hx' : 0 < x := by linarith
  obtain ⟨hβ, hβ'⟩ := waveβ_bounds V
  rw [abs_of_pos (by positivity : 0 < waveβ V * x ^ (waveβ V - 1)),
    Real.rpow_sub hx', Real.rpow_one, ← mul_div_assoc]
  apply (div_le_iff₀ hx').mpr
  rcases le_total x 1 with h | h
  · have hpow := Real.rpow_le_one hx'.le h hβ.le
    have hm := mul_le_mul hβ' hpow (Real.rpow_nonneg hx'.le _) (by norm_num)
    linarith
  · have hpow : x ^ waveβ V ≤ x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h hβ'
    have hm := mul_le_mul hβ' hpow (Real.rpow_nonneg hx'.le _) (by norm_num)
    linarith

private lemma wave_derivatives {V : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves V I) {s : ℝ} (hs : s ∈ I)
    (hsmall : ∀ y, F.absU s y ≤ 1 / 2) :
    Differentiable ℝ (F.rp V s) ∧ Differentiable ℝ (F.rm V s) ∧
    ∀ y, |deriv (F.rp V s) y| ≤ waveK V * F.absDU 1 s y ∧
      |deriv (F.rm V s) y| ≤ waveK V * F.absDU 1 s y := by
  have hp := tame_section h.tame_p h.isOpen hs
  have hu := tame_section h.tame_u h.isOpen hs
  have hd (y : ℝ) : ∃ q : ℝ,
      |q| ≤ 2 * waveA V * |dy F.p' s y| ∧
      HasDerivAt (F.rp V s) (dy F.u s y + q) y ∧
      HasDerivAt (F.rm V s) (dy F.u s y - q) y := by
    have hp₀ := h.p_pos s hs y
    have hhalf : 1 / 2 ≤ F.p s y := by
      have hle : |F.p' s y| ≤ 1 / 2 := by
        apply le_trans _ (hsmall y)
        unfold Flow.absU
        linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
          abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
      have ht := (abs_le.mp hle).1
      unfold Flow.p' at ht
      linarith
    have hp' : HasDerivAt (F.p s) (dy F.p' s y) y := by
      have hfun : (fun x => F.p' s x + 1) = F.p s := by
        funext x
        unfold Flow.p'
        ring
      rw [← hfun]
      exact (hp y).hasDerivAt.add_const 1
    have hpow : HasDerivAt (fun x => F.p s x ^ waveβ V)
        (waveβ V * F.p s y ^ (waveβ V - 1) * dy F.p' s y) y := by
      have hne : F.p s y ≠ 0 ∨ 1 ≤ waveβ V := Or.inl hp₀.ne'
      convert hp'.rpow_const hne using 1 <;> ring
    let q := waveA V * (waveβ V * F.p s y ^ (waveβ V - 1) * dy F.p' s y)
    have hq : |q| ≤ 2 * waveA V * |dy F.p' s y| := by
      have hA := waveA_pos V
      unfold q
      rw [abs_mul, abs_of_pos hA, abs_mul]
      calc
        _ ≤ waveA V * (2 * |dy F.p' s y|) := by
          gcongr
          exact wave_power_deriv_bound V hhalf
        _ = _ := by ring
    have hder := (hpow.sub_const 1).const_mul (waveA V)
    exact ⟨q, hq, (hu y).hasDerivAt.add hder, (hu y).hasDerivAt.sub hder⟩
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · obtain ⟨q, _, hq, _⟩ := hd y
    exact hq.differentiableAt
  · obtain ⟨q, _, _, hq⟩ := hd y
    exact hq.differentiableAt
  · intro y
    obtain ⟨q, hq, h₁, h₂⟩ := hd y
    rw [h₁.deriv, h₂.deriv]
    exact wave_linear V (dy F.p' s y) (dy F.u s y) (dy F.w₁ s y)
      (dy F.w₂ s y) (dy F.S s y) q hq

private lemma wave_continuous {V : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves V I) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (hm : ∀ s, τ s ∈ I) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ =>
      F.rp V (τ q.1) q.2 ^ j + F.rm V (τ q.1) q.2 ^ j) := by
  let φ := fun q : ℝ × ℝ => (τ q.1, q.2)
  have hφ : Continuous φ := (hτ.comp continuous_fst).prodMk continuous_snd
  have hφI : ∀ q, φ q ∈ I ×ˢ (univ : Set ℝ) :=
    fun q => ⟨hm q.1, mem_univ _⟩
  have hu : Continuous (fun q : ℝ × ℝ => F.u (τ q.1) q.2) :=
    h.tame_u.1.continuousOn.comp_continuous hφ hφI
  have hp' : Continuous (fun q : ℝ × ℝ => F.p' (τ q.1) q.2) :=
    h.tame_p.1.continuousOn.comp_continuous hφ hφI
  have hp : Continuous (fun q : ℝ × ℝ => F.p (τ q.1) q.2) := by
    have hp'' : Continuous (fun q : ℝ × ℝ => F.p' (τ q.1) q.2 + 1) :=
      hp'.add continuous_const
    simpa only [Flow.p', sub_add_cancel] using hp''
  have hpow : Continuous (fun q : ℝ × ℝ => F.p (τ q.1) q.2 ^ waveβ V) := by
    apply hp.rpow_const
    intro q
    exact Or.inl (h.p_pos _ (hm q.1) q.2).ne'
  have he := (continuous_const (y := waveA V)).mul
    (hpow.sub (continuous_const (y := (1 : ℝ))))
  exact ((hu.add he).pow j).add ((hu.sub he).pow j)

private lemma wave_moment {V : FluidPar} {C t₀ b n : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds V C t₀ b n N Δ F)
    {s : ℝ} (hs : s ∈ Ico t₀ b) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, |F.rp V s y| ^ j ≤ B ∧ |F.rm V s y| ^ j ≤ B) :
    Integrable (fun y => F.rp V s y ^ (j + 2) + F.rm V s y ^ (j + 2)) volume ∧
    (∫ y, F.rp V s y ^ (j + 2) + F.rm V s y ^ (j + 2)) ≤
      2 * B * waveK V ^ 2 * C := by
  have hs' : s ∈ Ioo (t₀ - 1) b := ⟨by linarith [hs.1], hs.2⟩
  have hU : Integrable (fun y => F.absU s y ^ 2) volume :=
    absU_sq_int h.solves hs' 0
  have hcont : Continuous (fun y => F.rp V s y ^ (j + 2) +
      F.rm V s y ^ (j + 2)) := by
    have hc := wave_continuous h.solves (τ := fun _ => s) continuous_const
      (fun _ => hs') (j + 2)
    exact hc.comp (show Continuous (fun y : ℝ => ((0 : ℝ), y)) by fun_prop)
  have hmajor (y : ℝ) :
      |F.rp V s y ^ (j + 2) + F.rm V s y ^ (j + 2)| ≤
        2 * B * waveK V ^ 2 * F.absU s y ^ 2 := by
    obtain ⟨hp, hm⟩ := wave_pointwise h.solves hs' y
    obtain ⟨hp', hm'⟩ := hbound y
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hp 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hm 2
    calc
      _ ≤ |F.rp V s y ^ (j + 2)| + |F.rm V s y ^ (j + 2)| := abs_add_le _ _
      _ = |F.rp V s y| ^ j * |F.rp V s y| ^ 2 +
          |F.rm V s y| ^ j * |F.rm V s y| ^ 2 := by
            rw [abs_pow, abs_pow, pow_add, pow_add]
      _ ≤ B * (waveK V * F.absU s y) ^ 2 +
          B * (waveK V * F.absU s y) ^ 2 :=
        add_le_add (mul_le_mul hp' h₁ (by positivity) hB)
          (mul_le_mul hm' h₂ (by positivity) hB)
      _ = _ := by ring
  have hdom := hU.const_mul (2 * B * waveK V ^ 2)
  have hi : Integrable (fun y => F.rp V s y ^ (j + 2) +
      F.rm V s y ^ (j + 2)) volume := by
    apply hdom.mono' hcont.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact hmajor y
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, 2 * B * waveK V ^ 2 * F.absU s y ^ 2 := by
      apply integral_mono hi hdom
      intro y
      exact (le_abs_self _).trans (hmajor y)
    _ = 2 * B * waveK V ^ 2 * sq F.absU s := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.U_sq s hs) (by positivity)

private lemma wave_fourth {V : FluidPar} {C t₀ b n : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds V C t₀ b n N Δ F)
    {s : ℝ} (hs : s ∈ Ico t₀ b) :
    Integrable (fun y => F.rp V s y ^ 4 + F.rm V s y ^ 4) volume ∧
    fourth V F s ≤ 2 * (waveK V * (C * N s)) ^ 2 * waveK V ^ 2 * C := by
  apply wave_moment h hs 2 (sq_nonneg _)
  intro y
  have hs' : s ∈ Ioo (t₀ - 1) b := ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨hp, hm⟩ := wave_pointwise h.solves hs' y
  have hle := mul_le_mul_of_nonneg_left (h.U_le s hs y).1 (waveK_pos V).le
  exact ⟨pow_le_pow_left₀ (abs_nonneg _) (hp.trans hle) 2,
    pow_le_pow_left₀ (abs_nonneg _) (hm.trans hle) 2⟩

private lemma fourth_interval {V : FluidPar} {C t₀ b n : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (hC : 1 ≤ C)
    (h : NearBounds V C t₀ b n N Δ F) {t : ℝ} (ht : t ∈ Ico t₀ b) :
    IntervalIntegrable (fourth V F) volume t₀ t := by
  let τ := fun s : ℝ => max t₀ (min t s)
  have hτ : Continuous τ := by unfold τ; fun_prop
  have hτm (s : ℝ) : τ s ∈ Ioo (t₀ - 1) b := by
    refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    exact max_lt h.lt ((min_le_left _ _).trans_lt ht.2)
  have heq (s : ℝ) (hs : s ∈ Icc t₀ t) : τ s = s := by
    unfold τ
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hc := wave_continuous h.solves hτ hτm 4
  have hm : Measurable (fun s => fourth V F (τ s)) := by
    unfold fourth
    first
    | exact hc.stronglyMeasurable.integral_prod_right'.measurable
    | exact hc.stronglyMeasurable.integral_prod_right.measurable
  have hC' : 0 < C := by linarith
  have hk := waveK_pos V
  have hbound : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      |fourth V F (τ s)| ≤
        2 * (waveK V * (C * N t)) ^ 2 * waveK V ^ 2 * C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [heq s hs, abs_of_nonneg (fourth_nonneg _ _ _)]
    have hs' : s ∈ Ico t₀ b := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hNs := h.N₀_pos.trans_le (h.N₀_le s hs')
    have hle := h.N_mono hs' ht hs.2
    apply (wave_fourth h hs').2.trans
    gcongr
  have hi := GoodTimesAux.int_of_bdd hm ht.1 hbound
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [heq s ⟨hs.1.le, hs.2⟩]

private lemma cube_interpolation {f G R : ℝ → ℝ} {K D : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hf : Differentiable ℝ f)
    (hd : ∀ x, |deriv f x| ≤ K * G x)
    (hG : Integrable (fun x => G x ^ 2) volume)
    (hGD : (∫ x, G x ^ 2) ≤ D)
    (hR : Integrable R volume) (hR₀ : ∀ x, 0 ≤ R x)
    (hfR : ∀ x, f x ^ 4 ≤ R x) (y : ℝ) :
    f y ^ 6 ≤ 36 * D * K ^ 2 * ∫ x, R x := by
  have hR' : 0 ≤ ∫ x, R x := integral_nonneg hR₀
  by_cases hy : f y = 0
  · rw [hy, zero_pow (by decide : (6 : ℕ) ≠ 0)]
    positivity
  have hyp := abs_pos.mpr hy
  let d := ((∫ x, R x) + 1) / (|f y| / 2) ^ 4
  have hd' : 0 < d := by unfold d; positivity
  have hsmall : ∃ z ∈ Icc y (y + d), |f z| ≤ |f y| / 2 := by
    by_contra! hbad
    have hyz : y ≤ y + d := by linarith
    have hi : IntervalIntegrable R volume y (y + d) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hyz).mpr hR.integrableOn
    have hlow : (∫ _x in y..y + d, (|f y| / 2) ^ 4) ≤
        ∫ x in y..y + d, R x := by
      apply intervalIntegral.integral_mono_on hyz intervalIntegrable_const hi
      intro x hx
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ |f y| / 2)
        (hbad x hx).le 4
      rw [show |f x| ^ 4 = f x ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]] at hp
      exact hp.trans (hfR x)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      intervalIntegral.integral_of_le hyz] at hlow
    have hu := setIntegral_le_integral (s := Ioc y (y + d)) hR
      (Eventually.of_forall hR₀)
    have he : d * (|f y| / 2) ^ 4 = (∫ x, R x) + 1 := by
      unfold d
      field_simp
    linarith
  obtain ⟨z, hz, hz'⟩ := hsmall
  let a := f y ^ 3
  let H := fun x => D * a * f x ^ 3
  let U := fun x => a ^ 2 / 4 * G x ^ 2 + 9 * D ^ 2 * K ^ 2 * R x
  have hUi : Integrable U volume :=
    (hG.const_mul (a ^ 2 / 4)).add (hR.const_mul (9 * D ^ 2 * K ^ 2))
  have hUn (x : ℝ) : 0 ≤ U x := by
    have := hR₀ x
    unfold U
    positivity
  have hH : Differentiable ℝ H := (hf.pow 3).const_mul (D * a)
  have hder (x : ℝ) : |deriv H x| ≤ U x := by
    have he : HasDerivAt H (D * a * (3 * f x ^ 2 * deriv f x)) x := by
      convert ((hf x).hasDerivAt.pow 3).const_mul (D * a) using 1 <;>
        norm_num <;> ring
    rw [he.deriv, abs_mul, abs_mul, abs_of_pos hD, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 3 * f x ^ 2)]
    calc
      _ ≤ D * |a| * (3 * f x ^ 2 * (K * G x)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hd x) (by positivity)) (by positivity)
      _ ≤ a ^ 2 / 4 * G x ^ 2 + 9 * D ^ 2 * K ^ 2 * f x ^ 4 := by
        have hs := sq_nonneg (|a| / 2 * G x - 3 * D * K * f x ^ 2)
        have heq : |a| ^ 2 * G x ^ 2 = a ^ 2 * G x ^ 2 := by rw [sq_abs]
        nlinarith only [hs, heq]
      _ ≤ U x := by
        unfold U
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hfR x) (by positivity))
  have hdi : Integrable (deriv H) volume := by
    apply hUi.mono' (measurable_deriv H).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hder x
  have hdiff : H y - H z ≤ ∫ x, U x := by
    have hi : IntervalIntegrable (deriv H) volume y z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).mpr hdi.integrableOn
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hH x).hasDerivAt) hi
    rw [← neg_sub, ← hft, intervalIntegral.integral_of_le hz.1, ← integral_neg]
    apply le_trans _ (setIntegral_le_integral (s := Ioc y z) hUi
      (Eventually.of_forall hUn))
    apply integral_mono hdi.neg.integrableOn hUi.integrableOn
    intro x
    exact (neg_le_abs _).trans (hder x)
  have hupper : (∫ x, U x) ≤
      a ^ 2 / 4 * D + 9 * D ^ 2 * K ^ 2 * (∫ x, R x) := by
    unfold U
    rw [integral_add (hG.const_mul _) (hR.const_mul _),
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hGD (by positivity)) le_rfl
  have haz : a * f z ^ 3 ≤ a ^ 2 / 2 := by
    calc
      _ ≤ |a * f z ^ 3| := le_abs_self _
      _ = |a| * |f z| ^ 3 := by simp only [abs_mul, abs_pow]
      _ ≤ |a| * (|f y| / 2) ^ 3 := by gcongr
      _ = |a| ^ 2 / 8 := by
        unfold a
        rw [abs_pow]
        ring
      _ ≤ a ^ 2 / 2 := by rw [sq_abs]; nlinarith [sq_nonneg a]
  have hlower : D * a ^ 2 / 2 ≤ H y - H z := by
    have hm := mul_le_mul_of_nonneg_left haz hD.le
    change D * a ^ 2 / 2 ≤ D * a * a - D * a * f z ^ 3
    linarith
  have hfinal := hlower.trans (hdiff.trans hupper)
  apply (mul_le_mul_iff_right₀ hD).mp
  unfold a at hfinal
  linarith only [hfinal]

private lemma wave_control (V : FluidPar) (hV : V.γ = 5 / 3)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ W > (0 : ℝ), ∀ (t₀ b n : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds V C t₀ b n N Δ F → N t₀ = n → C * n ≤ 1 / 2 →
        F.Y V t₀ ≤ W * n ^ 18 ∧
        F.Y V t₀ ≤ W * (n ^ 4 * fourth V F t₀) ^ 3 ∧
        ∀ t ∈ Ico t₀ b, IntervalIntegrable (fourth V F) volume t₀ t := by
  have hC' : 0 < C := by linarith
  have hK := waveK_pos V
  let A := (waveK V * C) ^ 18
  let B := (36 * C * waveK V ^ 2) ^ 3
  let W := 2 * (A + B) * waveK V ^ 2 * C
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨W, by unfold W; positivity, ?_⟩
  intro t₀ b n N Δ F h hN hsmall
  have ht : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have ht' : t₀ ∈ Ioo (t₀ - 1) b := ⟨by linarith, h.lt⟩
  have hn := h.N₀_pos
  have hU (y : ℝ) : F.absU t₀ y ≤ C * n := by
    simpa only [hN] using (h.U_le t₀ ht y).1
  have hfirst (y : ℝ) :
      |F.rp V t₀ y| ^ 18 ≤ A * n ^ 18 ∧
      |F.rm V t₀ y| ^ 18 ≤ A * n ^ 18 := by
    obtain ⟨hp, hm⟩ := wave_pointwise h.solves ht' y
    have hle := mul_le_mul_of_nonneg_left (hU y) hK.le
    have he : A * n ^ 18 = (waveK V * (C * n)) ^ 18 := by
      unfold A
      ring
    rw [he]
    exact ⟨pow_le_pow_left₀ (abs_nonneg _) (hp.trans hle) 18,
      pow_le_pow_left₀ (abs_nonneg _) (hm.trans hle) 18⟩
  have hY := (wave_moment h ht 18 (by positivity : 0 ≤ A * n ^ 18) hfirst).2
  refine ⟨?_, ?_, fun t ht => fourth_interval hC h ht⟩
  · apply hY.trans
    have hnn : 0 ≤ 2 * B * waveK V ^ 2 * C * n ^ 18 := by positivity
    unfold W
    linarith
  · obtain ⟨hp, hm, hd⟩ := wave_derivatives h.solves ht'
      (fun y => (hU y).trans hsmall)
    let R := fun y => F.rp V t₀ y ^ 4 + F.rm V t₀ y ^ 4
    have hRi : Integrable R volume := (wave_fourth h ht).1
    have hRn : ∀ y, 0 ≤ R y := fun y => by unfold R; positivity
    have hG := absU_sq_int h.solves ht' 1
    have hGD : (∫ y, F.absDU 1 t₀ y ^ 2) ≤ C * n ^ 4 := by
      have hnn : 0 ≤ sq (F.absDU 2) t₀ :=
        integral_nonneg (fun _ => sq_nonneg _)
      exact (le_add_of_nonneg_right hnn).trans h.start
    have hD : 0 < C * n ^ 4 := by positivity
    have hR := fourth_nonneg V F t₀
    have hmom (y : ℝ) :
        |F.rp V t₀ y| ^ 18 ≤ B * (n ^ 4 * fourth V F t₀) ^ 3 ∧
        |F.rm V t₀ y| ^ 18 ≤ B * (n ^ 4 * fourth V F t₀) ^ 3 := by
      have hp₆ := cube_interpolation hK hD hp (fun x => (hd x).1)
        hG hGD hRi hRn (fun x => le_add_of_nonneg_right (by positivity)) y
      have hm₆ := cube_interpolation hK hD hm (fun x => (hd x).2)
        hG hGD hRi hRn (fun x => le_add_of_nonneg_left (by positivity)) y
      have hpow (v : ℝ) (hv : v ^ 6 ≤
          36 * (C * n ^ 4) * waveK V ^ 2 * (∫ x, R x)) :
          |v| ^ 18 ≤ B * (n ^ 4 * fourth V F t₀) ^ 3 := by
        calc
          _ = (v ^ 6) ^ 3 := by
            rw [show (18 : ℕ) = 2 * 9 by decide, pow_mul, sq_abs]
            ring
          _ ≤ (36 * (C * n ^ 4) * waveK V ^ 2 * (∫ x, R x)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hv 3
          _ = _ := by
            change (36 * (C * n ^ 4) * waveK V ^ 2 * fourth V F t₀) ^ 3 = _
            unfold B
            ring
      exact ⟨hpow _ hp₆, hpow _ hm₆⟩
    have hY' := (wave_moment h ht 18
      (by positivity : 0 ≤ B * (n ^ 4 * fourth V F t₀) ^ 3) hmom).2
    apply hY'.trans
    have hnn : 0 ≤ 2 * A * waveK V ^ 2 * C *
        (n ^ 4 * fourth V F t₀) ^ 3 := by positivity
    unfold W
    linarith

private def GoodStart (p : ℝ) (f : ℝ → Phase → ℝ) (V : FluidPar)
    (C L b : ℝ) (F : Flow) (t₀ n : ℝ) : Prop :=
  ∃ N Δ : ℝ → ℝ, NearBounds V C t₀ b n N Δ F ∧
    (∀ t ∈ Ico t₀ b, IntervalIntegrable (fourth V F) volume t₀ t) ∧
    ∀ t ∈ Ico t₀ b, distanceM p f t ≤ ENNReal.ofReal (N t) ∧
      N t ^ 19 ≤ L * n ^ 18 ∧
      N t ^ 19 ≤ L * (n ^ 19 + (n ^ 4 * fourth V F t₀) ^ 3)

private lemma stage_start (V : FluidPar) (hV : V.γ = 5 / 3)
    {C K e : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (he : 0 < e) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ L > (0 : ℝ),
      ∀ (p : ℝ) (f : ℝ → Phase → ℝ) (t₀ b n : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      0 ≤ t₀ → 0 < n → n ≤ u →
      (∀ a ≥ (0 : ℝ), ∀ v : ℝ, 0 ≤ v → v ≤ e →
        distanceM p f a ≤ ENNReal.ofReal v →
        ∀ t ∈ Icc a (a + 1), distanceM p f t ≤ ENNReal.ofReal (K * v)) →
      N t₀ = n → NearBounds V C t₀ b n N Δ F →
      (∀ t ∈ Ico t₀ b, distanceM p f t ≤ ENNReal.ofReal (N t)) →
      (∀ t ∈ Ico t₀ b, ∀ B ≥ n,
        (∀ r ∈ Icc t₀ t, distanceM p f r ≤ ENNReal.ofReal B) → N t ≤ B) →
      GoodStart p f V C L b F t₀ n := by
  obtain ⟨κ, hκ, hstages⟩ := all_stages V hC
  obtain ⟨ε, hε, hεe, hKε⟩ := smaller_radius hK he hκ.1
  obtain ⟨δ, hδ, A, hA, hstage⟩ := hstages ε hε
  obtain ⟨W, hW, hwave⟩ := wave_control V hV hC
  have hC' : 0 < C := by linarith
  let u := min (1 / 2 : ℝ) (min (1 / (2 * C)) (δ / (1 + W)))
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : u ≤ 1 / 2 := min_le_left _ _
  have hu₂ : u ≤ 1 / (2 * C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hu₃ : u ≤ δ / (1 + W) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u, ⟨hu, by linarith⟩, A * (1 + W), by positivity, ?_⟩
  intro p f t₀ b n N Δ F ht₀ hn hnu hunit hstart hnear hbound hleast
  have hn₁ : n ≤ 1 := by linarith
  have hCn : C * n ≤ 1 / 2 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (hnu.trans hu₂)
    linarith
  obtain ⟨hY, hY', hfour⟩ := hwave t₀ b n N Δ F hnear hstart hCn
  have hn₁₈ : n ^ 18 ≤ n := by
    simpa using (pow_le_pow_of_le_one hn.le hn₁ (by decide : 1 ≤ 18))
  have hn₁₉ : n ^ 19 ≤ n ^ 18 :=
    pow_le_pow_of_le_one hn.le hn₁ (by decide)
  have hsmall : n ^ 19 + F.Y V t₀ ≤ δ := by
    have hd := (le_div_iff₀ (by positivity : 0 < 1 + W)).mp (hnu.trans hu₃)
    have hw := mul_le_mul_of_nonneg_left hn₁₈ hW.le
    linarith
  have hjump := no_jump_of_unit ht₀ hε hεe hKε hunit hstart hbound hleast
  have hinit : N t₀ ≤ C * n := by
    rw [hstart]
    nlinarith
  obtain ⟨hN, _⟩ := hstage t₀ b n N Δ F hnear hinit hjump hsmall
  refine ⟨N, Δ, hnear, hfour, ?_⟩
  intro t ht
  refine ⟨hbound t ht, ?_, ?_⟩
  · calc
      _ ≤ A * (n ^ 19 + F.Y V t₀) := hN t ht
      _ ≤ A * (n ^ 18 + W * n ^ 18) :=
        mul_le_mul_of_nonneg_left (add_le_add hn₁₉ hY) hA.le
      _ = _ := by ring
  · have hR := fourth_nonneg V F t₀
    have hx : 0 ≤ (n ^ 4 * fourth V F t₀) ^ 3 := by positivity
    calc
      _ ≤ A * (n ^ 19 + F.Y V t₀) := hN t ht
      _ ≤ A * (n ^ 19 + W * (n ^ 4 * fourth V F t₀) ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hY') hA.le
      _ ≤ A * (1 + W) * (n ^ 19 + (n ^ 4 * fourth V F t₀) ^ 3) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hA.le
        have hw : 0 ≤ W * n ^ 19 := by positivity
        linarith

private def StartsOn (p : ℝ) (f : ℝ → Phase → ℝ) (V : FluidPar)
    (C L u c M a b : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, Budget m a b M ∧ ∃ F : Flow,
    ∀ t₀ ∈ Ico (a + 2) b, ∀ n : ℝ, 0 < n → n ≤ u → m t₀ ≤ c * n ^ 4 →
      GoodStart p f V C L b F t₀ n

private lemma starts_on_near_intervals (H : CitedInputs) {p P h : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ V : FluidPar, ∃ C ≥ (1 : ℝ), ∃ L > (0 : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1,
    ∃ c > (0 : ℝ), ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), RateData p P h f f₀ →
      ∀ a b : ℝ, 0 ≤ a → a + 2 < b →
      (∀ t ∈ Ico a b, distanceM p f t ≤ ENNReal.ofReal η) →
        StartsOn p f V C L u c M a b := by
  obtain ⟨K, hK, e, he, hunit⟩ := stays_near H hp
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨γ, hγ, C₀, hC₀, η₀, hη₀, hsplit⟩ := split_exists H hp hP hh
  obtain ⟨ce, hce, henergy⟩ := energy_bounds H hp hP hh hγ hC₀
  obtain ⟨cs, hcs, hsup⟩ := sup_bounds H hp hP hh hγ hC₀
  obtain ⟨V, hVg⟩ := exists_gasPar H
  have hV : V.γ = 5 / 3 := hVg.γ_eq
  obtain ⟨cf, hcf, hfluid⟩ := fluid_bounds H hp hP hh hγ hC₀ hVg
  let c₂ := min ce (min cs cf)
  have hc₂ : 0 < c₂ := lt_min hce.1 (lt_min hcs.1 hcf.1)
  have hc₂e : c₂ ≤ ce := min_le_left _ _
  have hc₂s : c₂ ≤ cs := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂f : c₂ ≤ cf := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ce, hCe, ηe, hηe, henergy'⟩ := henergy c₂ ⟨hc₂, hc₂e⟩
  obtain ⟨Cs, hCs, ηs, hηs, hsup'⟩ := hsup c₂ ⟨hc₂, hc₂s⟩
  obtain ⟨C, hC, c, hc, ηf, hηf, hfluid'⟩ := hfluid c₂ ⟨hc₂, hc₂f⟩
  obtain ⟨M, hM, hbudget⟩ := mean_budget hc₂ hCe
  obtain ⟨u, hu, L, hL, hstage⟩ := stage_start V hV hC hK he.1
  let η := min η₀ (min ηe (min ηs ηf))
  have hη : 0 < η := lt_min hη₀.1 (lt_min hηe.1 (lt_min hηs.1 hηf.1))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hη₂ : η ≤ ηe := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ ηs :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : η ≤ ηf :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨V, C, hC, L, hL, u, hu, c, hc, M, hM, η, hη, ?_⟩
  intro f f₀ hf a b ha hab hnear
  have hab' : a < b := by linarith
  obtain ⟨d₁, g, s, hsp⟩ := hsplit η ⟨hη, hη₁⟩ a b f f₀ ha hab'
    hf.sol hf.norm hf.ent hnear
  have hen := henergy' η ⟨hη, hη₂⟩ a b f f₀ d₁ g s ha hab'
    hf.sol hf.norm hf.ent hnear hsp
  have hsupg := hsup' η ⟨hη, hη₃⟩ a b f f₀ d₁ g s ha hab'
    hf.sol hf.norm hf.ent hnear hsp
  have hfl := hfluid' η ⟨hη, hη₄⟩ a b f f₀ d₁ g s ha hab
    hf.sol hf.norm hf.ent hnear hsp
  refine ⟨mBar c₂ a g, hbudget a b g hab' hen.1, gasFlow V (a + 1) f, ?_⟩
  intro t₀ ht₀ n hn hnu hm
  obtain ⟨N, hN, hnearN, hb, hleast⟩ :=
    hfl t₀ ht₀ n ⟨hn, hnu.trans_lt hu.2⟩ hm
  have ht₀' : 0 ≤ t₀ := by linarith [ht₀.1]
  exact hstage p f t₀ b n N (Del g) (gasFlow V (a + 1) f)
    ht₀' hn hnu (hunit f f₀ hf.sol) hN hnearN hb hleast

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) :
    (x ^ y) ^ n = x ^ (y * (n : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ y) n, ← Real.rpow_mul hx]

private lemma from_power19 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 19 ≤ y ^ 19) : x ≤ y := by
  by_contra! hxy
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hxy hy (by decide))

private lemma steep_scale {d x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hscale : 1 ≤ d * x ^ 23) :
    d ^ (-(1 / 3) : ℝ) ≤ x ^ 5 := by
  have hd' : 0 < d := by linarith
  have h₁ : 1 ≤ d * x ^ 15 :=
    hscale.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hx₁ (by decide : 15 ≤ 23)) hd'.le)
  have h₂ : d⁻¹ ≤ x ^ 15 := by
    rw [inv_le_iff_one_le_mul₀ hd', mul_comm]
    exact h₁
  have h₃ : (d ^ (-(1 / 3) : ℝ)) ^ 3 ≤ (x ^ 5) ^ 3 := by
    rw [rpow_pow_nat hd'.le, ← pow_mul]
    norm_num
    simpa [Real.rpow_neg_one] using h₂
  by_contra! hbad
  exact (not_lt_of_ge h₃) (pow_lt_pow_left₀ hbad (by positivity) (by decide))

private lemma steep_average {d x S : ℝ} (hd : 1 ≤ d) (hx : 0 < x)
    (hS : 0 < S) (hscale : 1 ≤ d * x ^ 23) :
    S * (d * x ^ 5) ^ (1 / 2 : ℝ) ≤ d * (2 * S * x ^ 14) / 2 := by
  have hd' : 0 < d := by linarith
  have hsq : d * x ^ 5 ≤ (d * x ^ 14) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hscale
      (by positivity : 0 ≤ d * x ^ 5)
    calc
      _ = d * x ^ 5 * 1 := by ring
      _ ≤ d * x ^ 5 * (d * x ^ 23) := h
      _ = _ := by ring
  have hroot : (d * x ^ 5) ^ (1 / 2 : ℝ) ≤ d * x ^ 14 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hsq⟩
  calc
    _ ≤ S * (d * x ^ 14) := mul_le_mul_of_nonneg_left hroot hS.le
    _ = _ := by ring

private lemma first_stage_size {L x z : ℝ} (hL : 0 < L)
    (hx : 0 < x) (hx₁ : x ≤ 1) (hLx : L * x ≤ 1)
    (hz : 0 ≤ z) (h : z ^ 19 ≤ L * (x ^ 6) ^ 18) :
    z ≤ x ^ 5 := by
  apply from_power19 hz (by positivity)
  calc
    _ ≤ L * (x ^ 6) ^ 18 := h
    _ = L * x * x ^ 107 := by ring
    _ ≤ 1 * x ^ 107 := mul_le_mul_of_nonneg_right hLx (by positivity)
    _ ≤ (x ^ 5) ^ 19 := by
      rw [one_mul, ← pow_mul]
      exact pow_le_pow_of_le_one hx.le hx₁ (by decide)

private lemma last_stage_size {L S x z R : ℝ} (hL : 0 < L) (hS : 0 < S)
    (hx : 0 < x) (hz : 0 ≤ z) (hR₀ : 0 ≤ R) (hR : R ≤ 2 * S * x ^ 14)
    (h : z ^ 19 ≤ L * ((x ^ 6) ^ 19 + ((x ^ 6) ^ 4 * R) ^ 3)) :
    z ≤ (1 + L * (1 + (2 * S) ^ 3)) * x ^ 6 := by
  let D := 1 + L * (1 + (2 * S) ^ 3)
  have hD : 1 ≤ D := by
    unfold D
    have : 0 ≤ L * (1 + (2 * S) ^ 3) := by positivity
    linarith
  have hD' : L * (1 + (2 * S) ^ 3) ≤ D ^ 19 := by
    have hd : D ≤ D ^ 19 := by
      simpa using (pow_le_pow_right₀ hD (by decide : 1 ≤ 19))
    unfold D at hd ⊢
    linarith
  change z ≤ D * x ^ 6
  apply from_power19 hz (mul_nonneg (by linarith) (by positivity))
  calc
    _ ≤ L * ((x ^ 6) ^ 19 + ((x ^ 6) ^ 4 * R) ^ 3) := h
    _ ≤ L * ((x ^ 6) ^ 19 + ((x ^ 6) ^ 4 * (2 * S * x ^ 14)) ^ 3) := by
      gcongr
    _ = L * (1 + (2 * S) ^ 3) * (x ^ 6) ^ 19 := by ring
    _ ≤ D ^ 19 * (x ^ 6) ^ 19 :=
      mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = _ := by rw [mul_pow]

private def WindowEstimate (p : ℝ) (f : ℝ → Phase → ℝ)
    (M c u D a b : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, Budget m a b M ∧
    ∀ r d x : ℝ, a + 2 ≤ r → 1 ≤ d → r + 2 * d < b →
      0 < x → x ≤ u → 1 ≤ d * x ^ 23 →
      (∫ s in r..r + 2 * d, m s) ≤ d * (c * (x ^ 6) ^ 4) / 4 →
        ∀ t ∈ Ico (r + 2 * d) b, distanceM p f t ≤ ENNReal.ofReal (D * x ^ 6)

private lemma window_from_starts (V : FluidPar) {C L u c M : ℝ}
    (hC : 1 ≤ C) (hL : 0 < L) (hu : u ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    ∃ v ∈ Ioo (0 : ℝ) 1, ∃ D ≥ (1 : ℝ),
      ∀ (p : ℝ) (f : ℝ → Phase → ℝ) (a b : ℝ),
        StartsOn p f V C L u c M a b → WindowEstimate p f M c v D a b := by
  obtain ⟨S, hS, κ, hκ, hsteep⟩ := sound_becomes_steep V hC
  let v := min u (min κ (1 / L))
  have hv : 0 < v := lt_min hu.1 (lt_min hκ.1 (by positivity))
  have hvu : v ≤ u := min_le_left _ _
  have hvκ : v ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hvL : v ≤ 1 / L := (min_le_right _ _).trans (min_le_right _ _)
  let D := 1 + L * (1 + (2 * S) ^ 3)
  have hD : 1 ≤ D := by
    unfold D
    have : 0 ≤ L * (1 + (2 * S) ^ 3) := by positivity
    linarith
  refine ⟨v, ⟨hv, hvu.trans_lt hu.2⟩, D, hD, ?_⟩
  intro p f a b hs
  obtain ⟨m, hm, F, hgood⟩ := hs
  refine ⟨m, hm, ?_⟩
  intro r d x hr hd hb hx hxv hscale hmwin
  have hd' : 0 < d := by linarith
  have hx₁ : x ≤ 1 := (hxv.trans hvu).trans hu.2.le
  have hLx : L * x ≤ 1 := by
    have h := (le_div_iff₀ hL).mp (hxv.trans hvL)
    linarith
  have hn : 0 < x ^ 6 := by positivity
  have hnu : x ^ 6 ≤ u := by
    have h : x ^ 6 ≤ x := by
      simpa using (pow_le_pow_of_le_one hx.le hx₁ (by decide : 1 ≤ 6))
    exact h.trans (hxv.trans hvu)
  have hA : 0 < c * (x ^ 6) ^ 4 := by positivity
  have hr' : r ∈ Ico a b := ⟨by linarith, by linarith⟩
  have hrd : r + d ∈ Ico a b := ⟨by linarith, by linarith⟩
  have hmfirst : (∫ s in r..r + d, m s) ≤ d * (c * (x ^ 6) ^ 4) / 4 :=
    (hm.subwindow hr'.1 le_rfl (by linarith) (by linarith) hb).trans hmwin
  obtain ⟨t₀, ht₀, hmt₀⟩ := one_average hd' hA (hm.between hr' hrd).1
    (fun s hs => hm.nonneg s ⟨by linarith [hs.1], by linarith [hs.2]⟩) hmfirst
  have ht₀r := ht₀.1
  have ht₀d := ht₀.2
  have ht₀' : t₀ ∈ Ico (a + 2) b := ⟨by linarith, by linarith⟩
  have htend : t₀ + d ∈ Ico t₀ b := ⟨by linarith, by linarith⟩
  obtain ⟨N, Δ, hnear, hiR, hN⟩ := hgood t₀ ht₀' (x ^ 6) hn hnu hmt₀
  have hN₀ : 0 ≤ N (t₀ + d) := hn.le.trans (hnear.N₀_le _ htend)
  have hNend := first_stage_size hL hx hx₁ hLx hN₀ (hN _ htend).2.1
  have hxκ : x ^ 5 ≤ κ := by
    have h : x ^ 5 ≤ x := by
      simpa using (pow_le_pow_of_le_one hx.le hx₁ (by decide : 1 ≤ 5))
    exact h.trans (hxv.trans hvκ)
  have hsteep' := hsteep t₀ b (x ^ 6) N Δ F hnear d hd htend.2 (x ^ 5)
    (steep_scale hd hx hx₁ hscale) hxκ hNend
  have hRint : (∫ s in t₀..t₀ + d, fourth V F s) ≤ d * (2 * S * x ^ 14) / 2 :=
    hsteep'.trans (steep_average hd hx hS hscale)
  have ht₀a : t₀ ∈ Ico a b := ⟨by linarith, by linarith⟩
  have htenda : t₀ + d ∈ Ico a b := ⟨by linarith, by linarith⟩
  have hmsecond : (∫ s in t₀..t₀ + d, m s) ≤ d * (c * (x ^ 6) ^ 4) / 4 :=
    (hm.subwindow hr'.1 ht₀r (by linarith) (by linarith) hb).trans hmwin
  obtain ⟨s, hs, hms, hRs⟩ := two_averages hd' hA
    (by positivity : 0 < 2 * S * x ^ 14)
    (hm.between ht₀a htenda).1 (hiR _ htend)
    (fun q hq => hm.nonneg q ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    (fun q _ => fourth_nonneg V F q) hmsecond hRint
  have hs₁ := hs.1
  have hs₂ := hs.2
  have hs' : s ∈ Ico (a + 2) b := ⟨by linarith, by linarith⟩
  obtain ⟨N', Δ', hnear', _, hN'⟩ := hgood s hs' (x ^ 6) hn hnu hms
  intro t ht
  have ht' : t ∈ Ico s b := ⟨by linarith [ht.1], ht.2⟩
  have hN'₀ := hn.le.trans (hnear'.N₀_le t ht')
  have hz := last_stage_size hL hS hx hN'₀ (fourth_nonneg V F s) hRs
    (hN' t ht').2.2
  exact (hN' t ht').1.trans (ENNReal.ofReal_le_ofReal hz)

private lemma window_constants (H : CitedInputs) {p P h : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1,
    ∃ D ≥ (1 : ℝ), ∃ η > (0 : ℝ),
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), RateData p P h f f₀ →
      ∀ a b : ℝ, 0 ≤ a → a + 2 < b →
      (∀ t ∈ Ico a b, distanceM p f t ≤ ENNReal.ofReal η) →
        WindowEstimate p f M c u D a b := by
  obtain ⟨V, C, hC, L, hL, u, hu, c, hc, M, hM, η, hη, hs⟩ :=
    starts_on_near_intervals H hp hP hh
  obtain ⟨v, hv, D, hD, hw⟩ := window_from_starts (M := M) V hC hL hu hc
  refine ⟨M, hM, c, hc, v, hv, D, hD, η, hη, ?_⟩
  intro f f₀ hf a b ha hab hnear
  exact hw p f a b (hs f f₀ hf a b ha hab hnear)

private lemma fixed_scale {M c u D ε : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hD : 1 ≤ D) (hε : 0 < ε) :
    ∃ x ∈ Ioc (0 : ℝ) u, ∃ d ≥ (1 : ℝ),
      1 ≤ d * x ^ 23 ∧ M ≤ d * (c * (x ^ 6) ^ 4) / 4 ∧ D * x ^ 6 ≤ ε := by
  have hD' : 0 < D := by linarith
  let x := min u (ε / D)
  have hx : 0 < x := lt_min hu.1 (by positivity)
  have hxu : x ≤ u := min_le_left _ _
  have hx₁ : x ≤ 1 := hxu.trans hu.2.le
  have hxε : x ≤ ε / D := min_le_right _ _
  let d := max 1 (max (1 / x ^ 23) (4 * M / (c * (x ^ 6) ^ 4)))
  have hd : 1 ≤ d := le_max_left _ _
  have hd₁ : 1 / x ^ 23 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hd₂ : 4 * M / (c * (x ^ 6) ^ 4) ≤ d :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨x, ⟨hx, hxu⟩, d, hd, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < x ^ 23)).mp hd₁
  · have h := (div_le_iff₀ (by positivity : 0 < c * (x ^ 6) ^ 4)).mp hd₂
    linarith
  · have hx' : x ^ 6 ≤ x := by
      simpa using (pow_le_pow_of_le_one hx.le hx₁ (by decide : 1 ≤ 6))
    have h := (le_div_iff₀ hD').mp hxε
    exact (mul_le_mul_of_nonneg_left hx' hD'.le).trans (by linarith)

private lemma continue_near {p M c u D η ε K a d x : ℝ} {f : ℝ → Phase → ℝ}
    (ha : 0 ≤ a) (hd : 1 ≤ d) (hx : x ∈ Ioc (0 : ℝ) u)
    (hscale : 1 ≤ d * x ^ 23) (hmass : M ≤ d * (c * (x ^ 6) ^ 4) / 4)
    (hsmall : D * x ^ 6 ≤ ε) (hε : ε ≤ η) (hK : K * ε ≤ η)
    (hunit : ∀ s ≥ (0 : ℝ), distanceM p f s ≤ ENNReal.ofReal ε →
      ∀ t ∈ Icc s (s + 1), distanceM p f t ≤ ENNReal.ofReal (K * ε))
    (hwindow : ∀ b : ℝ, a + 2 < b →
      (∀ t ∈ Ico a b, distanceM p f t ≤ ENNReal.ofReal η) →
        WindowEstimate p f M c u D a b)
    (hclose : ∀ t ∈ Icc a (a + (2 + 2 * d)), distanceM p f t ≤ ENNReal.ofReal ε) :
    ∀ t ≥ a, distanceM p f t ≤ ENNReal.ofReal η := by
  let T := a + (2 + 2 * d)
  have hTa : a ≤ T := by unfold T; linarith
  have hT : a + 2 < T := by unfold T; linarith
  have hind : ∀ n : ℕ, ∀ t ∈ Icc a (T + n),
      distanceM p f t ≤ ENNReal.ofReal ε := by
    intro n
    induction n with
    | zero =>
        simpa [T] using hclose
    | succ n ih =>
        have hn : 0 ≤ (n : ℝ) := by positivity
        have hend := ih (T + n) ⟨by linarith, le_rfl⟩
        have hstay := hunit (T + n) (by linarith) hend
        let b := T + n + 1
        have hnb : T < b := by unfold b; linarith
        have hnear : ∀ t ∈ Ico a b, distanceM p f t ≤ ENNReal.ofReal η := by
          intro t ht
          by_cases ht' : t ≤ T + n
          · exact (ih t ⟨ht.1, ht'⟩).trans (ENNReal.ofReal_le_ofReal hε)
          · exact (hstay t ⟨le_of_not_ge ht', ht.2.le⟩).trans
              (ENNReal.ofReal_le_ofReal hK)
        obtain ⟨m, hm, hw⟩ := hwindow b (hT.trans hnb) hnear
        have hr : a + 2 ∈ Ico a b := ⟨by linarith, hT.trans hnb⟩
        have htend : a + 2 + 2 * d = T := by unfold T; ring
        have hbase : a ∈ Ico a b := ⟨le_rfl, by linarith⟩
        have hmass' : (∫ s in (a + 2)..(a + 2 + 2 * d), m s) ≤
            d * (c * (x ^ 6) ^ 4) / 4 := by
          have ht' : a + 2 + 2 * d ∈ Ico a b := ⟨by linarith, by linarith⟩
          have hnn := hm.mono hbase hr hr.1
          rw [intervalIntegral.integral_same] at hnn
          rw [(hm.between hr ht').2]
          linarith [hm.bound _ ht']
        have htail := hw (a + 2) d x le_rfl hd (by linarith)
          hx.1 hx.2 hscale hmass'
        intro t ht
        have ht' : t ≤ b := by
          have h := ht.2
          push_cast at h
          unfold b
          linarith
        by_cases hbefore : t ≤ T
        · exact hclose t ⟨ht.1, hbefore⟩
        by_cases htb : t < b
        · exact (htail t ⟨by linarith, htb⟩).trans (ENNReal.ofReal_le_ofReal hsmall)
        · have heq : t = b := le_antisymm ht' (le_of_not_gt htb)
          have hnear' : ∀ q ∈ Ico a (b + 1 / 2),
              distanceM p f q ≤ ENNReal.ofReal η := by
            intro q hq
            by_cases hqb : q < b
            · exact hnear q ⟨hq.1, hqb⟩
            · let r := b - 1 / 2
              have hrT : T ≤ r := by unfold r b; linarith
              have hrb : r < b := by unfold r; linarith
              have hrd := (htail r ⟨by linarith, hrb⟩).trans
                (ENNReal.ofReal_le_ofReal hsmall)
              have hu := hunit r (by linarith) hrd
              have hqr : q ∈ Icc r (r + 1) := by
                unfold r
                constructor <;> linarith [hq.2]
              exact (hu q hqr).trans (ENNReal.ofReal_le_ofReal hK)
          obtain ⟨m', hm', hw'⟩ := hwindow (b + 1 / 2) (by linarith) hnear'
          have hr' : a + 2 ∈ Ico a (b + 1 / 2) := ⟨by linarith, by linarith⟩
          have ht'' : a + 2 + 2 * d ∈ Ico a (b + 1 / 2) :=
            ⟨by linarith, by linarith⟩
          have hnn := hm'.mono (r := a) ⟨le_rfl, by linarith⟩ hr' hr'.1
          rw [intervalIntegral.integral_same] at hnn
          have hmass'' : (∫ s in (a + 2)..(a + 2 + 2 * d), m' s) ≤
              d * (c * (x ^ 6) ^ 4) / 4 := by
            rw [(hm'.between hr' ht'').2]
            linarith [hm'.bound _ ht'']
          exact (hw' (a + 2) d x le_rfl hd (by linarith) hx.1 hx.2
            hscale hmass'' t ⟨by linarith, by linarith⟩).trans
              (ENNReal.ofReal_le_ofReal hsmall)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t - T)
  exact (hind n t ⟨ht, by linarith⟩).trans (ENNReal.ofReal_le_ofReal hε)

private lemma eventually_near (H : CitedInputs) {p P h M c u D η : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h)
    (hM : 0 < M) (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hD : 1 ≤ D) (hη : 0 < η)
    (hw : ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), RateData p P h f f₀ →
      ∀ a b : ℝ, 0 ≤ a → a + 2 < b →
      (∀ t ∈ Ico a b, distanceM p f t ≤ ENNReal.ofReal η) →
        WindowEstimate p f M c u D a b) :
    ∃ T ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      RateData p P h f f₀ → ∀ t ≥ T, distanceM p f t ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, e, he, hunit⟩ := stays_near H hp
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨ε, hε, hεe, hKε⟩ := smaller_radius hK he.1 hη
  obtain ⟨x, hx, d, hd, hscale, hmass, hsmall⟩ :=
    fixed_scale hM hc hu hD hε.1
  obtain ⟨T, hT, hclose⟩ := long_close H hp hP hh hε.1
    (by linarith : 0 < 2 + 2 * d)
  refine ⟨T, hT, ?_⟩
  intro f f₀ hf t ht
  obtain ⟨a, ha, haT, hstart⟩ := hclose f f₀ hf
  have hu' : ∀ s ≥ (0 : ℝ), distanceM p f s ≤ ENNReal.ofReal ε →
      ∀ q ∈ Icc s (s + 1), distanceM p f q ≤ ENNReal.ofReal (K * ε) :=
    fun s hs => hunit f f₀ hf.sol s hs ε hε.1.le hεe
  exact continue_near ha hd hx hscale hmass hsmall hε.2.le hKε hu'
    (fun b hab => hw f f₀ hf a b ha hab) hstart t (by linarith)

private lemma phase_triangle {p A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g k : Phase → ℝ} (hg : phaseNorm p g ≤ ENNReal.ofReal A)
    (hk : phaseNorm p k ≤ ENNReal.ofReal B) :
    phaseNorm p (fun z => g z - k z) ≤ ENNReal.ofReal (A + B) := by
  have hg' : ∀ᵐ z : Phase ∂volume,
      ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
    unfold phaseNorm
    exact ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))
  have hk' : ∀ᵐ z : Phase ∂volume,
      ENNReal.ofReal (ang z.2 ^ p * |k z|) ≤ phaseNorm p k := by
    unfold phaseNorm
    exact ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |k z|))
  unfold phaseNorm
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hg', hk'] with z hgz hkz
  have hg₁ := (ENNReal.ofReal_le_ofReal_iff hA).mp (hgz.trans hg)
  have hk₁ := (ENNReal.ofReal_le_ofReal_iff hB).mp (hkz.trans hk)
  apply ENNReal.ofReal_le_ofReal
  change ang z.2 ^ p * |g z - k z| ≤ A + B
  rcases le_total 0 (ang z.2 ^ p) with hw | hw
  · have hsub : |g z - k z| ≤ |g z| + |k z| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g z) (-k z)
    calc
      _ ≤ ang z.2 ^ p * (|g z| + |k z|) :=
        mul_le_mul_of_nonneg_left hsub hw
      _ ≤ A + B := by rw [mul_add]; exact add_le_add hg₁ hk₁
  · exact (mul_nonpos_of_nonpos_of_nonneg hw (abs_nonneg _)).trans
      (add_nonneg hA hB)

private lemma uniform_distance (H : CitedInputs) {p P h T η : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) (hT : 0 ≤ T) (hη : 0 < η)
    (hnear : ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      RateData p P h f f₀ → ∀ t ≥ T, distanceM p f t ≤ ENNReal.ofReal η) :
    ∃ B > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      RateData p P h f f₀ → ∀ t ≥ 0, distanceM p f t ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, _, _, hbound⟩ := theorem_2_2 H hp
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hh
  let A := C * (1 + P)
  have hC' : 0 < C := by linarith
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + (A + η), by positivity, ?_⟩
  intro f f₀ hf t ht
  have hb : ∀ s ≥ (0 : ℝ), phaseNorm p (f s) ≤ ENNReal.ofReal A := by
    intro s hs
    have hmax : max 1 (phaseNorm p f₀) ≤ ENNReal.ofReal (1 + P) := by
      apply max_le
      · simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ 1 + P)
      · exact hf.norm.trans (ENNReal.ofReal_le_ofReal (by linarith))
    unfold A
    rw [ENNReal.ofReal_mul hC'.le]
    exact ((hbound f f₀ hf.sol hf.ent).1 s hs).trans
      (mul_le_mul_right hmax _)
  have hM := phase_triangle hA.le hη.le (hb T hT) (hnear f f₀ hf T le_rfl)
  have hfun : (fun z => f T z - (f T z - eqGas 1 0 1 z)) = eqGas 1 0 1 := by
    funext z
    ring
  rw [hfun] at hM
  exact phase_triangle hA.le (by positivity) (hb t ht) hM

private noncomputable def dyadicBlock (E : ℝ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal t * E t ^ 4

private noncomputable def quarterTime (k : ℕ) : ℝ := (2 : ℝ) ^ k / 4

private lemma quarterTime_pos (k : ℕ) : 0 < quarterTime k := by
  unfold quarterTime
  positivity

private lemma quarterTime_succ (k : ℕ) : quarterTime (k + 1) = 2 * quarterTime k := by
  unfold quarterTime
  rw [pow_succ]
  ring

private lemma quarterTime_mono : Monotone quarterTime := by
  intro k l hkl
  unfold quarterTime
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkl) (by norm_num)

private lemma block_of_bound {E : ℝ → ℝ≥0∞} {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), E t ≤ ENNReal.ofReal B) :
    dyadicBlock E k ≤ ENNReal.ofReal (8 * quarterTime k * B ^ 4) := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  have ht' : t ≤ 8 * quarterTime k := by
    have ht₂ := ht.2
    unfold quarterTime
    rw [pow_succ] at ht₂
    linarith
  have hd := quarterTime_pos k
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * quarterTime k),
    ENNReal.ofReal_pow hB]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht') (pow_le_pow_left' (h t ht) 4)

private lemma geometric_scale :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ quarterTime k * (4 * q ^ k) ^ 23 := by
  let q := (2 : ℝ) ^ (-(1 / 23) : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := by
    unfold q
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow : q ^ 23 = (2 : ℝ)⁻¹ := by
    unfold q
    rw [rpow_pow_nat (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨q, ⟨hq, hq'⟩, ?_⟩
  intro k
  have heq : (q ^ k) ^ 23 = (2 : ℝ)⁻¹ ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hpow]
  unfold quarterTime
  rw [mul_pow, heq, inv_pow]
  have h₂ : (2 : ℝ) ^ k ≠ 0 := by positivity
  calc
    (1 : ℝ) ≤ 4 ^ 23 / 4 := by norm_num
    _ = (2 : ℝ) ^ k / 4 * (4 ^ 23 * ((2 : ℝ) ^ k)⁻¹) := by
      field_simp

private lemma choose_window_scale {M c u d w z : ℝ} (hM : 0 < M)
    (hc : 0 < c) (hu : 0 < u) (hd : 1 ≤ d)
    (hw : 0 ≤ w) (hwM : w ≤ M) (hz : 0 < z) (hz' : z ≤ 4)
    (hscale : 1 ≤ d * z ^ 23)
    (hlarge : (4 / c * M + 4) / u ^ 24 ≤ d) :
    ∃ x ∈ Ioc (0 : ℝ) u, 1 ≤ d * x ^ 23 ∧
      w ≤ d * (c * (x ^ 6) ^ 4) / 4 ∧
      d * x ^ 24 = 4 / c * w + z := by
  have hd' : 0 < d := by linarith
  let y := (4 / c * w + z) / d
  have hy : 0 < y := by unfold y; positivity
  let x := y ^ (1 / 24 : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hxpow : x ^ 24 = y := by
    unfold x
    rw [rpow_pow_nat hy.le]
    norm_num
  have hxeq : d * x ^ 24 = 4 / c * w + z := by
    rw [hxpow]
    unfold y
    field_simp
  have hxu : x ≤ u := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < u ^ 24)).mp hlarge
    have h₂ := mul_le_mul_of_nonneg_left hwM (by positivity : 0 ≤ 4 / c)
    have h₃ : d * x ^ 24 ≤ d * u ^ 24 := by linarith
    have h₄ := (mul_le_mul_iff_right₀ hd').mp h₃
    by_contra! hbad
    exact (not_lt_of_ge h₄) (pow_lt_pow_left₀ hbad hu.le (by decide))
  have hzle : z ≤ d * x ^ 24 := by
    have h : 0 ≤ 4 / c * w := by positivity
    linarith
  have hscale' : 1 ≤ d * x ^ 23 := by
    have hpow : 1 ≤ (d * x ^ 23) ^ 24 := by
      calc
        1 ≤ d * z ^ 23 := hscale
        _ ≤ d * (d * x ^ 24) ^ 23 := by gcongr
        _ = (d * x ^ 23) ^ 24 := by ring
    by_contra! hbad
    have hlt := pow_lt_pow_left₀ hbad (by positivity : 0 ≤ d * x ^ 23)
      (by decide : (24 : ℕ) ≠ 0)
    rw [one_pow] at hlt
    linarith
  refine ⟨x, ⟨hx, hxu⟩, hscale', ?_, hxeq⟩
  calc
    w ≤ w + c * z / 4 := by
      have : 0 ≤ c * z / 4 := by positivity
      linarith
    _ = c / 4 * (4 / c * w + z) := by field_simp
    _ = c / 4 * (d * x ^ 24) := by rw [hxeq]
    _ = d * (c * (x ^ 6) ^ 4) / 4 := by ring

private lemma large_block {p M c u D a b : ℝ} {f : ℝ → Phase → ℝ}
    {m : ℝ → ℝ} (hM : 0 < M) (hc : 0 < c) (hu : 0 < u)
    (hD : 1 ≤ D) (hm : Budget m a b M)
    (hw : ∀ r d x : ℝ, a + 2 ≤ r → 1 ≤ d → r + 2 * d < b →
      0 < x → x ≤ u → 1 ≤ d * x ^ 23 →
      (∫ s in r..r + 2 * d, m s) ≤ d * (c * (x ^ 6) ^ 4) / 4 →
        ∀ t ∈ Ico (r + 2 * d) b, distanceM p f t ≤ ENNReal.ofReal (D * x ^ 6))
    (k : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 4)
    (hscale : 1 ≤ quarterTime k * z ^ 23)
    (hd : 1 ≤ quarterTime k) (ha : a + 2 ≤ 2 * quarterTime k)
    (hlarge : (4 / c * M + 4) / u ^ 24 ≤ quarterTime k)
    (hb : 8 * quarterTime k < b) :
    dyadicBlock (distanceM p f) k ≤
      ENNReal.ofReal (8 * D ^ 4 *
        (4 / c * ((∫ s in a..4 * quarterTime k, m s) -
          ∫ s in a..2 * quarterTime k, m s) + z)) := by
  let d := quarterTime k
  have hd' : 0 < d := quarterTime_pos k
  have hr : 2 * d ∈ Ico a b := ⟨by linarith, by linarith⟩
  have ht : 4 * d ∈ Ico a b := ⟨by linarith, by linarith⟩
  let w := (∫ s in a..4 * d, m s) - ∫ s in a..2 * d, m s
  have hw₀ : 0 ≤ w := sub_nonneg.mpr (hm.mono hr ht (by linarith))
  have hwM : w ≤ M := by
    have hnn := hm.mono (r := a) ⟨le_rfl, by linarith⟩ hr hr.1
    rw [intervalIntegral.integral_same] at hnn
    unfold w
    linarith [hm.bound (4 * d) ht]
  obtain ⟨x, hx, hsc, hmass, heq⟩ :=
    choose_window_scale hM hc hu hd hw₀ hwM hz hz' hscale hlarge
  have hinterval : (∫ s in (2 * d)..(2 * d + 2 * d), m s) ≤
      d * (c * (x ^ 6) ^ 4) / 4 := by
    rw [show 2 * d + 2 * d = 4 * d by ring, (hm.between hr ht).2]
    exact hmass
  have htail := hw (2 * d) d x ha hd (by linarith) hx.1 hx.2 hsc hinterval
  have hD' : 0 < D := by linarith
  have hblock : dyadicBlock (distanceM p f) k ≤
      ENNReal.ofReal (8 * d * (D * x ^ 6) ^ 4) := by
    apply block_of_bound (by positivity)
    intro t ht'
    apply htail
    have h₁ := ht'.1
    have h₂ := ht'.2
    rw [pow_succ] at h₂
    have he : (2 : ℝ) ^ k = 4 * d := by unfold d quarterTime; ring
    constructor <;> linarith
  change dyadicBlock (distanceM p f) k ≤ ENNReal.ofReal (8 * D ^ 4 * (4 / c * w + z))
  rw [← heq]
  convert hblock using 2
  ring

private lemma sum_blocks_potential {E : ℝ → ℝ≥0∞} {q A B M : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ∃ Q : ℕ → ℝ, (∀ k ≤ n, 0 ≤ Q k ∧ Q k ≤ M) ∧
      (∀ k < n, Q k ≤ Q (k + 1)) ∧
      ∀ k < n, dyadicBlock E k ≤ ENNReal.ofReal (A * (Q (k + 1) - Q k) + B * q ^ k)) :
    (∑' k : ℕ, dyadicBlock E k) ≤ ENNReal.ofReal (A * M + B / (1 - q)) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  obtain ⟨Q, hQ, hm, hb⟩ := h n
  have hq₀ := hq.1
  have hq₁ := hq.2
  have hden : 0 < 1 - q := by linarith
  have hmono : ∀ k ≤ n, Q 0 ≤ Q k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        exact (ih (Nat.le_of_succ_le hk)).trans (hm k hk)
  have hind : ∀ j ≤ n, (∑ k ∈ Finset.range j, dyadicBlock E k) ≤
      ENNReal.ofReal (A * (Q j - Q 0) + B * ((1 - q ^ j) / (1 - q))) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hj' : j < n := hj
        have hj₀ := Nat.le_of_lt hj'
        have hn₁ : 0 ≤ A * (Q j - Q 0) + B * ((1 - q ^ j) / (1 - q)) := by
          have hsub := sub_nonneg.mpr (hmono j hj₀)
          have hpow : q ^ j ≤ 1 := pow_le_one₀ hq₀.le hq₁.le
          have hsub' := sub_nonneg.mpr hpow
          positivity
        have hn₂ : 0 ≤ A * (Q (j + 1) - Q j) + B * q ^ j := by
          have hsub := sub_nonneg.mpr (hm j hj')
          positivity
        rw [Finset.sum_range_succ]
        calc
          _ ≤ ENNReal.ofReal (A * (Q j - Q 0) + B * ((1 - q ^ j) / (1 - q))) +
              ENNReal.ofReal (A * (Q (j + 1) - Q j) + B * q ^ j) :=
            add_le_add (ih hj₀) (hb j hj')
          _ = _ := by
            rw [← ENNReal.ofReal_add hn₁ hn₂]
            congr 1
            rw [pow_succ]
            field_simp
            ring
  apply (hind n le_rfl).trans
  apply ENNReal.ofReal_le_ofReal
  have hQ₀ := (hQ 0 (Nat.zero_le n)).1
  have hQn := (hQ n le_rfl).2
  have h₁ := mul_le_mul_of_nonneg_left
    (by linarith : Q n - Q 0 ≤ M) hA
  have hpow : 0 ≤ q ^ n := by positivity
  have h₂ : (1 - q ^ n) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have h₃ := mul_le_mul_of_nonneg_left h₂ hB
  rw [mul_one_div] at h₃
  exact add_le_add h₁ h₃

private lemma dyadic_estimate {p M c u D a B : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hu : 0 < u) (hD : 1 ≤ D)
    (ha : 0 ≤ a) (hB : 0 < B) :
    ∃ J > (0 : ℝ), ∀ f : ℝ → Phase → ℝ,
      (∀ t ≥ 0, distanceM p f t ≤ ENNReal.ofReal B) →
      (∀ b : ℝ, a + 2 < b → WindowEstimate p f M c u D a b) →
        (∑' k : ℕ, dyadicBlock (distanceM p f) k) ≤ ENNReal.ofReal J := by
  obtain ⟨q, hq, hscale⟩ := geometric_scale
  have hq₀ := hq.1
  have hq₁ := hq.2
  let T := max 1 (max (a + 2) ((4 / c * M + 4) / u ^ 24))
  have hT₁ : 1 ≤ T := le_max_left _ _
  have hT₂ : a + 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₃ : (4 / c * M + 4) / u ^ 24 ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (4 * T) (by norm_num : (1 : ℝ) < 2)
  have hKT : T ≤ quarterTime K := by
    unfold quarterTime
    linarith
  let A := 8 * D ^ 4 * (4 / c)
  let B₀ := 8 * quarterTime K * B ^ 4 / q ^ K + 32 * D ^ 4
  have hD' : 0 < D := by linarith
  have hQK := quarterTime_pos K
  have hA : 0 < A := by unfold A; positivity
  have hB₀ : 0 < B₀ := by unfold B₀; positivity
  have hden : 0 < 1 - q := by linarith
  refine ⟨A * M + B₀ / (1 - q), by positivity, ?_⟩
  intro f hf hwin
  apply sum_blocks_potential hq hA.le hB₀.le hM.le
  intro n
  let b := a + 3 + 8 * quarterTime n
  have hdn := quarterTime_pos n
  have hab : a + 2 < b := by unfold b; linarith
  obtain ⟨m, hm, hw⟩ := hwin b hab
  let r := fun k : ℕ => max a (2 * quarterTime k)
  let Q := fun k : ℕ => ∫ t in a..r k, m t
  have hr : ∀ k ≤ n, r k ∈ Ico a b := by
    intro k hk
    have hdk := quarterTime_mono hk
    have hdk' := quarterTime_pos k
    refine ⟨le_max_left _ _, ?_⟩
    unfold r b
    apply max_lt <;> linarith
  have hrmono : Monotone r := by
    intro i j hij
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (quarterTime_mono hij) (by norm_num))
  have hQmono : ∀ k < n, Q k ≤ Q (k + 1) := by
    intro k hk
    exact hm.mono (hr k hk.le) (hr (k + 1) hk) (hrmono (Nat.le_succ k))
  refine ⟨Q, ?_, hQmono, ?_⟩
  · intro k hk
    have hk' := hr k hk
    have hnn := hm.mono (r := a) ⟨le_rfl, by linarith⟩ hk' hk'.1
    rw [intervalIntegral.integral_same] at hnn
    exact ⟨hnn, hm.bound _ hk'⟩
  · intro k hk
    have hdk := quarterTime_pos k
    have hdiff : 0 ≤ Q (k + 1) - Q k := sub_nonneg.mpr (hQmono k hk)
    have hqk : 0 < q ^ k := by positivity
    have hqk' : q ^ k ≤ 1 := pow_le_one₀ hq₀.le hq₁.le
    have hB₀' : 32 * D ^ 4 ≤ B₀ := by
      have hnn : 0 ≤ 8 * quarterTime K * B ^ 4 / q ^ K := by positivity
      unfold B₀
      linarith
    by_cases hsmall : k < K
    · have hb' : dyadicBlock (distanceM p f) k ≤
          ENNReal.ofReal (8 * quarterTime k * B ^ 4) := by
        apply block_of_bound hB.le
        intro t ht
        exact hf t (le_trans (by positivity : 0 ≤ (2 : ℝ) ^ k) ht.1)
      apply hb'.trans
      apply ENNReal.ofReal_le_ofReal
      have hdle := quarterTime_mono hsmall.le
      have hqle : q ^ K ≤ q ^ k :=
        pow_le_pow_of_le_one hq₀.le hq₁.le hsmall.le
      have hB₀'' : 8 * quarterTime K * B ^ 4 / q ^ K ≤ B₀ := by
        have hnn : 0 ≤ 32 * D ^ 4 := by positivity
        unfold B₀
        linarith
      have hlead : 8 * quarterTime K * B ^ 4 ≤ B₀ * q ^ K :=
        (div_le_iff₀ (by positivity : 0 < q ^ K)).mp hB₀''
      have hnn := mul_nonneg hA.le hdiff
      calc
        _ ≤ 8 * quarterTime K * B ^ 4 := by gcongr
        _ ≤ B₀ * q ^ K := hlead
        _ ≤ B₀ * q ^ k := mul_le_mul_of_nonneg_left hqle hB₀.le
        _ ≤ _ := by linarith
    · have hkt := hKT.trans (quarterTime_mono (le_of_not_gt hsmall))
      have hd₁ := hT₁.trans hkt
      have hd₂ := hT₂.trans hkt
      have hd₃ := hT₃.trans hkt
      have hkb : 8 * quarterTime k < b := by
        have hdle := quarterTime_mono hk.le
        unfold b
        linarith
      have hrk : r k = 2 * quarterTime k := max_eq_right (by linarith)
      have hrk' : r (k + 1) = 4 * quarterTime k := by
        unfold r
        rw [quarterTime_succ, max_eq_right (by linarith)]
        ring
      have hcharge : Q (k + 1) - Q k =
          (∫ s in a..4 * quarterTime k, m s) - ∫ s in a..2 * quarterTime k, m s := by
        unfold Q
        rw [hrk, hrk']
      have hblock := large_block hM hc hu hD hm hw k
        (by positivity : 0 < 4 * q ^ k) (by linarith) (hscale k)
        hd₁ (by linarith) hd₃ hkb
      rw [← hcharge] at hblock
      apply hblock.trans
      apply ENNReal.ofReal_le_ofReal
      have hcoef := mul_le_mul_of_nonneg_right hB₀' hqk.le
      unfold A
      linarith

private lemma pointwise_of_blocks {E : ℝ → ℝ≥0∞} {J B : ℝ}
    (hJ : 0 < J) (hB : 0 < B)
    (hbound : ∀ t ≥ 0, E t ≤ ENNReal.ofReal B)
    (hsum : (∑' k : ℕ, dyadicBlock E k) ≤ ENNReal.ofReal J) :
    ∀ t ≥ (1 : ℝ), E t ≤ ENNReal.ofReal ((1 + J) * t ^ (-(1 / 4) : ℝ)) := by
  intro t ht
  have ht' : 0 < t := by linarith
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 2)
  have hterm : ENNReal.ofReal t * E t ^ 4 ≤ dyadicBlock E k := by
    exact le_iSup_of_le t (le_iSup_of_le (show t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1))
      from ⟨hk₁, hk₂.le⟩) le_rfl)
  have hblock : dyadicBlock E k ≤ ∑' i : ℕ, dyadicBlock E i :=
    ENNReal.le_tsum k
  have hprod := hterm.trans (hblock.trans hsum)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht'.le,
    ENNReal.toReal_ofReal hJ.le] at hreal
  have hJ' : J ≤ (1 + J) ^ 4 := by
    have h₁ : 1 ≤ 1 + J := by linarith
    have h₂ : 1 + J ≤ (1 + J) ^ 4 := by
      simpa using (pow_le_pow_right₀ h₁ (by decide : 1 ≤ 4))
    linarith
  have hp : (E t).toReal ^ 4 ≤ ((1 + J) * t ^ (-(1 / 4) : ℝ)) ^ 4 := by
    rw [mul_pow, rpow_pow_nat ht'.le]
    norm_num
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    apply (le_div_iff₀ ht').mpr
    linarith
  have hle : (E t).toReal ≤ (1 + J) * t ^ (-(1 / 4) : ℝ) := by
    by_contra! hbad
    exact (not_lt_of_ge hp) (pow_lt_pow_left₀ hbad (by positivity) (by decide))
  have hfin : E t ≠ ⊤ :=
    (lt_of_le_of_lt (hbound t ht'.le) ENNReal.ofReal_lt_top).ne
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hle)

/-- Theorem 1.2 for the Maxwellian with density one, mean velocity zero and temperature one. -/
theorem rate_normalized (H : CitedInputs) {p P h : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        (∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))) ∧
        ∑' k : ℕ, ⨆ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal t * phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ^ 4 ≤
          ENNReal.ofReal C := by
  obtain ⟨M, hM, c, hc, u, hu, D, hD, η, hη, hw⟩ :=
    window_constants H hp hP hh.le
  obtain ⟨T, hT, hnear⟩ :=
    eventually_near H hp hP hh.le hM hc hu hD hη hw
  obtain ⟨B, hB, hbound⟩ := uniform_distance H hp hP hh.le hT hη hnear
  obtain ⟨J, hJ, hsum⟩ := dyadic_estimate (p := p) hM hc hu.1 hD hT hB
  refine ⟨1 + J, by positivity, ?_⟩
  intro f f₀ hf hf₀ he
  have hdata : RateData p P h f f₀ := ⟨hf, hf₀, he⟩
  have hb := hbound f f₀ hdata
  have hwin : ∀ b : ℝ, T + 2 < b → WindowEstimate p f M c u D T b := by
    intro b hTb
    exact hw f f₀ hdata T b hT hTb
      (fun t ht => hnear f f₀ hdata t ht.1)
  have hs := hsum f hb hwin
  exact ⟨pointwise_of_blocks hJ hB hb hs,
    hs.trans (ENNReal.ofReal_le_ofReal (by linarith : J ≤ 1 + J))⟩

end DiffusionWaves
