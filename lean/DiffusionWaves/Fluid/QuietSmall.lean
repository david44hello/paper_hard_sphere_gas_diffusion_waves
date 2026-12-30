-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietDefs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

private noncomputable def qsInfo (ψ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ y, dy ψ s y ^ 2 / ψ s y

private noncomputable def qsPeak (ψ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ⨆ y, ψ s y

private noncomputable def qsCost (ψ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  qsInfo ψ s + qsPeak ψ s ^ 2

private noncomputable def qsWeight (ψ q : ℝ → ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (ψ s y * q s y ^ 2)

private lemma qs_secant {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x z : ℝ) :
    ∃ c, |c - x| ≤ |z - x| ∧ f z - f x = deriv f c * (z - x) := by
  rcases lt_trichotomy x z with h | h | h
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      hf.differentiableOn
    have he' : deriv f c = (f z - f x) / (z - x) := by
      simpa only [slope_def_field] using he
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr h)]
      linarith [hc.2]
    · exact ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he').symm
  · subst z
    exact ⟨x, le_rfl, by simp⟩
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      hf.differentiableOn
    have he' : deriv f c = (f x - f z) / (x - z) := by
      simpa only [slope_def_field] using he
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr h)]
      linarith [hc.1]
    · have hh := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he'
      linarith

private lemma qs_point_info {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hpos : ∀ x, 0 < f x)
    (x K : ℝ) (hK : 0 < K)
    (hb : ∀ z, |z - x| ≤ 1 → |deriv f z| ≤ K ∧ |deriv (deriv f) z| ≤ K) :
    deriv f x ^ 2 / f x ≤ 4 * K := by
  let d := deriv f x
  let z := x - d / (2 * K)
  have hd : |d| ≤ K := (hb x (by simp)).1
  have hz : |z - x| = |d| / (2 * K) := by
    dsimp [z]
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * K)]
  have hzx : |z - x| ≤ 1 := by
    rw [hz, div_le_iff₀ (by positivity : 0 < 2 * K)]
    linarith
  obtain ⟨c, hc, he⟩ := qs_secant hf x z
  obtain ⟨u, hu, hu'⟩ := qs_secant hf' x c
  have huK := (hb u (hu.trans (hc.trans hzx))).2
  have hdiff : |deriv f c - d| ≤ |d| / 2 := by
    change |deriv f c - deriv f x| ≤ _
    rw [hu', abs_mul]
    calc
      _ ≤ K * |z - x| := mul_le_mul huK hc (abs_nonneg _) hK.le
      _ = |d| / 2 := by rw [hz]; field_simp
  have hsq : (deriv f c - d) ^ 2 ≤ d ^ 2 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, div_pow, sq_abs] at h
    norm_num at h
    exact h
  have hprod : d ^ 2 ≤ 2 * deriv f c * d := by
    nlinarith [sq_nonneg (deriv f c - d / 2)]
  have he' : f z - f x = deriv f c * (-(d / (2 * K))) := by
    rw [he]
    congr 1
    dsimp [z]
    ring
  have he'' : (f z - f x) * (2 * K) = -(deriv f c * d) := by
    rw [he']
    field_simp
    <;> ring
  apply (div_le_iff₀ (hpos x)).mpr
  change d ^ 2 ≤ _
  nlinarith [mul_pos (hpos z) hK]

private lemma qs_exp_integrable :
    Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
  have h₁ : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) := by
    have h : IntegrableOn Real.exp (Iic (0 : ℝ)) := by
      first
      | exact Real.integrableOn_exp_Iic 0
      | exact integrableOn_exp_Iic 0
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  have h₂ : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
      first
      | exact Real.integrableOn_exp_neg_Ioi 0
      | exact integrableOn_exp_neg_Ioi 0
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [abs_of_pos (show 0 < x from hx)]
  have h := h₁.union h₂
  rw [Iic_union_Ioi, integrableOn_univ] at h
  exact h

private lemma qs_slice_smooth {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) {s : ℝ} (hs : s ∈ Icc a b) :
    Differentiable ℝ (ψ s) ∧ Differentiable ℝ (deriv (ψ s)) := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (ψ s) univ := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (s, y)) :=
      contDiff_const.prodMk contDiff_id
    exact hp.smooth.comp hf.contDiffOn (fun y _ => ⟨hs, mem_univ y⟩)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (ψ s) := contDiffOn_univ.mp hc
  have hd' : ContDiff ℝ 1 (deriv (ψ s)) := by
    apply ContDiff.deriv'
    apply hd.of_le
    change (↑((1 : ℕ∞) + 1) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    simp
  exact ⟨hd.differentiable (by simp), hd'.differentiable (by simp)⟩

private lemma qs_info_majorant {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) :
    ∃ g : ℝ → ℝ, Integrable g volume ∧
      ∀ s ∈ Icc a b, ∀ y, dy ψ s y ^ 2 / ψ s y ≤ g y := by
  obtain ⟨B, hB⟩ := hp.decay
  let L := (|B| + 1) * Real.exp 1
  refine ⟨fun y => (4 * L) * Real.exp (-|y|),
    qs_exp_integrable.const_mul (4 * L), ?_⟩
  intro s hs y
  obtain ⟨hf, hf'⟩ := qs_slice_smooth hp hs
  have hL : 0 < L := by dsimp [L]; positivity
  have hloc : ∀ z, |z - y| ≤ 1 →
      |deriv (ψ s) z| ≤ L * Real.exp (-|y|) ∧
      |deriv (deriv (ψ s)) z| ≤ L * Real.exp (-|y|) := by
    intro z hz
    have htri : |y| ≤ |z| + 1 := by
      calc
        |y| = |z + (y - z)| := by ring_nf
        _ ≤ |z| + |y - z| := abs_add_le _ _
        _ ≤ |z| + 1 := by rw [abs_sub_comm]; exact add_le_add_right hz _
    have hexp : Real.exp (-|z|) ≤ Real.exp 1 * Real.exp (-|y|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hbound : B * Real.exp (-|z|) ≤ L * Real.exp (-|y|) := by
      calc
        _ ≤ (|B| + 1) * (Real.exp 1 * Real.exp (-|y|)) :=
          mul_le_mul (by linarith [le_abs_self B]) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by dsimp [L]; ring
    have hh := (hB s hs z).trans hbound
    change ψ s z + |deriv (ψ s) z| + |deriv (deriv (ψ s)) z| ≤ _ at hh
    constructor <;>
      linarith [hp.pos s hs z, abs_nonneg (deriv (ψ s) z),
        abs_nonneg (deriv (deriv (ψ s)) z)]
  have h := qs_point_info hf hf' (hp.pos s hs) y (L * Real.exp (-|y|))
    (by positivity) hloc
  simpa only [dy, mul_assoc] using h

private lemma qs_info_spatial {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) {s : ℝ} (hs : s ∈ Icc a b) :
    Integrable (fun y => dy ψ s y ^ 2 / ψ s y) volume := by
  obtain ⟨g, hg, hbound⟩ := qs_info_majorant hp
  obtain ⟨hf, hf'⟩ := qs_slice_smooth hp hs
  have hc : Continuous (fun y => dy ψ s y ^ 2 / ψ s y) :=
    (hf'.continuous.pow 2).div hf.continuous (fun y => (hp.pos s hs y).ne')
  refine hg.mono' hc.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hp.pos s hs y).le)]
  exact hbound s hs y

private lemma qs_indicator_measurable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} {f : X → ℝ}
    (hn : ∀ x ∈ U, 0 ≤ f x)
    (ho : ∀ c : ℝ, IsOpen (U ∩ f ⁻¹' Ioi c)) :
    Measurable (U.indicator f) := by
  apply measurable_of_Ioi
  intro c
  by_cases hc : c < 0
  · have he : U.indicator f ⁻¹' Ioi c = univ := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact hc.trans_le (hn x hx)
      · rw [indicator_of_notMem hx]
        exact hc
    rw [he]
    exact MeasurableSet.univ
  · have he : U.indicator f ⁻¹' Ioi c = U ∩ f ⁻¹' Ioi c := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, hc]
    rw [he]
    exact (ho c).measurableSet

private lemma qs_dy_continuous {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) :
    ContinuousOn (Function.uncurry (dy ψ)) (Ioo a b ×ˢ (univ : Set ℝ)) := by
  let U := Ioo a b ×ˢ (univ : Set ℝ)
  let f := Function.uncurry ψ
  have hu : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    hp.smooth.mono (fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩)
  have hd : ContDiffOn ℝ 0 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hu (by simp)
  have hc : ContinuousOn (fun p => fderiv ℝ f p ((0, 1) : ℝ × ℝ)) U :=
    hd.continuousOn.clm_apply continuousOn_const
  apply hc.congr
  rintro ⟨s, y⟩ h
  have hf' : DifferentiableAt ℝ f (s, y) :=
    (hf.differentiableOn (by simp) (s, y) h).differentiableAt (hu.mem_nhds h)
  have he : HasDerivAt (fun z : ℝ => (s, z)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have hcomp := hf'.hasFDerivAt.comp_hasDerivAt y he
  exact hcomp.deriv

private lemma qs_info_time {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) :
    IntegrableOn (qsInfo ψ) (Icc a b) := by
  let U := Ioo a b ×ˢ (univ : Set ℝ)
  let f : ℝ × ℝ → ℝ := fun p => dy ψ p.1 p.2 ^ 2 / ψ p.1 p.2
  have hu : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hc : ContinuousOn (Function.uncurry ψ) U :=
    hp.smooth.continuousOn.mono (fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩)
  have hf : ContinuousOn f U :=
    ((qs_dy_continuous hp).pow 2).div hc
      (fun p h => (hp.pos p.1 (Ioo_subset_Icc_self h.1) p.2).ne')
  have hn : ∀ p ∈ U, 0 ≤ f p :=
    fun p h => div_nonneg (sq_nonneg _) (hp.pos p.1 (Ioo_subset_Icc_self h.1) p.2).le
  have hm : Measurable (U.indicator f) := by
    apply qs_indicator_measurable hn
    intro c
    apply isOpen_iff_mem_nhds.mpr
    intro p h
    exact inter_mem (hu.mem_nhds h.1)
      ((hf.continuousAt (hu.mem_nhds h.1)) (Ioi_mem_nhds h.2))
  have hm' : StronglyMeasurable (fun s : ℝ => ∫ y : ℝ, U.indicator f (s, y)) := by
    exact hm.stronglyMeasurable.integral_prod_right'
  obtain ⟨g, hg, hbound⟩ := qs_info_majorant hp
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hconst : IntegrableOn (fun _ : ℝ => ∫ y, g y) (Ioo a b) :=
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hmeas : AEStronglyMeasurable (qsInfo ψ) (volume.restrict (Ioo a b)) := by
    apply hm'.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply integral_congr_ae
    filter_upwards with y
    exact indicator_of_mem (show (s, y) ∈ U from ⟨hs, mem_univ y⟩) f
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hn' : 0 ≤ qsInfo ψ s :=
    integral_nonneg (fun y => div_nonneg (sq_nonneg _) (hp.pos s hs' y).le)
  rw [Real.norm_eq_abs, abs_of_nonneg hn']
  exact integral_mono (qs_info_spatial hp hs') hg (hbound s hs')

private lemma qs_peak_time {Ds bs a b y₀ C : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ)
    (hb : ∀ s ∈ Icc a b, ∀ y, ψ s y ≤ C) :
    IntegrableOn (fun s => qsPeak ψ s ^ 2) (Icc a b) := by
  have hbd (s : ℝ) (hs : s ∈ Icc a b) : BddAbove (range (ψ s)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hb s hs y
  have hnon (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ qsPeak ψ s :=
    (hp.pos s hs 0).le.trans (le_ciSup (hbd s hs) 0)
  have hm : Measurable ((Ioo a b).indicator (qsPeak ψ)) := by
    apply qs_indicator_measurable (fun s hs => hnon s (Ioo_subset_Icc_self hs))
    intro c
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hs' := Ioo_subset_Icc_self hs.1
    have he : ∃ y, c < ψ s y := by
      by_contra! hh
      exact (not_le.mpr (show c < qsPeak ψ s from hs.2)) (ciSup_le hh)
    obtain ⟨y, hy⟩ := he
    have hc : ContinuousOn (fun x => ψ x y) (Ioo a b) := by
      have hg : Continuous (fun x : ℝ => (x, y)) :=
        continuous_id.prodMk continuous_const
      exact hp.smooth.continuousOn.comp hg.continuousOn
        (fun _ h => ⟨Ioo_subset_Icc_self h, mem_univ y⟩)
    have hne : ∀ᶠ x in 𝓝 s, c < ψ x y :=
      (hc.continuousAt (isOpen_Ioo.mem_nhds hs.1)) (Ioi_mem_nhds hy)
    filter_upwards [isOpen_Ioo.mem_nhds hs.1, hne] with x hx hx'
    exact ⟨hx, hx'.trans_le (le_ciSup (hbd x (Ioo_subset_Icc_self hx)) y)⟩
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hconst : IntegrableOn (fun _ : ℝ => C ^ 2) (Ioo a b) :=
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hmeas : AEStronglyMeasurable (fun s => qsPeak ψ s ^ 2)
      (volume.restrict (Ioo a b)) := by
    apply (hm.pow_const 2).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp [hs]
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs' := Ioo_subset_Icc_self hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hnon s hs') (ciSup_le (hb s hs')) 2

private lemma qs_dyadic {a b M : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hg : IntegrableOn g (Icc a b))
    (hseg : ∀ l u, a ≤ l → l ≤ u → u ≤ b →
      (u = b ∧ b - l ≤ 1 ∨ 0 < b - u ∧ b - l ≤ 2 * (b - u)) →
      (∫ s in l..u, g s) ≤ M)
    {Y : ℝ} (hY : 0 ≤ Y) (hlen : b - a ≤ Y ^ 8) :
    (∫ s in a..b, g s) ≤ M + 16 * M * Y := by
  have hint (l u : ℝ) (hl : a ≤ l) (hlu : l ≤ u) (hu : u ≤ b) :
      IntervalIntegrable g volume l u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlu]
    exact hg.mono_set (fun _ h => ⟨hl.trans h.1.le, h.2.trans hu⟩)
  have aux : ∀ n : ℕ, ∀ l : ℝ, a ≤ l → l ≤ b → b - l ≤ (2 : ℝ) ^ n →
      ∀ y : ℝ, 0 ≤ y → b - l ≤ y ^ 8 →
      (∫ s in l..b, g s) ≤ M + 16 * M * y := by
    intro n
    induction n with
    | zero =>
      intro l hl hlb hlen y hy _
      have h := hseg l b hl hlb le_rfl (Or.inl ⟨rfl, by simpa using hlen⟩)
      exact h.trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro l hl hlb hlen y hy hylen
      by_cases hsmall : b - l ≤ 1
      · exact (hseg l b hl hlb le_rfl (Or.inl ⟨rfl, hsmall⟩)).trans
          (le_add_of_nonneg_right (by positivity))
      have hlarge : 1 < b - l := lt_of_not_ge hsmall
      have hy1 : 1 ≤ y := by
        by_contra! h
        have hp := pow_le_pow_left₀ hy h.le 8
        norm_num at hp
        linarith
      let m := (l + b) / 2
      have hlm : l ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ b := by dsimp [m]; linarith
      have ham := hl.trans hlm
      have hhalf : b - m = (b - l) / 2 := by dsimp [m]; ring
      have hpow : b - m ≤ (2 : ℝ) ^ n := by
        rw [pow_succ] at hlen
        rw [hhalf]
        linarith
      have hyhalf : b - m ≤ ((15 / 16 : ℝ) * y) ^ 8 := by
        rw [hhalf, mul_pow]
        have hrat : (1 / 2 : ℝ) ≤ (15 / 16 : ℝ) ^ 8 := by norm_num
        have hh := mul_le_mul_of_nonneg_right hrat (pow_nonneg hy 8)
        linarith
      have hleft := hseg l m hl hlm hmb
        (Or.inr ⟨by rw [hhalf]; linarith, by rw [hhalf]; linarith⟩)
      have hright := ih m ham hmb hpow ((15 / 16 : ℝ) * y) (by positivity) hyhalf
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint l m hl hlm hmb) (hint m b ham hmb le_rfl)]
      nlinarith [mul_le_mul_of_nonneg_left hy1 hM]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b - a) (by norm_num : (1 : ℝ) < 2)
  exact aux n a le_rfl hab hn.le Y hY hlen

private lemma qs_total_cost {Ds bs a b y₀ C A Λ r : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ)
    (hab : a ≤ b) (hC : 1 ≤ C) (hA : 1 ≤ A) (hΛ : 1 ≤ Λ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hlen : b - a ≤ Λ / r ^ 8)
    (hb : ∀ s ∈ Icc a b, ∀ y, ψ s y ≤ C)
    (hd : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (s₂ = b ∧ b - s₁ ≤ 1 ∨ 0 < b - s₂ ∧ b - s₁ ≤ 2 * (b - s₂)) →
      (∫ s in s₁..s₂, ∫ y, dy ψ s y ^ 2 / ψ s y) ≤ C * (1 + A) ∧
      (∫ s in s₁..s₂, (⨆ y, ψ s y) ^ 2) ≤ C * (1 + A)) :
    IntegrableOn (qsCost ψ) (Icc a b) ∧
    (∫ s in Icc a b, qsCost ψ s) ≤ (2 * C * (1 + A) * (1 + 16 * Λ)) / r := by
  have hi := qs_info_time hp
  have hs := qs_peak_time hp hb
  have hg : IntegrableOn (qsCost ψ) (Icc a b) := hi.add hs
  refine ⟨hg, ?_⟩
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < A := by linarith
  have hΛ0 : 0 < Λ := by linarith
  let M := 2 * C * (1 + A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hseg : ∀ l u, a ≤ l → l ≤ u → u ≤ b →
      (u = b ∧ b - l ≤ 1 ∨ 0 < b - u ∧ b - l ≤ 2 * (b - u)) →
      (∫ s in l..u, qsCost ψ s) ≤ M := by
    intro l u hl hlu hu hcase
    have hsub : Ioc l u ⊆ Icc a b := fun _ h => ⟨hl.trans h.1.le, h.2.trans hu⟩
    have hi' : IntervalIntegrable (qsInfo ψ) volume l u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlu]
      exact hi.mono_set hsub
    have hs' : IntervalIntegrable (fun s => qsPeak ψ s ^ 2) volume l u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlu]
      exact hs.mono_set hsub
    obtain ⟨h₁, h₂⟩ := hd l u hl hlu hu hcase
    unfold qsCost
    rw [intervalIntegral.integral_add hi' hs']
    change (∫ s in l..u, qsInfo ψ s) ≤ C * (1 + A) at h₁
    change (∫ s in l..u, qsPeak ψ s ^ 2) ≤ C * (1 + A) at h₂
    dsimp [M]
    linarith
  have hpow : b - a ≤ (Λ / r) ^ 8 := by
    rw [div_pow]
    apply hlen.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using pow_le_pow_right₀ hΛ (show 1 ≤ (8 : ℕ) by decide)
  have htotal := qs_dyadic hab hM hg hseg (show 0 ≤ Λ / r by positivity) hpow
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply htotal.trans
  change M + 16 * M * (Λ / r) ≤ M * (1 + 16 * Λ) / r
  apply (le_div_iff₀ hr).mpr
  calc
    _ = M * r + 16 * M * Λ := by field_simp <;> ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr1 hM]

private lemma qs_linear {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ≥0∞} {g : X → ℝ} {a b L : ℝ}
    (ha : 0 ≤ a) (hg : Integrable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hL : (∫ x, g x ∂μ) ≤ L)
    (hf : ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal (a * g x) + ENNReal.ofReal b * w x) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (a * L) + ENNReal.ofReal b * ∫⁻ x, w x ∂μ := by
  have hi := hg.const_mul a
  have hm : AEMeasurable (fun x => ENNReal.ofReal (a * g x)) μ :=
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hn' : 0 ≤ᵐ[μ] fun x => a * g x := by
    filter_upwards [hn] with x hx
    exact mul_nonneg ha hx
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal (a * g x) + ENNReal.ofReal b * w x) ∂μ :=
      lintegral_mono_ae hf
    _ = ENNReal.ofReal (a * ∫ x, g x ∂μ) + ENNReal.ofReal b * ∫⁻ x, w x ∂μ := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hi hn', integral_const_mul]
    _ ≤ _ := add_le_add_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hL ha)) _

private lemma qs_linear_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ≥0∞} {g : X → ℝ} {a b L W : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL0 : 0 ≤ L) (hW0 : 0 ≤ W)
    (hg : Integrable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hL : (∫ x, g x ∂μ) ≤ L) (hW : (∫⁻ x, w x ∂μ) ≤ ENNReal.ofReal W)
    (hf : ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal (a * g x) + ENNReal.ofReal b * w x) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (a * L + b * W) := by
  apply (qs_linear ha hg hn hL hf).trans
  rw [ENNReal.ofReal_add (mul_nonneg ha hL0) (mul_nonneg hb hW0),
    ENNReal.ofReal_mul hb]
  exact add_le_add_right (mul_le_mul_right hW _) _

private lemma qs_young {p x z d a : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (ha : 0 < a) (hx : x ^ 2 ≤ p * d) :
    ENNReal.ofReal (x * |z|) ≤
      ENNReal.ofReal (a * d) + ENNReal.ofReal a⁻¹ * ENNReal.ofReal (p * z ^ 2) := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_add (mul_nonneg ha.le hd)
      (mul_nonneg (inv_nonneg.mpr ha.le) (mul_nonneg hp (sq_nonneg z)))]
  apply ENNReal.ofReal_le_ofReal
  have hsq : (x * |z|) ^ 2 ≤ (a * d) * (a⁻¹ * (p * z ^ 2)) := by
    rw [mul_pow, sq_abs]
    calc
      _ ≤ (p * d) * z ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg z)
      _ = _ := by field_simp <;> ring
  have h₁ : 0 ≤ a * d := mul_nonneg ha.le hd
  have h₂ : 0 ≤ a⁻¹ * (p * z ^ 2) := by positivity
  by_contra! h
  have hlt := mul_self_lt_mul_self (add_nonneg h₁ h₂) h
  nlinarith [mul_nonneg h₁ h₂]

private lemma qs_info_nonneg {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) {s : ℝ} (hs : s ∈ Icc a b) :
    0 ≤ qsInfo ψ s :=
  integral_nonneg (fun y => div_nonneg (sq_nonneg _) (hp.pos s hs y).le)

private lemma qs_cost_nonneg {Ds bs a b y₀ : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) {s : ℝ} (hs : s ∈ Icc a b) :
    0 ≤ qsCost ψ s :=
  add_nonneg (qs_info_nonneg hp hs) (sq_nonneg _)

private lemma qs_derivative_slice {Ds bs a b y₀ α : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) (q : ℝ → ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc a b) (hα : 0 < α) :
    (∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
      ENNReal.ofReal (α * qsCost ψ s) + ENNReal.ofReal α⁻¹ * qsWeight ψ q s := by
  have hL : (∫ y, dy ψ s y ^ 2 / ψ s y) ≤ qsCost ψ s :=
    le_add_of_nonneg_right (sq_nonneg _)
  apply qs_linear (w := fun y => ENNReal.ofReal (ψ s y * q s y ^ 2))
    hα.le (qs_info_spatial hp hs) _ hL
  · filter_upwards with y
    have hy := hp.pos s hs y
    apply qs_young hy.le (div_nonneg (sq_nonneg _) hy.le) hα
    rw [sq_abs]
    exact le_of_eq (by field_simp)
  · filter_upwards with y
    exact div_nonneg (sq_nonneg _) (hp.pos s hs y).le

private lemma qs_mass_slice {Ds bs a b y₀ α : ℝ} {β ψ : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ) (q : ℝ → ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc a b) (hα : 0 < α) :
    (∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤
      ENNReal.ofReal (α * 1) + ENNReal.ofReal α⁻¹ * qsWeight ψ q s := by
  apply qs_linear (w := fun y => ENNReal.ofReal (ψ s y * q s y ^ 2))
    hα.le (hp.mass s hs).1 _ (hp.mass s hs).2.le
  · filter_upwards with y
    exact qs_young (hp.pos s hs y).le (hp.pos s hs y).le hα (by rw [pow_two])
  · filter_upwards with y
    exact (hp.pos s hs y).le

private lemma qs_weight_slice {Ds bs a b y₀ C A θ r : ℝ} {β ψ q : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ)
    (hb : ∀ s ∈ Icc a b, ∀ y, ψ s y ≤ C)
    (hA : 0 ≤ A) (hr : 0 < r)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hq : (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤ ENNReal.ofReal (A * θ ^ 2 * r ^ 8)) :
    qsWeight ψ q s ≤ ENNReal.ofReal (A * θ ^ 2 * r ^ 4 * qsCost ψ s) +
      ENNReal.ofReal (A * θ ^ 2 * r ^ 12) * ENNReal.ofReal 1 := by
  have hbd : BddAbove (range (ψ s)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hb s hs y
  have hG := qs_cost_nonneg hp hs
  have hpeak : qsPeak ψ s ≤ qsCost ψ s / r ^ 4 + r ^ 4 := by
    have hh : qsPeak ψ s * r ^ 4 ≤ qsCost ψ s + r ^ 4 * r ^ 4 := by
      unfold qsCost
      nlinarith [sq_nonneg (qsPeak ψ s - r ^ 4), qs_info_nonneg hp hs,
        sq_nonneg (qsPeak ψ s), sq_nonneg (r ^ 4)]
    have he : qsCost ψ s / r ^ 4 + r ^ 4 = (qsCost ψ s + r ^ 4 * r ^ 4) / r ^ 4 := by
      field_simp <;> ring
    rw [he]
    exact (le_div_iff₀ (by positivity)).mpr hh
  let P := qsCost ψ s / r ^ 4 + r ^ 4
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpoint : ∀ y, ENNReal.ofReal (ψ s y * q s y ^ 2) ≤
      ENNReal.ofReal P * ENNReal.ofReal (q s y ^ 2) := by
    intro y
    rw [← ENNReal.ofReal_mul hP]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_ciSup hbd y).trans hpeak) (sq_nonneg _))
  unfold qsWeight
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal P * ENNReal.ofReal (q s y ^ 2) := lintegral_mono hpoint
    _ = ENNReal.ofReal P * ∫⁻ y, ENNReal.ofReal (q s y ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal P * ENNReal.ofReal (A * θ ^ 2 * r ^ 8) :=
      mul_le_mul_right hq _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hP, ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [P]
      field_simp <;> ring

private lemma qs_weight_total {Ds bs a b y₀ C A Λ θ r B E : ℝ}
    {β ψ q : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ)
    (hb : ∀ s ∈ Icc a b, ∀ y, ψ s y ≤ C)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hE₁ : A * (B + Λ) ≤ E) (hE₂ : C * A * Λ ≤ E)
    (hg : IntegrableOn (qsCost ψ) (Icc a b))
    (hG : (∫ s in Icc a b, qsCost ψ s) ≤ B / r)
    (hL : (∫⁻ _s in Icc a b, ENNReal.ofReal 1) ≤ ENNReal.ofReal (Λ / r ^ 8))
    (hq : (∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
        ENNReal.ofReal (A * θ ^ 2 * r ^ 8)) ∨
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
        ENNReal.ofReal (A * Λ * θ ^ 2 * r ^ 3)) :
    (∫⁻ s in Icc a b, qsWeight ψ q s) ≤ ENNReal.ofReal (E * θ ^ 2 * r ^ 3) := by
  rcases hq with hq | hq
  · have hn : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ qsCost ψ s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact qs_cost_nonneg hp hs
    have hh : ∀ᵐ s ∂volume.restrict (Icc a b),
        qsWeight ψ q s ≤ ENNReal.ofReal (A * θ ^ 2 * r ^ 4 * qsCost ψ s) +
          ENNReal.ofReal (A * θ ^ 2 * r ^ 12) * ENNReal.ofReal 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact qs_weight_slice hp hb hA hr hs (hq s hs)
    apply (qs_linear_bound (by positivity) (by positivity) (by positivity)
      (by positivity) hg hn hG hL hh).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = A * (B + Λ * r) * θ ^ 2 * r ^ 3 := by field_simp <;> ring
      _ ≤ E * θ ^ 2 * r ^ 3 := by
        have hh' : A * (B + Λ * r) ≤ E := by
          apply le_trans _ hE₁
          apply mul_le_mul_of_nonneg_left _ hA
          nlinarith [mul_le_mul_of_nonneg_left hr1 hΛ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh' (sq_nonneg _)) (by positivity)
  · have hh : ∀ᵐ s ∂volume.restrict (Icc a b), qsWeight ψ q s ≤
        ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (q s y ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      unfold qsWeight
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (ψ s y * q s y ^ 2) ≤
        ENNReal.ofReal C * ENNReal.ofReal (q s y ^ 2)
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hb s hs y) (sq_nonneg _))
    apply (lintegral_mono_ae hh).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right hq (ENNReal.ofReal C)).trans
    rw [← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = C * A * Λ * θ ^ 2 * r ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hE₂ (sq_nonneg _)) (by positivity)

private lemma qs_estimates {Ds bs a b y₀ C A Λ θ r B E η : ℝ}
    {β ψ q : ℝ → ℝ → ℝ}
    (hp : BackDensity Ds bs a b y₀ β ψ)
    (hb : ∀ s ∈ Icc a b, ∀ y, ψ s y ≤ C)
    (hab : a ≤ b) (hC : 0 ≤ C) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hθ : 0 < θ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hlen : b - a ≤ Λ / r ^ 8)
    (hE₁ : A * (B + Λ) ≤ E) (hE₂ : C * A * Λ ≤ E)
    (hsmall : (B + Λ + E) * r ≤ η)
    (hg : IntegrableOn (qsCost ψ) (Icc a b))
    (hG : (∫ s in Icc a b, qsCost ψ s) ≤ B / r)
    (hq : (∀ s ∈ Icc a b, (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
        ENNReal.ofReal (A * θ ^ 2 * r ^ 8)) ∨
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
        ENNReal.ofReal (A * Λ * θ ^ 2 * r ^ 3)) :
    (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
        ENNReal.ofReal (η * θ) ∧
    (θ = r ^ 4 →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤
        ENNReal.ofReal η ∧
      (∫⁻ s in Icc a b, qsWeight ψ q s) ≤ ENNReal.ofReal (η * θ)) := by
  have hL : (∫⁻ _s in Icc a b, ENNReal.ofReal 1) ≤ ENNReal.ofReal (Λ / r ^ 8) := by
    simpa [Real.volume_Icc] using ENNReal.ofReal_le_ofReal hlen
  have hw := qs_weight_total hp hb hC hA hΛ hB hr hr1 hE₁ hE₂ hg hG hL hq
  have hn : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ qsCost ψ s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact qs_cost_nonneg hp hs
  constructor
  · have hh : ∀ᵐ s ∂volume.restrict (Icc a b),
        (∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤
          ENNReal.ofReal (θ * r ^ 2 * qsCost ψ s) +
          ENNReal.ofReal (θ * r ^ 2)⁻¹ * qsWeight ψ q s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact qs_derivative_slice hp q hs (by positivity)
    apply (qs_linear_bound (by positivity) (by positivity) (by positivity)
      (by positivity) hg hn hG hw hh).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ((B + E) * r) * θ := by field_simp <;> ring
      _ ≤ η * θ := by
        apply mul_le_mul_of_nonneg_right _ hθ.le
        exact le_trans (by nlinarith [mul_nonneg hΛ hr.le]) hsmall
  · intro hθeq
    subst θ
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have hEr : E * r ≤ η := by
      apply le_trans _ hsmall
      nlinarith [mul_nonneg hB hr.le, mul_nonneg hΛ hr.le]
    constructor
    · have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) :=
        continuous_const.integrableOn_Icc
      have hli : (∫ _s in Icc a b, (1 : ℝ)) ≤ Λ / r ^ 8 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        exact hlen
      have hni : ∀ᵐ _s ∂volume.restrict (Icc a b), 0 ≤ (1 : ℝ) :=
        Eventually.of_forall (fun _ => zero_le_one)
      have hh : ∀ᵐ s ∂volume.restrict (Icc a b),
          (∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤
            ENNReal.ofReal (r ^ 10 * 1) + ENNReal.ofReal (r ^ 10)⁻¹ * qsWeight ψ q s := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact qs_mass_slice hp q hs (by positivity)
      apply (qs_linear_bound (by positivity) (by positivity) (by positivity)
        (by positivity) hi hni hli hw hh).trans
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = Λ * r ^ 2 + E * r := by field_simp <;> ring
        _ ≤ (B + Λ + E) * r := by
          nlinarith [mul_le_mul_of_nonneg_left hr2 hΛ, mul_nonneg hB hr.le]
        _ ≤ η := hsmall
    · apply hw.trans
      apply ENNReal.ofReal_le_ofReal
      have hr7 : r ^ 7 ≤ r := by
        simpa using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ (7 : ℕ) by decide)
      calc
        _ = (E * r ^ 7) * r ^ 4 := by ring
        _ ≤ η * r ^ 4 := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hr7 hE).trans hEr) (by positivity)

private lemma qs_scale {B Λ E η : ℝ} (hB : 0 ≤ B) (hΛ : 1 ≤ Λ)
    (hE : 0 ≤ E) (hη : 0 < η) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ε < 1 / 8 ∧ ∃ r > (0 : ℝ), r ≤ 1 ∧ ε = r ^ 4 ∧ (B + Λ + E) * r ≤ η := by
  have hΛ0 : 0 < Λ := by linarith
  have hK : 0 < B + Λ + E := by positivity
  let u := η / (B + Λ + E)
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨min (1 / 8) (u ^ 4), ⟨by positivity, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  intro ε hε
  have he := hε.1
  have he8 : ε < 1 / 8 := hε.2.trans_le (min_le_left _ _)
  have heu : ε < u ^ 4 := hε.2.trans_le (min_le_right _ _)
  let r := Real.sqrt (Real.sqrt ε)
  have hr : 0 < r := by dsimp [r]; positivity
  have heq : ε = r ^ 4 := by
    have h₁ : r ^ 2 = Real.sqrt ε := Real.sq_sqrt (Real.sqrt_nonneg ε)
    calc
      ε = (Real.sqrt ε) ^ 2 := (Real.sq_sqrt he.le).symm
      _ = (r ^ 2) ^ 2 := by rw [h₁]
      _ = r ^ 4 := by ring
  have hru : r ≤ u := by
    by_contra! h
    have hh := pow_le_pow_left₀ hu.le h.le 4
    rw [← heq] at hh
    linarith
  have hr1 : r ≤ 1 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h.le 4
    rw [← heq] at hh
    norm_num at hh
    linarith
  refine ⟨he8, r, hr, hr1, heq, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hK).mp hru

private lemma qs_geometry {Λ ε r t t₁ t' : ℝ} (hΛ : 1 ≤ Λ)
    (he : 0 < ε) (he8 : ε < 1 / 8) (hr : 0 < r) (heq : ε = r ^ 4)
    (ht₁ : t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8))
    (ht' : t' ∈ Icc (t - ε⁻¹) t) :
    t₁ < t' ∧ t' - t₁ ≤ Λ / r ^ 8 := by
  have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg he.le]
    norm_num
  rw [hpow] at ht₁
  have hgap : ε⁻¹ < Λ * (ε ^ 2)⁻¹ / 8 := by
    have hh : 8 * ε < Λ := by linarith
    field_simp
    <;> nlinarith
  have hΛ0 : 0 < Λ := by linarith
  constructor
  · linarith [ht₁.2, ht'.1]
  · have heq' : Λ / r ^ 8 = Λ * (ε ^ 2)⁻¹ := by
      rw [heq, div_eq_mul_inv]
      ring_nf
    rw [heq']
    have hn : 0 ≤ Λ * (ε ^ 2)⁻¹ := by positivity
    linarith [ht₁.1, ht'.2]

/-- **Lemma 6.10:** small integrals with the weight `ψ` over a time interval of the length `Λ ε⁻²`. Here no fluid occurs. -/
theorem quiet_small {Ds A : ℝ} (hD : 0 < Ds) (hA : 1 ≤ A) : ∃ κ > (0 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ η > (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
    ∀ t : ℝ, ∀ t₁ ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 4) (t - Λ * ε ^ (-2 : ℝ) / 8), ∀ t' ∈ Icc (t - ε⁻¹) t, ∀ (bs y₀ : ℝ) (β ψ q : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc t₁ t' ×ˢ univ) → (∀ s ∈ Icc t₁ t', ∀ y, |β s y| ≤ κ) → BackDensity Ds bs t₁ t' y₀ β ψ →
      ∫ s in t₁..t', ∫ y, ψ s y * β s y ^ 2 ≤ A → Measurable (Function.uncurry q) →
        (((∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤ ENNReal.ofReal (A * ε ^ 4)) ∨
            (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤ ENNReal.ofReal (A * Λ * ε ^ 3)) →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤ ENNReal.ofReal (η * ε) ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * |q s y|)) ≤ ENNReal.ofReal η ∧
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (ψ s y * q s y ^ 2)) ≤ ENNReal.ofReal (η * ε)) ∧
        ((∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤ ENNReal.ofReal (A * ε ^ 2)) →
          (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (|dy ψ s y| * |q s y|)) ≤ ENNReal.ofReal η) := by
  obtain ⟨κ, hκ, C, hC, hback⟩ := backDensity_bounds hD
  refine ⟨κ, hκ, ?_⟩
  intro Λ hΛ η hη
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have hΛ0 : 0 < Λ := by linarith
  let B := 2 * C * (1 + A) * (1 + 16 * Λ)
  let E := A * (B + Λ) + C * A * Λ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE₁ : A * (B + Λ) ≤ E := le_add_of_nonneg_right (by positivity)
  have hE₂ : C * A * Λ ≤ E := le_add_of_nonneg_left (by positivity)
  obtain ⟨ε₀, hε₀, hscale⟩ := qs_scale hB hΛ hE hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε t t₁ ht₁ t' ht' bs y₀ β ψ q hβ hβb hp he _hqmeas
  obtain ⟨he8, r, hr, hr1, heq, hsmall⟩ := hscale ε hε
  obtain ⟨hab, hlen⟩ := qs_geometry hΛ hε.1 he8 hr heq ht₁ ht'
  obtain ⟨hb, hd⟩ := hback bs t₁ t' y₀ A β ψ hab hβ hβb hp he hA0.le
  obtain ⟨hg, hG⟩ := qs_total_cost hp hab.le hC hA hΛ hr hr1 hlen hb hd
  change (∫ s in Icc t₁ t', qsCost ψ s) ≤ B / r at hG
  have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
  constructor
  · intro hq
    have hq' :
        (∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
          ENNReal.ofReal (A * ε ^ 2 * r ^ 8)) ∨
        (∫⁻ s in Icc t₁ t', ∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
          ENNReal.ofReal (A * Λ * ε ^ 2 * r ^ 3) := by
      rcases hq with hq | hq
      · left
        intro s hs
        have hh : A * ε ^ 4 = A * ε ^ 2 * r ^ 8 := by rw [heq]; ring
        rw [← hh]
        exact hq s hs
      · right
        apply hq.trans
        apply ENNReal.ofReal_le_ofReal
        have hh : ε ≤ r ^ 3 := by
          rw [heq]
          exact pow_le_pow_of_le_one hr.le hr1 (by decide)
        calc
          _ = A * Λ * ε ^ 2 * ε := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    obtain ⟨h₁, h₂⟩ := qs_estimates hp hb hab.le hC0.le hA0.le hΛ0.le hB hE
      hε.1 hr hr1 hlen hE₁ hE₂ hsmall hg hG hq'
    exact ⟨h₁, h₂ heq⟩
  · intro hq
    have hq' : ∀ s ∈ Icc t₁ t', (∫⁻ y, ENNReal.ofReal (q s y ^ 2)) ≤
        ENNReal.ofReal (A * (1 : ℝ) ^ 2 * r ^ 8) := by
      intro s hs
      have hh : A * ε ^ 2 = A * (1 : ℝ) ^ 2 * r ^ 8 := by rw [heq]; ring
      rw [← hh]
      exact hq s hs
    have hh := (qs_estimates (q := q) (θ := 1) hp hb hab.le hC0.le hA0.le hΛ0.le
      hB hE zero_lt_one hr hr1 hlen hE₁ hE₂ hsmall hg hG (Or.inl hq')).1
    simpa only [mul_one] using hh

end DiffusionWaves
