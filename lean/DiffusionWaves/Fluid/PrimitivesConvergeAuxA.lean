-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateLinear

public import DiffusionWaves.Fluid.LateCross

public import Mathlib

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

noncomputable def lsqMass (T t : ℝ) (f : ℝ → ℝ → ℝ) : ENNReal :=
  ∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (f s y)

noncomputable def lsqVal (T t : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ s in Icc T t, ∫ y, f s y

def lsqInt (T t : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc T t, Integrable (f s) volume) ∧
    Integrable (fun s => ∫ y, f s y) (volume.restrict (Icc T t))

lemma lsq_mass_eq {T t : ℝ} {f : ℝ → ℝ → ℝ}
    (hi : lsqInt T t f) (hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ f s y) :
    lsqMass T t f = ENNReal.ofReal (lsqVal T t f) := by
  have h : 0 ≤ᵐ[volume.restrict (Icc T t)] (fun s => ∫ y, f s y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact integral_nonneg (hn s hs)
  unfold lsqMass lsqVal
  rw [ofReal_integral_eq_lintegral_ofReal hi.2 h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ofReal_integral_eq_lintegral_ofReal (hi.1 s hs)
    (ae_of_all _ (hn s hs))).symm

lemma lsq_val_nonneg {T t : ℝ} {f : ℝ → ℝ → ℝ}
    (hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ f s y) : 0 ≤ lsqVal T t f := by
  unfold lsqVal
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact integral_nonneg (hn s hs)

lemma lsq_integral_upper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · let g : α → ℝ := fun x => (‖f x‖ + f x) * (1 / 2 : ℝ)
    have hg : Integrable g μ := (hi.norm.add hi).mul_const _
    have hn (x : α) : 0 ≤ g x := by
      unfold g
      rw [Real.norm_eq_abs]
      linarith [neg_le_abs (f x)]
    have hle (x : α) : f x ≤ g x := by
      unfold g
      rw [Real.norm_eq_abs]
      linarith [le_abs_self (f x)]
    calc
      _ ≤ ENNReal.ofReal (∫ x, g x ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hi hg hle)
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hn)
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ((‖f x‖ + f x) * (1 / 2 : ℝ)) ≤ ENNReal.ofReal (f x)
        rw [Real.norm_eq_abs]
        rcases le_total 0 (f x) with h | h
        · rw [abs_of_nonneg h, show (f x + f x) * (1 / 2 : ℝ) = f x by ring]
        · rw [abs_of_nonpos h, neg_add_cancel, zero_mul, ENNReal.ofReal_zero]
          exact bot_le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

lemma lsq_val_le {T t B : ℝ} {f g : ℝ → ℝ → ℝ}
    (hB : 0 ≤ B) (hfg : ∀ s ∈ Icc T t, ∀ y, f s y ≤ g s y)
    (hg : lsqMass T t g ≤ ENNReal.ofReal B) : lsqVal T t f ≤ B := by
  have h : ENNReal.ofReal (lsqVal T t f) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hg
    unfold lsqVal lsqMass
    calc
      _ ≤ ∫⁻ s in Icc T t, ENNReal.ofReal (∫ y, f s y) :=
        lsq_integral_upper _
      _ ≤ ∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (g s y) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        calc
          _ ≤ ∫⁻ y, ENNReal.ofReal (f s y) :=
            lsq_integral_upper _
          _ ≤ _ := lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hfg s hs y)
  by_cases hf : 0 ≤ lsqVal T t f
  · have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal hf, ENNReal.toReal_ofReal hB] at hh
  · exact (le_of_not_ge hf).trans hB

lemma lsq_weighted_int {Ds bs T t y₀ M : ℝ}
    {β ψ f : ℝ → ℝ → ℝ} (htt : T < t)
    (hψ : BackDensity Ds bs T t y₀ β ψ)
    (hf : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ M) :
    lsqInt T t (fun s y => ψ s y * f s y) := by
  have hc : ContinuousOn (fun x : ℝ × ℝ => ψ x.1 x.2 * f x.1 x.2)
      (Icc T t ×ˢ univ) := hψ.smooth.continuousOn.mul hf
  have hbound (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      ‖ψ s y * f s y‖ ≤ ψ s y * M := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos s hs y)]
    exact mul_le_mul_of_nonneg_left (hb s hs y) (hψ.pos s hs y).le
  have hi (s : ℝ) (hs : s ∈ Icc T t) :
      Integrable (fun y => ψ s y * f s y) volume := by
    have hk : Continuous (fun y : ℝ => (s, y)) := by fun_prop
    have hcs : Continuous (fun y => ψ s y * f s y) :=
      hc.comp_continuous hk (fun _ => ⟨hs, mem_univ _⟩)
    exact ((hψ.mass s hs).1.mul_const M).mono' hcs.aestronglyMeasurable
      (ae_of_all _ (hbound s hs))
  refine ⟨hi, ?_⟩
  let r : ℝ → ℝ := fun s => max T (min t s)
  have hr : Continuous r := by
    unfold r
    fun_prop
  have hrmem (s : ℝ) : r s ∈ Icc T t :=
    ⟨le_max_left _ _, max_le htt.le (min_le_left _ _)⟩
  have hrc : Continuous (fun x : ℝ × ℝ => (r x.1, x.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  have hcc : Continuous (fun x : ℝ × ℝ => ψ (r x.1) x.2 * f (r x.1) x.2) :=
    hc.comp_continuous hrc (fun x => ⟨hrmem x.1, mem_univ _⟩)
  have hm : StronglyMeasurable (fun s => ∫ y, ψ (r s) y * f (r s) y) := by
    first
    | exact hcc.stronglyMeasurable.integral_prod_right
    | exact hcc.stronglyMeasurable.integral_prod_right'
  have hmeas : AEStronglyMeasurable (fun s => ∫ y, ψ s y * f s y)
      (volume.restrict (Icc T t)) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hrs : r s = s := by
      simp [r, min_eq_right hs.2, max_eq_right hs.1]
    rw [hrs]
  have hconst : Integrable (fun _ : ℝ => M) (volume.restrict (Icc T t)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc
    ‖∫ y, ψ s y * f s y‖ ≤ ∫ y, ‖ψ s y * f s y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, ψ s y * M :=
      integral_mono (hi s hs).norm ((hψ.mass s hs).1.mul_const M) (hbound s hs)
    _ = M := by rw [integral_mul_const, (hψ.mass s hs).2, one_mul]

lemma lsq_val_combine {T t : ℝ} {f g r : ℝ → ℝ → ℝ}
    (hf : lsqInt T t f) (hg : lsqInt T t g) (hr : lsqInt T t r) (a : ℝ) :
    a * (lsqVal T t f + lsqVal T t g) - lsqVal T t r =
      lsqVal T t (fun s y => a * (f s y + g s y) - r s y) := by
  have hi : Integrable
      (fun s => a * ((∫ y, f s y) + ∫ y, g s y)) (volume.restrict (Icc T t)) :=
    (hf.2.add hg.2).const_mul a
  unfold lsqVal
  rw [← integral_add hf.2 hg.2, ← integral_const_mul, ← integral_sub hi hr.2]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hi' : Integrable (fun y => a * (f s y + g s y)) volume :=
    ((hf.1 s hs).add (hg.1 s hs)).const_mul a
  rw [integral_sub hi' (hr.1 s hs), integral_const_mul,
    integral_add (hf.1 s hs) (hg.1 s hs)]

lemma lsq_comparison {T t B R H : ℝ} {f g r j : ℝ → ℝ → ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hf : lsqInt T t f) (hg : lsqInt T t g) (hr : lsqInt T t r)
    (hp : ∀ s ∈ Icc T t, ∀ y, f s y + g s y ≤ B * (r s y + j s y))
    (hr' : lsqMass T t r ≤ ENNReal.ofReal R)
    (hj : lsqMass T t j ≤ ENNReal.ofReal H) :
    lsqVal T t f + lsqVal T t g ≤ B * (R + H) := by
  have hrv : lsqVal T t r ≤ R :=
    lsq_val_le hR (fun _ _ _ => le_rfl) hr'
  have h : B⁻¹ * (lsqVal T t f + lsqVal T t g) - lsqVal T t r ≤ H := by
    rw [lsq_val_combine hf hg hr]
    refine lsq_val_le hH ?_ hj
    intro s hs y
    calc
      B⁻¹ * (f s y + g s y) - r s y ≤
          B⁻¹ * (B * (r s y + j s y)) - r s y :=
        sub_le_sub (mul_le_mul_of_nonneg_left (hp s hs y) (by positivity)) le_rfl
      _ = j s y := by rw [inv_mul_cancel_left₀ hB.ne']; ring
  have hh : B⁻¹ * (lsqVal T t f + lsqVal T t g) ≤ R + H := by linarith
  exact (inv_mul_le_iff₀ hB).mp hh

lemma lsq_absorb (B : ℝ) (hB : 1 ≤ B) :
    ∃ D ≥ (1 : ℝ), ∀ x ≥ (0 : ℝ), B * (1 + x) ^ (3 / 4 : ℝ) ≤ x / 2 + D := by
  have hB0 : 0 < B := by linarith
  refine ⟨1 + B * (2 * B) ^ 3, by nlinarith [show 0 ≤ B * (2 * B) ^ 3 by positivity], ?_⟩
  intro x hx
  let r := (1 + x) ^ (1 / 4 : ℝ)
  have hpos : 0 ≤ 1 + x := by linarith
  have hr : 0 ≤ r := Real.rpow_nonneg hpos _
  have hpow (n : ℕ) : r ^ n = (1 + x) ^ ((1 / 4 : ℝ) * n) := by
    rw [Real.rpow_mul hpos, Real.rpow_natCast]
  have h3 : r ^ 3 = (1 + x) ^ (3 / 4 : ℝ) := by
    rw [hpow]
    norm_num
  have h4 : r ^ 4 = 1 + x := by
    rw [hpow]
    norm_num
  rw [← h3]
  rcases le_total r (2 * B) with h | h
  · have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 3) hB0.le
    linarith
  · have hp := mul_le_mul_of_nonneg_right h (pow_nonneg hr 3)
    have hn : 0 ≤ B * (2 * B) ^ 3 := by positivity
    nlinarith

lemma lsq_D_pos (P : FluidPar) : 0 < P.D := by
  unfold FluidPar.D
  have hγ : 0 < P.γ - 1 := sub_pos.mpr P.one_lt_γ
  have hμ := P.μ₁_pos
  have hα := P.α_pos
  positivity

lemma lsq_J_nonneg {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    0 ≤ Jst s y := by
  refine le_trans ?_ (hF.J_le s hs y)
  unfold Flow.absDU Flow.absDR
  positivity

lemma lsq_U_nonneg (F : Flow) (s y : ℝ) : 0 ≤ F.absU s y := by
  unfold Flow.absU
  positivity

lemma lsq_small (P : FluidPar) (C δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ T₀ ≥ (1 : ℝ), ∀ (T : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ),
      T₀ ≤ T → LateFlow P C T F Jst →
      ∀ s ≥ T, ∀ y, F.absU s y ≤ δ ∧ |F.betaW P s y| ≤ κ := by
  let b : ℝ × ℝ → ℝ := fun x =>
    P.sound x.1 * (1 + Real.exp (-(x.2 / P.cp))) / 2 - Real.sqrt P.γ
  have hc : ContinuousAt b (1, 0) := by
    unfold b FluidPar.sound
    fun_prop (disch := norm_num)
  have hb : b (1, 0) = 0 := by
    simp [b, FluidPar.sound]
    <;> ring
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp hc κ hκ
  have ht : Tendsto (fun s : ℝ => C * s ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul C
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (lt_min hδ hε)))
  refine ⟨max 1 T₁, le_max_left _ _, ?_⟩
  intro T F Jst hT hF s hs y
  have hst : T₁ ≤ s := (le_max_right 1 T₁).trans (hT.trans hs)
  have hsize := hF.size s hs y
  have hj := lsq_J_nonneg hF hs y
  have hu : F.absU s y < min δ ε :=
    lt_of_le_of_lt (le_trans (le_add_of_nonneg_right hj) hsize) (hT₁ s hst)
  refine ⟨(lt_min_iff.mp hu).1.le, ?_⟩
  have hu' := (lt_min_iff.mp hu).2
  have hd : dist (F.p s y, F.S s y) ((1, 0) : ℝ × ℝ) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    change max |F.p s y - 1| |F.S s y| < ε
    unfold Flow.absU Flow.p' at hu'
    apply max_lt
    · linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    · linarith [abs_nonneg (F.p s y - 1), abs_nonneg (F.u s y),
        abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have h := he hd
  rw [hb, Real.dist_eq, sub_zero] at h
  exact h.le

lemma lsq_slab {T t : ℝ} :
    Icc T t ×ˢ (univ : Set ℝ) ⊆ Ioi (T - 1) ×ˢ univ := by
  intro x hx
  exact ⟨show T - 1 < x.1 by linarith [hx.1.1], mem_univ _⟩

lemma lsq_beta_smooth {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst β : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hβ : (β = fun _ _ => 0) ∨ β = F.betaW P) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Ioi (T - 1) ×ˢ univ) := by
  rcases hβ with rfl | rfl
  · exact contDiffOn_const
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F.p)
      (Ioi (T - 1) ×ˢ univ) := by
    have he : Function.uncurry F.p =
        fun x : ℝ × ℝ => Function.uncurry F.p' x + 1 := by
      funext x
      simp [Function.uncurry, Flow.p']
    rw [he]
    exact hF.solves.tame_p.1.add contDiffOn_const
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ => F.p x.1 x.2 ^ ((P.γ + 1) / (2 * P.γ)))
      (Ioi (T - 1) ×ˢ univ) :=
    hp.rpow contDiffOn_const (fun x hx => (hF.solves.p_pos x.1 hx.1 x.2).ne')
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => F.S x.1 x.2)
      (Ioi (T - 1) ×ˢ univ) := hF.solves.tame_S.1
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ =>
    Real.sqrt P.γ * (F.p x.1 x.2 ^ ((P.γ + 1) / (2 * P.γ))) *
      (1 + Real.exp (-(F.S x.1 x.2 / P.cp))) / 2 - Real.sqrt P.γ) _
  exact (((contDiffOn_const.mul hpow).mul
    (contDiffOn_const.add (hS.div_const P.cp).neg.exp)).div_const 2).sub contDiffOn_const

lemma lsq_partial_form {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ))
    (s : ℝ) (hs : s ∈ I) (y : ℝ) :
    HasDerivAt (fun r => k r y)
      (fderiv ℝ (Function.uncurry k) (s, y) (1, 0)) s ∧
    HasDerivAt (k s)
      (fderiv ℝ (Function.uncurry k) (s, y) (0, 1)) y := by
  have hmem : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hd := ((hk.contDiffAt ((ho.prod isOpen_univ).mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt
  have ht : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hy : HasDerivAt (fun r : ℝ => (s, r)) (0, 1) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  constructor
  · first
    | exact hd.comp_hasDerivAt s ht
    | exact hd.comp_hasDerivAt ht
  · first
    | exact hd.comp_hasDerivAt y hy
    | exact hd.comp_hasDerivAt hy

lemma lsq_partial_smooth {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dt k)) (I ×ˢ univ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy k)) (I ×ˢ univ) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry k))
      (I ×ˢ univ) :=
    hk.fderiv_of_isOpen (ho.prod isOpen_univ) (by simp)
  constructor
  · have hc : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => fderiv ℝ (Function.uncurry k) x (1, 0)) (I ×ˢ univ) :=
      hd.clm_apply contDiffOn_const
    refine hc.congr ?_
    intro x hx
    exact (lsq_partial_form ho hk x.1 hx.1 x.2).1.deriv
  · have hc : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => fderiv ℝ (Function.uncurry k) x (0, 1)) (I ×ˢ univ) :=
      hd.clm_apply contDiffOn_const
    refine hc.congr ?_
    intro x hx
    exact (lsq_partial_form ho hk x.1 hx.1 x.2).2.deriv

lemma lsq_partial_comm {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I ×ˢ univ))
    (s : ℝ) (hs : s ∈ I) (y : ℝ) :
    dy (dt k) s y = dt (dy k) s y := by
  let L := fderiv ℝ (Function.uncurry k)
  have hmem : (s, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
  have hn := (ho.prod isOpen_univ).mem_nhds hmem
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) L (I ×ˢ univ) :=
    hk.fderiv_of_isOpen (ho.prod isOpen_univ) (by simp)
  have hd := ((hc.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have ht : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hy : HasDerivAt (fun r : ℝ => (s, r)) (0, 1) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have hLt : HasDerivAt (fun r => L (r, y)) (fderiv ℝ L (s, y) (1, 0)) s := by
    first
    | exact hd.comp_hasDerivAt s ht
    | exact hd.comp_hasDerivAt ht
  have hLy : HasDerivAt (fun r => L (s, r)) (fderiv ℝ L (s, y) (0, 1)) y := by
    first
    | exact hd.comp_hasDerivAt y hy
    | exact hd.comp_hasDerivAt hy
  have h₁ : HasDerivAt (dt k s) (fderiv ℝ L (s, y) (0, 1) (1, 0)) y := by
    have ha : HasDerivAt (fun r => L (s, r) (1, 0))
        (fderiv ℝ L (s, y) (0, 1) (1, 0)) y := by
      simpa using hLy.clm_apply (hasDerivAt_const y ((1, 0) : ℝ × ℝ))
    apply ha.congr_of_eventuallyEq
    exact Eventually.of_forall fun r => (lsq_partial_form ho hk s hs r).1.deriv
  have h₂ : HasDerivAt (fun r => dy k r y)
      (fderiv ℝ L (s, y) (1, 0) (0, 1)) s := by
    have ha : HasDerivAt (fun r => L (r, y) (0, 1))
        (fderiv ℝ L (s, y) (1, 0) (0, 1)) s := by
      simpa using hLt.clm_apply (hasDerivAt_const s ((0, 1) : ℝ × ℝ))
    apply ha.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hs] with r hr
    exact (lsq_partial_form ho hk r hr y).2.deriv
  have hsym := (hk.contDiffAt hn).isSymmSndFDerivAt (by simp)
  unfold dy dt
  exact h₁.deriv.trans ((hsym (0, 1) (1, 0)).trans h₂.deriv.symm)

lemma lsq_jet_smooth {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I) (hk : Tame I k) (m j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dt^[m] (dy^[j] k))) (I ×ˢ univ) := by
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy^[j] k)) (I ×ˢ univ) := by
    induction j with
    | zero => exact hk.1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (lsq_partial_smooth ho ih).2
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (lsq_partial_smooth ho ih).1

lemma lsq_jet_comm {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I) (hk : Tame I k) (m j : ℕ) :
    ∀ s ∈ I, ∀ y, dy (dt^[m] (dy^[j] k)) s y = (dt^[m] (dy^[j + 1] k)) s y := by
  induction m with
  | zero =>
    intro s hs y
    rw [Function.iterate_succ_apply']
    rfl
  | succ m ih =>
    intro s hs y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      lsq_partial_comm ho (lsq_jet_smooth ho hk m j) s hs y]
    unfold dt
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [ho.mem_nhds hs] with r hr
    exact ih r hr y

lemma lsq_mixed_deriv {I : Set ℝ} {k : ℝ → ℝ → ℝ}
    (ho : IsOpen I) (hk : Tame I k) (m j : ℕ) (s : ℝ) (hs : s ∈ I) (y : ℝ) :
    HasDerivAt (fun r => (dt^[m] (dy^[j] k)) r y)
      ((dt^[m + 1] (dy^[j] k)) s y) s ∧
    HasDerivAt ((dt^[m] (dy^[j] k)) s)
      ((dt^[m] (dy^[j + 1] k)) s y) y := by
  obtain ⟨ht, hy⟩ := lsq_partial_form ho (lsq_jet_smooth ho hk m j) s hs y
  constructor
  · rw [Function.iterate_succ_apply']
    exact ht.differentiableAt.hasDerivAt
  · rw [← lsq_jet_comm ho hk m j s hs y]
    exact hy.differentiableAt.hasDerivAt

lemma lsq_spatial_bound {f g : ℝ → ℝ} {C D : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hi : Integrable (fun x => f x ^ 2) volume)
    (hj : Integrable (fun x => g x ^ 2) volume)
    (hf₂ : (∫ x, f x ^ 2) ≤ C) (hg₂ : (∫ x, g x ^ 2) ≤ D) :
    ∀ x, |f x| ≤ 2 + C + D := by
  have hsq {k : ℝ → ℝ} (hk : Integrable (fun z => k z ^ 2) volume)
      {a b : ℝ} (hab : a ≤ b) :
      (∫ z in a..b, k z ^ 2) ≤ ∫ z, k z ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hk (ae_of_all _ fun z => sq_nonneg (k z))
  intro x
  have hx : x ≤ x + 1 := by linarith
  have hpoint (z : ℝ) (hz : z ∈ Icc x (x + 1)) :
      |f x| - (2 + D) ≤ f z ^ 2 := by
    have he : (∫ r in x..z, g r) = f z - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hd r) (hg.intervalIntegrable x z)
    have hn : |f z - f x| ≤ ∫ r in x..z, ‖g r‖ := by
      rw [← he, ← Real.norm_eq_abs, intervalIntegral.integral_of_le hz.1,
        intervalIntegral.integral_of_le hz.1]
      exact norm_integral_le_integral_norm _
    have hu : (∫ r in x..z, ‖g r‖) ≤ ∫ r in x..z, (1 + g r ^ 2) := by
      refine intervalIntegral.integral_mono_on hz.1
        (hg.norm.intervalIntegrable x z)
        (intervalIntegrable_const.add hj.intervalIntegrable) ?_
      intro r hr
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|g r| - 1), sq_abs (g r)]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      hj.intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul] at hu
    have hgz := (hsq hj hz.1).trans hg₂
    have hab : |f z - f x| ≤ 1 + D := by linarith [hz.2]
    have htri := abs_sub_le (f x) (f z) 0
    rw [sub_zero, sub_zero, abs_sub_comm (f x) (f z)] at htri
    have hfz : |f z| ≤ 1 + f z ^ 2 := by
      nlinarith [sq_nonneg (|f z| - 1), sq_abs (f z)]
    linarith
  have hm : (∫ _r in x..x + 1, (|f x| - (2 + D))) ≤
      ∫ r in x..x + 1, f r ^ 2 :=
    intervalIntegral.integral_mono_on hx intervalIntegrable_const
      hi.intervalIntegrable hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [(hsq hi hx).trans hf₂]

lemma lsq_tame_bound {T t : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : Tame (Ioi (T - 1)) k) (m j : ℕ) :
    ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |(dt^[m] (dy^[j] k)) s y| ≤ B := by
  have hsub : Icc T t ⊆ Ioi (T - 1) := by
    intro s hs
    exact show T - 1 < s by linarith [hs.1]
  obtain ⟨C, hc⟩ := hk.2 m j (Icc T t) hsub isCompact_Icc
  obtain ⟨D, hd⟩ := hk.2 m (j + 1) (Icc T t) hsub isCompact_Icc
  refine ⟨2 + C + D, ?_⟩
  intro s hs
  have hg : Continuous ((dt^[m] (dy^[j + 1] k)) s) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (lsq_mixed_deriv isOpen_Ioi hk m (j + 1) s (hsub hs) y).2.continuousAt
  exact lsq_spatial_bound
    (fun y => (lsq_mixed_deriv isOpen_Ioi hk m j s (hsub hs) y).2)
    hg (hc s hs).1 (hd s hs).1 (hc s hs).2 (hd s hs).2

inductive lsqAlg (P : FluidPar) (T : ℝ) (F : Flow) :
    (ℝ → ℝ → ℝ) → Prop where
  | const (a : ℝ) : lsqAlg P T F (fun _ _ => a)
  | jet (k : ℝ → ℝ → ℝ) (hk : Tame (Ioi (T - 1)) k) (m j : ℕ) :
      lsqAlg P T F (dt^[m] (dy^[j] k))
  | power (a : ℝ) : lsqAlg P T F (fun s y => F.p s y ^ a)
  | expo (a : ℝ) : lsqAlg P T F (fun s y => Real.exp (a * F.S s y))
  | add {f g : ℝ → ℝ → ℝ} (hf : lsqAlg P T F f) (hg : lsqAlg P T F g) :
      lsqAlg P T F (fun s y => f s y + g s y)
  | mul {f g : ℝ → ℝ → ℝ} (hf : lsqAlg P T F f) (hg : lsqAlg P T F g) :
      lsqAlg P T F (fun s y => f s y * g s y)
  | congr {f g : ℝ → ℝ → ℝ} (hf : lsqAlg P T F f)
      (he : ∀ s ∈ Ioi (T - 1), ∀ y, g s y = f s y) : lsqAlg P T F g

lemma lsq_alg_bound {P : FluidPar} {T t : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hsmall : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hf : lsqAlg P T F f) :
    ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ B := by
  have hrange (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      F.p s y ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧
      F.S s y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    have hu := hsmall s hs y
    unfold Flow.absU Flow.p' at hu
    have hp : |F.p s y - 1| ≤ 1 / 2 := by
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    have hS : |F.S s y| ≤ 1 / 2 := by
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.p s y - 1)]
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
    exact ⟨⟨by linarith, by linarith⟩, abs_le.mp hS⟩
  induction hf with
  | const a => exact ⟨|a|, fun _ _ _ => le_rfl⟩
  | jet k hk m j => exact lsq_tame_bound hk m j
  | power a =>
    have hc : ContinuousOn (fun x : ℝ => x ^ a) (Icc (1 / 2 : ℝ) (3 / 2)) := by
      refine continuousOn_id.rpow continuousOn_const ?_
      intro x hx
      exact Or.inl (show x ≠ 0 by linarith [hx.1])
    obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨B, ?_⟩
    intro s hs y
    simpa only [Real.norm_eq_abs] using hb (F.p s y) (hrange s hs y).1
  | expo a =>
    have hc : ContinuousOn (fun x : ℝ => Real.exp (a * x))
        (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
    obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨B, ?_⟩
    intro s hs y
    simpa only [Real.norm_eq_abs] using hb (F.S s y) (hrange s hs y).2
  | add hf hg ih ig =>
    obtain ⟨B, hb⟩ := ih
    obtain ⟨D, hd⟩ := ig
    exact ⟨B + D, fun s hs y =>
      (abs_add_le _ _).trans (add_le_add (hb s hs y) (hd s hs y))⟩
  | mul hf hg ih ig =>
    obtain ⟨B, hb⟩ := ih
    obtain ⟨D, hd⟩ := ig
    refine ⟨B * D, ?_⟩
    intro s hs y
    rw [abs_mul]
    exact mul_le_mul (hb s hs y) (hd s hs y) (abs_nonneg _)
      ((abs_nonneg _).trans (hb s hs y))
  | congr hf he ih =>
    obtain ⟨B, hb⟩ := ih
    refine ⟨B, ?_⟩
    intro s hs y
    rw [he s (show T - 1 < s by linarith [hs.1]) y]
    exact hb s hs y

lemma lsq_alg_deriv {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) :
    ∃ g h, lsqAlg P T F g ∧ lsqAlg P T F h ∧
      ∀ s ∈ Ioi (T - 1), ∀ y,
        HasDerivAt (fun r => f r y) (g s y) s ∧ HasDerivAt (f s) (h s y) y := by
  induction hf with
  | const a =>
    exact ⟨_, _, .const 0, .const 0, fun s _ y =>
      ⟨hasDerivAt_const s a, hasDerivAt_const y a⟩⟩
  | jet k hk m j =>
    exact ⟨_, _, .jet k hk (m + 1) j, .jet k hk m (j + 1),
      lsq_mixed_deriv isOpen_Ioi hk m j⟩
  | power a =>
    have ht : lsqAlg P T F (dt F.p') := .jet F.p' hF.tame_p 1 0
    have hy : lsqAlg P T F (dy F.p') := .jet F.p' hF.tame_p 0 1
    have ha : lsqAlg P T F (fun s y => a * F.p s y ^ (a - 1)) :=
      .mul (.const a) (.power (a - 1))
    refine ⟨_, _, .mul ha ht, .mul ha hy, ?_⟩
    intro s hs y
    have hd := lsq_mixed_deriv isOpen_Ioi hF.tame_p 0 0 s hs y
    have ht' : HasDerivAt (fun r => F.p r y) (dt F.p' s y) s := by
      have hh : HasDerivAt (fun r => F.p' r y) (dt F.p' s y) s := hd.1
      simpa only [Flow.p', sub_add_cancel] using hh.add_const 1
    have hy' : HasDerivAt (F.p s) (dy F.p' s y) y := by
      have hh : HasDerivAt (F.p' s) (dy F.p' s y) y := hd.2
      simpa only [Flow.p', sub_add_cancel] using hh.add_const 1
    have hn : F.p s y ≠ 0 ∨ 1 ≤ a := Or.inl (hF.p_pos s hs y).ne'
    constructor
    · convert ht'.rpow_const hn using 1 <;> ring
    · convert hy'.rpow_const hn using 1 <;> ring
  | expo a =>
    have ht : lsqAlg P T F (dt F.S) := .jet F.S hF.tame_S 1 0
    have hy : lsqAlg P T F (dy F.S) := .jet F.S hF.tame_S 0 1
    refine ⟨_, _, .mul (.expo a) (.mul (.const a) ht),
      .mul (.expo a) (.mul (.const a) hy), ?_⟩
    intro s hs y
    have hd := lsq_mixed_deriv isOpen_Ioi hF.tame_S 0 0 s hs y
    have ht' : HasDerivAt (fun r => F.S r y) (dt F.S s y) s := hd.1
    have hy' : HasDerivAt (F.S s) (dy F.S s y) y := hd.2
    constructor
    · convert (ht'.const_mul a).exp using 1 <;> ring
    · convert (hy'.const_mul a).exp using 1 <;> ring
  | add hf hg ih ig =>
    obtain ⟨a, b, ha, hb, hd⟩ := ih
    obtain ⟨c, d, hc, hD, he⟩ := ig
    refine ⟨_, _, .add ha hc, .add hb hD, ?_⟩
    intro s hs y
    exact ⟨(hd s hs y).1.add (he s hs y).1, (hd s hs y).2.add (he s hs y).2⟩
  | mul hf hg ih ig =>
    obtain ⟨a, b, ha, hb, hd⟩ := ih
    obtain ⟨c, d, hc, hD, he⟩ := ig
    refine ⟨_, _, .add (.mul ha hg) (.mul hf hc),
      .add (.mul hb hg) (.mul hf hD), ?_⟩
    intro s hs y
    exact ⟨(hd s hs y).1.mul (he s hs y).1, (hd s hs y).2.mul (he s hs y).2⟩
  | congr hf he ih =>
    obtain ⟨a, b, ha, hb, hd⟩ := ih
    refine ⟨a, b, ha, hb, ?_⟩
    intro s hs y
    constructor
    · apply (hd s hs y).1.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
      exact he r hr y
    · apply (hd s hs y).2.congr_of_eventuallyEq
      exact Eventually.of_forall (he s hs)

lemma lsq_alg_closed {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) :
    lsqAlg P T F (dt f) ∧ lsqAlg P T F (dy f) := by
  obtain ⟨g, h, hg, hh, hd⟩ := lsq_alg_deriv hF hf
  exact ⟨.congr hg (fun s hs y => (hd s hs y).1.deriv),
    .congr hh (fun s hs y => (hd s hs y).2.deriv)⟩

lemma lsq_beta_derivatives {P : FluidPar} {C T t : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (htt : T < t)
    (hsmall : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2) :
    ∀ m j : ℕ, ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y,
      |(dt^[m] (dy^[j] (F.betaW P))) s y| ≤ B := by
  have hb : lsqAlg P T F (F.betaW P) := by
    have ha : lsqAlg P T F (fun s y =>
        Real.sqrt P.γ * F.p s y ^ ((P.γ + 1) / (2 * P.γ)) *
          (1 + Real.exp (-P.cp⁻¹ * F.S s y)) * (1 / 2) + -Real.sqrt P.γ) :=
      .add (.mul (.mul (.mul (.const _) (.power _))
        (.add (.const 1) (.expo _))) (.const _)) (.const _)
    refine .congr ha ?_
    intro s hs y
    unfold Flow.betaW FluidPar.sound
    rw [show -(F.S s y / P.cp) = -P.cp⁻¹ * F.S s y by ring]
    ring
  intro m j
  have hy : lsqAlg P T F (dy^[j] (F.betaW P)) := by
    induction j with
    | zero => exact hb
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (lsq_alg_closed hF.solves ih).2
  apply lsq_alg_bound (P := P) (F := F) hsmall
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (lsq_alg_closed hF.solves ih).1

lemma lsq_exists {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (htt : T < t)
    (hsmall : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hβ : (β = fun _ _ => 0) ∨ β = F.betaW P) :
    ∃ ψ, BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ := by
  refine exists_backDensity (lsq_D_pos P) htt isOpen_Ioi ?_
    (lsq_beta_smooth hF hβ) ?_
  · intro s hs
    exact show T - 1 < s by linarith [hs.1]
  · rcases hβ with rfl | rfl
    · intro m j
      let z : ℝ → ℝ → ℝ := fun _ _ => 0
      have hy : dy z = z := by
        funext s y
        simp [dy, z]
      have ht : dt z = z := by
        funext s y
        simp [dt, z]
      refine ⟨0, ?_⟩
      intro s hs y
      change |(dt^[m] (dy^[j] z)) s y| ≤ 0
      rw [Function.iterate_fixed hy j, Function.iterate_fixed ht m]
      simp [z]
    · exact lsq_beta_derivatives hF htt hsmall

noncomputable def lsqEnergy (F : Flow) (β ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ψ s y * (F.absU s y ^ 2 + β s y ^ 2)

noncomputable def lsqCross (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2

lemma lsq_energy_nonneg {P : FluidPar} {T t y₀ : ℝ} {F : Flow}
    {β ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    ∀ s ∈ Icc T t, ∀ y, 0 ≤ lsqEnergy F β ψ s y := by
  intro s hs y
  unfold lsqEnergy
  exact mul_nonneg (hψ.pos s hs y).le (by positivity)

lemma lsq_energy_int {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (htt : T < t)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    lsqInt T t (lsqEnergy F β ψ) := by
  have hp := (hF.solves.tame_p.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hv := (hF.solves.tame_u.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hw₁ := (hF.solves.tame_w₁.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hw₂ := (hF.solves.tame_w₂.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hS := (hF.solves.tame_S.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have ha : ContinuousOn (Function.uncurry F.absU) (Icc T t ×ˢ univ) :=
    (((hp.abs.add hv.abs).add hw₁.abs).add hw₂.abs).add hS.abs
  refine lsq_weighted_int (M := 2) (f := fun s y => F.absU s y ^ 2 + β s y ^ 2)
    htt hψ ((ha.pow 2).add (hβ.continuousOn.pow 2)) ?_
  intro s hs y
  rw [abs_of_nonneg (by positivity : 0 ≤ F.absU s y ^ 2 + β s y ^ 2)]
  have h₁ := pow_le_pow_left₀ (lsq_U_nonneg F s y) (hu s hs y) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg (β s y)) (hb s hs y) 2
  rw [sq_abs] at h₂
  linarith

lemma lsq_cross_int {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (htt : T < t)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    lsqInt T t (fun s y => ψ s y * min 1 (lsqCross P F s y)) := by
  have hp' := (hF.solves.tame_p.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hp : ContinuousOn (Function.uncurry F.p) (Icc T t ×ˢ univ) := by
    have he : Function.uncurry F.p =
        fun x : ℝ × ℝ => Function.uncurry F.p' x + 1 := by
      funext x
      simp [Function.uncurry, Flow.p']
    rw [he]
    exact hp'.add continuousOn_const
  have hv := (hF.solves.tame_u.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hw₁ := (hF.solves.tame_w₁.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hw₂ := (hF.solves.tame_w₂.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hS := (hF.solves.tame_S.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hpow : ContinuousOn
      (fun x : ℝ × ℝ => F.p x.1 x.2 ^ ((P.γ - 1) / (2 * P.γ)))
      (Icc T t ×ˢ univ) := by
    apply hp.rpow continuousOn_const
    intro x hx
    exact Or.inl (hF.solves.p_pos x.1 (lsq_slab hx).1 x.2).ne'
  have hr : ContinuousOn (Function.uncurry (F.rm P)) (Icc T t ×ˢ univ) :=
    hv.sub (continuousOn_const.mul (hpow.sub continuousOn_const))
  have hc : ContinuousOn (Function.uncurry (lsqCross P F)) (Icc T t ×ˢ univ) :=
    (((hr.pow 2).add (hS.pow 2)).add (hw₁.pow 2)).add (hw₂.pow 2)
  have hmin : ContinuousOn (fun x : ℝ × ℝ => min 1 (lsqCross P F x.1 x.2))
      (Icc T t ×ˢ univ) := by
    have h₁ : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Icc T t ×ˢ univ) :=
      continuousOn_const
    refine (((h₁.add hc).sub (h₁.sub hc).abs).div_const 2).congr ?_
    intro x hx
    change min 1 (lsqCross P F x.1 x.2) =
      (1 + lsqCross P F x.1 x.2 - |1 - lsqCross P F x.1 x.2|) / 2
    rcases le_total 1 (lsqCross P F x.1 x.2) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  refine lsq_weighted_int (M := 1) (f := fun s y => min 1 (lsqCross P F s y))
    htt hψ hmin ?_
  intro s hs y
  have hn : 0 ≤ lsqCross P F s y := by
    unfold lsqCross
    positivity
  rw [abs_of_nonneg (le_min zero_le_one hn)]
  exact min_le_left _ _

lemma lsq_e_le {P : FluidPar} {T t y₀ : ℝ} {F : Flow}
    {β ψ : ℝ → ℝ → ℝ} (htt : T < t)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hi : lsqInt T t (lsqEnergy F β ψ)) :
    (∫ s in T..t, ∫ y, ψ s y * β s y ^ 2) ≤ lsqVal T t (lsqEnergy F β ψ) := by
  have hn := lsq_energy_nonneg (F := F) hψ
  rw [intervalIntegral.integral_of_le htt.le, ← integral_Icc_eq_integral_Ioc]
  refine lsq_val_le (f := fun s y => ψ s y * β s y ^ 2)
    (g := lsqEnergy F β ψ) (lsq_val_nonneg hn) ?_ (lsq_mass_eq hi hn).le
  intro s hs y
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hψ.pos s hs y).le

def lsqChoice (P : FluidPar) (F : Flow) (d : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  (d = 1 ∧ β = fun _ _ => 0) ∨ (d = -1 ∧ β = F.betaW P)

lemma lsq_choice_beta {P : FluidPar} {F : Flow} {d : ℝ} {β : ℝ → ℝ → ℝ}
    (h : lsqChoice P F d β) : (β = fun _ _ => 0) ∨ β = F.betaW P := by
  rcases h with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

lemma lsq_choice_abs {P : FluidPar} {F : Flow} {d : ℝ} {β : ℝ → ℝ → ℝ}
    (h : lsqChoice P F d β) : |d| ≤ 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num

lemma lsq_choice_other {P : FluidPar} {F : Flow} {d : ℝ} {β : ℝ → ℝ → ℝ}
    (h : lsqChoice P F d β) : ∃ b, lsqChoice P F (-d) b := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨F.betaW P, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ _ => 0, Or.inl ⟨by norm_num, rfl⟩⟩

noncomputable def lsqA (P : FluidPar) : ℝ :=
  (P.D - P.μ₁) / Real.sqrt P.γ

noncomputable def lsqB (P : FluidPar) : ℝ :=
  -P.α / P.cp

noncomputable def lsqFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.μ₁ * dy F.u s y + F.Ru s y - F.p' s y +
    Real.sqrt P.γ / P.cp *
      (P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y) -
    Real.sqrt P.γ * F.u s y

noncomputable def lsqDrift (P : FluidPar) (F : Flow) (T t : ℝ) : ℝ :=
  ∫ s in T..t, lsqFlux P F s 0

/-- The local terms after adding `a u + b S` to the primitive. -/
noncomputable def lsqCore (P : FluidPar) (F : Flow)
    (β : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  P.μ₁ * dy F.u s y - F.p' s y +
    Real.sqrt P.γ / P.cp * (P.α * (dy F.S s y + dy F.p s y / F.p s y)) -
    Real.sqrt P.γ * F.u s y +
    (Real.sqrt P.γ + β s y) * F.z P 0 s y - P.D * dy (F.z P 0) s y -
    lsqA P * dy F.p s y +
    (Real.sqrt P.γ + β s y) * (lsqA P * dy F.u s y + lsqB P * dy F.S s y)

noncomputable def lsqFirst (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x = 0 then a else (f x - 1) / x

noncomputable def lsqSecond (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if x = 0 then b else (lsqFirst f a x - a) / x

lemma lsq_first_id (f : ℝ → ℝ) (a x : ℝ) (hf : f 0 = 1) :
    lsqFirst f a x * x = f x - 1 := by
  by_cases hx : x = 0
  · simp [hx, hf]
  · simp [lsqFirst, hx]

lemma lsq_second_id (f : ℝ → ℝ) (a b x : ℝ) :
    lsqSecond f a b x * x = lsqFirst f a x - a := by
  by_cases hx : x = 0
  · simp [hx, lsqFirst]
  · simp [lsqSecond, hx]

lemma lsq_taylor_cont {f g : ℝ → ℝ} {a b : ℝ}
    (hf : f 0 = 1) (hg : g 0 = a)
    (hd : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (g x) x)
    (hdd : HasDerivAt g (2 * b) 0) :
    ContinuousAt (lsqFirst f a) 0 ∧ ContinuousAt (lsqSecond f a b) 0 := by
  have extend (k : ℝ → ℝ) (hk : Tendsto k (𝓝[≠] 0) (𝓝 (k 0))) :
      ContinuousAt k 0 := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have h := Metric.tendsto_nhds.mp hk ε hε
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    by_cases hx₀ : x = 0
    · simpa [hx₀] using hε
    · exact he hx hx₀
  have h₀ : HasDerivAt f a 0 := by
    simpa only [hg] using hd.self_of_nhds
  have h₁ : Tendsto (fun x => (f x - 1) / x) (𝓝[≠] 0) (𝓝 a) := by
    refine (hasDerivAt_iff_tendsto_slope.mp h₀).congr fun x => ?_
    rw [slope_def_field, hf, sub_zero]
  have h₂ : Tendsto (fun x => (g x - a) / x) (𝓝[≠] 0) (𝓝 (2 * b)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hdd).congr fun x => ?_
    rw [slope_def_field, hg, sub_zero]
  have h₃ : Tendsto (fun x => (g x - a) / (2 * x)) (𝓝[≠] 0) (𝓝 b) := by
    have hh := h₂.div_const 2
    rw [show 2 * b / 2 = b by ring] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let u : ℝ → ℝ := fun x => f x - 1 - a * x
  let v : ℝ → ℝ := fun x => x ^ 2
  have hu : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt u (g x - a) x := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with x hx
    have h := (hx.sub_const 1).sub ((hasDerivAt_id' x).const_mul a)
    rw [mul_one] at h
    exact h
  have hv : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt v (2 * x) x := by
    exact Eventually.of_forall fun x => by
      simpa [v] using hasDerivAt_pow 2 x
  have hv' : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 2 * x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) hx
  have hut : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt u 0 :=
      (h₀.continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul continuousAt_id)
    have he : u 0 = 0 := by simp [u, hf]
    simpa only [he] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hvt : Tendsto v (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt v 0 := continuousAt_id.pow 2
    have he : v 0 = 0 := by simp [v]
    simpa only [he] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hq : Tendsto (fun x => u x / v x) (𝓝[≠] 0) (𝓝 b) := by
    first
    | exact HasDerivAt.lhopital_zero_nhdsNE hu hv hv' hut hvt h₃
    | exact lhopital_zero_nhdsNE hu hv hv' hut hvt h₃
  constructor
  · apply extend
    rw [show lsqFirst f a 0 = a by simp [lsqFirst]]
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [lsqFirst, show x ≠ 0 from hx]
  · apply extend
    rw [show lsqSecond f a b 0 = b by simp [lsqSecond]]
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp only [u, v, lsqSecond, lsqFirst, if_neg hx']
    field_simp
    <;> ring

noncomputable def lsqP₁ (a : ℝ) :=
  lsqFirst (fun x : ℝ => (1 + x) ^ a) a

noncomputable def lsqP₂ (a : ℝ) :=
  lsqSecond (fun x : ℝ => (1 + x) ^ a) a (a * (a - 1) / 2)

noncomputable def lsqE₁ := lsqFirst Real.exp 1

noncomputable def lsqE₂ := lsqSecond Real.exp 1 (1 / 2)

lemma lsq_pow_cont (a : ℝ) :
    ContinuousAt (lsqP₁ a) 0 ∧ ContinuousAt (lsqP₂ a) 0 := by
  refine lsq_taylor_cont (g := fun x => a * (1 + x) ^ (a - 1))
    (by simp) (by simp) ?_ ?_
  · filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    have hd : HasDerivAt (fun r : ℝ => 1 + r) 1 x :=
      (hasDerivAt_id' x).const_add 1
    have hn : 1 + x ≠ 0 ∨ 1 ≤ a := Or.inl (by linarith)
    simpa using hd.rpow_const hn
  · have hd : HasDerivAt (fun r : ℝ => 1 + r) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add 1
    have hn : (1 : ℝ) + 0 ≠ 0 ∨ 1 ≤ a - 1 := Or.inl (by norm_num)
    convert (hd.rpow_const hn).const_mul a using 1
    simp
    <;> ring

lemma lsq_exp_cont :
    ContinuousAt lsqE₁ 0 ∧ ContinuousAt lsqE₂ 0 := by
  refine lsq_taylor_cont (g := Real.exp) Real.exp_zero Real.exp_zero
    (Eventually.of_forall Real.hasDerivAt_exp) ?_
  convert Real.hasDerivAt_exp 0 using 1
  norm_num

lemma lsq_pow_id (a x : ℝ) :
    lsqP₁ a x * x = (1 + x) ^ a - 1 :=
  lsq_first_id _ _ _ (by simp)

lemma lsq_exp_id (x : ℝ) :
    lsqE₁ x * x = Real.exp x - 1 :=
  lsq_first_id _ _ _ Real.exp_zero

lemma lsq_tau_expansion (a x q : ℝ) :
    (1 + x) ^ a * Real.exp q - 1 - a * x - q =
      lsqP₂ a x * x ^ 2 * Real.exp q + a * x * lsqE₁ q * q + lsqE₂ q * q ^ 2 := by
  have hp : lsqP₂ a x * x = lsqP₁ a x - a :=
    lsq_second_id _ _ _ _
  have he : lsqE₂ q * q = lsqE₁ q - 1 :=
    lsq_second_id _ _ _ _
  linear_combination
    -Real.exp q * lsq_pow_id a x - x * Real.exp q * hp -
      (1 + a * x) * lsq_exp_id q - q * he

noncomputable def lsqNormU (v : Fin 8 → ℝ) : ℝ :=
  |v 0| + |v 1| + |v 2| + |v 3| + |v 4|

noncomputable def lsqNormTau (a x q : ℝ) (v : Fin 8 → ℝ) (cp : ℝ) : ℝ :=
  lsqP₁ a x * v 0 * Real.exp q + lsqE₁ q * (v 4 / cp)

noncomputable def lsqNormBeta (P : FluidPar) (x q d : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  (1 - d) / 2 * (Real.sqrt P.γ / 2) *
    (lsqP₁ ((P.γ + 1) / (2 * P.γ)) x * v 0 * (1 + Real.exp (-q)) -
      lsqE₁ (-q) * (v 4 / P.cp))

noncomputable def lsqNormCore (P : FluidPar) (x q d : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  let a := -(1 / P.γ)
  let c := Real.sqrt P.γ
  let b := lsqNormBeta P x q d v
  let H := v 4 / P.cp
  let τ := lsqNormTau a x q v P.cp
  (-P.γ) * (lsqP₂ a x * v 0 ^ 2 * Real.exp q + a * v 0 * lsqE₁ q * H +
    lsqE₂ q * H ^ 2) +
  b * (v 1 + c * (H - τ)) +
  b * (lsqA P * v 6 + lsqB P * v 7) +
  P.D * c * τ * (v 7 / P.cp) +
  (-(c / P.cp) * P.α * v 0 / (1 + x) +
    P.D * c * a * lsqNormTau (a - 1) x q v P.cp) * v 5

noncomputable def lsqNormCross (P : FluidPar) (x : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  (v 1 - 2 * Real.sqrt P.γ / (P.γ - 1) *
    (lsqP₁ ((P.γ - 1) / (2 * P.γ)) x * v 0)) ^ 2 +
  v 4 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2

noncomputable def lsqNormEnergy (P : FluidPar) (x q d : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  lsqNormU v ^ 2 + lsqNormBeta P x q d v ^ 2

lemma lsq_norm_cross_nonneg (P : FluidPar) (x : ℝ) (v : Fin 8 → ℝ) :
    0 ≤ lsqNormCross P x v := by
  unfold lsqNormCross
  positivity

lemma lsq_norm_scale (P : FluidPar) (x q d r : ℝ) (v : Fin 8 → ℝ) :
    lsqNormEnergy P x q d (r • v) = r ^ 2 * lsqNormEnergy P x q d v ∧
    lsqNormCore P x q d (r • v) = r ^ 2 * lsqNormCore P x q d v ∧
    lsqNormCross P x (r • v) = r ^ 2 * lsqNormCross P x v := by
  have hu : lsqNormU (r • v) = |r| * lsqNormU v := by
    simp only [lsqNormU, Pi.smul_apply, smul_eq_mul, abs_mul]
    ring
  have hb : lsqNormBeta P x q d (r • v) = r * lsqNormBeta P x q d v := by
    simp only [lsqNormBeta, Pi.smul_apply, smul_eq_mul]
    ring
  have ht (a : ℝ) :
      lsqNormTau a x q (r • v) P.cp = r * lsqNormTau a x q v P.cp := by
    simp only [lsqNormTau, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold lsqNormEnergy
    rw [hu, hb, mul_pow, sq_abs]
    ring
  · simp only [lsqNormCore, hb, ht, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [lsqNormCross, Pi.smul_apply, smul_eq_mul]
    ring

lemma lsq_norm_sign (P : FluidPar) (d : ℝ) (v : Fin 8 → ℝ)
    (hd : d = 1 ∨ d = -1) (hv : v ≠ 0) (hr : lsqNormCross P 0 v ≤ 0) :
    d * lsqNormCore P 0 0 d v < 0 := by
  let l := 2 * Real.sqrt P.γ / (P.γ - 1) *
    (lsqP₁ ((P.γ - 1) / (2 * P.γ)) 0 * v 0)
  change (v 1 - l) ^ 2 + v 4 ^ 2 + v 2 ^ 2 + v 3 ^ 2 +
    v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 ≤ 0 at hr
  have h₀ := sq_nonneg (v 1 - l)
  have h₂' := sq_nonneg (v 2)
  have h₃' := sq_nonneg (v 3)
  have h₄' := sq_nonneg (v 4)
  have h₅' := sq_nonneg (v 5)
  have h₆' := sq_nonneg (v 6)
  have h₇' := sq_nonneg (v 7)
  have h₁ : v 1 = l := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have h₂ : v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₃ : v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₄ : v 4 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₅ : v 5 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₆ : v 6 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₇ : v 7 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx : v 0 ≠ 0 := by
    intro hx
    apply hv
    funext i
    fin_cases i <;> simp [h₁, l, hx, h₂, h₃, h₄, h₅, h₆, h₇]
  have hg : 0 < P.γ := lt_trans zero_lt_one P.one_lt_γ
  have hc := Real.sqrt_pos.2 hg
  have hc₂ := Real.sq_sqrt hg.le
  have hm : P.γ - 1 ≠ 0 := (sub_pos.mpr P.one_lt_γ).ne'
  have he : d * lsqNormCore P 0 0 d v =
      -((P.γ + 1) / (2 * P.γ)) * v 0 ^ 2 := by
    rcases hd with rfl | rfl
    · simp [lsqNormCore, lsqNormBeta, lsqNormTau, lsqP₁, lsqP₂, lsqFirst, lsqSecond,
        h₁, l, h₄, h₅, h₆, h₇]
      <;> field_simp
      <;> ring
    · simp [lsqNormCore, lsqNormBeta, lsqNormTau, lsqP₁, lsqP₂, lsqFirst, lsqSecond,
        h₁, l, h₄, h₅, h₆, h₇]
      generalize Real.sqrt P.γ = c at hc hc₂ ⊢
      rw [← hc₂] at hm ⊢
      field_simp
      <;> ring
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (sq_pos_of_ne_zero hx)

def lsqSphere : Set (ℝ × (Fin 8 → ℝ)) :=
  ({1, -1} : Set ℝ) ×ˢ Metric.sphere (0 : Fin 8 → ℝ) 1

lemma lsq_sphere_compact : IsCompact lsqSphere := by
  have hf : ({1, -1} : Set ℝ).Finite := by simp
  exact hf.isCompact.prod (isCompact_sphere _ _)

lemma lsq_norm_cont (P : FluidPar) (w : ℝ × (Fin 8 → ℝ)) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) =>
      lsqNormEnergy P z.1 z.2.1 z.2.2.1 z.2.2.2) (0, 0, w) ∧
    ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) =>
      lsqNormCore P z.1 z.2.1 z.2.2.1 z.2.2.2) (0, 0, w) ∧
    ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) =>
      lsqNormCross P z.1 z.2.2.2) (0, 0, w) := by
  have hx : ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => z.1)
      (0, 0, w) := continuousAt_fst
  have hy : ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => z.2.1)
      (0, 0, w) := by fun_prop
  have hd : ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => z.2.2.1)
      (0, 0, w) := by fun_prop
  have hye : ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => Real.exp z.2.1)
      (0, 0, w) := by fun_prop
  have hyn : ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => Real.exp (-z.2.1))
      (0, 0, w) := by fun_prop
  have hv (i : Fin 8) : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => z.2.2.2 i) (0, 0, w) := by
    fun_prop
  have hp (a : ℝ) : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => lsqP₁ a z.1) (0, 0, w) :=
    (lsq_pow_cont a).1.tendsto.comp hx.tendsto
  have hp₂ (a : ℝ) : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => lsqP₂ a z.1) (0, 0, w) :=
    (lsq_pow_cont a).2.tendsto.comp hx.tendsto
  have hq : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => lsqE₁ z.2.1) (0, 0, w) :=
    lsq_exp_cont.1.tendsto.comp hy.tendsto
  have hq₂ : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => lsqE₂ z.2.1) (0, 0, w) :=
    lsq_exp_cont.2.tendsto.comp hy.tendsto
  have hn : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => lsqE₁ (-z.2.1)) (0, 0, w) := by
    have he : ContinuousAt lsqE₁ (-(0 : ℝ)) := by simpa using lsq_exp_cont.1
    exact he.tendsto.comp hy.neg.tendsto
  have ht (a : ℝ) : ContinuousAt
      (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) =>
        lsqNormTau a z.1 z.2.1 z.2.2.2 P.cp) (0, 0, w) :=
    (((hp a).mul (hv 0)).mul hye).add (hq.mul ((hv 4).div_const P.cp))
  have hb : ContinuousAt (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) =>
      lsqNormBeta P z.1 z.2.1 z.2.2.1 z.2.2.2) (0, 0, w) := by
    unfold lsqNormBeta
    exact (((continuousAt_const.sub hd).div_const 2).mul continuousAt_const).mul
      ((((hp _).mul (hv 0)).mul (continuousAt_const.add hyn)).sub
        (hn.mul ((hv 4).div_const P.cp)))
  refine ⟨?_, ?_, ?_⟩
  · unfold lsqNormEnergy lsqNormU
    exact (((((hv 0).abs.add (hv 1).abs).add (hv 2).abs).add
      (hv 3).abs).add (hv 4).abs).pow 2 |>.add (hb.pow 2)
  · let a := -(1 / P.γ)
    have hH := (hv 4).div_const P.cp
    have hfirst := ((((hp₂ a).mul ((hv 0).pow 2)).mul hye).add
      ((((continuousAt_const (y := a)).mul (hv 0)).mul hq).mul hH)).add
        (hq₂.mul (hH.pow 2))
    have hden : ContinuousAt
        (fun z : ℝ × ℝ × ℝ × (Fin 8 → ℝ) => 1 + z.1) (0, 0, w) :=
      continuousAt_const.add hx
    have hne : (1 : ℝ) + (0 : ℝ) ≠ 0 := by norm_num
    unfold lsqNormCore
    dsimp only
    exact ((((continuousAt_const.mul hfirst).add
      (hb.mul ((hv 1).add (continuousAt_const.mul (hH.sub (ht a)))))).add
      (hb.mul ((continuousAt_const.mul (hv 6)).add
        (continuousAt_const.mul (hv 7))))).add
      ((continuousAt_const.mul (ht a)).mul ((hv 7).div_const P.cp))).add
      ((((continuousAt_const.mul (hv 0)).div hden hne).add
        (continuousAt_const.mul (ht (a - 1)))).mul (hv 5))
  · unfold lsqNormCross
    exact (((((((hv 1).sub (continuousAt_const.mul
      ((hp _).mul (hv 0)))).pow 2).add ((hv 4).pow 2)).add
      ((hv 2).pow 2)).add ((hv 3).pow 2)).add ((hv 5).pow 2)).add
      ((hv 6).pow 2) |>.add ((hv 7).pow 2)

lemma lsq_sphere_bound (P : FluidPar) :
    ∃ δ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ (x q : ℝ) (w : ℝ × (Fin 8 → ℝ)), w ∈ lsqSphere →
      |x| ≤ δ → |q| ≤ δ →
      2 * lsqNormEnergy P x q w.1 w.2 + A * w.1 * lsqNormCore P x q w.1 w.2 ≤
        A ^ 2 * lsqNormCross P x w.2 := by
  by_contra! h
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep (n : ℕ) : 0 < e n := by unfold e; positivity
  have ha (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  choose x q w hw hx hq hbad using
    fun n : ℕ => h (e n) (hep n) ((n : ℝ) + 1) (ha n)
  obtain ⟨u, hu, φ, hφ, hwu⟩ := lsq_sphere_compact.tendsto_subseq hw
  have ht := hφ.tendsto_atTop
  have h₁ : Tendsto x atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ he
    intro n
    simpa only [Real.norm_eq_abs] using hx n
  have h₂ : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ he
    intro n
    simpa only [Real.norm_eq_abs] using hq n
  have hz := (h₁.comp ht).prodMk_nhds ((h₂.comp ht).prodMk_nhds hwu)
  obtain ⟨hE, hC, hR⟩ := lsq_norm_cont P u
  let W : ℕ → ℝ := fun n =>
    2 * e n * lsqNormEnergy P (x n) (q n) (w n).1 (w n).2 +
      (w n).1 * lsqNormCore P (x n) (q n) (w n).1 (w n).2
  have hlt (n : ℕ) : lsqNormCross P (x n) (w n).2 < e n * W n := by
    have hp : 0 < (n : ℝ) + 1 := by positivity
    unfold W e
    field_simp
    linarith [hbad n]
  have hpos (n : ℕ) : 0 ≤ W n := by
    have hmul := lt_of_le_of_lt (lsq_norm_cross_nonneg P (x n) (w n).2) (hlt n)
    exact (pos_of_mul_pos_right hmul (hep n).le).le
  have hW : Tendsto (W ∘ φ) atTop
      (𝓝 (u.1 * lsqNormCore P 0 0 u.1 u.2)) := by
    have hw₁ : Tendsto (fun n => (w (φ n)).1) atTop (𝓝 u.1) :=
      continuous_fst.continuousAt.tendsto.comp hwu
    have hh := (((tendsto_const_nhds (x := (2 : ℝ))).mul (he.comp ht)).mul
      (hE.tendsto.comp hz)).add (hw₁.mul (hC.tendsto.comp hz))
    simpa only [W, Function.comp_def, mul_zero, zero_mul, zero_add] using hh
  have hr : lsqNormCross P 0 u.2 ≤ 0 := by
    have hh := le_of_tendsto_of_tendsto (hR.tendsto.comp hz)
      ((he.comp ht).mul hW) (Eventually.of_forall fun n => (hlt (φ n)).le)
    simpa using hh
  have hd : u.1 = 1 ∨ u.1 = -1 := by
    simpa using hu.1
  have hv : u.2 ≠ 0 := by
    have hh : dist u.2 0 = 1 := hu.2
    intro hz'
    simp [hz'] at hh
  exact (lsq_norm_sign P u.1 u.2 hd hv hr).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hW
      (Eventually.of_forall fun n => hpos (φ n)))

lemma lsq_normal_bound (P : FluidPar) :
    ∃ δ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ (x q d : ℝ) (v : Fin 8 → ℝ), d = 1 ∨ d = -1 →
      |x| ≤ δ → |q| ≤ δ →
      2 * lsqNormEnergy P x q d v + A * d * lsqNormCore P x q d v ≤
        A ^ 2 * lsqNormCross P x v := by
  obtain ⟨δ, hδ, A, hA, h⟩ := lsq_sphere_bound P
  refine ⟨δ, hδ, A, hA, ?_⟩
  intro x q d v hd hx hq
  by_cases hv : v = 0
  · subst v
    simp [lsqNormEnergy, lsqNormCore, lsqNormCross, lsqNormU, lsqNormBeta, lsqNormTau]
  let u := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : (d, u) ∈ lsqSphere := by
    constructor
    · simpa using hd
    · change dist u 0 = 1
      rw [dist_zero_right]
      simp [u, norm_smul, hn]
  have he : ‖v‖ • u = v := smul_inv_smul₀ hn v
  have hh := mul_le_mul_of_nonneg_left (h x q (d, u) hu hx hq) (sq_nonneg ‖v‖)
  obtain ⟨h₁, h₂, h₃⟩ := lsq_norm_scale P x q d ‖v‖ u
  rw [he] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  dsimp only at hh
  linarith

lemma lsq_z_deriv {P : FluidPar} {I : Set ℝ} {F : Flow}
    (hF : F.Solves P I) (s : ℝ) (hs : s ∈ I) (y : ℝ) :
    dy (F.p') s y = dy F.p s y ∧
    dy (F.z P 0) s y = dy F.u s y + Real.sqrt P.γ *
      (dy F.S s y / P.cp -
        ((-(1 / P.γ) * F.p s y ^ (-(1 / P.γ) - 1) * dy F.p s y) *
          Real.exp (F.S s y / P.cp) + F.τ P s y * (dy F.S s y / P.cp))) := by
  have hp' : HasDerivAt (F.p' s) (dy F.p' s y) y :=
    (lsq_mixed_deriv hF.isOpen hF.tame_p 0 0 s hs y).2
  have hp : HasDerivAt (F.p s) (dy F.p' s y) y := by
    simpa only [Flow.p', sub_add_cancel] using hp'.add_const 1
  have he : dy F.p' s y = dy F.p s y := hp.deriv.symm
  rw [he] at hp
  have hu : HasDerivAt (F.u s) (dy F.u s y) y :=
    (lsq_mixed_deriv hF.isOpen hF.tame_u 0 0 s hs y).2
  have hS : HasDerivAt (F.S s) (dy F.S s y) y :=
    (lsq_mixed_deriv hF.isOpen hF.tame_S 0 0 s hs y).2
  have ha : F.p s y ≠ 0 ∨ 1 ≤ -(1 / P.γ) := Or.inl (hF.p_pos s hs y).ne'
  have ht : HasDerivAt (F.τ P s)
      ((-(1 / P.γ) * F.p s y ^ (-(1 / P.γ) - 1) * dy F.p s y) *
        Real.exp (F.S s y / P.cp) + F.τ P s y * (dy F.S s y / P.cp)) y := by
    unfold Flow.τ
    convert (hp.rpow_const ha).mul (hS.div_const P.cp).exp using 1
    <;> ring
  refine ⟨he, ?_⟩
  exact (hu.add (((hS.div_const P.cp).sub (ht.sub_const 1)).const_mul
    (Real.sqrt P.γ))).deriv

noncomputable def lsqVector (F : Flow) (s y : ℝ) : Fin 8 → ℝ :=
  ![F.p' s y, F.u s y, F.w₁ s y, F.w₂ s y, F.S s y,
    dy F.p s y, dy F.u s y, dy F.S s y]

lemma lsq_norm_beta_eq (P : FluidPar) (F : Flow) (d : ℝ) (β : ℝ → ℝ → ℝ)
    (hd : lsqChoice P F d β) (s y : ℝ) :
    lsqNormBeta P (F.p' s y) (F.S s y / P.cp) d (lsqVector F s y) = β s y := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [lsqNormBeta]
  · let a := (P.γ + 1) / (2 * P.γ)
    let q := F.S s y / P.cp
    have hp : lsqP₁ a (F.p' s y) * F.p' s y = F.p s y ^ a - 1 := by
      simpa [Flow.p'] using lsq_pow_id a (F.p' s y)
    change (1 - (-1 : ℝ)) / 2 * (Real.sqrt P.γ / 2) *
      (lsqP₁ a (F.p' s y) * F.p' s y * (1 + Real.exp (-q)) -
        lsqE₁ (-q) * q) =
      Real.sqrt P.γ * F.p s y ^ a * (1 + Real.exp (-q)) / 2 - Real.sqrt P.γ
    rw [hp]
    linear_combination Real.sqrt P.γ / 2 * lsq_exp_id (-q)

lemma lsq_norm_tau_eq (P : FluidPar) (F : Flow) (s y a : ℝ) :
    lsqNormTau a (F.p' s y) (F.S s y / P.cp) (lsqVector F s y) P.cp =
      F.p s y ^ a * Real.exp (F.S s y / P.cp) - 1 := by
  let q := F.S s y / P.cp
  change lsqP₁ a (F.p' s y) * F.p' s y * Real.exp q + lsqE₁ q * q =
    F.p s y ^ a * Real.exp q - 1
  rw [lsq_pow_id, lsq_exp_id, show 1 + F.p' s y = F.p s y by unfold Flow.p'; ring]
  ring

lemma lsq_coefficients (P : FluidPar) :
    P.μ₁ - P.D + Real.sqrt P.γ * lsqA P = 0 ∧
    Real.sqrt P.γ / P.cp * P.α + Real.sqrt P.γ * lsqB P = 0 ∧
    Real.sqrt P.γ / P.cp * P.α - lsqA P +
      P.D * Real.sqrt P.γ * (-(1 / P.γ)) = 0 := by
  have hg : 0 < P.γ := lt_trans zero_lt_one P.one_lt_γ
  have hc := Real.sqrt_pos.2 hg
  have hm := sub_pos.mpr P.one_lt_γ
  have hc₂ := Real.sq_sqrt hg.le
  refine ⟨?_, ?_, ?_⟩
  · unfold lsqA
    field_simp
    <;> ring
  · unfold lsqB
    ring
  · unfold lsqA FluidPar.cp FluidPar.D
    generalize Real.sqrt P.γ = c at hc hc₂ ⊢
    rw [← hc₂] at hm ⊢
    field_simp
    <;> ring

lemma lsq_norm_core_eq {P : FluidPar} {I : Set ℝ} {F : Flow}
    {d : ℝ} {β : ℝ → ℝ → ℝ} (hF : F.Solves P I) (hd : lsqChoice P F d β)
    (s : ℝ) (hs : s ∈ I) (y : ℝ) :
    lsqNormCore P (F.p' s y) (F.S s y / P.cp) d (lsqVector F s y) =
      lsqCore P F β s y := by
  let a := -(1 / P.γ)
  let c := Real.sqrt P.γ
  let q := F.S s y / P.cp
  let x := F.p' s y
  have hg : 0 < P.γ := lt_trans zero_lt_one P.one_lt_γ
  have hc : c ^ 2 = P.γ := Real.sq_sqrt hg.le
  have ha : 1 + P.γ * a = 0 := by
    unfold a
    field_simp
    <;> ring
  have hp : 1 + x = F.p s y := by unfold x Flow.p'; ring
  have ht : lsqNormTau a x q (lsqVector F s y) P.cp = F.τ P s y - 1 :=
    lsq_norm_tau_eq P F s y a
  have ht' : lsqNormTau (a - 1) x q (lsqVector F s y) P.cp =
      F.p s y ^ (a - 1) * Real.exp q - 1 :=
    lsq_norm_tau_eq P F s y (a - 1)
  have he : F.τ P s y - 1 - a * x - q =
      lsqP₂ a x * x ^ 2 * Real.exp q + a * x * lsqE₁ q * q + lsqE₂ q * q ^ 2 := by
    have h := lsq_tau_expansion a x q
    rw [hp] at h
    exact h
  have hb := lsq_norm_beta_eq P F d β hd s y
  have hz := (lsq_z_deriv hF s hs y).2
  have hi : dy F.p s y / F.p s y =
      dy F.p s y - x * dy F.p s y / F.p s y := by
    have hne := (hF.p_pos s hs y).ne'
    unfold x Flow.p'
    field_simp
    <;> ring
  obtain ⟨h₁, h₂, h₃⟩ := lsq_coefficients P
  change -P.γ * (lsqP₂ a x * x ^ 2 * Real.exp q + a * x * lsqE₁ q * q +
      lsqE₂ q * q ^ 2) +
    lsqNormBeta P x q d (lsqVector F s y) *
      (F.u s y + c * (q - lsqNormTau a x q (lsqVector F s y) P.cp)) +
    lsqNormBeta P x q d (lsqVector F s y) * (lsqA P * dy F.u s y + lsqB P * dy F.S s y) +
    P.D * c * lsqNormTau a x q (lsqVector F s y) P.cp * (dy F.S s y / P.cp) +
    (-(c / P.cp) * P.α * x / (1 + x) +
      P.D * c * a * lsqNormTau (a - 1) x q (lsqVector F s y) P.cp) *
      dy F.p s y = _
  rw [← he, ht, ht', hp]
  have hb' : lsqNormBeta P x q d (lsqVector F s y) = β s y := hb
  rw [hb']
  unfold lsqCore
  rw [hz, hi]
  change _ = P.μ₁ * dy F.u s y - x +
    c / P.cp * (P.α * (dy F.S s y +
      (dy F.p s y - x * dy F.p s y / F.p s y))) -
    c * F.u s y + (c + β s y) * (F.u s y + c * (q - (F.τ P s y - 1))) -
    P.D * (dy F.u s y + c * (dy F.S s y / P.cp -
      ((a * F.p s y ^ (a - 1) * dy F.p s y) * Real.exp q +
        F.τ P s y * (dy F.S s y / P.cp)))) -
    lsqA P * dy F.p s y +
    (c + β s y) * (lsqA P * dy F.u s y + lsqB P * dy F.S s y)
  change P.μ₁ - P.D + c * lsqA P = 0 at h₁
  change c / P.cp * P.α + c * lsqB P = 0 at h₂
  change c / P.cp * P.α - lsqA P + P.D * c * a = 0 at h₃
  linear_combination
    (F.τ P s y - 1 - q) * hc + x * ha -
      dy F.u s y * h₁ - dy F.S s y * h₂ - dy F.p s y * h₃

lemma lsq_cross_small (P : FluidPar) :
    ∃ δ > (0 : ℝ), ∀ (F : Flow) (s y : ℝ),
      F.absU s y ≤ δ → lsqCross P F s y ≤ 1 := by
  let f : ℝ → ℝ := fun x => 2 * Real.sqrt P.γ / (P.γ - 1) *
    (x ^ ((P.γ - 1) / (2 * P.γ)) - 1)
  have hc : ContinuousAt f 1 := by
    unfold f
    fun_prop (disch := norm_num)
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp hc (1 / 4) (by norm_num)
  refine ⟨min (ε / 2) (1 / 4), by positivity, ?_⟩
  intro F s y hu
  have h₁ := hu.trans (min_le_left _ _)
  have h₂ := hu.trans (min_le_right _ _)
  unfold Flow.absU Flow.p' at h₁ h₂
  have hp : dist (F.p s y) 1 < ε := by
    rw [Real.dist_eq]
    linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hf := he hp
  have hf₀ : f 1 = 0 := by simp [f]
  rw [hf₀, Real.dist_eq, sub_zero] at hf
  have hm : |F.rm P s y| ≤ 1 / 2 := by
    change |F.u s y - f (F.p s y)| ≤ 1 / 2
    refine (abs_sub _ _).trans ?_
    linarith [abs_nonneg (F.p s y - 1), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hS : |F.S s y| ≤ 1 / 4 := by
    linarith [abs_nonneg (F.p s y - 1), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have hw₁ : |F.w₁ s y| ≤ 1 / 4 := by
    linarith [abs_nonneg (F.p s y - 1), abs_nonneg (F.u s y),
      abs_nonneg (F.S s y), abs_nonneg (F.w₂ s y)]
  have hw₂ : |F.w₂ s y| ≤ 1 / 4 := by
    linarith [abs_nonneg (F.p s y - 1), abs_nonneg (F.u s y),
      abs_nonneg (F.S s y), abs_nonneg (F.w₁ s y)]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hm 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) hS 2
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) hw₁ 2
  have h₆ := pow_le_pow_left₀ (abs_nonneg _) hw₂ 2
  rw [sq_abs] at h₃ h₄ h₅ h₆
  unfold lsqCross
  linarith

lemma lsq_norm_cross_le {P : FluidPar} {I : Set ℝ} {F : Flow}
    (hF : F.Solves P I) (s : ℝ) (hs : s ∈ I) (y : ℝ) :
    lsqNormCross P (F.p' s y) (lsqVector F s y) ≤
      lsqCross P F s y + F.absDU 1 s y ^ 2 := by
  let a := (P.γ - 1) / (2 * P.γ)
  have hp : lsqP₁ a (F.p' s y) * F.p' s y = F.p s y ^ a - 1 := by
    simpa [Flow.p'] using lsq_pow_id a (F.p' s y)
  have hd := (lsq_z_deriv hF s hs y).1
  change (F.u s y - 2 * Real.sqrt P.γ / (P.γ - 1) *
      (lsqP₁ a (F.p' s y) * F.p' s y)) ^ 2 +
    F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2 +
    dy F.p s y ^ 2 + dy F.u s y ^ 2 + dy F.S s y ^ 2 ≤ _
  rw [hp]
  change lsqCross P F s y + dy F.p s y ^ 2 + dy F.u s y ^ 2 +
    dy F.S s y ^ 2 ≤ lsqCross P F s y +
      (|dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| +
        |dy F.w₂ s y| + |dy F.S s y|) ^ 2
  rw [hd]
  have hadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith [mul_nonneg ha hb]
  have h₁ := hadd |dy F.p s y| |dy F.u s y| (abs_nonneg _) (abs_nonneg _)
  have h₂ := hadd (|dy F.p s y| + |dy F.u s y|) |dy F.S s y|
    (by positivity) (abs_nonneg _)
  have h₃ : |dy F.p s y| + |dy F.u s y| + |dy F.S s y| ≤
      |dy F.p s y| + |dy F.u s y| + |dy F.w₁ s y| +
        |dy F.w₂ s y| + |dy F.S s y| := by
    linarith [abs_nonneg (dy F.w₁ s y), abs_nonneg (dy F.w₂ s y)]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [sq_abs, sq_abs] at h₁
  rw [sq_abs] at h₂
  linarith

/-- The two signs of the quadratic part, with the linear derivative terms cancelled. -/
lemma lsq_local (P : FluidPar) :
    ∃ δ > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ (I : Set ℝ) (F : Flow) (d : ℝ) (β : ℝ → ℝ → ℝ),
        F.Solves P I → lsqChoice P F d β →
        ∀ s ∈ I, ∀ y, F.absU s y ≤ δ →
          2 * (F.absU s y ^ 2 + β s y ^ 2) + A * d * lsqCore P F β s y ≤
            B * (min 1 (lsqCross P F s y) + F.absDU 1 s y ^ 2) := by
  obtain ⟨δ, hδ, A, hA, h⟩ := lsq_normal_bound P
  obtain ⟨ε, hε, hsmall⟩ := lsq_cross_small P
  have hcp : 0 < P.cp := by
    unfold FluidPar.cp
    exact div_pos (lt_trans zero_lt_one P.one_lt_γ) (sub_pos.mpr P.one_lt_γ)
  refine ⟨min ε (min δ (δ * P.cp)), by positivity, A, hA, A ^ 2,
    by nlinarith, ?_⟩
  intro I F d β hF hd s hs y hu
  have hcr := hsmall F s y (hu.trans (min_le_left _ _))
  rw [min_eq_right hcr]
  have h₁ := (hu.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₂ := (hu.trans (min_le_right _ _)).trans (min_le_right _ _)
  unfold Flow.absU at h₁ h₂
  have hx : |F.p' s y| ≤ δ := by
    linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hq : |F.S s y / P.cp| ≤ δ := by
    rw [abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
    linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.p' s y)]
  have hd' : d = 1 ∨ d = -1 := by
    rcases hd with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hh := h _ _ _ (lsqVector F s y) hd' hx hq
  unfold lsqNormEnergy at hh
  rw [lsq_norm_beta_eq P F d β hd s y, lsq_norm_core_eq hF hd s hs y] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (lsq_norm_cross_le hF s hs y)
    (sq_nonneg A))

end PConv

end DiffusionWaves
