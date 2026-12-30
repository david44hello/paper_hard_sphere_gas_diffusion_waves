-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateCross

public import DiffusionWaves.Fluid.LateMono

import all DiffusionWaves.Fluid.LateCross

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

/-- The tail of a convergent integral tends to zero. The function need not be measurable. -/
lemma cz_tail {f : ℝ → ℝ≥0∞} {T δ : ℝ} (hi : (∫⁻ s in Ici T, f s) < ⊤) (hδ : 0 < δ) :
    ∃ T₁ ≥ T, ∀ a ≥ T₁, (∫⁻ s in Ici a, f s) ≤ ENNReal.ofReal δ := by
  let ν : Measure ℝ := volume.withDensity f
  have hν : ∀ a : ℝ, ν (Ici a) = ∫⁻ s in Ici a, f s := fun a =>
    withDensity_apply f measurableSet_Ici
  have he : (⋂ a : ℝ, Ici a) = (∅ : Set ℝ) := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := mem_iInter.mp hx (x + 1)
    rw [mem_Ici] at h
    linarith
  have ht : Tendsto (fun a : ℝ => ν (Ici a)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun a : ℝ => Ici a)
      (fun a => measurableSet_Ici.nullMeasurableSet) (fun a b hab => Ici_subset_Ici.mpr hab)
      ⟨T, by rw [hν]; exact hi.ne⟩
    rw [he, measure_empty] at h
    exact h
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ)))
  refine ⟨max T A, le_max_left _ _, fun a ha => ?_⟩
  rw [← hν]
  exact (hA a ((le_max_right _ _).trans ha)).le

private lemma cz_cost_box {P : FluidPar} {C δ T t : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hδ : 0 ≤ δ) (hF : LateFlow P C T F Jst)
    (hJ : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2)) ≤ ENNReal.ofReal δ)
    (hM : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal
      (F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) + F.rp P s y ^ 2 * F.rm P s y ^ 2)) ≤ ENNReal.ofReal δ)
    (hd : OnStrip T t (diss F)) (hm : OnStrip T t (meeting P F)) (a b : ℝ) :
    box T t a b (cost P F) ≤ 2 * δ := by
  have h₁ : box T t a b (diss F) ≤ δ := by
    apply box_budget hd (fun s _ y => diss_nonneg F s y) _ hδ hJ
    intro s hs y
    have hn : 0 ≤ F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y := by
      unfold Flow.absDU Flow.absDR
      positivity
    exact add_le_add_left (pow_le_pow_left₀ hn (hF.J_le s hs.1 y) 2) _
  have h₂ : box T t a b (meeting P F) ≤ δ :=
    box_budget hm (fun s _ y => meeting_nonneg P F s y)
      (fun _ _ _ => le_rfl) hδ hM a b
  unfold cost
  rw [box_add a b hd hm]
  linarith

private lemma cz_left_endpoint {T t A ε : ℝ} {f : ℝ → ℝ → ℝ} (hε : 0 < ε)
    (hf : OnStrip T t f)
    (hb : ∀ a b : ℝ, box T t a b (fun s y => |f s y|) ≤ A)
    (x : ℝ) : ∃ a ≤ x, (∫ s in Icc T t, |f s a|) ≤ ε := by
  have hg : OnStrip T t (fun s y => ε⁻¹ * f s y) := continuousOn_const.mul hf
  have he : ∀ s y, |ε⁻¹ * f s y| = ε⁻¹ * |f s y| := fun s y => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  obtain ⟨a, ha, hh⟩ := find_left_endpoint (A := ε⁻¹ * A) hg (fun a b => by
    simp only [he]
    rw [box_mul]
    exact mul_le_mul_of_nonneg_left (hb a b) (inv_pos.mpr hε).le) x
  refine ⟨a, ha, ?_⟩
  simp only [he] at hh
  rw [integral_const_mul] at hh
  have h := mul_le_mul_of_nonneg_left hh hε.le
  rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at h

private lemma cz_exp {x y ε : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : x / ε ≤ |y|) :
    x * Real.exp (-|y|) ≤ ε := by
  have h := mul_le_mul_of_nonneg_left (exp_boundary (div_nonneg hx hε.le) hy) hε.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hε.ne', mul_one] at h

private lemma cz_mass {P : FluidPar} {C δ T t K : ℝ} {F : Flow} {Jst q : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hU : ∀ s ∈ Icc T t, sq F.absU s ≤ δ)
    (hK : 0 ≤ K) (hq : OnStrip T t q)
    (hsize : ∀ s ∈ Icc T t, ∀ y, |q s y| ≤ K * F.absU s y ^ 2)
    (s : ℝ) (hs : s ∈ Icc T t) (a b : ℝ) :
    |∫ y in Icc a b, q s y| ≤ K * δ := by
  have hi := absU_slice hF hs.1
  calc
    _ ≤ ∫ y in Icc a b, |q s y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Icc a b, K * F.absU s y ^ 2 := by
      apply setIntegral_mono_on
        ((strip_slice hq hs).abs.continuousOn.integrableOn_compact isCompact_Icc)
        (hi.const_mul K).integrableOn measurableSet_Icc
      exact fun y _ => hsize s hs y
    _ ≤ ∫ y, K * F.absU s y ^ 2 :=
      setIntegral_le_integral (hi.const_mul K)
        (Eventually.of_forall (fun y => mul_nonneg hK (sq_nonneg _)))
    _ ≤ K * δ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hU s hs) hK

private lemma cz_weighted {P : FluidPar} {R Ds bs T t K c σ B y₀ : ℝ}
    {F : Flow} {β ψ W q f : ℝ → ℝ → ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hR : ∀ a b : ℝ, box T t a b (cost P F) ≤ R)
    (hβ : OnStrip T t β) (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ c / 8)
    (hψ : BackDensity Ds bs T t y₀ β ψ) (hsup : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (h : CrossingPair P Ds bs T t K c σ F W q f) (a b : ℝ) :
    c / 4 * box T t a b (fun s y => ψ s y * W s y) ≤
      |box T t a b (fun s y => ψ s y * drift Ds bs β q f s y)| + B * K * R := by
  have hp : OnStrip T t ψ := hψ.smooth.continuousOn
  have hd : OnStrip T t (fun s y => ψ s y * drift Ds bs β q f s y) :=
    hp.mul (drift_cont hβ h.smooth)
  have hr : OnStrip T t (cost P F) := h.cdiss.add h.cmeet
  have h₁ : OnStrip T t (fun s y => σ * (ψ s y * drift Ds bs β q f s y)) :=
    continuousOn_const.mul hd
  have h₂ : OnStrip T t (fun s y => B * K * cost P F s y) :=
    continuousOn_const.mul hr
  calc
    _ = box T t a b (fun s y => c / 4 * (ψ s y * W s y)) :=
      (box_mul _ _ _ _ _ _).symm
    _ ≤ box T t a b (fun s y =>
        σ * (ψ s y * drift Ds bs β q f s y) + B * K * cost P F s y) := by
      apply box_mono
        (g := fun s y => c / 4 * (ψ s y * W s y))
        (h := fun s y =>
          σ * (ψ s y * drift Ds bs β q f s y) + B * K * cost P F s y)
        (continuousOn_const.mul (hp.mul h.cW)) (h₁.add h₂)
      intro s hs y _
      have he := separation_beta hc h.sign (h.W_nonneg s hs y) (h.compare s hs y)
        (hb s hs y) (h.separation s hs y)
      have he' := mul_le_mul_of_nonneg_left he (hψ.pos s hs y).le
      have hr' := mul_le_mul_of_nonneg_right (hsup s hs y)
        (mul_nonneg hK (cost_nonneg P F s y))
      unfold drift
      nlinarith
    _ = σ * box T t a b (fun s y => ψ s y * drift Ds bs β q f s y) +
        B * K * box T t a b (cost P F) := by
      rw [box_add a b h₁ h₂, box_mul, box_mul]
    _ ≤ _ := by
      apply add_le_add
      · exact (le_abs_self _).trans (by rw [abs_mul, h.sign, one_mul])
      · exact mul_le_mul_of_nonneg_left (hR a b) (mul_nonneg hB hK)

/-- The crossing bound with a small energy `δ` and a small cost `2 δ`. The two ends in space cost nothing. -/
private lemma cz_box {P : FluidPar} {C δ Ds bs T t K c σ B y₀ : ℝ}
    {F : Flow} {Jst β ψ W q f : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hD : 0 < Ds) (hT : T < t) (hK : 0 ≤ K)
    (hc : 0 < c) (hB : 0 ≤ B) (hF : LateFlow P C T F Jst)
    (hU : ∀ s ∈ Icc T t, sq F.absU s ≤ δ)
    (hJ : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2)) ≤ ENNReal.ofReal δ)
    (hM : (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal
      (F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) + F.rp P s y ^ 2 * F.rm P s y ^ 2)) ≤ ENNReal.ofReal δ)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ c / 8)
    (hψ : BackDensity Ds bs T t y₀ β ψ) (hsup : ∀ s ∈ Icc T t, ∀ y, ψ s y ≤ B)
    (h : CrossingPair P Ds bs T t K c σ F W q f)
    (l r : ℝ) (hlr : l ≤ r) :
    c / 4 * box T t l r (fun s y => ψ s y * W s y) ≤ (4 * K + 3 + 2 * B * K) * δ := by
  have hcost : ∀ a b : ℝ, box T t a b (cost P F) ≤ 2 * δ :=
    cz_cost_box hδ.le hF hJ hM h.cdiss h.cmeet
  obtain ⟨L, hL, htest⟩ := primitive_test hT hD hβ ⟨c / 8, hb⟩ hψ h.smooth
    (M := K * δ) (fun s hs a b _ => cz_mass hF hU hK h.smooth.cq h.size s hs a b)
    (q_uniform hC hF hK h.size)
  let X := (t - T) * L
  have hX : 0 ≤ X := mul_nonneg (sub_nonneg.mpr hT.le) hL
  obtain ⟨a, ha, hfa⟩ := cz_left_endpoint hδ h.smooth.cf
    (flux_budget hC hT.le hK hF h) (min l (-(X / δ)))
  let b := max r (X / δ)
  have hal : a ≤ l := ha.trans (min_le_left _ _)
  have hrb : r ≤ b := le_max_left _ _
  have hab : a ≤ b := hal.trans (hlr.trans hrb)
  have hxa : X / δ ≤ |a| := by
    have ha' := ha.trans (min_le_right _ _)
    linarith [neg_le_abs a]
  have hxb : X / δ ≤ |b| := (le_max_right r (X / δ)).trans (le_abs_self _)
  have he : (t - T) * L * (Real.exp (-|a|) + Real.exp (-|b|)) ≤ 2 * δ := by
    change X * _ ≤ _
    rw [mul_add]
    linarith [cz_exp hδ hX hxa, cz_exp hδ hX hxb]
  have hd := htest a b hab
  have hs := cz_weighted hK hc hB hcost hβ.continuousOn hb hψ hsup h a b
  have hres : box T t a b (residual q f) ≤ K * (2 * δ) := by
    have hr : OnStrip T t (cost P F) := h.cdiss.add h.cmeet
    calc
      _ ≤ box T t a b (fun s y => K * cost P F s y) :=
        box_mono (residual_cont h.smooth) (continuousOn_const.mul hr)
          (fun s hs y _ => h.source s hs y)
      _ = K * box T t a b (cost P F) := box_mul _ _ _ _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcost a b) hK
  have hlarge : c / 4 * box T t a b (fun s y => ψ s y * W s y) ≤
      (4 * K + 3 + 2 * B * K) * δ := by
    linarith
  apply le_trans _ hlarge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg : OnStrip T t (fun s y => ψ s y * W s y) :=
    hψ.smooth.continuousOn.mul h.cW
  apply setIntegral_mono_on (strip_int_outer hg l r) (strip_int_outer hg a b)
    measurableSet_Icc
  intro s hs'
  apply setIntegral_mono_set
    ((strip_slice hg hs').continuousOn.integrableOn_compact isCompact_Icc)
  · exact Eventually.of_forall
      (fun y => mul_nonneg (hψ.pos s hs' y).le (h.W_nonneg s hs' y))
  · exact Eventually.of_forall (fun y hy => ⟨hal.trans hy.1, hy.2.trans hrb⟩)

/-- For the way of the wave `r_+` the weighted integral of the other waves is at most a constant times `δ`, if the energy and the two total integrals
from the time `T` on are at most `δ`. -/
theorem cross_small (P : FluidPar) {C Ds : ℝ} (hC : 1 ≤ C) (hD : 0 < Ds) :
    ∃ κ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ A > (0 : ℝ), ∀ (T t y₀ δ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ),
      T₀ ≤ T → LateFlow P C T F Jst → T < t → 0 < δ → (∀ s ≥ T, sq F.absU s ≤ δ) →
      (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (Jst s y ^ 2 + F.absDR 1 s y ^ 2)) ≤ ENNReal.ofReal δ →
      (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal
        (F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) + F.rp P s y ^ 2 * F.rm P s y ^ 2)) ≤ ENNReal.ofReal δ →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) → (∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ) →
      BackDensity Ds (Real.sqrt P.γ) T t y₀ β ψ →
        (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
          (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤ ENNReal.ofReal (A * δ) := by
  obtain ⟨κ, hκ, B, hB, hsup⟩ := density_sup hD
  obtain ⟨T₀, hT₀, K, hK, hpairs⟩ := exists_crossing_pair P hC hD
  let c := Real.sqrt P.γ
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith [P.one_lt_γ])
  have hC₀ : 0 ≤ C := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hB₀ : 0 ≤ B := by linarith
  refine ⟨min κ (c / 8), lt_min hκ (by positivity), T₀, hT₀,
    (4 * K + 3 + 2 * B * K) / (c / 4), by positivity, ?_⟩
  intro T t y₀ δ F Jst β ψ hT hF ht hδ hU hJ hM hβ hb hψ
  have hb₁ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ :=
    fun s hs y => (hb s hs y).trans (min_le_left _ _)
  have hb₂ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ c / 8 :=
    fun s hs y => (hb s hs y).trans (min_le_right _ _)
  have hψB := hsup (Real.sqrt P.γ) T t y₀ β ψ ht hβ hb₁ hψ
  obtain ⟨q, f, hp⟩ := hpairs T t (-1) 1 F Jst hT ht hF (Or.inr rfl) (Or.inr rfl)
  have hbs : -(-1 : ℝ) * 1 * Real.sqrt P.γ = Real.sqrt P.γ := by ring
  rw [hbs] at hp
  have hg : OnStrip T t (fun s y => ψ s y * target P F (-1) 1 s y) :=
    hψ.smooth.continuousOn.mul hp.cW
  have hn : ∀ s ∈ Icc T t, ∀ y, 0 ≤ ψ s y * target P F (-1) 1 s y :=
    fun s hs y => mul_nonneg (hψ.pos s hs y).le (hp.W_nonneg s hs y)
  have h := box_exhaust (A := (4 * K + 3 + 2 * B * K) / (c / 4) * δ) hg hn (fun a b hab => by
    have h := cz_box hC₀ hδ hD ht hK₀ hc hB₀ hF (fun s hs => hU s hs.1) hJ hM hβ hb₂ hψ hψB hp a b hab
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < c / 4)).mpr
    linarith)
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  simpa [target, front, stationary, hneg, ← add_assoc] using h

end DiffusionWaves
