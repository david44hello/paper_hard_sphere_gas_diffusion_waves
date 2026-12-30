-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxC

public import DiffusionWaves.Fluid.WaveMass

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

/-- A function with a square integrable derivative tends to zero. -/
lemma tame_bot {T : ℝ} {k : ℝ → ℝ → ℝ} (hk : Tame (Ioi (T - 1)) k) (j : ℕ) {s : ℝ}
    (hs : s ∈ Ioi (T - 1)) : Tendsto ((dy^[j] k) s) atBot (𝓝 0) := by
  have hd (y : ℝ) : HasDerivAt ((dy^[j] k) s) ((dy^[j + 1] k) s y) y :=
    (lsq_mixed_deriv isOpen_Ioi hk 0 j s hs y).2
  have hi (i : ℕ) : Integrable (fun y => (dy^[i] k) s y ^ 2) volume := by
    obtain ⟨C, hC⟩ := hk.2 0 i {s} (singleton_subset_iff.mpr hs) isCompact_singleton
    exact (hC s rfl).1
  have hc (i : ℕ) : Continuous ((dy^[i] k) s) :=
    continuous_iff_continuousAt.mpr fun y =>
      (lsq_mixed_deriv isOpen_Ioi hk 0 i s hs y).2.continuousAt
  have h₁ (y : ℝ) : HasDerivAt (fun y => (dy^[j] k) s y ^ 2)
      (2 * (dy^[j] k) s y * (dy^[j + 1] k) s y) y := by
    have h := (hd y).pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h
  have h₂ : Integrable (fun y => 2 * (dy^[j] k) s y * (dy^[j + 1] k) s y) volume := by
    refine ((hi j).add (hi (j + 1))).mono'
      ((continuous_const.mul (hc j)).mul (hc (j + 1))).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    change _ ≤ (dy^[j] k) s y ^ 2 + (dy^[j + 1] k) s y ^ 2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((dy^[j] k) s y + (dy^[j + 1] k) s y)],
      by nlinarith [sq_nonneg ((dy^[j] k) s y - (dy^[j + 1] k) s y)]⟩
  have h₃ := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun y _ => h₁ y) h₂.integrableOn (hi j).integrableOn
  have h₄ := h₃.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h₄
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h₄

section Alg

variable {P : FluidPar} {T t : ℝ} {F : Flow}

/-- The primitive from the left end and the primitive from the point zero differ by the total mass of the sources. -/
lemma hat_close {U f q Z : ℝ → ℝ → ℝ} {δ : ℝ} (hF : F.Solves P (Ioi (T - 1))) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hU : lsqAlg P T F U) (hf : lsqAlg P T F f) (hq : lsqAlg P T F q)
    (heq : ∀ s ∈ Ioi (T - 1), ∀ y, dt U s y = dy f s y + q s y)
    (hl : ∀ s ∈ Icc T t, Tendsto (Z s) atBot (𝓝 0))
    (hd : ∀ s ∈ Icc T t, ∀ a b, Z s b - Z s a = ∫ y in a..b, U s y)
    (hfl : ∀ s ∈ Icc T t, Tendsto (f s) atBot (𝓝 0)) (hδ : 0 ≤ δ)
    (hsrc : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal δ) :
    ∀ s ∈ Icc T t, ∀ y, |hat U f T (Z T 0) s y - Z s y| ≤ δ := by
  intro s hs y
  have hTT : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
  have hsub : Icc T s ⊆ Icc T t := Icc_subset_Icc le_rfl hs.2
  have cp : ContinuousOn (Function.uncurry (psdPrim q)) (Icc T t ×ˢ univ) :=
    psd_prim_cont htt (alg_slab hF hq)
  have line {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc T t ×ˢ univ)) (z : ℝ) :
      ContinuousOn (fun r => g r z) (Icc T s) :=
    hg.comp (f := fun r : ℝ => (r, z)) (by fun_prop) (fun r hr => ⟨hsub hr, mem_univ _⟩)
  have il {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc T t ×ˢ univ)) (z : ℝ) :
      IntervalIntegrable (fun r => g r z) volume T s :=
    (line hg z).intervalIntegrable_of_Icc hs.1
  have key (z : ℝ) : hat U f T (Z T 0) s y - Z s y =
      Z T z - Z s z + (∫ σ in T..s, f σ z) + ∫ σ in T..s, psdPrim q σ z := by
    have h₁ : (∫ σ in T..s, (f σ z - f σ 0 + psdPrim q σ z)) = psdPrim U s z - psdPrim U T z := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (line (psd_prim_cont htt (alg_slab hF hU)) z)
      · intro r hr
        exact prim_time hF hu hU hf hq heq ⟨hr.1, hr.2.trans_le hs.2⟩ z
      · exact ((il (alg_slab hF hf) z).sub (il (alg_slab hF hf) 0)).add (il cp z)
    rw [intervalIntegral.integral_add ((il (alg_slab hF hf) z).sub (il (alg_slab hF hf) 0)) (il cp z),
      intervalIntegral.integral_sub (il (alg_slab hF hf) z) (il (alg_slab hF hf) 0)] at h₁
    have h₂ : psdPrim U s z = Z s z - Z s 0 := (hd s hs 0 z).symm
    have h₃ : psdPrim U T z = Z T z - Z T 0 := (hd T hTT 0 z).symm
    have h₄ : psdPrim U s y = Z s y - Z s 0 := (hd s hs 0 y).symm
    unfold hat
    rw [h₂, h₃] at h₁
    rw [h₄]
    linarith
  have hsmall (z : ℝ) : |∫ σ in T..s, psdPrim q σ z| ≤ δ := by
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hδ, ofReal_norm,
      intervalIntegral.integral_of_le hs.1]
    refine le_trans ?_ hsrc
    calc
      _ ≤ ∫⁻ σ in Ioc T s, ‖psdPrim q σ z‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ σ in Icc T t, ‖psdPrim q σ z‖ₑ :=
        lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)
      _ ≤ _ := by
        refine lintegral_mono fun σ => ?_
        unfold psdPrim
        rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
        calc
          _ ≤ ∫⁻ w in uIoc 0 z, ‖q σ w‖ₑ := enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ w, ‖q σ w‖ₑ := setLIntegral_le_lintegral _ _
          _ = _ := by
            refine lintegral_congr fun w => ?_
            rw [← ofReal_norm, Real.norm_eq_abs]
  obtain ⟨B, hB⟩ := lsq_alg_bound hu hf
  have hlim : Tendsto (fun z => ∫ σ in T..s, f σ z) atBot (𝓝 (∫ σ in T..s, (0 : ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · refine Eventually.of_forall fun z => ?_
      rw [uIoc_of_le hs.1]
      exact ((line (alg_slab hF hf) z).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun z => Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le hs.1] at hσ
      exact hB σ (hsub (Ioc_subset_Icc_self hσ)) z
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le hs.1] at hσ
      exact hfl σ (hsub (Ioc_subset_Icc_self hσ))
  rw [intervalIntegral.integral_zero] at hlim
  have htot := ((((hl T hTT).sub (hl s hs)).add hlim).abs).add_const δ
  simp only [sub_zero, add_zero, abs_zero, zero_add] at htot
  refine ge_of_tendsto htot (Eventually.of_forall fun z => ?_)
  rw [key z]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (hsmall z))

/-- The value at one point and the mean value at an earlier time. -/
theorem wave_close {κ : ℝ} (hκ : 0 ≤ κ) (hheat : ∀ (y₀ B E a : ℝ) (f : ℝ → ℝ), Continuous f →
      (∀ y, |f y - a| ≤ B * |y - y₀| + E) →
        Integrable (heatOne y₀) volume ∧ ∫ y, heatOne y₀ y = 1 →
          |(∫ y, heatOne y₀ y * f y) - a| ≤ B * κ + E)
    {D b x K ε δ ν ζ g₁ : ℝ} (hF : F.Solves P (Ioi (T - 1))) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    {ψ U f q V W E Z : ℝ → ℝ → ℝ} (hψ : BackDensity D b T t x (fun _ _ => 0) ψ)
    (hU : lsqAlg P T F U) (hf : lsqAlg P T F f) (hq : lsqAlg P T F q)
    (hV : lsqAlg P T F V) (hW : lsqAlg P T F W)
    (heq : ∀ s ∈ Ioi (T - 1), ∀ y, dt U s y = dy f s y + q s y)
    (hl : ∀ s ∈ Icc T t, Tendsto (Z s) atBot (𝓝 0))
    (hd : ∀ s ∈ Icc T t, ∀ a b, Z s b - Z s a = ∫ y in a..b, U s y)
    (hfl : ∀ s ∈ Icc T t, Tendsto (f s) atBot (𝓝 0)) (hδ : 0 ≤ δ)
    (hsrc : (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal δ)
    (hZ : ∀ s ∈ Icc T t, ∀ y, |Z s y| ≤ K)
    (hVs : ∀ s ∈ Icc T t, ∀ y, |V s y| ≤ ν) (hν : 0 ≤ ν) (hsum : δ + ν ≤ 1)
    (hζ : ∀ y, |U t y| ≤ ζ)
    {G G₁ G₂ : ℝ → ℝ} (hG : ∀ w, HasDerivAt G (G₁ w) w) (hG₁ : ∀ w, HasDerivAt G₁ (G₂ w) w)
    (hG₂ : Continuous G₂) (hg : ∀ w, |w| ≤ K + 1 → |G₁ w| ≤ g₁) (hε : 0 ≤ ε)
    (hE : ∀ w : ℝ → ℝ → ℝ, (∀ s ∈ Icc T t, ∀ y, |w s y| ≤ K + 1) → ∀ s ∈ Icc T t, ∀ y,
      |ψ s y * (G₁ (w s y) *
          (f s y + psdPrim q s y + dt V s y + b * (U s y + dy V s y) -
            D * (dy U s y + dy (dy V) s y) - dy W s y) -
          D * (G₂ (w s y) * (U s y + dy V s y) ^ 2) -
          G₂ (w s y) * (U s y + dy V s y) * W s y) -
        dy ψ s y * (G₁ (w s y) * W s y)| ≤ E s y)
    (hEi : lsqMass T t E ≤ ENNReal.ofReal ε) :
    Integrable (fun y => ψ T y * G (Z T y)) ∧
      |G (Z t x) - ∫ y, ψ T y * G (Z T y)| ≤ ε + g₁ * (ζ * κ + 2 * (δ + ν)) := by
  have hTT : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
  have htT : t ∈ Icc T t := ⟨htt.le, le_rfl⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hZ T hTT 0)
  have hg₁ : 0 ≤ g₁ := (abs_nonneg _).trans (hg 0 (by rw [abs_zero]; linarith))
  have hc := hat_close hF htt hu hU hf hq heq hl hd hfl hδ hsrc
  let w : ℝ → ℝ → ℝ := fun s y => hat U f T (Z T 0) s y + V s y
  have hwZ : ∀ s ∈ Icc T t, ∀ y, |w s y - Z s y| ≤ δ + ν := by
    intro s hs y
    have he : w s y - Z s y = (hat U f T (Z T 0) s y - Z s y) + V s y := by
      simp only [w]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (hc s hs y) (hVs s hs y))
  have hw : ∀ s ∈ Icc T t, ∀ y, |w s y| ≤ K + 1 := by
    intro s hs y
    have h₁ := hwZ s hs y
    have h₂ := hZ s hs y
    have h₃ : |w s y| ≤ |w s y - Z s y| + |Z s y| := by
      have h := abs_add_le (w s y - Z s y) (Z s y)
      rwa [sub_add_cancel] at h
    linarith
  have lip : ∀ u ∈ Icc (-(K + 1)) (K + 1), ∀ v ∈ Icc (-(K + 1)) (K + 1),
      |G u - G v| ≤ g₁ * |u - v| := by
    intro u hu' v hv'
    exact (convex_Icc (-(K + 1)) (K + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := G₁) (C := g₁) (fun r _ => (hG r).hasDerivWithinAt)
      (fun r hr => hg r (abs_le.mpr hr)) hv' hu'
  have hZ' : ∀ s ∈ Icc T t, ∀ y, Z s y ∈ Icc (-(K + 1)) (K + 1) := fun s hs y =>
    abs_le.mp ((hZ s hs y).trans (by linarith))
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt
  have cZ : ∀ s ∈ Icc T t, Continuous (Z s) := by
    intro s hs
    have h₁ : Z s = fun y => Z s 0 + psdPrim U s y := by
      funext y
      have h := hd s hs 0 y
      unfold psdPrim
      linarith
    rw [h₁]
    exact continuous_const.add (continuous_iff_continuousAt.mpr fun y =>
      (prim_space hF hU (mem_open hs) y).continuousAt)
  have cw : ∀ s ∈ Icc T t, Continuous (w s) := by
    intro s hs
    exact ((continuous_iff_continuousAt.mpr fun y =>
      (prim_space hF hU (mem_open hs) y).continuousAt).add continuous_const).add
        (alg_slice hF hV (mem_open hs))
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := -(K + 1)) (b := K + 1)).exists_bound_of_continuousOn cG.continuousOn
  have int : ∀ s ∈ Icc T t, ∀ g : ℝ → ℝ, Continuous g → (∀ y, g y ∈ Icc (-(K + 1)) (K + 1)) →
      Integrable (fun y => ψ s y * G (g y)) := by
    intro s hs g cg hgm
    have h := (hψ.mass s hs).1
    refine (h.mul_const N).mono' (h.aestronglyMeasurable.mul (cG.comp cg).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hψ.pos s hs y)]
    exact mul_le_mul_of_nonneg_left (hN _ (hgm y)) (hψ.pos s hs y).le
  have h₁ := wave_dual hF htt hu hψ hU hf hq hV hW heq hG hG₁ hG₂ hw hε (hE w hw) hEi
  change |(∫ y, ψ t y * G (w t y)) - ∫ y, ψ T y * G (w T y)| ≤ ε at h₁
  have hw' : ∀ s ∈ Icc T t, ∀ y, w s y ∈ Icc (-(K + 1)) (K + 1) := fun s hs y => abs_le.mp (hw s hs y)
  have h₂ : |(∫ y, ψ T y * G (w T y)) - ∫ y, ψ T y * G (Z T y)| ≤ g₁ * (δ + ν) := by
    rw [← integral_sub (int T hTT _ (cw T hTT) (hw' T hTT)) (int T hTT _ (cZ T hTT) (hZ' T hTT))]
    have hm := hψ.mass T hTT
    have h := norm_integral_le_of_norm_le (hm.1.mul_const (g₁ * (δ + ν)))
      (f := fun y => ψ T y * G (w T y) - ψ T y * G (Z T y)) (ae_of_all _ fun y => by
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hψ.pos T hTT y)]
        refine mul_le_mul_of_nonneg_left ?_ (hψ.pos T hTT y).le
        exact (lip _ (hw' T hTT y) _ (hZ' T hTT y)).trans
          (mul_le_mul_of_nonneg_left (hwZ T hTT y) hg₁))
    rwa [integral_mul_const, hm.2, one_mul, Real.norm_eq_abs] at h
  have h₃ : |(∫ y, ψ t y * G (w t y)) - G (Z t x)| ≤ g₁ * ζ * κ + g₁ * (δ + ν) := by
    rw [hψ.final]
    refine hheat x (g₁ * ζ) (g₁ * (δ + ν)) (G (Z t x)) (fun y => G (w t y)) (cG.comp (cw t htT)) ?_ ?_
    · intro y
      have e₁ := (lip _ (hw' t htT y) _ (hZ' t htT y)).trans
        (mul_le_mul_of_nonneg_left (hwZ t htT y) hg₁)
      have e₂ := lip _ (hZ' t htT y) _ (hZ' t htT x)
      have e₃ : |Z t y - Z t x| ≤ ζ * |y - x| := by
        rw [hd t htT x y]
        exact intervalIntegral.norm_integral_le_of_norm_le_const (f := U t) (C := ζ)
          (fun z _ => hζ z)
      have e₄ := e₂.trans (mul_le_mul_of_nonneg_left e₃ hg₁)
      have e₅ : |G (w t y) - G (Z t x)| ≤ |G (w t y) - G (Z t y)| + |G (Z t y) - G (Z t x)| :=
        abs_sub_le _ _ _
      linarith
    · have h := hψ.mass t htT
      rwa [hψ.final] at h
  refine ⟨int T hTT _ (cZ T hTT) (hZ' T hTT), ?_⟩
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end Alg

end PConv

end DiffusionWaves
