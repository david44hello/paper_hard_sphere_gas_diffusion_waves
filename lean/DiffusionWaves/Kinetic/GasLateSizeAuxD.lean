-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTf

public import DiffusionWaves.Kinetic.GasLateSizeAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The estimates in one time interval, with the size at each point
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

lemma gg_mono {p a T : ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {ω ω' : ℝ} (h : ω ≤ ω') (t x : ℝ) :
    GG p a T d₁ g s ω t x ≤ GG p a T d₁ g s ω' t x := by
  unfold GG
  exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

/-- The estimates at one point, if the distance to `M` is at most `A t^{-1/2}`. -/
structure Pw (K A t : ℝ) (F : Flow) (Jb : ℝ → ℝ → ℝ) (n n' : Fin 4 → ℝ → ℝ → ℝ) (y e : ℝ) : Prop where
  e0 : 0 ≤ e
  e1 : e ≤ K * A * t ^ (-(1 / 2) : ℝ)
  hU : F.absU t y ≤ K * A * t ^ (-(1 / 2) : ℝ)
  hJ : J0 F Jb t y ≤ K * e
  err : ∀ i, |Rr F i t y - dt (n i) t y - dy (n' i) t y| ≤ K * (F.absU t y * J0 F Jb t y) + K * (F.absU t y * e + e ^ 2 + e / t)

set_option maxHeartbeats 2000000 in
/-- **The estimates in one time interval.** -/
theorem win_size (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p γ C CE c₂ Cs Cr a c Cd : ℝ} (hp : 6 < p) (hγ : 0 < γ) (hC : 0 ≤ C) (hCE : 1 ≤ CE)
    (hc₂ : 0 < c₂) (hCs : 1 ≤ Cs) (hCr : 0 < Cr) (ha : 1 ≤ a) (hc : 0 < c) (hCd : 1 ≤ Cd) :
    ∃ (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ), (∀ i, Pg 3 (χ i)) ∧ ∃ K ≥ (1 : ℝ), ∃ T₀ ≥ a + 3,
      ∀ {ε b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
        Kn p γ C ε a b CE c₂ Cs Cr f f₀ d₁ g s → Sd p γ c Cd a b f g → Rg V χ β β' a b f → ∀ T₁ ≥ T₀, ∀ T ∈ Ico T₁ b,
          (∃ G, Wn K T₁ T (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) G) ∧
          (∀ t ∈ Icc T₁ T, ∀ y, (gasFlow V (a + 1) f).absU t y ≤ K * t ^ (-(1 / 4) : ℝ)) ∧
          ∀ A ≥ (1 : ℝ), Hs p A f → ∀ t ∈ Icc T₁ T, ∀ y, ∃ e, Pw K A t (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) y e := by
  obtain ⟨χ, β, β', hχ, k, hk1, η₀, hη₀, hη₀1, pt⟩ := flow_at H hV hp
  obtain ⟨Kt, hKt, T₀, hT₀, td⟩ := time_data (p := p) hγ hC hCE hc₂ hCs hCr ha
  have hKt0 : 0 < Kt := by linarith
  obtain ⟨Ku, hKu, us⟩ := uu_size (p := p) (Cs := Cs) (Cr := Cr) (κω := Kt ^ 4 + 1) hγ hC hCE hc₂ ha hc hCd (by positivity)
  obtain ⟨κ, hκ, hms⟩ := FT.mm_size hp
  have hk0 : 0 < k := by linarith
  set K := 1 + 2 * Kt + k ^ 2 + k + 5 * k * Kt + Ku + 15 * k * κ with hK
  have z1 : 0 ≤ k ^ 2 := by positivity
  have z2 : 0 < 5 * k * Kt := by positivity
  have z3 : 0 < 15 * k * κ := by positivity
  have hKK : 1 ≤ K := by rw [hK]; linarith
  -- a time after which everything is small
  set T₂ := max (max T₀ (8 * (a + 3))) ((Kt / η₀) ^ 4 + Kt ^ 2) with hT₂
  refine ⟨χ, β, β', hχ, K, hKK, T₂, hT₀.le.trans ((le_max_left _ _).trans (le_max_left _ _)), fun {ε b f f₀ d₁ g s} kn hsd hrg T₁ hT₁ T hT => ?_⟩
  have hT₁0 : T₀ ≤ T₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hT₁
  have hT₁8 : 8 * (a + 3) ≤ T₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hT₁
  have hTa : T ∈ Ico a b := ⟨by linarith [hT.1], hT.2⟩
  obtain ⟨ηf, ωf, hat, htot⟩ := td kn T hTa
  set F := gasFlow V (a + 1) f with hF
  set Y := massY (a + 1) f with hY
  set GT : ℝ → ℝ → ℝ≥0∞ := fun t x => GG p a T d₁ g s (ωf t) t x with hGT
  -- the data at one time
  have data : ∀ t ∈ Icc T₁ T, t ∈ Icc T₀ T ∧ t ∈ Ioo (a + 1) b ∧ 1 ≤ t ∧ ηf t ≤ η₀ ∧ ∀ x, GT t x ≤ 1 := by
    intro t ht
    have h1 : t ∈ Icc T₀ T := ⟨hT₁0.trans ht.1, ht.2⟩
    have ht1 : 1 ≤ t := by linarith [h1.1]
    have ht0 : 0 < t := by linarith
    have h2 : (Kt / η₀) ^ 4 + Kt ^ 2 ≤ t := (le_max_right _ _).trans (hT₁.le.trans ht.1)
    obtain ⟨-, h3, -, -, -, -, -, h4⟩ := hat t h1
    refine ⟨h1, ⟨by linarith [h1.1], ht.2.trans_lt hT.2⟩, ht1, h3.trans ?_, fun x => (h4 x).trans ?_⟩
    · have h5 : Kt / η₀ ≤ t ^ (1 / 4 : ℝ) := by
        have h6 : (Kt / η₀) ^ 4 ≤ t := by linarith [sq_nonneg Kt]
        calc Kt / η₀ = ((Kt / η₀) ^ 4) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h6 (by norm_num)
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)]
      rw [div_le_iff₀ hη₀] at h5
      linarith
    · rw [ENNReal.ofReal_le_one, Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ht0 _), ← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have : 0 ≤ (Kt / η₀) ^ 4 := by positivity
      linarith
  -- the estimates at one point
  have main := fun (t : ℝ) (ht : t ∈ Icc T₁ T) (ω : ℝ) (h4 : ηf t ^ 4 ≤ ω) (h5 : t⁻¹ ^ 4 ≤ ω) (h6 : ∀ x, GG p a T d₁ g s ω t x ≤ 1) (y : ℝ) =>
    pt kn.gs kn.sp hrg hTa hγ hC (ηf t) ω (hat t (data t ht).1).1 (data t ht).2.2.2.1 t ⟨(data t ht).2.1.1, ht.2⟩ (data t ht).2.2.1
      (hat t (data t ht).1).2.2.2.2.1 h4 h5 (fun k x => (hat t (data t ht).1).2.2.2.2.2.1 x k) y (h6 _)
  have main₀ := fun (t : ℝ) (ht : t ∈ Icc T₁ T) (y : ℝ) =>
    main t ht (ωf t) (hat t (data t ht).1).2.2.1 (hat t (data t ht).1).2.2.2.1 (data t ht).2.2.2.2 y
  have J00 : ∀ t y, 0 ≤ J0 F (Jby V χ β β' a f) t y := fun t y =>
    add_nonneg (jby_nonneg t y) (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _))
  have lin : ∀ t ∈ Icc T₁ T, (∫⁻ y, GT t (Xi Y t y)) ≤ 2 * ∫⁻ x, GT t x := by
    intro t ht
    obtain ⟨-, htJ, -, -, -⟩ := data t ht
    rw [hrg.mc.lint htJ (GT t), ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun x => mul_le_mul_left ?_ _
    calc _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (hrg.fs.ρhi t htJ x)
      _ = 2 := by norm_num
  refine ⟨⟨fun t y => GT t (Xi Y t y), ?_⟩, fun t ht y => ?_, fun A hA hs t ht y => ?_⟩
  · refine ⟨fun t ht => ?_, fun t ht y => ?_, ?_, fun t ht y => ?_, fun i t ht y => ?_⟩
    · obtain ⟨-, -, -, -, -, -, h1, -⟩ := hat t (data t ht).1
      have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
      refine (lin t ht).trans ((mul_le_mul_right h1 _).trans ?_)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (Real.rpow_nonneg ht0.le _))
    · obtain ⟨-, -, -, -, -, -, -, h1⟩ := hat t (data t ht).1
      have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
      exact (h1 _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (Real.rpow_nonneg ht0.le _)))
    · refine (setLIntegral_mono' measurableSet_Icc lin).trans ?_
      rw [lintegral_const_mul' _ _ (by norm_num)]
      refine (mul_le_mul_right ((lintegral_mono_set (Icc_subset_Icc hT₁0 le_rfl)).trans htot) _).trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by rw [hK]; linarith)
    · have h1 := (main₀ t ht y).2.1
      have h2 : 0 ≤ J0 F (Jby V χ β β' a f) t y + F.absDR 1 t y := add_nonneg (J00 t y) (absDR_nonneg _ _ _ _)
      calc _ ≤ (k * Real.sqrt (GT t (Xi Y t y)).toReal) ^ 2 := pow_le_pow_left₀ h2 h1 2
        _ = k ^ 2 * (GT t (Xi Y t y)).toReal := by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) ENNReal.toReal_nonneg
    · have h1 := (main₀ t ht y).2.2 i
      have hU0 := absU_nonneg F t y
      have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
      have he0 := Real.sqrt_nonneg (GT t (Xi Y t y)).toReal
      have a1 : k ≤ K := by rw [hK]; linarith
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right a1 (mul_nonneg hU0 (J00 t y))) (mul_le_mul_of_nonneg_right a1 (by positivity)))
  · have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
    have hm := (hat t (data t ht).1).2.2.2.2.2.1 (Xi Y t y)
    have hη := (hat t (data t ht).1).2.1
    have h1 : m5 a b f t (Xi Y t y) ≤ 5 * (Kt * t ^ (-(1 / 4) : ℝ)) := by
      unfold m5; linarith [hm 0, hm 1, hm 2, hm 3, hm 4]
    refine (main₀ t ht y).1.trans ?_
    calc _ ≤ k * (5 * (Kt * t ^ (-(1 / 4) : ℝ))) := mul_le_mul_of_nonneg_left h1 hk0.le
      _ = 5 * k * Kt * t ^ (-(1 / 4) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (Real.rpow_nonneg ht0.le _)
  · -- the size
    have ht1 := (data t ht).2.2.1
    have ht0 : 0 < t := by linarith
    have hti : 0 < t⁻¹ := by positivity
    have hq := Real.rpow_pos_of_pos ht0 (-(1 / 2) : ℝ)
    have hAq : 0 < A * t ^ (-(1 / 2) : ℝ) := by positivity
    have hη0 := (hat t (data t ht).1).1
    have hη := (hat t (data t ht).1).2.1
    set ω := min (ωf t) ((Kt ^ 4 + 1) * t⁻¹) with hω
    have w4 : ηf t ^ 4 ≤ ω := by
      refine le_min (hat t (data t ht).1).2.2.1 ?_
      have h1 : ηf t ^ 4 ≤ (Kt * t ^ (-(1 / 4) : ℝ)) ^ 4 := pow_le_pow_left₀ hη0 hη 4
      rw [mul_pow, q14 ht0, q4 hti.le] at h1
      linarith
    have w5 : t⁻¹ ^ 4 ≤ ω := by
      refine le_min (hat t (data t ht).1).2.2.2.1 ?_
      have h1 := pow_le_pow_of_le_one hti.le (inv_le_one_of_one_le₀ ht1) (show 1 ≤ 4 by norm_num)
      rw [pow_one] at h1
      have h2 : 0 ≤ Kt ^ 4 * t⁻¹ := by positivity
      linarith
    obtain ⟨m1, m2, m3⟩ := main t ht ω w4 w5 (fun x => (gg_mono (min_le_left _ _) t x).trans ((data t ht).2.2.2.2 x)) y
    set x := Xi Y t y with hx
    have hG : GG p a T d₁ g s ω t x ≤ ENNReal.ofReal (Ku * A ^ 2 * t⁻¹) :=
      ((gg_le kn.sp hC hTa (t := t) ⟨(data t ht).2.1.1.le, ht.2⟩ ω).2 x).trans
        (us kn hsd A hA hs T hTa t ⟨hT₁8.trans ht.1, ht.2⟩ ω (min_le_right _ _))
    have he : Real.sqrt (GG p a T d₁ g s ω t x).toReal ≤ Ku * (A * t ^ (-(1 / 2) : ℝ)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (ENNReal.toReal_le_of_le_ofReal (by positivity) hG).trans ?_⟩
      rw [mul_pow, mul_pow, half_sq ht0, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have he0 := Real.sqrt_nonneg (GG p a T d₁ g s ω t x).toReal
    set e := Real.sqrt (GG p a T d₁ g s ω t x).toReal with hed
    have a1 : k ≤ K := by rw [hK]; linarith
    have hU0 := absU_nonneg F t y
    refine ⟨e, he0, ?_, ?_, ?_, fun i => ?_⟩
    · rw [mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hAq.le)
    · have hν : ∀ r ∈ Icc (t - 1) t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A * (3 * t ^ (-(1 / 2) : ℝ))) := fun r hr => by
        have h1 : 8 * (a + 3) ≤ t := hT₁8.trans ht.1
        exact (hs r (by linarith [hr.1])).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (eighth_three ht0 (by linarith [hr.1])) (by linarith)))
      have hm := fun k => (hms kn.gs t (A * (3 * t ^ (-(1 / 2) : ℝ))) (by positivity) hν k x).1
      have h1 : m5 a b f t x ≤ 5 * (κ * (A * (3 * t ^ (-(1 / 2) : ℝ)))) := by
        unfold m5; linarith [hm 0, hm 1, hm 2, hm 3, hm 4]
      refine m1.trans ?_
      rw [mul_assoc]
      calc _ ≤ k * (5 * (κ * (A * (3 * t ^ (-(1 / 2) : ℝ))))) := mul_le_mul_of_nonneg_left h1 hk0.le
        _ = 15 * k * κ * (A * t ^ (-(1 / 2) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hAq.le
    · have h1 := absDR_nonneg F 1 t y
      calc _ ≤ k * e := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 he0
    · exact (m3 i).trans (add_le_add (mul_le_mul_of_nonneg_right a1 (mul_nonneg hU0 (J00 t y))) (mul_le_mul_of_nonneg_right a1 (by positivity)))

end DiffusionWaves.FB.GL
