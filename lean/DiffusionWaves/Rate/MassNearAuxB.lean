-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Primitive

public import DiffusionWaves.Fluid.LateMono

import Mathlib.Tactic

@[expose] public section

/-!
# Trajectories of the fluid stay near their mass labels
-/

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped ENNReal Topology

lemma mn_majorant {e : ℝ≥0∞} (he : e < ⊤) :
    ∃ A > (0 : ℝ), e ≤ ENNReal.ofReal A := by
  refine ⟨e.toReal + 1, by positivity, ?_⟩
  calc
    e = ENNReal.ofReal e.toReal := (ENNReal.ofReal_toReal he.ne).symm
    _ ≤ ENNReal.ofReal (e.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

lemma mn_add {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x + y| ≤ A + B :=
  (abs_add_le x y).trans (add_le_add hx hy)

lemma mn_sub {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x - y| ≤ A + B := by
  rw [sub_eq_add_neg]
  exact mn_add hx (by rw [abs_neg]; exact hy)

lemma mn_mul (c : ℝ) {x A : ℝ} (hx : |x| ≤ A) :
    |c * x| ≤ |c| * A := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- A tame function is smooth in `y`. -/
lemma mn_slice {I : Set ℝ} {k : ℝ → ℝ → ℝ} {t : ℝ} (hk : Tame I k) (ht : t ∈ I) : ContDiff ℝ 1 (k t) := by
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (t, y)) := contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ (⊤ : ℕ∞) (k t) :=
    contDiffOn_univ.mp (hk.1.comp hmap.contDiffOn (fun y _ => ⟨ht, mem_univ y⟩))
  exact hs.of_le (by simp)

/-- The five waves are continuous in `y`. -/
lemma mn_waves_cont {V : FluidPar} {C T t : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow V C T F J)
    (ht : T ≤ t) (i : Fin 5) : Continuous (F.z V i t) := by
  have ht' : t ∈ Ioi (T - 1) := show T - 1 < t by linarith
  have hs := hF.solves
  have hu := (mn_slice hs.tame_u ht').continuous
  have hS := (mn_slice hs.tame_S ht').continuous
  have hdu : Continuous (dy F.u t) := (mn_slice hs.tame_u ht').continuous_deriv le_rfl
  have hp : Continuous (F.p t) := by
    have hc : Continuous (fun y => F.p t y - 1 + 1) :=
      (mn_slice hs.tame_p ht').continuous.add continuous_const
    simpa only [sub_add_cancel] using hc
  have hτ : Continuous (F.τ V t) := by
    unfold Flow.τ
    exact (hp.rpow_const (fun y => Or.inl (hs.p_pos t ht' y).ne')).mul (hS.div_const V.cp).rexp
  have hq : Continuous (fun y => Real.sqrt V.γ * (F.S t y / V.cp - (F.τ V t y - 1))) :=
    continuous_const.mul ((hS.div_const V.cp).sub (hτ.sub continuous_const))
  fin_cases i
  · exact hu.add hq
  · exact hu.sub hq
  · exact hS.add (continuous_const.mul hdu)
  · exact (mn_slice hs.tame_w₁ ht').continuous
  · exact (mn_slice hs.tame_w₂ ht').continuous

lemma mn_velocity_bound {V : FluidPar} {C T t : ℝ}
    {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow V C T F J)
    (hC : 1 ≤ C) (ht : T ≤ t) (y : ℝ) :
    |F.u t y| ≤ C := by
  have hJ : 0 ≤ J t y :=
    (add_nonneg (add_nonneg (absDU_nonneg F 1 t y) (absDU_nonneg F 2 t y))
      (absDR_nonneg F 0 t y)).trans (hF.J_le t ht y)
  have hu : |F.u t y| ≤ F.absU t y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  have hr : t ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hF.one_le.trans ht) (by norm_num)
  calc
    |F.u t y| ≤ F.absU t y + J t y := by linarith
    _ ≤ C * t ^ (-(1 / 4) : ℝ) := hF.size t ht y
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hr (by linarith)
    _ = C := mul_one _

lemma mn_velocity_diff {V : FluidPar} {C T t : ℝ}
    {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow V C T F J)
    (ht : T ≤ t) : Differentiable ℝ (F.u t) := by
  intro y
  have hm : (t, y) ∈ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    ⟨show T - 1 < t by linarith, mem_univ _⟩
  have hd := hF.solves.tame_u.1.contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hm)
  have he : DifferentiableAt ℝ (fun r : ℝ => (t, r)) y := by fun_prop
  exact (hd.differentiableAt (by simp)).comp y he

lemma mn_velocity_primitive {V : FluidPar} {F : Flow} {t K : ℝ}
    (hi : ∀ i, Continuous (F.z V i t))
    (hK : ∀ i a b, |∫ y in a..b, F.z V i t y| ≤ K)
    (a b : ℝ) : |∫ y in a..b, F.u t y| ≤ K := by
  have he : (fun y => F.z V 0 t y + F.z V 1 t y) =
      fun y => 2 * F.u t y := by
    funext y
    simp only [Flow.z]
    ring
  have h₀ : IntervalIntegrable (F.z V 0 t) volume a b :=
    (hi 0).intervalIntegrable _ _
  have h₁ : IntervalIntegrable (F.z V 1 t) volume a b :=
    (hi 1).intervalIntegrable _ _
  have hadd : (∫ y in a..b, (F.z V 0 t y + F.z V 1 t y)) =
      (∫ y in a..b, F.z V 0 t y) + (∫ y in a..b, F.z V 1 t y) :=
    intervalIntegral.integral_add h₀ h₁
  rw [he, intervalIntegral.integral_const_mul] at hadd
  have h := mn_add (hK 0 a b) (hK 1 a b)
  rw [← hadd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

lemma mn_wave_identity (V : FluidPar) (F : Flow) (t y : ℝ) :
    (2 * Real.sqrt V.γ)⁻¹ * (F.z V 1 t y - F.z V 0 t y) +
        V.cp⁻¹ * F.z V 2 t y =
      F.τ V t y - 1 + V.cp⁻¹ * V.α * deriv (F.u t) y := by
  have hg : 0 < V.γ := lt_trans zero_lt_one V.one_lt_γ
  have hc : 2 * Real.sqrt V.γ ≠ 0 := by positivity
  have he : F.z V 1 t y - F.z V 0 t y =
      (2 * Real.sqrt V.γ) * (F.τ V t y - 1 - F.S t y / V.cp) := by
    simp only [Flow.z]
    ring
  rw [he, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simp only [Flow.z, Flow.St, dy, div_eq_mul_inv]
  ring

noncomputable def mn_radius (V : FluidPar) (C K : ℝ) : ℝ :=
  |(2 * Real.sqrt V.γ)⁻¹| * (K + K) + |V.cp⁻¹| * K +
    |V.cp⁻¹ * V.α| * (C + C)

-- Integrating the sound waves and the corrected entropy bounds the spatial oscillation.

lemma mn_spatial {V : FluidPar} {C K T t : ℝ}
    {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow V C T F J)
    (hC : 1 ≤ C) (ht : T ≤ t)
    (hi : ∀ i, Continuous (F.z V i t))
    (hK : ∀ i a b, |∫ y in a..b, F.z V i t y| ≤ K)
    {X : ℝ → ℝ} (hX : ∀ y, HasDerivAt X (F.τ V t y) y)
    (a b : ℝ) :
    |(X b - b) - (X a - a)| ≤ mn_radius V C K := by
  let k := (2 * Real.sqrt V.γ)⁻¹
  let l := V.cp⁻¹
  let c := V.cp⁻¹ * V.α
  have hu := mn_velocity_diff hF ht
  have hd : ∀ y, HasDerivAt (fun r => X r - r + c * F.u t r)
      (k * (F.z V 1 t y - F.z V 0 t y) + l * F.z V 2 t y) y := by
    intro y
    have he : k * (F.z V 1 t y - F.z V 0 t y) + l * F.z V 2 t y =
        F.τ V t y - 1 + c * deriv (F.u t) y :=
      mn_wave_identity V F t y
    rw [he]
    exact ((hX y).sub (hasDerivAt_id' y)).add
      ((hu y).hasDerivAt.const_mul c)
  have h₀ : IntervalIntegrable (F.z V 0 t) volume a b :=
    (hi 0).intervalIntegrable _ _
  have h₁ : IntervalIntegrable (F.z V 1 t) volume a b :=
    (hi 1).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (F.z V 2 t) volume a b :=
    (hi 2).intervalIntegrable _ _
  have hA : IntervalIntegrable
      (fun y => k * (F.z V 1 t y - F.z V 0 t y)) volume a b :=
    (h₁.sub h₀).const_mul k
  have hB : IntervalIntegrable (fun y => l * F.z V 2 t y) volume a b :=
    h₂.const_mul l
  have hd' : ∀ y ∈ uIcc a b,
      HasDerivAt (fun r => X r - r + c * F.u t r)
        (k * (F.z V 1 t y - F.z V 0 t y) + l * F.z V 2 t y) y :=
    fun y _ => hd y
  have he : (∫ y in a..b,
      (k * (F.z V 1 t y - F.z V 0 t y) + l * F.z V 2 t y)) =
      (X b - b + c * F.u t b) - (X a - a + c * F.u t a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hA.add hB)
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h₁ h₀, intervalIntegral.integral_const_mul] at he
  have hv := mn_sub (mn_velocity_bound hF hC ht b) (mn_velocity_bound hF hC ht a)
  calc
    |(X b - b) - (X a - a)| =
        |(k * ((∫ y in a..b, F.z V 1 t y) - (∫ y in a..b, F.z V 0 t y)) +
          l * (∫ y in a..b, F.z V 2 t y)) - c * (F.u t b - F.u t a)| := by
            rw [he]
            congr 1
            ring
    _ ≤ mn_radius V C K :=
      mn_sub (mn_add (mn_mul k (mn_sub (hK 1 a b) (hK 0 a b)))
        (mn_mul l (hK 2 a b))) (mn_mul c hv)

lemma mn_interval_bound {a b M : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, g x| ≤ (b - a) * M := by
  have hc : IntegrableOn (fun _ : ℝ => M) (Ioc a b) volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact (Icc a b))).mono_set Ioc_subset_Icc_self
  calc
    |∫ x in a..b, g x| = ‖∫ x in Ioc a b, g x‖ := by
      rw [intervalIntegral.integral_of_le hab, Real.norm_eq_abs]
    _ ≤ ∫ x in Ioc a b, ‖g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x in Ioc a b, M := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]
      exact hg x ⟨hx.1.le, hx.2⟩
    _ = (b - a) * M := by
      rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const,
        smul_eq_mul]

lemma mn_swap {T t R : ℝ} (ht : T ≤ t) (hR : 0 ≤ R)
    {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc T t ×ˢ univ)) :
    (∫ y in (0 : ℝ)..R, ∫ s in T..t, u s y) =
      ∫ s in T..t, ∫ y in (0 : ℝ)..R, u s y := by
  have hcont : ContinuousOn (Function.uncurry u) (Icc T t ×ˢ Icc 0 R) :=
    hu.mono (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hi : IntegrableOn (Function.uncurry u) (Icc T t ×ˢ Icc 0 R)
      (volume.prod volume) :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi' : Integrable (Function.uncurry u)
      ((volume.restrict (Ioc T t)).prod (volume.restrict (Ioc 0 R))) := by
    rw [Measure.prod_restrict]
    exact hi.mono_set (fun z hz =>
      ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)
  simp only [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hR]
  exact (integral_integral_swap (f := u) hi').symm

-- A bounded velocity primitive prevents a common translation of all mass labels.

lemma mn_drift {T t K L w : ℝ} (ht : T ≤ t) (hK : 1 ≤ K)
    {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc T t ×ˢ univ))
    (hp : ∀ s ∈ Icc T t, ∀ b, |∫ y in (0 : ℝ)..b, u s y| ≤ K)
    {D : ℝ → ℝ} (hD : Continuous D)
    (he : ∀ y, D y = ∫ s in T..t, u s y)
    (hw : ∀ y, |w - D y| ≤ L) :
    |w| ≤ L + 1 := by
  let R := (t - T) * K + 1
  have hR : 0 < R := by
    have h₁ : 0 ≤ t - T := sub_nonneg.mpr ht
    have h₂ : 0 ≤ K := by linarith
    dsimp [R]
    positivity
  have hRK : (t - T) * K ≤ R := by dsimp [R]; linarith
  have hI : |∫ y in (0 : ℝ)..R, D y| ≤ (t - T) * K := by
    have he' : D = fun y => ∫ s in T..t, u s y := funext he
    rw [he', mn_swap ht hR.le hu]
    exact mn_interval_bound ht (fun s hs => hp s hs R)
  have hW := mn_interval_bound hR.le
    (g := fun y => w - D y) (M := L) (fun y _ => hw y)
  have hc : IntervalIntegrable (fun _ : ℝ => w) volume 0 R :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hc (hD.intervalIntegrable 0 R),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hW
  have hsum := mn_add hW hI
  rw [sub_add_cancel, abs_mul, abs_of_pos hR] at hsum
  apply le_of_mul_le_mul_left _ hR
  linarith only [hsum, hRK]

lemma mn_time_integral {V : FluidPar} {C T t : ℝ}
    {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow V C T F J)
    (ht : T ≤ t) {X : ℝ → ℝ → ℝ}
    (hX : ∀ s ≥ T, ∀ y, HasDerivAt (fun r => X r y) (F.u s y) s)
    (y : ℝ) :
    X t y - X T y = ∫ s in T..t, F.u s y := by
  have hu : ContinuousOn (fun s => F.u s y) (Icc T t) := by
    have hc : ContinuousOn (fun s : ℝ => (s, y)) (Icc T t) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hF.solves.tame_u.1.continuousOn.comp hc
      (fun s hs => ⟨show T - 1 < s by linarith [hs.1], mem_univ _⟩)
  have hi : IntervalIntegrable (fun s => F.u s y) volume T t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hu
  have hd : ∀ s ∈ uIcc T t,
      HasDerivAt (fun r => X r y) (F.u s y) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact hX s hs.1 y
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm

lemma mn_inverse_bound {V : FluidPar} {C K T : ℝ}
    {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow V C T F J)
    (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hp : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z V i t y| ≤ K)
    {X : ℝ → ℝ → ℝ}
    (hy : ∀ t ≥ T, ∀ y, HasDerivAt (X t) (F.τ V t y) y)
    (hs : ∀ t ≥ T, ∀ y, HasDerivAt (fun r => X r y) (F.u t y) t) :
    ∃ B : ℝ, ∀ t ≥ T, ∀ y, |X t y - y| ≤ B := by
  let L := mn_radius V C K
  refine ⟨L + L + 1 + |X T 0|, ?_⟩
  intro t ht y
  have hi : ∀ s ≥ T, ∀ i, Continuous (F.z V i s) := fun s hst => mn_waves_cont hF hst
  have hosc : ∀ s ≥ T, ∀ a b, |(X s b - b) - (X s a - a)| ≤ L :=
    fun s hst => mn_spatial hF hC hst (hi s hst) (hp s hst) (hy s hst)
  have hcont : ContinuousOn (Function.uncurry F.u) (Icc T t ×ˢ univ) := by
    apply hF.solves.tame_u.1.continuousOn.mono
    intro z hz
    exact ⟨show T - 1 < z.1 by linarith [hz.1.1], mem_univ _⟩
  have hp' : ∀ s ∈ Icc T t, ∀ b, |∫ r in (0 : ℝ)..b, F.u s r| ≤ K :=
    fun s hst b => mn_velocity_primitive (hi s hst.1) (hp s hst.1) 0 b
  have hc : ∀ s ≥ T, Continuous (X s) := by
    intro s hst
    exact continuous_iff_continuousAt.mpr (fun r => (hy s hst r).continuousAt)
  let D : ℝ → ℝ := fun r => X t r - X T r
  have hD : Continuous D := (hc t ht).sub (hc T le_rfl)
  have he : ∀ r, D r = ∫ s in T..t, F.u s r :=
    mn_time_integral hF ht hs
  have hw : ∀ r, |(X t y - y - X T 0) - D r| ≤ L + L := by
    intro r
    calc
      |(X t y - y - X T 0) - D r| =
          |((X t y - y) - (X t r - r)) + ((X T r - r) - (X T 0 - 0))| := by
            dsimp [D]
            congr 1
            ring
      _ ≤ L + L := mn_add (hosc t ht r y) (hosc T le_rfl 0 r)
  have hd := mn_drift ht hK hcont hp' hD he hw
  have hb := mn_add hd (le_refl |X T 0|)
  rw [sub_add_cancel] at hb
  exact hb

end DiffusionWaves
