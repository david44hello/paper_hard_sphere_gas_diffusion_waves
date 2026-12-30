-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitiveSoundAuxC

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- A function that grows at most linearly around the centre differs from its mean with the heat kernel at most by a constant. -/
lemma psd_heat_mean : ∃ κ ≥ (0 : ℝ), ∀ (y₀ B E a : ℝ) (f : ℝ → ℝ), Continuous f →
    (∀ y, |f y - a| ≤ B * |y - y₀| + E) →
    Integrable (heatOne y₀) volume ∧ ∫ y, heatOne y₀ y = 1 →
      |(∫ y, heatOne y₀ y * f y) - a| ≤ B * κ + E := by
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2) : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  let g : ℝ → ℝ := fun x => heatOne 0 x * |x|
  have hg : Integrable g volume := by
    have h := ((integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).norm).const_mul c
    refine h.congr (ae_of_all _ fun x => ?_)
    change c * ‖x * Real.exp (-(1 / 4) * x ^ 2)‖ = heatOne 0 x * |x|
    unfold heatOne
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show -(x - 0) ^ 2 / 4 = -(1 / 4) * x ^ 2 by ring]
    ring
  have hpos (y₀ y : ℝ) : 0 ≤ heatOne y₀ y := mul_nonneg hc (Real.exp_pos _).le
  refine ⟨∫ x, g x, integral_nonneg fun x => mul_nonneg (hpos 0 x) (abs_nonneg x), ?_⟩
  intro y₀ B E a f hf hb hm
  have hs : (fun y => g (y - y₀)) = fun y => heatOne y₀ y * |y - y₀| := by
    funext y
    simp only [g, heatOne, sub_zero]
  have hgi : Integrable (fun y => heatOne y₀ y * |y - y₀|) volume := by
    rw [← hs]
    exact hg.comp_sub_right y₀
  have hgv : (∫ y, heatOne y₀ y * |y - y₀|) = ∫ x, g x := by
    rw [← hs]
    exact integral_sub_right_eq_self g y₀
  have hmaj : Integrable (fun y => B * (heatOne y₀ y * |y - y₀|) + E * heatOne y₀ y) volume :=
    (hgi.const_mul B).add (hm.1.const_mul E)
  have hheat : Continuous (heatOne y₀) := by unfold heatOne; fun_prop
  have hpt (y : ℝ) : ‖heatOne y₀ y * (f y - a)‖ ≤
      B * (heatOne y₀ y * |y - y₀|) + E * heatOne y₀ y := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos y₀ y)]
    have := mul_le_mul_of_nonneg_left (hb y) (hpos y₀ y)
    linarith
  have hi : Integrable (fun y => heatOne y₀ y * (f y - a)) volume :=
    hmaj.mono' (hheat.mul (hf.sub continuous_const)).aestronglyMeasurable (ae_of_all _ hpt)
  have he : (∫ y, heatOne y₀ y * f y) = (∫ y, heatOne y₀ y * (f y - a)) + a := by
    have h := integral_add hi (hm.1.mul_const a)
    rw [integral_mul_const, hm.2, one_mul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change heatOne y₀ y * f y = heatOne y₀ y * (f y - a) + heatOne y₀ y * a
    ring
  rw [he, add_sub_cancel_right]
  have h := norm_integral_le_of_norm_le hmaj (ae_of_all _ hpt)
  rw [integral_add (hgi.const_mul B) (hm.1.const_mul E), integral_const_mul, integral_const_mul,
    hgv, hm.2, mul_one, Real.norm_eq_abs] at h
  exact h

lemma psd_z_bound (P : FluidPar) : ∃ B ≥ (0 : ℝ), ∀ (F : Flow) (s y : ℝ), F.absU s y ≤ 1 / 2 →
    |F.z P 0 s y| ≤ B := by
  let g : ℝ × ℝ → ℝ := fun x =>
    Real.sqrt P.γ * (x.2 / P.cp - (x.1 ^ (-(1 / P.γ)) * Real.exp (x.2 / P.cp) - 1))
  let E : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)
  have hg : ContinuousOn g E := by
    have h₁ : ContinuousOn (fun x : ℝ × ℝ => x.1 ^ (-(1 / P.γ))) E := by
      refine continuous_fst.continuousOn.rpow_const ?_
      intro x hx
      exact Or.inl (show x.1 ≠ 0 by linarith [hx.1.1])
    have h₂ : Continuous (fun x : ℝ × ℝ => x.2 / P.cp) := continuous_snd.div_const _
    exact continuousOn_const.mul (h₂.continuousOn.sub
      ((h₁.mul (Real.continuous_exp.comp h₂).continuousOn).sub continuousOn_const))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  refine ⟨1 / 2 + |B|, by positivity, ?_⟩
  intro F s y hu
  unfold Flow.absU Flow.p' at hu
  have n₁ := abs_nonneg (F.p s y - 1)
  have n₂ := abs_nonneg (F.u s y)
  have n₃ := abs_nonneg (F.w₁ s y)
  have n₄ := abs_nonneg (F.w₂ s y)
  have n₅ := abs_nonneg (F.S s y)
  have hp := abs_le.mp (show |F.p s y - 1| ≤ 1 / 2 by linarith)
  have hS := abs_le.mp (show |F.S s y| ≤ 1 / 2 by linarith)
  have h := hB (F.p s y, F.S s y) ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hS⟩
  rw [Real.norm_eq_abs] at h
  change |F.u s y + g (F.p s y, F.S s y)| ≤ _
  exact (abs_add_le _ _).trans (add_le_add (by linarith) (h.trans (le_abs_self B)))

/-- The corrections of the primitive are bounded. -/
lemma psd_correction {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst n n' m m' : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F Jst)
    (hn : ∀ s ≥ T, ∀ y, |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ C * Jst s y)
    (hm : ∀ s ≥ T, ∀ y, |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ C * Jst s y)
    {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    |lsqTest P F n m s y - ∫ x in (0 : ℝ)..y, F.z P 0 s x| ≤ lsqEndCost P C := by
  have hc : 0 ≤ C := by linarith
  have hsize := lsq_size_uniform hC hF s hs y
  have hj : Jst s y ≤ C := by linarith [lsq_U_nonneg F s y]
  have hu : F.absU s y ≤ C := by linarith [lsq_J_nonneg hF hs y]
  unfold Flow.absU at hu
  have hv : |F.u s y| ≤ C := by
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hS : |F.S s y| ≤ C := by
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.u s y)]
  have hn' : |n s y| ≤ C * C := by
    linarith [hn s hs y, abs_nonneg (n' s y), abs_nonneg (dy n s y),
      abs_nonneg (dy n' s y), mul_le_mul_of_nonneg_left hj hc]
  have hm' : |m s y| ≤ C * C := by
    linarith [hm s hs y, abs_nonneg (m' s y), abs_nonneg (dy m s y),
      abs_nonneg (dy m' s y), mul_le_mul_of_nonneg_left hj hc]
  have he : lsqTest P F n m s y - (∫ x in (0 : ℝ)..y, F.z P 0 s x) =
      lsqA P * F.u s y + lsqB P * F.S s y - n s y - lsqRatio P * m s y := by
    unfold lsqTest
    ring
  rw [he]
  unfold lsqEndCost
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hn')) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm' (abs_nonneg _)

lemma psd_test_cont {P : FluidPar} {C T : ℝ} {F : Flow} {Jst n m : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hn : Tame (Ioi (T - 1)) n) (hm : Tame (Ioi (T - 1)) m)
    {s : ℝ} (hs : T ≤ s) : Continuous (F.z P 0 s) ∧ Continuous (lsqTest P F n m s) := by
  have hI : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
  obtain ⟨hv, hS, _, _, hz, _⟩ := psd_algs hF.solves
  have an : lsqAlg P T F n := .jet _ hn 0 0
  have am : lsqAlg P T F m := .jet _ hm 0 0
  have hsl {g : ℝ → ℝ → ℝ} (hg : lsqAlg P T F g) : Continuous (g s) :=
    continuous_iff_continuousAt.mpr fun x => (psd_alg_d hF.solves hg hI x).2.continuousAt
  have hp : Continuous (fun y => ∫ x in (0 : ℝ)..y, F.z P 0 s x) :=
    intervalIntegral.continuous_primitive (fun a b => (hsl hz).intervalIntegrable a b) 0
  exact ⟨hsl hz, (((hp.add (continuous_const.mul (hsl hv))).add
    (continuous_const.mul (hsl hS))).sub (hsl an)).sub (continuous_const.mul (hsl am))⟩

/-- One side of the bound for the primitive, for each of the two choices of `β`. -/
lemma psd_side (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ),
      ∀ (T t y₀ d : ℝ) (F : Flow) (Jst β : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → T < t →
        (∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) →
        (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) → lsqChoice P F d β →
          d * ((∫ y in (0 : ℝ)..y₀, F.z P 0 t y) + lsqDrift P F T t) ≤
            C' * (K₁ + K ^ (3 / 4 : ℝ)) := by
  obtain ⟨δ, hδ, A, hA, B, hB, hlocal⟩ := lsq_local P
  obtain ⟨M, hM, hdual⟩ := psd_dual P hC hA
  obtain ⟨κ₁, hκ₁, L, hL, hlinear⟩ := late_linear P hC (lsq_D_pos P)
  obtain ⟨κ₂, hκ₂, T₂, hT₂, R, hR, hcross⟩ := late_cross P hC (lsq_D_pos P)
  obtain ⟨T₃, hT₃, S, hS, hsquare⟩ := late_square P hC
  obtain ⟨κ₀, hκ₀, hheat⟩ := psd_heat_mean
  obtain ⟨Z, hZ, hzb⟩ := psd_z_bound P
  let κ := min 1 (min κ₁ κ₂)
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hκ₁ hκ₂)
  obtain ⟨T₁, hT₁, hsmall⟩ :=
    lsq_small P C (min δ (1 / 2)) κ (lt_min hδ (by norm_num)) hκ
  let E := lsqEndCost P C
  have hE : 0 ≤ E := by unfold E lsqEndCost; positivity
  let G := (B + M ^ 2) * (R + 1) + |M|
  have hG : 0 ≤ G := by unfold G; positivity
  let q := L * (2 * S) ^ (3 / 4 : ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  refine ⟨max T₁ (max T₂ T₃), hT₁.trans (le_max_left _ _), 1 + G * q + 2 * E + Z * κ₀, ?_, ?_⟩
  · linarith [mul_nonneg hG hq, mul_nonneg hZ hκ₀]
  intro K₁ hK₁ K hK T t y₀ d F Jst β hT hF htt hprim₁ hprim hc
  have ht₁ := (le_max_left T₁ (max T₂ T₃)).trans hT
  have ht₂ := ((le_max_left T₂ T₃).trans (le_max_right T₁ _)).trans hT
  have ht₃ := ((le_max_right T₂ T₃).trans (le_max_right T₁ _)).trans hT
  have hs := hsmall T F Jst ht₁ hF
  have hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2 := by
    intro s hst y
    exact (hs s hst.1 y).1.trans (min_le_right _ _)
  obtain ⟨ψ, hψ⟩ := lsq_exists (y₀ := y₀) hF htt hu (lsq_choice_beta hc)
  have hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ := by
    intro s hst y
    rcases lsq_choice_beta hc with h | h
    · rw [h]
      simpa using hκ.le
    · rw [h]
      exact (hs s hst.1 y).2
  have hb₁ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ₁ :=
    fun s hst y => (hb s hst y).trans ((min_le_right 1 (min κ₁ κ₂)).trans (min_le_left _ _))
  have hb₂ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ κ₂ :=
    fun s hst y => (hb s hst y).trans ((min_le_right 1 (min κ₁ κ₂)).trans (min_le_right _ _))
  have hb₀ : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1 :=
    fun s hst y => (hb s hst y).trans (min_le_left _ _)
  have hby : ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |dy β s y| ≤ B := by
    rcases lsq_choice_beta hc with h | h
    · refine ⟨0, fun s _ y => ?_⟩
      rw [h]
      simp [dy]
    · rw [h]
      exact lsq_beta_derivatives hF htt hu 0 1
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) :=
    (lsq_beta_smooth hF (lsq_choice_beta hc)).mono lsq_slab
  have hi := lsq_energy_int hF htt hsm hu hb₀ hψ
  let x := S * K
  have hSK : 1 ≤ x := one_le_mul_of_one_le_of_one_le hS hK
  have hx : 0 ≤ x := by linarith
  have hval : lsqVal T t (lsqEnergy F β ψ) ≤ x :=
    lsq_val_le hx (fun _ _ _ => le_rfl)
      (hsquare K hK T t y₀ F Jst β ψ ht₃ hF htt hprim (lsq_choice_beta hc) hψ)
  let H := L * (1 + x) ^ (3 / 4 : ℝ)
  have hp : 1 ≤ (1 + x) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hLH : L ≤ H := le_mul_of_one_le_right (by linarith) hp
  have hH : 1 ≤ H := hL.trans hLH
  have hHq : H ≤ q * K ^ (3 / 4 : ℝ) := by
    have h₁ : (1 + x) ^ (3 / 4 : ℝ) ≤ (2 * S * K) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by unfold x at hSK ⊢; linarith) (by norm_num)
    rw [Real.mul_rpow (by linarith) (by linarith)] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L by linarith)
    unfold H q
    linarith
  obtain ⟨hgrad, hj, hz⟩ := hlinear T t (Real.sqrt P.γ) y₀ x F Jst β ψ hF htt hsm hb₁ hψ
    ((lsq_e_le htt hψ hi).trans hval) hx
  have hlin : lsqLinear C T t H Jst ψ := by
    refine ⟨hgrad, hj.trans (ENNReal.ofReal_le_ofReal hLH), ?_⟩
    intro ζ₁ ζ₂ hm₁ hm₂ hpos hz₁ hz₂
    exact (hz ζ₁ ζ₂ hm₁ hm₂ hpos hz₁ hz₂).trans (ENNReal.ofReal_le_ofReal hLH)
  have hcr : lsqMass T t (fun s y => ψ s y * lsqCross P F s y) ≤ ENNReal.ofReal R :=
    (hcross T t (Real.sqrt P.γ) y₀ F Jst β ψ ht₂ hF htt hsm hb₂ hψ).1 rfl
  have hloc : ∀ s ∈ Icc T t, ∀ y,
      2 * (F.absU s y ^ 2 + β s y ^ 2) + A * d * lsqCore P F β s y ≤
        B * (min 1 (lsqCross P F s y) + F.absDU 1 s y ^ 2) := by
    intro s hst y
    have hsi : s ∈ Ioi (T - 1) := by
      exact show T - 1 < s by linarith [hst.1]
    exact hlocal _ F d β hF.solves hc s hsi y ((hs s hst.1 y).1.trans (min_le_left _ _))
  have hw := lsq_work_int hC hF htt hu hsm hb₀ hψ
  obtain ⟨n, n', hn, hn', hn₀, hn₁⟩ :=
    lsq_err_pick hC hH hF htt hu hψ hlin hw hF.solves.tame_Ru hF.err_u
  obtain ⟨m, m', hm, hm', hm₀, hm₁⟩ :=
    lsq_err_pick hC hH hF htt hu hψ hlin hw hF.solves.tame_RS hF.err_S
  have hd := hdual K H T t y₀ d F Jst β ψ n n' m m' hH (lsq_choice_abs hc)
    hF htt hprim hu hsm hb₀ hby hψ hlin hn hn' hm hm' hn₀ hm₀ hn₁ hm₁
  have hside := psd_one_side hB hR hH hF htt hψ hi hloc hcr hlin hd
  let X := psdMean P F n m ψ t - psdMean P F n m ψ T + lsqDrift P F T t
  have hX : d * X ≤ G * (q * K ^ (3 / 4 : ℝ)) := by
    have h₁ : A * (d * X) ≤ G * H := by
      have h : d * (A * X) ≤ G * H := hside
      linarith
    have h₂ : G * H ≤ G * (q * K ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hHq hG
    have h₃ : 0 ≤ G * (q * K ^ (3 / 4 : ℝ)) := by positivity
    rcases le_total (d * X) 0 with h | h
    · linarith
    · linarith [le_mul_of_one_le_left h hA]
  -- the value at the end
  have htI : t ∈ Icc T t := ⟨htt.le, le_rfl⟩
  have hTI : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
  obtain ⟨hzc, hTc⟩ := psd_test_cont hF hn hm htt.le
  have hmt : |psdMean P F n m ψ t - ∫ y in (0 : ℝ)..y₀, F.z P 0 t y| ≤ Z * κ₀ + E := by
    have hmass := hψ.mass t htI
    unfold psdMean
    rw [hψ.final] at hmass ⊢
    refine hheat y₀ Z E _ _ hTc ?_ hmass
    intro y
    have h₁ := psd_correction hC hF hn₀ hm₀ htt.le y
    have h₂ : |∫ r in y₀..y, F.z P 0 t r| ≤ Z * |y - y₀| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₀) (b := y)
        (f := F.z P 0 t) (C := Z) (fun r _ => hzb F t r (hu t htI r))
      simpa only [Real.norm_eq_abs] using h
    have h₃ := intervalIntegral.integral_add_adjacent_intervals
      (hzc.intervalIntegrable (μ := volume) 0 y₀) (hzc.intervalIntegrable (μ := volume) y₀ y)
    have h₄ : lsqTest P F n m t y - (∫ r in (0 : ℝ)..y₀, F.z P 0 t r) =
        (∫ r in y₀..y, F.z P 0 t r) +
          (lsqTest P F n m t y - ∫ r in (0 : ℝ)..y, F.z P 0 t r) := by linarith
    rw [h₄]
    exact (abs_add_le _ _).trans (add_le_add h₂ h₁)
  -- the value at the beginning
  have hmT : |psdMean P F n m ψ T| ≤ K₁ + E := by
    have hmass := hψ.mass T hTI
    have hbT : ∀ y, |lsqTest P F n m T y| ≤ K₁ + E := by
      refine lsq_test_bound (t := T) hC hF ?_ hn₀ hm₀ T ⟨le_rfl, le_rfl⟩
      intro s hs'
      rw [show s = T from le_antisymm hs'.2 hs'.1]
      exact hprim₁
    have h := norm_integral_le_of_norm_le (f := fun y => ψ T y * lsqTest P F n m T y)
      (hmass.1.mul_const (K₁ + E)) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ.pos T hTI y)]
        exact mul_le_mul_of_nonneg_left (hbT y) (hψ.pos T hTI y).le)
    rw [integral_mul_const, hmass.2, one_mul, Real.norm_eq_abs] at h
    exact h
  have hKp : 1 ≤ K ^ (3 / 4 : ℝ) := Real.one_le_rpow hK (by norm_num)
  have hdd : d = 1 ∨ d = -1 := by
    rcases hc with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hsum : d * ((∫ y in (0 : ℝ)..y₀, F.z P 0 t y) + lsqDrift P F T t) ≤
      G * (q * K ^ (3 / 4 : ℝ)) + (Z * κ₀ + E) + (K₁ + E) := by
    have e₁ := abs_le.mp hmt
    have e₂ := abs_le.mp hmT
    unfold X at hX
    rcases hdd with rfl | rfl <;> linarith
  refine hsum.trans ?_
  have hZκ : 0 ≤ Z * κ₀ := mul_nonneg hZ hκ₀
  have hGq : 0 ≤ G * q := mul_nonneg hG hq
  have hK' : 0 ≤ K ^ (3 / 4 : ℝ) := by linarith
  nlinarith [mul_nonneg hGq (show 0 ≤ K₁ by linarith), mul_nonneg hE (show 0 ≤ K₁ by linarith),
    mul_nonneg hZκ (show 0 ≤ K₁ by linarith), mul_le_mul_of_nonneg_left hKp hE,
    mul_le_mul_of_nonneg_left hKp hZκ]

/-- The first wave: the drift drops out of the difference of the two sides. -/
lemma psd_first (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ K₁ ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ),
      ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → T ≤ t →
        (∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i T y| ≤ K₁) →
        (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
          ∀ y₁ y₂, |∫ y in y₁..y₂, F.z P 0 t y| ≤ C' * (K₁ + K ^ (3 / 4 : ℝ)) := by
  obtain ⟨T₀, hT₀, C', hC', h⟩ := psd_side P hC
  refine ⟨T₀, hT₀, 2 * C', by linarith, ?_⟩
  intro K₁ hK₁ K hK T t F Jst hT hF htt hprim₁ hprim y₁ y₂
  have hKp : 1 ≤ K ^ (3 / 4 : ℝ) := Real.one_le_rpow hK (by norm_num)
  rcases htt.eq_or_lt with rfl | hlt
  · refine (hprim₁ 0 y₁ y₂).trans ?_
    nlinarith
  have hup (y₀ : ℝ) := h K₁ hK₁ K hK T t y₀ 1 F Jst _ hT hF hlt hprim₁ hprim (Or.inl ⟨rfl, rfl⟩)
  have hlo (y₀ : ℝ) := h K₁ hK₁ K hK T t y₀ (-1) F Jst _ hT hF hlt hprim₁ hprim (Or.inr ⟨rfl, rfl⟩)
  have hI : t ∈ Ioi (T - 1) := show T - 1 < t by linarith
  have hzc : Continuous (F.z P 0 t) :=
    continuous_iff_continuousAt.mpr fun x =>
      (psd_alg_d hF.solves (psd_algs hF.solves).2.2.2.2.1 hI x).2.continuousAt
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hzc.intervalIntegrable (μ := volume) 0 y₁) (hzc.intervalIntegrable (μ := volume) y₁ y₂)
  have a₁ := hup y₁
  have a₂ := hup y₂
  have b₁ := hlo y₁
  have b₂ := hlo y₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma psd_mirror_integral (P : FluidPar) (F : Flow) (s : ℝ) (i : Fin 5) :
    ∃ j : Fin 5, ∀ y₁ y₂, |∫ y in y₁..y₂, F.mirror.z P i s y| = |∫ y in -y₂..-y₁, F.z P j s y| := by
  have hneg {f g : ℝ → ℝ} (h : ∀ y, f y = -g (-y)) (y₁ y₂ : ℝ) :
      |∫ y in y₁..y₂, f y| = |∫ y in -y₂..-y₁, g y| := by
    rw [show f = fun y => -g (-y) from funext h, intervalIntegral.integral_neg, abs_neg,
      intervalIntegral.integral_comp_neg]
  have hpos {f g : ℝ → ℝ} (h : ∀ y, f y = g (-y)) (y₁ y₂ : ℝ) :
      |∫ y in y₁..y₂, f y| = |∫ y in -y₂..-y₁, g y| := by
    rw [show f = fun y => g (-y) from funext h, intervalIntegral.integral_comp_neg]
  have hw := fun y => F.mirror_waves P s y
  fin_cases i
  · exact ⟨1, hneg fun y => (hw y).2.2.1⟩
  · exact ⟨0, hneg fun y => (hw y).2.2.2.1⟩
  · exact ⟨2, hpos fun y => (hw y).2.2.2.2.1⟩
  · exact ⟨3, hpos fun y => (hw y).2.2.2.2.2.1⟩
  · exact ⟨4, hpos fun y => (hw y).2.2.2.2.2.2.1⟩

end DiffusionWaves
