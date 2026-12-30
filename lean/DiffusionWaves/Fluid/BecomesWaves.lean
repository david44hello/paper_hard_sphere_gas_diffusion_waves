-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.WavesDefs

public import DiffusionWaves.Fluid.PrimitivesConverge

public import DiffusionWaves.Fluid.QuietCross

public import DiffusionWaves.Fluid.Quiet

public import DiffusionWaves.Fluid.WaveMass

public import DiffusionWaves.Fluid.WaveEquation

public import DiffusionWaves.Fluid.QuietSmall

public import DiffusionWaves.Fluid.CrossZero

public import DiffusionWaves.Fluid.LateSquare

public import DiffusionWaves.Fluid.BecomesWavesAuxP

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private lemma bw_D_pos (P : FluidPar) : 0 < P.D := by
  have h₁ := P.μ₁_pos
  have h₂ := P.α_pos
  have h₃ : 0 < P.γ - 1 := sub_pos.mpr P.one_lt_γ
  unfold FluidPar.D
  positivity

private lemma bw_scale {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    t - 1 * (C * t ^ (-(1 / 2) : ℝ)) ^ (-2 : ℝ) =
      t * (1 - (C ^ 2)⁻¹) := by
  have h : (t ^ (-(1 / 2) : ℝ)) ^ 2 = t⁻¹ := by
    rw [Real.rpow_neg ht.le, inv_pow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt ht.le]
  have he : 0 < C * t ^ (-(1 / 2) : ℝ) := by positivity
  rw [Real.rpow_neg he.le, Real.rpow_two, mul_pow, h, mul_inv_rev,
    inv_inv, one_mul]
  ring

private lemma bw_inverse {C t : ℝ} (ht : 0 < t) :
    (C * t ^ (-(1 / 2) : ℝ))⁻¹ = t ^ (1 / 2 : ℝ) / C := by
  rw [Real.rpow_neg ht.le, mul_inv_rev, inv_inv]
  exact (div_eq_mul_inv _ _).symm

private lemma bw_eps_tendsto (C : ℝ) :
    Tendsto (fun t : ℝ => C * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  simpa using h.const_mul C

private lemma bw_C_nonneg {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) :
    0 ≤ C := by
  have h := hF.U_sq T le_rfl
  apply le_trans _ h
  unfold sq
  exact integral_nonneg fun _ => sq_nonneg _

private lemma bw_scale_pos {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hC : 0 < C)
    (hq : ∀ᶠ t in atTop, QuietFlow P C T 1 (C * t ^ (-(1 / 2) : ℝ)) t F) :
    0 < 1 - (C ^ 2)⁻¹ := by
  obtain ⟨t, ht, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and hq).exists
  have he := h.early
  rw [bw_scale hC ht] at he
  have hp : 0 < t * (1 - (C ^ 2)⁻¹) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hF.one_le) he
  exact pos_of_mul_pos_right hp ht.le

private lemma bw_large_C {C : ℝ} (hC : 0 < C)
    (h : 0 < 1 - (C ^ 2)⁻¹) : 1 ≤ C := by
  have hi : (C ^ 2)⁻¹ < 1 := by linarith
  have hs : 1 < C ^ 2 := (inv_lt_one₀ (by positivity : 0 < C ^ 2)).mp hi
  nlinarith

private lemma bw_early {C : ℝ} (hC : 0 < C)
    (h : 0 < 1 - (C ^ 2)⁻¹) (R : ℝ) :
    ∀ᶠ t : ℝ in atTop, R ≤ t - 1 * (C * t ^ (-(1 / 2) : ℝ)) ^ (-2 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (R / (1 - (C ^ 2)⁻¹))] with t ht hR
  rw [bw_scale hC ht]
  exact (div_le_iff₀ h).mp hR

private lemma bw_final_pos {C t : ℝ} (hC : 1 ≤ C) (ht : 4 ≤ t)
    {s : ℝ} (hs : s ∈ Icc (t - t ^ (1 / 2 : ℝ) / C) t) :
    0 < s := by
  have ht₀ : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have hr : Real.sqrt t < t := by
    have hsq := Real.sq_sqrt ht₀.le
    have hn := Real.sqrt_nonneg t
    nlinarith
  have hdiv : Real.sqrt t / C ≤ Real.sqrt t := by
    apply (div_le_iff₀ hc).mpr
    exact le_mul_of_one_le_right (Real.sqrt_nonneg t) hC
  have hl := hs.1
  rw [← Real.sqrt_eq_rpow] at hl
  linarith

private lemma bw_sound_neg {γ D m t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (x : ℝ) :
    soundWave γ D (-m) t (-x) = -soundWave γ D m t x := by
  let e := Real.exp (-(m * (γ + 1) / (8 * D)))
  have he : e ≠ 0 := (Real.exp_pos _).ne'
  have hq : hopfQ γ D (-m) = -(hopfQ γ D m) / e := by
    unfold hopfQ
    rw [show -(-m * (γ + 1) / (8 * D)) =
      -(-(m * (γ + 1) / (8 * D))) by ring, Real.exp_neg]
    change e⁻¹ - 1 = -(e - 1) / e
    field_simp
    <;> ring
  have hp : hopfPhi γ D (-m) t (-x) = hopfPhi γ D m t x / e := by
    unfold hopfPhi
    rw [hq, show -x / Real.sqrt (4 * D * t) =
      -(x / Real.sqrt (4 * D * t)) from neg_div _ _, errE_neg]
    change 1 + (-(e - 1) / e) * (1 - errE (x / Real.sqrt (4 * D * t))) =
      (1 + (e - 1) * errE (x / Real.sqrt (4 * D * t))) / e
    field_simp
    <;> ring
  have hk : heatWave D 1 t (-x) = heatWave D 1 t x := by
    simp [heatWave]
  rw [soundWave_formula hD ht, soundWave_formula hD ht, hq, hp, hk]
  have hφ := (hopfPhi_pos γ D m t x).ne'
  field_simp
  <;> ring

private lemma bw_mirror_iter (k : ℝ → ℝ → ℝ) (j : ℕ) :
    ((dy^[j] (fun t y => k t (-y)) = fun t y => (dy^[j] k) t (-y)) ∧
      (dy^[j] (fun t y => -k t (-y)) = fun t y => -(dy^[j] k) t (-y))) ∨
    ((dy^[j] (fun t y => k t (-y)) = fun t y => -(dy^[j] k) t (-y)) ∧
      (dy^[j] (fun t y => -k t (-y)) = fun t y => (dy^[j] k) t (-y))) := by
  induction j with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ j ih =>
    rcases ih with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · right
      simp only [Function.iterate_succ_apply', h₁, h₂]
      constructor <;> funext t y <;> simp [dy, deriv_comp_neg]
    · left
      simp only [Function.iterate_succ_apply', h₁, h₂]
      constructor <;> funext t y <;> simp [dy, deriv_comp_neg]

private lemma bw_mirror_abs (k : ℝ → ℝ → ℝ) (j : ℕ) (t y : ℝ) :
    |(dy^[j] (fun s x => k s (-x))) t y| = |(dy^[j] k) t (-y)| ∧
    |(dy^[j] (fun s x => -k s (-x))) t y| = |(dy^[j] k) t (-y)| := by
  rcases bw_mirror_iter k j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [h₁, h₂]

private lemma bw_mirror_DU (F : Flow) (j : ℕ) :
    F.mirror.absDU j = fun t y => F.absDU j t (-y) := by
  have hp : F.mirror.p' = fun t y => F.p' t (-y) := rfl
  funext t y
  unfold Flow.absDU
  rw [hp]
  change |(dy^[j] (fun s x => F.p' s (-x))) t y| +
    |(dy^[j] (fun s x => -F.u s (-x))) t y| +
    |(dy^[j] (fun s x => F.w₁ s (-x))) t y| +
    |(dy^[j] (fun s x => F.w₂ s (-x))) t y| +
    |(dy^[j] (fun s x => F.S s (-x))) t y| = _
  rw [(bw_mirror_abs F.p' j t y).1, (bw_mirror_abs F.u j t y).2,
    (bw_mirror_abs F.w₁ j t y).1, (bw_mirror_abs F.w₂ j t y).1,
    (bw_mirror_abs F.S j t y).1]

private lemma bw_mirror_DR (F : Flow) (j : ℕ) :
    F.mirror.absDR j = fun t y => F.absDR j t (-y) := by
  funext t y
  unfold Flow.absDR
  change |(dy^[j] (fun s x => F.Ru s (-x))) t y| +
    |(dy^[j] (fun s x => -F.R₁ s (-x))) t y| +
    |(dy^[j] (fun s x => -F.R₂ s (-x))) t y| +
    |(dy^[j] (fun s x => -F.RS s (-x))) t y| = _
  rw [(bw_mirror_abs F.Ru j t y).1, (bw_mirror_abs F.R₁ j t y).2,
    (bw_mirror_abs F.R₂ j t y).2, (bw_mirror_abs F.RS j t y).2]

private lemma bw_sq_neg (k : ℝ → ℝ → ℝ) :
    sq (fun t y => k t (-y)) = sq k := by
  funext t
  unfold sq
  exact integral_neg_eq_self (fun y => k t y ^ 2) volume

private lemma bw_mirror_quiet {P : FluidPar} {C T Λ ε t : ℝ} {F : Flow}
    (h : QuietFlow P C T Λ ε t F) :
    QuietFlow P C T Λ ε t F.mirror := by
  refine ⟨h.early, ?_, ?_, ?_, ?_⟩
  · intro s hs y
    rw [(Flow.mirror_waves P F s y).2.2.2.2.2.2.2, bw_mirror_DU]
    exact h.size s hs (-y)
  · intro s hs
    simp only [bw_mirror_DU, bw_mirror_DR, bw_sq_neg]
    exact h.first s hs
  · simp only [bw_mirror_DU, bw_mirror_DR, bw_sq_neg]
    exact h.second
  · simp only [bw_mirror_DR, bw_sq_neg]
    exact h.third

private def bw_mirror_mass (m : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-m 1, -m 0, m 2, m 3, m 4]

private lemma bw_mirror_z (P : FluidPar) (F : Flow) (m : Fin 5 → ℝ)
    (i : Fin 5) :
    ∃ j : Fin 5,
      (F.mirror.z P i = (fun t y => -F.z P j t (-y)) ∧
        bw_mirror_mass m i = -m j) ∨
      (F.mirror.z P i = (fun t y => F.z P j t (-y)) ∧
        bw_mirror_mass m i = m j) := by
  fin_cases i
  · refine ⟨1, Or.inl ⟨?_, rfl⟩⟩
    funext t y
    exact (Flow.mirror_waves P F t y).2.2.1
  · refine ⟨0, Or.inl ⟨?_, rfl⟩⟩
    funext t y
    exact (Flow.mirror_waves P F t y).2.2.2.1
  · refine ⟨2, Or.inr ⟨?_, rfl⟩⟩
    funext t y
    exact (Flow.mirror_waves P F t y).2.2.2.2.1
  · refine ⟨3, Or.inr ⟨?_, rfl⟩⟩
    funext t y
    exact (Flow.mirror_waves P F t y).2.2.2.2.2.1
  · refine ⟨4, Or.inr ⟨?_, rfl⟩⟩
    funext t y
    exact (Flow.mirror_waves P F t y).2.2.2.2.2.2.1

private lemma bw_mirror_K {P : FluidPar} {F : Flow} {T K : ℝ}
    (hK : ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K) :
    ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.mirror.z P i t y| ≤ K := by
  intro t ht i y₁ y₂
  obtain ⟨j, h | h⟩ := bw_mirror_z P F (fun _ => 0) i
  · rw [h.1, intervalIntegral.integral_neg, abs_neg,
      intervalIntegral.integral_comp_neg]
    exact hK t ht j (-y₂) (-y₁)
  · rw [h.1, intervalIntegral.integral_comp_neg]
    exact hK t ht j (-y₂) (-y₁)

private lemma bw_mirror_int {P : FluidPar} {F : Flow} {T : ℝ}
    (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume) :
    ∀ t ≥ T, ∀ i, Integrable (F.mirror.z P i t) volume := by
  intro t ht i
  obtain ⟨j, h | h⟩ := bw_mirror_z P F (fun _ => 0) i
  · rw [h.1]
    exact ((hi t ht j).comp_neg).neg
  · rw [h.1]
    exact (hi t ht j).comp_neg

private lemma bw_mirror_limit {P : FluidPar} {F : Flow} {m : Fin 5 → ℝ}
    (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i))) :
    ∀ i, Tendsto (fun t => ∫ y, F.mirror.z P i t y) atTop
      (𝓝 (bw_mirror_mass m i)) := by
  intro i
  obtain ⟨j, h | h⟩ := bw_mirror_z P F m i
  · rw [h.1, h.2]
    simp only [integral_neg, integral_neg_eq_self]
    exact (hm j).neg
  · rw [h.1, h.2]
    simp only [integral_neg_eq_self]
    exact hm j

open BecomesWavesAux in
set_option maxHeartbeats 1600000 in
/-- For late times all hypotheses of a window hold. -/
private lemma bw_windows (P : FluidPar) {C K T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hq : ∀ᶠ t in atTop, QuietFlow P C T 1 (C * t ^ (-(1 / 2) : ℝ)) t F)
    (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume)
    {m : Fin 5 → ℝ} (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i)))
    (hC : 0 < C) :
    ∃ T₀ : ℝ, ∃ S ≥ (1 : ℝ), ∃ K' ≥ (1 : ℝ), ∃ A : ℝ, 6 * C ≤ A ∧ S * K' ≤ A ∧
      ∃ B ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∃ N₁ ≥ (1 : ℝ), ∃ N₂ ≥ (1 : ℝ), ∃ N₃ ≥ (1 : ℝ),
      ∃ L ≥ (1 : ℝ),
      (∀ K ≥ (1 : ℝ), ∀ (T t y₀ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ),
        T₀ ≤ T → LateFlow P C T F Jst → T < t →
        (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        (β = fun _ _ => 0) ∨ β = F.betaW P →
        BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ →
        (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
          (ψ s y * (F.absU s y ^ 2 + β s y ^ 2))) ≤ ENNReal.ofReal (S * K)) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ t in atTop, ∃ U, bwWindow P F Jst m C U A S K' B κ N₁ N₂ N₃ δ L T₀ t
        (C * t ^ (-(1 / 2) : ℝ)) := by
  have hscale := bw_scale_pos hF hC hq
  have hc := bw_large_C hC hscale
  obtain ⟨T₀, hT₀, S, hS, hsq⟩ := late_square P hc
  let K' := max K 1
  have hK' : 1 ≤ K' := le_max_right _ _
  let A := max (S * K') (6 * C)
  have hSA : S * K' ≤ A := le_max_left _ _
  have hCA : 6 * C ≤ A := le_max_right _ _
  have hA : 1 ≤ A := by linarith
  obtain ⟨B, hB, T₂, hT₂, hcross⟩ := quiet_cross P hc hA
  obtain ⟨κ₀, hκ₀, hzero⟩ := cross_zero hF hs
  obtain ⟨κ₁, hκ₁, hsm₁⟩ := quiet_small (qsDpos P) hA
  obtain ⟨κ₂, hκ₂, hsm₂⟩ := quiet_small P.α_pos hA
  obtain ⟨κ₃, hκ₃, hsm₃⟩ := quiet_small P.μ₂_pos hA
  obtain ⟨κ₄, hκ₄, N₁, hN₁, hw₁⟩ := bwWeight (qsDpos P) hA
  obtain ⟨κ₅, hκ₅, N₂, hN₂, hw₂⟩ := bwWeight P.α_pos hA
  obtain ⟨κ₆, hκ₆, N₃, hN₃, hw₃⟩ := bwWeight P.μ₂_pos hA
  let κ := min κ₀ (min κ₁ (min κ₂ (min κ₃ (min κ₄ (min κ₅ κ₆)))))
  have hκ : 0 < κ := by unfold κ; positivity
  have k₀ : κ ≤ κ₀ := min_le_left _ _
  have k₁' : κ ≤ min κ₁ (min κ₂ (min κ₃ (min κ₄ (min κ₅ κ₆)))) := min_le_right _ _
  have k₁ : κ ≤ κ₁ := k₁'.trans (min_le_left _ _)
  have k₂' := k₁'.trans (min_le_right _ _)
  have k₂ : κ ≤ κ₂ := k₂'.trans (min_le_left _ _)
  have k₃' := k₂'.trans (min_le_right _ _)
  have k₃ : κ ≤ κ₃ := k₃'.trans (min_le_left _ _)
  have k₄' := k₃'.trans (min_le_right _ _)
  have k₄ : κ ≤ κ₄ := k₄'.trans (min_le_left _ _)
  have k₅' := k₄'.trans (min_le_right _ _)
  have k₅ : κ ≤ κ₅ := k₅'.trans (min_le_left _ _)
  have k₆ : κ ≤ κ₆ := k₅'.trans (min_le_right _ _)
  obtain ⟨L, hL, ρ, hρ, hpt⟩ := bwPointwise P hc hκ
  refine ⟨T₀, S, hS, K', hK', A, hCA, hSA, B, hB, κ, hκ, N₁, hN₁, N₂, hN₂, N₃, hN₃, L, hL,
    hsq, ?_⟩
  intro δ hδ
  obtain ⟨T₁, hT₁, hz⟩ := hzero (δ ^ 2) (by positivity)
  obtain ⟨ε₀, hε₀, hcr⟩ := hcross 1 le_rfl δ hδ
  obtain ⟨ε₁, hε₁, hs₁⟩ := hsm₁ 1 le_rfl δ hδ
  obtain ⟨ε₂, hε₂, hs₂⟩ := hsm₂ 1 le_rfl δ hδ
  obtain ⟨ε₃, hε₃, hs₃⟩ := hsm₃ 1 le_rfl δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.1 (primitives_converge hF hK hs hi hm δ hδ)
  have heps := bw_eps_tendsto C
  filter_upwards [hq, eventually_gt_atTop (0 : ℝ),
    bw_early hC hscale T₀, bw_early hC hscale T₁,
    bw_early hC hscale T₂, bw_early hC hscale R,
    heps.eventually (gt_mem_nhds hε₀.1),
    heps.eventually (gt_mem_nhds hε₁.1),
    heps.eventually (gt_mem_nhds hε₂.1),
    heps.eventually (gt_mem_nhds hε₃.1),
    heps.eventually (gt_mem_nhds hρ),
    heps.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    heps.eventually (gt_mem_nhds (by positivity : 0 < δ ^ 2))]
    with t hqt ht ht₀ ht₁ ht₂ htR he₀ he₁ he₂ he₃ heρ he₈ heδ
  generalize hεd : C * t ^ (-(1 / 2) : ℝ) = ε at hqt ht₀ ht₁ ht₂ htR he₀ he₁ he₂ he₃ heρ he₈ heδ ⊢
  have he : 0 < ε := by rw [← hεd]; positivity
  have hp : 0 < ε ^ (-2 : ℝ) := by positivity
  let U := t - 1 * ε ^ (-2 : ℝ)
  have hU : T ≤ U := hqt.early
  have hl : LateFlow P C U F Jst := hF.later hU
  have hq' : QuietFlow P C U 1 ε t F :=
    ⟨le_rfl, hqt.size, hqt.first, hqt.second, hqt.third⟩
  have hUl : U ≤ t - 1 * ε ^ (-2 : ℝ) / 2 := by unfold U; linarith
  have hsc : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, 0 < s ∧ waveScale s ≤ 2 * ε :=
    fun s hs' => bwScaleBound hc ht hεd.symm hs'.1
  refine ⟨U, ⟨⟨he, he₈⟩, hεd.symm, heδ.le, ht, hl, hq', hUl, ht₀, ?_, bwWt_mono hw₁ k₄,
    bwWt_mono hw₂ k₅, bwWt_mono hw₃ k₆, bwSm_mono (hs₁ ε ⟨he, he₁⟩) k₁,
    bwSm_mono (hs₂ ε ⟨he, he₂⟩) k₂, bwSm_mono (hs₃ ε ⟨he, he₃⟩) k₃, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs' i y₁ y₂
    exact (hK s (hU.trans hs') i y₁ y₂).trans (le_max_left _ _)
  · intro a ha b hb y₀ ψ hψ hen
    have h := (hcr ε ⟨he, he₀⟩ U t F Jst ht₂ hl hq' a ha b hb y₀ ψ).1 hψ hen
    simpa only [inv_one, mul_one] using h
  · intro a ha b hb y₀ ψ D hD hψ
    exact ((hcr ε ⟨he, he₀⟩ U t F Jst ht₂ hl hq' a ha b hb y₀ ψ).2 D hD hψ).2
  · intro a ha b hab y₀ ψ hβκ hβ hψ
    exact hz a (ht₁.trans ha) b hab y₀ (F.betaW P) ψ hβ (fun s hs' y => (hβκ s hs' y).trans k₀) hψ
  · intro s hs'
    have hUs : U ≤ s := hUl.trans hs'.1
    refine hpt ε ⟨he, heρ⟩ U s F Jst hl hUs (hq'.size s hs') ?_
    intro y
    have h₁ := hs s (hU.trans hUs) y
    rw [waveScale_eq (hsc s hs').1] at h₁
    have h₂ := hF.J_le s (hU.trans hUs) y
    have h₃ := mul_le_mul_of_nonneg_left (hsc s hs').2 hC.le
    have h₄ : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
    have h₅ : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
    have h₆ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
    linarith
  · intro s hs' i x y
    have hUs : U ≤ s := hUl.trans hs'.1
    exact bwPrim ((hi s (hU.trans hUs) i).sub (bwStarInt P m i (hsc s hs').1))
      (hR s (htR.trans hUs) i) x y

open BecomesWavesAux in
private lemma bw_forward (P : FluidPar) {C K T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hq : ∀ᶠ t in atTop, QuietFlow P C T 1 (C * t ^ (-(1 / 2) : ℝ)) t F)
    (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume)
    {m : Fin 5 → ℝ} (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i)))
    (hC : 0 < C) :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop,
      ∀ s ∈ Icc (t - t ^ (1 / 2 : ℝ) / C) t, ∀ y,
        |F.rp P s y - soundWave P.γ P.D (m 0) s (y - Real.sqrt P.γ * s)| ≤
          η * t ^ (-(1 / 2) : ℝ) ∧
        |F.S s y - heatWave P.α (m 2) s y| +
        |F.w₁ s y - heatWave P.μ₂ (m 3) s y| +
        |F.w₂ s y - heatWave P.μ₂ (m 4) s y| ≤ η * t ^ (-(1 / 2) : ℝ) := by
  have hc := bw_large_C hC (bw_scale_pos hF hC hq)
  obtain ⟨T₀, S, hS, K', hK', A, hCA, hSA, B, hB, κ, hκ, N₁, hN₁, N₂, hN₂, N₃, hN₃, L, hL,
    hsq, hw⟩ := bw_windows P hF hK hs hq hi hm hC
  obtain ⟨G, hG, hest⟩ := bwWindow_estimate P m
  have hγ := qsGamma P
  have hα := P.α_pos
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  have hL₀ : 0 < L := by linarith
  have hG₀ : 0 < G := by linarith
  have n₁ : 0 < N₁ := by linarith
  have n₂ : 0 < N₂ := by linarith
  have n₃ : 0 < N₃ := by linarith
  let M₁ := bwSoundConst P C A B L G N₁
  let M₂ := bwSlowConst P C L G N₂
  let M₃ := bwSlowConst P C L G N₃
  have hM₁ : 0 < M₁ := by unfold M₁ bwSoundConst; positivity
  have hM₂ : 0 < M₂ := by unfold M₂ bwSlowConst; positivity
  have hM₃ : 0 < M₃ := by unfold M₃ bwSlowConst; positivity
  intro η hη
  let M := M₁ + (M₂ + M₃ + M₃)
  have hM : 0 < M := by unfold M; positivity
  let δ := min 1 (η / (M * C))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hbound : δ * (M * C) ≤ η :=
    (le_div_iff₀ (by positivity : 0 < M * C)).mp (min_le_right _ _)
  filter_upwards [hw δ hδ, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  obtain ⟨U, W⟩ := ht
  intro s hs' y
  have hs'' : s ∈ Icc (t - (C * t ^ (-(1 / 2) : ℝ))⁻¹) t := by
    rw [bw_inverse ht₀]
    exact hs'
  have hr : 0 < t ^ (-(1 / 2) : ℝ) := by positivity
  have hb : ∀ N : ℝ, N ≤ M →
      N * (δ * (C * t ^ (-(1 / 2) : ℝ))) ≤ η * t ^ (-(1 / 2) : ℝ) := by
    intro N hN
    have h₁ := mul_le_mul_of_nonneg_right hN
      (by positivity : 0 ≤ δ * (C * t ^ (-(1 / 2) : ℝ)))
    have h₂ := mul_le_mul_of_nonneg_right hbound hr.le
    linarith
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hest hc hCA hSA hS hK' hB hκ hN₁ hN₂ hN₃ hL hδ
    (min_le_left _ _) hsq W s hs'' y
  refine ⟨h₁.trans (hb M₁ (by unfold M; linarith)), ?_⟩
  refine (add_le_add (add_le_add h₂ h₃) h₄).trans ?_
  refine le_trans (le_of_eq ?_) (hb (M₂ + M₃ + M₃) (by unfold M; linarith))
  unfold M₂ M₃
  ring

private lemma bw_backward (P : FluidPar) {C K T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hq : ∀ᶠ t in atTop, QuietFlow P C T 1 (C * t ^ (-(1 / 2) : ℝ)) t F)
    (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume)
    {m : Fin 5 → ℝ} (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i)))
    (hC : 0 < C) :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop,
      ∀ s ∈ Icc (t - t ^ (1 / 2 : ℝ) / C) t, ∀ y,
        |F.rm P s y - soundWave P.γ P.D (m 1) s (y + Real.sqrt P.γ * s)| ≤
          η * t ^ (-(1 / 2) : ℝ) := by
  have hc := bw_large_C hC (bw_scale_pos hF hC hq)
  have hs' : ∀ t ≥ T, ∀ y,
      F.mirror.absU t y + Jst t (-y) ≤ C * t ^ (-(1 / 2) : ℝ) := by
    intro t ht y
    rw [(Flow.mirror_waves P F t y).2.2.2.2.2.2.2]
    exact hs t ht (-y)
  have hq' : ∀ᶠ t in atTop,
      QuietFlow P C T 1 (C * t ^ (-(1 / 2) : ℝ)) t F.mirror :=
    hq.mono fun _ h => bw_mirror_quiet h
  intro η hη
  have hf := bw_forward P hF.mirror (bw_mirror_K hK) hs' hq'
    (bw_mirror_int hi) (bw_mirror_limit hm) hC η hη
  filter_upwards [hf, eventually_ge_atTop (4 : ℝ)] with t ht ht₀
  intro s hs'' y
  have hs₀ := bw_final_pos hc ht₀ hs''
  have h := (ht s hs'' (-y)).1
  rw [(Flow.mirror_waves P F s (-y)).1, neg_neg] at h
  change |-F.rm P s y -
    soundWave P.γ P.D (-(m 1)) s (-y - Real.sqrt P.γ * s)| ≤ _ at h
  rw [show -y - Real.sqrt P.γ * s = -(y + Real.sqrt P.γ * s) by ring,
    bw_sound_neg (bw_D_pos P) hs₀, neg_sub_neg, abs_sub_comm] at h
  exact h

private lemma bw_flat {P : FluidPar} {T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P 0 T F Jst)
    (t : ℝ) (ht : T ≤ t) (y : ℝ) :
    F.p t y = 1 ∧ F.u t y = 0 ∧ F.S t y = 0 ∧
      F.w₁ t y = 0 ∧ F.w₂ t y = 0 ∧ dy F.u t y = 0 := by
  have h := hF.size t ht y
  rw [zero_mul] at h
  have hj := hF.J_le t ht y
  have h₂ : 0 ≤ F.absDU 2 t y := by unfold Flow.absDU; positivity
  have hR : 0 ≤ F.absDR 0 t y := by unfold Flow.absDR; positivity
  have h₁ : 0 ≤ F.absDU 1 t y := by unfold Flow.absDU; positivity
  have hu : F.absU t y ≤ 0 := by linarith
  have hu' : 0 ≤ F.absU t y := by unfold Flow.absU; positivity
  have hd : F.absDU 1 t y ≤ 0 := by linarith
  unfold Flow.absU Flow.p' at hu
  have hp : |F.p t y - 1| ≤ 0 := by
    linarith [abs_nonneg (F.u t y), abs_nonneg (F.S t y),
      abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
  have hv : |F.u t y| ≤ 0 := by
    linarith [abs_nonneg (F.p t y - 1), abs_nonneg (F.S t y),
      abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
  have hS : |F.S t y| ≤ 0 := by
    linarith [abs_nonneg (F.p t y - 1), abs_nonneg (F.u t y),
      abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
  have hw₁ : |F.w₁ t y| ≤ 0 := by
    linarith [abs_nonneg (F.p t y - 1), abs_nonneg (F.u t y),
      abs_nonneg (F.S t y), abs_nonneg (F.w₂ t y)]
  have hw₂ : |F.w₂ t y| ≤ 0 := by
    linarith [abs_nonneg (F.p t y - 1), abs_nonneg (F.u t y),
      abs_nonneg (F.S t y), abs_nonneg (F.w₁ t y)]
  change |dy F.p' t y| + |dy F.u t y| + |dy F.w₁ t y| +
    |dy F.w₂ t y| + |dy F.S t y| ≤ 0 at hd
  have hdu : |dy F.u t y| ≤ 0 := by
    linarith [abs_nonneg (dy F.p' t y), abs_nonneg (dy F.w₁ t y),
      abs_nonneg (dy F.w₂ t y), abs_nonneg (dy F.S t y)]
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hp), abs_nonpos_iff.mp hv,
    abs_nonpos_iff.mp hS, abs_nonpos_iff.mp hw₁, abs_nonpos_iff.mp hw₂,
    abs_nonpos_iff.mp hdu⟩

private lemma bw_flat_mass {P : FluidPar} {T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P 0 T F Jst)
    {m : Fin 5 → ℝ}
    (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i))) :
    ∀ i, m i = 0 := by
  intro i
  have hz : ∀ᶠ t in atTop, (∫ y, F.z P i t y) = 0 := by
    filter_upwards [eventually_ge_atTop T] with t ht
    have he : F.z P i t = fun _ => 0 := by
      funext y
      obtain ⟨hp, hu, hS, hw₁, hw₂, hdu⟩ := bw_flat hF t ht y
      fin_cases i <;>
        simp [Flow.z, Flow.τ, Flow.St, hp, hu, hS, hw₁, hw₂, hdu]
    rw [he]
    simp
  have hlim : Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (hm i) hlim

/-- **The fluid part of Theorem 7.1 (Propositions 7.5 and 7.6).** One solution whose amplitude is of the order `t^{-1/2}` and whose five waves have integrals that converge
to `m i`. Then the Riemann invariants, the entropy and the shear flow are the five diffusion waves up to `o(t^{-1/2})`. -/
theorem fluid_becomes_waves (P : FluidPar) {C K T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K) (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hq : ∀ᶠ t in atTop, QuietFlow P C T 1 (C * t ^ (-(1 / 2) : ℝ)) t F) (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume)
    {m : Fin 5 → ℝ} (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i))) :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ s ∈ Icc (t - t ^ (1 / 2 : ℝ) / C) t, ∀ y,
      |F.rp P s y - soundWave P.γ P.D (m 0) s (y - Real.sqrt P.γ * s)| + |F.rm P s y - soundWave P.γ P.D (m 1) s (y + Real.sqrt P.γ * s)| +
        |F.S s y - heatWave P.α (m 2) s y| + |F.w₁ s y - heatWave P.μ₂ (m 3) s y| + |F.w₂ s y - heatWave P.μ₂ (m 4) s y| ≤
          η * t ^ (-(1 / 2) : ℝ) := by
  intro η hη
  rcases (bw_C_nonneg hF).eq_or_lt with hC | hC
  · subst C
    have hm₀ := bw_flat_mass hF hm
    filter_upwards [eventually_ge_atTop T] with t ht
    intro s hs' y
    have hst : s = t := by simpa using hs'
    subst s
    have ht₀ : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans hF.one_le ht)
    obtain ⟨hp, hu, hS, hw₁, hw₂, hdu⟩ := bw_flat hF t ht y
    have hnonneg : 0 ≤ η * t ^ (-(1 / 2) : ℝ) := by positivity
    simpa [Flow.rp, Flow.rm, hp, hu, hS, hw₁, hw₂, hm₀, heatWave,
      soundWave_formula (bw_D_pos P) ht₀, hopfQ] using hnonneg
  · have hη' : 0 < η / 3 := by positivity
    have hp := bw_forward P hF hK hs hq hi hm hC (η / 3) hη'
    have hn := bw_backward P hF hK hs hq hi hm hC (η / 3) hη'
    filter_upwards [hp, hn] with t ht ht'
    intro s hs' y
    obtain ⟨hr, hw⟩ := ht s hs' y
    have hl := ht' s hs' y
    linarith

end DiffusionWaves
