-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Primitive

public import DiffusionWaves.Fluid.QuietEntropy

public import DiffusionWaves.Fluid.QuietSound

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private lemma dy_iter_neg (k : ℝ → ℝ → ℝ) (c : ℝ) (j : ℕ) :
    (dy^[j] fun t y => c * k t (-y)) = fun t y => c * (-1) ^ j * (dy^[j] k) t (-y) := by
  induction j with
  | zero => funext t y; simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext t y
    unfold dy
    rw [deriv_const_mul_field, deriv_comp_neg]
    ring

private lemma abs_dy_iter_neg (k : ℝ → ℝ → ℝ) (j : ℕ) (t y : ℝ) : |(dy^[j] fun t y => k t (-y)) t y| = |(dy^[j] k) t (-y)| := by
  have h := dy_iter_neg k 1 j
  simp only [one_mul] at h
  rw [h]; simp [abs_mul]

private lemma abs_dy_iter_neg' (k : ℝ → ℝ → ℝ) (j : ℕ) (t y : ℝ) : |(dy^[j] fun t y => -k t (-y)) t y| = |(dy^[j] k) t (-y)| := by
  have h := dy_iter_neg k (-1) j
  simp only [neg_one_mul] at h
  rw [h]; simp [abs_mul]

private lemma mirror_absDU (F : Flow) (j : ℕ) : F.mirror.absDU j = fun t y => F.absDU j t (-y) := by
  funext t y
  unfold Flow.absDU
  rw [show F.mirror.p' = fun t y => F.p' t (-y) from rfl, show F.mirror.u = fun t y => -F.u t (-y) from rfl,
    show F.mirror.w₁ = fun t y => F.w₁ t (-y) from rfl, show F.mirror.w₂ = fun t y => F.w₂ t (-y) from rfl,
    show F.mirror.S = fun t y => F.S t (-y) from rfl]
  simp only [abs_dy_iter_neg, abs_dy_iter_neg']

private lemma mirror_absDR (F : Flow) (j : ℕ) : F.mirror.absDR j = fun t y => F.absDR j t (-y) := by
  funext t y
  unfold Flow.absDR
  rw [show F.mirror.Ru = fun t y => F.Ru t (-y) from rfl, show F.mirror.R₁ = fun t y => -F.R₁ t (-y) from rfl,
    show F.mirror.R₂ = fun t y => -F.R₂ t (-y) from rfl, show F.mirror.RS = fun t y => -F.RS t (-y) from rfl]
  simp only [abs_dy_iter_neg, abs_dy_iter_neg']

private lemma sq_neg (k : ℝ → ℝ → ℝ) : sq (fun t y => k t (-y)) = sq k := by
  funext t
  exact integral_neg_eq_self (fun y => k t y ^ 2) volume

private lemma QuietFlow.mirror {P : FluidPar} {C T Λ ε t : ℝ} {F : Flow} (h : QuietFlow P C T Λ ε t F) : QuietFlow P C T Λ ε t F.mirror where
  early := h.early
  size := fun s hs y => by
    rw [(Flow.mirror_waves P F s y).2.2.2.2.2.2.2, mirror_absDU]
    exact h.size s hs (-y)
  first := by simpa only [mirror_absDU, mirror_absDR, sq_neg] using h.first
  second := by simpa only [mirror_absDU, mirror_absDR, sq_neg] using h.second
  third := by simpa only [mirror_absDU, mirror_absDR, sq_neg] using h.third

private lemma mirror_primitive {P : FluidPar} {K s : ℝ} {F : Flow} (h : ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) (i : Fin 5) (y₁ y₂ : ℝ) :
    |∫ y in y₁..y₂, F.mirror.z P i s y| ≤ K := by
  have hneg : ∀ j : Fin 5, |∫ y in y₁..y₂, F.z P j s (-y)| ≤ K := fun j => by
    rw [intervalIntegral.integral_comp_neg (fun y => F.z P j s y)]; exact h j _ _
  have hw := fun y => Flow.mirror_waves P F s y
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [(hw _).2.2.1, intervalIntegral.integral_neg, abs_neg]; exact hneg 1
  · simp only [(hw _).2.2.2.1, intervalIntegral.integral_neg, abs_neg]; exact hneg 0
  · simp only [(hw _).2.2.2.2.1]; exact hneg 2
  · simp only [(hw _).2.2.2.2.2.1]; exact hneg 3
  · simp only [(hw _).2.2.2.2.2.2.1]; exact hneg 4

private lemma sub_one_le_rpow {a q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hq : 1 / 2 ≤ q) (hq2 : q ≤ 3 / 2) : |q - 1| ≤ 6 / a * |q ^ a - 1| := by
  have hq0 : 0 < q := by linarith
  have hrw : q ^ a = Real.exp (a * Real.log q) := by rw [Real.rpow_def_of_pos hq0, mul_comm]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, hrw]
  rcases le_total 1 q with h | h
  · have h1 : 0 ≤ Real.log q := Real.log_nonneg h
    have h2 : a * Real.log q + 1 ≤ Real.exp (a * Real.log q) := Real.add_one_le_exp _
    have h3 : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos hq0
    have h4 : q - 1 ≤ 3 / 2 * Real.log q := by
      have : q - 1 = q * (1 - q⁻¹) := by field_simp
      rw [this]
      have h5 : 0 ≤ 1 - q⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ h)
      nlinarith
    have h6 : 0 ≤ a * Real.log q := by positivity
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  · have h1 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq0
    have h2 : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos hq0
    have h3 : q⁻¹ ≤ 2 := by rw [inv_le_comm₀ hq0 two_pos]; linarith
    have h4 : Real.exp (a * Real.log q) * (1 - a * Real.log q) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a * Real.log q))) (Real.exp_pos (a * Real.log q)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      linarith
    have h5 : 0 ≤ -Real.log q := by linarith
    have h6 : 0 ≤ a * -Real.log q := by positivity
    have h7 : a * -Real.log q ≤ 1 := by nlinarith
    have h8 : Real.exp (a * Real.log q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have h9 : a * -Real.log q ≤ 2 * (1 - Real.exp (a * Real.log q)) := by
      nlinarith [Real.exp_pos (a * Real.log q)]
    nlinarith

private lemma absU_le_waves (P : FluidPar) : ∃ M ≥ (0 : ℝ), ∀ (F : Flow) (s y : ℝ), 1 / 2 ≤ F.p s y → F.p s y ≤ 3 / 2 →
    F.absU s y ≤ (M + 1) * (|F.rp P s y| + |F.rm P s y|) + (|F.S s y| + |F.w₁ s y| + |F.w₂ s y|) := by
  have hγ := P.one_lt_γ
  have hg : 0 < P.γ - 1 := by linarith
  have hγ0 : 0 < P.γ := by linarith
  have hr : 0 < Real.sqrt P.γ := Real.sqrt_pos.2 hγ0
  obtain ⟨a, ha⟩ : ∃ a, a = (P.γ - 1) / (2 * P.γ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith
  refine ⟨6 / a * ((P.γ - 1) / (4 * Real.sqrt P.γ)), by positivity, fun F s y h1 h2 => ?_⟩
  have hp := sub_one_le_rpow ha0 ha1 h1 h2
  have hd : F.p s y ^ a - 1 = (P.γ - 1) / (4 * Real.sqrt P.γ) * (F.rp P s y - F.rm P s y) := by
    unfold Flow.rp Flow.rm; rw [← ha]; field_simp; ring
  have hu : F.u s y = (F.rp P s y + F.rm P s y) / 2 := by unfold Flow.rp Flow.rm; ring
  rw [hd, abs_mul, abs_of_pos (by positivity : 0 < (P.γ - 1) / (4 * Real.sqrt P.γ)), ← mul_assoc] at hp
  have h3 : |F.p s y - 1| ≤ 6 / a * ((P.γ - 1) / (4 * Real.sqrt P.γ)) * (|F.rp P s y| + |F.rm P s y|) :=
    hp.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  have h4 : |F.u s y| ≤ |F.rp P s y| + |F.rm P s y| := by
    rw [hu, abs_div, abs_two]
    have := abs_add_le (F.rp P s y) (F.rm P s y)
    have := abs_nonneg (F.rp P s y); have := abs_nonneg (F.rm P s y)
    linarith
  unfold Flow.absU Flow.p'
  linarith

/-- **The fluid part of the proof of Theorem 6.1:** after a long time with the amplitude `ε` bounded primitives make the amplitude much smaller.
The constant `C'` does not depend on `Λ`. -/
theorem quiet_is_smaller (P : FluidPar) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) : ∃ C' ≥ (1 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ η > (0 : ℝ),
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → QuietFlow P C T Λ ε t F →
      (∀ s ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        ∀ s ∈ Icc (t - ε⁻¹) t, ∀ y, F.absU s y ≤ (C' * Λ ^ (-(1 / 2) : ℝ) + η) * ε := by
  obtain ⟨A, hA, Ta, hTa, hent⟩ := quiet_entropy P hC hK
  obtain ⟨B, hB, Tb, hTb, hsound⟩ := quiet_sound P hC hK
  obtain ⟨M, hM, habs⟩ := absU_le_waves P
  refine ⟨2 * (M + 1) * B + A, by nlinarith, max Ta Tb, hTa.trans (le_max_left _ _), fun Λ hΛ η hη => ?_⟩
  have hN : 0 < 2 * (M + 1) + 1 := by linarith
  obtain ⟨ε₁, hε₁, h₁⟩ := hent Λ hΛ (η / (2 * (M + 1) + 1)) (div_pos hη hN)
  obtain ⟨ε₂, hε₂, h₂⟩ := hsound Λ hΛ (η / (2 * (M + 1) + 1)) (div_pos hη hN)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (min ε₁ ε₂) (1 / (2 * C)), ⟨lt_min (lt_min hε₁.1 hε₂.1) (by positivity), (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt hε₁.2)⟩,
    fun ε hε T t F Jst hT hF hQ hprim s hs y => ?_⟩
  have hεa : ε ∈ Ioo (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεb : ε ∈ Ioo (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hεC : C * ε ≤ 1 / 2 := by
    have h := (hε.2.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hε0 := hε.1
  have hε2 : ε ≤ 1 / 2 := by nlinarith
  have hp2 : ε ^ (-2 : ℝ) = ε⁻¹ * ε⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, ← mul_inv]; norm_cast; rw [pow_two]
  have hinv : 2 ≤ ε⁻¹ := by rw [le_inv_comm₀ two_pos hε0]; linarith
  have hlen : ε⁻¹ ≤ Λ * ε ^ (-2 : ℝ) / 2 := by
    rw [hp2]
    have : 1 * (2 * ε⁻¹) ≤ Λ * (ε⁻¹ * ε⁻¹) := mul_le_mul hΛ (mul_le_mul_of_nonneg_right hinv (by linarith)) (by linarith) (by linarith)
    linarith
  have hsI : s ∈ Icc (t - Λ * ε ^ (-2 : ℝ) / 2) t := ⟨by linarith [hs.1], hs.2⟩
  have hsize := (hQ.size s hsI y).1
  have hp : |F.p s y - 1| ≤ 1 / 2 := by
    have h1 : |F.p s y - 1| ≤ F.absU s y := by
      unfold Flow.absU Flow.p'
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    linarith
  have hp' := abs_le.1 hp
  have hb := habs F s y (by linarith [hp'.1]) (by linarith [hp'.2])
  have he := h₁ ε hεa T t F Jst ((le_max_left _ _).trans hT) hF hQ hprim s hs y
  have hr := h₂ ε hεb T t F Jst ((le_max_right _ _).trans hT) hF hQ hprim s hs y
  have hl := h₂ ε hεb T t F.mirror _ ((le_max_right _ _).trans hT) hF.mirror hQ.mirror (fun s hs => mirror_primitive (hprim s hs)) s hs (-y)
  rw [(Flow.mirror_waves P F s (-y)).1, neg_neg, abs_neg] at hl
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hr hl) (by linarith : 0 ≤ M + 1)
  refine (hb.trans (add_le_add hsum he)).trans (le_of_eq ?_)
  field_simp
  ring

end DiffusionWaves
