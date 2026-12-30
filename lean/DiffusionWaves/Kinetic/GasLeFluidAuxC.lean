-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# The damping of the smooth part

The weighted supremum of the smooth part is controlled after some time by its integral over a ball of velocities.
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler SplitAux

open scoped ENNReal Topology

lemma wt4_eq (v : Vec3) : wt 4 v = (ang v ^ 4)⁻¹ := by unfold wt; rw [Real.rpow_neg (ang_pos v).le]; norm_cast

lemma near_iff {A x : ℝ} (v : Vec3) : ang v ^ 4 * |x| ≤ A ↔ |x| ≤ A * wt 4 v := by
  have := pow_pos (ang_pos v) 4
  rw [wt4_eq, ← div_eq_mul_inv, le_div_iff₀ this, mul_comm]

/-- `𝓛 h` with the kernel. -/
lemma Lop_ker (H : CitedInputs) {A : ℝ} {h : Vec3 → ℝ} (hh : VB 4 A h) (v : Vec3) : Lop h v = (∫ w, kG v w * h w) - nuM v * h v := by
  have h1 : PB 4 A fun z : STV => h z.2.2 := ⟨hh.1.comp (by fun_prop), fun z => hh.2 z.2.2⟩
  exact SplitAux.Lop_eq H h1 ((0, 0, v) : STV)

/-- `Γ` in the weighted supremum. -/
lemma Gam_sup : ∃ C > (0 : ℝ), ∀ (A B : ℝ) (h k : Vec3 → ℝ), VB 4 A h → VB 4 B k → ∀ v, |Gam h k v| ≤ C * A * B * (nuM v * wt 4 v) := by
  obtain ⟨C, hC, hr⟩ := gT_row
  refine ⟨C, hC, fun A B h k hh hk v => ?_⟩
  have hA := hh.nonneg
  have hB := hk.nonneg
  have hw := wt_pos 4 v
  have hn := nuM_pos v
  have h1 := Gam_gT hh.1 hk v
  have h2 : SplitAux.gT (fun w => ENNReal.ofReal |h w|) v ≤ ENNReal.ofReal A * SplitAux.gT (wE 4) v := by
    rw [← gT_const ENNReal.ofReal_ne_top]
    refine gT_mono (fun w => ?_) v
    unfold wE; rw [← ENNReal.ofReal_mul hA]; exact ENNReal.ofReal_le_ofReal (hh.2 w)
  have h3 : ENNReal.ofReal |Gam h k v| ≤ ENNReal.ofReal B * (ENNReal.ofReal A * ENNReal.ofReal (C * (nuM v * wt 4 v))) :=
    h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right (hr v) _)) _)
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

section Sp

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma g_meas (hS : Split p γ C ε a b f d₁ g s) (t x : ℝ) : Measurable (g t x) :=
  hS.meas_g.comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))

lemma s_meas (hS : Split p γ C ε a b f d₁ g s) (t x : ℝ) : Measurable (s t x) :=
  hS.meas_s.comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))

lemma g_vb (hS : Split p γ C ε a b f d₁ g s) {t : ℝ} (ht : t ∈ Ico a b) (x : ℝ) : VB 4 (C * ε) (g t x) :=
  ⟨g_meas hS t x, fun v => (near_iff v).mp (hS.g_sup t ht x v)⟩

/-- The source is small after some time. -/
lemma s_wt (hS : Split p γ C ε a b f d₁ g s) (hC : 0 ≤ C) (hγ : 0 < γ) {s₁ t : ℝ} (h1 : s₁ ≤ t) (ht : t ∈ Ico a b) (x : ℝ) (v : Vec3) :
    |s t x v| ≤ C * (1 + C) ^ 4 * Real.exp (-(γ * (s₁ - a))) * wt 4 v := by
  have hE := Real.exp_pos (-(γ * (s₁ - a)))
  have hw := wt_pos 4 v
  by_cases hv : C ≤ ‖v‖
  · rw [hS.s_supp t x v hv, abs_zero]; positivity
  · push Not at hv
    have h2 := hS.s_sup t ht x v
    have h3 : Real.exp (-(γ * (t - a))) ≤ Real.exp (-(γ * (s₁ - a))) := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : 1 ≤ (1 + C) ^ 4 * wt 4 v := by
      have h5 : ang v ≤ 1 + C := ang_le_box hv.le
      have h6 := pow_pos (ang_pos v) 4
      rw [wt4_eq, ← div_eq_mul_inv, one_le_div h6]
      exact pow_le_pow_left₀ (ang_pos v).le h5 4
    calc _ ≤ C * Real.exp (-(γ * (s₁ - a))) * 1 := by rw [mul_one]; exact h2.trans (by gcongr)
      _ ≤ C * Real.exp (-(γ * (s₁ - a))) * ((1 + C) ^ 4 * wt 4 v) := by gcongr
      _ = _ := by ring

/-- One step of the damping. -/
lemma damp_step (H : CitedInputs) {δ : ℝ} (hδ : 0 < δ) : ∃ R ≥ (1 : ℝ), ∃ K > (0 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → ∀ (s₁ t₂ A m σ : ℝ), a ≤ s₁ → t₂ < b → 0 ≤ m → 0 ≤ σ →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |g r x v| ≤ A * wt 4 v) → (∀ r ∈ Icc s₁ t₂, ∀ x, ∫ w in bll R, |g r x w| ≤ m) →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |s r x v| ≤ σ * wt 4 v) → ∀ t ∈ Icc s₁ t₂, ∀ x v,
        |g t x v| ≤ (Real.exp (-(nu0 * (t - s₁))) * A + (δ + K * A) * A + K * (m + σ)) * wt 4 v := by
  obtain ⟨R, hR, CR, hCR, hker⟩ := ker_small hδ
  obtain ⟨CG, hCG, hGam⟩ := Gam_sup
  have hn0 := nu0_pos
  refine ⟨R, hR, CG + (CR + 1) / nu0, by positivity, fun {p γ C ε a b f d₁ g s} hS s₁ t₂ A m σ has ht₂ hm hσ hA hmb hs t ht x v => ?_⟩
  set ν := nuM v with hν
  have hνp : 0 < ν := nuM_pos v
  have hν0 : nu0 ≤ ν := nu0_le v
  have hw := wt_pos 4 v
  have vb : ∀ r ∈ Icc s₁ t₂, ∀ y, VB 4 A (g r y) := fun r hr y => ⟨g_meas hS r y, hA r hr y⟩
  have hA0 : 0 ≤ A := (vb t ht x).nonneg
  have htb : t < b := ht.2.trans_lt ht₂
  have hat : a ≤ t := has.trans ht.1
  set y₀ := x - (t - a) * v 0 with hy₀
  set y : ℝ → ℝ := fun r => y₀ + (r - a) * v 0 with hy
  set φ : ℝ → ℝ := fun r => g r (y r) v with hφ
  set q : ℝ → ℝ := fun r => (∫ w, kG v w * g r (y r) w) + Gam (g r (y r)) (g r (y r)) v + s r (y r) v with hq
  have e0 : ∀ r ∈ Icc a t, Lop (g r (y r)) v + Gam (g r (y r)) (g r (y r)) v + s r (y r) v = q r - ν * φ r := by
    intro r hr
    rw [Lop_ker H (g_vb hS ⟨hr.1, hr.2.trans_lt htb⟩ (y r)) v]
    simp only [hq, hφ, hν]
    ring
  have hE := fun r (hr : r ∈ Icc a t) => hS.eq y₀ v r ⟨hr.1, hr.2.trans_lt htb⟩
  have i1 : IntervalIntegrable (fun r => q r - ν * φ r) volume a t := by
    refine (hE t ⟨hat, le_rfl⟩).1.congr fun r hr => ?_
    rw [uIoc_of_le hat] at hr
    exact e0 r ⟨hr.1.le, hr.2⟩
  have e1 : ∀ r ∈ Icc a t, φ r = ∫ z in a..r, (q z - ν * φ z) := by
    intro r hr
    have := (hE r hr).2
    refine this.trans (intervalIntegral.integral_congr fun z hz => ?_)
    rw [uIcc_of_le hr.1] at hz
    exact e0 z ⟨hz.1, hz.2.trans hr.2⟩
  obtain ⟨i2, e2⟩ := damped i1 e1 has ht.1 le_rfl
  have e3 : φ t = g t x v := by
    simp only [hφ, hy, hy₀]; congr 1; ring
  set Q := ν * ((δ + CG * A) * A) + (CR * m + σ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have bq : ∀ r ∈ Icc s₁ t, |q r| ≤ wt 4 v * Q := by
    intro r hr
    have hr2 : r ∈ Icc s₁ t₂ := ⟨hr.1, hr.2.trans ht.2⟩
    have b1 := hker A _ (vb r hr2 (y r)) v
    have b2 := hGam A A _ _ (vb r hr2 (y r)) (vb r hr2 (y r)) v
    have b3 := hs r hr2 (y r) v
    have b4 : CR * (∫ w in bll R, |g r (y r) w|) ≤ CR * m := mul_le_mul_of_nonneg_left (hmb r hr2 _) hCR
    have b5 := mul_le_mul_of_nonneg_left b4 hw.le
    calc |q r| ≤ |∫ w, kG v w * g r (y r) w| + |Gam (g r (y r)) (g r (y r)) v| + |s r (y r) v| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ wt 4 v * (δ * nuM v * A + CR * m) + CG * A * A * (nuM v * wt 4 v) + σ * wt 4 v := by linarith
      _ = _ := by rw [hQ, hν]; ring
  have b6 : |∫ r in s₁..t, Real.exp (-(ν * (t - r))) * q r| ≤ wt 4 v * Q * ν⁻¹ := by
    have cE : Continuous fun r => Real.exp (-(ν * (t - r))) * (wt 4 v * Q) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun r => Real.exp (-(ν * (t - r))) * q r)
      (g := fun r => Real.exp (-(ν * (t - r))) * (wt 4 v * Q)) ht.1 (Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (bq r ⟨hr.1.le, hr.2⟩) (Real.exp_pos _).le) (cE.intervalIntegrable s₁ t)
    refine h1.trans ?_
    rw [intervalIntegral.integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_int hνp) (by positivity)
  have b7 : Q * ν⁻¹ ≤ (δ + CG * A) * A + (CR * m + σ) / nu0 := by
    rw [hQ, add_mul]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    rw [div_eq_mul_inv]
    gcongr
  have b8 : |φ s₁| ≤ A * wt 4 v := hA s₁ ⟨le_rfl, ht.1.trans ht.2⟩ _ v
  have b9 : Real.exp (-(ν * (t - s₁))) ≤ Real.exp (-(nu0 * (t - s₁))) := Real.exp_le_exp.mpr (by nlinarith [ht.1])
  rw [← e3, e2]
  have hle : (CR * m + σ) / nu0 ≤ (CG + (CR + 1) / nu0) * (m + σ) := by
    have h1 : CR * m + σ ≤ (CR + 1) * (m + σ) := by nlinarith [mul_nonneg hCR hσ]
    calc _ ≤ (CR + 1) * (m + σ) / nu0 := by gcongr
      _ = (CR + 1) / nu0 * (m + σ) := by ring
      _ ≤ _ := by gcongr; linarith
  have hle2 : (δ + CG * A) * A ≤ (δ + (CG + (CR + 1) / nu0) * A) * A := by
    have : 0 ≤ (CR + 1) / nu0 := by positivity
    gcongr; linarith
  calc _ ≤ |Real.exp (-(ν * (t - s₁))) * φ s₁| + |∫ r in s₁..t, Real.exp (-(ν * (t - r))) * q r| := abs_add_le _ _
    _ ≤ Real.exp (-(nu0 * (t - s₁))) * (A * wt 4 v) + wt 4 v * Q * ν⁻¹ := by
        refine add_le_add ?_ b6
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul b9 b8 (abs_nonneg _) (Real.exp_pos _).le
    _ = (Real.exp (-(nu0 * (t - s₁))) * A + Q * ν⁻¹) * wt 4 v := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        linarith

/-- **The damping of the smooth part.** -/
theorem damp (H : CitedInputs) : ∃ R ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ), ∃ L > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → ∀ (s₁ t₂ A m σ : ℝ), a ≤ s₁ → t₂ < b → 0 ≤ m → 0 ≤ σ → A ≤ A₀ → 0 ≤ A →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |g r x v| ≤ A * wt 4 v) → (∀ r ∈ Icc s₁ t₂, ∀ x, ∫ w in bll R, |g r x w| ≤ m) →
      (∀ r ∈ Icc s₁ t₂, ∀ x v, |s r x v| ≤ σ * wt 4 v) → ∀ (n : ℕ), ∀ t ∈ Icc (s₁ + n * L) t₂, ∀ x v,
        |g t x v| ≤ (A * (1 / 2) ^ n + K * (m + σ)) * wt 4 v := by
  obtain ⟨R, hR, K, hK, hstep⟩ := damp_step H (δ := 1 / 8) (by norm_num)
  have hn0 := nu0_pos
  refine ⟨R, hR, 2 * K + 1, by linarith, 2 / nu0, by positivity, 1 / (8 * K), by positivity,
    fun {p γ C ε a b f d₁ g s} hS s₁ t₂ A m σ has ht₂ hm hσ hA₀ hA0 hA hmb hs n t ht x v => ?_⟩
  have hD : 0 ≤ K * (m + σ) := by positivity
  have key := halved (P := fun r A => ∀ x v, |g r x v| ≤ A * wt 4 v) (L := 2 / nu0) (D := K * (m + σ)) (A := A) (s := s₁) (t := t₂) (by positivity)
    (fun r x y hxy h z v => (h z v).trans (mul_le_mul_of_nonneg_right hxy (wt_pos 4 v).le)) hA
    (fun x₁ hx₁ A' hA' _ hP r hr z v => ?_) hA0 hD n t ht x v
  · refine key.trans (mul_le_mul_of_nonneg_right ?_ (wt_pos 4 v).le)
    nlinarith
  · have hw := wt_pos 4 v
    have hL : 0 < 2 / nu0 := by positivity
    have hr1 : r ∈ Icc x₁ t₂ := ⟨by linarith [hr.1], hr.2⟩
    set B := min A' A with hB
    have hB0 : 0 ≤ B := le_min hA' hA0
    have hPB : ∀ r ∈ Icc x₁ t₂, ∀ x v, |g r x v| ≤ B * wt 4 v := fun r hr x v => by
      rcases min_choice A' A with h | h
      · rw [hB, h]; exact hP r hr x v
      · rw [hB, h]; exact hA r ⟨hx₁.1.trans hr.1, hr.2⟩ x v
    have h1 := hstep hS x₁ t₂ B m σ (has.trans hx₁.1) ht₂ hm hσ hPB (fun r hr => hmb r ⟨hx₁.1.trans hr.1, hr.2⟩)
      (fun r hr => hs r ⟨hx₁.1.trans hr.1, hr.2⟩) r hr1 z v
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
    have h2 : Real.exp (-(nu0 * (r - x₁))) ≤ 1 / 4 := by
      have h3 : 2 ≤ nu0 * (r - x₁) := by
        have : 2 / nu0 ≤ r - x₁ := by linarith [hr.1]
        rw [div_le_iff₀ hn0] at this
        linarith
      calc Real.exp (-(nu0 * (r - x₁))) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1 ^ 2)⁻¹ := by rw [← Real.exp_natCast_mul, ← Real.exp_neg]; norm_num
        _ ≤ (2 ^ 2)⁻¹ := by gcongr; have := Real.add_one_le_exp 1; linarith
        _ = _ := by norm_num
    have h4 : K * B ≤ 1 / 8 := by
      have : B ≤ 1 / (8 * K) := (min_le_right _ _).trans hA₀
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h5 : B ≤ A' := min_le_left _ _
    have h6 := mul_le_mul_of_nonneg_right h2 hB0
    have h7 := mul_le_mul_of_nonneg_right h4 hB0
    nlinarith

end Sp

end DiffusionWaves.GF
