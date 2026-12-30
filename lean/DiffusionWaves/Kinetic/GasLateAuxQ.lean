-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxP

import Mathlib.Tactic

@[expose] public section

/-!
# The bounds at late times
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

/-- What is known of a gas near `M` in the interval `[a, b)`. -/
structure Kn (p γ C ε a b CE c₂ Cs Cr : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) : Prop where
  gs : Gs p ε a b f f₀
  sp : Split p γ C ε a b f d₁ g s
  eb : EB CE c₂ γ a b g s
  sup1 : ∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (Cs * mBar c₂ a g t ^ (1 / 4 : ℝ)) ∧
    ∀ x v, ang v ^ 4 * |g t x v| ≤ Cs * mBar c₂ a g t ^ (1 / 4 : ℝ)
  sup2 : ∀ t₁ ∈ Ico a b, ∀ t ∈ Ico t₁ b, ∀ B₁ B : ℝ, 0 ≤ B₁ → 0 ≤ B → (∀ x v, ang v ^ 4 * |g t₁ x v| ≤ B₁) →
    (∀ r ∈ Icc t₁ t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B ∨ ∀ x, vsq 0 (g r x) ≤ B ^ 2) →
      ∀ x v, ang v ^ 4 * |g t x v| ≤ Cs * (B₁ + B + Real.exp (-(γ * (t₁ - a))))
  rate : ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (Cr * t ^ (-(1 / 4) : ℝ))
  one : ∀ t ∈ Ico a b, ∀ x, vsq 1 (g t x) ≤ 1

/-- A good time. -/
lemma good_time {CE c₂ : ℝ} (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) {γ a b : ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hE : EB CE c₂ γ a b g s) {α β : ℝ}
    (hα : a ≤ α) (hαβ : α < β) (hβ : β < b) : ∃ t₀ ∈ Icc α β, mBar c₂ a g t₀ ≤ (1 + 2 * CE) / c₂ / (β - α) := by
  obtain ⟨hD, hDle⟩ := hE.tot β ⟨hα.trans hαβ.le, hβ⟩
  exact mean_small (m := mBar c₂ a g) hc₂ hD (fun r => psq_nonneg _ _) hDle (fun t _ => rfl) hα hαβ le_rfl

/-- An exponential is smaller than the inverse of the time. -/
lemma exp_small {γ a t : ℝ} (hγ : 0 < γ) (ht : 1 ≤ t) : Real.exp (-(γ * (t / 4 - a))) ≤ Real.exp (γ * a) * (4 / γ) * t⁻¹ := by
  have ht0 : 0 < t := by linarith
  have h1 : γ * t / 4 ≤ Real.exp (γ * t / 4) := (by linarith : γ * t / 4 ≤ γ * t / 4 + 1).trans (Real.add_one_le_exp _)
  have e : Real.exp (-(γ * (t / 4 - a))) = Real.exp (γ * a) * (Real.exp (γ * t / 4))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc (Real.exp (γ * t / 4))⁻¹ ≤ (γ * t / 4)⁻¹ := inv_anti₀ (by positivity) h1
    _ = _ := by field_simp

/-- The rough part is small for late times. -/
lemma rough_small {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hS : Split p γ C ε a b f d₁ g s)
    (hγ : 0 < γ) (hC : 0 ≤ C) {t : ℝ} (ht0 : 0 < t) (hat : a ≤ t - 1) (htb : t < b) :
    ENNReal.ofReal (t ^ 4) * (ENNReal.ofReal (C + 1) * ∫⁻ r in Icc (t - 1) t, roughSq p d₁ r) ≤
      ENNReal.ofReal ((C + 1) * (C * (Real.exp (2 * γ * (1 + a)) * (720 / (2 * γ) ^ 6))) * t⁻¹ ^ 2) := by
  have h1 := rough_tail hS hγ (u := t - 1) (v := t) hat htb
  refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := Real.pow_div_factorial_le_exp (2 * γ * t) (by positivity) 6
  have h3 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h3] at h2
  have e : Real.exp (-(2 * γ * (t - 1 - a))) = Real.exp (2 * γ * (1 + a)) * (Real.exp (2 * γ * t))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h4 : (Real.exp (2 * γ * t))⁻¹ ≤ 720 / (2 * γ) ^ 6 * t⁻¹ ^ 6 := by
    calc (Real.exp (2 * γ * t))⁻¹ ≤ ((2 * γ * t) ^ 6 / 720)⁻¹ := inv_anti₀ (by positivity) h2
      _ = _ := by field_simp
  rw [e]
  calc _ ≤ t ^ 4 * ((C + 1) * (C * (Real.exp (2 * γ * (1 + a)) * (720 / (2 * γ) ^ 6 * t⁻¹ ^ 6)))) := by gcongr
    _ = _ := by field_simp

/-- Two bounds give the bound by the minimum. -/
lemma two_min {t m x k₁ k₂ : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hk1 : 0 ≤ k₁) (hk2 : 0 ≤ k₂) (h1 : x ≤ k₁ * t ^ (-(1 / 4) : ℝ))
    (h2 : x ≤ k₂ * m ^ (1 / 4 : ℝ)) : x ≤ (k₁ + k₂) * (min t⁻¹ m) ^ (1 / 4 : ℝ) := by
  rcases le_total t⁻¹ m with h | h
  · rw [min_eq_left h, ← q14 ht]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _))
  · rw [min_eq_right h]
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hm _))

set_option maxHeartbeats 1000000 in
/-- The bounds at one time. -/
lemma late_at {p γ C CE c₂ Cs Cr a Ke M M₄ Kx κ I : ℝ} (hγ : 0 < γ) (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) (hCs : 1 ≤ Cs) (hCr : 0 < Cr) (ha : 1 ≤ a)
    (hKe : 1 ≤ Ke) (hM : M = (1 + 2 * CE) / c₂ * 4) (hM₄ : M₄ = M ^ (1 / 4 : ℝ)) (hKx : Kx = Real.exp (γ * a) * (4 / γ))
    (hκ : κ = Cs * (Cs * M₄ + 2 * Cr + Kx)) (hI : I = ∫ v : Vec3, (ang v ^ 4)⁻¹) {ε b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ} (kn : Kn p γ C ε a b CE c₂ Cs Cr f f₀ d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)
    (loc : ∀ t₀ ∈ Icc a T, ∀ n : ℝ, (∀ t ∈ Icc t₀ T, ∀ x, vsq 1 (g t x) ≤ n ^ 2) → ∀ t ∈ Icc (t₀ + 1) T,
        (∫⁻ r in Icc (t - 1) t, EN a T g s r) ≤ ENNReal.ofReal (Ke * (E1 g s t₀ + n ^ 2 + Real.exp (-(γ * (t₀ - a)))))) :
    ∀ t ∈ Icc (4 * (a + 3)) T, (∀ r ∈ Icc (t - 1) t, ∀ x v, ang v ^ 4 * |g r x v| ≤ κ * t ^ (-(1 / 4) : ℝ)) ∧
      (∫⁻ r in Icc (t - 1) t, EN a T g s r) ≤ ENNReal.ofReal (Ke * (CE * (CE * M) + SplitAux.nu1 * I * κ ^ 2 + Kx) * t ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨hG, hS, hE, sup1, sup2, rate, hone⟩ := kn
  have hn1 := SplitAux.nu1_pos
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun v => by have := ang_pos v; positivity
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM₄0 : 0 < M₄ := by rw [hM₄]; exact Real.rpow_pos_of_pos hM0 _
  have hKx0 : 0 < Kx := by rw [hKx]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  intro t ht
  have ht1 : 1 ≤ t := by linarith [ht.1]
  have ht0 : 0 < t := by linarith
  have htb : t < b := ht.2.trans_lt hT.2
  obtain ⟨t₀, h0, hgood⟩ := good_time hCE hc₂ hE (α := t / 4) (β := t / 2) (by linarith [ht.1]) (by linarith) (by linarith)
  have hat : a ≤ t₀ := by linarith [h0.1, ht.1]
  have hm0 : mBar c₂ a g t₀ ≤ M * t⁻¹ := by
    refine hgood.trans (le_of_eq ?_)
    rw [hM]; field_simp; ring
  have h0b : t₀ ∈ Ico a b := ⟨hat, by linarith [h0.2]⟩
  have hexp : Real.exp (-(γ * (t₀ - a))) ≤ Kx * t⁻¹ := by
    have hx := exp_small (a := a) hγ ht1
    rw [← hKx] at hx
    exact (Real.exp_le_exp.mpr (by nlinarith [h0.1])).trans hx
  have hq := Real.rpow_pos_of_pos ht0 (-(1 / 4) : ℝ)
  have hm4 : mBar c₂ a g t₀ ^ (1 / 4 : ℝ) ≤ M₄ * t ^ (-(1 / 4) : ℝ) := by
    rw [q14 ht0, hM₄, ← Real.mul_rpow hM0.le (by positivity)]
    exact Real.rpow_le_rpow (mbar_nn hat g) hm0 (by norm_num)
  have hg : ∀ r ∈ Ico t₀ b, ∀ x v, ang v ^ 4 * |g r x v| ≤ κ * t ^ (-(1 / 4) : ℝ) := by
    intro r hr x v
    have h1 := sup2 t₀ h0b r hr (Cs * (M₄ * t ^ (-(1 / 4) : ℝ))) (2 * Cr * t ^ (-(1 / 4) : ℝ)) (by positivity) (by positivity)
      (fun x v => ((sup1 t₀ h0b).2 x v).trans (mul_le_mul_of_nonneg_left hm4 (by linarith))) (fun q hq' => Or.inl ?_) x v
    · refine h1.trans ?_
      have h2 := hexp.trans (mul_le_mul_of_nonneg_left (inv_quarter ht1) hKx0.le)
      calc _ ≤ Cs * (Cs * (M₄ * t ^ (-(1 / 4) : ℝ)) + 2 * Cr * t ^ (-(1 / 4) : ℝ) + Kx * t ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = _ := by rw [hκ]; ring
    · refine (rate q (by linarith [hq'.1, h0.1, ht.1])).trans (ENNReal.ofReal_le_ofReal ?_)
      have := quarter_two ht0 (h0.1.trans hq'.1)
      calc _ ≤ Cr * (2 * t ^ (-(1 / 4) : ℝ)) := mul_le_mul_of_nonneg_left this hCr.le
        _ = _ := by ring
  refine ⟨fun r hr => hg r ⟨by linarith [hr.1, h0.2, ht.1], hr.2.trans_lt htb⟩, ?_⟩
  set n := Real.sqrt (SplitAux.nu1 * I) * (κ * t ^ (-(1 / 4) : ℝ)) with hn
  have hn2 : n ^ 2 = SplitAux.nu1 * I * κ ^ 2 * t ^ (-(1 / 2) : ℝ) := by
    rw [hn, mul_pow, Real.sq_sqrt (by positivity), mul_pow, q2 ht0]; ring
  have h2 := loc t₀ ⟨hat, by linarith [h0.2, ht.2]⟩ n (fun r hr x => by
    have H : Dc (κ * t ^ (-(1 / 4) : ℝ)) (g r x) := by
      have hrT : r ∈ Icc a T := ⟨hat.trans hr.1, hr.2⟩
      have h3 := Dg_meas hS hT 0 r x
      rw [Dg_mem hrT] at h3
      refine ⟨h3, fun v => ?_⟩
      have h4 := ang_pos v
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hg r ⟨hr.1, hr.2.trans_lt hT.2⟩ x v
    refine (vsq_dc H).trans (le_of_eq ?_)
    rw [← hI, hn2, mul_pow, q2 ht0]; ring) t ⟨by linarith [h0.2, ht.1], ht.2⟩
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h3 : E1 g s t₀ ≤ CE * (M * t⁻¹) := by
    have h4 := hE.bar t₀ h0b
    have h5 : 0 ≤ E2 g t₀ := add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)
    have h6 : CE * mBar c₂ a g t₀ ≤ CE * (M * t⁻¹) := mul_le_mul_of_nonneg_left hm0 (by linarith)
    linarith
  have h7 := inv_half ht1
  have h8 : 0 < t⁻¹ := by positivity
  rw [hn2]
  calc _ ≤ CE * (M * t⁻¹) + SplitAux.nu1 * I * κ ^ 2 * t ^ (-(1 / 2) : ℝ) + Kx * t⁻¹ := add_le_add (add_le_add h3 le_rfl) hexp
    _ ≤ CE * (CE * (M * t ^ (-(1 / 2) : ℝ))) + SplitAux.nu1 * I * κ ^ 2 * t ^ (-(1 / 2) : ℝ) + Kx * t ^ (-(1 / 2) : ℝ) := by
        have h9 : CE * (M * t⁻¹) ≤ CE * (CE * (M * t ^ (-(1 / 2) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          calc M * t⁻¹ ≤ M * t ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left h7 hM0.le
            _ = 1 * (M * t ^ (-(1 / 2) : ℝ)) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hCE (by positivity)
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **The bounds at late times.** -/
theorem time_data {p γ C CE c₂ Cs Cr a : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) (hCs : 1 ≤ Cs) (hCr : 0 < Cr) (ha : 1 ≤ a) :
    ∃ K ≥ (1 : ℝ), ∃ T₀ ≥ a + 3, ∀ {ε b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Kn p γ C ε a b CE c₂ Cs Cr f f₀ d₁ g s → ∀ T ∈ Ico a b, ∃ ηf ωf : ℝ → ℝ, (∀ t ∈ Icc T₀ T,
        0 ≤ ηf t ∧ ηf t ≤ K * t ^ (-(1 / 4) : ℝ) ∧ ηf t ^ 4 ≤ ωf t ∧ t⁻¹ ^ 4 ≤ ωf t ∧ (∀ r ∈ Icc (t - 1) t, ∀ y, Dc (ηf t) (Dg a T g 0 r y)) ∧
        (∀ x k, |mm a b f k t x| ≤ ηf t) ∧ (∫⁻ x, GG p a T d₁ g s (ωf t) t x) ≤ ENNReal.ofReal (K * t ^ (-(1 / 2) : ℝ)) ∧
        ∀ x, GG p a T d₁ g s (ωf t) t x ≤ ENNReal.ofReal (K * t ^ (-(1 / 2) : ℝ))) ∧
        (∫⁻ t in Icc T₀ T, ∫⁻ x, GG p a T d₁ g s (ωf t) t x) ≤ ENNReal.ofReal K := by
  obtain ⟨Ke, hKe, hen⟩ := en_bounds (c₂ := c₂) hCE hC
  obtain ⟨A, hA, hms⟩ := mol_sup ts_chi ts_chi
  have hcq := cq_nonneg p
  have hn1 := SplitAux.nu1_pos
  obtain ⟨I, hI⟩ : ∃ x : ℝ, x = ∫ v : Vec3, (ang v ^ 4)⁻¹ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]; exact integral_nonneg fun v => by have := ang_pos v; positivity
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = (1 + 2 * CE) / c₂ * 4 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨M₄, hM₄⟩ : ∃ x : ℝ, x = M ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hM₄0 : 0 < M₄ := by rw [hM₄]; exact Real.rpow_pos_of_pos hM0 _
  obtain ⟨Kx, hKx⟩ : ∃ x : ℝ, x = Real.exp (γ * a) * (4 / γ) := ⟨_, rfl⟩
  have hKx0 : 0 < Kx := by rw [hKx]; positivity
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = Cs * (Cs * M₄ + 2 * Cr + Kx) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨κ₂, hκ₂⟩ : ∃ x : ℝ, x = (1 + A * cq p) * (κ + 2 * Cr + Cs * Real.exp c₂) := ⟨_, rfl⟩
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; positivity
  obtain ⟨Kr, hKr⟩ : ∃ x : ℝ, x = (C + 1) * (C * (Real.exp (2 * γ * (1 + a)) * (720 / (2 * γ) ^ 6))) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = Ke * (CE * (CE * M) + SplitAux.nu1 * I * κ ^ 2 + Kx) + Kr + (κ₂ ^ 4 + 1) * C := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  obtain ⟨K2, hK2⟩ : ∃ x : ℝ, x = Ke + Kr + (κ₂ ^ 4 * ((1 + CE) / c₂) + 1) * C := ⟨_, rfl⟩
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 1 + κ₂ + K1 + K2 := ⟨_, rfl⟩
  refine ⟨K, by rw [hK]; linarith, 4 * (a + 3), by linarith, fun {ε b f f₀ d₁ g s} kn T hT => ?_⟩
  obtain ⟨tot, loc⟩ := hen kn.sp kn.eb hγ T hT
  have at_t := late_at hγ hCE hc₂ hCs hCr ha hKe hM hM₄ hKx hκ hI kn hT loc
  obtain ⟨hG, hS, hE, sup1, sup2, rate, hone⟩ := kn
  set m := mBar c₂ a g with hm
  have mn : ∀ t, a ≤ t → 0 ≤ m t := fun t h => mbar_nn h g
  have rgh : ∀ t ∈ Icc (4 * (a + 3)) T, ENNReal.ofReal (t ^ 4) * (ENNReal.ofReal (C + 1) * ∫⁻ r in Icc (t - 1) t, roughSq p d₁ r) ≤
      ENNReal.ofReal (Kr * t⁻¹ ^ 2) := fun t ht => by
    rw [hKr]
    exact rough_small hS hγ hC (by linarith [ht.1]) (by linarith [ht.1]) (ht.2.trans_lt hT.2)
  set mt : ℝ → ℝ := fun t => min t⁻¹ (m t) with hmt
  have mt0 : ∀ t, 1 ≤ t → a ≤ t → 0 ≤ mt t := fun t h1 h2 => le_min (by positivity) (mn t h2)
  set ηf : ℝ → ℝ := fun t => κ₂ * mt t ^ (1 / 4 : ℝ) with hηf
  set ωf : ℝ → ℝ := fun t => κ₂ ^ 4 * mt t + t⁻¹ ^ 4 with hωf
  refine ⟨ηf, ωf, fun t ht => ?_, ?_⟩
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hat : a ≤ t := by linarith [ht.1]
    have htb : t < b := ht.2.trans_lt hT.2
    have hm0 := mt0 t ht1 hat
    obtain ⟨hg, hEN⟩ := at_t t ht
    have hr0 : 0 ≤ mt t ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm0 _
    -- two bounds give the minimum
    have two : ∀ {x k₁ k₂ : ℝ}, 0 ≤ k₁ → 0 ≤ k₂ → x ≤ k₁ * t ^ (-(1 / 4) : ℝ) → x ≤ k₂ * m t ^ (1 / 4 : ℝ) → x ≤ (k₁ + k₂) * mt t ^ (1 / 4 : ℝ) :=
      fun hk1 hk2 h1 h2 => two_min ht0 (mn t hat) hk1 hk2 h1 h2
    have hDt : IntervalIntegrable (Del g) volume a t := (hE.tot t ⟨hat, htb⟩).1
    have mback : ∀ r ∈ Icc (t - 1) t, m r ^ (1 / 4 : ℝ) ≤ Real.exp c₂ * m t ^ (1 / 4 : ℝ) := fun r hr => by
      have har : a ≤ r := by linarith [hr.1, ht.1]
      have h1 := mbar_back hc₂ har hr.2 hr.1 hDt
      calc m r ^ (1 / 4 : ℝ) ≤ (Real.exp c₂ * m t) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (mn r har) h1 (by norm_num)
        _ = Real.exp c₂ ^ (1 / 4 : ℝ) * m t ^ (1 / 4 : ℝ) := Real.mul_rpow (Real.exp_pos _).le (mn t hat)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (mn t hat) _)
            calc Real.exp c₂ ^ (1 / 4 : ℝ) ≤ Real.exp c₂ ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hc₂.le) (by norm_num)
              _ = _ := Real.rpow_one _
    have hq := Real.rpow_nonneg ht0.le (-(1 / 4) : ℝ)
    have hmq := Real.rpow_nonneg (mn t hat) (1 / 4 : ℝ)
    have e4 : ηf t ^ 4 = κ₂ ^ 4 * mt t := by rw [hηf]; beta_reduce; rw [mul_pow, q4 hm0]
    have hωt : ωf t ≤ (κ₂ ^ 4 + 1) * t⁻¹ := by
      have h1 : mt t ≤ t⁻¹ := min_le_left _ _
      have h2 : t⁻¹ ^ 4 ≤ t⁻¹ := by
        have := pow_le_pow_of_le_one (by positivity : 0 ≤ t⁻¹) (inv_le_one_of_one_le₀ ht1) (show 1 ≤ 4 by norm_num)
        rwa [pow_one] at this
      have h3 : κ₂ ^ 4 * mt t ≤ κ₂ ^ 4 * t⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      calc ωf t ≤ κ₂ ^ 4 * t⁻¹ + t⁻¹ := add_le_add h3 h2
        _ = _ := by ring
    have hω0 : 0 ≤ ωf t := by have : 0 ≤ t⁻¹ ^ 4 := by positivity
                              have : 0 ≤ κ₂ ^ 4 * mt t := by positivity
                              change 0 ≤ κ₂ ^ 4 * mt t + t⁻¹ ^ 4; positivity
    have hU : UU p a T C d₁ g s (ωf t) t ≤ ENNReal.ofReal (K * t ^ (-(1 / 2) : ℝ)) := by
      unfold UU
      have h7 := inv_half ht1
      have h8 : t⁻¹ ^ 2 ≤ t ^ (-(1 / 2) : ℝ) := by
        have := pow_le_pow_of_le_one (by positivity : 0 ≤ t⁻¹) (inv_le_one_of_one_le₀ ht1) (show 1 ≤ 2 by norm_num)
        rw [pow_one] at this
        exact this.trans h7
      have hq2 := Real.rpow_nonneg ht0.le (-(1 / 2) : ℝ)
      have h9 : ENNReal.ofReal (ωf t) * ENNReal.ofReal C ≤ ENNReal.ofReal ((κ₂ ^ 4 + 1) * C * t ^ (-(1 / 2) : ℝ)) := by
        rw [← ENNReal.ofReal_mul hω0]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (κ₂ ^ 4 + 1) * t⁻¹ * C := mul_le_mul_of_nonneg_right hωt hC
          _ ≤ (κ₂ ^ 4 + 1) * t ^ (-(1 / 2) : ℝ) * C := by gcongr
          _ = _ := by ring
      have h10 : ENNReal.ofReal (Kr * t⁻¹ ^ 2) ≤ ENNReal.ofReal (Kr * t ^ (-(1 / 2) : ℝ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h8 hKr0)
      refine (add_le_add (add_le_add hEN ((rgh t ht).trans h10)) h9).trans ?_
      have p1 : 0 ≤ Ke * (CE * (CE * M) + SplitAux.nu1 * I * κ ^ 2 + Kx) := by positivity
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hq2
      rw [hK, hK1]; linarith
    obtain ⟨g1, g2⟩ := gg_le hS hC hT (t := t) ⟨by linarith [ht.1], ht.2⟩ (ωf t)
    have base : ∀ r ∈ Icc (t - 1) t, ∀ x v, ang v ^ 4 * |g r x v| ≤ (κ + Cs * Real.exp c₂) * mt t ^ (1 / 4 : ℝ) := fun r hr x v => by
      refine two hκ0.le (by positivity) (hg r hr x v) ?_
      refine ((sup1 r ⟨by linarith [hr.1, ht.1], hr.2.trans_lt htb⟩).2 x v).trans ?_
      calc _ ≤ Cs * (Real.exp c₂ * m t ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (mback r hr) (by linarith)
        _ = _ := by ring
    have k22 : κ + Cs * Real.exp c₂ ≤ κ₂ := by
      have h1 : 0 ≤ A * cq p * (κ + 2 * Cr + Cs * Real.exp c₂) := by positivity
      rw [hκ₂]; nlinarith
    refine ⟨by positivity, ?_, ?_, ?_, fun r hr y => ?_, fun x k => ?_, g1.trans hU, fun x => (g2 x).trans hU⟩
    · have h1 : mt t ^ (1 / 4 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) := by
        rw [q14 ht0]; exact Real.rpow_le_rpow hm0 (min_le_left _ _) (by norm_num)
      calc ηf t ≤ κ₂ * t ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_left h1 hκ₂0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hq
    · rw [e4]; change _ ≤ κ₂ ^ 4 * mt t + t⁻¹ ^ 4; linarith [show 0 ≤ t⁻¹ ^ 4 by positivity]
    · change _ ≤ κ₂ ^ 4 * mt t + t⁻¹ ^ 4; linarith [show 0 ≤ κ₂ ^ 4 * mt t by positivity]
    · have hrT : r ∈ Icc a T := ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩
      refine ⟨Dg_meas hS hT 0 r y, fun v => ?_⟩
      have h4 := ang_pos v
      rw [Dg_mem hrT, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (base r hr y v).trans (mul_le_mul_of_nonneg_right k22 hr0)
    · obtain ⟨Cq, avq⟩ : ∃ C, Av C (qm a b f k) := ⟨_, hG.qm_av k⟩
      have h1 := hms Cq (cq p * ((2 * Cr + Cs * Real.exp c₂) * mt t ^ (1 / 4 : ℝ))) (qm a b f k) t avq (by positivity) (fun r hr => ?_) x
      · refine h1.trans ?_
        have h2 : A * (cq p * ((2 * Cr + Cs * Real.exp c₂) * mt t ^ (1 / 4 : ℝ))) = A * cq p * (2 * Cr + Cs * Real.exp c₂) * mt t ^ (1 / 4 : ℝ) := by ring
        rw [h2]
        refine mul_le_mul_of_nonneg_right ?_ hr0
        rw [hκ₂]
        have h3 : 0 ≤ A * cq p * κ := by positivity
        have h4 : 0 ≤ κ + 2 * Cr + Cs * Real.exp c₂ := by positivity
        linarith
      · have hr' : r ∈ Icc (t - 1) t := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hrb : r ∈ Ico a b := ⟨by linarith [hr'.1, ht.1], hr'.2.trans_lt htb⟩
        refine qm_le hG.hp hG.sol.meas (DD_bd' (by positivity) fun _ => ?_) k
        rcases le_total (Cr * r ^ (-(1 / 4) : ℝ)) (Cs * m r ^ (1 / 4 : ℝ)) with h | h
        · refine (rate r (by linarith [hrb.1])).trans (ENNReal.ofReal_le_ofReal ?_)
          refine two (by positivity) (by positivity) ?_ (h.trans ?_)
          · have := quarter_two ht0 (show t / 4 ≤ r by linarith [hr'.1, ht.1, ha])
            calc _ ≤ Cr * (2 * t ^ (-(1 / 4) : ℝ)) := mul_le_mul_of_nonneg_left this hCr.le
              _ = _ := by ring
          · calc _ ≤ Cs * (Real.exp c₂ * m t ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (mback r hr') (by linarith)
              _ = _ := by ring
        · refine (sup1 r hrb).1.trans (ENNReal.ofReal_le_ofReal ?_)
          refine two (by positivity) (by positivity) (h.trans ?_) ?_
          · have := quarter_two ht0 (show t / 4 ≤ r by linarith [hr'.1, ht.1, ha])
            calc _ ≤ Cr * (2 * t ^ (-(1 / 4) : ℝ)) := mul_le_mul_of_nonneg_left this hCr.le
              _ = _ := by ring
          · calc _ ≤ Cs * (Real.exp c₂ * m t ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (mback r hr') (by linarith)
              _ = _ := by ring
  · -- the integral over all times
    have il : ∀ {Q : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry Q) → Measurable fun r => ∫⁻ x, Q r x := fun h => h.lintegral_prod_right'
    have mE : Measurable (EN a T g s) := ((il (jm_nn (Tc_jm hS hT) 0)).add (il (jm_nn (Dg_jm hS hT 1) 1))).add (il (jm_nn (Dg_jm hS hT 2) 0))
    have haT := hT.1
    obtain ⟨iD, iDle⟩ := hE.tot T hT
    obtain ⟨im, imle⟩ := mbar_int hc₂ haT iD iDle
    have h1 : ∀ t ∈ Icc (4 * (a + 3)) T, (∫⁻ x, GG p a T d₁ g s (ωf t) t x) ≤
        (∫⁻ r in Icc (t - 1) t, EN a T g s r) + (ENNReal.ofReal (Kr + C) * ENNReal.ofReal t⁻¹ ^ 2 + ENNReal.ofReal (κ₂ ^ 4 * C) * ENNReal.ofReal (m t)) := by
      intro t ht
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have hat : a ≤ t := by linarith [ht.1]
      refine (gg_le hS hC hT (t := t) ⟨by linarith [ht.1], ht.2⟩ (ωf t)).1.trans ?_
      unfold UU
      rw [add_assoc]
      refine add_le_add le_rfl ((add_le_add (rgh t ht) le_rfl).trans ?_)
      have hω0 : 0 ≤ ωf t := by have h2 := mt0 t ht1 hat
                                change 0 ≤ κ₂ ^ 4 * mt t + t⁻¹ ^ 4; positivity
      have hmn := mn t hat
      rw [← ENNReal.ofReal_mul hω0, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : t⁻¹ ^ 4 ≤ t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht1) (by norm_num)
      have h4 : ωf t ≤ κ₂ ^ 4 * m t + t⁻¹ ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) h3
      calc _ ≤ Kr * t⁻¹ ^ 2 + (κ₂ ^ 4 * m t + t⁻¹ ^ 2) * C := add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hC)
        _ = _ := by ring
    refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
    have mP : Measurable fun t => ∫⁻ r in Icc (t - 1) t, EN a T g s r := by
      have e : (fun t => ∫⁻ r in Icc (t - 1) t, EN a T g s r) = fun t => ∫⁻ r, {z : ℝ × ℝ | z.2 ∈ Icc (z.1 - 1) z.1}.indicator (fun z => EN a T g s z.2) (t, r) := by
        funext t
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases h : r ∈ Icc (t - 1) t
        · rw [indicator_of_mem h, indicator_of_mem (show (t, r) ∈ {z : ℝ × ℝ | z.2 ∈ Icc (z.1 - 1) z.1} from h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (show (t, r) ∉ {z : ℝ × ℝ | z.2 ∈ Icc (z.1 - 1) z.1} from h)]
      have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Icc (z.1 - 1) z.1} :=
        (measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
      rw [e]
      exact ((mE.comp measurable_snd).indicator hs).lintegral_prod_right'
    rw [lintegral_add_left mP, lintegral_add_left ((measurable_inv.ennreal_ofReal.pow_const 2).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have i1 : (∫⁻ t in Icc (4 * (a + 3)) T, ∫⁻ r in Icc (t - 1) t, EN a T g s r) ≤ ENNReal.ofReal Ke :=
      (time_int mE _ _).trans ((lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)).trans
        (tot fun t ht x => hone t ⟨ht.1, ht.2.trans_lt hT.2⟩ x))
    have i2 : (∫⁻ t in Icc (4 * (a + 3)) T, ENNReal.ofReal t⁻¹ ^ 2) ≤ 1 :=
      (lintegral_mono_set (show Icc (4 * (a + 3)) T ⊆ Ici (4 * (a + 3)) from fun t ht => ht.1)).trans (lint_inv_sq (T₁ := 4 * (a + 3)) (by linarith))
    have i3 : (∫⁻ t in Icc (4 * (a + 3)) T, ENNReal.ofReal (m t)) ≤ ENNReal.ofReal ((1 + CE) / c₂) := by
      refine (lintegral_mono_set (t := Icc a T) (Icc_subset_Icc (by linarith) le_rfl)).trans ?_
      have im' : IntegrableOn m (Icc a T) := (intervalIntegrable_iff_integrableOn_Icc_of_le haT).mp im
      rw [← ofReal_integral_eq_lintegral_ofReal im' ((ae_restrict_mem measurableSet_Icc).mono fun t ht => mn t ht.1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haT]
      exact ENNReal.ofReal_le_ofReal imle
    calc _ ≤ ENNReal.ofReal Ke + (ENNReal.ofReal (Kr + C) * 1 + ENNReal.ofReal (κ₂ ^ 4 * C) * ENNReal.ofReal ((1 + CE) / c₂)) :=
          add_le_add i1 (add_le_add (mul_le_mul_right i2 _) (mul_le_mul_right i3 _))
      _ = ENNReal.ofReal (Ke + ((Kr + C) + κ₂ ^ 4 * C * ((1 + CE) / c₂))) := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by linarith) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hK]
          have : K2 = Ke + ((Kr + C) + κ₂ ^ 4 * C * ((1 + CE) / c₂)) := by rw [hK2]; ring
          linarith

end DiffusionWaves.FB.GL
