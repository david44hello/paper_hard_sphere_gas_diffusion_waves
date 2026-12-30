-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxQ

public import DiffusionWaves.Kinetic.GasLateSizeAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The energy of a gas whose distance to `M` is of the order `t^{-1/2}`

At a good time in `[t/4, t/2]` the energy is of the order `1/t`. The smooth part is of the order `t^{-1/2}` after that time. So the energy near the
time `t` is of the order `1/t`.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

/-- The size of the gas is of the order `t^{-1/2}`. -/
def Hs (p A : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A * t ^ (-(1 / 2) : ℝ))

/-- The bound of the smooth part with damping. -/
def Sd (p γ c Cd a b : ℝ) (f : ℝ → Phase → ℝ) (g : ℝ → ℝ → Vec3 → ℝ) : Prop :=
  ∀ l ∈ Ico a b, ∀ t ∈ Ico l b, ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Icc l t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B) →
    ∀ x v, ang v ^ 4 * |g t x v| ≤ Cd * (Real.exp (-(c * (t - l))) + B + Real.exp (-(γ * (l - a))))

lemma exp_inv {k t : ℝ} (hk : 0 < k) (ht : 0 < t) : Real.exp (-(k * t)) ≤ k⁻¹ * t⁻¹ := by
  have h1 : k * t ≤ Real.exp (k * t) := (by linarith : k * t ≤ k * t + 1).trans (Real.add_one_le_exp _)
  rw [Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) h1

lemma half_sq {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / 2) : ℝ)) ^ 2 = t⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]; norm_num

/-- An eighth of the time changes the power by a factor of three at most. -/
lemma eighth_three {r t : ℝ} (ht : 0 < t) (h : t / 8 ≤ r) : r ^ (-(1 / 2) : ℝ) ≤ 3 * t ^ (-(1 / 2) : ℝ) := by
  have hr : 0 < r := by linarith
  have h1 := Real.rpow_pos_of_pos hr (-(1 / 2) : ℝ)
  have h2 := Real.rpow_pos_of_pos ht (-(1 / 2) : ℝ)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, half_sq hr, half_sq ht]
  have h3 : r⁻¹ ≤ (t / 8)⁻¹ := inv_anti₀ (by positivity) h
  have h4 : (t / 8)⁻¹ = 8 * t⁻¹ := by field_simp
  have h5 : 0 < t⁻¹ := by positivity
  linarith

/-- The smooth part after the time `t/4`. -/
lemma g_size {p γ c Cd a b : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hCd : 1 ≤ Cd) (ha : 1 ≤ a) {f : ℝ → Phase → ℝ} {g : ℝ → ℝ → Vec3 → ℝ}
    (hd : Sd p γ c Cd a b f g) {A : ℝ} (hA : 1 ≤ A) (hs : Hs p A f) {t : ℝ} (ht : 8 * (a + 3) ≤ t) :
    ∀ r ∈ Ico (t / 4) b, ∀ x v, ang v ^ 4 * |g r x v| ≤
      Cd * ((c / 8)⁻¹ + 3 + Real.exp (γ * a) * (γ / 8)⁻¹) * A * t ^ (-(1 / 2) : ℝ) := by
  intro r hr x v
  have ht0 : 0 < t := by linarith
  have hq := Real.rpow_pos_of_pos ht0 (-(1 / 2) : ℝ)
  have hi := inv_half (by linarith : 1 ≤ t)
  have h1 := hd (t / 8) ⟨by linarith, by linarith [hr.1, hr.2]⟩ r ⟨by linarith [hr.1], hr.2⟩ (A * (3 * t ^ (-(1 / 2) : ℝ))) (by positivity)
    (fun q hq' => (hs q (by linarith [hq'.1])).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (eighth_three ht0 hq'.1) (by linarith)))) x v
  refine h1.trans ?_
  have e1 : Real.exp (-(c * (r - t / 8))) ≤ (c / 8)⁻¹ * t⁻¹ := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_inv (by positivity : 0 < c / 8) ht0)
    nlinarith [hr.1]
  have e2 : Real.exp (-(γ * (t / 8 - a))) ≤ Real.exp (γ * a) * (γ / 8)⁻¹ * t⁻¹ := by
    have e : Real.exp (-(γ * (t / 8 - a))) = Real.exp (γ * a) * Real.exp (-(γ / 8 * t)) := by rw [← Real.exp_add]; congr 1; ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_inv (by positivity) ht0) (Real.exp_pos _).le
  have hAq : t⁻¹ ≤ A * t ^ (-(1 / 2) : ℝ) := hi.trans (le_mul_of_one_le_left hq.le hA)
  have k1 : 0 < (c / 8)⁻¹ := by positivity
  have k2 : 0 < Real.exp (γ * a) * (γ / 8)⁻¹ := by positivity
  calc _ ≤ Cd * ((c / 8)⁻¹ * (A * t ^ (-(1 / 2) : ℝ)) + A * (3 * t ^ (-(1 / 2) : ℝ)) + Real.exp (γ * a) * (γ / 8)⁻¹ * (A * t ^ (-(1 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (e1.trans (mul_le_mul_of_nonneg_left hAq k1.le)) le_rfl)
          (e2.trans (mul_le_mul_of_nonneg_left hAq k2.le))) (by linarith)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The energy near the time `t`** is of the order `A² / t`. -/
theorem uu_size {p γ C CE c₂ Cs Cr a c Cd κω : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) (ha : 1 ≤ a) (hc : 0 < c) (hCd : 1 ≤ Cd)
    (hκω : 0 ≤ κω) : ∃ K ≥ (1 : ℝ), ∀ {ε b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Kn p γ C ε a b CE c₂ Cs Cr f f₀ d₁ g s → Sd p γ c Cd a b f g → ∀ A ≥ (1 : ℝ), Hs p A f → ∀ T ∈ Ico a b, ∀ t ∈ Icc (8 * (a + 3)) T,
        ∀ ω ≤ κω * t⁻¹, UU p a T C d₁ g s ω t ≤ ENNReal.ofReal (K * A ^ 2 * t⁻¹) := by
  obtain ⟨Ke, hKe, hen⟩ := en_bounds (c₂ := c₂) hCE hC
  have hn1 := SplitAux.nu1_pos
  obtain ⟨I, hI⟩ : ∃ x : ℝ, x = ∫ v : Vec3, (ang v ^ 4)⁻¹ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun v => by have := ang_pos v; positivity
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = (1 + 2 * CE) / c₂ * 4 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Kx, hKx⟩ : ∃ x : ℝ, x = Real.exp (γ * a) * (4 / γ) := ⟨_, rfl⟩
  have hKx0 : 0 < Kx := by rw [hKx]; positivity
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = Cd * ((c / 8)⁻¹ + 3 + Real.exp (γ * a) * (γ / 8)⁻¹) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨Kr, hKr⟩ : ∃ x : ℝ, x = (C + 1) * (C * (Real.exp (2 * γ * (1 + a)) * (720 / (2 * γ) ^ 6))) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  have hE0 : 0 ≤ Ke * (CE * M + SplitAux.nu1 * I * κ ^ 2 + Kx) := by positivity
  refine ⟨1 + (Ke * (CE * M + SplitAux.nu1 * I * κ ^ 2 + Kx) + Kr + κω * C), by linarith [mul_nonneg hκω hC],
    fun {ε b f f₀ d₁ g s} kn hd A hA hs T hT t ht ω hω => ?_⟩
  have loc := (hen kn.sp kn.eb hγ T hT).2
  obtain ⟨hG, hS, hE, -, -, -, -⟩ := kn
  have ht1 : 1 ≤ t := by linarith [ht.1]
  have ht0 : 0 < t := by linarith
  have htb : t < b := ht.2.trans_lt hT.2
  have hti : 0 < t⁻¹ := by positivity
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  obtain ⟨t₀, h0, hgood⟩ := good_time hCE hc₂ hE (α := t / 4) (β := t / 2) (by linarith [ht.1]) (by linarith) (by linarith)
  have hat : a ≤ t₀ := by linarith [h0.1, ht.1]
  have h0b : t₀ ∈ Ico a b := ⟨hat, by linarith [h0.2]⟩
  have hm0 : mBar c₂ a g t₀ ≤ M * t⁻¹ := by
    refine hgood.trans (le_of_eq ?_)
    rw [hM]; field_simp; ring
  have hexp : Real.exp (-(γ * (t₀ - a))) ≤ Kx * t⁻¹ := by
    have hx := exp_small (a := a) hγ ht1
    rw [← hKx] at hx
    exact (Real.exp_le_exp.mpr (by nlinarith [h0.1])).trans hx
  have hg := g_size hγ hc hCd ha hd hA hs ht.1
  rw [← hκ] at hg
  set n := Real.sqrt (SplitAux.nu1 * I) * (κ * A * t ^ (-(1 / 2) : ℝ)) with hn
  have hn2 : n ^ 2 = SplitAux.nu1 * I * κ ^ 2 * (A ^ 2 * t⁻¹) := by
    rw [hn, mul_pow, Real.sq_sqrt (by positivity), mul_pow, half_sq ht0]; ring
  have hEN := loc t₀ ⟨hat, by linarith [h0.2, ht.2]⟩ n (fun r hr x => by
    have H : Dc (κ * A * t ^ (-(1 / 2) : ℝ)) (g r x) := by
      have hrT : r ∈ Icc a T := ⟨hat.trans hr.1, hr.2⟩
      have h3 := Dg_meas hS hT 0 r x
      rw [Dg_mem hrT] at h3
      refine ⟨h3, fun v => ?_⟩
      have h4 := ang_pos v
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hg r ⟨h0.1.trans hr.1, hr.2.trans_lt hT.2⟩ x v
    refine (vsq_dc H).trans (le_of_eq ?_)
    rw [← hI, hn2, mul_pow, mul_pow, half_sq ht0]; ring) t ⟨by linarith [h0.2, ht.1], ht.2⟩
  have h3 : E1 g s t₀ ≤ CE * (M * t⁻¹) := by
    have h4 := hE.bar t₀ h0b
    have h5 : 0 ≤ E2 g t₀ := add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)
    have h6 : CE * mBar c₂ a g t₀ ≤ CE * (M * t⁻¹) := mul_le_mul_of_nonneg_left hm0 (by linarith)
    linarith
  have hAt : t⁻¹ ≤ A ^ 2 * t⁻¹ := le_mul_of_one_le_left hti.le hA2
  have p1 : (∫⁻ r in Icc (t - 1) t, EN a T g s r) ≤ ENNReal.ofReal (Ke * (CE * M + SplitAux.nu1 * I * κ ^ 2 + Kx) * (A ^ 2 * t⁻¹)) := by
    refine hEN.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, hn2]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have q1 : CE * (M * t⁻¹) ≤ CE * M * (A ^ 2 * t⁻¹) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAt hM0.le) (by linarith)
    have q2 : Kx * t⁻¹ ≤ Kx * (A ^ 2 * t⁻¹) := mul_le_mul_of_nonneg_left hAt hKx0.le
    linarith
  have p2 : ENNReal.ofReal (t ^ 4) * (ENNReal.ofReal (C + 1) * ∫⁻ r in Icc (t - 1) t, roughSq p d₁ r) ≤ ENNReal.ofReal (Kr * (A ^ 2 * t⁻¹)) := by
    refine (rough_small hS hγ hC ht0 (by linarith [ht.1]) htb).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hKr]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hAt) hKr0
    have := pow_le_pow_of_le_one hti.le (inv_le_one_of_one_le₀ ht1) (show 1 ≤ 2 by norm_num)
    rwa [pow_one] at this
  have p3 : ENNReal.ofReal ω * ENNReal.ofReal C ≤ ENNReal.ofReal (κω * C * (A ^ 2 * t⁻¹)) := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hω) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q1 := mul_le_mul_of_nonneg_left hAt (mul_nonneg hκω hC)
    calc _ = κω * C * t⁻¹ := by ring
      _ ≤ _ := q1
  unfold UU
  refine (add_le_add (add_le_add p1 p2) p3).trans ?_
  have hz : 0 ≤ A ^ 2 * t⁻¹ := by positivity
  have hz3 : 0 ≤ κω * C * (A ^ 2 * t⁻¹) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hz3]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ 1 * (A ^ 2 * t⁻¹) + (Ke * (CE * M + SplitAux.nu1 * I * κ ^ 2 + Kx) * (A ^ 2 * t⁻¹) + Kr * (A ^ 2 * t⁻¹) + κω * C * (A ^ 2 * t⁻¹)) := by linarith
    _ = _ := by ring

end DiffusionWaves.FB.GL
