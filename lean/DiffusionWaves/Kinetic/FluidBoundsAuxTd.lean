-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTa

import Mathlib.Tactic

@[expose] public section

/-!
# The energy in an interval of the time

The energy estimates are applied to the intervals `[t₀ - 2, t₁]` and `[t₁ - 2, t₂]`.
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

lemma del_nonneg (g : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : 0 ≤ Del g r := psq_nonneg _ _

lemma mbase {a r c : ℝ} {g : ℝ → ℝ → Vec3 → ℝ} (har : a ≤ r) : Real.exp (-(c * (r - a))) ≤ mBar c a g r := by
  unfold mBar
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg har fun y _ => mul_nonneg (Real.exp_pos _).le (del_nonneg g y))

/-- The mean dissipation at an earlier time, and the dissipation since then. -/
lemma mback {a r t c : ℝ} {g : ℝ → ℝ → Vec3 → ℝ} (hc : 0 ≤ c) (har : a ≤ r) (hrt : r ≤ t) (hi : IntervalIntegrable (Del g) volume a t) :
    Real.exp (-(c * (t - r))) * mBar c a g r ≤ mBar c a g t ∧ Real.exp (-(c * (t - r))) * (∫ y in r..t, Del g y) ≤ mBar c a g t := by
  set F := fun y : ℝ => Real.exp (-(c * (t - y))) * Del g y with hF
  have hf : IntervalIntegrable F volume a t := hi.continuousOn_mul
    (by fun_prop : ContinuousOn (fun y : ℝ => Real.exp (-(c * (t - y)))) (uIcc a t))
  have s1 : uIcc a r ⊆ uIcc a t := by rw [uIcc_of_le har, uIcc_of_le (har.trans hrt)]; exact Icc_subset_Icc le_rfl hrt
  have s2 : uIcc r t ⊆ uIcc a t := by rw [uIcc_of_le hrt, uIcc_of_le (har.trans hrt)]; exact Icc_subset_Icc har le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hf.mono_set s1) (hf.mono_set s2)
  have F0 : ∀ y, 0 ≤ F y := fun y => mul_nonneg (Real.exp_pos _).le (del_nonneg g y)
  have p1 : 0 ≤ ∫ y in r..t, F y := intervalIntegral.integral_nonneg hrt fun y _ => F0 y
  have p2 : 0 ≤ ∫ y in a..r, F y := intervalIntegral.integral_nonneg har fun y _ => F0 y
  have e1 : Real.exp (-(c * (t - r))) * Real.exp (-(c * (r - a))) = Real.exp (-(c * (t - a))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(c * (t - r))) * (∫ y in a..r, Real.exp (-(c * (r - y))) * Del g y) = ∫ y in a..r, F y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hF]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hm : mBar c a g t = Real.exp (-(c * (t - a))) + ∫ y in a..t, F y := rfl
  constructor
  · rw [hm]
    unfold mBar
    rw [mul_add, e1, e2]
    linarith
  · have h3 : Real.exp (-(c * (t - r))) * (∫ y in r..t, Del g y) ≤ ∫ y in r..t, F y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hrt ((hi.mono_set s2).const_mul _) (hf.mono_set s2) fun y hy => ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (del_nonneg g y)
      nlinarith [hy.1]
    rw [hm]
    have := (Real.exp_pos (-(c * (t - a)))).le
    linarith

/-- The dissipation of second order. -/
noncomputable def D1 (g s : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : ℝ := psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
  psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)

/-- The dissipation of third order. -/
noncomputable def D2 (g : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : ℝ :=
  psq 1 (dX^[3] (g r)) + psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v)

lemma D1_nonneg (g s : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : 0 ≤ D1 g s r := add_nonneg (add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)) (psq_nonneg _ _)

lemma D2_nonneg (g : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : 0 ≤ D2 g r := add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)

lemma E1_nonneg (g s : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : 0 ≤ E1 g s r := add_nonneg (add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)) (psq_nonneg _ _)

lemma E2_nonneg (g : ℝ → ℝ → Vec3 → ℝ) (r : ℝ) : 0 ≤ E2 g r := add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)

section Int

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma D_int (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    IntervalIntegrable (D1 g s) volume u v ∧ IntervalIntegrable (D2 g) volume u v ∧ IntervalIntegrable (Del g) volume u v ∧
      IntervalIntegrable (fun r => psq 1 (dX^[2] (g r))) volume u v ∧
      IntervalIntegrable (fun r => psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v)) volume u v := by
  obtain ⟨i1, i2, i3⟩ := five_int hS hT hγ hC
  have sub : ∀ {F : ℝ → ℝ}, IntervalIntegrable F volume a T → IntervalIntegrable F volume u v := fun hF =>
    hF.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hT.1]; exact Icc_subset_Icc hu hv)
  exact ⟨((sub (i1 2)).add (sub (i2 1))).add (sub i3), (sub (i1 3)).add (sub (i2 2)), sub (i1 1), sub (i1 2), sub (i2 1)⟩

end Int

set_option maxHeartbeats 1000000 in
/-- **The energy in an interval.** -/
theorem energy_I {CE c₂ KN : ℝ} (hCE : 1 ≤ CE) (hKN : 1 ≤ KN) (hc₂ : 0 < c₂) : ∃ K ≥ (1 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → EB CE c₂ γ a b g s → c₂ ≤ γ → γ < 1 → 0 ≤ C →
      ∀ t₀ ∈ Ico (a + 2) b, ∀ N₀ ∈ Ioo (0 : ℝ) 1, mBar c₂ a g t₀ ≤ N₀ ^ 4 → ∀ N : ℝ → ℝ, MonotoneOn N (Ico t₀ b) → N t₀ = N₀ →
        (∀ t ∈ Ico t₀ b, N t ≤ 1) → (∀ t ∈ Ico t₀ b, ∀ r ∈ Icc (t₀ - 2) t, ∀ x, vsq 1 (g r x) ≤ (KN * N t) ^ 2) →
          (∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ X, X = XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ →
            (∀ r ∈ Icc (t₁ - 2) t₂, E1 g s r ≤ K * X) ∧ (∫ r in (t₁ - 2)..t₂, D1 g s r) ≤ K * X ∧ (∫ r in (t₁ - 2)..t₁, Del g r) ≤ K * X ∧
              Real.exp (-(γ * (t₁ - 2 - a))) ≤ K * X ∧ N t₂ ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) ≤ K * X) ∧
          ∀ t ∈ Ico t₀ b, (∫ r in (t₀ - 2)..t, D2 g r) ≤ K * N t ^ 4 ∧ N t ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) ≤ K * N t ^ 4 ∧
            Real.exp (-(γ * (t₀ - 2 - a))) ≤ K * N t ^ 4 := by
  obtain ⟨Kd, hKd, hdel⟩ := del_le
  set q := Real.exp 2 with hq
  have hq1 : 1 ≤ q := Real.one_le_exp (by norm_num)
  -- the constants
  set k₂ := CE * (CE * q + KN ^ 2 * CE + q) with hk₂
  have k₂0 : 0 ≤ k₂ := by positivity
  set k₃ := Kd * (3 * k₂) with hk₃
  have k₃0 : 0 ≤ k₃ := by positivity
  set α := CE * q + k₂ with hα
  set β := q + k₃ with hβ
  have α0 : 0 ≤ α := by positivity
  have β0 : 0 ≤ β := by positivity
  set k₄ := CE * (α + KN ^ 2 * (β + 1) + q) + β + q + 1 with hk₄
  have k₄1 : 1 ≤ k₄ := by
    have : 0 ≤ CE * (α + KN ^ 2 * (β + 1) + q) := by positivity
    linarith
  set k₅ := CE * (CE * q + KN ^ 2 * (k₄ * (1 + CE)) + q) + k₄ * (1 + CE) + q with hk₅
  have k₅0 : 0 ≤ k₅ := by positivity
  refine ⟨k₄ + k₅, by linarith, ?_⟩
  intro p γ C ε a b f d₁ g s hS hE hcγ hγ1 hC t₀ ht₀ N₀ hN₀ hm N hmono hNt₀ hN1 hvsq
  have hγ : 0 < γ := hc₂.trans_le hcγ
  have hat : a ≤ t₀ - 2 := by linarith [ht₀.1]
  have ht₀b : t₀ ∈ Ico a b := ⟨by linarith, ht₀.2⟩
  have hs0 : t₀ - 2 ∈ Ico a b := ⟨hat, by linarith [ht₀.2]⟩
  have hNle : ∀ t ∈ Ico t₀ b, N₀ ≤ N t := fun t ht => by rw [← hNt₀]; exact hmono ⟨le_rfl, ht₀.2⟩ ht ht.1
  have N40 : (0 : ℝ) ≤ N₀ ^ 4 := by have := hN₀.1; positivity
  have pw : ∀ x : ℝ, N₀ ≤ x → N₀ ^ 4 ≤ x ^ 2 ∧ N₀ ^ 4 ≤ x ^ 4 := fun x hx => by
    have h0 := hN₀.1
    have h1 := hN₀.2
    have h2 : N₀ ^ 4 ≤ N₀ ^ 2 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
    exact ⟨h2.trans (pow_le_pow_left₀ h0.le hx 2), pow_le_pow_left₀ h0.le hx 4⟩
  -- the times before `t₀`
  have hD0 := (hE.tot t₀ ht₀b).1
  obtain ⟨b1, b2⟩ := mback hc₂.le hat (by linarith : t₀ - 2 ≤ t₀) hD0
  have ee : t₀ - (t₀ - 2) = 2 := by ring
  rw [ee] at b1 b2
  have hinv : ∀ {Q : ℝ}, 0 ≤ Q → Real.exp (-(c₂ * 2)) * Q ≤ mBar c₂ a g t₀ → Q ≤ q * N₀ ^ 4 := fun {Q} hQ0 hQ => by
    have h1 : Q = Real.exp (c₂ * 2) * (Real.exp (-(c₂ * 2)) * Q) := by rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h1]
    have h2 : Real.exp (c₂ * 2) ≤ q := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul h2 (hQ.trans hm) (mul_nonneg (Real.exp_pos _).le hQ0) (by positivity)
  have mb0 : 0 ≤ mBar c₂ a g (t₀ - 2) := (Real.exp_pos _).le.trans (mbase hat)
  have F1 := hinv mb0 b1
  have F2 := hinv (intervalIntegral.integral_nonneg (by linarith) fun y _ => del_nonneg g y) b2
  have F3 : Real.exp (-(γ * (t₀ - 2 - a))) ≤ q * N₀ ^ 4 := by
    have h1 : Real.exp (-(γ * (t₀ - 2 - a))) = Real.exp (γ * 2) * Real.exp (-(γ * (t₀ - a))) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (le_trans ?_ ((mbase ht₀b.1).trans hm)) (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith [ht₀b.1])
  have hbar := hE.bar (t₀ - 2) hs0
  have G1 : E1 g s (t₀ - 2) ≤ CE * q * N₀ ^ 4 := by
    have := E2_nonneg g (t₀ - 2)
    have h2 : CE * mBar c₂ a g (t₀ - 2) ≤ CE * (q * N₀ ^ 4) := by gcongr
    linarith
  have G2 : E2 g (t₀ - 2) ≤ CE * q * N₀ ^ 4 := by
    have := E1_nonneg g s (t₀ - 2)
    have h2 : CE * mBar c₂ a g (t₀ - 2) ≤ CE * (q * N₀ ^ 4) := by gcongr
    linarith
  have dtot : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v < b → ∫ r in u..v, Del g r ≤ CE := fun {u v} hu huv hv => by
    have h1 := hE.tot v ⟨hu.trans huv, hv⟩
    refine le_trans ?_ h1.2
    exact intervalIntegral.integral_mono_interval hu huv le_rfl (Eventually.of_forall fun r => del_nonneg g r) h1.1
  have expmono : ∀ t₁, t₀ ≤ t₁ → Real.exp (-(γ * (t₁ - 2 - a))) ≤ q * N₀ ^ 4 := fun t₁ h => (Real.exp_le_exp.mpr (by nlinarith)).trans F3
  -- the interval that starts at `t₁ - 2`
  have start : ∀ t₁ ∈ Ico t₀ b, ∀ Z, Z = (if t₁ = t₀ then N₀ ^ 4 else N t₁ ^ 2) → 0 ≤ Z ∧ E1 g s (t₁ - 2) ≤ α * Z ∧
      (∫ r in (t₁ - 2)..t₁, Del g r) ≤ β * Z ∧ Real.exp (-(γ * (t₁ - 2 - a))) ≤ q * Z := by
    intro t₁ ht₁ Z hZ
    by_cases h : t₁ = t₀
    · rw [if_pos h] at hZ
      subst h
      rw [hZ]
      have z1 : 0 ≤ k₂ * N₀ ^ 4 := by positivity
      have z2 : 0 ≤ k₃ * N₀ ^ 4 := by positivity
      exact ⟨N40, by rw [hα]; linarith, by rw [hβ]; linarith, F3⟩
    · rw [if_neg h] at hZ
      have hN₁ := hNle t₁ ht₁
      have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
      have hZ4 : N₀ ^ 4 ≤ Z := by rw [hZ]; exact (pw _ hN₁).1
      have hlt : t₀ < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm h)
      have ht₁b : t₁ ∈ Ico a b := ⟨by linarith, ht₁.2⟩
      obtain ⟨l1, -⟩ := hE.loc (t₀ - 2) hs0 t₁ ⟨by linarith, ht₁.2⟩ (KN * N t₁) fun r hr x => hvsq t₁ ht₁ r hr x
      have dd := dtot hat (by linarith : t₀ - 2 ≤ t₁) ht₁.2
      have r1 : CE * (E1 g s (t₀ - 2) + (KN * N t₁) ^ 2 * (∫ r in (t₀ - 2)..t₁, Del g r) + Real.exp (-(γ * (t₀ - 2 - a)))) ≤ k₂ * Z := by
        have h1 : (KN * N t₁) ^ 2 * (∫ r in (t₀ - 2)..t₁, Del g r) ≤ KN ^ 2 * CE * Z := by
          rw [mul_pow, ← hZ]
          calc KN ^ 2 * Z * (∫ r in (t₀ - 2)..t₁, Del g r) ≤ KN ^ 2 * Z * CE := by gcongr
            _ = _ := by ring
        have h2 : E1 g s (t₀ - 2) ≤ CE * q * Z := G1.trans (by gcongr)
        have h3 : Real.exp (-(γ * (t₀ - 2 - a))) ≤ q * Z := F3.trans (by gcongr)
        rw [hk₂]
        calc _ ≤ CE * (CE * q * Z + KN ^ 2 * CE * Z + q * Z) := by gcongr
          _ = _ := by ring
      have e1 : ∀ r ∈ Icc (t₀ - 2) t₁, E1 g s r ≤ k₂ * Z := fun r hr => by
        have h1 := l1 r hr
        have h2 : 0 ≤ ∫ r in (t₀ - 2)..t₁, D1 g s r := intervalIntegral.integral_nonneg (by linarith) fun y _ => D1_nonneg g s y
        change E1 g s r + (∫ r in (t₀ - 2)..t₁, D1 g s r) ≤ _ at h1
        linarith
      have e2 : ∫ r in (t₀ - 2)..t₁, D1 g s r ≤ k₂ * Z := by
        have h1 := l1 (t₀ - 2) ⟨le_rfl, by linarith⟩
        change E1 g s (t₀ - 2) + (∫ r in (t₀ - 2)..t₁, D1 g s r) ≤ _ at h1
        have := E1_nonneg g s (t₀ - 2)
        linarith
      refine ⟨hZ0, ?_, ?_, (expmono t₁ ht₁.1).trans (by gcongr)⟩
      · refine (e1 _ ⟨by linarith, by linarith⟩).trans ?_
        have : 0 ≤ CE * q * Z := by positivity
        rw [hα]; linarith
      · obtain ⟨j1, -, j3, -, j5⟩ := D_int hS ht₁b hγ hC (by linarith : a ≤ t₁ - 2) (by linarith : t₁ - 2 ≤ t₁) le_rfl
        have h1 : ∫ r in (t₁ - 2)..t₁, Del g r ≤ ∫ r in (t₁ - 2)..t₁, (Kd * (D1 g s r + k₂ * Z)) := by
          refine intervalIntegral.integral_mono_on (by linarith) j3 ((j1.add intervalIntegrable_const).const_mul Kd) fun r hr => ?_
          have hr' : r ∈ Ico a b := ⟨by linarith [hr.1], hr.2.trans_lt ht₁.2⟩
          refine (hdel hS r hr').trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith))
          · unfold D1
            have := psq_nonneg 1 (dX^[2] (g r))
            have := psq_nonneg 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)
            linarith
          · refine le_trans ?_ (e1 r ⟨by linarith [hr.1], hr.2⟩)
            unfold E1
            have := psq_nonneg 0 (dX^[2] (g r))
            have := psq_nonneg 0 (gT g s r)
            linarith
        have h2 : ∫ r in (t₁ - 2)..t₁, D1 g s r ≤ ∫ r in (t₀ - 2)..t₁, D1 g s r :=
          intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl (Eventually.of_forall fun r => D1_nonneg g s r)
            (D_int hS ht₁b hγ hC hat (by linarith) le_rfl).1
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add j1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h1
        have h3 : Kd * ((∫ r in (t₁ - 2)..t₁, D1 g s r) + (t₁ - (t₁ - 2)) * (k₂ * Z)) ≤ Kd * (k₂ * Z + 2 * (k₂ * Z)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (h2.trans e2) (le_of_eq (by ring))) (by linarith)
        have : 0 ≤ q * Z := by positivity
        rw [hβ, hk₃]
        linarith
  have main : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ X, X = XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ → 0 ≤ X ∧
            (∀ r ∈ Icc (t₁ - 2) t₂, E1 g s r ≤ k₄ * X) ∧ (∫ r in (t₁ - 2)..t₂, D1 g s r) ≤ k₄ * X ∧ (∫ r in (t₁ - 2)..t₁, Del g r) ≤ k₄ * X ∧
              Real.exp (-(γ * (t₁ - 2 - a))) ≤ k₄ * X ∧ N t₂ ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) ≤ k₄ * X := by
    intro t₁ ht₁ t₂ ht₂ X hX
    have ht₂b : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
    have ht₂a : t₂ ∈ Ico a b := ⟨by linarith [ht₂b.1], ht₂.2⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (if t₁ = t₀ then N₀ ^ 4 else N t₁ ^ 2) := ⟨_, rfl⟩
    obtain ⟨Z0, s1, s2, s3⟩ := start t₁ ht₁ Z hZ
    set δ := ∫ s in t₁..t₂, Del g s with hδ
    have δ0 : 0 ≤ δ := intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y
    have hX' : X = Z + N t₂ ^ 2 * δ := by rw [hX, hZ]; rfl
    have hZX : Z ≤ X := by rw [hX']; exact le_add_of_nonneg_right (by positivity)
    have X0 : 0 ≤ X := Z0.trans hZX
    have hN2 := hN1 t₂ ht₂b
    have hN20 : 0 ≤ N t₂ := hN₀.1.le.trans (hNle t₂ ht₂b)
    have hN2' : N t₂ ^ 2 ≤ 1 := pow_le_one₀ hN20 hN2
    have ha1 : a ≤ t₁ - 2 := by linarith [ht₁.1]
    have jD := (D_int hS ht₂a hγ hC ha1 (by linarith [ht₂.1] : t₁ - 2 ≤ t₂) le_rfl).2.2.1
    have hadd : (∫ r in (t₁ - 2)..t₁, Del g r) + δ = ∫ r in (t₁ - 2)..t₂, Del g r :=
      intervalIntegral.integral_add_adjacent_intervals (D_int hS ht₂a hγ hC ha1 (by linarith : t₁ - 2 ≤ t₁) ht₂.1).2.2.1
        (D_int hS ht₂a hγ hC (by linarith : a ≤ t₁) ht₂.1 le_rfl).2.2.1
    have hd : N t₂ ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) ≤ (β + 1) * X := by
      rw [← hadd, mul_add]
      have h1 : N t₂ ^ 2 * (∫ r in (t₁ - 2)..t₁, Del g r) ≤ 1 * (β * Z) :=
        mul_le_mul hN2' s2 (intervalIntegral.integral_nonneg (by linarith) fun y _ => del_nonneg g y) zero_le_one
      have h2 : β * Z ≤ β * X := by gcongr
      have h3 : N t₂ ^ 2 * δ ≤ X := by rw [hX']; linarith
      linarith
    obtain ⟨l1, -⟩ := hE.loc (t₁ - 2) ⟨ha1, by linarith [ht₁.2]⟩ t₂ ⟨by linarith [ht₂.1], ht₂.2⟩ (KN * N t₂) fun r hr x =>
      hvsq t₂ ht₂b r ⟨by linarith [ht₁.1, hr.1], hr.2⟩ x
    have r1 : CE * (E1 g s (t₁ - 2) + (KN * N t₂) ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) + Real.exp (-(γ * (t₁ - 2 - a)))) ≤
        CE * (α + KN ^ 2 * (β + 1) + q) * X := by
      have h1 : (KN * N t₂) ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) ≤ KN ^ 2 * ((β + 1) * X) := by
        rw [mul_pow, mul_assoc]; gcongr
      have h2 : E1 g s (t₁ - 2) ≤ α * X := s1.trans (by gcongr)
      have h3 : Real.exp (-(γ * (t₁ - 2 - a))) ≤ q * X := s3.trans (by gcongr)
      calc _ ≤ CE * (α * X + KN ^ 2 * ((β + 1) * X) + q * X) := by gcongr
        _ = _ := by ring
    have z1 : 0 ≤ β * X := by positivity
    have z2 : 0 ≤ q * X := by positivity
    have z3 : 0 ≤ CE * (α + KN ^ 2 * (β + 1) + q) * X := by positivity
    have up : CE * (α + KN ^ 2 * (β + 1) + q) * X ≤ k₄ * X := by rw [hk₄]; linarith
    refine ⟨X0, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := l1 r hr
      have h2 : 0 ≤ ∫ r in (t₁ - 2)..t₂, D1 g s r := intervalIntegral.integral_nonneg (by linarith [ht₂.1]) fun y _ => D1_nonneg g s y
      change E1 g s r + (∫ r in (t₁ - 2)..t₂, D1 g s r) ≤ _ at h1
      linarith
    · have h1 := l1 (t₁ - 2) ⟨le_rfl, by linarith [ht₂.1]⟩
      change E1 g s (t₁ - 2) + (∫ r in (t₁ - 2)..t₂, D1 g s r) ≤ _ at h1
      have := E1_nonneg g s (t₁ - 2)
      linarith
    · have h2 : β * Z ≤ β * X := by gcongr
      rw [hk₄]; linarith
    · have h2 : q * Z ≤ q * X := by gcongr
      rw [hk₄]; linarith
    · refine hd.trans ?_
      rw [hk₄]; linarith
  refine ⟨fun t₁ ht₁ t₂ ht₂ X hX => ?_, fun t ht => ?_⟩
  · obtain ⟨X0, m1, m2, m3, m4, m5⟩ := main t₁ ht₁ t₂ ht₂ X hX
    have up : k₄ * X ≤ (k₄ + k₅) * X := by gcongr; linarith
    exact ⟨fun r hr => (m1 r hr).trans up, m2.trans up, m3.trans up, m4.trans up, m5.trans up⟩
  · obtain ⟨X, hX⟩ : ∃ X, X = XI t₀ N₀ N (∫ s in t₀..t, Del g s) t₀ t := ⟨_, rfl⟩
    obtain ⟨X0, m1, m2, m3, m4, m5⟩ := main t₀ ⟨le_rfl, ht₀.2⟩ t ht X hX
    have hta : t ∈ Ico a b := ⟨by linarith [ht.1], ht.2⟩
    have hNt := hNle t ht
    have hNt0 : 0 ≤ N t := hN₀.1.le.trans hNt
    obtain ⟨w1, w2⟩ := pw _ hNt
    have hXN : X ≤ (1 + CE) * N t ^ 2 := by
      rw [hX]
      unfold XI
      rw [if_pos rfl]
      have h1 := dtot ht₀b.1 ht.1 ht.2
      have h2 : N t ^ 2 * (∫ s in t₀..t, Del g s) ≤ N t ^ 2 * CE := by gcongr
      linarith
    obtain ⟨j1, j2, -, j4, -⟩ := D_int hS hta hγ hC hat (by linarith [ht.1] : t₀ - 2 ≤ t) le_rfl
    have hP2 : ∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r)) ≤ k₄ * (1 + CE) * N t ^ 2 := by
      refine (intervalIntegral.integral_mono_on (by linarith [ht.1]) j4 j1 fun r _ => ?_).trans (m2.trans ?_)
      · unfold D1
        have := psq_nonneg 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v)
        have := psq_nonneg 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)
        linarith
      · rw [mul_assoc]; gcongr
    obtain ⟨-, l2⟩ := hE.loc (t₀ - 2) hs0 t ⟨by linarith [ht.1], ht.2⟩ (KN * N t) fun r hr x => hvsq t ht r hr x
    have h1 := l2 (t₀ - 2) ⟨le_rfl, by linarith [ht.1]⟩
    change E2 g (t₀ - 2) + (∫ r in (t₀ - 2)..t, D2 g r) ≤ _ at h1
    have n1 := E2_nonneg g (t₀ - 2)
    have c1 : (KN * N t) ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) ≤ KN ^ 2 * (k₄ * (1 + CE)) * N t ^ 4 := by
      calc _ ≤ (KN * N t) ^ 2 * (k₄ * (1 + CE) * N t ^ 2) := by gcongr
        _ = _ := by ring
    have c2 : E2 g (t₀ - 2) ≤ CE * q * N t ^ 4 := G2.trans (by gcongr)
    have c3 : Real.exp (-(γ * (t₀ - 2 - a))) ≤ q * N t ^ 4 := F3.trans (by gcongr)
    have r1 : CE * (E2 g (t₀ - 2) + (KN * N t) ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) + Real.exp (-(γ * (t₀ - 2 - a)))) ≤
        CE * (CE * q + KN ^ 2 * (k₄ * (1 + CE)) + q) * N t ^ 4 := by
      calc _ ≤ CE * (CE * q * N t ^ 4 + KN ^ 2 * (k₄ * (1 + CE)) * N t ^ 4 + q * N t ^ 4) := by gcongr
        _ = _ := by ring
    have p4 : 0 ≤ N t ^ 4 := by positivity
    have z1 : 0 ≤ k₄ * N t ^ 4 := by positivity
    have z2 : 0 ≤ k₄ * (1 + CE) * N t ^ 4 := by positivity
    have z3 : 0 ≤ q * N t ^ 4 := by positivity
    have z4 : 0 ≤ CE * (CE * q + KN ^ 2 * (k₄ * (1 + CE)) + q) * N t ^ 4 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hk₅]; linarith
    · have h2 : N t ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) ≤ N t ^ 2 * (k₄ * (1 + CE) * N t ^ 2) := by gcongr
      rw [hk₅]; linarith
    · rw [hk₅]; linarith

end DiffusionWaves.FT
