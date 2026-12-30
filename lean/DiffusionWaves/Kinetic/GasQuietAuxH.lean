-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTg

public import DiffusionWaves.Kinetic.GasLateAuxQ

import Mathlib.Tactic

@[expose] public section

/-!
# The energy in a long time interval with a small amplitude
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB FT FB.GL GF

open scoped ENNReal Topology

/-- **Two good times.** After the second one the energy of second order has the size `e⁴`. -/
theorem energy_times {CE c₂ κ : ℝ} (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) : ∃ K ≥ (1 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → EB CE c₂ γ a b g s → 0 < γ → 0 ≤ C → ∀ T ∈ Ico a b, ∀ e ∈ Ioo (0 : ℝ) 1, ∀ L : ℝ,
      L = T - a → 1 ≤ L * e ^ 2 → Real.exp (-(γ * (L / 16))) ≤ e ^ 4 → (∀ t ∈ Icc a T, ∀ x, vsq 1 (g t x) ≤ (κ * e) ^ 2) →
        ∃ s₂ ∈ Icc (a + L / 16) (a + L / 4), (∀ r ∈ Icc s₂ T, E1 g s r ≤ K * e ^ 2 ∧ E2 g r ≤ K * e ^ 4) ∧
          (∫ r in s₂..T, D1 g s r) ≤ K * e ^ 2 ∧ (∫ r in s₂..T, D2 g r) ≤ K * e ^ 4 := by
  have hn0 := SplitAux.nu0_pos
  set ν := SplitAux.nu0 with hν
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = CE * (16 * ((1 + 2 * CE) / c₂)) := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂, k₂ = CE * (k₁ + κ ^ 2 * CE + 1) := ⟨_, rfl⟩
  obtain ⟨k₃, hk₃⟩ : ∃ k₃, k₃ = CE * (k₁ + κ ^ 2 * k₂ + 1) := ⟨_, rfl⟩
  obtain ⟨k₄, hk₄⟩ : ∃ k₄, k₄ = 8 * (ν⁻¹ * (k₂ + k₃ + 1)) := ⟨_, rfl⟩
  obtain ⟨k₅, hk₅⟩ : ∃ k₅, k₅ = CE * (k₄ + κ ^ 2 * k₂ + 1) := ⟨_, rfl⟩
  have hCE0 : 0 < CE := by linarith
  have p1 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have p2 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have p3 : 0 ≤ k₃ := by rw [hk₃]; positivity
  have p4 : 0 ≤ k₄ := by rw [hk₄]; positivity
  have p5 : 0 ≤ k₅ := by rw [hk₅]; positivity
  refine ⟨1 + k₂ + k₅, by linarith, fun {p γ C ε a b f d₁ g s} hS hE hγ hC T hT e he L hL hLe hex hn => ?_⟩
  have he0 : 0 < e := he.1
  have e2 : 0 < e ^ 2 := by positivity
  have e4 : 0 < e ^ 4 := by positivity
  have e42 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he0.le he.2.le (by norm_num)
  have hL0 : 0 < L := by
    by_contra h
    push_neg at h
    nlinarith
  have hLi : 1 / L ≤ e ^ 2 := by rw [div_le_iff₀ hL0]; linarith
  have hT' : T = a + L := by linarith
  -- the first good time
  obtain ⟨s₁, hs₁, hm⟩ := good_time hCE hc₂ hE (α := a + L / 16) (β := a + L / 8) (by linarith) (by linarith) (by linarith [hT.2])
  have hs₁b : s₁ ∈ Ico a b := ⟨by linarith [hs₁.1], by linarith [hs₁.2, hT.2]⟩
  have hs₁T : s₁ ≤ T := by linarith [hs₁.2]
  have hbar := hE.bar s₁ hs₁b
  have hk1 : E1 g s s₁ + E2 g s₁ ≤ k₁ * e ^ 2 := by
    calc _ ≤ CE * ((1 + 2 * CE) / c₂ / (a + L / 8 - (a + L / 16))) := hbar.trans (by gcongr)
      _ = k₁ * (1 / L) := by rw [hk₁, show a + L / 8 - (a + L / 16) = L / 16 by ring]; field_simp
      _ ≤ _ := by gcongr
  have n1 := E1_nonneg g s
  have n2 := E2_nonneg g
  have expb : ∀ r, a + L / 16 ≤ r → Real.exp (-(γ * (r - a))) ≤ e ^ 4 := fun r hr => by
    refine le_trans (Real.exp_le_exp.mpr ?_) hex
    have : γ * (L / 16) ≤ γ * (r - a) := by gcongr; linarith
    linarith
  obtain ⟨iD, hD⟩ := hE.tot T hT
  have dn := del_nonneg g
  have hD1 : ∫ r in s₁..T, Del g r ≤ CE :=
    (intervalIntegral.integral_mono_interval hs₁b.1 hs₁T le_rfl (Eventually.of_forall fun r => dn r) iD).trans hD
  obtain ⟨l1, l2⟩ := hE.loc s₁ hs₁b T ⟨hs₁T, hT.2⟩ (κ * e) fun t ht x => hn t ⟨hs₁b.1.trans ht.1, ht.2⟩ x
  obtain ⟨i1, i2, i3, i4, -⟩ := D_int hS hT hγ hC hs₁b.1 hs₁T le_rfl
  have x1 := expb s₁ hs₁.1
  have r1 : ∀ t ∈ Icc s₁ T, E1 g s t + ∫ r in s₁..T, D1 g s r ≤ k₂ * e ^ 2 := fun t ht => by
    refine (l1 t ht).trans ?_
    calc _ ≤ CE * (k₁ * e ^ 2 + (κ * e) ^ 2 * CE + e ^ 2) := by
          gcongr
          · linarith [n2 s₁]
          · exact x1.trans e42
      _ = _ := by rw [hk₂]; ring
  have d1n : 0 ≤ ∫ r in s₁..T, D1 g s r := intervalIntegral.integral_nonneg hs₁T fun r _ => D1_nonneg g s r
  have r2 : ∫ r in s₁..T, D1 g s r ≤ k₂ * e ^ 2 := by linarith [r1 s₁ ⟨le_rfl, hs₁T⟩, n1 s₁]
  have two : ∀ u, s₁ ≤ u → u ≤ T → ∫ r in u..T, psq 1 (dX^[2] (g r)) ≤ k₂ * e ^ 2 := fun u hu huT => by
    obtain ⟨j1, -, -, j4, -⟩ := D_int hS hT hγ hC (hs₁b.1.trans hu) huT le_rfl
    calc _ ≤ ∫ r in u..T, D1 g s r := intervalIntegral.integral_mono_on huT j4 j1 fun r _ => by
          unfold D1
          have h1 := psq_nonneg 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v)
          have h2 := psq_nonneg 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)
          linarith
      _ ≤ ∫ r in s₁..T, D1 g s r := intervalIntegral.integral_mono_interval hu huT le_rfl (Eventually.of_forall fun r => D1_nonneg g s r) i1
      _ ≤ _ := r2
  have r3 : ∀ t ∈ Icc s₁ T, E2 g t + ∫ r in s₁..T, D2 g r ≤ k₃ * e ^ 2 := fun t ht => by
    refine (l2 t ht).trans ?_
    calc _ ≤ CE * (k₁ * e ^ 2 + (κ * e) ^ 2 * (k₂ * e ^ 2) + e ^ 2) := by
          gcongr
          · linarith [n1 s₁]
          · exact two s₁ le_rfl hs₁T
          · exact x1.trans e42
      _ = CE * (k₁ * e ^ 2 + κ ^ 2 * k₂ * e ^ 4 + e ^ 2) := by ring
      _ ≤ CE * (k₁ * e ^ 2 + κ ^ 2 * k₂ * e ^ 2 + e ^ 2) := by gcongr
      _ = _ := by rw [hk₃]; ring
  have r4 : ∫ r in s₁..T, D2 g r ≤ k₃ * e ^ 2 := by linarith [r3 s₁ ⟨le_rfl, hs₁T⟩, n2 s₁]
  -- the second good time
  have hs : ∃ s₂ ∈ Icc s₁ (s₁ + L / 8), E2 g s₂ ≤ k₄ * e ^ 4 := by
    by_contra hcon
    push_neg at hcon
    have hq : s₁ + L / 8 ≤ T := by linarith [hs₁.2]
    have low : ∀ r ∈ Icc s₁ (s₁ + L / 8), ν * (k₄ * e ^ 4) ≤ D1 g s r + D2 g r := fun r hr => by
      have hrb : r ∈ Ico a b := ⟨hs₁b.1.trans hr.1, (hr.2.trans hq).trans_lt hT.2⟩
      have h1 := (psq_zero_le hS hrb 2).2
      have h2 := (psq_zero_le hS hrb 3).2
      have h3 : E2 g r ≤ ν⁻¹ * (D1 g s r + D2 g r) := by
        have q1 := psq_nonneg 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v)
        have q2 := psq_nonneg 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)
        have q3 := psq_nonneg 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v)
        calc E2 g r ≤ ν⁻¹ * (psq 1 (dX^[2] (g r)) + psq 1 (dX^[3] (g r))) := by unfold E2; linarith
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold D1 D2; linarith
      calc _ ≤ ν * (ν⁻¹ * (D1 g s r + D2 g r)) := mul_le_mul_of_nonneg_left ((hcon r hr).le.trans h3) hn0.le
        _ = _ := by field_simp
    have h5 : ∫ r in s₁..(s₁ + L / 8), (D1 g s r + D2 g r) ≤ (k₂ + k₃) * e ^ 2 := by
      have h6 := intervalIntegral.integral_mono_interval (f := fun r => D1 g s r + D2 g r) (μ := volume) (le_refl s₁) (by linarith : s₁ ≤ s₁ + L / 8) hq
        (Eventually.of_forall fun r => add_nonneg (D1_nonneg g s r) (D2_nonneg g r)) (i1.add i2)
      rw [intervalIntegral.integral_add i1 i2] at h6
      linarith
    have isub : IntervalIntegrable (fun r => D1 g s r + D2 g r) volume s₁ (s₁ + L / 8) := (i1.add i2).mono_set (by
      rw [uIcc_of_le hs₁T, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hq)
    have h7 : ν * (k₄ * e ^ 4) * (L / 8) ≤ ∫ r in s₁..(s₁ + L / 8), (D1 g s r + D2 g r) := by
      have := intervalIntegral.integral_mono_on (by linarith : s₁ ≤ s₁ + L / 8) (intervalIntegrable_const (c := ν * (k₄ * e ^ 4))) isub low
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      calc _ = (s₁ + L / 8 - s₁) * (ν * (k₄ * e ^ 4)) := by ring
        _ ≤ _ := this
    have h8 : ν * (k₄ * e ^ 4) * (L / 8) = (k₂ + k₃ + 1) * (e ^ 2 * (L * e ^ 2)) := by rw [hk₄]; field_simp
    have h9 : (k₂ + k₃ + 1) * e ^ 2 ≤ (k₂ + k₃ + 1) * (e ^ 2 * (L * e ^ 2)) := by
      gcongr
      exact le_mul_of_one_le_right e2.le hLe
    nlinarith
  obtain ⟨s₂, hs₂, hE2⟩ := hs
  have hs₂T : s₂ ≤ T := by linarith [hs₂.2, hs₁.2]
  have hs₂b : s₂ ∈ Ico a b := ⟨hs₁b.1.trans hs₂.1, hs₂T.trans_lt hT.2⟩
  have l3 := (hE.loc s₂ hs₂b T ⟨hs₂T, hT.2⟩ (κ * e) fun t ht x => hn t ⟨hs₂b.1.trans ht.1, ht.2⟩ x).2
  have r5 : ∀ t ∈ Icc s₂ T, E2 g t + ∫ r in s₂..T, D2 g r ≤ k₅ * e ^ 4 := fun t ht => by
    refine (l3 t ht).trans ?_
    calc _ ≤ CE * (k₄ * e ^ 4 + (κ * e) ^ 2 * (k₂ * e ^ 2) + e ^ 4) := by
          gcongr
          · exact two s₂ hs₂.1 hs₂T
          · exact expb s₂ (hs₁.1.trans hs₂.1)
      _ = _ := by rw [hk₅]; ring
  have d2n : 0 ≤ ∫ r in s₂..T, D2 g r := intervalIntegral.integral_nonneg hs₂T fun r _ => D2_nonneg g r
  refine ⟨s₂, ⟨hs₁.1.trans hs₂.1, by linarith [hs₂.2, hs₁.2]⟩, fun r hr => ⟨?_, ?_⟩, ?_, ?_⟩
  · calc _ ≤ k₂ * e ^ 2 := by linarith [r1 r ⟨hs₂.1.trans hr.1, hr.2⟩]
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ k₅ * e ^ 4 := by linarith [r5 r hr]
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ ∫ r in s₁..T, D1 g s r := intervalIntegral.integral_mono_interval hs₂.1 hs₂T le_rfl (Eventually.of_forall fun r => D1_nonneg g s r) i1
      _ ≤ k₂ * e ^ 2 := r2
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ k₅ * e ^ 4 := by linarith [r5 s₂ ⟨le_rfl, hs₂T⟩, n2 s₂]
      _ ≤ _ := by gcongr; linarith

end DiffusionWaves.GQ
