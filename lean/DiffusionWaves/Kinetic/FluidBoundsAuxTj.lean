-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTi

import Mathlib.Tactic

@[expose] public section

/-!
# The bound (R4), and all bounds together
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

lemma dc_near {A : ℝ} {k : Vec3 → ℝ} (h : Dc A k) (v : Vec3) : ang v ^ 4 * |k v| ≤ A := by
  have h4 := pow_pos (ang_pos v) 4
  calc ang v ^ 4 * |k v| ≤ ang v ^ 4 * (A * (ang v ^ 4)⁻¹) := mul_le_mul_of_nonneg_left (h.bd v) h4.le
    _ = A := by rw [mul_left_comm, mul_inv_cancel₀ h4.ne', mul_one]

/-- (R4). -/
lemma f_R4 (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) {K₁ : ℝ} (hK₁ : 1 ≤ K₁) (Cs C₀ KE : ℝ) :
    ∃ K : ℝ, ∃ ε₁ > (0 : ℝ), ∀ {CE c₂ γ ε a b t₀ N₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
      {g s : ℝ → ℝ → Vec3 → ℝ} {N : ℝ → ℝ}, 0 ≤ Cs → Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N → En KE K₁ c₂ γ a b t₀ N₀ g s N → ε ≤ ε₁ →
        (∀ t₂ ∈ Ico t₀ b, ∀ t ∈ Icc t₀ t₂,
          ∃ o : MomT, FD (Ioo (t₀ - 1) b) V (massY (a + 1) f) (mm a b f) (gasFlow V (a + 1) f) t o ∧ o.η = K₁ * min (N t₂) ε ∧ ∀ x, o.s 1 x ≤ 9 * o.η) →
        ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ B : ℝ, (∀ t ∈ Icc t₁ t₂, ∀ y, (gasFlow V (a + 1) f).absU t y ≤ B) →
          N t₂ ≤ K * (N t₁ + (∫ s in t₁..t₂, Del g s) ^ (1 / 2 : ℝ) * N t₂ + B) ∧ 0 ≤ B := by
  obtain ⟨Kg, hKg, ε₁, hε₁, hg⟩ := g_pt H hV hp
  obtain ⟨Kd, hKd, hdel⟩ := del_le
  obtain ⟨Kn, hKn, hn⟩ := GF.norm_le p
  have hn0 : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have hK0 : 0 < K₁ := by linarith
  obtain ⟨MA, hMA⟩ : ∃ MA, MA = (C₀ + C₀ * C₀ + 4 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE) := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ k5, k5 = MA + 2 * Kd * KE + KE := ⟨_, rfl⟩
  obtain ⟨K6, hK6⟩ : ∃ K6, K6 = Kg * (k5 + 36) := ⟨_, rfl⟩
  refine ⟨Kn * (Cs * (K₁ + K6 + 1)) + C₀, min 1 (ε₁ / K₁), lt_min one_pos (by positivity), ?_⟩
  intro CE c₂ γ ε a b t₀ N₀ f f₀ d₁ g s N hCs h e hε hfd t₁ ht₁ t₂ ht₂ B hB
  have ε0 := h.hG.hε
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hεK : K₁ * ε ≤ ε₁ := by rw [mul_comm, ← le_div_iff₀ hK0]; exact hε.trans (min_le_right _ _)
  have c0 := h.hC₀
  have KE1 := e.one
  have MA0 : 0 ≤ MA := by rw [hMA]; positivity
  have k51 : 1 ≤ k5 := by
    have : 0 ≤ 2 * Kd * KE := by positivity
    rw [hk5]; linarith
  have K61 : 1 ≤ K6 := by rw [hK6]; exact one_le_mul_of_one_le_of_one_le hKg (by linarith)
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have hB0 : 0 ≤ B := le_trans (by unfold Flow.absU; positivity) (hB t₁ ⟨le_rfl, ht₂.1⟩ 0)
  refine ⟨?_, hB0⟩
  have hN1 := h.N0 ht₁
  have hN2 := h.N0 ht₂'
  set δ := ∫ s in t₁..t₂, Del g s with hδ
  have δ0 : 0 ≤ δ := intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y
  set sd := δ ^ (1 / 2 : ℝ) with hsd
  have sd0 : 0 ≤ sd := Real.rpow_nonneg δ0 _
  have sd2 : sd ^ 2 = δ := by rw [hsd, ← Real.sqrt_eq_rpow, Real.sq_sqrt δ0]
  obtain ⟨X, hX⟩ : ∃ X, X = XI t₀ N₀ N δ t₁ t₂ := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact XI_nonneg δ0
  have hXle : X ≤ N t₁ ^ 2 + N t₂ ^ 2 * δ := by
    rw [hX]; unfold XI
    refine add_le_add ?_ le_rfl
    split_ifs with hc
    · have h1 := h.hN₀
      refine (pow_le_pow_of_le_one h1.1.le h1.2.le (by norm_num : 2 ≤ 4)).trans (pow_le_pow_left₀ h1.1.le (h.ge t₁ ht₁) 2)
    · exact le_rfl
  obtain ⟨W, hW⟩ : ∃ W, W = N t₁ + sd * N t₂ + B := ⟨_, rfl⟩
  have hsN : 0 ≤ sd * N t₂ := by positivity
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have hW1 : N t₁ ≤ W := by rw [hW]; linarith
  have hXW : X + B ^ 2 ≤ W ^ 2 := by
    have h1 : N t₂ ^ 2 * δ = (sd * N t₂) ^ 2 := by rw [mul_pow, sd2]; ring
    rw [h1] at hXle
    rw [hW]
    have z1 : 0 ≤ N t₁ * (sd * N t₂) := by positivity
    have z2 : 0 ≤ N t₁ * B := by positivity
    have z3 : 0 ≤ sd * N t₂ * B := by positivity
    nlinarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := e.first t₁ ht₁ t₂ ht₂ X hX
  have hexp : ∀ r, t₁ ≤ r → Real.exp (-(γ * (r - a))) ≤ N t₁ := fun r hr => by
    have h1 := h.hN₀
    have h2 : Real.exp (-(γ * (r - a))) ≤ Real.exp (-(c₂ * (t₀ - a))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact mul_le_mul h.hcγ (by linarith [ht₁.1]) (by linarith [h.ht₀.1]) h.hγ.le
    refine h2.trans ((mbase (by linarith [h.ht₀.1])).trans (h.hm.trans (le_trans ?_ (h.ge t₁ ht₁))))
    calc N₀ ^ 4 ≤ N₀ ^ 1 := pow_le_pow_of_le_one h1.1.le h1.2.le (by norm_num)
      _ = N₀ := pow_one _
  -- the smooth part at a point
  have hv : ∀ t ∈ Icc t₁ t₂, ∀ x, vsq 0 (g t x) ≤ (K6 * W) ^ 2 := by
    intro t ht x
    have ht' : t ∈ Icc t₀ t₂ := ⟨ht₁.1.trans ht.1, ht.2⟩
    obtain ⟨o, ho, -, -⟩ := hfd t₂ ht₂' t ht'
    have ha1 : a ≤ t - 1 := by linarith [ht₁.1, h.ht₀.1, ht.1]
    have z1 : 0 ≤ 2 * Kd * KE * X := by positivity
    have z2 : 0 ≤ KE * X := by positivity
    have z3 : 0 ≤ MA * X := by positivity
    have ek : k5 * X = MA * X + 2 * Kd * KE * X + KE * X := by rw [hk5]; ring
    have c1 : Jt (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) t ≤ ENNReal.ofReal (k5 * X) := by
      refine ((Wd_sub (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) (show t₁ - 2 ≤ t - 1 by linarith [ht.1]) ht.2).trans (h.pA e ht₁ ht₂)).trans ?_
      rw [← hMA, ← hX]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hpsq : ∀ r ∈ Icc (t₁ - 2) t₂, psq 0 (dX (g r)) ≤ KE * X := fun r hr => by
      refine le_trans ?_ (a1 r hr)
      unfold E1
      linarith [psq_nonneg 0 (dX^[2] (g r)), psq_nonneg 0 (gT g s r)]
    have c2 : (∫ r in (t - 1)..t, Del g r) ≤ k5 * X := by
      obtain ⟨j1, -, j3, -, -⟩ := D_int h.hS (h.mem ht₂') h.hγ h.C0 ha1 (by linarith : t - 1 ≤ t) ht.2
      obtain ⟨i1, -, -, -, -⟩ := D_int h.hS (h.mem ht₂') h.hγ h.C0 (by linarith [ht₁.1, h.ht₀.1] : a ≤ t₁ - 2) (by linarith [ht₂.1] : t₁ - 2 ≤ t₂) le_rfl
      have h1 : ∫ r in (t - 1)..t, Del g r ≤ ∫ r in (t - 1)..t, (Kd * (D1 g s r + KE * X)) := by
        refine intervalIntegral.integral_mono_on (by linarith) j3 ((j1.add intervalIntegrable_const).const_mul Kd) fun r hr => ?_
        refine (hdel h.hS r ⟨ha1.trans hr.1, (hr.2.trans ht.2).trans_lt ht₂.2⟩).trans (mul_le_mul_of_nonneg_left (add_le_add ?_
          (hpsq r ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩)) (by linarith))
        unfold D1
        linarith [psq_nonneg 1 (dX^[2] (g r)), psq_nonneg 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)]
      have h2 : ∫ r in (t - 1)..t, D1 g s r ≤ KE * X :=
        (intervalIntegral.integral_mono_interval (by linarith [ht.1]) (by linarith) ht.2 (Eventually.of_forall fun r => D1_nonneg g s r) i1).trans a2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add j1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h1
      have h3 : Kd * ((∫ r in (t - 1)..t, D1 g s r) + (t - (t - 1)) * (KE * X)) ≤ Kd * (KE * X + KE * X) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 (le_of_eq (by ring))) (by linarith)
      linarith
    have c3 : psq 0 (dX (g t)) ≤ k5 * X := (hpsq t ⟨by linarith [ht.1], ht.2⟩).trans (by linarith)
    have c4 : ∀ j : Fin 9, j ≤ 4 → ∀ x, |mm a b f j t x| ≤ 6 * B := fun j hj x => by
      have h1 := (flow_U ho (massY (a + 1) f t x)).2 j hj
      rw [ho.mc.left ho.ht x, ← ho.ho] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hB t ht _) (by norm_num))
    have h5 := hg h.hG h.hS (h.mem ht₂') h.hγ h.C0 (K₁ * min (N t₂) ε) ((h.eta ht₂').2.2.trans hεK) t ⟨by linarith, ht.2⟩ (h.dcD ht₂' ht')
      (k5 * X) (6 * B) (by positivity) (by positivity) c1 c2 c3 c4 x
    refine h5.trans ?_
    have h6 : k5 * X + (6 * B) ^ 2 ≤ (k5 + 36) * (X + B ^ 2) := by
      have : 0 ≤ k5 * B ^ 2 := by positivity
      linarith
    calc Kg * (k5 * X + (6 * B) ^ 2) ≤ Kg * ((k5 + 36) * (X + B ^ 2)) := mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = K6 * (X + B ^ 2) := by rw [hK6]; ring
      _ ≤ K6 * W ^ 2 := mul_le_mul_of_nonneg_left hXW (by linarith)
      _ ≤ K6 ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨K7, hK7⟩ : ∃ K7, K7 = Kn * (Cs * (K₁ + K6 + 1)) + C₀ := ⟨_, rfl⟩
  have z7 : 0 ≤ Kn * (Cs * (K₁ + K6 + 1)) := by positivity
  have K71 : 1 ≤ K7 := by rw [hK7]; linarith
  have WK : W ≤ K7 * W := le_mul_of_one_le_left W0 K71
  rw [← hK7, ← hW]
  refine h.minN t₂ ht₂' (K7 * W) (((h.ge t₁ ht₁).trans hW1).trans WK) fun r hr => ?_
  by_cases hrt : r ≤ t₁
  · refine (h.norm t₁ ht₁ r ⟨by linarith [hr.1], hrt⟩).trans (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (hW1.trans WK)))
  · have hr1 : t₁ ≤ r := (not_le.mp hrt).le
    have hrb : r ∈ Ico t₁ b := ⟨hr1, hr.2.trans_lt ht₂.2⟩
    have hs := h.sup2 t₁ (h.mem ht₁) r hrb (K₁ * N t₁) (K6 * W) (by positivity) (by positivity)
      (fun x v => (dc_near (h.dc t₁ ht₁ t₁ ⟨by linarith [ht₁.1], le_rfl⟩ x) v).trans (h.eta ht₁).2.1)
      (fun r' hr' => Or.inr (hv r' ⟨hr'.1, hr'.2.trans hr.2⟩))
    have hs' : ∀ x v, |g r x v| ≤ (Cs * (K₁ + K6 + 1) * W) * SplitAux.wt 4 v := fun x v => by
      refine (near_iff v).1 ((hs x v).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCs
      have h1 : K₁ * N t₁ ≤ K₁ * W := mul_le_mul_of_nonneg_left hW1 hK0.le
      have h2 := (hexp t₁ le_rfl).trans hW1
      linarith
    have haI : a ∈ Ico a b := ⟨le_rfl, by linarith [h.ht₀.1, h.ht₀.2]⟩
    refine (hn h.hS h.C0 ε0 (h.hG.near a haI) r (h.mem ⟨hr.1, hrb.2⟩) _ hs').trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := (hexp r hr1).trans hW1
    have h4 : C₀ * Real.exp (-(γ * (r - a))) * ε ≤ C₀ * W := by
      calc C₀ * Real.exp (-(γ * (r - a))) * ε ≤ C₀ * W * 1 := by gcongr
        _ = _ := mul_one _
    rw [hK7]
    linarith

set_option maxHeartbeats 1000000 in
/-- **All bounds together.** -/
theorem near_of_cx (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) {K₁ CE c₂ Cs C₀ : ℝ} (hK₁ : 1 ≤ K₁) (hκ : Kap p K₁)
    (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) (hCs : 0 ≤ Cs) : ∃ C ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {γ ε a b t₀ N₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
      {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {N : ℝ → ℝ}, Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N → ε ≤ ε₁ →
        NearBounds V C t₀ b N₀ N (Del g) (gasFlow V (a + 1) f) := by
  obtain ⟨KE, hen⟩ := Cx.en hCE hK₁ hc₂
  obtain ⟨KF, ε₁, hε₁, hfl⟩ := cx_fl H hV hp hK₁ hκ
  obtain ⟨K4, ε₂, hε₂, h4⟩ := f_R4 H hV hp hK₁ Cs C₀ KE
  obtain ⟨A, hA, hpt⟩ := point_R0 V
  obtain ⟨A', hA', hsrc⟩ := flow_src V
  obtain ⟨k1, hk1⟩ : ∃ k, k = A * K₁ := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, k = KF * (C₀ + C₀) := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ k, k = KF * ((C₀ + 1) * KE + 2 * ((C₀ + C₀ * C₀ + 4 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE))) := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ k, k = 3 * (KF * ((C₀ + C₀ * C₀ + 4 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE))) := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ k, k = KF * (C₀ * KE + SplitAux.nu0⁻¹ * (KE + 1)) := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ k, k = 2 * (KF * ((C₀ + 3 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE))) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = CE + |k1| + |A'| + |k2| + |k3| + |k4| + |k5| + |k6| + |K4| := ⟨_, rfl⟩
  have n1 := abs_nonneg k1
  have n0 := abs_nonneg A'
  have n2 := abs_nonneg k2
  have n3 := abs_nonneg k3
  have n4 := abs_nonneg k4
  have n5 := abs_nonneg k5
  have n6 := abs_nonneg k6
  have n7 := abs_nonneg K4
  have u1 : k1 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u0 : A' ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u2 : k2 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u3 : k3 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u4 : k4 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u5 : k5 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u6 : k6 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u7 : K4 ≤ C := (le_abs_self _).trans (by rw [hC]; linarith)
  have u8 : CE ≤ C := by rw [hC]; linarith
  have C1 : 1 ≤ C := hCE.trans u8
  refine ⟨C, C1, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro γ ε a b t₀ N₀ f f₀ d₁ g s N h hε
  have e := hen h
  obtain ⟨hq, l, hfd⟩ := hfl h (hε.trans (min_le_left _ _))
  have r4 := h4 hCs h e (hε.trans (min_le_right _ _)) hfd
  have d0 : ∀ {u v : ℝ}, u ≤ v → 0 ≤ ∫ s in u..v, Del g s := fun huv => intervalIntegral.integral_nonneg huv fun y _ => del_nonneg g y
  have up : ∀ {k Z : ℝ}, k ≤ C → 0 ≤ Z → k * Z ≤ C * Z := fun hk hZ => mul_le_mul_of_nonneg_right hk hZ
  -- the bounds at a point
  have pt : ∀ t ∈ Ico t₀ b, ∀ y, (gasFlow V (a + 1) f).absU t y ≤ C * N t ∧ (gasFlow V (a + 1) f).absDU 1 t y ≤ C * N t ∧
      (gasFlow V (a + 1) f).absDR 0 t y ≤ C * N t := fun t ht y => by
    obtain ⟨o, ho, hη, hs⟩ := hfd t ht t ⟨ht.1, le_rfl⟩
    obtain ⟨p1, p2, p3⟩ := hpt ho hs y
    have h1 : A * o.η ≤ C * N t := by
      rw [hη]
      refine le_trans (mul_le_mul_of_nonneg_left (h.eta ht).2.1 hA) ?_
      rw [← mul_assoc, ← hk1]
      exact up u1 (h.N0 ht).le
    exact ⟨p1.trans h1, p2.trans h1, p3.trans h1⟩
  have hR2s : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ t ∈ Icc t₁ t₂,
      sq ((gasFlow V (a + 1) f).absDU 1) t + sq ((gasFlow V (a + 1) f).absDU 2) t + sq ((gasFlow V (a + 1) f).absDR 0) t ≤
        C * XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := fun t₁ ht₁ t₂ ht₂ t ht => by
    have h1 := f_R2s h e l ht₁ ht₂ ht
    rw [← hk3] at h1
    exact h1.trans (up u3 (XI_nonneg (d0 ht₂.1)))
  have htb : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.ht₀.2⟩
  refine ⟨h.ht₀.2, h.solves hV.γ_eq hq, h.hN₀.1, h.hN₀.2, h.mono, h.ge, fun t => del_nonneg g t, fun t₁ ht₁ t₂ ht₂ => ?_, fun t ht => ?_,
    fun t ht y => ⟨(pt t ht y).1, (pt t ht y).2.1⟩, fun t ht y => (pt t ht y).2.2, fun t ht y => ?_, fun t ht => ?_, ?_, fun t₁ ht₁ t₂ ht₂ => ?_,
    hR2s, fun t₁ ht₁ t₂ ht₂ => ?_, fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ B hB => ?_⟩
  · exact (h.hE.tot t₁ (h.mem ht₁)).1.symm.trans (h.hE.tot t₂ (h.mem ht₂)).1
  · have h1 := h.hE.tot t (h.mem ht)
    refine le_trans ?_ (h1.2.trans u8)
    exact intervalIntegral.integral_mono_interval (by linarith [h.ht₀.1]) ht.1 le_rfl (Eventually.of_forall fun r => del_nonneg g r) h1.1
  · obtain ⟨o, ho, -, -⟩ := hfd t ht t ⟨ht.1, le_rfl⟩
    refine (hsrc ho y).trans (up u0 (mul_nonneg ?_ ?_))
    · unfold Flow.absDU; positivity
    · unfold Flow.J Flow.absDU Flow.absDR; positivity
  · have h1 := f_Usq h e l ht
    rw [← hk2] at h1
    exact h1.trans u2
  · have h1 := hR2s t₀ htb t₀ ⟨le_rfl, h.ht₀.2⟩ t₀ ⟨le_rfl, le_rfl⟩
    have h2 : XI t₀ N₀ N (∫ s in t₀..t₀, Del g s) t₀ t₀ = N₀ ^ 4 := by
      unfold XI
      rw [if_pos rfl, intervalIntegral.integral_same, mul_zero, add_zero]
    rw [h2] at h1
    have h3 := sq_nonneg' ((gasFlow V (a + 1) f).absDR 0) t₀
    linarith
  · have h1 := f_R1 h e l ht₁ ht₂
    rw [← hk5] at h1
    exact h1.trans (up u5 (add_nonneg (d0 ht₂.1) (XI_nonneg (d0 ht₂.1))))
  · have h1 := f_R2i h e l ht₁ ht₂
    rw [← hk4] at h1
    exact h1.trans (up u4 (XI_nonneg (d0 ht₂.1)))
  · have h1 := f_R3 h e l ht
    rw [← hk6] at h1
    exact h1.trans (up u6 (pow_nonneg (h.N0 ht).le 4))
  · obtain ⟨h1, hB0⟩ := r4 t₁ ht₁ t₂ ht₂ B hB
    have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
    have q1 := (h.N0 ht₁).le
    have q2 := (h.N0 ht₂').le
    have q3 : 0 ≤ (∫ s in t₁..t₂, Del g s) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (d0 ht₂.1) _
    have q4 : 0 ≤ (∫ s in t₁..t₂, Del g s) ^ (1 / 2 : ℝ) * N t₂ := mul_nonneg q3 q2
    have h2 := h1.trans (up u7 (by linarith))
    have q6 : 0 ≤ C := by linarith
    have q5 : 0 ≤ C * (N t₂ * N t₂) := by positivity
    linarith

end DiffusionWaves.FT
