-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasQuietAuxH

public import DiffusionWaves.Kinetic.GasQuietAuxJ

import Mathlib.Tactic

@[expose] public section

/-!
# The densities at the end of a long time interval
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB FT FB.GL GF

open scoped ENNReal Topology

/-- The derivative in the time with a weight, in a time interval. -/
lemma time_one : ∃ P : ℝ≥0∞, P ≠ ⊤ ∧ ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → 0 < γ → 0 ≤ C → ∀ T ∈ Ico a b, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ T →
      Wd (fun r x => nn 1 (Tc a T g s r x)) u v ≤ 2 * (ENNReal.ofReal SplitAux.nu0⁻¹ *
        ENNReal.ofReal (∫ r in u..v, psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v))) + 2 * (P * Wd (fun r x => nn 0 (Tc a T g s r x)) u v) := by
  obtain ⟨P, hP, hPr⟩ := nn1_Proj
  refine ⟨P, hP, fun {p γ C ε a b f d₁ g s} hS hγ hC T hT u v hu huv hv => ?_⟩
  have sub : Icc u v ⊆ Icc a T := Icc_subset_Icc hu hv
  have mem : ∀ r ∈ uIcc u v, r ∈ Icc a T := fun r hr => by rw [uIcc_of_le huv] at hr; exact sub hr
  have jT := Tc_jm hS hT
  have pT1 : ∀ r x, Pg 1 (Tc a T g s r x) := fun r x => Tc_pg hS hT hγ hC r x
  have jO : Jm fun r x v => Tc a T g s r x v - Proj (Tc a T g s r x) v := Measurable.sub jT (jm_Proj jT)
  have fT := orth_fin jT pT1 (T_fin hS hT hγ hC)
  have kT : (∫⁻ r in Icc u v, ∫⁻ x, nn 1 (fun v => Tc a T g s r x v - Proj (Tc a T g s r x) v)) ≤ ENNReal.ofReal SplitAux.nu0⁻¹ *
      ENNReal.ofReal (∫ r in u..v, psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) := by
    refine (time_le huv jO ((lintegral_mono_set sub).trans_lt fT)).trans (le_of_eq ?_)
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have : Tc a T g s r = gT g s r := by
      funext x v
      unfold Tc TT ee gT
      rw [Dg_mem (mem r hr), Dg_mem (mem r hr), Dg_mem (mem r hr)]
      rfl
    simp only [this]
  have hp : ∀ r x, nn 1 (Tc a T g s r x) ≤ 2 * nn 1 (fun v => Tc a T g s r x v - Proj (Tc a T g s r x) v) + 2 * (P * nn 0 (Tc a T g s r x)) := by
    intro r x
    have h1 := nn_add 1 ((pT1 r x).1.sub (pg_Proj (pT1 r x)).1) (pg_Proj (pT1 r x)).1
    have e : (fun v => (Tc a T g s r x v - Proj (Tc a T g s r x) v) + Proj (Tc a T g s r x) v) = Tc a T g s r x := by funext v; ring
    simp only [Pi.sub_apply] at h1
    rw [e] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_right (hPr 1 _ (pT1 r x)) _))
  refine (dbl2 (A := fun r x => nn 1 (fun v => Tc a T g s r x v - Proj (Tc a T g s r x) v)) (B := fun r x => nn 0 (Tc a T g s r x))
    (R := fun r x => nn 1 (Tc a T g s r x)) hP (jm_nn jO 1) hp).trans ?_
  exact add_le_add (mul_le_mul_right kT _) le_rfl

set_option maxHeartbeats 1000000 in
/-- **The densities after the second good time.** -/
theorem un_data {CE c₂ C κ : ℝ} (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) (hC : 0 ≤ C) : ∃ K ≥ (1 : ℝ), ∀ {p γ ε a b : ℝ} {f : ℝ → Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → EB CE c₂ γ a b g s → 0 < γ → ∀ T ∈ Ico a b, ∀ e ∈ Ioo (0 : ℝ) 1,
      ∀ L : ℝ, L = T - a → 1 ≤ L * e ^ 2 → Real.exp (-(γ * (L / 16))) ≤ e ^ 4 → (∀ t ∈ Icc a T, ∀ x, vsq 1 (g t x) ≤ (κ * e) ^ 2) →
        (∀ r ∈ Icc a T, ∀ y, Dc (κ * e) (Dg a T g 0 r y)) → ∃ s₂ ∈ Icc (a + L / 16) (a + L / 4), Un K κ e p a T s₂ d₁ g s := by
  obtain ⟨K₀, hK₀, hen⟩ := energy_times (κ := κ) hCE hc₂
  obtain ⟨Ke, hKe, heb⟩ := en_bounds (c₂ := c₂) hCE hC
  obtain ⟨P, hP, hone⟩ := time_one
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  set ν := SplitAux.nu0⁻¹ with hν
  obtain ⟨q₁, hq₁⟩ : ∃ q, q = Ke * (K₀ + κ ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q, q = 2 * (ν * K₀) + 2 * (P.toReal * q₁) := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ q, q = (C + 3 * ν) * (K₀ + κ ^ 2 * K₀ + 1) := ⟨_, rfl⟩
  have hP0 := ENNReal.toReal_nonneg (a := P)
  have p1 : 0 ≤ q₁ := by rw [hq₁]; positivity
  have p2 : 0 ≤ q₂ := by rw [hq₂]; positivity
  have p3 : 0 ≤ q₃ := by rw [hq₃]; positivity
  have p4 : 0 ≤ C * C := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = K₀ + q₁ + q₂ + q₃ + C * C + C := ⟨_, rfl⟩
  refine ⟨K, by linarith, fun {p γ ε a b f d₁ g s} hS hE hγ T hT e he L hL hLe hex hn1 hDc => ?_⟩
  obtain ⟨s₂, hs₂, hEE, hD1, hD2⟩ := hen hS hE hγ hC T hT e he L hL hLe hex hn1
  have he0 := he.1
  have e2 : 0 < e ^ 2 := by positivity
  have e4 : 0 < e ^ 4 := by positivity
  have e42 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he0.le he.2.le (by norm_num)
  have hL0 : 0 < L := by
    by_contra h
    push_neg at h
    nlinarith
  have has : a ≤ s₂ := by linarith [hs₂.1]
  have hsT : s₂ ≤ T := by linarith [hs₂.2]
  have expb : ∀ r, s₂ ≤ r → Real.exp (-(γ * (r - a))) ≤ e ^ 4 := fun r hr => by
    refine le_trans (Real.exp_le_exp.mpr ?_) hex
    have : γ * (L / 16) ≤ γ * (r - a) := by gcongr; linarith [hs₂.1]
    linarith
  have up : ∀ {X : ℝ≥0∞} {q z : ℝ}, 0 ≤ z → X ≤ ENNReal.ofReal (q * z) → q ≤ K → X ≤ ENNReal.ofReal (K * z) := fun hz h hq =>
    h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq hz))
  have hun : ∀ r ∈ Icc (s₂ + 1) T, (∫⁻ r' in Icc (r - 1) r, EN a T g s r') ≤ ENNReal.ofReal (q₁ * e ^ 2) := fun r hr => by
    refine ((heb hS hE hγ T hT).2 s₂ ⟨has, hsT⟩ (κ * e) (fun t ht x => hn1 t ⟨has.trans ht.1, ht.2⟩ x) r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ Ke * (K₀ * e ^ 2 + (κ * e) ^ 2 + e ^ 2) := by
          gcongr
          · exact (hEE s₂ ⟨le_rfl, hsT⟩).1
          · exact (expb s₂ le_rfl).trans e42
      _ = _ := by rw [hq₁]; ring
  have hT0 : ∀ r ∈ Icc (s₂ + 1) T, Jt (fun r x => nn 0 (Tc a T g s r x)) r ≤ ENNReal.ofReal (q₁ * e ^ 2) := fun r hr =>
    (lintegral_mono fun r' => by unfold EN; exact le_self_add.trans le_self_add).trans (hun r hr)
  have hDi : IntervalIntegrable (D1 g s) volume s₂ T := (D_int hS hT hγ hC has hsT le_rfl).1
  refine ⟨s₂, hs₂, ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, fun r hr y => ?_⟩⟩
  · exact up e2.le ((lintegral_mono fun r' => by unfold EN; exact le_add_self.trans le_self_add).trans (hun r hr)) (by linarith)
  · exact up e2.le (hT0 r hr) (by linarith)
  · refine up (q := q₂) e2.le ?_ (by linarith)
    have hu : a ≤ r - 1 := by linarith [hr.1]
    obtain ⟨j1, -, -, -, -⟩ := D_int hS hT hγ hC hu (by linarith : r - 1 ≤ r) hr.2
    have j2 := (D_int' hS hT hγ hC hu (by linarith : r - 1 ≤ r) hr.2).1
    have h1 : ∫ r' in (r - 1)..r, psq 1 (fun x v => gT g s r' x v - Proj (gT g s r' x) v) ≤ K₀ * e ^ 2 := by
      calc _ ≤ ∫ r' in (r - 1)..r, D1 g s r' := intervalIntegral.integral_mono_on (by linarith) j2 j1 fun r' _ => by
            unfold D1
            have h1 := psq_nonneg 1 (fun x v => dX (g r') x v - Proj (dX (g r') x) v)
            have h2 := psq_nonneg 1 (dX^[2] (g r'))
            linarith
        _ ≤ ∫ r' in s₂..T, D1 g s r' := intervalIntegral.integral_mono_interval (by linarith [hr.1]) (by linarith) hr.2
              (Eventually.of_forall fun r => D1_nonneg g s r) hDi
        _ ≤ _ := hD1
    refine (hone hS hγ hC T hT (r - 1) r hu (by linarith) hr.2).trans ?_
    calc _ ≤ 2 * (ENNReal.ofReal ν * ENNReal.ofReal (K₀ * e ^ 2)) + 2 * (ENNReal.ofReal P.toReal * ENNReal.ofReal (q₁ * e ^ 2)) := by
          rw [ENNReal.ofReal_toReal hP]
          gcongr
          exact hT0 r hr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_mul hP0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), hq₂]
          congr 1; ring
  · refine up (q := K₀) e4.le (wsup hS hT hγ hC (u := r - 1) (v := r) (by linarith [hr.1]) (by linarith) hr.2 (j := 2) (by positivity) (by linarith)
      fun r' hr' => ?_) (by linarith)
    have h1 := (hEE r' ⟨by linarith [hr.1, hr'.1], hr'.2.trans hr.2⟩).2
    unfold E2 at h1
    linarith [psq_nonneg 0 (dX^[3] (g r'))]
  · refine up (q := C * C) e4.le ?_ (by linarith)
    rw [mul_assoc]
    exact wS hS hT hγ hC (u := r - 1) (v := r) (by linarith [hr.1]) (by linarith) hr.2 (expb _ (by linarith [hr.1]))
  · exact up (q := C) e4.le (wR hS hT hγ hC (u := r - 1) (v := r) (by linarith [hr.1]) (by linarith) hr.2 (expb _ (by linarith [hr.1]))) (by linarith)
  · refine up (q := C + K₀) e2.le ((wPB' hS hT hγ hC (u := r - 1) (v := r) (by linarith [hr.1]) (by linarith) hr.2 (X := e ^ 4) (expb _ (by linarith [hr.1]))
      (Z := K₀ * e ^ 2) (by positivity) (by linarith) fun r' hr' => ?_).trans (ENNReal.ofReal_le_ofReal ?_)) (by linarith)
    · have h1 := (hEE r' ⟨by linarith [hr.1, hr'.1], hr'.2.trans hr.2⟩).1
      unfold E1 at h1
      linarith [psq_nonneg 0 (dX^[2] (g r')), psq_nonneg 0 (gT g s r')]
    · nlinarith
  · refine up (q := q₃) e4.le ?_ (by linarith)
    have hX1 : e ^ 4 ≤ (K₀ + κ ^ 2 * K₀ + 1) * e ^ 4 := le_mul_of_one_le_left e4.le (by nlinarith [sq_nonneg κ])
    have h2 := wPC hS hT hγ hC (u := s₂) (v := T) has hsT le_rfl (X := (K₀ + κ ^ 2 * K₀ + 1) * e ^ 4) ((expb s₂ le_rfl).trans hX1)
      (hD2.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ]) e4.le)) (η := κ * e) ?_
    · refine h2.trans (le_of_eq ?_)
      rw [hq₃, mul_assoc]
    · obtain ⟨j1, -, -, j4, -⟩ := D_int hS hT hγ hC has hsT le_rfl
      have h3 : ∫ r in s₂..T, psq 1 (dX^[2] (g r)) ≤ K₀ * e ^ 2 := by
        refine (intervalIntegral.integral_mono_on hsT j4 j1 fun r' _ => ?_).trans hD1
        unfold D1
        have h1 := psq_nonneg 1 (fun x v => dX (g r') x v - Proj (dX (g r') x) v)
        have h2 := psq_nonneg 1 (fun x v => gT g s r' x v - Proj (gT g s r' x) v)
        linarith
      calc _ ≤ (κ * e) ^ 2 * (K₀ * e ^ 2) := by gcongr
        _ = κ ^ 2 * K₀ * e ^ 4 := by ring
        _ ≤ _ := by gcongr; linarith
  · exact hDc r ⟨has.trans hr.1, hr.2⟩ y

end DiffusionWaves.GQ
