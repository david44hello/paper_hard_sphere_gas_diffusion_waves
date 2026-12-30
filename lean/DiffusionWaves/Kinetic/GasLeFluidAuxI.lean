-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxH

public import DiffusionWaves.Kinetic.FluidBoundsAuxJ

public import DiffusionWaves.Kinetic.FluidBoundsAuxO

import Mathlib.Tactic

@[expose] public section

/-!
# The moments of the smooth part in terms of the fluid
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The density is close to one if the pressure is close to one and the entropy is small. -/
lemma log_alg {ρ θ B : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 2) (hθ : 1 / 2 ≤ θ) (hB : B ≤ 1 / 2) (h1 : |ρ * θ - 1| ≤ B)
    (h2 : |3 / 2 * Real.log θ - Real.log ρ| ≤ B) : |ρ - 1| ≤ 4 * B := by
  have r0 : 0 < ρ := by linarith
  have t0 : 0 < θ := by linarith
  have x0 : 0 < ρ * θ := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans h1
  rw [abs_le] at h1 h2 ⊢
  have e := Real.log_mul r0.ne' t0.ne'
  have l1 := Real.log_le_sub_one_of_pos x0
  have l2 : -(2 * B) ≤ Real.log (ρ * θ) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos x0)
    have h3 : 1 / 2 ≤ ρ * θ := by linarith [h1.1]
    have h4 : (ρ * θ)⁻¹ * (ρ * θ) = 1 := inv_mul_cancel₀ x0.ne'
    have h5 : (ρ * θ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ x0 (by norm_num)]; linarith
    have h6 : 0 < (ρ * θ)⁻¹ := inv_pos.mpr x0
    nlinarith [h1.1]
  have l3 := Real.log_le_sub_one_of_pos r0
  have l4 := Real.one_sub_inv_le_log_of_pos r0
  have h7 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ r0.ne'
  have b1 : Real.log ρ ≤ 8 / 5 * B := by linarith [h2.1, h1.2]
  have b2 : -(8 / 5 * B) ≤ Real.log ρ := by linarith [h2.2]
  constructor
  · linarith
  · have h8 : (1 - ρ⁻¹) * ρ ≤ 8 / 5 * B * ρ := mul_le_mul_of_nonneg_right (l4.trans b1) r0.le
    nlinarith

section Fl

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- The mass coordinate is injective. -/
lemma massY_inj (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) (ts : ℝ) {t : ℝ} (ht : t ∈ Ico (a + 1) b) : Function.Injective (massY ts f t) := by
  have e : (fun r => dens (fun v => moll f t (r, v))) = fun r => rhx (mm a b f) t r := funext fun r => (h.state hε ht r).1
  have cm : Continuous fun r => rhx (mm a b f) t r := by
    have h1 : Continuous (Function.uncurry (mm a b f 0)) := (mol_smooth ts_chi ts_chi (h.qm_av 0)).continuous
    unfold rhx
    exact continuous_const.add (h1.comp (by fun_prop : Continuous fun r : ℝ => (t, r)))
  refine StrictMono.injective fun x y hxy => ?_
  unfold massY
  simp only [e]
  refine sub_lt_sub_right ?_ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cm.intervalIntegrable 0 x) (cm.intervalIntegrable x y)]
  have h2 : ∫ _r in x..y, (1 / 2 : ℝ) ≤ ∫ r in x..y, rhx (mm a b f) t r :=
    intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const (cm.intervalIntegrable _ _) fun r _ => (h.rlo hε t r).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

/-- The averaged moments in terms of the fluid. -/
lemma fluid_mm (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) (V : FluidPar) {ts t B : ℝ} (ht : t ∈ Ico (a + 1) b) (hB : B ≤ 1 / 2)
    (hU : ∀ y, (gasFlow V ts f).absU t y ≤ B) (x : ℝ) (k : Fin 9) (hk : k ≤ 4) : |mm a b f k t x| ≤ 20 * B := by
  have hx : posX ts f t (massY ts f t x) = x := Function.leftInverse_invFun (massY_inj h hε ts ht) x
  have h1 := hU (massY ts f t x)
  obtain ⟨s1, s2, s3, -⟩ := h.state hε ht x
  obtain ⟨r1, r2, r3⟩ := h.rlo hε t x
  have e : (gasFlow V ts f).absU t (massY ts f t x) = |rhx (mm a b f) t x * thx (mm a b f) t x - 1| + |ux (mm a b f) 0 t x| + |ux (mm a b f) 1 t x| +
      |ux (mm a b f) 2 t x| + |3 / 2 * Real.log (thx (mm a b f) t x) - Real.log (rhx (mm a b f) t x)| := by
    rw [← s1, ← s2 0, ← s2 1, ← s2 2, ← s3]
    unfold Flow.absU Flow.p' gasFlow gasAt
    simp only [hx]
  rw [e] at h1
  have a1 := abs_nonneg (rhx (mm a b f) t x * thx (mm a b f) t x - 1)
  have a2 := abs_nonneg (ux (mm a b f) 0 t x)
  have a3 := abs_nonneg (ux (mm a b f) 1 t x)
  have a4 := abs_nonneg (ux (mm a b f) 2 t x)
  have a5 := abs_nonneg (3 / 2 * Real.log (thx (mm a b f) t x) - Real.log (rhx (mm a b f) t x))
  have hB0 : 0 ≤ B := by linarith
  have r0 : 0 < rhx (mm a b f) t x := by linarith
  have b0 := log_alg r1 r2 r3 hB (by linarith) (by linarith)
  have u0 : |ux (mm a b f) 0 t x| ≤ B := by linarith
  have u1 : |ux (mm a b f) 1 t x| ≤ B := by linarith
  have u2 : |ux (mm a b f) 2 t x| ≤ B := by linarith
  have p0 : |rhx (mm a b f) t x * thx (mm a b f) t x - 1| ≤ B := by linarith
  have mu : ∀ u : ℝ, |u| ≤ B → |rhx (mm a b f) t x * u| ≤ 20 * B := fun u hu => by
    rw [abs_mul, abs_of_pos r0]
    nlinarith [abs_nonneg u]
  have su : ∀ u : ℝ, |u| ≤ B → u * u ≤ B := fun u hu => by
    have h2 := abs_nonneg u
    have h3 : u * u = |u| * |u| := (abs_mul_abs_self u).symm
    nlinarith
  rcases five k hk with rfl | rfl | rfl | rfl | rfl
  · have : mm a b f 0 t x = rhx (mm a b f) t x - 1 := by unfold rhx; ring
    rw [this]; linarith
  · have : mm a b f 1 t x = rhx (mm a b f) t x * ux (mm a b f) 0 t x := by
      change _ = rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 1 t x)
      rw [mul_inv_cancel_left₀ r0.ne']
    rw [this]; exact mu _ u0
  · have : mm a b f 2 t x = rhx (mm a b f) t x * ux (mm a b f) 1 t x := by
      change _ = rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 2 t x)
      rw [mul_inv_cancel_left₀ r0.ne']
    rw [this]; exact mu _ u1
  · have : mm a b f 3 t x = rhx (mm a b f) t x * ux (mm a b f) 2 t x := by
      change _ = rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 3 t x)
      rw [mul_inv_cancel_left₀ r0.ne']
    rw [this]; exact mu _ u2
  · have : mm a b f 4 t x = 3 * (rhx (mm a b f) t x * thx (mm a b f) t x - 1) + rhx (mm a b f) t x * (ux (mm a b f) 0 t x * ux (mm a b f) 0 t x +
        ux (mm a b f) 1 t x * ux (mm a b f) 1 t x + ux (mm a b f) 2 t x * ux (mm a b f) 2 t x) := by
      have h3 : thx (mm a b f) t x = 1 / 3 * ((rhx (mm a b f) t x)⁻¹ * (3 + mm a b f 4 t x) - (ux (mm a b f) 0 t x * ux (mm a b f) 0 t x +
        ux (mm a b f) 1 t x * ux (mm a b f) 1 t x + ux (mm a b f) 2 t x * ux (mm a b f) 2 t x)) := by
        unfold thx nU; ring
      rw [h3]
      field_simp
      ring
    rw [this]
    have q0 := su _ u0
    have q1 := su _ u1
    have q2 := su _ u2
    have n0 := mul_self_nonneg (ux (mm a b f) 0 t x)
    have n1 := mul_self_nonneg (ux (mm a b f) 1 t x)
    have n2 := mul_self_nonneg (ux (mm a b f) 2 t x)
    rw [abs_le] at p0 ⊢
    have w0 : 0 ≤ rhx (mm a b f) t x * (ux (mm a b f) 0 t x * ux (mm a b f) 0 t x +
        ux (mm a b f) 1 t x * ux (mm a b f) 1 t x + ux (mm a b f) 2 t x * ux (mm a b f) 2 t x) := by positivity
    have w1 : rhx (mm a b f) t x * (ux (mm a b f) 0 t x * ux (mm a b f) 0 t x +
        ux (mm a b f) 1 t x * ux (mm a b f) 1 t x + ux (mm a b f) 2 t x * ux (mm a b f) 2 t x) ≤ 2 * (3 * B) :=
      mul_le_mul r2 (by linarith) (by positivity) (by norm_num)
    constructor <;> linarith [p0.1, p0.2]

end Fl

/-- A mean of a function that varies little. -/
lemma mol_near : ∃ A > (0 : ℝ), ∀ {Q : ℝ → ℝ → ℝ} {C C' M t x : ℝ}, Av C Q → Continuous (Q t) → (∀ q, |Q t q| ≤ C') → 0 ≤ M →
    (∀ r ∈ Icc (t - 3 / 4) (t - 1 / 4), ∀ᵐ q, |Q r q - Q t q| ≤ M) → (∀ q ∈ Icc (x - 1) x, |Q t q - Q t x| ≤ M) →
      |Mol chi chi Q t x - Q t x| ≤ A * M := by
  obtain ⟨A, hA, hs⟩ := mol_sup ts_chi ts_chi
  refine ⟨A + 1, by positivity, fun {Q C C' M t x} hQ hc hb hM h1 h2 => ?_⟩
  have a2 : Av C' (fun _ q => Q t q) := ⟨hc.measurable.comp measurable_snd, Eventually.of_forall fun q => hb q.2⟩
  have a1 : Av (C + C') (fun r q => Q r q - Q t q) := by
    refine ⟨hQ.meas.sub a2.meas, ?_⟩
    filter_upwards [hQ.bd, a2.bd] with q b1 b2
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  have e1 := mol_lin ts_chi ts_chi hQ a1 a2 1 1 (Eventually.of_forall fun r => by ring) t x
  have b1 := hs _ M _ t a1 hM h1 x
  have cc : Continuous chi := ts_chi.smooth.continuous
  have ic : Integrable fun q => chi q * Q t (x - q) := by
    refine (chi_integrable.const_mul C').mono' (cc.mul (hc.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chi_nonneg q), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) (chi_nonneg q)
  have e2 : Mol chi chi (fun _ q => Q t q) t x = ∫ q, chi q * Q t (x - q) := by
    unfold Mol
    have : ∀ r : ℝ, (∫ q : ℝ, chi r * chi q * Q t (x - q)) = chi r * ∫ q, chi q * Q t (x - q) := fun r => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun q => mul_assoc _ _ _)
    simp only [this]
    rw [integral_mul_const, chi_int, one_mul]
  have e3 : (∫ q, chi q * Q t (x - q)) - Q t x = ∫ q, chi q * (Q t (x - q) - Q t x) := by
    have : ∀ q, chi q * (Q t (x - q) - Q t x) = chi q * Q t (x - q) - chi q * Q t x := fun q => mul_sub _ _ _
    simp only [this]
    rw [integral_sub ic (chi_integrable.mul_const _), integral_mul_const, chi_int, one_mul]
  have b2 : |∫ q, chi q * (Q t (x - q) - Q t x)| ≤ M := by
    have h3 := norm_integral_le_of_norm_le (f := fun q => chi q * (Q t (x - q) - Q t x)) (chi_integrable.mul_const M) (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chi_nonneg q)]
      by_cases hq : q ∈ Icc (1 / 4 : ℝ) (3 / 4)
      · exact mul_le_mul_of_nonneg_left (h2 _ ⟨by linarith [hq.2], by linarith [hq.1]⟩) (chi_nonneg q)
      · rw [ts_chi.supp q hq]; simp)
    rwa [integral_mul_const, chi_int, one_mul] at h3
  have e4 : Mol chi chi Q t x - Q t x = Mol chi chi (fun r q => Q r q - Q t q) t x + ∫ q, chi q * (Q t (x - q) - Q t x) := by
    rw [e1, e2, ← e3]; ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  linarith

section Kin

set_option maxHeartbeats 1000000 in
/-- The moments of the smooth part at a point and their means. -/
lemma mom_mean : ∃ K > (0 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → ∀ {T : ℝ}, T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ {t d σ : ℝ}, t ∈ Icc (a + 1) T → 0 ≤ d → 0 ≤ σ →
      (∀ r ∈ Icc (t - 1) t, ∀ q, nn 0 (Dg a T g 1 r q) ≤ ENNReal.ofReal (d ^ 2)) → (∀ r ∈ Icc (t - 1) t, ∀ q, Dc σ (Dg a T s 0 r q)) →
        ∀ (k : Fin 9), k ≤ 4 → ∀ x, |mg (Dg a T g 0 t x) k - Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x| ≤ K * (d + σ) := by
  obtain ⟨A, hA, hn⟩ := mol_near
  obtain ⟨C1, hC1, h1⟩ := TT_nn
  obtain ⟨C2, hC2, h2⟩ := mg_sq
  obtain ⟨I, hI, hdc⟩ := dc_nn
  set c1 := C1.toReal with hc1
  set c2 := C2.toReal with hc2
  have c10 : 0 ≤ c1 := ENNReal.toReal_nonneg
  have c20 : 0 ≤ c2 := ENNReal.toReal_nonneg
  have e1 : C1 = ENNReal.ofReal c1 := (ENNReal.ofReal_toReal hC1).symm
  have e2 : C2 = ENNReal.ofReal c2 := (ENNReal.ofReal_toReal hC2).symm
  set L := 1 + c1 * (1 + I) + c2 with hL
  have hL1 : 1 ≤ L := by have : 0 ≤ c1 * (1 + I) + c2 := by positivity
                         linarith
  refine ⟨A * L, by positivity, fun {p γ C ε a b f d₁ g s} hS {T} hT hγ hC {t d σ} ht hd hσ hD hs k hk x => ?_⟩
  obtain ⟨B, hB⟩ := Dg_dc hS hT 0
  obtain ⟨B1, hB1⟩ := Dg_dc hS hT 1
  obtain ⟨Cg, av⟩ := mgD_av hS hT 0 k
  obtain ⟨Cm, -, hm⟩ := mg_le
  obtain ⟨KT, hKT⟩ := mgT_le hS hT hγ hC k
  have hds : 0 ≤ d + σ := by positivity
  have hM : 0 ≤ L * (d + σ) := by positivity
  have mT : ∀ r ∈ Icc (t - 1) t, ∀ q, |mg (Tc a T g s r q) k| ≤ L * (d + σ) := fun r hr q => by
    have h3 := (h1 B _ _ _ (hB r q) (hB1 r q).pg (hs r hr q).pg).1 k hk
    have h4 := h3.trans (mul_le_mul_right (add_le_add (hD r hr q) (hdc 0 (by norm_num) σ _ (hs r hr q))) _)
    rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul c10, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    refine abs_le_of_sq_le_sq (h4.trans ?_) hM
    have h5 : d ^ 2 + I * σ ^ 2 ≤ (1 + I) * (d + σ) ^ 2 := by nlinarith [mul_nonneg hd hσ, mul_nonneg hI.le (mul_nonneg hd hσ), sq_nonneg d, sq_nonneg σ, mul_nonneg hI.le (sq_nonneg d)]
    calc c1 * (d ^ 2 + I * σ ^ 2) ≤ c1 * ((1 + I) * (d + σ) ^ 2) := by gcongr
      _ = c1 * (1 + I) * (d + σ) ^ 2 := by ring
      _ ≤ L ^ 2 * (d + σ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have : c1 * (1 + I) ≤ L := by linarith
          nlinarith
      _ = _ := by ring
  have m1 : ∀ r ∈ Icc (t - 1) t, ∀ q, |mg (Dg a T g 1 r q) k| ≤ L * (d + σ) := fun r hr q => by
    have h4 := (h2 _ (hB1 r q).meas k).trans (mul_le_mul_right (hD r hr q) _)
    rw [e2, ← ENNReal.ofReal_mul c20, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    refine abs_le_of_sq_le_sq (h4.trans ?_) hM
    have h5 : d ^ 2 ≤ (d + σ) ^ 2 := by gcongr; linarith
    have h6 : c2 ≤ L ^ 2 := by
      have : 0 ≤ c1 * (1 + I) := by positivity
      nlinarith
    calc c2 * d ^ 2 ≤ L ^ 2 * (d + σ) ^ 2 := by gcongr
      _ = _ := by ring
  have cont : Continuous fun q => mg (Dg a T g 0 t q) k := continuous_iff_continuousAt.mpr fun q => (mgD_deriv hS hT 0 k t q).continuousAt
  have key := hn (Q := fun t x => mg (Dg a T g 0 t x) k) (C' := Cm * B) (t := t) (x := x) av cont (fun q => hm B _ (hB t q) k) hM ?_ ?_
  · rw [abs_sub_comm]
    calc _ ≤ A * (L * (d + σ)) := key
      _ = _ := by ring
  · intro r hr
    have hrT : r ∈ Icc a T := ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩
    filter_upwards [gm_time hS hT hγ hC hrT, gm_time hS hT hγ hC ⟨by linarith [ht.1], ht.2⟩] with q h3 h4
    have mTq : Measurable fun z => mg (Tc a T g s z q) k := by
      have h5 := mgT_jm hS hT hγ hC k
      generalize Tc a T g s = Φ at h5 ⊢
      exact h5.comp (measurable_id.prodMk measurable_const : Measurable fun z : ℝ => (z, q))
    have ii : ∀ y z : ℝ, IntervalIntegrable (fun r => mg (Tc a T g s r q) k) volume y z := fun y z =>
      int_of_bdd (F := fun z => mg (Tc a T g s z q) k) mTq fun z => hKT z q
    rw [h3 k, h4 k, intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (d + σ)) fun z hz => ?_).trans ?_
    · rw [uIoc_of_ge (by linarith [hr.2])] at hz
      rw [Real.norm_eq_abs]
      exact mT z ⟨by linarith [hr.1, hz.1], hz.2⟩ q
    · refine mul_le_of_le_one_right hM ?_
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  · intro q hq
    have h5 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun q => mg (Dg a T g 0 t q) k)
      (f' := fun q => mg (Dg a T g 1 t q) k) (C := L * (d + σ)) (x := x) (y := q) (fun q _ => (mgD_deriv hS hT 0 k t q).hasDerivWithinAt)
      (fun q _ => by rw [Real.norm_eq_abs]; exact m1 t ⟨by linarith, le_rfl⟩ q) (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h5
    refine h5.trans (mul_le_of_le_one_right hM ?_)
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]

/-- The mean of the moments of the rough part dies out. -/
lemma rough_mean {p : ℝ} (hp : 6 < p) (C : ℝ) (hC : 0 ≤ C) : ∃ K > (0 : ℝ), ∀ {γ ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → 0 < γ → ∀ {T : ℝ}, T ∈ Ico a b → ∀ t ∈ Icc (a + 1) T, ∀ (k : Fin 9) (x : ℝ),
      |Mol chi chi (dm a T d₁ k) t x| ≤ K * Real.exp (-(γ * (t - 1 - a))) := by
  obtain ⟨K, hK, hb⟩ := mol_dm_sq hp 0
  set c := K.toReal with hc
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg
  have eK : K = ENNReal.ofReal c := (ENNReal.ofReal_toReal hK).symm
  refine ⟨c * C + 1, by positivity, fun {γ ε a b f f₀ d₁ g s} hG hS hγ {T} hT t ht k x => ?_⟩
  have h1 := hb hG hS hT k t x
  simp only [Function.iterate_zero, id] at h1
  set e := Real.exp (-(γ * (t - 1 - a))) with he
  have e0 : 0 < e := Real.exp_pos _
  have h2 : bx (pR p a T d₁) t x ≤ ENNReal.ofReal (C * e ^ 2) := by
    have h3 : bx (pR p a T d₁) t x ≤ ∫⁻ r in Icc (t - 1) t, ENNReal.ofReal (e ^ 2) * (ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * roughSq p d₁ r) := by
      refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
      have hrT : r ∈ Icc a T := ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩
      have m1 : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ r z ^ 2) :=
        (((BoltzmannRelaxation.measurable_ang.comp measurable_snd).pow_const (p + 3)).mul
          ((hS.meas_d₁.comp (measurable_prodMk_left (x := r))).pow_const 2)).ennreal_ofReal
      have h4 : (∫⁻ q in Icc (x - 1) x, pR p a T d₁ r q) ≤ roughSq p d₁ r := by
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        have e1 : roughSq p d₁ r = ∫⁻ z : ℝ × Vec3, ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ r z ^ 2) ∂(volume.prod volume) := rfl
        rw [e1, lintegral_prod _ m1.aemeasurable]
        refine lintegral_congr fun q => lintegral_congr fun v => ?_
        unfold dc
        rw [indicator_of_mem hrT]
      refine h4.trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine le_mul_of_one_le_left bot_le ?_
      rw [ENNReal.one_le_ofReal, he, ← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
      push_cast
      nlinarith [hr.1]
    refine h3.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm C, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ((lintegral_mono_set fun r hr => ?_).trans hS.rough_sq) _
    exact ⟨by linarith [hr.1, ht.1], hr.2.trans_lt (ht.2.trans_lt hT.2)⟩
  have h5 := h1.trans (mul_le_mul_right h2 _)
  rw [eK, ← ENNReal.ofReal_mul c0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  refine abs_le_of_sq_le_sq (h5.trans ?_) (by positivity)
  have h6 : 0 ≤ c * C := by positivity
  calc c * (C * e ^ 2) = c * C * e ^ 2 := by ring
    _ ≤ (c * C + 1) ^ 2 * e ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

/-- **The moments of the smooth part are controlled by the fluid.** -/
theorem mom_fluid {p : ℝ} (hp : 6 < p) (C : ℝ) (hC : 0 ≤ C) : ∃ K ≥ (1 : ℝ), ∀ {γ ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → 0 < γ → cq p * ε ≤ 1 / 50 → ∀ (V : FluidPar) {T ts : ℝ}, T ∈ Ico a b →
      ∀ {t d σ B : ℝ}, t ∈ Icc (a + 1) T → 0 ≤ d → 0 ≤ σ → B ≤ 1 / 2 →
        (∀ r ∈ Icc (t - 1) t, ∀ q, nn 0 (Dg a T g 1 r q) ≤ ENNReal.ofReal (d ^ 2)) → (∀ r ∈ Icc (t - 1) t, ∀ q, Dc σ (Dg a T s 0 r q)) →
          (∀ y, (gasFlow V ts f).absU t y ≤ B) → ∀ (k : Fin 9), k ≤ 4 → ∀ x,
            |mg (Dg a T g 0 t x) k| ≤ K * (B + d + σ + Real.exp (-(γ * (t - 1 - a)))) := by
  obtain ⟨K1, hK1, h1⟩ := mom_mean
  obtain ⟨K2, hK2, h2⟩ := rough_mean hp C hC
  refine ⟨20 + K1 + K2, by linarith, fun {γ ε a b f f₀ d₁ g s} hG hS hγ hε V {T ts} hT {t d σ B} ht hd hσ hB hD hs hU k hk x => ?_⟩
  have htb : t ∈ Ico (a + 1) b := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have b1 := h1 hS hT hγ hC ht hd hσ hD hs k hk x
  have b2 := h2 hG hS hγ hT t ht k x
  have b3 := fluid_mm hG hε V htb hB hU x k hk
  have e := mm_dyj hG hS hT ht 0 k x
  simp only [Function.iterate_zero, id] at e
  set E := Real.exp (-(γ * (t - 1 - a)))
  have hE : 0 < E := Real.exp_pos _
  have hB0 : 0 ≤ B := by have h3 := hU 0; unfold Flow.absU at h3; exact le_trans (by positivity) h3
  have e2 : mg (Dg a T g 0 t x) k = (mg (Dg a T g 0 t x) k - Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x) + mm a b f k t x -
      Mol chi chi (dm a T d₁ k) t x := by rw [e]; ring
  rw [e2]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b3)) b2).trans ?_)
  have p1 : 0 ≤ (K1 + K2) * B := by positivity
  have p2 : 0 ≤ (20 + K2) * (d + σ) := by positivity
  have p3 : 0 ≤ (20 + K1) * E := by positivity
  nlinarith

end Kin

end DiffusionWaves.GF
