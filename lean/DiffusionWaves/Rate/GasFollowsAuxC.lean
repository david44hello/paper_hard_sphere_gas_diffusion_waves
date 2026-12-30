-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.GasFollowsAuxA

public import DiffusionWaves.Kinetic.GasLeFluidAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# The moments of the smooth part and the Riemann invariants
-/

namespace DiffusionWaves.GW

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The logarithm near one. -/
lemma log_near {q E : ℝ} (h : |q - 1| ≤ E) (hE : E ≤ 1 / 2) : |Real.log q - (q - 1)| ≤ 2 * E ^ 2 := by
  have h0 := abs_le.mp h
  have q0 : 1 / 2 ≤ q := by linarith
  have qp : 0 < q := by linarith
  have h1 := Real.log_le_sub_one_of_pos qp
  have h2 := Real.one_sub_inv_le_log_of_pos qp
  have h3 : (q - 1) ^ 2 ≤ E ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h4 : 1 - q⁻¹ = (q - 1) - (q - 1) ^ 2 * q⁻¹ := by field_simp; ring
  have h5 : q⁻¹ ≤ 2 := by rw [inv_le_comm₀ qp (by norm_num)]; linarith
  have h6 : (q - 1) ^ 2 * q⁻¹ ≤ E ^ 2 * 2 := mul_le_mul h3 h5 (by positivity) (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

/-- The exponential near zero. -/
lemma exp_near {x y E : ℝ} (hy : |y| ≤ 4 * E) (h : |x - y| ≤ 10 * E ^ 2) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 20) : |Real.exp x - 1 - y| ≤ 40 * E ^ 2 := by
  have h1 : |x| ≤ 5 * E := by
    have e : x = (x - y) + y := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := x) (by linarith)
  have h3 : x ^ 2 ≤ (5 * E) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e : Real.exp x - 1 - y = (Real.exp x - 1 - x) + (x - y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  nlinarith

/-- The density and the temperature to the first order. -/
lemma state_lin {ρ θ q S E : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hq0 : 0 < q) (hE : E ≤ 1 / 20) (hp : ρ * θ = q ^ 5) (hS : S = 3 / 2 * Real.log θ - Real.log ρ)
    (hq : |q - 1| ≤ E) (hS1 : |S| ≤ E) : |ρ - 1 - (3 * (q - 1) - 2 / 5 * S)| ≤ 40 * E ^ 2 ∧ |θ - 1 - (2 * (q - 1) + 2 / 5 * S)| ≤ 40 * E ^ 2 := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hq
  have l1 := Real.log_mul hρ.ne' hθ.ne'
  rw [hp, Real.log_pow] at l1
  push_cast at l1
  have l2 := log_near hq (by linarith)
  have eρ : Real.log ρ = 3 * Real.log q - 2 / 5 * S := by rw [hS]; linarith
  have eθ : Real.log θ = 2 * Real.log q + 2 / 5 * S := by rw [hS]; linarith
  have a1 := abs_le.mp l2
  have a2 := abs_le.mp hq
  have a3 := abs_le.mp hS1
  have sq0 := sq_nonneg E
  constructor
  · have h := exp_near (x := Real.log ρ) (y := 3 * (q - 1) - 2 / 5 * S) (E := E) (by rw [abs_le]; constructor <;> linarith)
      (by rw [eρ, abs_le]; constructor <;> linarith) hE0 hE
    rwa [Real.exp_log hρ] at h
  · have h := exp_near (x := Real.log θ) (y := 2 * (q - 1) + 2 / 5 * S) (E := E) (by rw [abs_le]; constructor <;> linarith)
      (by rw [eθ, abs_le]; constructor <;> linarith) hE0 hE
    rwa [Real.exp_log hθ] at h

/-- The moments of a local Maxwellian and the amplitudes. -/
lemma mom_alg {ρ θ u₀ u₁ u₂ S q B e : ℝ} {c : Fin 5 → ℝ} (r1 : 1 / 2 ≤ ρ) (r2 : ρ ≤ 2) (r3 : 1 / 2 ≤ θ) (q0 : 0 < q) (q5 : ρ * θ = q ^ 5)
    (hS : S = 3 / 2 * Real.log θ - Real.log ρ) (he : 0 ≤ e) (heB : e ≤ B) (hB : B ≤ 1 / 100) (hc : ∀ i, |c i| ≤ B)
    (hfl : |u₀ + 3 * cs * (q - 1) - c 0| + |u₀ - 3 * cs * (q - 1) - c 1| + |S - c 2| + |u₁ - c 3| + |u₂ - c 4| ≤ e) :
    |ρ - 1 - lm c 0| ≤ 20 * e + 3000 * B ^ 2 ∧ |ρ * u₀ - lm c 1| ≤ 20 * e + 3000 * B ^ 2 ∧ |ρ * u₁ - lm c 2| ≤ 20 * e + 3000 * B ^ 2 ∧
      |ρ * u₂ - lm c 3| ≤ 20 * e + 3000 * B ^ 2 ∧
        |3 * (ρ * θ - 1) + ρ * (u₀ * u₀ + u₁ * u₁ + u₂ * u₂) - lm c 4| ≤ 20 * e + 3000 * B ^ 2 := by
  have r0 : 0 < ρ := by linarith
  have t0 : 0 < θ := by linarith
  have p1 := abs_nonneg (u₀ + 3 * cs * (q - 1) - c 0)
  have p2 := abs_nonneg (u₀ - 3 * cs * (q - 1) - c 1)
  have p3 := abs_nonneg (S - c 2)
  have p4 := abs_nonneg (u₁ - c 3)
  have p5 := abs_nonneg (u₂ - c 4)
  have b1 := abs_le.mp (show |u₀ + 3 * cs * (q - 1) - c 0| ≤ e by linarith)
  have b2 := abs_le.mp (show |u₀ - 3 * cs * (q - 1) - c 1| ≤ e by linarith)
  have b3 := abs_le.mp (show |S - c 2| ≤ e by linarith)
  have b4 := abs_le.mp (show |u₁ - c 3| ≤ e by linarith)
  have b5 := abs_le.mp (show |u₂ - c 4| ≤ e by linarith)
  have c0 := abs_le.mp (hc 0)
  have c1 := abs_le.mp (hc 1)
  have c2 := abs_le.mp (hc 2)
  have c3 := abs_le.mp (hc 3)
  have c4 := abs_le.mp (hc 4)
  have hcs := cs_ge
  have hcs0 := cs_pos
  have hB0 : 0 ≤ B := he.trans heB
  -- the amplitude of the pressure
  obtain ⟨z, hz⟩ : ∃ z, z = (c 0 - c 1) / (6 * cs) := ⟨_, rfl⟩
  have ez : 6 * cs * z = c 0 - c 1 := by rw [hz]; field_simp
  have near : |q - 1 - z| ≤ e := by
    have h1 : |6 * cs * (q - 1 - z)| ≤ 2 * e := by rw [mul_sub, ez, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity)] at h1
    nlinarith [abs_nonneg (q - 1 - z)]
  have zB : |z| ≤ B := by
    have h1 : |6 * cs * z| ≤ 2 * B := by rw [ez, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity)] at h1
    nlinarith [abs_nonneg z]
  have n1 := abs_le.mp near
  have n2 := abs_le.mp zB
  obtain ⟨m1, m2⟩ := state_lin (E := 2 * B) r0 t0 q0 (by linarith) q5 hS (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have d1 := abs_le.mp m1
  have d2 := abs_le.mp m2
  have hBB : 0 ≤ B ^ 2 := sq_nonneg B
  have hBs : B ^ 2 ≤ B / 100 := by nlinarith
  have ρB : |ρ - 1| ≤ 14 * B := by rw [abs_le]; constructor <;> linarith [d1.1, d1.2]
  have θB : |θ - 1| ≤ 14 * B := by rw [abs_le]; constructor <;> linarith [d2.1, d2.2]
  have u0B : |u₀| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  have u1B : |u₁| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  have u2B : |u₂| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  have pr : ∀ {x y P Q : ℝ}, |x| ≤ P → |y| ≤ Q → |x * y| ≤ P * Q := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have w0 := abs_le.mp (pr ρB u0B)
  have w1 := abs_le.mp (pr ρB u1B)
  have w2 := abs_le.mp (pr ρB u2B)
  have w3 := abs_le.mp (pr ρB θB)
  have l0 : lm c 0 = 3 * z - 2 / 5 * c 2 := by rw [hz]; unfold lm; simp only [Matrix.cons_val_zero]; field_simp; ring
  have l1 : lm c 1 = (c 0 + c 1) / 2 := by unfold lm; simp
  have l2 : lm c 2 = c 3 := by unfold lm; simp
  have l3 : lm c 3 = c 4 := by unfold lm; simp
  have l4 : lm c 4 = 15 * z := by rw [hz]; unfold lm; simp only [Matrix.cons_val]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [l0, abs_le]; constructor <;> linarith [d1.1, d1.2]
  · rw [l1, abs_le]; constructor <;> linarith [w0.1, w0.2]
  · rw [l2, abs_le]; constructor <;> linarith [w1.1, w1.2]
  · rw [l3, abs_le]; constructor <;> linarith [w2.1, w2.2]
  · have su : ∀ u : ℝ, |u| ≤ 2 * B → u * u ≤ 4 * B ^ 2 := fun u hu => by
      calc u * u = |u| * |u| := (abs_mul_abs_self u).symm
        _ ≤ (2 * B) * (2 * B) := mul_le_mul hu hu (abs_nonneg _) ((abs_nonneg _).trans hu)
        _ = _ := by ring
    have q1 := su _ u0B
    have q2 := su _ u1B
    have q3 := su _ u2B
    have k0 := mul_self_nonneg u₀
    have k1 := mul_self_nonneg u₁
    have k2 := mul_self_nonneg u₂
    have k3 : 0 ≤ ρ * (u₀ * u₀ + u₁ * u₁ + u₂ * u₂) := by positivity
    have k4 : ρ * (u₀ * u₀ + u₁ * u₁ + u₂ * u₂) ≤ 2 * (12 * B ^ 2) := mul_le_mul r2 (by linarith) (by positivity) (by norm_num)
    have k5 : ρ * θ - 1 = (ρ - 1) * (θ - 1) + (ρ - 1) + (θ - 1) := by ring
    rw [l4, k5, abs_le]; constructor <;> linarith [w3.1, w3.2, d1.1, d1.2, d2.1, d2.2]

section Fl

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- The Riemann invariants of the gas in terms of the averaged moments. -/
lemma fluid_vals (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) {V : FluidPar} (hV : V.γ = 5 / 3) (ts : ℝ) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (x : ℝ) :
    (gasFlow V ts f).rp V t (massY ts f t x) = ux (mm a b f) 0 t x + 3 * cs * ((rhx (mm a b f) t x * thx (mm a b f) t x) ^ (1 / 5 : ℝ) - 1) ∧
      (gasFlow V ts f).rm V t (massY ts f t x) = ux (mm a b f) 0 t x - 3 * cs * ((rhx (mm a b f) t x * thx (mm a b f) t x) ^ (1 / 5 : ℝ) - 1) ∧
        (gasFlow V ts f).S t (massY ts f t x) = 3 / 2 * Real.log (thx (mm a b f) t x) - Real.log (rhx (mm a b f) t x) ∧
          (gasFlow V ts f).w₁ t (massY ts f t x) = ux (mm a b f) 1 t x ∧ (gasFlow V ts f).w₂ t (massY ts f t x) = ux (mm a b f) 2 t x := by
  have hx : posX ts f t (massY ts f t x) = x := Function.leftInverse_invFun (massY_inj h hε ts ht) x
  obtain ⟨s1, s2, s3, -⟩ := h.state hε ht x
  have g1 : V.γ - 1 = 2 / 3 := by rw [hV]; norm_num
  have g2 : 2 * Real.sqrt V.γ / (V.γ - 1) = 3 * cs := by rw [g1, hV]; unfold cs; ring
  have g3 : (V.γ - 1) / (2 * V.γ) = 1 / 5 := by rw [hV]; norm_num
  rw [← s1, ← s2 0, ← s2 1, ← s2 2, ← s3]
  unfold Flow.rp Flow.rm
  rw [g2, g3]
  unfold gasFlow gasAt
  simp only [hx, and_self]

/-- The averaged moments and the amplitudes. -/
lemma fluid_lin (h : Gs p ε a b f f₀) (hε : cq p * ε ≤ 1 / 50) {V : FluidPar} (hV : V.γ = 5 / 3) {ts t B e : ℝ} (ht : t ∈ Ico (a + 1) b) (he : 0 ≤ e) (heB : e ≤ B)
    (hB : B ≤ 1 / 100) (x : ℝ) {c : Fin 5 → ℝ} (hc : ∀ i, |c i| ≤ B)
    (hfl : |(gasFlow V ts f).rp V t (massY ts f t x) - c 0| + |(gasFlow V ts f).rm V t (massY ts f t x) - c 1| +
        |(gasFlow V ts f).S t (massY ts f t x) - c 2| + |(gasFlow V ts f).w₁ t (massY ts f t x) - c 3| +
          |(gasFlow V ts f).w₂ t (massY ts f t x) - c 4| ≤ e) (k : Fin 9) (hk : k ≤ 4) : |mm a b f k t x - lm c k| ≤ 20 * e + 3000 * B ^ 2 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := fluid_vals h hε hV ts ht x
  obtain ⟨r1, r2, r3⟩ := h.rlo hε t x
  rw [e1, e2, e3, e4, e5] at hfl
  have r0 : 0 < rhx (mm a b f) t x := by linarith
  have x0 : 0 < rhx (mm a b f) t x * thx (mm a b f) t x := mul_pos r0 (by linarith)
  have q5 : rhx (mm a b f) t x * thx (mm a b f) t x = ((rhx (mm a b f) t x * thx (mm a b f) t x) ^ (1 / 5 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num
  obtain ⟨a0, a1, a2, a3, a4⟩ := mom_alg r1 r2 r3 (Real.rpow_pos_of_pos x0 _) q5 rfl he heB hB hc hfl
  rcases five k hk with rfl | rfl | rfl | rfl | rfl
  · have : mm a b f 0 t x = rhx (mm a b f) t x - 1 := by unfold rhx; ring
    rw [this]; exact a0
  · have : mm a b f 1 t x = rhx (mm a b f) t x * ux (mm a b f) 0 t x := by
      change _ = rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 1 t x)
      rw [mul_inv_cancel_left₀ r0.ne']
    rw [this]; exact a1
  · have : mm a b f 2 t x = rhx (mm a b f) t x * ux (mm a b f) 1 t x := by
      change _ = rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 2 t x)
      rw [mul_inv_cancel_left₀ r0.ne']
    rw [this]; exact a2
  · have : mm a b f 3 t x = rhx (mm a b f) t x * ux (mm a b f) 2 t x := by
      change _ = rhx (mm a b f) t x * ((rhx (mm a b f) t x)⁻¹ * mm a b f 3 t x)
      rw [mul_inv_cancel_left₀ r0.ne']
    rw [this]; exact a3
  · have : mm a b f 4 t x = 3 * (rhx (mm a b f) t x * thx (mm a b f) t x - 1) + rhx (mm a b f) t x * (ux (mm a b f) 0 t x * ux (mm a b f) 0 t x +
        ux (mm a b f) 1 t x * ux (mm a b f) 1 t x + ux (mm a b f) 2 t x * ux (mm a b f) 2 t x) := by
      have h3 : thx (mm a b f) t x = 1 / 3 * ((rhx (mm a b f) t x)⁻¹ * (3 + mm a b f 4 t x) - (ux (mm a b f) 0 t x * ux (mm a b f) 0 t x +
        ux (mm a b f) 1 t x * ux (mm a b f) 1 t x + ux (mm a b f) 2 t x * ux (mm a b f) 2 t x)) := by
        unfold thx nU; ring
      rw [h3]
      field_simp
      ring
    rw [this]; exact a4

end Fl

/-- **The moments of the smooth part and the amplitudes.** -/
theorem mom_wave {p : ℝ} (hp : 6 < p) (C : ℝ) (hC : 0 ≤ C) : ∃ K ≥ (1 : ℝ), ∀ {γ ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → 0 < γ → cq p * ε ≤ 1 / 50 → ∀ {V : FluidPar}, V.γ = 5 / 3 → ∀ {T ts : ℝ}, T ∈ Ico a b →
      ∀ {t d σ B e : ℝ}, t ∈ Icc (a + 1) T → 0 ≤ d → 0 ≤ σ → 0 ≤ e → e ≤ B → B ≤ 1 / 100 →
        (∀ r ∈ Icc (t - 1) t, ∀ q, nn 0 (Dg a T g 1 r q) ≤ ENNReal.ofReal (d ^ 2)) → (∀ r ∈ Icc (t - 1) t, ∀ q, Dc σ (Dg a T s 0 r q)) →
          ∀ x, ∀ {c : Fin 5 → ℝ}, (∀ i, |c i| ≤ B) →
            |(gasFlow V ts f).rp V t (massY ts f t x) - c 0| + |(gasFlow V ts f).rm V t (massY ts f t x) - c 1| +
              |(gasFlow V ts f).S t (massY ts f t x) - c 2| + |(gasFlow V ts f).w₁ t (massY ts f t x) - c 3| +
                |(gasFlow V ts f).w₂ t (massY ts f t x) - c 4| ≤ e → ∀ (k : Fin 9), k ≤ 4 →
            |mg (Dg a T g 0 t x) k - lm c k| ≤ K * (e + B ^ 2 + d + σ + Real.exp (-(γ * (t - 1 - a)))) := by
  obtain ⟨K1, hK1, h1⟩ := mom_mean
  obtain ⟨K2, hK2, h2⟩ := rough_mean hp C hC
  refine ⟨3000 + K1 + K2, by linarith, fun {γ ε a b f f₀ d₁ g s} hG hS hγ hε {V} hV {T ts} hT {t d σ B e} ht hd hσ he heB hB hD hs x {c} hc hfl k hk => ?_⟩
  have htb : t ∈ Ico (a + 1) b := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have b1 := h1 hS hT hγ hC ht hd hσ hD hs k hk x
  have b2 := h2 hG hS hγ hT t ht k x
  have b3 := fluid_lin hG hε hV htb he heB hB x hc hfl k hk
  have e1 := mm_dyj hG hS hT ht 0 k x
  simp only [Function.iterate_zero, id] at e1
  set E := Real.exp (-(γ * (t - 1 - a)))
  have hE : 0 < E := Real.exp_pos _
  have hBB : 0 ≤ B ^ 2 := sq_nonneg B
  have e2 : mg (Dg a T g 0 t x) k - lm c k = (mg (Dg a T g 0 t x) k - Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x) + (mm a b f k t x - lm c k) -
      Mol chi chi (dm a T d₁ k) t x := by rw [e1]; ring
  rw [e2]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b3)) b2).trans ?_)
  have p1 : 0 ≤ (K1 + K2) * (e + B ^ 2) := by positivity
  have p2 : 0 ≤ (3000 + K2) * (d + σ) := by positivity
  have p3 : 0 ≤ (3000 + K1) * E := by positivity
  nlinarith

end DiffusionWaves.GW
