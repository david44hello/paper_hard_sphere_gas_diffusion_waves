-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxZB

import Mathlib.Tactic

@[expose] public section

/-!
# The size of the fluid, of the errors and of the source
-/

namespace DiffusionWaves.FB

open Set Filter

lemma abs_log_le {x : ℝ} (hx : 1 / 4 ≤ x) : |Real.log x| ≤ 4 * |x - 1| := by
  have p : 0 < x := by linarith
  have u := Real.log_le_sub_one_of_pos p
  have l := Real.one_sub_inv_le_log_of_pos p
  have i : x⁻¹ ≤ 4 := by simpa using inv_anti₀ (by norm_num) hx
  have e : 1 - x⁻¹ = x⁻¹ * (x - 1) := by field_simp
  have i0 := inv_pos.mpr p
  rw [e] at l
  have a0 := abs_nonneg (x - 1)
  have a1 : x⁻¹ * |x - 1| ≤ 4 * |x - 1| := by gcongr
  have a2 : -(x⁻¹ * |x - 1|) ≤ x⁻¹ * (x - 1) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) i0.le
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (x - 1)]

lemma sub_one_le_log {x : ℝ} (hx : 1 / 2 ≤ x) (hx2 : x ≤ 2) : |x - 1| ≤ 2 * |Real.log x| := by
  have p : 0 < x := by linarith
  have u := Real.log_le_sub_one_of_pos p
  have l := Real.one_sub_inv_le_log_of_pos p
  have a := le_abs_self (Real.log x)
  have a' := neg_abs_le (Real.log x)
  have e : 1 - x⁻¹ = (x - 1) / x := by field_simp
  rw [e, div_le_iff₀ p] at l
  rw [abs_le]
  constructor
  · linarith [abs_nonneg (Real.log x)]
  · nlinarith [abs_nonneg (Real.log x)]

/-- The size of `U` and of the moments. -/
lemma flow_U {J : Set ℝ} {V : FluidPar} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT} (h : FD J V Y m F t o) (y : ℝ) :
    F.absU t y ≤ 60 * o.s 0 (Xi Y t y) ∧ ∀ j : Fin 9, j ≤ 4 → |o.m j (Xi Y t y)| ≤ 6 * F.absU t y := by
  obtain ⟨gp, sp, ep, sS, eS, hu⟩ := h.U
  have p0 := (h.ders gp sp ep y).1
  have S0 := (h.ders h.rep.S sS eS y).1
  have u0 := (h.ders h.rep.u (hu 0).1 (hu 0).2 y).1
  have v0 := (h.ders h.rep.w₁ (hu 1).1 (hu 1).2 y).1
  have w0 := (h.ders h.rep.w₂ (hu 2).1 (hu 2).2 y).1
  set x := Xi Y t y
  have hs : ∀ k, |o.m k x| ≤ o.s 0 x := fun k => o.le_s 0 k x
  have hs0 := o.s_nonneg 0 x
  obtain ⟨r1, r2⟩ := rhx_lo o x
  obtain ⟨t1, t2⟩ := thx_lo o x
  have he := o.η1
  have he0 := o.η0
  set ρ := rhx (mt o) 0 x with hρ
  set θ := thx (mt o) 0 x with hθ
  have hρe : ρ = 1 + o.m 0 x := rfl
  have hr0 : 0 < ρ := by linarith
  have mu : ∀ i : Fin 3, ρ * Ku i o x = ![o.m 1 x, o.m 2 x, o.m 3 x] i := by
    intro i
    fin_cases i
    · change ρ * (ρ⁻¹ * o.m 1 x) = o.m 1 x; field_simp
    · change ρ * (ρ⁻¹ * o.m 2 x) = o.m 2 x; field_simp
    · change ρ * (ρ⁻¹ * o.m 3 x) = o.m 3 x; field_simp
  have ub : ∀ i : Fin 3, |Ku i o x| ≤ 1 := fun i => (u_le o i x).trans (by linarith)
  have us : ∀ i : Fin 3, |Ku i o x| ≤ 2 * o.s 0 x := by
    intro i
    have h1 : |ρ * Ku i o x| ≤ o.s 0 x := by
      rw [mu]; fin_cases i
      · exact hs 1
      · exact hs 2
      · exact hs 3
    rw [abs_mul, abs_of_pos hr0] at h1
    nlinarith [abs_nonneg (Ku i o x)]
  have um : ∀ i : Fin 3, |![o.m 1 x, o.m 2 x, o.m 3 x] i| ≤ 2 * |Ku i o x| := fun i => by
    rw [← mu, abs_mul, abs_of_pos hr0]; gcongr
  set N := nU (ux (mt o)) 0 x with hN
  have hNe : N = Ku 0 o x * Ku 0 o x + (Ku 1 o x * Ku 1 o x + Ku 2 o x * Ku 2 o x) := rfl
  have sqle : ∀ i : Fin 3, 0 ≤ Ku i o x * Ku i o x ∧ Ku i o x * Ku i o x ≤ |Ku i o x| := fun i => by
    refine ⟨mul_self_nonneg _, ?_⟩
    rw [← abs_mul_abs_self]
    exact mul_le_of_le_one_left (abs_nonneg _) (ub i)
  have hN0 : 0 ≤ N := by rw [hNe]; linarith [(sqle 0).1, (sqle 1).1, (sqle 2).1]
  have hN1 : N ≤ |Ku 0 o x| + |Ku 1 o x| + |Ku 2 o x| := by rw [hNe]; linarith [(sqle 0).2, (sqle 1).2, (sqle 2).2]
  have ρθ : 3 * (ρ * θ) = 3 + o.m 4 x - ρ * N := by
    have : θ = 1 / 3 * (ρ⁻¹ * (3 + o.m 4 x) - N) := rfl
    rw [this]; field_simp
  have hKp : Kp o x = ρ * θ - 1 := rfl
  have hKS : KS o x = 3 / 2 * Real.log θ - Real.log ρ := rfl
  have hρN : 0 ≤ ρ * N ∧ ρ * N ≤ 2 * N := ⟨by positivity, by gcongr⟩
  have m0 := abs_le.mp (hs 0)
  have m4 := abs_le.mp (hs 4)
  have b0 := us 0
  have b1 := us 1
  have b2 := us 2
  have a0 := abs_nonneg (Ku 0 o x)
  have a1 := abs_nonneg (Ku 1 o x)
  have a2 := abs_nonneg (Ku 2 o x)
  constructor
  · unfold Flow.absU
    rw [p0, u0, v0, w0, S0]
    have k1 : |Kp o x| ≤ 5 * o.s 0 x := by
      rw [hKp, abs_le]; constructor <;> linarith
    have k2 : |θ - 1| ≤ 6 * o.s 0 x := by
      have e : 3 * ρ * (θ - 1) = o.m 4 x - 3 * o.m 0 x - ρ * N := by rw [hρe] at ρθ ⊢; linear_combination ρθ
      have h1 : |3 * ρ * (θ - 1)| ≤ 27 / 4 * o.s 0 x + 37 / 4 * o.s 0 x := by
        rw [e, abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_pos (by positivity)] at h1
      have hρ1 : 98 / 100 ≤ ρ := by have := abs_le.mp (o.le 0 x); rw [hρe]; linarith
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg (θ - 1)]
    have k3 : |KS o x| ≤ 40 * o.s 0 x := by
      have l1 := abs_log_le (x := θ) (by linarith)
      have l2 := abs_log_le (x := ρ) (by linarith)
      have e2 : |ρ - 1| ≤ o.s 0 x := by rw [hρe, add_sub_cancel_left]; exact hs 0
      rw [hKS]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    linarith
  · intro j hj
    set A := F.absU t y with hA
    have hAe : A = |Kp o x| + |Ku 0 o x| + |Ku 1 o x| + |Ku 2 o x| + |KS o x| := by rw [hA]; unfold Flow.absU; rw [p0, u0, v0, w0, S0]
    have c0 := abs_nonneg (Kp o x)
    have c1 := abs_nonneg (KS o x)
    have hm4 : |o.m 4 x| ≤ 5 * A := by
      have e : o.m 4 x = 3 * Kp o x + ρ * N := by rw [hKp]; linear_combination -ρθ
      have := abs_le.mp (le_refl |Kp o x|)
      rw [e, abs_le]
      constructor <;> linarith
    have hm0 : |o.m 0 x| ≤ 6 * A := by
      have hp : 1 / 4 ≤ ρ * θ := by nlinarith
      have l1 := abs_log_le hp
      have e : Real.log ρ = 2 / 5 * (3 / 2 * Real.log (ρ * θ) - KS o x) := by
        rw [hKS, Real.log_mul hr0.ne' (by linarith)]; ring
      have h1 : |Real.log ρ| ≤ 2 / 5 * (3 / 2 * (4 * |Kp o x|) + |KS o x|) := by
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hKp]
        gcongr
      have h2 := sub_one_le_log r1 r2
      have h3 : ρ - 1 = o.m 0 x := by rw [hρe]; ring
      rw [h3] at h2
      linarith
    have h123 : ∀ i : Fin 3, |![o.m 1 x, o.m 2 x, o.m 3 x] i| ≤ 2 * A := fun i => (um i).trans (by
      have : |Ku i o x| ≤ A := by fin_cases i <;> simp only [hAe] <;> [skip; skip; skip] <;> first | (change |Ku 0 o x| ≤ _; linarith) | (change |Ku 1 o x| ≤ _; linarith) | (change |Ku 2 o x| ≤ _; linarith)
      linarith)
    have hA0 : 0 ≤ A := by rw [hAe]; positivity
    rcases five j hj with h | h | h | h | h <;> subst h
    · exact hm0
    · exact (h123 0).trans (by linarith)
    · exact (h123 1).trans (by linarith)
    · exact (h123 2).trans (by linarith)
    · linarith

set_option maxHeartbeats 1000000 in
/-- The errors are bounded by the differences of the fluxes to the viscous ones. -/
lemma KR_zero (V : FluidPar) : ∃ A ≥ (0 : ℝ), ∀ (o : MomT) x (i : Fin 4),
    |KR V i o x| ≤ A * (|Phx (mt o) i 0 x - tgm V (mt o) i 0 x| + o.η * o.s 1 x) := by
  refine ⟨2 + 20 * (|V.μ₁| + |V.μ₂|) + 400 * |V.α|, by positivity, fun o x i => ?_⟩
  have he := o.η1
  have he0 := o.η0
  have hs1 := o.s_nonneg 1 x
  obtain ⟨r1, r2⟩ := rhx_lo o x
  obtain ⟨t1, t2⟩ := thx_lo o x
  have hm : ∀ k, HasDerivAt (o.m k) (deriv (o.m k) x) x := fun k => (((o.smooth k).differentiable (by simp)) x).hasDerivAt
  have hd : ∀ k, |deriv (o.m k) x| ≤ o.s 1 x := fun k => o.le_s 1 k x
  have hb : ∀ k, |o.m k x| ≤ o.η := fun k => o.le k x
  set d : Fin 9 → ℝ := fun k => deriv (o.m k) x with hdd
  set ρ := rhx (mt o) 0 x with hρ
  set θ := thx (mt o) 0 x with hθ
  have hρe : ρ = 1 + o.m 0 x := rfl
  have hr0 : 0 < ρ := by linarith
  have ht0 : 0 < θ := by linarith
  have hr0' := hr0.ne'
  set r := ρ⁻¹ with hrd
  have hrpos : 0 < r := inv_pos.mpr hr0
  have hr2 : r ≤ 2 := by rw [hrd]; simpa using inv_anti₀ (by norm_num) r1
  have hrr : r * (1 + o.m 0 x) = 1 := by rw [← hρe, hrd]; exact inv_mul_cancel₀ hr0'
  have hrabs : |r| ≤ 2 := by rw [abs_of_pos hrpos]; exact hr2
  -- products of small factors
  have es : 0 ≤ o.η * o.s 1 x := by positivity
  have p1 : ∀ k l, |o.m k x * d l| ≤ o.η * o.s 1 x := fun k l => abs_mul_le' (hb k) (hd l)
  -- the derivatives
  have hri : HasDerivAt (fun x => (rhx (mt o) 0 x)⁻¹) (-(r ^ 2 * d 0)) x := by
    have h1 : HasDerivAt (fun x => rhx (mt o) 0 x) (d 0) x := (hm 0).const_add 1
    refine (h1.fun_inv hr0').congr_deriv ?_
    change -d 0 / ρ ^ 2 = _
    rw [hrd]; field_simp
  have hu : ∀ i : Fin 3, HasDerivAt (Ku i o) (-(r ^ 2 * d 0) * ![o.m 1 x, o.m 2 x, o.m 3 x] i + r * ![d 1, d 2, d 3] i) x := by
    intro i
    fin_cases i
    · exact hri.mul (hm 1)
    · exact hri.mul (hm 2)
    · exact hri.mul (hm 3)
  have small : ∀ (k l : Fin 9), |d k - r * (-(r ^ 2 * d 0) * o.m l x + r * d k)| ≤ 20 * (o.η * o.s 1 x) := by
    intro k l
    have e : d k - r * (-(r ^ 2 * d 0) * o.m l x + r * d k) = r ^ 2 * (2 * (o.m 0 x * d k)) + r ^ 2 * (o.m 0 x * (o.m 0 x * d k)) + r ^ 3 * (o.m l x * d 0) := by
      have : d k = (r * (1 + o.m 0 x)) ^ 2 * d k := by rw [hrr]; ring
      nth_rewrite 1 [this]
      ring
    rw [e]
    have a1 := p1 0 k
    have a2 := p1 l 0
    have a3 : |o.m 0 x * (o.m 0 x * d k)| ≤ 1 / 50 * (o.η * o.s 1 x) := abs_mul_le' ((hb 0).trans he) a1
    have b2 : |r ^ 2| ≤ 4 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hrabs 2).trans (by norm_num)
    have b3 : |r ^ 3| ≤ 8 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hrabs 3).trans (by norm_num)
    have c1 : |2 * (o.m 0 x * d k)| ≤ 2 * (o.η * o.s 1 x) := by rw [abs_mul, abs_two]; gcongr
    have q1 := abs_mul_le' b2 c1
    have q2 := abs_mul_le' b2 a3
    have q3 := abs_mul_le' b3 a2
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2)) q3).trans ?_)
    linarith
  set Δ := |Phx (mt o) i 0 x - tgm V (mt o) i 0 x| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have mA := abs_nonneg V.μ₁
  have mB := abs_nonneg V.μ₂
  have mC := abs_nonneg V.α
  have fin3 : ∀ (P T G μ : ℝ), |P - T| = Δ → |T - μ * G| ≤ |μ| * (20 * (o.η * o.s 1 x)) → |μ| ≤ |V.μ₁| + |V.μ₂| →
      |P - μ * G| ≤ (2 + 20 * (|V.μ₁| + |V.μ₂|) + 400 * |V.α|) * (Δ + o.η * o.s 1 x) := by
    intro P T G μ h1 h2 h3
    have e : P - μ * G = (P - T) + (T - μ * G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [h1]
    have h4 : |μ| * (20 * (o.η * o.s 1 x)) ≤ (|V.μ₁| + |V.μ₂|) * (20 * (o.η * o.s 1 x)) := by gcongr
    have z1 : 0 ≤ (|V.μ₁| + |V.μ₂|) * Δ := by positivity
    have z2 : 0 ≤ |V.α| * Δ := by positivity
    have z3 : 0 ≤ |V.α| * (o.η * o.s 1 x) := by positivity
    nlinarith
  have mom : ∀ (i : Fin 3) (k : Fin 9) (μ : ℝ), ![o.m 1 x, o.m 2 x, o.m 3 x] i = o.m k x → ![d 1, d 2, d 3] i = d k →
      |μ * d k - μ * Do (Ku i) o x| ≤ |μ| * (20 * (o.η * o.s 1 x)) := by
    intro i k μ h1 h2
    have e : Do (Ku i) o x = r * (-(r ^ 2 * d 0) * o.m k x + r * d k) := by
      unfold Do; rw [(hu i).deriv, h1, h2]
    rw [e, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (small k k) (abs_nonneg _)
  fin_cases i
  · exact fin3 (Phx (mt o) 0 0 x) (V.μ₁ * d 1) (Do (Ku 0) o x) V.μ₁ rfl (mom 0 1 V.μ₁ rfl rfl) (by linarith)
  · exact fin3 (Phx (mt o) 1 0 x) (V.μ₂ * d 2) (Do (Ku 1) o x) V.μ₂ rfl (mom 1 2 V.μ₂ rfl rfl) (by linarith)
  · exact fin3 (Phx (mt o) 2 0 x) (V.μ₂ * d 3) (Do (Ku 2) o x) V.μ₂ rfl (mom 2 3 V.μ₂ rfl rfl) (by linarith)
  · -- the flux of the heat
    set u : Fin 3 → ℝ := fun i => Ku i o x with hud
    set u' : Fin 3 → ℝ := fun i => -(r ^ 2 * d 0) * ![o.m 1 x, o.m 2 x, o.m 3 x] i + r * ![d 1, d 2, d 3] i with hud'
    set N' := 2 * (u 0 * u' 0 + (u 1 * u' 1 + u 2 * u' 2)) with hN'
    have hNd : HasDerivAt (nU (ux (mt o)) 0) N' x := by
      have h1 := ((hu 0).mul (hu 0)).add (((hu 1).mul (hu 1)).add ((hu 2).mul (hu 2)))
      refine h1.congr_deriv ?_
      simp only [hN', hud, hud']
      ring
    have hθd : HasDerivAt (thx (mt o) 0) (1 / 3 * ((-(r ^ 2 * d 0) * (3 + o.m 4 x) + r * d 4) - N')) x := by
      have h1 : HasDerivAt (fun x => 3 + mt o 4 0 x) (d 4) x := (hm 4).const_add 3
      exact ((hri.mul h1).sub hNd).const_mul (1 / 3)
    set θ' := 1 / 3 * ((-(r ^ 2 * d 0) * (3 + o.m 4 x) + r * d 4) - N') with hθ'
    have hρd : HasDerivAt (rhx (mt o) 0) (d 0) x := (hm 0).const_add 1
    -- the combination of the derivatives of the entropy and the pressure
    have eS : Do KS o x = r * (3 / 2 * (θ' / θ) - d 0 / ρ) := by
      unfold Do
      have h1 : HasDerivAt (KS o) (3 / 2 * (θ' / θ) - d 0 / ρ) x := ((hθd.log ht0.ne').const_mul (3 / 2)).sub (hρd.log hr0')
      rw [h1.deriv]
    have ep : Do Kp o x = r * (d 0 * θ + ρ * θ') := by
      unfold Do
      have h1 : HasDerivAt (Kp o) (d 0 * θ + ρ * θ') x := (hρd.mul hθd).sub_const 1
      rw [h1.deriv]
    have eK : KR V 3 o x = θ⁻¹ * (Phx (mt o) 3 0 x - 5 / 2 * V.α * (r * θ')) := by
      change θ⁻¹ * Phx (mt o) 3 0 x - V.α * (Do KS o x + r * (θ⁻¹ * Do Kp o x)) = _
      rw [eS, ep, hrd]
      have := ht0.ne'
      field_simp
      ring
    have hti : |θ⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr ht0)]; simpa using inv_anti₀ (by norm_num) t1
    have hT : tgm V (mt o) 3 0 x = 5 / 2 * V.α * ((d 4 - 3 * d 0) / 3) := rfl
    have ub : ∀ i : Fin 3, |u i| ≤ 2 * o.η := fun i => u_le o i x
    have ub' : ∀ i : Fin 3, |u' i| ≤ 3 * o.s 1 x := by
      intro i
      have g1 : |![o.m 1 x, o.m 2 x, o.m 3 x] i| ≤ 1 / 50 := by
        fin_cases i
        · exact (hb 1).trans he
        · exact (hb 2).trans he
        · exact (hb 3).trans he
      have g2 : |![d 1, d 2, d 3] i| ≤ o.s 1 x := by
        fin_cases i
        · exact hd 1
        · exact hd 2
        · exact hd 3
      have b2 : |r ^ 2| ≤ 4 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hrabs 2).trans (by norm_num)
      have h1 : |-(r ^ 2 * d 0) * ![o.m 1 x, o.m 2 x, o.m 3 x] i| ≤ 4 * o.s 1 x * (1 / 50) :=
        abs_mul_le' (by rw [abs_neg]; exact abs_mul_le' b2 (hd 0)) g1
      have h2 := abs_mul_le' hrabs g2
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      linarith
    have nb : |N'| ≤ 36 * (o.η * o.s 1 x) := by
      have h := fun i => abs_mul_le' (ub i) (ub' i)
      rw [hN', abs_mul, abs_two]
      have h1 := (abs_add_le (u 0 * u' 0) (u 1 * u' 1 + u 2 * u' 2)).trans (add_le_add (h 0) ((abs_add_le _ _).trans (add_le_add (h 1) (h 2))))
      linarith
    have key : |(d 4 - 3 * d 0) / 3 - r * θ'| ≤ 70 * (o.η * o.s 1 x) := by
      have e : (d 4 - 3 * d 0) / 3 - r * θ' = 1 / 3 * ((d 4 - r * (-(r ^ 2 * d 0) * o.m 4 x + r * d 4)) -
          3 * (r ^ 3 * (3 * (o.m 0 x * d 0)) + r ^ 3 * (3 * (o.m 0 x * (o.m 0 x * d 0))) + r ^ 3 * (o.m 0 x * (o.m 0 x * (o.m 0 x * d 0)))) + r * N') := by
        have : d 0 = (r * (1 + o.m 0 x)) ^ 3 * d 0 := by rw [hrr]; ring
        have h1 : 3 * d 0 = 3 * ((r * (1 + o.m 0 x)) ^ 3 * d 0) := by rw [← this]
        rw [h1, hθ']
        ring
      have b3 : |r ^ 3| ≤ 8 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hrabs 3).trans (by norm_num)
      have a0 := p1 0 0
      have a1 : |o.m 0 x * (o.m 0 x * d 0)| ≤ 1 / 50 * (o.η * o.s 1 x) := abs_mul_le' ((hb 0).trans he) a0
      have a2 : |o.m 0 x * (o.m 0 x * (o.m 0 x * d 0))| ≤ 1 / 50 * (1 / 50 * (o.η * o.s 1 x)) := abs_mul_le' ((hb 0).trans he) a1
      have c0 : |3 * (o.m 0 x * d 0)| ≤ 3 * (o.η * o.s 1 x) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
      have c1 : |3 * (o.m 0 x * (o.m 0 x * d 0))| ≤ 3 * (1 / 50 * (o.η * o.s 1 x)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
      have q0 := abs_le.mp (abs_mul_le' b3 c0)
      have q1 := abs_le.mp (abs_mul_le' b3 c1)
      have q2 := abs_le.mp (abs_mul_le' b3 a2)
      have q3 := abs_le.mp (abs_mul_le' hrabs nb)
      have q4 := abs_le.mp (small 4 4)
      rw [e, abs_le]
      constructor <;> linarith [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
    change |KR V 3 o x| ≤ _
    rw [eK, abs_mul]
    have h1 : |Phx (mt o) 3 0 x - 5 / 2 * V.α * (r * θ')| ≤ Δ + 5 / 2 * |V.α| * (70 * (o.η * o.s 1 x)) := by
      have e : Phx (mt o) 3 0 x - 5 / 2 * V.α * (r * θ') = (Phx (mt o) 3 0 x - tgm V (mt o) 3 0 x) +
          5 / 2 * V.α * ((d 4 - 3 * d 0) / 3 - r * θ') := by rw [hT]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
      gcongr
    refine (mul_le_mul hti h1 (abs_nonneg _) two_pos.le).trans ?_
    have z1 : 0 ≤ (|V.μ₁| + |V.μ₂|) * Δ := by positivity
    have z2 : 0 ≤ |V.α| * Δ := by positivity
    have z3 : 0 ≤ |V.α| * (o.η * o.s 1 x) := by positivity
    have z4 : 0 ≤ (|V.μ₁| + |V.μ₂|) * (o.η * o.s 1 x) := by positivity
    nlinarith

end DiffusionWaves.FB
