-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Sup

import all DiffusionWaves.Kinetic.Sup

import Mathlib.Tactic

@[expose] public section

/-!
# The supremum norm of the smooth part, with damping

The value of the smooth part at an earlier time is damped exponentially. So for late times the smooth part has the size of the gas in the near past.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 1200000

/-- The bound of the smooth part in a window. The value at the beginning is damped. -/
private lemma window_decay {p γ C₀ ε a b l t c δ K B₁ D : ℝ}
    {f d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) (hs : Split p γ C₀ ε a b f d₁ g s)
    (hδ : 0 < δ) (hν : ∀ v, δ ≤ nuM v) (hK : 1 ≤ K)
    (hvel : swVelocity p C₀ ε K) (hc : 0 ≤ c) (hcδ : c ≤ δ / 2)
    (hl : l ∈ Ico a b) (ht : t ∈ Ico l b)
    (hB₁ : 0 ≤ B₁) (hD : 0 ≤ D)
    (hinit : ∀ x v, ang v ^ 4 * |g l x v| ≤ B₁ * Real.exp (c * (t - l)))
    (hsmall : ∀ r ∈ Icc l t, ∀ x, swSmall p (D * Real.exp (c * (t - r))) (g r x))
    (hsrc : ∀ r ∈ Icc l t, Real.exp (-(γ * (r - a))) ≤ D * Real.exp (c * (t - r))) :
    ∀ x v, ang v ^ 4 * |g t x v| ≤ 2 * B₁ + 4 * K * D := by
  let E := fun r : ℝ => Real.exp (c * (t - r))
  have hEp : ∀ r, 0 < E r := fun r => Real.exp_pos _
  have hE : ∀ r ≤ t, 1 ≤ E r := by
    intro r hr
    exact Real.one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr hr))
  have hI : ∀ r ∈ Icc l t, r ∈ Ico a b :=
    fun r hr => ⟨hl.1.trans hr.1, hr.2.trans_lt ht.2⟩
  let S : Set ℝ := {y | ∃ r ∈ Icc l t, ∃ x v, y = ang v ^ 4 * |g r x v| / E r}
  have hne : S.Nonempty :=
    ⟨ang (0 : Vec3) ^ 4 * |g t 0 0| / E t, t, ⟨ht.1, le_rfl⟩, 0, 0, rfl⟩
  have hC : 0 ≤ C₀ := by linarith
  have hbd : BddAbove S := by
    refine ⟨C₀ * ε, ?_⟩
    rintro y ⟨r, hr, x, v, rfl⟩
    apply (div_le_iff₀ (hEp r)).mpr
    exact (hs.g_sup r (hI r hr) x v).trans
      (le_mul_of_one_le_right (mul_nonneg hC hε.le) (hE r hr.2))
  let W := sSup S
  have hw : ∀ r ∈ Icc l t, ∀ x v, ang v ^ 4 * |g r x v| ≤ W * E r := by
    intro r hr x v
    apply (div_le_iff₀ (hEp r)).mp
    exact le_csSup hbd ⟨r, hr, x, v, rfl⟩
  have hW : 0 ≤ W := by
    have h := hw t ⟨ht.1, le_rfl⟩ 0 0
    have h₀ : 0 ≤ ang (0 : Vec3) ^ 4 * |g t 0 0| := by positivity
    simpa [E] using h₀.trans h
  let A := B₁ + W / 2 + 2 * K * D
  have hK₀ : 0 ≤ K := by linarith
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hBA : B₁ ≤ A := by
    unfold A
    linarith [mul_nonneg hK₀ hD]
  have hnew : ∀ r ∈ Icc l t, ∀ x v, ang v ^ 4 * |g r x v| ≤ A * E r := by
    intro r hr x v
    let x₀ := x - (r - a) * v 0
    let X := fun y : ℝ => x₀ + (y - a) * v 0
    let F := fun y : ℝ => g y (X y) v
    let q := fun y : ℝ =>
      Lop (g y (X y)) v + Gam (g y (X y)) (g y (X y)) v + s y (X y) v
    have hνv : 0 ≤ nuM v := hδ.le.trans (hν v)
    have hq : IntervalIntegrable q volume a r := (hs.eq x₀ v r (hI r hr)).1
    have he : ∀ y ∈ Icc l r, F y = ∫ z in a..y, q z := by
      intro y hy
      exact (hs.eq x₀ v y (hI y ⟨hy.1, hy.2.trans hr.2⟩)).2
    have hi : ang v ^ 4 * |F l| ≤ A * Real.exp (c * (t - l)) :=
      (hinit (X l) v).trans (mul_le_mul_of_nonneg_right hBA (hEp l).le)
    have hb : ∀ y ∈ Icc l r, ang v ^ 4 * |q y + nuM v * F y| ≤
        (nuM v - c) * (A * Real.exp (c * (t - y))) := by
      intro y hy
      have hy' : y ∈ Icc l t := ⟨hy.1, hy.2.trans hr.2⟩
      have hyI := hI y hy'
      have hS : |s y (X y) v| ≤ C₀ * (D * E y) :=
        (hs.s_sup y hyI (X y) v).trans
          (mul_le_mul_of_nonneg_left (hsrc y hy') hC)
      have hforce := hvel (g y (X y)) (W * E y) (D * E y)
        (sw_meas_slice hs y (X y)) (mul_nonneg hW (hEp y).le)
        (mul_nonneg hD (hEp y).le) (hs.g_sup y hyI (X y))
        (hw y hy' (X y)) (hsmall y hy' (X y)) v (s y (X y) v) hS (hs.s_supp y (X y) v)
      have hcoef : nuM v / 2 ≤ nuM v - c := by linarith [hν v]
      calc
        _ ≤ nuM v * (W * E y / 4 + K * (D * E y)) := hforce
        _ = nuM v / 2 * ((W / 2 + 2 * K * D) * E y) := by ring
        _ ≤ nuM v / 2 * (A * E y) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply mul_le_mul_of_nonneg_right _ (hEp y).le
          unfold A
          linarith
        _ ≤ (nuM v - c) * (A * E y) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hA (hEp y).le)
    have h := sw_path hl.1 hr.1 hνv (show 0 ≤ ang v ^ 4 by positivity) hq he hi hb
    have hx : X r = x := by unfold X x₀; ring
    change ang v ^ 4 * |g r (X r) v| ≤ A * E r at h
    rwa [hx] at h
  have hWA : W ≤ A := by
    apply csSup_le hne
    rintro y ⟨r, hr, x, v, rfl⟩
    exact (div_le_iff₀ (hEp r)).mpr (hnew r hr x v)
  have hfinal : W ≤ 2 * B₁ + 4 * K * D := by
    unfold A at hWA
    linarith only [hWA]
  intro x v
  have h := hw t ⟨ht.1, le_rfl⟩ x v
  simpa [E] using h.trans (mul_le_mul_of_nonneg_right hfinal (hEp t).le)

/-- **The smooth part at a time `t`**: the size of the gas in `[l, t]`, and terms that decay exponentially. -/
theorem sup_decay (H : CitedInputs) {p γ C₀ : ℝ} (hp : 6 < p) (hγ : 0 < γ) (hC₀ : 1 ≤ C₀) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ εs ∈ Ioc (0 : ℝ) ε₀,
      ∀ (a b : ℝ) (f : ℝ → Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ), a < b →
      (∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal εs) → Split p γ C₀ εs a b f d₁ g s →
        ∀ l ∈ Ico a b, ∀ t ∈ Ico l b, ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Icc l t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B) →
          ∀ x v, ang v ^ 4 * |g t x v| ≤ C * (Real.exp (-(c * (t - l))) + B + Real.exp (-(γ * (l - a)))) := by
  obtain ⟨hνm, δ, hδ, hν⟩ := sw_frequency
  obtain ⟨K, hK, η, hη, hv⟩ := sw_velocity H hp hC₀ hδ hν
  have hC₀' : 0 < C₀ := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨δ / 2, by positivity, 1 + 2 * C₀ + 4 * K * C₀, by nlinarith [mul_pos hK0 hC₀'], min (1 / 2) η, ⟨lt_min (by norm_num) hη, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro εs hεs a b f d₁ g s hab hne hs l hl t ht B hB hbound x v
  have hε1 : εs ≤ 1 := hεs.2.trans ((min_le_left _ _).trans (by norm_num))
  have hvel := hv εs ⟨hεs.1, hεs.2.trans (min_le_right _ _)⟩
  set e := Real.exp (-(γ * (l - a))) with he
  set e' := Real.exp (-(δ / 2 * (t - l))) with he'
  have he0 : 0 < e := Real.exp_pos _
  have he0' : 0 < e' := Real.exp_pos _
  have hE : ∀ r ≤ t, 1 ≤ Real.exp (δ / 2 * (t - r)) := fun r hr =>
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
  have hD : 0 ≤ B + C₀ * e := by positivity
  have hdec : ∀ r ∈ Icc l t, Real.exp (-(γ * (r - a))) ≤ e := fun r hr =>
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hγ.le))
  have hI : ∀ r ∈ Icc l t, r ∈ Ico a b := fun r hr => ⟨hl.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hw := window_decay (B₁ := C₀ * εs * e') (D := B + C₀ * e) hC₀ hεs.1 hs hδ hν hK hvel (by positivity : 0 ≤ δ / 2) le_rfl hl ht
    (by have := hεs.1; positivity) hD
    (fun x v => by
      have h1 : e' * Real.exp (δ / 2 * (t - l)) = 1 := by rw [he', ← Real.exp_add]; simp
      rw [mul_assoc (C₀ * εs), h1, mul_one]
      exact hs.g_sup l hl x v)
    (fun r hr x => by
      have hrough : phaseNorm p (d₁ r) ≤ ENNReal.ofReal (C₀ * e) :=
        (sw_rough hε1 hab hne hs (hI r hr)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdec r hr) hC₀'.le))
      exact sw_small_of_phase hs (hI r hr) (mul_nonneg hC₀'.le he0.le) hB (le_mul_of_one_le_right hD (hE r hr.2)) hrough (hbound r hr) x)
    (fun r hr => by
      refine (hdec r hr).trans (le_trans ?_ (le_mul_of_one_le_right hD (hE r hr.2)))
      have h : e ≤ C₀ * e := le_mul_of_one_le_left he0.le hC₀
      linarith)
  refine (hw x v).trans ?_
  have h1 : C₀ * εs * e' ≤ C₀ * e' := by
    refine mul_le_mul_of_nonneg_right ?_ he0'.le
    exact mul_le_of_le_one_right hC₀'.le hε1
  have h2 : 4 * K * B ≤ 4 * K * C₀ * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    exact le_mul_of_one_le_right (by positivity) hC₀
  have p1 : 0 ≤ C₀ * e := by positivity
  have p2 : 0 ≤ K * C₀ * e' := by positivity
  have p3 : 0 ≤ C₀ * B := by positivity
  calc 2 * (C₀ * εs * e') + 4 * K * (B + C₀ * e) ≤ 2 * (C₀ * e') + (4 * K * C₀ * B + 4 * K * C₀ * e) := by linarith
    _ ≤ (1 + 2 * C₀ + 4 * K * C₀) * (e' + B + e) := by nlinarith

end DiffusionWaves
