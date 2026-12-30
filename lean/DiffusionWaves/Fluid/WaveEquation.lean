-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.WavesDefs

public import DiffusionWaves.Fluid.Quiet

public import DiffusionWaves.Fluid.WaveMass

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private lemma kernel_dx {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatWave D 1 t) (-(x / (2 * D * t)) * heatWave D 1 t x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (4 * D * t)) (-(2 * x) / (4 * D * t)) x := by
    simpa using ((hasDerivAt_pow 2 x).neg).div_const (4 * D * t)
  refine (h1.exp.const_mul (1 / Real.sqrt (4 * Real.pi * D * t))).congr_deriv ?_
  unfold heatWave; field_simp; ring

private lemma kernel_dt {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatWave D 1 s x) ((-(1 / (2 * t)) + x ^ 2 / (4 * D * t ^ 2)) * heatWave D 1 t x) t := by
  have hs : 0 < 4 * Real.pi * D * t := by positivity
  have h0 : HasDerivAt (fun s : ℝ => 4 * Real.pi * D * s) (4 * Real.pi * D) t := by simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
  have h0' : HasDerivAt (fun s : ℝ => 4 * D * s) (4 * D) t := by simpa using (hasDerivAt_id t).const_mul (4 * D)
  have h1 := (h0.sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne'
  have h2 := (h0'.inv (by positivity : 4 * D * t ≠ 0)).const_mul (-x ^ 2)
  have h3 := h1.mul h2.exp
  have he : (fun s => heatWave D 1 s x) = fun s => (Real.sqrt (4 * Real.pi * D * s))⁻¹ * Real.exp (-x ^ 2 * (4 * D * s)⁻¹) := by
    funext s; unfold heatWave; rw [one_div, div_eq_mul_inv (-x ^ 2)]
  rw [he]
  refine h3.congr_deriv ?_
  simp only [Pi.inv_apply]
  have h4 : Real.sqrt (4 * Real.pi * D * t) ^ 2 = 4 * Real.pi * D * t := Real.sq_sqrt hs.le
  have h5 : heatWave D 1 t x = (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-x ^ 2 * (4 * D * t)⁻¹) := congrFun he t
  rw [h5]
  have h6 := (Real.sqrt_pos.2 hs).ne'
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (4 * Real.pi * D * t) := ⟨_, rfl⟩
  rw [← hr] at h4 h6 ⊢
  have h7 : 4 * Real.pi * D = r ^ 2 / t := by rw [h4]; field_simp
  rw [h7]
  field_simp

private lemma phi_dt {γ D m t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => hopfPhi γ D m s x) (hopfQ γ D m * (-(x / (2 * t)) * heatWave D 1 t x)) t := by
  have hs : 0 < 4 * D * t := by positivity
  have h0 : HasDerivAt (fun s : ℝ => 4 * D * s) (4 * D) t := by simpa using (hasDerivAt_id t).const_mul (4 * D)
  have h1 := ((h0.sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne').const_mul x
  have h2 := (((errE_hasDerivAt (x * (Real.sqrt (4 * D * t))⁻¹)).comp t h1).const_mul (hopfQ γ D m)).const_add 1
  refine h2.congr_deriv ?_
  have h3 : (x * (Real.sqrt (4 * D * t))⁻¹) ^ 2 = x ^ 2 / (4 * D * t) := by rw [mul_pow, inv_pow, Real.sq_sqrt hs.le, div_eq_mul_inv]
  have h4 : Real.sqrt (4 * Real.pi * D * t) = Real.sqrt Real.pi * Real.sqrt (4 * D * t) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  have h5 : Real.pi ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt Real.pi := by
    rw [eq_div_iff (Real.sqrt_pos.2 Real.pi_pos).ne', pi_half]
  have h6 : Real.sqrt (4 * D * t) ^ 2 = 4 * D * t := Real.sq_sqrt hs.le
  have h7 := (Real.sqrt_pos.2 hs).ne'
  have h8 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  unfold heatWave
  rw [h3, h4, h5, neg_div]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (4 * D * t) := ⟨_, rfl⟩
  rw [← hr] at h6 h7 ⊢
  have h9 : 4 * D = r ^ 2 / t := by rw [h6]; field_simp
  rw [h9]
  field_simp

theorem soundWave_eq {γ D m : ℝ} (hγ : 1 < γ) (hD : 0 < D) : ∀ t > (0 : ℝ), ∀ x, deriv (fun s => soundWave γ D m s x) t +
    (γ + 1) / 4 * soundWave γ D m t x * deriv (soundWave γ D m t) x = D * deriv (deriv (soundWave γ D m t)) x := by
  intro t ht x
  have hg : γ + 1 ≠ 0 := by linarith
  have hD' := hD.ne'
  have ht' := ht.ne'
  have hphi : ∀ y, hopfPhi γ D m t y ≠ 0 := fun y => (hopfPhi_pos γ D m t y).ne'
  obtain ⟨A, hA⟩ : ∃ A, A = 8 * D / (γ + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = hopfQ γ D m := ⟨_, rfl⟩
  have hform : soundWave γ D m t = fun y => -A * (c * heatWave D 1 t y / hopfPhi γ D m t y) := by
    funext y; rw [soundWave_formula hD ht, hA, hc]
  have hdx : ∀ y, HasDerivAt (soundWave γ D m t) (-A * ((c * (-(y / (2 * D * t)) * heatWave D 1 t y) * hopfPhi γ D m t y -
      c * heatWave D 1 t y * (c * heatWave D 1 t y)) / hopfPhi γ D m t y ^ 2)) y := fun y => by
    have h2 := hopfPhi_hasDerivAt (γ := γ) (m := m) hD ht y
    rw [← hc] at h2
    rw [hform]
    exact (((kernel_dx hD ht y).const_mul c).div h2 (hphi y)).const_mul (-A)
  have hdt : HasDerivAt (fun s => soundWave γ D m s x) (-A * ((c * ((-(1 / (2 * t)) + x ^ 2 / (4 * D * t ^ 2)) * heatWave D 1 t x) *
      hopfPhi γ D m t x - c * heatWave D 1 t x * (c * (-(x / (2 * t)) * heatWave D 1 t x))) / hopfPhi γ D m t x ^ 2)) t := by
    have h2 := phi_dt (γ := γ) (m := m) hD ht x
    rw [← hc] at h2
    refine ((((kernel_dt hD ht x).const_mul c).div h2 (hphi x)).const_mul (-A)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [soundWave_formula hD hs, hA, hc]
    rfl
  have hdx' : deriv (soundWave γ D m t) = fun y => -A * ((c * (-(y / (2 * D * t)) * heatWave D 1 t y) * hopfPhi γ D m t y -
      c * heatWave D 1 t y * (c * heatWave D 1 t y)) / hopfPhi γ D m t y ^ 2) := funext fun y => (hdx y).deriv
  have hdxx := by
    have hP := hopfPhi_hasDerivAt (γ := γ) (m := m) hD ht x
    rw [← hc] at hP
    have hK := kernel_dx hD ht x
    have hy : HasDerivAt (fun y : ℝ => -(y / (2 * D * t))) (-(1 / (2 * D * t))) x := ((hasDerivAt_id x).div_const _).neg
    exact ((((((hy.mul hK).const_mul c).mul hP).sub ((hK.const_mul c).mul (hK.const_mul c))).div (hP.pow 2) (pow_ne_zero 2 (hphi x))).const_mul (-A)).deriv
  rw [hdt.deriv, hdx']
  have hdxx' : deriv (fun y => -A * ((c * (-(y / (2 * D * t)) * heatWave D 1 t y) * hopfPhi γ D m t y -
      c * heatWave D 1 t y * (c * heatWave D 1 t y)) / hopfPhi γ D m t y ^ 2)) x = _ := hdxx
  rw [hdxx', hform]
  have hp := hphi x
  have hAg : (γ + 1) / 4 = 2 * D / A := by rw [hA]; field_simp; ring
  have hA0 : A ≠ 0 := by rw [hA]; positivity
  rw [hAg]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  generalize hopfPhi γ D m t x = φ at hp ⊢
  generalize heatWave D 1 t x = k
  field_simp
  ring

theorem soundWave_scale {γ D m t x : ℝ} (hγ : 1 < γ) (hD : 0 < D) (ht : 0 < t) :
    soundWave γ D m t x = t ^ (-(1 / 2) : ℝ) * soundWave γ D m 1 (t ^ (-(1 / 2) : ℝ) * x) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hpow : t ^ (-(1 / 2) : ℝ) = (Real.sqrt t)⁻¹ := by rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (4 * D * t) = Real.sqrt (4 * D) * Real.sqrt t := Real.sqrt_mul (by positivity) t
  have h2 : Real.sqrt (4 * Real.pi * D * t) = Real.sqrt (4 * Real.pi * D) * Real.sqrt t := Real.sqrt_mul (by positivity) t
  have hphi : hopfPhi γ D m t x = hopfPhi γ D m 1 ((Real.sqrt t)⁻¹ * x) := by
    unfold hopfPhi
    rw [h1, mul_one, mul_comm (Real.sqrt t)⁻¹ x, ← div_eq_mul_inv, div_div, mul_comm (Real.sqrt t)]
  have hk : heatWave D 1 t x = (Real.sqrt t)⁻¹ * heatWave D 1 1 ((Real.sqrt t)⁻¹ * x) := by
    unfold heatWave
    have h3 : -((Real.sqrt t)⁻¹ * x) ^ 2 / (4 * D * 1) = -x ^ 2 / (4 * D * t) := by
      rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]; field_simp
    rw [h3, h2, mul_one]
    field_simp
  rw [hpow, soundWave_formula hD ht, soundWave_formula hD one_pos, hphi, hk]
  ring

end DiffusionWaves
