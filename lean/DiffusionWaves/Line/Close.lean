-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.Bound

public import GasFollowsEuler.Steps.GoodTimes

import Mathlib.Tactic.Linarith

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def closeRef (ρ θ : ℝ) : Ref where
  τ := fun _ _ => ρ⁻¹
  u := fun _ _ => 0
  θ := fun _ _ => θ

private lemma closeRef_state (ρ θ t x : ℝ) :
    (closeRef ρ θ).state t x = ⟨ρ, 0, θ⟩ := by
  simp [closeRef, Ref.state, one_div]

private lemma closeRef_gas (ρ θ : ℝ) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) :
    refGas (closeRef ρ θ) y t z = eqGas ρ 0 θ z := by
  change maxwellian (ρ⁻¹)⁻¹ ((0 : ℝ) • e1) θ z.2 = maxwellian ρ 0 θ z.2
  rw [inv_inv, zero_smul]

private lemma close_zero_mixed (a T l : ℝ) (hl : 0 < l) :
    (∫⁻ _t in Icc a T, (∫⁻ _y : ℝ, ENNReal.ofReal ((0 : ℝ) ^ l)) ^ (1 / l)) = 0 := by
  have hz : (0 : ℝ≥0∞) ^ (1 / l) = 0 :=
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hl)
  simp only [Real.zero_rpow hl.ne', ENNReal.ofReal_zero, lintegral_zero, hz]

private lemma close_deriv_const (b : ℝ) :
    deriv (fun _ : ℝ => b) = fun _ => (0 : ℝ) := by
  funext x
  exact (hasDerivAt_const x b).deriv

private lemma close_second_const (b t y : ℝ) :
    Ref.second (fun _ _ => b) t y = 0 := by
  simp only [Ref.second, close_deriv_const, abs_zero, add_zero]

private lemma closeRef_error (ρ θ t y : ℝ) :
    (closeRef ρ θ).r₀ t y = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) t + deriv (fun _ : ℝ => θ / ρ⁻¹) y = 0
  simp only [close_deriv_const, add_zero]

private lemma closeRef_exists {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ c : RefConst, c.Good ∧ ∀ a T : ℝ, 1 ≤ a → a ≤ T →
      IsRef c a T (closeRef ρ θ) (fun _ _ => 0) (fun _ _ => 0) := by
  let c : RefConst :=
    ⟨min 1 (min ρ⁻¹ θ), max 1 (max ρ⁻¹ θ), 1, 1, 2, fun _ => 0⟩
  have hc : c.Good := by
    refine ⟨lt_min zero_lt_one (lt_min (inv_pos.mpr hρ) hθ),
      min_le_left _ _, le_max_left _ _, le_rfl, zero_lt_one, ?_, fun _ => le_rfl⟩
    change (1 : ℝ) < 2
    exact one_lt_two
  have hlo : c.m ≤ min ρ⁻¹ θ := min_le_right _ _
  have hhi : max ρ⁻¹ θ ≤ c.B := le_max_right _ _
  have hC : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hB : 0 ≤ c.B := zero_le_one.trans hc.one_le_B
  have hmeas : Measurable (Function.uncurry (fun _ _ : ℝ => (0 : ℝ))) := by
    change Measurable (fun _ : ℝ × ℝ => (0 : ℝ))
    exact measurable_const
  refine ⟨c, hc, ?_⟩
  intro a T ha _
  constructor
  · intro t _ y
    change ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => ρ⁻¹) (t, y)
    exact contDiff_const.contDiffAt
  · intro t _ y
    change ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) (t, y)
    exact contDiff_const.contDiffAt
  · intro t _ y
    change ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => θ) (t, y)
    exact contDiff_const.contDiffAt
  · intro t _ y
    exact ⟨hlo.trans (min_le_left _ _), (le_max_left _ _).trans hhi⟩
  · intro t _ y
    change |(0 : ℝ)| ≤ c.B
    rw [abs_zero]
    exact hB
  · intro t _ y
    exact ⟨hlo.trans (min_le_right _ _), (le_max_right _ _).trans hhi⟩
  · intro t _ y
    simp only [Ref.a, closeRef, close_deriv_const]
  · intro t _ y
    simp only [Ref.a, closeRef, close_deriv_const, mul_zero]
  · exact hmeas
  · intro t _ y
    exact le_rfl
  · intro t _ y
    simp only [Ref.a, Ref.b, closeRef, close_deriv_const, abs_zero,
      add_zero, mul_zero, le_refl]
  · intro t ht y
    exact div_nonneg hC (zero_le_one.trans (ha.trans ht.1))
  · intro t _ l hl
    have hl' : 0 < l := lt_of_lt_of_le zero_lt_one hl
    simp only [Real.zero_rpow hl'.ne', ENNReal.ofReal_zero, lintegral_zero]
    exact bot_le
  · exact hmeas
  · intro t _ y
    rw [closeRef_error]
    simp [closeRef, close_second_const]
  · intro t _ y
    simp only [closeRef_error, abs_zero, mul_zero, le_refl]
  · intro t _ y
    exact hC
  · intro t _
    simp only [ENNReal.ofReal_zero, lintegral_zero]
    exact bot_le
  · refine ⟨fun _ => 0, measurable_const, fun _ _ _ => le_rfl, ?_⟩
    simp only [ENNReal.ofReal_zero, lintegral_zero]
    exact bot_le
  · intro l hl
    have hl' : 0 < l := lt_of_lt_of_le (zero_lt_one.trans hc.one_lt_l₀) hl
    rw [close_zero_mixed a T l hl']
    exact bot_le

private lemma close_restrict {p a T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (ha : a ≤ T) (hf : IsSolution 1 p a (Ici a) f f₀) :
    IsSolution 1 p a (Icc a T) f f₀ := by
  refine ⟨hf.meas, ?_, ?_, hf.init, ?_⟩
  · intro t ht
    exact hf.nonneg t ht.1
  · intro t ht
    exact hf.bounded t ht.1
  · exact hf.mild.mono fun z hz t ht => hz t ht.1

private lemma close_prod_shift (f : ℝ → Phase → ℝ) (a s t : ℝ) :
    totalProd (fun r => f (r - a)) s t = totalProd f (s - a) (t - a) := by
  let D := fun r : ℝ => ∫⁻ x : ℝ, entProd (fun v => f r (x, v))
  change (∫⁻ r in Icc s t, D (r - a)) = ∫⁻ r in Icc (s - a) (t - a), D r
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have hind :
      (Icc s t).indicator (fun r => D (r - a)) =
        fun r => (Icc (s - a) (t - a)).indicator D (r + -a) := by
    funext r
    simp only [Set.indicator, mem_Icc, ← sub_eq_add_neg, sub_le_sub_iff_right]
  rw [hind]
  exact lintegral_add_right_eq_self _ _

private lemma close_entropy_shift {m B H₁ κ T : ℝ} {f : ℝ → Phase → ℝ} {S : State}
    (a : ℝ) (he : EntropyHyp m B H₁ κ 0 T f (fun _ _ => S)) :
    EntropyHyp m B H₁ κ a (T + a) (fun r => f (r - a)) (fun _ _ => S) := by
  have hmem : ∀ r ∈ Icc a (T + a), r - a ∈ Icc (0 : ℝ) T := by
    intro r hr
    exact ⟨sub_nonneg.mpr hr.1, sub_le_iff_le_add.mpr hr.2⟩
  refine ⟨he.meas, ?_, ?_, ?_⟩
  · intro r hr x
    exact he.box (r - a) (hmem r hr) x
  · intro r hr
    exact he.ent (r - a) (hmem r hr)
  · intro s t hs hst ht
    rw [close_prod_shift]
    have h := he.prod (s - a) (t - a) (sub_nonneg.mpr hs)
      (sub_le_sub_right hst a) (sub_le_iff_le_add.mpr ht)
    rw [show t - a - (s - a) = t - s by linarith] at h
    exact h

private lemma close_uniform_bound (H : CitedInputs) {p ρ θ P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ W ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  obtain ⟨C, hC, _, _, hbound⟩ := theorem_2_2 H hp hρ hθ hh
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hW : 1 ≤ C * (1 + P) := by
    rw [mul_add, mul_one]
    exact hC.trans (le_add_of_nonneg_right (mul_nonneg hC₀ hP.le))
  refine ⟨C * (1 + P), hW, ?_⟩
  intro f f₀ hf hinit he t ht
  have hmax : max 1 (phaseNorm p f₀) ≤ ENNReal.ofReal (1 + P) := by
    refine max_le ?_ (hinit.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + P by linarith)
  refine ((hbound f f₀ hf he).1 t ht).trans ?_
  rw [ENNReal.ofReal_mul hC₀]
  exact mul_le_mul_of_nonneg_left hmax bot_le

private lemma close_shift_solution {p ρ θ h κ t : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hh : 0 ≤ h) (hκ : 0 ≤ κ) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (he : relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h)
    (ht : 0 ≤ t) (a : ℝ) :
    IsSolution 1 p a (Icc a (t + a)) (fun r => f (r - a)) f₀ ∧
    EntropyHyp (min ρ θ) (max (max ρ θ) 1) (max h 1) κ a (t + a)
      (fun r => f (r - a)) (fun _ _ => ⟨ρ, 0, θ⟩) := by
  have hshift : IsSolution 1 p a (Ici a) (fun r => f (r - a)) f₀ := by
    simpa only [zero_add] using solution_time_shift hf a
  have hent := entropyHyp_of_datum hp hρ hθ hh hκ (close_restrict ht hf) ht he
  exact ⟨close_restrict (by linarith) hshift, close_entropy_shift a hent⟩

/-- **Lemma 4.2:** little entropy production in a long time interval means that the gas is close to `M` at its end. The numbers `L` and
`δ` depend only on `ε`, `p`, `M` and on bounds for the norm and the entropy of the datum. -/
theorem close_of_little_production (H : CitedInputs) {p ρ θ P h ε : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P)
    (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ L ≥ (1 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ →
      phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        ∀ t ≥ L, totalProd f (t - L) t ≤ ENNReal.ofReal δ →
          phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ε := by
  obtain ⟨c, hc, href⟩ := closeRef_exists hρ hθ
  have hm : 0 < min ρ θ := lt_min hρ hθ
  have hB : 1 ≤ max (max ρ θ) 1 := le_max_right _ _
  have hH : 1 ≤ max h 1 := le_max_right _ _
  obtain ⟨W, hW, hbound⟩ := close_uniform_bound H hp hρ hθ hP hh
  obtain ⟨κ, hκ, _, _, T₁, hT₁, _, _, hnorm⟩ := norm_bound H hp hm hB hH
  obtain ⟨L, hL, d, hd, a, ha, hgood⟩ :=
    good_times H hc hp hm hB hH hκ.1 hκ.2 hT₁ hW hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hd zero_lt_one)
  have hδd : δ ≤ d := hδ'.le.trans (min_le_left _ _)
  have hδ₁ : δ < 1 := lt_of_lt_of_le hδ' (min_le_right _ _)
  refine ⟨L, hL, δ, ⟨hδ, hδ₁⟩, ?_⟩
  intro f f₀ hf hinit he t ht hprod
  have ht₀ : 0 ≤ t := zero_le_one.trans (hL.trans ht)
  have haT : a ≤ t + a := by linarith
  let g := fun r : ℝ => f (r - a)
  obtain ⟨hsol, hent⟩ := close_shift_solution hp hρ hθ hh hκ.1.le hf he ht₀ a
  have hw : ∀ r ∈ Icc a (t + a), phaseNorm p (g r) ≤ ENNReal.ofReal W := by
    intro r hr
    exact hbound f f₀ hf hinit he (r - a) (sub_nonneg.mpr hr.1)
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp haT hsol
  have hloss : LossBound T₁ (Real.log 8) a (t + a) g :=
    (hnorm a (t + a) g f₀ (fun _ _ => ⟨ρ, 0, θ⟩) haT hsol hent).1
  have hent' : EntropyHyp (min ρ θ) (max (max ρ θ) 1) (max h 1) κ a (t + a) g
      (fun r x => (closeRef ρ θ).state r (y r x)) := by
    simpa only [g, closeRef_state] using hent
  have hdiss : totalProd g (t + a - L) (t + a) ≤ ENNReal.ofReal d := by
    change totalProd (fun r => f (r - a)) (t + a - L) (t + a) ≤ ENNReal.ofReal d
    rw [close_prod_shift, add_sub_cancel_right,
      show t + a - L - a = t - L by linarith]
    exact hprod.trans (ENNReal.ofReal_le_ofReal hδd)
  have hend := hgood a (t + a) 0 (closeRef ρ θ) (fun _ _ => 0) (fun _ _ => 0)
    g f₀ y le_rfl haT (href a (t + a) ha haT) hsol hw hy hent' hloss
    (t + a) (by linarith) le_rfl hdiss
  simpa only [g, add_sub_cancel_right, closeRef_gas] using hend

end DiffusionWaves
