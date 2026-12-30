-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.BackAuxBox

import Mathlib.Tactic

@[expose] public section

/-! # The square of the difference along the paths above the wall -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

variable {p α ρ θ a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- The number in the linear bound for the collisions. -/
def QBd (p ρ θ K : ℝ) : Prop := ∀ b > (0 : ℝ), ∀ c, b ≤ c → b * b ≤ c → ∀ f : Vec3 → ℝ, Measurable f → (∀ w, 0 ≤ f w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - maxwellian ρ 0 θ w| ≤ b) →
        ∀ v : Vec3, ang v ^ p * |f v - maxwellian ρ 0 θ v| ≤ b → |Q f v| ≤ c * K

theorem Q_phase_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry fun r (z : Phase) => Q (fun w => f r (z.1, w)) z.2) :=
  WallUniq.uniq_measurable_Q hf

theorem Q_ae {K b c : ℝ} (hK : QBd p ρ θ K) (hb : 0 < b) (hbc : b ≤ c) (hbc2 : b * b ≤ c) (hf : Measurable (Function.uncurry f)) {r : ℝ}
    (h0 : ∀ z, 0 ≤ f r z) (h : ∀ᵐ z : Phase ∂volume, 0 < z.1 → ang z.2 ^ p * |f r z - maxwellian ρ 0 θ z.2| ≤ b) :
    ∀ᵐ z : Phase ∂volume, 0 < z.1 → |Q (fun w => f r (z.1, w)) z.2| ≤ c * K := by
  have hm : MeasurableSet {z : Phase | 0 < z.1 → |Q (fun w => f r (z.1, w)) z.2| ≤ c * K} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      (measurableSet_le ((Q_phase_meas hf).comp (measurable_const.prodMk measurable_id)).abs measurable_const)
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  by_cases hx0 : 0 < x
  · have hx' : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * |f r (x, v) - maxwellian ρ 0 θ v| ≤ b := by
      filter_upwards [hx] with v hv using hv hx0
    filter_upwards [hx'] with v hv _
    exact hK b hb c hbc hbc2 (fun w => f r (x, w)) (slice_meas hf r x) (fun w => h0 _) hx' v hv
  · exact Eventually.of_forall fun v h => absurd h hx0

theorem dn_sq (s : ℝ) (z : Phase) : dn ρ θ B f s z ^ 2 = B⁻¹ ^ 2 * (f s z - maxwellian ρ 0 θ z.2) ^ 2 := by
  unfold dn; rw [mul_pow, sq_abs]

/-- The derivative of the square along the paths. -/
noncomputable def sqSource (ρ θ B : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  2 * (B⁻¹ ^ 2 * (f r z - maxwellian ρ 0 θ z.2)) * Q (fun w => f r (z.1, w)) z.2

theorem sqSource_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (sqSource ρ θ B f)) :=
  (((hf.sub ((maxw_meas ρ θ).comp measurable_snd.snd)).const_mul _).const_mul _).mul (Q_phase_meas hf)

/-- The collisions are bounded along almost every path. -/
theorem Q_paths {K : ℝ} (hK : QBd p ρ θ K) (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (h : IsWallSolution p α ρ θ (Ici 0) f f₀) (ht : 0 ≤ t) :
    ∃ Λ : ℝ, ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc 0 t), 0 < z.1 + r * z.2 0 → |Q (fun w => f r (z.1 + r * z.2 0, w)) z.2| ≤ Λ := by
  obtain ⟨W, hW⟩ := h.bounded t ht
  obtain ⟨C, hC, hM⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  let W' := max W 0
  have hW' : 0 ≤ W' := le_max_right _ _
  let b := W' + C
  have hb : 0 < b := by unfold b; linarith
  refine ⟨max b (b * b) * K, ?_⟩
  have h1 : ∀ r ∈ Icc 0 t, ∀ᵐ z : Phase ∂volume, 0 < z.1 → |Q (fun w => f r (z.1, w)) z.2| ≤ max b (b * b) * K := fun r hr => by
    refine Q_ae hK hb (le_max_left _ _) (le_max_right _ _) h.meas (h.nonneg r hr.1) ?_
    filter_upwards [norm_ae hW' ((hW r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))] with z hz h0
    have h2 := hz h0
    have h3 := hM z.2
    have hw := Real.rpow_nonneg (ang_pos z.2).le p
    calc ang z.2 ^ p * |f r z - maxwellian ρ 0 θ z.2| ≤ ang z.2 ^ p * (|f r z| + |maxwellian ρ 0 θ z.2|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hw
      _ = ang z.2 ^ p * |f r z| + ang z.2 ^ p * maxwellian ρ 0 θ z.2 := by rw [abs_of_pos (maxwellian_pos hρ hθ 0 z.2), mul_add]
      _ ≤ b := add_le_add h2 h3
  have h2 := PacketAux.ae_time_paths (a := 0) (b := t) (t₀ := 0) (P := fun r z => 0 < z.1 → |Q (fun w => f r (z.1, w)) z.2| ≤ max b (b * b) * K) (by
    have hx : Measurable fun k : ℝ × Phase => k.2.1 + (k.1 - 0) * k.2.2 0 := by fun_prop
    have hq : Measurable fun k : ℝ × Phase => Q (fun w => f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, w)) k.2.2 :=
      (Q_phase_meas h.meas).comp (f := fun k : ℝ × Phase => (k.1, ((k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) : Phase)))
        (measurable_fst.prodMk (hx.prodMk measurable_snd.snd))
    change MeasurableSet {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → |Q (fun w => f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, w)) k.2.2| ≤ max b (b * b) * K}
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const hx).compl.union (measurableSet_le hq.abs measurable_const)) h1
  filter_upwards [h2] with z hz
  filter_upwards [hz] with r hr
  simpa only [PacketAux.transport, sub_zero] using hr

/-- The solution along a path is the integral of the collisions. -/
theorem path_eq (h : IsWallSolution p α ρ θ (Ici 0) f f₀) : ∀ᵐ z : Phase ∂volume, ∀ s ≥ 0, ∀ s' ≥ s, (∀ r ∈ Ioo s s', 0 < z.1 + r * z.2 0) →
    0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + s' * z.2 0 → IntervalIntegrable (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) volume s s' ∧
      ∀ u ∈ Icc s s', f u (z.1 + u * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) + ∫ r in s..u, Q (fun w => f r (z.1 + r * z.2 0, w)) z.2 := by
  filter_upwards [h.mild] with z hz s hs s' hs' hpos h0 h1
  refine ⟨(hz s hs s' (hs.trans hs') hs' hpos h0 h1).1, fun u hu => ?_⟩
  have hu0 : 0 ≤ z.1 + u * z.2 0 := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; exact h0
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · rw [h']; exact h1
    · exact (hpos u ⟨h, h'⟩).le
  exact (hz s hs u (hs.trans hu.1) hu.1 (fun r hr => hpos r ⟨hr.1, hr.2.trans_le hu.2⟩) h0 hu0).2

theorem sq_wallMild {K : ℝ} (hK : QBd p ρ θ K) (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (h : IsWallSolution p α ρ θ (Ici 0) f f₀) (ht : 0 ≤ t) :
    WallMild t (fun r z => dn ρ θ B f r z ^ 2) (sqSource ρ θ B f) := by
  obtain ⟨Λ, hΛ⟩ := Q_paths hK hp hρ hθ h ht
  filter_upwards [path_eq h, hΛ] with z hz hq s hs s' hs' hst hpos h0 h1
  obtain ⟨hi, he⟩ := hz s hs.1 s' hst hpos h0 h1
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ s' := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ r ∂volume.restrict (Ioc s s'), |Q (fun w => f r (z.1 + r * z.2 0, w)) z.2| ≤ Λ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs.1 hs'.2) hq, ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with r hr hrn hrI
    exact hr (hpos r ⟨hrI.1, lt_of_le_of_ne hrI.2 hrn⟩)
  have h2 := path_chain (K := fun q : ℝ × ℝ => B⁻¹ ^ 2 * (q.2 - maxwellian ρ 0 θ z.2) ^ 2) (Y := fun r => f r (z.1 + r * z.2 0, z.2))
    (β := fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) hst (fun s _ y => by fun_prop) hi hb he
  have h3 : ∀ r y β : ℝ, fderiv ℝ (fun q : ℝ × ℝ => B⁻¹ ^ 2 * (q.2 - maxwellian ρ 0 θ z.2) ^ 2) (r, y) (1, β) = 2 * (B⁻¹ ^ 2 * (y - maxwellian ρ 0 θ z.2)) * β := by
    intro r y β
    have h4 : HasFDerivAt (fun q : ℝ × ℝ => B⁻¹ ^ 2 * (q.2 - maxwellian ρ 0 θ z.2) ^ 2)
        ((2 * (B⁻¹ ^ 2 * (y - maxwellian ρ 0 θ z.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, y) := by
      have h5 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := ((r, y) : ℝ × ℝ))).sub_const (maxwellian ρ 0 θ z.2)).pow 2).const_mul (B⁻¹ ^ 2)
      refine h5.congr_fderiv ?_
      ext <;> simp <;> ring
    rw [h4.fderiv]
    simp
  simp only [h3] at h2
  simp only [dn_sq]
  exact h2

end DiffusionWaves.WallBack
