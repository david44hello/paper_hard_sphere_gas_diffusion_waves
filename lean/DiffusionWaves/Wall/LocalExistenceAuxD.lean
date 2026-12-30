-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# The upper and the lower function have the same collision frequency
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

lemma wl_vel_mono {p a a' : ℝ} (h : a ≤ a') {g : Vec3 → ℝ} (hg : WLVel p a g) : WLVel p a' g :=
  ⟨hg.1, fun v => ⟨(hg.2 v).1, (hg.2 v).2.trans h⟩⟩

/-- The difference of two solutions of the damped equation. -/
lemma wl_mild_sub {τ b C : ℝ} {l u Sl Su : WLField} (hl : WLMild τ l (wlForce b C Sl l)) (hu : WLMild τ u (wlForce b C Su u)) :
    WLMild τ (fun t z => u t z - l t z) (fun r z => (Su r z - Sl r z) - wlRate b C z.2 * (u r z - l r z)) := by
  filter_upwards [hl, hu] with z h1 h2 s hs t ht hst hx hxs hxt
  obtain ⟨i1, e1⟩ := h1 s hs t ht hst hx hxs hxt
  obtain ⟨i2, e2⟩ := h2 s hs t ht hst hx hxs hxt
  have he : (fun r => (Su r (z.1 + r * z.2 0, z.2) - Sl r (z.1 + r * z.2 0, z.2)) -
      wlRate b C z.2 * (u r (z.1 + r * z.2 0, z.2) - l r (z.1 + r * z.2 0, z.2))) =
      fun r => wlForce b C Su u r (z.1 + r * z.2 0, z.2) - wlForce b C Sl l r (z.1 + r * z.2 0, z.2) := by
    funext r
    unfold wlForce
    ring
  refine ⟨?_, ?_⟩
  · show IntervalIntegrable (fun r => (Su r (z.1 + r * z.2 0, z.2) - Sl r (z.1 + r * z.2 0, z.2)) -
      wlRate b C z.2 * (u r (z.1 + r * z.2 0, z.2) - l r (z.1 + r * z.2 0, z.2))) volume s t
    rw [he]
    exact i2.sub i1
  · show u t (z.1 + t * z.2 0, z.2) - l t (z.1 + t * z.2 0, z.2) = (u s (z.1 + s * z.2 0, z.2) - l s (z.1 + s * z.2 0, z.2)) +
      ∫ r in s..t, ((Su r (z.1 + r * z.2 0, z.2) - Sl r (z.1 + r * z.2 0, z.2)) -
        wlRate b C z.2 * (u r (z.1 + r * z.2 0, z.2) - l r (z.1 + r * z.2 0, z.2)))
    rw [he, intervalIntegral.integral_sub i2 i1, e1, e2]
    ring

/-- The weighted difference estimate for an ordered lower and upper pair. -/
lemma wl_compare {p b C α ρ θ τ : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) (hτ : 0 < τ) (hb : 1 ≤ b) (hC : 1 ≤ C)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b)) (e : WLEst p C)
    {l u Sl Su : WLField} (hl : WLBox p b C τ l) (hu : WLBox p b C τ u)
    (hlu : l ≤ u) (hi : l 0 =ᵐ[volume.restrict aboveMirror] u 0)
    (hSl : WLSrcBox p b C τ Sl) (hSu : WLSrcBox p b C τ Su) (hS : Sl ≤ Su)
    (hml : WLMild τ l (wlForce b C Sl l)) (hmu : WLMild τ u (wlForce b C Su u))
    (hwl : WLWall α ρ θ τ l) (hwu : WLWall α ρ θ τ u)
    (hF : ∀ t z, wlForce b C Sl l t z = wlQ l t z - (wlNu u t z - wlNu l t z) * l t z)
    (hG : ∀ t z, wlForce b C Su u t z ≤ wlQ u t z + (wlNu u t z - wlNu l t z) * u t z) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ r : ℝ ∂volume, r ∈ Icc (0 : ℝ) τ →
      0 ≤ z.1 + r * z.2 0 →
      wlNu u r (z.1 + r * z.2 0, z.2) = wlNu l r (z.1 + r * z.2 0, z.2) := by
  have hc := wl_coord_meas
  obtain ⟨hκ, -⟩ := wl_kap hρ hθ
  obtain ⟨K, hK, hgain⟩ := wl_slice_gain (κ := wlKap ρ θ) hp hb hC hκ
  have hls : ∀ t x, WLVel p (2 * b) (fun v => l t (x, v)) := fun t x => wl_vel_mono (ha t).2 (wl_slice hl t x)
  have hus : ∀ t x, WLVel p (2 * b) (fun v => u t (x, v)) := fun t x => wl_vel_mono (ha t).2 (wl_slice hu t x)
  have hds : ∀ t x, WLVel p (2 * b) (fun v => u t (x, v) - l t (x, v)) := fun t x => wl_vel_sub (hls t x) (hus t x) fun v => hlu t (x, v)
  have h2b : 2 * b ∈ Icc (0 : ℝ) (2 * b) := ⟨by linarith, le_rfl⟩
  have hdm : Measurable (Function.uncurry fun t z => u t z - l t z) := hu.meas.sub hl.meas
  have hsm : Measurable (Function.uncurry fun t z => Su t z - Sl t z) := hSu.meas.sub hSl.meas
  have hs0 : ∀ t z, 0 ≤ Su t z - Sl t z := fun t z => sub_nonneg.mpr (hS t z)
  have hinit : ∀ᵐ z : Phase ∂volume, 0 < z.1 → u 0 z - l 0 z = 0 := by
    filter_upwards [(ae_restrict_iff' above_meas).mp hi] with z hz h0
    rw [hz h0, sub_self]
  have hraw : ∀ t z, Su t z - Sl t z ≤ wlRaw b C (fun v => u t (z.1, v)) (fun v => l t (z.1, v)) z.2 -
      wlRaw b C (fun v => l t (z.1, v)) (fun v => u t (z.1, v)) z.2 := by
    intro t z
    have h1 := hF t z
    have h2 := hG t z
    unfold wlForce at h1 h2
    have h3 : wlRaw b C (fun v => u t (z.1, v)) (fun v => l t (z.1, v)) z.2 = wlQ u t z + (wlRate b C z.2 + wlNu u t z - wlNu l t z) * u t z := rfl
    have h4 : wlRaw b C (fun v => l t (z.1, v)) (fun v => u t (z.1, v)) z.2 = wlQ l t z + (wlRate b C z.2 + wlNu l t z - wlNu u t z) * l t z := rfl
    rw [h3, h4]
    linarith
  have hzero := wl_gap_zero (d := fun t z => u t z - l t z) (s := fun t z => Su t z - Sl t z) hp hb hC hκ hK hτ hdm hsm hds hs0 (fun v => by
      refine ⟨(wlRate b C v * (2 * b) + wlK b C) / ang v ^ p, fun t x => ?_⟩
      have h1 := (hSu.bound t (x, v)).2
      have h2 := (hSl.bound t (x, v)).1
      have h3 : wlCap p b C τ t (x, v) ≤ (wlRate b C v * (2 * b) + wlK b C) / ang v ^ p :=
        div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (ha t).2 (wl_rate_nonneg hb hC v)) le_rfl) (wl_pow_pos p v).le
      linarith)
    (fun t x => hgain (2 * b) h2b _ _ (hls t x) (hus t x) (fun v => hlu t (x, v)) (fun v => Su t (x, v) - Sl t (x, v))
      (hsm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id) : Measurable fun v : Vec3 => (t, ((x, v) : Phase))))
      fun v => ⟨hs0 t (x, v), hraw t (x, v)⟩) hinit (wl_mild_sub hml hmu) (by
      filter_upwards [hwl, hwu] with r h1 h2 hr hr0
      refine wl_wall_flux hp hρ hθ hα (hds r 0) ?_
      have hJ : hitFlux (fun v => u r (0, v) - l r (0, v)) = hitFlux (fun v => u r (0, v)) - hitFlux (fun v => l r (0, v)) := by
        have hint : ∀ {g : Vec3 → ℝ}, WLVel p (2 * b) g → Integrable (fun v : Vec3 => |v 0| * g v) volume := fun hg =>
          wl_int_low hp hg hc.abs (A := 1) fun v => by
            refine ⟨abs_nonneg _, ?_⟩
            rw [one_mul]
            exact ((wl_first_le v).trans (norm_le_ang v)).trans (le_self_pow₀ (one_le_ang v) (by norm_num))
        unfold hitFlux
        rw [← integral_sub (hint (hus r 0)).restrict (hint (hls r 0)).restrict]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        show |v 0| * (u r (0, v) - l r (0, v)) = |v 0| * u r (0, v) - |v 0| * l r (0, v)
        ring
      filter_upwards [h1 hr hr0, h2 hr hr0] with v h3 h4 hv
      rw [hJ, h3 hv, h4 hv]
      unfold wlWallM
      ring)
  -- the frequencies agree at almost every point
  have hfreq : ∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ z : Phase ∂volume, 0 < z.1 → wlNu u t z = wlNu l t z := by
    intro t ht
    have h1 := hzero t ht
    rw [Measure.volume_eq_prod] at h1
    have h2 : ∀ᵐ x : ℝ ∂volume, 0 < x → ∀ v : Vec3, wlNu u t (x, v) = wlNu l t (x, v) := by
      filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx h0 v
      refine integral_congr_ae ?_
      filter_upwards [hx] with w hw
      have h3 := sub_eq_zero.mp (hw h0)
      show ‖v - w‖ * u t (x, w) = ‖v - w‖ * l t (x, w)
      rw [h3]
    have h4 : ∀ᵐ z : Phase ∂volume, 0 < z.1 → ∀ v : Vec3, wlNu u t (z.1, v) = wlNu l t (z.1, v) :=
      Measure.quasiMeasurePreserving_fst.ae h2
    filter_upwards [h4] with z hz h0
    exact hz h0 z.2
  have hset : MeasurableSet {q : ℝ × Phase | q.1 ∈ Icc (0 : ℝ) τ → 0 ≤ q.2.1 + q.1 * q.2.2 0 →
      wlNu u q.1 (q.2.1 + q.1 * q.2.2 0, q.2.2) = wlNu l q.1 (q.2.1 + q.1 * q.2.2 0, q.2.2)} := by
    have hp1 : Measurable fun q : ℝ × Phase => ((q.1, (q.2.1 + q.1 * q.2.2 0, q.2.2)) : ℝ × Phase) := by fun_prop
    have m1 : Measurable fun q : ℝ × Phase => wlNu u q.1 (q.2.1 + q.1 * q.2.2 0, q.2.2) := (e.measNu u hu.meas).comp hp1
    have m2 : Measurable fun q : ℝ × Phase => wlNu l q.1 (q.2.1 + q.1 * q.2.2 0, q.2.2) := (e.measNu l hl.meas).comp hp1
    have m3 : Measurable fun q : ℝ × Phase => q.2.1 + q.1 * q.2.2 0 := by fun_prop
    exact (measurableSet_Icc.preimage measurable_fst).imp ((measurableSet_le measurable_const m3).imp (measurableSet_eq_fun m1 m2))
  refine (Measure.ae_ae_comm hset).mp (Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Icc (0 : ℝ) τ
  · filter_upwards [wl_shift_ae r (hfreq r hr), wl_shift_ae r wl_first_ne] with z h1 h2 _ h3
    exact h1 (lt_of_le_of_ne h3 (Ne.symm h2))
  · exact Eventually.of_forall fun z h => absurd h hr

end DiffusionWaves
