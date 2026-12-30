-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.BackAuxPath

public import DiffusionWaves.Wall.UniqueAuxC

public import DiffusionWaves.Wall.EntropyAuxA

import Mathlib.Tactic

@[expose] public section

/-! # The paths that meet the wall -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

variable {p α ρ θ a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- The estimate for bounded velocities along the parts of the paths above the wall. -/
def LowFree (ρ θ a₀ t B L R ε : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s₁ s₂, a₀ ≤ s₁ → s₂ ≤ t → Above z s₁ s₂ →
    (s₁ + 2 * L ≤ s₂ → |dy ρ θ f z s₂| ≤ 2 * ε * B) ∧ (s₁ ≤ s₂ → |dy ρ θ f z s₂| ≤ |dy ρ θ f z s₁| + ε * B)

/-- A weighted bound from a small bound for bounded velocities and the bound for the norm. -/
theorem mom (hp : 6 < p) {R η b x : ℝ} (hη : 0 < η) (hR0 : 0 < R) (hR : 1 ≤ η * R) (hb : 0 ≤ b) (w : Vec3) (hx0 : 0 ≤ x)
    (h1 : ang w ^ p * x ≤ b) (h2 : ‖w‖ ≤ R → x ≤ η / (1 + R) ^ 5 * b) : ang w * x ≤ η * b * ang w ^ (-4 : ℝ) := by
  have hav := ang_pos w
  have hav1 := one_le_ang w
  have h6 : ang w ^ (6 : ℕ) * x ≤ b := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hx0) h1
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hav1 (by norm_num; linarith)
  have h7 : ang w ^ (4 : ℝ) * |ang w * x| ≤ η * b := by
    rw [abs_of_nonneg (by positivity)]
    have h8 : ang w ^ (4 : ℝ) = ang w ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rw [h8]
    by_cases hw : ‖w‖ ≤ R
    · have h9 : ang w ≤ 1 + R := (GoodTimesAux.core_ang_le _).trans (by linarith)
      calc _ = ang w ^ 5 * x := by ring
        _ ≤ (1 + R) ^ 5 * (η / (1 + R) ^ 5 * b) := mul_le_mul (pow_le_pow_left₀ hav.le h9 5) (h2 hw) hx0 (by positivity)
        _ = η * b := by field_simp
    · push Not at hw
      have h9 : R ≤ ang w := hw.le.trans (norm_le_ang _)
      have h10 : b ≤ η * b * ang w := by
        calc b = 1 * b := (one_mul b).symm
          _ ≤ (η * ang w) * b := mul_le_mul_of_nonneg_right (hR.trans (mul_le_mul_of_nonneg_left h9 hη.le)) hb
          _ = _ := by ring
      have h11 : (ang w ^ 4 * (ang w * x)) * ang w ≤ η * b * ang w := by
        calc _ = ang w ^ 6 * x := by ring
          _ ≤ _ := h6.trans h10
      exact le_of_mul_le_mul_right h11 hav
  exact (le_abs_self _).trans (GoodTimesAux.core_weight_unwrap h7)

/-- The velocities that hit the wall. -/
theorem wall_in (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {L R ε : ℝ} (hL : 0 < L) (h : Near p α ρ θ a₀ t B f f₀) (hlow : LowFree ρ θ a₀ t B L R ε f) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Icc (a₀ + 2 * L) t → ∀ᵐ v : Vec3 ∂volume, v 0 < 0 →
      (‖v‖ ≤ R → |f s (0, v) - maxwellian ρ 0 θ v| ≤ 2 * ε * B) ∧ ang v ^ p * |f s (0, v) - maxwellian ρ 0 θ v| ≤ B := by
  have h1 := Measure.ae_ae_of_ae_prod (ae_time_of_path (hlow.and (bound_at hp hρ hθ h)))
  filter_upwards [h1] with s hs hsI
  filter_upwards [hs] with v hv hv0
  have hab : Above ((-(s * v 0), v) : Phase) a₀ s := by
    have hs0 : a₀ ≤ s := by linarith [hsI.1]
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have := mul_pos_of_neg_of_neg (sub_neg.2 hr.2) hv0
      dsimp only; linarith
    · have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hs0) hv0.le
      dsimp only; linarith
    · dsimp only; linarith
  have he : dy ρ θ f ((-(s * v 0), v) : Phase) s = f s (0, v) - maxwellian ρ 0 θ v := by
    unfold dy; dsimp only; rw [neg_add_cancel]
  rw [← he]
  exact ⟨fun hvR => (hv.1 hvR a₀ s le_rfl hsI.2 hab).1 hsI.1, hv.2 a₀ s le_rfl (by linarith [hsI.1]) hsI.2 hab⟩

/-- After the contact the difference is at most the maximum of the one before it and a small multiple of `M`. -/
theorem wall_rel (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) {L R ε η : ℝ} (hL : 0 < L) (hη : 0 < η) (hR0 : 0 < R) (hR : 1 ≤ η * R)
    (hε : 2 * ε ≤ η / (1 + R) ^ 5) (h : Near p α ρ θ a₀ t B f f₀) (hlow : LowFree ρ θ a₀ t B L R ε f) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Icc (a₀ + 2 * L) t → ∀ᵐ v : Vec3 ∂volume, 0 < v 0 →
      |f s (0, v) - maxwellian ρ 0 θ v| ≤ max |f s (0, mirrorV v) - maxwellian ρ 0 θ v| (maxwellian ρ 0 θ v * (I4 / wallFlux ρ θ) * (η * B)) := by
  have hB := h.B0
  have hJ := WallEnt.wall_flux_pos hρ hθ
  have hI4 : Integrable (fun w : Vec3 => ang w ^ (-4 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  filter_upwards [wall_in hp hρ hθ hL h hlow, h.sol.wall] with s hs hw hsI
  have hs0 : 0 < s := by linarith [h.a0, hsI.1]
  have hfl : |hitFlux (fun w => f s (0, w)) - hitFlux (maxwellian ρ 0 θ)| ≤ η * B * I4 := by
    have h1 : (∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * |f s (0, v) - maxwellian ρ 0 θ v|)) ≤ ENNReal.ofReal (η * B * I4) := by
      calc _ ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (η * B * ang v ^ (-4 : ℝ)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae (hs hsI), ae_restrict_mem hitting_meas] with v hv hv0
            obtain ⟨h2, h3⟩ := hv hv0
            refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le v 0).trans (norm_le_ang v)) (abs_nonneg _)).trans ?_)
            exact mom hp hη hR0 hR hB.le v (abs_nonneg _) h3 fun hvR => (h2 hvR).trans (mul_le_mul_of_nonneg_right hε hB.le)
        _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (η * B * ang v ^ (-4 : ℝ)) := setLIntegral_le_lintegral _ _
        _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hI4.const_mul _) (Eventually.of_forall fun v =>
            mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul]
          rfl
    have h2 := WallUniq.hitFlux_sub_le (slice_meas h.sol.meas s 0) (maxw_meas ρ θ) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) I4_nn)).1 (h2.trans h1)
  have hM : hitFlux (maxwellian ρ 0 θ) = wallFlux ρ θ := WallEnt.incoming_flux ρ θ
  rw [hM] at hfl
  filter_upwards [hw hs0.le hs0] with v hv hv0
  rw [hv hv0]
  have hMv := maxwellian_pos hρ hθ 0 v
  have e : (1 - α) * f s (0, mirrorV v) + α * (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux (fun w => f s (0, w)) - maxwellian ρ 0 θ v =
      (1 - α) * (f s (0, mirrorV v) - maxwellian ρ 0 θ v) +
        α * (maxwellian ρ 0 θ v / wallFlux ρ θ * (hitFlux (fun w => f s (0, w)) - wallFlux ρ θ)) := by
    field_simp; ring
  rw [e]
  have h3 : |maxwellian ρ 0 θ v / wallFlux ρ θ * (hitFlux (fun w => f s (0, w)) - wallFlux ρ θ)| ≤ maxwellian ρ 0 θ v * (I4 / wallFlux ρ θ) * (η * B) := by
    rw [abs_mul, abs_of_pos (div_pos hMv hJ)]
    refine (mul_le_mul_of_nonneg_left hfl (div_pos hMv hJ).le).trans (le_of_eq ?_)
    field_simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1 - α), abs_mul α, abs_of_nonneg (show 0 ≤ 1 - α by linarith [hα.2]), abs_of_nonneg hα.1]
  have h4 := mul_le_mul_of_nonneg_left (le_max_left |f s (0, mirrorV v) - maxwellian ρ 0 θ v| (maxwellian ρ 0 θ v * (I4 / wallFlux ρ θ) * (η * B)))
    (show 0 ≤ 1 - α by linarith [hα.2])
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (le_max_right |f s (0, mirrorV v) - maxwellian ρ 0 θ v| _)) hα.1
  linarith

/-- The reflected path. -/
noncomputable def refl (z : Phase) : Phase := (-z.1, mirrorV z.2)

/-- The relation at the wall for almost every path. -/
theorem hit_paths (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) {L R ε η : ℝ} (hL : 0 < L) (hη : 0 < η) (hR0 : 0 < R) (hR : 1 ≤ η * R)
    (hε : 2 * ε ≤ η / (1 + R) ^ 5) (h : Near p α ρ θ a₀ t B f f₀) (hlow : LowFree ρ θ a₀ t B L R ε f) :
    ∀ᵐ z : Phase ∂volume, 0 < z.2 0 → ∀ s, z.1 + s * z.2 0 = 0 → s ∈ Icc (a₀ + 2 * L) t →
      |dy ρ θ f z s| ≤ max |dy ρ θ f (refl z) s| (maxwellian ρ 0 θ z.2 * (I4 / wallFlux ρ θ) * (η * B)) := by
  have h1 : ∀ᵐ k : ℝ × Vec3 ∂volume, k.1 ∈ Icc (a₀ + 2 * L) t → 0 < k.2 0 →
      |f k.1 (0, k.2) - maxwellian ρ 0 θ k.2| ≤ max |f k.1 (0, mirrorV k.2) - maxwellian ρ 0 θ k.2| (maxwellian ρ 0 θ k.2 * (I4 / wallFlux ρ θ) * (η * B)) := by
    have hMm : Measurable fun k : ℝ × Vec3 => maxwellian ρ 0 θ k.2 := (maxw_meas ρ θ).comp measurable_snd
    have hm : MeasurableSet {k : ℝ × Vec3 | k.1 ∈ Icc (a₀ + 2 * L) t → 0 < k.2 0 →
        |f k.1 (0, k.2) - maxwellian ρ 0 θ k.2| ≤ max |f k.1 (0, mirrorV k.2) - maxwellian ρ 0 θ k.2| (maxwellian ρ 0 θ k.2 * (I4 / wallFlux ρ θ) * (η * B))} := by
      simp only [imp_iff_not_or]
      refine (measurableSet_Icc.preimage measurable_fst).compl.union ((measurableSet_lt measurable_const
        (show Measurable fun k : ℝ × Vec3 => k.2 0 by fun_prop)).compl.union (measurableSet_le ?_ (Measurable.max ?_ ((hMm.mul_const _).mul_const _))))
      · exact ((at_meas h.sol.meas measurable_fst measurable_const measurable_snd).sub hMm).abs
      · exact ((at_meas h.sol.meas measurable_fst measurable_const (reflect_mp.measurable.comp measurable_snd)).sub hMm).abs
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    filter_upwards [wall_rel hp hρ hθ hα hL hη hR0 hR hε h hlow] with s hs
    by_cases hsI : s ∈ Icc (a₀ + 2 * L) t
    · filter_upwards [hs hsI] with v hv _ using hv
    · exact Eventually.of_forall fun v h' => absurd h' hsI
  filter_upwards [ae_path_of_time (A := fun s v => s ∈ Icc (a₀ + 2 * L) t → 0 < v 0 →
      |f s (0, v) - maxwellian ρ 0 θ v| ≤ max |f s (0, mirrorV v) - maxwellian ρ 0 θ v| (maxwellian ρ 0 θ v * (I4 / wallFlux ρ θ) * (η * B))) h1] with z hz hz0 s hs hsI
  have he : -z.1 / z.2 0 = s := by rw [div_eq_iff hz0.ne']; linarith
  rw [he] at hz
  have h2 := hz hsI hz0
  have e1 : dy ρ θ f z s = f s (0, z.2) - maxwellian ρ 0 θ z.2 := by unfold dy; rw [hs]
  have e2 : dy ρ θ f (refl z) s = f s (0, mirrorV z.2) - maxwellian ρ 0 θ z.2 := by
    unfold dy refl; dsimp only
    rw [reflect_first, WallEnt.flip_gas, show -z.1 + s * -z.2 0 = 0 by linarith]
  rw [e1, e2]
  exact h2

/-- Either the path is above the wall in the last time interval, or it met the wall there. -/
theorem above_or_hit {z : Phase} {s l : ℝ} (hl : 0 ≤ l) (hs : 0 < z.1 + s * z.2 0) :
    Above z (s - l) s ∨ (0 < z.2 0 ∧ ∃ s' ∈ Ioo (s - l) s, z.1 + s' * z.2 0 = 0 ∧ (∀ u ≤ s', Above (refl z) u s') ∧ Above z s' s) := by
  rcases le_or_gt (z.2 0) 0 with h0 | h0
  · left
    have h1 : ∀ r ≤ s, 0 < z.1 + r * z.2 0 := fun r hr => by
      have := mul_le_mul_of_nonpos_right hr h0
      linarith
    exact ⟨fun r hr => h1 r hr.2.le, (h1 _ (by linarith)).le, hs.le⟩
  · obtain ⟨s', hs'⟩ : ∃ s', s' * z.2 0 = -z.1 := ⟨-z.1 / z.2 0, div_mul_cancel₀ _ h0.ne'⟩
    have h2 : ∀ r, z.1 + r * z.2 0 = (r - s') * z.2 0 := fun r => by rw [sub_mul, hs']; ring
    have h3 : s' < s := by
      rw [h2] at hs
      have := (mul_pos_iff_of_pos_right h0).1 hs
      linarith
    rcases le_or_gt s' (s - l) with h4 | h4
    · left
      refine ⟨fun r hr => ?_, ?_, hs.le⟩
      · rw [h2]; exact mul_pos (by linarith [hr.1]) h0
      · rw [h2]; exact mul_nonneg (by linarith) h0.le
    · right
      have h5 : ∀ r, (refl z).1 + r * (refl z).2 0 = (s' - r) * z.2 0 := fun r => by
        unfold refl; dsimp only
        rw [reflect_first, sub_mul, hs']; ring
      refine ⟨h0, s', ⟨h4, h3⟩, by linarith, fun u hu => ⟨fun r hr => ?_, ?_, ?_⟩, fun r hr => ?_, ?_, hs.le⟩
      · rw [h5]; exact mul_pos (by linarith [hr.2]) h0
      · rw [h5]; exact mul_nonneg (by linarith) h0.le
      · rw [h5]; simp
      · rw [h2]; exact mul_pos (by linarith [hr.1]) h0
      · rw [h2]; simp

/-- **Bounded velocities,** for all paths. -/
theorem low_all (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) {L R ε η C : ℝ} (hL : 0 < L) (hη : 0 < η) (hR0 : 0 < R) (hR : 1 ≤ η * R)
    (hε0 : 0 < ε) (hε : 2 * ε ≤ η / (1 + R) ^ 5) (hC : ∀ v : Vec3, maxwellian ρ 0 θ v ≤ C) (h : Near p α ρ θ a₀ t B f f₀) (hlow : LowFree ρ θ a₀ t B L R ε f) :
    ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s ∈ Icc (a₀ + 4 * L) t, 0 < z.1 + s * z.2 0 →
      |dy ρ θ f z s| ≤ (3 * ε + C * (I4 / wallFlux ρ θ) * η) * B := by
  have hB := h.B0
  have hJ := WallEnt.wall_flux_pos hρ hθ
  have hIJ : 0 ≤ I4 / wallFlux ρ θ := div_nonneg I4_nn hJ.le
  have hC0 : 0 ≤ C := (maxwellian_pos hρ hθ 0 (0 : Vec3)).le.trans (hC 0)
  have hx : 0 ≤ C * (I4 / wallFlux ρ θ) * η * B := by positivity
  filter_upwards [hlow, ae_reflect hlow, hit_paths hp hρ hθ hα hL hη hR0 hR hε h hlow] with z hz hz' hh hzR s hs hs0
  have hεB : 0 ≤ ε * B := by positivity
  rcases above_or_hit (l := 2 * L) (by linarith) hs0 with ha | ⟨h0, s', hs', he, har, ha⟩
  · have h1 := (hz hzR (s - 2 * L) s (by linarith [hs.1]) hs.2 ha).1 (by linarith)
    linarith
  · have h1 := (hz' (by rw [reflect_norm]; exact hzR) a₀ s' le_rfl (hs'.2.le.trans hs.2) (har a₀ (by linarith [hs.1, hs'.1]))).1 (by linarith [hs.1, hs'.1])
    have h2 := hh h0 s' he ⟨by linarith [hs.1, hs'.1], hs'.2.le.trans hs.2⟩
    have h3 := (hz hzR s' s (by linarith [hs.1, hs'.1]) hs.2 ha).2 hs'.2.le
    have h4 : max |dy ρ θ f (refl z) s'| (maxwellian ρ 0 θ z.2 * (I4 / wallFlux ρ θ) * (η * B)) ≤ 2 * ε * B + C * (I4 / wallFlux ρ θ) * η * B := by
      refine max_le ((show |dy ρ θ f (refl z) s'| ≤ _ from h1).trans (by linarith)) ?_
      have h5 : maxwellian ρ 0 θ z.2 * (I4 / wallFlux ρ θ) * (η * B) ≤ C * (I4 / wallFlux ρ θ) * (η * B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC z.2) hIJ) (by positivity)
      have : 0 ≤ 2 * ε * B := by positivity
      linarith
    linarith

/-- The first moment of the difference is small. -/
theorem moment_small (hp : 6 < p) {a₁ R η ε₃ : ℝ} (hη : 0 < η) (hR0 : 0 < R) (hR : 1 ≤ η * R) (hε₃ : ε₃ ≤ η / (1 + R) ^ 5) (ha : a₀ ≤ a₁)
    (h : Near p α ρ θ a₀ t B f f₀) (hlow : ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ∀ s ∈ Icc a₁ t, 0 < z.1 + s * z.2 0 → |dy ρ θ f z s| ≤ ε₃ * B) :
    ∀ s ∈ Icc a₁ t, ∀ᵐ x : ℝ ∂volume, 0 < x → (∫ w : Vec3, ang w * dn ρ θ B f s (x, w)) ≤ η * I4 := by
  intro s hs
  have hB := h.B0
  have hI4 : Integrable (fun w : Vec3 => ang w ^ (-4 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  have h1 : ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → 0 < z.1 → dn ρ θ B f s z ≤ ε₃ := by
    filter_upwards [(PacketAux.transport_mp (-s)).quasiMeasurePreserving.ae hlow] with z hz hzR hz0
    have e : (PacketAux.transport (-s) z).1 + s * (PacketAux.transport (-s) z).2 0 = z.1 := by unfold PacketAux.transport; ring
    have h2 := hz hzR s hs (by rw [e]; exact hz0)
    unfold dy at h2
    rw [e] at h2
    have h3 : |f s z - maxwellian ρ 0 θ z.2| ≤ ε₃ * B := h2
    unfold dn
    rw [inv_mul_le_iff₀ hB]; linarith
  filter_upwards [Measure.ae_ae_of_ae_prod h1, h.dn_slices ⟨ha.trans hs.1, hs.2⟩] with x hx hx2 hx0
  have h4 : ∀ᵐ w : Vec3 ∂volume, ang w * dn ρ θ B f s (x, w) ≤ η * ang w ^ (-4 : ℝ) := by
    filter_upwards [hx, hx2 hx0] with w hw hw2
    have h5 := mom hp hη hR0 hR zero_le_one w (dn_nn hB s (x, w)) hw2 fun hwR => by rw [mul_one]; exact (hw hwR hx0).trans hε₃
    rwa [mul_one] at h5
  refine (integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (ang_pos w).le (dn_nn hB s _)) (hI4.const_mul η) h4).trans (le_of_eq ?_)
  rw [integral_const_mul]; rfl

/-- The equation for large velocities, along the paths. -/
theorem high_rate (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {a₁ R n₀ κ' : ℝ} (ha : a₀ ≤ a₁) (h : Near p α ρ θ a₀ t B f f₀)
    (hhigh : ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) → (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ 1) → (∫ w, ang w * g w) ≤ n₀ →
      ∀ v : Vec3, R ≤ ‖v‖ → ang v ^ p * g v ≤ 1 → rem (maxwellian ρ 0 θ) g v ≤ nu (maxwellian ρ 0 θ) v * (ang v ^ (-p) * κ'))
    (hmom : ∀ s ∈ Icc a₁ t, ∀ᵐ x : ℝ ∂volume, 0 < x → (∫ w : Vec3, ang w * dn ρ θ B f s (x, w)) ≤ n₀) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a₁ t), (0 < z.1 + r * z.2 0 → R ≤ ‖z.2‖ →
      |qy f z r + nu (maxwellian ρ 0 θ) z.2 * dy ρ θ f z r| ≤ nu (maxwellian ρ 0 θ) z.2 * (B * (ang z.2 ^ (-p) * κ'))) := by
  have hB := h.B0
  have hm : MeasurableSet {k : ℝ × Phase | 0 < k.2.1 → R ≤ ‖k.2.2‖ →
      |lhsQ ρ θ f k.1 k.2| ≤ nu (maxwellian ρ 0 θ) k.2.2 * (B * (ang k.2.2 ^ (-p) * κ'))} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const measurable_snd.fst).compl.union ((measurableSet_le measurable_const measurable_snd.snd.norm).compl.union
      (measurableSet_le (lhsQ_meas h.sol.meas).abs (((nuM_meas ρ θ).comp measurable_snd.snd).mul
        ((((ang_meas.comp measurable_snd.snd).pow_const (-p)).mul_const κ').const_mul B))))
  refine paths_of_slices (P := fun r z => 0 < z.1 → R ≤ ‖z.2‖ → |lhsQ ρ θ f r z| ≤ nu (maxwellian ρ 0 θ) z.2 * (B * (ang z.2 ^ (-p) * κ'))) hm fun r hr => ?_
  refine ae_of_slices (hm.preimage (measurable_const.prodMk measurable_id)) ?_
  filter_upwards [lhsQ_ae hp hρ hθ h ⟨ha.trans hr.1, hr.2⟩, hmom r hr] with x hx hxm
  by_cases h0 : 0 < x
  · obtain ⟨h1, h2⟩ := hx h0
    filter_upwards [h1] with v hv _ hvR
    have h3 := hhigh (fun w => dn ρ θ B f r (x, w)) (dn_slice_meas h.sol.meas r x) (fun w => dn_nn hB r _) h1 (hxm h0) v hvR hv
    exact (h2 v).trans ((mul_le_mul_of_nonneg_left h3 hB.le).trans (le_of_eq (by ring)))
  · exact Eventually.of_forall fun v h' => absurd h' h0

/-- **Large velocities** at the last time. -/
theorem high_all (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) {c L R ε η C Rh κ' : ℝ} (hL : 0 < L) (hη : 0 < η) (hR0 : 0 < R)
    (hR : 1 ≤ η * R) (hε0 : 0 < ε) (hε : 2 * ε ≤ η / (1 + R) ^ 5) (hc0 : 0 < c) (hc : ∀ v, c ≤ nu (maxwellian ρ 0 θ) v) (hcL : Real.exp (-(c * L)) ≤ ε)
    (hC : ∀ v : Vec3, ang v ^ p * maxwellian ρ 0 θ v ≤ C) (hκ0 : 0 ≤ κ') (hCκ : C * (I4 / wallFlux ρ θ) * η ≤ κ')
    (h : Near p α ρ θ a₀ t B f f₀) (hlow : LowFree ρ θ a₀ t B L R ε f) (ht : a₀ + 8 * L ≤ t)
    (hrate : ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc (a₀ + 4 * L) t), (0 < z.1 + r * z.2 0 → Rh ≤ ‖z.2‖ →
      |qy f z r + nu (maxwellian ρ 0 θ) z.2 * dy ρ θ f z r| ≤ nu (maxwellian ρ 0 θ) z.2 * (B * (ang z.2 ^ (-p) * κ')))) :
    ∀ᵐ z : Phase ∂volume, Rh ≤ ‖z.2‖ → 0 < z.1 + t * z.2 0 → |dy ρ θ f z t| ≤ ang z.2 ^ (-p) * (ε + κ') * B := by
  have hB := h.B0
  have hJ := WallEnt.wall_flux_pos hρ hθ
  have hIJ : 0 ≤ I4 / wallFlux ρ θ := div_nonneg I4_nn hJ.le
  obtain ⟨Λ, hΛ⟩ := dy_eq hp hρ hθ h
  -- one part of the path above the wall
  have hseg : ∀ᵐ z : Phase ∂volume, Rh ≤ ‖z.2‖ → ∀ s₁ s₂, a₀ + 4 * L ≤ s₁ → s₂ ≤ t → Above z s₁ s₂ →
      (s₁ + 2 * L ≤ s₂ → |dy ρ θ f z s₂| ≤ ang z.2 ^ (-p) * (ε + κ') * B) ∧
      (s₁ ≤ s₂ → |dy ρ θ f z s₁| ≤ ang z.2 ^ (-p) * (ε + κ') * B → |dy ρ θ f z s₂| ≤ ang z.2 ^ (-p) * (ε + κ') * B) := by
    filter_upwards [hΛ, hrate, start_paths h] with z hz hzr hs hzR s₁ s₂ h1 h2 ha
    have hw : 0 ≤ ang z.2 ^ (-p) := Real.rpow_nonneg (ang_pos _).le _
    have hbase : ∀ u, s₁ ≤ u → u ≤ s₂ → |dy ρ θ f z s₂| ≤ Real.exp (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - u))) * |dy ρ θ f z u| +
        (1 - Real.exp (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - u)))) * (B * (ang z.2 ^ (-p) * κ')) := fun u hu hu2 => by
      obtain ⟨hi, hb, he⟩ := hz u s₂ (by linarith) hu2 h2 (ha.sub hu hu2 le_rfl)
      refine high_seg hu2 hi hb he ?_
      filter_upwards [ae_above (ha.sub hu hu2 le_rfl) (h1.trans hu) h2 hzr] with r hr using hr hzR
    have hβ : 0 ≤ B * (ang z.2 ^ (-p) * κ') := by positivity
    refine ⟨fun h12 => ?_, fun h12 hst => ?_⟩
    · obtain ⟨u, hu, hub⟩ := hs s₁ s₂ (by linarith) (by linarith) h2 ha
      have h3 := hbase u hu.1.le (by linarith [hu.2])
      have h4 : |dy ρ θ f z u| ≤ B * ang z.2 ^ (-p) := by
        have := GoodTimesAux.core_weight_unwrap (q := p) (v := z.2) (x := dy ρ θ f z u) hub
        exact this
      have h5 : Real.exp (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - u))) ≤ ε := by
        refine (Real.exp_le_exp.2 ?_).trans hcL
        have h6 : L ≤ s₂ - u := by linarith [hu.2]
        have := mul_le_mul (hc z.2) h6 hL.le (hc0.le.trans (hc z.2))
        linarith
      have h6 := mul_le_mul h5 h4 (abs_nonneg _) hε0.le
      have h7 : (1 - Real.exp (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - u)))) * (B * (ang z.2 ^ (-p) * κ')) ≤ 1 * (B * (ang z.2 ^ (-p) * κ')) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - u)))]) hβ
      calc _ ≤ ε * (B * ang z.2 ^ (-p)) + 1 * (B * (ang z.2 ^ (-p) * κ')) := by linarith
        _ = _ := by ring
    · have h3 := hbase s₁ le_rfl h12
      have hν : 0 ≤ nu (maxwellian ρ 0 θ) z.2 * (s₂ - s₁) := mul_nonneg (hc0.le.trans (hc z.2)) (by linarith)
      have h5 : Real.exp (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - s₁))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h6 : B * (ang z.2 ^ (-p) * κ') ≤ ang z.2 ^ (-p) * (ε + κ') * B := by
        have : 0 ≤ ang z.2 ^ (-p) * ε * B := by positivity
        linarith
      have h7 := mul_le_mul_of_nonneg_left hst (Real.exp_pos (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - s₁)))).le
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 - Real.exp (-(nu (maxwellian ρ 0 θ) z.2 * (s₂ - s₁))) by linarith)
      linarith
  filter_upwards [hseg, ae_reflect hseg, hit_paths hp hρ hθ hα hL hη hR0 hR hε h hlow] with z hz hz' hh hzR hs0
  rcases above_or_hit (l := 2 * L) (by linarith) hs0 with ha | ⟨h0, s', hs', he, har, ha⟩
  · exact (hz hzR (t - 2 * L) t (by linarith) le_rfl ha).1 (by linarith)
  · have h1 := (hz' (by rw [reflect_norm]; exact hzR) (a₀ + 4 * L) s' le_rfl hs'.2.le (har _ (by linarith [hs'.1]))).1 (by linarith [hs'.1])
    have h1' : |dy ρ θ f (refl z) s'| ≤ ang z.2 ^ (-p) * (ε + κ') * B := by
      have h2 : |dy ρ θ f (refl z) s'| ≤ ang (mirrorV z.2) ^ (-p) * (ε + κ') * B := h1
      rwa [reflect_ang] at h2
    have h2 := hh h0 s' he ⟨by linarith [hs'.1], hs'.2.le⟩
    refine (hz hzR s' t (by linarith [hs'.1]) le_rfl ha).2 hs'.2.le (h2.trans (max_le h1' ?_))
    have hw : 0 ≤ ang z.2 ^ (-p) := Real.rpow_nonneg (ang_pos _).le _
    have h3 : maxwellian ρ 0 θ z.2 ≤ C * ang z.2 ^ (-p) := by
      have := GoodTimesAux.core_weight_unwrap (q := p) (v := z.2) (x := maxwellian ρ 0 θ z.2) (W := C)
        (by rw [abs_of_pos (maxwellian_pos hρ hθ 0 _)]; exact hC _)
      exact (le_abs_self _).trans this
    calc maxwellian ρ 0 θ z.2 * (I4 / wallFlux ρ θ) * (η * B) ≤ C * ang z.2 ^ (-p) * (I4 / wallFlux ρ θ) * (η * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hIJ) (by positivity)
      _ = ang z.2 ^ (-p) * (C * (I4 / wallFlux ρ θ) * η) * B := by ring
      _ ≤ ang z.2 ^ (-p) * (ε + κ') * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hw) hB.le

end DiffusionWaves.WallBack
