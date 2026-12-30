-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.BackAuxWall

import Mathlib.Tactic

@[expose] public section

/-! # The contraction near `M`, for a difference with a small mean on unit squares -/

namespace DiffusionWaves.WallBack

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ConvergeAux

open scoped ENNReal Topology

theorem long_time {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ L : ℕ, 0 < L ∧ Real.exp (-(c * L)) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (ε * c))
  refine ⟨n + 1, n.succ_pos, ?_⟩
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ hε ?_
  have h1 : 1 ≤ n * (ε * c) := (div_le_iff₀ (by positivity)).1 hn
  have h2 : ε⁻¹ ≤ c * n := by
    rw [inv_le_iff_one_le_mul₀ hε]; linarith
  have h3 := Real.add_one_le_exp (c * ((n + 1 : ℕ) : ℝ))
  push_cast at h3 ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem back_core {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ R₂ ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∃ c₁ ∈ Ioo (0 : ℝ) 1, ∀ {α a₀ t B : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, α ∈ Icc (0 : ℝ) 1 →
      Near p α ρ θ a₀ t B f f₀ → t = a₀ + T → MeanLe ρ θ a₀ t B f R₂ κ →
        mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ((1 - c₁) * B) := by
  have hJ := WallEnt.wall_flux_pos hρ hθ
  have hI := I4_nn
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨c, hc0, hc⟩ := nu_lower hρ hθ
  obtain ⟨C, hC0, hC⟩ := maxwellian_weighted_bound p ρ θ 0 hp0 hρ hθ
  have hC1 : ∀ v : Vec3, maxwellian ρ 0 θ v ≤ C := fun v =>
    (le_mul_of_one_le_left (maxwellian_pos hρ hθ 0 v).le (Real.one_le_rpow (one_le_ang v) hp0)).trans (hC v)
  obtain ⟨ηh, hηh, hhigh⟩ := col_high hp hρ hθ
  have hηh0 := hηh.1
  have hηh1 := hηh.2
  obtain ⟨Rh, hRh, n₀, hn₀, hhigh⟩ := hhigh (ηh / 4) (by positivity)
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = (1 - ηh) + ηh / 4 := ⟨_, rfl⟩
  rw [← hκ'] at hhigh
  have hκ0 : 0 < κ' := by rw [hκ']; linarith
  -- the numbers for the first moment
  obtain ⟨η₁, hη₁d⟩ : ∃ η₁, η₁ = n₀ / (I4 + 1) := ⟨_, rfl⟩
  have hη₁ : 0 < η₁ := by rw [hη₁d]; positivity
  have hη₁I : η₁ * I4 ≤ n₀ := by
    have h1 : η₁ * (I4 + 1) = n₀ := by rw [hη₁d]; field_simp
    linarith
  obtain ⟨R₁, hR₁d⟩ : ∃ R₁, R₁ = max Rh (1 / η₁) := ⟨_, rfl⟩
  have hR₁h : Rh ≤ R₁ := by rw [hR₁d]; exact le_max_left _ _
  have hR₁0 : 0 < R₁ := by linarith
  have hR₁η : 1 ≤ η₁ * R₁ := by
    have h1 : 1 / η₁ ≤ R₁ := by rw [hR₁d]; exact le_max_right _ _
    have := (div_le_iff₀ hη₁).1 h1
    linarith
  have hw₁ : 0 < (1 + R₁) ^ p := Real.rpow_pos_of_pos (by linarith) p
  obtain ⟨ε₃, hε₃d⟩ : ∃ ε₃, ε₃ = min (η₁ / (1 + R₁) ^ 5) (1 / (2 * (1 + R₁) ^ p)) := ⟨_, rfl⟩
  have hε₃ : 0 < ε₃ := by rw [hε₃d]; positivity
  have hε₃1 : ε₃ ≤ η₁ / (1 + R₁) ^ 5 := by rw [hε₃d]; exact min_le_left _ _
  have hε₃2 : (1 + R₁) ^ p * ε₃ ≤ 1 / 2 := by
    have h1 : ε₃ ≤ 1 / (2 * (1 + R₁) ^ p) := by rw [hε₃d]; exact min_le_right _ _
    refine (mul_le_mul_of_nonneg_left h1 hw₁.le).trans (le_of_eq ?_)
    field_simp
  -- the numbers at the wall
  obtain ⟨J, hJd⟩ : ∃ J, J = C * (I4 / wallFlux ρ θ) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJd]; positivity
  obtain ⟨η₂, hη₂d⟩ : ∃ η₂, η₂ = min κ' (ε₃ / 2) / (J + 1) := ⟨_, rfl⟩
  have hη₂ : 0 < η₂ := by rw [hη₂d]; positivity
  have hJη : J * η₂ ≤ min κ' (ε₃ / 2) := by
    have h1 : η₂ * (J + 1) = min κ' (ε₃ / 2) := by rw [hη₂d]; field_simp
    linarith
  obtain ⟨R, hRd⟩ : ∃ R, R = max R₁ (1 / η₂) := ⟨_, rfl⟩
  have hR₁R : R₁ ≤ R := by rw [hRd]; exact le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRη : 1 ≤ η₂ * R := by
    have h1 : 1 / η₂ ≤ R := by rw [hRd]; exact le_max_right _ _
    have := (div_le_iff₀ hη₂).1 h1
    linarith
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min (ηh / 4) (min (ε₃ / 6) (η₂ / (1 + R) ^ 5 / 2)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; positivity
  have hε1 : ε ≤ ηh / 4 := by rw [hεd]; exact min_le_left _ _
  have hε2 : ε ≤ ε₃ / 6 := by rw [hεd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : 2 * ε ≤ η₂ / (1 + R) ^ 5 := by
    have : ε ≤ η₂ / (1 + R) ^ 5 / 2 := by rw [hεd]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨L, hL, hLe⟩ := long_time hc0 hε
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨R₂, hR₂, κ, hκ, hfree⟩ := low_free hp hρ hθ hc0 (fun v => (hc v).2) (8 * L) hR0 hε hL0 hLe
  refine ⟨8 * L, by omega, R₂, hR₂, κ, hκ, ηh / 2, ⟨by linarith, by linarith⟩, ?_⟩
  intro α a₀ t B f f₀ hα h ht hmean
  have hB := h.B0
  have ht8 : a₀ + 8 * (L : ℝ) ≤ t := by rw [ht]; push_cast; exact le_rfl
  have hlow : LowFree ρ θ a₀ t B L R ε f := hfree h ht hmean
  have hla : ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R₁ → ∀ s ∈ Icc (a₀ + 4 * (L : ℝ)) t, 0 < z.1 + s * z.2 0 → |dy ρ θ f z s| ≤ ε₃ * B := by
    filter_upwards [low_all hp hρ hθ hα hL0 hη₂ hR0 hRη hε hε3 hC1 h hlow] with z hz hzR s hs hs0
    refine (hz (hzR.trans hR₁R) s hs hs0).trans (mul_le_mul_of_nonneg_right ?_ hB.le)
    rw [← hJd]
    linarith [hJη.trans (min_le_right _ _)]
  have h4 : a₀ ≤ a₀ + 4 * (L : ℝ) := by linarith
  have hm := moment_small hp hη₁ hR₁0 hR₁η hε₃1 h4 h hla
  have hr := high_rate hp hρ hθ h4 h hhigh fun s hs => by
    filter_upwards [hm s hs] with x hx hx0 using (hx hx0).trans hη₁I
  have hha := high_all hp hρ hθ hα hL0 hη₂ hR0 hRη hε hε3 hc0 (fun v => (hc v).2) hLe hC hκ0.le
    (by rw [← hJd]; exact hJη.trans (min_le_left _ _)) h hlow ht8 hr
  refine norm_le_of_ae ?_
  filter_upwards [(PacketAux.transport_mp (-t)).quasiMeasurePreserving.ae (hla.and hha)] with z hz hz0
  have e : (PacketAux.transport (-t) z).1 + t * (PacketAux.transport (-t) z).2 0 = z.1 := by unfold PacketAux.transport; ring
  have ed : dy ρ θ f (PacketAux.transport (-t) z) t = f t z - maxwellian ρ 0 θ z.2 := by
    unfold dy; rw [e]; rfl
  rw [ed, e] at hz
  have hw : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  change ang z.2 ^ p * |f t z - maxwellian ρ 0 θ z.2| ≤ _
  rcases le_or_gt ‖z.2‖ R₁ with hv | hv
  · have h1 := hz.1 hv t ⟨by linarith, le_rfl⟩ (by rw [e]; exact hz0)
    rw [ed] at h1
    have h2 : ang z.2 ^ p ≤ (1 + R₁) ^ p :=
      Real.rpow_le_rpow (ang_pos _).le ((GoodTimesAux.core_ang_le _).trans (by linarith)) hp0
    calc _ ≤ (1 + R₁) ^ p * (ε₃ * B) := mul_le_mul h2 h1 (abs_nonneg _) hw₁.le
      _ = (1 + R₁) ^ p * ε₃ * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB.le
  · have h1 := hz.2 (hR₁h.trans hv.le) hz0
    have h2 : ang z.2 ^ p * ang z.2 ^ (-p) = 1 := by rw [← Real.rpow_add (ang_pos _)]; simp
    calc _ ≤ ang z.2 ^ p * (ang z.2 ^ (-p) * (ε + κ') * B) := mul_le_mul_of_nonneg_left h1 hw
      _ = (ang z.2 ^ p * ang z.2 ^ (-p)) * ((ε + κ') * B) := by ring
      _ = (ε + κ') * B := by rw [h2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hκ']; linarith) hB.le

end DiffusionWaves.WallBack
