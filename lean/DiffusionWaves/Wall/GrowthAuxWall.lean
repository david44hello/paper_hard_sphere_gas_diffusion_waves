-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.GrowthAuxHit

public import DiffusionWaves.Wall.GrowthAuxGas

public import DiffusionWaves.Wall.Collisions

import Mathlib.Tactic

import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! # The flux of the particles that hit the wall, in short times -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem le_of_ae_le {y : ℝ → ℝ} {a t A : ℝ} (hat : a < t) (hy : ContinuousOn y (Icc a t)) (h : ∀ᵐ r ∂volume.restrict (Ioc a t), y r ≤ A) : y t ≤ A := by
  have h1 : y =ᵐ[volume.restrict (Icc a t)] fun r => min (y r) A := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h] with r hr using (min_eq_left hr).symm
  have h2 := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hat.ne h1 hy
    ((show Continuous fun u : ℝ => min u A by fun_prop).comp_continuousOn hy)
  exact (h2 ⟨hat.le, le_rfl⟩).trans_le (min_le_right _ _)

theorem ofReal_Qplus_le (g : Vec3 → ℝ) (hg : ∀ v, 0 ≤ g v) (v : Vec3) : ENNReal.ofReal (Qplus g g v) ≤ QplusENN g g v := by
  have h0 : ∀ w : Vec3, ∀ σ : Sphere2, 0 ≤ ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) := fun w σ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hg _))
  unfold Qplus QplusENN
  exact (ofReal_integral_le fun w => integral_nonneg (h0 w)).trans (lintegral_mono fun w => ofReal_integral_le (h0 w))

/-- The solution along a path that is above the wall in the times `[a, t)`: the bound by the norm, and Duhamel's formula without the loss. -/
theorem path_bounds {p α ρ θ S A M a b : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) (hbM : mirrorNorm p (f a) ≤ ENNReal.ofReal M) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Ioc a b, (∀ r ∈ Ico a t, 0 < z.1 + r * z.2 0) → 0 ≤ z.1 + t * z.2 0 →
      ang z.2 ^ p * f t (z.1 + t * z.2 0, z.2) ≤ A ∧ ang z.2 ^ p * f a (z.1 + a * z.2 0, z.2) ≤ M ∧
      ENNReal.ofReal (f t (z.1 + t * z.2 0, z.2)) ≤ ENNReal.ofReal (f a (z.1 + a * z.2 0, z.2)) +
        ∫⁻ r in Ioc a t, QplusENN (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 := by
  have hI : ∀ {r : ℝ}, r ∈ Icc a b → r ∈ Icc 0 S := fun hr => ⟨ha.trans hr.1, hr.2.trans hb⟩
  have h1 : ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a b),
      (fun (r : ℝ) (z : Phase) => 0 < z.1 → ang z.2 ^ p * f r z ≤ A) r (PacketAux.transport (r - 0) z) := by
    refine PacketAux.ae_time_paths (a := a) (b := b) (t₀ := 0) (P := fun r z => 0 < z.1 → ang z.2 ^ p * f r z ≤ A) ?_ fun r hr => ?_
    · have hx : Measurable fun k : ℝ × Phase => k.2.1 + (k.1 - 0) * k.2.2 0 := by fun_prop
      have hang : Measurable fun k : ℝ × Phase => ang k.2.2 ^ p := ((show Measurable ang by unfold ang angR; fun_prop).comp measurable_snd.snd).pow_const p
      have hset : {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → ang k.2.2 ^ p * f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) ≤ A} =
          {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0}ᶜ ∪ {k : ℝ × Phase | ang k.2.2 ^ p * f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) ≤ A} := by
        ext k; exact imp_iff_not_or
      change MeasurableSet {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → ang k.2.2 ^ p * f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0, k.2.2) ≤ A}
      rw [hset]
      exact (measurableSet_lt measurable_const hx).compl.union (measurableSet_le (hang.mul (at_meas hf.meas measurable_fst hx measurable_snd.snd)) measurable_const)
    · filter_upwards [norm_ae hA (hbd r hr)] with z hz h0
      have h2 := hz h0
      rwa [abs_of_nonneg (hf.nonneg r (hI hr) _)] at h2
  filter_upwards [hf.mild, h1, (PacketAux.transport_mp a).quasiMeasurePreserving.ae (norm_ae hM hbM)] with z hz hzA hzM t ht hpos ht0
  have hab : a ≤ b := ht.1.le.trans ht.2
  have haI : a ∈ Icc 0 S := hI ⟨le_rfl, hab⟩
  have hpa := hpos a ⟨le_rfl, ht.1⟩
  have hpr : ∀ r ∈ Icc a t, 0 ≤ z.1 + r * z.2 0 := fun r hr => by
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h]; exact ht0
    · exact (hpos r ⟨hr.1, h⟩).le
  have hmild := fun (r : ℝ) (hr : r ∈ Icc a t) =>
    hz a haI r (hI ⟨hr.1, hr.2.trans ht.2⟩) hr.1 (fun u hu => hpos u ⟨hu.1.le, hu.2.trans_le hr.2⟩) hpa.le (hpr r hr)
  obtain ⟨y, hyd⟩ : ∃ y : ℝ → ℝ, y = fun r => f r (z.1 + r * z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ → ℝ, q = fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2 := ⟨_, rfl⟩
  have hq : IntervalIntegrable q volume a t := by rw [hqd]; exact (hmild t ⟨ht.1.le, le_rfl⟩).1
  have hy : ∀ r ∈ Icc a t, y r = y a + ∫ u in a..r, q u := fun r hr => by rw [hyd, hqd]; exact (hmild r hr).2
  have hcont : ContinuousOn y (Icc a t) := FluxTools.ac_continuousOn ht.1.le hq hy
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun r => ang z.2 ^ p * y r) (Icc a t) := continuousOn_const.mul hcont
    have h3 := le_of_ae_le (A := A) ht.1 hc (by
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hzA, ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with r hr hrt hrI
      simp only [PacketAux.transport, sub_zero] at hr
      rw [hyd]
      exact hr (hpos r ⟨hrI.1.le, lt_of_le_of_ne hrI.2 hrt⟩))
    rwa [hyd] at h3
  · have h2 := hzM hpa
    rwa [abs_of_nonneg (hf.nonneg a haI _)] at h2
  · have h4 := hy t ⟨ht.1.le, le_rfl⟩
    have hqi : IntegrableOn q (Ioc a t) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).1 hq
    have h5 : (∫ u in a..t, q u) ≤ ∫ u in Ioc a t, max (q u) 0 := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      exact integral_mono hqi hqi.pos_part fun u => le_max_left _ _
    have h6 : ENNReal.ofReal (∫ u in Ioc a t, max (q u) 0) ≤
        ∫⁻ r in Ioc a t, QplusENN (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 := by
      refine (ofReal_integral_le fun u => le_max_right _ _).trans (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)
      have hrI : r ∈ Icc 0 S := hI ⟨hr.1.le, hr.2.trans ht.2⟩
      refine le_trans ?_ (ofReal_Qplus_le _ (fun w => hf.nonneg r hrI _) z.2)
      have h7 : 0 ≤ Qplus (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 :=
        integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hf.nonneg r hrI _) (hf.nonneg r hrI _))
      have h8 : 0 ≤ f r (z.1 + r * z.2 0, z.2) * nu (fun w => f r (z.1 + r * z.2 0, w)) z.2 :=
        mul_nonneg (hf.nonneg r hrI _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg r hrI _))
      refine ENNReal.ofReal_le_ofReal (max_le ?_ h7)
      rw [hqd]
      simp only [Q]
      linarith
    have h9 : f t (z.1 + t * z.2 0, z.2) ≤ f a (z.1 + a * z.2 0, z.2) + ∫ u in Ioc a t, max (q u) 0 := by
      rw [hyd] at h4; simp only at h4; linarith
    exact (ENNReal.ofReal_le_ofReal h9).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl h6))

/-- The flux of the particles that hit the wall: the fast particles, the ones without a collision, and the gain. -/
theorem hit_split {p α ρ θ S A M R a b : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) (hbM : mirrorNorm p (f a) ≤ ENNReal.ofReal M) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Ioc a b → ENNReal.ofReal (hitFlux (fun w => f t (0, w))) ≤
      ENNReal.ofReal ((A / R + M) * angMass (p - 2)) + ∫⁻ v in {v : Vec3 | v 0 ∈ Ico (-R) 0}, ∫⁻ r in Ioc a t,
        ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v := by
  have hY : MeasurableSet {v : Vec3 | v 0 ∈ Ico (-R) 0} := (show Measurable fun v : Vec3 => v 0 by fun_prop) measurableSet_Ico
  have hi : Integrable (fun v : Vec3 => ang v ^ (-(p - 2))) := integrable_ang_rpow_neg (by linarith)
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_time_of_path (path_bounds hA hM hf ha hb hbd hbM))] with t ht htI
  have htS : t ∈ Icc 0 S := ⟨ha.trans htI.1.le, htI.2.trans hb⟩
  obtain ⟨G, hG⟩ : ∃ G : Vec3 → ℝ≥0∞, G = fun v => ∫⁻ r in Ioc a t,
    ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v := ⟨_, rfl⟩
  have hK : 0 ≤ A / R + M := add_nonneg (div_nonneg hA hR.le) hM
  have hpoint : ∀ᵐ v : Vec3 ∂volume, v ∈ {v : Vec3 | v 0 < 0} → ENNReal.ofReal (|v 0| * f t (0, v)) ≤
      ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) + ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator G v := by
    filter_upwards [ht] with v hv hv0
    have hv0' : v 0 < 0 := hv0
    have hx : ∀ r : ℝ, -(t * v 0) + r * v 0 = -v 0 * (t - r) := fun r => by ring
    simp only [hx] at hv
    have hvt := hv t htI (fun r hr => mul_pos (neg_pos.2 hv0') (sub_pos.2 hr.2)) (by simp)
    simp only [sub_self, mul_zero] at hvt
    obtain ⟨h1, h2, h3⟩ := hvt
    have hang := one_le_ang v
    have hang0 := ang_pos v
    have habs : |v 0| ≤ ang v := PacketAux.coord_le_ang v
    have hpow : ang v ^ (-(p - 2)) = ang v ^ 2 * ang v ^ (-p) := by
      rw [show -(p - 2) = ((2 : ℕ) : ℝ) + -p by push_cast; ring, Real.rpow_add hang0, Real.rpow_natCast]
    have hw : 0 < ang v ^ (-p) := Real.rpow_pos_of_pos hang0 _
    by_cases hlarge : R ≤ ang v
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have h4 : f t (0, v) ≤ A * ang v ^ (-p) := le_of_weight (g := fun w => f t (0, w)) h1
      have h5 : A ≤ A / R * ang v := by rw [div_mul_eq_mul_div, le_div_iff₀ hR]; exact mul_le_mul_of_nonneg_left hlarge hA
      calc |v 0| * f t (0, v) ≤ ang v * (A * ang v ^ (-p)) := mul_le_mul habs h4 (hf.nonneg t htS _) hang0.le
        _ = A * (ang v * ang v ^ (-p)) := by ring
        _ ≤ (A / R * ang v) * (ang v * ang v ^ (-p)) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = A / R * ang v ^ (-(p - 2)) := by rw [hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by rw [hpow]; positivity)
    · have hmem : v ∈ {v : Vec3 | v 0 ∈ Ico (-R) 0} := ⟨by linarith [neg_abs_le (v 0), not_le.1 hlarge], hv0'⟩
      rw [indicator_of_mem hmem, hG, abs_of_neg hv0', ENNReal.ofReal_mul (neg_pos.2 hv0').le]
      refine (mul_le_mul_right h3 _).trans ?_
      rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (neg_pos.2 hv0').le]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h4 : f a (-v 0 * (t - a), v) ≤ M * ang v ^ (-p) := le_of_weight (g := fun w => f a (-v 0 * (t - a), w)) h2
      rw [abs_of_neg hv0'] at habs
      calc -v 0 * f a (-v 0 * (t - a), v) ≤ ang v * (M * ang v ^ (-p)) := mul_le_mul habs h4 (hf.nonneg a ⟨ha, htI.1.le.trans (htI.2.trans hb)⟩ _) hang0.le
        _ = M * (ang v * ang v ^ (-p)) := by ring
        _ ≤ M * (ang v ^ 2 * ang v ^ (-p)) := by gcongr; nlinarith
        _ = M * ang v ^ (-(p - 2)) := by rw [hpow]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [div_nonneg hA hR.le]) (by rw [hpow]; positivity)
  have hexp : Measurable fun v : Vec3 => ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) := by
    have h1 : Measurable ang := by unfold ang angR; fun_prop
    exact (measurable_const.mul (h1.pow_const _)).ennreal_ofReal
  unfold hitFlux
  calc _ ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * f t (0, v)) := ofReal_integral_le fun v => mul_nonneg (abs_nonneg _) (hf.nonneg t htS _)
    _ ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, (ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) + ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator G v) :=
        setLIntegral_mono_ae' hitting_meas hpoint
    _ ≤ ∫⁻ v : Vec3, (ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) + ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator G v) := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_add_left hexp, lintegral_indicator hY, hG, ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (Eventually.of_forall fun v => mul_nonneg hK (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul]
        rfl

/-- **The flux at the wall in short times.** -/
theorem wall_hit {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 →
      InClass p α ρ θ P h (Icc 0 S) f f₀ → ∀ a b A M, 0 ≤ a → b ≤ S → b ≤ a + τ → 1 ≤ A → 0 ≤ M →
        (∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) → mirrorNorm p (f a) ≤ ENNReal.ofReal M →
          ∀ᵐ t : ℝ ∂volume, t ∈ Ioc a b → hitFlux (fun w => f t (0, w)) ≤ ε * A + C * M := by
  obtain ⟨B, hB, ℓ, hℓ, C, hC, hgas⟩ := wall_gas hρ hθ h
  have hJ := angMass_nonneg (p - 2)
  have hI := angMass_nonneg p
  obtain ⟨R, hRd⟩ : ∃ R, R = max 1 (4 * angMass (p - 2) / ε) := ⟨_, rfl⟩
  have hR : 1 ≤ R := by rw [hRd]; exact le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hJR : angMass (p - 2) / R ≤ ε / 4 := by
    have h1 : 4 * angMass (p - 2) / ε ≤ R := by rw [hRd]; exact le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hR0]
    linarith
  obtain ⟨β, hβd⟩ : ∃ β, β = ε / (4 * (R ^ 2 * angMass p ^ 2 + 1)) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; positivity
  have hβ1 : R ^ 2 * angMass p ^ 2 * β ≤ ε / 4 := by
    rw [hβd, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge (R / (2 * ℓ))
  obtain ⟨Cr, hCrd⟩ : ∃ Cr, Cr = n * C := ⟨_, rfl⟩
  have hCr : 0 ≤ Cr := by rw [hCrd]; positivity
  obtain ⟨κ₀, hκd⟩ : ∃ κ₀, κ₀ = min 1 (ε / (4 * (5 * R * Cr + 1))) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ₀ := by rw [hκd]; exact lt_min one_pos (by positivity)
  have hκ1 : 5 * R * κ₀ ^ 3 * Cr ≤ ε / 4 := by
    have h1 : κ₀ ≤ 1 := by rw [hκd]; exact min_le_left _ _
    have h2 : κ₀ ≤ ε / (4 * (5 * R * Cr + 1)) := by rw [hκd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : κ₀ ^ 3 ≤ κ₀ := pow_le_of_le_one hκ₀.le h1 (by norm_num)
    have h4 : 0 ≤ 5 * R * Cr := by positivity
    calc 5 * R * κ₀ ^ 3 * Cr = 5 * R * Cr * κ₀ ^ 3 := by ring
      _ ≤ 5 * R * Cr * κ₀ := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ ε / 4 := by linarith
  obtain ⟨ϑ, hϑd⟩ : ∃ ϑ, ϑ = ε * κ₀ * β / (4 * R) := ⟨_, rfl⟩
  have hϑ : 0 < ϑ := by rw [hϑd]; positivity
  have hϑ1 : R * ϑ / (κ₀ * β) = ε / 4 := by rw [hϑd]; field_simp
  obtain ⟨_, _, -, hshort⟩ := wall_collisions hp hρ hθ hh hR
  obtain ⟨δ, hδ, hcoll⟩ := hshort ϑ hϑ
  refine ⟨δ, ⟨hδ.1, hδ.2.le⟩, angMass (p - 2), hJ, ?_⟩
  intro α P S f f₀ hα hf a b A M ha hb hlen hA hM hbd hbM
  rcases lt_or_ge b a with hab | hab
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans_le ht.2) (not_lt.2 hab.le)
  have hA0 : 0 < A := by linarith
  have hI' : ∀ {t : ℝ}, t ∈ Icc a b → t ∈ Icc 0 S := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hmass : ∀ t ∈ Icc a b, (∫⁻ z in Ioc 0 R ×ˢ (univ : Set Vec3), ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal Cr := fun t ht => by
    have hent := wall_entropy_le hp hρ hθ hα hf t (hI' ht)
    have hm : Measurable (f t) := hf.sol.meas.comp (measurable_prodMk_left (x := t))
    have h1 := fill_mass (fill_nonneg hρ hθ (hf.sol.nonneg t (hI' ht))) (hgas (f t) hm (hf.sol.nonneg t (hI' ht)) hent).1 n
    have hRn : R ≤ 2 * ℓ * n := by rw [div_le_iff₀ (by linarith)] at hn; linarith
    calc _ ≤ ∫⁻ z in Ioc 0 (2 * ℓ * n) ×ˢ (univ : Set Vec3), ENNReal.ofReal (f t z) :=
          lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right hRn) le_rfl)
      _ = ∫⁻ z in Ioc 0 (2 * ℓ * n) ×ˢ (univ : Set Vec3), ENNReal.ofReal (fill ρ θ (f t) z) :=
          setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun z hz => by simp only [fill_pos hz.1.1]
      _ ≤ _ := h1.trans (le_of_eq (by rw [hCrd, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]))
  have hc := hcoll α P S f f₀ hα hf a b 0 0 ha hab hb hlen (fun r _ => by simp)
  filter_upwards [hit_split hp hA0.le hM hR0 hf.sol ha hb hbd hbM,
    wall_gain_bound (ℓ := R) hp hA hR0.le hκ₀ hβ hCr hϑ.le (by linarith) (hlen.trans (by linarith [hδ.2])) hf.sol.meas
      (fun t ht => hf.sol.nonneg t (hI' ht)) hbd hc hmass] with t h1 h2 ht
  have h3 := (h1 ht).trans (add_le_add le_rfl (h2 (Ioc_subset_Icc_self ht)))
  have h4 : 0 ≤ (A / R + M) * angMass (p - 2) := by positivity
  have h5 : 0 ≤ A * (R ^ 2 * angMass p ^ 2 * β + R * ϑ / (κ₀ * β) + 5 * R * κ₀ ^ 3 * Cr) := by positivity
  rw [← ENNReal.ofReal_add h4 h5] at h3
  refine ((ENNReal.ofReal_le_ofReal_iff (add_nonneg h4 h5)).1 h3).trans ?_
  have h6 : A / R * angMass (p - 2) ≤ A * (ε / 4) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hJR hA0.le
  have h7 : A * (R ^ 2 * angMass p ^ 2 * β + R * ϑ / (κ₀ * β) + 5 * R * κ₀ ^ 3 * Cr) ≤ A * (ε / 4 + ε / 4 + ε / 4) := by
    rw [hϑ1]; exact mul_le_mul_of_nonneg_left (by linarith) hA0.le
  nlinarith

end DiffusionWaves
