-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.UniformBoundAuxFar

import Mathlib.Tactic

@[expose] public section

/-! # The bound for the flux at the wall by a small part of the norm -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The gain at the wall in the times `(c, d]` before the time `t`. -/
noncomputable def ubGain (R : ℝ) (f : ℝ → Phase → ℝ) (t c d : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in {v : Vec3 | v 0 ∈ Ico (-R) 0}, ∫⁻ r in Ioc c d,
    ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v

theorem ubGain_split {R t a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    ubGain R f t a d ≤ ubGain R f t a c + ubGain R f t c d := by
  have hm : Measurable fun k : Vec3 × ℝ => ENNReal.ofReal (-k.1 0) *
      QplusENN (fun w => f k.2 (-k.1 0 * (t - k.2), w)) (fun w => f k.2 (-k.1 0 * (t - k.2), w)) k.1 := by
    have h1 : Measurable fun k : Vec3 × ℝ => (((k.2, -k.1 0 * (t - k.2)), k.1) : (ℝ × ℝ) × Vec3) := by fun_prop
    have h2 : Measurable fun k : Vec3 × ℝ => ENNReal.ofReal (-k.1 0) := (show Measurable fun k : Vec3 × ℝ => -k.1 0 by fun_prop).ennreal_ofReal
    have h3 := (gainAt_meas hf).comp h1
    exact Measurable.mul h2 h3
  have hm1 : Measurable fun v : Vec3 => ∫⁻ r in Ioc a c, ENNReal.ofReal (-v 0) *
      QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v := hm.lintegral_prod_right'
  unfold ubGain
  rw [← lintegral_add_left hm1]
  refine lintegral_mono fun v => ?_
  rw [← Ioc_union_Ioc_eq_Ioc hac hcd]
  exact lintegral_union_le _ _ _

/-- The mass in bounded intervals. -/
theorem ub_mass {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (X : ℝ) :
    ∃ Cr ≥ (0 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ →
      ∀ t ∈ Icc 0 S, (∫⁻ z in Ioc 0 X ×ˢ (univ : Set Vec3), ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal Cr := by
  obtain ⟨B, hB, ℓ, hℓ, C, hC, hgas⟩ := wall_gas hρ hθ h
  obtain ⟨n, hn⟩ := exists_nat_ge (X / (2 * ℓ))
  refine ⟨n * C, by positivity, fun α P S f f₀ hα hf t ht => ?_⟩
  have hent := wall_entropy_le hp hρ hθ hα hf t ht
  have hm : Measurable (f t) := hf.sol.meas.comp (measurable_prodMk_left (x := t))
  have h1 := fill_mass (fill_nonneg hρ hθ (hf.sol.nonneg t ht)) (hgas (f t) hm (hf.sol.nonneg t ht) hent).1 n
  have hRn : X ≤ 2 * ℓ * n := by rw [div_le_iff₀ (by linarith)] at hn; linarith
  calc _ ≤ ∫⁻ z in Ioc 0 (2 * ℓ * n) ×ˢ (univ : Set Vec3), ENNReal.ofReal (f t z) :=
        lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right hRn) le_rfl)
    _ = ∫⁻ z in Ioc 0 (2 * ℓ * n) ×ˢ (univ : Set Vec3), ENNReal.ofReal (fill ρ θ (f t) z) :=
        setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun z hz => by simp only [fill_pos hz.1.1]
    _ ≤ _ := h1.trans (le_of_eq (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]))

/-- The gain in a short time before the contact. -/
theorem ub_recent {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 →
      InClass p α ρ θ P h (Icc 0 S) f f₀ → ∀ a b A, 0 ≤ a → b ≤ S → b ≤ a + τ → 1 ≤ A →
        (∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) →
          ∀ᵐ t : ℝ ∂volume, t ∈ Icc a b → ubGain R f t a t ≤ ENNReal.ofReal (ε * A) := by
  have hI := angMass_nonneg p
  have hR0 : 0 < R := by linarith
  obtain ⟨β, hβd⟩ : ∃ β, β = ε / (4 * (R ^ 2 * angMass p ^ 2 + 1)) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; positivity
  have hβ1 : R ^ 2 * angMass p ^ 2 * β ≤ ε / 4 := by
    rw [hβd, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Cr, hCr, hmass⟩ := ub_mass (h := h) hp hρ hθ R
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
  refine ⟨δ, ⟨hδ.1, hδ.2.le⟩, ?_⟩
  intro α P S f f₀ hα hf a b A ha hb hlen hA hbd
  rcases lt_or_ge b a with hab | hab
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hab)
  have hA0 : 0 < A := by linarith
  have hI' : ∀ {t : ℝ}, t ∈ Icc a b → t ∈ Icc 0 S := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hc := hcoll α P S f f₀ hα hf a b 0 0 ha hab hb hlen (fun r _ => by simp)
  filter_upwards [wall_gain_bound (ℓ := R) hp hA hR0.le hκ₀ hβ hCr hϑ.le (by linarith) (hlen.trans (by linarith [hδ.2])) hf.sol.meas
      (fun t ht => hf.sol.nonneg t (hI' ht)) hbd hc (fun t ht => hmass α P S f f₀ hα hf t (hI' ht))] with t h2 ht
  refine (h2 ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have h7 : A * (R ^ 2 * angMass p ^ 2 * β + R * ϑ / (κ₀ * β) + 5 * R * κ₀ ^ 3 * Cr) ≤ A * (ε / 4 + ε / 4 + ε / 4) := by
    rw [hϑ1]; exact mul_le_mul_of_nonneg_left (by linarith) hA0.le
  nlinarith

/-- The gain before a short time interval. -/
theorem ub_early {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) {R ε s₁ D : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hs₁ : 0 < s₁) (hD : 1 ≤ D) :
    ∃ C' ≥ (0 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 →
      InClass p α ρ θ P h (Icc 0 S) f f₀ → ∀ a b c A, 0 ≤ a → b ≤ S → b ≤ a + D → 1 ≤ A →
        (∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) →
          ∀ᵐ t : ℝ ∂volume, t ∈ Icc (c + s₁) b → a ≤ c → ubGain R f t a c ≤ ENNReal.ofReal (ε * A + C') := by
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by linarith
  have hX : 1 ≤ R * D := one_le_mul_of_one_le_of_one_le hR hD
  obtain ⟨Cr, hCr, hmass⟩ := ub_mass (h := h) hp hρ hθ (R * D)
  obtain ⟨Cc, hCc, hcoll, -⟩ := wall_collisions hp hρ hθ hh hX
  obtain ⟨κ₀, hκd⟩ : ∃ κ₀, κ₀ = min 1 (ε / (R * s₁⁻¹ * 5 * (Cr * D) + 1)) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ₀ := by rw [hκd]; exact lt_min one_pos (by positivity)
  have hκ1 : R * s₁⁻¹ * 5 * (Cr * D) * κ₀ ^ 3 ≤ ε := by
    have h1 : κ₀ ≤ 1 := by rw [hκd]; exact min_le_left _ _
    have h2 : κ₀ ≤ ε / (R * s₁⁻¹ * 5 * (Cr * D) + 1) := by rw [hκd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : κ₀ ^ 3 ≤ κ₀ := pow_le_of_le_one hκ₀.le h1 (by norm_num)
    have h4 : 0 ≤ R * s₁⁻¹ * 5 * (Cr * D) := by positivity
    calc _ ≤ R * s₁⁻¹ * 5 * (Cr * D) * κ₀ := mul_le_mul_of_nonneg_left h3 h4
      _ ≤ ε := by linarith
  have hCc0 : 0 ≤ Cc := by linarith
  refine ⟨R * s₁⁻¹ * (κ₀⁻¹ * (Cc * (1 + D))), by positivity, ?_⟩
  intro α P S f f₀ hα hf a b c A ha hb hlen hA hbd
  rcases lt_or_ge b (c + s₁) with hcb | hcb
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hcb)
  rcases lt_or_ge c a with hac | hac
  · exact Eventually.of_forall fun t ht h => absurd h (not_le.2 hac)
  have hab : a ≤ b := by linarith
  have hA0 : 0 < A := by linarith
  have hI' : ∀ {t : ℝ}, t ∈ Icc a b → t ∈ Icc 0 S := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hc := ((hcoll α P S f f₀ hα hf a b ha hab hb).2 0 0 (fun r _ => by simp)).1.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (show 1 + (b - a) ≤ 1 + D by linarith) hCc0))
  filter_upwards [ub_early_bound (ℓ := R * D) (X := R * D) hp hA hR0.le hκ₀ hs₁ hCr (by positivity) hD0.le le_rfl (by linarith) hlen hcb hf.sol.meas
      (fun t ht => hf.sol.nonneg t (hI' ht)) hbd hc (fun t ht => hmass α P S f f₀ hα hf t (hI' ht))] with t h2 ht _
  refine (h2 ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have h7 := mul_le_mul_of_nonneg_left hκ1 hA0.le
  calc _ = A * (R * s₁⁻¹ * 5 * (Cr * D) * κ₀ ^ 3) + R * s₁⁻¹ * (κ₀⁻¹ * (Cc * (1 + D))) := by ring
    _ ≤ _ := by linarith

/-- **The flux at the wall after a long time.** -/
theorem ub_hit {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ m ≥ (1 : ℝ), ∀ T > (0 : ℝ), ∀ D ≥ (1 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 →
      InClass p α ρ θ P h (Icc 0 S) f f₀ → ∀ a b A, 0 ≤ a → b ≤ S → b ≤ a + D → 1 ≤ A →
        (∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) →
        (∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (a + T) b, (∀ r ∈ Icc a t, 0 ≤ z.1 + r * z.2 0) →
          IntervalIntegrable (fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) volume a t ∧
            m ≤ ∫ q in a..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) →
          ∀ᵐ t : ℝ ∂volume, t ∈ Icc (a + T) b → hitFlux (fun w => f t (0, w)) ≤ ε * A + C' := by
  have hJ := angMass_nonneg (p - 2)
  obtain ⟨R, hRd⟩ : ∃ R, R = max 1 (4 * angMass (p - 2) / ε) := ⟨_, rfl⟩
  have hR : 1 ≤ R := by rw [hRd]; exact le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hJR : angMass (p - 2) / R ≤ ε / 4 := by
    have h1 : 4 * angMass (p - 2) / ε ≤ R := by rw [hRd]; exact le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hR0]
    linarith
  obtain ⟨ε₁, hε₁d⟩ : ∃ ε₁, ε₁ = ε / (4 * (angMass (p - 2) + 1)) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁d]; positivity
  have hε₁J : ε₁ * angMass (p - 2) ≤ ε / 4 := by
    rw [hε₁d, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨τ₀, hτ₀, hrec⟩ := ub_recent hp hρ hθ hh hR (show 0 < ε / 4 by positivity)
  refine ⟨max 1 (1 / ε₁), le_max_left _ _, fun T hT D hD => ?_⟩
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = min τ₀ T := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτd]; exact lt_min hτ₀.1 hT
  have hττ : τ ≤ τ₀ := by rw [hτd]; exact min_le_left _ _
  have hτT : τ ≤ T := by rw [hτd]; exact min_le_right _ _
  obtain ⟨C', hC', hearly⟩ := ub_early hp hρ hθ hh hR (show 0 < ε / 4 by positivity) (half_pos hτ) hD
  refine ⟨C', hC', ?_⟩
  intro α P S f f₀ hα hf a b A ha hb hlen hA hbd hloss
  have hA0 : 0 < A := by linarith
  have hpath := ub_path_loss hA0.le hε₁ (le_max_right 1 (1 / ε₁)) hT hf.sol ha hb hbd hloss
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → ℝ, c = fun k : ℕ => a + (k : ℝ) * (τ / 2) := ⟨_, rfl⟩
  have hca : ∀ k, a ≤ c k := fun k => by rw [hcd]; simp only; have := k.cast_nonneg (α := ℝ); nlinarith
  have h1 : ∀ᵐ t : ℝ ∂volume, ∀ k : ℕ, t ∈ Icc (c k) (min (c k + τ) b) → ubGain R f t (c k) t ≤ ENNReal.ofReal (ε / 4 * A) :=
    ae_all_iff.2 fun k => hrec α P S f f₀ hα hf (c k) (min (c k + τ) b) A (ha.trans (hca k)) ((min_le_right _ _).trans hb)
      ((min_le_left _ _).trans (by linarith)) hA fun t ht => hbd t ⟨(hca k).trans ht.1, ht.2.trans (min_le_right _ _)⟩
  have h2 : ∀ᵐ t : ℝ ∂volume, ∀ k : ℕ, t ∈ Icc (c k + τ / 2) b → a ≤ c k → ubGain R f t a (c k) ≤ ENNReal.ofReal (ε / 4 * A + C') :=
    ae_all_iff.2 fun k => hearly α P S f f₀ hα hf a b (c k) A ha hb hlen hA hbd
  filter_upwards [ub_hit_split hp hA0.le (by positivity) hR0 hT hf.sol ha hb hpath, h1, h2] with t h3 h4 h5 ht
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, c k + τ / 2 ≤ t ∧ t ≤ c k + τ := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(t - a) / (τ / 2)⌋₊ := ⟨_, rfl⟩
    have hq : 1 ≤ (t - a) / (τ / 2) := by rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
    have hj1 : 1 ≤ j := by rw [hj]; exact (Nat.one_le_floor_iff _).2 hq
    have hj2 : (j : ℝ) ≤ (t - a) / (τ / 2) := by rw [hj]; exact Nat.floor_le (by linarith)
    have hj3 : (t - a) / (τ / 2) < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at hj2
    rw [div_lt_iff₀ (by positivity)] at hj3
    refine ⟨j - 1, ?_, ?_⟩ <;> rw [hcd] <;> simp only <;> push_cast [hj1] <;> nlinarith
  have h6 := h4 k ⟨by linarith, le_min hk2 ht.2⟩
  have h7 := h5 k ⟨hk1, ht.2⟩ (hca k)
  have h8 := (h3 ht).trans (add_le_add le_rfl ((ubGain_split (R := R) (t := t) (hca k) (show c k ≤ t by linarith) hf.sol.meas).trans (add_le_add h7 h6)))
  have h9 : 0 ≤ (A / R + ε₁ * A) * angMass (p - 2) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add h9 (by positivity)] at h8
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h8).trans ?_
  have h10 : A / R * angMass (p - 2) ≤ A * (ε / 4) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hJR hA0.le
  have h11 := mul_le_mul_of_nonneg_left hε₁J hA0.le
  nlinarith

end DiffusionWaves
