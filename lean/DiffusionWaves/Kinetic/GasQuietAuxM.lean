-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietDefs

public import DiffusionWaves.Kinetic.Splitting

public import DiffusionWaves.Kinetic.Energy

public import DiffusionWaves.Kinetic.GasQuietAuxI

public import DiffusionWaves.Kinetic.GasQuietAuxL

import DiffusionWaves.Line.Unit

import Mathlib.Tactic

@[expose] public section

/-!
# A gas that stays near `M` for a long time
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A real integral of a square from the integral in `[0, ∞]`. -/
private lemma sq_real {k : ℝ → ℝ → ℝ} {s z : ℝ} {Q : ℝ≥0∞} (hQ : Q ≠ ⊤) (hz : 0 ≤ z) (h : (∫⁻ y, ENNReal.ofReal (k s y ^ 2)) ≤ Q * ENNReal.ofReal z) :
    sq k s ≤ Q.toReal * z := by
  refine GQ.int_of_lint (fun y => sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg hz) ?_
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hQ]

private lemma sq_nn (k : ℝ → ℝ → ℝ) (s : ℝ) : 0 ≤ sq k s := integral_nonneg fun _ => sq_nonneg _

/-- The bounds of `QuietFlow` from the bounds at each time. -/
private lemma quiet_real {P : FluidPar} {F : Flow} {J : Set ℝ} (hs : F.Solves P J) {q Λ ε t L A : ℝ} {Q : ℝ≥0∞} (hq : q = Q.toReal) (hQ : Q ≠ ⊤) (hε : 0 < ε)
    (hΛ : 1 ≤ Λ) (hL : L = Λ * (ε ^ 2)⁻¹) (hJ : ∀ s ∈ Icc (t - L / 2) t, s ∈ J) (hU : ∀ s ∈ Icc (t - L / 2) t, ∀ y, F.absU s y ≤ A * ε)
    (h1 : ∀ s ∈ Icc (t - L / 2) t, sq (F.absDU 1) s ≤ q * ε ^ 2) (h2 : ∀ s ∈ Icc (t - L / 2) t, sq (F.absDU 2) s ≤ q * ε ^ 4)
    (h3 : ∀ s ∈ Icc (t - L / 2) t, sq (F.absDU 3) s ≤ q * ε ^ 4) (h0 : ∀ s ∈ Icc (t - L / 2) t, sq (F.absDR 0) s ≤ q * ε ^ 4)
    (hI : (∫⁻ r in Icc (t - L / 2) t, ((∫⁻ y, ENNReal.ofReal (F.absDU 3 r y ^ 2)) + ∫⁻ y, ENNReal.ofReal (F.absDR 2 r y ^ 2))) ≤ Q * ENNReal.ofReal (ε ^ 4)) :
    (∀ s ∈ Icc (t - L / 2) t, ∀ y, F.absU s y ≤ A * ε ∧ F.absDU 1 s y ≤ (50 * q + 1) * ε ^ (3 / 2 : ℝ)) ∧
    (∀ s ∈ Icc (t - L / 2) t, sq (F.absDU 1) s ≤ q * ε ^ 2 ∧ sq (F.absDU 2) s + sq (F.absDU 3) s + sq (F.absDR 0) s ≤ 3 * q * ε ^ 4) ∧
    (∫ s in (t - L / 2)..t, (sq (F.absDU 3) s + sq (F.absDR 2) s)) ≤ q * ε ^ 4 ∧
    (∫ s in (t - L / 2)..t, sq (F.absDR 1) s) ≤ 24 * q * Λ ^ (1 / 2 : ℝ) * ε ^ 3 := by
  have q0 : 0 ≤ q := by rw [hq]; exact ENNReal.toReal_nonneg
  have e4 : 0 < ε ^ 4 := by positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  have le : t - L / 2 ≤ t := by linarith
  have rQ : ENNReal.ofReal (q * ε ^ 4) = Q * ENNReal.ofReal (ε ^ 4) := by rw [ENNReal.ofReal_mul q0, hq, ENNReal.ofReal_toReal hQ]
  refine ⟨fun s hs' y => ⟨hU s hs' y, ?_⟩, fun s hs' => ⟨h1 s hs', by linarith [h2 s hs', h3 s hs', h0 s hs']⟩, ?_, ?_⟩
  · have b1 := GQ.flow_sup hs (hJ s hs') hε y
    have b2 : F.absDU 1 s y ^ 2 ≤ 50 * q * ε ^ 3 := by
      calc _ ≤ 25 * (ε * (q * ε ^ 2) + ε⁻¹ * (q * ε ^ 4)) := b1.trans (by gcongr; exacts [h1 s hs', h2 s hs'])
        _ = _ := by field_simp; ring
    have b3 : (ε ^ (3 / 2 : ℝ)) ^ 2 = ε ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_natCast]; norm_num
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, b3]
    refine b2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  · rw [intervalIntegral.integral_of_le le]
    refine GQ.int_of_lint (fun s => add_nonneg (sq_nn _ _) (sq_nn _ _)) (by positivity) ?_
    rw [rQ]
    refine le_trans ?_ hI
    rw [restrict_Ioc_eq_restrict_Icc]
    refine lintegral_mono fun s => ?_
    rw [ENNReal.ofReal_add (sq_nn _ _) (sq_nn _ _)]
    exact add_le_add (GQ.ofReal_int_le _) (GQ.ofReal_int_le _)
  · obtain ⟨R, hR⟩ : ∃ R, R = Λ ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; positivity
    have hR2 : R ^ 2 = Λ := by rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← hR, intervalIntegral.integral_of_le le]
    refine GQ.int_of_lint (fun s => sq_nn _ _) (by positivity) ?_
    have hδ : 0 < ε / R := by positivity
    have p1 : ∀ s ∈ Icc (t - L / 2) t, ENNReal.ofReal (sq (F.absDR 1) s) ≤ ENNReal.ofReal (16 * (ε / R * (q * ε ^ 4))) +
        ENNReal.ofReal (16 * (ε / R)⁻¹) * ((∫⁻ y, ENNReal.ofReal (F.absDU 3 s y ^ 2)) + ∫⁻ y, ENNReal.ofReal (F.absDR 2 s y ^ 2)) := fun s hs' => by
      have b1 : sq (F.absDR 1) s ≤ 16 * (ε / R * (q * ε ^ 4)) + 16 * (ε / R)⁻¹ * sq (F.absDR 2) s := by
        calc _ ≤ 16 * (ε / R * (q * ε ^ 4) + (ε / R)⁻¹ * sq (F.absDR 2) s) := (GQ.flow_mid hs (hJ s hs') hδ).trans (by gcongr; exact h0 s hs')
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal b1).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (sq_nn _ _)), ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (ε / R)⁻¹)]
      gcongr
      exact (GQ.ofReal_int_le _).trans le_add_self
    rw [restrict_Ioc_eq_restrict_Icc]
    refine (setLIntegral_mono' measurableSet_Icc p1).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (16 * (ε / R * (q * ε ^ 4))) * ENNReal.ofReal (t - (t - L / 2)) + ENNReal.ofReal (16 * (ε / R)⁻¹) * ENNReal.ofReal (q * ε ^ 4) := by
          rw [rQ]; gcongr
      _ = ENNReal.ofReal (16 * (ε / R * (q * ε ^ 4)) * (t - (t - L / 2)) + 16 * (ε / R)⁻¹ * (q * ε ^ 4)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith)) (by positivity)]
      _ = _ := by
          congr 1
          rw [hL, ← hR2]
          field_simp
          ring

set_option maxHeartbeats 1000000 in
/-- The bounds of `QuietFlow` for a gas. -/
theorem gas_quiet_main (H : CitedInputs) {p P h ts : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hts : 1 ≤ ts) {V : FluidPar} (hV : IsGasPar V) :
    ∃ C ≥ (1 : ℝ), ∃ T₁ ≥ ts, ∀ Λ ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ T ≥ T₁, ∀ t : ℝ, T ≤ t - Λ * ε ^ (-2 : ℝ) → Λ * ε ^ (-2 : ℝ) ≤ t / 4 →
          (∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ)) t, phaseNorm p (fun z => f s z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (2 * ε)) →
            QuietFlow V C T Λ ε t (gasFlow V ts f) := by
  obtain ⟨γ, hγ, C₀, hC₀, εa, hεa, hsplit⟩ := split_exists H hp hP hh.le
  obtain ⟨cm, hcm, hen⟩ := energy_bounds H hp hP hh.le hγ hC₀
  obtain ⟨CE, hCE, εe, hεe, hen'⟩ := hen cm ⟨hcm.1, le_rfl⟩
  obtain ⟨Ks, hKs, es, hes, hst⟩ := stays_near H hp one_pos one_pos
  obtain ⟨κm, hκm, hsz⟩ := FT.mm_size hp
  obtain ⟨I, hI, hvs⟩ := FT.vsq_dc
  have hC0 : 0 < C₀ := by linarith
  have hKs0 : 0 < Ks := by linarith
  have hI0 : 0 < I := by linarith
  have hκm0 : 0 < κm := by linarith
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = (κm + C₀ + I * C₀) * (Ks * 2) := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκd]; positivity
  obtain ⟨Q, hQ, δ, hδ, hmain⟩ := GQ.quiet_main H hp hV (γ := γ) (C₀ := C₀) (CE := CE) (c₂ := cm) (κ := κ) hγ.1 hC0.le hCE hcm.1 hκ
  obtain ⟨q, hq⟩ : ∃ q, q = Q.toReal := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact ENNReal.toReal_nonneg
  have hcq := FB.cq_nonneg p
  obtain ⟨m, hm⟩ : ∃ m, m = min (min εa εe) (1 / (50 * (FB.cq p + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min (lt_min hεa.1 hεe.1) (by positivity)
  refine ⟨1 + 540 * κ + 50 * q, by nlinarith, ts, le_rfl, fun Λ hΛ => ⟨min (1 / 2) (min (m / (Ks * 2)) (min (es / 2) δ)), ⟨?_, ?_⟩, ?_⟩⟩
  · exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by linarith [hes.1]) hδ))
  · exact (min_le_left _ _).trans_lt (by norm_num)
  intro f f₀ hf h0 he ε hε T hT t hTt hΛt hdist
  have hε0 := hε.1
  have a1 : ε < 1 / 2 := hε.2.trans_le (min_le_left _ _)
  have a2 : Ks * (2 * ε) ≤ m := by
    have h1 : ε ≤ m / (Ks * 2) := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have a3 : 2 * ε ≤ es := by linarith [hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have a4 : ε ≤ δ := hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨L, hLd⟩ : ∃ L, L = Λ * ε ^ (-2 : ℝ) := ⟨_, rfl⟩
  have hL : L = Λ * (ε ^ 2)⁻¹ := by rw [hLd, Real.rpow_neg hε0.le, Real.rpow_two]
  rw [← hLd] at hTt hΛt hdist
  have hLe : 1 ≤ L * ε ^ 2 := by rw [hL]; field_simp; exact hΛ
  have e14 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hL4 : 4 ≤ L := by
    by_contra h
    push_neg at h
    have h2 : L * ε ^ 2 < 4 * ε ^ 2 := by gcongr
    linarith
  obtain ⟨a, had⟩ : ∃ a, a = t - L := ⟨_, rfl⟩
  rw [← had] at hTt hdist
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨ε', hε'd⟩ : ∃ ε', ε' = Ks * (2 * ε) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'd]; positivity
  have b1 : ε' ≤ m := by rw [hε'd]; exact a2
  have b2 : ε' ≤ εa := b1.trans (by rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _))
  have b3 : ε' ≤ εe := b1.trans (by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _))
  have b4 : FB.cq p * ε' ≤ 1 / 50 := by
    have h1 : ε' ≤ 1 / (50 * (FB.cq p + 1)) := b1.trans (by rw [hm]; exact min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hab : a < t + 1 := by linarith
  -- the distance in the longer interval
  have near : ∀ r ∈ Ico a (t + 1), phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε' := fun r hr => by
    rcases le_total r t with h | h
    · refine (hdist r ⟨hr.1, h⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hε'd]; nlinarith
    · rw [hε'd]
      exact hst f f₀ hf t (by linarith) (2 * ε) (by linarith) a3 (hdist t ⟨by linarith, le_rfl⟩) r ⟨h, hr.2.le⟩
  obtain ⟨d₁, g, s, hS⟩ := hsplit ε' ⟨hε'0, b2⟩ a (t + 1) f f₀ ha0 hab hf h0 he near
  have hE := hen' ε' ⟨hε'0, b3⟩ a (t + 1) f f₀ d₁ g s ha0 hab hf h0 he near hS
  have hG : FB.Gs p ε' a (t + 1) f f₀ := ⟨hp, ha0, by linarith, hε'0.le, hf, near⟩
  have hTT : t ∈ Ico a (t + 1) := ⟨by linarith, by linarith⟩
  have kε : κ * ε = (κm + C₀ + I * C₀) * ε' := by rw [hκd, hε'd]; ring
  have k1 : κm * ε' ≤ κ * ε := by rw [kε]; exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hI0 hC0]) hε'0.le
  have k2 : C₀ * ε' ≤ κ * ε := by rw [kε]; exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hI0 hC0]) hε'0.le
  have k3 : I * (C₀ * ε') ≤ κ * ε := by rw [kε, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hε'0.le
  have hDc : ∀ r ∈ Icc a t, ∀ y, FB.Dc (C₀ * ε') (FB.Dg a t g 0 r y) := fun r hr y =>
    FB.Dg_zero_dc hS hTT (t₁ := a) (by positivity) (fun r' hr' x v => hS.g_sup r' ⟨hr'.1, hr'.2.trans_lt hTT.2⟩ x v) hr.1 y
  have hv : ∀ r ∈ Icc a t, ∀ x, vsq 1 (g r x) ≤ (κ * ε) ^ 2 := fun r hr x => by
    have h1 := hDc r hr x
    rw [FB.Dg_mem hr] at h1
    exact (hvs _ _ h1).trans (pow_le_pow_left₀ (by positivity) k3 2)
  have hmm : ∀ r ∈ Icc (a + 1) t, ∀ k x, |FB.mm a (t + 1) f k r x| ≤ κ * ε ∧ |(dy^[1] (FB.mm a (t + 1) f k)) r x| ≤ κ * ε := fun r hr k x => by
    have h1 := hsz hG r ε' hε'0.le (fun r' hr' => near r' ⟨by linarith [hr.1, hr'.1], by linarith [hr.2, hr'.2]⟩) k x
    exact ⟨h1.1.trans k1, h1.2.trans k1⟩
  obtain ⟨hsol, hat, hint⟩ := hmain hG hS ⟨hE.1, hE.2.1, hE.2.2⟩ b4 hTT ε ⟨hε0, by linarith⟩ a4 L (by rw [had]; ring) hLe hv
    (fun r hr y => (hDc r hr y).mono k2) hmm
  have eh : a + L / 2 = t - L / 2 := by rw [had]; ring
  rw [eh] at hat hint
  have e2 : 0 ≤ ε ^ 2 := by positivity
  have e4 : 0 ≤ ε ^ 4 := by positivity
  obtain ⟨c1, c2, c3, c4⟩ := quiet_real hsol (A := 540 * κ) hq hQ hε0 hΛ hL (fun r hr => (hat r hr).1) (fun r hr y => by
      rw [mul_assoc]; exact (hat r hr).2.1 y) (fun r hr => by rw [hq]; exact sq_real hQ e2 (hat r hr).2.2.1)
    (fun r hr => by rw [hq]; exact sq_real hQ e4 (hat r hr).2.2.2.1) (fun r hr => by rw [hq]; exact sq_real hQ e4 (hat r hr).2.2.2.2.1)
    (fun r hr => by rw [hq]; exact sq_real hQ e4 (hat r hr).2.2.2.2.2) hint
  -- the zero of the mass coordinate
  have sU : ∀ j r, sq ((gasFlow V ts f).absDU j) r = sq ((gasFlow V (a + 1) f).absDU j) r := fun j r => by
    obtain ⟨c, -, h1, -⟩ := GQ.gas_shift V ts (a + 1) f r
    exact GQ.sq_shift (h1 j)
  have sR : ∀ j r, sq ((gasFlow V ts f).absDR j) r = sq ((gasFlow V (a + 1) f).absDR j) r := fun j r => by
    obtain ⟨c, -, -, h1⟩ := GQ.gas_shift V ts (a + 1) f r
    exact GQ.sq_shift (h1 j)
  have x32 : 0 ≤ ε ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε0.le _
  have xL : 0 ≤ Λ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨by rw [← hLd, ← had]; exact hTt, ?_, ?_, ?_, ?_⟩
  · rw [← hLd]
    intro r hr y
    obtain ⟨c, h1, h2, -⟩ := GQ.gas_shift V ts (a + 1) f r
    rw [h1, h2]
    obtain ⟨d1, d2⟩ := c1 r hr (y + c)
    exact ⟨d1.trans (mul_le_mul_of_nonneg_right (by linarith) hε0.le), d2.trans (mul_le_mul_of_nonneg_right (by linarith) x32)⟩
  · rw [← hLd]
    intro r hr
    rw [sU, sU, sU, sR]
    obtain ⟨d1, d2⟩ := c2 r hr
    exact ⟨d1.trans (mul_le_mul_of_nonneg_right (by linarith) e2), d2.trans (mul_le_mul_of_nonneg_right (by linarith) e4)⟩
  · rw [← hLd]
    simp only [sU, sR]
    exact c3.trans (mul_le_mul_of_nonneg_right (by linarith) e4)
  · rw [← hLd]
    simp only [sR]
    refine c4.trans ?_
    gcongr
    linarith

end DiffusionWaves
