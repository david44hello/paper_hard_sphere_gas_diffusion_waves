-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Growth

public import DiffusionWaves.Wall.UniformBoundAuxDefs

import Mathlib.Tactic

@[expose] public section

/-! # The gain and the loss on one piece of a path above the wall -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

/-- The flux of the packet along the paths above the wall in a long time. -/
theorem ub_packet_flux {p α ρ θ S η R B L ℓ C d D a b : ℝ} (hD : 1 ≤ D) (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hℓ : 1 ≤ ℓ) (hC : 1 ≤ C) (hd : 0 < d)
    (hparam : ∀ (B : ℝ) (v w : Vec3) (g : Vec3 → ℝ), 0 ≤ g w →
      (1 + |w 0 - v 0|) * packet η R B L v g w ≤
        (d / C) * (if R ≤ ang v then ang w ^ 2 * g w else (L + ‖w‖ ^ 2) * max (g w - tailGauss B L w) 0))
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S) (hlen : b ≤ a + D)
    (he : ∀ s ∈ Icc 0 S, ∀ x, (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * fill ρ θ (f s) z)) ≤ ENNReal.ofReal C)
    (ht : ∀ s ∈ Icc 0 S, (∫⁻ z : Phase, ENNReal.ofReal ((L + ‖z.2‖ ^ 2) * max (fill ρ θ (f s) z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C)
    (himb : ∀ s t x u, a ≤ s → s ≤ t → t ≤ b → (∀ r ∈ Icc s t, 0 ≤ x + u * r) → stripImbalance ℓ 0 f s t x u ≤ ENNReal.ofReal d)
    (z : Phase) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hpath : ∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) :
    (∫⁻ r in Icc s t, ENNReal.ofReal (packetFlux η R B L z.2 (fun w => f r (z.1 + r * z.2 0, w)))) ≤ ENNReal.ofReal ((D + 3) * d) := by
  obtain ⟨F, hFd⟩ : ∃ F, F = packetField η R B L f z.2 := ⟨_, rfl⟩
  have hFm : Measurable (Function.uncurry F) := by rw [hFd]; exact packetField_slice_meas hf.meas z.2
  have hF0 : ∀ r y, 0 ≤ F r y := fun r y => by rw [hFd]; exact packet_nonneg _ _ _ _ _ _ _
  have hflux := wall_flux (T := S) (L := 2 * ℓ) (by linarith) hFm (packetSource_meas (η := η) (R := R) (B := B) (L := L) hf.meas z.2)
    (fun r _ y => hF0 r y) (by rw [hFd]; exact packet_wallMild hf z.2) (z.2 0) z.1 s t (ha.trans hs) hst (htb.trans hb) hpath
  have hmoment : ∀ r ∈ Icc s t, (∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal ((1 + |y.2 0 - z.2 0|) * F r y)) ≤ ENNReal.ofReal d := fun r hr => by
    have hrS : r ∈ Icc 0 S := ⟨ha.trans (hs.trans hr.1), hr.2.trans (htb.trans hb)⟩
    have h1 := packet_moment (B := B) hC hd hparam (fill_nonneg hρ hθ (hf.nonneg r hrS)) (he r hrS) (ht r hrS) z.2 (z.1 + z.2 0 * r)
    refine le_trans (lintegral_mono_ae ?_) h1
    have hne : ∀ᵐ y : Phase ∂volume, y.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae ae_space_ne
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with y hy hyI
    have hy1 : 0 < y.1 := lt_of_le_of_ne ((hpath r hr).trans hyI.1.1) (Ne.symm hy)
    have h2 : (fun w => fill ρ θ (f r) (y.1, w)) = fun w => f r (y.1, w) := funext fun w => fill_pos hy1
    rw [h2, hFd]
    exact le_rfl
  have hmass : ∀ r ∈ Icc s t, (∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r y)) ≤ ENNReal.ofReal d :=
    fun r hr => le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (hF0 _ _) (by linarith [abs_nonneg (y.2 0 - z.2 0)]))) (hmoment r hr)
  have hmean : (∫⁻ r in Icc s t, ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (|y.2 0 - z.2 0| * F r y)) ≤ ENNReal.ofReal d * ENNReal.ofReal D := by
    calc _ ≤ ∫⁻ _r in Icc s t, ENNReal.ofReal d := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) (hmoment r hr)
          exact mul_le_mul_of_nonneg_right (by linarith) (hF0 _ _)
      _ ≤ _ := by
          rw [setLIntegral_const, Real.volume_Icc]
          gcongr
          linarith
  have hsource := (packetSource_strip (η := η) (R := R) (B := B) (L := L) (ℓ := ℓ) hp hf z.2 (ha.trans hs) (htb.trans hb) hpath).trans
    (himb s t z.1 (z.2 0) hs hst htb hpath)
  have hsum := flux_arithmetic (ℓ := ℓ) hd hD hℓ hmean (le_refl (ENNReal.ofReal d)) hsource
  refine le_trans ?_ (hflux.trans (le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hsum))
  · refine lintegral_mono fun r => ?_
    have hx : z.1 + r * z.2 0 = z.1 + z.2 0 * r := by ring
    dsimp only
    rw [hx, hFd]
    exact ofReal_integral_le fun w => mul_nonneg (abs_nonneg _) (packet_nonneg _ _ _ _ _ _ _)
  · rw [two_mul (ENNReal.ofReal d)]
    exact add_le_add (hmass s ⟨le_rfl, hst⟩) (hmass t ⟨hst, le_rfl⟩)

/-- One piece of a path above the wall, with the loss. -/
theorem ub_leg_piece {p α ρ θ S η Cp R B Λ ε K A U D C₂ s t : ℝ} (hCp : 0 < Cp) (hε : 0 < ε) (hK : 1 ≤ K) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hbudget : (A * Cp + K) * U + (ε * A + K) * D ≤ C₂)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ S) (hlen : t ≤ s + D) (z : Phase)
    (hmild : ∀ r ∈ Icc s t, IntervalIntegrable (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) volume s r ∧
      f r (z.1 + r * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) + ∫ r in s..r, Q (fun w => f r (z.1 + r * z.2 0, w)) z.2)
    (hgain : ∀ᵐ r ∂volume.restrict (Ioc s t),
      ang z.2 ^ p * Qplus (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 ≤
        (1 - η) * A * nu (fun w => f r (z.1 + r * z.2 0, w)) z.2 +
          ((A * Cp + K) * packetFlux η R B Λ z.2 (fun w => f r (z.1 + r * z.2 0, w)) + (ε * A + K)))
    (hflux : ∀ u ∈ Icc s t, (∫⁻ r in Icc u t, ENNReal.ofReal (packetFlux η R B Λ z.2 (fun w => f r (z.1 + r * z.2 0, w)))) ≤ ENNReal.ofReal U)
    (hnu : IntervalIntegrable (fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) volume s t) :
    ContinuousOn (fun r => ang z.2 ^ p * f r (z.1 + r * z.2 0, z.2)) (Icc s t) ∧
    ∀ u ∈ Icc s t, ∀ c : ℝ, (∀ r ∈ Icc u t, (1 - η) * A + c ≤ ang z.2 ^ p * f r (z.1 + r * z.2 0, z.2)) →
      ang z.2 ^ p * f t (z.1 + t * z.2 0, z.2) + c * (∫ q in u..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) ≤
        ang z.2 ^ p * f u (z.1 + u * z.2 0, z.2) + C₂ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, d = fun r => packetFlux η R B Λ z.2 (fun w => f r (z.1 + r * z.2 0, w)) := ⟨_, rfl⟩
  have hgm : Measurable (Function.uncurry fun (r : ℝ) (w : Vec3) => f r (z.1 + r * z.2 0, w)) :=
    hf.meas.comp (measurable_fst.prodMk ((by fun_prop : Measurable (fun k : ℝ × Vec3 => z.1 + k.1 * z.2 0)).prodMk measurable_snd))
  have hdm : Measurable d := by
    rw [hd]; exact packet_flux_measurable (v := fun _ : ℝ => z.2) measurable_const hgm
  have hd0 : ∀ r, 0 ≤ d r := fun r => by rw [hd]; exact packetFlux_nonneg _ _ _ _ _ _
  obtain ⟨h1, h2, h3⟩ := path_primitive (t₀ := s) (a := s) (b := t) le_rfl hst (ang z.2 ^ p)
    (u := fun r => f r (z.1 + r * z.2 0, z.2)) (q := fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) hmild
  refine ⟨h1, fun u hu c hc => ?_⟩
  have hsub : Ioc u t ⊆ Ioc s t := Ioc_subset_Ioc_left hu.1
  obtain ⟨hei, -, he⟩ := error_integral (D := D) (U := U) (A := A) (Cp := Cp) (K := K) (ε := ε) hu.2 (by linarith [hu.1]) hU hA hCp hK hε hdm hd0
    (by rw [hd]; exact hflux u hu)
  have hNi : IntegrableOn N (Ioc u t) volume := by
    rw [hN]; exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hnu).mono_set hsub
  have h4 : (∫ r in Ioc u t, ang z.2 ^ p * Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) ≤
      ∫ r in Ioc u t, (((A * Cp + K) * d r + (ε * A + K)) - c * N r) := by
    refine integral_mono_ae (h2.mono_set hsub) (hei.sub (hNi.const_mul c)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgain, ae_restrict_mem measurableSet_Ioc] with r hr hrI
    have hrS : r ∈ Icc 0 S := ⟨hs.trans (hu.1.trans hrI.1.le), hrI.2.trans ht⟩
    have hn : 0 ≤ N r := by rw [hN]; exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg r hrS _)
    have h5 := mul_le_mul_of_nonneg_right (hc r ⟨hrI.1.le, hrI.2⟩) hn
    have h6 : Q (fun w => f r (z.1 + r * z.2 0, w)) z.2 = Qplus (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 -
        f r (z.1 + r * z.2 0, z.2) * N r := by rw [hN]; rfl
    have h7 : (1 - η) * A * N r + ((A * Cp + K) * d r + (ε * A + K)) =
        (1 - η) * A * nu (fun w => f r (z.1 + r * z.2 0, w)) z.2 +
          ((A * Cp + K) * packetFlux η R B Λ z.2 (fun w => f r (z.1 + r * z.2 0, w)) + (ε * A + K)) := by rw [hN, hd]
    rw [← h7] at hr
    rw [h6]
    linarith
  have h8 := integral_sub hei (hNi.const_mul c)
  have h9 := h3 u hu
  have h10 : (∫ q in u..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) = ∫ q in Ioc u t, N q := by
    rw [intervalIntegral.integral_of_le hu.2, hN]
  rw [integral_const_mul] at h8
  rw [h10]
  simp only at h9 h8 he h4
  linarith

end DiffusionWaves
