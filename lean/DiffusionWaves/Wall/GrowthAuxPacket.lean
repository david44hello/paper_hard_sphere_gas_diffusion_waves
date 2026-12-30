-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.GrowthAuxFlux

public import DiffusionWaves.Wall.GrowthAuxGas

public import GasFollowsEuler.Steps.GrowthAux

import Mathlib.Tactic

@[expose] public section

/-! # The flux of the packet along the paths above the wall -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

/-- The source in the equation for the packet. -/
noncomputable def packetSource (η R B L : ℝ) (f : ℝ → Phase → ℝ) (v : Vec3) (s : ℝ) (z : Phase) : ℝ :=
  packetCoeff η R B L v (f s z) z.2 * Q (fun w => f s (z.1, w)) z.2

theorem packetSource_meas {η R B L : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (v : Vec3) :
    Measurable (Function.uncurry (packetSource η R B L f v)) :=
  (packetCoeff_measurable measurable_const measurable_snd.snd hf).mul (measurable_Q_phase hf)

theorem packetSource_le (η R B L : ℝ) (f : ℝ → Phase → ℝ) (v : Vec3) (s : ℝ) (z : Phase) :
    ENNReal.ofReal |packetSource η R B L f v s z| ≤ ENNReal.ofReal |Q (fun w => f s (z.1, w)) z.2| := by
  apply ENNReal.ofReal_le_ofReal
  unfold packetSource
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (packetCoeff_abs _ _ _ _ _ _ _)

theorem packet_wallMild {p α ρ θ T η R B L : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (v : Vec3) :
    WallMild T (packetField η R B L f v) (packetSource η R B L f v) := by
  filter_upwards [hf.mild] with z hz s hs t ht hst hpos hs0 ht0
  obtain ⟨y, hyd⟩ : ∃ y : ℝ → ℝ, y = fun r => f r (z.1 + r * z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : ℝ → ℝ, S = fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2 := ⟨_, rfl⟩
  have hu0 : ∀ u ∈ Icc s t, 0 ≤ z.1 + u * z.2 0 := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; exact hs0
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · rw [h']; exact ht0
    · exact (hpos u ⟨h, h'⟩).le
  have hy : ∀ u ∈ Icc s t, IntervalIntegrable S volume s u ∧ y u = y s + ∫ r in s..u, S r := fun u hu => by
    rw [hyd, hSd]
    exact hz s hs u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ hu.1 (fun r hr => hpos r ⟨hr.1, hr.2.trans_le hu.2⟩) hs0 (hu0 u hu)
  have hyn : ∀ u ∈ Icc s t, 0 ≤ y u := fun u hu => by
    rw [hyd]; exact hf.nonneg u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ _
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have htI : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have e1 : (fun r => packetSource η R B L f v r (z.1 + r * z.2 0, z.2)) = fun r => packetCoeff η R B L v (y r) z.2 * S r := by
    rw [hyd, hSd]; rfl
  have e2 : ∀ u, packetField η R B L f v u (z.1 + u * z.2 0, z.2) =
      if R ≤ ang v then (if η * ang v ≤ ang z.2 then max (y u) 0 else 0) else max (y u - tailGauss B L z.2) 0 := fun u => by
    rw [hyd]; rfl
  rw [e1, e2, e2]
  by_cases hv : R ≤ ang v
  · by_cases hw : η * ang v ≤ ang z.2
    · simp only [packetCoeff, ite_eq_left hv, ite_eq_left hw, one_mul]
      refine ⟨(hy t htI).1, ?_⟩
      rw [max_eq_left (hyn t htI), max_eq_left (hyn s hsI)]
      exact (hy t htI).2
    · simp only [packetCoeff, ite_eq_left hv, ite_eq_right hw, zero_mul]
      simp
  · simp only [packetCoeff, ite_eq_right hv]
    obtain ⟨h1, h2⟩ := ac_pos_part_sub_eq_integral hst (tailGauss B L z.2) (hy t htI).1 (fun u hu => (hy u hu).2)
    refine ⟨h1, ?_⟩
    rw [← h2]
    ring

theorem ae_space_ne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]

theorem packetSource_strip {p α ρ θ T η R B L ℓ : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (v : Vec3) {s t a b : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hpath : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    (∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * r) (a + b * r + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal |packetSource η R B L f v r z|) ≤
      stripImbalance ℓ 0 f s t a b := by
  unfold stripImbalance
  simp only [sub_zero]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  have hrT : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T ⟨hrT.1.trans hrT.2, le_rfl⟩
  have hW := (hW₀ r hrT).trans (ENNReal.ofReal_le_ofReal (le_max_left W₀ 0))
  have hQm : Measurable (fun z : Phase => ENNReal.ofReal |Q (fun w => f r (z.1, w)) z.2|) :=
    (continuous_abs.measurable.comp ((measurable_Q_phase hf.meas).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  refine (lintegral_mono fun z => packetSource_le η R B L f v r z).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, MeasureTheory.lintegral_prod _ hQm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (wall_slices (le_max_right W₀ 0) hW), ae_restrict_of_ae ae_space_ne, ae_restrict_mem measurableSet_Icc] with x hx hx0 hxI
  have hx1 : 0 < x := lt_of_le_of_ne ((hpath r hr).trans hxI.1) (Ne.symm hx0)
  exact lintegral_abs_Q_slice_le hp (le_max_right W₀ 0) (hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun u => hf.nonneg r hrT _) (hx hx1)

theorem packetField_slice_meas {η R B L : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (v : Vec3) :
    Measurable (Function.uncurry (packetField η R B L f v)) := by
  have h1 : Measurable fun k : ℝ × Phase => ((v, k) : Vec3 × ℝ × Phase) := measurable_const.prodMk measurable_id
  have h2 := (measurable_packetField (η := η) (R := R) (B := B) (L := L) hf).comp h1
  exact h2

theorem wall_packet_flux {p α ρ θ S η R B L ℓ C d a b : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hℓ : 1 ≤ ℓ) (hC : 1 ≤ C) (hd : 0 < d)
    (hparam : ∀ (B : ℝ) (v w : Vec3) (g : Vec3 → ℝ), 0 ≤ g w →
      (1 + |w 0 - v 0|) * packet η R B L v g w ≤
        (d / C) * (if R ≤ ang v then ang w ^ 2 * g w else (L + ‖w‖ ^ 2) * max (g w - tailGauss B L w) 0))
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S) (hlen : b ≤ a + 1)
    (he : ∀ s ∈ Icc 0 S, ∀ x, (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * fill ρ θ (f s) z)) ≤ ENNReal.ofReal C)
    (ht : ∀ s ∈ Icc 0 S, (∫⁻ z : Phase, ENNReal.ofReal ((L + ‖z.2‖ ^ 2) * max (fill ρ θ (f s) z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C)
    (himb : ∀ s t x u, a ≤ s → s ≤ t → t ≤ b → (∀ r ∈ Icc s t, 0 ≤ x + u * r) → stripImbalance ℓ 0 f s t x u ≤ ENNReal.ofReal d)
    (z : Phase) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hpath : ∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) :
    (∫⁻ r in Icc s t, ENNReal.ofReal (packetFlux η R B L z.2 (fun w => f r (z.1 + r * z.2 0, w)))) ≤ ENNReal.ofReal ((1 + 3) * d) := by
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
      ENNReal.ofReal (|y.2 0 - z.2 0| * F r y)) ≤ ENNReal.ofReal d * ENNReal.ofReal 1 := by
    calc _ ≤ ∫⁻ _r in Icc s t, ENNReal.ofReal d := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) (hmoment r hr)
          exact mul_le_mul_of_nonneg_right (by linarith) (hF0 _ _)
      _ ≤ _ := by
          rw [setLIntegral_const, Real.volume_Icc]
          gcongr
          linarith
  have hsource := (packetSource_strip (η := η) (R := R) (B := B) (L := L) (ℓ := ℓ) hp hf z.2 (ha.trans hs) (htb.trans hb) hpath).trans
    (himb s t z.1 (z.2 0) hs hst htb hpath)
  have hsum := flux_arithmetic (ℓ := ℓ) hd le_rfl hℓ hmean (le_refl (ENNReal.ofReal d)) hsource
  refine le_trans ?_ (hflux.trans (le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hsum))
  · refine lintegral_mono fun r => ?_
    have hx : z.1 + r * z.2 0 = z.1 + z.2 0 * r := by ring
    dsimp only
    rw [hx, hFd]
    exact ofReal_integral_le fun w => mul_nonneg (abs_nonneg _) (packet_nonneg _ _ _ _ _ _ _)
  · rw [two_mul (ENNReal.ofReal d)]
    exact add_le_add (hmass s ⟨le_rfl, hst⟩) (hmass t ⟨hst, le_rfl⟩)

end DiffusionWaves
