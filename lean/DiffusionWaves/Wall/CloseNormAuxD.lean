-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseNormAuxA

public import DiffusionWaves.Wall.CloseNormAuxB

public import DiffusionWaves.Wall.CloseNormAuxC

import Mathlib.Tactic

@[expose] public section

/-! # The source along the free paths for bounded velocities -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

/-- The square of the difference to the Maxwellian solves an equation along the free paths above the wall. -/
theorem wcn_square_mild {p α ρ θ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) :
    WallMild T (fun r z => (f r z - maxwellian ρ 0 θ z.2) ^ 2)
      (fun r z => 2 * (f r z - maxwellian ρ 0 θ z.2) * Q (fun w => f r (z.1, w)) z.2) := by
  filter_upwards [hf.mild] with z hz s hs t ht hst hpos hs0 ht0
  have hu0 : ∀ u ∈ Icc s t, 0 ≤ z.1 + u * z.2 0 := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; exact hs0
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · rw [h']; exact ht0
    · exact (hpos u ⟨h, h'⟩).le
  refine wcn_square_path (y := fun u => f u (z.1 + u * z.2 0, z.2) - maxwellian ρ 0 θ z.2)
    (d := fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) hst (hz s hs.1 t ht.1 hst hpos hs0 ht0).1 fun u hu => ?_
  have h := (hz s hs.1 u (hs.1.trans hu.1) hu.1 (fun r hr => hpos r ⟨hr.1, hr.2.trans_le hu.2⟩) hs0 (hu0 u hu)).2
  dsimp only
  rw [h]
  ring

/-- The integral over a strip above the wall, first over the velocities. -/
theorem wcn_strip_eq (x : ℝ) {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in Icc x (x + 1) ×ˢ (univ : Set Vec3), F z) = ∫⁻ y in Icc x (x + 1), ∫⁻ v : Vec3, F (y, v) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, MeasureTheory.lintegral_prod _ hF.aemeasurable]

theorem wcn_strip_open (x : ℝ) (F : Phase → ℝ≥0∞) :
    (∫⁻ z in Icc x (x + 1) ×ˢ (univ : Set Vec3), F z) = ∫⁻ z in Ioo x (x + 1) ×ˢ (univ : Set Vec3), F z := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Icc]

/-- **The flux of `(f - M)²` along the free paths is small** if the gas is close to the Maxwellian in the mean on unit intervals. -/
theorem wcn_flux {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ K ≥ (0 : ℝ), ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsWallSolution p α ρ θ (Ici 0) f f₀ →
      ∀ s t m, 0 ≤ s → s ≤ t → 0 ≤ m → (∀ r ∈ Icc s t, mirrorNorm p (fun z => f r z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal W) →
        (∀ r ∈ Icc s t, ∀ x₀ ≥ (0 : ℝ), (∫⁻ z in Ioo x₀ (x₀ + 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (ang z.2 ^ 2 * |f r z - eqGas ρ 0 θ z|)) ≤ ENNReal.ofReal m) →
        ∀ z : Phase, (∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) →
          (∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * (f r (z.1 + z.2 0 * r, w) - maxwellian ρ 0 θ w) ^ 2)) ≤
            ENNReal.ofReal (K * ang z.2 * (1 + (t - s)) * m) := by
  obtain ⟨C, hC, hQ⟩ := wcn_Q_l1 hp hρ hθ hW
  refine ⟨2 * W * (1 + C), by positivity, ?_⟩
  intro α f f₀ hf s t m hs hst hm hbound hmean z hpath
  let M := maxwellian ρ 0 θ
  have hM : Measurable M := wcn_maxwellian_meas ρ θ
  let F : ℝ → Phase → ℝ := fun r y => (f r y - M y.2) ^ 2
  let q : ℝ → Phase → ℝ := fun r y => 2 * (f r y - M y.2) * Q (fun w => f r (y.1, w)) y.2
  have hdm : Measurable fun k : ℝ × Phase => f k.1 k.2 - M k.2.2 := hf.meas.sub (hM.comp measurable_snd.snd)
  have hFm : Measurable (Function.uncurry F) := hdm.pow_const 2
  have hQm : Measurable fun k : ℝ × Phase => Q (fun w => f k.1 (k.2.1, w)) k.2.2 := measurable_Q_phase hf.meas
  have hqm : Measurable (Function.uncurry q) := (hdm.const_mul 2).mul hQm
  have hflux := wall_flux (T := t) one_pos hFm hqm (fun r _ y => sq_nonneg _) (wcn_square_mild hf) (z.2 0) z.1 s t hs hst le_rfl hpath
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  have hav := ang_pos z.2
  have hav1 := one_le_ang z.2
  have hsm : ∀ r, Measurable fun y : Phase => ENNReal.ofReal (ang y.2 ^ 2 * |f r y - M y.2|) := fun r =>
    (((wcn_ang_meas.comp measurable_snd).pow_const 2).mul (continuous_abs.measurable.comp (hdm.comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
  have hstrip : ∀ r ∈ Icc s t, (∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang y.2 ^ 2 * |f r y - M y.2|)) ≤ ENNReal.ofReal m := fun r hr => by
    rw [wcn_strip_open]
    exact hmean r hr _ (hpath r hr)
  have hpt : ∀ r ∈ Icc s t, ∀ᵐ y : Phase ∂volume, 0 < y.1 → ang y.2 ^ p * |f r y - M y.2| ≤ W := fun r hr => norm_ae hW (hbound r hr)
  have hone : ∀ (w : Vec3) (x : ℝ), ang w ^ p * |x| ≤ W → |x| ≤ W := fun w x h =>
    (le_mul_of_one_le_left (abs_nonneg x) (Real.one_le_rpow (one_le_ang w) (by linarith))).trans h
  have hmem : ∀ r ∈ Icc s t, ∀ᵐ y : Phase ∂volume.restrict (Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3)), 0 < y.1 := fun r hr => by
    have hne : ∀ᵐ y : Phase ∂volume, y.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae ae_space_ne
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with y hy hyI
    exact lt_of_le_of_ne ((hpath r hr).trans hyI.1.1) (Ne.symm hy)
  -- the mean flux in the strip
  have h1 : (∫⁻ r in Icc s t, ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|y.2 0 - z.2 0| * F r y)) ≤
      ENNReal.ofReal (2 * ang z.2 * W * m * (t - s)) := by
    calc _ ≤ ∫⁻ _r in Icc s t, ENNReal.ofReal (2 * ang z.2 * W * m) := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
          calc _ ≤ ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
                ENNReal.ofReal (2 * ang z.2 * W) * ENNReal.ofReal (ang y.2 ^ 2 * |f r y - M y.2|) := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_of_ae (hpt r hr), hmem r hr] with y hy hy0
                have hx := abs_nonneg (f r y - M y.2)
                have hx1 := hone y.2 _ (hy hy0)
                have hay := ang_pos y.2
                have a1 : |y.2 0 - z.2 0| ≤ 2 * ang z.2 * ang y.2 ^ 2 := by
                  calc |y.2 0 - z.2 0| = |(y.2 - z.2) 0| := rfl
                    _ ≤ ‖y.2 - z.2‖ := PiLp.norm_apply_le (y.2 - z.2) 0
                    _ ≤ 2 * ang y.2 * ang z.2 := norm_sub_le_two_ang_mul _ _
                    _ ≤ _ := by nlinarith [one_le_ang y.2, mul_nonneg hav.le (sub_nonneg.2 (one_le_ang y.2)), mul_pos hav hay]
                rw [← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                calc |y.2 0 - z.2 0| * (f r y - M y.2) ^ 2 = |y.2 0 - z.2 0| * (|f r y - M y.2| * |f r y - M y.2|) := by rw [← sq, sq_abs]
                  _ ≤ 2 * ang z.2 * ang y.2 ^ 2 * (W * |f r y - M y.2|) :=
                    mul_le_mul a1 (mul_le_mul_of_nonneg_right hx1 hx) (mul_nonneg hx hx) (by positivity)
                  _ = _ := by ring
            _ = ENNReal.ofReal (2 * ang z.2 * W) * ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
                ENNReal.ofReal (ang y.2 ^ 2 * |f r y - M y.2|) := lintegral_const_mul _ (hsm r)
            _ ≤ ENNReal.ofReal (2 * ang z.2 * W) * ENNReal.ofReal m := mul_le_mul_right (hstrip r hr) _
            _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  -- the mass in the strip
  have h2 : ∀ r ∈ Icc s t, (∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r y)) ≤ ENNReal.ofReal (W * m) := by
    intro r hr
    calc _ ≤ ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal W * ENNReal.ofReal (ang y.2 ^ 2 * |f r y - M y.2|) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (hpt r hr), hmem r hr] with y hy hy0
          have hx := abs_nonneg (f r y - M y.2)
          have hx1 := hone y.2 _ (hy hy0)
          rw [← ENNReal.ofReal_mul hW]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (f r y - M y.2) ^ 2 = |f r y - M y.2| * |f r y - M y.2| := by rw [← sq, sq_abs]
            _ ≤ W * |f r y - M y.2| := mul_le_mul_of_nonneg_right hx1 hx
            _ ≤ W * (ang y.2 ^ 2 * |f r y - M y.2|) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx (one_le_pow₀ (one_le_ang _))) hW
      _ = ENNReal.ofReal W * ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (ang y.2 ^ 2 * |f r y - M y.2|) := lintegral_const_mul _ (hsm r)
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal m := mul_le_mul_right (hstrip r hr) _
      _ = _ := (ENNReal.ofReal_mul hW).symm
  -- the source in the strip
  have h3 : (∫⁻ r in Icc s t, ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r y|) ≤
      ENNReal.ofReal (2 * W * C * m * (t - s)) := by
    have hQs : ∀ r, Measurable fun y : Phase => ENNReal.ofReal |Q (fun w => f r (y.1, w)) y.2| := fun r =>
      (continuous_abs.measurable.comp (hQm.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
    calc _ ≤ ∫⁻ _r in Icc s t, ENNReal.ofReal (2 * W * C * m) := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
          have hr0 : r ∈ Ici (0 : ℝ) := hs.trans hr.1
          calc _ ≤ ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
                ENNReal.ofReal (2 * W) * ENNReal.ofReal |Q (fun w => f r (y.1, w)) y.2| := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_of_ae (hpt r hr), hmem r hr] with y hy hy0
                have hx1 := hone y.2 _ (hy hy0)
                rw [← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                change |2 * (f r y - M y.2) * Q (fun w => f r (y.1, w)) y.2| ≤ _
                rw [abs_mul, abs_mul, abs_two]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 zero_le_two) (abs_nonneg _)
            _ = ENNReal.ofReal (2 * W) * ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1) ×ˢ (univ : Set Vec3),
                ENNReal.ofReal |Q (fun w => f r (y.1, w)) y.2| := lintegral_const_mul _ (hQs r)
            _ ≤ ENNReal.ofReal (2 * W) * (ENNReal.ofReal C * ENNReal.ofReal m) := by
                refine mul_le_mul_right ?_ _
                rw [wcn_strip_eq _ (hQs r)]
                calc _ ≤ ∫⁻ x in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1), ENNReal.ofReal C * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * |f r (x, v) - M v|) := by
                      refine lintegral_mono_ae ?_
                      have hsl : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, 0 < x → ang v ^ p * |f r (x, v) - M v| ≤ W := Measure.ae_ae_of_ae_prod (hpt r hr)
                      filter_upwards [ae_restrict_of_ae hsl, ae_restrict_of_ae ae_space_ne, ae_restrict_mem measurableSet_Icc] with x hx hx0 hxI
                      have hx1 : 0 < x := lt_of_le_of_ne ((hpath r hr).trans hxI.1) (Ne.symm hx0)
                      exact hQ (fun v => f r (x, v)) (hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
                        (fun v => hf.nonneg r hr0 _) (by filter_upwards [hx] with v hv using hv hx1)
                  _ = ENNReal.ofReal C * ∫⁻ x in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 1), ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * |f r (x, v) - M v|) :=
                      lintegral_const_mul _ (hsm r).lintegral_prod_right'
                  _ ≤ _ := by
                      refine mul_le_mul_right ?_ _
                      rw [← wcn_strip_eq _ (hsm r)]
                      exact hstrip r hr
            _ = _ := by
                rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine hflux.trans ?_
  rw [div_one, ENNReal.ofReal_one, one_mul]
  refine (add_le_add h1 (add_le_add (add_le_add (h2 s ⟨le_rfl, hst⟩) (h2 t ⟨hst, le_rfl⟩)) h3)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e0 : 0 ≤ W * m := mul_nonneg hW hm
  have e1 : W * m ≤ W * m * ang z.2 := le_mul_of_one_le_right e0 hav1
  have e2 : 0 ≤ C * (W * m * ang z.2) := by positivity
  have e3 : C * (W * m) * (t - s) ≤ C * (W * m * ang z.2) * (t - s) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC) hT
  have e4 : 0 ≤ C * (W * m * ang z.2) * (t - s) := by positivity
  nlinarith

end DiffusionWaves
