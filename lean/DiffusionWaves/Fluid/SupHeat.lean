-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupremumPart1

public import DiffusionWaves.Fluid.SupHeatAuxA

public import DiffusionWaves.Fluid.SupHeatAuxD

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

/-- Backward heat testing with a bounded part and an integrable excess at the
initial time. -/
theorem heat_average {A d₀ : ℝ} (hA : 0 < A) (hd₀ : 0 < d₀) :
    ∃ C > (0 : ℝ), ∀ (W : ScalarMode) (r s M L : ℝ),
      d₀ ≤ W.d → 0 < M → M ≤ 1 → 0 ≤ L →
      ScalarBalance W r s → ScalarSize W r s M L A →
      ∀ t ∈ Icc r s, ∀ u ∈ Icc r t, ∀ H b : ℝ, 0 ≤ H → 0 ≤ b →
      (∀ v ∈ Icc u t, ∀ y, |W.Q v y| ≤ H) →
      ∀ w : ℝ → ℝ, Integrable w volume → (∀ y, 0 ≤ w y) →
      (∀ y, |W.v u y| ≤ b + w y) →
      (u = t → ∀ y, w y = 0) →
      ∀ y, |W.v t y| ≤ C * (L + b + H * Real.sqrt (t - u) +
        (∫ x, w x) / Real.sqrt (t - u)) := by
  obtain ⟨C, hC, htest⟩ := corrected_heat_test hd₀
  let D := 3 * A + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hAD₂ : A ≤ D ^ 2 := by dsimp [D]; nlinarith
  refine ⟨C * (D + A + 1) + A + 1, by positivity, ?_⟩
  intro W r s M L hd hM hM₁ hL he hs t ht u hu H b hH hb hQ w hw hwn hwv hz y
  let S := L + b + H * Real.sqrt (t - u) + (∫ x, w x) / Real.sqrt (t - u)
  have hw₀ : 0 ≤ ∫ x, w x := integral_nonneg hwn
  have htail : 0 ≤ (∫ x, w x) / Real.sqrt (t - u) := by positivity
  have hquad : 0 ≤ H * Real.sqrt (t - u) := by positivity
  have hLS : L ≤ S := by dsimp only [S]; linarith
  have hbS : b ≤ S := by dsimp only [S]; linarith
  have hS := hL.trans hLS
  change |W.v t y| ≤ (C * (D + A + 1) + A + 1) * S
  rcases hu.2.eq_or_lt with hut | hut
  · have hh := hwv y
    rw [hz hut y, add_zero, hut] at hh
    exact hh.trans (hbS.trans (le_mul_of_one_le_left hS
      (le_add_of_nonneg_left (by positivity))))
  have hI : Icc u t ⊆ Icc r s :=
    fun v hv => ⟨hu.1.trans hv.1, hv.2.trans ht.2⟩
  have hstrip : Icc u t ×ˢ (univ : Set ℝ) ⊆ Icc r s ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨hI hp.1, hp.2⟩
  have htr (v : ℝ) (hv : v ∈ Icc r s) (x : ℝ) :
      |W.z v x - W.v v x| ≤ A * L := by
    linarith [hs.trace v hv x, abs_nonneg (dy W.z v x), abs_nonneg (dy W.k v x)]
  have hder (v : ℝ) (hv : v ∈ Icc u t) (x : ℝ) :
      |dy W.z v x| + |dy W.k v x| ≤ D * L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hAD hL)
    linarith [hs.trace v (hI hv) x, abs_nonneg (W.z v x - W.v v x)]
  have henergy :
      (∫⁻ p in Icc u t ×ˢ (univ : Set ℝ), ENNReal.ofReal (W.E p.1 p.2 ^ 2)) ≤
        ENNReal.ofReal ((D * L) ^ 2) := by
    refine (lintegral_mono_set hstrip).trans (hs.energy.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hAD₂ (sq_nonneg _)
  have hsource := (heat_source hA hM hL hs ht hu).trans
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (show 3 * A ≤ D from le_add_of_nonneg_right zero_le_one) hL))
  have hinit (x : ℝ) : |W.z u x| ≤ b + A * L + w x := by
    have ha := abs_add_le (W.z u x - W.v u x) (W.v u x)
    rw [sub_add_cancel] at ha
    linarith [htr u (hI ⟨le_rfl, hut.le⟩) x, hwv x]
  obtain ⟨Z, hZ⟩ := hs.bounded
  have hh := htest W u t (D * L) H (b + A * L) hd hut (by positivity) hH
    (by positivity) (fun v hv => he v (hI hv))
    (fun v hv => hs.smooth_z v (hI hv)) (fun v hv => hs.smooth_k v (hI hv))
    (hs.cont_E.mono hstrip) (hs.cont_Q.mono hstrip) (hs.cont_f.mono hstrip)
    ⟨Z, fun v hv => hZ v (hI hv)⟩ hder hQ henergy hsource w hw hwn hinit y
  have hsum : D * L + (b + A * L) + H * Real.sqrt (t - u) +
      (∫ x, w x) / Real.sqrt (t - u) ≤ (D + A + 1) * S := by
    have hbase : b + H * Real.sqrt (t - u) +
        (∫ x, w x) / Real.sqrt (t - u) ≤ S := by
      dsimp only [S]
      linarith
    linarith only [hbase, mul_le_mul_of_nonneg_left hLS hD.le,
      mul_le_mul_of_nonneg_left hLS hA.le]
  have ha := abs_sub (W.z t y) (W.z t y - W.v t y)
  rw [sub_sub_cancel] at ha
  calc
    _ ≤ |W.z t y| + A * L := ha.trans (add_le_add le_rfl (htr t ht y))
    _ ≤ C * ((D + A + 1) * S) + A * S :=
      add_le_add (hh.trans (mul_le_mul_of_nonneg_left hsum hC.le))
        (mul_le_mul_of_nonneg_left hLS hA.le)
    _ ≤ (C * (D + A + 1) + A + 1) * S := by linarith only [hS]

end SupWork

end DiffusionWaves
