-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

public import DiffusionWaves.Fluid.QuietDefs

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

lemma absU_nonneg (F : Flow) (t y : ℝ) : 0 ≤ F.absU t y := by unfold Flow.absU; positivity

lemma absDU_nonneg (F : Flow) (j : ℕ) (t y : ℝ) : 0 ≤ F.absDU j t y := by unfold Flow.absDU; positivity

lemma absDR_nonneg (F : Flow) (j : ℕ) (t y : ℝ) : 0 ≤ F.absDR j t y := by unfold Flow.absDR; positivity

lemma ErrorForm.mono {P : FluidPar} {C C' T : ℝ} {F : Flow} {Jst R : ℝ → ℝ → ℝ} (h : ErrorForm P C T F Jst R) (hJ : ∀ t ≥ T, ∀ y, 0 ≤ Jst t y)
    (hC : C ≤ C') : ErrorForm P C' T F Jst R := by
  obtain ⟨n, n', ζ₁, ζ₂, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨n, n', ζ₁, ζ₂, h1, h2, h3, h4, fun t ht y => ?_, h6.trans (ENNReal.ofReal_le_ofReal hC), h7.trans (ENNReal.ofReal_le_ofReal hC)⟩
  obtain ⟨g1, g2, g3, g4⟩ := h5 t ht y
  have hj := hJ t ht y
  have hu := mul_nonneg (absU_nonneg F t y) hj
  exact ⟨g1, g2, g3.trans (mul_le_mul_of_nonneg_right hC hj), g4.trans (by linarith [mul_le_mul_of_nonneg_right hC hu])⟩

/-- The constant may be larger. -/
theorem LateFlow.mono {P : FluidPar} {C C' T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (h : LateFlow P C T F Jst) (hC : C ≤ C') : LateFlow P C' T F Jst := by
  have hJ : ∀ t ≥ T, ∀ y, 0 ≤ Jst t y := fun t ht y =>
    (add_nonneg (add_nonneg (absDU_nonneg F 1 t y) (absDU_nonneg F 2 t y)) (absDR_nonneg F 0 t y)).trans (h.J_le t ht y)
  have ht0 : ∀ {t : ℝ}, T ≤ t → 0 ≤ t := fun ht => (zero_le_one.trans h.one_le).trans ht
  have hO := ENNReal.ofReal_le_ofReal hC
  have hOt : ∀ {t : ℝ} (r : ℝ), T ≤ t → ENNReal.ofReal (C * t ^ r) ≤ ENNReal.ofReal (C' * t ^ r) := fun r ht =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (ht0 ht) r))
  refine ⟨h.one_le, h.solves, h.meas_J, h.J_le, fun t ht y => (h.size t ht y).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (ht0 ht) _)),
    fun t ht => (h.U_sq t ht).trans hC, fun t ht y => (h.src_le t ht y).trans (mul_le_mul_of_nonneg_right hC ?_), h.J_total.trans hO, fun t ht => ?_,
    h.meet.trans hO, h.err_u.mono hJ hC, h.err_S.mono hJ hC, h.err_1.mono hJ hC, h.err_2.mono hJ hC⟩
  · exact mul_nonneg (absDU_nonneg F 1 t y) (add_nonneg (absDU_nonneg F 1 t y) (absDR_nonneg F 0 t y))
  · obtain ⟨J₁, J₂, m1, m2, m3, m4, m5⟩ := h.J_split t ht
    exact ⟨J₁, J₂, m1, m2, m3, fun s hs => (m4 s hs).trans (hOt _ ht), m5.trans (hOt _ ht)⟩

theorem QuietFlow.mono {P : FluidPar} {C C' T Λ ε t : ℝ} {F : Flow} (h : QuietFlow P C T Λ ε t F) (hC : C ≤ C') (hε : 0 < ε) (hΛ : 0 ≤ Λ) :
    QuietFlow P C' T Λ ε t F where
  early := h.early
  size := fun s hs y => ⟨(h.size s hs y).1.trans (mul_le_mul_of_nonneg_right hC hε.le),
    (h.size s hs y).2.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hε.le _))⟩
  first := fun s hs => ⟨(h.first s hs).1.trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    (h.first s hs).2.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩
  second := h.second.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  third := h.third.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hΛ _)) (by positivity))

end DiffusionWaves
