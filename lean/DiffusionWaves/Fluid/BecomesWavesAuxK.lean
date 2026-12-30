-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxI

public import DiffusionWaves.Fluid.BecomesWavesAuxJ

public import DiffusionWaves.Fluid.BecomesWavesAuxR

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- The bounds at one time for the corrected wave and for `S̃`. -/
structure bwPoint (P : FluidPar) (F : Flow) (L κ ε s : ℝ) : Prop where
  beta : ∀ y, |F.betaW P s y| ≤ κ
  flux : ∀ y, |bwFlux P F s y| ≤ L * (|qsQ F ε s y| + |F.absDR 1 s y|)
  rem : ∀ y, |bwRem P F s y| ≤ L *
    (ε * F.absU s y * F.absDU 1 s y + ε * F.absU s y * |dy (F.St P) s y| +
      |F.rm P s y| * |dy (F.St P) s y| + |F.src s y| + F.absDU 1 s y ^ 2 +
      ε * (|qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| + |F.absDR 2 s y|))
  finish : ∀ y z, |F.rp P s y - bwW P F s z| ≤ L * (ε * Real.sqrt ε) * (1 + |z - y|)
  mass : ∀ y, |F.rp P s y - F.z P 0 s y| ≤ L * F.absU s y ^ 2
  speed : ∀ y, |F.betaW P s y - (P.γ + 1) / 4 * (F.rp P s y - F.rm P s y)| ≤
    L * (|F.S s y| + F.absU s y ^ 2)
  ft : ∀ y, |F.Ft P s y| ≤ L * (|qsQ F ε s y| + |F.absDR 1 s y|)

lemma bwThird (P : FluidPar) {T C s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    |dy (dy (dy F.u)) s y| ≤ F.absDU 3 s y ∧ |dy (dy F.Ru) s y| ≤ F.absDR 2 s y ∧
    |dy F.Ru s y| ≤ F.absDR 1 s y ∧ |F.RS s y| ≤ F.absDR 0 s y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Flow.absDU
    change |(dy^[3] F.u) s y| ≤ _
    linarith [abs_nonneg ((dy^[3] F.p') s y), abs_nonneg ((dy^[3] F.w₁) s y),
      abs_nonneg ((dy^[3] F.w₂) s y), abs_nonneg ((dy^[3] F.S) s y)]
  · unfold Flow.absDR
    change |(dy^[2] F.Ru) s y| ≤ _
    linarith [abs_nonneg ((dy^[2] F.R₁) s y), abs_nonneg ((dy^[2] F.R₂) s y),
      abs_nonneg ((dy^[2] F.RS) s y)]
  · unfold Flow.absDR
    change |(dy^[1] F.Ru) s y| ≤ _
    linarith [abs_nonneg ((dy^[1] F.R₁) s y), abs_nonneg ((dy^[1] F.R₂) s y),
      abs_nonneg ((dy^[1] F.RS) s y)]
  · unfold Flow.absDR
    change |(dy^[0] F.RS) s y| ≤ _
    linarith [abs_nonneg ((dy^[0] F.R₁) s y), abs_nonneg ((dy^[0] F.R₂) s y),
      abs_nonneg ((dy^[0] F.Ru) s y)]

/-- All terms of the rest are paid. This is only algebra with the bounds of the factors. -/
lemma bwRemAlgebra {k g D α a₂ M L₀ R₀ a₁ a₃ a₄ a₅ E₀ C ε U d e₂ N N' σ r src X : ℝ}
    {Rem Flux St St' W W' Q vV β rp rm riem h' c : ℝ}
    (hk : 0 ≤ k) (hg : 0 ≤ g) (hD : 0 ≤ D) (hα : 0 ≤ α) (ha₂ : 0 ≤ a₂) (hM : 0 ≤ M)
    (hL₀ : 0 ≤ L₀) (hR₀ : 0 ≤ R₀) (ha₁ : 0 ≤ a₁) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅)
    (hE₀ : 0 ≤ E₀) (hC : 0 ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hU : 0 ≤ U) (hd : 0 ≤ d) (he₂ : 0 ≤ e₂)
    (hN : 0 ≤ N) (hNN : N ≤ N') (heN : e₂ ≤ N) (hsrc : 0 ≤ src)
    (hUε : U ≤ C * ε) (hdε : d ≤ C * ε) (he₂ε : e₂ ≤ 2 * C * ε)
    (hσ : σ = |St'|) (hr : r = |rm|) (hriem : rp - rm = 2 * riem) (hc : c = 2 * k * g)
    (h₁ : |Rem - vV * St'| ≤ R₀ * (ε * U * d + src + ε * N)) (h₂ : |Flux| ≤ L₀ * N)
    (h₃ : |St| ≤ a₂ * ε) (h₄ : |St'| ≤ a₁ * ε) (h₄' : |St'| ≤ d + α * e₂)
    (h₅ : |W| ≤ a₃ * ε) (h₆ : |W - rp| ≤ M ^ 2 * U ^ 2 + E₀ * d) (h₇ : |W'| ≤ a₄ * d + E₀ * e₂)
    (h₈ : |Q| ≤ a₅ * N') (h₉ : vV = h' * riem) (h₁₀ : |h' - c| ≤ M * U) (h₁₁ : |riem| ≤ M * U)
    (h₁₂ : |vV| ≤ M ^ 2 * U) (h₁₃ : |β| ≤ M * U)
    (hX : X = ε * U * d + ε * U * σ + r * σ + src + d ^ 2 + ε * N') :
    |Rem - k * (St * Rem - St' * Flux + W * Q + (g + β) * W * St' - 2 * D * (St' * W'))| ≤
      (R₀ * (1 + k * a₂) + k * a₂ * M ^ 2 + k * a₁ * L₀ + k * a₃ * a₅ + M ^ 2 * C + g * k +
        k * g * (M ^ 2 * C + E₀ * (1 + α * C)) + k * M * a₃ +
        2 * k * D * (a₄ + (E₀ * C + α * a₄ * C + 2 * α * E₀ * C))) * X := by
  have hσ₀ : 0 ≤ σ := hσ ▸ abs_nonneg _
  have hr₀ : 0 ≤ r := hr ▸ abs_nonneg _
  have hN' : 0 ≤ N' := hN.trans hNN
  have p₁ : 0 ≤ ε * U * d := by positivity
  have p₂ : 0 ≤ ε * U * σ := by positivity
  have p₃ : 0 ≤ r * σ := by positivity
  have p₄ : 0 ≤ d ^ 2 := by positivity
  have p₅ : 0 ≤ ε * N' := by positivity
  have p₆ : ε * N ≤ ε * N' := mul_le_mul_of_nonneg_left hNN hε.le
  have p₇ : ε * e₂ ≤ ε * N' := mul_le_mul_of_nonneg_left (heN.trans hNN) hε.le
  have hX₀ : 0 ≤ X := by rw [hX]; positivity
  have x₁ : ε * U * d + src + ε * N ≤ X := by rw [hX]; linarith
  have x₂ : ε * U * σ ≤ X := by rw [hX]; linarith
  have x₃ : r * σ ≤ X := by rw [hX]; linarith
  have x₄ : d ^ 2 ≤ X := by rw [hX]; linarith
  have x₅ : ε * N' ≤ X := by rw [hX]; linarith
  have x₆ : ε * N ≤ X := p₆.trans x₅
  have x₇ : ε * e₂ ≤ X := p₇.trans x₅
  have hSt : |1 - k * St| ≤ 1 + k * a₂ := by
    refine (qsAbsSub (le_of_eq abs_one) (qsAbsMul (le_of_eq (abs_of_nonneg hk)) h₃)).trans ?_
    have : k * (a₂ * ε) ≤ k * a₂ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hε₁
    linarith
  have t₁ : |(Rem - vV * St') * (1 - k * St)| ≤ R₀ * (1 + k * a₂) * X := by
    refine (qsAbsMul h₁ hSt).trans ?_
    have h := mul_le_mul_of_nonneg_left x₁ (by positivity : 0 ≤ R₀ * (1 + k * a₂))
    linarith
  have t₂ : |k * St * (vV * St')| ≤ k * a₂ * M ^ 2 * X := by
    have h := qsAbsMul (qsAbsMul (le_of_eq (abs_of_nonneg hk)) h₃) (qsAbsMul h₁₂ (le_of_eq hσ.symm))
    refine h.trans ?_
    have h := mul_le_mul_of_nonneg_left x₂ (by positivity : 0 ≤ k * a₂ * M ^ 2)
    linarith
  have t₃ : |k * (St' * Flux)| ≤ k * a₁ * L₀ * X := by
    refine (qsAbsMul (le_of_eq (abs_of_nonneg hk)) (qsAbsMul h₄ h₂)).trans ?_
    have h := mul_le_mul_of_nonneg_left x₆ (by positivity : 0 ≤ k * a₁ * L₀)
    linarith
  have t₄ : |k * (W * Q)| ≤ k * a₃ * a₅ * X := by
    refine (qsAbsMul (le_of_eq (abs_of_nonneg hk)) (qsAbsMul h₅ h₈)).trans ?_
    have h := mul_le_mul_of_nonneg_left x₅ (by positivity : 0 ≤ k * a₃ * a₅)
    linarith
  have t₅ : |(h' - c) * riem * St'| ≤ M ^ 2 * C * X := by
    refine (qsAbsMul (qsAbsMul h₁₀ h₁₁) (le_of_eq hσ.symm)).trans ?_
    have h := mul_le_mul_of_nonneg_left hUε (by positivity : 0 ≤ M ^ 2 * U * σ)
    have h' := mul_le_mul_of_nonneg_left x₂ (by positivity : 0 ≤ M ^ 2 * C)
    linarith
  have t₆ : |g * k * (rm * St')| ≤ g * k * X := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hg hk), abs_mul, ← hσ, ← hr]
    exact mul_le_mul_of_nonneg_left x₃ (by positivity)
  have t₇ : |k * g * ((W - rp) * St')| ≤ k * g * (M ^ 2 * C + E₀ * (1 + α * C)) * X := by
    rw [mul_assoc (k * g)]
    refine (qsAbsMul (le_of_eq (abs_of_nonneg (mul_nonneg hk hg)))
      (le_refl |(W - rp) * St'|)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right h₆ (abs_nonneg _)).trans ?_
    have q₁ : M ^ 2 * U ^ 2 * |St'| ≤ M ^ 2 * C * X := by
      rw [← hσ]
      have h := mul_le_mul_of_nonneg_left hUε (by positivity : 0 ≤ M ^ 2 * U * σ)
      have h' := mul_le_mul_of_nonneg_left x₂ (by positivity : 0 ≤ M ^ 2 * C)
      linarith
    have q₂ : E₀ * d * |St'| ≤ E₀ * (1 + α * C) * X := by
      have h := mul_le_mul_of_nonneg_left h₄' (by positivity : 0 ≤ E₀ * d)
      have h' := mul_le_mul_of_nonneg_left hdε (by positivity : 0 ≤ E₀ * α * e₂)
      have h'' := mul_le_mul_of_nonneg_left x₇ (by positivity : 0 ≤ E₀ * α * C)
      have h''' := mul_le_mul_of_nonneg_left x₄ hE₀
      linarith
    linarith
  have t₈ : |k * (β * W * St')| ≤ k * M * a₃ * X := by
    refine (qsAbsMul (le_of_eq (abs_of_nonneg hk))
      (qsAbsMul (qsAbsMul h₁₃ h₅) (le_of_eq hσ.symm))).trans ?_
    have h := mul_le_mul_of_nonneg_left x₂ (by positivity : 0 ≤ k * M * a₃)
    linarith
  have t₉ : |2 * k * D * (St' * W')| ≤
      2 * k * D * (a₄ + (E₀ * C + α * a₄ * C + 2 * α * E₀ * C)) * X := by
    rw [mul_assoc (2 * k * D)]
    refine (qsAbsMul (le_of_eq (abs_of_nonneg (by positivity)))
      (le_refl |St' * W'|)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (qsAbsMul h₄' h₇).trans ?_
    have q₁ := mul_le_mul_of_nonneg_left hdε (by positivity : 0 ≤ (E₀ + α * a₄) * e₂)
    have q₂ := mul_le_mul_of_nonneg_left he₂ε (by positivity : 0 ≤ α * E₀ * e₂)
    have q₃ := mul_le_mul_of_nonneg_left x₇
      (by positivity : 0 ≤ E₀ * C + α * a₄ * C + 2 * α * E₀ * C)
    have q₄ := mul_le_mul_of_nonneg_left x₄ ha₄
    linarith
  have hid : Rem - k * (St * Rem - St' * Flux + W * Q + (g + β) * W * St' - 2 * D * (St' * W')) =
      (Rem - vV * St') * (1 - k * St) - k * St * (vV * St') + k * (St' * Flux) - k * (W * Q) +
        (h' - c) * riem * St' - g * k * (rm * St') - k * g * ((W - rp) * St') -
        k * (β * W * St') + 2 * k * D * (St' * W') := by
    rw [h₉, hc, show rm = rp - 2 * riem by linarith]
    ring
  rw [hid]
  refine (qsAbsAdd (qsAbsSub (qsAbsSub (qsAbsSub (qsAbsAdd (qsAbsSub (qsAbsAdd
    (qsAbsSub t₁ t₂) t₃) t₄) t₅) t₆) t₇) t₈) t₉).trans ?_
  exact le_of_eq (by ring)

end

end BecomesWavesAux

end DiffusionWaves
