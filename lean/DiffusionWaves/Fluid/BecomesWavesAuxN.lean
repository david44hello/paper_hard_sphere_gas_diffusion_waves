-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxG

public import DiffusionWaves.Fluid.BecomesWavesAuxL

public import DiffusionWaves.Fluid.BecomesWavesAuxM

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- The pointwise cost of the sources. This is only algebra. -/
lemma bwCostAlgebra {ψ p L G l ε δ w v U d σ S r src N N' R Φ : ℝ}
    (hψ : 0 ≤ ψ) (hp : 0 ≤ p) (hL : 0 ≤ L) (hG : 0 ≤ G) (hl : 0 ≤ l) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hwv : w * v = 1) (hwδ : w * δ = ε)
    (hsrc : 0 ≤ src) (hN' : 0 ≤ N')
    (hR : |R| ≤ L * (ε * U * d + ε * U * σ + r * σ + src + d ^ 2 + ε * N') +
      (L * S + (1 + l) * L * U ^ 2 + l * r) * (G * ε ^ 2) + l * (2 * δ) * (G * ε ^ 3))
    (hΦ : |Φ| ≤ L * N + l * (2 * δ) * (G * ε ^ 2)) :
    ψ * |R| + p * |Φ| ≤ (4 * L + G * (L * (2 + l) + 3 * l)) *
        (ε ^ 2 * (ψ * U ^ 2) + ψ * d ^ 2 + (1 + v) * (ψ * σ ^ 2) + w * (ψ * (r ^ 2 + S ^ 2)) +
          ψ * src + ε * (ψ * N') + δ * ε ^ 3 * ψ) +
      (L * (p * N) + 2 * l * G * δ * ε ^ 2 * p) := by
  have y₁ : ε * U * d ≤ ε ^ 2 * U ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (ε * U - d), sq_nonneg d, sq_nonneg (ε * U)]
  have y₂ : ε * U * σ ≤ ε ^ 2 * U ^ 2 + σ ^ 2 := by nlinarith [sq_nonneg (ε * U - σ), sq_nonneg σ, sq_nonneg (ε * U)]
  have y₃ : r * σ ≤ w * r ^ 2 + v * σ ^ 2 := by
    have h : 0 ≤ w * (r - v * σ) ^ 2 := by positivity
    have h₁ : w * (r - v * σ) ^ 2 = w * r ^ 2 - 2 * (w * v) * (r * σ) + (w * v) * (v * σ ^ 2) := by ring
    rw [h₁, hwv] at h
    have h₂ : 0 ≤ w * r ^ 2 := by positivity
    have h₃ : 0 ≤ v * σ ^ 2 := by positivity
    linarith
  have y₄ (x : ℝ) : x * ε ^ 2 ≤ w * x ^ 2 + δ * ε ^ 3 := by
    have h : 0 ≤ w * (x - δ * ε) ^ 2 := by positivity
    have h₁ : w * (x - δ * ε) ^ 2 = w * x ^ 2 - 2 * (w * δ) * (x * ε) + (w * δ) * (δ * ε ^ 2) := by ring
    rw [h₁, hwδ] at h
    have h₂ : 0 ≤ w * x ^ 2 := by positivity
    have h₃ : 0 ≤ δ * ε ^ 3 := by positivity
    nlinarith
  let A₁ := ε ^ 2 * U ^ 2
  let A₂ := d ^ 2
  let A₃ := σ ^ 2
  let A₄ := v * σ ^ 2
  let A₅ := w * r ^ 2
  let A₆ := w * S ^ 2
  let A₇ := ε * N'
  let A₈ := δ * ε ^ 3
  have p₁ : 0 ≤ A₁ := by unfold A₁; positivity
  have p₂ : 0 ≤ A₂ := by unfold A₂; positivity
  have p₃ : 0 ≤ A₃ := by unfold A₃; positivity
  have p₄ : 0 ≤ A₄ := by unfold A₄; positivity
  have p₅ : 0 ≤ A₅ := by unfold A₅; positivity
  have p₆ : 0 ≤ A₆ := by unfold A₆; positivity
  have p₇ : 0 ≤ A₇ := by unfold A₇; positivity
  have p₈ : 0 ≤ A₈ := by unfold A₈; positivity
  have z₁ : L * (ε * U * d + ε * U * σ + r * σ + src + d ^ 2 + ε * N') ≤
      L * (2 * A₁ + 2 * A₂ + A₃ + A₄ + A₅ + src + A₇) :=
    mul_le_mul_of_nonneg_left (by unfold A₁ A₂ A₃ A₄ A₅ A₇; linarith) hL
  have z₂ : (L * S + (1 + l) * L * U ^ 2 + l * r) * (G * ε ^ 2) ≤
      G * (L * (A₆ + A₈) + (1 + l) * L * A₁ + l * (A₅ + A₈)) := by
    have h₁ := mul_le_mul_of_nonneg_left (y₄ S) (mul_nonneg hG hL)
    have h₂ := mul_le_mul_of_nonneg_left (y₄ r) (mul_nonneg hG hl)
    have h₃ : (L * S + (1 + l) * L * U ^ 2 + l * r) * (G * ε ^ 2) =
        G * L * (S * ε ^ 2) + G * ((1 + l) * L * A₁) + G * l * (r * ε ^ 2) := by unfold A₁; ring
    rw [h₃]
    unfold A₅ A₆ A₈
    linarith
  have z₃ : l * (2 * δ) * (G * ε ^ 3) = 2 * (l * G) * A₈ := by unfold A₈; ring
  let c := 4 * L + G * (L * (2 + l) + 3 * l)
  have hR' : |R| ≤ c * (A₁ + A₂ + (A₃ + A₄) + (A₅ + A₆) + src + A₇ + A₈) := by
    refine hR.trans ?_
    rw [z₃]
    refine (add_le_add (add_le_add z₁ z₂) le_rfl).trans ?_
    have hGL := mul_nonneg hG hL
    have hGl := mul_nonneg hG hl
    have hGLl := mul_nonneg hGL hl
    have e : c * (A₁ + A₂ + (A₃ + A₄) + (A₅ + A₆) + src + A₇ + A₈) -
        (L * (2 * A₁ + 2 * A₂ + A₃ + A₄ + A₅ + src + A₇) +
          G * (L * (A₆ + A₈) + (1 + l) * L * A₁ + l * (A₅ + A₈)) + 2 * (l * G) * A₈) =
        L * (2 * A₁ + 2 * A₂ + 3 * A₃ + 3 * A₄ + 3 * A₅ + 4 * A₆ + 3 * src + 3 * A₇ + 4 * A₈) +
        G * L * (A₁ + 2 * A₂ + 2 * A₃ + 2 * A₄ + 2 * A₅ + A₆ + 2 * src + 2 * A₇ + A₈) +
        G * L * l * (A₂ + A₃ + A₄ + A₅ + A₆ + src + A₇ + A₈) +
        G * l * (3 * A₁ + 3 * A₂ + 3 * A₃ + 3 * A₄ + 2 * A₅ + 3 * A₆ + 3 * src + 3 * A₇) := by
      unfold c
      ring
    have e' : 0 ≤ L * (2 * A₁ + 2 * A₂ + 3 * A₃ + 3 * A₄ + 3 * A₅ + 4 * A₆ + 3 * src + 3 * A₇ + 4 * A₈) +
        G * L * (A₁ + 2 * A₂ + 2 * A₃ + 2 * A₄ + 2 * A₅ + A₆ + 2 * src + 2 * A₇ + A₈) +
        G * L * l * (A₂ + A₃ + A₄ + A₅ + A₆ + src + A₇ + A₈) +
        G * l * (3 * A₁ + 3 * A₂ + 3 * A₃ + 3 * A₄ + 2 * A₅ + 3 * A₆ + 3 * src + 3 * A₇) := by
      positivity
    linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left hR' hψ) (mul_le_mul_of_nonneg_left hΦ hp)).trans ?_
  apply le_of_eq
  unfold c A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈
  ring

lemma bwZExpr (P : FluidPar) {C T a b : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hTa : T ≤ a) :
    qsExpr T a b (F.z P 0) := by
  have hu : qsExpr T a b F.u := .jet hF.solves.tame_u 0 0
  have hS : qsExpr T a b F.S := .jet hF.solves.tame_S 0 0
  have hp := (qsPressureExpr (b := b) hF hTa).2 (-(1 / P.γ))
  have hE : qsExpr T a b (fun s y => Real.exp (P.cp⁻¹ * F.S s y)) :=
    ((qsExpr.const P.cp⁻¹).mul hS).exp
  have h := hu.add ((qsExpr.const (Real.sqrt P.γ)).mul
    (((qsExpr.const P.cp⁻¹).mul hS).sub ((hp.mul hE).sub (.const 1))))
  refine h.congr ?_
  intro s _ y
  change F.u s y + Real.sqrt P.γ * (F.S s y / P.cp - (F.p s y ^ (-(1 / P.γ)) *
    Real.exp (F.S s y / P.cp) - 1)) = _
  rw [show F.S s y / P.cp = P.cp⁻¹ * F.S s y by rw [div_eq_mul_inv, mul_comm]]

set_option maxHeartbeats 1600000 in
/-- The sound wave at the last time, from the bounds of the weight, of the sources and of the primitive. -/
lemma bwSoundCore (P : FluidPar) {F : Flow} {Jst ψ z : ℝ → ℝ → ℝ}
    {C T L κ ε δ u b y₀ A B Nw G : ℝ}
    (hF : LateFlow P C T F Jst) (hTu : T ≤ u) (hub : u < b) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hεδ : ε ≤ δ ^ 2) (hL : 1 ≤ L) (hC : 1 ≤ C) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hNw : 1 ≤ Nw) (hG : 1 ≤ G)
    (hpt : ∀ s ∈ Icc u b, bwPoint P F L κ ε s)
    (hU : ∀ s ∈ Icc u b, ∀ y, F.absU s y ≤ C * ε)
    (hψ : BackDensity P.D (Real.sqrt P.γ) u b y₀ (F.betaW P) ψ)
    (hψN : (∫⁻ y, ENNReal.ofReal |dy ψ u y|) ≤ ENNReal.ofReal (Nw * ε))
    (hψT : qsPaid u b (fun s y => |dy ψ s y|) (Nw * ε⁻¹))
    (hlen : (b - u) * ε ^ 2 ≤ 1)
    (p₁ : qsPaid u b (fun s y => ψ s y * F.absU s y ^ 2) A)
    (p₂ : qsPaid u b (fun s y => ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2)) (δ ^ 2))
    (p₃ : qsPaid u b (fun s y => ψ s y * dy (F.St P) s y ^ 2) ((B + δ) * ε ^ 2))
    (p₄ : qsPaid u b (fun s y => ψ s y * F.absDU 1 s y ^ 2) (δ * ε))
    (p₅ : qsPaid u b (fun s y => ψ s y * |F.src s y|) (δ * ε))
    (p₆ : qsPaid u b (fun s y => ψ s y * (|qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| +
      |F.absDR 2 s y|)) (4 * δ))
    (p₇ : qsPaid u b (fun s y => |dy ψ s y| * (|qsQ F ε s y| + |F.absDR 1 s y|)) (2 * δ * ε))
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry z) (Icc u b ×ˢ (univ : Set ℝ)))
    (hz₀ : ∃ Mz, ∀ s ∈ Icc u b, ∀ y, |z s y| ≤ Mz)
    (hz₁ : ∀ s ∈ Icc u b, ∀ y, |dy z s y| ≤ G * ε ^ 2)
    (hz₂ : ∀ s ∈ Icc u b, ∀ y, |dy (dy z) s y| ≤ G * ε ^ 3)
    (hzeq : ∀ s ∈ Icc u b, ∀ y, dt z s y + Real.sqrt P.γ * dy z s y +
      (P.γ + 1) / 4 * (z s y * dy z s y) = P.D * dy (dy z) s y)
    (hprim : ∀ s ∈ Icc u b, ∀ x y, |∫ v in x..y, (F.z P 0 s v - z s v)| ≤ 2 * δ) :
    |F.rp P b y₀ - z b y₀| ≤ (4 * (L + G) +
      ((4 * L + G * (L * (2 + (P.γ + 1) / 4) + 3 * ((P.γ + 1) / 4))) * (A + 2 * B + 11) +
        (2 * L + 2 * ((P.γ + 1) / 4) * G * Nw)) + (2 * Nw + L * (1 + C ^ 2))) * (δ * ε) := by
  let l := (P.γ + 1) / 4
  have hl : 0 < l := by have := qsGamma P; unfold l; positivity
  have hsubT : Icc u b ⊆ Ioi (T - 1) := qsTimeSub hTu
  have hsub : Icc u b ×ˢ (univ : Set ℝ) ⊆ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    Set.prod_mono hsubT (Subset.refl _)
  obtain ⟨eW, eΦ, eΦ', eR⟩ := bwWExpr P (b := b) hF hTu
  have eβ := qsBetaExpr P (b := b) hF hTu
  have eZ := bwZExpr P (b := b) hF hTu
  have cW := eW.smooth.mono hsub
  have cβ := eβ.smooth.mono hsub
  have cyz := qsDySmooth hub hz
  have cyyz := qsDySmooth hub cyz
  let f := fun s y => F.z P 0 s y - z s y
  have cf : qsCont u b f := (eZ.smooth.mono hsub).continuousOn.sub hz.continuousOn
  let V := fun s y => ∫ x in (0 : ℝ)..y, f s x
  have cV : qsCont u b V := bwPrimitive_cont hub.le cf
  have hV (s : ℝ) (hs : s ∈ Icc u b) (y : ℝ) : HasDerivAt (V s) (f s y) y := by
    have h := qsSlice cf hs
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  let Z := fun s y => bwW P F s y - z s y
  let R := fun s y => bwRem P F s y - (F.betaW P s y - l * z s y) * dy z s y +
    l * (f s y * dy z s y + V s y * dy (dy z) s y)
  let Φ := fun s y => bwFlux P F s y - l * (V s y * dy z s y)
  let Φ' := fun s y => bwFlux' P F s y - l * (f s y * dy z s y + V s y * dy (dy z) s y)
  have cl : ContinuousOn (fun _ : ℝ × ℝ => l) (Icc u b ×ˢ (univ : Set ℝ)) := continuousOn_const
  have cprod := (cf.mul cyz.continuousOn).add (cV.mul cyyz.continuousOn)
  have cR : qsCont u b R := (((eR.smooth.mono hsub).continuousOn.sub
    ((cβ.continuousOn.sub (cl.mul hz.continuousOn)).mul cyz.continuousOn)).add (cl.mul cprod))
  have cΦ : qsCont u b Φ := (eΦ.smooth.mono hsub).continuousOn.sub
    (cl.mul (cV.mul cyz.continuousOn))
  have cΦ' : qsCont u b Φ' := (eΦ'.smooth.mono hsub).continuousOn.sub (cl.mul cprod)
  have hd (s : ℝ) (hs : s ∈ Icc u b) (y : ℝ) : HasDerivAt (Φ s) (Φ' s y) y :=
    (bwFluxDeriv P hF (hTu.trans hs.1) y).sub
      (((hV s hs y).mul (qsClosedDy hub cyz hs y)).const_mul l)
  have hyZ (s : ℝ) (hs : s ∈ Icc u b) : dy Z s = fun y => dy (bwW P F) s y - dy z s y := by
    funext y
    exact ((qsClosedDy hub cW hs y).sub (qsClosedDy hub hz hs y)).deriv
  have hyyZ (s : ℝ) (hs : s ∈ Icc u b) (y : ℝ) :
      dy (dy Z) s y = dy (dy (bwW P F)) s y - dy (dy z) s y := by
    change deriv (dy Z s) y = _
    rw [hyZ s hs]
    exact ((qsClosedDy hub (qsDySmooth hub cW) hs y).sub (qsClosedDy hub cyz hs y)).deriv
  have heq (s : ℝ) (hs : s ∈ Ioo u b) (y : ℝ) :
      dt Z s y + (Real.sqrt P.γ + F.betaW P s y) * dy Z s y - P.D * dy (dy Z) s y =
        R s y + Φ' s y := by
    have hs' : s ∈ Icc u b := ⟨hs.1.le, hs.2.le⟩
    have h₁ : dt Z s y = dt (bwW P F) s y - dt z s y :=
      ((qsInteriorDt hub cW hs y).sub (qsInteriorDt hub hz hs y)).deriv
    have h₂ := bwEquation P hF (hTu.trans hs'.1) y
    have h₃ := hzeq s hs' y
    rw [h₁, hyyZ s hs' y, hyZ s hs']
    unfold R Φ'
    change _ + l * _ = _ at h₃
    linear_combination h₂ - h₃
  have hVb (s : ℝ) (hs : s ∈ Icc u b) (y : ℝ) : |V s y| ≤ 2 * δ := hprim s hs 0 y
  have hΦb (s : ℝ) (hs : s ∈ Icc u b) (y : ℝ) :
      |Φ s y| ≤ L * (|qsQ F ε s y| + |F.absDR 1 s y|) + l * (2 * δ) * (G * ε ^ 2) := by
    refine (qsAbsSub ((hpt s hs).flux y) (qsAbsMul (le_of_eq (abs_of_pos hl))
      (qsAbsMul (hVb s hs y) (hz₁ s hs y)))).trans ?_
    exact le_of_eq (by ring)
  have hRb (s : ℝ) (hs : s ∈ Icc u b) (y : ℝ) :
      |R s y| ≤ L * (ε * F.absU s y * F.absDU 1 s y + ε * F.absU s y * |dy (F.St P) s y| +
        |F.rm P s y| * |dy (F.St P) s y| + |F.src s y| + F.absDU 1 s y ^ 2 +
        ε * (|qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| + |F.absDR 2 s y|)) +
        (L * |F.S s y| + (1 + l) * L * F.absU s y ^ 2 + l * |F.rm P s y|) * (G * ε ^ 2) +
        l * (2 * δ) * (G * ε ^ 3) := by
    have h₁ : R s y = bwRem P F s y -
        ((F.betaW P s y - l * (F.rp P s y - F.rm P s y)) +
          l * (F.rp P s y - F.z P 0 s y) - l * F.rm P s y) * dy z s y +
        l * (V s y * dy (dy z) s y) := by
      unfold R f
      ring
    rw [h₁]
    have q := hpt s hs
    have h₂ := qsAbsMul (qsAbsSub (qsAbsAdd (q.speed y)
      (qsAbsMul (le_of_eq (abs_of_pos hl)) (q.mass y)))
      (qsAbsMul (le_of_eq (abs_of_pos hl)) (le_refl |F.rm P s y|))) (hz₁ s hs y)
    refine (qsAbsAdd (qsAbsSub (q.rem y) h₂) (qsAbsMul (le_of_eq (abs_of_pos hl))
      (qsAbsMul (hVb s hs y) (hz₂ s hs y)))).trans ?_
    exact le_of_eq (by ring)
  have hδε : 0 < δ * ε := mul_pos hδ hε
  have hεδ' : ε ≤ δ := by nlinarith
  have hε₂ : ε ^ 2 ≤ δ * ε := by nlinarith
  let c := 4 * L + G * (L * (2 + l) + 3 * l)
  have hL₀ : 0 < L := by linarith
  have hG₀ : 0 < G := by linarith
  have hB₀ : 0 < B := by linarith
  have hA₀ : 0 < A := by linarith
  have hNw₀ : 0 < Nw := by linarith
  have hC₀ : 0 < C := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hwv : ε / δ * (δ / ε) = 1 := by field_simp
  have hwδ : ε / δ * δ = ε := by field_simp
  have hsum := (((((((p₁.scale (sq_nonneg ε)).add p₄).add
    (p₃.scale (by positivity : 0 ≤ 1 + δ / ε))).add (p₂.scale (by positivity : 0 ≤ ε / δ))).add
    p₅).add (p₆.scale hε.le)).add ((bwPaidOne hub.le hψ).scale
    (by positivity : 0 ≤ δ * ε ^ 3))).scale hc |>.add ((p₇.scale hL₀.le).add
    (hψT.scale (by positivity : 0 ≤ 2 * l * G * δ * ε ^ 2)))
  have hpaid : qsPaid u b (fun s y => ψ s y * |R s y| + |dy ψ s y| * |Φ s y|)
      ((c * (A + 2 * B + 11) + (2 * L + 2 * l * G * Nw)) * (δ * ε)) := by
    refine hsum.mono ?_ ?_
    · intro s hs y
      have h := bwCostAlgebra (ψ := ψ s y) (p := |dy ψ s y|) (S := |F.S s y|)
        (r := |F.rm P s y|) (σ := |dy (F.St P) s y|)
        (hψ.pos s hs y).le (abs_nonneg _) hL₀.le hG₀.le hl.le hε.le hδ.le
        (by positivity) (by positivity) hwv hwδ (abs_nonneg _) (by positivity)
        (hRb s hs y) (hΦb s hs y)
      simpa only [sq_abs] using h
    · have g₁ : ε ^ 2 * A ≤ A * (δ * ε) := by
        have := mul_le_mul_of_nonneg_left hε₂ hA₀.le
        linarith
      have g₂ : (1 + δ / ε) * ((B + δ) * ε ^ 2) ≤ 2 * (B + 1) * (δ * ε) := by
        have h₁ : (1 + δ / ε) * ((B + δ) * ε ^ 2) = (B + δ) * (ε ^ 2 + δ * ε) := by
          field_simp
        rw [h₁]
        have h₂ : (B + δ) * (ε ^ 2 + δ * ε) ≤ (B + 1) * (δ * ε + δ * ε) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      have g₃ : ε / δ * δ ^ 2 = δ * ε := by field_simp
      have g₄ : δ * ε ^ 3 * (b - u) ≤ δ * ε := by
        have h := mul_le_mul_of_nonneg_left hlen hδε.le
        linarith
      have g₅ : 2 * l * G * δ * ε ^ 2 * (Nw * ε⁻¹) = 2 * l * G * Nw * (δ * ε) := by
        field_simp
      have g₆ : ε * (4 * δ) = 4 * (δ * ε) := by ring
      rw [g₃, g₅, g₆]
      have g₇ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add g₁ (le_refl (δ * ε))) g₂) (le_refl (δ * ε))) (le_refl (δ * ε)))
        (le_refl (4 * (δ * ε)))) g₄) hc
      refine (add_le_add_left g₇ _).trans ?_
      have : 0 ≤ c * (δ * ε) := by positivity
      linarith
  obtain ⟨mβ, hmβ⟩ := eβ.bound hTu hub
  obtain ⟨mW, hmW⟩ := eW.bound hTu hub
  obtain ⟨mW', hmW'⟩ := eW.step.2.bound hTu hub
  obtain ⟨mΦ, hmΦ⟩ := eΦ.bound hTu hub
  obtain ⟨mz, hmz⟩ := hz₀
  have hbd : ∃ M, ∀ s ∈ Icc u b, ∀ y, |F.betaW P s y| ≤ M ∧ |Z s y| ≤ M ∧ |dy Z s y| ≤ M ∧
      |Φ s y| ≤ M := by
    refine ⟨max mβ (max (mW + mz) (max (mW' + G * ε ^ 2) (mΦ + l * (2 * δ * (G * ε ^ 2))))), ?_⟩
    intro s hs y
    refine ⟨(hmβ s hs y).trans (le_max_left _ _), ?_, ?_, ?_⟩
    · exact (qsAbsSub (hmW s hs y) (hmz s hs y)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hyZ s hs]
      exact (qsAbsSub (hmW' s hs y) (hz₁ s hs y)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (qsAbsSub (hmΦ s hs y) (qsAbsMul (le_of_eq (abs_of_pos hl))
        (qsAbsMul (hVb s hs y) (hz₁ s hs y)))).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hui : u ∈ Icc u b := ⟨le_rfl, hub.le⟩
  have hbi : b ∈ Icc u b := ⟨hub.le, le_rfl⟩
  have hroot : ε * Real.sqrt ε ≤ δ * ε := by
    have h : Real.sqrt ε ≤ δ := Real.sqrt_le_iff.2 ⟨hδ.le, hεδ⟩
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left h hε.le
  have hroot₀ : 0 ≤ ε * Real.sqrt ε := by positivity
  have he₁ (y : ℝ) : |Z u y - f u y| ≤ L * (1 + C ^ 2) * (δ * ε) := by
    have h₁ : Z u y - f u y = (F.rp P u y - F.z P 0 u y) - (F.rp P u y - bwW P F u y) := by
      unfold Z f
      ring
    rw [h₁]
    refine (qsAbsSub ((hpt u hui).mass y) ((hpt u hui).finish y y)).trans ?_
    have hU₀ : 0 ≤ F.absU u y := by unfold Flow.absU; positivity
    have h₂ : F.absU u y ^ 2 ≤ C ^ 2 * (δ * ε) := by
      refine (pow_le_pow_left₀ hU₀ (hU u hui y) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hε₂ (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left h₂ hL₀.le
    have h₄ := mul_le_mul_of_nonneg_left hroot hL₀.le
    rw [sub_self, abs_zero, add_zero, mul_one]
    linarith
  have he₂ (y : ℝ) : |Z b y - (F.rp P b y₀ - z b y₀)| ≤
      ((L + G) * (δ * ε)) * (1 + |y - y₀|) := by
    have h₁ : Z b y - (F.rp P b y₀ - z b y₀) =
        -(F.rp P b y₀ - bwW P F b y) - (z b y - z b y₀) := by
      unfold Z
      ring
    rw [h₁]
    have h₂ : |z b y - z b y₀| ≤ G * ε ^ 2 * |y - y₀| := by
      have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (qsClosedDy hub hz hbi x).hasDerivWithinAt)
        (fun x _ => by rw [Real.norm_eq_abs]; exact hz₁ b hbi x)
        (mem_univ y₀) (mem_univ y)
      simpa only [Real.norm_eq_abs] using h
    have h₃ := (hpt b hbi).finish y₀ y
    rw [← abs_neg] at h₃
    refine (qsAbsSub h₃ h₂).trans ?_
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hL₀.le)
      (by positivity : 0 ≤ 1 + |y - y₀|)
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₂ hG₀.le)
      (abs_nonneg (y - y₀))
    have h₆ : 0 ≤ G * (δ * ε) := by positivity
    linarith
  have cZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (Icc u b ×ˢ (univ : Set ℝ)) := cW.sub hz
  have h := bwCore hub hψ cβ cZ cR cΦ cΦ' hd hbd heq hpaid
    (by positivity : 0 ≤ 2 * δ) (by positivity : 0 ≤ Nw * ε) (qsSlice cf hui)
    (hprim u hui) hψN he₁ (by positivity) he₂
  refine h.trans (le_of_eq ?_)
  change _ = (4 * (L + G) + (c * (A + 2 * B + 11) + (2 * L + 2 * l * G * Nw)) +
    (2 * Nw + L * (1 + C ^ 2))) * (δ * ε)
  ring

end

end BecomesWavesAux

end DiffusionWaves
