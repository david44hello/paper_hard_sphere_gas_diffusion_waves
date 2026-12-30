-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateLinear

public import DiffusionWaves.Fluid.LateCross

public import DiffusionWaves.Fluid.LateSquareAuxF

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- **The square of the wave that moves with `ψ`** (the bounds (6.14) and (6.16) of the paper). If the integrals of the five waves over all intervals are at most `K`,
then the integral of `ψ |U|²` over all times is at most a multiple of `K`, for `β = 0` and for `β = betaW`. -/
theorem late_square (P : FluidPar) {C : ℝ} (hC : 1 ≤ C) : ∃ T₀ ≥ (1 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ),
    ∀ (T t y₀ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → T < t →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) → (β = fun _ _ => 0) ∨ β = F.betaW P →
        BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ →
          (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (ψ s y * (F.absU s y ^ 2 + β s y ^ 2))) ≤ ENNReal.ofReal (C' * K) := by
  obtain ⟨δ, hδ, A, hA, B, hB, hlocal⟩ := lsq_local P
  obtain ⟨M, hM, hdual⟩ := lsq_dual P hC hA
  obtain ⟨κ₁, hκ₁, L, hL, hlinear⟩ := late_linear P hC (lsq_D_pos P)
  obtain ⟨κ₂, hκ₂, T₂, hT₂, R, hR, hcross⟩ := late_cross P hC (lsq_D_pos P)
  let κ := min 1 (min κ₁ κ₂)
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hκ₁ hκ₂)
  obtain ⟨T₁, hT₁, hsmall⟩ :=
    lsq_small P C (min δ (1 / 2)) κ (lt_min hδ (by norm_num)) hκ
  have hcoeff : 1 ≤ (B + M ^ 2 + M) * L := by
    have h₁ : 1 ≤ B + M ^ 2 + M := by nlinarith [sq_nonneg M]
    exact one_le_mul_of_one_le_of_one_le h₁ hL
  obtain ⟨D, hD, habsorb⟩ := lsq_absorb _ hcoeff
  let E := (B + M ^ 2) * R + M + D
  have hE : 1 ≤ E := by
    have hb : 1 ≤ B + M ^ 2 := by nlinarith [sq_nonneg M]
    have hr := one_le_mul_of_one_le_of_one_le hb hR
    unfold E
    linarith
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), 4 * E, by linarith, ?_⟩
  intro K hK T t y₀ F Jst β ψ hT hF htt hprim hβ hψ
  have ht₁ := (le_max_left T₁ T₂).trans hT
  have ht₂ := (le_max_right T₁ T₂).trans hT
  have hs := hsmall T F Jst ht₁ hF
  have hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2 := by
    intro s hst y
    exact (hs s hst.1 y).1.trans (min_le_right _ _)
  have hone : ∀ (d : ℝ) (b ρ : ℝ → ℝ → ℝ), lsqChoice P F d b →
      BackDensity P.D (Real.sqrt P.γ) T t y₀ b ρ →
      lsqMass T t (lsqEnergy F b ρ) = ENNReal.ofReal (lsqVal T t (lsqEnergy F b ρ)) ∧
      0 ≤ lsqVal T t (lsqEnergy F b ρ) ∧
      lsqVal T t (lsqEnergy F b ρ) / 2 + d * (A * lsqDrift P F T t) ≤ E * K := by
    intro d b ρ hc hρ
    have hb : ∀ s ∈ Icc T t, ∀ y, |b s y| ≤ κ := by
      intro s hst y
      rcases lsq_choice_beta hc with h | h
      · rw [h]
        simpa using hκ.le
      · rw [h]
        exact (hs s hst.1 y).2
    have hb₁ : ∀ s ∈ Icc T t, ∀ y, |b s y| ≤ κ₁ :=
      fun s hst y => (hb s hst y).trans
        ((min_le_right 1 (min κ₁ κ₂)).trans (min_le_left _ _))
    have hb₂ : ∀ s ∈ Icc T t, ∀ y, |b s y| ≤ κ₂ :=
      fun s hst y => (hb s hst y).trans
        ((min_le_right 1 (min κ₁ κ₂)).trans (min_le_right _ _))
    have hb₀ : ∀ s ∈ Icc T t, ∀ y, |b s y| ≤ 1 :=
      fun s hst y => (hb s hst y).trans (min_le_left _ _)
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry b) (Icc T t ×ˢ univ) :=
      (lsq_beta_smooth hF (lsq_choice_beta hc)).mono lsq_slab
    have hi := lsq_energy_int hF htt hsm hu hb₀ hρ
    have hn := lsq_energy_nonneg (F := F) hρ
    let x := lsqVal T t (lsqEnergy F b ρ)
    have hx : 0 ≤ x := lsq_val_nonneg hn
    refine ⟨lsq_mass_eq hi hn, hx, ?_⟩
    let H := L * (1 + x) ^ (3 / 4 : ℝ)
    have hp : 1 ≤ (1 + x) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hLH : L ≤ H := by
      unfold H
      simpa using mul_le_mul_of_nonneg_left hp (show 0 ≤ L by linarith)
    have hH : 1 ≤ H := hL.trans hLH
    have he : (∫ s in T..t, ∫ y, ρ s y * b s y ^ 2) ≤ x :=
      lsq_e_le htt hρ hi
    obtain ⟨hgrad, hj, hz⟩ :=
      hlinear T t (Real.sqrt P.γ) y₀ x F Jst b ρ hF htt hsm hb₁ hρ he hx
    have hlin : lsqLinear C T t H Jst ρ := by
      refine ⟨hgrad, hj.trans (ENNReal.ofReal_le_ofReal hLH), ?_⟩
      intro ζ₁ ζ₂ hm₁ hm₂ hpos hz₁ hz₂
      exact (hz ζ₁ ζ₂ hm₁ hm₂ hpos hz₁ hz₂).trans (ENNReal.ofReal_le_ofReal hLH)
    have hcr : lsqMass T t (fun s y => ρ s y * lsqCross P F s y) ≤
        ENNReal.ofReal R :=
      (hcross T t (Real.sqrt P.γ) y₀ F Jst b ρ ht₂ hF htt hsm hb₂ hρ).1 rfl
    have hloc : ∀ s ∈ Icc T t, ∀ y,
        2 * (F.absU s y ^ 2 + b s y ^ 2) + A * d * lsqCore P F b s y ≤
          B * (min 1 (lsqCross P F s y) + F.absDU 1 s y ^ 2) := by
      intro s hst y
      have hsi : s ∈ Ioi (T - 1) := by
        exact show T - 1 < s by linarith [hst.1]
      exact hlocal _ F d b hF.solves hc s hsi y
        ((hs s hst.1 y).1.trans (min_le_left _ _))
    have hby : ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |dy b s y| ≤ B := by
      rcases lsq_choice_beta hc with h | h
      · exact ⟨0, fun s _ y => by simp [h, dy]⟩
      · rw [h]
        exact lsq_beta_derivatives hF htt hu 0 1
    have hd := hdual K H T t y₀ d F Jst b ρ hK hH (lsq_choice_abs hc)
      hF htt hprim hu hsm hb₀ hby hρ hlin
    have hside := lsq_one_side hB hR hH hF htt hρ hi hloc hcr hlin hd
    exact lsq_close_side hK hB hR hD hside (habsorb x hx)
  obtain ⟨d, hd⟩ : ∃ d, lsqChoice P F d β := by
    rcases hβ with h | h
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨b, hb⟩ := lsq_choice_other hd
  obtain ⟨ρ, hρ⟩ := lsq_exists (y₀ := y₀) hF htt hu (lsq_choice_beta hb)
  obtain ⟨heq, _, h₁⟩ := hone d β ψ hd hψ
  obtain ⟨_, hn, h₂⟩ := hone (-d) b ρ hb hρ
  change lsqMass T t (lsqEnergy F β ψ) ≤ ENNReal.ofReal (4 * E * K)
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  linarith

end DiffusionWaves
