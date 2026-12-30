-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Defs

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The waves `z_1, z_2 = u ± c_* (S/c_p - (τ - 1))`, `z_3 = S̃`, `z_4 = w₁`, `z_5 = w₂` with `c_* = γ^{1/2}`. -/
noncomputable def Flow.z (P : FluidPar) (F : Flow) (i : Fin 5) (t y : ℝ) : ℝ :=
  match i with
  | 0 => F.u t y + Real.sqrt P.γ * (F.S t y / P.cp - (F.τ P t y - 1))
  | 1 => F.u t y - Real.sqrt P.γ * (F.S t y / P.cp - (F.τ P t y - 1))
  | 2 => F.St P t y
  | 3 => F.w₁ t y
  | 4 => F.w₂ t y

/-- The coefficient `D = μ₁/2 + (γ-1) α/2` of the diffusion of the sound waves. -/
noncomputable def FluidPar.D (P : FluidPar) : ℝ := P.μ₁ / 2 + (P.γ - 1) * P.α / 2

/-- **The form of the errors (Lemma 6.3):** `R_*` is a time derivative plus a space derivative of functions of the size `J_*`, up to products and up to
functions whose norms are integrable in time. -/
def ErrorForm (P : FluidPar) (C T : ℝ) (F : Flow) (Jst R : ℝ → ℝ → ℝ) : Prop :=
  ∃ n n' ζ₁ ζ₂ : ℝ → ℝ → ℝ, Tame (Ioi (T - 1)) n ∧ Tame (Ioi (T - 1)) n' ∧
    Measurable (Function.uncurry ζ₁) ∧ Measurable (Function.uncurry ζ₂) ∧
    (∀ t ≥ T, ∀ y, 0 ≤ ζ₁ t y ∧ 0 ≤ ζ₂ t y ∧ |n t y| + |n' t y| + |dy n t y| + |dy n' t y| ≤ C * Jst t y ∧
      |R t y - dt n t y - dy n' t y| ≤ C * (F.absU t y * Jst t y) + ζ₁ t y + ζ₂ t y) ∧
    (∫⁻ t in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ t y)) ≤ ENNReal.ofReal C ∧
    (∫⁻ t in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ t y ^ 2)) ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal C

/-- What is known of the fluid for late times `t ≥ T`: the equations, the size `t^{-1/4}`, the bounds (6.5) for `J_*`, the bounded number of meetings
(Lemma 5.8 on `[T, ∞)`), and the form of the errors. -/
structure LateFlow (P : FluidPar) (C T : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ) : Prop where
  one_le : 1 ≤ T
  solves : F.Solves P (Ioi (T - 1))
  meas_J : Measurable (Function.uncurry Jst)
  J_le : ∀ t ≥ T, ∀ y, F.absDU 1 t y + F.absDU 2 t y + F.absDR 0 t y ≤ Jst t y
  size : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 4) : ℝ)
  U_sq : ∀ t ≥ T, sq F.absU t ≤ C
  src_le : ∀ t ≥ T, ∀ y, |F.src t y| ≤ C * (F.absDU 1 t y * F.J t y)
  J_total : (∫⁻ t in Ici T, ∫⁻ y, ENNReal.ofReal (Jst t y ^ 2 + F.absDR 1 t y ^ 2)) ≤ ENNReal.ofReal C
  J_split : ∀ t ≥ T, ∃ J₁ J₂ : ℝ → ℝ → ℝ, Measurable (Function.uncurry J₁) ∧ Measurable (Function.uncurry J₂) ∧
    (∀ s ∈ Icc t (2 * t), ∀ y, 0 ≤ J₁ s y ∧ 0 ≤ J₂ s y ∧ Jst s y ≤ J₁ s y + J₂ s y) ∧
    (∀ s ∈ Icc t (2 * t), (∫⁻ y, ENNReal.ofReal (J₁ s y ^ 2)) ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ))) ∧
    (∫⁻ s in Icc t (2 * t), ∫⁻ y, ENNReal.ofReal (J₂ s y ^ 2)) ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ))
  meet : (∫⁻ t in Ici T, ∫⁻ y, ENNReal.ofReal (F.S t y ^ 2 * (F.rp P t y ^ 2 + F.rm P t y ^ 2) + F.rp P t y ^ 2 * F.rm P t y ^ 2)) ≤
    ENNReal.ofReal C
  err_u : ErrorForm P C T F Jst F.Ru
  err_S : ErrorForm P C T F Jst F.RS
  err_1 : ErrorForm P C T F Jst F.R₁
  err_2 : ErrorForm P C T F Jst F.R₂

/-- The heat kernel at the time one with the center `y₀`. -/
noncomputable def heatOne (y₀ y : ℝ) : ℝ := (4 * Real.pi) ^ (-(1 / 2) : ℝ) * Real.exp (-(y - y₀) ^ 2 / 4)

/-- A probability density `ψ` that runs backward in time from the heat kernel at the time `t`, with the speed `b_* + β` and the diffusion `Ds`. -/
structure BackDensity (Ds bs T t y₀ : ℝ) (β ψ : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ψ) (Icc T t ×ˢ univ)
  pos : ∀ s ∈ Icc T t, ∀ y, 0 < ψ s y
  mass : ∀ s ∈ Icc T t, Integrable (ψ s) volume ∧ ∫ y, ψ s y = 1
  decay : ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, ψ s y + |dy ψ s y| + |(dy^[2] ψ) s y| ≤ B * Real.exp (-|y|)
  eq : ∀ s ∈ Ioo T t, ∀ y, dt ψ s y + dy (fun s' x => (bs + β s' x) * ψ s' x) s y + Ds * (dy^[2] ψ) s y = 0
  final : ψ t = heatOne y₀

end DiffusionWaves
