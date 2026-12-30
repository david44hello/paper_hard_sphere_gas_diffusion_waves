-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas

@[expose] public section
set_option autoImplicit false

/-! The linearized collision operator, and the functions behind the viscosity and the heat conduction. -/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-- **Golse, Lions, Perthame and Sentis (1988), velocity averaging** on `(0, 1) × ℝ × ℝ³`: let `g_n` be measurable with
`0 ≤ g_n ≤ W`, let `g_n` solve `∂_t g_n + v₁ ∂_x g_n = 0` along almost every free path, and let `g_n` converge to `G`
weakly-`*` in `L^∞`. Then for every continuous `φ(v)` with compact support the averages `∫ g_n φ dv` converge to
`∫ G φ dv` in `L¹((1/4, 3/4) × (-L, L))`, for every `L`. -/
def GLPSLine : Prop :=
  ∀ W : ℝ, 0 ≤ W → ∀ (gn : ℕ → ℝ → Phase → ℝ) (G : ℝ → Phase → ℝ),
    (∀ n, Measurable (Function.uncurry (gn n))) → Measurable (Function.uncurry G) →
    (∀ n t z, 0 ≤ gn n t z ∧ gn n t z ≤ W) → (∀ t z, 0 ≤ G t z ∧ G t z ≤ W) →
    (∀ n, ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, gn n t (z.1 + t * z.2 0, z.2) = gn n 0 z) →
    (∀ ψ : ℝ × Phase → ℝ, IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ univ) volume →
      Filter.Tendsto (fun n => ∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), gn n q.1 q.2 * ψ q) Filter.atTop
        (nhds (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), G q.1 q.2 * ψ q))) →
    ∀ (φ : Vec3 → ℝ) (L : ℝ), Continuous φ → HasCompactSupport φ →
      Filter.Tendsto
        (fun n => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (-L) L,
          ENNReal.ofReal |∫ v : Vec3, (gn n q.1 (q.2, v) - G q.1 (q.2, v)) * φ v|)
        Filter.atTop (nhds 0)

/-- The pressure `p(τ, s) = τ^{-5/3} e^{2s/3}` as a function of the specific volume and the entropy. -/
noncomputable def pressureFn (τ s : ℝ) : ℝ := τ ^ (-(5 / 3) : ℝ) * Real.exp (2 * s / 3)

/-- The Maxwellian with density one, mean velocity zero and temperature one. -/
noncomputable def stdGas : Vec3 → ℝ := maxwellian 1 0 1

/-- The linearized collision operator `𝓛_M k = -∫ |v - w| M(w) Δk dσ dw`, so that `2 Q(M, M k) = -M 𝓛_M k`. -/
noncomputable def linL (M k : Vec3 → ℝ) (v : Vec3) : ℝ :=
  -∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * M w * collDiff k v w σ.1 ∂sphereProb

/-- `k` is orthogonal to `1`, `v` and `|v|²` with the weight `M`. -/
def OrthInv (M k : Vec3 → ℝ) : Prop :=
  (∫ v, M v * k v = 0) ∧ (∀ i : Fin 3, ∫ v, M v * k v * v i = 0) ∧ (∫ v, M v * k v * ‖v‖ ^ 2 = 0)

/-- One of the two functions `χ₁`, `χ₄`: it solves `𝓛_M χ = ζ`, is orthogonal to the null space, and it and its
derivatives grow at most like `⟨v⟩^m`. -/
structure IsLinSolution (m : ℝ) (ζ χ : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  eq : ∀ v, linL stdGas χ v = ζ v
  orth : OrthInv stdGas χ
  bound : ∃ C : ℝ, ∀ v, |χ v| ≤ C * ang v ^ m ∧ ‖fderiv ℝ χ v‖ ≤ C * ang v ^ m ∧ |fderiv ℝ χ v v| ≤ C * ang v ^ m

/-- `ζ₄ = v₁ (|v|² - 5) / 2`. -/
noncomputable def zeta₄ (v : Vec3) : ℝ := v 0 * (‖v‖ ^ 2 - 5) / 2

end GasFollowsEuler
