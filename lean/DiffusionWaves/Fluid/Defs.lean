-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-! Functions `k t y` of the time and of the mass coordinate. -/

/-- The derivative in the mass coordinate. -/
noncomputable def dy (k : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := deriv (k t) y

/-- The derivative in the time. -/
noncomputable def dt (k : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := deriv (fun s => k s y) t

/-- The square of the norm in `L²(ℝ, dy)`. -/
noncomputable def sq (k : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ y, k t y ^ 2

/-- `k` is smooth for the times in the open set `J`, and all its derivatives are in `L²(ℝ, dy)`, uniformly on compact sets of times. -/
def Tame (J : Set ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (J ×ˢ univ) ∧
    ∀ (m j : ℕ) (K : Set ℝ), K ⊆ J → IsCompact K → ∃ C : ℝ, ∀ t ∈ K,
      Integrable (fun y => (dt^[m] (dy^[j] k)) t y ^ 2) volume ∧ sq (dt^[m] (dy^[j] k)) t ≤ C

/-- The adiabatic exponent, the two viscosities and the heat conduction. -/
structure FluidPar where
  γ : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  α : ℝ
  one_lt_γ : 1 < γ
  μ₁_pos : 0 < μ₁
  μ₂_pos : 0 < μ₂
  α_pos : 0 < α

/-- The heat capacity `c_p = γ / (γ - 1)`. -/
noncomputable def FluidPar.cp (P : FluidPar) : ℝ := P.γ / (P.γ - 1)

/-- The speed of sound `c(p) = γ^{1/2} p^{(γ+1)/(2γ)}` in the mass coordinate, for the entropy zero. -/
noncomputable def FluidPar.sound (P : FluidPar) (p : ℝ) : ℝ := Real.sqrt P.γ * p ^ ((P.γ + 1) / (2 * P.γ))

/-- The velocity, the two shear velocities, the pressure and the entropy of a fluid, and the errors in its equations. -/
structure Flow where
  u : ℝ → ℝ → ℝ
  w₁ : ℝ → ℝ → ℝ
  w₂ : ℝ → ℝ → ℝ
  p : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  Ru : ℝ → ℝ → ℝ
  R₁ : ℝ → ℝ → ℝ
  R₂ : ℝ → ℝ → ℝ
  RS : ℝ → ℝ → ℝ
  src : ℝ → ℝ → ℝ

namespace Flow

variable (P : FluidPar) (F : Flow)

/-- The specific volume `τ = p^{-1/γ} e^{S/c_p}`. -/
noncomputable def τ (t y : ℝ) : ℝ := F.p t y ^ (-(1 / P.γ)) * Real.exp (F.S t y / P.cp)

/-- `p - 1`. -/
def p' (t y : ℝ) : ℝ := F.p t y - 1

/-- The Riemann invariants `r_± = u ± (2 γ^{1/2} / (γ - 1)) (p^{(γ-1)/(2γ)} - 1)`. -/
noncomputable def rp (t y : ℝ) : ℝ := F.u t y + 2 * Real.sqrt P.γ / (P.γ - 1) * (F.p t y ^ ((P.γ - 1) / (2 * P.γ)) - 1)

noncomputable def rm (t y : ℝ) : ℝ := F.u t y - 2 * Real.sqrt P.γ / (P.γ - 1) * (F.p t y ^ ((P.γ - 1) / (2 * P.γ)) - 1)

/-- The sum of the absolute values of the components of `U = (p - 1, u, w, S)`. -/
def absU (t y : ℝ) : ℝ := |F.p' t y| + |F.u t y| + |F.w₁ t y| + |F.w₂ t y| + |F.S t y|

/-- The same for the derivative of the order `j` in `y`. -/
noncomputable def absDU (j : ℕ) (t y : ℝ) : ℝ :=
  |(dy^[j] F.p') t y| + |(dy^[j] F.u) t y| + |(dy^[j] F.w₁) t y| + |(dy^[j] F.w₂) t y| + |(dy^[j] F.S) t y|

/-- The same for the errors `R = (R_u, R_w, R_S)`. -/
noncomputable def absDR (j : ℕ) (t y : ℝ) : ℝ :=
  |(dy^[j] F.Ru) t y| + |(dy^[j] F.R₁) t y| + |(dy^[j] F.R₂) t y| + |(dy^[j] F.RS) t y|

/-- `J = |∂_y U| + |R|`. -/
noncomputable def J (t y : ℝ) : ℝ := F.absDU 1 t y + F.absDR 0 t y

/-- `S̃ = S + α ∂_y u`. -/
noncomputable def St (t y : ℝ) : ℝ := F.S t y + P.α * dy F.u t y

/-- The flux `F` in the equation of `S̃`. -/
noncomputable def Ft (t y : ℝ) : ℝ :=
  P.α * ((F.p t y)⁻¹ - 1) * dy F.p t y + F.RS t y + P.α * (P.μ₁ - P.α) * (dy^[2] F.u) t y + P.α * dy F.Ru t y

/-- `Y = ∫ (r_+^20 + r_-^20) dy`. -/
noncomputable def Y (t : ℝ) : ℝ := ∫ y, (F.rp P t y ^ 20 + F.rm P t y ^ 20)

/-- The equations of the fluid with the errors, for the times in the open set `J`. -/
structure Solves (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  p_pos : ∀ t ∈ I, ∀ y, 0 < F.p t y
  tame_p : Tame I F.p'
  tame_u : Tame I F.u
  tame_w₁ : Tame I F.w₁
  tame_w₂ : Tame I F.w₂
  tame_S : Tame I F.S
  tame_Ru : Tame I F.Ru
  tame_R₁ : Tame I F.R₁
  tame_R₂ : Tame I F.R₂
  tame_RS : Tame I F.RS
  tame_src : Tame I F.src
  eq_τ : ∀ t ∈ I, ∀ y, dt (F.τ P) t y = dy F.u t y
  eq_u : ∀ t ∈ I, ∀ y, dt F.u t y + dy F.p t y = dy (fun s x => P.μ₁ * dy F.u s x + F.Ru s x) t y
  eq_w₁ : ∀ t ∈ I, ∀ y, dt F.w₁ t y = dy (fun s x => P.μ₂ * dy F.w₁ s x + F.R₁ s x) t y
  eq_w₂ : ∀ t ∈ I, ∀ y, dt F.w₂ t y = dy (fun s x => P.μ₂ * dy F.w₂ s x + F.R₂ s x) t y
  eq_S : ∀ t ∈ I, ∀ y, dt F.S t y =
    dy (fun s x => P.α * (dy F.S s x + dy F.p s x / F.p s x) + F.RS s x) t y + F.src t y

end Flow

/-- `X_I` for `I = [t₁, t₂]`, where `d` is the dissipation in `I`. -/
noncomputable def XI (t₀ N₀ : ℝ) (N : ℝ → ℝ) (d t₁ t₂ : ℝ) : ℝ :=
  (if t₁ = t₀ then N₀ ^ 4 else N t₁ ^ 2) + N t₂ ^ 2 * d

/-- The bounds (R0) to (R4) of the paper for the times `t₀ ≤ t < b`, with one constant `C`. `Δ` is the density of the dissipation, and
`N t` bounds the solution up to the time `t`. -/
structure NearBounds (P : FluidPar) (C t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow) : Prop where
  lt : t₀ < b
  solves : F.Solves P (Ioo (t₀ - 1) b)
  N₀_pos : 0 < N₀
  N₀_lt : N₀ < 1
  N_mono : MonotoneOn N (Ico t₀ b)
  N₀_le : ∀ t ∈ Ico t₀ b, N₀ ≤ N t
  Δ_nonneg : ∀ t, 0 ≤ Δ t
  Δ_int : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₀ b, IntervalIntegrable Δ volume t₁ t₂
  Δ_le : ∀ t ∈ Ico t₀ b, ∫ s in t₀..t, Δ s ≤ C
  U_le : ∀ t ∈ Ico t₀ b, ∀ y, F.absU t y ≤ C * N t ∧ F.absDU 1 t y ≤ C * N t
  R_le : ∀ t ∈ Ico t₀ b, ∀ y, F.absDR 0 t y ≤ C * N t
  src_le : ∀ t ∈ Ico t₀ b, ∀ y, |F.src t y| ≤ C * (F.absDU 1 t y * F.J t y)
  U_sq : ∀ t ∈ Ico t₀ b, sq F.absU t ≤ C
  start : sq (F.absDU 1) t₀ + sq (F.absDU 2) t₀ ≤ C * N₀ ^ 4
  R1 : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∫ s in t₁..t₂, sq (F.absDU 1) s ≤
    C * ((∫ s in t₁..t₂, Δ s) + XI t₀ N₀ N (∫ s in t₁..t₂, Δ s) t₁ t₂)
  R2_sup : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ t ∈ Icc t₁ t₂,
    sq (F.absDU 1) t + sq (F.absDU 2) t + sq (F.absDR 0) t ≤ C * XI t₀ N₀ N (∫ s in t₁..t₂, Δ s) t₁ t₂
  R2_int : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b,
    ∫ s in t₁..t₂, (sq (F.absDU 2) s + sq (F.absDR 0) s + sq (F.absDR 1) s) ≤ C * XI t₀ N₀ N (∫ s in t₁..t₂, Δ s) t₁ t₂
  R3 : ∀ t ∈ Ico t₀ b, ∫ s in t₀..t, (sq (dy^[3] F.u) s + sq (F.absDR 2) s) ≤ C * N t ^ 4
  R4 : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ B : ℝ, (∀ t ∈ Icc t₁ t₂, ∀ y, F.absU t y ≤ B) →
    N t₂ ≤ C * (N t₁ + B) + C * ((∫ s in t₁..t₂, Δ s) ^ (1 / 2 : ℝ) + N t₂) * N t₂

/-- `Λ² = N² (N₁ + δ^{1/2} N + N²)`. -/
noncomputable def Lam2 (N₁ N d : ℝ) : ℝ := N ^ 2 * (N₁ + d ^ (1 / 2 : ℝ) * N + N ^ 2)

end DiffusionWaves
