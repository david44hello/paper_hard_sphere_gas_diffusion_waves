-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Defs

public import DiffusionWaves.Fluid.Defs

public import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `M^{1/2}` for the Maxwellian `M` with density one, mean velocity zero and temperature one. -/
noncomputable def sM (v : Vec3) : ℝ := Real.sqrt (stdGas v)

/-- The collision frequency `ν = ν_M`. -/
noncomputable def nuM (v : Vec3) : ℝ := nu stdGas v

/-- The linearized operator `𝓛 g = 2 M^{-1/2} Q(M, M^{1/2} g)`. -/
noncomputable def Lop (g : Vec3 → ℝ) (v : Vec3) : ℝ := (sM v)⁻¹ * (2 * Qbilin stdGas (fun w => sM w * g w) v)

/-- `Γ(g, h) = M^{-1/2} Q(M^{1/2} g, M^{1/2} h)`. -/
noncomputable def Gam (g h : Vec3 → ℝ) (v : Vec3) : ℝ := (sM v)⁻¹ * Qbilin (fun w => sM w * g w) (fun w => sM w * h w) v

/-- The orthogonal projection to the null space of `𝓛`, spanned by `M^{1/2}`, `M^{1/2} v_i` and `M^{1/2} |v|²`. -/
noncomputable def Proj (h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  sM v * ((∫ w, sM w * h w) + (∑ i : Fin 3, (∫ w, sM w * w i * h w) * v i) +
    (∫ w, sM w * (‖w‖ ^ 2 - 3) * h w) / 6 * (‖v‖ ^ 2 - 3))

/-- `|ν^{k/2} h|₂²`, the square of a norm in `L²(ℝ³)`. -/
noncomputable def vsq (k : ℕ) (h : Vec3 → ℝ) : ℝ := ∫ v, nuM v ^ k * h v ^ 2

/-- `‖ν^{k/2} h‖²`, the square of a norm in `L²(ℝ × ℝ³)`. -/
noncomputable def psq (k : ℕ) (h : ℝ → Vec3 → ℝ) : ℝ := ∫ z : Phase, nuM z.2 ^ k * h z.1 z.2 ^ 2

/-- The derivative in `x`. -/
noncomputable def dX (h : ℝ → Vec3 → ℝ) (x : ℝ) (v : Vec3) : ℝ := deriv (fun x' => h x' v) x

/-- `σ(t)² = ∫∫ ⟨v⟩^{p+3} d₁² dv dx`. -/
noncomputable def roughSq (p : ℝ) (d₁ : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ t z ^ 2)

/-- The splitting `f - M = d₁ + M^{1/2} g` for the times `a ≤ t < b` into a rough part `d₁` that dies out exponentially fast and a part
that is smooth in `x`. The source `s` in the equation of `g` comes from `d₁`, and so does its
derivative in time. -/
structure Split (p γ C εs a b : ℝ) (f : ℝ → Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) : Prop where
  meas_d₁ : Measurable (Function.uncurry d₁)
  meas_g : Measurable fun q : ℝ × Phase => g q.1 q.2.1 q.2.2
  meas_s : Measurable fun q : ℝ × Phase => s q.1 q.2.1 q.2.2
  decomp : ∀ t ∈ Ico a b, ∀ᵐ z : Phase ∂volume, f t z - eqGas 1 0 1 z = d₁ t z + sM z.2 * g t z.1 z.2
  rough_sup : ∀ t ∈ Ico a b, phaseNorm p (d₁ t) ≤
    ENNReal.ofReal (C * Real.exp (-(γ * (t - a)))) * phaseNorm p (fun z => f a z - eqGas 1 0 1 z)
  rough_sq : (∫⁻ t in Ico a b, ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * roughSq p d₁ t) ≤ ENNReal.ofReal C
  g_zero : ∀ x v, g a x v = 0
  g_sup : ∀ t ∈ Ico a b, ∀ x v, ang v ^ 4 * |g t x v| ≤ C * εs
  g_sq : ∀ t ∈ Ico a b, psq 0 (g t) ≤ C
  g_smooth : ∀ t ∈ Ico a b, ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun x => g t x v)
  g_tame : ∀ (j : ℕ), ∀ T ∈ Ico a b, ∃ B : ℝ, (∀ t ∈ Icc a T, (∀ x v, ang v ^ 4 * |(dX^[j] (g t)) x v| ≤ B) ∧
    Integrable (fun z : Phase => nuM z.2 ^ 2 * (dX^[j] (g t)) z.1 z.2 ^ 2) volume ∧ psq 2 (dX^[j] (g t)) ≤ B) ∧
    IntegrableOn (fun q : ℝ × Phase => nuM q.2.2 ^ 3 * (dX^[j] (g q.1)) q.2.1 q.2.2 ^ 2) (Icc a T ×ˢ univ) volume
  s_supp : ∀ t x v, C ≤ ‖v‖ → s t x v = 0
  s_smooth : ∀ t ∈ Ico a b, ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun x => s t x v)
  s_sup : ∀ t ∈ Ico a b, ∀ x v, |s t x v| ≤ C * Real.exp (-(γ * (t - a)))
  s_sq : ∀ j ≤ 4, ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal ((dX^[j] (s t)) z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C * roughSq p d₁ t
  s_start : (∫⁻ z : Phase, ENNReal.ofReal (s a z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C
  s_time : ∃ s' : ℝ → ℝ → Vec3 → ℝ, Measurable (fun q : ℝ × Phase => s' q.1 q.2.1 q.2.2) ∧
    (∀ t ∈ Ico a b, ∀ x v, IntervalIntegrable (fun r => s' r x v) volume a t ∧ s t x v = s a x v + ∫ r in a..t, s' r x v) ∧
    ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (s' t z.1 z.2 ^ 2)) ≤ ENNReal.ofReal C * roughSq p d₁ t
  eq : ∀ x v, ∀ t ∈ Ico a b,
    IntervalIntegrable (fun r => Lop (g r (x + (r - a) * v 0)) v + Gam (g r (x + (r - a) * v 0)) (g r (x + (r - a) * v 0)) v
      + s r (x + (r - a) * v 0) v) volume a t ∧
    g t (x + (t - a) * v 0) v = ∫ r in a..t, (Lop (g r (x + (r - a) * v 0)) v
      + Gam (g r (x + (r - a) * v 0)) (g r (x + (r - a) * v 0)) v + s r (x + (r - a) * v 0) v)

/-- `∂_t g`, expressed by the equation. -/
noncomputable def gT (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) (v : Vec3) : ℝ :=
  Lop (g t x) v + Gam (g t x) (g t x) v + s t x v - v 0 * dX (g t) x v

/-- `Δ(t) = ‖ν^{1/2} ∂_x g‖²`. -/
noncomputable def Del (g : ℝ → ℝ → Vec3 → ℝ) (t : ℝ) : ℝ := psq 1 (dX (g t))

/-- `𝗆(t) = e^{-c (t - a)} + ∫_a^t e^{-c (t - t')} Δ(t') dt'`. -/
noncomputable def mBar (c a : ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(c * (t - a))) + ∫ r in a..t, Real.exp (-(c * (t - r))) * Del g r

noncomputable def E1 (g s : ℝ → ℝ → Vec3 → ℝ) (t : ℝ) : ℝ := psq 0 (dX (g t)) + psq 0 (dX^[2] (g t)) + psq 0 (gT g s t)

noncomputable def E2 (g : ℝ → ℝ → Vec3 → ℝ) (t : ℝ) : ℝ := psq 0 (dX^[2] (g t)) + psq 0 (dX^[3] (g t))

/-! ### The fluid that belongs to a gas -/

/-- A smooth probability density with support in `(0, 1)`. -/
noncomputable def chiB : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def chi (r : ℝ) : ℝ := chiB.normed volume r

/-- The mean of `f` over squares with the side one in the plane of `(t, x)`. -/
noncomputable def moll (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  ∫ r : ℝ, ∫ q : ℝ, chi r * chi q * f (t - r) (z.1 - q, z.2)

/-- The mass coordinate of the mean, with the value zero at `(t_*, 0)`. -/
noncomputable def massY (ts : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..x, dens (fun v => moll f t (r, v))) - ∫ r in ts..t, massFlux (fun v => moll f r (0, v))

/-- The position `x` that belongs to the mass coordinate `y`. -/
noncomputable def posX (ts : ℝ) (f : ℝ → Phase → ℝ) (t y : ℝ) : ℝ := Function.invFun (massY ts f t) y

/-- The mean at the mass coordinate `y`, as a function of `v`. -/
noncomputable def gasAt (ts : ℝ) (f : ℝ → Phase → ℝ) (t y : ℝ) (v : Vec3) : ℝ := moll f t (posX ts f t y, v)

/-- The dissipative fluxes `Φ_1, Φ_2, Φ_3` (for `i = 0, 1, 2`) of a function of `v`. -/
noncomputable def fluxPhi (G : Vec3 → ℝ) (i : Fin 3) : ℝ :=
  -∫ v, ((v - meanV G) 0 * (v - meanV G) i - (if i = 0 then ‖v - meanV G‖ ^ 2 / 3 else 0)) * (G v - locMax G v)

/-- The dissipative flux `Φ_4` of the heat. -/
noncomputable def fluxHeat (G : Vec3 → ℝ) : ℝ :=
  -∫ v, (v - meanV G) 0 * (‖v - meanV G‖ ^ 2 - 5 * tempV G) / 2 * (G v - locMax G v)

/-- The fluid that belongs to a gas, in the mass coordinate, with the errors in its equations. -/
noncomputable def gasFlow (P : FluidPar) (ts : ℝ) (f : ℝ → Phase → ℝ) : Flow :=
  let u := fun i t y => meanV (gasAt ts f t y) i
  let θ := fun t y => tempV (gasAt ts f t y)
  let p := fun t y => dens (gasAt ts f t y) * tempV (gasAt ts f t y)
  let S := fun t y => 3 / 2 * Real.log (tempV (gasAt ts f t y)) - Real.log (dens (gasAt ts f t y))
  let Φ := fun i t y => fluxPhi (gasAt ts f t y) i
  let Φ₄ := fun t y => fluxHeat (gasAt ts f t y)
  { u := u 0, w₁ := u 1, w₂ := u 2, p := p, S := S
    Ru := fun t y => Φ 0 t y - P.μ₁ * dy (u 0) t y
    R₁ := fun t y => Φ 1 t y - P.μ₂ * dy (u 1) t y
    R₂ := fun t y => Φ 2 t y - P.μ₂ * dy (u 2) t y
    RS := fun t y => Φ₄ t y / θ t y - P.α * (dy S t y + dy p t y / p t y)
    src := fun t y => Φ₄ t y * dy θ t y / θ t y ^ 2 +
      (Φ 0 t y * dy (u 0) t y + Φ 1 t y * dy (u 1) t y + Φ 2 t y * dy (u 2) t y) / θ t y }

end DiffusionWaves
