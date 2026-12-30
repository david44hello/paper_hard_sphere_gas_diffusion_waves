-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Cited

public import DiffusionWaves.Line.Theorem11

public import DiffusionWaves.Line.BoundAny

public import DiffusionWaves.Line.LowerClass

public import DiffusionWaves.Line.LowerMass

public import DiffusionWaves.Line.LowerMomentum

public import DiffusionWaves.Rate.Theorem12

public import DiffusionWaves.Rate.TheoremFive

public import DiffusionWaves.Kinetic.ViscosityDefs
public import DiffusionWaves.Kinetic.GasParExists
public import DiffusionWaves.Kinetic.GasParUnique
public import DiffusionWaves.Kinetic.GasParSymm

public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Rate.LocalOptimal

public import DiffusionWaves.Rate.LocalExact

public import DiffusionWaves.Rate.CorollaryLimit

public import DiffusionWaves.Wall.Theorem81

public import DiffusionWaves.Wall.TotalTime

public import DiffusionWaves.Wall.Optimal

@[expose] public section

/-!
# The final theorems

One theorem for each result of the paper that is proved here, with its number there. The results of others on the collision operator and on
velocity averaging that the paper cites are proved in this library too, so the theorems on the gas have no hypotheses besides the ones in
the paper.
-/

namespace DiffusionWaves.Results

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Theorem 1.1.** Let `M` be a Maxwellian with positive density. If `f₀ ≥ 0` is measurable, `‖f₀‖_p ≤ P` with `p > 6` and
`H(f₀ | M) ≤ h`, then the solution of the Boltzmann equation for hard spheres with the datum `f₀` exists for all times, it is
the only one, its norm is bounded for all times by a number that depends only on `p`, `M`, `P` and `h`, and it converges to `M`
uniformly on the line in the norm `‖·‖_p`. -/
theorem theorem_1_1 {p ρ θ P h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) :
    ∃ W : ℝ, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
          (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
          Tendsto (fun t => phaseNorm p (fun z => f t z - eqGas ρ U θ z)) atTop (𝓝 0) :=
  DiffusionWaves.theorem_1_1 cited hp hρ hθ hP hh

/-- **Theorem 1.2.** All data with given bounds converge to `M` together, with the rate `t^{-1/4}`, and a dyadic sum of fourth
powers is bounded. The constant depends only on `p`, `M`, `P` and `h`. For each solution `t^{1/4} ‖f(t) - M‖_p` tends to zero, and the
integral of the fourth power of the distance over all times is bounded. -/
theorem theorem_1_2 {p ρ θ P h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        (∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))) ∧
        ∑' k : ℕ, ⨆ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal t * phaseNorm p (fun z => f t z - eqGas ρ U θ z) ^ 4 ≤
          ENNReal.ofReal C ∧
        Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * phaseNorm p (fun z => f t z - eqGas ρ U θ z)) atTop (𝓝 0) ∧
        (∫⁻ t in Ici (0 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ^ 4) ≤ ENNReal.ofReal C :=
  DiffusionWaves.theorem_1_2 cited hp hρ hθ hP hh

/-- **Theorem 1.3 (Theorem 7.1).** A localized disturbance of any size becomes a sum of five explicit diffusion waves, up to an error of
`o(t^{-1/2})` in the norm `‖·‖_p`. Here `M` has the density one, the mean velocity zero and the temperature one. The waves depend only on five
numbers, which are linear in the total excess of mass, momentum and energy. `V` holds the viscosity and the heat conduction of the gas, which
exist and are unique. -/
theorem theorem_1_3 : ∃ V : FluidPar, IsGasPar V ∧ (∀ V' : FluidPar, IsGasPar V' → V' = V) ∧
    ∀ (p : ℝ) (f₀ : Phase → ℝ), 6 < p → Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
          Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
            phaseNorm p (fun z => f t z - eqGas 1 0 1 z - fiveWaves V (fiveMasses f₀) t z)) atTop (𝓝 0) :=
  let ⟨V, hV⟩ := exists_gasPar cited
  ⟨V, hV, fun _ hV' => gasPar_unique cited hV' hV, fun _ _ hp hm h0 hn hi => DiffusionWaves.theorem_1_3 cited hV hp hm h0 hn hi⟩

/-- **Corollary 1.4.** A solution that has existed forever, with a bounded norm and a bounded relative entropy, is the Maxwellian. -/
theorem corollary_1_4 {p ρ θ P h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    (hf : ∀ t₀ ≤ (0 : ℝ), IsSolution 1 p t₀ (Icc t₀ 0) f (f t₀)) (hP : ∀ t ≤ (0 : ℝ), phaseNorm p (f t) ≤ ENNReal.ofReal P)
    (hh : ∀ t ≤ (0 : ℝ), relEnt (f t) (eqGas ρ U θ) ≤ ENNReal.ofReal h) : ∀ t ≤ (0 : ℝ), f t =ᵐ[volume] eqGas ρ U θ :=
  DiffusionWaves.corollary_1_4 cited hp hρ hθ hf hP hh

/-- **Theorem 2.2.** The norm of a solution is at most `C' max{1, ‖f₀‖_p}` for all times, and its upper limit for `t → ∞` is at most `C_∞`.
The two numbers depend only on `p`, `M` and a bound `h` for the entropy. -/
theorem theorem_2_2 {p ρ θ h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ C' ≥ (1 : ℝ), ∃ Cinf ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → Measurable f₀ →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C' * max 1 (phaseNorm p f₀)) ∧
        limsup (fun t => phaseNorm p (f t)) atTop ≤ ENNReal.ofReal Cinf :=
  theorem_2_2_any cited hp hρ hθ hh

/-- **Proposition 4.1, (i).** The exponent `1/4` is the best possible for a class of data. The datum depends on `t`. -/
theorem proposition_4_1_class {p ρ θ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ≥ (1 : ℝ), ∃ f₀ : Phase → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h ∧
      phaseNorm p f₀ ≤ phaseNorm p (eqGas ρ U θ) + ENNReal.ofReal (C * h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)) ∧
      ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ →
        ENNReal.ofReal (c * h ^ (1 / 2 : ℝ) * t ^ (-(1 / 4) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ U θ z) :=
  lower_rate_class cited hp hρ hθ

/-- **Proposition 4.1, (ii).** If the relative entropy of the datum is finite and the disturbance has a mass different from zero, the convergence is not
faster than `t⁻²`. -/
theorem proposition_4_1_mass {p ρ θ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (he : relEnt f₀ (eqGas ρ U θ) < ⊤)
    (hi : Integrable (fun z => f₀ z - eqGas ρ U θ z) volume) (hm : ∫ z, (f₀ z - eqGas ρ U θ z) ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop, ENNReal.ofReal (c * t ^ (-2 : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ U θ z) :=
  lower_rate_mass cited hp hρ hθ hf he hi hm

/-- **Proposition 4.1, (iii).** If the relative entropy of the datum is finite and the disturbance has a momentum parallel to the layers, then
`t ‖f(t) - M‖_p → ∞`. -/
theorem proposition_4_1_momentum {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (he : relEnt f₀ (eqGas ρ 0 θ) < ⊤) {i : Fin 3} (hi0 : i ≠ 0)
    (hi : Integrable (fun z : Phase => z.2 i * (f₀ z - eqGas ρ 0 θ z)) volume)
    (hm : ∫ z : Phase, z.2 i * (f₀ z - eqGas ρ 0 θ z) ≠ 0) :
    Tendsto (fun t => ENNReal.ofReal t * phaseNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 ⊤) :=
  lower_rate_momentum cited hp hρ hθ hf he hi0 hi hm

/-- **Theorem 6.1.** If also the excess of mass, momentum and energy in every interval is at most `K₀`, then the distance to `M` is at most
`C t^{-1/2}`. No number has to be small, and `C` depends only on `p`, `M`, `P`, `h` and `K₀`. -/
theorem theorem_6_1 {p ρ θ P h K₀ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) (hK : 0 < K₀) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h → ExcessBound K₀ f₀ (eqGas ρ U θ) →
        ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ)) :=
  DiffusionWaves.theorem_6_1 cited hp hρ hθ hP hh hK

/-- **Proposition 6.2, (i).** The exponent `1/2` in Theorem 6.1 is the best possible for each class with `P > ‖M‖_p`. -/
theorem proposition_6_2_class {p ρ θ P h K₀ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hP : phaseNorm p (eqGas ρ U θ) < ENNReal.ofReal P) (hh : 0 < h) (hK : 0 < K₀) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop, ∃ f₀ : Phase → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧ phaseNorm p f₀ ≤ ENNReal.ofReal P ∧
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h ∧ ExcessBound K₀ f₀ (eqGas ρ U θ) ∧
        ∀ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ →
          ENNReal.ofReal (c * t ^ (-(1 / 2) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ U θ z) :=
  local_rate_optimal cited hp hρ hθ hP hh hK

/-- **Proposition 6.2, (ii).** If the disturbance is integrable and has a momentum parallel to the layers, then the distance to `M` is at least
`c t^{-1/2}` for all large `t`. -/
theorem proposition_6_2_momentum {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas ρ 0 θ z)) volume) {i : Fin 3} (hi0 : i ≠ 0)
    (hmom : ∫ z : Phase, z.2 i * (f₀ z - eqGas ρ 0 θ z) ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop, ENNReal.ofReal (c * t ^ (-(1 / 2) : ℝ)) ≤ phaseNorm p (fun z => f t z - eqGas ρ 0 θ z) :=
  local_rate_exact cited hp hρ hθ hf hm h0 hn hi hi0 hmom

/-- **Corollary 7.2.** For data as in Theorem 1.3 the limit of `t^{1/2} ‖f(t) - M‖_p` exists. It is a function of `p` and of the five numbers
only, and it is zero if and only if all five are zero. -/
theorem corollary_7_2 {p : ℝ} (hp : 6 < p) : ∃ G : (Fin 5 → ℝ) → ℝ≥0∞, (∀ m, G m < ⊤ ∧ (G m = 0 ↔ m = 0)) ∧
    ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume →
        Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * phaseNorm p (fun z => f t z - eqGas 1 0 1 z)) atTop (𝓝 (G (fiveMasses f₀))) :=
  DiffusionWaves.corollary_7_2 cited hp

/-- **Theorem 8.1.** A gas above a wall of Maxwell's type that has the temperature and the velocity of `M`: the solution exists for all
times and is the only one, its norm is bounded for all times, and it converges to `M`. The bounds do not depend on `α ∈ [0, 1]`, and
the one for the upper limit does not depend on the norm of the datum. -/
theorem theorem_8_1 {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {h : ℝ} (hh : 0 < h) :
    ∃ Winf : ℝ, ∀ P > (0 : ℝ), ∃ W : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      mirrorNorm p f₀ ≤ ENNReal.ofReal P → mirrorEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
          (∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧ limsup (fun t => mirrorNorm p (f t)) atTop ≤ ENNReal.ofReal Winf ∧
          Tendsto (fun t => mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 0) :=
  DiffusionWaves.theorem_8_1 hp hρ hθ hh

/-- **Theorem 8.5, the bound.** The gas above the wall is far from `M` only for a short time in total: the set of times at which the distance is
larger than `lam` has at most the measure `C lam⁻⁴`, with one constant for all data with given bounds and all `α ∈ [0, 1]`. -/
theorem theorem_8_5 {p ρ θ P h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ α ∈ Icc (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsWallSolution p α ρ θ (Ici 0) f f₀ →
      mirrorNorm p f₀ ≤ ENNReal.ofReal P → mirrorEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h → ∀ lam > (0 : ℝ),
        volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam < mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} ≤
          ENNReal.ofReal (C * lam ^ (-4 : ℝ)) :=
  let ⟨C, hC, hall⟩ := DiffusionWaves.theorem_8_5 hp hρ hθ hP hh
  ⟨C, hC, fun α hα f f₀ hf hn he => hall α hα f f₀ ⟨hf, hn, he⟩⟩

/-- **Theorem 8.5, the exponent four is optimal,** for each class with `P > ‖M‖_p` and for every `α`. -/
theorem theorem_8_5_optimal {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ c > (0 : ℝ), ∀ P h : ℝ, mirrorNorm p (eqGas ρ 0 θ) < ENNReal.ofReal P → 0 < h →
      ∃ lam₀ > (0 : ℝ), ∀ lam ∈ Ioo (0 : ℝ) lam₀, ∀ α ∈ Icc (0 : ℝ) 1, ∃ f₀ : Phase → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
        mirrorNorm p f₀ ≤ ENNReal.ofReal P ∧ mirrorEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h ∧
        ∀ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f f₀ →
          ENNReal.ofReal (c * min 1 h ^ 2 * lam ^ (-4 : ℝ)) ≤
            volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal lam < mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)} :=
  DiffusionWaves.theorem_8_5_optimal hp hρ hθ

end DiffusionWaves.Results
