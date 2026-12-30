-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Sup

public import DiffusionWaves.Kinetic.ViscosityDefs
public import DiffusionWaves.Kinetic.GasParExists
public import DiffusionWaves.Kinetic.GasParUnique
public import DiffusionWaves.Kinetic.GasParSymm

public import DiffusionWaves.Kinetic.FluidBoundsAuxJ

public import DiffusionWaves.Kinetic.FluidBoundsAuxX

public import DiffusionWaves.Kinetic.FluidBoundsAuxZD

public import DiffusionWaves.Kinetic.FluidBoundsAuxTk

public import DiffusionWaves.Kinetic.Energy

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Lemma 5.6:** the gas near `M` satisfies the equations of a viscous fluid that conducts heat, with the bounds (R0) to (R4). The viscosities and
the heat conduction depend only on `M`. The number `N t` is the largest distance to `M` up to the time `t`, and at least `N₀`. -/
theorem fluid_bounds (H : CitedInputs) {p P h γ C₀ : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hC₀ : 1 ≤ C₀)
    {V : FluidPar} (hV : IsGasPar V) :
    ∃ cm ∈ Ioo (0 : ℝ) γ, ∀ c₂ ∈ Ioc (0 : ℝ) cm, ∃ C ≥ (1 : ℝ), ∃ c₄ > (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ εs ∈ Ioc (0 : ℝ) ε₀,
      ∀ (a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ), 0 ≤ a → a + 2 < b →
      IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
      (∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal εs) → Split p γ C₀ εs a b f d₁ g s →
        ∀ t₀ ∈ Ico (a + 2) b, ∀ N₀ ∈ Ioo (0 : ℝ) 1, mBar c₂ a g t₀ ≤ c₄ * N₀ ^ 4 →
          ∃ N : ℝ → ℝ, N t₀ = N₀ ∧ NearBounds V C t₀ b N₀ N (Del g) (gasFlow V (a + 1) f) ∧
            (∀ t ∈ Ico t₀ b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (N t)) ∧
            ∀ t ∈ Ico t₀ b, ∀ B ≥ N₀, (∀ r ∈ Icc t₀ t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal B) → N t ≤ B := by
  obtain ⟨cm₁, hcm₁, henergy⟩ := energy_bounds H hp hP hh hγ hC₀
  obtain ⟨cm₂, hcm₂, hsup⟩ := sup_bounds H hp hP hh hγ hC₀
  refine ⟨min cm₁ cm₂, ⟨lt_min hcm₁.1 hcm₂.1, (min_le_left _ _).trans_lt hcm₁.2⟩, fun c₂ hc₂ => ?_⟩
  obtain ⟨CE, hCE, ε₁, hε₁, henergy⟩ := henergy c₂ ⟨hc₂.1, hc₂.2.trans (min_le_left _ _)⟩
  obtain ⟨Cs, hCs, ε₂, hε₂, hsup⟩ := hsup c₂ ⟨hc₂.1, hc₂.2.trans (min_le_right _ _)⟩
  obtain ⟨κ, hκ, hsize⟩ := FT.mm_size hp
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = κ + C₀ + 3 * Cs := ⟨_, rfl⟩
  obtain ⟨C, hC, ε₃, hε₃, hnear⟩ := FT.near_of_cx H hV hp (K₁ := K₁) (c₂ := c₂) (Cs := Cs) (C₀ := C₀) (by linarith) ⟨κ, by linarith, hsize⟩ hCE hc₂.1
    (by linarith)
  refine ⟨C, hC, (Real.exp 2 * Cs ^ 4)⁻¹, by positivity, min (min ε₁ ε₂) ε₃, ⟨lt_min (lt_min hε₁.1 hε₂.1) hε₃,
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  intro εs hεs a b f f₀ d₁ g s ha hab hsol hf₀ hent hdist hS t₀ ht₀ N₀ hN₀ hm
  have h1 : εs ≤ ε₁ := hεs.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : εs ≤ ε₂ := hεs.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : εs ≤ ε₃ := hεs.2.trans (min_le_right _ _)
  have hab' : a < b := by linarith
  obtain ⟨e1, e2, e3⟩ := henergy εs ⟨hεs.1, h1⟩ a b f f₀ d₁ g s ha hab' hsol hf₀ hent hdist hS
  obtain ⟨s1, s2⟩ := hsup εs ⟨hεs.1, h2⟩ a b f f₀ d₁ g s ha hab' hsol hf₀ hent hdist hS
  have hcγ : c₂ ≤ γ := hc₂.2.trans ((min_le_left _ _).trans hcm₁.2.le)
  have hc := FT.cx_of (K₁ := K₁) ⟨hp, ha, hab, hεs.1.le, hsol, hdist⟩ hS ⟨e1, e2, e3⟩ hc₂.1 hcγ hγ.2 hC₀ hCs (by linarith) (by linarith)
    (h1.trans hε₁.2.le) ht₀ hN₀ hm s1 s2
  have hq : ∀ t ∈ Ico t₀ b, FT.dist p f t ≤ ENNReal.ofReal εs := fun t ht => hdist t ⟨by linarith [ht₀.1, ht.1], ht.2⟩
  exact ⟨FT.Nf (FT.dist p f) N₀ t₀, hc.start, hnear hc h3, fun t ht => FT.Nf_bd hq hN₀.1.le ht ⟨ht.1, le_rfl⟩, fun t _ B hB h => FT.Nf_min hB h⟩

end DiffusionWaves
