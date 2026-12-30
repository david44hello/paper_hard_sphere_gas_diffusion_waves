-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Rate.IntegrableEntropy

public import DiffusionWaves.Rate.GasMasses

public import DiffusionWaves.Fluid.Primitive

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasLateSize

public import DiffusionWaves.Kinetic.GasQuiet

public import DiffusionWaves.Kinetic.GasLeFluid

public import DiffusionWaves.Rate.LocalNormalized
public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Rate.MassNearAuxA

public import DiffusionWaves.Rate.MassNearAuxB

public import DiffusionWaves.Rate.MassNearAuxC

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- For integrable data the mass coordinate stays at a bounded distance from `x`. -/
theorem mass_near (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p ts : ℝ} (hp : 6 < p) (hts : 1 ≤ ts) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) :
    ∃ B : ℝ, ∀ᶠ t in atTop, ∀ x, |massY ts f t x - x| ≤ B := by
  have he := entropy_of_integrable hp hm h0 hn hi
  obtain ⟨P, hP, hP₀⟩ := mn_majorant hn
  obtain ⟨h, hh, hh₀⟩ := mn_majorant he
  obtain ⟨σ, hσ, C, hC, T₁, _, hlate⟩ := gas_late H hp hP hh hV
  obtain ⟨T₀, _, hprim⟩ := primitives_bounded V hC
  obtain ⟨d, X, hX⟩ := FB.MN.coordinates H hV hp hts hσ hf hn he
  obtain ⟨K₀, hK₀, hE⟩ := FB.MN.excess_bound hi
  obtain ⟨A, hA⟩ := eventually_atTop.1 hX
  let T := max A (max (max T₀ T₁) (σ + 1))
  have hAT : A ≤ T := le_max_left _ _
  have hT₀ : T₀ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hσT : σ + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨J, hF⟩ := hlate f f₀ hf hP₀ hh₀ T hT₁
  obtain ⟨K₁, hK₁, hinit⟩ := gas_primitives H hp hP hh hσ hσT hK₀ hV hC
  obtain ⟨K, hK, hbound⟩ := hprim K₁ hK₁
  have hpr := hbound T (gasFlow V σ f) J hT₀ hF (hinit f f₀ hf hP₀ hh₀ hE J hF)
  obtain ⟨B, hB⟩ := mn_inverse_bound hF hC hK hpr (X := X)
    (fun t ht => (hA t (hAT.trans ht)).2.1)
    (fun t ht => (hA t (hAT.trans ht)).2.2)
  refine ⟨B + |d|, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  intro x
  have hx := hB t ht (massY ts f t x + d)
  rw [(hA t (hAT.trans ht)).1 x, abs_sub_comm] at hx
  calc
    |massY ts f t x - x| = |(massY ts f t x + d - x) - d| := by
      congr 1
      ring
    _ ≤ B + |d| := mn_sub hx (le_refl _)

end DiffusionWaves
