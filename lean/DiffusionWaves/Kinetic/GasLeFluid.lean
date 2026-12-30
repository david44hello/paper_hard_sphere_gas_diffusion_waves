-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.Normalized

public import DiffusionWaves.Fluid.Quiet

public import DiffusionWaves.Kinetic.ViscosityDefs
public import DiffusionWaves.Kinetic.GasParExists
public import DiffusionWaves.Kinetic.GasParUnique
public import DiffusionWaves.Kinetic.GasParSymm

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasQuiet

public import DiffusionWaves.Kinetic.GasLeFluidAuxF

public import DiffusionWaves.Kinetic.GasLeFluidAuxH

public import DiffusionWaves.Kinetic.GasLeFluidAuxL

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The norm of the gas is controlled by its fluid, at the end of such an interval. -/
theorem gas_le_fluid (H : CitedInputs) {p P h ts : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hts : 1 ≤ ts) {V : FluidPar} (hV : IsGasPar V) :
    ∃ C ≥ (1 : ℝ), ∃ T₁ ≥ ts, ∀ Λ ≥ (1 : ℝ), ∀ η > (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t : ℝ, T₁ ≤ t - Λ * ε ^ (-2 : ℝ) → Λ * ε ^ (-2 : ℝ) ≤ t / 4 →
          (∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ)) t, phaseNorm p (fun z => f s z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (2 * ε)) →
            ∀ B ≥ (0 : ℝ), (∀ s ∈ Icc (t - ε⁻¹) t, ∀ y, (gasFlow V ts f).absU s y ≤ B) →
              phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (C * B + η * ε) := by
  obtain ⟨γ, hγ, C₀, hC₀, ε₁, hε₁, hsplit⟩ := split_exists H hp hP hh.le
  obtain ⟨ce, hce, hen⟩ := energy_bounds H hp hP hh.le hγ hC₀
  obtain ⟨CE, hCE, ε₂, hε₂, hen'⟩ := hen ce ⟨hce.1, le_rfl⟩
  obtain ⟨Cr, hCr, hrate⟩ := rate_normalized H hp hP hh
  obtain ⟨E₀, hE₀, K, hK, hfin⟩ := GF.late_norm H (c₂ := ce) hp hC₀ hγ.1 hCE hce.1
  -- the size of the deviation at late times
  set e₀ := min E₀ (min ε₁ ε₂) with he₀
  have e0 : 0 < e₀ := lt_min hE₀ (lt_min hε₁.1 hε₂.1)
  have e1 : e₀ ≤ E₀ := min_le_left _ _
  have e2 : e₀ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e₀ ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : Tendsto (fun t : ℝ => Cr * t ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul Cr
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h1.eventually (ge_mem_nhds e0))
  refine ⟨K + 2, by linarith, max T ts, le_max_right _ _, fun Λ hΛ η hη => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hfin e₀ ⟨e0, e1⟩ η hη)
  have hδ0 : 0 < δ := hδ
  refine ⟨min δ (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro f f₀ hf hf₀ hent ε hε t ht1 ht2 hnear B hB hU
  have hε0 : 0 < ε := hε.1
  have hεδ : ε < δ := hε.2.trans_le (min_le_left _ _)
  have hε2 : ε < 1 / 2 := hε.2.trans_le (min_le_right _ _)
  have epow : ε ^ (-2 : ℝ) = ε⁻¹ ^ 2 := by
    rw [Real.rpow_neg hε0.le, inv_pow]; norm_cast
  have hq : 4 ≤ ε⁻¹ ^ 2 := by
    have : 2 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε0]; linarith
    nlinarith
  rw [epow] at ht1 ht2 hnear
  have hL : ε⁻¹ ^ 2 ≤ Λ * ε⁻¹ ^ 2 := le_mul_of_one_le_left (by positivity) hΛ
  set a := t - Λ * ε⁻¹ ^ 2 with ha
  have hat : a ≤ t := by linarith
  have ha1 : 1 ≤ a := hts.trans ((le_max_right _ _).trans ht1)
  by_cases hBε : ε ≤ B
  · refine (hnear t ⟨hat, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ η * ε := by positivity
    nlinarith
  push Not at hBε
  have near : ∀ r ∈ Ico a (t + 1), phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal e₀ := fun r hr =>
    ((hrate f f₀ hf hf₀ hent).1 r (ha1.trans hr.1)).trans (ENNReal.ofReal_le_ofReal (hT r ((le_max_left _ _).trans (ht1.trans hr.1))))
  obtain ⟨d₁, g, s, hS⟩ := hsplit e₀ ⟨e0, e2⟩ a (t + 1) f f₀ (by linarith) (by linarith) hf hf₀ hent near
  have hE := hen' e₀ ⟨e0, e3⟩ a (t + 1) f f₀ d₁ g s (by linarith) (by linarith) hf hf₀ hent near hS
  have key := hsub ⟨hε0, hεδ⟩ a (t + 1) t f f₀ d₁ g s ⟨⟨hp, by linarith, by linarith, e0.le, hf, near⟩, hS, ⟨hE.1, hE.2.1, hE.2.2⟩, ⟨hat, by linarith⟩,
    by linarith, hnear⟩ V ts B hB (by linarith) hU
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

end DiffusionWaves
