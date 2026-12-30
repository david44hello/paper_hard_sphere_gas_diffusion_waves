-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.ScaleDefs

public import DiffusionWaves.Defs

public import GasFollowsEuler.Interface

public import DiffusionWaves.Line.ScaleGas

public import DiffusionWaves.Line.ScaleSolution

public import DiffusionWaves.Line.ScaleNorm

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The relative entropy and the integrals over the phase space do not change. -/
theorem relEnt_rescale {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) {g : Phase → ℝ} (hg : Measurable g) :
    relEnt (rescale₀ ρ θ g) (eqGas 1 0 1) = relEnt g (eqGas ρ 0 θ) := by
  have hs : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
  have h32 : 0 < θ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hk : 0 < ρ⁻¹ * θ ^ (3 / 2 : ℝ) := mul_pos (inv_pos.2 hρ) h32
  have hgm : Measurable (eqGas ρ 0 θ) := by unfold eqGas maxwellian; fun_prop
  have hF : Measurable fun z : Phase => ENNReal.ofReal (relDensity (g z) (eqGas ρ 0 θ z)) := by
    unfold relDensity
    exact (((hg.mul (Real.measurable_log.comp (hg.div hgm))).sub hg).add hgm).ennreal_ofReal
  have hrel : ∀ {k : ℝ}, 0 < k → ∀ y z : ℝ, relDensity (k * y) (k * z) = k * relDensity y z := fun {k} hk y z => by
    unfold relDensity
    rw [mul_div_mul_left _ _ hk.ne']; ring
  have h1 : ∀ z : Phase, ENNReal.ofReal (relDensity (rescale₀ ρ θ g z) (eqGas 1 0 1 z)) =
      ENNReal.ofReal (ρ⁻¹ * θ ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal (relDensity (g (ρ⁻¹ * z.1, θ ^ (1 / 2 : ℝ) • z.2)) (eqGas ρ 0 θ (ρ⁻¹ * z.1, θ ^ (1 / 2 : ℝ) • z.2))) := fun z => by
    rw [← rescale_eqGas hρ hθ z, ← ENNReal.ofReal_mul hk.le, ← hrel hk]
    rfl
  have hc := (scale_mp (inv_pos.2 hρ) hs).lintegral_comp hF
  unfold relEnt
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hc, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hk.le, sqrt_cube_eq hθ, inv_inv]
  have : ρ⁻¹ * θ ^ (3 / 2 : ℝ) * (ρ * (θ ^ (3 / 2 : ℝ))⁻¹) = 1 := by field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

end DiffusionWaves
