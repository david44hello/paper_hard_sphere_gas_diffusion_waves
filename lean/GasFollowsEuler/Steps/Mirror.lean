-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Main
public import GasFollowsEuler.Steps.CenteredWave
public import GasFollowsEuler.Steps.ChangeRef
public import BoltzmannRelaxation.Proofs.PartG

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The reflection `𝖱 v = (-v₁, v₂, v₃)`. -/
noncomputable def mirrorV (v : Vec3) : Vec3 := v - (2 * v 0) • e1

/-- The half space `x > 0`. -/
def aboveMirror : Set Phase := {z | 0 < z.1}

/-- `‖·‖_p` for functions on `x > 0`. -/
noncomputable def mirrorNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) (volume.restrict aboveMirror)

/-- The relative entropy on the half line `x > 0`. -/
noncomputable def mirrorEnt (f g : Phase → ℝ) : ℝ≥0∞ := ∫⁻ z in aboveMirror, ENNReal.ofReal (relDensity (f z) (g z))

/-- The mirror image of the state `S`. -/
def State.mirror (S : State) : State := ⟨S.ρ, -S.u, S.θ⟩

/-! ### The reflection -/

/-! ### Functions on the line and above the mirror -/

private lemma above_meas : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst

/-! ### The reflection of a solution on the line -/

private lemma shift_meas (a : ℝ) : Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) := by
  fun_prop

/-- The free transport preserves the measure. -/
private lemma shift_mp (a : ℝ) :
    MeasurePreserving (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) (volume : Measure Phase) volume := by
  refine ⟨shift_meas a, ?_⟩
  ext A hA
  rw [Measure.map_apply (shift_meas a) hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm (shift_meas a hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

/-- Along a free path a solution is continuous. -/
private lemma path_cont {t₀ t a : ℝ} {φ q : ℝ → ℝ} (ht : t₀ ≤ t)
    (h : ∀ s ∈ Ici t₀, IntervalIntegrable q volume t₀ s ∧ φ s = a + (1 : ℝ)⁻¹ * ∫ r in t₀..s, q r) :
    ContinuousOn φ (Icc t₀ t) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' (h t ht).1 (left_mem_uIcc)
  rw [uIcc_of_le ht] at h1
  exact ((h1.const_mul (1 : ℝ)⁻¹).const_add a).congr fun s hs => (h s hs.1).2

/-! ### From the line to the mirror -/

/-! ### From the mirror to the line -/

/-! ### The wave -/

end GasFollowsEuler
