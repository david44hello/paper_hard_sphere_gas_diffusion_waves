-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageEntropyAuxA

public import DiffusionWaves.Fluid.StageEntropyAuxE

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork MeetWork.AcousticAux

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

/-- The rate of the energy of one of the two waves. -/
lemma half_rate (B : StageSetup P C₀) {D : ℝ} (hC : 1 ≤ C₀) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : StageSlab P C₀, C₀ * I.n ≤ 1 / 2 → I.Waves D → I.SpaceIntegrable →
      ∀ K, I.Good K → I.Inside B K → ∀ t ∈ K, t ∈ I.times → ∀ w : Bool,
        DifferentiableAt ℝ (I.half B w) t ∧
        deriv (I.half B w) t + ∫ y, I.loss w t y ≤
          stageSign w * (20 * Real.sqrt P.γ * (1 / P.cp) / 2) *
            (I.reflection w t + I.selfTerm w t) -
          380 * (P.μ₁ / 2 - (P.γ - 1) * P.α / 2) * I.cross w t + C * I.cost t := by
  have hC₀ : 0 ≤ C₀ := by linarith
  obtain ⟨M, N, hdat⟩ := StageSlab.exists_datE B hC hD
  obtain ⟨A, hA, ha⟩ := DatE.energyRem_small (M := M) (N := N)
  refine ⟨A * 4 * (1 + ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19)), by positivity, ?_⟩
  intro I hn hw hi K hK hin t htK ht w
  have hs := hK.2.1 htK
  have zz := I.spB_zz hK htK
  have sW := I.spB_weight hK htK w zz.bd
  have sg := I.spB_reg hK htK (reg_heat P)
  obtain ⟨s₁, s₂⟩ := StageSlab.at₂_firsts hK hin w htK
  have b₂ := (s₁.add (s₂.smul (-1))).congr
    (b := fun y => I.at₂ w (dt B.η) t y - I.at₂ w (dy B.η) t y)
    (b' := fun y => (I.at₂ w (dt (dt B.η)) t y * (stageSign w * dy (I.wave w) t y) +
        I.at₂ w (dt (dy B.η)) t y * (stageSign w * dy (I.wave (!w)) t y)) -
      (I.at₂ w (dt (dy B.η)) t y * (stageSign w * dy (I.wave w) t y) +
        I.at₂ w (dy (dy B.η)) t y * (stageSign w * dy (I.wave (!w)) t y)))
    (fun y => by ring) (fun y => by ring)
  have G₁ := StageSlab.flux_zer hK hin w htK
  have G₂ : Zer _ := flux_zero (I.sp_Ju hK htK) (s₁.add s₂) sW
  have G₃ : Zer _ := flux_zero (I.sp_JS hK htK) b₂ (sg.mul sW)
  have hG := ((G₁.smul (-stageSign w)).add (G₂.smul (stageSign w))).add G₃
  obtain ⟨hF, hder⟩ := StageSlab.half_time hK hin w htK
  obtain ⟨hS, eS⟩ := StageSlab.main_integral hK w htK
    (380 * (P.μ₁ / 2 - (P.γ - 1) * P.α / 2)) (stageSign w * (20 * Real.sqrt P.γ * (1 / P.cp) / 2))
  refine ⟨hder.differentiableAt, ?_⟩
  have key := StageSlab.integral_finish hC₀ hD hw hi ht (by positivity : 0 ≤ A * 4) hF hS hG ?_
  · rw [eS] at key
    rw [hder.deriv]
    have h := (abs_le.mp key).2
    linarith only [h]
  · intro y
    obtain ⟨v, ⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩, ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩,
      ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩, ⟨e₁, e₂, e₃⟩, hE⟩ := hdat I hn hw K hK hin t htK ht w y
    have id := v.energy_identity (dy (meetJu P I.F) t y) (dy (meetEntropyFlux P I.F) t y)
    unfold DatE.energyMain at id
    rw [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, b₅, b₆, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈,
      d₁, d₂, d₃, d₄, d₅, d₆, d₇, e₁, e₂, e₃] at id
    have f₁ := I.wave_equation w hs y
    have f₂ := I.wave_equation (!w) hs y
    rw [StageSlab.sign_not] at f₂
    have hcr : I.wave w t y ^ 18 * dy (I.F.rp P) t y * dy (I.F.rm P) t y * I.weight w t y =
        I.wave w t y ^ 18 * dy (I.wave w) t y * dy (I.wave (!w)) t y * I.weight w t y := by
      cases w
      · change _ * dy (I.F.rp P) t y * dy (I.F.rm P) t y * _ =
          _ * dy (I.F.rm P) t y * dy (I.F.rp P) t y * _
        ring
      · rfl
    have hb := (ha v).trans (mul_le_mul_of_nonneg_left hE hA)
    rw [← mul_assoc] at hb
    refine le_trans (le_of_eq (congrArg abs ?_)) hb
    rw [hcr, f₁, f₂]
    unfold StageSlab.loss
    linear_combination id

/-- The losses of the two waves cover the dissipation of all small terms. -/
lemma d_le (B : StageSetup P C₀) {I : StageSlab P C₀} (hs : I.SmoothBound B.Cs)
    (hi : I.SpaceIntegrable) (hK : I.Good K) {t : ℝ} (htK : t ∈ K) (ht : t ∈ I.times) :
    I.d t ≤ B.A * ((∫ y, I.loss true t y) + ∫ y, I.loss false t y) := by
  have i₁ := (StageSlab.main_integrable (I := I) hK true htK).1
  have i₂ := (StageSlab.main_integrable (I := I) hK false htK).1
  have hp : ∀ w y, 2 * (I.wave w t y ^ 18 * dy (I.wave w) t y ^ 2) +
      (2 ^ 22 + 1) * (I.wave w t y ^ 20 * I.z t y ^ 2) ≤ B.A * I.loss w t y := by
    intro w y
    obtain ⟨c₁, c₂⟩ := A_covers B (I.weight_lower hs ht w y)
    have h₁ := mul_le_mul_of_nonneg_right c₁
      (by positivity : 0 ≤ I.wave w t y ^ 18 * dy (I.wave w) t y ^ 2)
    have h₂ := mul_le_mul_of_nonneg_right c₂
      (by positivity : 0 ≤ I.wave w t y ^ 20 * I.z t y ^ 2)
    unfold StageSlab.loss
    linarith only [h₁, h₂]
  rw [← integral_add i₁ i₂, ← integral_const_mul]
  refine integral_mono (hi t ht).2.1 ((i₁.add i₂).const_mul B.A) (fun y => ?_)
  refine (total_diss_le (I.point t y)).trans ?_
  have h₁ := hp true y
  have h₂ := hp false y
  change 2 * ((I.wave true t y ^ 9 * dy (I.wave true) t y) ^ 2 +
      (I.wave false t y ^ 9 * dy (I.wave false) t y) ^ 2) +
    (2 ^ 22 + 1) * (I.z t y ^ 2 * (I.wave true t y ^ 20 + I.wave false t y ^ 20)) ≤
      B.A * (I.loss true t y + I.loss false t y)
  linarith only [h₁, h₂]

/-- The energy is the sum of the energies of the two waves. -/
lemma energy_split (B : StageSetup P C₀) {I : StageSlab P C₀} (hK : I.Good K)
    (hi : I.Inside B K) {t : ℝ} (htK : t ∈ K) :
    B.energy I =ᶠ[𝓝 t] fun s => B.A * (I.half B true s + I.half B false s) := by
  filter_upwards [hK.1.mem_nhds htK] with s hs
  have h : ∀ w, Integrable (fun y => I.at₂ w B.η s y * I.weight w s y) volume :=
    fun w => ((StageSlab.half_maj hK hi w).mulb (I.weight_bd hK w)).integrable hs
  unfold StageSetup.energy StageSlab.half
  rw [← integral_add (h true) (h false)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp [StageSlab.at₂, StageSlab.first, StageSlab.second, StageSlab.wave, stageSign]

end StageWork

end DiffusionWaves
