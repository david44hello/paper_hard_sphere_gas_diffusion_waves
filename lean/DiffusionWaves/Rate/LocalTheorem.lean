-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Excess

public import DiffusionWaves.Rate.Theorem12

public import DiffusionWaves.Rate.LocalNormalized

public import DiffusionWaves.Rate.ExcessChange

public import DiffusionWaves.Line.ScaleDefs
public import DiffusionWaves.Line.ScaleGas
public import DiffusionWaves.Line.ScaleSolution
public import DiffusionWaves.Line.ScaleNorm
public import DiffusionWaves.Line.ScaleEntropy

public import DiffusionWaves.Line.Shift

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Theorem 6.1.** If also the excess of mass, momentum and energy in every interval is at most `K₀`, then the distance to `M` is at most `C t^{-1/2}`. No
number has to be small, and `C` depends only on `p`, `M`, `P`, `h` and `K₀`. -/
theorem theorem_6_1 (H : CitedInputs) {p ρ θ P h K₀ : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) (hK : 0 < K₀) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h → ExcessBound K₀ f₀ (eqGas ρ U θ) →
        ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ)) := by
  have hp' : 0 ≤ p := by linarith
  obtain ⟨A, hA, hscale⟩ := phaseNorm_rescale hp' hρ hθ
  have hA' : 0 < A := by linarith
  obtain ⟨J, hJe⟩ : ∃ J, J = (Real.sqrt 2 * ang U) ^ p := ⟨_, rfl⟩
  have hJ : 0 < J := hJe ▸ Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (ang_pos U)) p
  obtain ⟨J', hJe'⟩ : ∃ J', J' = (Real.sqrt 2 * ang (-U)) ^ p := ⟨_, rfl⟩
  have hJ' : 0 < J' := hJe' ▸ Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (ang_pos (-U))) p
  have hs : 0 < θ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hk : 0 < ρ⁻¹ * θ ^ (3 / 2 : ℝ) := mul_pos (inv_pos.2 hρ) (Real.rpow_pos_of_pos hθ _)
  obtain ⟨c, hce⟩ : ∃ c, c = ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  have hc : 0 < c := hce ▸ mul_pos (inv_pos.2 hρ) (Real.rpow_pos_of_pos hθ _)
  obtain ⟨K, hKpos, hchange⟩ := excess_change hp (inv_pos.2 hρ) hs hk.le U hK
  obtain ⟨C₁, hC₁, h61⟩ := local_normalized H hp (mul_pos hA' (mul_pos hJ hP)) hh hKpos
  obtain ⟨C₂, hC₂, h12⟩ := theorem_1_2 (U := U) H hp hρ hθ hP hh
  have hc2 : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  refine ⟨C₂ * c ^ (1 / 2 : ℝ) + J' * A * C₁ * c ^ (1 / 2 : ℝ), by positivity, fun f f₀ hf hf₀ he hE t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hm : Measurable (f 0) := hf.meas.comp (show Measurable (fun z : Phase => ((0 : ℝ), z)) by fun_prop)
  have hf' : IsSolution 1 p 0 (Ici 0) f (f 0) := { hf with init := Filter.EventuallyEq.rfl }
  have h0 : phaseNorm p (f 0) ≤ ENNReal.ofReal P := by rw [rate_norm_congr p hf.init]; exact hf₀
  have he0 : relEnt (f 0) (eqGas ρ U θ) ≤ ENNReal.ofReal h := by rw [rate_ent_congr hf.init]; exact he
  have hE0 : ExcessBound K₀ (f 0) (eqGas ρ U θ) := excess_congr hf.init.symm hE
  let F : ℝ → Phase → ℝ := fun t z => f t (z.1 + (t - 0) * U 0, z.2 + U)
  let G : Phase → ℝ := fun z => f 0 (z.1, z.2 + U)
  have hF : IsSolution 1 p 0 (Ici 0) F G := solution_shift hp' hf' U
  have hGm : Measurable G := hm.comp (show Measurable (fun z : Phase => (z.1, z.2 + U)) by fun_prop)
  have hG : phaseNorm p G ≤ ENNReal.ofReal J * ENNReal.ofReal P := by
    have hs : phaseNorm p G ≤ ENNReal.ofReal J * phaseNorm p (f 0) := by
      rw [hJe]; simpa only [G, add_zero] using phaseNorm_shift_le hp' (f 0) 0 U
    exact hs.trans (mul_le_mul' le_rfl h0)
  have hRG : phaseNorm p (rescale₀ ρ θ G) ≤ ENNReal.ofReal (A * (J * P)) := by
    rw [ENNReal.ofReal_mul hA'.le, ENNReal.ofReal_mul hJ.le]
    exact (hscale G).1.trans (mul_le_mul' le_rfl hG)
  have hRE : relEnt (rescale₀ ρ θ G) (eqGas 1 0 1) ≤ ENNReal.ofReal h := by
    rw [relEnt_rescale hρ hθ hGm]
    change relEnt (fun z : Phase => f 0 (z.1, z.2 + U)) (eqGas ρ 0 θ) ≤ _
    rw [rate_shift_ent U hm]
    exact he0
  have hRK : ExcessBound K (rescale₀ ρ θ G) (eqGas 1 0 1) := by
    obtain ⟨Pb, hPb, hbox⟩ : ∃ Pb ≥ (1 : ℝ), GasFollowsEuler.ErrDenseAux.ParBox Pb ρ U θ := by
      refine ⟨max 1 (max (max ρ ρ⁻¹) (max ‖U‖ (max θ θ⁻¹))), le_max_left _ _, ?_⟩
      have hle : ∀ {x : ℝ}, x ≤ max (max ρ ρ⁻¹) (max ‖U‖ (max θ θ⁻¹)) → x ≤ max 1 (max (max ρ ρ⁻¹) (max ‖U‖ (max θ θ⁻¹))) :=
        fun hx => hx.trans (le_max_right _ _)
      have hpos : (0 : ℝ) < max 1 (max (max ρ ρ⁻¹) (max ‖U‖ (max θ θ⁻¹))) := zero_lt_one.trans_le (le_max_left _ _)
      exact ⟨inv_le_of_inv_le₀ hρ (hle ((le_max_right _ _).trans (le_max_left _ _))), hle ((le_max_left _ _).trans (le_max_left _ _)),
        hle ((le_max_left _ _).trans (le_max_right _ _)),
        inv_le_of_inv_le₀ hθ (hle (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))),
        hle (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
    obtain ⟨Kb, _, hKb⟩ := GasFollowsEuler.ErrDenseAux.maxwellian_pbd hPb hp'
    refine hchange (f 0) (eqGas ρ U θ) _ _ (P + Kb) hm (by unfold eqGas maxwellian; fun_prop) ?_ (fun x v => ?_) hE0
    · filter_upwards [ec_ae_slice h0] with x hx
      exact GasFollowsEuler.ErrDenseAux.PBd.sub ⟨hm.comp measurable_prodMk_left, ec_ae_vel hP.le hx⟩ (hKb ρ U θ hbox)
    · rw [← rescale_eqGas hρ hθ (x, v)]
      have hM : eqGas ρ 0 θ (ρ⁻¹ * x, θ ^ (1 / 2 : ℝ) • v) = eqGas ρ U θ (ρ⁻¹ * x, θ ^ (1 / 2 : ℝ) • v + U) :=
        (maxwellian_shift ρ θ U _).symm
      simp only [rescale₀, G, hM, mul_sub]
  have hpow : t ^ (-(1 / 2) : ℝ) * c ^ (1 / 2 : ℝ) = (t / c) ^ (-(1 / 2) : ℝ) := by
    rw [Real.div_rpow ht0.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul]
  have htc : 0 ≤ (t / c) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (div_pos ht0 hc).le _
  rcases lt_or_ge (t / c) 1 with h1 | h1
  · refine ((h12 f f₀ hf hf₀ he).1 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : t ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
    have h4 : 1 ≤ (t / c) ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos ht0 hc) h1.le (by norm_num)
    calc C₂ * t ^ (-(1 / 4) : ℝ) ≤ C₂ * (t / c) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left (h3.trans h4) hC₂.le
      _ ≤ C₂ * (t / c) ^ (-(1 / 2) : ℝ) + J' * A * C₁ * (t / c) ^ (-(1 / 2) : ℝ) := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [← hpow]; ring
  · have hb := h61 _ _ (solution_rescale hp' hρ hθ hF) hRG hRE hRK (t / c) h1
    have hsb := rate_shift_back (ρ := ρ) (θ := θ) hp' U (f t) ((t - 0) * U 0)
    have hr := rate_scale_back hρ hθ (fun g => (hscale g).2) F t
    rw [← hce] at hr
    rw [← hJe'] at hsb
    refine (hsb.trans (mul_le_mul' le_rfl (hr.trans (mul_le_mul' le_rfl hb)))).trans ?_
    rw [← ENNReal.ofReal_mul hA'.le, ← ENNReal.ofReal_mul hJ'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc J' * (A * (C₁ * (t / c) ^ (-(1 / 2) : ℝ))) ≤ C₂ * (t / c) ^ (-(1 / 2) : ℝ) + J' * A * C₁ * (t / c) ^ (-(1 / 2) : ℝ) := by
          have : 0 ≤ C₂ * (t / c) ^ (-(1 / 2) : ℝ) := by positivity
          linarith
      _ = _ := by rw [← hpow]; ring

end DiffusionWaves
