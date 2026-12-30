-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import GasFollowsEuler.Steps.EntropyCutoffAux

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### Reflection of the velocity -/

lemma flip_apply (v : Vec3) (i : Fin 3) :
    mirrorV v i = v i - 2 * v 0 * (if i = 0 then 1 else 0) := by
  simp only [mirrorV, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e1, stdBasis_apply]

lemma flip_zero (v : Vec3) : mirrorV v 0 = -v 0 := by
  simp [flip_apply] <;> ring

lemma flip_one (v : Vec3) : mirrorV v 1 = v 1 := by
  simp [flip_apply]

lemma flip_two (v : Vec3) : mirrorV v 2 = v 2 := by
  simp [flip_apply]

lemma flip_flip (v : Vec3) : mirrorV (mirrorV v) = v := by
  ext i
  rw [flip_apply, flip_zero, flip_apply]
  ring

lemma flip_norm (v : Vec3) : ‖mirrorV v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_vec3, norm_sq_vec3 v, flip_zero, flip_one, flip_two, neg_sq]

noncomputable def flipIso : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := mirrorV
      map_add' := fun v w => by
        ext i
        simp only [flip_apply, PiLp.add_apply]
        ring
      map_smul' := fun c v => by
        ext i
        simp only [flip_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring } flip_flip
  norm_map' := flip_norm

lemma flip_mp : MeasurePreserving mirrorV (volume : Measure Vec3) volume := by
  exact flipIso.measurePreserving

lemma flip_emb : MeasurableEmbedding mirrorV := by
  exact flipIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding

lemma flip_gas (ρ θ : ℝ) (v : Vec3) :
    maxwellian ρ 0 θ (mirrorV v) = maxwellian ρ 0 θ v := by
  simp [maxwellian, flip_norm]

noncomputable def incoming : Measure Vec3 :=
  volume.restrict {v : Vec3 | v 0 < 0}

lemma incoming_meas : MeasurableSet {v : Vec3 | v 0 < 0} := by
  exact measurableSet_lt (by fun_prop) measurable_const

lemma incoming_ae : ∀ᵐ v ∂incoming, v 0 < 0 := by
  exact ae_restrict_mem incoming_meas

lemma incoming_flux (ρ θ : ℝ) :
    (∫ v, |v 0| * maxwellian ρ 0 θ v ∂incoming) = wallFlux ρ θ := by
  have ho : MeasurableSet {v : Vec3 | 0 < v 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  unfold incoming wallFlux
  rw [← integral_indicator incoming_meas, ← integral_indicator ho]
  rw [← flip_mp.integral_comp flip_emb
    ({v : Vec3 | 0 < v 0}.indicator (fun v => v 0 * maxwellian ρ 0 θ v))]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [Set.indicator, mem_setOf_eq, flip_zero, neg_pos, flip_gas]
  split_ifs with hv
  · rw [abs_of_neg hv]
  · rfl

/-! ### Convexity and the entropy flux at the wall -/

lemma density_tangent {x y m : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) :
    relDensity y m + Real.log (y / m) * (x - y) ≤ relDensity x m := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h' : (Real.log y - Real.log x + 1) * x ≤ y :=
    (le_div_iff₀ hx).mp (by linarith)
  unfold relDensity
  rw [Real.log_div hy.ne' hm.ne', Real.log_div hx.ne' hm.ne']
  nlinarith

lemma density_mixture {α x c m : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx : 0 < x) (hc : 0 < c) (hm : 0 < m) :
    relDensity ((1 - α) * x + α * (c * m)) m ≤
      relDensity x m + α * Real.log c * (c * m - x) := by
  let z := (1 - α) * x + α * (c * m)
  have hz : 0 < z := by
    rcases eq_or_lt_of_le hα.1 with h | h
    · simp [z, ← h, hx]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hα.2) hx.le) (mul_pos h (mul_pos hc hm))
  have h₁ := mul_le_mul_of_nonneg_left (density_tangent hx hz hm) (sub_nonneg.mpr hα.2)
  have h₂ := mul_le_mul_of_nonneg_left (density_tangent (mul_pos hc hm) hz hm) hα.1
  have h₃ := mul_le_mul_of_nonneg_left (density_tangent hx (mul_pos hc hm) hm) hα.1
  rw [mul_div_cancel_right₀ _ hm.ne'] at h₃
  dsimp only [z] at h₁ h₂
  linear_combination h₁ + h₂ + h₃

lemma density_wall_point {α x j J m ε : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hj : 0 ≤ j) (hJ : 0 < J) (hm : 0 < m) (hε : 0 < ε) :
    relDensity ((1 - α) * x + α * (m / J) * j + ε * m) m ≤
      relDensity (x + ε * m) m +
        α * Real.log (j / J + ε) * (j / J * m - x) := by
  have hx' : 0 < x + ε * m := add_pos_of_nonneg_of_pos hx (mul_pos hε hm)
  have hc : 0 < j / J + ε := add_pos_of_nonneg_of_pos (div_nonneg hj hJ.le) hε
  have h := density_mixture hα hx' hc hm
  rw [show (1 - α) * x + α * (m / J) * j + ε * m =
      (1 - α) * (x + ε * m) + α * ((j / J + ε) * m) by ring,
    show j / J * m - x = (j / J + ε) * m - (x + ε * m) by ring]
  exact h

noncomputable def traceEntropy (M g : Vec3 → ℝ) (ε : ℝ) (v : Vec3) : ℝ :=
  |v 0| * relDensity (g v + ε * M v) (M v)

def BoundarySign (ρ θ : ℝ) (g : Vec3 → ℝ) : Prop :=
  let M := maxwellian ρ 0 θ
  ∀ ε > (0 : ℝ), 0 < wallFlux ρ θ →
    Integrable (fun v : Vec3 => |v 0| * M v) incoming →
    Integrable (fun v : Vec3 => |v 0| * g v) incoming →
    Integrable (traceEntropy M g ε) incoming →
    Integrable (traceEntropy M (g ∘ mirrorV) ε) incoming →
      (∫ v, traceEntropy M (g ∘ mirrorV) ε v ∂incoming) ≤
        ∫ v, traceEntropy M g ε v ∂incoming

lemma boundary_sign_of_law {ρ θ α : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hα : α ∈ Icc (0 : ℝ) 1) {g : Vec3 → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hw : ∀ᵐ v : Vec3 ∂volume, 0 < v 0 →
      g v = (1 - α) * g (mirrorV v) + α * (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux g) :
    BoundarySign ρ θ g := by
  dsimp only [BoundarySign]
  intro ε hε hJ hM hg hin hout
  let M := maxwellian ρ 0 θ
  let j := hitFlux g
  let J := wallFlux ρ θ
  let d := α * Real.log (j / J + ε)
  have hj : 0 ≤ j := by
    change 0 ≤ ∫ v, |v 0| * g v ∂incoming
    exact integral_nonneg fun v => mul_nonneg (abs_nonneg _) (hg0 v)
  have hMi : (∫ v, |v 0| * M v ∂incoming) = J := incoming_flux ρ θ
  have hgi : (∫ v, |v 0| * g v ∂incoming) = j := rfl
  let fluct : Vec3 → ℝ := fun v => j / J * (|v 0| * M v) - |v 0| * g v
  have hfluct : Integrable fluct incoming := (hM.const_mul (j / J)).sub hg
  have hzero : (∫ v, fluct v ∂incoming) = 0 := by
    unfold fluct
    rw [integral_sub (hM.const_mul (j / J)) hg, integral_const_mul, hMi, hgi,
      div_mul_cancel₀ _ hJ.ne', sub_self]
  have hw' : ∀ᵐ v ∂incoming, 0 < mirrorV v 0 →
      g (mirrorV v) = (1 - α) * g (mirrorV (mirrorV v)) +
        α * (maxwellian ρ 0 θ (mirrorV v) / wallFlux ρ θ) * hitFlux g := by
    exact ae_restrict_of_ae (flip_mp.quasiMeasurePreserving.ae hw)
  calc
    (∫ v, traceEntropy M (g ∘ mirrorV) ε v ∂incoming) ≤
        ∫ v, traceEntropy M g ε v + d * fluct v ∂incoming := by
      apply integral_mono_ae hout (hin.add (hfluct.const_mul d))
      filter_upwards [hw', incoming_ae] with v hv hv0
      have hv' : 0 < mirrorV v 0 := by
        rw [flip_zero]
        exact neg_pos.mpr hv0
      have he := hv hv'
      rw [flip_flip, flip_gas] at he
      have hm : 0 < M v := maxwellian_pos hρ hθ 0 v
      have hp := density_wall_point hα (hg0 v) hj hJ hm hε
      change |v 0| * relDensity (g (mirrorV v) + ε * M v) (M v) ≤
        |v 0| * relDensity (g v + ε * M v) (M v) +
          d * (j / J * (|v 0| * M v) - |v 0| * g v)
      rw [he]
      calc
        _ ≤ |v 0| * (relDensity (g v + ε * M v) (M v) +
            d * (j / J * M v - g v)) :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = _ := by ring
    _ = ∫ v, traceEntropy M g ε v ∂incoming := by
      rw [integral_add hin (hfluct.const_mul d), integral_const_mul, hzero, mul_zero, add_zero]

lemma boundary_sign {p ρ θ α T : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hα : α ∈ Icc (0 : ℝ) 1) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Icc 0 T → 0 < s →
      BoundarySign ρ θ (fun v => f s (0, v)) := by
  filter_upwards [hf.wall] with s hs
  intro hsI hs0
  exact boundary_sign_of_law hρ hθ hα (fun v => hf.nonneg s hsI (0, v)) (hs hsI hs0)

/-! ### A majorant in the velocity -/

noncomputable def entDens (ρ θ : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (relDensity (g z) (eqGas ρ 0 θ z))

lemma entDens_meas (ρ θ : ℝ) {g : Phase → ℝ} (hg : Measurable g) :
    Measurable (entDens ρ θ g) := by
  unfold entDens eqGas relDensity maxwellian
  fun_prop

lemma density_upper {x m W : ℝ} (hx : 0 ≤ x) (hm : 0 < m)
    (hW : 0 ≤ W) (hxW : x ≤ W) :
    relDensity x m ≤ x * |Real.log (W + 1) - Real.log m| + m := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [relDensity]
  have hl : Real.log (x / m) ≤ |Real.log (W + 1) - Real.log m| := by
    rw [Real.log_div h.ne' hm.ne']
    exact (sub_le_sub_right (Real.log_le_log h (by linarith : x ≤ W + 1))
      (Real.log m)).trans (le_abs_self _)
  unfold relDensity
  linarith [mul_le_mul_of_nonneg_left hl hx]

noncomputable def velocityEnvelope (p ρ θ W : ℝ) (v : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal |v 0| *
    ENNReal.ofReal (W / ang v ^ p *
      |Real.log (W + 1) - Real.log (maxwellian ρ 0 θ v)| + maxwellian ρ 0 θ v)

lemma envelope_meas (p ρ θ W : ℝ) : Measurable (velocityEnvelope p ρ θ W) := by
  unfold velocityEnvelope ang angR maxwellian
  fun_prop

lemma wall_gas_log {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (v : Vec3) :
    Real.log (maxwellian ρ 0 θ v) =
      Real.log (maxwellian ρ 0 θ 0) - ‖v‖ ^ 2 / (2 * θ) := by
  have he : maxwellian ρ 0 θ v =
      maxwellian ρ 0 θ 0 * Real.exp (-(‖v‖ ^ 2) / (2 * θ)) := by
    simp [maxwellian]
  rw [he, Real.log_mul (maxwellian_pos hρ hθ 0 0).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

lemma wall_gas_weight {p ρ θ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ D ≥ (0 : ℝ), ∀ v : Vec3, ang v ^ p * maxwellian ρ 0 θ v ≤ D := by
  let D := Real.log (maxwellian ρ 0 θ 0) + p / 2 * Real.log (p * θ) + 1 / (2 * θ)
  refine ⟨Real.exp D, (Real.exp_pos _).le, fun v => ?_⟩
  have ha := ang_pos v
  have hc := mul_pos hp hθ
  have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos ha 2) hc)
  rw [Real.log_div (pow_pos ha 2).ne' hc.ne', Real.log_pow, ang_sq] at hl
  norm_num at hl
  have he : p / 2 * ((1 + ‖v‖ ^ 2) / (p * θ)) =
      1 / (2 * θ) + ‖v‖ ^ 2 / (2 * θ) := by
    field_simp
    <;> ring
  have hv := Real.rpow_pos_of_pos ha p
  have hm := maxwellian_pos hρ hθ (0 : Vec3) v
  rw [← Real.exp_log (mul_pos hv hm), Real.log_mul hv.ne' hm.ne',
    Real.log_rpow ha, wall_gas_log hρ hθ]
  apply Real.exp_le_exp.mpr
  unfold D
  linarith only [he, hp, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ p / 2)]

lemma wall_coord_le (v : Vec3) : |v 0| ≤ ang v := by
  apply le_trans _ (norm_le_ang v)
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, norm_sq_vec3]
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

lemma wall_first_moment {p W : ℝ} (hp : 4 < p) (hW : 0 ≤ W)
    {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ W) :
    Integrable (fun v : Vec3 => |v 0| * g v) volume := by
  have hi := (integrable_ang_rpow_neg (α := p - 1) (by linarith)).const_mul W
  refine hi.mono' (by fun_prop) ?_
  filter_upwards [hb] with v hv
  have ha := ang_pos v
  have ha' := Real.rpow_pos_of_pos ha p
  have hg' : g v ≤ W / ang v ^ p := (le_div_iff₀ ha').mpr (by rwa [mul_comm])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg0 v))]
  calc
    _ ≤ ang v * (W / ang v ^ p) :=
      mul_le_mul (wall_coord_le v) hg' (hg0 v) ha.le
    _ = W * ang v ^ (-(p - 1)) := by
      rw [show -(p - 1) = 1 - p by ring, Real.rpow_sub ha, Real.rpow_one]
      ring

lemma wall_density_weight {p ρ θ W : ℝ} (hp : 0 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hW : 0 ≤ W) :
    ∃ C ≥ (0 : ℝ), ∀ v : Vec3,
      ang v ^ (p - 2) * (W / ang v ^ p *
        |Real.log (W + 1) - Real.log (maxwellian ρ 0 θ v)| + maxwellian ρ 0 θ v) ≤ C := by
  obtain ⟨D, hD, hDb⟩ := wall_gas_weight hp hρ hθ
  let L := Real.log (W + 1) - Real.log (maxwellian ρ 0 θ 0)
  let A := |L| + 1 / (2 * θ)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨W * A + D, by positivity, fun v => ?_⟩
  have ha := ang_pos v
  have ha' := Real.rpow_pos_of_pos ha p
  have hl : |Real.log (W + 1) - Real.log (maxwellian ρ 0 θ v)| ≤ A * ang v ^ 2 := by
    rw [wall_gas_log hρ hθ,
      show Real.log (W + 1) - (Real.log (maxwellian ρ 0 θ 0) - ‖v‖ ^ 2 / (2 * θ)) =
        L + ‖v‖ ^ 2 / (2 * θ) by unfold L; ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 2 / (2 * θ)), ang_sq]
    unfold A
    calc
      _ ≤ |L| + ‖v‖ ^ 2 / (2 * θ) + (|L| * ‖v‖ ^ 2 + 1 / (2 * θ)) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have hsq : 1 ≤ ang v ^ 2 := by
    rw [ang_sq]
    linarith [sq_nonneg ‖v‖]
  have hc : ang v ^ p * (W / ang v ^ p) = W := by
    field_simp
  rw [Real.rpow_sub ha, Real.rpow_two, div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos ha 2)).mpr
  rw [mul_add, ← mul_assoc, hc]
  linarith only [mul_le_mul_of_nonneg_left hl hW, hDb v,
    mul_le_mul_of_nonneg_left hsq hD]

lemma envelope_finite {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hW : 0 ≤ W) :
    (∫⁻ v : Vec3, velocityEnvelope p ρ θ W v) ≠ ⊤ := by
  let G : Vec3 → ℝ := fun v => W / ang v ^ p *
    |Real.log (W + 1) - Real.log (maxwellian ρ 0 θ v)| + maxwellian ρ 0 θ v
  have hG : Measurable G := by
    unfold G ang angR maxwellian
    fun_prop
  have hG0 : ∀ v, 0 ≤ G v := by
    intro v
    have ha := Real.rpow_pos_of_pos (ang_pos v) p
    exact add_nonneg (mul_nonneg (div_nonneg hW ha.le) (abs_nonneg _))
      (maxwellian_pos hρ hθ 0 v).le
  obtain ⟨C, hC, hCb⟩ := wall_density_weight (p := p) (by linarith) hρ hθ hW
  have hi := wall_first_moment (p := p - 2) (by linarith) hC hG hG0
    (Eventually.of_forall hCb)
  have he : velocityEnvelope p ρ θ W = fun v => ENNReal.ofReal (|v 0| * G v) := by
    funext v
    exact (ENNReal.ofReal_mul (abs_nonneg _)).symm
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun v => mul_nonneg (abs_nonneg _) (hG0 v))]
  exact ENNReal.ofReal_ne_top

lemma envelope_point {p ρ θ W x : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hW : 0 ≤ W) (v : Vec3) (hx : 0 ≤ x) (hb : ang v ^ p * |x| ≤ W) :
    ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity x (maxwellian ρ 0 θ v)) ≤
      velocityEnvelope p ρ θ W v := by
  have ha : 1 ≤ ang v ^ p := Real.one_le_rpow (one_le_ang v) (by linarith)
  have ha' : 0 < ang v ^ p := by linarith
  rw [abs_of_nonneg hx] at hb
  have hxW : x ≤ W := by
    calc
      x = 1 * x := by ring
      _ ≤ ang v ^ p * x := mul_le_mul_of_nonneg_right ha hx
      _ ≤ W := hb
  have hdiv : x ≤ W / ang v ^ p := (le_div_iff₀ ha').mpr (by rwa [mul_comm])
  have hm := maxwellian_pos hρ hθ (0 : Vec3) v
  unfold velocityEnvelope
  apply mul_le_mul_of_nonneg_left _ (by exact bot_le)
  apply ENNReal.ofReal_le_ofReal
  exact (density_upper hx hm hW hxW).trans
    (add_le_add (mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)) le_rfl)

lemma envelope_ae {p ρ θ W : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hW : 0 ≤ W) {g : Phase → ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hb : mirrorNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ g z ≤ velocityEnvelope p ρ θ W z.2 := by
  have he : ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ mirrorNorm p g := by
    unfold mirrorNorm
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [he] with z hz
  exact envelope_point hp hρ hθ hW z.2 (hg0 z)
    ((ENNReal.ofReal_le_ofReal_iff hW).mp (hz.trans hb))

/-! ### Integrability of the boundary terms -/

lemma wall_gas_integrable {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    Integrable (fun v : Vec3 => |v 0| * maxwellian ρ 0 θ v) incoming := by
  obtain ⟨D, hD, hDb⟩ := wall_gas_weight (p := 5) (by norm_num) hρ hθ
  have hm : Measurable (maxwellian ρ 0 θ) := by
    unfold maxwellian
    fun_prop
  have hi := wall_first_moment (p := 5) (by norm_num) hD hm
    (fun v => (maxwellian_pos hρ hθ 0 v).le) (Eventually.of_forall hDb)
  exact hi.mono_measure Measure.restrict_le_self

lemma wall_flux_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    0 < wallFlux ρ θ := by
  have hi := wall_gas_integrable hρ hθ
  have hn : ∀ v : Vec3, 0 ≤ |v 0| * maxwellian ρ 0 θ v :=
    fun v => mul_nonneg (abs_nonneg _) (maxwellian_pos hρ hθ 0 v).le
  rw [← incoming_flux]
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  have hf : ∀ᵐ v ∂incoming, False := by
    filter_upwards [hz, incoming_ae] with v hv hv0
    have hp := mul_pos (abs_pos.mpr hv0.ne) (maxwellian_pos hρ hθ 0 v)
    exact hp.ne' hv
  have hzero : incoming univ = 0 := by
    simpa [ae_iff] using hf
  rw [incoming, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hzero
  have ho : IsOpen {v : Vec3 | v 0 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have hne : {v : Vec3 | v 0 < 0}.Nonempty := by
    refine ⟨-e1, ?_⟩
    simp [e1, stdBasis_apply]
  exact (ho.measure_pos volume hne).ne' hzero

lemma wall_density_nonneg {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    0 ≤ relDensity x m := by
  have h := density_tangent hx hm hm
  simpa [relDensity, div_self hm.ne'] using h

lemma wall_trace_integrable {p ρ θ W ε : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) (hε : 0 < ε)
    {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ W) :
    Integrable (traceEntropy (maxwellian ρ 0 θ) g ε) volume := by
  let M := maxwellian ρ 0 θ
  let H : Vec3 → ℝ := fun v => relDensity (g v + ε * M v) (M v)
  have hm : ∀ v, 0 < M v := fun v => maxwellian_pos hρ hθ 0 v
  have hx : ∀ v, 0 < g v + ε * M v :=
    fun v => add_pos_of_nonneg_of_pos (hg0 v) (mul_pos hε (hm v))
  have hH : Measurable H := by
    unfold H M relDensity maxwellian
    fun_prop
  have hH0 : ∀ v, 0 ≤ H v := fun v => wall_density_nonneg (hx v) (hm v)
  obtain ⟨D, hD, hDb⟩ := wall_gas_weight (p := p) (by linarith) hρ hθ
  let B := W + ε * D
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨C, hC, hCb⟩ := wall_density_weight (p := p) (by linarith) hρ hθ hB
  refine wall_first_moment (p := p - 2) (by linarith) hC hH hH0 ?_
  filter_upwards [hb] with v hv
  have ha := Real.rpow_pos_of_pos (ang_pos v) p
  have ha1 : 1 ≤ ang v ^ p := Real.one_le_rpow (one_le_ang v) (by linarith)
  have hxb : ang v ^ p * (g v + ε * M v) ≤ B := by
    unfold B M
    linarith only [hv, mul_le_mul_of_nonneg_left (hDb v) hε.le]
  have hxb' : g v + ε * M v ≤ B := by
    exact (le_mul_of_one_le_left (hx v).le ha1).trans hxb
  have hxd : g v + ε * M v ≤ B / ang v ^ p :=
    (le_div_iff₀ ha).mpr (by rwa [mul_comm])
  apply le_trans _ (hCb v)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (ang_pos v) _).le
  exact (density_upper (hx v).le (hm v) hB hxb').trans
    (add_le_add (mul_le_mul_of_nonneg_right hxd (abs_nonneg _)) le_rfl)

noncomputable def wallEntropyFlux (ρ θ ε : ℝ) (g : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, v 0 * relDensity (g v + ε * maxwellian ρ 0 θ v) (maxwellian ρ 0 θ v)

lemma wall_entropy_flux_nonpos {p ρ θ W ε : ℝ} (hp : 6 < p)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hW : 0 ≤ W) (hε : 0 < ε)
    {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hb : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ W)
    (hs : BoundarySign ρ θ g) :
    wallEntropyFlux ρ θ ε g ≤ 0 := by
  let M := maxwellian ρ 0 θ
  have hi := wall_trace_integrable hp hρ hθ hW hε hg hg0 hb
  have hb' : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * (g ∘ mirrorV) v ≤ W := by
    filter_upwards [flip_mp.quasiMeasurePreserving.ae hb] with v hv
    simpa only [Function.comp_apply, ang, flip_norm] using hv
  have hi' := wall_trace_integrable hp hρ hθ hW hε (hg.comp flip_mp.measurable)
    (fun v => hg0 (mirrorV v)) hb'
  have hg' := wall_first_moment (p := p) (by linarith) hW hg hg0 hb
  have hh := hs ε hε (wall_flux_pos hρ hθ) (wall_gas_integrable hρ hθ)
    (hg'.mono_measure Measure.restrict_le_self) (hi.mono_measure Measure.restrict_le_self)
    (hi'.mono_measure Measure.restrict_le_self)
  have ho : MeasurableSet {v : Vec3 | 0 < v 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  have he : (∫ v, traceEntropy M (g ∘ mirrorV) ε v ∂incoming) =
      ∫ v in {v : Vec3 | 0 < v 0}, traceEntropy M g ε v := by
    unfold incoming
    rw [← integral_indicator incoming_meas, ← integral_indicator ho]
    rw [← flip_mp.integral_comp flip_emb
      ({v : Vec3 | 0 < v 0}.indicator (traceEntropy M g ε))]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [Set.indicator, mem_setOf_eq, flip_zero, neg_pos, traceEntropy,
      Function.comp_apply, M, flip_gas, abs_neg]
  change (∫ v, traceEntropy M (g ∘ mirrorV) ε v ∂incoming) ≤
    ∫ v, traceEntropy M g ε v ∂incoming at hh
  rw [he] at hh
  apply le_trans _ (sub_nonpos.mpr hh)
  apply le_of_eq
  unfold wallEntropyFlux incoming
  rw [← integral_indicator ho, ← integral_indicator incoming_meas,
    ← integral_sub (hi.indicator ho) (hi.indicator incoming_meas)]
  apply integral_congr_ae
  filter_upwards [] with v
  rcases lt_trichotomy (v 0) 0 with hv | hv | hv
  · simp [Set.indicator, hv, not_lt.mpr hv.le, traceEntropy, M, abs_of_neg hv]
  · simp [Set.indicator, hv, traceEntropy, M]
  · simp [Set.indicator, hv, not_lt.mpr hv.le, traceEntropy, M, abs_of_pos hv]

/-! ### The spatial cutoff -/

noncomputable def window {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ) (g : X → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ z, {z | x z ≤ (n : ℝ)}.indicator g z ∂μ

lemma window_tendsto {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {x : X → ℝ} {g : X → ℝ≥0∞} (hx : Measurable x) (hg : Measurable g) :
    Tendsto (window μ x g) atTop (𝓝 (∫⁻ z, g z ∂μ)) := by
  let u : ℕ → X → ℝ≥0∞ := fun n => {z | x z ≤ (n : ℝ)}.indicator g
  have hu : ∀ n, Measurable (u n) := fun n =>
    hg.indicator (measurableSet_le hx measurable_const)
  have hmono : Monotone u := by
    intro i j hij z
    by_cases hi : x z ≤ (i : ℝ)
    · have hj : x z ≤ (j : ℝ) := hi.trans (by exact_mod_cast hij)
      simp [u, Set.indicator, hi, hj]
    · simp [u, Set.indicator, hi]
  have hsup : (fun z => ⨆ n, u n z) = g := by
    funext z
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : x z ≤ (n : ℝ) <;> simp [u, Set.indicator, hn]
    · obtain ⟨n, hn⟩ := exists_nat_ge (x z)
      exact le_iSup_of_le n (by simp [u, Set.indicator, hn])
  have hm : Monotone (fun n => ∫⁻ z, u n z ∂μ) := by
    intro i j hij
    exact lintegral_mono (hmono hij)
  have ht := tendsto_atTop_iSup hm
  rw [← lintegral_iSup hu hmono, hsup] at ht
  exact ht

noncomputable def prodMeasure (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc a b)).prod (volume.restrict (Ioi (0 : ℝ)))

noncomputable def localEntropy (ρ θ : ℝ) (f : ℝ → Phase → ℝ)
    (a b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  window (volume.restrict aboveMirror) Prod.fst (entDens ρ θ (f b)) n +
    window (prodMeasure a b) Prod.snd (fun q => entProd (StripTools.sl f q)) n

lemma time_slice_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (b : ℝ) : Measurable (f b) := by
  exact hf.comp (show Measurable (fun z : Phase => (b, z)) by fun_prop)

lemma localEntropy_tendsto (ρ θ : ℝ) {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Tendsto (localEntropy ρ θ f a b) atTop
      (𝓝 (mirrorEnt (f b) (eqGas ρ 0 θ) + wallProd f a b)) := by
  have hsl : Measurable (Function.uncurry (StripTools.sl f)) := by
    exact hf.comp (show Measurable
      (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))) by fun_prop)
  have hd : Measurable (fun q => entProd (StripTools.sl f q)) :=
    StripTools.meas_entProd hsl
  have hp : (∫⁻ q, entProd (StripTools.sl f q) ∂prodMeasure a b) = wallProd f a b := by
    unfold prodMeasure wallProd
    exact lintegral_prod _ hd.aemeasurable
  have h₁ := window_tendsto (volume.restrict aboveMirror) measurable_fst
    (entDens_meas ρ θ (time_slice_meas hf b))
  have h₂ := window_tendsto (prodMeasure a b) measurable_snd hd
  rw [hp] at h₂
  exact h₁.add h₂

def spatialBox (R : ℝ) : Set Phase :=
  {z | z.1 ∈ Ioc (0 : ℝ) (2 * R)}

lemma spatialBox_subset (R : ℝ) : spatialBox R ⊆ aboveMirror := by
  intro z hz
  exact hz.1

lemma spatialBox_meas (R : ℝ) : MeasurableSet (spatialBox R) := by
  exact measurable_fst measurableSet_Ioc

lemma spatialBox_integral (R : ℝ) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z in spatialBox R, G z.2) = ENNReal.ofReal (2 * R) * ∫⁻ v, G v := by
  rw [← lintegral_indicator (spatialBox_meas R)]
  have hm : Measurable ((spatialBox R).indicator (fun z : Phase => G z.2)) :=
    (hG.comp measurable_snd).indicator (spatialBox_meas R)
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ v : Vec3, (spatialBox R).indicator
        (fun z : Phase => G z.2) (x, v) := by
      exact lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ x : ℝ, (Ioc 0 (2 * R)).indicator (fun _ => ∫⁻ v, G v) x := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Ioc (0 : ℝ) (2 * R)
      · simp only [spatialBox, Set.indicator, mem_setOf_eq, hx, if_true]
      · simp only [spatialBox, Set.indicator, mem_setOf_eq, hx, if_false, lintegral_zero]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
        sub_zero, mul_comm]

noncomputable def cutoffFlux (ρ θ : ℝ) (g : Phase → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spatialBox R, ENNReal.ofReal |z.2 0| * entDens ρ θ g z

def CutoffEstimate (K ρ θ : ℝ) (f : ℝ → Phase → ℝ) (a b : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    localEntropy ρ θ f a b n ≤ mirrorEnt (f a) (eqGas ρ 0 θ) +
      ENNReal.ofReal (K * (n : ℝ)⁻¹) * ∫⁻ s in Icc a b, cutoffFlux ρ θ (f s) n

end DiffusionWaves.WallEnt
