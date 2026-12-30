-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.Normalized

public import DiffusionWaves.Kinetic.Splitting

public import DiffusionWaves.Kinetic.GasLateAuxS

public import DiffusionWaves.Line.Bound

public import DiffusionWaves.Kinetic.GasLeFluidAuxI

public import GasFollowsEuler.Steps.ScaledFlowAuxCore

public import GasFollowsEuler.Steps.ConvergeAux

import Mathlib.Tactic

@[expose] public section

/-!
# The mass coordinate of a gas for late times, with any starting time
-/

namespace DiffusionWaves.FB.MN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- A finite number of `[0, ∞]` is at most a positive real number. -/
lemma majorant {e : ℝ≥0∞} (he : e < ⊤) : ∃ A > (0 : ℝ), e ≤ ENNReal.ofReal A := by
  refine ⟨e.toReal + 1, by positivity, ?_⟩
  calc
    e = ENNReal.ofReal e.toReal := (ENNReal.ofReal_toReal he.ne).symm
    _ ≤ ENNReal.ofReal (e.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

/-- The flux of mass of the mean, without a condition on the size of the deviation. -/
lemma flux_eq (h : Gs p ε a b f f₀) {t : ℝ} (ht : t ∈ Ico (a + 1) b) (x : ℝ) :
    massFlux (fun v => moll f t (x, v)) = mm a b f 1 t x := by
  obtain ⟨Ks, hKs⟩ := std_pbd' (p := p) (by linarith [h.hp])
  have hm : ∀ j, mF (fun v => stdGas v + DM a b f t x v) j = ![1, 0, 0, 0, 3, 0, 0, 0, 0] j + mm a b f j t x := by
    intro j
    rw [← std_mom, ← h.DM_mom t x j]
    unfold mF
    rw [← integral_add (mF_int hKs h.hp j) (mF_int (h.DM_pbd t x) h.hp j)]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  have hc := h.moll_eq t x ht
  have e1 : massFlux (fun v => moll f t (x, v)) = mF (fun v => stdGas v + DM a b f t x v) 1 := by
    refine integral_congr_ae ?_
    filter_upwards [hc] with v hv
    rw [hv, (phi_vals v).2.1]
    ring
  rw [e1, hm]
  simp

/-- The norm of the Maxwellian is finite. -/
lemma gas_norm (hp : 0 ≤ p) : phaseNorm p (eqGas 1 0 1) < ⊤ := by
  obtain ⟨K, hK⟩ := std_pbd' hp
  refine (ConvergeAux.phaseNorm_le_of_ae (W := K) ?_).trans_lt ENNReal.ofReal_lt_top
  have h1 : ∀ᵐ z : Phase, |stdGas z.2| ≤ K * ang z.2 ^ (-p) := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hK.bd
  filter_upwards [h1] with z hz
  have h2 := Real.rpow_pos_of_pos (ang_pos z.2) p
  rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm] at hz
  exact hz

/-- The distance of the gas from the Maxwellian is bounded for all times. -/
lemma all_near (H : CitedInputs) (hp : 6 < p) (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hn : phaseNorm p f₀ < ⊤)
    (he : relEnt f₀ (eqGas 1 0 1) < ⊤) : ∃ W > (0 : ℝ), ∀ t ≥ 0, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal W := by
  obtain ⟨h, hh, hh₀⟩ := majorant he
  obtain ⟨D, _, _, _, hD⟩ := theorem_2_2 H hp (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num) hh.le
  have hfin : ENNReal.ofReal D * max 1 (phaseNorm p f₀) + phaseNorm p (eqGas 1 0 1) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (max_lt (by simp) hn), gas_norm (by linarith)⟩
  obtain ⟨W, hW, hW'⟩ := majorant hfin
  refine ⟨W, hW, fun t ht => le_trans ?_ hW'⟩
  have h1 := SFlow.phaseNorm_triangle p (f t) (fun _ => 0) (eqGas 1 0 1)
  have h2 : phaseNorm p (fun z => f t z - 0) = phaseNorm p (f t) := by simp only [sub_zero]
  have h3 : phaseNorm p (fun z => (0 : ℝ) - eqGas 1 0 1 z) = phaseNorm p (eqGas 1 0 1) := by
    unfold phaseNorm
    simp only [zero_sub, abs_neg]
  rw [h2, h3] at h1
  exact h1.trans (add_le_add ((hD f f₀ hf hh₀).1 t ht) le_rfl)

/-- The flux of mass through `x = 0` is integrable over bounded intervals of times. -/
lemma flux_int (H : CitedInputs) (hp : 6 < p) (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hn : phaseNorm p f₀ < ⊤)
    (he : relEnt f₀ (eqGas 1 0 1) < ⊤) {c d : ℝ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    IntervalIntegrable (fun r => massFlux (fun v => moll f r (0, v))) volume c d := by
  obtain ⟨W, hW, hnear⟩ := all_near H hp hf hn he
  have hcb : c < max c d + 3 := by linarith [le_max_left c d]
  have hdb : d < max c d + 3 := by linarith [le_max_right c d]
  have hG : Gs p W 0 (max c d + 3) f f₀ := ⟨hp, le_rfl, by linarith [le_max_left c d], hW.le, hf, fun t ht => hnear t ht.1⟩
  have h1 : Continuous fun r => mm 0 (max c d + 3) f 1 r 0 :=
    (mol_smooth ts_chi ts_chi (hG.qm_av 1)).continuous.comp (by fun_prop : Continuous fun r : ℝ => (r, (0 : ℝ)))
  refine (h1.intervalIntegrable c d).congr ?_
  intro r hr
  have h2 := uIoc_subset_uIcc hr
  refine (flux_eq hG ⟨?_, ?_⟩ 0).symm
  · rw [zero_add]
    exact (le_min hc hd).trans h2.1
  · exact h2.2.trans_lt (max_lt hcb hdb)

/-- The change of the starting time adds a constant to the mass coordinate. -/
lemma massY_shift (H : CitedInputs) (hp : 6 < p) (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hn : phaseNorm p f₀ < ⊤)
    (he : relEnt f₀ (eqGas 1 0 1) < ⊤) {ts σ t : ℝ} (hts : 1 ≤ ts) (hσ : 1 ≤ σ) (ht : 1 ≤ t) (x : ℝ) :
    massY σ f t x = massY ts f t x + ∫ r in ts..σ, massFlux (fun v => moll f r (0, v)) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (flux_int H hp hf hn he hts hσ) (flux_int H hp hf hn he hσ ht)
  unfold massY
  linarith

/-- The specific volume in terms of the density. -/
lemma tau_eq {V : FluidPar} (hV : IsGasPar V) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    (ρ * θ) ^ (-(1 / V.γ)) * Real.exp ((3 / 2 * Real.log θ - Real.log ρ) / V.cp) = ρ⁻¹ := by
  calc
    _ = Real.exp (-Real.log ρ) := by
      rw [Real.rpow_def_of_pos (mul_pos hρ hθ), Real.log_mul hρ.ne' hθ.ne', ← Real.exp_add, FluidPar.cp, hV.γ_eq]
      congr 1
      ring
    _ = ρ⁻¹ := by rw [Real.exp_neg, Real.exp_log hρ]

/-- For late times the density and the velocity of the mean have a mass coordinate. -/
lemma late_mc (H : CitedInputs) (hp : 6 < p) (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hn : phaseNorm p f₀ < ⊤)
    (he : relEnt f₀ (eqGas 1 0 1) < ⊤) : ∃ a ≥ (1 : ℝ), ∃ ε : ℝ, cq p * ε ≤ 1 / 50 ∧ ∀ b > a + 2, Gs p ε a b f f₀ ∧
      MC (Ioo (a + 1) b) (rhx (mm a b f)) (ux (mm a b f) 0) (massY (a + 1) f) := by
  obtain ⟨P, hP, hP₀⟩ := majorant hn
  obtain ⟨h, hh, hh₀⟩ := majorant he
  obtain ⟨γ, hγ, C₀, hC₀, ε₀, hε₀, hsplit⟩ := split_exists H hp hP hh.le
  obtain ⟨Cr, hCr, hrate⟩ := rate_normalized H hp hP hh
  have hcq := cq_nonneg p
  set ε := min ε₀ (1 / (50 * (cq p + 1))) with hε
  have hε0 : 0 < ε := lt_min hε₀.1 (by positivity)
  have e5 : cq p * ε ≤ 1 / 50 := by
    have h1 : ε ≤ 1 / (50 * (cq p + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨a, ha, hsm⟩ := GL.small_pow (K := Cr) hε0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have near : ∀ (b : ℝ), ∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε :=
    fun b t ht => ((hrate _ _ hf hP₀ hh₀).1 t (by linarith [ht.1])).trans (ENNReal.ofReal_le_ofReal (hsm t ht.1))
  refine ⟨a, ha, ε, e5, fun b hb => ?_⟩
  have hG : Gs p ε a (b + 1) f f₀ := ⟨hp, by linarith, by linarith, hε0.le, hf, near _⟩
  obtain ⟨d₁, g, s, hS⟩ := hsplit ε ⟨hε0, min_le_left _ _⟩ a (b + 1) f f₀ (by linarith) (by linarith) hf hP₀ hh₀ (near _)
  have hbb : b < b + 1 := by linarith
  have hG' : Gs p ε a b f f₀ := ⟨hp, by linarith, hb, hε0.le, hf, near _⟩
  exact ⟨hG', hG'.mc e5 (fun k => GL.mm_L2 hG hS hγ.1 hbb k) isOpen_Ioo Ioo_subset_Ico_self⟩

/-- For late times the inverse of the mass coordinate has the derivatives `τ` and `u`. -/
theorem coordinates (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {ts σ : ℝ} (hp : 6 < p) (hts : 1 ≤ ts) (hσ : 1 ≤ σ)
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (eqGas 1 0 1) < ⊤) :
    ∃ d : ℝ, ∃ X : ℝ → ℝ → ℝ, ∀ᶠ t in atTop, (∀ x, X t (massY ts f t x + d) = x) ∧
      (∀ y, HasDerivAt (X t) ((gasFlow V σ f).τ V t y) y) ∧ (∀ y, HasDerivAt (fun r => X r y) ((gasFlow V σ f).u t y) t) := by
  obtain ⟨a, ha, ε, e5, hmc⟩ := late_mc H hp hf hn he
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ r in (a + 1)..σ, massFlux (fun v => moll f r (0, v)) := ⟨_, rfl⟩
  set Y := massY (a + 1) f with hY
  have ha1 : 1 ≤ a + 1 := by linarith
  have eσ : ∀ t ≥ (1 : ℝ), ∀ x, massY σ f t x = Y t x + c := fun t ht x => by
    rw [hc]; exact massY_shift H hp hf hn he ha1 hσ ht x
  refine ⟨∫ r in ts..σ, massFlux (fun v => moll f r (0, v)), fun t y => Xi Y t (y - c), ?_⟩
  filter_upwards [eventually_gt_atTop (a + 1)] with t ht
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨hG, h⟩ := hmc (t + 2) (by linarith)
  have hJ : t ∈ Ioo (a + 1) (t + 2) := ⟨ht, by linarith⟩
  have hI : t ∈ Ico (a + 1) (t + 2) := ⟨ht.le, by linarith⟩
  have epos : ∀ y, posX σ f t y = Xi Y t (y - c) := fun y => by
    have h1 : massY σ f t (Xi Y t (y - c)) = y := by rw [eσ t ht1, h.right hJ]; ring
    have h2 : posX σ f t (massY σ f t (Xi Y t (y - c))) = Xi Y t (y - c) :=
      Function.leftInverse_invFun (GF.massY_inj hG e5 σ hI) _
    rwa [h1] at h2
  refine ⟨fun x => ?_, fun y => ?_, fun y => ?_⟩
  · rw [← massY_shift H hp hf hn he hts hσ ht1 x, eσ t ht1, add_sub_cancel_right]
    exact h.left hJ x
  · have h1 := (h.hasDyX hJ (y - c)).comp_sub_const y c
    refine h1.congr_deriv ?_
    obtain ⟨s1, -, s3, -⟩ := hG.state e5 hI (Xi Y t (y - c))
    obtain ⟨r1, -, r3⟩ := hG.rlo e5 t (Xi Y t (y - c))
    have h2 := tau_eq hV (show 0 < rhx (mm a (t + 2) f) t (Xi Y t (y - c)) by linarith)
      (show 0 < thx (mm a (t + 2) f) t (Xi Y t (y - c)) by linarith)
    rw [← h2, ← s1, ← s3, ← epos y]
    rfl
  · have h1 := h.hasDtX hJ (y - c)
    refine h1.congr_deriv ?_
    rw [← (hG.state e5 hI (Xi Y t (y - c))).2.1 0, ← epos y]
    rfl

end DiffusionWaves.FB.MN
