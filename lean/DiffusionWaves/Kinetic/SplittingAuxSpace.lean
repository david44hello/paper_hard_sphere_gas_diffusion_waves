-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxNorm

public import Mathlib.Analysis.Normed.Lp.lpSpace

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Tactic

@[expose] public section

/-! # A Banach space with a weighted supremum and a weighted square mean -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The weights: `e^{-γ (t - a)} ϖ(v)` for the supremum and `e^{2 γ (t - a)} ρ(v)` for the square mean, for the times in `[a, b)`. -/
structure WP where
  a : ℝ
  b : ℝ
  γ : ℝ
  ϖ : Vec3 → ℝ
  ρ : Vec3 → ℝ≥0∞
  hϖ : ∀ v, 0 < ϖ v
  mϖ : Measurable ϖ
  mρ : Measurable ρ

namespace WP

variable (P : WP)

/-- The weight of the supremum. -/
noncomputable def om (z : STV) : ℝ := Real.exp (-(P.γ * (z.1 - P.a))) * P.ϖ z.2.2

/-- The measure of the square mean. -/
noncomputable def mu : Measure STV :=
  ((volume.restrict (Ico P.a P.b)).prod (volume : Measure Phase)).withDensity
    fun z => ENNReal.ofReal (Real.exp (2 * P.γ * (z.1 - P.a))) * P.ρ z.2.2

lemma om_pos (z : STV) : 0 < P.om z := mul_pos (Real.exp_pos _) (P.hϖ _)

lemma om_meas : Measurable P.om := by
  have := P.mϖ
  unfold om; fun_prop

end WP

lemma eL_eq (P : WP) {f : STV → ℝ} (hf : Measurable f) : eLpNorm f 2 P.mu = N2 P.a P.b P.γ P.ρ (aE f) := by
  have hρ := P.mρ
  have ha := aE_meas hf
  have h2 : ENNReal.toReal 2 = ((2 : ℕ) : ℝ) := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  swap
  · exact hf.aestronglyMeasurable
  unfold N2 WP.mu
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop), I2_prod (by fun_prop), h2]
  norm_num only [Nat.cast_ofNat]
  congr 1
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  unfold aE
  rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  push_cast
  ring

/-- The space, as a subspace of the product of the bounded functions with `L²`. -/
noncomputable def ZS (P : WP) : Submodule ℝ ((lp (fun _ : STV => ℝ) ⊤) × (Lp ℝ 2 P.mu)) where
  carrier := {x | Measurable (fun z => x.1 z) ∧ (∀ z : STV, z.1 ∉ Ico P.a P.b → x.1 z = 0) ∧ (x.2 : STV → ℝ) =ᵐ[P.mu] fun z => P.om z * x.1 z}
  zero_mem' := by
    refine ⟨measurable_const, fun _ _ => rfl, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 P.mu] with z hz
    change (0 : Lp ℝ 2 P.mu) z = P.om z * 0
    rw [hz, mul_zero]; rfl
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨hx1.add hy1, fun z hz => ?_, ?_⟩
    · change x.1 z + y.1 z = 0
      rw [hx2 z hz, hy2 z hz, add_zero]
    · filter_upwards [Lp.coeFn_add x.2 y.2, hx3, hy3] with z h1 h2 h3
      change (x.2 + y.2 : Lp ℝ 2 P.mu) z = P.om z * (x.1 z + y.1 z)
      rw [h1, Pi.add_apply, h2, h3]; ring
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨hx1.const_mul c, fun z hz => ?_, ?_⟩
    · change c * x.1 z = 0
      rw [hx2 z hz, mul_zero]
    · filter_upwards [Lp.coeFn_smul c x.2, hx3] with z h1 h2
      change (c • x.2 : Lp ℝ 2 P.mu) z = P.om z * (c * x.1 z)
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]; ring

lemma lp_tendsto {x : ℕ → lp (fun _ : STV => ℝ) ⊤} {y : lp (fun _ : STV => ℝ) ⊤} (h : Tendsto x atTop (𝓝 y)) (z : STV) :
    Tendsto (fun n => x n z) atTop (𝓝 (y z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h
  exact lp.norm_apply_le_norm (by norm_num) (x n - y) z

lemma ZS_closed (P : WP) : IsClosed (ZS P : Set ((lp (fun _ : STV => ℝ) ⊤) × (Lp ℝ 2 P.mu))) := by
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hy
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 y.2) := (continuous_snd.tendsto y).comp hy
  have hp := lp_tendsto h1
  refine ⟨measurable_of_tendsto_metrizable (fun n => (hx n).1) (tendsto_pi_nhds.mpr hp), fun z hz => ?_, ?_⟩
  · refine tendsto_nhds_unique (hp z) ?_
    have : (fun n => (x n).1 z) = fun _ => 0 := funext fun n => (hx n).2.1 z hz
    rw [this]; exact tendsto_const_nhds
  · have hm := tendstoInMeasure_of_tendsto_Lp h2
    obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ z ∂P.mu, ∀ n, (x n).2 z = P.om z * (x n).1 z := ae_all_iff.mpr fun n => (hx n).2.2
    filter_upwards [hae, hall] with z h3 h4
    refine tendsto_nhds_unique h3 ?_
    simp_rw [h4]
    exact ((hp z).comp hns.tendsto_atTop).const_mul _

noncomputable instance (P : WP) : CompleteSpace (ZS P) := (ZS_closed P).completeSpace_coe

variable {P : WP}

/-- The function that belongs to an element of the space. -/
noncomputable def ev (u : ZS P) (z : STV) : ℝ := P.om z * u.1.1 z

lemma ev_meas (u : ZS P) : Measurable (ev u) := P.om_meas.mul u.2.1

lemma ev_off (u : ZS P) {z : STV} (hz : z.1 ∉ Ico P.a P.b) : ev u z = 0 := by unfold ev; rw [u.2.2.1 z hz, mul_zero]

lemma ev_add (u w : ZS P) (z : STV) : ev (u + w) z = ev u z + ev w z := by
  change P.om z * (u.1.1 z + w.1.1 z) = _; unfold ev; ring

lemma ev_sub (u w : ZS P) (z : STV) : ev (u - w) z = ev u z - ev w z := by
  change P.om z * (u.1.1 z - w.1.1 z) = _; unfold ev; ring

lemma ev_smul (c : ℝ) (u : ZS P) (z : STV) : ev (c • u) z = c * ev u z := by
  change P.om z * (c * u.1.1 z) = _; unfold ev; ring

lemma ev_zero (z : STV) : ev (0 : ZS P) z = 0 := by
  change P.om z * 0 = 0; rw [mul_zero]

lemma ev_abs (u : ZS P) (z : STV) : |ev u z| ≤ ‖u‖ * P.om z := by
  unfold ev
  rw [abs_mul, abs_of_pos (P.om_pos z), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (P.om_pos z).le
  exact (lp.norm_apply_le_norm (by norm_num) u.1.1 z).trans (norm_fst_le u.1)

lemma ev_L2 (u : ZS P) : N2 P.a P.b P.γ P.ρ (aE (ev u)) ≤ ENNReal.ofReal ‖u‖ := by
  rw [← eL_eq P (ev_meas u)]
  have h1 : eLpNorm (ev u) 2 P.mu = eLpNorm (u.1.2 : STV → ℝ) 2 P.mu := eLpNorm_congr_ae (u.2.2.2.mono fun z hz => hz.symm)
  rw [h1, ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_snd_le u.1)

lemma ev_ext {u w : ZS P} (h : ∀ z, ev u z = ev w z) : u = w := by
  have h1 : ∀ z, u.1.1 z = w.1.1 z := fun z => mul_left_cancel₀ (P.om_pos z).ne' (h z)
  refine Subtype.ext (Prod.ext (lp.ext (funext h1)) (Lp.ext ?_))
  filter_upwards [u.2.2.2, w.2.2.2] with z h2 h3
  rw [h2, h3, h1]

/-- The construction of elements. -/
lemma mkZ {f : STV → ℝ} (hf : Measurable f) (h0 : ∀ z : STV, z.1 ∉ Ico P.a P.b → f z = 0) {A : ℝ} (hA : 0 ≤ A)
    (h1 : ∀ z : STV, z.1 ∈ Ico P.a P.b → |f z| ≤ A * P.om z) (h2 : N2 P.a P.b P.γ P.ρ (aE f) ≤ ENNReal.ofReal A) :
    ∃ u : ZS P, (∀ z, ev u z = f z) ∧ ‖u‖ ≤ A := by
  have h1' : ∀ z, |f z| ≤ A * P.om z := fun z => by
    by_cases hz : z.1 ∈ Ico P.a P.b
    · exact h1 z hz
    · rw [h0 z hz, abs_zero]; exact mul_nonneg hA (P.om_pos z).le
  have hq : ∀ z, ‖f z / P.om z‖ ≤ A := fun z => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (P.om_pos z), div_le_iff₀ (P.om_pos z)]; exact h1' z
  have hm : Memℓp (fun z => f z / P.om z) ⊤ := memℓp_infty_iff.mpr ⟨A, by rintro _ ⟨z, rfl⟩; exact hq z⟩
  let φ : lp (fun _ : STV => ℝ) ⊤ := ⟨fun z => f z / P.om z, hm⟩
  have hφ : ∀ z, P.om z * φ z = f z := fun z => mul_div_cancel₀ _ (P.om_pos z).ne'
  have hL : eLpNorm f 2 P.mu ≤ ENNReal.ofReal A := by rw [eL_eq P hf]; exact h2
  have hM : MemLp f 2 P.mu := (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hL.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨(φ, hM.toLp f), ?_, ?_, ?_⟩, hφ, ?_⟩
  · exact hf.div P.om_meas
  · intro z hz
    change f z / P.om z = 0
    rw [h0 z hz, zero_div]
  · filter_upwards [hM.coeFn_toLp] with z hz
    rw [hz]; exact (hφ z).symm
  · change max ‖φ‖ ‖hM.toLp f‖ ≤ A
    refine max_le (lp.norm_le_of_forall_le hA hq) ?_
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hA hL

/-- A bound for the norm from bounds for the function. -/
lemma norm_leZ (u : ZS P) {A : ℝ} (hA : 0 ≤ A) (h1 : ∀ z : STV, z.1 ∈ Ico P.a P.b → |ev u z| ≤ A * P.om z)
    (h2 : N2 P.a P.b P.γ P.ρ (aE (ev u)) ≤ ENNReal.ofReal A) : ‖u‖ ≤ A := by
  obtain ⟨w, hw, hn⟩ := mkZ (P := P) (ev_meas u) (fun z hz => ev_off u hz) hA h1 h2
  rwa [ev_ext (u := u) (w := w) fun z => (hw z).symm]

/-- Evaluation at a point is linear and continuous. -/
noncomputable def evL (z : STV) : ZS P →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun u => ev u z, map_add' := fun u w => ev_add u w z, map_smul' := fun c u => ev_smul c u z } (P.om z)
    fun u => by
      change ‖ev u z‖ ≤ _
      rw [Real.norm_eq_abs, mul_comm]; exact ev_abs u z

lemma evL_apply (z : STV) (u : ZS P) : evL z u = ev u z := rfl

end DiffusionWaves.SplitAux
