-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import BoltzmannRelaxation.Proofs.PartG

public import Mathlib.MeasureTheory.Covering.DensityTheorem

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Solutions that do not depend on `x`: stability in `L¹(⟨v⟩²)` and a measurable choice

`stability` is the estimate behind uniqueness, for two different data.
-/

namespace GasFollowsEuler.Profile

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Functions of `(x, v)` that do not depend on `x` -/

/-- The solution of the homogeneous equation, written without `x`. -/
structure VelSol (p : ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  nonneg : ∀ t ≥ 0, ∀ v, 0 ≤ φ t v
  bounded : ∀ T ≥ 0, ∃ W : ℝ, 0 ≤ W ∧ ∀ t ∈ Icc 0 T, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal W
  init : φ 0 =ᵐ[volume] g₀
  mild : ∀ᵐ v ∂volume, ∀ t ≥ 0, IntervalIntegrable (fun s => Q (φ s) v) volume 0 t ∧
    φ t v = φ 0 v + ∫ s in (0 : ℝ)..t, Q (φ s) v

/-! ### The norm and integrals with the weight `⟨v⟩²` -/

lemma ae_of_norm_le {p M : ℝ} (hM : 0 ≤ M) {a : Vec3 → ℝ} (h : weightedSupENNVel p a ≤ ENNReal.ofReal M) :
    ∀ᵐ v ∂volume, ang v ^ p * |a v| ≤ M := by
  filter_upwards [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume)] with v hv
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hv.trans h)

lemma norm_le_of_ae {p M : ℝ} {a : Vec3 → ℝ} (h : ∀ᵐ v ∂volume, ang v ^ p * |a v| ≤ M) :
    weightedSupENNVel p a ≤ ENNReal.ofReal M := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h] with v hv
  exact ENNReal.ofReal_le_ofReal hv

/-! ### The collision operator -/

lemma measurable_Q_param {α : Type*} [MeasurableSpace α] {g : α → Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : α × Vec3 => Q (g q.1) q.2 := by
  have hm_Qplus : Measurable (fun q : α × Vec3 => Qplus (g q.1) (g q.1) q.2) := by
    have h1 : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2 - q.1.2‖ * (g q.1.1.1 (vPost q.1.1.2 q.1.2 q.2.1) * g q.1.1.1 (wPost q.1.1.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2 - q.1.2‖) := by fun_prop
      have hb : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 => (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1)) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((α × Vec3) × Vec3) × Sphere2 => (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1)) := by
        unfold wPost; fun_prop
      exact ha.mul ((hg.comp hb).mul (hg.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun q : α × Vec3 => nu (g q.1) q.2) := by
    have h1 : Measurable (fun q : (α × Vec3) × Vec3 => ‖q.1.2 - q.2‖ * g q.1.1 q.2) := by
      have ha : Measurable (fun q : (α × Vec3) × Vec3 => ‖q.1.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (α × Vec3) × Vec3 => (q.1.1, q.2)) := by fun_prop
      exact ha.mul (hg.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hg.mul hm_nu)

lemma Q_congr_ae {p : ℝ} (hp : 6 < p) {a b : Vec3 → ℝ} (ham : Measurable a) (hbm : Measurable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (ha : weightedSupENNVel p a < ⊤) (h : a =ᵐ[volume] b) :
    Q a =ᵐ[volume] Q b := by
  have hb : weightedSupENNVel p b < ⊤ := by
    refine lt_of_le_of_lt (essSup_mono_ae ?_) ha
    filter_upwards [h] with v hv
    rw [hv]
  filter_upwards [Qplus_mono_ae hp ham hbm ha0 hb0 ha hb h.le, Qplus_mono_ae hp hbm ham hb0 ha0 hb ha h.symm.le, h]
    with v h1 h2 h3
  have hnu : nu a v = nu b v := by
    refine integral_congr_ae ?_
    filter_upwards [h] with w hw
    rw [hw]
  unfold Q
  rw [le_antisymm h1 h2, h3, hnu]

lemma measurable_slice {f : ℝ → Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) (s : ℝ) : Measurable (f s) :=
  hf.comp (measurable_const.prodMk measurable_id)

lemma ae_Q_congr {p : ℝ} (hp : 6 < p) {f g : ℝ → Vec3 → ℝ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hf0 : ∀ s ≥ 0, ∀ v, 0 ≤ f s v) (hg0 : ∀ s ≥ 0, ∀ v, 0 ≤ g s v)
    (hb : ∀ s ≥ 0, weightedSupENNVel p (g s) < ⊤) (h : ∀ s ≥ 0, f s =ᵐ[volume] g s) :
    ∀ᵐ v ∂(volume : Measure Vec3), ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ici 0)), Q (f s) v = Q (g s) v := by
  refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ).restrict (Ici 0)) (ν := (volume : Measure Vec3))
    (p := fun s v => Q (f s) v = Q (g s) v)
    (measurableSet_eq_fun (measurable_Q_param hf) (measurable_Q_param hg))).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact (Q_congr_ae hp (measurable_slice hg s) (measurable_slice hf s) (hg0 s hs) (hf0 s hs) (hb s hs)
    (h s hs).symm).symm

/-! ### Stability -/

/-- A bound for the integral of `⟨v⟩² |Q(a, a) - Q(b, b)|`. -/
noncomputable def collC (p M : ℝ) : ℝ≥0∞ :=
  4 * (ENNReal.ofReal (2 * 1 * M * M) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))))

lemma collC_lt_top {p M : ℝ} (hp : 6 < p) : collC p M < ⊤ := by
  have h := lintegral_ang_rpow_neg_lt_top (by linarith : 3 < p - 3)
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h) h)

/-! ### One measurable function for a family of solutions -/

lemma VelSol.congr {p : ℝ} (hp : 6 < p) {φ ψ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : VelSol p φ g₀)
    (hm : Measurable (Function.uncurry ψ)) (h0 : ∀ t ≥ 0, ∀ v, 0 ≤ ψ t v)
    (he : ∀ᵐ v ∂volume, ∀ t ≥ 0, ψ t v = φ t v) : VelSol p ψ g₀ := by
  have hs : ∀ t ≥ 0, ψ t =ᵐ[volume] φ t := fun t ht => he.mono fun v hv => hv t ht
  refine ⟨hm, h0, fun T hT => ?_, (hs 0 le_rfl).trans h.init, ?_⟩
  · obtain ⟨W, hW0, hW⟩ := h.bounded T hT
    refine ⟨W, hW0, fun t ht => norm_le_of_ae ?_⟩
    filter_upwards [ae_of_norm_le hW0 (hW t ht), hs t ht.1] with v h1 h2
    rwa [h2]
  · have hfin : ∀ s ≥ 0, weightedSupENNVel p (φ s) < ⊤ := fun s hs => by
      obtain ⟨W, _, hW⟩ := h.bounded s hs
      exact (hW s ⟨hs, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [h.mild, he, ae_Q_congr hp hm h.meas h0 h.nonneg hfin hs] with v h1 h2 h3 t ht
    have h4 : (fun s => Q (φ s) v) =ᵐ[volume.restrict (uIoc 0 t)] fun s => Q (ψ s) v := by
      refine ae_restrict_of_ae_restrict_of_subset (t := Ici 0) ?_ (h3.mono fun s hs => hs.symm)
      rw [uIoc_of_le ht]
      exact fun s hs => hs.1.le
    refine ⟨(h1 t ht).1.congr_ae h4, ?_⟩
    rw [h2 t ht, h2 0 le_rfl, (h1 t ht).2, intervalIntegral.integral_congr_ae_restrict h4]

/-! ### Data far from local equilibrium -/

end GasFollowsEuler.Profile
