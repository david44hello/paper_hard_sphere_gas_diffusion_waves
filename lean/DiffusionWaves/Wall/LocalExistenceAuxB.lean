-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxA

public import GasFollowsEuler.Steps.LocalExistenceAuxE

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-- A pointwise bound gives a bound for the norm. -/
lemma wl_adm {p a : ℝ} {g : Vec3 → ℝ} (hg : WLVel p a g) : VelAdm p a g := by
  refine ⟨hg.1, fun v => (hg.2 v).1, essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (hg.2 v).1]
  exact (hg.2 v).2

/-- The largest function with the bound `a`. -/
noncomputable def wlCeil (p a : ℝ) (v : Vec3) : ℝ := a / ang v ^ p

lemma wl_ceil_vel {p a : ℝ} (ha : 0 ≤ a) : WLVel p a (wlCeil p a) := by
  refine ⟨measurable_const.div (wl_pow_meas p), fun v => ?_⟩
  have hv := wl_pow_pos p v
  refine ⟨div_nonneg ha hv.le, ?_⟩
  unfold wlCeil
  rw [mul_div_cancel₀ _ hv.ne']

lemma wl_le_ceil {p a : ℝ} {g : Vec3 → ℝ} (hg : WLVel p a g) (v : Vec3) : g v ≤ wlCeil p a v := by
  refine (le_div_iff₀ (wl_pow_pos p v)).mpr ?_
  rw [mul_comm]
  exact (hg.2 v).2

lemma wl_kernel_int {p η C c a : ℝ} (hc : LocalAux.Consts p η C c) (ha : 0 ≤ a) {g : Vec3 → ℝ} (hg : WLVel p a g) (v : Vec3) :
    Integrable (LocalAux.gK g g v) ((volume : Measure Vec3).prod sphereProb) :=
  LocalAux.gK_integrable hg.1 (fun w => (hg.2 w).1) (hc.gain a ha g (wl_adm hg) v).1

lemma wl_gain_mono {p η C c a : ℝ} (hc : LocalAux.Consts p η C c) (ha : 0 ≤ a) {g h : Vec3 → ℝ} (hg : WLVel p a g) (hh : WLVel p a h)
    (hgh : g ≤ h) (v : Vec3) : Qplus g g v ≤ Qplus h h v := by
  rw [LocalAux.Qplus_eq_gK (wl_kernel_int hc ha hg v), LocalAux.Qplus_eq_gK (wl_kernel_int hc ha hh v)]
  refine integral_mono (wl_kernel_int hc ha hg v) (wl_kernel_int hc ha hh v) fun q => ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hgh _) (hgh _) (hg.2 _).1 (hh.2 _).1) (norm_nonneg _)

lemma wl_loss_mono {p η C c a : ℝ} (hc : LocalAux.Consts p η C c) (ha : 0 ≤ a) {g h : Vec3 → ℝ} (hg : WLVel p a g) (hh : WLVel p a h)
    (hgh : g ≤ h) (v : Vec3) : nu g v ≤ nu h v :=
  integral_mono (hc.loss a ha g (wl_adm hg) v).1 (hc.loss a ha h (wl_adm hh) v).1 fun w =>
    mul_le_mul_of_nonneg_left (hgh w) (norm_nonneg _)

lemma wl_gain_limit {p η C c a : ℝ} (hc : LocalAux.Consts p η C c) (ha : 0 ≤ a) {g : ℕ → Vec3 → ℝ} {g' : Vec3 → ℝ}
    (hg : ∀ n, WLVel p a (g n)) (hg' : WLVel p a g') (h : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (g' v))) (v : Vec3) :
    Tendsto (fun n => Qplus (g n) (g n) v) atTop (𝓝 (Qplus g' g' v)) := by
  rw [LocalAux.Qplus_eq_gK (wl_kernel_int hc ha hg' v)]
  have he : (fun n => Qplus (g n) (g n) v) = fun n => ∫ q, LocalAux.gK (g n) (g n) v q ∂((volume : Measure Vec3).prod sphereProb) := by
    funext n
    exact LocalAux.Qplus_eq_gK (wl_kernel_int hc ha (hg n) v)
  rw [he]
  refine tendsto_integral_of_dominated_convergence (LocalAux.gK (wlCeil p a) (wlCeil p a) v)
    (fun n => (wl_kernel_int hc ha (hg n) v).aestronglyMeasurable) (wl_kernel_int hc ha (wl_ceil_vel ha) v)
    (fun n => Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
  · have h1 := ((hg n).2 (vPost v q.1 q.2.1)).1
    have h2 := ((hg n).2 (wPost v q.1 q.2.1)).1
    rw [Real.norm_of_nonneg (show 0 ≤ LocalAux.gK (g n) (g n) v q from mul_nonneg (norm_nonneg _) (mul_nonneg h1 h2))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (wl_le_ceil (hg n) _) (wl_le_ceil (hg n) _) h2 (h1.trans (wl_le_ceil (hg n) _)))
      (norm_nonneg _)
  · exact ((h _).mul (h _)).const_mul _

lemma wl_loss_limit {p η C c a : ℝ} (hc : LocalAux.Consts p η C c) (ha : 0 ≤ a) {g : ℕ → Vec3 → ℝ} {g' : Vec3 → ℝ}
    (hg : ∀ n, WLVel p a (g n)) (h : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (g' v))) (v : Vec3) :
    Tendsto (fun n => nu (g n) v) atTop (𝓝 (nu g' v)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => ‖v - w‖ * wlCeil p a w)
    (fun n => (hc.loss a ha _ (wl_adm (hg n)) v).1.aestronglyMeasurable) (hc.loss a ha _ (wl_adm (wl_ceil_vel ha)) v).1
    (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => (h w).const_mul _)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) ((hg n).2 w).1)]
  exact mul_le_mul_of_nonneg_left (wl_le_ceil (hg n) w) (norm_nonneg _)

lemma wl_raw_eq (b C : ℝ) (g h : Vec3 → ℝ) (v : Vec3) :
    wlRaw b C g h v = Qplus g g v + (wlRate b C v - nu h v) * g v := by
  unfold wlRaw Q
  ring

/-- The velocity estimates and continuity on a polynomially bounded order interval. -/
lemma wl_velocity {p : ℝ} (hp : 6 < p) :
    ∃ C ≥ (1 : ℝ), WLEst p C := by
  obtain ⟨η, C₀, c, hc⟩ := LocalAux.exists_consts hp
  have hC₀ := hc.one_le_C
  have hc₀ := hc.one_le_c
  refine ⟨C₀ + c, by linarith, ?_⟩
  have hrate : ∀ b ≥ (1 : ℝ), ∀ a ∈ Icc (0 : ℝ) (2 * b), ∀ h : Vec3 → ℝ, WLVel p a h → ∀ v, nu h v ≤ wlRate b (C₀ + c) v := by
    intro b hb a ha h hh v
    refine (hc.loss a ha.1 h (wl_adm hh) v).2.trans ?_
    unfold wlRate
    refine mul_le_mul_of_nonneg_right ?_ (ang_pos v).le
    exact mul_le_mul (by linarith) ha.2 ha.1 (by linarith)
  constructor
  · intro f hf
    exact LocalAux.nuF_meas hf
  · intro b hb a ha g h hg hh v
    rw [wl_raw_eq]
    exact add_nonneg (LocalAux.Qplus_nonneg (fun w => (hg.2 w).1) (fun w => (hg.2 w).1) v)
      (mul_nonneg (sub_nonneg.mpr (hrate b hb a ha h hh v)) (hg.2 v).1)
  · intro b hb a ha g h g' h' hg hh hg' hh' h₁ h₂ v
    rw [wl_raw_eq, wl_raw_eq]
    refine add_le_add (wl_gain_mono hc ha.1 hg hg' h₁ v) ?_
    exact mul_le_mul (by linarith [wl_loss_mono hc ha.1 hh' hh h₂ v]) (h₁ v) (hg.2 v).1
      (sub_nonneg.mpr (hrate b hb a ha h' hh' v))
  · intro b hb a ha g hg v
    rw [wl_raw_eq]
    have h1 := (hc.gain a ha.1 g (wl_adm hg) v).2
    have h2 := hrate b hb a ha g hg v
    have h3 : 0 ≤ nu g v := LocalAux.nu_nonneg (fun w => (hg.2 w).1) v
    have h4 := mul_le_mul_of_nonneg_left (hg.2 v).2 (sub_nonneg.mpr h2)
    have h5 : 0 ≤ η * a * nu g v := mul_nonneg (mul_nonneg hc.η_pos.le ha.1) h3
    have h6 : C₀ * a ^ 2 ≤ wlK b (C₀ + c) := by
      unfold wlK
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ ha.1 ha.2 2) (sq_nonneg _) (by linarith)
    calc _ = ang v ^ p * Qplus g g v + (wlRate b (C₀ + c) v - nu g v) * (ang v ^ p * g v) := by ring
      _ ≤ ((1 - η) * a * nu g v + C₀ * a ^ 2) + (wlRate b (C₀ + c) v - nu g v) * a := add_le_add h1 h4
      _ ≤ _ := by linarith
  · intro b _ a ha g h g' h' hg hh hg' _ h₁ h₂ v
    simp only [wl_raw_eq]
    exact (wl_gain_limit hc ha.1 hg hg' h₁ v).add ((tendsto_const_nhds.sub (wl_loss_limit hc ha.1 hh h₂ v)).mul (h₁ v))

end DiffusionWaves
