-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import GasFollowsEuler.Steps.FluxAux

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import BoltzmannRelaxation.Witness

import Mathlib.Tactic

@[expose] public section

/-!
# The gain term on the paths that end at the wall

The first component of the velocity after a collision is uniformly distributed on an interval whose length is the relative speed. So the
integral of the gain over the other two components is at most the integral of `f f_*`.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The first component of `c + r σ / 2` has a density that is at most `1 / r`. -/
theorem sphere_first_le (c : ℝ) {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal r * ∫⁻ σ : Sphere2, φ (c + r / 2 * σ.1 0) ∂sphereProb ≤ ∫⁻ u, φ u := by
  have hpi := Real.pi_pos
  have h0 : (stdBasis 0 : Vec3) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : Vec3 => v 0) h
    simp [stdBasis] at h1
  have hn : ‖(stdBasis 0 : Vec3)‖ = 1 := by simp [stdBasis]
  have hv : (r / 2) • (stdBasis 0 : Vec3) ≠ 0 := smul_ne_zero (by positivity) h0
  have hvn : ‖(r / 2) • (stdBasis 0 : Vec3)‖ = r / 2 := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
  have h1 := sphere_dot_uniform ((r / 2) • (stdBasis 0 : Vec3)) hv (fun β => φ (c + β)) (hφ.comp (measurable_const_add c))
  simp only [inner_smul_left, inner_stdBasis_left, RCLike.conj_to_real, hvn] at h1
  rw [sphereProb, lintegral_smul_measure, sphereArea_univ_eq, h1, smul_eq_mul]
  have h2 : (∫⁻ β in Ioo (-(r / 2)) (r / 2), φ (c + β)) ≤ ∫⁻ u, φ u :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_add_left_eq_self φ c).le
  have h3 : ENNReal.ofReal r * ((ENNReal.ofReal (4 * Real.pi))⁻¹ * ENNReal.ofReal (2 * Real.pi / (r / 2))) = 1 := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_one]
    congr 1; field_simp; ring
  calc _ = (ENNReal.ofReal r * ((ENNReal.ofReal (4 * Real.pi))⁻¹ * ENNReal.ofReal (2 * Real.pi / (r / 2)))) *
        ∫⁻ β in Ioo (-(r / 2)) (r / 2), φ (c + β) := by ring
    _ ≤ _ := by rw [h3, one_mul]; exact h2

theorem gain_marginal {g : Vec3 → ℝ} (hg : Measurable g) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ v : Vec3, φ (v 0) * QplusENN g g v) ≤ (∫⁻ u, φ u) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (g v * g w) := by
  have hφ0 : Measurable fun v : Vec3 => φ (v 0) := hφ.comp (by fun_prop)
  have hvp : Measurable fun k : (Vec3 × Vec3) × Sphere2 => vPost k.1.1 k.1.2 k.2.1 := by unfold vPost; fun_prop
  have hwp : Measurable fun k : (Vec3 × Vec3) × Sphere2 => wPost k.1.1 k.1.2 k.2.1 := by unfold wPost; fun_prop
  have hex := collision_exchange_lintegral (fun v _ v' w' => φ (v 0) * ENNReal.ofReal (g v' * g w'))
    ((hφ0.comp measurable_fst.fst).mul (((hg.comp measurable_snd.fst).mul (hg.comp measurable_snd.snd)).ennreal_ofReal))
  have h1 : (∫⁻ v : Vec3, φ (v 0) * QplusENN g g v) = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (φ (v 0) * ENNReal.ofReal (g (vPost v w σ.1) * g (wPost v w σ.1))) ∂sphereProb := by
    refine lintegral_congr fun v => ?_
    have hm : Measurable fun k : Vec3 × Sphere2 => ENNReal.ofReal (‖v - k.1‖ * (g (vPost v k.1 k.2.1) * g (wPost v k.1 k.2.1))) := by
      have e1 : Measurable fun k : Vec3 × Sphere2 => vPost v k.1 k.2.1 := by unfold vPost; fun_prop
      have e2 : Measurable fun k : Vec3 × Sphere2 => wPost v k.1 k.2.1 := by unfold wPost; fun_prop
      exact ((show Measurable fun k : Vec3 × Sphere2 => ‖v - k.1‖ by fun_prop).mul ((hg.comp e1).mul (hg.comp e2))).ennreal_ofReal
    unfold QplusENN
    rw [← lintegral_const_mul _ hm.lintegral_prod_right']
    refine lintegral_congr fun w => ?_
    have hmw : Measurable fun σ : Sphere2 => ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) := by
      have e1 : Measurable fun σ : Sphere2 => vPost v w σ.1 := by unfold vPost; fun_prop
      have e2 : Measurable fun σ : Sphere2 => wPost v w σ.1 := by unfold wPost; fun_prop
      exact (measurable_const.mul ((hg.comp e1).mul (hg.comp e2))).ennreal_ofReal
    dsimp only
    rw [← lintegral_const_mul _ hmw]
    refine lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    ring
  rw [h1, hex]
  have hN : Measurable fun k : Vec3 × Vec3 => ENNReal.ofReal (g k.1 * g k.2) := by fun_prop
  rw [← lintegral_const_mul _ hN.lintegral_prod_right']
  refine lintegral_mono fun v => ?_
  have hNv : Measurable fun w : Vec3 => ENNReal.ofReal (g v * g w) := by fun_prop
  dsimp only
  rw [← lintegral_const_mul _ hNv]
  refine lintegral_mono fun w => ?_
  have hσ : Measurable fun σ : Sphere2 => φ (vPost v w σ.1 0) :=
    hφ0.comp (show Measurable fun σ : Sphere2 => vPost v w σ.1 by unfold vPost; fun_prop)
  have h2 : (∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (φ (vPost v w σ.1 0) * ENNReal.ofReal (g v * g w)) ∂sphereProb) =
      (ENNReal.ofReal ‖v - w‖ * ∫⁻ σ : Sphere2, φ (vPost v w σ.1 0) ∂sphereProb) * ENNReal.ofReal (g v * g w) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  rw [h2]
  gcongr
  rcases eq_or_ne v w with h | h
  · subst h; simp
  have h3 := sphere_first_le (1 / 2 * (v 0 + w 0)) (norm_pos_iff.2 (sub_ne_zero.2 h)) hφ
  have h4 : ∀ σ : Sphere2, vPost v w σ.1 0 = 1 / 2 * (v 0 + w 0) + ‖v - w‖ / 2 * σ.1 0 := fun σ => by
    simp [vPost]; ring
  simp only [h4]
  exact h3

/-! ### The change of variables -/

/-- The paths that end at the wall at the time `t`: with `τ = t - s` and `x = - c s` as new variables. -/
theorem time_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {c : X → ℝ} (hc : Measurable c) {Y : Set X} (hY : MeasurableSet Y)
    (hYc : ∀ y ∈ Y, c y < 0) {K : ℝ → ℝ → X → ℝ≥0∞} (hK : Measurable fun k : ℝ × ℝ × X => K k.1 k.2.1 k.2.2) {E : Set ℝ} (hE : MeasurableSet E) :
    (∫⁻ t in E, ∫⁻ y in Y, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-c y) * K (t - s) (-c y * s) y ∂volume ∂μ) =
      ∫⁻ τ : ℝ, ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Y, E.indicator (fun _ => 1) (τ + x / -c y) * K τ x y ∂μ := by
  have hE1 : Measurable (E.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hE
  have hm1 : Measurable fun k : (ℝ × X) × ℝ => ENNReal.ofReal (-c k.1.2) * K (k.1.1 - k.2) (-c k.1.2 * k.2) k.1.2 :=
    (hc.comp measurable_fst.snd).neg.ennreal_ofReal.mul
      (hK.comp ((measurable_fst.fst.sub measurable_snd).prodMk (((hc.comp measurable_fst.snd).neg.mul measurable_snd).prodMk measurable_fst.snd)))
  have hm2 : Measurable fun k : X × ℝ × ℝ => E.indicator (fun _ => 1) (k.2.1 + k.2.2) * (ENNReal.ofReal (-c k.1) * K k.2.1 (-c k.1 * k.2.2) k.1) :=
    (hE1.comp (measurable_snd.fst.add measurable_snd.snd)).mul ((hc.comp measurable_fst).neg.ennreal_ofReal.mul
      (hK.comp (measurable_snd.fst.prodMk (((hc.comp measurable_fst).neg.mul measurable_snd.snd).prodMk measurable_fst))))
  have hm3 : Measurable fun k : (ℝ × ℝ) × X => E.indicator (fun _ => 1) (k.1.1 + k.1.2 / -c k.2) * K k.1.1 k.1.2 k.2 :=
    (hE1.comp (measurable_fst.fst.add (measurable_fst.snd.div (hc.comp measurable_snd).neg))).mul
      (hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  calc (∫⁻ t in E, ∫⁻ y in Y, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-c y) * K (t - s) (-c y * s) y ∂volume ∂μ)
      = ∫⁻ y in Y, ∫⁻ t in E, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-c y) * K (t - s) (-c y * s) y ∂volume ∂volume ∂μ :=
        lintegral_lintegral_swap (hm1.lintegral_prod_right').aemeasurable
    _ = ∫⁻ y in Y, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in E, ENNReal.ofReal (-c y) * K (t - s) (-c y * s) y ∂volume ∂volume ∂μ := by
        refine lintegral_congr fun y => lintegral_lintegral_swap ?_
        exact (hm1.comp (show Measurable fun k : ℝ × ℝ => ((k.1, y), k.2) by fun_prop)).aemeasurable
    _ = ∫⁻ y in Y, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ τ : ℝ, E.indicator (fun _ => 1) (τ + s) * (ENNReal.ofReal (-c y) * K τ (-c y * s) y) ∂volume ∂volume ∂μ := by
        refine lintegral_congr fun y => lintegral_congr fun s => ?_
        rw [← lintegral_indicator hE,
          ← lintegral_add_right_eq_self (E.indicator fun t => ENNReal.ofReal (-c y) * K (t - s) (-c y * s) y) s]
        refine lintegral_congr fun τ => ?_
        by_cases h : τ + s ∈ E
        · simp only [indicator_of_mem h, one_mul, add_sub_cancel_right]
        · simp only [indicator_of_notMem h, zero_mul]
    _ = ∫⁻ y in Y, ∫⁻ τ : ℝ, ∫⁻ s in Ioi (0 : ℝ), E.indicator (fun _ => 1) (τ + s) * (ENNReal.ofReal (-c y) * K τ (-c y * s) y) ∂volume ∂volume ∂μ := by
        refine lintegral_congr fun y => lintegral_lintegral_swap ?_
        exact (hm2.comp (show Measurable fun k : ℝ × ℝ => (y, k.2, k.1) by fun_prop)).aemeasurable
    _ = ∫⁻ y in Y, ∫⁻ τ : ℝ, ∫⁻ x in Ioi (0 : ℝ), E.indicator (fun _ => 1) (τ + x / -c y) * K τ x y ∂volume ∂volume ∂μ := by
        refine setLIntegral_congr_fun hY fun y hy => lintegral_congr fun τ => ?_
        obtain ⟨a, ha⟩ : ∃ a, a = -c y := ⟨_, rfl⟩
        have ha0 : 0 < a := by rw [ha]; exact neg_pos.2 (hYc y hy)
        simp only [← ha]
        have hh : Measurable fun x => (Ioi (0 : ℝ)).indicator (fun x => E.indicator (fun _ => 1) (τ + x / a) * K τ x y) x :=
          ((hE1.comp (by fun_prop)).mul (hK.comp (show Measurable fun x : ℝ => (τ, x, y) by fun_prop))).indicator measurableSet_Ioi
        have h1 := FluxTools.lintegral_affine ha0.ne' 0 hh
        rw [lintegral_indicator measurableSet_Ioi] at h1
        have h2 : (∫⁻ x in Ioi (0 : ℝ), E.indicator (fun _ => 1) (τ + x / a) * K τ x y) =
            ENNReal.ofReal a * ∫⁻ x, (Ioi (0 : ℝ)).indicator (fun x => E.indicator (fun _ => 1) (τ + x / a) * K τ x y) (a * x + 0) := by
          rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul ha0.le, abs_of_pos (inv_pos.2 ha0), mul_inv_cancel₀ ha0.ne', ENNReal.ofReal_one, one_mul]
        have hh' : Measurable fun x => (Ioi (0 : ℝ)).indicator (fun x => E.indicator (fun _ => 1) (τ + x / a) * K τ x y) (a * x + 0) :=
          hh.comp (by fun_prop)
        rw [h2, ← lintegral_const_mul _ hh', ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s => ?_
        by_cases hs : 0 < s
        · rw [indicator_of_mem (mem_Ioi.2 hs), add_zero, indicator_of_mem (mem_Ioi.2 (mul_pos ha0 hs)), mul_div_cancel_left₀ _ ha0.ne']
          ring
        · rw [indicator_of_notMem (fun h => hs h), add_zero, indicator_of_notMem, mul_zero]
          exact fun h => hs ((mul_pos_iff_of_pos_left ha0).1 h)
    _ = ∫⁻ τ : ℝ, ∫⁻ y in Y, ∫⁻ x in Ioi (0 : ℝ), E.indicator (fun _ => 1) (τ + x / -c y) * K τ x y ∂volume ∂μ := by
        refine lintegral_lintegral_swap ?_
        exact ((hm3.comp (show Measurable fun k : (X × ℝ) × ℝ => ((k.1.2, k.2), k.1.1) by fun_prop)).lintegral_prod_right').aemeasurable
    _ = _ := by
        refine lintegral_congr fun τ => lintegral_lintegral_swap ?_
        exact (hm3.comp (show Measurable fun k : X × ℝ => ((τ, k.2), k.1) by fun_prop)).aemeasurable

/-- The gain on the paths that end at the wall, for almost every time. -/
theorem gain_at_wall {R : ℝ} {G : ℝ → ℝ → Vec3 → ℝ≥0∞} (hG : Measurable fun k : ℝ × ℝ × Vec3 => G k.1 k.2.1 k.2.2)
    {N : ℝ → ℝ → ℝ≥0∞} (hN : Measurable fun k : ℝ × ℝ => N k.1 k.2)
    (h : ∀ᵐ τ : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, 0 < x → ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∫⁻ v : Vec3, φ (v 0) * G τ x v) ≤ (∫⁻ u, φ u) * N τ x) :
    ∀ᵐ t : ℝ ∂volume, (∫⁻ v in {v : Vec3 | v 0 ∈ Ico (-R) 0}, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-v 0) * G (t - s) (-v 0 * s) v) ≤
      ∫⁻ u in Ico (-R) 0, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-u) * N (t - s) (-u * s) := by
  have hc : Measurable fun v : Vec3 => v 0 := by fun_prop
  have hY : MeasurableSet {v : Vec3 | v 0 ∈ Ico (-R) 0} := hc measurableSet_Ico
  have hN' : Measurable fun k : ℝ × ℝ × ℝ => (fun τ x (_ : ℝ) => N τ x) k.1 k.2.1 k.2.2 :=
    hN.comp (measurable_fst.prodMk measurable_snd.fst)
  have hm1 : Measurable fun k : (ℝ × Vec3) × ℝ => ENNReal.ofReal (-k.1.2 0) * G (k.1.1 - k.2) (-k.1.2 0 * k.2) k.1.2 :=
    (show Measurable fun k : (ℝ × Vec3) × ℝ => -k.1.2 0 by fun_prop).ennreal_ofReal.mul
      (hG.comp (show Measurable fun k : (ℝ × Vec3) × ℝ => (k.1.1 - k.2, -k.1.2 0 * k.2, k.1.2) by fun_prop))
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hm1.lintegral_prod_right'.lintegral_prod_right') fun E hE _ => ?_
  rw [time_swap (μ := (volume : Measure Vec3)) hc hY (fun v hv => hv.2) hG hE,
    time_swap (μ := (volume : Measure ℝ)) (c := fun u => u) (K := fun τ x _ => N τ x) measurable_id measurableSet_Ico (fun u hu => hu.2) hN' hE]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with τ hτ
  refine setLIntegral_mono_ae' measurableSet_Ioi ?_
  filter_upwards [hτ] with x hx hx0
  have hE1 : Measurable (E.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hE
  have hφ1 : Measurable fun u : ℝ => E.indicator (fun _ => (1 : ℝ≥0∞)) (τ + x / -u) :=
    hE1.comp (measurable_const.add (measurable_const.div measurable_neg))
  have hφ : Measurable ((Ico (-R) 0).indicator fun u => E.indicator (fun _ => (1 : ℝ≥0∞)) (τ + x / -u)) := hφ1.indicator measurableSet_Ico
  have h1 := hx hx0 _ hφ
  rw [← lintegral_indicator hY]
  have h2 : ∀ v : Vec3, ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator (fun v => E.indicator (fun _ => 1) (τ + x / -v 0) * G τ x v) v =
      (Ico (-R) 0).indicator (fun u => E.indicator (fun _ => (1 : ℝ≥0∞)) (τ + x / -u)) (v 0) * G τ x v := fun v => by
    by_cases hv : v 0 ∈ Ico (-R) 0
    · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ {v : Vec3 | v 0 ∈ Ico (-R) 0} from hv)]
    · rw [indicator_of_notMem hv, indicator_of_notMem (show v ∉ {v : Vec3 | v 0 ∈ Ico (-R) 0} from hv), zero_mul]
  simp only [h2]
  refine h1.trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Ico, lintegral_mul_const _ hφ1]

end DiffusionWaves
