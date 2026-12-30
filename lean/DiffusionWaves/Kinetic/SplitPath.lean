-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitDefs

@[expose] public section

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- From the Duhamel formula to the equation along the paths. -/
theorem path_eq (H : CitedInputs) {A a b : ℝ} {g S : STV → ℝ} (hg : PB 4 A g) (hS : Bd S)
    (h : ∀ z : STV, z.1 ∈ Ico a b → g z = duh a (fun y => Kt g y + Gm g g y + S y) z) (x : ℝ) (v : Vec3) {t : ℝ} (ht : t ∈ Ico a b) :
    IntervalIntegrable (fun r => Lop (fun w => g (r, x + (r - a) * v 0, w)) v +
      Gam (fun w => g (r, x + (r - a) * v 0, w)) (fun w => g (r, x + (r - a) * v 0, w)) v + S (r, x + (r - a) * v 0, v)) volume a t ∧
    g (t, x + (t - a) * v 0, v) = ∫ r in a..t, (Lop (fun w => g (r, x + (r - a) * v 0, w)) v +
      Gam (fun w => g (r, x + (r - a) * v 0, w)) (fun w => g (r, x + (r - a) * v 0, w)) v + S (r, x + (r - a) * v 0, v)) := by
  have hat := ht.1
  have hA := hg.nonneg
  obtain ⟨CK, hCK, hK⟩ := est_K
  obtain ⟨CG, hCG, hG⟩ := est_G
  obtain ⟨hSm, A', hA', hSb⟩ := hS
  have hn := nuM_pos v
  have hw4 := wt_pos 4 v
  have mp : Measurable fun r : ℝ => ((r, x + (r - a) * v 0, v) : STV) := by fun_prop
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun r => Kt g (r, x + (r - a) * v 0, v) + Gm g g (r, x + (r - a) * v 0, v) + S (r, x + (r - a) * v 0, v) := ⟨_, rfl⟩
  have mF : Measurable F := by rw [hF]; exact (((Kt_meas hg.1).add (Gm_meas hg.1 hg.1)).add hSm).comp mp
  have hN : Ninf a b 0 (sg 4) (aE g) ≤ ENNReal.ofReal A := sup_of fun z _ => by
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using hg.2 z
  have bK : ∀ r ∈ Ico a b, ∀ y, |Kt g (r, y, v)| ≤ CK * A * wt 4 v := fun r hr y => by
    have h1 : Ninf a b 0 (sg 4) (aE (Kt g)) ≤ ENNReal.ofReal (CK * A) := by
      refine (Ninf_mono fun z _ => Kt_abs g z).trans (((hK a b 0 _ (aE_meas hg.1)).1).trans ?_)
      rw [ENNReal.ofReal_mul hCK.le]; exact mul_le_mul_right hN _
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using sup_to (by positivity) h1 (z := (r, y, v)) hr
  have bG : ∀ r ∈ Ico a b, ∀ y, |Gm g g (r, y, v)| ≤ A * (CG * A) * (nuM v * wt 4 v) := fun r hr y => by
    have h1 : Ninf a b 0 (sg' 4) (aE (Gm g g)) ≤ ENNReal.ofReal (A * (CG * A)) := by
      refine (Ninf_mono fun z _ => Gm_abs hg.1 hg z).trans (((np_sup 4 a b 0).smul' ENNReal.ofReal_ne_top).trans ?_)
      rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hCG.le]
      exact mul_le_mul_right (((hG a b 0 _ (aE_meas hg.1)).1).trans (mul_le_mul_right hN _)) _
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using sup'_to (by positivity) h1 (z := (r, y, v)) hr
  have inti : ∀ {G : ℝ → ℝ} {M : ℝ}, Measurable G → (∀ r ∈ Ioc a t, |G r| ≤ M) → IntervalIntegrable G volume a t := fun {G M} hm hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat]
    exact Measure.integrableOn_of_bounded (M := M) (by simp) hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hb))
  have hsub : ∀ r ∈ Ioc a t, r ∈ Ico a b := fun r hr => ⟨hr.1.le, hr.2.trans_lt ht.2⟩
  have bF : ∀ r ∈ Ioc a t, |F r| ≤ CK * A * wt 4 v + A * (CG * A) * (nuM v * wt 4 v) + A' := fun r hr => by
    rw [hF]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (bK r (hsub r hr) _) (bG r (hsub r hr) _))) (hSb _))
  have iF := inti mF bF
  obtain ⟨n, hne⟩ : ∃ n, n = nuM v := ⟨_, rfl⟩
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ → ℝ, G0 = fun s => ∫ r in a..s, Real.exp (n * r) * F r := ⟨_, rfl⟩
  have hy : ∀ s ∈ Icc a t, g (s, x + (s - a) * v 0, v) = Real.exp (-(n * s)) * G0 s := fun s hs => by
    rw [h _ ⟨hs.1, hs.2.trans_lt ht.2⟩, hG0]
    dsimp only
    rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul]
    unfold duh
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    have e : x + (s - a) * v 0 - (s - r) * v 0 = x + (r - a) * v 0 := by ring
    rw [e, ← mul_assoc, ← Real.exp_add, hF, hne]
    congr 2; ring
  have iD : IntervalIntegrable (fun r => Real.exp (n * r) * F r) volume a t :=
    iF.continuousOn_mul (by fun_prop : Continuous fun r : ℝ => Real.exp (n * r)).continuousOn
  have cw : Continuous fun s : ℝ => -n * Real.exp (-(n * s)) := by fun_prop
  have hw : ∀ s ∈ Icc a t, Real.exp (-(n * s)) = Real.exp (-(n * a)) + ∫ r in a..s, -n * Real.exp (-(n * r)) := fun s _ => by
    have hd : ∀ r : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(n * s))) (-n * Real.exp (-(n * r))) r := fun r => by
      have h1 : HasDerivAt (fun s : ℝ => -(n * s)) (-(n * 1)) r := ((hasDerivAt_id' r).const_mul n).neg
      convert h1.exp using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (cw.intervalIntegrable _ _)]
    ring
  have key := ac_prod_sub_eq_integral hat iD (cw.intervalIntegrable _ _) (y := G0) (w := fun s => Real.exp (-(n * s)))
    (fun s _ => by rw [hG0]; simp only [intervalIntegral.integral_same, zero_add]) hw
  have h0 : G0 a = 0 := by rw [hG0]; simp only [intervalIntegral.integral_same]
  rw [h0, zero_mul, sub_zero] at key
  have hT : ∀ r, Lop (fun w => g (r, x + (r - a) * v 0, w)) v +
      Gam (fun w => g (r, x + (r - a) * v 0, w)) (fun w => g (r, x + (r - a) * v 0, w)) v + S (r, x + (r - a) * v 0, v) =
        F r - n * g (r, x + (r - a) * v 0, v) := fun r => by
    have h1 := Lop_eq H hg (r, x + (r - a) * v 0, v)
    dsimp only at h1
    change Lop (fun w => g (r, x + (r - a) * v 0, w)) v + Gm g g (r, x + (r - a) * v 0, v) + S (r, x + (r - a) * v 0, v) = _
    rw [h1, hF, hne]; ring
  simp only [hT]
  have ig : IntervalIntegrable (fun r => n * g (r, x + (r - a) * v 0, v)) volume a t :=
    (inti (hg.1.comp mp) (M := A * wt 4 v) fun r _ => hg.2 _).const_mul n
  refine ⟨iF.sub ig, ?_⟩
  rw [hy t ⟨hat, le_rfl⟩, mul_comm, key]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hat] at hs
  rw [hy s hs]
  have e1 : Real.exp (n * s) * Real.exp (-(n * s)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination F s * e1

end DiffusionWaves.SplitAux
