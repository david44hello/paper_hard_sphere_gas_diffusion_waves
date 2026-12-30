-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRough

public import GasFollowsEuler.Steps.ProfileAux

public import GasFollowsEuler.Steps.Restart

import Mathlib.Tactic

@[expose] public section

/-! # The equation of the perturbation in Duhamel's form -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The collision operator does not see null sets. -/
lemma Qb_congr {p A : ℝ} (hp : 6 < p) {F F' : STV → ℝ} (hF : Measurable F) (hF' : PB p A F') (h0 : ∀ z, 0 ≤ F' z) (t : ℝ)
    (h0' : ∀ z : Phase, 0 ≤ F (t, z)) (h : ∀ᵐ z : Phase, F (t, z) = F' (t, z)) : ∀ᵐ z : Phase, Qb F F (t, z) = Qb F' F' (t, z) := by
  have hm : MeasurableSet {z : Phase | Qb F F (t, z) = Qb F' F' (t, z)} :=
    measurableSet_eq_fun ((Qb_meas hF hF).comp measurable_prodMk_left) ((Qb_meas hF'.1 hF'.1).comp measurable_prodMk_left)
  change ∀ᵐ z : Phase ∂((volume : Measure ℝ).prod (volume : Measure Vec3)), _ at h ⊢
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  have hs := hF'.slice t x
  have hfin : weightedSupENNVel p (fun w => F' (t, x, w)) < ⊤ := by
    refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal A) (Eventually.of_forall fun w => ENNReal.ofReal_le_ofReal ?_)) ENNReal.ofReal_lt_top
    exact (vb_near hs).2 w
  have hq := Profile.Q_congr_ae hp hs.1 (hF.comp (by fun_prop : Measurable fun w : Vec3 => ((t, x, w) : STV))) (fun w => h0 _) (fun w => h0' (x, w)) hfin
    (hx.mono fun w hw => hw.symm)
  filter_upwards [hq] with v hv
  unfold Qb
  rw [← Q_diag, ← Q_diag]
  exact hv.symm

/-- A property that holds almost everywhere at each time holds at almost every time along almost every path. -/
lemma path_ae {a b : ℝ} {P : STV → Prop} (hP : MeasurableSet {z | P z}) (h : ∀ r ∈ Ioo a b, ∀ᵐ z : Phase, P (r, z)) (c : ℝ) :
    ∀ᵐ z : Phase, ∀ᵐ r ∂(volume.restrict (Ioo a b)), P (r, z.1 + (r - c) * z.2 0, z.2) := by
  have hm : MeasurableSet {q : ℝ × Phase | P (q.1, q.2.1 + (q.1 - c) * q.2.2 0, q.2.2)} :=
    (by fun_prop : Measurable fun q : ℝ × Phase => ((q.1, q.2.1 + (q.1 - c) * q.2.2 0, q.2.2) : STV)) hP
  rw [← Measure.ae_ae_comm hm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (PacketAux.transport_mp (r - c)).quasiMeasurePreserving.ae (h r hr)

/-- The solution of a linear ordinary differential equation with damping. -/
lemma ode_duh {n a t : ℝ} (hat : a ≤ t) {y D q : ℝ → ℝ} (hD : IntervalIntegrable D volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, D r) (hDq : ∀ᵐ r ∂(volume.restrict (Ioc a t)), D r = q r - n * y r) :
    y t = Real.exp (-(n * (t - a))) * y a + ∫ r in Ioc a t, Real.exp (-(n * (t - r))) * q r := by
  let w : ℝ → ℝ := fun s => Real.exp (n * s)
  let w' : ℝ → ℝ := fun s => n * Real.exp (n * s)
  have hw' : IntervalIntegrable w' volume a t := (by unfold w'; fun_prop : Continuous w').intervalIntegrable _ _
  have hw : ∀ s ∈ Icc a t, w s = w a + ∫ r in a..s, w' r := fun s _ => by
    have hd : ∀ r, HasDerivAt w (w' r) r := fun r => by
      have := ((hasDerivAt_id' r).const_mul n).exp
      simpa only [mul_one, mul_comm] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) ((by unfold w'; fun_prop : Continuous w').intervalIntegrable _ _)]
    ring
  have h := ac_prod_sub_eq_integral hat hD hw' hy hw
  have e1 : (∫ s in a..t, (D s * w s + y s * w' s)) = ∫ r in Ioc a t, Real.exp (n * r) * q r := by
    rw [intervalIntegral.integral_of_le hat]
    refine integral_congr_ae (hDq.mono fun r hr => ?_)
    dsimp only
    rw [hr]; simp only [w, w']; ring
  rw [e1] at h
  have e2 : (∫ r in Ioc a t, Real.exp (-(n * (t - r))) * q r) = Real.exp (-(n * t)) * ∫ r in Ioc a t, Real.exp (n * r) * q r := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e2, ← h]
  simp only [w]
  have e3 : Real.exp (-(n * t)) * Real.exp (n * t) = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp (-(n * t)) * Real.exp (n * a) = Real.exp (-(n * (t - a))) := by rw [← Real.exp_add]; congr 1; ring
  calc y t = (Real.exp (-(n * t)) * Real.exp (n * t)) * y t := by rw [e3, one_mul]
    _ = (Real.exp (-(n * t)) * Real.exp (n * a)) * y a + Real.exp (-(n * t)) * (y t * Real.exp (n * t) - y a * Real.exp (n * a)) := by ring
    _ = _ := by rw [e4]

/-- The perturbation of a solution near `M` solves the equation in Duhamel's form. -/
theorem sol_eq (H : CitedInputs) {p : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) {a b : ℝ} (ha : 0 ≤ a)
    {c : STV → ℝ} {ε : ℝ} (hc : PB p ε c) (hcf : ∀ t ∈ Ico a b, ∀ᵐ z : Phase, c (t, z) = f t z - stdGas z.2) (hnon : ∀ z, 0 ≤ stdGas z.2.2 + c z)
    {d₀ : Phase → ℝ} (hd₀ : ∀ᵐ z : Phase, d₀ z = f a z - stdGas z.2) :
    ∀ t ∈ Ico a b, ∀ᵐ z : Phase, c (t, z) = fre a d₀ (t, z) + duh a (fun y => opR kap c y + Qb c c y) (t, z) := by
  intro t ht
  have hab : a < b := ht.1.trans_lt ht.2
  set q : STV → ℝ := fun y => opR kap c y + Qb c c y with hq
  obtain ⟨K, hK, hM⟩ := std_wt p
  let F : STV → ℝ := fun z => f z.1 z.2
  let F' : STV → ℝ := fun z => stdGas z.2.2 + c z
  have hF : Measurable F := hf.meas
  have hMP : PB p K fun z : STV => stdGas z.2.2 := ⟨std_meas.comp (by fun_prop), fun z => hM.2 z.2.2⟩
  have hF' : PB p (K + ε) F' := hMP.add hc
  have hqm : Measurable q := (opR_meas kap_meas hc.1).add (Qb_meas hc.1 hc.1)
  have hnm := nuM_meas
  -- the right side at almost every point
  have hpt : ∀ r ∈ Ioo a b, ∀ᵐ z : Phase, Qb F F (r, z) = q (r, z) - nuM z.2 * (F (r, z) - stdGas z.2) := fun r hr => by
    have h1 : ∀ᵐ z : Phase, F (r, z) = F' (r, z) := (hcf r ⟨hr.1.le, hr.2⟩).mono fun z hz => by
      change f r z = stdGas z.2 + c (r, z)
      rw [hz]; ring
    have h2 := Qb_congr hp hF hF' hnon r (fun z => hf.nonneg r (show (0 : ℝ) ≤ r from ha.trans hr.1.le) z) h1
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz2, hz1]
    have h3 := Q_near H hp (hc.slice r z.1) z.2
    have h4 : Qb F' F' (r, z) = Q (fun w => stdGas w + c (r, z.1, w)) z.2 := (Q_diag _ _).symm
    rw [h4, h3]
    simp only [hq, F']
    unfold opR Qb
    ring
  have hset : MeasurableSet {z : STV | Qb F F z = q z - nuM z.2.2 * (F z - stdGas z.2.2)} := by
    have := std_meas
    exact measurableSet_eq_fun (Qb_meas hF hF) (by fun_prop)
  have hpath := path_ae (P := fun z => Qb F F z = q z - nuM z.2.2 * (F z - stdGas z.2.2)) hset hpt a
  -- the solution, started at the time `a`
  have hf' : IsSolution 1 p 0 (Icc 0 b) f f₀ := ⟨hf.meas, fun t ht => hf.nonneg t ht.1, fun T hT => hf.bounded T hT.1, hf.init,
    hf.mild.mono fun z hz t ht => hz t ht.1⟩
  have hr := solution_restart hp ha hab.le hf'
  have hchar : ∀ᵐ z : Phase, f t (z.1 + (t - a) * z.2 0, z.2) - stdGas z.2 =
      Real.exp (-(nuM z.2 * (t - a))) * d₀ z + duh a q (t, z.1 + (t - a) * z.2 0, z.2) := by
    filter_upwards [hr.mild, hpath, hd₀] with z hz1 hz2 hz3
    let y : ℝ → ℝ := fun s => f s (z.1 + (s - a) * z.2 0, z.2) - stdGas z.2
    let D : ℝ → ℝ := fun s => Q (fun w => f s (z.1 + (s - a) * z.2 0, w)) z.2
    have hya : y a = f a z - stdGas z.2 := by simp [y]
    have hyi : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, D r := fun s hs => by
      have h := (hz1 s ⟨hs.1, hs.2.trans ht.2.le⟩).2
      rw [hya]; simp only [y]; rw [h]; simp only [inv_one, one_mul]; ring
    have hDi : IntervalIntegrable D volume a t := (hz1 t ⟨ht.1, ht.2.le⟩).1
    have hDq : ∀ᵐ r ∂(volume.restrict (Ioc a t)), D r = q (r, z.1 + (r - a) * z.2 0, z.2) - nuM z.2 * y r := by
      have hsub : Ioc a t ⊆ Ioo a b := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hz2] with r hr
      have e : D r = Qb F F (r, z.1 + (r - a) * z.2 0, z.2) := Q_diag _ _
      rw [e]; exact hr
    have h := ode_duh ht.1 hDi hyi hDq
    rw [hya, ← hz3] at h
    refine h.trans ?_
    congr 1
    unfold duh
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    congr 3; ring
  -- back to the point `(x, v)` at the time `t`
  have hback := (PacketAux.transport_mp (-(t - a))).quasiMeasurePreserving.ae hchar
  filter_upwards [hback, hcf t ht] with z hz hz'
  have e : ((PacketAux.transport (-(t - a)) z).1 + (t - a) * (PacketAux.transport (-(t - a)) z).2 0, (PacketAux.transport (-(t - a)) z).2) = z := by
    unfold PacketAux.transport
    ext1
    · dsimp only; ring
    · rfl
  rw [e] at hz
  rw [hz']
  have e2 : (PacketAux.transport (-(t - a)) z).2 = z.2 := rfl
  rw [e2] at hz
  rw [hz]
  unfold fre PacketAux.transport
  dsimp only
  have e3 : z.1 + -(t - a) * z.2 0 = z.1 - (t - a) * z.2 0 := by ring
  rw [e3]

end DiffusionWaves.SplitAux
