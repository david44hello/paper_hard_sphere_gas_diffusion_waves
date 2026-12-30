-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxK

import Mathlib.Tactic

@[expose] public section

/-!
# The quantities that bound the fluid, and the derivatives of the moments
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Joint measurability -/

lemma Jm.slice {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (t x : ℝ) : Measurable (h t x) :=
  hh.comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))

lemma Jm.pair {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) : Measurable fun q : (ℝ × ℝ) × Vec3 => h q.1.1 q.1.2 q.2 :=
  hh.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))

lemma jm_mg {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) {ψ : Vec3 → ℝ} (hψ : Measurable ψ) :
    Measurable (Function.uncurry fun t x => ∫ v, ψ v * h t x v) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => ψ q.2 * h q.1.1 q.1.2 q.2 := (hψ.comp measurable_snd).mul hh.pair
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma jm_nn {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) (m : ℕ) : Measurable (Function.uncurry fun t x => nn m (h t x)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => ENNReal.ofReal (ang q.2 ^ m * h q.1.1 q.1.2 q.2 ^ 2) :=
    (((measurable_ang.comp measurable_snd).pow_const m).mul (hh.pair.pow_const 2)).ennreal_ofReal
  exact h1.lintegral_prod_right'

lemma jm_Proj {h : ℝ → ℝ → Vec3 → ℝ} (hh : Jm h) : Jm fun t x => Proj (h t x) := by
  have hs := measurable_sM
  have to3 : ∀ {F : ℝ → ℝ → ℝ}, Measurable (Function.uncurry F) → Measurable fun q : ℝ × Phase => F q.1 q.2.1 := fun hF =>
    hF.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.1))
  have m0 := to3 (jm_mg hh hs)
  have mi : ∀ i : Fin 3, Measurable fun q : ℝ × Phase => ∫ w, sM w * w i * h q.1 q.2.1 w := fun i =>
    to3 (jm_mg hh (hs.mul (LinInv.measurable_coord i)))
  have m2 := to3 (jm_mg hh (hs.mul (by fun_prop : Measurable fun w : Vec3 => ‖w‖ ^ 2 - 3)))
  unfold Jm Proj
  simp only [Fin.sum_univ_three]
  have hsv : Measurable fun q : ℝ × Phase => sM q.2.2 := hs.comp (by fun_prop)
  have hc : ∀ i : Fin 3, Measurable fun q : ℝ × Phase => q.2.2 i := fun i => by fun_prop
  have hn : Measurable fun q : ℝ × Phase => ‖q.2.2‖ ^ 2 - 3 := by fun_prop
  exact hsv.mul ((m0.add ((((mi 0).mul (hc 0)).add ((mi 1).mul (hc 1))).add ((mi 2).mul (hc 2)))).add ((m2.div_const 6).mul hn))

lemma jm_Gam {h₁ h₂ : ℝ → ℝ → Vec3 → ℝ} (H₁ : Jm h₁) (H₂ : Jm h₂) : Jm fun t x => Gam (h₁ t x) (h₂ t x) := by
  have hg : Measurable fun q : ℝ × Phase => gp (h₁ q.1 q.2.1) (h₂ q.1 q.2.1) q.2.2 := by
    have h1 : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖ * sM q.1.2 *
        (h₁ q.1.1.1 q.1.1.2.1 (vPost q.1.1.2.2 q.1.2 q.2.1) * h₂ q.1.1.1 q.1.1.2.1 (wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by fun_prop
      have hb : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => (q.1.1.1, ((q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => (q.1.1.1, ((q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold wPost; fun_prop
      exact (ha.mul (measurable_sM.comp (by fun_prop))).mul ((H₁.comp hb).mul (H₂.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hl : ∀ {h : ℝ → ℝ → Vec3 → ℝ}, Jm h → Measurable fun q : ℝ × Phase => ls (h q.1 q.2.1) q.2.2 := by
    intro h H
    have h1 : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖ * sM q.2 * h q.1.1 q.1.2.1 q.2) := by
      have ha : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase))) := by fun_prop
      exact (ha.mul (measurable_sM.comp measurable_snd)).mul (H.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  unfold Jm
  simp only [Gam_eq]
  exact hg.sub (((H₁.mul (hl H₂)).add (H₂.mul (hl H₁))).div_const 2)

lemma jm_TT {h D s : ℝ → ℝ → Vec3 → ℝ} (Hh : Jm h) (HD : Jm D) (Hs : Jm s) : Jm fun t x => TT (h t x) (D t x) (s t x) := by
  have hsM : Jm fun _ _ => sM := measurable_sM.comp (by fun_prop)
  have h1 := jm_Gam hsM Hh
  have h2 := jm_Gam Hh Hh
  unfold Jm at *
  unfold TT ee
  simp only [Lop_eq]
  exact (((h1.const_mul 2).add h2).add Hs).sub ((by fun_prop : Measurable fun q : ℝ × Phase => q.2.2 0).mul HD)

/-! ### The quantities -/

/-- The derivative in the time of the smooth part, cut off. -/
noncomputable def Tc (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) : Vec3 → ℝ := TT (Dg a T g 0 t x) (Dg a T g 1 t x) (Dg a T s 0 t x)

/-- The rough part, cut off. -/
noncomputable def dc (a T : ℝ) (d₁ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ := (Icc a T).indicator (fun t => d₁ t z) t

noncomputable def pG (a T : ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (j : ℕ) (t x : ℝ) : ℝ≥0∞ := nn 1 (Dg a T g j t x)

noncomputable def pW (a T : ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (j : ℕ) (t x : ℝ) : ℝ≥0∞ := nn 0 fun v => Dg a T g j t x v - Proj (Dg a T g j t x) v

noncomputable def pT (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) : ℝ≥0∞ := nn 0 fun v => Tc a T g s t x v - Proj (Tc a T g s t x) v

noncomputable def pS (a T : ℝ) (s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) : ℝ≥0∞ := nn 0 (Dg a T s 0 t x)

noncomputable def pR (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (t x : ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (ang v ^ (p + 3) * dc a T d₁ t (x, v) ^ 2)

/-- The moments of the rough part. -/
noncomputable def dm (a T : ℝ) (d₁ : ℝ → Phase → ℝ) (k : Fin 9) (t x : ℝ) : ℝ := ∫ v, dc a T d₁ t (x, v) * phi k v

lemma dc_jm {d₁ : ℝ → Phase → ℝ} (h : Measurable (Function.uncurry d₁)) (a T : ℝ) : Measurable (Function.uncurry (dc a T d₁)) := by
  have h2 : MeasurableSet {q : ℝ × Phase | q.1 ∈ Icc a T} := measurable_fst measurableSet_Icc
  have e : Function.uncurry (dc a T d₁) = {q : ℝ × Phase | q.1 ∈ Icc a T}.indicator (Function.uncurry d₁) := by
    funext q
    by_cases hq : q.1 ∈ Icc a T
    · rw [indicator_of_mem (show q ∈ {q : ℝ × Phase | q.1 ∈ Icc a T} from hq)]
      simp only [Function.uncurry, dc]
      rw [indicator_of_mem hq]
    · rw [indicator_of_notMem (show q ∉ {q : ℝ × Phase | q.1 ∈ Icc a T} from hq)]
      simp only [Function.uncurry, dc]
      rw [indicator_of_notMem hq]
  rw [e]
  exact h.indicator h2

lemma dm_jm {d₁ : ℝ → Phase → ℝ} (h : Measurable (Function.uncurry d₁)) (a T : ℝ) (k : Fin 9) :
    Measurable (Function.uncurry (dm a T d₁ k)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => dc a T d₁ q.1.1 (q.1.2, q.2) * phi k q.2 :=
    ((dc_jm h a T).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))).mul
      ((phi_meas k).comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma pR_jm {d₁ : ℝ → Phase → ℝ} (h : Measurable (Function.uncurry d₁)) (p a T : ℝ) : Measurable (Function.uncurry (pR p a T d₁)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => ENNReal.ofReal (ang q.2 ^ (p + 3) * dc a T d₁ q.1.1 (q.1.2, q.2) ^ 2) :=
    (((measurable_ang.comp measurable_snd).pow_const (p + 3)).mul
      (((dc_jm h a T).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))).pow_const 2)).ennreal_ofReal
  exact h1.lintegral_prod_right'

/-- The moments of the rough part are bounded by its weighted norm. -/
lemma dm_sq {p : ℝ} (hp : 6 < p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a T : ℝ) (d₁ : ℝ → Phase → ℝ), Measurable (Function.uncurry d₁) →
    ∀ k t x, ENNReal.ofReal (dm a T d₁ k t x ^ 2) ≤ C * pR p a T d₁ t x := by
  have hI := (integrable_ang_rpow_neg (α := p - 3) (by linarith)).const_mul 9
  refine ⟨∫⁻ v : Vec3, ENNReal.ofReal (9 * ang v ^ (-(p - 3))), ?_, fun a T d₁ hd k t x => ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
    exact ENNReal.ofReal_ne_top
  have hm : Measurable fun v => dc a T d₁ t (x, v) := (dc_jm hd a T).comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase)))
  have ha := measurable_ang
  have hφ := phi_meas k
  unfold dm
  rw [ofReal_sq_abs]
  refine (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
  have h := lintegral_mul_sq_le (μ := (volume : Measure Vec3)) (a := fun v => ‖ang v ^ (-((p + 3) / 2)) * phi k v‖ₑ)
    (b := fun v => ‖ang v ^ ((p + 3) / 2) * dc a T d₁ t (x, v)‖ₑ) (by fun_prop) (by fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' ?_ (le_of_eq ?_)))
  · congr 1
    refine lintegral_congr fun v => ?_
    rw [← eNorm_mul]
    congr 1
    have h1 : ang v ^ (-((p + 3) / 2)) * ang v ^ ((p + 3) / 2) = 1 := by rw [← Real.rpow_add (ang_pos v)]; simp
    linear_combination -(dc a T d₁ t (x, v) * phi k v) * h1
  · refine lintegral_mono fun v => ?_
    rw [← ofReal_sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := ang_pos v
    have h1 : phi k v ^ 2 ≤ (3 * ang v ^ 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (phi_bd k v) 2
    calc _ = (ang v ^ (-((p + 3) / 2))) ^ 2 * phi k v ^ 2 := by ring
      _ ≤ (ang v ^ (-((p + 3) / 2))) ^ 2 * (3 * ang v ^ 3) ^ 2 := by gcongr
      _ = 9 * (ang v ^ (-(p + 3)) * ang v ^ (6 : ℝ)) := by
          rw [← Real.rpow_natCast (ang v ^ (-((p + 3) / 2))), ← Real.rpow_mul h0.le]
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show -((p + 3) / 2) * ((2 : ℕ) : ℝ) = -(p + 3) by push_cast; ring]
          ring
      _ = _ := by rw [← Real.rpow_add h0]; congr 2; ring
  · refine lintegral_congr fun v => ?_
    rw [← ofReal_sq_abs, mul_pow, ← Real.rpow_natCast (ang v ^ ((p + 3) / 2)), ← Real.rpow_mul (ang_pos v).le]
    congr 3
    push_cast; ring

/-- The moments of a function are bounded by its `L²` norm, the ones of the fluxes by the orthogonal part. -/
lemma mg_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h : Vec3 → ℝ), Measurable h → ∀ k, ENNReal.ofReal (mg h k ^ 2) ≤ C * nn 0 h := by
  set c₁ : ℝ≥0∞ := ∑ j : Fin 9, nn 0 (fun v => sM v * phi j v) with hc₁
  refine ⟨c₁, (ENNReal.sum_lt_top.mpr fun j _ => (pg_phi j).nn 0).ne, fun h hm k => ?_⟩
  have := csL (measurable_sM.mul (phi_meas k)) hm
  simp only [Pi.mul_apply, mul_assoc] at this
  exact this.trans (mul_le_mul_left (Finset.single_le_sum (f := fun j : Fin 9 => nn 0 (fun v => sM v * phi j v)) (fun _ _ => zero_le)
    (Finset.mem_univ k)) _)

lemma orth_zz (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) (i : Fin 4) : OrthInv stdGas (zz i) := by
  obtain ⟨χ, hL, -⟩ := lin_table H hV
  obtain ⟨K, hK⟩ := (hL i).gr
  have := LinInv.range_orth (by norm_num) hK
  rwa [show linL stdGas (χ i) = zz i from funext (hL i).eq] at this

end DiffusionWaves.FB
