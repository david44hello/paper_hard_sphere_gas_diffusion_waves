-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxSchur

public import GasFollowsEuler.Steps.GrowthAux

import Mathlib.Tactic

@[expose] public section

/-! # Integrals along the free paths -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- Points `(t, x, v)`. -/
abbrev STV := ℝ × ℝ × Vec3

/-- `∫_a^t θ(v, t - r) q(r, x - (t - r) v₁, v) dr`. -/
noncomputable def duK (θ : Vec3 → ℝ → ℝ≥0∞) (a : ℝ) (q : STV → ℝ≥0∞) (z : STV) : ℝ≥0∞ :=
  ∫⁻ r in Ioc a z.1, θ z.2.2 (z.1 - r) * q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)

/-- The damping `e^{-ν s}`. -/
noncomputable def expK (v : Vec3) (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(nuM v * s)))

/-- The solution of `(∂_t + v₁ ∂_x + ν) g = q` with the value zero at the time `a`. -/
noncomputable def duh (a : ℝ) (q : STV → ℝ) (z : STV) : ℝ :=
  ∫ r in Ioc a z.1, Real.exp (-(nuM z.2.2 * (z.1 - r))) * q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)

lemma expK_meas : Measurable (Function.uncurry expK) := by
  have h : Measurable fun q : Vec3 × ℝ => ENNReal.ofReal (Real.exp (-(nuM q.1 * q.2))) := by
    have := nuM_meas; fun_prop
  exact h

lemma path_meas : Measurable fun q : STV × ℝ => ((q.2, q.1.2.1 - (q.1.1 - q.2) * q.1.2.2 0, q.1.2.2) : STV) := by fun_prop

/-- Integrals over `(a, t]` depend measurably on the parameters. -/
lemma meas_ioc {f : STV × ℝ → ℝ≥0∞} (hf : Measurable f) (a : ℝ) : Measurable fun z : STV => ∫⁻ r in Ioc a z.1, f (z, r) := by
  have h : ∀ z : STV, (∫⁻ r in Ioc a z.1, f (z, r)) = ∫⁻ r, {q : STV × ℝ | a < q.2 ∧ q.2 ≤ q.1.1}.indicator f (z, r) := fun z => by
    rw [← lintegral_indicator measurableSet_Ioc]
    exact lintegral_congr fun r => by unfold indicator; rfl
  simp_rw [h]
  refine Measurable.lintegral_prod_right' (hf.indicator ?_)
  exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)

lemma duK_meas {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) (a : ℝ) {q : STV → ℝ≥0∞} (hq : Measurable q) :
    Measurable (duK θ a q) := by
  have h1 : Measurable fun y : STV × ℝ => θ y.1.2.2 (y.1.1 - y.2) :=
    hθ.comp (by fun_prop : Measurable fun y : STV × ℝ => (y.1.2.2, y.1.1 - y.2))
  exact meas_ioc (h1.mul (hq.comp path_meas)) a

lemma duh_meas (a : ℝ) {q : STV → ℝ} (hq : Measurable q) : Measurable (duh a q) := by
  have hn := nuM_meas
  have h1 : Measurable fun y : STV × ℝ => Real.exp (-(nuM y.1.2.2 * (y.1.1 - y.2))) * q (y.2, y.1.2.1 - (y.1.1 - y.2) * y.1.2.2 0, y.1.2.2) :=
    (by fun_prop : Measurable fun y : STV × ℝ => Real.exp (-(nuM y.1.2.2 * (y.1.1 - y.2)))).mul (hq.comp path_meas)
  have h : duh a q = fun z : STV => ∫ r, {y : STV × ℝ | a < y.2 ∧ y.2 ≤ y.1.1}.indicator (fun y : STV × ℝ =>
      Real.exp (-(nuM y.1.2.2 * (y.1.1 - y.2))) * q (y.2, y.1.2.1 - (y.1.1 - y.2) * y.1.2.2 0, y.1.2.2)) (z, r) := by
    funext z
    unfold duh
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun r => by unfold indicator; rfl)
  rw [h]
  refine (StronglyMeasurable.integral_prod_right' (h1.indicator ?_).stronglyMeasurable).measurable
  exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)

/-- The absolute value as an extended number. -/
noncomputable def aE (q : STV → ℝ) (z : STV) : ℝ≥0∞ := ENNReal.ofReal |q z|

lemma aE_meas {q : STV → ℝ} (hq : Measurable q) : Measurable (aE q) := by
  have : Measurable fun z => |q z| := continuous_abs.measurable.comp hq
  exact this.ennreal_ofReal

lemma duh_abs (a : ℝ) (q : STV → ℝ) (z : STV) : ENNReal.ofReal |duh a q z| ≤ duK expK a (aE q) z := by
  unfold duh duK expK aE
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun r => le_of_eq ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma duK_mono {θ : Vec3 → ℝ → ℝ≥0∞} {a : ℝ} {q q' : STV → ℝ≥0∞} {z : STV}
    (h : ∀ r ∈ Ioc a z.1, q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) ≤ q' (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)) :
    duK θ a q z ≤ duK θ a q' z :=
  setLIntegral_mono' measurableSet_Ioc fun r hr => mul_le_mul_right (h r hr) _

lemma duK_add {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) (a : ℝ) {q : STV → ℝ≥0∞} (hq : Measurable q) (q' : STV → ℝ≥0∞)
    (z : STV) : duK θ a (fun y => q y + q' y) z = duK θ a q z + duK θ a q' z := by
  unfold duK
  have h1 : Measurable fun r : ℝ => θ z.2.2 (z.1 - r) := hθ.comp (by fun_prop : Measurable fun r : ℝ => (z.2.2, z.1 - r))
  have h2 : Measurable fun r : ℝ => θ z.2.2 (z.1 - r) * q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) :=
    h1.mul (hq.comp (by fun_prop : Measurable fun r : ℝ => ((r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) : STV)))
  rw [← lintegral_add_left h2]
  exact lintegral_congr fun r => mul_add _ _ _

/-! ### Integrals in time -/

lemma time_A {g : ℝ → ℝ≥0∞} (a t : ℝ) : (∫⁻ r in Ioc a t, g (t - r)) ≤ ∫⁻ s in Ici 0, g s := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_sub_left_eq_self ((Ici (0 : ℝ)).indicator g) t]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Ioc a t
  · rw [indicator_of_mem hr, indicator_of_mem (show t - r ∈ Ici 0 from sub_nonneg.mpr hr.2)]
  · rw [indicator_of_notMem hr]; exact bot_le

lemma time_B {g : ℝ → ℝ≥0∞} (r : ℝ) : (∫⁻ t in Ici r, g (t - r)) = ∫⁻ s in Ici 0, g s := by
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_sub_right_eq_self ((Ici (0 : ℝ)).indicator g) r]
  refine lintegral_congr fun t => ?_
  by_cases ht : r ≤ t
  · rw [indicator_of_mem (show t ∈ Ici r from ht), indicator_of_mem (show t - r ∈ Ici 0 from sub_nonneg.mpr ht)]
  · rw [indicator_of_notMem (show t ∉ Ici r from ht), indicator_of_notMem (show t - r ∉ Ici 0 from fun h => ht (sub_nonneg.mp h))]

lemma exp_mass {c : ℝ} (hc : 0 < c) : (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-c * s))) = ENNReal.ofReal c⁻¹ := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, lintegral_exp_neg_mul_Ioi hc, one_div]

lemma expK_mass {γ : ℝ} {v : Vec3} (h : γ < nuM v) :
    (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (γ * s))) = ENNReal.ofReal (nuM v - γ)⁻¹ := by
  rw [← exp_mass (sub_pos.mpr h)]
  refine lintegral_congr fun s => ?_
  unfold expK
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

lemma ofReal_exp_mul (x y : ℝ) : ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) = ENNReal.ofReal (Real.exp (x + y)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]

lemma ofReal_exp_ne (x : ℝ) : ENNReal.ofReal (Real.exp x) ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos x

lemma ofReal_exp_inv (x : ℝ) : (ENNReal.ofReal (Real.exp x))⁻¹ = ENNReal.ofReal (Real.exp (-x)) := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos x), Real.exp_neg]

/-! ### Transport and Tonelli's theorem -/

/-- An iterated integral over the times `a ≤ t < b` and all `(x, v)`. -/
noncomputable def I2 (a b : ℝ) (W : STV → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ t in Ico a b, ∫⁻ z : Phase, W (t, z)

lemma I2_mono {a b : ℝ} {W W' : STV → ℝ≥0∞} (h : ∀ z : STV, z.1 ∈ Ico a b → W z ≤ W' z) : I2 a b W ≤ I2 a b W' :=
  setLIntegral_mono' measurableSet_Ico fun t ht => lintegral_mono fun z => h (t, z) ht

lemma shift_lint {F : Phase → ℝ≥0∞} (hF : Measurable F) (c : ℝ) :
    (∫⁻ z : Phase, F (z.1 - c * z.2 0, z.2)) = ∫⁻ z : Phase, F z := by
  have h := (PacketAux.transport_mp (-c)).lintegral_comp hF
  rw [← h]
  refine lintegral_congr fun z => ?_
  unfold PacketAux.transport
  congr 2; ring

lemma trans_lint {F : Phase → ℝ≥0∞} (hF : Measurable F) (c : ℝ) : (∫⁻ z : Phase, F (z.1 - c, z.2)) = ∫⁻ z : Phase, F z := by
  have h1 : Measurable fun z : Phase => F (z.1 - c, z.2) := hF.comp (by fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ h1.aemeasurable, lintegral_prod_symm _ hF.aemeasurable]
  exact lintegral_congr fun v => lintegral_sub_right_eq_self (fun x => F (x, v)) c

lemma ton_slice {G : ℝ × Phase → ℝ≥0∞} (hG : Measurable G) (a t : ℝ) :
    (∫⁻ z : Phase, ∫⁻ r in Ioc a t, G (r, z.1 - (t - r) * z.2 0, z.2)) = ∫⁻ r in Ioc a t, ∫⁻ z : Phase, G (r, z) := by
  have hm : Measurable fun q : Phase × ℝ => G (q.2, q.1.1 - (t - q.2) * q.1.2 0, q.1.2) := hG.comp (by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact shift_lint (F := fun z => G (r, z)) (hG.comp measurable_prodMk_left) (t - r)

lemma ton {G : (ℝ × ℝ) × Phase → ℝ≥0∞} (hG : Measurable G) (a b : ℝ) :
    (∫⁻ t in Ico a b, ∫⁻ z : Phase, ∫⁻ r in Ioc a t, G ((t, r), z.1 - (t - r) * z.2 0, z.2)) ≤
      ∫⁻ r in Ico a b, ∫⁻ z : Phase, ∫⁻ t in Ici r, G ((t, r), z) := by
  have h1 : ∀ t, (∫⁻ z : Phase, ∫⁻ r in Ioc a t, G ((t, r), z.1 - (t - r) * z.2 0, z.2)) = ∫⁻ r in Ioc a t, ∫⁻ z : Phase, G ((t, r), z) :=
    fun t => ton_slice (G := fun q => G ((t, q.1), q.2)) (hG.comp (by fun_prop)) a t
  have h2 : ∀ r, (∫⁻ z : Phase, ∫⁻ t in Ici r, G ((t, r), z)) = ∫⁻ t in Ici r, ∫⁻ z : Phase, G ((t, r), z) := fun r =>
    lintegral_lintegral_swap (hG.comp (by fun_prop : Measurable fun q : Phase × ℝ => ((q.2, r), q.1))).aemeasurable
  simp_rw [h1, h2]
  set h : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ z : Phase, G (q, z) with hh
  have hhm : Measurable h := Measurable.lintegral_prod_right' hG
  have e1 : (∫⁻ t in Ico a b, ∫⁻ r in Ioc a t, h (t, r)) =
      ∫⁻ t, ∫⁻ r, {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1}.indicator h (t, r) := by
    rw [← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ico a b
    · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Ioc a t
      · rw [indicator_of_mem hr, indicator_of_mem (show (t, r) ∈ {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1} from ⟨ht, hr⟩)]
      · rw [indicator_of_notMem hr, indicator_of_notMem (fun h : (t, r) ∈ {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1} => hr h.2)]
    · rw [indicator_of_notMem ht]
      symm
      rw [lintegral_eq_zero_of_ae_eq_zero]
      exact Eventually.of_forall fun r => indicator_of_notMem (fun h : (t, r) ∈ {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1} => ht h.1) _
  have hs : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1} :=
    (measurable_fst measurableSet_Ico).inter ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
  change (∫⁻ t in Ico a b, ∫⁻ r in Ioc a t, h (t, r)) ≤ ∫⁻ r in Ico a b, ∫⁻ t in Ici r, h (t, r)
  rw [e1, lintegral_lintegral_swap (f := fun t r => {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1}.indicator h (t, r))
    (hhm.indicator hs).aemeasurable, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Ico a b
  · rw [indicator_of_mem hr, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_mono fun t => ?_
    by_cases ht : (t, r) ∈ {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1}
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Ici r from ht.2.2)]
    · rw [indicator_of_notMem ht]; exact bot_le
  · rw [indicator_of_notMem hr, nonpos_iff_eq_zero, lintegral_eq_zero_of_ae_eq_zero]
    exact Eventually.of_forall fun t => indicator_of_notMem
      (fun h : (t, r) ∈ {q : ℝ × ℝ | q.1 ∈ Ico a b ∧ q.2 ∈ Ioc a q.1} => hr ⟨h.2.1.le, h.2.2.trans_lt h.1.2⟩) _

/-! ### Square means of the integrals along the paths -/

/-- The Cauchy--Schwarz inequality along a path. -/
lemma duK_cs {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) (a γ : ℝ) {q : STV → ℝ≥0∞} (hq : Measurable q) {v : Vec3} {m : ℝ≥0∞}
    (hm : (∫⁻ s in Ici (0 : ℝ), θ v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ m) (t x : ℝ) :
    ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * duK θ a q (t, x, v) ^ 2 ≤
      m * ∫⁻ r in Ioc a t, θ v (t - r) * ENNReal.ofReal (Real.exp (γ * (t - r))) *
        (ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * q (r, x - (t - r) * v 0, v) ^ 2) := by
  have h1 : Measurable fun r : ℝ => θ v (t - r) := hθ.comp (by fun_prop : Measurable fun r : ℝ => (v, t - r))
  have h2 : Measurable fun r : ℝ => q (r, x - (t - r) * v 0, v) :=
    hq.comp (by fun_prop : Measurable fun r : ℝ => ((r, x - (t - r) * v 0, v) : STV))
  have h := cs_weight (μ := volume.restrict (Ioc a t)) h1 (W := fun r => ENNReal.ofReal (Real.exp (γ * (t - r)))) (by fun_prop) h2
    (fun r => ofReal_exp_ne _) (fun r => ENNReal.ofReal_ne_top)
  calc _ ≤ ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * ((∫⁻ r in Ioc a t, θ v (t - r) * ENNReal.ofReal (Real.exp (γ * (t - r)))) *
        ∫⁻ r in Ioc a t, θ v (t - r) * ((ENNReal.ofReal (Real.exp (γ * (t - r))))⁻¹ * q (r, x - (t - r) * v 0, v) ^ 2)) :=
        mul_le_mul_right h _
    _ ≤ ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * (m *
        ∫⁻ r in Ioc a t, θ v (t - r) * ((ENNReal.ofReal (Real.exp (γ * (t - r))))⁻¹ * q (r, x - (t - r) * v 0, v) ^ 2)) := by
        gcongr
        exact (time_A (g := fun s => θ v s * ENNReal.ofReal (Real.exp (γ * s))) a t).trans hm
    _ = _ := by
        rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun r => ?_
        have e : ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * ENNReal.ofReal (Real.exp (-(γ * (t - r)))) =
            ENNReal.ofReal (Real.exp (γ * (t - r))) * ENNReal.ofReal (Real.exp (2 * γ * (r - a))) := by
          rw [ofReal_exp_mul, ofReal_exp_mul]; congr 2; ring
        rw [ofReal_exp_inv]
        calc _ = (ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * ENNReal.ofReal (Real.exp (-(γ * (t - r))))) *
              (θ v (t - r) * q (r, x - (t - r) * v 0, v) ^ 2) := by ring
          _ = _ := by rw [e]; ring

/-- The integral along the paths is bounded in square mean, with a weight in time. -/
lemma duK_L2 {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) (a b γ : ℝ) {q : STV → ℝ≥0∞} (hq : Measurable q)
    {ρ m : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) (hmm : Measurable m)
    (hm : ∀ v, (∫⁻ s in Ici (0 : ℝ), θ v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ m v) :
    I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * (ρ z.2.2 * duK θ a q z ^ 2)) ≤
      I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * (ρ z.2.2 * m z.2.2 ^ 2 * q z ^ 2)) := by
  have hθ1 : Measurable fun y : (ℝ × ℝ) × Phase => θ y.2.2 (y.1.1 - y.1.2) :=
    hθ.comp (by fun_prop : Measurable fun y : (ℝ × ℝ) × Phase => (y.2.2, y.1.1 - y.1.2))
  have hq1 : Measurable fun y : (ℝ × ℝ) × Phase => q (y.1.2, y.2) :=
    hq.comp (by fun_prop : Measurable fun y : (ℝ × ℝ) × Phase => ((y.1.2, y.2) : STV))
  let G : (ℝ × ℝ) × Phase → ℝ≥0∞ := fun y => (ρ y.2.2 * m y.2.2) * (θ y.2.2 (y.1.1 - y.1.2) * ENNReal.ofReal (Real.exp (γ * (y.1.1 - y.1.2))) *
      (ENNReal.ofReal (Real.exp (2 * γ * (y.1.2 - a))) * q (y.1.2, y.2) ^ 2))
  have hG : Measurable G := by unfold G; fun_prop
  calc _ ≤ ∫⁻ t in Ico a b, ∫⁻ z : Phase, ∫⁻ r in Ioc a t, G ((t, r), z.1 - (t - r) * z.2 0, z.2) := by
        refine lintegral_mono fun t => lintegral_mono fun z => ?_
        have h := duK_cs hθ a γ hq (hm z.2) t z.1
        have hm2 : Measurable fun r : ℝ => θ z.2 (t - r) * ENNReal.ofReal (Real.exp (γ * (t - r))) *
            (ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * q (r, z.1 - (t - r) * z.2 0, z.2) ^ 2) := by
          have h1 : Measurable fun r : ℝ => θ z.2 (t - r) := hθ.comp (by fun_prop : Measurable fun r : ℝ => (z.2, t - r))
          have h2 : Measurable fun r : ℝ => q (r, z.1 - (t - r) * z.2 0, z.2) :=
            hq.comp (by fun_prop : Measurable fun r : ℝ => ((r, z.1 - (t - r) * z.2 0, z.2) : STV))
          fun_prop
        have e : (∫⁻ r in Ioc a t, G ((t, r), z.1 - (t - r) * z.2 0, z.2)) = (ρ z.2 * m z.2) * ∫⁻ r in Ioc a t,
            θ z.2 (t - r) * ENNReal.ofReal (Real.exp (γ * (t - r))) *
              (ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * q (r, z.1 - (t - r) * z.2 0, z.2) ^ 2) := by
          rw [← lintegral_const_mul _ hm2]
        rw [e]
        calc _ = ρ z.2 * (ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * duK θ a q (t, z.1, z.2) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_right h _
          _ = _ := by ring
    _ ≤ _ := ton hG a b
    _ ≤ _ := by
        refine lintegral_mono fun r => lintegral_mono fun z => ?_
        have h1 : Measurable fun t : ℝ => θ z.2 (t - r) * ENNReal.ofReal (Real.exp (γ * (t - r))) := by
          have h1 : Measurable fun t : ℝ => θ z.2 (t - r) := hθ.comp (by fun_prop : Measurable fun t : ℝ => (z.2, t - r))
          fun_prop
        have e : (∫⁻ t in Ici r, G ((t, r), z)) = (∫⁻ t in Ici r, θ z.2 (t - r) * ENNReal.ofReal (Real.exp (γ * (t - r)))) *
            (ρ z.2 * m z.2 * (ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * q (r, z) ^ 2)) := by
          rw [← lintegral_mul_const _ h1]
          exact lintegral_congr fun t => by unfold G; ring
        rw [e, time_B (g := fun s => θ z.2 s * ENNReal.ofReal (Real.exp (γ * s))) r]
        calc _ ≤ m z.2 * (ρ z.2 * m z.2 * (ENNReal.ofReal (Real.exp (2 * γ * (r - a))) * q (r, z) ^ 2)) := mul_le_mul_left (hm z.2) _
          _ = _ := by ring

/-- The square mean at one time. -/
lemma duK_slice {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) (a t : ℝ) {q : STV → ℝ≥0∞} (hq : Measurable q)
    {ρ m : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) (hmm : Measurable m) (hm : ∀ v, (∫⁻ s in Ici (0 : ℝ), θ v s) ≤ m v) :
    (∫⁻ z : Phase, ρ z.2 * duK θ a q (t, z) ^ 2) ≤ ∫⁻ r in Ioc a t, ∫⁻ z : Phase, ρ z.2 * m z.2 * θ z.2 (t - r) * q (r, z) ^ 2 := by
  have hθ1 : Measurable fun y : ℝ × Phase => θ y.2.2 (t - y.1) :=
    hθ.comp (by fun_prop : Measurable fun y : ℝ × Phase => (y.2.2, t - y.1))
  let G : ℝ × Phase → ℝ≥0∞ := fun y => ρ y.2.2 * m y.2.2 * θ y.2.2 (t - y.1) * q y ^ 2
  have hG : Measurable G := by unfold G; fun_prop
  refine le_trans (lintegral_mono fun z => ?_) (le_of_eq (ton_slice hG a t))
  have h := duK_cs hθ a 0 hq (m := m z.2) (by simpa using hm z.2) t z.1
  simp only [mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_one] at h
  have hm2 : Measurable fun r : ℝ => θ z.2 (t - r) * q (r, z.1 - (t - r) * z.2 0, z.2) ^ 2 := by
    have h1 : Measurable fun r : ℝ => θ z.2 (t - r) := hθ.comp (by fun_prop : Measurable fun r : ℝ => (z.2, t - r))
    have h2 : Measurable fun r : ℝ => q (r, z.1 - (t - r) * z.2 0, z.2) :=
      hq.comp (by fun_prop : Measurable fun r : ℝ => ((r, z.1 - (t - r) * z.2 0, z.2) : STV))
    fun_prop
  have e : (∫⁻ r in Ioc a t, G (r, z.1 - (t - r) * z.2 0, z.2)) = (ρ z.2 * m z.2) * ∫⁻ r in Ioc a t,
      θ z.2 (t - r) * q (r, z.1 - (t - r) * z.2 0, z.2) ^ 2 := by
    rw [← lintegral_const_mul _ hm2]
    exact lintegral_congr fun r => by unfold G; ring
  rw [e, mul_assoc]
  exact mul_le_mul_right h _

end DiffusionWaves.SplitAux
