-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxE

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

/- Functions of the space at a fixed time, with their derivatives. -/

lemma Env.slice {f : ℝ → ℝ → ℝ} (hf : Env K f) {s : ℝ} (hs : s ∈ K) :
    Env (univ : Set ℝ) (fun _ => f s) := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  obtain ⟨A, hA, ha⟩ := hf.maj
  exact ⟨fun _ _ => hf.meas s hs, ⟨M, hM, fun _ _ => hm s hs⟩, A, hA, fun _ _ => ha s hs⟩

lemma Bd.slice {f : ℝ → ℝ → ℝ} (hf : Bd K f) {s : ℝ} (hs : s ∈ K) :
    Bd (univ : Set ℝ) (fun _ => f s) := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  exact ⟨fun _ _ => hf.meas s hs, ⟨M, hM, fun _ _ => hm s hs⟩⟩

structure Sp (f f' : ℝ → ℝ) : Prop where
  der : ∀ y, HasDerivAt f (f' y) y
  env : Env (univ : Set ℝ) (fun _ => f)
  envd : Env (univ : Set ℝ) (fun _ => f')

structure SpB (f f' : ℝ → ℝ) : Prop where
  der : ∀ y, HasDerivAt f (f' y) y
  bd : Bd (univ : Set ℝ) (fun _ => f)
  bdd : Bd (univ : Set ℝ) (fun _ => f')

variable {a a' b b' w w' : ℝ → ℝ}

lemma Sp.toB (ha : Sp a a') : SpB a a' := ⟨ha.der, ha.env.bd, ha.envd.bd⟩

lemma Sp.add (ha : Sp a a') (hb : Sp b b') :
    Sp (fun y => a y + b y) (fun y => a' y + b' y) :=
  ⟨fun y => (ha.der y).add (hb.der y), ha.env.add hb.env, ha.envd.add hb.envd⟩

lemma Sp.smul (ha : Sp a a') (c : ℝ) : Sp (fun y => c * a y) (fun y => c * a' y) :=
  ⟨fun y => (ha.der y).const_mul c, ha.env.smul c, ha.envd.smul c⟩

lemma Sp.mulB (ha : Sp a a') (hb : SpB b b') :
    Sp (fun y => a y * b y) (fun y => a' y * b y + a y * b' y) :=
  ⟨fun y => (ha.der y).mul (hb.der y), ha.env.mulb hb.bd,
    (ha.envd.mulb hb.bd).add (ha.env.mulb hb.bdd)⟩

lemma Sp.mul (ha : Sp a a') (hb : Sp b b') :
    Sp (fun y => a y * b y) (fun y => a' y * b y + a y * b' y) := ha.mulB hb.toB

lemma SpB.mul (ha : SpB a a') (hb : SpB b b') :
    SpB (fun y => a y * b y) (fun y => a' y * b y + a y * b' y) :=
  ⟨fun y => (ha.der y).mul (hb.der y), ha.bd.mul hb.bd,
    (ha.bdd.mul hb.bd).add (ha.bd.mul hb.bdd)⟩

lemma Sp.pow (ha : Sp a a') (j : ℕ) :
    Sp (fun y => a y ^ (j + 1)) (fun y => ((j : ℝ) + 1) * a y ^ j * a' y) := by
  refine ⟨?_, ?_, Env.bmul ((ha.env.bd.pow j).smul _) ha.envd⟩
  · intro y
    have h := (ha.der y).fun_pow (j + 1)
    simpa using h
  · have h := Env.bmul (ha.env.bd.pow j) ha.env
    simpa only [pow_succ] using h

lemma Sp.congr {b b' : ℝ → ℝ} (ha : Sp a a') (h : ∀ y, b y = a y) (h' : ∀ y, b' y = a' y) :
    Sp b b' := by
  have e : b = a := funext h
  have e' : b' = a' := funext h'
  rw [e, e']
  exact ha

lemma SpB.congr {b b' : ℝ → ℝ} (ha : SpB a a') (h : ∀ y, b y = a y) (h' : ∀ y, b' y = a' y) :
    SpB b b' := by
  have e : b = a := funext h
  have e' : b' = a' := funext h'
  rw [e, e']
  exact ha

lemma Sp.cont (ha : Sp a a') : Continuous a :=
  continuous_iff_continuousAt.mpr fun y => (ha.der y).continuousAt

/-- The integral of the derivative of a product is zero. -/
lemma flux_zero (ha : Sp a a') (hb : Sp b b') (hw : SpB w w') :
    Integrable (fun y => a' y * b y * w y + a y * b' y * w y + a y * b y * w' y) volume ∧
    (∫ y, (a' y * b y * w y + a y * b' y * w y + a y * b y * w' y)) = 0 := by
  have hbw := hb.mulB hw
  have hi : Integrable (fun y => a y * (b y * w y)) volume :=
    ha.env.integrable_mul hbw.env (mem_univ (0 : ℝ))
  have hi' : Integrable (fun y => a' y * (b y * w y) + a y * (b' y * w y + b y * w' y)) volume :=
    (ha.envd.integrable_mul hbw.env (mem_univ (0 : ℝ))).add
      (ha.env.integrable_mul hbw.envd (mem_univ (0 : ℝ)))
  have he : (fun y => a' y * b y * w y + a y * b' y * w y + a y * b y * w' y) =
      fun y => a' y * (b y * w y) + a y * (b' y * w y + b y * w' y) := by
    funext y
    ring
  rw [he]
  exact ⟨hi', integral_eq_zero_of_hasDerivAt_of_integrable
    (fun y => (ha.der y).mul (hbw.der y)) hi' hi⟩

/-- The two half-lines. -/
def side (w : Bool) (y : ℝ) : Set ℝ := if w then Iic y else Ici y

lemma side_deriv (w : Bool) {v : ℝ → ℝ} (hv : Continuous v) (hi : Integrable v volume) (y : ℝ) :
    HasDerivAt (fun z => ∫ x in side w z, v x) (stageSign w * v y) y := by
  cases w
  · simpa [side, stageSign] using primitive_right hv hi y
  · simpa [side, stageSign] using primitive_left hv hi y

lemma side_ftc (w : Bool) {v v' : ℝ → ℝ} (hd : ∀ y, HasDerivAt v (v' y) y)
    (hi : Integrable v volume) (hi' : Integrable v' volume) (y : ℝ) :
    (∫ x in side w y, v' x) = stageSign w * v y := by
  cases w
  · have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y) (fun x _ => hd x) hi'.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := y) (fun x _ => hd x)
        hi'.integrableOn hi.integrableOn)
    simp only [side, stageSign, Bool.false_eq_true, if_false]
    rw [integral_Ici_eq_integral_Ioi, h]
    ring
  · have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := y) (fun x _ => hd x) hi'.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := y) (fun x _ => hd x)
        hi'.integrableOn hi.integrableOn)
    simp only [side, stageSign, if_true]
    rw [h]
    ring

lemma side_abs (w : Bool) {v g : ℝ → ℝ} (hg : Integrable g volume) (h : ∀ x, |v x| ≤ g x) (y : ℝ) :
    |∫ x in side w y, v x| ≤ ∫ x, g x := by
  have h₀ : ∀ x, 0 ≤ g x := fun x => (abs_nonneg _).trans (h x)
  have h₁ : ‖∫ x in side w y, v x‖ ≤ ∫ x in side w y, g x :=
    norm_integral_le_of_norm_le hg.integrableOn (Eventually.of_forall h)
  exact h₁.trans (setIntegral_le_integral hg (Eventually.of_forall h₀))

namespace StageSlab

/- The weights. -/

lemma st_nice (I : StageSlab P C₀) (hK : I.Good K) :
    Nice K (dy (I.F.St P)) (dt (dy (I.F.St P))) := by
  have h := (hK.2.2.2 _ I.h.solves.tame_S 1).add
    ((hK.2.2.2 _ I.h.solves.tame_u 2).smul P.α)
  exact (h.of_eq hK.1 (fun s hs y => meet_st_space I.h.solves (hK.2.1 hs) y)).self

lemma st_time_env (I : StageSlab P C₀) (hK : I.Good K) : Env K (dt (I.F.St P)) := by
  have h := (hK.2.2.2 _ I.h.solves.tame_S 0).envt.add
    (((hK.2.2.2 _ I.h.solves.tame_u 1).envt).smul P.α)
  exact h.congr (fun s hs y => meet_st_time I.h.solves (hK.2.1 hs) y)

lemma st_second_env (I : StageSlab P C₀) (hK : I.Good K) : Env K (dy (dy (I.F.St P))) := by
  have h := (hK.2.2.2 _ I.h.solves.tame_S 2).env.add
    (((hK.2.2.2 _ I.h.solves.tame_u 3).env).smul P.α)
  exact h.congr (fun s hs y => meet_st_space_two I.h.solves (hK.2.1 hs) y)

lemma ft_env (I : StageSlab P C₀) (hK : I.Good K) : Env K (dy (I.F.Ft P)) := by
  have h := ((I.st_time_env hK).add ((I.st_second_env hK).smul (-P.α))).add
    ((hK.2.2.2 _ I.h.solves.tame_src 0).env.smul (-1))
  refine h.congr (fun s hs y => ?_)
  have e := meet_st_equation I.h.solves (hK.2.1 hs) y
  change dt (I.F.St P) s y = P.α * dy (dy (I.F.St P)) s y + _ + _ at e
  rw [e]
  simp only [Function.iterate_zero_apply]
  ring

lemma z_sq (I : StageSlab P C₀) (s y : ℝ) :
    I.z s y ^ 2 = (I.Λ ^ 2)⁻¹ * dy (I.F.St P) s y ^ 2 := by
  unfold z
  rw [div_pow, sq_abs, div_eq_mul_inv, mul_comm]

lemma weight_eq (I : StageSlab P C₀) (w : Bool) (s y : ℝ) :
    I.weight w s y = Real.exp (-((I.Λ ^ 2)⁻¹ * ∫ x in side w y, dy (I.F.St P) s x ^ 2)) := by
  unfold weight side
  cases w
  · simp only [Bool.false_eq_true, if_false, z_sq, integral_const_mul]
  · simp only [if_true, z_sq, integral_const_mul]

lemma weight_space (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    HasDerivAt (I.weight w s) (-(stageSign w * I.z s y ^ 2 * I.weight w s y)) y := by
  have hn := I.st_nice hK
  have hv := ((meet_st_smooth I.h.solves).space I.h.solves.isOpen).diff_y (hK.2.1 hs)
  have hc : Continuous (fun x => dy (I.F.St P) s x ^ 2) := hv.continuous.pow 2
  have hi : Integrable (fun x => dy (I.F.St P) s x ^ 2) volume := by
    simpa only [pow_two] using hn.env.integrable_mul hn.env hs
  have h := (((side_deriv w hc hi y).const_mul (I.Λ ^ 2)⁻¹).neg).exp
  have he : I.weight w s = fun z =>
      Real.exp (-((I.Λ ^ 2)⁻¹ * ∫ x in side w z, dy (I.F.St P) s x ^ 2)) := funext (I.weight_eq w s)
  rw [he]
  refine h.congr_deriv ?_
  rw [I.z_sq]
  simp only [Pi.neg_apply]
  ring

noncomputable def weightT (I : StageSlab P C₀) (w : Bool) (s y : ℝ) : ℝ :=
  -(I.weight w s y * ((I.Λ ^ 2)⁻¹ *
    ∫ x in side w y, 2 * dy (I.F.St P) s x * dt (dy (I.F.St P)) s x))

lemma weight_time (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    HasDerivAt (fun r => I.weight w r y) (I.weightT w s y) s := by
  have h := (((deriv_set_sq hK.1 hs (I.st_nice hK) (side w y)).const_mul (I.Λ ^ 2)⁻¹).neg).exp
  have he : (fun r => I.weight w r y) = fun r =>
      Real.exp (-((I.Λ ^ 2)⁻¹ * ∫ x in side w y, dy (I.F.St P) r x ^ 2)) :=
    funext fun r => I.weight_eq w r y
  rw [he]
  refine h.congr_deriv ?_
  unfold weightT
  rw [I.weight_eq]
  simp only [Pi.neg_apply]
  ring

lemma weight_bd (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) : Bd K (I.weight w) := by
  refine ⟨fun s hs => ?_, 1, zero_le_one, fun s _ y => ?_⟩
  · exact (continuous_iff_continuousAt.mpr
      fun y => (I.weight_space hK w hs y).continuousAt).measurable
  · rw [abs_of_pos (I.weight_pos w s y)]
    exact I.weight_le_one w s y

lemma weightT_bd (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) : Bd K (I.weightT w) := by
  have hn := I.st_nice hK
  have hJ := I.h.solves.isOpen
  have hm := (meet_st_smooth I.h.solves).space hJ
  obtain ⟨A, hA, ha⟩ := (hn.env.smul 2).pair hn.envt
  have hP : Bd K (fun s y => ∫ x in side w y, 2 * dy (I.F.St P) s x * dt (dy (I.F.St P)) s x) := by
    refine ⟨fun s hs => ?_, |∫ x, A x|, abs_nonneg _, fun s hs y =>
      (side_abs w hA (fun x => ha s hs x) y).trans (le_abs_self _)⟩
    have hc : Continuous (fun x => 2 * dy (I.F.St P) s x * dt (dy (I.F.St P)) s x) :=
      (continuous_const.mul (hm.diff_y (hK.2.1 hs)).continuous).mul
        ((hm.time hJ).diff_y (hK.2.1 hs)).continuous
    exact (continuous_iff_continuousAt.mpr fun y => (side_deriv w hc
      ((hn.env.smul 2).integrable_mul hn.envt hs) y).continuousAt).measurable
  have h := ((I.weight_bd hK w).mul (hP.smul (I.Λ ^ 2)⁻¹)).smul (-1)
  refine (congrArg (Bd K) (funext fun s => funext fun y => ?_)).mp h
  unfold weightT
  ring

lemma g_parts (I : StageSlab P C₀) (s y : ℝ) :
    0 ≤ I.g s y ∧ |dy (dy (I.F.St P)) s y| ≤ I.Λ * I.g s y ∧
    |dy (I.F.Ft P) s y| ≤ I.Λ * I.g s y ∧ |I.F.src s y| ≤ I.Λ * I.g s y := by
  have hΛ := I.Λ_pos
  let A := (dy^[2] (I.F.St P)) s y
  let B := dy (I.F.Ft P) s y
  let D := I.F.src s y
  have he : I.Λ * I.g s y = Real.sqrt (A ^ 2 + B ^ 2 + D ^ 2) := by
    unfold g
    exact mul_div_cancel₀ _ hΛ.ne'
  have h₀ : 0 ≤ I.g s y := div_nonneg (Real.sqrt_nonneg _) hΛ.le
  refine ⟨h₀, ?_, ?_, ?_⟩ <;> rw [he] <;> apply Real.abs_le_sqrt
  · change A ^ 2 ≤ _
    linarith only [sq_nonneg B, sq_nonneg D]
  · change B ^ 2 ≤ _
    linarith only [sq_nonneg A, sq_nonneg D]
  · change D ^ 2 ≤ _
    linarith only [sq_nonneg A, sq_nonneg B]

lemma g_sq_integrable (I : StageSlab P C₀) (hK : I.Good K) {s : ℝ} (hs : s ∈ K) :
    Integrable (fun y => I.g s y ^ 2) volume := by
  have h₁ := (I.st_second_env hK).integrable_mul (I.st_second_env hK) hs
  have h₂ := (I.ft_env hK).integrable_mul (I.ft_env hK) hs
  have e₃ := (hK.2.2.2 _ I.h.solves.tame_src 0).env
  have h₃ := e₃.integrable_mul e₃ hs
  have h := ((h₁.add h₂).add h₃).const_mul (I.Λ ^ 2)⁻¹
  refine h.congr (Eventually.of_forall fun y => ?_)
  unfold g
  simp only [Pi.add_apply, Function.iterate_zero_apply]
  rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]
  change _ = ((dy (dy (I.F.St P)) s y) ^ 2 + _ + _) * _
  ring

/-- The derivative of the weight in the time. -/
lemma weightT_le (I : StageSlab P C₀) (hK : I.Good K) (w : Bool) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    |I.weightT w s y| ≤ (2 * P.α + 4) * (I.z s y * I.g s y + I.k s) := by
  have hΛ := I.Λ_pos
  have hJ := I.h.solves.isOpen
  have hsm := meet_st_smooth I.h.solves
  have hα := P.α_pos
  let V := dy (I.F.St P) s
  let V' := dy (dy (I.F.St P)) s
  let H := dt (I.F.St P) s
  let H' := dt (dy (I.F.St P)) s
  have eV : Env K (dy (I.F.St P)) := (I.st_nice hK).env
  have eV' := I.st_second_env hK
  have eH := I.st_time_env hK
  have eH' := (I.st_nice hK).envt
  have dV : ∀ x, HasDerivAt V (V' x) x :=
    fun x => ((hsm.space hJ).diff_y (hK.2.1 hs) x).hasDerivAt
  have dH : ∀ x, HasDerivAt H (H' x) x := by
    intro x
    have h := ((hsm.time hJ).diff_y (hK.2.1 hs) x).hasDerivAt
    change HasDerivAt H (dt (dy (I.F.St P)) s x) x
    rw [hsm.commute hJ (hK.2.1 hs) x]
    exact h
  have hH : ∀ x, |H x| ≤ (P.α + 2) * (I.Λ * I.g s x) := by
    intro x
    obtain ⟨h₀, h₁, h₂, h₃⟩ := I.g_parts s x
    have e : H x = P.α * dy (dy (I.F.St P)) s x + dy (I.F.Ft P) s x + I.F.src s x :=
      meet_st_equation I.h.solves (hK.2.1 hs) x
    rw [e]
    have h₄ := abs_add_le (P.α * dy (dy (I.F.St P)) s x + dy (I.F.Ft P) s x) (I.F.src s x)
    have h₅ := abs_add_le (P.α * dy (dy (I.F.St P)) s x) (dy (I.F.Ft P) s x)
    rw [abs_mul, abs_of_pos hα] at h₅
    have h₆ := mul_le_mul_of_nonneg_left h₁ hα.le
    linarith only [h₂, h₃, h₄, h₅, h₆]
  have iVH : Integrable (fun x => V x * H x) volume := eV.integrable_mul eH hs
  have iVH' : Integrable (fun x => V' x * H x) volume := eV'.integrable_mul eH hs
  have iV'H : Integrable (fun x => V x * H' x) volume := eV.integrable_mul eH' hs
  have hft := side_ftc w (fun x => (dV x).mul (dH x)) iVH (iVH'.add iV'H) y
  have hsplit : (∫ x in side w y, 2 * V x * H' x) =
      2 * (stageSign w * (V y * H y)) - 2 * ∫ x in side w y, V' x * H x := by
    have h := integral_add (iVH'.integrableOn (s := side w y)) (iV'H.integrableOn (s := side w y))
    have h' : (∫ x in side w y, 2 * V x * H' x) = 2 * ∫ x in side w y, V x * H' x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hft' : (∫ x in side w y, (V' x * H x + V x * H' x)) = stageSign w * (V y * H y) := hft
    rw [h', ← hft', h]
    ring
  have hg := I.g_sq_integrable hK hs
  have hI : |∫ x in side w y, V' x * H x| ≤ (P.α + 2) * I.Λ ^ 2 * I.k s := by
    have h := side_abs w (v := fun x => V' x * H x)
      (hg.const_mul ((P.α + 2) * I.Λ ^ 2)) (fun x => ?_) y
    · rwa [integral_const_mul] at h
    · obtain ⟨h₀, h₁, _, _⟩ := I.g_parts s x
      rw [abs_mul]
      calc
        _ ≤ (I.Λ * I.g s x) * ((P.α + 2) * (I.Λ * I.g s x)) :=
          mul_le_mul h₁ (hH x) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hz : |V y| = I.Λ * I.z s y := by
    unfold z
    exact (mul_div_cancel₀ _ hΛ.ne').symm
  have hσ : |stageSign w| = 1 := by cases w <;> norm_num [stageSign]
  have hz₀ : 0 ≤ I.z s y := div_nonneg (abs_nonneg _) hΛ.le
  have hB : |stageSign w * (V y * H y)| ≤ (P.α + 2) * I.Λ ^ 2 * (I.z s y * I.g s y) := by
    rw [abs_mul, hσ, one_mul, abs_mul, hz]
    calc
      _ ≤ (I.Λ * I.z s y) * ((P.α + 2) * (I.Λ * I.g s y)) :=
        mul_le_mul_of_nonneg_left (hH y) (by positivity)
      _ = _ := by ring
  have hT : |∫ x in side w y, 2 * V x * H' x| ≤
      I.Λ ^ 2 * ((2 * P.α + 4) * (I.z s y * I.g s y + I.k s)) := by
    rw [hsplit]
    have h := abs_sub (2 * (stageSign w * (V y * H y))) (2 * ∫ x in side w y, V' x * H x)
    rw [abs_mul 2, abs_mul 2, abs_two] at h
    linarith only [h, hI, hB]
  change |-(I.weight w s y * ((I.Λ ^ 2)⁻¹ * ∫ x in side w y, 2 * V x * H' x))| ≤ _
  have hw₀ := I.weight_pos w s y
  have hw₁ := I.weight_le_one w s y
  have hinv : 0 < (I.Λ ^ 2)⁻¹ := by positivity
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos hw₀, abs_of_pos hinv]
  calc
    _ ≤ 1 * ((I.Λ ^ 2)⁻¹ * (I.Λ ^ 2 * ((2 * P.α + 4) * (I.z s y * I.g s y + I.k s)))) :=
      mul_le_mul hw₁ (mul_le_mul_of_nonneg_left hT hinv.le) (by positivity) zero_le_one
    _ = _ := by
      rw [one_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end StageSlab

end StageWork

end DiffusionWaves
