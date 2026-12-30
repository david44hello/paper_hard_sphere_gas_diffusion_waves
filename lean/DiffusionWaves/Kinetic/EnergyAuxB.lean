-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The compensating form

A skew form `BB` on functions of `v` that uses nine moments only. For a function `w` the number `BB (v₁ w) w` controls the five moments
of `w` that belong to the null space of `𝓛`, up to the part of `w` that is orthogonal to the null space.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Symmetries -/

/-- A radial cut-off with compact support. -/
noncomputable def cu (v : Vec3) : ℝ := max 0 (1 - ‖v‖)

lemma cu_cont : Continuous cu := by unfold cu; fun_prop

lemma cu_nonneg (v : Vec3) : 0 ≤ cu v := le_max_left _ _

lemma cu_le (v : Vec3) : cu v ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg v])

lemma cu_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (v : Vec3) : cu (R v) = cu v := by unfold cu; rw [R.norm_map]

lemma cu_zero {v : Vec3} (h : 1 ≤ ‖v‖) : cu v = 0 := max_eq_left (by linarith)

/-- The exchange of the first and the second coordinate. -/
noncomputable def sw01 : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

lemma sw01_apply (v : Vec3) : sw01 v 0 = v 1 ∧ sw01 v 1 = v 0 ∧ sw01 v 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sw01, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.swap_apply_def]

lemma avg_iso (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (f : Vec3 → ℝ) : avg (fun v => f (R v)) = avg f := by
  unfold avg
  rw [← int_iso R (fun v => stdGas v * f v)]
  simp only [std_iso]

lemma avg_anti (R : Vec3 ≃ₗᵢ[ℝ] Vec3) {f : Vec3 → ℝ} (h : ∀ v, f (R v) = -f v) : avg f = 0 := by
  have h1 := avg_iso R f
  simp only [h] at h1
  have h2 := avg_smul (-1) f
  simp only [neg_one_mul] at h2
  linarith

lemma avg_int {k : ℕ} {f : Vec3 → ℝ} (H : Pg k f) : Integrable fun v => stdGas v * f v := by
  refine (pg_sM.mul H).int.congr (Eventually.of_forall fun v => ?_)
  simp only [← sM_sq]
  ring

lemma avg_pol {k : ℕ} {P : Vec3 → ℝ} (H : Pg k P) (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) :
    avg (fun v => P v * LinInv.inv a b d v) = a * avg P + (b 0 * avg (fun v => P v * v 0) + (b 1 * avg (fun v => P v * v 1) +
      (b 2 * avg (fun v => P v * v 2) + d * avg (fun v => P v * ‖v‖ ^ 2)))) := by
  have pn : Pg 2 fun v : Vec3 => ‖v‖ ^ 2 := ⟨by fun_prop, 1, fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)]; exact nsq_le v⟩
  have j0 := (avg_int H).const_mul a
  have j1 := (avg_int (H.mul (pg_co 0))).const_mul (b 0)
  have j2 := (avg_int (H.mul (pg_co 1))).const_mul (b 1)
  have j3 := (avg_int (H.mul (pg_co 2))).const_mul (b 2)
  have j4 := (avg_int (H.mul pn)).const_mul d
  have j34 := j3.add j4
  have j24 := j2.add j34
  have j14 := j1.add j24
  unfold avg
  simp only [← integral_const_mul]
  erw [← integral_add j3 j4, ← integral_add j2 j34, ← integral_add j1 j24, ← integral_add j0 j14]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [LinInv.inv, Pi.add_apply]
  ring

lemma avg_pos {f : Vec3 → ℝ} {k : ℕ} (hf : Pg k f) (hc : Continuous f) (h0 : ∀ v, 0 ≤ f v) (v₀ : Vec3) (h : f v₀ ≠ 0) : 0 < avg f := by
  have hs : ∀ v, 0 ≤ stdGas v * f v := fun v => mul_nonneg (CorrAux.stdGas_pos v).le (h0 v)
  unfold avg
  rw [integral_pos_iff_support_of_nonneg hs (avg_int hf)]
  refine (isOpen_ne_fun (CorrAux.continuous_stdGas.mul hc) continuous_const).measure_pos volume ⟨v₀, ?_⟩
  exact mul_ne_zero (CorrAux.stdGas_pos v₀).ne' h

/-! ### The nine weights -/

/-- The mean of `|v|²` with the weight `v₁²` and the cut-off. -/
noncomputable def kap : ℝ := avg (fun v => cu v * v 0 * v 0 * ‖v‖ ^ 2) / avg (fun v => cu v * v 0 * v 0)

/-- The five invariants, and four functions with compact support. -/
noncomputable def pp : Fin 9 → Vec3 → ℝ :=
  ![fun _ => 1, fun v => v 0, fun v => v 1, fun v => v 2, fun v => ‖v‖ ^ 2 - 3, fun v => cu v * (v 0 ^ 2 - v 1 ^ 2), fun v => cu v * (v 0 * v 1),
    fun v => cu v * (v 0 * v 2), fun v => cu v * (v 0 * (‖v‖ ^ 2 - kap))]

lemma pp_vals (v : Vec3) : pp 0 v = 1 ∧ pp 1 v = v 0 ∧ pp 2 v = v 1 ∧ pp 3 v = v 2 ∧ pp 4 v = ‖v‖ ^ 2 - 3 ∧
    pp 5 v = cu v * (v 0 ^ 2 - v 1 ^ 2) ∧ pp 6 v = cu v * (v 0 * v 1) ∧ pp 7 v = cu v * (v 0 * v 2) ∧
    pp 8 v = cu v * (v 0 * (‖v‖ ^ 2 - kap)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma pg_sq : Pg 2 fun v : Vec3 => ‖v‖ ^ 2 :=
  ⟨by fun_prop, 1, fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)]; exact nsq_le v⟩

lemma pg_cu : Pg 0 cu := ⟨cu_cont.measurable, 1, fun v => by rw [abs_of_nonneg (cu_nonneg v)]; simpa using cu_le v⟩

lemma pp_cont (j : Fin 9) : Continuous (pp j) := by
  have h := cu_cont
  fin_cases j
  · exact continuous_const
  · change Continuous fun v : Vec3 => v 0; fun_prop
  · change Continuous fun v : Vec3 => v 1; fun_prop
  · change Continuous fun v : Vec3 => v 2; fun_prop
  · change Continuous fun v : Vec3 => ‖v‖ ^ 2 - 3; fun_prop
  · change Continuous fun v : Vec3 => cu v * (v 0 ^ 2 - v 1 ^ 2); fun_prop
  · change Continuous fun v : Vec3 => cu v * (v 0 * v 1); fun_prop
  · change Continuous fun v : Vec3 => cu v * (v 0 * v 2); fun_prop
  · change Continuous fun v : Vec3 => cu v * (v 0 * (‖v‖ ^ 2 - kap)); fun_prop

lemma pg_pp (j : Fin 9) : Pg 3 (pp j) := by
  have c0 := pg_co 0
  have c1 := pg_co 1
  have c2 := pg_co 2
  fin_cases j
  · exact (Pg.const 1).up (by norm_num)
  · exact c0.up (by norm_num)
  · exact c1.up (by norm_num)
  · exact c2.up (by norm_num)
  · exact (pg_sq.sub ((Pg.const 3).up (by norm_num))).up (by norm_num)
  · have h : Pg 2 fun v : Vec3 => v 0 ^ 2 - v 1 ^ 2 := by
      have e : (fun v : Vec3 => v 0 ^ 2 - v 1 ^ 2) = fun v => v 0 * v 0 - v 1 * v 1 := by funext v; ring
      rw [e]
      exact (c0.mul c0).sub (c1.mul c1)
    exact (pg_cu.mul h).up (by norm_num)
  · exact (pg_cu.mul (c0.mul c1)).up (by norm_num)
  · exact (pg_cu.mul (c0.mul c2)).up (by norm_num)
  · exact (pg_cu.mul (c0.mul (pg_sq.sub ((Pg.const kap).up (by norm_num))))).up (by norm_num)

/-- The last four weights are bounded. -/
lemma pp_bdd : ∃ K > (0 : ℝ), ∀ j : Fin 9, 5 ≤ j → ∀ v, |pp j v| ≤ K := by
  refine ⟨2 + |kap|, by positivity, fun j hj v => ?_⟩
  by_cases hv : 1 ≤ ‖v‖
  · have h0 := cu_zero hv
    have : pp j v = 0 := by
      revert hj
      fin_cases j <;> intro hj
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · change cu v * _ = 0; rw [h0, zero_mul]
      · change cu v * _ = 0; rw [h0, zero_mul]
      · change cu v * _ = 0; rw [h0, zero_mul]
      · change cu v * _ = 0; rw [h0, zero_mul]
    rw [this, abs_zero]
    positivity
  · push Not at hv
    have hc : ∀ i, |v i| ≤ 1 := fun i => (coord_le v i).trans hv.le
    have hn : |‖v‖ ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg v) hv.le
    have hcu : |cu v| ≤ 1 := by rw [abs_of_nonneg (cu_nonneg v)]; exact cu_le v
    have m2 : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun hx hy => abs_mul_le' hx hy
    have hk := abs_nonneg kap
    have s : ∀ i, |v i ^ 2| ≤ 1 := fun i => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hc i)
    revert hj
    fin_cases j <;> intro hj
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · change |cu v * (v 0 ^ 2 - v 1 ^ 2)| ≤ _
      have := m2 hcu ((abs_sub (v 0 ^ 2) (v 1 ^ 2)).trans (add_le_add (s 0) (s 1)))
      linarith
    · change |cu v * (v 0 * v 1)| ≤ _
      have := m2 hcu (m2 (hc 0) (hc 1))
      linarith
    · change |cu v * (v 0 * v 2)| ≤ _
      have := m2 hcu (m2 (hc 0) (hc 2))
      linarith
    · change |cu v * (v 0 * (‖v‖ ^ 2 - kap))| ≤ _
      have := m2 hcu (m2 (hc 0) ((abs_sub (‖v‖ ^ 2) kap).trans (add_le_add hn le_rfl)))
      linarith

/-! ### The table of the integrals -/

lemma refl3 (j : Fin 3) (v : Vec3) : refl j v 0 = (if (0 : Fin 3) = j then -v 0 else v 0) ∧ refl j v 1 = (if (1 : Fin 3) = j then -v 1 else v 1) ∧
    refl j v 2 = (if (2 : Fin 3) = j then -v 2 else v 2) ∧ ‖refl j v‖ = ‖v‖ ∧ cu (refl j v) = cu v :=
  ⟨refl_apply j 0 v, refl_apply j 1 v, refl_apply j 2 v, (refl j).norm_map v, cu_iso _ v⟩

lemma cu_pos_pt {v : Vec3} (h : ‖v‖ < 1) : cu v ≠ 0 := by
  unfold cu
  rw [max_eq_right (by linarith)]
  linarith

lemma basis_norm_smul (c : ℝ) (i : Fin 3) : ‖c • stdBasis i‖ = |c| := by rw [norm_smul, stdBasis_norm, mul_one, Real.norm_eq_abs]

lemma basis_val (c : ℝ) : (c • stdBasis 0 : Vec3) 0 = c ∧ (c • stdBasis 0 : Vec3) 1 = 0 ∧ (c • stdBasis 0 : Vec3) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [stdBasis]

lemma den_pos : 0 < avg fun v => cu v * v 0 * v 0 := by
  have hp : Pg (0 + 1 + 1) fun v => cu v * v 0 * v 0 := (pg_cu.mul (pg_co 0)).mul (pg_co 0)
  have hc := cu_cont
  refine avg_pos hp (by fun_prop) (fun v => ?_) ((1 / 2 : ℝ) • stdBasis 0) ?_
  · rw [mul_assoc]; exact mul_nonneg (cu_nonneg v) (mul_self_nonneg _)
  · obtain ⟨h0, -, -⟩ := basis_val (1 / 2)
    rw [h0]
    have := cu_pos_pt (v := (1 / 2 : ℝ) • stdBasis 0) (by rw [basis_norm_smul]; norm_num [abs_of_pos])
    simpa using this

/-- The mean with the weight `|v|² - kap` is zero. -/
lemma kap_zero : avg (fun v => cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap)) = 0 := by
  have hp : Pg 2 fun v => cu v * v 0 * v 0 := (pg_cu.mul (pg_co 0)).mul (pg_co 0)
  have i1 := avg_int (hp.mul pg_sq)
  have i2 := (avg_int hp).const_mul kap
  have e : avg (fun v => cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap)) = avg (fun v => cu v * v 0 * v 0 * ‖v‖ ^ 2) - kap * avg fun v => cu v * v 0 * v 0 := by
    unfold avg
    rw [← integral_const_mul, ← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [e]
  unfold kap
  rw [div_mul_cancel₀ _ den_pos.ne', sub_self]

/-- The integrals of the four weights with the invariants are zero. -/
lemma tab_zero (j : Fin 9) (hj : 5 ≤ j) (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) : avg (fun v => pp j v * LinInv.inv a b d v) = 0 := by
  rw [avg_pol (pg_pp j)]
  have H : avg (pp j) = 0 ∧ avg (fun v => pp j v * v 0) = 0 ∧ avg (fun v => pp j v * v 1) = 0 ∧ avg (fun v => pp j v * v 2) = 0 ∧
      avg (fun v => pp j v * ‖v‖ ^ 2) = 0 := by
    revert hj
    fin_cases j <;> intro hj
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · refine ⟨avg_anti sw01 fun v => ?_, avg_anti (refl 0) fun v => ?_, avg_anti (refl 1) fun v => ?_, avg_anti (refl 2) fun v => ?_,
        avg_anti sw01 fun v => ?_⟩
      · change cu (sw01 v) * (sw01 v 0 ^ 2 - sw01 v 1 ^ 2) = -(cu v * (v 0 ^ 2 - v 1 ^ 2))
        rw [cu_iso, (sw01_apply v).1, (sw01_apply v).2.1]; ring
      · change cu (refl 0 v) * (refl 0 v 0 ^ 2 - refl 0 v 1 ^ 2) * refl 0 v 0 = -(cu v * (v 0 ^ 2 - v 1 ^ 2) * v 0)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r4]; simp
      · change cu (refl 1 v) * (refl 1 v 0 ^ 2 - refl 1 v 1 ^ 2) * refl 1 v 1 = -(cu v * (v 0 ^ 2 - v 1 ^ 2) * v 1)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
        rw [r0, r1, r4]; simp
      · change cu (refl 2 v) * (refl 2 v 0 ^ 2 - refl 2 v 1 ^ 2) * refl 2 v 2 = -(cu v * (v 0 ^ 2 - v 1 ^ 2) * v 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
        rw [r0, r1, r2, r4]; simp
      · change cu (sw01 v) * (sw01 v 0 ^ 2 - sw01 v 1 ^ 2) * ‖sw01 v‖ ^ 2 = -(cu v * (v 0 ^ 2 - v 1 ^ 2) * ‖v‖ ^ 2)
        rw [cu_iso, (sw01_apply v).1, (sw01_apply v).2.1, sw01.norm_map]; ring
    · refine ⟨avg_anti (refl 0) fun v => ?_, avg_anti (refl 1) fun v => ?_, avg_anti (refl 0) fun v => ?_, avg_anti (refl 0) fun v => ?_,
        avg_anti (refl 0) fun v => ?_⟩
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 1) = -(cu v * (v 0 * v 1))
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r4]; simp
      · change cu (refl 1 v) * (refl 1 v 0 * refl 1 v 1) * refl 1 v 0 = -(cu v * (v 0 * v 1) * v 0)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
        rw [r0, r1, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 1) * refl 0 v 1 = -(cu v * (v 0 * v 1) * v 1)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 1) * refl 0 v 2 = -(cu v * (v 0 * v 1) * v 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r2, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 1) * ‖refl 0 v‖ ^ 2 = -(cu v * (v 0 * v 1) * ‖v‖ ^ 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r3, r4]; simp
    · refine ⟨avg_anti (refl 0) fun v => ?_, avg_anti (refl 2) fun v => ?_, avg_anti (refl 0) fun v => ?_, avg_anti (refl 0) fun v => ?_,
        avg_anti (refl 0) fun v => ?_⟩
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 2) = -(cu v * (v 0 * v 2))
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r2, r4]; simp
      · change cu (refl 2 v) * (refl 2 v 0 * refl 2 v 2) * refl 2 v 0 = -(cu v * (v 0 * v 2) * v 0)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
        rw [r0, r2, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 2) * refl 0 v 1 = -(cu v * (v 0 * v 2) * v 1)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r2, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 2) * refl 0 v 2 = -(cu v * (v 0 * v 2) * v 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r2, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * refl 0 v 2) * ‖refl 0 v‖ ^ 2 = -(cu v * (v 0 * v 2) * ‖v‖ ^ 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r2, r3, r4]; simp
    · refine ⟨avg_anti (refl 0) fun v => ?_, ?_, avg_anti (refl 0) fun v => ?_, avg_anti (refl 0) fun v => ?_,
        avg_anti (refl 0) fun v => ?_⟩
      · change cu (refl 0 v) * (refl 0 v 0 * (‖refl 0 v‖ ^ 2 - kap)) = -(cu v * (v 0 * (‖v‖ ^ 2 - kap)))
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r3, r4]; simp
      · rw [← kap_zero]
        refine avg_congr fun v => ?_
        change cu v * (v 0 * (‖v‖ ^ 2 - kap)) * v 0 = _
        ring
      · change cu (refl 0 v) * (refl 0 v 0 * (‖refl 0 v‖ ^ 2 - kap)) * refl 0 v 1 = -(cu v * (v 0 * (‖v‖ ^ 2 - kap)) * v 1)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r1, r3, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * (‖refl 0 v‖ ^ 2 - kap)) * refl 0 v 2 = -(cu v * (v 0 * (‖v‖ ^ 2 - kap)) * v 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r2, r3, r4]; simp
      · change cu (refl 0 v) * (refl 0 v 0 * (‖refl 0 v‖ ^ 2 - kap)) * ‖refl 0 v‖ ^ 2 = -(cu v * (v 0 * (‖v‖ ^ 2 - kap)) * ‖v‖ ^ 2)
        obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
        rw [r0, r3, r4]; simp
  obtain ⟨h0, h1, h2, h3, h4⟩ := H
  rw [h0, h1, h2, h3, h4]
  ring

/-- The integrals of the weights times `v₁`. -/
lemma tab_flux : ∃ k₅ > (0 : ℝ), ∃ k₆ > (0 : ℝ), ∃ k₇ > (0 : ℝ), ∃ k₈ > (0 : ℝ), ∀ (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ),
    avg (fun v => pp 1 v * v 0 * LinInv.inv a b d v) = a + 5 * d ∧
    avg (fun v => pp 2 v * v 0 * LinInv.inv a b d v) = 0 ∧ avg (fun v => pp 3 v * v 0 * LinInv.inv a b d v) = 0 ∧
    avg (fun v => pp 4 v * v 0 * LinInv.inv a b d v) = 2 * b 0 ∧ avg (fun v => pp 5 v * v 0 * LinInv.inv a b d v) = k₅ * b 0 ∧
    avg (fun v => pp 6 v * v 0 * LinInv.inv a b d v) = k₆ * b 1 ∧ avg (fun v => pp 7 v * v 0 * LinInv.inv a b d v) = k₇ * b 2 ∧
    avg (fun v => pp 8 v * v 0 * LinInv.inv a b d v) = k₈ * d := by
  have hc := cu_cont
  have pv : ∀ j, Pg (3 + 1) fun v => pp j v * v 0 := fun j => (pg_pp j).mul (pg_co 0)
  have ps := pg_sq
  have cM : ∀ v : Vec3, cu ((1 / 2 : ℝ) • stdBasis 0) ≠ 0 := fun _ => cu_pos_pt (by rw [basis_norm_smul]; norm_num [abs_of_pos])
  -- the four positive numbers
  have p5 : 0 < avg fun v => pp 5 v * v 0 * v 0 := by
    have e1 : avg (fun v => pp 5 v * v 1 * v 1) = -avg fun v => pp 5 v * v 0 * v 0 := by
      have h1 := avg_iso sw01 (fun v => pp 5 v * v 0 * v 0)
      rw [← h1, ← neg_one_mul, ← avg_smul]
      refine avg_congr fun v => ?_
      change cu v * (v 0 ^ 2 - v 1 ^ 2) * v 1 * v 1 = -1 * (cu (sw01 v) * (sw01 v 0 ^ 2 - sw01 v 1 ^ 2) * sw01 v 0 * sw01 v 0)
      rw [cu_iso, (sw01_apply v).1, (sw01_apply v).2.1]; ring
    have q1 : Pg 5 fun v => pp 5 v * v 0 * v 0 := (pv 5).mul (pg_co 0)
    have q2 : Pg 5 fun v => pp 5 v * v 1 * v 1 := ((pg_pp 5).mul (pg_co 1)).mul (pg_co 1)
    have e2 : avg (fun v => pp 5 v * v 0 * v 0 - pp 5 v * v 1 * v 1) = 2 * avg fun v => pp 5 v * v 0 * v 0 := by
      have : avg (fun v => pp 5 v * v 0 * v 0 - pp 5 v * v 1 * v 1) = avg (fun v => pp 5 v * v 0 * v 0) - avg fun v => pp 5 v * v 1 * v 1 := by
        unfold avg
        rw [← integral_sub (avg_int q1) (avg_int q2)]
        exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [this, e1]; ring
    have e3 : ∀ v, pp 5 v * v 0 * v 0 - pp 5 v * v 1 * v 1 = cu v * (v 0 ^ 2 - v 1 ^ 2) ^ 2 := fun v => by
      rw [(pp_vals v).2.2.2.2.2.1]; ring
    have h : 0 < avg fun v => pp 5 v * v 0 * v 0 - pp 5 v * v 1 * v 1 := by
      refine avg_pos (q1.sub q2) ?_ (fun v => ?_) ((1 / 2 : ℝ) • stdBasis 0) ?_
      · have := pp_cont 5; fun_prop
      · rw [e3]; exact mul_nonneg (cu_nonneg v) (sq_nonneg _)
      · rw [e3]
        obtain ⟨h0, h1, -⟩ := basis_val (1 / 2)
        rw [h0, h1]
        exact mul_ne_zero (cM 0) (by norm_num)
    rw [e2] at h
    linarith
  have pt : ∀ i : Fin 3, i ≠ 0 → cu ((1 / 4 : ℝ) • stdBasis 0 + (1 / 4 : ℝ) • stdBasis i) ≠ 0 ∧
      ((1 / 4 : ℝ) • stdBasis 0 + (1 / 4 : ℝ) • stdBasis i : Vec3) 0 = 1 / 4 ∧
      ((1 / 4 : ℝ) • stdBasis 0 + (1 / 4 : ℝ) • stdBasis i : Vec3) i = 1 / 4 := by
    intro i hi
    refine ⟨cu_pos_pt ((norm_add_le _ _).trans_lt ?_), ?_, ?_⟩
    · rw [basis_norm_smul, basis_norm_smul]; norm_num [abs_of_pos]
    · simp [stdBasis, hi.symm]
    · simp [stdBasis, hi]
  have p6 : 0 < avg fun v => pp 6 v * v 0 * v 1 := by
    have e3 : ∀ v, pp 6 v * v 0 * v 1 = cu v * (v 0 * v 1) ^ 2 := fun v => by rw [(pp_vals v).2.2.2.2.2.2.1]; ring
    refine avg_pos ((pv 6).mul (pg_co 1)) (by have := pp_cont 6; fun_prop) (fun v => ?_) ((1 / 4 : ℝ) • stdBasis 0 + (1 / 4 : ℝ) • stdBasis 1) ?_
    · rw [e3]; exact mul_nonneg (cu_nonneg v) (sq_nonneg _)
    · obtain ⟨h1, h2, h3⟩ := pt 1 (by decide)
      rw [e3, h2, h3]
      exact mul_ne_zero h1 (by norm_num)
  have p7 : 0 < avg fun v => pp 7 v * v 0 * v 2 := by
    have e3 : ∀ v, pp 7 v * v 0 * v 2 = cu v * (v 0 * v 2) ^ 2 := fun v => by rw [(pp_vals v).2.2.2.2.2.2.2.1]; ring
    refine avg_pos ((pv 7).mul (pg_co 2)) (by have := pp_cont 7; fun_prop) (fun v => ?_) ((1 / 4 : ℝ) • stdBasis 0 + (1 / 4 : ℝ) • stdBasis 2) ?_
    · rw [e3]; exact mul_nonneg (cu_nonneg v) (sq_nonneg _)
    · obtain ⟨h1, h2, h3⟩ := pt 2 (by decide)
      rw [e3, h2, h3]
      exact mul_ne_zero h1 (by norm_num)
  have p8 : 0 < avg fun v => pp 8 v * v 0 * ‖v‖ ^ 2 := by
    have q0 : Pg 4 fun v => cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap) :=
      ((pg_cu.mul (pg_co 0)).mul (pg_co 0)).mul (ps.sub ((Pg.const kap).up (by norm_num)))
    have q1 : Pg 6 fun v => pp 8 v * v 0 * ‖v‖ ^ 2 := (pv 8).mul ps
    have e1 : avg (fun v => pp 8 v * v 0 * ‖v‖ ^ 2) = avg fun v => pp 8 v * v 0 * ‖v‖ ^ 2 - kap * (cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap)) := by
      have : avg (fun v => pp 8 v * v 0 * ‖v‖ ^ 2 - kap * (cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap))) =
          avg (fun v => pp 8 v * v 0 * ‖v‖ ^ 2) - avg fun v => kap * (cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap)) := by
        unfold avg
        rw [← integral_sub (avg_int q1) (avg_int (q0.smul kap))]
        exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [this, avg_smul, kap_zero]; ring
    have e3 : ∀ v, pp 8 v * v 0 * ‖v‖ ^ 2 - kap * (cu v * v 0 * v 0 * (‖v‖ ^ 2 - kap)) = cu v * (v 0 * (‖v‖ ^ 2 - kap)) ^ 2 := fun v => by
      rw [(pp_vals v).2.2.2.2.2.2.2.2]; ring
    rw [e1]
    have hpt : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c ^ 2 - kap ≠ 0 := by
      by_cases h : (1 / 2 : ℝ) ^ 2 - kap = 0
      · exact ⟨1 / 4, by norm_num, by norm_num, fun h' => by nlinarith⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, h⟩
    obtain ⟨c, hc0, hc1, hc2⟩ := hpt
    refine avg_pos (q1.sub ((q0.smul kap).up (by norm_num))) (by have := pp_cont 8; fun_prop) (fun v => ?_) (c • stdBasis 0) ?_
    · rw [e3]; exact mul_nonneg (cu_nonneg v) (sq_nonneg _)
    · rw [e3, (basis_val c).1, basis_norm_smul, abs_of_pos hc0]
      refine mul_ne_zero (cu_pos_pt ?_) (pow_ne_zero 2 (mul_ne_zero hc0.ne' hc2))
      rw [basis_norm_smul, abs_of_pos hc0]; exact hc1
  refine ⟨_, p5, _, p6, _, p7, _, p8, fun a b d => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [avg_pol (pv 1)]
    have z0 : avg (fun v => pp 1 v * v 0) = 1 := (avg_congr fun v => by rw [(pp_vals v).2.1]).trans (by simpa using avg_coord2 0 0)
    have z1 : avg (fun v => pp 1 v * v 0 * v 0) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [(pp_vals _).2.1, (pp_vals _).2.1, r0]; simp
    have z2 : avg (fun v => pp 1 v * v 0 * v 1) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [(pp_vals _).2.1, (pp_vals _).2.1, r0, r1]; simp
    have z3 : avg (fun v => pp 1 v * v 0 * v 2) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [(pp_vals _).2.1, (pp_vals _).2.1, r0, r2]; simp
    have z4 : avg (fun v => pp 1 v * v 0 * ‖v‖ ^ 2) = 5 := (avg_congr fun v => by rw [(pp_vals v).2.1]).trans (by simpa using avg_coord2_sq 0 0)
    rw [z0, z1, z2, z3, z4]; ring
  · rw [avg_pol (pv 2)]
    have e : ∀ v, pp 2 v = v 1 := fun v => (pp_vals v).2.2.1
    have z0 : avg (fun v => pp 2 v * v 0) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1]; simp
    have z1 : avg (fun v => pp 2 v * v 0 * v 0) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [e, e, r0, r1]; simp
    have z2 : avg (fun v => pp 2 v * v 0 * v 1) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1]; simp
    have z3 : avg (fun v => pp 2 v * v 0 * v 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r2]; simp
    have z4 : avg (fun v => pp 2 v * v 0 * ‖v‖ ^ 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r3]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [avg_pol (pv 3)]
    have e : ∀ v, pp 3 v = v 2 := fun v => (pp_vals v).2.2.2.1
    have z0 : avg (fun v => pp 3 v * v 0) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r2]; simp
    have z1 : avg (fun v => pp 3 v * v 0 * v 0) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [e, e, r0, r2]; simp
    have z2 : avg (fun v => pp 3 v * v 0 * v 1) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r2]; simp
    have z3 : avg (fun v => pp 3 v * v 0 * v 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r2]; simp
    have z4 : avg (fun v => pp 3 v * v 0 * ‖v‖ ^ 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r2, r3]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [avg_pol (pv 4)]
    have e : ∀ v, pp 4 v = ‖v‖ ^ 2 - 3 := fun v => (pp_vals v).2.2.2.2.1
    have z0 : avg (fun v => pp 4 v * v 0) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r3]; simp
    have z1 : avg (fun v => pp 4 v * v 0 * v 0) = 2 := by
      have j1 := avg_coord2_sq 0 0
      have j2 := avg_coord2 0 0
      simp only [ite_true] at j1 j2
      have q1 : Pg 4 fun v : Vec3 => v 0 * v 0 * ‖v‖ ^ 2 := ((pg_co 0).mul (pg_co 0)).mul ps
      have q2 : Pg 2 fun v : Vec3 => v 0 * v 0 := (pg_co 0).mul (pg_co 0)
      have : avg (fun v => pp 4 v * v 0 * v 0) = avg (fun v => v 0 * v 0 * ‖v‖ ^ 2) - 3 * avg fun v => v 0 * v 0 := by
        unfold avg
        rw [← integral_const_mul, ← integral_sub (avg_int q1) ((avg_int q2).const_mul 3)]
        exact integral_congr_ae (Eventually.of_forall fun v => by simp only [e]; ring)
      rw [this, j1, j2]; norm_num
    have z2 : avg (fun v => pp 4 v * v 0 * v 1) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r3]; simp
    have z3 : avg (fun v => pp 4 v * v 0 * v 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r2, r3]; simp
    have z4 : avg (fun v => pp 4 v * v 0 * ‖v‖ ^ 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r3]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [avg_pol (pv 5)]
    have e : ∀ v, pp 5 v = cu v * (v 0 ^ 2 - v 1 ^ 2) := fun v => (pp_vals v).2.2.2.2.2.1
    have z0 : avg (fun v => pp 5 v * v 0) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r4]; simp
    have z2 : avg (fun v => pp 5 v * v 0 * v 1) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r4]; simp
    have z3 : avg (fun v => pp 5 v * v 0 * v 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r2, r4]; simp
    have z4 : avg (fun v => pp 5 v * v 0 * ‖v‖ ^ 2) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r1, r3, r4]; simp
    rw [z0, z2, z3, z4]; ring
  · rw [avg_pol (pv 6)]
    have e : ∀ v, pp 6 v = cu v * (v 0 * v 1) := fun v => (pp_vals v).2.2.2.2.2.2.1
    have z0 : avg (fun v => pp 6 v * v 0) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [e, e, r0, r1, r4]; simp
    have z1 : avg (fun v => pp 6 v * v 0 * v 0) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [e, e, r0, r1, r4]; simp
    have z3 : avg (fun v => pp 6 v * v 0 * v 2) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [e, e, r0, r1, r2, r4]; simp
    have z4 : avg (fun v => pp 6 v * v 0 * ‖v‖ ^ 2) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [e, e, r0, r1, r3, r4]; simp
    rw [z0, z1, z3, z4]; ring
  · rw [avg_pol (pv 7)]
    have e : ∀ v, pp 7 v = cu v * (v 0 * v 2) := fun v => (pp_vals v).2.2.2.2.2.2.2.1
    have z0 : avg (fun v => pp 7 v * v 0) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [e, e, r0, r2, r4]; simp
    have z1 : avg (fun v => pp 7 v * v 0 * v 0) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [e, e, r0, r2, r4]; simp
    have z2 : avg (fun v => pp 7 v * v 0 * v 1) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [e, e, r0, r1, r2, r4]; simp
    have z4 : avg (fun v => pp 7 v * v 0 * ‖v‖ ^ 2) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [e, e, r0, r2, r3, r4]; simp
    rw [z0, z1, z2, z4]; ring
  · rw [avg_pol (pv 8)]
    have e : ∀ v, pp 8 v = cu v * (v 0 * (‖v‖ ^ 2 - kap)) := fun v => (pp_vals v).2.2.2.2.2.2.2.2
    have z0 : avg (fun v => pp 8 v * v 0) = 0 := by
      rw [← kap_zero]
      exact avg_congr fun v => by rw [e]; ring
    have z1 : avg (fun v => pp 8 v * v 0 * v 0) = 0 := avg_anti (refl 0) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 0 v
      rw [e, e, r0, r3, r4]; simp
    have z2 : avg (fun v => pp 8 v * v 0 * v 1) = 0 := avg_anti (refl 1) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 1 v
      rw [e, e, r0, r1, r3, r4]; simp
    have z3 : avg (fun v => pp 8 v * v 0 * v 2) = 0 := avg_anti (refl 2) fun v => by
      obtain ⟨r0, r1, r2, r3, r4⟩ := refl3 2 v
      rw [e, e, r0, r2, r3, r4]; simp
    rw [z0, z1, z2, z3]; ring

end DiffusionWaves.FB.EN
