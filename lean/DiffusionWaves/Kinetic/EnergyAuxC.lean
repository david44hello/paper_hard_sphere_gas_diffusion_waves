-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxB

public import DiffusionWaves.Kinetic.EnergyAuxQ

import Mathlib.Tactic

@[expose] public section

/-!
# The compensating form: its sign, and the operator that belongs to it
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The nine moments. -/
noncomputable def ml (h : Vec3 → ℝ) (j : Fin 9) : ℝ := ∫ v, sM v * (pp j v * h v)

/-- Measurable functions for which all moments with the weight `M^{1/2}` exist. -/
def Ax (f : Vec3 → ℝ) : Prop := Measurable f ∧ ∀ (k : ℕ) (P : Vec3 → ℝ), Pg k P → Integrable fun v => sM v * (P v * f v)

lemma pg_ax {k : ℕ} {f : Vec3 → ℝ} (h : Pg k f) : Ax f := ⟨h.1, fun _ _ hP => (hP.mul h).int⟩

lemma ax_nn {f : Vec3 → ℝ} (hm : Measurable f) (h : nn 0 f < ⊤) : Ax f := by
  refine ⟨hm, fun k P hP => ?_⟩
  have i1 := nn_int (measurable_sM.mul hP.1) (hP.nn 0)
  have i2 := nn_int hm h
  refine (i1.add i2).mono' (measurable_sM.mul (hP.1.mul hm)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, Pi.mul_apply, pow_zero, one_mul]
  rw [Real.norm_eq_abs, ← mul_assoc, abs_le]
  constructor <;> nlinarith [sq_nonneg (sM v * P v + f v), sq_nonneg (sM v * P v - f v), sq_nonneg (sM v * P v), sq_nonneg (f v)]

lemma ax_add {f g : Vec3 → ℝ} (hf : Ax f) (hg : Ax g) : Ax fun v => f v + g v :=
  ⟨hf.1.add hg.1, fun k P hP => ((hf.2 k P hP).add (hg.2 k P hP)).congr (Eventually.of_forall fun v => by simp only [Pi.add_apply]; ring)⟩

lemma ml_add {f g : Vec3 → ℝ} (hf : Ax f) (hg : Ax g) (j : Fin 9) : ml (fun v => f v + g v) j = ml f j + ml g j := by
  unfold ml
  rw [← integral_add (hf.2 _ _ (pg_pp j)) (hg.2 _ _ (pg_pp j))]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma ml_sub {f g : Vec3 → ℝ} (hf : Ax f) (hg : Ax g) (j : Fin 9) : ml (fun v => f v - g v) j = ml f j - ml g j := by
  unfold ml
  rw [← integral_sub (hf.2 _ _ (pg_pp j)) (hg.2 _ _ (pg_pp j))]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

/-- The pairing with a weight of polynomial growth. -/
lemma pair_sq {k : ℕ} {P : Vec3 → ℝ} (H : Pg k P) {f : Vec3 → ℝ} (hf : Measurable f) (h : nn 0 f < ⊤) :
    (∫ v, sM v * (P v * f v)) ^ 2 ≤ (nn 0 fun v => sM v * P v).toReal * (nn 0 f).toReal := by
  have h1 := csL (φ := fun v => sM v * P v) (measurable_sM.mul H.1) hf
  simp only [mul_assoc] at h1
  have ht := ENNReal.mul_lt_top (H.nn 0) h
  rw [← ENNReal.toReal_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp h1

lemma pair_ni {k : ℕ} {P : Vec3 → ℝ} (H : Pg k P) {f : Vec3 → ℝ} (hf : Measurable f) (h : ni f < ⊤) :
    (∫ v, sM v * (P v * f v)) ^ 2 ≤ (nn 1 fun v => sM v * P v).toReal * (ni f).toReal := by
  have h1 := csW (φ := fun v => sM v * P v) (measurable_sM.mul H.1) hf
  simp only [mul_assoc] at h1
  have ht := ENNReal.mul_lt_top (H.nn 1) h
  rw [← ENNReal.toReal_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp h1

/-- One constant for all nine weights. -/
lemma ml_bd : ∃ C > (0 : ℝ), ∀ (f : Vec3 → ℝ), Measurable f → (nn 0 f < ⊤ → ∀ j, ml f j ^ 2 ≤ C * (nn 0 f).toReal ∧
    (∫ v, sM v * (pp j v * v 0 * f v)) ^ 2 ≤ C * (nn 0 f).toReal) ∧ (ni f < ⊤ → ∀ j, ml f j ^ 2 ≤ C * (ni f).toReal) := by
  set S := ∑ j : Fin 9, ((nn 0 fun v => sM v * pp j v).toReal + (nn 0 fun v => sM v * (pp j v * v 0)).toReal +
    (nn 1 fun v => sM v * pp j v).toReal) with hS
  have p : ∀ x : ℝ≥0∞, 0 ≤ x.toReal := fun x => ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by have := p; positivity
  have hle : ∀ j : Fin 9, (nn 0 fun v => sM v * pp j v).toReal ≤ S + 1 ∧ (nn 0 fun v => sM v * (pp j v * v 0)).toReal ≤ S + 1 ∧
      (nn 1 fun v => sM v * pp j v).toReal ≤ S + 1 := fun j => by
    have h1 := Finset.single_le_sum (f := fun j : Fin 9 => (nn 0 fun v => sM v * pp j v).toReal + (nn 0 fun v => sM v * (pp j v * v 0)).toReal +
      (nn 1 fun v => sM v * pp j v).toReal) (fun j _ => by have := p; positivity) (Finset.mem_univ j)
    have a1 := p (nn 0 fun v => sM v * pp j v)
    have a2 := p (nn 0 fun v => sM v * (pp j v * v 0))
    have a3 := p (nn 1 fun v => sM v * pp j v)
    simp only at h1
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨S + 1, by positivity, fun f hf => ⟨fun h j => ⟨?_, ?_⟩, fun h j => ?_⟩⟩
  · exact (pair_sq (pg_pp j) hf h).trans (mul_le_mul_of_nonneg_right (hle j).1 (p _))
  · exact (pair_sq ((pg_pp j).mul (pg_co 0)) hf h).trans (mul_le_mul_of_nonneg_right (hle j).2.1 (p _))
  · exact (pair_ni (pg_pp j) hf h).trans (mul_le_mul_of_nonneg_right (hle j).2.2 (p _))

/-- The skew form. -/
noncomputable def BB (ε : ℝ) (q w : Fin 9 → ℝ) : ℝ :=
  ε * (q 1 * w 0 - q 0 * w 1) + (q 5 * w 1 - q 1 * w 5) + (q 6 * w 2 - q 2 * w 6) + (q 7 * w 3 - q 3 * w 7) + (q 8 * w 4 - q 4 * w 8)

lemma BB_skew (ε : ℝ) (q w : Fin 9 → ℝ) : BB ε q w = -BB ε w q := by unfold BB; ring

/-- The sum of the squares of the first five moments. -/
noncomputable def m5' (w : Fin 9 → ℝ) : ℝ := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2

lemma m5'_nonneg (w : Fin 9 → ℝ) : 0 ≤ m5' w := by unfold m5'; positivity

set_option maxHeartbeats 1600000 in
/-- **The sign of the form.** For `T = q - v₁ w`. -/
theorem macro_v : ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (k : ℕ) (w q : Vec3 → ℝ), Pg k w → Ax q → nn 0 w < ⊤ →
    BB ε (ml fun v => q v - v 0 * w v) (ml w) ≤ -(c * m5' (ml w)) + C * ((nn 0 fun v => w v - Proj w v).toReal + ∑ j, ml q j ^ 2) := by
  obtain ⟨k₅, h5, k₆, h6, k₇, h7, k₈, h8, tab⟩ := tab_flux
  obtain ⟨ε, hε, c, hc, C, hC, alg⟩ := quad_alg h5 h6 h7 h8
  obtain ⟨S, hS, hs⟩ := ml_bd
  have hC2 : 0 < (ε + 5) ^ 2 / c + (ε + 5) + C * S := by positivity
  refine ⟨ε, hε, c / 2, by positivity, 20 * ((ε + 5) ^ 2 / c + (ε + 5)) + 20 * (ε + 5) * S + C * S + 1, by positivity, fun k w q W Hq hw => ?_⟩
  set r := fun v => w v - Proj w v with hr
  have R : Pg (k + 2) r := pg_perp W
  have hrf : nn 0 r < ⊤ := nn_perp W hw
  set E := (nn 0 r).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  obtain ⟨hs0, -⟩ := hs r R.1
  have hs1 := fun j => (hs0 hrf j).1
  have hs2 := fun j => (hs0 hrf j).2
  -- the moments of the projection
  set α := mg w 0
  set δ := pd w with hδ
  set a := mg w 0 - 3 * pd w with ha
  set b : Fin 3 → ℝ := ![mg w 1, mg w 2, mg w 3] with hb
  have eP : ∀ v, Proj w v = sM v * LinInv.inv a b δ v := Proj_eq W
  have dec : ∀ {P : Vec3 → ℝ} {m : ℕ}, Pg m P → ∫ v, sM v * (P v * w v) = avg (fun v => P v * LinInv.inv a b δ v) + ∫ v, sM v * (P v * r v) := by
    intro P m hP
    have i1 := avg_int (hP.mul (pg_inv a b δ))
    have i2 := (hP.mul R).int
    unfold avg
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hr, eP, ← sM_sq]
    ring
  have hflux : ∀ j, ml (fun v => v 0 * w v) j = avg (fun v => pp j v * v 0 * LinInv.inv a b δ v) + ∫ v, sM v * (pp j v * v 0 * r v) := by
    intro j
    rw [← dec ((pg_pp j).mul (pg_co 0))]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8⟩ := tab a b δ
  have z := fun j hj => (dec (pg_pp j)).trans (by rw [tab_zero j hj a b δ, zero_add])
  have w0 : ml w 0 = α := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).1, (phi_vals v).1])
  have w1 : ml w 1 = mg w 1 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.1, (phi_vals v).2.1])
  have w2 : ml w 2 = mg w 2 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.1, (phi_vals v).2.2.1])
  have w3 : ml w 3 = mg w 3 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.2.1, (phi_vals v).2.2.2.1])
  have w4 : ml w 4 = 6 * δ := by
    have i1 := ((pg_phi 4).mul W).int
    have i2 := (((pg_phi 0).mul W).int).const_mul 3
    have : ml w 4 = mg w 4 - 3 * mg w 0 := by
      unfold mg ml
      rw [← integral_const_mul, ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.2.2.1, (phi_vals v).2.2.2.2.1, (phi_vals v).1]; ring)
    rw [this, hδ]; unfold pd; ring
  have f0 : ml (fun v => v 0 * w v) 0 = mg w 1 :=
    integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).1, (phi_vals v).2.1]; ring)
  have b0 : b 0 = mg w 1 := rfl
  have b1 : b 1 = mg w 2 := rfl
  have b2 : b 2 = mg w 3 := rfl
  have sq0 := fun j => hs2 j
  have key := alg α (mg w 1) (mg w 2) (mg w 3) δ (∫ v, sM v * (pp 1 v * v 0 * r v)) (∫ v, sM v * (pp 2 v * v 0 * r v))
    (∫ v, sM v * (pp 3 v * v 0 * r v)) (∫ v, sM v * (pp 4 v * v 0 * r v)) (∫ v, sM v * (pp 5 v * v 0 * r v)) (∫ v, sM v * (pp 6 v * v 0 * r v))
    (∫ v, sM v * (pp 7 v * v 0 * r v)) (∫ v, sM v * (pp 8 v * v 0 * r v)) (ml r 5) (ml r 6) (ml r 7) (ml r 8) (S * E)
    (hs2 1) (hs2 2) (hs2 3) (hs2 4) (hs2 5) (hs2 6) (hs2 7) (hs2 8) (hs1 5) (hs1 6) (hs1 7) (hs1 8)
  have w5 : ml w 5 = ml r 5 := z 5 (by decide)
  have w6 : ml w 6 = ml r 6 := z 6 (by decide)
  have w7 : ml w 7 = ml r 7 := z 7 (by decide)
  have w8 : ml w 8 = ml r 8 := z 8 (by decide)
  have hBB : c * m5' (ml w) - C * (S * E) ≤ BB ε (ml fun v => v 0 * w v) (ml w) := by
    refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
    · unfold m5'; rw [w0, w1, w2, w3, w4]
    · unfold BB
      rw [hflux 1, hflux 2, hflux 3, hflux 4, hflux 5, hflux 6, hflux 7, hflux 8, f0, T1, T2, T3, T4, T5, T6, T7, T8, w0, w1, w2, w3, w4, w5, w6,
        w7, w8, b0, b1, b2, ha, ← hδ]
      ring
  -- the other term
  have lin : BB ε (ml fun v => q v - v 0 * w v) (ml w) = BB ε (ml q) (ml w) - BB ε (ml fun v => v 0 * w v) (ml w) := by
    have h := fun j => ml_sub Hq (pg_ax ((pg_co 0).mul W)) j
    unfold BB
    rw [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8]
    ring
  set Q := ∑ j, ml q j ^ 2 with hQ
  have qj : ∀ j, ml q j ^ 2 ≤ Q := fun j => Finset.single_le_sum (f := fun j => ml q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hQ0 : 0 ≤ Q := (sq_nonneg _).trans (qj 0)
  have upper : BB ε (ml q) (ml w) ≤ c / 2 * m5' (ml w) + (20 * ((ε + 5) ^ 2 / c + (ε + 5))) * Q + 20 * (ε + 5) * (S * E) := by
    have m0 := m5'_nonneg (ml w)
    have g5 := hs1 5
    have g6 := hs1 6
    have g7 := hs1 7
    have g8 := hs1 8
    rw [← w5] at g5
    rw [← w6] at g6
    rw [← w7] at g7
    rw [← w8] at g8
    set t := c / (4 * (ε + 5)) with ht
    have ht0 : 0 < t := by positivity
    have y1 : ∀ i j, |ml w i * ml q j| ≤ t * ml w i ^ 2 + Q / (4 * t) := fun i j => young ht0 (qj j)
    have y2 : ∀ i j, ml w i ^ 2 ≤ S * E → |ml q j * ml w i| ≤ 1 * ml q j ^ 2 + S * E / (4 * 1) := fun i j h => young one_pos h
    have a1 := (abs_le.mp (y1 0 1)).2
    have a2 := (abs_le.mp (y1 1 0)).1
    have a3 := (abs_le.mp (y1 1 5)).2
    have a4 := (abs_le.mp (y2 5 1 g5)).1
    have a5 := (abs_le.mp (y1 2 6)).2
    have a6 := (abs_le.mp (y2 6 2 g6)).1
    have a7 := (abs_le.mp (y1 3 7)).2
    have a8 := (abs_le.mp (y2 7 3 g7)).1
    have a9 := (abs_le.mp (y1 4 8)).2
    have a10 := (abs_le.mp (y2 8 4 g8)).1
    have n1 := qj 1
    have n2 := qj 2
    have n3 := qj 3
    have n4 := qj 4
    have p0 := sq_nonneg (ml w 0)
    have p1 := sq_nonneg (ml w 1)
    have p2 := sq_nonneg (ml w 2)
    have p3 := sq_nonneg (ml w 3)
    have p4 := sq_nonneg (ml w 4)
    have SE : 0 ≤ S * E := by positivity
    have eq4 : Q / (4 * t) = (ε + 5) / c * Q := by rw [ht]; field_simp
    rw [eq4] at a1 a2 a3 a5 a7 a9
    set X := (ε + 5) / c * Q
    have hX : 0 ≤ X := by positivity
    have e1 : ε * (ml q 1 * ml w 0 - ml q 0 * ml w 1) ≤ ε * (t * ml w 0 ^ 2 + t * ml w 1 ^ 2 + 2 * X) := by
      gcongr; linarith
    have hm : ml w 0 ^ 2 ≤ m5' (ml w) ∧ ml w 1 ^ 2 ≤ m5' (ml w) := by unfold m5'; constructor <;> linarith
    have e2 : ε * (t * ml w 0 ^ 2 + t * ml w 1 ^ 2 + 2 * X) ≤ ε * (2 * t * m5' (ml w) + 2 * X) := by
      gcongr
      have := mul_le_mul_of_nonneg_left hm.1 ht0.le
      have := mul_le_mul_of_nonneg_left hm.2 ht0.le
      linarith
    have e3 : t * (ml w 1 ^ 2 + ml w 2 ^ 2 + ml w 3 ^ 2 + ml w 4 ^ 2) ≤ t * m5' (ml w) := by
      gcongr; unfold m5'; linarith
    have e4 : (2 * ε + 1) * t * m5' (ml w) ≤ c / 2 * m5' (ml w) := by
      refine mul_le_mul_of_nonneg_right ?_ m0
      rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [mul_pos hc hε]
    have e5 : (2 * ε + 4) * X ≤ 20 * ((ε + 5) ^ 2 / c) * Q := by
      have : 20 * ((ε + 5) ^ 2 / c) * Q = 20 * (ε + 5) * X := by simp only [X]; ring
      rw [this]
      gcongr; linarith
    unfold BB
    have f1 : 4 * Q ≤ 20 * (ε + 5) * Q := by gcongr; linarith
    have f2 : S * E ≤ 20 * (ε + 5) * (S * E) := by
      refine le_mul_of_one_le_left SE ?_; linarith
    have g1 : ε * (2 * t * m5' (ml w) + 2 * X) = 2 * ε * t * m5' (ml w) + 2 * ε * X := by ring
    have g2 : (2 * ε + 1) * t * m5' (ml w) = 2 * ε * t * m5' (ml w) + t * m5' (ml w) := by ring
    have g3 : t * (ml w 1 ^ 2 + ml w 2 ^ 2 + ml w 3 ^ 2 + ml w 4 ^ 2) = t * ml w 1 ^ 2 + t * ml w 2 ^ 2 + t * ml w 3 ^ 2 + t * ml w 4 ^ 2 := by ring
    have g4 : (20 * ((ε + 5) ^ 2 / c + (ε + 5))) * Q = 20 * ((ε + 5) ^ 2 / c) * Q + 20 * (ε + 5) * Q := by ring
    have g5' : (2 * ε + 4) * X = 2 * ε * X + 4 * X := by ring
    rw [g1] at e2
    rw [g2] at e4
    rw [g3] at e3
    rw [g5'] at e5
    rw [g4]
    have b1 := e1.trans e2
    have b2 : ml q 5 * ml w 1 - ml q 1 * ml w 5 ≤ t * ml w 1 ^ 2 + X + (Q + S * E / 4) := by linarith
    have b3 : ml q 6 * ml w 2 - ml q 2 * ml w 6 ≤ t * ml w 2 ^ 2 + X + (Q + S * E / 4) := by linarith
    have b4 : ml q 7 * ml w 3 - ml q 3 * ml w 7 ≤ t * ml w 3 ^ 2 + X + (Q + S * E / 4) := by linarith
    have b5 : ml q 8 * ml w 4 - ml q 4 * ml w 8 ≤ t * ml w 4 ^ 2 + X + (Q + S * E / 4) := by linarith
    linarith only [b1, b2, b3, b4, b5, e3, e4, e5, f1, f2]
  have hQ' : 0 ≤ (20 * (ε + 5) * S + C * S + 1) * Q := by positivity
  have hE' : 0 ≤ (20 * ((ε + 5) ^ 2 / c + (ε + 5)) + 1) * E := by positivity
  rw [lin]
  have g1 : (20 * ((ε + 5) ^ 2 / c + (ε + 5)) + 20 * (ε + 5) * S + C * S + 1) * (E + Q) = 20 * ((ε + 5) ^ 2 / c + (ε + 5)) * Q +
      20 * (ε + 5) * (S * E) + C * (S * E) + (20 * (ε + 5) * S + C * S + 1) * Q + (20 * ((ε + 5) ^ 2 / c + (ε + 5)) + 1) * E := by ring
  rw [g1]
  linarith only [upper, hBB, hQ', hE']

/-! ### The operator of the form -/

/-- `∫ (Sop ε q) w dv = BB ε q w`. -/
noncomputable def Sop (ε : ℝ) (m : Fin 9 → ℝ) (v : Vec3) : ℝ :=
  sM v * (ε * (m 1 * pp 0 v - m 0 * pp 1 v) + (m 5 * pp 1 v - m 1 * pp 5 v) + (m 6 * pp 2 v - m 2 * pp 6 v) + (m 7 * pp 3 v - m 3 * pp 7 v) +
    (m 8 * pp 4 v - m 4 * pp 8 v))

lemma Sop_int (ε : ℝ) (m : Fin 9 → ℝ) {w : Vec3 → ℝ} (W : Ax w) : ∫ v, Sop ε m v * w v = BB ε m (ml w) := by
  have i := fun j => W.2 _ _ (pg_pp j)
  have e : (fun v => Sop ε m v * w v) = fun v => (ε * m 1) * (sM v * (pp 0 v * w v)) + ((m 5 - ε * m 0) * (sM v * (pp 1 v * w v)) +
      (m 6 * (sM v * (pp 2 v * w v)) + (m 7 * (sM v * (pp 3 v * w v)) + (m 8 * (sM v * (pp 4 v * w v)) + ((-m 1) * (sM v * (pp 5 v * w v)) +
      ((-m 2) * (sM v * (pp 6 v * w v)) + ((-m 3) * (sM v * (pp 7 v * w v)) + (-m 4) * (sM v * (pp 8 v * w v))))))))) := by
    funext v; unfold Sop; ring
  have j8 := (i 8).const_mul (-m 4)
  have j7 := ((i 7).const_mul (-m 3)).add j8
  have j6 := ((i 6).const_mul (-m 2)).add j7
  have j5 := ((i 5).const_mul (-m 1)).add j6
  have j4 := ((i 4).const_mul (m 8)).add j5
  have j3 := ((i 3).const_mul (m 7)).add j4
  have j2 := ((i 2).const_mul (m 6)).add j3
  have j1 := ((i 1).const_mul (m 5 - ε * m 0)).add j2
  rw [e]
  erw [integral_add ((i 0).const_mul (ε * m 1)) j1, integral_add ((i 1).const_mul (m 5 - ε * m 0)) j2, integral_add ((i 2).const_mul (m 6)) j3,
    integral_add ((i 3).const_mul (m 7)) j4, integral_add ((i 4).const_mul (m 8)) j5, integral_add ((i 5).const_mul (-m 1)) j6,
    integral_add ((i 6).const_mul (-m 2)) j7, integral_add ((i 7).const_mul (-m 3)) j8]
  simp only [integral_const_mul]
  unfold BB ml
  ring

/-- The operator is bounded, with a fixed function of `v`. -/
lemma Sop_le (ε : ℝ) : ∃ C > (0 : ℝ), ∀ (m : Fin 9 → ℝ) (v : Vec3), |Sop ε m v| ≤ C * (∑ j, |m j|) * (sM v * ang v ^ 3) := by
  have hb : ∀ j : Fin 9, ∃ K, 0 ≤ K ∧ ∀ v, |pp j v| ≤ K * ang v ^ 3 := fun j => pg_bd (pg_pp j)
  choose K hK hKb using hb
  set S := ∑ j, K j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hK j
  have hKS : ∀ j, K j ≤ S := fun j => Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ j)
  refine ⟨(2 * |ε| + 8) * (S + 1), by positivity, fun m v => ?_⟩
  have hs := sM_pos v
  have h3 := pow_pos (ang_pos v) 3
  set M := ∑ j, |m j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hmM : ∀ j, |m j| ≤ M := fun j => Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have p : ∀ i j, |m i * pp j v| ≤ M * ((S + 1) * ang v ^ 3) := fun i j =>
    abs_mul_le' (hmM i) ((hKb j v).trans (mul_le_mul_of_nonneg_right ((hKS j).trans (by linarith)) h3.le))
  set B := M * ((S + 1) * ang v ^ 3) with hB
  have hB0 : 0 ≤ B := by positivity
  have a := fun i j => abs_le.mp (p i j)
  have e1 : |ε * (m 1 * pp 0 v - m 0 * pp 1 v)| ≤ |ε| * (2 * B) := by
    rw [abs_mul]
    gcongr
    rw [abs_le]
    constructor <;> linarith [(a 1 0).1, (a 1 0).2, (a 0 1).1, (a 0 1).2]
  have e1 := abs_le.mp e1
  unfold Sop
  rw [abs_mul, abs_of_pos hs]
  have e2 : |ε * (m 1 * pp 0 v - m 0 * pp 1 v) + (m 5 * pp 1 v - m 1 * pp 5 v) + (m 6 * pp 2 v - m 2 * pp 6 v) + (m 7 * pp 3 v - m 3 * pp 7 v) +
    (m 8 * pp 4 v - m 4 * pp 8 v)| ≤ (2 * |ε| + 8) * B := by
    rw [abs_le]
    constructor <;> linarith [(a 5 1).1, (a 5 1).2, (a 1 5).1, (a 1 5).2, (a 6 2).1, (a 6 2).2, (a 2 6).1, (a 2 6).2, (a 7 3).1, (a 7 3).2,
      (a 3 7).1, (a 3 7).2, (a 8 4).1, (a 8 4).2, (a 4 8).1, (a 4 8).2, e1.1, e1.2]
  calc _ ≤ sM v * ((2 * |ε| + 8) * B) := by gcongr
    _ = _ := by rw [hB]; ring

/-- The projection is bounded by the five moments. -/
lemma nn_Proj' (n : ℕ) : ∃ C > (0 : ℝ), ∀ (k : ℕ) (h : Vec3 → ℝ), Pg k h → (nn n (Proj h)).toReal ≤ C * m5' (ml h) := by
  have hf : nn n (fun v => sM v * ang v ^ 2) < ⊤ := Pg.nn (k := 2) ⟨measurable_ang.pow_const 2, 1, fun v => by
    rw [one_mul, abs_of_pos (pow_pos (ang_pos v) 2)]⟩ n
  refine ⟨80 * (nn n fun v => sM v * ang v ^ 2).toReal + 1, by positivity, fun k h H => ?_⟩
  set m := ml h with hm
  have hm0 := m5'_nonneg m
  have w0 : m 0 = mg h 0 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).1, (phi_vals v).1])
  have w1 : m 1 = mg h 1 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.1, (phi_vals v).2.1])
  have w2 : m 2 = mg h 2 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.1, (phi_vals v).2.2.1])
  have w3 : m 3 = mg h 3 := integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.2.1, (phi_vals v).2.2.2.1])
  have w4 : m 4 = 6 * pd h := by
    have i1 := ((pg_phi 4).mul H).int
    have i2 := (((pg_phi 0).mul H).int).const_mul 3
    have : m 4 = mg h 4 - 3 * mg h 0 := by
      simp only [hm]
      unfold mg ml
      rw [← integral_const_mul, ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.2.2.1, (phi_vals v).2.2.2.2.1, (phi_vals v).1]; ring)
    rw [this]; unfold pd; ring
  have hs : nn n (Proj h) ≤ nn n fun v => Real.sqrt (80 * m5' m) * (sM v * ang v ^ 2) := by
    refine nn_le fun v => ?_
    have h1 := one_le_ang v
    have hsv := sM_pos v
    have hav := ang_pos v
    have hp1 : ang v ≤ ang v ^ 2 := by nlinarith
    have hp : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
    set s := |m 0| + |m 1| + |m 2| + |m 3| + |m 4| with hsd
    have a0 := abs_nonneg (m 0)
    have a1 := abs_nonneg (m 1)
    have a2 := abs_nonneg (m 2)
    have a3 := abs_nonneg (m 3)
    have a4 := abs_nonneg (m 4)
    have hs0 : 0 ≤ s := by positivity
    have hss : (4 * s) ^ 2 ≤ 80 * m5' m := by
      unfold m5'
      rw [← sq_abs (m 0), ← sq_abs (m 1), ← sq_abs (m 2), ← sq_abs (m 3), ← sq_abs (m 4), hsd]
      nlinarith [sq_nonneg (|m 0| - |m 1|), sq_nonneg (|m 0| - |m 2|), sq_nonneg (|m 0| - |m 3|),
        sq_nonneg (|m 0| - |m 4|), sq_nonneg (|m 1| - |m 2|), sq_nonneg (|m 1| - |m 3|),
        sq_nonneg (|m 1| - |m 4|), sq_nonneg (|m 2| - |m 3|), sq_nonneg (|m 2| - |m 4|),
        sq_nonneg (|m 3| - |m 4|)]
    have h4s : 4 * s ≤ Real.sqrt (80 * m5' m) := Real.le_sqrt_of_sq_le hss
    rw [Proj_eq H, abs_mul, abs_of_pos hsv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (mul_pos hsv (pow_pos hav 2))]
    have hb : |LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v| ≤ 4 * s * ang v ^ 2 := by
      have e : LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v =
          m 0 + (m 1 * v 0 + m 2 * v 1 + m 3 * v 2) + m 4 * ((‖v‖ ^ 2 - 3) / 6) := by
        rw [w0, w1, w2, w3, w4]; simp [LinInv.inv]; ring
      rw [e]
      have c1 := abs_mul_le' (le_refl |m 1|) (co_le v 0)
      have c2 := abs_mul_le' (le_refl |m 2|) (co_le v 1)
      have c3 := abs_mul_le' (le_refl |m 3|) (co_le v 2)
      have c4 : |m 4 * ((‖v‖ ^ 2 - 3) / 6)| ≤ |m 4| * ang v ^ 2 := abs_mul_le' le_rfl (by
        have := nsq_le v
        have := sq_nonneg ‖v‖
        rw [abs_le]; constructor <;> linarith)
      have q0 := mul_le_mul_of_nonneg_left hp a0
      have q1 := mul_le_mul_of_nonneg_left hp1 a1
      have q2 := mul_le_mul_of_nonneg_left hp1 a2
      have q3 := mul_le_mul_of_nonneg_left hp1 a3
      have q4 : 0 ≤ s * ang v ^ 2 := by positivity
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)))) le_rfl).trans ?_)
      have : s * ang v ^ 2 = |m 0| * ang v ^ 2 + |m 1| * ang v ^ 2 + |m 2| * ang v ^ 2 + |m 3| * ang v ^ 2 + |m 4| * ang v ^ 2 := by
        rw [hsd]; ring
      linarith
    calc _ ≤ sM v * (4 * s * ang v ^ 2) := by gcongr
      _ = 4 * s * (sM v * ang v ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h2 := ENNReal.toReal_mono (by rw [nn_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) hs
  rw [nn_smul, Real.sq_sqrt (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  refine h2.trans ?_
  nlinarith

end DiffusionWaves.FB.EN
