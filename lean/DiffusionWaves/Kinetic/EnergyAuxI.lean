-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# The combined estimates at a fixed time
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

noncomputable def nX (u : ℝ → Vec3 → ℝ) : ℝ := (NN 0 u).toReal

noncomputable def nD (u : ℝ → Vec3 → ℝ) : ℝ := (NN 1 u).toReal

noncomputable def nR (u : ℝ → Vec3 → ℝ) : ℝ := (NN 1 (pr u)).toReal

lemma nX_nonneg (u : ℝ → Vec3 → ℝ) : 0 ≤ nX u := ENNReal.toReal_nonneg

lemma nD_nonneg (u : ℝ → Vec3 → ℝ) : 0 ≤ nD u := ENNReal.toReal_nonneg

lemma nR_nonneg (u : ℝ → Vec3 → ℝ) : 0 ≤ nR u := ENNReal.toReal_nonneg

lemma nX_le {u : ℝ → Vec3 → ℝ} (h : NN 1 u < ⊤) : nX u ≤ nD u := ENNReal.toReal_mono h.ne (NN_mono (by norm_num) u)

/-- The compensating term. -/
noncomputable def KK (ε : ℝ) (z : ℕ → ℝ → Vec3 → ℝ) (j : ℕ) : ℝ := ∫ y : Phase, SX ε (z j) y.1 y.2 * z (j + 1) y.1 y.2

/-- The derivative in the time of the compensating term. -/
noncomputable def KT (ε : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (j : ℕ) : ℝ :=
  (∫ y : Phase, SX ε (Tz z σ j) y.1 y.2 * z (j + 1) y.1 y.2) + ∫ y : Phase, SX ε (z j) y.1 y.2 * Tz z σ (j + 1) y.1 y.2

lemma SX_cs (ε : ℝ) : ∃ C > (0 : ℝ), ∀ u w : ℝ → Vec3 → ℝ, Pm u → Pm w → NN 0 u < ⊤ → NN 0 w < ⊤ →
    |∫ y : Phase, SX ε u y.1 y.2 * w y.1 y.2| ≤ C * (Real.sqrt (nX u) * Real.sqrt (nX w)) := by
  obtain ⟨D, hD, h⟩ := SX_nn ε
  refine ⟨Real.sqrt D, by positivity, fun u w mu mw fu fw => ?_⟩
  have b := h u mu fu
  have fS := b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fu)
  have h1 := cs_phase' (SX_meas ε mu) mw fS fw
  have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fu.ne) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at b2
  refine h1.trans ?_
  rw [← mul_assoc, ← Real.sqrt_mul hD.le]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt b2) (Real.sqrt_nonneg _)

lemma sqrt3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have p := Real.sqrt_nonneg a
  have q := Real.sqrt_nonneg b
  have r := Real.sqrt_nonneg c
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e1 := Real.sq_sqrt ha
  have e2 := Real.sq_sqrt hb
  have e3 := Real.sq_sqrt hc
  nlinarith [mul_nonneg p q, mul_nonneg p r, mul_nonneg q r]

lemma sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
  have e1 := Real.sq_sqrt ha
  have e2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- The first five moments of a function without the moments of the null space. -/
lemma ml_zero {k : ℕ} {f : Vec3 → ℝ} (hf : Pg k f) (h : ∀ j : Fin 9, j ≤ 4 → mg f j = 0) (i : Fin 9) (hi : i ≤ 4) : ml f i = 0 := by
  rcases five i hi with e | e | e | e | e <;> subst e
  · rw [← h 0 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).1, (phi_vals v).1])
  · rw [← h 1 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.1, (phi_vals v).2.1])
  · rw [← h 2 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.1, (phi_vals v).2.2.1])
  · rw [← h 3 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.2.1, (phi_vals v).2.2.2.1])
  · have i1 := ((pg_phi 4).mul hf).int
    have i2 := (((pg_phi 0).mul hf).int).const_mul 3
    have : ml f 4 = mg f 4 - 3 * mg f 0 := by
      unfold mg ml
      rw [← integral_const_mul, ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(pp_vals v).2.2.2.2.1, (phi_vals v).2.2.2.2.1, (phi_vals v).1]; ring)
    rw [this, h 4 (by decide), h 0 (by decide)]; ring

/-- The moments of the derivative in the time. -/
lemma F5_T : ∃ C > (0 : ℝ), ∀ (C₀ S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' →
    F5 (Tz z σ 0) ≤ C * (nX (z 1) + C₀ * S) := by
  obtain ⟨C, hC, h⟩ := ml_bd
  refine ⟨10 * C, by positivity, fun C₀ S z σ σ' Y => ?_⟩
  have Z := Y.fam
  have fs := Y.fs 0 (by norm_num) 0
  obtain ⟨i1, e1⟩ := NN_real (Z.mz 1) (Z.f0 1)
  obtain ⟨i2, e2⟩ := NN_real (Y.ms 0) fs
  have hCS : 0 ≤ C₀ * S := mul_nonneg (by linarith [Y.hC]) Y.hS
  have b : ∀ᵐ x, m5' (ml (Tz z σ 0 x)) ≤ 10 * C * ((nn 0 (z 1 x)).toReal + (nn 0 (σ 0 x)).toReal) := by
    filter_upwards [NN_ae (Z.mz 1) (Z.f0 1), NN_ae (Y.ms 0) fs] with x hx hx'
    have a1 := (h (z 1 x) ((Z.mz 1).slice x)).1 hx
    have a2 := (h (σ 0 x) ((Y.ms 0).slice x)).1 hx'
    have g0 := (Z.bz 0).pg x
    have g1 := (Z.bz 1).pg x
    have gL := pg_Lop g0
    have gv : Pg (1 + 0) fun v => v 0 * z 1 x v := (pg_co 0).mul g1
    have key : ∀ i : Fin 9, i ≤ 4 → ml (Tz z σ 0 x) i = ml (σ 0 x) i - ∫ v, sM v * (pp i v * v 0 * z 1 x v) := by
      intro i hi
      have t1 : ml (Tz z σ 0 x) i = ml (fun v => Lop (z 0 x) v + Nf z 0 x v + σ 0 x v) i - ml (fun v => v 0 * z 1 x v) i :=
        ml_sub (ax_add (ax_add (pg_ax gL) (pg_ax (Z.gN 0 x))) (ax_nn ((Y.ms 0).slice x) hx')) (pg_ax gv) i
      have t2 : ml (fun v => Lop (z 0 x) v + Nf z 0 x v + σ 0 x v) i = ml (fun v => Lop (z 0 x) v + Nf z 0 x v) i + ml (σ 0 x) i :=
        ml_add (ax_add (pg_ax gL) (pg_ax (Z.gN 0 x))) (ax_nn ((Y.ms 0).slice x) hx') i
      have t3 : ml (fun v => Lop (z 0 x) v + Nf z 0 x v) i = ml (Lop (z 0 x)) i + ml (Nf z 0 x) i := ml_add (pg_ax gL) (pg_ax (Z.gN 0 x)) i
      rw [t1, t2, t3, ml_zero gL (mg_Lop g0) i hi, ml_zero (Z.gN 0 x) (Z.oN 0 x) i hi]
      have t4 : ml (fun v => v 0 * z 1 x v) i = ∫ v, sM v * (pp i v * v 0 * z 1 x v) :=
        integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [t4]; ring
    have sq : ∀ i : Fin 9, i ≤ 4 → ml (Tz z σ 0 x) i ^ 2 ≤ 2 * C * ((nn 0 (z 1 x)).toReal + (nn 0 (σ 0 x)).toReal) := fun i hi => by
      rw [key i hi]
      have b1 := (a1 i).2
      have b2 := (a2 i).1
      nlinarith [sq_nonneg (ml (σ 0 x) i + ∫ v, sM v * (pp i v * v 0 * z 1 x v))]
    unfold m5'
    linarith [sq 0 (by decide), sq 1 (by decide), sq 2 (by decide), sq 3 (by decide), sq 4 (by decide)]
  have i3 := (i1.add i2).const_mul (10 * C)
  have f0 := Y.fT 0 (by norm_num) 0 (by norm_num)
  unfold F5
  refine (integral_mono_ae (m5_int (Y.mT 0) f0) i3 b).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2, e1, e2]
  have := ENNReal.toReal_le_of_le_ofReal hCS (Y.sq 0 (by norm_num))
  unfold nX
  gcongr

set_option maxHeartbeats 1600000 in
/-- **The combined estimates.** -/
theorem snapE (H : CitedInputs) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ ε > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ A₀ > (0 : ℝ), A₀ ≤ 1 ∧
    (∀ u w : ℝ → Vec3 → ℝ, Pm u → Pm w → NN 0 u < ⊤ → NN 0 w < ⊤ →
      ε₁ * |∫ y : Phase, SX ε u y.1 y.2 * w y.1 y.2| ≤ 1 / 2 * (Real.sqrt (nX u) * Real.sqrt (nX w))) ∧
    ∀ (S : ℝ) (z σ : ℕ → ℝ → Vec3 → ℝ) (σ' : ℝ → Vec3 → ℝ), Snap C₀ S z σ σ' → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A₀ ^ 2)) →
      (2 * (∫ y : Phase, z 1 y.1 y.2 * Tz z σ 1 y.1 y.2) + ε₁ * KT ε z σ 0 ≤
        -(c * nD (z 1)) + C * ((∫ x, ∑ i, ml (ee (z 0 x)) i ^ 2) + S)) ∧
      (∀ A > (0 : ℝ), A ≤ A₀ → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) → ∀ j, 1 ≤ j → j ≤ 2 →
        2 * (∫ y : Phase, z j y.1 y.2 * Tz z σ j y.1 y.2) + 2 * (∫ y : Phase, z (j + 1) y.1 y.2 * Tz z σ (j + 1) y.1 y.2) + ε₁ * KT ε z σ j ≤
          -(c * (nR (z j) + nD (z (j + 1)))) + C * (A ^ 2 * nD (z j) + S)) ∧
      (∀ A > (0 : ℝ), A ≤ A₀ → (∀ x, nn 1 (z 0 x) ≤ ENNReal.ofReal (A ^ 2)) →
        2 * (∫ y : Phase, Tz z σ 0 y.1 y.2 * Uz z σ σ' y.1 y.2) ≤
          -(c * nR (Tz z σ 0)) + C * (A ^ 2 * nX (z 1) + S + Real.sqrt (nX (z 1)) * Real.sqrt S)) ∧
      nD (Tz z σ 0) ≤ 2 * nR (Tz z σ 0) + C * (nX (z 1) + S) := by
  obtain ⟨c, hc, Cm, hCm, hM⟩ := snapM H
  obtain ⟨c', hc', Ct, hCt, hT⟩ := snapT H
  obtain ⟨ε, hε, ck, hck, Ck, hCk, hK⟩ := snapK
  obtain ⟨Cq, hCq, hQ⟩ := snapQ
  obtain ⟨Cs, hCs, hsp⟩ := NN_split
  obtain ⟨Cx, hCx, hSX⟩ := SX_cs ε
  obtain ⟨Cf, hCf, hF⟩ := F5_T
  set ε₁ := min (1 / (2 * Cx)) (c / (2 * (Ck * (3 + Cq)))) with hε₁
  have e0 : 0 < ε₁ := by positivity
  have e1 : ε₁ * Cx ≤ 1 / 2 := by
    calc _ ≤ 1 / (2 * Cx) * Cx := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  have e2 : ε₁ * (Ck * (3 + Cq)) ≤ c / 2 := by
    calc _ ≤ c / (2 * (Ck * (3 + Cq))) * (Ck * (3 + Cq)) := by gcongr; exact min_le_right _ _
      _ = c / 2 := by field_simp
  set c₂ := min (c / 4) (ε₁ * ck / Cs) with hc₂
  have c0 : 0 < c₂ := by positivity
  have c1 : c₂ ≤ c / 4 := min_le_left _ _
  have c3 : c₂ * Cs ≤ ε₁ * ck := by
    calc _ ≤ ε₁ * ck / Cs * Cs := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set A₀ := min 1 (min (c₂ / (4 * Cm)) (c' / (16 * Ct))) with hA₀
  have a0 : 0 < A₀ := by positivity
  have a1 : A₀ ≤ 1 := min_le_left _ _
  have a2 : A₀ ^ 2 ≤ A₀ := by nlinarith
  have a3 : Cm * A₀ ^ 2 ≤ c₂ / 4 := by
    calc _ ≤ Cm * (c₂ / (4 * Cm)) := by gcongr; exact a2.trans ((min_le_right _ _).trans (min_le_left _ _))
      _ = _ := by field_simp
  have a4 : Ct * A₀ ^ 2 ≤ c' / 16 := by
    calc _ ≤ Ct * (c' / (16 * Ct)) := by gcongr; exact a2.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = _ := by field_simp
  set M := Cs * Cf with hM'
  have M0 : 0 < M := by positivity
  have w1 : 0 ≤ 16 * C₀ / c₂ := by positivity
  have w2 : 0 ≤ c * C₀ := by positivity
  have w3 : 0 ≤ Ct * M := by positivity
  have w3' : 0 ≤ Ct * M * C₀ := by positivity
  have w4 : 0 ≤ 8 * C₀ / c' := by positivity
  have w5 : 0 ≤ 2 * Real.sqrt (M * C₀) := by positivity
  have w6 : 0 ≤ 2 * Real.sqrt M * C₀ := by positivity
  have w7 : 0 ≤ M * C₀ := by positivity
  set G := 1 + Cm + c + 16 * C₀ / c₂ + c * C₀ + Ct * M + Ct * M * C₀ + 8 * C₀ / c' + 2 * Real.sqrt (M * C₀) + 2 * Real.sqrt M * C₀ + M * C₀ + M with hG
  have G1 : 1 ≤ G := by linarith
  refine ⟨ε, hε, ε₁, e0, min (c₂ / 2) (c' / 2), by positivity, G, G1, A₀, a0, a1, fun u w mu mw fu fw => ?_, fun S z σ σ' Y hz => ?_⟩
  · have h1 := hSX u w mu mw fu fw
    have h2 : 0 ≤ Real.sqrt (nX u) * Real.sqrt (nX w) := by positivity
    calc _ ≤ ε₁ * (Cx * (Real.sqrt (nX u) * Real.sqrt (nX w))) := by gcongr
      _ = ε₁ * Cx * (Real.sqrt (nX u) * Real.sqrt (nX w)) := by ring
      _ ≤ _ := by gcongr
  have Z := Y.fam
  have S0 := Y.hS
  have hCS : 0 ≤ C₀ * S := by positivity
  have split := fun j => hsp 0 (z j) (Z.mz j) (Z.bz j).pg (Z.f1 j)
  have d2 : ∀ j, nD (z j) ≤ 2 * nR (z j) + Cs * F5 (z j) := fun j => (split j).2.1
  have p0 := fun j => nD_nonneg (z j)
  have q0 := fun j => nR_nonneg (z j)
  have r0 := fun j => F5_nonneg (z j)
  have hXD := fun j => nX_le (Z.f1 j)
  -- the terms with the source
  have src : ∀ i ≤ 3, ∀ k ≤ 4, |∫ y : Phase, z i y.1 y.2 * σ k y.1 y.2| ≤ c₂ / 16 * nD (z i) + 4 * C₀ / c₂ * S := by
    intro i hi k hk
    have h1 := cs_phase (Z.mz i) (Y.ms k) (Z.f0 i) (Y.fs k hk 0) (t := c₂ / 16) (by positivity)
    have h2 := ENNReal.toReal_le_of_le_ofReal hCS (Y.sq k hk)
    refine h1.trans ?_
    have h3 : (NN 0 (σ k)).toReal / (4 * (c₂ / 16)) ≤ C₀ * S / (4 * (c₂ / 16)) := by gcongr
    have h4 : C₀ * S / (4 * (c₂ / 16)) = 4 * C₀ / c₂ * S := by field_simp; ring
    have h5 : c₂ / 16 * nX (z i) ≤ c₂ / 16 * nD (z i) := by gcongr; exact hXD i
    unfold nX at h5
    linarith
  -- the absorption
  have abs : ∀ j, c₂ * nD (z j) ≤ c / 2 * nR (z j) + ε₁ * ck * F5 (z j) := fun j => by
    calc _ ≤ c₂ * (2 * nR (z j) + Cs * F5 (z j)) := by gcongr; exact d2 j
      _ = 2 * c₂ * nR (z j) + c₂ * Cs * F5 (z j) := by ring
      _ ≤ _ := by
        have := q0 j
        have := r0 j
        gcongr
        linarith
  have eε : ∀ x : ℝ, 0 ≤ x → ε₁ * Ck * x ≤ c / 2 * x ∧ ε₁ * (Ck * Cq) * x ≤ c / 2 * x ∧ ε₁ * (Ck * 2) * x ≤ c / 2 * x := fun x hx => by
    have g1 : 0 < ε₁ * Ck := by positivity
    have g2 : 0 < ε₁ * Ck * Cq := by positivity
    have g3 : ε₁ * (Ck * (3 + Cq)) = 3 * (ε₁ * Ck) + ε₁ * Ck * Cq := by ring
    refine ⟨?_, ?_, ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ hx <;> nlinarith
  have Gc : ∀ x : ℝ, 0 ≤ x → (Cm + c) * x ≤ G * x ∧ (16 * C₀ / c₂ + c * C₀) * x ≤ G * x ∧ M * x ≤ G * x ∧ M * C₀ * x ≤ G * x ∧
      Ct * M * x ≤ G * x ∧ (Ct * M * C₀ + 8 * C₀ / c' + 2 * Real.sqrt M * C₀) * x ≤ G * x ∧ 2 * Real.sqrt (M * C₀) * x ≤ G * x := fun x hx => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ hx <;> linarith
  have cmin : ∀ x : ℝ, 0 ≤ x → min (c₂ / 2) (c' / 2) * x ≤ c₂ / 2 * x ∧ min (c₂ / 2) (c' / 2) * x ≤ c' / 2 * x := fun x hx =>
    ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) hx, mul_le_mul_of_nonneg_right (min_le_right _ _) hx⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the first inequality
    have k1 := hM C₀ S z σ σ' Y A₀ a0 hz 1 le_rfl (by norm_num)
    have k2 := (hK C₀ S z σ σ' Y 0 (by norm_num)).2.2
    have k3 := (hQ C₀ S z σ σ' Y).2
    have k4 := (abs_le.mp (src 1 (by norm_num) 1 (by norm_num))).2
    change KT ε z σ 0 ≤ -(ck * F5 (z 1)) + Ck * (nR (z 1) + _) at k2
    change _ ≤ -(c * nR (z 1)) + Cm * A₀ ^ 2 * nD (z 1) + _ at k1
    set Q := ∫ x, ∑ i, ml (ee (z 0 x)) i ^ 2
    have Q0 : 0 ≤ Q := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
    have k5 : KT ε z σ 0 ≤ -(ck * F5 (z 1)) + Ck * (nR (z 1) + (2 * Q + Cq * (C₀ * S))) := k2.trans (by gcongr)
    have k6 := mul_le_mul_of_nonneg_left k5 e0.le
    have k7 : ε₁ * (-(ck * F5 (z 1)) + Ck * (nR (z 1) + (2 * Q + Cq * (C₀ * S)))) =
        -(ε₁ * ck * F5 (z 1)) + ε₁ * Ck * nR (z 1) + ε₁ * (Ck * 2) * Q + ε₁ * (Ck * Cq) * (C₀ * S) := by ring
    rw [k7] at k6
    have k8 := abs 1
    have k9 : Cm * A₀ ^ 2 * nD (z 1) ≤ c₂ / 4 * nD (z 1) := mul_le_mul_of_nonneg_right a3 (p0 1)
    have g1 := (eε _ (q0 1)).1
    have g2 := (eε _ Q0).2.2
    have g3 := (eε _ hCS).2.1
    have g4 := (cmin _ (p0 1)).1
    have g5 := (Gc _ Q0).1
    have g6 := (Gc _ S0).2.1
    have g7 : 0 ≤ c₂ * nD (z 1) := mul_nonneg c0.le (p0 1)
    have g9 : (16 * C₀ / c₂ + c * C₀) * S = 4 * (4 * C₀ / c₂ * S) + c * (C₀ * S) := by ring
    have g10 : 0 ≤ 4 * C₀ / c₂ * S := by positivity
    have g11 : 0 ≤ c * Q := by positivity
    have g12 : 0 ≤ Cm * Q := by positivity
    have g13 : 0 ≤ c * (C₀ * S) := by positivity
    have g14 : (Cm + c) * Q = Cm * Q + c * Q := by ring
    linarith
  · -- the second inequality
    intro A hA hAA hzA j h1 h2
    have k1 := hM C₀ S z σ σ' Y A hA hzA j h1 (by omega)
    have k1' := hM C₀ S z σ σ' Y A₀ a0 hz (j + 1) (by omega) (by omega)
    have k2 := (hK C₀ S z σ σ' Y j (by omega)).2.2
    have k3 := (hQ C₀ S z σ σ' Y).1 A hA hzA j h1 (by omega)
    have k4 := (abs_le.mp (src (j + 1) (by omega) (j + 1) (by omega))).2
    have k4' : ∫ y : Phase, z j y.1 y.2 * σ j y.1 y.2 ≤ c₂ / 16 * nD (z (j + 1)) + 4 * C₀ / c₂ * S := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have p := x_parts (u := z (i + 1)) (u' := z (i + 1 + 1)) (w := σ i) (w' := σ (i + 1)) (Eventually.of_forall fun v x => Z.dz (i + 1) x v)
        (Eventually.of_forall fun v x => Y.ds i x v) (pmul_int0 (Z.mz _) (Y.ms _) (Z.f0 _) (Y.fs i (by omega) 0))
        (pmul_int0 (Z.mz _) (Y.ms _) (Z.f0 _) (Y.fs (i + 1) (by omega) 0)) (pmul_int0 (Z.mz _) (Y.ms _) (Z.f0 _) (Y.fs i (by omega) 0))
      have := (abs_le.mp (src (i + 1 + 1) (by omega) i (by omega))).1
      linarith
    change KT ε z σ j ≤ -(ck * F5 (z (j + 1))) + Ck * (nR (z (j + 1)) + _) at k2
    change _ ≤ -(c * nR (z j)) + Cm * A ^ 2 * nD (z j) + _ at k1
    change _ ≤ -(c * nR (z (j + 1))) + Cm * A₀ ^ 2 * nD (z (j + 1)) + _ at k1'
    change _ ≤ Cq * (nR (z j) + A ^ 2 * nD (z j) + C₀ * S) at k3
    have k5 : KT ε z σ j ≤ -(ck * F5 (z (j + 1))) + Ck * (nR (z (j + 1)) + Cq * (nR (z j) + A ^ 2 * nD (z j) + C₀ * S)) := k2.trans (by gcongr)
    have k6 := mul_le_mul_of_nonneg_left k5 e0.le
    have k7 : ε₁ * (-(ck * F5 (z (j + 1))) + Ck * (nR (z (j + 1)) + Cq * (nR (z j) + A ^ 2 * nD (z j) + C₀ * S))) =
        -(ε₁ * ck * F5 (z (j + 1))) + ε₁ * Ck * nR (z (j + 1)) + ε₁ * (Ck * Cq) * nR (z j) + ε₁ * (Ck * Cq) * (A ^ 2 * nD (z j)) +
          ε₁ * (Ck * Cq) * (C₀ * S) := by ring
    rw [k7] at k6
    have k8 := abs (j + 1)
    have k9 : Cm * A₀ ^ 2 * nD (z (j + 1)) ≤ c₂ / 4 * nD (z (j + 1)) := mul_le_mul_of_nonneg_right a3 (p0 (j + 1))
    have AD : 0 ≤ A ^ 2 * nD (z j) := mul_nonneg (sq_nonneg _) (p0 j)
    have g1 := (eε _ (q0 (j + 1))).1
    have g2 := (eε _ (q0 j)).2.1
    have g2' := (eε _ AD).2.1
    have g3 := (eε _ hCS).2.1
    have g4 := (cmin _ (p0 (j + 1))).1
    have g4' := (cmin _ (q0 j)).1
    have g5 := (Gc _ AD).1
    have g6 := (Gc _ S0).2.1
    have g7 : 0 ≤ c₂ * nD (z (j + 1)) := mul_nonneg c0.le (p0 (j + 1))
    have g9 : (16 * C₀ / c₂ + c * C₀) * S = 4 * (4 * C₀ / c₂ * S) + c * (C₀ * S) := by ring
    have g10 : 0 ≤ 4 * C₀ / c₂ * S := by positivity
    have g13 : c₂ / 2 * nR (z j) ≤ c / 2 * nR (z j) := mul_le_mul_of_nonneg_right (by linarith) (q0 j)
    have g14 : Cm * A ^ 2 * nD (z j) = Cm * (A ^ 2 * nD (z j)) := by ring
    have g15 : 0 ≤ c * (A ^ 2 * nD (z j)) := mul_nonneg hc.le AD
    have g16 : 0 ≤ c * (C₀ * S) := by positivity
    have g17 : (Cm + c) * (A ^ 2 * nD (z j)) = Cm * (A ^ 2 * nD (z j)) + c * (A ^ 2 * nD (z j)) := by ring
    linarith
  · -- the third inequality
    intro A hA hAA hzA
    have f1 := Y.fT 1 le_rfl 0 (by norm_num)
    have f0 := Y.fT 0 (by norm_num) 0 (by norm_num)
    have k1 := hT C₀ S z σ σ' Y A hA hzA
    have h1 := (hsp 1 (Tz z σ 0) (Y.mT 0) Y.gT f1).2.1
    have h2 := hF C₀ S z σ σ' Y
    change nD (Tz z σ 0) ≤ 2 * nR (Tz z σ 0) + Cs * F5 (Tz z σ 0) at h1
    change _ ≤ -(c' * nR (Tz z σ 0)) + Ct * A ^ 2 * nD (Tz z σ 0) + _ at k1
    have X0 := nX_nonneg (z 1)
    have R0 := nR_nonneg (Tz z σ 0)
    set X := nX (z 1)
    set R := nR (Tz z σ 0)
    have h3 : Cs * F5 (Tz z σ 0) ≤ M * X + M * (C₀ * S) := by
      calc _ ≤ Cs * (Cf * (X + C₀ * S)) := by gcongr
        _ = _ := by rw [hM']; ring
    have h4 : nD (Tz z σ 0) ≤ 2 * R + M * X + M * (C₀ * S) := by linarith
    have hA2 : A ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ hA.le hAA 2
    have hA1 : A ^ 2 ≤ 1 := hA2.trans (a2.trans a1)
    have h5 : Ct * A ^ 2 * nD (Tz z σ 0) ≤ c' / 8 * R + Ct * M * (A ^ 2 * X) + Ct * M * (C₀ * S) := by
      calc _ ≤ Ct * A ^ 2 * (2 * R + M * X + M * (C₀ * S)) := by gcongr
        _ = 2 * (Ct * A ^ 2) * R + Ct * M * (A ^ 2 * X) + A ^ 2 * (Ct * M * (C₀ * S)) := by ring
        _ ≤ 2 * (c' / 16) * R + Ct * M * (A ^ 2 * X) + 1 * (Ct * M * (C₀ * S)) := by
          have : Ct * A ^ 2 ≤ c' / 16 := le_trans (by gcongr) a4
          gcongr
        _ = _ := by ring
    have h6 := (abs_le.mp (cs_phase' (Y.mT 0) Y.ms' f0 Y.fs')).2
    have h7 : Real.sqrt (NN 0 (Tz z σ 0)).toReal * Real.sqrt (NN 0 σ').toReal ≤
        (Real.sqrt (2 * R) + Real.sqrt (M * X) + Real.sqrt (M * (C₀ * S))) * Real.sqrt (C₀ * S) := by
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hCS Y.sq')) (Real.sqrt_nonneg _) (by positivity)
      exact (Real.sqrt_le_sqrt ((nX_le f1).trans h4)).trans (sqrt3 (by positivity) (by positivity) (by positivity))
    have h8 : 2 * (Real.sqrt (2 * R) * Real.sqrt (C₀ * S)) ≤ c' / 4 * R + 8 * C₀ / c' * S := by
      have t1 := Real.sq_sqrt (show 0 ≤ 2 * R by positivity)
      have t2 := Real.sq_sqrt hCS
      set x := Real.sqrt (2 * R)
      set y := Real.sqrt (C₀ * S)
      have t3 : c' / 4 * R + 8 * C₀ / c' * S = c' / 8 * x ^ 2 + 8 / c' * y ^ 2 := by rw [t1, t2]; ring
      have t4 : c' / 8 * x ^ 2 + 8 / c' * y ^ 2 - 2 * (x * y) = (c' * x - 8 * y) ^ 2 / (8 * c') := by field_simp; ring
      have t5 : 0 ≤ (c' * x - 8 * y) ^ 2 / (8 * c') := by positivity
      rw [t3]; linarith
    have h9 : Real.sqrt (M * X) * Real.sqrt (C₀ * S) = Real.sqrt (M * C₀) * (Real.sqrt X * Real.sqrt S) := by
      rw [Real.sqrt_mul M0.le X, Real.sqrt_mul (show (0 : ℝ) ≤ C₀ by linarith) S, Real.sqrt_mul M0.le C₀]; ring
    have h10 : Real.sqrt (M * (C₀ * S)) * Real.sqrt (C₀ * S) = Real.sqrt M * (C₀ * S) := by
      rw [Real.sqrt_mul M0.le, mul_assoc, Real.mul_self_sqrt hCS]
    have h11 : (Real.sqrt (2 * R) + Real.sqrt (M * X) + Real.sqrt (M * (C₀ * S))) * Real.sqrt (C₀ * S) =
        Real.sqrt (2 * R) * Real.sqrt (C₀ * S) + Real.sqrt (M * X) * Real.sqrt (C₀ * S) + Real.sqrt (M * (C₀ * S)) * Real.sqrt (C₀ * S) := by ring
    rw [h11, h9, h10] at h7
    have XX : 0 ≤ A ^ 2 * X := by positivity
    have CX : 0 ≤ Real.sqrt X * Real.sqrt S := by positivity
    have g1 := (Gc _ XX).2.2.2.2.1
    have g2 := (Gc _ S0).2.2.2.2.2.1
    have g3 := (Gc _ CX).2.2.2.2.2.2
    have g4 := (cmin _ R0).2
    have g5 : (Ct * M * C₀ + 8 * C₀ / c' + 2 * Real.sqrt M * C₀) * S = Ct * M * (C₀ * S) + 8 * C₀ / c' * S + 2 * (Real.sqrt M * (C₀ * S)) := by ring
    have g6 : 2 * Real.sqrt (M * C₀) * (Real.sqrt X * Real.sqrt S) = 2 * (Real.sqrt (M * C₀) * (Real.sqrt X * Real.sqrt S)) := by ring
    have g7 : 0 ≤ c' * R := by positivity
    linarith
  · -- the last inequality
    have f1 := Y.fT 1 le_rfl 0 (by norm_num)
    have h1 := (hsp 1 (Tz z σ 0) (Y.mT 0) Y.gT f1).2.1
    have h2 := hF C₀ S z σ σ' Y
    have X0 := nX_nonneg (z 1)
    have h3 : Cs * F5 (Tz z σ 0) ≤ M * nX (z 1) + M * C₀ * S := by
      calc _ ≤ Cs * (Cf * (nX (z 1) + C₀ * S)) := by gcongr
        _ = _ := by rw [hM']; ring
    have g1 := (Gc _ X0).2.2.1
    have g2 := (Gc _ S0).2.2.2.1
    change nD (Tz z σ 0) ≤ 2 * nR (Tz z σ 0) + Cs * F5 (Tz z σ 0) at h1
    linarith

end DiffusionWaves.FB.EN
