-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The part of a function that is orthogonal to the null space

For a function `h` of the velocity with `T = 𝓛 h + Γ(h, h) + s - v₁ D` the part `h - Π h` is a quadratic function of the conserved moments
of `h`, up to an error that is bounded by `T`, `D` and `s`.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The polynomial with `Π h = M^{1/2} phh h`. -/
noncomputable def phh (h : Vec3 → ℝ) (v : Vec3) : ℝ := LinInv.inv (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v

lemma Proj_phh {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Proj h = fun v => sM v * phh h v := funext (Proj_eq H)

lemma pg_phh (h : Vec3 → ℝ) : Pg 2 (phh h) := pg_inv _ _ _

/-- The part of second order. -/
noncomputable def hsec (h : Vec3 → ℝ) (v : Vec3) : ℝ := 1 / 2 * (sM v * phh h v ^ 2 - Proj (fun v => sM v * phh h v ^ 2) v)

lemma phh_le (h : Vec3 → ℝ) (v : Vec3) : |phh h v| ≤ Real.sqrt (80 * m5 h) * ang v ^ 2 := by
  have h1 := one_le_ang v
  have hav := ang_pos v
  have hp : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
  have hp1 : ang v ≤ ang v ^ 2 := by nlinarith
  set s := |mg h 0| + |mg h 1| + |mg h 2| + |mg h 3| + |mg h 4| with hsd
  have hss : (4 * s) ^ 2 ≤ 80 * m5 h := by
    unfold m5
    rw [← sq_abs (mg h 0), ← sq_abs (mg h 1), ← sq_abs (mg h 2), ← sq_abs (mg h 3), ← sq_abs (mg h 4), hsd]
    nlinarith [sq_nonneg (|mg h 0| - |mg h 1|), sq_nonneg (|mg h 0| - |mg h 2|), sq_nonneg (|mg h 0| - |mg h 3|),
      sq_nonneg (|mg h 0| - |mg h 4|), sq_nonneg (|mg h 1| - |mg h 2|), sq_nonneg (|mg h 1| - |mg h 3|),
      sq_nonneg (|mg h 1| - |mg h 4|), sq_nonneg (|mg h 2| - |mg h 3|), sq_nonneg (|mg h 2| - |mg h 4|),
      sq_nonneg (|mg h 3| - |mg h 4|)]
  have h0 := abs_nonneg (mg h 0)
  have hm1 := abs_nonneg (mg h 1)
  have hm2 := abs_nonneg (mg h 2)
  have hm3 := abs_nonneg (mg h 3)
  have hm4 := abs_nonneg (mg h 4)
  have hs0 : 0 ≤ s := by positivity
  have h4s : 4 * s ≤ Real.sqrt (80 * m5 h) := Real.le_sqrt_of_sq_le hss
  have hb : |phh h v| ≤ 4 * s * ang v ^ 2 := by
    have e : phh h v =
        mg h 0 * (5 / 2) - mg h 4 * (1 / 2) + (mg h 1 * v 0 + mg h 2 * v 1 + mg h 3 * v 2) +
          (mg h 4 * (1 / 6) - mg h 0 * (1 / 2)) * ‖v‖ ^ 2 := by simp [phh, LinInv.inv, pd]; ring
    rw [e]
    have c1 := abs_le.mp (abs_mul_le' (le_refl |mg h 1|) (co_le v 0))
    have c2 := abs_le.mp (abs_mul_le' (le_refl |mg h 2|) (co_le v 1))
    have c3 := abs_le.mp (abs_mul_le' (le_refl |mg h 3|) (co_le v 2))
    have hq : |‖v‖ ^ 2| ≤ ang v ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; exact nsq_le v
    have c4 := abs_le.mp (abs_mul_le' (le_refl |mg h 4|) hq)
    have c5 := abs_le.mp (abs_mul_le' (le_refl |mg h 0|) hq)
    have d0 := abs_le.mp (le_refl |mg h 0|)
    have d4 := abs_le.mp (le_refl |mg h 4|)
    have p0 := mul_le_mul_of_nonneg_left hp h0
    have p4 := mul_le_mul_of_nonneg_left hp hm4
    have p1 := mul_le_mul_of_nonneg_left hp1 hm1
    have p2 := mul_le_mul_of_nonneg_left hp1 hm2
    have p3 := mul_le_mul_of_nonneg_left hp1 hm3
    have q1 : 0 ≤ |mg h 1| * ang v ^ 2 := by positivity
    have q2 : 0 ≤ |mg h 2| * ang v ^ 2 := by positivity
    have q3 : 0 ≤ |mg h 3| * ang v ^ 2 := by positivity
    have q4 : 0 ≤ |mg h 4| * ang v ^ 2 := by positivity
    have q0 : 0 ≤ |mg h 0| * ang v ^ 2 := by positivity
    rw [hsd, abs_le]
    constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, d0.1, d0.2, d4.1, d4.2]
  exact hb.trans (by gcongr)

lemma pg_phh_sq (h : Vec3 → ℝ) : Pg 4 fun v => phh h v ^ 2 := by
  have := (pg_phh h).mul (pg_phh h)
  simpa only [← pow_two] using this

lemma pg_sM_sq (h : Vec3 → ℝ) : Pg 4 fun v => sM v * phh h v ^ 2 := by simpa using pg_sM.mul (pg_phh_sq h)

/-- The part of second order is a square in the moments. -/
lemma hsec_le : ∃ C > (0 : ℝ), ∀ (h : Vec3 → ℝ) (v : Vec3), |hsec h v| ≤ C * m5 h * (sM v * ang v ^ 4) := by
  obtain ⟨S, hS, hs⟩ := sM_bd 0
  simp only [pow_zero, one_mul] at hs
  have h0 : 0 ≤ ∫ v, ang v ^ 7 * sM v := integral_nonneg fun v => by have := ang_pos v; have := sM_pos v; positivity
  set I := ∫ v, ang v ^ 7 * sM v with hI
  refine ⟨40 * (1 + 20 * (3 * S * I)), by positivity, fun h v => ?_⟩
  have hm := m5_nonneg h
  set f : Vec3 → ℝ := fun v => sM v * phh h v ^ 2 with hf
  have hq : ∀ v, phh h v ^ 2 ≤ 80 * m5 h * ang v ^ 4 := fun v => by
    rw [← sq_abs]
    calc _ ≤ (Real.sqrt (80 * m5 h) * ang v ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (phh_le h v) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hmj : ∀ j, |mg f j| ≤ 80 * m5 h * (3 * S * I) := fun j => by
    unfold mg
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((sM_int 7).const_mul (80 * m5 h * (3 * S))) (Eventually.of_forall fun v => ?_)).trans
      (le_of_eq (by rw [integral_const_mul]; ring))
    have h1 := sM_pos v
    have h2 := ang_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    simp only [hf]
    rw [abs_of_nonneg (by positivity : 0 ≤ sM v * phh h v ^ 2)]
    calc _ ≤ sM v * (3 * ang v ^ 3 * (S * (80 * m5 h * ang v ^ 4))) := by
          gcongr
          · exact phi_bd j v
          · exact hs v
          · exact hq v
      _ = _ := by ring
  have hm5 : Real.sqrt (80 * m5 f) ≤ 20 * (80 * m5 h * (3 * S * I)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hj : ∀ j, mg f j ^ 2 ≤ (80 * m5 h * (3 * S * I)) ^ 2 := fun j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmj j) 2
    have e : m5 f = mg f 0 ^ 2 + mg f 1 ^ 2 + mg f 2 ^ 2 + mg f 3 ^ 2 + mg f 4 ^ 2 := rfl
    rw [e]
    linarith [hj 0, hj 1, hj 2, hj 3, hj 4]
  have h1 := sM_pos v
  have h2 := ang_pos v
  have h3 : ang v ^ 2 ≤ ang v ^ 4 := pow_le_pow_right₀ (one_le_ang v) (by norm_num)
  have b1 : |Proj f v| ≤ sM v * (20 * (80 * m5 h * (3 * S * I)) * ang v ^ 4) := by
    rw [Proj_phh (pg_sM_sq h), abs_mul, abs_of_pos h1]
    refine mul_le_mul_of_nonneg_left ((phh_le f v).trans ?_) h1.le
    gcongr
  have b2 : |f v| ≤ sM v * (80 * m5 h * ang v ^ 4) := by
    simp only [hf]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hq v) h1.le
  unfold hsec
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc _ ≤ 1 / 2 * (|f v| + |Proj f v|) := by gcongr; exact abs_sub _ _
    _ ≤ 1 / 2 * (sM v * (80 * m5 h * ang v ^ 4) + sM v * (20 * (80 * m5 h * (3 * S * I)) * ang v ^ 4)) := by gcongr
    _ = _ := by ring

/-! ### Orthogonality -/

/-- The conserved moments of the projection. -/
lemma mg_Proj {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (Proj h) j = mg h j := by
  have e : ∀ j, mg (Proj h) j = avg fun v => phh h v * phi j v := fun j => by
    rw [Proj_phh H]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [← sM_sq]; ring
  rw [e]
  have h0 : avg (fun v => phh h v * phi 0 v) = mg h 0 := by
    rw [avg_congr (g := phh h) fun v => by rw [(phi_vals v).1, mul_one]]
    unfold phh; rw [avg_inv]; ring
  have h1 : ∀ i, avg (fun v => phh h v * v i) = ![mg h 1, mg h 2, mg h 3] i := fun i => avg_inv_coord _ _ _ i
  rcases five j hj with h | h | h | h | h <;> subst h
  · exact h0
  · rw [avg_congr (g := fun v => phh h v * v 0) fun v => by rw [(phi_vals v).2.1], h1]; rfl
  · rw [avg_congr (g := fun v => phh h v * v 1) fun v => by rw [(phi_vals v).2.2.1], h1]; rfl
  · rw [avg_congr (g := fun v => phh h v * v 2) fun v => by rw [(phi_vals v).2.2.2.1], h1]; rfl
  · rw [avg_congr (g := fun v => phh h v * ‖v‖ ^ 2) fun v => by rw [(phi_vals v).2.2.2.2.1]]
    unfold phh; rw [avg_inv_sq]; unfold pd; ring

lemma mg_sub {k l : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg l g) (j : Fin 9) : mg (fun v => f v - g v) j = mg f j - mg g j := by
  unfold mg
  rw [← integral_sub ((pg_phi j).mul hf).int ((pg_phi j).mul hg).int]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma mg_add {k l : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg l g) (j : Fin 9) : mg (fun v => f v + g v) j = mg f j + mg g j := by
  unfold mg
  rw [← integral_add ((pg_phi j).mul hf).int ((pg_phi j).mul hg).int]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma mg_smul (c : ℝ) (f : Vec3 → ℝ) (j : Fin 9) : mg (fun v => c * f v) j = c * mg f j := by
  unfold mg
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma pg_perp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) : Pg (k + 2) fun v => h v - Proj h v :=
  (H.up (by omega)).sub ((pg_Proj H).up (by omega))

lemma mg_perp {k : ℕ} {h : Vec3 → ℝ} (H : Pg k h) (j : Fin 9) (hj : j ≤ 4) : mg (fun v => h v - Proj h v) j = 0 := by
  rw [mg_sub H (pg_Proj H), mg_Proj H j hj, sub_self]

lemma pg_hsec (h : Vec3 → ℝ) : Pg 6 (hsec h) := (pg_perp (pg_sM_sq h)).smul _

lemma mg_hsec (h : Vec3 → ℝ) (j : Fin 9) (hj : j ≤ 4) : mg (hsec h) j = 0 := by
  unfold hsec
  rw [mg_smul, mg_perp (pg_sM_sq h) j hj, mul_zero]

/-- The spectral gap in terms of the moments. -/
lemma gap_mg (H : CitedInputs) : ∃ C > (0 : ℝ), ∀ (A : ℝ) (k : Vec3 → ℝ), Dc A k → (∀ j : Fin 9, j ≤ 4 → mg k j = 0) →
    nn 1 k ≤ ENNReal.ofReal C * ni (Lop k) := by
  obtain ⟨C, hC, h⟩ := gap_ni H
  refine ⟨C, hC, fun A k hk h0 => h A k hk ?_ ?_ ?_⟩
  · rw [← h0 0 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).1, one_mul])
  · intro i
    fin_cases i
    · rw [← h0 1 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.1]; simp; ring)
    · rw [← h0 2 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.1]; simp; ring)
    · rw [← h0 3 (by decide)]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.1]; simp; ring)
  · rw [← h0 4 (by decide)]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [(phi_vals v).2.2.2.2.1]; ring)

/-! ### The bound -/

/-- `𝓛 h + Γ(h, h)` is bounded by the derivatives. -/
lemma ee_ni {A : ℝ} {h D s : Vec3 → ℝ} (H : Dc A h) (HD : Pg 0 D) (Hs : Pg 0 s) :
    ni (ee h) ≤ 4 * (nn 0 (TT h D s) + nn 1 D + nn 0 s) := by
  have pv : Pg 1 fun v => v 0 * D v := by simpa using (pg_co 0).mul HD
  have pT : Pg 1 (TT h D s) := ((pg_ee H).add (Hs.up (by norm_num))).sub pv
  have e : ee h = fun v => TT h D s v + (v 0 * D v + (-1) * s v) := by funext v; simp only [TT]; ring
  have n1 := ni_add (f := TT h D s) (g := fun v => v 0 * D v + (-1) * s v) pT.1 (pv.1.add (Hs.1.const_mul _))
  have n2 := ni_add (f := fun v => v 0 * D v) (g := fun v => (-1) * s v) pv.1 (Hs.1.const_mul _)
  have n3 : ni (fun v => v 0 * D v) ≤ nn 1 D := by
    refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    have h0 := ang_pos v
    have h1 : |v 0 / ang v| ≤ 1 := by rw [abs_div, abs_of_pos h0, div_le_one h0]; exact co_le v 0
    have h2 : (v 0 / ang v) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    calc _ = ang v ^ 1 * ((v 0 / ang v) ^ 2 * D v ^ 2) := by ring
      _ ≤ ang v ^ 1 * (1 * D v ^ 2) := by gcongr
      _ = _ := by ring
  have n4 : ni (fun v => (-1) * s v) ≤ nn 0 s := by
    rw [ni_smul]
    simpa using ni_le s
  rw [← e] at n1
  calc _ ≤ _ := n1
    _ ≤ 2 * nn 0 (TT h D s) + 2 * (2 * nn 1 D + 2 * nn 0 s) := by gcongr; exacts [ni_le _, n2.trans (by gcongr)]
    _ ≤ 4 * nn 0 (TT h D s) + 2 * (2 * nn 1 D + 2 * nn 0 s) := by gcongr; norm_num
    _ = _ := by ring

/-- **The part of second order**: `h - Π h` is quadratic in the conserved moments, up to the derivatives. -/
theorem second_order (H : CitedInputs) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∀ (A : ℝ) (h D s : Vec3 → ℝ),
    A ≤ ε → Dc A h → Pg 0 D → Pg 0 s →
      nn 1 (fun v => h v - Proj h v - hsec h v) ≤ C * (nn 0 (TT h D s) + nn 1 D + nn 0 s + ENNReal.ofReal ((A * m5 h) ^ 2)) := by
  obtain ⟨Cg, hCg, hg⟩ := gap_mg H
  obtain ⟨Cr, hCr, hrr⟩ := rr_ni
  obtain ⟨Ch, hCh, hh⟩ := hsec_le
  obtain ⟨Cm, hCm, hmg⟩ := mg_le
  obtain ⟨S₂, hS₂, hs2⟩ := sM_bd 6
  obtain ⟨S₄, hS₄, hs4⟩ := sM_bd 8
  obtain ⟨I, hI, hdc⟩ := dc_nn
  -- the class of the two parts
  set C₁ : ℝ := 1 + 20 * Cm * S₂ with hC₁
  have hC₁p : 0 < C₁ := by positivity
  set c : ℝ := 4 * Cg * (Cr * C₁ ^ 2) with hc
  have hcp : 0 < c := by positivity
  refine ⟨ENNReal.ofReal (16 * Cg + 2 * c * (I * (Ch * S₄) ^ 2)), ENNReal.ofReal_ne_top, min 1 (1 / (2 * c)), by positivity, fun A h D s hA Hh HD Hs => ?_⟩
  have hA0 := Hh.nonneg
  have hA1 : A ≤ 1 := hA.trans (min_le_left _ _)
  have hAc : c * A ^ 2 ≤ 1 / 2 := by
    have : A ≤ 1 / (2 * c) := hA.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hm0 := m5_nonneg h
  set g₁ : Vec3 → ℝ := Proj h with hg₁
  set g₂ : Vec3 → ℝ := fun v => h v - Proj h v with hg₂
  have eg₁ : g₁ = fun v => sM v * phh h v := Proj_phh Hh.pg
  have hm5 : Real.sqrt (80 * m5 h) ≤ 20 * (Cm * A) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hj : ∀ j, mg h j ^ 2 ≤ (Cm * A) ^ 2 := fun j => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmg A h Hh j) 2
    unfold m5
    nlinarith [hj 0, hj 1, hj 2, hj 3, hj 4]
  have d1 : Dc (20 * Cm * S₂ * A) g₁ := by
    refine ⟨(pg_Proj Hh.pg).1, fun v => ?_⟩
    have h1 := sM_pos v
    have h2 := ang_pos v
    rw [eg₁, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simp only
    rw [abs_mul, abs_of_pos h1]
    calc _ ≤ sM v * (20 * (Cm * A) * ang v ^ 2) * ang v ^ 4 := by gcongr; exact (phh_le h v).trans (by gcongr)
      _ = 20 * Cm * A * (ang v ^ 6 * sM v) := by ring
      _ ≤ 20 * Cm * A * S₂ := by gcongr; exact hs2 v
      _ = _ := by ring
  have d1' : Dc (C₁ * A) g₁ := d1.mono (by rw [hC₁]; nlinarith)
  have d2 : Dc (C₁ * A) g₂ := by
    have := Hh.sub d1
    rwa [show A + 20 * Cm * S₂ * A = C₁ * A by rw [hC₁]; ring] at this
  have d3 : Dc (Ch * S₄ * m5 h) (hsec h) := by
    refine ⟨(pg_hsec h).1, fun v => ?_⟩
    have h1 := sM_pos v
    have h2 := ang_pos v
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ Ch * m5 h * (sM v * ang v ^ 4) * ang v ^ 4 := by gcongr; exact hh h v
      _ = Ch * m5 h * (ang v ^ 8 * sM v) := by ring
      _ ≤ Ch * m5 h * S₄ := by gcongr; exact hs4 v
      _ = _ := by ring
  set w : Vec3 → ℝ := fun v => g₂ v - hsec h v with hw
  have dw := d2.sub d3
  -- the equation for `w`
  have dq : ∃ B, Dc B fun v => sM v * phh h v ^ 2 := dc_poly (pg_phh_sq h)
  obtain ⟨B, dq⟩ := dq
  have dP : ∃ B', Dc B' (Proj fun v => sM v * phh h v ^ 2) := by rw [Proj_phh (pg_sM_sq h)]; exact dc_poly (pg_phh _)
  obtain ⟨B', dP⟩ := dP
  have eL : ∀ v, Lop w v = ee h v + (-1) * rr g₁ g₂ v := by
    intro v
    have l1 : Lop w v = Lop g₂ v - Lop (hsec h) v := Lop_sub d2 d3 v
    have l2 : Lop g₂ v = Lop h v - Lop g₁ v := Lop_sub Hh d1 v
    have l3 : Lop g₁ v = 0 := by rw [eg₁]; exact Lop_inv _ _ _ v
    have l4 : Lop (hsec h) v = -Gam g₁ g₁ v := by
      have e1 : Lop (hsec h) v = 1 / 2 * (Lop (fun v => sM v * phh h v ^ 2) v - Lop (Proj fun v => sM v * phh h v ^ 2) v) := by
        rw [← Lop_sub dq dP]
        exact Lop_smul _ _ v
      have e2 : Lop (Proj fun v => sM v * phh h v ^ 2) v = 0 := by rw [Proj_phh (pg_sM_sq h)]; exact Lop_inv _ _ _ v
      have e3 := Lop_sq (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h) v
      rw [e1, e2, eg₁]
      change 1 / 2 * (Lop (fun v => sM v * phh h v ^ 2) v - 0) = _
      have e4 : Lop (fun v => sM v * phh h v ^ 2) v = -2 * Gam (fun v => sM v * phh h v) (fun v => sM v * phh h v) v := e3
      rw [e4]; ring
    have l5 := Gam_square d1' d2 v
    have l6 : (fun w => g₁ w + g₂ w) = h := by funext w; simp only [hg₁, hg₂]; ring
    rw [l6] at l5
    rw [l1, l2, l3, l4]
    unfold ee rr
    linarith
  have ow : ∀ j : Fin 9, j ≤ 4 → mg w j = 0 := fun j hj => by
    rw [hw, mg_sub (pg_perp Hh.pg) (pg_hsec h), mg_perp Hh.pg j hj, mg_hsec h j hj, sub_self]
  have b1 := hg _ w dw ow
  have mr : Measurable (rr g₁ g₂) := ((measurable_Gam d1.meas d2.meas).const_mul 2).add (measurable_Gam d2.meas d2.meas)
  have b2 : ni (Lop w) ≤ 2 * ni (ee h) + 2 * ni (rr g₁ g₂) := by
    have := ni_add (f := ee h) (g := fun v => (-1) * rr g₁ g₂ v) (pg_ee Hh).1 (mr.const_mul _)
    rw [ni_smul, ← funext eL] at this
    simpa using this
  have b3 := hrr (C₁ * A) g₁ g₂ d1' d2
  have b4 : nn 1 g₂ ≤ 2 * nn 1 w + 2 * nn 1 (hsec h) := by
    have := nn_add 1 dw.meas d3.meas
    simpa only [hw, sub_add_cancel] using this
  have b5 := hdc 1 (by norm_num) _ _ d3
  have b6 := ee_ni Hh HD Hs
  have hfin : nn 1 w ≠ ⊤ := ((hdc 1 (by norm_num) _ _ dw).trans_lt ENNReal.ofReal_lt_top).ne
  set K := nn 0 (TT h D s) + nn 1 D + nn 0 s with hK
  set Z := ENNReal.ofReal ((A * m5 h) ^ 2) with hZ
  change nn 1 w ≤ _
  by_cases hKt : K = ⊤
  · rw [hKt, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have t2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have t4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have fin : nn 1 w ≤ ENNReal.ofReal Cg * (2 * (4 * K) + 2 * (ENNReal.ofReal (Cr * (C₁ * A) ^ 2) *
      (2 * nn 1 w + 2 * ENNReal.ofReal (I * (Ch * S₄ * m5 h) ^ 2)))) := by
    refine b1.trans (mul_le_mul_right (b2.trans ?_) _)
    gcongr
    exact b3.trans (mul_le_mul_right (b4.trans (by gcongr)) _)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hKt, t2, t4] at fin
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hKt, hZ, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  set x := (nn 1 w).toReal
  set y := K.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at fin
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Cg * (2 * (4 * y) + 2 * (Cr * (C₁ * A) ^ 2 * (2 * x + 2 * (I * (Ch * S₄ * m5 h) ^ 2)))) =
      8 * Cg * y + c * A ^ 2 * x + c * (I * (Ch * S₄) ^ 2) * (A * m5 h) ^ 2 := by rw [hc]; ring
  rw [e1] at fin
  have e2 : c * A ^ 2 * x ≤ 1 / 2 * x := by gcongr
  have e3 : 0 ≤ c * (I * (Ch * S₄) ^ 2) * y := by positivity
  have e4 : 0 ≤ Cg * (A * m5 h) ^ 2 := by positivity
  nlinarith

end DiffusionWaves.FB.GL
