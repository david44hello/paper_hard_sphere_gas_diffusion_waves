-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes at a point

The fluxes of `M + M^{1/2} h` in terms of the derivatives of `h`, with an error that is bounded by the product of the conserved moments with the
derivatives, and by the square of the derivatives.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Square roots in `[0, ∞]` -/

/-- The square root in `[0, ∞]`. -/
noncomputable def rt (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (1 / 2 : ℝ)

lemma rt_sq (x : ℝ≥0∞) : rt x ^ 2 = x := by
  unfold rt
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma sq_rt (x : ℝ≥0∞) : rt (x ^ 2) = x := by
  unfold rt
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma rt_mono {x y : ℝ≥0∞} (h : x ≤ y) : rt x ≤ rt y := ENNReal.rpow_le_rpow h (by norm_num)

lemma rt_mul (x y : ℝ≥0∞) : rt (x * y) = rt x * rt y := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

lemma rt_add (x y : ℝ≥0∞) : rt (x + y) ≤ rt x + rt y := ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

lemma rt_top {x : ℝ≥0∞} (h : x ≠ ⊤) : rt x ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) h

lemma le_rt {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ rt y := by rw [← sq_rt x]; exact rt_mono h

lemma enorm_le_rt {x : ℝ} {y : ℝ≥0∞} (h : ENNReal.ofReal (x ^ 2) ≤ y) : ‖x‖ₑ ≤ rt y := le_rt (by rwa [← ofReal_sq_abs])

lemma rt_mul_self (x : ℝ≥0∞) : rt x * rt x = x := by rw [← pow_two, rt_sq]

/-! ### The part of second order as a quadratic form -/

lemma phh_add {k l : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg l g) (v : Vec3) : phh (fun v => f v + g v) v = phh f v + phh g v := by
  simp only [phh, pd, mg_add hf hg, LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma phh_smul (c : ℝ) (f : Vec3 → ℝ) (v : Vec3) : phh (fun v => c * f v) v = c * phh f v := by
  simp only [phh, pd, mg_smul, LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The pairing of the orthogonal part of `M^{1/2} f` with `ψ`. -/
noncomputable def prp (ψ f : Vec3 → ℝ) : ℝ := 1 / 2 * ∫ v, sM v * (ψ v * (sM v * f v - Proj (fun v => sM v * f v) v))

lemma pg_sMf {k : ℕ} {f : Vec3 → ℝ} (hf : Pg k f) : Pg k fun v => sM v * f v := by simpa using pg_sM.mul hf

lemma prp_add {k l m : ℕ} {ψ f g : Vec3 → ℝ} (hψ : Pg m ψ) (hf : Pg k f) (hg : Pg l g) :
    prp ψ (fun v => f v + g v) = prp ψ f + prp ψ g := by
  unfold prp
  have pf := hψ.mul (pg_perp (pg_sMf hf))
  have pg := hψ.mul (pg_perp (pg_sMf hg))
  rw [← mul_add, ← integral_add pf.int pg.int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have e : (fun v => sM v * (f v + g v)) = fun v => sM v * f v + sM v * g v := by funext v; ring
  have hs : Pg (max k l) fun v => sM v * f v + sM v * g v := ((pg_sMf hf).up (le_max_left _ _)).add ((pg_sMf hg).up (le_max_right _ _))
  simp only
  rw [e, Proj_phh hs, Proj_phh (pg_sMf hf), Proj_phh (pg_sMf hg)]
  simp only [phh_add (pg_sMf hf) (pg_sMf hg)]
  ring

lemma prp_smul {k : ℕ} {ψ f : Vec3 → ℝ} (hf : Pg k f) (c : ℝ) : prp ψ (fun v => c * f v) = c * prp ψ f := by
  unfold prp
  have h1 : c * (1 / 2 * ∫ v, sM v * (ψ v * (sM v * f v - Proj (fun v => sM v * f v) v))) =
      1 / 2 * ∫ v, c * (sM v * (ψ v * (sM v * f v - Proj (fun v => sM v * f v) v))) := by rw [integral_const_mul]; ring
  rw [h1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have e : (fun v => sM v * (c * f v)) = fun v => c * (sM v * f v) := by funext v; ring
  simp only
  rw [e, Proj_phh ((pg_sMf hf).smul c), Proj_phh (pg_sMf hf)]
  simp only [phh_smul]
  ring

lemma prp_sum {ι : Type*} [DecidableEq ι] {m k : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg m ψ) (S : Finset ι) (c : ι → ℝ) (f : ι → Vec3 → ℝ)
    (hf : ∀ i, Pg k (f i)) : Pg k (fun v => ∑ i ∈ S, c i * f i v) ∧ prp ψ (fun v => ∑ i ∈ S, c i * f i v) = ∑ i ∈ S, c i * prp ψ (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : Pg k fun _ : Vec3 => (0 : ℝ) := (Pg.const 0).up (Nat.zero_le _)
    refine ⟨by simpa using h0, ?_⟩
    have := prp_smul (ψ := ψ) h0 0
    simpa using this
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨((hf i).smul (c i)).add ih.1, by rw [prp_add hψ ((hf i).smul (c i)) ih.1, prp_smul (hf i), ih.2]⟩

/-- The five invariants. -/
noncomputable def e5 : Fin 5 → Vec3 → ℝ := ![fun _ => 1, fun v => v 0, fun v => v 1, fun v => v 2, fun v => ‖v‖ ^ 2]

/-- The coefficients of the projection as functions of the moments. -/
noncomputable def cc (x : Fin 9 → ℝ) : Fin 5 → ℝ := ![x 0 - 3 * ((x 4 - 3 * x 0) / 6), x 1, x 2, x 3, (x 4 - 3 * x 0) / 6]

lemma pg_e5 (i : Fin 5) : Pg 2 (e5 i) := by
  fin_cases i
  · exact (Pg.const 1).up (by norm_num)
  · exact (pg_co 0).up (by norm_num)
  · exact (pg_co 1).up (by norm_num)
  · exact (pg_co 2).up (by norm_num)
  · refine ⟨by change Measurable fun v : Vec3 => ‖v‖ ^ 2; fun_prop, 1, fun v => ?_⟩
    change |‖v‖ ^ 2| ≤ _
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]; exact nsq_le v

lemma phh_sum (h : Vec3 → ℝ) (v : Vec3) : phh h v = ∑ i, cc (mg h) i * e5 i v := by
  simp only [Fin.sum_univ_five, phh, cc, e5, pd, LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The quadratic form. -/
noncomputable def qf (β : Fin 5 → Fin 5 → ℝ) (x : Fin 9 → ℝ) : ℝ := ∑ i, ∑ j, β i j * (cc x i * cc x j)

lemma hsec_quad {m : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg m ψ) :
    ∃ β : Fin 5 → Fin 5 → ℝ, ∀ h : Vec3 → ℝ, ∫ v, sM v * (ψ v * hsec h v) = qf β (mg h) := by
  refine ⟨fun i j => prp ψ fun v => e5 i v * e5 j v, fun h => ?_⟩
  have e1 : ∫ v, sM v * (ψ v * hsec h v) = prp ψ fun v => phh h v ^ 2 := by
    unfold prp hsec
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  have e2 : (fun v => phh h v ^ 2) = fun v => ∑ p : Fin 5 × Fin 5, (cc (mg h) p.1 * cc (mg h) p.2) * (e5 p.1 v * e5 p.2 v) := by
    funext v
    rw [phh_sum, pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, (prp_sum hψ Finset.univ (fun p : Fin 5 × Fin 5 => cc (mg h) p.1 * cc (mg h) p.2) (fun p v => e5 p.1 v * e5 p.2 v)
    fun p => (pg_e5 p.1).mul (pg_e5 p.2)).2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The pairing with the part that is orthogonal to the null space. -/
theorem sec_pair (H : CitedInputs) {k : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg k ψ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∃ β : Fin 5 → Fin 5 → ℝ,
    ∀ (A : ℝ) (h D s : Vec3 → ℝ), A ≤ ε → Dc A h → Pg 0 D → Pg 0 s →
      ENNReal.ofReal (((∫ v, sM v * (ψ v * (h v - Proj h v))) - qf β (mg h)) ^ 2) ≤
        C * (nn 0 (TT h D s) + nn 1 D + nn 0 s + ENNReal.ofReal ((A * m5 h) ^ 2)) := by
  obtain ⟨C, hC, ε, hε, h2⟩ := second_order H
  obtain ⟨β, hβ⟩ := hsec_quad hψ
  refine ⟨nn 0 (fun v => sM v * ψ v) * C, ENNReal.mul_ne_top (hψ.nn 0).ne hC, ε, hε, β, fun A h D s hA Hh HD Hs => ?_⟩
  have p1 : Pg (k + 6) fun v => ψ v * (h v - Proj h v) := hψ.mul ((pg_perp Hh.pg).up (by norm_num))
  have p2 : Pg (k + 6) fun v => ψ v * hsec h v := hψ.mul (pg_hsec h)
  have p3 : Pg 6 fun v => h v - Proj h v - hsec h v := ((pg_perp Hh.pg).up (by norm_num)).sub (pg_hsec h)
  rw [← hβ h, ← pg_sub_int p1 p2]
  have e : (fun v => sM v * (ψ v * (h v - Proj h v) - ψ v * hsec h v)) = fun v => sM v * ψ v * (h v - Proj h v - hsec h v) := by
    funext v; ring
  rw [e, mul_assoc]
  refine (csL (measurable_sM.mul hψ.1) p3.1).trans (mul_le_mul_right ?_ _)
  exact (nn_mono (by norm_num) _).trans (h2 A h D s hA Hh HD Hs)

/-! ### The fluxes -/

/-- **The fluxes at a point.** -/
theorem flux_point (H : CitedInputs) {V : FluidPar} {χ : Fin 4 → Vec3 → ℝ} (hL : ∀ i, LS (zz i) (χ i))
    (tab : ∀ i j, avg (fun v => χ i v * zz j v) = if i = j then ![V.μ₁, V.μ₂, V.μ₂, 5 / 2 * V.α] i else 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∀ (A : ℝ) (h D s : Vec3 → ℝ), A ≤ ε → Dc A h → Pg 0 D → Pg 0 s → ∀ i : Fin 4,
      ‖Fl (gg h) i - (∫ v, sM v * (χ i v * TT h D s v)) - tgt V D i - ∫ v, sM v * (χ i v * (v 0 * (D v - Proj D v)))‖ₑ ≤
        C * (rt (ENNReal.ofReal (m5 h)) * rt (nn 0 (TT h D s) + nn 1 D + nn 0 s) + (nn 0 (TT h D s) + nn 1 D + nn 0 s) + rt (nn 0 s)) := by
  obtain ⟨Cs, hCs, εs, hεs, hsp⟩ := split_h H
  obtain ⟨Cm, hCm, hmg⟩ := mg_le
  have hgp := fun i => gam_pair (hL i).pg
  choose Cp hCp hgp using hgp
  set cp := ∑ i, Cp i with hcp
  have cpt : cp ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hCp i
  have cple : ∀ i, Cp i ≤ cp := fun i => Finset.single_le_sum (f := Cp) (fun _ _ => zero_le) (Finset.mem_univ i)
  set c₂ : ℝ≥0∞ := ∑ i : Fin 4, nn 0 (fun v => sM v * χ i v) with hc₂
  have hc : c₂ ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun i _ => (hL i).pg.nn 0).ne
  have hle : ∀ i : Fin 4, nn 0 (fun v => sM v * χ i v) ≤ c₂ := fun i =>
    Finset.single_le_sum (f := fun i : Fin 4 => nn 0 (fun v => sM v * χ i v)) (fun _ _ => zero_le) (Finset.mem_univ i)
  have pa3 : Pg 3 fun v => ang v ^ 3 := ⟨measurable_ang.pow_const 3, 1, fun v => by
    rw [one_mul, abs_of_pos (pow_pos (ang_pos v) 3)]⟩
  set c₃ : ℝ≥0∞ := nn 0 fun v => sM v * ang v ^ 3 with hc₃
  have hc3 : c₃ ≠ ⊤ := (pa3.nn 0).ne
  set Ck : ℝ≥0∞ := ENNReal.ofReal Cs * 4 with hCk
  have hCkt : Ck ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  set a₁ := rt (ENNReal.ofReal 10000 * c₃) * rt Ck with ha₁
  set a₂ := 2 * (rt cp * rt (ENNReal.ofReal Cs) * rt Ck) with ha₂
  set a₃ := rt cp * Ck with ha₃
  have t1 : a₁ ≠ ⊤ := ENNReal.mul_ne_top (rt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc3)) (rt_top hCkt)
  have t2 : a₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (rt_top cpt) (rt_top ENNReal.ofReal_ne_top)) (rt_top hCkt))
  have t3 : a₃ ≠ ⊤ := ENNReal.mul_ne_top (rt_top cpt) hCkt
  refine ⟨a₁ + a₂ + a₃ + rt c₂, ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨t1, t2⟩, t3⟩, rt_top hc⟩,
    min εs (1 / (150 * Cm)), by positivity, fun A h D s hA Hh HD Hs i => ?_⟩
  have hA0 := Hh.nonneg
  obtain ⟨-, m, k, hm, hk, ehk, eloc, eeq, bk, bm⟩ := hsp A h (hA.trans (min_le_left _ _)) Hh
  set K := nn 0 (TT h D s) + nn 1 D + nn 0 s with hK
  have bk' : nn 0 k ≤ Ck * K := by
    refine (nn_mono (by norm_num) k).trans (bk.trans ?_)
    rw [hCk, mul_assoc]
    exact mul_le_mul_right (ee_ni Hh HD Hs) _
  have bm' : nn 0 m ≤ ENNReal.ofReal Cs * ENNReal.ofReal (m5 h) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; exact bm
  -- the parameters are bounded by the moments
  have hm0 := m5_nonneg h
  set δ := Real.sqrt (m5 h) with hδ
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ1 : δ ≤ 1 / 50 := by
    rw [hδ, Real.sqrt_le_left (by norm_num)]
    have hA2 : Cm * A ≤ 1 / 150 := by
      have := hA.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hj : ∀ j, mg h j ^ 2 ≤ (1 / 150) ^ 2 := fun j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hmg A h Hh j).trans hA2) 2
    unfold m5
    linarith [hj 0, hj 1, hj 2, hj 3, hj 4]
  have hj : ∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ δ := by
    intro j hj
    refine Real.abs_le_sqrt ?_
    unfold m5
    have h0 := sq_nonneg (mg h 0)
    have h1 := sq_nonneg (mg h 1)
    have h2 := sq_nonneg (mg h 2)
    have h3 := sq_nonneg (mg h 3)
    have h4 := sq_nonneg (mg h 4)
    rcases five j hj with h | h | h | h | h <;> rw [h] <;> linarith
  obtain ⟨Kg, hKg⟩ := gg_pbd 7 Hh.pg
  obtain ⟨-, pU, -, pθ, -, -, -, -⟩ := par_general (F := gg h) (δ := δ) hKg (by norm_num) (by linarith)
      (by rw [gg_mom Hh.pg]; simpa using hj 0 (by decide)) (by rw [gg_mom Hh.pg]; simpa using hj 1 (by decide))
      (by rw [gg_mom Hh.pg]; simpa using hj 2 (by decide)) (by rw [gg_mom Hh.pg]; simpa using hj 3 (by decide))
      (by rw [gg_mom Hh.pg]; simpa using hj 4 (by decide))
  set T := TT h D s with hT
  have pT : Pg 1 T := ((pg_ee Hh).add (Hs.up (by norm_num))).sub (by simpa using (pg_co 0).mul HD)
  have pχ := (hL i).pg
  have pv0 := pg_co 0
  obtain ⟨C', hC', hk'⟩ := gam_le
  have r1 : Pg 1 (Gam m k) := ⟨measurable_Gam hm.meas hk.meas, C' * (Cs * A) * (Cs * A), fun v => by rw [pow_one]; exact hk' _ _ m k hm hk v⟩
  have r2 : Pg 1 (Gam k k) := ⟨measurable_Gam hk.meas hk.meas, C' * (Cs * A) * (Cs * A), fun v => by rw [pow_one]; exact hk' _ _ k k hk hk v⟩
  set U := meanV (gg h) with hU
  set θ := tempV (gg h) with hθ
  have hWc : ∀ v, |Wf U θ i v - zz i v| ≤ 20 * (5 * δ) * ang v ^ 3 :=
    Wf_close (by linarith) (fun i => (pU i).trans (by linarith)) pθ i
  have pWz : Pg 3 fun v => Wf U θ i v - zz i v := ⟨(Wf_meas U θ i).sub (zz_meas i), _, hWc⟩
  set Y₁ := ∫ v, sM v * (χ i v * T v) with hY₁
  set Y₂ := ∫ v, sM v * (χ i v * (v 0 * (D v - Proj D v))) with hY₂
  set X₃ := ∫ v, sM v * (χ i v * s v) with hX₃
  set X₄ := ∫ v, sM v * (χ i v * Gam m k v) with hX₄
  set X₆ := ∫ v, sM v * (χ i v * Gam k k v) with hX₆
  set X₅ := ∫ v, sM v * ((Wf U θ i v - zz i v) * k v) with hX₅
  have id1 : Fl (gg h) i = -(X₅ + ∫ v, sM v * (zz i v * k v)) := by
    have p1 : Pg 3 fun v => (Wf U θ i v - zz i v) * k v := by simpa using pWz.mul hk.pg
    have p2 : Pg 3 fun v => zz i v * k v := by simpa using (pg_zz i).mul hk.pg
    rw [hX₅, ← pg_add_int p1 p2]
    unfold Fl
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← eloc]
    ring
  have id2 := pairing (hL i) hk
  have pDP : Pg 2 fun v => D v - Proj D v := (HD.up (by norm_num)).sub (pg_Proj HD)
  have q1 : Pg 6 fun v => χ i v * T v := (pχ.mul pT).up (by norm_num)
  have q3 : Pg 6 fun v => χ i v * (v 0 * (D v - Proj D v)) := pχ.mul (pv0.mul pDP)
  have q4 : Pg 6 fun v => χ i v * (v 0 * Proj D v) := pχ.mul (pv0.mul (pg_Proj HD))
  have q5 : Pg 6 fun v => χ i v * s v := (pχ.mul Hs).up (by norm_num)
  have q6 : Pg 6 fun v => χ i v * Gam m k v := (pχ.mul r1).up (by norm_num)
  have q7 : Pg 6 fun v => χ i v * Gam k k v := (pχ.mul r2).up (by norm_num)
  have id3 : ∫ v, sM v * (χ i v * Lop k v) = Y₁ + (Y₂ + tgt V D i) - X₃ - (2 * X₄ + X₆) := by
    have e2 : 2 * X₄ = ∫ v, sM v * (2 * (χ i v * Gam m k v)) := by
      rw [hX₄, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [e2, ← ls_flux hL tab i HD, hY₁, hY₂, hX₃, hX₆, ← pg_add_int q3 q4, ← pg_add_int (q6.smul 2) q7, ← pg_add_int q1 (q3.add q4),
      ← pg_sub_int (q1.add (q3.add q4)) q5, ← pg_sub_int ((q1.add (q3.add q4)).sub q5) ((q6.smul 2).add q7)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    have h1 := eeq v
    have h2 : T v = ee h v + s v - v 0 * D v := rfl
    have h3 : Lop k v = T v + v 0 * D v - s v - (2 * Gam m k v + Gam k k v) := by rw [h2, h1]; unfold rr; ring
    rw [h3]
    ring
  have id : Fl (gg h) i - Y₁ - tgt V D i - Y₂ = -X₅ + (-(2 * X₄) + (-X₆ + -X₃)) := by linarith
  have b3 : ‖X₃‖ₑ ≤ rt c₂ * rt (nn 0 s) := by
    rw [← rt_mul]
    refine enorm_le_rt ?_
    have := csL (φ := fun v => sM v * χ i v) (measurable_sM.mul pχ.1) Hs.1
    simp only [mul_assoc] at this
    exact this.trans (mul_le_mul_left (hle i) _)
  have b4 : ‖X₄‖ₑ ≤ rt cp * rt (ENNReal.ofReal Cs) * rt Ck * (rt (ENNReal.ofReal (m5 h)) * rt K) := by
    refine (enorm_le_rt (hgp i m k hm.meas hk.meas)).trans ?_
    refine (rt_mono (mul_le_mul' (mul_le_mul' (cple i) bm') bk')).trans (le_of_eq ?_)
    rw [rt_mul, rt_mul, rt_mul, rt_mul]; ring
  have b6 : ‖X₆‖ₑ ≤ rt cp * Ck * K := by
    refine (enorm_le_rt (hgp i k k hk.meas hk.meas)).trans ?_
    refine (rt_mono (mul_le_mul' (mul_le_mul' (cple i) bk') bk')).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_two, rt_mul, sq_rt]; ring
  have b5 : ‖X₅‖ₑ ≤ a₁ * (rt (ENNReal.ofReal (m5 h)) * rt K) := by
    have h5 : ENNReal.ofReal (X₅ ^ 2) ≤ ENNReal.ofReal 10000 * c₃ * ENNReal.ofReal (m5 h) * (Ck * K) := by
      have := csL (φ := fun v => sM v * (Wf U θ i v - zz i v)) (measurable_sM.mul pWz.1) hk.meas
      simp only [mul_assoc] at this
      refine this.trans (mul_le_mul' ?_ bk')
      have hφ : nn 0 (fun v => sM v * (Wf U θ i v - zz i v)) ≤ ENNReal.ofReal ((20 * (5 * δ)) ^ 2) * c₃ := by
        rw [hc₃, ← nn_smul]
        refine nn_le fun v => ?_
        have h1 := sM_pos v
        have h2 := hWc v
        have h3 := ang_pos v
        have h4 : 0 ≤ 20 * (5 * δ) * (sM v * ang v ^ 3) := by positivity
        rw [abs_of_nonneg h4, abs_mul, abs_of_pos h1]
        calc _ ≤ sM v * (20 * (5 * δ) * ang v ^ 3) := by gcongr
          _ = _ := by ring
      refine hφ.trans (le_of_eq ?_)
      have e : (20 * (5 * δ)) ^ 2 = 10000 * m5 h := by
        have : δ ^ 2 = m5 h := Real.sq_sqrt hm0
        rw [← this]; ring
      rw [e, ENNReal.ofReal_mul (by norm_num)]; ring
    refine (enorm_le_rt h5).trans (le_of_eq ?_)
    rw [rt_mul, rt_mul, rt_mul Ck, ha₁]; ring
  rw [id]
  set M := rt (ENNReal.ofReal (m5 h)) * rt K with hM
  calc _ ≤ ‖X₅‖ₑ + (2 * ‖X₄‖ₑ + (‖X₆‖ₑ + ‖X₃‖ₑ)) := by
        refine (enorm_add_le _ _).trans (add_le_add (by rw [enorm_neg]) ((enorm_add_le _ _).trans (add_le_add ?_ ((enorm_add_le _ _).trans
          (by rw [enorm_neg, enorm_neg])))))
        rw [enorm_neg, enorm_mul]
        refine mul_le_mul_left (le_of_eq ?_) _
        rw [Real.enorm_eq_ofReal (by norm_num)]; simp
    _ ≤ a₁ * M + (2 * (rt cp * rt (ENNReal.ofReal Cs) * rt Ck * M) + (rt cp * Ck * K + rt c₂ * rt (nn 0 s))) := by gcongr
    _ = a₁ * M + a₂ * M + a₃ * K + rt c₂ * rt (nn 0 s) := by rw [ha₂, ha₃]; ring
    _ ≤ (a₁ + a₂ + a₃ + rt c₂) * M + (a₁ + a₂ + a₃ + rt c₂) * K + (a₁ + a₂ + a₃ + rt c₂) * rt (nn 0 s) := by
        refine add_le_add (add_le_add ?_ (mul_le_mul_left (le_add_self.trans le_self_add) _)) (mul_le_mul_left le_add_self _)
        rw [← add_mul]
        exact mul_le_mul_left (by rw [add_assoc (a₁ + a₂)]; exact le_self_add) _
    _ = _ := by ring

end DiffusionWaves.FB.GL
