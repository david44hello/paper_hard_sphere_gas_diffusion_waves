-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes in terms of the derivatives: the main estimate for a function of the velocity
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

lemma LS.pg {ζ χ : Vec3 → ℝ} (h : LS ζ χ) : Pg 3 χ := by
  obtain ⟨K, hK⟩ := h.gr
  exact ⟨hK.meas, K, fun v => by rw [← rp3]; exact hK.bd v⟩

lemma pg_zz (i : Fin 4) : Pg 3 (zz i) := ⟨zz_meas i, 3, zz_bd i⟩

lemma pg_add_int {k : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg k g) :
    ∫ v, sM v * (f v + g v) = (∫ v, sM v * f v) + ∫ v, sM v * g v := by
  rw [← integral_add hf.int hg.int]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma pg_sub_int {k : ℕ} {f g : Vec3 → ℝ} (hf : Pg k f) (hg : Pg k g) :
    ∫ v, sM v * (f v - g v) = (∫ v, sM v * f v) - ∫ v, sM v * g v := by
  rw [← integral_sub hf.int hg.int]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

/-- The pairing of a solution with a function of the null space is zero. -/
lemma ls_proj {ζ χ : Vec3 → ℝ} (h : LS ζ χ) {k : ℕ} {T : Vec3 → ℝ} (hT : Pg k T) : ∫ v, sM v * (χ v * Proj T v) = 0 := by
  obtain ⟨K, hK⟩ := h.gr
  rw [← orth_inv (by norm_num) hK h.orth (mg T 0 - 3 * pd T) ![mg T 1, mg T 2, mg T 3] (pd T)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Proj_eq hT, ← sM_sq]
  ring

/-- The pairing with `v₁` times a function of the null space. -/
lemma ls_flux {V : FluidPar} {χ : Fin 4 → Vec3 → ℝ} (hL : ∀ i, LS (zz i) (χ i))
    (tab : ∀ i j, avg (fun v => χ i v * zz j v) = if i = j then ![V.μ₁, V.μ₂, V.μ₂, 5 / 2 * V.α] i else 0) (i : Fin 4) {k : ℕ}
    {D : Vec3 → ℝ} (hD : Pg k D) : ∫ v, sM v * (χ i v * (v 0 * Proj D v)) = tgt V D i := by
  obtain ⟨K, hK⟩ := (hL i).gr
  set d := pd D with hd
  have o := orth_inv (by norm_num) hK (hL i).orth 0 ![mg D 0 - 3 * d + 5 * d, 0, 0] (mg D 1 / 3)
  have gz : ∀ j, Gr 3 3 (zz j) := fun j => ⟨zz_meas j, fun v => by rw [rp3]; exact zz_bd j v⟩
  have g : ∀ j (c : ℝ), Gr (3 + 3) (|c| * (K * 3)) fun v => c * (χ i v * zz j v) := fun j c => (hK.mul (gz j)).smul c
  have go : Gr (3 + 3) _ fun v => χ i v * LinInv.inv 0 ![mg D 0 - 3 * d + 5 * d, 0, 0] (mg D 1 / 3) v :=
    (hK.mul (gr_inv _ _ _)).up (by norm_num)
  have e : ∫ v, sM v * (χ i v * (v 0 * Proj D v)) = avg fun v => χ i v * LinInv.inv 0 ![mg D 0 - 3 * d + 5 * d, 0, 0] (mg D 1 / 3) v +
      (mg D 1 * (χ i v * zz 0 v) + (mg D 2 * (χ i v * zz 1 v) + (mg D 3 * (χ i v * zz 2 v) + 2 * d * (χ i v * zz 3 v)))) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have z0 : zz 0 v = v 0 ^ 2 - ‖v‖ ^ 2 / 3 := rfl
    have z1 : zz 1 v = v 0 * v 1 := rfl
    have z2 : zz 2 v = v 0 * v 2 := rfl
    have z3 : zz 3 v = v 0 * (‖v‖ ^ 2 - 5) / 2 := rfl
    simp only [Proj_eq hD, ← sM_sq, z0, z1, z2, z3, ← hd]
    simp only [LinInv.inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, avg_add go ((g 0 _).add ((g 1 _).add ((g 2 _).add (g 3 _)))) (by norm_num) (by norm_num), o,
    avg_add (g 0 _) ((g 1 _).add ((g 2 _).add (g 3 _))) (by norm_num) (by norm_num),
    avg_add (g 1 _) ((g 2 _).add (g 3 _)) (by norm_num) (by norm_num), avg_add (g 2 _) (g 3 _) (by norm_num) (by norm_num), avg_smul,
    avg_smul, avg_smul, avg_smul, tab, tab, tab, tab]
  fin_cases i <;> simp [tgt, hd, pd] <;> ring

/-- **The main estimate at a point.** -/
theorem vel_main (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ε > (0 : ℝ), ∀ (A : ℝ) (h D s : Vec3 → ℝ),
    A ≤ ε → Dc A h → Pg 0 D → Pg 0 s →
    (∀ i : Fin 4, ENNReal.ofReal ((Fl (gg h) i - tgt V D i) ^ 2) ≤ C * (nn 0 (fun v => TT h D s v - Proj (TT h D s) v) +
      nn 0 (fun v => D v - Proj D v) + nn 0 s + ENNReal.ofReal (A ^ 2) * nn 1 D)) ∧
    nn 0 h ≤ C * (nn 0 (fun v => TT h D s v - Proj (TT h D s) v) + nn 1 D + nn 0 s + ENNReal.ofReal (m5 h)) := by
  obtain ⟨χ, hL, tab⟩ := lin_table H hV
  obtain ⟨Cs, hCs, εs, hεs, hsp⟩ := split_h H
  obtain ⟨Ct, hCt, htt⟩ := TT_nn
  obtain ⟨Cr, hCr, hrr⟩ := rr_ni
  set c₂ : ℝ≥0∞ := ∑ i : Fin 4, (nn 0 (fun v => sM v * χ i v) + nn 0 (fun v => sM v * (χ i v * v 0)) + nn 1 (fun v => sM v * χ i v)) with hc₂
  have hc : c₂ ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨(hL i).pg.nn 0,
    ((hL i).pg.mul (pg_co 0)).nn 0⟩, (hL i).pg.nn 1⟩).ne
  have hle : ∀ i : Fin 4, nn 0 (fun v => sM v * χ i v) ≤ c₂ ∧ nn 0 (fun v => sM v * (χ i v * v 0)) ≤ c₂ ∧
      nn 1 (fun v => sM v * χ i v) ≤ c₂ := fun i => by
    have := Finset.single_le_sum (f := fun i : Fin 4 => nn 0 (fun v => sM v * χ i v) + nn 0 (fun v => sM v * (χ i v * v 0)) +
      nn 1 (fun v => sM v * χ i v)) (fun _ _ => zero_le) (Finset.mem_univ i)
    exact ⟨(le_self_add.trans le_self_add).trans this, (le_add_self.trans le_self_add).trans this, le_add_self.trans this⟩
  have pa3 : Pg 3 fun v => ang v ^ 3 := ⟨measurable_ang.pow_const 3, 1, fun v => by
    rw [one_mul, abs_of_pos (pow_pos (ang_pos v) 3)]⟩
  set c₃ : ℝ≥0∞ := nn 0 fun v => sM v * ang v ^ 3 with hc₃
  have hc3 : c₃ ≠ ⊤ := (pa3.nn 0).ne
  set Ck : ℝ≥0∞ := ENNReal.ofReal Cs * (2 * Ct + 4) with hCk
  have hCkt : Ck ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hCt, by norm_num⟩)
  set C₁ : ℝ≥0∞ := (c₂ * ENNReal.ofReal (Cr * Cs ^ 2) + ENNReal.ofReal ((20 * Cs) ^ 2) * c₃) * Ck with hC₁
  have hC₁t : C₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc3⟩) hCkt
  set C : ℝ≥0∞ := 5 * (c₂ + C₁) + (2 * ENNReal.ofReal Cs + 2 * Ck) with hC
  have hCt' : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hc, hC₁t⟩),
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hCkt⟩⟩
  refine ⟨C, hCt', min εs 1, by positivity, fun A h D s hA Hh HD Hs => ?_⟩
  have hA0 := Hh.nonneg
  have hCs0 : 0 < Cs := by linarith
  have hA1 : A ≤ 1 := hA.trans (min_le_right _ _)
  obtain ⟨⟨pU, pUi, pθ, pC, pd1, pθ1⟩, m, k, hm, hk, ehk, eloc, eeq, bk, bm⟩ := hsp A h (hA.trans (min_le_left _ _)) Hh
  set T := TT h D s with hT
  have pT : Pg 1 T := ((pg_ee Hh).add (Hs.up (by norm_num))).sub (by simpa using (pg_co 0).mul HD)
  have pTP : Pg 2 fun v => T v - Proj T v := (pT.up (by norm_num)).sub (pg_Proj pT)
  have pDP : Pg 2 fun v => D v - Proj D v := (HD.up (by norm_num)).sub (pg_Proj HD)
  set a₁ := nn 0 (fun v => T v - Proj T v) with ha₁
  set a₂ := nn 0 (fun v => D v - Proj D v) with ha₂
  set a₃ := nn 0 s with ha₃
  set a₄ := nn 1 D with ha₄
  have hDD : nn 0 D ≤ a₄ := nn_mono (by norm_num) D
  -- the bound for `k`
  have hee : ni (ee h) ≤ (2 * Ct + 4) * (a₁ + a₄ + a₃) := by
    have pv : Pg 1 fun v => v 0 * D v := by simpa using (pg_co 0).mul HD
    have e : ee h = fun v => T v + (v 0 * D v + (-1) * s v) := by funext v; simp only [hT, TT]; ring
    have n1 := ni_add (f := T) (g := fun v => v 0 * D v + (-1) * s v) pT.1 (pv.1.add (Hs.1.const_mul _))
    have n2 := ni_add (f := fun v => v 0 * D v) (g := fun v => (-1) * s v) pv.1 (Hs.1.const_mul _)
    have n3 : ni (fun v => v 0 * D v) ≤ a₄ := by
      refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
      have h0 := ang_pos v
      have h1 : |v 0 / ang v| ≤ 1 := by rw [abs_div, abs_of_pos h0, div_le_one h0]; exact co_le v 0
      have h2 : (v 0 / ang v) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
      calc _ = ang v ^ 1 * ((v 0 / ang v) ^ 2 * D v ^ 2) := by ring
        _ ≤ ang v ^ 1 * (1 * D v ^ 2) := by gcongr
        _ = _ := by ring
    have n4 : ni (fun v => (-1) * s v) ≤ a₃ := by
      rw [ni_smul]
      simpa using ni_le s
    rw [← e] at n1
    calc _ ≤ _ := n1
      _ ≤ 2 * nn 0 T + 2 * (2 * a₄ + 2 * a₃) := by gcongr; exacts [ni_le T, n2.trans (by gcongr)]
      _ ≤ 2 * (Ct * (a₁ + a₄ + a₃)) + 4 * (a₁ + a₄ + a₃) := by
          refine add_le_add (mul_le_mul_right (((htt A h D s Hh HD Hs).2).trans (by gcongr)) _) ?_
          calc 2 * (2 * a₄ + 2 * a₃) = 4 * (a₄ + a₃) := by ring
            _ ≤ _ := by gcongr; exact le_add_self
      _ = _ := by ring
  have hkk : nn 1 k ≤ Ck * (a₁ + a₄ + a₃) := by
    refine bk.trans ((mul_le_mul_right hee _).trans (le_of_eq ?_))
    rw [hCk]; ring
  constructor
  · intro i
    -- the identity
    have pχ := (hL i).pg
    have pv0 := pg_co 0
    have pr : Pg 1 (rr m k) := by
      obtain ⟨C', hC', hk'⟩ := gam_le
      have p1 : Pg 1 (Gam m k) := ⟨measurable_Gam hm.meas hk.meas, C' * (Cs * A) * (Cs * A), fun v => by rw [pow_one]; exact hk' _ _ m k hm hk v⟩
      have p2 : Pg 1 (Gam k k) := ⟨measurable_Gam hk.meas hk.meas, C' * (Cs * A) * (Cs * A), fun v => by rw [pow_one]; exact hk' _ _ k k hk hk v⟩
      exact (p1.smul 2).add p2
    set U := meanV (gg h) with hU
    set θ := tempV (gg h) with hθ
    have pWz : Pg 3 fun v => Wf U θ i v - zz i v := ⟨(Wf_meas U θ i).sub (zz_meas i), 20 * (Cs * A), Wf_close pC pUi pθ i⟩
    set X₁ := ∫ v, sM v * (χ i v * (T v - Proj T v)) with hX₁
    set X₂ := ∫ v, sM v * (χ i v * (v 0 * (D v - Proj D v))) with hX₂
    set X₃ := ∫ v, sM v * (χ i v * s v) with hX₃
    set X₄ := ∫ v, sM v * (χ i v * rr m k v) with hX₄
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
    have q1 : Pg 5 fun v => χ i v * (T v - Proj T v) := pχ.mul pTP
    have q2 : Pg 5 fun v => χ i v * Proj T v := pχ.mul (pg_Proj pT)
    have q3 : Pg 6 fun v => χ i v * (v 0 * (D v - Proj D v)) := pχ.mul (pv0.mul pDP)
    have q4 : Pg 6 fun v => χ i v * (v 0 * Proj D v) := pχ.mul (pv0.mul (pg_Proj HD))
    have q5 : Pg 3 fun v => χ i v * s v := by simpa using pχ.mul Hs
    have q6 : Pg 4 fun v => χ i v * rr m k v := pχ.mul pr
    have id3 : ∫ v, sM v * (χ i v * Lop k v) = X₁ + 0 + (X₂ + tgt V D i) - X₃ - X₄ := by
      rw [← ls_proj (hL i) pT, ← ls_flux hL tab i HD, hX₁, hX₂, hX₃, hX₄, ← pg_add_int q1 q2, ← pg_add_int q3 q4,
        ← pg_add_int ((q1.add q2).up (show 5 ≤ 6 by norm_num)) (q3.add q4),
        ← pg_sub_int (((q1.add q2).up (show 5 ≤ 6 by norm_num)).add (q3.add q4)) (q5.up (by norm_num)),
        ← pg_sub_int ((((q1.add q2).up (show 5 ≤ 6 by norm_num)).add (q3.add q4)).sub (q5.up (by norm_num))) (q6.up (by norm_num))]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      have h1 := eeq v
      have h2 : T v = ee h v + s v - v 0 * D v := rfl
      have h3 : Lop k v = T v + v 0 * D v - s v - rr m k v := by rw [h2, h1]; ring
      rw [h3]
      ring
    have id : Fl (gg h) i - tgt V D i = X₁ + X₂ + -X₃ + -X₄ + -X₅ := by linarith
    -- the five bounds
    have b1 : ENNReal.ofReal (X₁ ^ 2) ≤ c₂ * a₁ := by
      have := csL (φ := fun v => sM v * χ i v) (measurable_sM.mul pχ.1) pTP.1
      simp only [mul_assoc] at this
      exact this.trans (mul_le_mul_left (hle i).1 _)
    have b2 : ENNReal.ofReal (X₂ ^ 2) ≤ c₂ * a₂ := by
      have := csL (φ := fun v => sM v * (χ i v * v 0)) (measurable_sM.mul (pχ.1.mul pv0.1)) pDP.1
      have e : (fun v => sM v * (χ i v * v 0) * (D v - Proj D v)) = fun v => sM v * (χ i v * (v 0 * (D v - Proj D v))) := by
        funext v; ring
      rw [e] at this
      exact this.trans (mul_le_mul_left (hle i).2.1 _)
    have b3 : ENNReal.ofReal ((-X₃) ^ 2) ≤ c₂ * a₃ := by
      rw [neg_sq]
      have := csL (φ := fun v => sM v * χ i v) (measurable_sM.mul pχ.1) Hs.1
      simp only [mul_assoc] at this
      exact this.trans (mul_le_mul_left (hle i).1 _)
    have hAe : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (c * A ^ 2) = ENNReal.ofReal c * ENNReal.ofReal (A ^ 2) := fun c hc => ENNReal.ofReal_mul hc
    have b4 : ENNReal.ofReal ((-X₄) ^ 2) ≤ c₂ * ENNReal.ofReal (Cr * Cs ^ 2) * ENNReal.ofReal (A ^ 2) * nn 1 k := by
      rw [neg_sq]
      have := csW (φ := fun v => sM v * χ i v) (measurable_sM.mul pχ.1) pr.1
      simp only [mul_assoc] at this
      refine this.trans ?_
      calc _ ≤ c₂ * (ENNReal.ofReal (Cr * (Cs * A) ^ 2) * nn 1 k) := mul_le_mul' (hle i).2.2 (hrr (Cs * A) m k hm hk)
        _ = _ := by rw [show Cr * (Cs * A) ^ 2 = Cr * Cs ^ 2 * A ^ 2 by ring, hAe _ (by positivity)]; ring
    have b5 : ENNReal.ofReal ((-X₅) ^ 2) ≤ ENNReal.ofReal ((20 * Cs) ^ 2) * c₃ * ENNReal.ofReal (A ^ 2) * nn 1 k := by
      rw [neg_sq]
      have := csL (φ := fun v => sM v * (Wf U θ i v - zz i v)) (measurable_sM.mul pWz.1) hk.meas
      simp only [mul_assoc] at this
      refine this.trans ?_
      have hφ : nn 0 (fun v => sM v * (Wf U θ i v - zz i v)) ≤ ENNReal.ofReal ((20 * (Cs * A)) ^ 2) * c₃ := by
        rw [hc₃, ← nn_smul]
        refine nn_le fun v => ?_
        have h1 := sM_pos v
        have h2 := Wf_close pC pUi pθ i v
        have h3 := ang_pos v
        have h4 : 0 ≤ 20 * (Cs * A) * (sM v * ang v ^ 3) := by positivity
        rw [abs_of_nonneg h4, abs_mul, abs_of_pos h1]
        calc _ ≤ sM v * (20 * (Cs * A) * ang v ^ 3) := by gcongr
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal ((20 * (Cs * A)) ^ 2) * c₃ * nn 1 k := mul_le_mul' hφ (nn_mono (by norm_num) k)
        _ = _ := by rw [show (20 * (Cs * A)) ^ 2 = (20 * Cs) ^ 2 * A ^ 2 by ring, hAe _ (by positivity)]; ring
    have hA2 : ENNReal.ofReal (A ^ 2) ≤ 1 := by rw [ENNReal.ofReal_le_one]; exact pow_le_one₀ hA0 hA1
    set α := ENNReal.ofReal (A ^ 2) with hα
    have b45 : c₂ * ENNReal.ofReal (Cr * Cs ^ 2) * α * nn 1 k + ENNReal.ofReal ((20 * Cs) ^ 2) * c₃ * α * nn 1 k ≤
        C₁ * (a₁ + a₂ + a₃ + α * a₄) := by
      calc _ = (c₂ * ENNReal.ofReal (Cr * Cs ^ 2) + ENNReal.ofReal ((20 * Cs) ^ 2) * c₃) * (α * nn 1 k) := by ring
        _ ≤ (c₂ * ENNReal.ofReal (Cr * Cs ^ 2) + ENNReal.ofReal ((20 * Cs) ^ 2) * c₃) * (α * (Ck * (a₁ + a₄ + a₃))) := by gcongr
        _ = C₁ * (α * a₁ + α * a₄ + α * a₃) := by rw [hC₁]; ring
        _ ≤ C₁ * (1 * a₁ + α * a₄ + 1 * a₃ + a₂) := mul_le_mul_right ((add_le_add (add_le_add (mul_le_mul_left hA2 _) le_rfl)
            (mul_le_mul_left hA2 _)).trans le_self_add) _
        _ = _ := by ring
    rw [id]
    calc _ ≤ _ := sq5 _ _ _ _ _
      _ ≤ 5 * (c₂ * a₁ + c₂ * a₂ + c₂ * a₃ + c₂ * ENNReal.ofReal (Cr * Cs ^ 2) * α * nn 1 k +
          ENNReal.ofReal ((20 * Cs) ^ 2) * c₃ * α * nn 1 k) := by gcongr
      _ = 5 * (c₂ * (a₁ + a₂ + a₃) + (c₂ * ENNReal.ofReal (Cr * Cs ^ 2) * α * nn 1 k + ENNReal.ofReal ((20 * Cs) ^ 2) * c₃ * α * nn 1 k)) := by
          ring
      _ ≤ 5 * (c₂ * (a₁ + a₂ + a₃ + α * a₄) + C₁ * (a₁ + a₂ + a₃ + α * a₄)) := by
          exact mul_le_mul_right (add_le_add (mul_le_mul_right le_self_add _) b45) _
      _ = 5 * (c₂ + C₁) * (a₁ + a₂ + a₃ + α * a₄) := by ring
      _ ≤ C * (a₁ + a₂ + a₃ + α * a₄) := mul_le_mul_left le_self_add _
  · have e : h = fun v => m v + k v := funext ehk
    have n1 := nn_add 0 hm.meas hk.meas
    rw [← e] at n1
    have bm' : nn 0 m ≤ ENNReal.ofReal Cs * ENNReal.ofReal (m5 h) := by
      rw [← ENNReal.ofReal_mul (by linarith)]; exact bm
    calc nn 0 h ≤ 2 * nn 0 m + 2 * nn 0 k := n1
      _ ≤ 2 * (ENNReal.ofReal Cs * ENNReal.ofReal (m5 h)) + 2 * (Ck * (a₁ + a₄ + a₃)) := by
          gcongr; exact (nn_mono (by norm_num) k).trans hkk
      _ = 2 * ENNReal.ofReal Cs * ENNReal.ofReal (m5 h) + 2 * Ck * (a₁ + a₄ + a₃) := by ring
      _ ≤ (2 * ENNReal.ofReal Cs + 2 * Ck) * ENNReal.ofReal (m5 h) + (2 * ENNReal.ofReal Cs + 2 * Ck) * (a₁ + a₄ + a₃) :=
          add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
      _ = (2 * ENNReal.ofReal Cs + 2 * Ck) * (a₁ + a₄ + a₃ + ENNReal.ofReal (m5 h)) := by ring
      _ ≤ _ := mul_le_mul_left le_add_self _

end DiffusionWaves.FB
