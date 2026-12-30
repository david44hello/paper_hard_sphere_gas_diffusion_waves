-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxCol

public import DiffusionWaves.Kinetic.SplittingAuxSchur

import Mathlib.Tactic

@[expose] public section

/-! # The collision operator with one factor of the size `⟨v⟩^{-p}` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A bound for `2 |Q(g, g')|` with `|g'| ≤ ⟨v⟩^{-p}` and `G = |g|`. -/
noncomputable def QT (p : ℝ) (G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ :=
  2 * QE (wE p) G v + (G v * nE (wE p) v + wE p v * nE G v)

lemma QT_mono (p : ℝ) {F G : Vec3 → ℝ≥0∞} (h : ∀ w, F w ≤ G w) (v : Vec3) : QT p F v ≤ QT p G v := by
  unfold QT
  gcongr
  · exact QE_mono (fun _ => le_rfl) h v
  · exact h v
  · exact nE_mono h v

lemma QE_const {c : ℝ≥0∞} (hc : c ≠ ⊤) (F G : Vec3 → ℝ≥0∞) (v : Vec3) : QE F (fun w => c * G w) v = c * QE F G v := by
  rw [mul_QE hc]
  unfold QE
  exact lintegral_congr fun w => lintegral_congr fun σ => by ring

lemma nE_const {c : ℝ≥0∞} (hc : c ≠ ⊤) (G : Vec3 → ℝ≥0∞) (v : Vec3) : nE (fun w => c * G w) v = c * nE G v := by
  unfold nE
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun w => by ring

lemma QT_const (p : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (G : Vec3 → ℝ≥0∞) (v : Vec3) : QT p (fun w => c * G w) v = c * QT p G v := by
  unfold QT; rw [QE_const hc, nE_const hc]; ring

lemma QT_row (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, QT p (wE p) v ≤ ENNReal.ofReal (C * (nuM v * wt p v)) := by
  obtain ⟨C, hC, h⟩ := tail_bounds H hp
  have hn := nu0_pos
  refine ⟨4 * C / nu0, by positivity, fun v => ?_⟩
  have hw := wt_pos p v
  have ha := ang_pos v
  calc QT p (wE p) v ≤ 2 * ENNReal.ofReal (C * (ang v * wt p v)) + (wE p v * ENNReal.ofReal (C * ang v) + wE p v * ENNReal.ofReal (C * ang v)) := by
        unfold QT
        gcongr
        · exact (h v).1
        · exact (h v).2
        · exact (h v).2
    _ = ENNReal.ofReal (4 * C * (ang v * wt p v)) := by
        unfold wE
        rw [← ENNReal.ofReal_mul hw.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : 4 * C * (ang v * wt p v) = 4 * C / nu0 * ((nu0 * ang v) * wt p v) := by field_simp
        rw [h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nu0_ang v) hw.le) (by positivity)

lemma QE_weak {F G φ : Vec3 → ℝ≥0∞} (hF' : Measurable F) (hG : Measurable G) (hφ : Measurable φ) (hφt : ∀ v, φ v ≠ ⊤) :
    (∫⁻ v, φ v * QE F G v) = ∫⁻ v, ∫⁻ w, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (φ (vPost v w σ.1) * (F v * G w)) ∂sphereProb := by
  have hF : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => φ q.1.1 * (F q.2.1 * G q.2.2) :=
    (hφ.comp measurable_fst.fst).mul ((hF'.comp measurable_snd.fst).mul (hG.comp measurable_snd.snd))
  have h := collision_exchange_lintegral (fun v _ v' w' => φ v * (F v' * G w')) hF
  rw [← h]
  exact lintegral_congr fun v => mul_QE (hφt v) F G v

/-- `∫ ⟨v⟩^{3-p} dv` is finite for `p > 6`. -/
lemma tail_int {p : ℝ} (hp : 6 < p) : ∃ I : ℝ, 0 < I ∧ (∫⁻ v, ENNReal.ofReal (ang v ^ 3) * wE p v) ≤ ENNReal.ofReal I := by
  have hlt := lintegral_ang_rpow_neg_lt_top (by linarith : 3 < p - 3)
  refine ⟨(∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))).toReal + 1, by positivity, ?_⟩
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hlt.ne]
  refine le_add_right (le_of_eq (lintegral_congr fun v => ?_))
  unfold wE wt
  rw [← ENNReal.ofReal_mul (by have := ang_pos v; positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_add (ang_pos v)]; congr 1; push_cast; ring

lemma sq_add2 (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  norm_num at h
  exact h

lemma sq_add3 (x y z : ℝ≥0∞) : (2 * x + (y + z)) ^ 2 ≤ 12 * (x ^ 2 + (y ^ 2 + z ^ 2)) := by
  have h1 := sq_add2
  calc (2 * x + (y + z)) ^ 2 ≤ 2 * ((2 * x) ^ 2 + (y + z) ^ 2) := h1 _ _
    _ ≤ 2 * ((2 * x) ^ 2 + 2 * (y ^ 2 + z ^ 2)) := by gcongr; exact h1 _ _
    _ = 8 * x ^ 2 + 4 * (y ^ 2 + z ^ 2) := by ring
    _ ≤ 12 * x ^ 2 + 12 * (y ^ 2 + z ^ 2) := by gcongr <;> norm_num
    _ = _ := by ring

/-- The first term in square mean. -/
lemma QE_sq (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * QE (wE p) G v ^ 2) ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2 := by
  obtain ⟨C, hC, h⟩ := tail_bounds H hp
  obtain ⟨I, hI, hI'⟩ := tail_int hp
  have hn := nu0_pos
  have hang := measurable_ang
  have hwm := wE_meas p
  have hnm := nuM_meas
  refine ⟨C / nu0 * (4 * I / nu0), by positivity, fun G hG => ?_⟩
  have hFm : Measurable fun w => (wE p w)⁻¹ * G w ^ 2 := by fun_prop
  have hpow : ∀ v, ang v ^ (p + 2) = ang v ^ p * ang v ^ 2 := fun v => by
    rw [Real.rpow_add (ang_pos v)]; norm_cast
  -- the Cauchy--Schwarz inequality for the gain term
  have hcs : ∀ v, QE (wE p) G v ^ 2 ≤ QE (wE p) (wE p) v * QE (wE p) (fun w => (wE p w)⁻¹ * G w ^ 2) v := fun v => by
    have hv : Measurable fun q : Vec3 × Sphere2 => vPost v q.1 q.2.1 := by unfold vPost; fun_prop
    have hw : Measurable fun q : Vec3 × Sphere2 => wPost v q.1 q.2.1 := by unfold wPost; fun_prop
    have hk : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖ * wE p (vPost v q.1 q.2.1) :=
      (by fun_prop : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖).mul (hwm.comp hv)
    have h1 := cs_weight (μ := volume.prod sphereProb) hk (hwm.comp hw) (hG.comp hw) (fun q => wE_ne_zero p _) (fun q => wE_ne_top p _)
    have hq : ∀ {F : Vec3 → ℝ≥0∞}, Measurable F → (∫⁻ q : Vec3 × Sphere2, ENNReal.ofReal ‖v - q.1‖ * wE p (vPost v q.1 q.2.1) *
        F (wPost v q.1 q.2.1) ∂(volume.prod sphereProb)) = QE (wE p) F v := fun {F} hF => by
      have hm : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖ * wE p (vPost v q.1 q.2.1) *
        F (wPost v q.1 q.2.1) := hk.mul (hF.comp hw)
      rw [lintegral_prod _ hm.aemeasurable]
      unfold QE
      exact lintegral_congr fun w => lintegral_congr fun σ => by ring
    have h2 := hq hG
    have h3 := hq hwm
    have h4 := hq hFm
    simp only [Function.comp_def] at h1
    rw [h2, h3, h4] at h1
    exact h1
  calc _ ≤ ∫⁻ v, ENNReal.ofReal (C / nu0) * (ENNReal.ofReal (ang v ^ 2) * QE (wE p) (fun w => (wE p w)⁻¹ * G w ^ 2) v) := by
        refine lintegral_mono fun v => ?_
        have hw := wt_pos p v
        have ha := ang_pos v
        have hnv := nuM_pos v
        calc _ ≤ ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) *
              (ENNReal.ofReal (C * (ang v * wt p v)) * QE (wE p) (fun w => (wE p w)⁻¹ * G w ^ 2) v) := by
              gcongr
              exact (hcs v).trans (mul_le_mul_left (h v).1 _)
          _ ≤ _ := by
              rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal (C / nu0)), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              rw [hpow]
              calc (nuM v)⁻¹ * (ang v ^ p * ang v ^ 2) * (C * (ang v * wt p v)) =
                    C * (((nuM v)⁻¹ * ang v) * (ang v ^ p * wt p v) * ang v ^ 2) := by ring
                _ ≤ C * (nu0⁻¹ * 1 * ang v ^ 2) := by
                    rw [wt_cancel]
                    gcongr
                    rw [inv_mul_le_iff₀ hnv, ← div_eq_mul_inv, le_div_iff₀ hn]
                    linarith [nu0_ang v]
                _ = _ := by ring
    _ = ENNReal.ofReal (C / nu0) * ∫⁻ v, ENNReal.ofReal (ang v ^ 2) * QE (wE p) (fun w => (wE p w)⁻¹ * G w ^ 2) v :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C / nu0) * (ENNReal.ofReal (4 * I / nu0) * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2) := by
        refine mul_le_mul_right ?_ _
        rw [QE_weak hwm hFm (by fun_prop) (fun v => ENNReal.ofReal_ne_top)]
        calc _ ≤ ∫⁻ v, ∫⁻ w, ENNReal.ofReal 4 * ((ENNReal.ofReal (ang v ^ 3) * wE p v) * (ENNReal.ofReal (ang w ^ 3) * ((wE p w)⁻¹ * G w ^ 2))) := by
              refine lintegral_mono fun v => lintegral_mono fun w => ?_
              have hv := one_le_ang v
              have hw := one_le_ang w
              have hb : ∀ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (ENNReal.ofReal (ang (vPost v w σ.1) ^ 2) * (wE p v * ((wE p w)⁻¹ * G w ^ 2))) ≤
                  ENNReal.ofReal (4 * (ang v ^ 3 * ang w ^ 3)) * (wE p v * ((wE p w)⁻¹ * G w ^ 2)) := fun σ => by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
                refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
                have h1 : ang (vPost v w σ.1) ^ 2 ≤ 2 * (ang v ^ 2 * ang w ^ 2) := by
                  have h2 := ang_post v w σ
                  have h3 := sq_nonneg (ang (wPost v w σ.1))
                  have hv2 : 1 ≤ ang v ^ 2 := one_le_pow₀ hv
                  have hw2 : 1 ≤ ang w ^ 2 := one_le_pow₀ hw
                  nlinarith
                calc _ ≤ (2 * ang v * ang w) * (2 * (ang v ^ 2 * ang w ^ 2)) :=
                      mul_le_mul (norm_sub_le_ang v w) h1 (sq_nonneg _) (by positivity)
                  _ = _ := by ring
              refine (lintegral_mono hb).trans (le_of_eq ?_)
              rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
              ring
          _ = ENNReal.ofReal 4 * ((∫⁻ v, ENNReal.ofReal (ang v ^ 3) * wE p v) * ∫⁻ w, ENNReal.ofReal (ang w ^ 3) * ((wE p w)⁻¹ * G w ^ 2)) := by
              rw [← lintegral_mul_const _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
              refine lintegral_congr fun v => ?_
              rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
          _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal I * (ENNReal.ofReal nu0⁻¹ * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2)) := by
              gcongr
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun w => ?_
              have hw := ang_pos w
              have hnw := nuM_pos w
              rw [ofReal_wt_inv, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              rw [hpow]
              calc ang w ^ 3 * ang w ^ p = nu0⁻¹ * (nu0 * ang w) * (ang w ^ p * ang w ^ 2) := by field_simp
                _ ≤ nu0⁻¹ * nuM w * (ang w ^ p * ang w ^ 2) := by gcongr; exact nu0_ang w
                _ = _ := by ring
          _ = _ := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
              congr 2
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- The third term in square mean. -/
lemma nE_sq (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (wE p v * nE G v) ^ 2) ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2 := by
  obtain ⟨C, hC, h⟩ := tail_bounds H hp
  obtain ⟨I, hI, hI'⟩ := tail_int hp
  have hn := nu0_pos
  have hang := measurable_ang
  have hwm := wE_meas p
  have hnm := nuM_meas
  refine ⟨2 * C / nu0 * I * nu0⁻¹, by positivity, fun G hG => ?_⟩
  set F : Vec3 → ℝ≥0∞ := fun w => (wE p w)⁻¹ * G w ^ 2 with hF
  have hFm : Measurable F := by unfold F; fun_prop
  have hpow : ∀ v, ang v ^ (p + 2) = ang v ^ p * ang v ^ 2 := fun v => by
    rw [Real.rpow_add (ang_pos v)]; norm_cast
  have hcs : ∀ v, nE G v ^ 2 ≤ nE (wE p) v * nE F v := fun v =>
    cs_weight (μ := volume) (by fun_prop) hwm hG (wE_ne_zero p) (wE_ne_top p)
  have hnF : ∀ v, nE F v ≤ ENNReal.ofReal (2 * ang v) * ∫⁻ w, ENNReal.ofReal (ang w) * F w := fun v => by
    unfold nE
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    calc ENNReal.ofReal ‖v - w‖ * F w ≤ ENNReal.ofReal (2 * ang v * ang w) * F w :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_sub_le_ang v w)) _
      _ = _ := by rw [ENNReal.ofReal_mul (by have := ang_pos v; positivity), mul_assoc]
  calc _ ≤ ∫⁻ v, ENNReal.ofReal (2 * C / nu0) * ((ENNReal.ofReal (ang v ^ 3) * wE p v) * ∫⁻ w, ENNReal.ofReal (ang w) * F w) := by
        refine lintegral_mono fun v => ?_
        have hw := wt_pos p v
        have ha := ang_pos v
        have hnv := nuM_pos v
        calc _ ≤ ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (wE p v ^ 2 *
              (ENNReal.ofReal (C * ang v) * (ENNReal.ofReal (2 * ang v) * ∫⁻ w, ENNReal.ofReal (ang w) * F w))) := by
              rw [mul_pow]
              gcongr
              exact (hcs v).trans (mul_le_mul' (h v).2 (hnF v))
          _ ≤ _ := by
              unfold wE
              rw [← ENNReal.ofReal_pow hw.le]
              simp only [← mul_assoc]
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              rw [hpow]
              calc (nuM v)⁻¹ * (ang v ^ p * ang v ^ 2) * wt p v ^ 2 * (C * ang v) * (2 * ang v) =
                    2 * C * (((nuM v)⁻¹ * ang v) * (ang v ^ p * wt p v) * (ang v ^ 3 * wt p v)) := by ring
                _ ≤ 2 * C * (nu0⁻¹ * 1 * (ang v ^ 3 * wt p v)) := by
                    rw [wt_cancel]
                    gcongr
                    rw [inv_mul_le_iff₀ hnv, ← div_eq_mul_inv, le_div_iff₀ hn]
                    linarith [nu0_ang v]
                _ = _ := by ring
    _ = ENNReal.ofReal (2 * C / nu0) * ((∫⁻ v, ENNReal.ofReal (ang v ^ 3) * wE p v) * ∫⁻ w, ENNReal.ofReal (ang w) * F w) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ (by fun_prop)]
    _ ≤ ENNReal.ofReal (2 * C / nu0) * (ENNReal.ofReal I * (ENNReal.ofReal nu0⁻¹ * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2)) := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun w => ?_
        have hw := ang_pos w
        have hw1 := one_le_ang w
        have hnw := nuM_pos w
        rw [hF]
        dsimp only
        rw [ofReal_wt_inv, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [hpow]
        calc ang w * ang w ^ p ≤ ang w ^ 3 * ang w ^ p := by
              gcongr
              calc ang w = ang w ^ 1 := (pow_one _).symm
                _ ≤ _ := pow_le_pow_right₀ hw1 (by norm_num)
          _ = nu0⁻¹ * (nu0 * ang w) * (ang w ^ p * ang w ^ 2) := by field_simp
          _ ≤ nu0⁻¹ * nuM w * (ang w ^ p * ang w ^ 2) := by gcongr; exact nu0_ang w
          _ = _ := by ring
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The whole operator in square mean. -/
lemma QT_sq (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * QT p G v ^ 2) ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2 := by
  obtain ⟨C, hC, h⟩ := tail_bounds H hp
  obtain ⟨C₁, hC₁, h₁⟩ := QE_sq H hp
  obtain ⟨C₂, hC₂, h₂⟩ := nE_sq H hp
  have hn := nu0_pos
  have hang := measurable_ang
  have hwm := wE_meas p
  have hnm := nuM_meas
  refine ⟨12 * (C₁ + (C ^ 2 / nu0 ^ 2 + C₂)), by positivity, fun G hG => ?_⟩
  have hm1 := QE_meas hwm hG
  have hm2 := nE_meas hwm
  have hm3 := nE_meas hG
  set J := ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2 with hJ
  have hmid : (∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (G v * nE (wE p) v) ^ 2) ≤ ENNReal.ofReal (C ^ 2 / nu0 ^ 2) * J := by
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have ha := ang_pos v
    have hnv := nuM_pos v
    have hap : 0 < ang v ^ (p + 2) := Real.rpow_pos_of_pos ha _
    calc _ ≤ ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (G v * ENNReal.ofReal (C * ang v)) ^ 2 := by gcongr; exact (h v).2
      _ = ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2) * (C * ang v) ^ 2) * G v ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_comm (G v ^ 2), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h1 : ang v ^ 2 ≤ nuM v ^ 2 / nu0 ^ 2 := by
            rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (nu0_ang v) 2
          calc (nuM v)⁻¹ * ang v ^ (p + 2) * (C * ang v) ^ 2 = (nuM v)⁻¹ * ang v ^ (p + 2) * C ^ 2 * ang v ^ 2 := by ring
            _ ≤ (nuM v)⁻¹ * ang v ^ (p + 2) * C ^ 2 * (nuM v ^ 2 / nu0 ^ 2) := by gcongr
            _ = _ := by field_simp
  calc _ ≤ ∫⁻ v, ENNReal.ofReal 12 * (ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * QE (wE p) G v ^ 2 +
        (ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (G v * nE (wE p) v) ^ 2 +
          ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (wE p v * nE G v) ^ 2)) := by
        refine lintegral_mono fun v => ?_
        calc _ ≤ ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) *
              (12 * (QE (wE p) G v ^ 2 + ((G v * nE (wE p) v) ^ 2 + (wE p v * nE G v) ^ 2))) := by
              gcongr; exact sq_add3 _ _ _
          _ = _ := by rw [show ENNReal.ofReal 12 = 12 by simp]; ring
    _ = ENNReal.ofReal 12 * ((∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * QE (wE p) G v ^ 2) +
        ((∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (G v * nE (wE p) v) ^ 2) +
          ∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * (wE p v * nE G v) ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal 12 * (ENNReal.ofReal C₁ * J + (ENNReal.ofReal (C ^ 2 / nu0 ^ 2) * J + ENNReal.ofReal C₂ * J)) := by
        gcongr
        · exact h₁ G hG
        · exact h₂ G hG
    _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) hC₂.le, ← ENNReal.ofReal_add hC₁.le (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]

end DiffusionWaves.SplitAux
