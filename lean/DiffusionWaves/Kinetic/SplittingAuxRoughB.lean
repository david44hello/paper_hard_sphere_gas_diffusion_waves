-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRough

import Mathlib.Tactic

@[expose] public section

/-! # The rough part, constructed as a fixed point -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The weights for the rough part. -/
noncomputable def wpR (p a b γ : ℝ) : WP := ⟨a, b, γ, wt p, rh p, wt_pos p, wt_meas p, rh_meas p⟩

/-! ### Suprema -/

lemma sup_to {p a b γ A : ℝ} (hA : 0 ≤ A) {f : STV → ℝ} (h : Ninf a b γ (sg p) (aE f) ≤ ENNReal.ofReal A) {z : STV} (hz : z.1 ∈ Ico a b) :
    |f z| ≤ A * (Real.exp (-(γ * (z.1 - a))) * wt p z.2.2) := by
  have h1 := (le_Ninf (γ := γ) (σ := sg p) (H := aE f) hz).trans h
  have ha := ang_pos z.2.2
  unfold sg aE at h1
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff hA] at h1
  have h2 : Real.exp (-(γ * (z.1 - a))) * Real.exp (γ * (z.1 - a)) = 1 := by rw [← Real.exp_add]; simp
  calc |f z| = (Real.exp (-(γ * (z.1 - a))) * Real.exp (γ * (z.1 - a))) * (ang z.2.2 ^ p * wt p z.2.2) * |f z| := by
        rw [h2, wt_cancel, one_mul, one_mul]
    _ = (Real.exp (γ * (z.1 - a)) * (ang z.2.2 ^ p * |f z|)) * (Real.exp (-(γ * (z.1 - a))) * wt p z.2.2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos _).le (wt_pos p _).le)

lemma sup_of {p a b γ A : ℝ} {f : STV → ℝ} (h : ∀ z : STV, z.1 ∈ Ico a b → |f z| ≤ A * (Real.exp (-(γ * (z.1 - a))) * wt p z.2.2)) :
    Ninf a b γ (sg p) (aE f) ≤ ENNReal.ofReal A := by
  refine Ninf_le fun z hz => ?_
  have ha := ang_pos z.2.2
  unfold sg aE
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (γ * (z.1 - a)) * Real.exp (-(γ * (z.1 - a))) = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ Real.exp (γ * (z.1 - a)) * (ang z.2.2 ^ p * (A * (Real.exp (-(γ * (z.1 - a))) * wt p z.2.2))) := by
        gcongr; exact h z hz
    _ = (Real.exp (γ * (z.1 - a)) * Real.exp (-(γ * (z.1 - a)))) * (ang z.2.2 ^ p * wt p z.2.2) * A := by ring
    _ = A := by rw [h2, wt_cancel, one_mul, one_mul]

/-! ### Fixed points -/

/-- Banach's fixed point theorem in the space. -/
lemma zs_fix {P : WP} (Φ : (STV → ℝ) → STV → ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hmap : ∀ u : ZS P, ∃ w : ZS P, ∀ z, ev w z = Φ (ev u) z)
    (hcontr : ∀ u w F G : ZS P, (∀ z, ev F z = Φ (ev u) z) → (∀ z, ev G z = Φ (ev w) z) → ‖F - G‖ ≤ θ * ‖u - w‖) :
    ∃ u : ZS P, ∀ z, ev u z = Φ (ev u) z := by
  choose T hT using hmap
  have hc : ContractingWith ⟨θ, hθ0⟩ T := by
    refine ⟨by exact_mod_cast hθ, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hcontr u w (T u) (T w) (hT u) (hT w)
  refine ⟨hc.fixedPoint T, fun z => ?_⟩
  have h := hc.fixedPoint_isFixedPt (f := T)
  calc ev (hc.fixedPoint T) z = ev (T (hc.fixedPoint T)) z := by rw [h]
    _ = _ := hT _ z

lemma mk_fin {p a b γ : ℝ} {f : STV → ℝ} (hf : Measurable f) (h0 : ∀ z : STV, z.1 ∉ Ico a b → f z = 0)
    (h1 : Ninf a b γ (sg p) (aE f) ≠ ⊤) (h2 : N2 a b γ (rh p) (aE f) ≠ ⊤) : ∃ w : ZS (wpR p a b γ), ∀ z, ev w z = f z := by
  set A := max (Ninf a b γ (sg p) (aE f)).toReal (N2 a b γ (rh p) (aE f)).toReal with hA
  have hA0 : 0 ≤ A := le_max_of_le_left ENNReal.toReal_nonneg
  have e1 : Ninf a b γ (sg p) (aE f) ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal h1]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have e2 : N2 a b γ (rh p) (aE f) ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal h2]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  obtain ⟨u, hu, _⟩ := mkZ (P := wpR p a b γ) hf h0 hA0 (fun z hz => sup_to hA0 e1 hz) e2
  exact ⟨u, hu⟩

lemma ev_PB {p a b l : ℝ} (hl : 0 ≤ l) (u : ZS (wpR p a b (-l))) : PB p (‖u‖ * Real.exp (l * (b - a))) (ev u) := by
  refine ⟨ev_meas u, fun z => ?_⟩
  by_cases hz : z.1 ∈ Ico a b
  · refine (ev_abs u z).trans ?_
    change ‖u‖ * (Real.exp (-(-l * (z.1 - a))) * wt p z.2.2) ≤ _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (wt_pos p _).le) (norm_nonneg _)
    nlinarith [hz.1, hz.2]
  · rw [ev_off u hz, abs_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (wt_pos p _).le

lemma ev_sup {p a b γ : ℝ} (u : ZS (wpR p a b γ)) : Ninf a b γ (sg p) (aE (ev u)) ≤ ENNReal.ofReal ‖u‖ := sup_of fun z _ => ev_abs u z

lemma ev_sub_fun {P : WP} (u w : ZS P) : ev (u - w) = fun z => ev u z - ev w z := funext fun z => ev_sub u w z

/-- A change of the weight in time costs a constant on a bounded interval. -/
lemma N2_time {a b γ γ' : ℝ} (h : γ' ≤ γ) {ρ : Vec3 → ℝ≥0∞} (F : STV → ℝ≥0∞) :
    N2 a b γ ρ F ≤ ENNReal.ofReal (Real.exp ((γ - γ') * (b - a))) * N2 a b γ' ρ F := by
  refine half_le ?_
  rw [← I2_const (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine I2_mono fun z hz => ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_assoc (ENNReal.ofReal (Real.exp ((γ - γ') * (b - a)) ^ 2)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have h1 : 0 ≤ (γ - γ') * (b - z.1) := mul_nonneg (by linarith) (by linarith [hz.2])
  nlinarith

lemma opR_zero (k : Vec3 → Vec3 → ℝ) : opR k (fun _ => 0) = fun _ => 0 := by
  funext z; unfold opR; simp

lemma cvR_zero (φ : ℝ → ℝ) : cvR φ (fun _ => 0) = fun _ => 0 := by
  funext z; unfold cvR; simp

lemma Qb_zero (g : STV → ℝ) : Qb (fun _ => 0) g = fun _ => 0 := by
  funext z
  have h := Qbilin_smul 0 (fun _ => 0) (fun w => g (z.1, z.2.1, w)) z.2.2
  simp only [zero_mul] at h
  exact h

lemma tr_zero {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ) : tr δ p (fun _ => 0) = fun _ => 0 :=
  funext fun z => tr_eq (by rw [abs_zero]; exact mul_nonneg hδ (wt_pos p _).le)

lemma PhiR_zero {a b δ p B : ℝ} (hδ : 0 ≤ δ) (φ : ℝ → ℝ) (d₀ : Phase → ℝ) (c : STV → ℝ) :
    PhiR a b δ p B φ d₀ c (fun _ => 0) = win a b (fre a d₀) := by
  have h1 : linR B φ (fun _ => 0) (ntr δ p c fun _ => 0) = fun _ => 0 := by
    unfold linR ntr
    rw [opR_zero, opR_zero, cvR_zero, tr_zero hδ, Qb_zero]
    simp
  unfold PhiR
  rw [h1]
  congr 1
  funext z
  unfold duh; simp

lemma PhiR_meas (H : CitedInputs) {p A B ε' δ ε : ℝ} (hp : 6 < p) (hB : 0 < B) {φ : ℝ → ℝ} (hφ : Mol ε' φ) (hδ : 0 ≤ δ) (a b : ℝ)
    {d₀ : Phase → ℝ} (hd : Measurable d₀) {c u : STV → ℝ} (hc : PB p ε c) (hu : PB p A u) : Measurable (PhiR a b δ p B φ d₀ c u) :=
  win_meas ((fre_meas a hd).add (duh_meas a (linR_bd H hp hB hφ hu (ntr_bd H hp hδ hc hu.1)).1))

/-- **The rough part**: it exists, and it dies out exponentially fast in both norms. -/
theorem rough_exists (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ γ B ε₁ ε₀ C : ℝ, 0 < γ ∧ γ < 1 ∧ γ ≤ nu0 / 4 ∧ 1 ≤ B ∧ 0 < ε₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ C ∧ ∀ φ, Mol ε₁ φ →
      ∀ {a b ε D h' : ℝ}, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ D → D ≤ ε₀ → 0 ≤ h' → ∀ c : STV → ℝ, PB p ε c → ∀ d₀ : Phase → ℝ, Measurable d₀ →
        (∀ z, |d₀ z| ≤ D * wt p z.2) → (∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 2) * d₀ z ^ 2)) ≤ ENNReal.ofReal h' →
          ∃ d₁ : STV → ℝ, Measurable d₁ ∧ (∀ z : STV, z.1 ∉ Ico a b → d₁ z = 0) ∧
            (∀ z : STV, z.1 ∈ Ico a b → d₁ z = fre a d₀ z + duh a (linR B φ d₁ (Qb d₁ fun y => 2 * c y - d₁ y)) z) ∧
            (∀ z : STV, z.1 ∈ Ico a b → |d₁ z| ≤ C * D * (Real.exp (-(γ * (z.1 - a))) * wt p z.2.2)) ∧
            N2 a b γ (rh p) (aE d₁) ≤ ENNReal.ofReal (C * (1 + h')) := by
  have hn := nu0_pos
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨η, B, hη, hη1, hB, hrest⟩ := rest_norm H hp
  have hB0 : 0 < B := by linarith
  obtain ⟨γ, ε₁, Cd, hγ0, hγ1, hγ4, hε₁, hCd, hdec⟩ := decay H hp hη hη1 hB hrest
  obtain ⟨l, δ₁, hl, hδ₁, hcontr⟩ := PhiR_contr H hp hη hη1 hB hrest
  obtain ⟨CT, hCT, htail⟩ := tail_norm H hp
  have hCd0 : 0 < Cd := by linarith
  set δ := min (min δ₁ 1) (1 / (6 * (Cd * CT))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδC : 3 * δ * CT * Cd ≤ 1 / 2 := by
    have : δ ≤ 1 / (6 * (Cd * CT)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set ε₀ := δ / (2 * Cd) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀δ : ε₀ ≤ δ := by rw [hε₀, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨γ, B, ε₁, ε₀, 2 * Cd, hγ0, hγ1, hγ4, hB, hε₁, hε₀0, hε₀δ.trans hδ1, by linarith, fun φ hφ {a b ε D h'} hε hεε hD hDε hh c hc d₀ hd hd0 hdh => ?_⟩
  have hεδ : ε ≤ δ := hεε.trans hε₀δ
  -- the fixed point
  have hfs : ∀ {γ : ℝ}, γ ≤ nu0 / 4 → Ninf a b γ (sg p) (aE (win a b (fre a d₀))) ≤ ENNReal.ofReal D := fun {γ} hγ => by
    refine le_trans ((np_sup p a b γ).mono fun z hz => ?_) (fre_sup (by linarith) hd0)
    unfold aE; rw [win_on hz]
  have hfq : ∀ {γ : ℝ}, γ ≤ nu0 / 4 → N2 a b γ (rh p) (aE (win a b (fre a d₀))) ≤ ENNReal.ofReal (1 + h') := fun {γ} hγ => by
    refine le_trans ((np_sq p a b γ).mono fun z hz => ?_) (fre_sq hh hγ hd hdh)
    unfold aE; rw [win_on hz]
  let P := wpR p a b (-l)
  have hC2 : ∀ {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b (-l) N N' → ∀ u w : ZS P,
      N (aE fun z => PhiR a b δ p B φ d₀ c (ev u) z - PhiR a b δ p B φ d₀ c (ev w) z) ≤ ENNReal.ofReal (1 - η / 2) * N (aE fun z => ev u z - ev w z) :=
    fun hN u w => hcontr hφ hδ0.le hδδ₁ hε (hεδ.trans hδδ₁) hN d₀ hc ((ev_PB hl.le u).mono (le_max_left _ _)) ((ev_PB hl.le w).mono (le_max_right _ _))
  have hmeas : ∀ u : ZS P, Measurable (PhiR a b δ p B φ d₀ c (ev u)) := fun u => PhiR_meas H hp hB0 hφ hδ0.le a b hd hc (ev_PB hl.le u)
  have hoff : ∀ (u : STV → ℝ) (z : STV), z.1 ∉ Ico a b → PhiR a b δ p B φ d₀ c u z = 0 := fun u z hz => win_off hz
  have hfin : ∀ {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b (-l) N N' → N (aE (win a b (fre a d₀))) ≠ ⊤ → ∀ u : ZS P, N (aE (ev u)) ≠ ⊤ →
      N (aE (PhiR a b δ p B φ d₀ c (ev u))) ≠ ⊤ := fun {N N'} hN h0 u hu => by
    have h1 := hC2 hN u 0
    have e0 : ev (0 : ZS P) = fun _ => 0 := funext fun z => ev_zero z
    rw [e0, PhiR_zero hδ0.le] at h1
    simp only [sub_zero] at h1
    have hm0 : Measurable (win a b (fre a d₀)) := win_meas (fre_meas a hd)
    have h2 : N (aE (PhiR a b δ p B φ d₀ c (ev u))) ≤ N (aE fun z => PhiR a b δ p B φ d₀ c (ev u) z - win a b (fre a d₀) z) + N (aE (win a b (fre a d₀))) := by
      refine le_trans (hN.mono fun z _ => ?_) (hN.add (aE_meas ((hmeas u).sub hm0)) (aE_meas hm0))
      have h3 := aE_add (fun z => PhiR a b δ p B φ d₀ c (ev u) z - win a b (fre a d₀) z) (win a b (fre a d₀)) z
      simpa only [sub_add_cancel] using h3
    refine (h2.trans_lt (ENNReal.add_lt_top.mpr ⟨h1.trans_lt ?_, h0.lt_top⟩)).ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.lt_top
  obtain ⟨u, hu⟩ := zs_fix (P := P) (PhiR a b δ p B φ d₀ c) (θ := 1 - η / 2) (by linarith) (by linarith)
    (fun u => mk_fin (hmeas u) (hoff _) (hfin (np_sup p a b (-l)) ((hfs (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne u
        ((ev_sup u).trans_lt ENNReal.ofReal_lt_top).ne)
      (hfin (np_sq p a b (-l)) ((hfq (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne u ((ev_L2 u).trans_lt ENNReal.ofReal_lt_top).ne))
    (fun u w F G hF hG => by
      have hFG : ev (F - G) = fun z => PhiR a b δ p B φ d₀ c (ev u) z - PhiR a b δ p B φ d₀ c (ev w) z := by
        funext z; rw [ev_sub, hF, hG]
      have hA : 0 ≤ (1 - η / 2) * ‖u - w‖ := mul_nonneg (by linarith) (norm_nonneg _)
      have huw : (fun z => ev u z - ev w z) = ev (u - w) := (ev_sub_fun u w).symm
      refine norm_leZ (F - G) hA (fun z hz => ?_) ?_
      · refine sup_to hA ?_ hz
        rw [hFG]
        refine (hC2 (np_sup p a b (-l)) u w).trans ?_
        rw [huw, ENNReal.ofReal_mul (by linarith)]
        exact mul_le_mul_right (ev_sup _) _
      · rw [hFG]
        refine (hC2 (np_sq p a b (-l)) u w).trans ?_
        rw [huw, ENNReal.ofReal_mul (by linarith)]
        have h9 : N2 a b (-l) (rh p) (aE (ev (u - w))) ≤ ENNReal.ofReal ‖u - w‖ := ev_L2 (u - w)
        exact mul_le_mul_right h9 _)
  -- the decay
  set d₁ := ev u with hd₁
  have hPB := ev_PB hl.le u
  have heq : ∀ z : STV, z.1 ∈ Ico a b → d₁ z = fre a d₀ z + duh a (linR B φ d₁ (ntr δ p c d₁)) z := fun z hz =>
    (hu z).trans (win_on hz)
  have hwfre : ∀ z : STV, z.1 ∈ Ico a b → d₁ z = win a b (fre a d₀) z + duh a (linR B φ d₁ (ntr δ p c d₁)) z := fun z hz => by
    rw [win_on hz]; exact heq z hz
  have hfreb : Bd (win a b (fre a d₀)) := by
    refine ⟨win_meas (fre_meas a hd), D, hD, fun z => ?_⟩
    by_cases hz : z.1 ∈ Ico a b
    · rw [win_on hz]
      unfold fre
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ 1 * (D * wt p z.2.2) := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (nuM_pos z.2.2).le (sub_nonneg.mpr hz.1))))
              (hd0 (z.2.1 - (z.1 - a) * z.2.2 0, z.2.2)) (abs_nonneg _) zero_le_one
        _ ≤ D := by rw [one_mul]; exact mul_le_of_le_one_right hD (wt_le_one hp0 _)
    · rw [win_off hz, abs_zero]; exact hD
  have hqb : Bd (ntr δ p c d₁) := ntr_bd H hp hδ0.le hc hPB.1
  have hgen : ∀ {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' → N (aE d₁) ≠ ⊤ → N (aE d₁) ≤ ENNReal.ofReal (2 * Cd) * N (aE (win a b (fre a d₀))) :=
    fun {N N'} hN hfin => by
      have h1 := hdec φ hφ hN d₁ (win a b (fre a d₀)) (ntr δ p c d₁) _ hPB hfreb hqb hwfre hfin
      have h2 : N' (aE (ntr δ p c d₁)) ≤ ENNReal.ofReal (3 * δ * CT) * N (aE d₁) := by
        have hcc := ((two_PB hc).sub (tr_PB hδ0.le p hPB.1)).mono (B := 3 * δ) (by linarith)
        calc _ ≤ N' (fun z => ENNReal.ofReal (3 * δ) * lft (QT p) (aE d₁) z) := hN.mono' fun z _ =>
              (Qb_abs (tr_PB hδ0.le p hPB.1).1 hcc z).trans (mul_le_mul_right (QT_mono p (fun v =>
                ENNReal.ofReal_le_ofReal (tr_le hδ0.le p d₁ _)) _) _)
          _ ≤ ENNReal.ofReal (3 * δ) * (ENNReal.ofReal CT * N (aE d₁)) :=
              (hN.smul' ENNReal.ofReal_ne_top).trans (mul_le_mul_right (htail hN (aE_meas hPB.1)) _)
          _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h3 : N (aE d₁) ≤ ENNReal.ofReal Cd * N (aE (win a b (fre a d₀))) + ENNReal.ofReal (1 / 2) * N (aE d₁) := by
        calc _ ≤ ENNReal.ofReal Cd * (N (aE (win a b (fre a d₀))) + ENNReal.ofReal (3 * δ * CT) * N (aE d₁)) := h1.trans (by gcongr)
          _ = ENNReal.ofReal Cd * N (aE (win a b (fre a d₀))) + ENNReal.ofReal (3 * δ * CT * Cd) * N (aE d₁) := by
              rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hCd0.le]; congr 3; ring
          _ ≤ _ := by gcongr
      refine (absorb hfin (by norm_num) (by norm_num) h3).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; norm_num
  have hfin1 : Ninf a b γ (sg p) (aE d₁) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sup_of (A := ‖u‖ * Real.exp (l * (b - a)) * Real.exp (γ * (b - a))) fun z hz => ?_)
    refine (hPB.2 z).trans ?_
    rw [mul_assoc (‖u‖ * _), ← mul_assoc (Real.exp (γ * (b - a)))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    refine le_mul_of_one_le_left (wt_pos p _).le ?_
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [hz.1, hz.2])
  have hfin2 : N2 a b γ (rh p) (aE d₁) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (N2_time (γ' := -l) (by linarith) _)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((ev_L2 u).trans_lt ENNReal.ofReal_lt_top).ne
  have hsup : ∀ z : STV, z.1 ∈ Ico a b → |d₁ z| ≤ 2 * Cd * D * (Real.exp (-(γ * (z.1 - a))) * wt p z.2.2) := fun z hz => by
    refine sup_to (by positivity) ?_ hz
    refine (hgen (np_sup p a b γ) hfin1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Cd)]
    exact mul_le_mul_right (hfs hγ4) _
  -- the truncation is not active
  have hdδ : ∀ z, |d₁ z| ≤ δ * wt p z.2.2 := fun z => by
    by_cases hz : z.1 ∈ Ico a b
    · refine (hsup z hz).trans ?_
      have h1 : 2 * Cd * D ≤ δ := by
        calc 2 * Cd * D ≤ 2 * Cd * ε₀ := by gcongr
          _ = δ := by rw [hε₀]; field_simp
      refine mul_le_mul h1 (mul_le_of_le_one_left (wt_pos p _).le (Real.exp_le_one_iff.mpr ?_)) (mul_nonneg (Real.exp_pos _).le (wt_pos p _).le) hδ0.le
      have := mul_nonneg hγ0.le (sub_nonneg.mpr hz.1); linarith
    · rw [hd₁, ev_off u hz, abs_zero]; exact mul_nonneg hδ0.le (wt_pos p _).le
  have htr : tr δ p d₁ = d₁ := funext fun z => tr_eq (hdδ z)
  refine ⟨d₁, hPB.1, fun z hz => ev_off u hz, fun z hz => ?_, hsup, ?_⟩
  · have h := heq z hz
    unfold ntr at h
    rw [htr] at h
    exact h
  · refine (hgen (np_sq p a b γ) hfin2).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Cd)]
    exact mul_le_mul_right (hfq hγ4) _

end DiffusionWaves.SplitAux
