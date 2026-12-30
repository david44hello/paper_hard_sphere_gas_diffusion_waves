-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxQ

import Mathlib.Tactic

@[expose] public section

/-! # The operators `𝓛 + ν` and `Γ` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The operator with the kernel `hh (v - w)` -/

noncomputable def hE (v w : Vec3) : ℝ≥0∞ := ENNReal.ofReal (hh (v - w))

lemma hE_meas : Measurable (Function.uncurry hE) := by
  have := hh_meas
  have h : Measurable fun q : Vec3 × Vec3 => ENNReal.ofReal (hh (q.1 - q.2)) := by fun_prop
  exact h

/-- The moments of the bound for the kernel. -/
noncomputable def hI (m : ℕ) : ℝ := (∫⁻ y, ENNReal.ofReal (hh y * (1 + ‖y‖) ^ m)).toReal

lemma hI_nonneg (m : ℕ) : 0 ≤ hI m := ENNReal.toReal_nonneg

lemma hI_eq (m : ℕ) : (∫⁻ y, ENNReal.ofReal (hh y * (1 + ‖y‖) ^ m)) = ENNReal.ofReal (hI m) := (ENNReal.ofReal_toReal (hh_mom m).ne).symm

lemma hI_left (m : ℕ) (v : Vec3) : (∫⁻ w, ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ m)) = ENNReal.ofReal (hI m) := by
  rw [← hI_eq m, ← lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (hh y * (1 + ‖y‖) ^ m)) v]

lemma hI_right (m : ℕ) (w : Vec3) : (∫⁻ v, ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ m)) = ENNReal.ofReal (hI m) := by
  rw [← hI_eq m, ← lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (hh y * (1 + ‖y‖) ^ m)) w]

lemma wt4_shift (v w : Vec3) : wt 4 w ≤ 2 ^ 4 * (1 + ‖v - w‖) ^ 4 * wt 4 v := by
  have hv := ang_pos v
  have hw := ang_pos w
  have e : ∀ u, wt 4 u = (ang u ^ 4)⁻¹ := fun u => by unfold wt; rw [Real.rpow_neg (ang_pos u).le]; norm_cast
  rw [e, e, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc ang v ^ 4 ≤ (2 * ang w * (1 + ‖v - w‖)) ^ 4 := pow_le_pow_left₀ hv.le (ang_le_shift v w) 4
    _ = _ := by ring

lemma hE_row : ∃ C : ℝ, 0 < C ∧ ∀ v, kop hE (wE 4) v ≤ ENNReal.ofReal (C * wt 4 v) := by
  refine ⟨2 ^ 4 * hI 4 + 1, by have := hI_nonneg 4; positivity, fun v => ?_⟩
  have hv := wt_pos 4 v
  calc kop hE (wE 4) v ≤ ∫⁻ w, ENNReal.ofReal (2 ^ 4 * wt 4 v) * ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ 4) := by
        refine lintegral_mono fun w => ?_
        unfold hE wE
        rw [← ENNReal.ofReal_mul (hh_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ hh (v - w) * (2 ^ 4 * (1 + ‖v - w‖) ^ 4 * wt 4 v) := mul_le_mul_of_nonneg_left (wt4_shift v w) (hh_nonneg _)
          _ = _ := by ring
    _ = ENNReal.ofReal (2 ^ 4 * wt 4 v) * ENNReal.ofReal (hI 4) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI_left]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The weights `ν^m`. -/
noncomputable def rn (m : ℕ) (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal (nuM v ^ m)

lemma rn_meas (m : ℕ) : Measurable (rn m) := by have := nuM_meas; unfold rn; fun_prop

lemma hE_sq (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, rn m v * kop hE G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rn m w * G w ^ 2 := by
  have hn := nu0_pos
  have hn1 := nu1_pos
  have hhm := hh_meas
  have hnm := nuM_meas
  have hrm := rn_meas m
  have h0 := hI_nonneg 0
  have hm0 := hI_nonneg m
  refine ⟨hI 0 * ((2 * nu1 / nu0) ^ m * hI m) + 1, by positivity, fun G hG => ?_⟩
  have hcs : ∀ v, kop hE G v ^ 2 ≤ ENNReal.ofReal (hI 0) * ∫⁻ w, hE v w * G w ^ 2 := fun v => by
    have h := cs_weight (μ := volume) (slice_meas hE_meas v) (W := fun _ : Vec3 => (1 : ℝ≥0∞)) measurable_const hG (fun _ => one_ne_zero)
      (fun _ => ENNReal.one_ne_top)
    simp only [mul_one, inv_one, one_mul] at h
    refine h.trans (mul_le_mul_left (le_of_eq ?_) _)
    have h1 := hI_left 0 v
    simp only [pow_zero, mul_one] at h1
    exact h1
  have hcol : ∀ w, (∫⁻ v, rn m v * hE v w) ≤ ENNReal.ofReal ((2 * nu1 / nu0) ^ m * hI m) * rn m w := fun w => by
    have hw := nuM_pos w
    have haw := ang_pos w
    calc _ ≤ ∫⁻ v, ENNReal.ofReal ((2 * nu1 / nu0) ^ m * nuM w ^ m) * ENNReal.ofReal (hh (v - w) * (1 + ‖v - w‖) ^ m) := by
          refine lintegral_mono fun v => ?_
          have hv := nuM_pos v
          unfold rn hE
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : nuM v ≤ 2 * nu1 / nu0 * nuM w * (1 + ‖v - w‖) := by
            calc nuM v ≤ nu1 * ang v := nuM_le v
              _ ≤ nu1 * (2 * ang w * (1 + ‖v - w‖)) := mul_le_mul_of_nonneg_left (ang_le_shift v w) hn1.le
              _ = 2 * nu1 / nu0 * (nu0 * ang w) * (1 + ‖v - w‖) := by field_simp
              _ ≤ _ := by gcongr; exact nu0_ang w
          calc nuM v ^ m * hh (v - w) ≤ (2 * nu1 / nu0 * nuM w * (1 + ‖v - w‖)) ^ m * hh (v - w) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le h1 m) (hh_nonneg _)
            _ = _ := by rw [mul_pow, mul_pow]; ring
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI_right]
          unfold rn
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hjm : Measurable (Function.uncurry fun (v w : Vec3) => rn m v * (hE v w * G w ^ 2)) := by
    have h1 : Measurable fun q : Vec3 × Vec3 => rn m q.1 * (Function.uncurry hE q * G q.2 ^ 2) := by
      have := hE_meas; fun_prop
    exact h1
  calc _ ≤ ∫⁻ v, ENNReal.ofReal (hI 0) * ∫⁻ w, rn m v * (hE v w * G w ^ 2) := by
        refine lintegral_mono fun v => ?_
        have h1 : Measurable fun w => hE v w * G w ^ 2 := (slice_meas hE_meas v).mul (hG.pow_const 2)
        rw [lintegral_const_mul _ h1]
        calc _ ≤ rn m v * (ENNReal.ofReal (hI 0) * ∫⁻ w, hE v w * G w ^ 2) := mul_le_mul_right (hcs v) _
          _ = _ := by ring
    _ = ENNReal.ofReal (hI 0) * ∫⁻ w, ∫⁻ v, rn m v * (hE v w * G w ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hjm.aemeasurable]
    _ ≤ ENNReal.ofReal (hI 0) * ∫⁻ w, ENNReal.ofReal ((2 * nu1 / nu0) ^ m * hI m) * (rn m w * G w ^ 2) := by
        refine mul_le_mul_right (lintegral_mono fun w => ?_) _
        have h1 : Measurable fun v => rn m v * hE v w := by unfold hE; fun_prop
        calc _ = (∫⁻ v, rn m v * hE v w) * G w ^ 2 := by
              rw [← lintegral_mul_const _ h1]; exact lintegral_congr fun v => by ring
          _ ≤ _ := mul_le_mul_left (hcol w) _
          _ = _ := by ring
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul h0]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-! ### The nonlinear operator -/

lemma sM_post (v w : Vec3) (σ : Sphere2) : sM (vPost v w σ.1) * sM (wPost v w σ.1) = sM v * sM w := by
  unfold sM
  rw [← Real.sqrt_mul (std_pos _).le, ← Real.sqrt_mul (std_pos _).le]
  congr 1
  exact maxwellian_mul_post 1 1 0 v w σ

noncomputable def sE (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal (sM v)

lemma sE_meas : Measurable sE := sM_meas.ennreal_ofReal

/-- The gain term of `Γ`. -/
noncomputable def gQ (F G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (sE w * (F (vPost v w σ.1) * G (wPost v w σ.1))) ∂sphereProb

/-- The frequency in the loss term of `Γ`. -/
noncomputable def nS (G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ := nE (fun w => sE w * G w) v

lemma QE_sM (F G : Vec3 → ℝ≥0∞) (v : Vec3) : QE (fun w => sE w * F w) (fun w => sE w * G w) v = sE v * gQ F G v := by
  have hs : sE v ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold gQ QE
  rw [← lintegral_const_mul' _ _ hs]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_const_mul' _ _ hs]
  refine lintegral_congr fun σ => ?_
  have h : sE (vPost v w σ.1) * sE (wPost v w σ.1) = sE v * sE w := by
    unfold sE; rw [← ENNReal.ofReal_mul (sM_pos _).le, ← ENNReal.ofReal_mul (sM_pos _).le, sM_post]
  calc _ = ENNReal.ofReal ‖v - w‖ * ((sE (vPost v w σ.1) * sE (wPost v w σ.1)) * (F (vPost v w σ.1) * G (wPost v w σ.1))) := by ring
    _ = _ := by rw [h]; ring

lemma gQ_swap {F G : Vec3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (v : Vec3) : gQ F G v = gQ G F v := by
  have h1 : sE v ≠ 0 := by unfold sE; rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact sM_pos v
  have h2 : sE v ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := QE_swap (sE_meas.mul hF) (sE_meas.mul hG) v
  have h3 : sE v * gQ F G v = sE v * gQ G F v := by rw [← QE_sM, ← QE_sM]; exact h
  exact (ENNReal.mul_right_inj h1 h2).mp h3

lemma gQ_mono {F F' G G' : Vec3 → ℝ≥0∞} (h : ∀ w, F w ≤ F' w) (h' : ∀ w, G w ≤ G' w) (v : Vec3) : gQ F G v ≤ gQ F' G' v :=
  lintegral_mono fun _ => lintegral_mono fun _ => mul_le_mul_right (mul_le_mul_right (mul_le_mul' (h _) (h' _)) _) _

lemma gQ_const {c : ℝ≥0∞} (hc : c ≠ ⊤) (F G : Vec3 → ℝ≥0∞) (v : Vec3) : gQ F (fun w => c * G w) v = c * gQ F G v := by
  unfold gQ
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun σ => by ring

/-- A bound for `2 |Γ(f, g)|` with `|g| ≤ ⟨v⟩^{-4}` and `G = |f|`. -/
noncomputable def gT (G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ := 2 * gQ (wE 4) G v + (G v * nS (wE 4) v + wE 4 v * nS G v)

lemma gT_mono {F G : Vec3 → ℝ≥0∞} (h : ∀ w, F w ≤ G w) (v : Vec3) : gT F v ≤ gT G v := by
  unfold gT nS
  gcongr
  · exact gQ_mono (fun _ => le_rfl) h v
  · exact h v
  · exact nE_mono (fun w => mul_le_mul_right (h w) _) v

lemma gT_const {c : ℝ≥0∞} (hc : c ≠ ⊤) (G : Vec3 → ℝ≥0∞) (v : Vec3) : gT (fun w => c * G w) v = c * gT G v := by
  have h : nS (fun w => c * G w) v = c * nS G v := by
    unfold nS
    rw [← nE_const hc]
    exact lintegral_congr fun w => by ring
  unfold gT; rw [gQ_const hc, h]; ring

/-- `|Γ(f, g)| ≤ c gT |f|` for `|g| ≤ c ⟨v⟩^{-4}`. -/
lemma Gam_gT {c : ℝ} {f g : Vec3 → ℝ} (hf : Measurable f) (hg : VB 4 c g) (v : Vec3) :
    ENNReal.ofReal |Gam f g v| ≤ ENNReal.ofReal c * gT (fun w => ENNReal.ofReal |f w|) v := by
  have hc := hg.nonneg
  have hs := sM_pos v
  have hsE0 : sE v ≠ 0 := by unfold sE; rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hs
  have hsEt : sE v ≠ ⊤ := ENNReal.ofReal_ne_top
  have hgE : ∀ w, ENNReal.ofReal |g w| ≤ ENNReal.ofReal c * wE 4 w := fun w => by
    unfold wE; rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hg.2 w)
  have hfm : Measurable fun w => ENNReal.ofReal |f w| := (continuous_abs.measurable.comp hf).ennreal_ofReal
  have habs : ∀ h : Vec3 → ℝ, (fun w => ENNReal.ofReal |sM w * h w|) = fun w => sE w * ENNReal.ofReal |h w| := fun h => by
    funext w; unfold sE; rw [abs_mul, abs_of_pos (sM_pos w), ENNReal.ofReal_mul (sM_pos w).le]
  have h1 := Qbilin_abs (fun w => sM w * f w) (fun w => sM w * g w) v
  rw [habs f, habs g, QE_sM, QE_sM] at h1
  have habs' : ∀ h : Vec3 → ℝ, ENNReal.ofReal |sM v * h v| = sE v * ENNReal.ofReal |h v| := fun h => congrFun (habs h) v
  rw [habs' f, habs' g] at h1
  set F : Vec3 → ℝ≥0∞ := fun w => ENNReal.ofReal |f w| with hF
  set G : Vec3 → ℝ≥0∞ := fun w => ENNReal.ofReal |g w| with hG
  have h2 : ENNReal.ofReal |Gam f g v| = (sE v)⁻¹ * ENNReal.ofReal |Qbilin (fun w => sM w * f w) (fun w => sM w * g w) v| := by
    unfold Gam sE
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ENNReal.ofReal_mul (inv_pos.mpr hs).le, ENNReal.ofReal_inv_of_pos hs]
  have h3 : gQ F G v ≤ ENNReal.ofReal c * gQ (wE 4) F v := by
    rw [gQ_swap (wE_meas 4) hfm, ← gQ_const ENNReal.ofReal_ne_top]; exact gQ_mono (fun _ => le_rfl) hgE v
  have h4 : gQ G F v ≤ ENNReal.ofReal c * gQ (wE 4) F v := by
    have h5 : gQ (fun w => ENNReal.ofReal c * wE 4 w) F v = ENNReal.ofReal c * gQ (wE 4) F v := by
      rw [gQ_swap ((wE_meas 4).const_mul _) hfm, gQ_const ENNReal.ofReal_ne_top, gQ_swap hfm (wE_meas 4)]
    rw [← h5]; exact gQ_mono hgE (fun _ => le_rfl) v
  have h6 : nS G v ≤ ENNReal.ofReal c * nS (wE 4) v := by
    unfold nS
    rw [← nE_const ENNReal.ofReal_ne_top]
    exact nE_mono (fun w => (mul_le_mul_right (hgE w) _).trans (le_of_eq (by ring))) v
  rw [h2]
  calc _ ≤ (sE v)⁻¹ * (sE v * gQ F G v + sE v * gQ G F v + (sE v * F v * nS G v + sE v * G v * nS F v)) := mul_le_mul_right h1 _
    _ = ((sE v)⁻¹ * sE v) * (gQ F G v + gQ G F v + (F v * nS G v + G v * nS F v)) := by ring
    _ = gQ F G v + gQ G F v + (F v * nS G v + G v * nS F v) := by rw [ENNReal.inv_mul_cancel hsE0 hsEt, one_mul]
    _ ≤ ENNReal.ofReal c * gQ (wE 4) F v + ENNReal.ofReal c * gQ (wE 4) F v +
          (F v * (ENNReal.ofReal c * nS (wE 4) v) + ENNReal.ofReal c * wE 4 v * nS F v) := by
        gcongr
        exact hgE v
    _ = _ := by unfold gT; ring

lemma ang_mul_post (v w : Vec3) (σ : Sphere2) : ang v ≤ ang (vPost v w σ.1) * ang (wPost v w σ.1) := by
  have h := ang_post v w σ
  have h1 := one_le_ang (vPost v w σ.1)
  have h2 := one_le_ang (wPost v w σ.1)
  have h3 := one_le_ang w
  refine (sq_le_sq₀ (ang_pos v).le (by positivity)).mp ?_
  rw [mul_pow]
  have h4 : 1 ≤ ang (vPost v w σ.1) ^ 2 := one_le_pow₀ h1
  have h5 : 1 ≤ ang (wPost v w σ.1) ^ 2 := one_le_pow₀ h2
  have h6 : 1 ≤ ang w ^ 2 := one_le_pow₀ h3
  nlinarith

lemma wE4_post (v w : Vec3) (σ : Sphere2) : wE 4 (vPost v w σ.1) * wE 4 (wPost v w σ.1) ≤ wE 4 v := by
  unfold wE wt
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ang_pos _).le _), ← Real.mul_rpow (ang_pos _).le (ang_pos _).le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (ang_pos v) (ang_mul_post v w σ) (by norm_num))

/-- The first moments of `M^{1/2}`. -/
lemma sE_mom : ∃ C : ℝ, 0 < C ∧ ∀ v, nE sE v ≤ ENNReal.ofReal (C * nuM v) := by
  obtain ⟨K, hK, h⟩ := sM_wt 5
  have hlt := lintegral_ang_rpow_neg_lt_top (by norm_num : (3 : ℝ) < 4)
  set I := (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(4 : ℝ)))).toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hn := nu0_pos
  refine ⟨2 * K * (I + 1) / nu0, by positivity, fun v => ?_⟩
  have hv := ang_pos v
  calc nE sE v ≤ ∫⁻ w, ENNReal.ofReal (2 * ang v * K) * ENNReal.ofReal (ang w ^ (-(4 : ℝ))) := by
        refine lintegral_mono fun w => ?_
        have hw := ang_pos w
        unfold sE
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (le_abs_self _).trans (h.2 w)
        have h2 : ang w * wt 5 w = ang w ^ (-(4 : ℝ)) := by
          unfold wt; nth_rewrite 1 [← Real.rpow_one (ang w)]; rw [← Real.rpow_add hw]; norm_num
        calc _ ≤ (2 * ang v * ang w) * (K * wt 5 w) := mul_le_mul (norm_sub_le_ang v w) h1 (sM_pos w).le (by positivity)
          _ = 2 * ang v * K * (ang w * wt 5 w) := by ring
          _ = _ := by rw [h2]
    _ = ENNReal.ofReal (2 * ang v * K) * ENNReal.ofReal I := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI, ENNReal.ofReal_toReal hlt.ne]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc 2 * ang v * K * I ≤ 2 * ang v * K * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * K * (I + 1) / nu0 * (nu0 * ang v) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (nu0_ang v) (by positivity)

lemma gT_row : ∃ C : ℝ, 0 < C ∧ ∀ v, gT (wE 4) v ≤ ENNReal.ofReal (C * (nuM v * wt 4 v)) := by
  obtain ⟨C, hC, h⟩ := sE_mom
  refine ⟨4 * C, by positivity, fun v => ?_⟩
  have hw := wt_pos 4 v
  have hnv := nuM_pos v
  have h1 : gQ (wE 4) (wE 4) v ≤ wE 4 v * nE sE v := by
    unfold gQ nE
    rw [← lintegral_const_mul' _ _ (wE_ne_top 4 v)]
    refine lintegral_mono fun w => ?_
    calc _ ≤ ∫⁻ _σ : Sphere2, wE 4 v * (ENNReal.ofReal ‖v - w‖ * sE w) ∂sphereProb := lintegral_mono fun σ => by
          calc _ ≤ ENNReal.ofReal ‖v - w‖ * (sE w * wE 4 v) := by gcongr; exact wE4_post v w σ
            _ = _ := by ring
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have h2 : nS (wE 4) v ≤ nE sE v := nE_mono (fun w => mul_le_of_le_one_right bot_le (by
    unfold wE; rw [ENNReal.ofReal_le_one]; exact wt_le_one (by norm_num) w)) v
  calc gT (wE 4) v ≤ 2 * (wE 4 v * nE sE v) + (wE 4 v * nE sE v + wE 4 v * nE sE v) := by unfold gT; gcongr
    _ = 4 * (wE 4 v * nE sE v) := by ring
    _ ≤ 4 * (wE 4 v * ENNReal.ofReal (C * nuM v)) := by gcongr; exact h v
    _ = _ := by
        unfold wE
        rw [← ENNReal.ofReal_mul hw.le, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end DiffusionWaves.SplitAux
