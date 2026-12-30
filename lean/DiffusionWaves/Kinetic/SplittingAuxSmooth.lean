-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxOps

public import DiffusionWaves.Kinetic.SplittingAuxCurve

import Mathlib.Tactic

@[expose] public section

/-! # The smooth part: existence and derivatives in `x` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The source -/

lemma cvR_shift (ψ : ℝ → ℝ) (K : STV → ℝ) (x : ℝ) (z : STV) : cvR (fun y => ψ (x + y)) K z = cvR ψ K (z.1, x + z.2.1, z.2.2) := by
  unfold cvR
  rw [← integral_add_left_eq_self (fun y => ψ y * K (z.1, x + z.2.1 - y, z.2.2)) x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  congr 3; ring

/-- The sources that belong to test functions, as elements of the space. -/
lemma src_el {a b l M : ℝ} (hl : 0 ≤ l) {K : STV → ℝ} (hK : Bd K) (h0 : ∀ z : STV, z.1 ∉ Ico a b → K z = 0)
    (hM : 0 ≤ M) (hv : ∀ z : STV, M < ‖z.2.2‖ → K z = 0) (hfin : N2 a b (-l) (rn 1) (aE K) ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : (ℝ → ℝ) → ZS (wp4' a b (-l)), ∀ ψ, Tst ψ → (∀ z, ev (L ψ) z = (sM z.2.2)⁻¹ * cvR ψ K z) ∧ ‖L ψ‖ ≤ C * ∫ y, |ψ y| := by
  obtain ⟨hKm, A, hA, hKA⟩ := hK
  have hn := nu0_pos
  -- a bound for the weights at bounded velocities
  have hsinv : ∀ v : Vec3, ‖v‖ ≤ M → (sM v)⁻¹ ≤ (Real.sqrt kA * Real.exp (-M ^ 2 / 4))⁻¹ := fun v hv => by
    have := Real.sqrt_pos.mpr kA_pos
    refine inv_anti₀ (by positivity) ?_
    rw [sM_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) this.le
    have := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith
  set σ := (Real.sqrt kA * Real.exp (-M ^ 2 / 4))⁻¹ with hσ
  have hσ0 : 0 < σ := by have := Real.sqrt_pos.mpr kA_pos; positivity
  have hw : ∀ v : Vec3, ‖v‖ ≤ M → nu0 * ((1 + M) ^ 4)⁻¹ ≤ nuM v * wt 4 v := fun v hv => by
    have ha := ang_pos v
    refine mul_le_mul (nu0_le v) ?_ (by positivity) (nuM_pos v).le
    have e : wt 4 v = (ang v ^ 4)⁻¹ := by unfold wt; rw [Real.rpow_neg ha.le]; norm_cast
    rw [e]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (ang_le_box hv) 4)
  set ω := nu0 * ((1 + M) ^ 4)⁻¹ with hω
  have hω0 : 0 < ω := by positivity
  set N := (N2 a b (-l) (rn 1) (aE K)).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set C := σ * (A / ω) + σ * N with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ ψ, Tst ψ → ∃ u : ZS (wp4' a b (-l)), (∀ z, ev u z = (sM z.2.2)⁻¹ * cvR ψ K z) ∧ ‖u‖ ≤ C * ∫ y, |ψ y| := fun ψ hψ => by
    set I := ∫ y, |ψ y| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun y => abs_nonneg _
    have hψm : Measurable ψ := hψ.1.continuous.measurable
    have hIE : (∫⁻ y, ENNReal.ofReal |ψ y|) = ENNReal.ofReal I :=
      (ofReal_integral_eq_lintegral_ofReal hψ.int.abs (Eventually.of_forall fun y => abs_nonneg _)).symm
    have hψE : Measurable fun y => ENNReal.ofReal |ψ y| := (continuous_abs.measurable.comp hψm).ennreal_ofReal
    -- the function vanishes for large velocities and outside of the window
    have hv0 : ∀ z : STV, M < ‖z.2.2‖ → cvR ψ K z = 0 := fun z hz => by
      unfold cvR
      have : ∀ y, ψ y * K (z.1, z.2.1 - y, z.2.2) = 0 := fun y => by rw [hv (z.1, z.2.1 - y, z.2.2) hz, mul_zero]
      simp only [this, integral_zero]
    have ht0 : ∀ z : STV, z.1 ∉ Ico a b → cvR ψ K z = 0 := fun z hz => by
      unfold cvR
      have : ∀ y, ψ y * K (z.1, z.2.1 - y, z.2.2) = 0 := fun y => by rw [h0 (z.1, z.2.1 - y, z.2.2) hz, mul_zero]
      simp only [this, integral_zero]
    have habs : ∀ z, aE (cvR ψ K) z ≤ cnv (fun y => ENNReal.ofReal |ψ y|) (aE K) z := fun z => by
      unfold aE cvR cnv
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => le_of_eq ?_)
      rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    have hpt : ∀ z, aE (fun z => (sM z.2.2)⁻¹ * cvR ψ K z) z ≤ ENNReal.ofReal σ * cnv (fun y => ENNReal.ofReal |ψ y|) (aE K) z := fun z => by
      by_cases hz : ‖z.2.2‖ ≤ M
      · refine le_trans ?_ (mul_le_mul_right (habs z) _)
        unfold aE
        rw [abs_mul, abs_of_pos (inv_pos.mpr (sM_pos _)), ← ENNReal.ofReal_mul hσ0.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsinv _ hz) (abs_nonneg _))
      · change ENNReal.ofReal |(sM z.2.2)⁻¹ * cvR ψ K z| ≤ _
        rw [hv0 z (not_le.mp hz), mul_zero, abs_zero, ENNReal.ofReal_zero]; exact bot_le
    have hfm : Measurable fun z : STV => (sM z.2.2)⁻¹ * cvR ψ K z :=
      (sM_meas.comp (by fun_prop : Measurable fun z : STV => z.2.2)).inv.mul (cvR_meas hψm hKm)
    refine mk4' hfm
      (fun z hz => by rw [ht0 z hz, mul_zero]) (mul_nonneg hC0 hI0) ?_ ?_
    · refine sup'_of fun z hz => ?_
      by_cases hzv : ‖z.2.2‖ ≤ M
      · have h1 : |cvR ψ K z| ≤ I * A := by
          have h2 := habs z
          have h3 : cnv (fun y => ENNReal.ofReal |ψ y|) (aE K) z ≤ ENNReal.ofReal (I * A) := by
            unfold cnv
            calc _ ≤ ∫⁻ y, ENNReal.ofReal |ψ y| * ENNReal.ofReal A := lintegral_mono fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hKA _)) _
              _ = _ := by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hIE, ENNReal.ofReal_mul hI0]
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h2.trans h3)
        have h4 := hw z.2.2 hzv
        have h5 : 1 ≤ Real.exp (-(-l * (z.1 - a))) := Real.one_le_exp (by nlinarith [hz.1])
        have h6 : 0 < nuM z.2.2 * wt 4 z.2.2 := mul_pos (nuM_pos _) (wt_pos 4 _)
        rw [abs_mul, abs_of_pos (inv_pos.mpr (sM_pos _))]
        calc _ ≤ σ * (I * A) := mul_le_mul (hsinv _ hzv) h1 (abs_nonneg _) hσ0.le
          _ = (σ * (A / ω)) * I * (1 * ω) := by field_simp
          _ ≤ (C * I) * (Real.exp (-(-l * (z.1 - a))) * (nuM z.2.2 * wt 4 z.2.2)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hI0) (mul_le_mul h5 h4 hω0.le (Real.exp_pos _).le) (by positivity) (by positivity)
              rw [hC]; have : 0 ≤ σ * N := by positivity
              linarith
      · rw [hv0 z (not_le.mp hzv), mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hC0 hI0) (mul_nonneg (Real.exp_pos _).le (mul_pos (nuM_pos _) (wt_pos 4 _)).le)
    · have hKE := aE_meas hKm
      calc _ ≤ N2 a b (-l) (rn 1) (fun z => ENNReal.ofReal σ * cnv (fun y => ENNReal.ofReal |ψ y|) (aE K) z) := N2_mono fun z _ => hpt z
        _ ≤ ENNReal.ofReal σ * N2 a b (-l) (rn 1) (cnv (fun y => ENNReal.ofReal |ψ y|) (aE K)) := by
            refine N2_le ENNReal.ofReal_ne_top fun t _ => ?_
            rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
            exact lintegral_mono fun z => le_of_eq (by ring)
        _ ≤ ENNReal.ofReal σ * (ENNReal.ofReal I * N2 a b (-l) (rn 1) (aE K)) := by
            refine mul_le_mul_right ?_ _
            rw [← hIE]
            exact N2_le (by rw [hIE]; exact ENNReal.ofReal_ne_top) fun t _ => cnv_sq hψE hKE (rn_meas 1) t
        _ = ENNReal.ofReal (σ * N * I) := by
            rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hI0, ← ENNReal.ofReal_mul hσ0.le]; congr 1; ring
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hI0)
            rw [hC]; have : 0 ≤ σ * (A / ω) := by positivity
            linarith
  classical
  refine ⟨C, hC0, fun ψ => if h : Tst ψ then (key ψ h).choose else 0, fun ψ hψ => ?_⟩
  simp only [dif_pos hψ]
  exact (key ψ hψ).choose_spec

/-- The curve of the translated sources is smooth. -/
lemma src_curve {a b l M : ℝ} (hl : 0 ≤ l) {K : STV → ℝ} (hK : Bd K) (h0 : ∀ z : STV, z.1 ∉ Ico a b → K z = 0)
    (hM : 0 ≤ M) (hv : ∀ z : STV, M < ‖z.2.2‖ → K z = 0) (hfin : N2 a b (-l) (rn 1) (aE K) ≠ ⊤) {φ : ℝ → ℝ} (hφ : Tst φ) :
    ∃ σ : ℝ → ZS (wp4' a b (-l)), ContDiff ℝ (⊤ : ℕ∞) σ ∧ ∀ x z, ev (σ x) z = (sM z.2.2)⁻¹ * cvR φ K (z.1, x + z.2.1, z.2.2) := by
  obtain ⟨C, hC, L, hL⟩ := src_el hl hK h0 hM hv hfin
  have hint : ∀ {ψ : ℝ → ℝ}, Tst ψ → ∀ z : STV, Integrable fun y => ψ y * K (z.1, z.2.1 - y, z.2.2) := fun hψ z => cvR_int hψ.int hK z
  have hsub : ∀ ψ χ, Tst ψ → Tst χ → L (fun y => ψ y - χ y) = L ψ - L χ := fun ψ χ hψ hχ => ev_ext fun z => by
    rw [(hL _ (hψ.sub hχ)).1, ev_sub, (hL _ hψ).1, (hL _ hχ).1, ← mul_sub]
    congr 1
    unfold cvR
    rw [← integral_sub (hint hψ z) (hint hχ z)]
    exact integral_congr_ae (Eventually.of_forall fun y => sub_mul _ _ _)
  have hsmul : ∀ (c : ℝ) ψ, Tst ψ → L (fun y => c * ψ y) = c • L ψ := fun c ψ hψ => ev_ext fun z => by
    rw [(hL _ (hψ.smul c)).1, ev_smul, (hL _ hψ).1, mul_left_comm]
    congr 1
    unfold cvR
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)
  refine ⟨fun x => L fun y => φ (x + y), mol_curve L hC hsub hsmul (fun ψ hψ => (hL ψ hψ).2) hφ, fun x z => ?_⟩
  rw [(hL _ (hφ.shift x)).1, cvR_shift]

/-! ### The fixed point -/

lemma duh_congr {a : ℝ} {q q' : STV → ℝ} {z : STV} (h : ∀ r ∈ Ioc a z.1, q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) = q' (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)) :
    duh a q z = duh a q' z :=
  setIntegral_congr_fun measurableSet_Ioc fun r hr => by dsimp only; rw [h r hr]

lemma ev_oL {a b γ : ℝ} {oL : ZS (wp4' a b γ) →L[ℝ] ZS (wp4 a b γ)} (h : ∀ q z, ev (oL q) z = win a b (duh a (ev q)) z)
    {q : ZS (wp4' a b γ)} {f : STV → ℝ} (hf : ∀ z : STV, z.1 ∈ Ico a b → ev q z = f z) (z : STV) : ev (oL q) z = win a b (duh a f) z := by
  rw [h]
  exact win_congr fun hz => duh_congr fun r hr => hf _ ⟨hr.1.le, hr.2.trans_lt hz.2⟩

/-- The equation of the smooth part with a truncated nonlinearity. -/
def TEq (δ : ℝ) {a b γ : ℝ} (S : ZS (wp4' a b γ)) (g : ZS (wp4 a b γ)) : Prop :=
  ∀ z, ev g z = win a b (duh a fun y => Kt (ev g) y + Gm (tr δ 4 (ev g)) (tr δ 4 (ev g)) y + ev S y) z

/-- The smooth part with a truncated nonlinearity, as a fixed point. -/
theorem trunc_exists : ∃ l δ₀ : ℝ, 0 < l ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ {a b δ : ℝ}, 0 < δ → δ ≤ δ₀ →
    (∃ (oL : ZS (wp4' a b (-l)) →L[ℝ] ZS (wp4 a b (-l))) (oK : ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4' a b (-l)))
      (oG : ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4' a b (-l))),
      (∀ q z, ev (oL q) z = win a b (duh a (ev q)) z) ∧ (∀ u z, ev (oK u) z = win a b (Kt (ev u)) z) ∧
      (∀ u w z, ev (oG u w) z = win a b (Gm (ev u) (ev w)) z) ∧ (∀ u, ‖oL (oK u)‖ ≤ 1 / 4 * ‖u‖) ∧
      (∀ (u w : ZS (wp4 a b (-l))), PB 4 δ (ev w) → ‖oL (oG u w)‖ ≤ 1 / 8 * ‖u‖)) ∧
    (∀ S : ZS (wp4' a b (-l)), ∃ g : ZS (wp4 a b (-l)), TEq δ S g) ∧
    ∀ (S S' : ZS (wp4' a b (-l))) (g g' : ZS (wp4 a b (-l))), TEq δ S g → TEq δ S' g' → ‖g - g'‖ ≤ 2 * ‖S - S'‖ := by
  obtain ⟨CK, CG, hCK, hCG, hops⟩ := ops
  obtain ⟨CG', hCG', hGe⟩ := est_G
  set l := 4 * CK with hl
  have hl0 : 0 < l := by positivity
  set δ₀ := min 1 (min (1 / (8 * CG)) (1 / (8 * CG'))) with hδ
  refine ⟨l, δ₀, hl0, by positivity, min_le_left _ _, fun {a b δ} hδ0 hδδ => ?_⟩
  have hδ1 : CG * δ ≤ 1 / 8 := by
    have : δ ≤ 1 / (8 * CG) := hδδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc CG * δ ≤ CG * (1 / (8 * CG)) := mul_le_mul_of_nonneg_left this hCG.le
      _ = 1 / 8 := by field_simp
  have hδ2 : CG' * δ ≤ 1 / 8 := by
    have : δ ≤ 1 / (8 * CG') := hδδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc CG' * δ ≤ CG' * (1 / (8 * CG')) := mul_le_mul_of_nonneg_left this hCG'.le
      _ = 1 / 8 := by field_simp
  obtain ⟨oL, oK, oG, h1, h2, h3, h4, h5, h6⟩ := hops (a := a) (b := b) hl0
  have hCKl : CK / l = 1 / 4 := by rw [hl]; field_simp
  have h5' : ∀ u, ‖oL (oK u)‖ ≤ 1 / 4 * ‖u‖ := fun u => by rw [← hCKl]; exact h5 u
  refine ⟨⟨oL, oK, oG, h1, h2, h3, h5', fun u w hw => (h4 _).trans ((h6 u w δ hw).trans (mul_le_mul_of_nonneg_right hδ1 (norm_nonneg _)))⟩, ?_⟩
  -- the truncated operator
  have hGm : ∀ {f g : STV → ℝ} {c : ℝ} (u : ZS (wp4 a b (-l))), Measurable f → (∀ z, |f z| ≤ |ev u z|) → PB 4 c g →
      Ninf a b (-l) (sg' 4) (aE (win a b (Gm f g))) ≤ ENNReal.ofReal (CG' * c * ‖u‖) ∧
      N2 a b (-l) (rn 1) (aE (win a b (Gm f g))) ≤ ENNReal.ofReal (CG' * c * ‖u‖) := fun {f g c} u hf hfu hg => by
    have hc := hg.nonneg
    have hum := aE_meas (ev_meas u)
    have hpt : ∀ z : STV, z.1 ∈ Ico a b → aE (win a b (Gm f g)) z ≤ ENNReal.ofReal c * lft gT (aE (ev u)) z := fun z _ =>
      (win_abs _ z).trans ((Gm_abs hf hg z).trans (mul_le_mul_right (gT_mono (fun w => ENNReal.ofReal_le_ofReal (hfu _)) _) _))
    have e : ENNReal.ofReal (CG' * c * ‖u‖) = ENNReal.ofReal c * (ENNReal.ofReal CG' * ENNReal.ofReal ‖u‖) := by
      rw [← ENNReal.ofReal_mul hCG'.le, ← ENNReal.ofReal_mul hc]; congr 1; ring
    rw [e]
    constructor
    · refine (Ninf_mono hpt).trans (((np_sup 4 a b (-l)).smul' ENNReal.ofReal_ne_top).trans (mul_le_mul_right ?_ _))
      exact ((hGe a b (-l) _ hum).1).trans (mul_le_mul_right (ev4_sup u) _)
    · refine (N2_mono hpt).trans ((N2_le (ρ' := rn 1) (G := lft gT (aE (ev u))) ENNReal.ofReal_ne_top fun t _ => ?_).trans (mul_le_mul_right ?_ _))
      · rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        exact lintegral_mono fun z => le_of_eq (by ring)
      · exact ((hGe a b (-l) _ hum).2).trans (mul_le_mul_right (ev4_L2 u) _)
  have hT : ∀ u : ZS (wp4 a b (-l)), PB 4 δ (tr δ 4 (ev u)) := fun u => tr_PB hδ0.le 4 (ev_meas u)
  have hex : ∀ u : ZS (wp4 a b (-l)), ∃ w : ZS (wp4' a b (-l)), ∀ z, ev w z = win a b (Gm (tr δ 4 (ev u)) (tr δ 4 (ev u))) z := fun u => by
    have h := hGm u (hT u).1 (tr_le hδ0.le 4 (ev u)) (hT u)
    obtain ⟨w, hw, _⟩ := mk4' (win_meas (Gm_meas (hT u).1 (hT u).1)) (fun z hz => win_off hz) (by positivity) h.1 h.2
    exact ⟨w, hw⟩
  choose W hW using hex
  have hWl : ∀ u w, ‖W u - W w‖ ≤ 1 / 4 * ‖u - w‖ := fun u w => by
    have hf : Measurable fun z => tr δ 4 (ev u) z - tr δ 4 (ev w) z := (hT u).1.sub (hT w).1
    have h := hGm (u - w) hf (fun z => by rw [ev_sub]; exact tr_lip δ 4 _ _ z) ((hT u).add (hT w))
    have hv : ∀ z, ev (W u - W w) z = win a b (Gm (fun z => tr δ 4 (ev u) z - tr δ 4 (ev w) z) fun z => tr δ 4 (ev u) z + tr δ 4 (ev w) z) z := fun z => by
      rw [ev_sub, hW, hW]
      by_cases hz : z.1 ∈ Ico a b
      · rw [win_on hz, win_on hz, win_on hz]; exact Gm_quad (hT u) (hT w) z
      · rw [win_off hz, win_off hz, win_off hz, sub_zero]
    refine (norm4' _ hv (by positivity) h.1 h.2).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith
  have hval : ∀ (S : ZS (wp4' a b (-l))) (g : ZS (wp4 a b (-l))) (z : STV), ev (oL (oK g + W g + S)) z =
      win a b (duh a fun y => Kt (ev g) y + Gm (tr δ 4 (ev g)) (tr δ 4 (ev g)) y + ev S y) z := fun S g z =>
    ev_oL h1 (fun z hz => by rw [ev_add, ev_add, h2, hW, win_on hz, win_on hz]) z
  have hTE : ∀ (S : ZS (wp4' a b (-l))) (g : ZS (wp4 a b (-l))), TEq δ S g → g = oL (oK g + W g + S) := fun S g h =>
    ev_ext fun z => (h z).trans (hval S g z).symm
  refine ⟨fun S => ?_, fun S S' g g' hg hg' => ?_⟩
  swap
  · have e : g - g' = oL (oK (g - g')) + oL (W g - W g') + oL (S - S') := by
      nth_rewrite 1 [hTE S g hg, hTE S' g' hg']
      rw [← map_add, ← map_add, ← map_sub, map_sub oK]
      congr 1; abel
    have h8 := h5' (g - g')
    have h9 := (h4 (W g - W g')).trans (hWl g g')
    have h10 := h4 (S - S')
    have h11 : ‖g - g'‖ ≤ ‖oL (oK (g - g'))‖ + ‖oL (W g - W g')‖ + ‖oL (S - S')‖ := by
      nth_rewrite 1 [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  -- the contraction
  let Φ : ZS (wp4 a b (-l)) → ZS (wp4 a b (-l)) := fun u => oL (oK u + W u + S)
  have hc : ContractingWith ⟨1 / 2, by norm_num⟩ Φ := by
    have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
    refine ⟨by exact_mod_cast hhalf, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e : Φ u - Φ w = oL (oK (u - w)) + oL (W u - W w) := by
      simp only [Φ]
      rw [← map_add, ← map_sub, map_sub oK]
      congr 1; abel
    rw [e]
    change _ ≤ 1 / 2 * ‖u - w‖
    refine (norm_add_le _ _).trans ?_
    have := h5' (u - w)
    have := (h4 (W u - W w)).trans (hWl u w)
    linarith
  refine ⟨hc.fixedPoint Φ, fun z => ?_⟩
  set g := hc.fixedPoint Φ with hg
  have hfix : g = Φ g := hc.fixedPoint_isFixedPt.symm
  have h7 : ev g z = ev (Φ g) z := by rw [← hfix]
  rw [h7]
  exact hval S g z

end DiffusionWaves.SplitAux
