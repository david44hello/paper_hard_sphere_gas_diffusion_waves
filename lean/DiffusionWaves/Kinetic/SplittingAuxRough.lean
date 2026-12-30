-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxQ

public import DiffusionWaves.Kinetic.SplittingAuxSpace

public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic

@[expose] public section

/-! # The rough part: existence and decay -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Truncation and restriction in time -/

/-- The truncation at `± δ ⟨v⟩^{-p}`. -/
noncomputable def tr (δ p : ℝ) (u : STV → ℝ) (z : STV) : ℝ := max (-(δ * wt p z.2.2)) (min (δ * wt p z.2.2) (u z))

lemma tr_PB {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ) {u : STV → ℝ} (hu : Measurable u) : PB p δ (tr δ p u) := by
  have hw : Measurable fun z : STV => δ * wt p z.2.2 := by have := wt_meas p; fun_prop
  refine ⟨hw.neg.max (hw.min hu), fun z => ?_⟩
  have h0 : 0 ≤ δ * wt p z.2.2 := mul_nonneg hδ (wt_pos p _).le
  unfold tr
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma tr_lip (δ p : ℝ) (u w : STV → ℝ) (z : STV) : |tr δ p u z - tr δ p w z| ≤ |u z - w z| := by
  unfold tr
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

lemma tr_eq {δ p : ℝ} {u : STV → ℝ} {z : STV} (h : |u z| ≤ δ * wt p z.2.2) : tr δ p u z = u z := by
  unfold tr
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma tr_le {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ) (u : STV → ℝ) (z : STV) : |tr δ p u z| ≤ |u z| := by
  have h := tr_lip δ p u (fun _ => 0) z
  have h0 : tr δ p (fun _ => 0) z = 0 := tr_eq (by rw [abs_zero]; exact mul_nonneg hδ (wt_pos p _).le)
  rwa [h0, sub_zero, sub_zero] at h

/-- The restriction to the times in `[a, b)`. -/
noncomputable def win (a b : ℝ) (f : STV → ℝ) : STV → ℝ := {z : STV | z.1 ∈ Ico a b}.indicator f

lemma win_on {a b : ℝ} {f : STV → ℝ} {z : STV} (hz : z.1 ∈ Ico a b) : win a b f z = f z :=
  indicator_of_mem (show z ∈ {z : STV | z.1 ∈ Ico a b} from hz) f

lemma win_off {a b : ℝ} {f : STV → ℝ} {z : STV} (hz : z.1 ∉ Ico a b) : win a b f z = 0 :=
  indicator_of_notMem (show z ∉ {z : STV | z.1 ∈ Ico a b} from hz) f

lemma win_meas {a b : ℝ} {f : STV → ℝ} (hf : Measurable f) : Measurable (win a b f) := hf.indicator (measurable_fst measurableSet_Ico)

/-! ### The free evolution of the datum -/

/-- `e^{-ν (t - a)} d₀(x - (t - a) v₁, v)`. -/
noncomputable def fre (a : ℝ) (d₀ : Phase → ℝ) (z : STV) : ℝ := Real.exp (-(nuM z.2.2 * (z.1 - a))) * d₀ (z.2.1 - (z.1 - a) * z.2.2 0, z.2.2)

lemma fre_meas (a : ℝ) {d₀ : Phase → ℝ} (h : Measurable d₀) : Measurable (fre a d₀) := by
  have hn := nuM_meas
  exact (by fun_prop : Measurable fun z : STV => Real.exp (-(nuM z.2.2 * (z.1 - a)))).mul (h.comp (by fun_prop))

lemma fre_sup {p a b γ D : ℝ} (hγ : γ ≤ nu0) {d₀ : Phase → ℝ} (h : ∀ z, |d₀ z| ≤ D * wt p z.2) :
    Ninf a b γ (sg p) (aE (fre a d₀)) ≤ ENNReal.ofReal D := by
  refine Ninf_le fun z hz => ?_
  have ha := ang_pos z.2.2
  unfold sg aE fre
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht : 0 ≤ z.1 - a := sub_nonneg.mpr hz.1
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h (0, 0))) (wt_pos p _)
  have h1 : Real.exp (γ * (z.1 - a)) * Real.exp (-(nuM z.2.2 * (z.1 - a))) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith [nu0_le z.2.2])
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ = (Real.exp (γ * (z.1 - a)) * Real.exp (-(nuM z.2.2 * (z.1 - a)))) * (ang z.2.2 ^ p * |d₀ (z.2.1 - (z.1 - a) * z.2.2 0, z.2.2)|) := by ring
    _ ≤ 1 * (ang z.2.2 ^ p * (D * wt p z.2.2)) := by
        refine mul_le_mul h1 (mul_le_mul_of_nonneg_left (h _) (Real.rpow_nonneg ha.le _)) (by positivity) zero_le_one
    _ = D * (ang z.2.2 ^ p * wt p z.2.2) := by ring
    _ = D := by rw [wt_cancel, mul_one]

lemma fre_sq {p a b γ h' : ℝ} (hh : 0 ≤ h') (hγ : γ ≤ nu0 / 4) {d₀ : Phase → ℝ} (hd : Measurable d₀)
    (h : (∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 2) * d₀ z ^ 2)) ≤ ENNReal.ofReal h') :
    N2 a b γ (rh p) (aE (fre a d₀)) ≤ ENNReal.ofReal (1 + h') := by
  have hn := nuM_meas
  have hang := measurable_ang
  have hn0 := nu0_pos
  let W : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (nuM z.2) * ENNReal.ofReal (ang z.2 ^ (p + 2) * d₀ z ^ 2)
  have hW : Measurable W := by unfold W; fun_prop
  have h1 : I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * (rh p z.2.2 * aE (fre a d₀) z ^ 2)) ≤ ENNReal.ofReal h' := by
    calc _ ≤ ∫⁻ t in Ico a b, ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(nuM z.2) * (t - a))) * W (z.1 - (t - a) * z.2 0, z.2) := by
          refine setLIntegral_mono' measurableSet_Ico fun t ht => lintegral_mono fun z => ?_
          have ht0 : 0 ≤ t - a := sub_nonneg.mpr ht.1
          have ha := ang_pos z.2
          have hv := nuM_pos z.2
          unfold rh aE fre W
          dsimp only
          rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul hv.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul]
          set e := d₀ (z.1 - (t - a) * z.2 0, z.2) ^ 2 with he
          have he0 : 0 ≤ e := sq_nonneg _
          have h2 : Real.exp (2 * γ * (t - a)) * Real.exp (((2 : ℕ) : ℝ) * -(nuM z.2 * (t - a))) ≤ Real.exp (-(nuM z.2) * (t - a)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            push_cast
            nlinarith [nu0_le z.2]
          calc _ = (Real.exp (2 * γ * (t - a)) * Real.exp (((2 : ℕ) : ℝ) * -(nuM z.2 * (t - a)))) * (nuM z.2 * (ang z.2 ^ (p + 2) * e)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ∫⁻ t in Ico a b, ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(nuM z.2) * (t - a))) * W z := by
          refine lintegral_congr fun t => ?_
          exact shift_lint (F := fun z : Phase => ENNReal.ofReal (Real.exp (-(nuM z.2) * (t - a))) * W z) (by fun_prop) (t - a)
      _ ≤ ∫⁻ t in Ici a, ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(nuM z.2) * (t - a))) * W z := lintegral_mono_set Ico_subset_Ici_self
      _ = ∫⁻ z : Phase, ∫⁻ t in Ici a, ENNReal.ofReal (Real.exp (-(nuM z.2) * (t - a))) * W z :=
          lintegral_lintegral_swap (by fun_prop : Measurable fun q : ℝ × Phase => ENNReal.ofReal (Real.exp (-(nuM q.2.2) * (q.1 - a))) * W q.2).aemeasurable
      _ = ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 2) * d₀ z ^ 2) := by
          refine lintegral_congr fun z => ?_
          have hv := nuM_pos z.2
          rw [lintegral_mul_const _ (by fun_prop), time_B (g := fun s => ENNReal.ofReal (Real.exp (-(nuM z.2) * s))) a, exp_mass hv]
          unfold W
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hv).le, inv_mul_cancel₀ hv.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := h
  unfold N2
  refine (half_mono (h1.trans ?_)).trans (le_of_eq (sq_half (ENNReal.ofReal (1 + h'))))
  rw [← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### Linearity of the right side -/

lemma cvR_sub {ε : ℝ} {φ : ℝ → ℝ} (hφ : Mol ε φ) {F G : STV → ℝ} (hF : Bd F) (hG : Bd G) (z : STV) :
    cvR φ (fun y => F y - G y) z = cvR φ F z - cvR φ G z := by
  unfold cvR
  rw [← integral_sub (cvR_int hφ.int hF z) (cvR_int hφ.int hG z)]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_sub _ _ _)

lemma kap_sub (H : CitedInputs) {p A B : ℝ} (hp : 6 < p) {f g : STV → ℝ} (hf : PB p A f) (hg : PB p B g) (z : STV) :
    opR kap (fun y => f y - g y) z = opR kap f z - opR kap g z := by
  unfold opR
  rw [← integral_sub (kap_int H hp (hf.slice z.1 z.2.1) z.2.2) (kap_int H hp (hg.slice z.1 z.2.1) z.2.2)]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_sub _ _ _)

lemma linR_sub (H : CitedInputs) {p A A' B ε : ℝ} (hp : 6 < p) (hB : 0 < B) {φ : ℝ → ℝ} (hφ : Mol ε φ) {f g q q' : STV → ℝ}
    (hf : PB p A f) (hg : PB p A' g) (z : STV) :
    linR B φ f q z - linR B φ g q' z = linR B φ (fun y => f y - g y) (fun y => q y - q' y) z := by
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB
  have hp0 : 0 ≤ p := by linarith
  have h1 : opR (kS B) (fun y => f y - g y) = fun y => opR (kS B) f y - opR (kS B) g y :=
    funext fun y => opR_sub hk (hf.bd hp0) (hg.bd hp0) y
  unfold linR
  rw [kap_sub H hp hf hg, h1, cvR_sub hφ (Bd.opR hk (hf.bd hp0)) (Bd.opR hk (hg.bd hp0))]
  ring

lemma linR_bd (H : CitedInputs) {p A B ε : ℝ} (hp : 6 < p) (hB : 0 < B) {φ : ℝ → ℝ} (hφ : Mol ε φ) {f q : STV → ℝ}
    (hf : PB p A f) (hq : Bd q) : Bd (linR B φ f q) := by
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB
  exact ((kap_bd H hp hf).sub (Bd.cvR hφ (Bd.opR hk (hf.bd (by linarith))))).add hq

/-! ### The contraction -/

/-- The nonlinear term with a truncation. -/
noncomputable def ntr (δ p : ℝ) (c u : STV → ℝ) : STV → ℝ := Qb (tr δ p u) (fun y => 2 * c y - tr δ p u y)

/-- The map whose fixed point is the rough part. -/
noncomputable def PhiR (a b δ p B : ℝ) (φ : ℝ → ℝ) (d₀ : Phase → ℝ) (c u : STV → ℝ) : STV → ℝ :=
  win a b fun z => fre a d₀ z + duh a (linR B φ u (ntr δ p c u)) z

lemma ntr_sub {p δ ε : ℝ} (hp : 6 < p) (hδ : 0 ≤ δ) {c u w : STV → ℝ} (hc : PB p ε c) (hu : Measurable u) (hw : Measurable w) (z : STV) :
    ntr δ p c u z - ntr δ p c w z = Qb (fun y => tr δ p u y - tr δ p w y) (fun y => 2 * c y - (tr δ p u y + tr δ p w y)) z :=
  Q_quad hp ((tr_PB hδ p hu).slice z.1 z.2.1) ((tr_PB hδ p hw).slice z.1 z.2.1)
    (((hc.slice z.1 z.2.1).smul 2)) z.2.2

lemma two_PB {p ε : ℝ} {c : STV → ℝ} (hc : PB p ε c) : PB p (2 * ε) (fun y => 2 * c y) :=
  ⟨hc.1.const_mul 2, fun z => by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_assoc]; exact mul_le_mul_of_nonneg_left (hc.2 z) two_pos.le⟩

lemma ntr_bd (H : CitedInputs) {p δ ε : ℝ} (hp : 6 < p) (hδ : 0 ≤ δ) {c u : STV → ℝ} (hc : PB p ε c) (hu : Measurable u) : Bd (ntr δ p c u) :=
  Qb_bd H hp (tr_PB hδ p hu) ((two_PB hc).sub (tr_PB hδ p hu))

lemma kS_out {B : ℝ} (hB : 0 < B) (G : STV → ℝ) {z : STV} (hz : ¬ ‖z.2.2‖ ≤ 2 * B) : opR (kS B) G z = 0 := by
  unfold opR
  have : ∀ w, kS B z.2.2 w * G (z.1, z.2.1, w) = 0 := fun w => by rw [kS_supp hB (Or.inl (not_le.mp hz).le), zero_mul]
  simp only [this, integral_zero]

set_option maxHeartbeats 1000000 in
/-- The map is a contraction in both norms with a large weight in time. -/
lemma PhiR_contr (H : CitedInputs) {p : ℝ} (hp : 6 < p) {η B : ℝ} (hη : 0 < η) (hη1 : η < 1) (hB : 1 ≤ B)
    (hrest : ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
      ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (kop (kRE B)) G) ≤ ENNReal.ofReal (1 - η) * N G) :
    ∃ l δ₁ : ℝ, 0 < l ∧ 0 < δ₁ ∧ ∀ {ε' : ℝ} {φ : ℝ → ℝ}, Mol ε' φ → ∀ {a b δ ε : ℝ}, 0 ≤ δ → δ ≤ δ₁ → 0 ≤ ε → ε ≤ δ₁ →
      ∀ {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b (-l) N N' → ∀ (d₀ : Phase → ℝ) {c u w : STV → ℝ} {A : ℝ}, PB p ε c → PB p A u → PB p A w →
        N (aE fun z => PhiR a b δ p B φ d₀ c u z - PhiR a b δ p B φ d₀ c w z) ≤ ENNReal.ofReal (1 - η / 2) * N (aE fun z => u z - w z) := by
  have hn := nu0_pos
  have hn1 := nu1_pos
  have hB0 : 0 < B := by linarith
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB0
  obtain ⟨s, hs, hbox⟩ := box_schur hp0 (by linarith : 0 ≤ 2 * B)
  obtain ⟨CT, hCT, htail⟩ := tail_norm H hp
  set l := 8 * (Cb * s) * (nu1 * (1 + 2 * B)) / η with hl
  have hl0 : 0 < l := by positivity
  set δ₁ := η / (16 * CT) with hδ₁
  refine ⟨l, δ₁, hl0, by positivity, fun {ε' φ} hφ {a b δ ε} hδ hδ1 hε hε1 {N N'} hN d₀ {c u w A} hc hu hw => ?_⟩
  set g : STV → ℝ := fun z => u z - w z with hg
  have hgP : PB p (A + A) g := hu.sub hw
  set q : STV → ℝ := fun z => ntr δ p c u z - ntr δ p c w z with hq
  have hqb : Bd q := (ntr_bd H hp hδ hc hu.1).sub (ntr_bd H hp hδ hc hw.1)
  set K := opR (kS B) g with hK
  have hKb : Bd K := Bd.opR hk (hgP.bd hp0)
  have hφm : Measurable fun y => ENNReal.ofReal (φ y) := hφ.meas.ennreal_ofReal
  have hmassφ : (∫⁻ y, ENNReal.ofReal (φ y)) ≠ ⊤ := by rw [hφ.mass]; exact ENNReal.one_ne_top
  have hgm := aE_meas hgP.1
  have hKm := aE_meas hKb.1
  have hcK := cnv_meas hφm hKm
  set F₁ : STV → ℝ≥0∞ := lft (kop (kRE B)) (aE g) with hF₁
  set F₂ : STV → ℝ≥0∞ := fun z => aE K z + cnv (fun y => ENNReal.ofReal (φ y)) (aE K) z with hF₂
  set F₃ : STV → ℝ≥0∞ := fun z => ENNReal.ofReal (4 * δ₁) * lft (QT p) (aE g) z with hF₃
  have m1 : Measurable F₁ := lft_kop_meas (kRE_meas B) hgm
  have m2 : Measurable F₂ := hKm.add hcK
  have m3 : Measurable F₃ := (lft_QT_meas p hgm).const_mul _
  -- the pointwise bound for the right side
  have hpt : ∀ y, aE (linR B φ g q) y ≤ (F₁ y + F₂ y) + F₃ y := fun y => by
    have h2 : linR B φ g q = fun y => ((opR kap g y - K y) + (K y - cvR φ K y)) + q y := by funext y; unfold linR; ring
    rw [h2]
    refine (aE_add (fun y => (opR kap g y - K y) + (K y - cvR φ K y)) q y).trans (add_le_add ?_ ?_)
    · refine (aE_add (fun y => opR kap g y - K y) (fun y => K y - cvR φ K y) y).trans (add_le_add (kap_rest H hp hgP B y) ?_)
      have h3 : aE (fun y => K y - cvR φ K y) y ≤ aE K y + aE (cvR φ K) y := by
        unfold aE; rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
      exact h3.trans (add_le_add le_rfl (cvR_abs hφ.nonneg K y))
    · have h4 : aE q y = aE (Qb (fun y => tr δ p u y - tr δ p w y) (fun y => 2 * c y - (tr δ p u y + tr δ p w y))) y := by
        unfold aE; rw [hq]; dsimp only; rw [ntr_sub hp hδ hc hu.1 hw.1]
      rw [h4]
      have hcc := ((two_PB hc).sub ((tr_PB hδ p hu.1).add (tr_PB hδ p hw.1))).mono (B := 4 * δ₁) (by linarith)
      refine (Qb_abs ((tr_PB hδ p hu.1).1.sub (tr_PB hδ p hw.1).1) hcc y).trans (mul_le_mul_right (QT_mono p (fun v => ?_) _) _)
      exact ENNReal.ofReal_le_ofReal (tr_lip δ p u w _)
  -- the function on the window
  have hon : ∀ z : STV, z.1 ∈ Ico a b → aE (fun z => PhiR a b δ p B φ d₀ c u z - PhiR a b δ p B φ d₀ c w z) z ≤
      duK expK a (fun y => (F₁ y + F₂ y) + F₃ y) z := fun z hz => by
    have e : PhiR a b δ p B φ d₀ c u z - PhiR a b δ p B φ d₀ c w z = duh a (linR B φ g q) z := by
      unfold PhiR
      rw [win_on hz, win_on hz, add_sub_add_left_eq_sub,
        ← duh_sub (linR_bd H hp hB0 hφ hu (ntr_bd H hp hδ hc hu.1)) (linR_bd H hp hB0 hφ hw (ntr_bd H hp hδ hc hw.1))]
      congr 1
      funext y
      exact linR_sub H hp hB0 hφ hu hw y
    have e' : aE (fun z => PhiR a b δ p B φ d₀ c u z - PhiR a b δ p B φ d₀ c w z) z = ENNReal.ofReal |duh a (linR B φ g q) z| :=
      congrArg (fun x => ENNReal.ofReal |x|) e
    rw [e']
    exact (duh_abs a _ z).trans (duK_mono fun r _ => hpt _)
  have hEm : Measurable (Function.uncurry expK) := expK_meas
  -- the first and the third term
  have hmass1 : ∀ v, (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (-l * s))) ≤ 1 * ENNReal.ofReal (nuM v)⁻¹ := fun v => by
    refine (expK_mass_le (by linarith) v).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_le_one]
    refine max_le le_rfl (inv_le_one_of_one_le₀ ?_)
    have : 0 ≤ l / nu0 := by positivity
    rw [neg_div]; linarith
  have t1 : N (duK expK a F₁) ≤ ENNReal.ofReal (1 - η) * N (aE g) := by
    refine (hN.duh hEm ENNReal.one_ne_top hmass1 m1).trans ?_
    rw [one_mul]; exact hrest hN hgm
  have t3 : N (duK expK a F₃) ≤ ENNReal.ofReal (η / 4) * N (aE g) := by
    refine (hN.duh hEm ENNReal.one_ne_top hmass1 m3).trans ?_
    rw [one_mul]
    refine (hN.smul' ENNReal.ofReal_ne_top).trans ((mul_le_mul_right (htail hN hgm) _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [hδ₁]; field_simp; norm_num
  -- the second term lives on bounded velocities
  have hF₂0 : ∀ z : STV, ¬ ‖z.2.2‖ ≤ 2 * B → F₂ z = 0 := fun z hz => by
    have h1 : ∀ x : ℝ, aE K (z.1, x, z.2.2) = 0 := fun x => by
      unfold aE; rw [hK, kS_out hB0 g (z := (z.1, x, z.2.2)) hz, abs_zero, ENNReal.ofReal_zero]
    rw [hF₂]; dsimp only; unfold cnv
    simp only [h1, mul_zero, lintegral_zero, add_zero]
  let θ : Vec3 → ℝ → ℝ≥0∞ := fun v s => bx (2 * B) v * expK v s
  have hθ : Measurable (Function.uncurry θ) := by
    have h : Measurable fun q : Vec3 × ℝ => bx (2 * B) q.1 * Function.uncurry expK q := ((bx_meas (2 * B)).comp measurable_fst).mul hEm
    exact h
  have hd2 : ∀ z, duK expK a F₂ z = duK θ a F₂ z := fun z => by
    unfold duK
    refine lintegral_congr fun r => ?_
    by_cases hv : ‖z.2.2‖ ≤ 2 * B
    · simp only [θ, bx_one hv, one_mul]
    · rw [hF₂0 (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) hv, mul_zero, mul_zero]
  have hmass2 : ∀ v, (∫⁻ s in Ici (0 : ℝ), θ v s * ENNReal.ofReal (Real.exp (-l * s))) ≤
      ENNReal.ofReal (nu1 * (1 + 2 * B) / l) * ENNReal.ofReal (nuM v)⁻¹ := fun v => by
    by_cases hv : ‖v‖ ≤ 2 * B
    · simp only [θ, bx_one hv, one_mul]
      have hvp := nuM_pos v
      rw [expK_mass (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : nuM v ≤ nu1 * (1 + 2 * B) := (nuM_le v).trans (mul_le_mul_of_nonneg_left (ang_le_box hv) hn1.le)
      calc (nuM v - -l)⁻¹ ≤ l⁻¹ := inv_anti₀ hl0 (by linarith)
        _ = nuM v / l * (nuM v)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    · simp only [θ, bx_zero hv, zero_mul, lintegral_zero]; exact bot_le
  have hKn : N' (aE K) ≤ ENNReal.ofReal (Cb * s) * N (aE g) := by
    calc _ ≤ N' (fun z => ENNReal.ofReal Cb * lft (kop (kBx (2 * B))) (aE g) z) := hN.mono' fun z _ => by
          refine (opR_abs (hk.le le_rfl) g z).trans (le_of_eq ?_)
          unfold lft kop
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun w => by ring
      _ ≤ ENNReal.ofReal Cb * (ENNReal.ofReal s * N (aE g)) := (hN.smul' ENNReal.ofReal_ne_top).trans (mul_le_mul_right (hbox hN hgm) _)
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCb.le]
  have t2 : N (duK expK a F₂) ≤ ENNReal.ofReal (η / 4) * N (aE g) := by
    calc _ = N (duK θ a F₂) := by congr 1; exact funext hd2
      _ ≤ ENNReal.ofReal (nu1 * (1 + 2 * B) / l) * N' F₂ := hN.duh hθ ENNReal.ofReal_ne_top hmass2 m2
      _ ≤ ENNReal.ofReal (nu1 * (1 + 2 * B) / l) * (ENNReal.ofReal (Cb * s) * N (aE g) + ENNReal.ofReal (Cb * s) * N (aE g)) := by
          refine mul_le_mul_right ((hN.add' hKm hcK).trans (add_le_add hKn ?_)) _
          refine (hN.conv' hφm hmassφ hKm).trans ?_
          rw [hφ.mass, one_mul]; exact hKn
      _ = _ := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [hl]; field_simp; ring
  calc _ ≤ N (fun z => (duK expK a F₁ z + duK expK a F₂ z) + duK expK a F₃ z) := hN.mono fun z hz => (hon z hz).trans (le_of_eq
        ((duK_add hEm a (show Measurable fun y => F₁ y + F₂ y from m1.add m2) F₃ z).trans
          (congrArg (fun x => x + duK expK a F₃ z) (duK_add hEm a m1 F₂ z))))
    _ ≤ (N (duK expK a F₁) + N (duK expK a F₂)) + N (duK expK a F₃) :=
        (hN.add ((duK_meas hEm a m1).add (duK_meas hEm a m2)) (duK_meas hEm a m3)).trans
          (add_le_add (hN.add (duK_meas hEm a m1) (duK_meas hEm a m2)) le_rfl)
    _ ≤ (ENNReal.ofReal (1 - η) * N (aE g) + ENNReal.ofReal (η / 4) * N (aE g)) + ENNReal.ofReal (η / 4) * N (aE g) :=
        add_le_add (add_le_add t1 t2) t3
    _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
        congr 2; ring

end DiffusionWaves.SplitAux
