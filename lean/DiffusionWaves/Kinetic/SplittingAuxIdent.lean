-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRoughB

public import DiffusionWaves.Kinetic.SplittingAuxOps

import Mathlib.Tactic

@[expose] public section

/-! # Uniqueness: the perturbation is the sum of the rough and the smooth part -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The operators do not see null sets -/

lemma lft_zero {T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞} (hT : ∀ {G : STV → ℝ≥0∞}, Measurable G → Measurable (lft T G)) {p C : ℝ}
    (h : ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, rh' p v * T G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rh p w * G w ^ 2)
    {G : STV → ℝ≥0∞} (hG : Measurable G) {t : ℝ} (h0 : ∀ᵐ z : Phase, G (t, z) = 0) : ∀ᵐ z : Phase, lft T G (t, z) = 0 := by
  have h1 := sq_lift hT h hG t
  have h2 : (∫⁻ z : Phase, rh p z.2 * G (t, z) ^ 2) = 0 := by
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [h0] with z hz
    simp [hz]
  rw [h2, mul_zero, nonpos_iff_eq_zero] at h1
  have hm : Measurable fun z : Phase => rh' p z.2 * lft T G (t, z) ^ 2 := by
    have h3 := rh'_meas p
    have h4 : Measurable fun z : Phase => lft T G (t, z) := (hT hG).comp measurable_prodMk_left
    fun_prop
  rw [lintegral_eq_zero_iff hm] at h1
  filter_upwards [h1] with z hz
  have h5 : rh' p z.2 ≠ 0 := by
    unfold rh'
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (inv_pos.mpr (nuM_pos _)) (Real.rpow_pos_of_pos (ang_pos _) _)
  simpa [h5] using hz

lemma kbE_sq (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ C : ℝ, ∀ G : Vec3 → ℝ≥0∞, Measurable G →
    (∫⁻ v, rh' p v * kop kbE G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rh p w * G w ^ 2 := by
  obtain ⟨r, hr, hrow⟩ := row_all H hp
  obtain ⟨c, hc, hcol⟩ := column H.carleman
  refine ⟨r * (1 + c), fun G hG => ?_⟩
  have h1 := schur (by linarith : 0 ≤ r) (by linarith : 0 ≤ 1 + c) kbE_meas MeasurableSet.univ (fun v _ => hrow v) (fun G hG => by
    have := hcol 1 univ zero_le_one MeasurableSet.univ (fun v _ => by rw [one_mul]; exact one_le_pow₀ (one_le_ang v)) G hG
    rwa [mul_one] at this) hG
  rw [Measure.restrict_univ] at h1
  exact h1

lemma kap_ae (H : CitedInputs) {p : ℝ} (hp : 6 < p) {u : STV → ℝ} (hu : Measurable u) {t : ℝ} (h0 : ∀ᵐ z : Phase, u (t, z) = 0) :
    ∀ᵐ z : Phase, opR kap u (t, z) = 0 := by
  obtain ⟨C, hC⟩ := kbE_sq H hp
  have h1 : ∀ᵐ z : Phase, aE u (t, z) = 0 := h0.mono fun z hz => by unfold aE; rw [hz, abs_zero, ENNReal.ofReal_zero]
  filter_upwards [lft_zero (fun hG => lft_kop_meas kbE_meas hG) hC (aE_meas hu) h1] with z hz
  have h2 := opR_abs (l := kbE) (fun v w => ENNReal.ofReal_le_ofReal (kap_abs v w)) u (t, z)
  rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
  exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))

lemma Qb_ae (H : CitedInputs) {p A : ℝ} (hp : 6 < p) {u Y : STV → ℝ} (hu : Measurable u) (hY : PB p A Y) {t : ℝ} (h0 : ∀ᵐ z : Phase, u (t, z) = 0) :
    ∀ᵐ z : Phase, Qb u Y (t, z) = 0 := by
  obtain ⟨C, hC, h⟩ := QT_sq H hp
  have h1 : ∀ᵐ z : Phase, aE u (t, z) = 0 := h0.mono fun z hz => by unfold aE; rw [hz, abs_zero, ENNReal.ofReal_zero]
  filter_upwards [lft_zero (fun hG => lft_QT_meas p hG) h (aE_meas hu) h1] with z hz
  have h2 := Qb_abs hu hY (t, z)
  rw [hz, mul_zero, nonpos_iff_eq_zero] at h2
  unfold aE at h2
  rw [ENNReal.ofReal_eq_zero] at h2
  exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))

lemma duh_ae {q : STV → ℝ} (hq : Measurable q) {a t : ℝ} (h0 : ∀ r ∈ Ioc a t, ∀ᵐ z : Phase, q (r, z) = 0) : ∀ᵐ z : Phase, duh a q (t, z) = 0 := by
  have hn := nuM_meas
  have hqm := aE_meas hq
  have h1 := duK_slice expK_meas a t hqm (ρ := fun _ => 1) measurable_const (m := fun v => ENNReal.ofReal (nuM v)⁻¹) (by fun_prop) (fun v => by
    have := mass_nu (le_refl (0 : ℝ)) v
    simpa using this)
  have h2 : (∫⁻ r in Ioc a t, ∫⁻ z : Phase, 1 * ENNReal.ofReal (nuM z.2)⁻¹ * expK z.2 (t - r) * aE q (r, z) ^ 2) = 0 := by
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Pi.zero_apply, lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [h0 r hr] with z hz
    unfold aE; rw [hz]; simp
  rw [h2, nonpos_iff_eq_zero] at h1
  have hm : Measurable fun z : Phase => duK expK a (aE q) (t, z) := (duK_meas expK_meas a hqm).comp measurable_prodMk_left
  rw [lintegral_eq_zero_iff (by fun_prop)] at h1
  filter_upwards [h1] with z hz
  have h3 : duK expK a (aE q) (t, z) = 0 := by simpa using hz
  have h4 := duh_abs a q (t, z)
  rw [h3, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h4
  exact abs_eq_zero.mp (le_antisymm h4 (abs_nonneg _))

/-! ### The contraction for the whole operator `𝒦` -/

/-- With a large weight in time the equation with the whole operator is a contraction. -/
lemma kap_contr (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ l δ₁ θ : ℝ, 0 < l ∧ 0 < δ₁ ∧ 0 < θ ∧ θ < 1 ∧ ∀ {a b : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞},
    NP p a b (-l) N N' → ∀ {g q : STV → ℝ} {A : ℝ}, PB p A g → Bd q → (∀ z, aE q z ≤ ENNReal.ofReal δ₁ * lft (QT p) (aE g) z) →
      N (aE (duh a fun y => opR kap g y + q y)) ≤ ENNReal.ofReal θ * N (aE g) := by
  have hn := nu0_pos
  have hn1 := nu1_pos
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨η, B, hη, hη1, hB, hrest⟩ := rest_norm H hp
  have hB0 : 0 < B := by linarith
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB0
  obtain ⟨s, hs, hbox⟩ := box_schur hp0 (by linarith : 0 ≤ 2 * B)
  obtain ⟨CT, hCT, htail⟩ := tail_norm H hp
  set l := 4 * (Cb * s) * (nu1 * (1 + 2 * B)) / η with hl
  have hl0 : 0 < l := by positivity
  set δ₁ := η / (4 * CT) with hδ₁
  refine ⟨l, δ₁, 1 - η / 2, hl0, by positivity, by linarith, by linarith, fun {a b N N'} hN {g q A} hg hq hqq => ?_⟩
  set K := opR (kS B) g with hK
  have hKb : Bd K := Bd.opR hk (hg.bd hp0)
  have hgm := aE_meas hg.1
  have hKm := aE_meas hKb.1
  set F₁ : STV → ℝ≥0∞ := lft (kop (kRE B)) (aE g) with hF₁
  set F₂ : STV → ℝ≥0∞ := aE K with hF₂
  set F₃ : STV → ℝ≥0∞ := fun z => ENNReal.ofReal δ₁ * lft (QT p) (aE g) z with hF₃
  have m1 : Measurable F₁ := lft_kop_meas (kRE_meas B) hgm
  have m3 : Measurable F₃ := (lft_QT_meas p hgm).const_mul _
  have hpt : ∀ y, aE (fun y => opR kap g y + q y) y ≤ (F₁ y + F₂ y) + F₃ y := fun y => by
    have h2 : (fun y => opR kap g y + q y) = fun y => ((opR kap g y - K y) + K y) + q y := by funext y; ring
    rw [h2]
    refine (aE_add (fun y => (opR kap g y - K y) + K y) q y).trans (add_le_add ?_ (hqq y))
    exact (aE_add (fun y => opR kap g y - K y) K y).trans (add_le_add (kap_rest H hp hg B y) le_rfl)
  have hEm : Measurable (Function.uncurry expK) := expK_meas
  have hmass1 : ∀ v, (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (-l * s))) ≤ 1 * ENNReal.ofReal (nuM v)⁻¹ := fun v => by
    rw [one_mul]; exact mass_nu (by linarith) v
  have t1 : N (duK expK a F₁) ≤ ENNReal.ofReal (1 - η) * N (aE g) := by
    refine (hN.duh hEm ENNReal.one_ne_top hmass1 m1).trans ?_
    rw [one_mul]; exact hrest hN hgm
  have t3 : N (duK expK a F₃) ≤ ENNReal.ofReal (η / 4) * N (aE g) := by
    refine (hN.duh hEm ENNReal.one_ne_top hmass1 m3).trans ?_
    rw [one_mul]
    refine (hN.smul' ENNReal.ofReal_ne_top).trans ((mul_le_mul_right (htail hN hgm) _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [hδ₁]; field_simp
  have hF₂0 : ∀ z : STV, ¬ ‖z.2.2‖ ≤ 2 * B → F₂ z = 0 := fun z hz => by
    rw [hF₂]; unfold aE; rw [hK, kS_out hB0 g hz, abs_zero, ENNReal.ofReal_zero]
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
      refine (mass_l hl0 v).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : nuM v ≤ nu1 * (1 + 2 * B) := (nuM_le v).trans (mul_le_mul_of_nonneg_left (ang_le_box hv) hn1.le)
      calc l⁻¹ = nuM v / l * (nuM v)⁻¹ := by field_simp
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
      _ ≤ ENNReal.ofReal (nu1 * (1 + 2 * B) / l) * N' F₂ := hN.duh hθ ENNReal.ofReal_ne_top hmass2 hKm
      _ ≤ ENNReal.ofReal (nu1 * (1 + 2 * B) / l) * (ENNReal.ofReal (Cb * s) * N (aE g)) := mul_le_mul_right hKn _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [hl]; field_simp
  calc _ ≤ N (fun z => (duK expK a F₁ z + duK expK a F₂ z) + duK expK a F₃ z) := hN.mono fun z _ =>
        ((duh_abs a _ z).trans (duK_mono fun r _ => hpt _)).trans (le_of_eq
          ((duK_add hEm a (show Measurable fun y => F₁ y + F₂ y from m1.add hKm) F₃ z).trans
            (congrArg (fun x => x + duK expK a F₃ z) (duK_add hEm a m1 F₂ z))))
    _ ≤ (N (duK expK a F₁) + N (duK expK a F₂)) + N (duK expK a F₃) :=
        (hN.add ((duK_meas hEm a m1).add (duK_meas hEm a hKm)) (duK_meas hEm a m3)).trans
          (add_le_add (hN.add (duK_meas hEm a m1) (duK_meas hEm a hKm)) le_rfl)
    _ ≤ (ENNReal.ofReal (1 - η) * N (aE g) + ENNReal.ofReal (η / 4) * N (aE g)) + ENNReal.ofReal (η / 4) * N (aE g) :=
        add_le_add (add_le_add t1 t2) t3
    _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
        congr 2; ring

/-- A solution of the homogeneous equation that vanishes at the start is zero. -/
theorem homog_zero (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ {a T A δ : ℝ} {w Y : STV → ℝ}, PB p A w → PB p δ Y → δ ≤ δ₁ →
    (∀ t ∈ Ico a T, ∀ᵐ z : Phase, w (t, z) = duh a (fun y => opR kap w y + Qb w Y y) (t, z)) → ∀ t ∈ Ico a T, ∀ᵐ z : Phase, w (t, z) = 0 := by
  obtain ⟨l, δ₁, θ, hl, hδ₁, hθ0, hθ1, hcon⟩ := kap_contr H hp
  have hp0 : 0 ≤ p := by linarith
  refine ⟨δ₁, hδ₁, fun {a T A δ w Y} hw hY hδ heq => ?_⟩
  have hA := hw.nonneg
  -- the weighted bounds improve by the factor `θ`
  let Bnd : ℝ → Prop := fun C => ∀ t ∈ Ico a T, ∀ᵐ z : Phase, |w (t, z)| ≤ C * (Real.exp (-(-l * (t - a))) * wt p z.2)
  have hstep : ∀ C, 0 ≤ C → Bnd C → Bnd (θ * C) := fun C hC hb => by
    let S : Set STV := {z | z.1 ∈ Ico a T ∧ |w z| ≤ C * (Real.exp (-(-l * (z.1 - a))) * wt p z.2.2)}
    have hS : MeasurableSet S := by
      have h1 := hw.1
      have h2 := wt_meas p
      exact (measurable_fst measurableSet_Ico).inter (measurableSet_le (continuous_abs.measurable.comp h1) (by fun_prop))
    let u : STV → ℝ := S.indicator w
    have hum : Measurable u := hw.1.indicator hS
    have huP : PB p A u := ⟨hum, fun z => by
      by_cases hz : z ∈ S
      · simp only [u, indicator_of_mem hz]; exact hw.2 z
      · simp only [u, indicator_of_notMem hz, abs_zero]; exact mul_nonneg hA (wt_pos p _).le⟩
    have hue : ∀ r ∈ Ico a T, ∀ᵐ z : Phase, w (r, z) - u (r, z) = 0 := fun r hr => (hb r hr).mono fun z hz => by
      have : (r, z) ∈ S := ⟨hr, hz⟩
      simp only [u, indicator_of_mem this, sub_self]
    have hNu : Ninf a T (-l) (sg p) (aE u) ≤ ENNReal.ofReal C := sup_of fun z hz => by
      by_cases hzS : z ∈ S
      · simp only [u, indicator_of_mem hzS]; exact hzS.2
      · simp only [u, indicator_of_notMem hzS, abs_zero]
        exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (wt_pos p _).le)
    have hub : Bd (fun y => opR kap u y + Qb u Y y) := (kap_bd H hp huP).add (Qb_bd H hp huP hY)
    have hwb : Bd (fun y => opR kap w y + Qb w Y y) := (kap_bd H hp hw).add (Qb_bd H hp hw hY)
    have hNd := (hcon (np_sup p a T (-l)) huP (Qb_bd H hp huP hY) (fun z => (Qb_abs hum hY z).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hδ) _))).trans (mul_le_mul_right hNu _)
    rw [← ENNReal.ofReal_mul hθ0.le] at hNd
    intro t ht
    have hdiff : ∀ᵐ z : Phase, duh a (fun y => (opR kap w y + Qb w Y y) - (opR kap u y + Qb u Y y)) (t, z) = 0 := by
      refine duh_ae (hwb.1.sub hub.1) fun r hr => ?_
      have hrT : r ∈ Ico a T := ⟨hr.1.le, hr.2.trans_lt ht.2⟩
      have hwu : Measurable fun z => w z - u z := hw.1.sub hum
      filter_upwards [kap_ae H hp hwu (hue r hrT), Qb_ae H hp hwu hY (hue r hrT)] with z h1 h2
      have e1 : opR kap (fun z => w z - u z) (r, z) = opR kap w (r, z) - opR kap u (r, z) := kap_sub H hp hw huP (r, z)
      have e2 : Qb (fun z => w z - u z) Y (r, z) = Qb w Y (r, z) - Qb u Y (r, z) :=
        Qbilin_sub hp (hw.slice r z.1) (huP.slice r z.1) (hY.slice r z.1) z.2
      rw [e1] at h1
      rw [e2] at h2
      change (opR kap w (r, z) + Qb w Y (r, z)) - (opR kap u (r, z) + Qb u Y (r, z)) = 0
      linarith
    filter_upwards [heq t ht, hdiff] with z h1 h2
    rw [duh_sub hwb hub] at h2
    have h3 : w (t, z) = duh a (fun y => opR kap u y + Qb u Y y) (t, z) := by rw [h1]; linarith
    rw [h3]
    exact sup_to (mul_nonneg hθ0.le hC) hNd (z := (t, z)) ht
  have h0 : Bnd A := fun t ht => Eventually.of_forall fun z => (hw.2 (t, z)).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (wt_pos p _).le (Real.one_le_exp (by nlinarith [ht.1]))) hA)
  have hall : ∀ n : ℕ, Bnd (θ ^ n * A) := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := hstep (θ ^ n * A) (by positivity) ih
      rwa [← mul_assoc, ← pow_succ'] at this
  intro t ht
  have hae : ∀ᵐ z : Phase, ∀ n : ℕ, |w (t, z)| ≤ θ ^ n * A * (Real.exp (-(-l * (t - a))) * wt p z.2) := ae_all_iff.mpr fun n => hall n t ht
  filter_upwards [hae] with z hz
  have hlim : Tendsto (fun n : ℕ => θ ^ n * A * (Real.exp (-(-l * (t - a))) * wt p z.2)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const A).mul_const (Real.exp (-(-l * (t - a))) * wt p z.2)
    simpa using this
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim hz) (abs_nonneg _))

end DiffusionWaves.SplitAux
