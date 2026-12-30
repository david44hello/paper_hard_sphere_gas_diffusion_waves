-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxKer

public import BoltzmannRelaxation.Proofs.PartG

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Rows and columns of the kernels, and Schur's lemma -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Positive operators -/

/-- The operator with the kernel `k ≥ 0`. -/
noncomputable def kop (k : Vec3 → Vec3 → ℝ≥0∞) (G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ := ∫⁻ w, k v w * G w

/-- The gain term of two nonnegative functions. -/
noncomputable def QE (F G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (F (vPost v w σ.1) * G (wPost v w σ.1)) ∂sphereProb

/-- The collision frequency of a nonnegative function. -/
noncomputable def nE (G : Vec3 → ℝ≥0∞) (v : Vec3) : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal ‖v - w‖ * G w

/-- The Maxwellian as an extended number. -/
noncomputable def ME (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal (stdGas v)

noncomputable def kbE (v w : Vec3) : ℝ≥0∞ := ENNReal.ofReal (kbar v w)

lemma ME_meas : Measurable ME := std_meas.ennreal_ofReal

lemma kbE_meas : Measurable (Function.uncurry kbE) := kbar_meas.ennreal_ofReal

lemma kop_mono {k : Vec3 → Vec3 → ℝ≥0∞} {F G : Vec3 → ℝ≥0∞} (h : ∀ w, F w ≤ G w) (v : Vec3) : kop k F v ≤ kop k G v :=
  lintegral_mono fun w => mul_le_mul_right (h w) _

lemma kop_mono_ker {k l : Vec3 → Vec3 → ℝ≥0∞} {G : Vec3 → ℝ≥0∞} {v : Vec3} (h : ∀ w, k v w ≤ l v w) : kop k G v ≤ kop l G v :=
  lintegral_mono fun w => mul_le_mul_left (h w) _

lemma slice_meas {k : Vec3 → Vec3 → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) (v : Vec3) : Measurable (k v) :=
  hk.comp (measurable_const.prodMk measurable_id)

lemma sec_meas {k : Vec3 → Vec3 → ℝ} (hk : Measurable (Function.uncurry k)) (v : Vec3) : Measurable (k v) :=
  hk.comp (measurable_const.prodMk measurable_id)

lemma post_meas : Measurable fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1 := by unfold vPost; fun_prop

lemma post_meas' : Measurable fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1 := by unfold wPost; fun_prop

lemma QE_int_meas {F G : Vec3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (F (vPost q.1.1 q.1.2 q.2.1) * G (wPost q.1.1 q.1.2 q.2.1)) :=
  (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
    ((hF.comp post_meas).mul (hG.comp post_meas'))

lemma QE_meas {F G : Vec3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) : Measurable (QE F G) :=
  Measurable.lintegral_prod_right' (f := fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖q.1 - q.2‖ * (F (vPost q.1 q.2 σ.1) * G (wPost q.1 q.2 σ.1)) ∂sphereProb)
    (Measurable.lintegral_prod_right' (QE_int_meas hF hG))

lemma nE_meas {G : Vec3 → ℝ≥0∞} (hG : Measurable G) : Measurable (nE G) :=
  Measurable.lintegral_prod_right' (f := fun q : Vec3 × Vec3 => ENNReal.ofReal ‖q.1 - q.2‖ * G q.2) (by fun_prop)

lemma QE_mono {F F' G G' : Vec3 → ℝ≥0∞} (h : ∀ w, F w ≤ F' w) (h' : ∀ w, G w ≤ G' w) (v : Vec3) : QE F G v ≤ QE F' G' v :=
  lintegral_mono fun _ => lintegral_mono fun _ => mul_le_mul_right (mul_le_mul' (h _) (h' _)) _

lemma nE_mono {G G' : Vec3 → ℝ≥0∞} (h' : ∀ w, G w ≤ G' w) (v : Vec3) : nE G v ≤ nE G' v :=
  lintegral_mono fun _ => mul_le_mul_right (h' _) _

lemma vPost_neg (v w σ : Vec3) : vPost v w (-σ) = wPost v w σ := by simp [vPost, wPost, sub_eq_add_neg]

lemma wPost_neg (v w σ : Vec3) : wPost v w (-σ) = vPost v w σ := by simp [vPost, wPost, sub_eq_add_neg]

lemma sphere_neg {F : Vec3 → ℝ≥0∞} (hF : Measurable F) : (∫⁻ σ : Sphere2, F (-σ.1) ∂sphereProb) = ∫⁻ σ : Sphere2, F σ.1 ∂sphereProb :=
  sphereProb_neg_mp.lintegral_comp (f := fun σ : Sphere2 => F σ.1) (hF.comp measurable_subtype_coe)

lemma QE_swap {F G : Vec3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (v : Vec3) : QE F G v = QE G F v := by
  unfold QE
  refine lintegral_congr fun w => ?_
  have hm : Measurable fun σ : Vec3 => ENNReal.ofReal ‖v - w‖ * (F (vPost v w σ) * G (wPost v w σ)) := by
    have h1 : Measurable fun σ : Vec3 => vPost v w σ := by unfold vPost; fun_prop
    have h2 : Measurable fun σ : Vec3 => wPost v w σ := by unfold wPost; fun_prop
    exact ((hF.comp h1).mul (hG.comp h2)).const_mul _
  rw [← sphere_neg hm]
  refine lintegral_congr fun σ => ?_
  rw [vPost_neg, wPost_neg, mul_comm (F _)]

/-! ### The gain term with the Maxwellian has the kernel `kD` -/

lemma gain_kernel (hZ5 : ZhuCarlemanZ5) {f : Vec3 → ℝ} (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w) (v : Vec3) :
    QE ME (fun w => ENNReal.ofReal (f w)) v = ∫⁻ w, ENNReal.ofReal (kD v w) * ENNReal.ofReal (f w) := by
  have hq : QE ME (fun w => ENNReal.ofReal (f w)) v = QplusENN stdGas f v := by
    unfold QE QplusENN ME
    refine lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (std_pos _).le]
  rw [hq]
  have hDv : Measurable (kD v) := sec_meas kD_meas v
  have hpt : ∀ w, ENNReal.ofReal (kD v w) * ENNReal.ofReal (f w) = ENNReal.ofReal (kD v w * f w) :=
    fun w => (ENNReal.ofReal_mul (kD_nonneg v w)).symm
  simp_rw [hpt]
  have hApos : 0 < 2 * 1 * kA := by have := kA_pos; positivity
  have hH : Measurable (fun w : Vec3 => ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (kD v w * f w)) :=
    ((measurable_const.sub measurable_id).norm.ennreal_ofReal).mul ((hDv.mul hf).ennreal_ofReal)
  have he : (∫⁻ w : Vec3, ENNReal.ofReal (kD v w * f w)) =
      ∫⁻ w : Vec3, (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (kD v w * f w)) / ENNReal.ofReal ‖v - w‖ := by
    refine lintegral_congr_ae ((grad_ae_ne v).mono fun w hw => ?_)
    dsimp only
    have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
    rw [mul_comm (ENNReal.ofReal ‖v - w‖), ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top]
  unfold stdGas
  rw [grad_gain_spherical hZ5 1 1 0 one_pos one_pos f hf hf0 v, he, lintegral_div_norm_eq_sphere_radial v _ hH]
  refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have hsm : Measurable (fun s : ℝ => ENNReal.ofReal s * ENNReal.ofReal (f (v + s • ω.1))) :=
    measurable_id.ennreal_ofReal.mul ((hf.comp (measurable_const.add (measurable_id.smul_const ω.1))).ennreal_ofReal)
  rw [gradTail_eval 1 1 _ one_pos one_pos, gradRay, ← lintegral_const_mul _ hsm]
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  dsimp only
  have hs0 : 0 < s := hs
  have hω : ‖ω.1‖ = 1 := by simp
  have hd : ‖v - (v + s • ω.1)‖ = s := by
    rw [norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hω, mul_one]
  have hray := gradGainDensity_ray 1 1 0 v ω s hs0
  change kD v (v + s • ω.1) = _ at hray
  change 0 < 2 * 1 * (1 * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2)) at hApos
  have hmul : ENNReal.ofReal ‖v - (v + s • ω.1)‖ * ENNReal.ofReal (kD v (v + s • ω.1) * f (v + s • ω.1)) =
      ENNReal.ofReal (2 * 1 * (1 * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(inner ℝ (v - 0) ω.1) ^ 2 / (2 * 1))) * ENNReal.ofReal (f (v + s • ω.1)) := by
    rw [hd, ← ENNReal.ofReal_mul hs0.le, hray, ← ENNReal.ofReal_mul (mul_nonneg hApos.le (Real.exp_pos _).le)]
    congr 1
    field_simp
  rw [hmul, mul_left_comm]

lemma gain_kernel' (hZ5 : ZhuCarlemanZ5) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) (hGt : ∀ w, G w ≠ ⊤) (v : Vec3) :
    QE ME G v = ∫⁻ w, ENNReal.ofReal (kD v w) * G w := by
  have h := gain_kernel hZ5 (f := fun w => (G w).toReal) hG.ennreal_toReal (fun w => ENNReal.toReal_nonneg) v
  simpa only [ENNReal.ofReal_toReal (hGt _)] using h

lemma kop_kbar (hZ5 : ZhuCarlemanZ5) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) (hGt : ∀ w, G w ≠ ⊤) (v : Vec3) :
    kop kbE G v = 2 * QE ME G v + ME v * nE G v := by
  have hDv : Measurable (kD v) := sec_meas kD_meas v
  rw [gain_kernel' hZ5 hG hGt v, nE, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  unfold kop
  refine lintegral_congr fun w => ?_
  unfold kbE kbar ME
  rw [ENNReal.ofReal_add (mul_nonneg two_pos.le (kD_nonneg v w)) (mul_nonneg (std_pos v).le (norm_nonneg _)),
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul (std_pos v).le, ENNReal.ofReal_ofNat]
  ring

/-! ### Rows -/

lemma nE_wt {p : ℝ} (hp : 6 < p) (v : Vec3) : nE (wE p) v = ENNReal.ofReal (nu (wt p) v) := by
  have hi := near_frequency_integrable hp zero_le_one (vb_near (vb_wt p)) v
  unfold nE nu wE
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (wt_pos p w).le)]
  exact lintegral_congr fun w => (ENNReal.ofReal_mul (norm_nonneg _)).symm

lemma QE_real {p A B : ℝ} (hp : 6 < p) {f g : Vec3 → ℝ} (hf : VB p A f) (hg : VB p B g) (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v)
    (v : Vec3) : QE (fun w => ENNReal.ofReal (f w)) (fun w => ENNReal.ofReal (g w)) v = ENNReal.ofReal (Qplus f g v) := by
  obtain ⟨hi, he⟩ := near_kernel_integral hp hf.nonneg hg.nonneg (vb_near hf) (vb_near hg) 0 v
  rw [zero_mul, add_zero] at he
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by
    unfold nearKernel
    rw [zero_mul, add_zero]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hf0 _) (hg0 _))), lintegral_prod _ hi.1.aemeasurable.ennreal_ofReal]
  unfold QE nearKernel
  refine lintegral_congr fun w => lintegral_congr fun σ => ?_
  rw [zero_mul, add_zero, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hf0 _)]

/-- The gain term and the collision frequency of `⟨v⟩^{-p}`. -/
lemma tail_bounds (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, QE (wE p) (wE p) v ≤ ENNReal.ofReal (C * (ang v * wt p v)) ∧ nE (wE p) v ≤ ENNReal.ofReal (C * ang v) := by
  obtain ⟨C, hC, h⟩ := near_tail_coefficient H.gainLoss hp
  refine ⟨C + 2 * ∫ w, nearWeight w, by
    have : 0 ≤ ∫ w, nearWeight w := integral_nonneg fun w => by unfold nearWeight; positivity
    positivity, fun v => ⟨?_, ?_⟩⟩
  · have h1 := h v
    have hq : QE (wE p) (wE p) v = _ :=
      QE_real hp (vb_wt p) (vb_wt p) (fun w => (wt_pos p w).le) (fun w => (wt_pos p w).le) v
    rw [hq]
    refine ENNReal.ofReal_le_ofReal ?_
    change ang v ^ p * (Qplus (wt p) (wt p) v + wt p v * nu (wt p) v) ≤ C * ang v at h1
    have h2 : 0 ≤ nu (wt p) v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (wt_pos p w).le
    have h3 := mul_le_mul_of_nonneg_right h1 (wt_pos p v).le
    have h4 : ang v ^ p * (Qplus (wt p) (wt p) v + wt p v * nu (wt p) v) * wt p v =
        Qplus (wt p) (wt p) v + wt p v * nu (wt p) v := by
      rw [mul_right_comm, wt_cancel, one_mul]
    rw [h4] at h3
    have h5 : 0 ≤ ∫ w, nearWeight w := integral_nonneg fun w => by unfold nearWeight; positivity
    have h6 := mul_pos (ang_pos v) (wt_pos p v)
    nlinarith [mul_nonneg (wt_pos p v).le h2, mul_nonneg h5 h6.le]
  · rw [nE_wt hp]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (le_abs_self _).trans (near_frequency_bound hp zero_le_one (vb_near (vb_wt p)) v)
    nlinarith [ang_pos v]

lemma row_real (H : CitedInputs) {p : ℝ} (hp : 6 < p) (v : Vec3) :
    kop kbE (wE p) v = ENNReal.ofReal (2 * Qplus stdGas (wt p) v + stdGas v * nu (wt p) v) := by
  obtain ⟨K, hK, hM⟩ := std_wt p
  have h1 : QE ME (wE p) v = _ := QE_real hp hM (vb_wt p) (fun w => (std_pos w).le) (fun w => (wt_pos p w).le) v
  have h0 : 0 ≤ Qplus stdGas (wt p) v :=
    integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (std_pos _).le (wt_pos p _).le)
  have h2 : 0 ≤ nu (wt p) v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (wt_pos p w).le
  rw [kop_kbar H.carleman (wE_meas p) (fun w => ENNReal.ofReal_ne_top), h1, nE_wt hp, ME,
    ENNReal.ofReal_add (mul_nonneg two_pos.le h0) (mul_nonneg (std_pos v).le h2), ENNReal.ofReal_mul two_pos.le,
    ENNReal.ofReal_mul (std_pos v).le, ENNReal.ofReal_ofNat]

lemma row_all (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v, kop kbE (wE p) v ≤ ENNReal.ofReal (C * (nuM v * wt p v)) := by
  obtain ⟨K, hK, hM⟩ := std_wt p
  obtain ⟨C, hC, h⟩ := tail_bounds H hp
  have hn := nu0_pos
  refine ⟨3 * K * C / nu0 + 1, by have : 0 ≤ 3 * K * C / nu0 := by positivity
                                  linarith, fun v => ?_⟩
  have hME : ∀ w, ME w ≤ ENNReal.ofReal K * wE p w := fun w => by
    unfold ME wE; rw [← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM.2 w))
  have hQ : QE ME (wE p) v ≤ ENNReal.ofReal K * QE (wE p) (wE p) v := by
    unfold QE
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun σ => ?_
    calc _ ≤ ENNReal.ofReal ‖v - w‖ * (ENNReal.ofReal K * wE p (vPost v w σ.1) * wE p (wPost v w σ.1)) := by gcongr; exact hME _
      _ = _ := by ring
  rw [kop_kbar H.carleman (wE_meas p) (fun w => ENNReal.ofReal_ne_top)]
  have hw := wt_pos p v
  have ha := ang_pos v
  calc 2 * QE ME (wE p) v + ME v * nE (wE p) v
      ≤ 2 * (ENNReal.ofReal K * ENNReal.ofReal (C * (ang v * wt p v))) + ENNReal.ofReal K * wE p v * ENNReal.ofReal (C * ang v) := by
        gcongr
        · exact hQ.trans (mul_le_mul_right (h v).1 _)
        · exact hME v
        · exact (h v).2
    _ = ENNReal.ofReal (3 * K * C * (ang v * wt p v)) := by
        unfold wE
        rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := nu0_ang v
        have h2 : 3 * K * C * (ang v * wt p v) = 3 * K * C / nu0 * ((nu0 * ang v) * wt p v) := by field_simp
        rw [h2]
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h1 hw.le) (by positivity) (by positivity)

lemma row_far (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ η R : ℝ, 0 < η ∧ η < 1 / 4 ∧ 1 ≤ R ∧ ∀ v, R ≤ ‖v‖ → kop kbE (wE p) v ≤ ENNReal.ofReal ((1 - 2 * η) * (nuM v * wt p v)) := by
  obtain ⟨η, R, h0, h1, hR, h⟩ := lem_gainlarge H.carleman p 1 1 0 hp one_pos one_pos
  refine ⟨η, R, h0, h1, hR, fun v hv => ?_⟩
  rw [row_real H hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : weightedSupENNVel p (wt p) ≤ ENNReal.ofReal 1 := by
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun w => ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_pos (wt_pos p w), wt_cancel]
  have hn : weightedNormVel p (wt p) ≤ 1 := by
    unfold weightedNormVel
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans (le_of_eq (ENNReal.toReal_ofReal zero_le_one))
  have h2 := h (wt p) (wt_meas p) (fun w => (wt_pos p w).le) (hs.trans_lt ENNReal.ofReal_lt_top) v hv
  change ang v ^ p * (2 * Qplus stdGas (wt p) v + stdGas v * nu (wt p) v) ≤ (1 - 2 * η) * nuM v * weightedNormVel p (wt p) at h2
  have h3 : ang v ^ p * (2 * Qplus stdGas (wt p) v + stdGas v * nu (wt p) v) ≤ (1 - 2 * η) * nuM v :=
    h2.trans (mul_le_of_le_one_right (mul_nonneg (by linarith) (nuM_pos v).le) hn)
  have h4 := mul_le_mul_of_nonneg_right h3 (wt_pos p v).le
  rw [mul_right_comm, wt_cancel, one_mul] at h4
  linarith

end DiffusionWaves.SplitAux
