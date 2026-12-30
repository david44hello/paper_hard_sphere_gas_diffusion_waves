-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxRoughB

public import DiffusionWaves.Kinetic.SplittingAuxGamB

import Mathlib.Tactic

@[expose] public section

/-! # The operators of the smooth part on Banach spaces -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The weights for the smooth part. -/
noncomputable def wp4 (a b γ : ℝ) : WP := ⟨a, b, γ, wt 4, rn 3, wt_pos 4, wt_meas 4, rn_meas 3⟩

/-- The weights for the sources of the smooth part. -/
noncomputable def wp4' (a b γ : ℝ) : WP :=
  ⟨a, b, γ, fun v => nuM v * wt 4 v, rn 1, fun v => mul_pos (nuM_pos v) (wt_pos 4 v), nuM_meas.mul (wt_meas 4), rn_meas 1⟩

/-! ### Norm estimates -/

lemma Ninf_duK {a b γ : ℝ} {σ : Vec3 → ℝ≥0∞} (hσ : ∀ v, σ v ≠ ⊤) {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) {m : ℝ≥0∞}
    (hm : ∀ v, (∫⁻ s in Ici (0 : ℝ), θ v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ m) (q : STV → ℝ≥0∞) :
    Ninf a b γ σ (duK θ a q) ≤ m * Ninf a b γ σ q := by
  refine Ninf_le fun z hz => ?_
  have hθ1 : Measurable fun r : ℝ => θ z.2.2 (z.1 - r) := hθ.comp (by fun_prop : Measurable fun r : ℝ => (z.2.2, z.1 - r))
  unfold duK
  rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hσ _))]
  calc _ ≤ ∫⁻ r in Ioc a z.1, (θ z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (γ * (z.1 - r)))) * Ninf a b γ σ q := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        have h := le_Ninf (γ := γ) (σ := σ) (H := q) (z := (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)) ⟨hr.1.le, hr.2.trans_lt hz.2⟩
        rw [exp_split γ a r z.1]
        calc _ = (θ z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (γ * (z.1 - r)))) *
              (ENNReal.ofReal (Real.exp (γ * (r - a))) * (σ z.2.2 * q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2))) := by ring
          _ ≤ _ := mul_le_mul_right h _
    _ = (∫⁻ r in Ioc a z.1, θ z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (γ * (z.1 - r)))) * Ninf a b γ σ q :=
        lintegral_mul_const _ (by fun_prop)
    _ ≤ _ := mul_le_mul_left ((time_A (g := fun s => θ z.2.2 s * ENNReal.ofReal (Real.exp (γ * s))) a z.1).trans (hm z.2.2)) _

lemma N2_duK {a b γ : ℝ} {ρ : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) {θ : Vec3 → ℝ → ℝ≥0∞} (hθ : Measurable (Function.uncurry θ)) {m : ℝ≥0∞}
    (hmt : m ≠ ⊤) (hm : ∀ v, (∫⁻ s in Ici (0 : ℝ), θ v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ m) {q : STV → ℝ≥0∞} (hq : Measurable q) :
    N2 a b γ ρ (duK θ a q) ≤ m * N2 a b γ ρ q := by
  refine half_le ?_
  rw [← I2_const (ENNReal.pow_ne_top hmt)]
  exact (duK_L2 hθ a b γ hq hρ (measurable_const (a := m)) hm).trans (I2_mono fun z _ => le_of_eq (by ring))

lemma mass_nu {γ : ℝ} (hγ : γ ≤ 0) (v : Vec3) :
    (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ ENNReal.ofReal (nuM v)⁻¹ := by
  have hv := nuM_pos v
  rw [expK_mass (by linarith)]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hv (by linarith))

lemma mass_l {l : ℝ} (hl : 0 < l) (v : Vec3) :
    (∫⁻ s in Ici (0 : ℝ), expK v s * ENNReal.ofReal (Real.exp (-l * s))) ≤ ENNReal.ofReal l⁻¹ := by
  have hv := nuM_pos v
  rw [expK_mass (by linarith)]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hl (by linarith))

/-- The integral along the paths gains a factor `ν`. -/
lemma N2_duKn {a b γ : ℝ} (hγ : γ ≤ 0) {q : STV → ℝ≥0∞} (hq : Measurable q) : N2 a b γ (rn 3) (duK expK a q) ≤ N2 a b γ (rn 1) q := by
  have hn := nuM_meas
  refine half_mono ((duK_L2 expK_meas a b γ hq (rn_meas 3) (by fun_prop) (mass_nu hγ)).trans (I2_mono fun z _ => le_of_eq ?_))
  have hv := nuM_pos z.2.2
  have h1 : rn 3 z.2.2 * ENNReal.ofReal (nuM z.2.2)⁻¹ ^ 2 = rn 1 z.2.2 := by
    unfold rn
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [h1]

lemma Ninf_duKn {a b γ : ℝ} (hγ : γ ≤ 0) {q : STV → ℝ≥0∞} (hq : Measurable q) : Ninf a b γ (sg 4) (duK expK a q) ≤ Ninf a b γ (sg' 4) q := by
  have h := (np_sup 4 a b γ).duh expK_meas ENNReal.one_ne_top (fun v => by rw [one_mul]; exact mass_nu hγ v) hq
  rwa [one_mul] at h

lemma Ninf_lift {p a b γ r : ℝ} {T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞} (hr : 0 < r) (hmono : ∀ {F G : Vec3 → ℝ≥0∞}, (∀ w, F w ≤ G w) → ∀ v, T F v ≤ T G v)
    (hc : ∀ {c : ℝ≥0∞}, c ≠ ⊤ → ∀ (G : Vec3 → ℝ≥0∞) (v : Vec3), T (fun w => c * G w) v = c * T G v)
    (hrow : ∀ v, T (wE p) v ≤ ENNReal.ofReal (r * wt p v)) (G : STV → ℝ≥0∞) :
    Ninf a b γ (sg p) (lft T G) ≤ ENNReal.ofReal r * Ninf a b γ (sg p) G := by
  by_cases htop : Ninf a b γ (sg p) G = ⊤
  · rw [htop, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hr)]; exact le_top
  set A := Ninf a b γ (sg p) G with hA
  refine Ninf_le fun z hz => ?_
  set e := ENNReal.ofReal (Real.exp (γ * (z.1 - a))) with he
  have hG : ∀ w, e * G (z.1, z.2.1, w) ≤ A * wE p w := fun w => by
    have h := le_Ninf (γ := γ) (σ := sg p) (H := G) (z := (z.1, z.2.1, w)) hz
    calc e * G (z.1, z.2.1, w) = (e * (sg p w * G (z.1, z.2.1, w))) * wE p w := by
          rw [show (e * (sg p w * G (z.1, z.2.1, w))) * wE p w = e * G (z.1, z.2.1, w) * (wE p w * sg p w) by ring, sg_wE, mul_one]
      _ ≤ _ := mul_le_mul_left h _
  have h1 : e * lft T G z ≤ A * T (wE p) z.2.2 := by
    unfold lft
    rw [← hc ENNReal.ofReal_ne_top, ← hc htop]
    exact hmono hG _
  calc e * (sg p z.2.2 * lft T G z) = sg p z.2.2 * (e * lft T G z) := by ring
    _ ≤ sg p z.2.2 * (A * ENNReal.ofReal (r * wt p z.2.2)) := mul_le_mul_right (h1.trans (mul_le_mul_right (hrow _) _)) _
    _ = (ENNReal.ofReal r * A) * (wE p z.2.2 * sg p z.2.2) := by rw [ENNReal.ofReal_mul hr.le]; unfold wE; ring
    _ = _ := by rw [sg_wE, mul_one]

lemma N2_lift {a b γ C : ℝ} (hC : 0 ≤ C) {ρ ρ' : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) (hρ' : Measurable ρ') {T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞}
    {G : STV → ℝ≥0∞} (hG : Measurable G) (hT : Measurable (lft T G))
    (h : ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, ρ' v * T G v ^ 2) ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ w, ρ w * G w ^ 2) :
    N2 a b γ ρ' (lft T G) ≤ ENNReal.ofReal C * N2 a b γ ρ G := by
  refine N2_le ENNReal.ofReal_ne_top fun t _ => ?_
  have h1 : Measurable fun z : Phase => ρ' z.2 * lft T G (t, z) ^ 2 := by
    have : Measurable fun z : Phase => lft T G (t, z) := hT.comp measurable_prodMk_left
    fun_prop
  have h2 : Measurable fun z : Phase => ρ z.2 * G (t, z) ^ 2 := by
    have : Measurable fun z : Phase => G (t, z) := hG.comp measurable_prodMk_left
    fun_prop
  rw [phase_iter h1, phase_iter h2, ← ENNReal.ofReal_pow hC, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => h (fun w => G (t, x, w)) (slice_G hG t x)

lemma lft_gT_meas {G : STV → ℝ≥0∞} (hG : Measurable G) : Measurable (lft gT G) := by
  have hw := wE_meas 4
  have hs := sE_meas
  have hv : Measurable fun q : (STV × Vec3) × Sphere2 => vPost q.1.1.2.2 q.1.2 q.2.1 := by unfold vPost; fun_prop
  have hw' : Measurable fun q : (STV × Vec3) × Sphere2 => wPost q.1.1.2.2 q.1.2 q.2.1 := by unfold wPost; fun_prop
  have h2 : Measurable fun q : (STV × Vec3) × Sphere2 => G (q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) :=
    hG.comp (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ((q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : STV))
  have h3 : Measurable fun q : (STV × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1.2.2 - q.1.2‖ *
      (sE q.1.2 * (wE 4 (vPost q.1.1.2.2 q.1.2 q.2.1) * G (q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) :=
    (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1.2.2 - q.1.2‖).mul
      ((hs.comp measurable_fst.snd).mul ((hw.comp hv).mul h2))
  have h4 : Measurable fun q : STV × Vec3 => ∫⁻ σ : Sphere2, ENNReal.ofReal ‖q.1.2.2 - q.2‖ *
      (sE q.2 * (wE 4 (vPost q.1.2.2 q.2 σ.1) * G (q.1.1, q.1.2.1, wPost q.1.2.2 q.2 σ.1))) ∂sphereProb := Measurable.lintegral_prod_right' h3
  have h5 : Measurable fun z : STV => gQ (wE 4) (fun w => G (z.1, z.2.1, w)) z.2.2 := Measurable.lintegral_prod_right' h4
  have h6 : Measurable fun z : STV => nS (wE 4) z.2.2 := (nE_meas (hs.mul hw)).comp (by fun_prop)
  have h7 : Measurable fun z : STV => nS (fun w => G (z.1, z.2.1, w)) z.2.2 := by
    have h8 : Measurable fun z : STV => sE z.2.2 * G z := (hs.comp (by fun_prop)).mul hG
    exact lft_nE_meas h8
  have h9 : Measurable fun z : STV => wE 4 z.2.2 := hw.comp (by fun_prop)
  exact (h5.const_mul 2).add ((hG.mul h6).add (h9.mul h7))

lemma est_K : ∃ C : ℝ, 0 < C ∧ ∀ (a b γ : ℝ) (G : STV → ℝ≥0∞), Measurable G →
    Ninf a b γ (sg 4) (lft (kop hE) G) ≤ ENNReal.ofReal C * Ninf a b γ (sg 4) G ∧
    N2 a b γ (rn 3) (lft (kop hE) G) ≤ ENNReal.ofReal C * N2 a b γ (rn 3) G ∧ N2 a b γ (rn 1) (lft (kop hE) G) ≤ ENNReal.ofReal C * N2 a b γ (rn 1) G := by
  obtain ⟨C₀, h0, hrow⟩ := hE_row
  obtain ⟨C₁, h1, hs1⟩ := hE_sq 1
  obtain ⟨C₃, h3, hs3⟩ := hE_sq 3
  set C := C₀ + C₁ + C₃ + 1 with hC
  have hCp : 0 < C := by positivity
  refine ⟨C, hCp, fun a b γ G hG => ⟨?_, ?_, ?_⟩⟩
  · refine Ninf_lift hCp (fun h v => kop_mono h v) (fun hc G v => kop_const hc G v) (fun v => (hrow v).trans (ENNReal.ofReal_le_ofReal ?_)) G
    exact mul_le_mul_of_nonneg_right (by linarith) (wt_pos 4 v).le
  · exact N2_lift hCp.le (rn_meas 3) (rn_meas 3) hG (lft_kop_meas hE_meas hG) fun G hG =>
      (hs3 G hG).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _)
  · exact N2_lift hCp.le (rn_meas 1) (rn_meas 1) hG (lft_kop_meas hE_meas hG) fun G hG =>
      (hs1 G hG).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _)

lemma est_G : ∃ C : ℝ, 0 < C ∧ ∀ (a b γ : ℝ) (G : STV → ℝ≥0∞), Measurable G →
    Ninf a b γ (sg' 4) (lft gT G) ≤ ENNReal.ofReal C * Ninf a b γ (sg 4) G ∧ N2 a b γ (rn 1) (lft gT G) ≤ ENNReal.ofReal C * N2 a b γ (rn 3) G := by
  obtain ⟨C₀, h0, hrow⟩ := gT_row
  obtain ⟨C₁, h1, hs1⟩ := gT_sq
  set C := C₀ + C₁ + 1 with hC
  have hCp : 0 < C := by positivity
  refine ⟨C, hCp, fun a b γ G hG => ⟨?_, ?_⟩⟩
  · refine Ninf_kop hCp (fun h v => gT_mono h v) (fun hc G v => gT_const hc G v) (fun v => (hrow v).trans (ENNReal.ofReal_le_ofReal ?_)) G
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos (nuM_pos v) (wt_pos 4 v)).le
  · exact N2_lift hCp.le (rn_meas 3) (rn_meas 1) hG (lft_gT_meas hG) fun G hG =>
      (hs1 G hG).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _)

lemma est_down (a b γ : ℝ) (G : STV → ℝ≥0∞) : Ninf a b γ (sg' 4) G ≤ ENNReal.ofReal nu0⁻¹ * Ninf a b γ (sg 4) G ∧
    N2 a b γ (rn 1) G ≤ ENNReal.ofReal nu0⁻¹ * N2 a b γ (rn 3) G := by
  have hn := nu0_pos
  constructor
  · refine Ninf_le fun z hz => ?_
    have hv := nuM_pos z.2.2
    have ha := ang_pos z.2.2
    have h1 : sg' 4 z.2.2 ≤ ENNReal.ofReal nu0⁻¹ * sg 4 z.2.2 := by
      unfold sg sg'
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hn).le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ hn (nu0_le _)) (Real.rpow_nonneg ha.le _))
    calc _ ≤ ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (ENNReal.ofReal nu0⁻¹ * sg 4 z.2.2 * G z) := by gcongr
      _ = ENNReal.ofReal nu0⁻¹ * (ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (sg 4 z.2.2 * G z)) := by ring
      _ ≤ _ := mul_le_mul_right (le_Ninf hz) _
  · refine N2_le ENNReal.ofReal_ne_top fun t _ => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun z => ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hv := nuM_pos z.2
    unfold rn
    rw [← ENNReal.ofReal_pow (inv_pos.mpr hn).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ nu0⁻¹ * nuM z.2 := by rw [inv_mul_eq_div, one_le_div hn]; exact nu0_le _
    calc nuM z.2 ^ 1 = 1 ^ 2 * nuM z.2 := by ring
      _ ≤ (nu0⁻¹ * nuM z.2) ^ 2 * nuM z.2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h1 2) hv.le
      _ = _ := by ring

/-! ### The suprema with the weight of the sources -/

lemma sup'_to {a b γ A : ℝ} (hA : 0 ≤ A) {f : STV → ℝ} (h : Ninf a b γ (sg' 4) (aE f) ≤ ENNReal.ofReal A) {z : STV} (hz : z.1 ∈ Ico a b) :
    |f z| ≤ A * (Real.exp (-(γ * (z.1 - a))) * (nuM z.2.2 * wt 4 z.2.2)) := by
  have h1 := (le_Ninf (γ := γ) (σ := sg' 4) (H := aE f) hz).trans h
  have ha := ang_pos z.2.2
  have hv := nuM_pos z.2.2
  unfold sg' aE at h1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff hA] at h1
  have h2 : Real.exp (-(γ * (z.1 - a))) * Real.exp (γ * (z.1 - a)) = 1 := by rw [← Real.exp_add]; simp
  calc |f z| = (Real.exp (-(γ * (z.1 - a))) * Real.exp (γ * (z.1 - a))) * ((nuM z.2.2)⁻¹ * nuM z.2.2) * (ang z.2.2 ^ (4 : ℝ) * wt 4 z.2.2) * |f z| := by
        rw [h2, wt_cancel, inv_mul_cancel₀ hv.ne', one_mul, one_mul, one_mul]
    _ = (Real.exp (γ * (z.1 - a)) * ((nuM z.2.2)⁻¹ * ang z.2.2 ^ (4 : ℝ) * |f z|)) * (Real.exp (-(γ * (z.1 - a))) * (nuM z.2.2 * wt 4 z.2.2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos _).le (mul_pos hv (wt_pos 4 _)).le)

lemma sup'_of {a b γ A : ℝ} {f : STV → ℝ} (h : ∀ z : STV, z.1 ∈ Ico a b → |f z| ≤ A * (Real.exp (-(γ * (z.1 - a))) * (nuM z.2.2 * wt 4 z.2.2))) :
    Ninf a b γ (sg' 4) (aE f) ≤ ENNReal.ofReal A := by
  refine Ninf_le fun z hz => ?_
  have ha := ang_pos z.2.2
  have hv := nuM_pos z.2.2
  unfold sg' aE
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (γ * (z.1 - a)) * Real.exp (-(γ * (z.1 - a))) = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ Real.exp (γ * (z.1 - a)) * ((nuM z.2.2)⁻¹ * ang z.2.2 ^ (4 : ℝ) * (A * (Real.exp (-(γ * (z.1 - a))) * (nuM z.2.2 * wt 4 z.2.2)))) := by
        gcongr; exact h z hz
    _ = (Real.exp (γ * (z.1 - a)) * Real.exp (-(γ * (z.1 - a)))) * ((nuM z.2.2)⁻¹ * nuM z.2.2) * (ang z.2.2 ^ (4 : ℝ) * wt 4 z.2.2) * A := by ring
    _ = A := by rw [h2, wt_cancel, inv_mul_cancel₀ hv.ne', one_mul, one_mul, one_mul]

/-! ### Elements of the spaces -/

section Elements

variable {a b γ : ℝ}

lemma ev4_sup (u : ZS (wp4 a b γ)) : Ninf a b γ (sg 4) (aE (ev u)) ≤ ENNReal.ofReal ‖u‖ := sup_of fun z _ => ev_abs u z

lemma ev4_L2 (u : ZS (wp4 a b γ)) : N2 a b γ (rn 3) (aE (ev u)) ≤ ENNReal.ofReal ‖u‖ := ev_L2 u

lemma ev4'_sup (u : ZS (wp4' a b γ)) : Ninf a b γ (sg' 4) (aE (ev u)) ≤ ENNReal.ofReal ‖u‖ := sup'_of fun z _ => ev_abs u z

lemma ev4'_L2 (u : ZS (wp4' a b γ)) : N2 a b γ (rn 1) (aE (ev u)) ≤ ENNReal.ofReal ‖u‖ := ev_L2 u

lemma mk4 {f : STV → ℝ} (hf : Measurable f) (h0 : ∀ z : STV, z.1 ∉ Ico a b → f z = 0) {A : ℝ} (hA : 0 ≤ A)
    (h1 : Ninf a b γ (sg 4) (aE f) ≤ ENNReal.ofReal A) (h2 : N2 a b γ (rn 3) (aE f) ≤ ENNReal.ofReal A) :
    ∃ u : ZS (wp4 a b γ), (∀ z, ev u z = f z) ∧ ‖u‖ ≤ A := mkZ (P := wp4 a b γ) hf h0 hA (fun _ hz => sup_to hA h1 hz) h2

lemma mk4' {f : STV → ℝ} (hf : Measurable f) (h0 : ∀ z : STV, z.1 ∉ Ico a b → f z = 0) {A : ℝ} (hA : 0 ≤ A)
    (h1 : Ninf a b γ (sg' 4) (aE f) ≤ ENNReal.ofReal A) (h2 : N2 a b γ (rn 1) (aE f) ≤ ENNReal.ofReal A) :
    ∃ u : ZS (wp4' a b γ), (∀ z, ev u z = f z) ∧ ‖u‖ ≤ A := mkZ (P := wp4' a b γ) hf h0 hA (fun _ hz => sup'_to hA h1 hz) h2

/-- The norm of an element, from another function with the same values. -/
lemma norm4 (u : ZS (wp4 a b γ)) {f : STV → ℝ} (hu : ∀ z, ev u z = f z) {A : ℝ} (hA : 0 ≤ A)
    (h1 : Ninf a b γ (sg 4) (aE f) ≤ ENNReal.ofReal A) (h2 : N2 a b γ (rn 3) (aE f) ≤ ENNReal.ofReal A) : ‖u‖ ≤ A := by
  have he : ev u = f := funext hu
  refine norm_leZ u hA (fun z hz => ?_) ?_
  · rw [he]; exact sup_to hA h1 hz
  · rw [he]; exact h2

lemma norm4' (u : ZS (wp4' a b γ)) {f : STV → ℝ} (hu : ∀ z, ev u z = f z) {A : ℝ} (hA : 0 ≤ A)
    (h1 : Ninf a b γ (sg' 4) (aE f) ≤ ENNReal.ofReal A) (h2 : N2 a b γ (rn 1) (aE f) ≤ ENNReal.ofReal A) : ‖u‖ ≤ A := by
  have he : ev u = f := funext hu
  refine norm_leZ u hA (fun z hz => ?_) ?_
  · rw [he]; exact sup'_to hA h1 hz
  · rw [he]; exact h2

end Elements

lemma ev4_PB {a b l : ℝ} (hl : 0 ≤ l) (u : ZS (wp4 a b (-l))) : PB 4 (‖u‖ * Real.exp (l * (b - a))) (ev u) := by
  refine ⟨ev_meas u, fun z => ?_⟩
  by_cases hz : z.1 ∈ Ico a b
  · refine (ev_abs u z).trans ?_
    change ‖u‖ * (Real.exp (-(-l * (z.1 - a))) * wt 4 z.2.2) ≤ _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (wt_pos 4 _).le) (norm_nonneg _)
    nlinarith [hz.1, hz.2]
  · rw [ev_off u hz, abs_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (wt_pos 4 _).le

lemma nu_wt4 (v : Vec3) : nuM v * wt 4 v ≤ nu1 := by
  have h2 := nuM_le v
  have h3 : ang v * wt 4 v ≤ 1 := by
    calc _ = wt (-1) v * wt 4 v := by unfold wt; rw [neg_neg, Real.rpow_one]
      _ = wt (-1 + 4) v := wt_mul _ _ _
      _ ≤ 1 := wt_le_one (by norm_num) _
  calc _ ≤ nu1 * ang v * wt 4 v := mul_le_mul_of_nonneg_right h2 (wt_pos 4 _).le
    _ = nu1 * (ang v * wt 4 v) := by ring
    _ ≤ nu1 * 1 := mul_le_mul_of_nonneg_left h3 nu1_pos.le
    _ = nu1 := mul_one _

lemma ev4'_bd {a b l : ℝ} (hl : 0 ≤ l) (u : ZS (wp4' a b (-l))) : Bd (ev u) := by
  have hn1 := nu1_pos
  refine ⟨ev_meas u, ‖u‖ * (Real.exp (l * (b - a)) * nu1), by positivity, fun z => ?_⟩
  by_cases hz : z.1 ∈ Ico a b
  · refine (ev_abs u z).trans ?_
    change ‖u‖ * (Real.exp (-(-l * (z.1 - a))) * (nuM z.2.2 * wt 4 z.2.2)) ≤ _
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr ?_) (nu_wt4 _) (mul_pos (nuM_pos _) (wt_pos 4 _)).le (Real.exp_pos _).le) (norm_nonneg _)
    nlinarith [hz.1, hz.2]
  · rw [ev_off u hz, abs_zero]; positivity

lemma win_abs {a b : ℝ} (f : STV → ℝ) (z : STV) : aE (win a b f) z ≤ aE f z := by
  unfold aE
  by_cases hz : z.1 ∈ Ico a b
  · rw [win_on hz]
  · rw [win_off hz, abs_zero, ENNReal.ofReal_zero]; exact bot_le

lemma Ninf_mono {a b γ : ℝ} {σ : Vec3 → ℝ≥0∞} {F G : STV → ℝ≥0∞} (h : ∀ z : STV, z.1 ∈ Ico a b → F z ≤ G z) : Ninf a b γ σ F ≤ Ninf a b γ σ G :=
  Ninf_le fun z hz => (mul_le_mul_right (mul_le_mul_right (h z hz) _) _).trans (le_Ninf hz)

lemma N2_mono {a b γ : ℝ} {ρ : Vec3 → ℝ≥0∞} {F G : STV → ℝ≥0∞} (h : ∀ z : STV, z.1 ∈ Ico a b → F z ≤ G z) : N2 a b γ ρ F ≤ N2 a b γ ρ G :=
  half_mono (I2_mono fun z hz => by gcongr; exact h z hz)

/-! ### Construction of the operators -/

/-- A linear map from its action on functions. -/
lemma mkCLM {P P' : WP} (T : (STV → ℝ) → STV → ℝ) {C : ℝ} (hT : ∀ u : ZS P, ∃ w : ZS P', (∀ z, ev w z = T (ev u) z) ∧ ‖w‖ ≤ C * ‖u‖)
    (hadd : ∀ (u w : ZS P) (z : STV), T (ev (u + w)) z = T (ev u) z + T (ev w) z) (hsmul : ∀ (c : ℝ) (u : ZS P) (z : STV), T (ev (c • u)) z = c * T (ev u) z) :
    ∃ L : ZS P →L[ℝ] ZS P', (∀ u z, ev (L u) z = T (ev u) z) ∧ ∀ u, ‖L u‖ ≤ C * ‖u‖ := by
  choose L hL hLn using hT
  refine ⟨LinearMap.mkContinuous { toFun := L, map_add' := fun u w => ?_, map_smul' := fun c u => ?_ } C hLn, hL, hLn⟩
  · exact ev_ext fun z => by rw [hL, hadd, ev_add, hL, hL]
  · exact ev_ext fun z => by rw [hL, hsmul, RingHom.id_apply, ev_smul, hL]

lemma mkCLM₂ {P P' : WP} (T : (STV → ℝ) → (STV → ℝ) → STV → ℝ) {C : ℝ}
    (hT : ∀ u v : ZS P, ∃ w : ZS P', (∀ z, ev w z = T (ev u) (ev v) z) ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖)
    (hadd : ∀ (u u' v : ZS P) (z : STV), T (ev (u + u')) (ev v) z = T (ev u) (ev v) z + T (ev u') (ev v) z)
    (hsmul : ∀ (c : ℝ) (u v : ZS P) (z : STV), T (ev (c • u)) (ev v) z = c * T (ev u) (ev v) z)
    (hsymm : ∀ (u v : ZS P) (z : STV), T (ev u) (ev v) z = T (ev v) (ev u) z) :
    ∃ L : ZS P →L[ℝ] ZS P →L[ℝ] ZS P', ∀ u v z, ev (L u v) z = T (ev u) (ev v) z := by
  choose L hL hLn using hT
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ L ?_ ?_ ?_ ?_) C hLn, hL⟩
  · exact fun u u' v => ev_ext fun z => by rw [hL, hadd, ev_add, hL, hL]
  · exact fun c u v => ev_ext fun z => by rw [hL, hsmul, ev_smul, hL]
  · exact fun u v v' => ev_ext fun z => by rw [hL, hsymm, hadd, ev_add, hL, hL, hsymm v, hsymm v']
  · exact fun c u v => ev_ext fun z => by rw [hL, hsymm, hsmul, ev_smul, hL, hsymm v]

lemma ev_add_fun {P : WP} (u w : ZS P) : ev (u + w) = fun z => ev u z + ev w z := funext fun z => ev_add u w z

lemma ev_smul_fun {P : WP} (c : ℝ) (u : ZS P) : ev (c • u) = fun z => c * ev u z := funext fun z => ev_smul c u z

lemma win_congr {a b : ℝ} {f g : STV → ℝ} {z : STV} (h : z.1 ∈ Ico a b → f z = g z) : win a b f z = win a b g z := by
  by_cases hz : z.1 ∈ Ico a b
  · rw [win_on hz, win_on hz, h hz]
  · rw [win_off hz, win_off hz]

lemma win_add {a b : ℝ} (f g : STV → ℝ) (z : STV) : win a b (fun y => f y + g y) z = win a b f z + win a b g z := by
  by_cases hz : z.1 ∈ Ico a b
  · rw [win_on hz, win_on hz, win_on hz]
  · rw [win_off hz, win_off hz, win_off hz, add_zero]

lemma win_smul {a b : ℝ} (c : ℝ) (f : STV → ℝ) (z : STV) : win a b (fun y => c * f y) z = c * win a b f z := by
  by_cases hz : z.1 ∈ Ico a b
  · rw [win_on hz, win_on hz]
  · rw [win_off hz, win_off hz, mul_zero]

lemma duh_smul (c : ℝ) (q : STV → ℝ) (a : ℝ) (z : STV) : duh a (fun y => c * q y) z = c * duh a q z := by
  unfold duh
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun r => by ring)

/-- The operators of the smooth part. -/
theorem ops : ∃ CK CG : ℝ, 0 < CK ∧ 0 < CG ∧ ∀ {a b l : ℝ}, 0 < l →
    ∃ (oL : ZS (wp4' a b (-l)) →L[ℝ] ZS (wp4 a b (-l))) (oK : ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4' a b (-l)))
      (oG : ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4 a b (-l)) →L[ℝ] ZS (wp4' a b (-l))),
      (∀ q z, ev (oL q) z = win a b (duh a (ev q)) z) ∧ (∀ u z, ev (oK u) z = win a b (Kt (ev u)) z) ∧
      (∀ u w z, ev (oG u w) z = win a b (Gm (ev u) (ev w)) z) ∧ (∀ q, ‖oL q‖ ≤ ‖q‖) ∧ (∀ u, ‖oL (oK u)‖ ≤ CK / l * ‖u‖) ∧
      (∀ (u w : ZS (wp4 a b (-l))) (δ : ℝ), PB 4 δ (ev w) → ‖oG u w‖ ≤ CG * δ * ‖u‖) := by
  obtain ⟨CK, hCK, hK⟩ := est_K
  obtain ⟨CG, hCG, hG⟩ := est_G
  have hn := nu0_pos
  refine ⟨CK, CG, hCK, hCG, fun {a b l} hl => ?_⟩
  have hEm : Measurable (Function.uncurry expK) := expK_meas
  have hl0 : -l ≤ 0 := by linarith
  -- the estimate for the nonlinear operator
  have hGest : ∀ (u : ZS (wp4 a b (-l))) {g : STV → ℝ} {δ : ℝ}, PB 4 δ g → Ninf a b (-l) (sg' 4) (aE (win a b (Gm (ev u) g))) ≤ ENNReal.ofReal (CG * δ * ‖u‖) ∧
      N2 a b (-l) (rn 1) (aE (win a b (Gm (ev u) g))) ≤ ENNReal.ofReal (CG * δ * ‖u‖) := fun u {g δ} hg => by
    have hδ := hg.nonneg
    have hum := aE_meas (ev_meas u)
    have hGG := lft_gT_meas hum
    have hpt : ∀ z : STV, z.1 ∈ Ico a b → aE (win a b (Gm (ev u) g)) z ≤ ENNReal.ofReal δ * lft gT (aE (ev u)) z := fun z _ =>
      (win_abs _ z).trans (Gm_abs (ev_meas u) hg z)
    have e : ENNReal.ofReal (CG * δ * ‖u‖) = ENNReal.ofReal δ * (ENNReal.ofReal CG * ENNReal.ofReal ‖u‖) := by
      rw [← ENNReal.ofReal_mul hCG.le, ← ENNReal.ofReal_mul hδ]; congr 1; ring
    rw [e]
    constructor
    · refine (Ninf_mono hpt).trans (((np_sup 4 a b (-l)).smul' ENNReal.ofReal_ne_top).trans (mul_le_mul_right ?_ _))
      exact ((hG a b (-l) _ hum).1).trans (mul_le_mul_right (ev4_sup u) _)
    · refine (N2_mono hpt).trans ((N2_le (ρ' := rn 1) (G := lft gT (aE (ev u))) ENNReal.ofReal_ne_top fun t _ => ?_).trans (mul_le_mul_right ?_ _))
      · rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        exact lintegral_mono fun z => le_of_eq (by ring)
      · exact ((hG a b (-l) _ hum).2).trans (mul_le_mul_right (ev4_L2 u) _)
  have hKest : ∀ u : ZS (wp4 a b (-l)), ∀ z, aE (win a b (Kt (ev u))) z ≤ lft (kop hE) (aE (ev u)) z := fun u z => (win_abs _ z).trans (Kt_abs _ z)
  -- the integral along the paths
  obtain ⟨oL, hL, hLn⟩ := mkCLM (P := wp4' a b (-l)) (P' := wp4 a b (-l)) (fun q => win a b (duh a q)) (C := 1) (fun q => by
      have hqm := aE_meas (ev_meas q)
      have hpt : ∀ z : STV, z.1 ∈ Ico a b → aE (win a b (duh a (ev q))) z ≤ duK expK a (aE (ev q)) z := fun z _ => (win_abs _ z).trans (duh_abs a _ z)
      refine mk4 (win_meas (duh_meas a (ev_meas q))) (fun z hz => win_off hz) (by rw [one_mul]; exact norm_nonneg _) ?_ ?_
      · rw [one_mul]; exact (Ninf_mono hpt).trans ((Ninf_duKn hl0 hqm).trans (ev4'_sup q))
      · rw [one_mul]; exact (N2_mono hpt).trans ((N2_duKn hl0 hqm).trans (ev4'_L2 q)))
    (fun u w z => by
      rw [ev_add_fun]
      rw [show duh a (fun z => ev u z + ev w z) = fun z => duh a (ev u) z + duh a (ev w) z from
        funext fun z => duh_add (ev4'_bd hl.le u) (ev4'_bd hl.le w) a z, win_add])
    (fun c u z => by
      rw [ev_smul_fun]
      rw [show duh a (fun z => c * ev u z) = fun z => c * duh a (ev u) z from funext fun z => duh_smul c _ a z, win_smul])
  -- the linear operator
  obtain ⟨oK, hKe, hKn⟩ := mkCLM (P := wp4 a b (-l)) (P' := wp4' a b (-l)) (fun u => win a b (Kt u)) (C := nu0⁻¹ * CK) (fun u => by
      have hum := aE_meas (ev_meas u)
      have hd := est_down a b (-l) (lft (kop hE) (aE (ev u)))
      have e : ENNReal.ofReal (nu0⁻¹ * CK * ‖u‖) = ENNReal.ofReal nu0⁻¹ * (ENNReal.ofReal CK * ENNReal.ofReal ‖u‖) := by
        rw [← ENNReal.ofReal_mul hCK.le, ← ENNReal.ofReal_mul (inv_pos.mpr hn).le]; congr 1; ring
      refine mk4' (win_meas (Kt_meas (ev_meas u))) (fun z hz => win_off hz) (by positivity) ?_ ?_
      · rw [e]
        exact (Ninf_mono fun z _ => hKest u z).trans (hd.1.trans (mul_le_mul_right (((hK a b (-l) _ hum).1).trans (mul_le_mul_right (ev4_sup u) _)) _))
      · rw [e]
        exact (N2_mono fun z _ => hKest u z).trans (hd.2.trans (mul_le_mul_right (((hK a b (-l) _ hum).2.1).trans (mul_le_mul_right (ev4_L2 u) _)) _)))
    (fun u w z => by
      rw [ev_add_fun]
      rw [show Kt (fun z => ev u z + ev w z) = fun z => Kt (ev u) z + Kt (ev w) z from funext fun z => Kt_add (ev4_PB hl.le u) (ev4_PB hl.le w) z, win_add])
    (fun c u z => by
      rw [ev_smul_fun]
      rw [show Kt (fun z => c * ev u z) = fun z => c * Kt (ev u) z from funext fun z => Kt_smul c _ z, win_smul])
  -- the nonlinear operator
  obtain ⟨oG, hGe⟩ := mkCLM₂ (P := wp4 a b (-l)) (P' := wp4' a b (-l)) (fun u w => win a b (Gm u w)) (C := CG * Real.exp (l * (b - a))) (fun u w => by
      have h := hGest u (ev4_PB hl.le w)
      have e : CG * Real.exp (l * (b - a)) * ‖u‖ * ‖w‖ = CG * (‖w‖ * Real.exp (l * (b - a))) * ‖u‖ := by ring
      rw [e]
      exact mk4' (win_meas (Gm_meas (ev_meas u) (ev_meas w))) (fun z hz => win_off hz) (by positivity) h.1 h.2)
    (fun u u' v z => by
      rw [ev_add_fun]
      rw [show Gm (fun z => ev u z + ev u' z) (ev v) = fun z => Gm (ev u) (ev v) z + Gm (ev u') (ev v) z from
        funext fun z => Gm_add (ev4_PB hl.le u) (ev4_PB hl.le u') (ev4_PB hl.le v) z, win_add])
    (fun c u v z => by
      rw [ev_smul_fun]
      rw [show Gm (fun z => c * ev u z) (ev v) = fun z => c * Gm (ev u) (ev v) z from funext fun z => Gm_smul c _ _ z, win_smul])
    (fun u v z => by rw [show Gm (ev u) (ev v) = Gm (ev v) (ev u) from funext fun z => Gm_symm _ _ z])
  refine ⟨oL, oK, oG, hL, hKe, hGe, fun q => by simpa only [one_mul] using hLn q, fun u => ?_, fun u w δ hw => ?_⟩
  · have hum := aE_meas (ev_meas u)
    have hm := lft_kop_meas hE_meas hum
    have hpt : ∀ z : STV, z.1 ∈ Ico a b → aE (ev (oL (oK u))) z ≤ duK expK a (lft (kop hE) (aE (ev u))) z := fun z hz => by
      have e1 : ev (oL (oK u)) = win a b (duh a (ev (oK u))) := funext (hL (oK u))
      rw [e1]
      refine (win_abs _ z).trans ((duh_abs a _ z).trans (duK_mono fun r _ => ?_))
      have e2 : ev (oK u) = win a b (Kt (ev u)) := funext (hKe u)
      rw [e2]; exact hKest u _
    have e : ENNReal.ofReal (CK / l * ‖u‖) = ENNReal.ofReal l⁻¹ * (ENNReal.ofReal CK * ENNReal.ofReal ‖u‖) := by
      rw [← ENNReal.ofReal_mul hCK.le, ← ENNReal.ofReal_mul (inv_pos.mpr hl).le]; congr 1; rw [div_eq_mul_inv]; ring
    refine norm4 _ (fun z => rfl) (by positivity) ?_ ?_
    · rw [e]
      refine (Ninf_mono hpt).trans ((Ninf_duK (sg_ne_top 4) hEm (mass_l hl) _).trans (mul_le_mul_right ?_ _))
      exact ((hK a b (-l) _ hum).1).trans (mul_le_mul_right (ev4_sup u) _)
    · rw [e]
      refine (N2_mono hpt).trans ((N2_duK (rn_meas 3) hEm ENNReal.ofReal_ne_top (mass_l hl) hm).trans (mul_le_mul_right ?_ _))
      exact ((hK a b (-l) _ hum).2.1).trans (mul_le_mul_right (ev4_L2 u) _)
  · have h := hGest u hw
    have hδ := hw.nonneg
    exact norm4' _ (hGe u w) (by positivity) h.1 h.2

end DiffusionWaves.SplitAux
