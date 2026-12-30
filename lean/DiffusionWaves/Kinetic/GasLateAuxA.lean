-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The part of second order that is orthogonal to the null space

The pairing of `Γ` with a function of polynomial growth is bounded in `L²`. For a function `h` of the velocity the part `h - Π h` is a quadratic
form of the conserved moments, up to errors that are bounded by the derivatives.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The pairing with `Γ` -/

/-- The gain part in `L²` with the weight `M^{1/2} ⟨v⟩^{-2}`. -/
lemma gp_pair : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
    (∫⁻ v, ENNReal.ofReal (sM v * (gp h₁ h₂ v / ang v) ^ 2)) ≤ C * nn 0 h₁ * nn 0 h₂ := by
  obtain ⟨C, hC, hp⟩ := gp_point
  obtain ⟨K, hK, hsK⟩ := sM_bd 1
  simp only [pow_one] at hsK
  refine ⟨ENNReal.ofReal C * ENNReal.ofReal (2 * K * K), ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun h₁ h₂ m₁ m₂ => ?_⟩
  set F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w v' w' => ENNReal.ofReal (sM v * sM w * (h₁ v' * h₂ w') ^ 2) with hF
  have hFm : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) := by
    refine Measurable.ennreal_ofReal ?_
    exact ((measurable_sM.comp (measurable_fst.comp measurable_fst)).mul (measurable_sM.comp (measurable_snd.comp measurable_fst))).mul
        (((m₁.comp (measurable_fst.comp measurable_snd)).mul (m₂.comp (measurable_snd.comp measurable_snd))).pow_const 2)
  have s1 : (∫⁻ v, ENNReal.ofReal (sM v * (gp h₁ h₂ v / ang v) ^ 2)) ≤ ENNReal.ofReal C *
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have hv := ang_pos v
    have hv1 := one_le_ang v
    have hs := sM_pos v
    have e1 : sM v * (gp h₁ h₂ v / ang v) ^ 2 = sM v / ang v ^ 2 * gp h₁ h₂ v ^ 2 := by field_simp
    rw [e1, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (hp h₁ h₂ m₁ m₂ v) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have e2 : sM v / ang v ^ 2 * (C * ang v) ≤ C * sM v := by
      calc _ = C * sM v / ang v := by field_simp
        _ ≤ _ := div_le_self (by positivity) hv1
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal e2) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hC.le, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun σ => ?_
    simp only [hF]
    rw [mul_assoc (sM v), ENNReal.ofReal_mul (p := sM v) hs.le]
    ring
  rw [collision_exchange_lintegral F hFm] at s1
  refine s1.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_right ?_ _
  calc _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (2 * K * K * h₁ v ^ 2) * ENNReal.ofReal (ang w ^ 0 * h₂ w ^ 2) := by
        refine lintegral_mono fun v => lintegral_mono fun w => ?_
        refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * K * K * h₁ v ^ 2) *
          ENNReal.ofReal (ang w ^ 0 * h₂ w ^ 2)) fun σ => ?_).trans (by simp)
        simp only [hF]
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), sM_post]
        refine ENNReal.ofReal_le_ofReal ?_
        have b1 := dist_le v w
        have hv := ang_pos v
        have hw := ang_pos w
        have hsv := sM_pos v
        have hsw := sM_pos w
        calc _ ≤ 2 * ang v * ang w * (sM v * sM w * (h₁ v * h₂ w) ^ 2) := by gcongr
          _ = 2 * (ang v * sM v) * (ang w * sM w) * (h₁ v ^ 2 * h₂ w ^ 2) := by ring
          _ ≤ 2 * K * K * (h₁ v ^ 2 * h₂ w ^ 2) := by gcongr <;> exact hsK _
          _ = _ := by ring
    _ = _ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_mul_const _ (by fun_prop)]
        simp_rw [ENNReal.ofReal_mul (show 0 ≤ 2 * K * K by positivity)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        unfold nn
        simp only [pow_zero, one_mul]
        ring

/-- The loss part in `L²` with the weight `M^{1/2} ⟨v⟩^{-2}`. -/
lemma ls_pair : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
    (∫⁻ v, ENNReal.ofReal (sM v * (h₁ v * ls h₂ v / ang v) ^ 2)) ≤ C * nn 0 h₁ * nn 0 h₂ := by
  obtain ⟨C, hC, hl⟩ := ls_point
  obtain ⟨K, hK, hsK⟩ := sM_bd 0
  simp only [pow_zero, one_mul] at hsK
  refine ⟨ENNReal.ofReal (C * K), ENNReal.ofReal_ne_top, fun h₁ h₂ m₁ m₂ => ?_⟩
  calc _ ≤ ∫⁻ v, ENNReal.ofReal (C * K) * ENNReal.ofReal (ang v ^ 0 * h₁ v ^ 2) * nn 0 h₂ := by
        refine lintegral_mono fun v => ?_
        have hv := ang_pos v
        have hs := sM_pos v
        have e1 : sM v * (h₁ v * ls h₂ v / ang v) ^ 2 = sM v * h₁ v ^ 2 / ang v ^ 2 * ls h₂ v ^ 2 := by field_simp
        rw [e1, ENNReal.ofReal_mul (by positivity)]
        refine (mul_le_mul_right (hl 0 h₂ m₂ v) _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc _ = C * sM v * h₁ v ^ 2 := by field_simp
          _ ≤ C * K * h₁ v ^ 2 := by gcongr; exact hsK v
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_mul_const _ ((nn_meas m₁).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

/-- **The pairing of `Γ`** with a function of polynomial growth. -/
lemma gam_pair {k : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg k ψ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
    ENNReal.ofReal ((∫ v, sM v * (ψ v * Gam h₁ h₂ v)) ^ 2) ≤ C * nn 0 h₁ * nn 0 h₂ := by
  obtain ⟨C₁, h1t, h1⟩ := gp_pair
  obtain ⟨C₂, h2t, h2⟩ := ls_pair
  have hma := measurable_ang
  have hms := measurable_sM
  have pa : Pg 1 ang := ⟨hma, 1, fun v => by rw [one_mul, pow_one, abs_of_pos (ang_pos v)]⟩
  have pf : Pg _ fun v => (ψ v * ang v) * (ψ v * ang v) := (hψ.mul pa).mul (hψ.mul pa)
  set φ : Vec3 → ℝ := fun v => Real.sqrt (sM v) * (ψ v * ang v) with hφ
  have mφ : Measurable φ := by have := hψ.1; fun_prop
  have fφ : nn 0 φ < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) pf.int.lintegral_lt_top
    refine lintegral_congr fun v => ?_
    simp only [hφ]
    rw [mul_pow, Real.sq_sqrt (sM_pos v).le, pow_zero, one_mul]
    congr 1; ring
  refine ⟨nn 0 φ * (2 * C₁ + 2 * C₂), ENNReal.mul_ne_top fφ.ne (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) h1t,
    ENNReal.mul_ne_top (by norm_num) h2t⟩), fun h₁ h₂ m₁ m₂ => ?_⟩
  set χ : Vec3 → ℝ := fun v => Real.sqrt (sM v) * (Gam h₁ h₂ v / ang v) with hχ
  have mG := measurable_Gam m₁ m₂
  have mχ : Measurable χ := by fun_prop
  have e : (fun v => sM v * (ψ v * Gam h₁ h₂ v)) = fun v => φ v * χ v := by
    funext v
    have h0 := (ang_pos v).ne'
    have h3 := Real.mul_self_sqrt (sM_pos v).le
    simp only [hφ, hχ]
    calc _ = (Real.sqrt (sM v) * Real.sqrt (sM v)) * (ψ v * Gam h₁ h₂ v) := by rw [h3]
      _ = _ := by field_simp
  rw [e]
  refine (csL mφ mχ).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_right ?_ _
  have mls : ∀ {h : Vec3 → ℝ}, Measurable h → Measurable (ls h) := by
    intro h H
    have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * sM q.2 * h q.2) :=
      ((by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (measurable_sM.comp measurable_snd)).mul
        (H.comp measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have l1 := mls m₁
  have l2 := mls m₂
  have eg : gp h₁ h₂ = fun v => Gam h₁ h₂ v + (h₁ v * ls h₂ v + h₂ v * ls h₁ v) / 2 := funext fun v => by rw [Gam_eq]; ring
  have mg : Measurable (gp h₁ h₂) := by rw [eg]; fun_prop
  have p1 : ∀ v, ENNReal.ofReal (ang v ^ 0 * χ v ^ 2) ≤ 2 * ENNReal.ofReal (sM v * (gp h₁ h₂ v / ang v) ^ 2) +
      (ENNReal.ofReal (sM v * (h₁ v * ls h₂ v / ang v) ^ 2) + ENNReal.ofReal (sM v * (h₂ v * ls h₁ v / ang v) ^ 2)) := by
    intro v
    have hs := sM_pos v
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hχ]
    rw [mul_pow, Real.sq_sqrt hs.le, pow_zero, one_mul, Gam_eq]
    set x := gp h₁ h₂ v / ang v
    set y := h₁ v * ls h₂ v / ang v
    set z := h₂ v * ls h₁ v / ang v
    have e3 : (gp h₁ h₂ v - (h₁ v * ls h₂ v + h₂ v * ls h₁ v) / 2) / ang v = x - (y + z) / 2 := by simp only [x, y, z]; ring
    rw [e3]
    have h2 : (x - (y + z) / 2) ^ 2 ≤ 2 * x ^ 2 + (y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x + (y + z) / 2), sq_nonneg (y - z)]
    calc _ ≤ sM v * (2 * x ^ 2 + (y ^ 2 + z ^ 2)) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono p1).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  calc _ ≤ 2 * (C₁ * nn 0 h₁ * nn 0 h₂) + (C₂ * nn 0 h₁ * nn 0 h₂ + C₂ * nn 0 h₂ * nn 0 h₁) := by
        gcongr
        · exact h1 h₁ h₂ m₁ m₂
        · exact h2 h₁ h₂ m₁ m₂
        · exact h2 h₂ h₁ m₂ m₁
    _ = _ := by ring

/-! ### The part of second order -/

lemma int3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (a b c : ℝ) : a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) + c * (∫ x, h x ∂μ) = ∫ x, (a * f x + b * g x + c * h x) ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have h1 : ∫ x, (a * f x + b * g x) ∂μ = (∫ x, a * f x ∂μ) + ∫ x, b * g x ∂μ := integral_add (hf.const_mul a) (hg.const_mul b)
  have h2 : ∫ x, (a * f x + b * g x + c * h x) ∂μ = (∫ x, (a * f x + b * g x) ∂μ) + ∫ x, c * h x ∂μ :=
    integral_add ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c)
  rw [h2, h1]

lemma dc_poly {k : ℕ} {f : Vec3 → ℝ} (hf : Pg k f) : ∃ A, Dc A fun v => sM v * f v := by
  obtain ⟨hm, K, hK⟩ := hf
  obtain ⟨S, hS, hs⟩ := sM_bd (4 + k)
  have hK0 : 0 ≤ K := by
    have h0 := ang_pos 0
    have := (abs_nonneg _).trans (hK 0)
    by_contra hc
    have : K * ang 0 ^ k < 0 := mul_neg_of_neg_of_pos (not_le.mp hc) (by positivity)
    linarith
  refine ⟨S * K, measurable_sM.mul hm, fun v => ?_⟩
  have hv := ang_pos v
  have h1 := sM_pos v
  rw [abs_mul, abs_of_pos h1, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ sM v * (K * ang v ^ k) * ang v ^ 4 := by gcongr; exact hK v
    _ = ang v ^ (4 + k) * sM v * K := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact hs v

/-- For a collision invariant `φ` one has `𝓛 (M^{1/2} φ²) = -2 Γ(M^{1/2} φ, M^{1/2} φ)`. -/
lemma Lop_sq (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) (v : Vec3) :
    Lop (fun v => sM v * LinInv.inv a b d v ^ 2) v =
      -2 * Gam (fun v => sM v * LinInv.inv a b d v) (fun v => sM v * LinInv.inv a b d v) v := by
  set φ := LinInv.inv a b d with hφ
  have p1 := pg_inv a b d
  obtain ⟨A₁, h1⟩ := dc_poly p1
  obtain ⟨A₂, h2⟩ := dc_poly (p1.mul p1)
  have e2 : (fun v => sM v * (φ v * φ v)) = fun v => sM v * φ v ^ 2 := by funext v; ring
  rw [e2] at h2
  obtain ⟨A₀, -, h0⟩ := dc_sM
  rw [Lop_eq, Gam_eq, Gam_eq]
  have l1 : ∀ {A : ℝ} {h : Vec3 → ℝ}, Dc A h → ls h v = ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * sM p.1 * h p.1 ∂(volume.prod sphereProb) := by
    intro A h H
    rw [integral_prod _ ((lsI_int H v).comp_fst sphereProb)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have i0 := (lsI_int h0 v).comp_fst sphereProb
  have i1 := (lsI_int h1 v).comp_fst sphereProb
  have i2 := (lsI_int h2 v).comp_fst sphereProb
  have g1 := gpI_int h0 h2 v
  have g2 := gpI_int h2 h0 v
  have g3 := gpI_int h1 h1 v
  have key : gp sM (fun v => sM v * φ v ^ 2) v + gp (fun v => sM v * φ v ^ 2) sM v + 2 * gp (fun v => sM v * φ v) (fun v => sM v * φ v) v =
      sM v * φ v ^ 2 * ls sM v + sM v * ls (fun v => sM v * φ v ^ 2) v + 2 * (sM v * φ v) * ls (fun v => sM v * φ v) v := by
    have t1 := int3 g1 g2 g3 1 1 2
    have t2 := int3 i0 i2 i1 (sM v * φ v ^ 2) (sM v) (2 * (sM v * φ v))
    rw [one_mul, one_mul] at t1
    rw [gp_prod h0 h2, gp_prod h2 h0, gp_prod h1 h1, l1 h0, l1 h1, l1 h2]
    refine t1.trans (Eq.trans ?_ t2.symm)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have c1 := inv_coll a b d v p.1 p.2
    unfold collDiff at c1
    rw [← hφ] at c1
    have c2 := sM_post v p.1 p.2
    simp only
    set x := φ (vPost v p.1 p.2.1)
    set y := φ (wPost v p.1 p.2.1)
    set X := sM (vPost v p.1 p.2.1)
    set Y := sM (wPost v p.1 p.2.1)
    have c3 : x + y = φ v + φ p.1 := by linarith
    calc _ = ‖v - p.1‖ * sM p.1 * (X * Y) * (x + y) ^ 2 := by ring
      _ = _ := by rw [c2, c3]; ring
  rw [gp_symm sM] at key
  linarith

/-- `𝓛` vanishes on the null space. -/
lemma Lop_inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) (v : Vec3) : Lop (fun v => sM v * LinInv.inv a b d v) v = 0 := by
  set φ := LinInv.inv a b d with hφ
  obtain ⟨A₁, h1⟩ := dc_poly (pg_inv a b d)
  rw [← hφ] at h1
  obtain ⟨A₀, -, h0⟩ := dc_sM
  rw [Lop_eq, Gam_eq]
  have l1 : ∀ {A : ℝ} {h : Vec3 → ℝ}, Dc A h → ls h v = ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * sM p.1 * h p.1 ∂(volume.prod sphereProb) := by
    intro A h H
    rw [integral_prod _ ((lsI_int H v).comp_fst sphereProb)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have i0 := (lsI_int h0 v).comp_fst sphereProb
  have i1 := (lsI_int h1 v).comp_fst sphereProb
  have g1 := gpI_int h0 h1 v
  have g2 := gpI_int h1 h0 v
  have key : gp sM (fun v => sM v * φ v) v + gp (fun v => sM v * φ v) sM v =
      sM v * φ v * ls sM v + sM v * ls (fun v => sM v * φ v) v := by
    have t1 := int3 g1 g2 g2 1 1 0
    have t2 := int3 i0 i1 i1 (sM v * φ v) (sM v) 0
    rw [one_mul, one_mul, zero_mul, add_zero] at t1
    rw [zero_mul, add_zero] at t2
    rw [gp_prod h0 h1, gp_prod h1 h0, l1 h0, l1 h1]
    refine t1.trans (Eq.trans ?_ t2.symm)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have c1 := inv_coll a b d v p.1 p.2
    unfold collDiff at c1
    rw [← hφ] at c1
    have c2 := sM_post v p.1 p.2
    simp only
    set x := φ (vPost v p.1 p.2.1)
    set y := φ (wPost v p.1 p.2.1)
    set X := sM (vPost v p.1 p.2.1)
    set Y := sM (wPost v p.1 p.2.1)
    have c3 : x + y = φ v + φ p.1 := by linarith
    calc _ = ‖v - p.1‖ * sM p.1 * (X * Y) * (x + y) := by ring
      _ = _ := by rw [c2, c3]; ring
  rw [gp_symm sM] at key
  linarith

lemma Gam_smul_left (c : ℝ) (h k : Vec3 → ℝ) (v : Vec3) : Gam (fun w => c * h w) k v = c * Gam h k v := by
  have e1 : gp (fun w => c * h w) k v = c * gp h k v := by
    unfold gp
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only; ring)
  have e2 : ls (fun w => c * h w) v = c * ls h v := by
    unfold ls
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  rw [Gam_eq, Gam_eq, e1, e2]
  ring

lemma Lop_smul (c : ℝ) (h : Vec3 → ℝ) (v : Vec3) : Lop (fun w => c * h w) v = c * Lop h v := by
  have e : ∀ x : Vec3 → ℝ, Gam sM x v = Gam x sM v := fun x => Gam_symm _ _ v
  rw [Lop_eq, Lop_eq, e, e, Gam_smul_left]
  ring

lemma Lop_add {A B : ℝ} {h k : Vec3 → ℝ} (H : Dc A h) (K : Dc B k) (v : Vec3) : Lop (fun w => h w + k w) v = Lop h v + Lop k v := by
  obtain ⟨A₀, -, h0⟩ := dc_sM
  have e : ∀ x : Vec3 → ℝ, Gam sM x v = Gam x sM v := fun x => Gam_symm _ _ v
  rw [Lop_eq, Lop_eq, Lop_eq, e, e, e, Gam_add_left H K h0]
  ring

lemma Lop_sub {A B : ℝ} {h k : Vec3 → ℝ} (H : Dc A h) (K : Dc B k) (v : Vec3) : Lop (fun w => h w - k w) v = Lop h v - Lop k v := by
  have := Lop_add H (K.smul (-1)) v
  rw [Lop_smul] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this

end DiffusionWaves.FB.GL
