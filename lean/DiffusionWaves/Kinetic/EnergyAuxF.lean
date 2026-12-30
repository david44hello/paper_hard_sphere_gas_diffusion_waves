-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxC

public import DiffusionWaves.Kinetic.EnergyAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The two parts of the estimate at a fixed time

The part that is orthogonal to the null space of `𝓛`, and the part in the null space, for a linear equation with a given right side.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Joint measurability -/

lemma Pm.jm {u : ℝ → Vec3 → ℝ} (h : Pm u) : Jm fun _ => u := Measurable.comp (g := fun z : Phase => u z.1 z.2) h measurable_snd

lemma pm_of_jm {h : ℝ → ℝ → Vec3 → ℝ} (H : Jm h) (t : ℝ) : Pm (h t) :=
  Measurable.comp (g := fun q : ℝ × Phase => h q.1 q.2.1 q.2.2) H (by fun_prop : Measurable fun z : Phase => (t, z))

lemma pm_Gam {u w : ℝ → Vec3 → ℝ} (h : Pm u) (h' : Pm w) : Pm fun x => Gam (u x) (w x) := pm_of_jm (jm_Gam h.jm h'.jm) 0

lemma pm_const {φ : Vec3 → ℝ} (hφ : Measurable φ) : Pm fun _ => φ := hφ.comp measurable_snd

lemma pm_Lop {u : ℝ → Vec3 → ℝ} (h : Pm u) : Pm fun x => Lop (u x) := by
  have h1 := (pm_Gam (pm_const measurable_sM) h).smul 2
  have e : (fun x => Lop (u x)) = fun x v => 2 * Gam sM (u x) v := by funext x v; exact Lop_eq _ _
  rw [e]; exact h1

lemma pm_Proj {u : ℝ → Vec3 → ℝ} (h : Pm u) : Pm fun x => Proj (u x) := pm_of_jm (jm_Proj h.jm) 0

/-- The part that is orthogonal to the null space. -/
noncomputable def pr (u : ℝ → Vec3 → ℝ) (x : ℝ) (v : Vec3) : ℝ := u x v - Proj (u x) v

lemma pm_pr {u : ℝ → Vec3 → ℝ} (h : Pm u) : Pm (pr u) := h.sub (pm_Proj h)

lemma ml_meas {u : ℝ → Vec3 → ℝ} (h : Pm u) (j : Fin 9) : Measurable fun x => ml (u x) j := by
  have h1 : Measurable fun z : Phase => sM z.2 * (pp j z.2 * u z.1 z.2) :=
    (measurable_sM.comp measurable_snd).mul (((pg_pp j).1.comp measurable_snd).mul h)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- The square of the moments, integrated over `x`. -/
noncomputable def F5 (u : ℝ → Vec3 → ℝ) : ℝ := ∫ x, m5' (ml (u x))

lemma F5_nonneg (u : ℝ → Vec3 → ℝ) : 0 ≤ F5 u := integral_nonneg fun x => m5'_nonneg _

lemma ml_sq_int : ∃ C > (0 : ℝ), (∀ u : ℝ → Vec3 → ℝ, Pm u → NN 0 u < ⊤ → ∀ j, Integrable (fun x => ml (u x) j ^ 2) ∧
      ∫ x, ml (u x) j ^ 2 ≤ C * (NN 0 u).toReal) ∧
    ∀ u : ℝ → Vec3 → ℝ, Pm u → NI u < ⊤ → ∀ j, Integrable (fun x => ml (u x) j ^ 2) ∧ ∫ x, ml (u x) j ^ 2 ≤ C * (NI u).toReal := by
  obtain ⟨C, hC, h⟩ := ml_bd
  refine ⟨C, hC, fun u hu hf j => ?_, fun u hu hf j => ?_⟩
  · obtain ⟨i1, e1⟩ := NN_real hu hf
    have hb : ∀ᵐ x, ml (u x) j ^ 2 ≤ C * (nn 0 (u x)).toReal := by
      filter_upwards [NN_ae hu hf] with x hx
      exact (((h (u x) (hu.slice x)).1 hx) j).1
    have i2 : Integrable fun x => ml (u x) j ^ 2 := (i1.const_mul C).mono' ((ml_meas hu j).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hb] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
    refine ⟨i2, ?_⟩
    rw [← e1, ← integral_const_mul]
    exact integral_mono_ae i2 (i1.const_mul C) hb
  · obtain ⟨i1, e1⟩ := NI_real hu hf
    have hb : ∀ᵐ x, ml (u x) j ^ 2 ≤ C * (ni (u x)).toReal := by
      filter_upwards [NI_ae hu hf] with x hx
      exact ((h (u x) (hu.slice x)).2 hx) j
    have i2 : Integrable fun x => ml (u x) j ^ 2 := (i1.const_mul C).mono' ((ml_meas hu j).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hb] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
    refine ⟨i2, ?_⟩
    rw [← e1, ← integral_const_mul]
    exact integral_mono_ae i2 (i1.const_mul C) hb

lemma m5_int {u : ℝ → Vec3 → ℝ} (hu : Pm u) (hf : NN 0 u < ⊤) : Integrable fun x => m5' (ml (u x)) := by
  obtain ⟨C, hC, h, -⟩ := ml_sq_int
  have i := fun j => (h u hu hf j).1
  unfold m5'
  exact ((((i 0).add (i 1)).add (i 2)).add (i 3)).add (i 4)

/-- `‖ν^{1/2} u‖² ≤ 2 ‖ν^{1/2} (1 - Π) u‖² + C ∫ |moments|²`, and the moments are bounded by the norm. -/
lemma NN_split : ∃ C > (0 : ℝ), ∀ (k : ℕ) (u : ℝ → Vec3 → ℝ), Pm u → (∀ x, Pg k (u x)) → NN 1 u < ⊤ →
    NN 1 (pr u) < ⊤ ∧ (NN 1 u).toReal ≤ 2 * (NN 1 (pr u)).toReal + C * F5 u ∧ F5 u ≤ C * (NN 0 u).toReal := by
  obtain ⟨C₁, hC₁, h1⟩ := nn_Proj' 1
  obtain ⟨C₂, hC₂, h2, -⟩ := ml_sq_int
  refine ⟨2 * C₁ + 5 * C₂, by positivity, fun k u hu hg hf => ?_⟩
  have f0 : NN 0 u < ⊤ := (NN_mono (by norm_num) u).trans_lt hf
  have hm := m5_int hu f0
  have hP : NN 1 (fun x => Proj (u x)) ≤ ENNReal.ofReal (C₁ * F5 u) := by
    unfold NN F5
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hm.const_mul C₁) (Eventually.of_forall fun x => mul_nonneg hC₁.le (m5'_nonneg _))]
    refine lintegral_mono fun x => ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (pg_nn_proj (hg x) 1).ne (mul_nonneg hC₁.le (m5'_nonneg _))).mpr (h1 k (u x) (hg x))
  have fP : NN 1 (fun x => Proj (u x)) < ⊤ := hP.trans_lt ENNReal.ofReal_lt_top
  have fr : NN 1 (pr u) < ⊤ := NN_sub_lt hu (pm_Proj hu) hf fP
  have hF := F5_nonneg u
  refine ⟨fr, ?_, ?_⟩
  · have e : (fun x v => pr u x v + Proj (u x) v) = u := by funext x v; unfold pr; ring
    have h3 := NN_add (pm_pr hu) (pm_Proj hu) 1
    rw [e] at h3
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) fr.ne, ENNReal.mul_ne_top (by simp) fP.ne⟩) h3
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) fr.ne) (ENNReal.mul_ne_top (by simp) fP.ne), ENNReal.toReal_mul, ENNReal.toReal_mul] at h4
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rw [ENNReal.toReal_ofReal (by positivity)] at h5
    simp only [ENNReal.toReal_ofNat] at h4
    have : 0 ≤ 5 * C₂ * F5 u := by positivity
    linarith
  · have i := fun j => h2 u hu f0 j
    have e : F5 u = (∫ x, ml (u x) 0 ^ 2) + (∫ x, ml (u x) 1 ^ 2) + (∫ x, ml (u x) 2 ^ 2) + (∫ x, ml (u x) 3 ^ 2) + ∫ x, ml (u x) 4 ^ 2 := by
      have i01 : Integrable fun x => ml (u x) 0 ^ 2 + ml (u x) 1 ^ 2 := (i 0).1.add (i 1).1
      have i02 : Integrable fun x => ml (u x) 0 ^ 2 + ml (u x) 1 ^ 2 + ml (u x) 2 ^ 2 := i01.add (i 2).1
      have i03 : Integrable fun x => ml (u x) 0 ^ 2 + ml (u x) 1 ^ 2 + ml (u x) 2 ^ 2 + ml (u x) 3 ^ 2 := i02.add (i 3).1
      unfold F5 m5'
      rw [integral_add i03 (i 4).1, integral_add i02 (i 3).1, integral_add i01 (i 2).1, integral_add (i 0).1 (i 1).1]
    have n0 : 0 ≤ (NN 0 u).toReal := ENNReal.toReal_nonneg
    have : 0 ≤ C₁ * (NN 0 u).toReal := by positivity
    rw [e]
    linarith [(i 0).2, (i 1).2, (i 2).2, (i 3).2, (i 4).2]

lemma NI_Lop : ∃ C > (0 : ℝ), ∀ (k : ℕ) (u : ℝ → Vec3 → ℝ), (∀ x, Pg k (u x)) → NI (fun x => Lop (u x)) ≤ ENNReal.ofReal C * NN 1 (pr u) := by
  obtain ⟨C, hC, h⟩ := Lop_ni
  refine ⟨C, hC, fun k u hu => ?_⟩
  unfold NI NN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => h k (u x) (hu x)

/-- **The part without fluid.** -/
theorem micro_x (H : CitedInputs) : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (k l : ℕ) (z N σ w T : ℝ → Vec3 → ℝ), Pm z → Pm N → Pm σ → Pm w →
    (∀ x, Pg k (z x)) → (∀ x, Pg l (N x)) → (∀ x, ∀ j : Fin 9, j ≤ 4 → mg (N x) j = 0) → NN 1 z < ⊤ → NI N < ⊤ → NN 0 σ < ⊤ → NN 1 w < ⊤ →
    (∫ y : Phase, z y.1 y.2 * (y.2 0 * w y.1 y.2) = 0) → (∀ x v, T x v = Lop (z x) v + N x v + σ x v - v 0 * w x v) →
    Integrable (fun y : Phase => z y.1 y.2 * T y.1 y.2) volume ∧
    2 * ∫ y : Phase, z y.1 y.2 * T y.1 y.2 ≤ -(c * (NN 1 (pr z)).toReal) + C * (NI N).toReal + 2 * ∫ y : Phase, z y.1 y.2 * σ y.1 y.2 := by
  obtain ⟨c, hc, hco⟩ := coercive H
  obtain ⟨CL, hCL, hL⟩ := NI_Lop
  obtain ⟨Cs, hCs, hsp⟩ := NN_split
  refine ⟨c, hc, 1 / c, by positivity, fun k l z N σ w T mz mN mσ mw gz gN oN fz fN fσ fw h0 eT => ?_⟩
  obtain ⟨fr, -, -⟩ := hsp k z mz gz fz
  have mL := pm_Lop mz
  have fL : NI (fun x => Lop (z x)) < ⊤ := (hL k z gz).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fr)
  have fz0 : NN 0 z < ⊤ := (NN_mono (by norm_num) z).trans_lt fz
  have i1 := pmul_int mz mL fz fL
  have i2 := pmul_int mz mN fz fN
  have i3 := pmul_int0 mz mσ fz0 fσ
  have mv : Pm fun x v => v 0 * w x v := mw.wt (measurable_coord 0)
  have i4 := pmul_int mz mv fz ((NI_v w).trans_lt fw)
  have i12 : Integrable (fun y : Phase => z y.1 y.2 * Lop (z y.1) y.2 + z y.1 y.2 * N y.1 y.2) volume := i1.add i2
  have i123 : Integrable (fun y : Phase => z y.1 y.2 * Lop (z y.1) y.2 + z y.1 y.2 * N y.1 y.2 + z y.1 y.2 * σ y.1 y.2) volume := i12.add i3
  have e : (fun y : Phase => z y.1 y.2 * T y.1 y.2) = fun y : Phase => z y.1 y.2 * Lop (z y.1) y.2 + z y.1 y.2 * N y.1 y.2 +
      z y.1 y.2 * σ y.1 y.2 - z y.1 y.2 * (y.2 0 * w y.1 y.2) := by funext y; rw [eT]; ring
  refine ⟨by rw [e]; exact i123.sub i4, ?_⟩
  rw [e, integral_sub i123 i4, integral_add i12 i3, integral_add i1 i2, h0, sub_zero]
  -- the linear part
  have b1 : ∫ y : Phase, z y.1 y.2 * Lop (z y.1) y.2 ≤ -(c * (NN 1 (pr z)).toReal) := by
    obtain ⟨j1, e1⟩ := phase_fub i1
    obtain ⟨j2, e2⟩ := NN_real (pm_pr mz) fr
    rw [e1, ← e2, ← integral_const_mul, ← integral_neg]
    refine integral_mono_ae j1 (j2.const_mul c).neg ?_
    filter_upwards [NN_ae mz fz] with x hx
    exact (hco k (z x) (gz x) hx).2
  -- the quadratic part
  have b2 : ∫ y : Phase, z y.1 y.2 * N y.1 y.2 = ∫ y : Phase, pr z y.1 y.2 * N y.1 y.2 := by
    have i5 := pmul_int (pm_pr mz) mN fr fN
    rw [(phase_fub i2).2, (phase_fub i5).2]
    refine integral_congr_ae ?_
    filter_upwards [NN_ae mz fz, NI_ae mN fN] with x hx hx'
    have k1 := mul_int (mz.slice x) (mN.slice x) hx hx'
    have k2 := mul_int (pg_Proj (gz x)).1 (mN.slice x) (pg_nn_proj (gz x) 1) hx'
    simp only [pr, sub_mul]
    rw [integral_sub k1 k2, proj_orth (gz x) (gN x) (oN x), sub_zero]
  have b3 := (abs_le.mp (cs_phase1 (pm_pr mz) mN fr fN (t := c / 2) (by positivity))).2
  rw [b2]
  have e3 : (NI N).toReal / (4 * (c / 2)) = 1 / c * (NI N).toReal / 2 := by field_simp; ring
  rw [e3] at b3
  linarith

/-- **The part in the null space.** -/
theorem macro_x : ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (k : ℕ) (w q T : ℝ → Vec3 → ℝ), Pm w → (∀ x, Pg k (w x)) →
    (∀ᵐ x, Ax (q x)) → NN 1 w < ⊤ → Integrable (fun x => ∑ j, ml (q x) j ^ 2) → (∀ x v, T x v = q x v - v 0 * w x v) →
    Integrable (fun x => BB ε (ml (T x)) (ml (w x))) →
    ∫ x, BB ε (ml (T x)) (ml (w x)) ≤ -(c * F5 w) + C * ((NN 1 (pr w)).toReal + ∫ x, ∑ j, ml (q x) j ^ 2) := by
  obtain ⟨ε, hε, c, hc, C, hC, h⟩ := macro_v
  obtain ⟨Cs, hCs, hsp⟩ := NN_split
  refine ⟨ε, hε, c, hc, C, hC, fun k w q T mw gw aq fw iq eT iB => ?_⟩
  obtain ⟨fr, -, -⟩ := hsp k w mw gw fw
  have fr0 : NN 0 (pr w) < ⊤ := (NN_mono (by norm_num) _).trans_lt fr
  have fw0 : NN 0 w < ⊤ := (NN_mono (by norm_num) _).trans_lt fw
  obtain ⟨j2, e2⟩ := NN_real (pm_pr mw) fr0
  have hle : (NN 0 (pr w)).toReal ≤ (NN 1 (pr w)).toReal := ENNReal.toReal_mono fr.ne (NN_mono (by norm_num) _)
  have i1 : Integrable fun x => -(c * m5' (ml (w x))) := ((m5_int mw fw0).const_mul c).neg
  have i2 : Integrable fun x => C * ((nn 0 (pr w x)).toReal + ∑ j, ml (q x) j ^ 2) := (j2.add iq).const_mul C
  have key : ∫ x, BB ε (ml (T x)) (ml (w x)) ≤ ∫ x, (-(c * m5' (ml (w x))) + C * ((nn 0 (pr w x)).toReal + ∑ j, ml (q x) j ^ 2)) := by
    refine integral_mono_ae iB (i1.add i2) ?_
    filter_upwards [aq, NN_ae mw fw0] with x h1 h2
    have := h k (w x) (q x) (gw x) h1 h2
    rw [show T x = fun v => q x v - v 0 * w x v from funext (eT x)]
    exact this
  refine key.trans ?_
  rw [integral_add i1 i2, integral_neg, integral_const_mul, integral_const_mul, integral_add j2 iq, e2]
  unfold F5
  gcongr

end DiffusionWaves.FB.EN
