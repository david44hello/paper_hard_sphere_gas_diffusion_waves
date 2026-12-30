-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxDecay

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # The bilinear collision operator on functions of `(t, x, v)` -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Algebra -/

private lemma Q_half {p A B : ℝ} (hp : 6 < p) {f g : Vec3 → ℝ} (hf : VB p A f) (hg : VB p B g) (v : Vec3) :
    Integrable (nearKernel (-1) v f g) nearPairMeasure ∧ (∫ z, nearKernel (-1) v f g z ∂nearPairMeasure) = Qplus f g v - f v * nu g v := by
  obtain ⟨h1, h2⟩ := near_kernel_integral hp hf.nonneg hg.nonneg (vb_near hf) (vb_near hg) (-1) v
  exact ⟨h1, by rw [h2]; ring⟩

private lemma Q_halves {p A B : ℝ} (hp : 6 < p) {f g : Vec3 → ℝ} (hf : VB p A f) (hg : VB p B g) (v : Vec3) :
    Qbilin f g v = (1 / 2 : ℝ) * ((∫ z, nearKernel (-1) v f g z ∂nearPairMeasure) + ∫ z, nearKernel (-1) v g f z ∂nearPairMeasure) := by
  rw [(Q_half hp hf hg v).2, (Q_half hp hg hf v).2]; unfold Qbilin; ring

lemma Qbilin_symm (f g : Vec3 → ℝ) (v : Vec3) : Qbilin f g v = Qbilin g f v := by unfold Qbilin; ring

lemma Qbilin_add {p A B C : ℝ} (hp : 6 < p) {f f' g : Vec3 → ℝ} (hf : VB p A f) (hf' : VB p B f') (hg : VB p C g) (v : Vec3) :
    Qbilin (fun w => f w + f' w) g v = Qbilin f g v + Qbilin f' g v := by
  rw [Q_halves hp (hf.add hf') hg, Q_halves hp hf hg, Q_halves hp hf' hg]
  have e1 : (∫ z, nearKernel (-1) v (fun w => f w + f' w) g z ∂nearPairMeasure) =
      (∫ z, nearKernel (-1) v f g z ∂nearPairMeasure) + ∫ z, nearKernel (-1) v f' g z ∂nearPairMeasure := by
    rw [← integral_add (Q_half hp hf hg v).1 (Q_half hp hf' hg v).1]
    exact integral_congr_ae (Eventually.of_forall fun z => by unfold nearKernel; ring)
  have e2 : (∫ z, nearKernel (-1) v g (fun w => f w + f' w) z ∂nearPairMeasure) =
      (∫ z, nearKernel (-1) v g f z ∂nearPairMeasure) + ∫ z, nearKernel (-1) v g f' z ∂nearPairMeasure := by
    rw [← integral_add (Q_half hp hg hf v).1 (Q_half hp hg hf' v).1]
    exact integral_congr_ae (Eventually.of_forall fun z => by unfold nearKernel; ring)
  rw [e1, e2]; ring

lemma Qbilin_smul (c : ℝ) (f g : Vec3 → ℝ) (v : Vec3) : Qbilin (fun w => c * f w) g v = c * Qbilin f g v := by
  have e1 : Qplus (fun w => c * f w) g v = c * Qplus f g v := by
    unfold Qplus
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  have e2 : Qplus g (fun w => c * f w) v = c * Qplus g f v := by
    unfold Qplus
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
  have e3 : nu (fun w => c * f w) v = c * nu f v := by
    unfold nu
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by ring)
  unfold Qbilin; rw [e1, e2, e3]; ring

lemma Qbilin_neg (f g : Vec3 → ℝ) (v : Vec3) : Qbilin (fun w => -f w) g v = -Qbilin f g v := by
  have h := Qbilin_smul (-1) f g v
  simpa only [neg_one_mul] using h

lemma Qbilin_sub {p A B C : ℝ} (hp : 6 < p) {f f' g : Vec3 → ℝ} (hf : VB p A f) (hf' : VB p B f') (hg : VB p C g) (v : Vec3) :
    Qbilin (fun w => f w - f' w) g v = Qbilin f g v - Qbilin f' g v := by
  have h := Qbilin_add hp hf hf'.neg hg v
  rw [Qbilin_neg] at h
  simpa only [sub_eq_add_neg] using h

/-- `Q(f, c - f) - Q(h, c - h) = Q(f - h, c - f - h)`. -/
lemma Q_quad {p A B C : ℝ} (hp : 6 < p) {f h c : Vec3 → ℝ} (hf : VB p A f) (hh : VB p B h) (hc : VB p C c) (v : Vec3) :
    Qbilin f (fun w => c w - f w) v - Qbilin h (fun w => c w - h w) v = Qbilin (fun w => f w - h w) (fun w => c w - (f w + h w)) v := by
  rw [Qbilin_symm f, Qbilin_symm h, Qbilin_symm (fun w => f w - h w), Qbilin_sub hp hc hf hf, Qbilin_sub hp hc hh hh,
    Qbilin_sub hp hc (hf.add hh) (hf.sub hh), Qbilin_add hp hf hh (hf.sub hh), Qbilin_symm c (fun w => f w - h w),
    Qbilin_symm f (fun w => f w - h w), Qbilin_symm h (fun w => f w - h w), Qbilin_sub hp hf hh hc, Qbilin_sub hp hf hh hf,
    Qbilin_sub hp hf hh hh, Qbilin_symm c f, Qbilin_symm c h, Qbilin_symm h f]
  ring

/-- `2 Q(M, g) = 𝒦 g - ν g`. -/
lemma two_Q (H : CitedInputs) {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : VB p A g) (v : Vec3) :
    2 * Qbilin stdGas g v = (∫ w, kap v w * g w) - nuM v * g v := by
  obtain ⟨K, hK, hM⟩ := std_wt p
  have hi := kap_int H hp hg v
  have hl : Integrable fun w => ‖v - w‖ * g w := near_frequency_integrable hp hg.nonneg (vb_near hg) v
  have hD : Integrable fun w => kD v w * g w := by
    refine ((hi.add (hl.const_mul (stdGas v))).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]; unfold kap; ring
  have hq : Qplus stdGas g v = ∫ w, kD v w * g w := grad_carleman_integral H.carleman 1 1 0 one_pos one_pos v g hg.1 hD
  have e : (∫ w, kap v w * g w) = 2 * Qplus stdGas g v - stdGas v * nu g v := by
    rw [hq, nu, ← integral_const_mul, ← integral_const_mul, ← integral_sub (hD.const_mul 2) (hl.const_mul (stdGas v))]
    exact integral_congr_ae (Eventually.of_forall fun w => by unfold kap; ring)
  rw [e]
  unfold Qbilin nuM
  rw [near_Qplus_symm stdGas g v]; ring

lemma Q_diag (f : Vec3 → ℝ) (v : Vec3) : Q f v = Qbilin f f v := by unfold Q Qbilin; ring

/-- The collision operator near the Maxwellian. -/
lemma Q_near (H : CitedInputs) {p A : ℝ} (hp : 6 < p) {d : Vec3 → ℝ} (hd : VB p A d) (v : Vec3) :
    Q (fun w => stdGas w + d w) v = (∫ w, kap v w * d w) - nuM v * d v + Qbilin d d v := by
  obtain ⟨K, hK, hM⟩ := std_wt p
  have h0 : Qbilin stdGas stdGas v = 0 := by rw [← Q_diag]; exact Q_maxwellian_eq_zero 1 1 0 v
  rw [Q_diag, Qbilin_add hp hM hd (hM.add hd), Qbilin_symm stdGas, Qbilin_symm d, Qbilin_add hp hM hd hM, Qbilin_add hp hM hd hd, h0,
    Qbilin_symm d stdGas, ← two_Q H hp hd]
  ring

/-! ### Bounds -/

lemma Qplus_abs (f g : Vec3 → ℝ) (v : Vec3) :
    ENNReal.ofReal |Qplus f g v| ≤ QE (fun w => ENNReal.ofReal |f w|) (fun w => ENNReal.ofReal |g w|) v := by
  unfold Qplus QE
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun σ => le_of_eq ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]

lemma nu_abs (g : Vec3 → ℝ) (v : Vec3) : ENNReal.ofReal |nu g v| ≤ nE (fun w => ENNReal.ofReal |g w|) v := by
  unfold nu nE
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => le_of_eq ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]

lemma Qbilin_abs (f g : Vec3 → ℝ) (v : Vec3) : ENNReal.ofReal |Qbilin f g v| ≤
    QE (fun w => ENNReal.ofReal |f w|) (fun w => ENNReal.ofReal |g w|) v + QE (fun w => ENNReal.ofReal |g w|) (fun w => ENNReal.ofReal |f w|) v +
      (ENNReal.ofReal |f v| * nE (fun w => ENNReal.ofReal |g w|) v + ENNReal.ofReal |g v| * nE (fun w => ENNReal.ofReal |f w|) v) := by
  have h : |Qbilin f g v| ≤ |Qplus f g v| + |Qplus g f v| + (|f v| * |nu g v| + |g v| * |nu f v|) := by
    unfold Qbilin
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← abs_mul, ← abs_mul]
    have h1 := abs_sub (Qplus f g v + Qplus g f v - f v * nu g v) (g v * nu f v)
    have h2 := abs_sub (Qplus f g v + Qplus g f v) (f v * nu g v)
    have h3 := abs_add_le (Qplus f g v) (Qplus g f v)
    have h4 := abs_nonneg (Qplus f g v + Qplus g f v - f v * nu g v - g v * nu f v)
    linarith
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  · exact Qplus_abs f g v
  · exact Qplus_abs g f v
  · exact nu_abs g v
  · exact nu_abs f v

lemma QE_const_left {c : ℝ≥0∞} (hc : c ≠ ⊤) (F G : Vec3 → ℝ≥0∞) (v : Vec3) : QE (fun w => c * F w) G v = c * QE F G v := by
  rw [mul_QE hc]
  unfold QE
  exact lintegral_congr fun w => lintegral_congr fun σ => by ring

/-- `|Q(f, g)| ≤ c QT |f|` for `|g| ≤ c ⟨v⟩^{-p}`. -/
lemma Qbilin_QT {p c : ℝ} {f g : Vec3 → ℝ} (hf : Measurable f) (hg : VB p c g) (v : Vec3) :
    ENNReal.ofReal |Qbilin f g v| ≤ ENNReal.ofReal c * QT p (fun w => ENNReal.ofReal |f w|) v := by
  have hc := hg.nonneg
  have hgE : ∀ w, ENNReal.ofReal |g w| ≤ ENNReal.ofReal c * wE p w := fun w => by
    unfold wE; rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hg.2 w)
  have hfm : Measurable fun w => ENNReal.ofReal |f w| := (continuous_abs.measurable.comp hf).ennreal_ofReal
  refine (Qbilin_abs f g v).trans ?_
  have h1 : QE (fun w => ENNReal.ofReal |g w|) (fun w => ENNReal.ofReal |f w|) v ≤ ENNReal.ofReal c * QE (wE p) (fun w => ENNReal.ofReal |f w|) v := by
    rw [← QE_const_left ENNReal.ofReal_ne_top]; exact QE_mono hgE (fun _ => le_rfl) v
  have h2 : QE (fun w => ENNReal.ofReal |f w|) (fun w => ENNReal.ofReal |g w|) v ≤ ENNReal.ofReal c * QE (wE p) (fun w => ENNReal.ofReal |f w|) v := by
    rw [QE_swap (wE_meas p) hfm, ← QE_const ENNReal.ofReal_ne_top]; exact QE_mono (fun _ => le_rfl) hgE v
  have h3 : nE (fun w => ENNReal.ofReal |g w|) v ≤ ENNReal.ofReal c * nE (wE p) v := by
    rw [← nE_const ENNReal.ofReal_ne_top]; exact nE_mono hgE v
  calc _ ≤ ENNReal.ofReal c * QE (wE p) (fun w => ENNReal.ofReal |f w|) v + ENNReal.ofReal c * QE (wE p) (fun w => ENNReal.ofReal |f w|) v +
        (ENNReal.ofReal |f v| * (ENNReal.ofReal c * nE (wE p) v) + ENNReal.ofReal c * wE p v * nE (fun w => ENNReal.ofReal |f w|) v) := by
        gcongr
        exact hgE v
    _ = _ := by unfold QT; ring

/-! ### Functions of `(t, x, v)` -/

/-- The bilinear operator at every `(t, x)`. -/
noncomputable def Qb (f g : STV → ℝ) (z : STV) : ℝ := Qbilin (fun w => f (z.1, z.2.1, w)) (fun w => g (z.1, z.2.1, w)) z.2.2

lemma lft_Qplus_meas {f g : STV → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z : STV => Qplus (fun w => f (z.1, z.2.1, w)) (fun w => g (z.1, z.2.1, w)) z.2.2 := by
  have hv : Measurable fun q : (STV × Vec3) × Sphere2 => vPost q.1.1.2.2 q.1.2 q.2.1 := by unfold vPost; fun_prop
  have hw : Measurable fun q : (STV × Vec3) × Sphere2 => wPost q.1.1.2.2 q.1.2 q.2.1 := by unfold wPost; fun_prop
  have h1 : Measurable fun q : (STV × Vec3) × Sphere2 => f (q.1.1.1, q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) :=
    hf.comp (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ((q.1.1.1, q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : STV))
  have h2 : Measurable fun q : (STV × Vec3) × Sphere2 => g (q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) :=
    hg.comp (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ((q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : STV))
  have h3 : Measurable fun q : (STV × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖ *
      (f (q.1.1.1, q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) * g (q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1)) :=
    (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖).mul (h1.mul h2)
  have h4 : Measurable fun q : STV × Vec3 => ∫ σ : Sphere2, ‖q.1.2.2 - q.2‖ *
      (f (q.1.1, q.1.2.1, vPost q.1.2.2 q.2 σ.1) * g (q.1.1, q.1.2.1, wPost q.1.2.2 q.2 σ.1)) ∂sphereProb :=
    (StronglyMeasurable.integral_prod_right' h3.stronglyMeasurable).measurable
  exact (StronglyMeasurable.integral_prod_right' h4.stronglyMeasurable).measurable

lemma lft_nu_meas {g : STV → ℝ} (hg : Measurable g) : Measurable fun z : STV => nu (fun w => g (z.1, z.2.1, w)) z.2.2 := by
  have h2 : Measurable fun q : STV × Vec3 => g (q.1.1, q.1.2.1, q.2) := hg.comp (by fun_prop)
  have h3 : Measurable fun q : STV × Vec3 => ‖q.1.2.2 - q.2‖ * g (q.1.1, q.1.2.1, q.2) :=
    (by fun_prop : Measurable fun q : STV × Vec3 => ‖q.1.2.2 - q.2‖).mul h2
  exact (StronglyMeasurable.integral_prod_right' h3.stronglyMeasurable).measurable

lemma Qb_meas {f g : STV → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable (Qb f g) := by
  have h := ((((lft_Qplus_meas hf hg).add (lft_Qplus_meas hg hf)).sub (hf.mul (lft_nu_meas hg))).sub (hg.mul (lft_nu_meas hf))).const_mul (1 / 2 : ℝ)
  exact h

lemma Qb_abs {p c : ℝ} {f g : STV → ℝ} (hf : Measurable f) (hg : PB p c g) (z : STV) :
    aE (Qb f g) z ≤ ENNReal.ofReal c * lft (QT p) (aE f) z :=
  Qbilin_QT (hf.comp (by fun_prop)) (hg.slice z.1 z.2.1) z.2.2

lemma PB.add {p A B : ℝ} {f g : STV → ℝ} (hf : PB p A f) (hg : PB p B g) : PB p (A + B) (fun z => f z + g z) :=
  ⟨hf.1.add hg.1, fun z => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hf.2 z) (hg.2 z))⟩

lemma PB.sub {p A B : ℝ} {f g : STV → ℝ} (hf : PB p A f) (hg : PB p B g) : PB p (A + B) (fun z => f z - g z) :=
  ⟨hf.1.sub hg.1, fun z => (abs_sub _ _).trans (by rw [add_mul]; exact add_le_add (hf.2 z) (hg.2 z))⟩

lemma PB.mono {p A B : ℝ} {f : STV → ℝ} (hf : PB p A f) (h : A ≤ B) : PB p B f :=
  ⟨hf.1, fun z => (hf.2 z).trans (mul_le_mul_of_nonneg_right h (wt_pos p _).le)⟩

lemma Qb_bd (H : CitedInputs) {p A c : ℝ} (hp : 6 < p) {f g : STV → ℝ} (hf : PB p A f) (hg : PB p c g) : Bd (Qb f g) := by
  obtain ⟨C, hC, hrow⟩ := QT_row H hp
  have hA := hf.nonneg
  have hc := hg.nonneg
  have hn1 := nu1_pos
  refine ⟨Qb_meas hf.1 hg.1, c * (A * (C * nu1)), by positivity, fun z => ?_⟩
  have h1 : aE (Qb f g) z ≤ ENNReal.ofReal (c * (A * (C * nu1))) := by
    refine (Qb_abs hf.1 hg z).trans ?_
    calc _ ≤ ENNReal.ofReal c * QT p (fun w => ENNReal.ofReal A * wE p w) z.2.2 := by
          refine mul_le_mul_right (QT_mono p (fun w => ?_) _) _
          unfold wE aE; rw [← ENNReal.ofReal_mul hA]; exact ENNReal.ofReal_le_ofReal (hf.2 _)
      _ = ENNReal.ofReal c * (ENNReal.ofReal A * QT p (wE p) z.2.2) := by rw [QT_const p ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal A * ENNReal.ofReal (C * (nuM z.2.2 * wt p z.2.2))) := by gcongr; exact hrow _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hc]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC.le) hA) hc)
          have h2 := nuM_le z.2.2
          have h3 : ang z.2.2 * wt p z.2.2 ≤ 1 := by
            calc _ = wt (-1) z.2.2 * wt p z.2.2 := by unfold wt; rw [neg_neg, Real.rpow_one]
              _ = wt (-1 + p) z.2.2 := wt_mul _ _ _
              _ ≤ 1 := wt_le_one (by linarith) _
          calc _ ≤ nu1 * ang z.2.2 * wt p z.2.2 := mul_le_mul_of_nonneg_right h2 (wt_pos p _).le
            _ = nu1 * (ang z.2.2 * wt p z.2.2) := by ring
            _ ≤ nu1 * 1 := mul_le_mul_of_nonneg_left h3 hn1.le
            _ = nu1 := mul_one _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- The tail estimate for both norms. -/
lemma tail_norm (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ C : ℝ, 0 < C ∧ ∀ {a b γ : ℝ} {N N' : (STV → ℝ≥0∞) → ℝ≥0∞}, NP p a b γ N N' →
    ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (QT p) G) ≤ ENNReal.ofReal C * N G := by
  obtain ⟨C₁, hC₁, h₁⟩ := QT_row H hp
  obtain ⟨C₂, hC₂, h₂⟩ := QT_sq H hp
  refine ⟨C₁ + C₂ + 1, by positivity, fun {a b γ N N'} hN {G} hG => hN.tail (by positivity) (fun v => ?_) (fun G hG => ?_) hG⟩
  · exact (h₁ v).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (mul_pos (nuM_pos v) (wt_pos p v)).le))
  · exact (h₂ G hG).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _)

end DiffusionWaves.SplitAux
