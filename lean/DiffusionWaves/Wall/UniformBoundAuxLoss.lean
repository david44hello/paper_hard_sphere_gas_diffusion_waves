-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Collisions

public import DiffusionWaves.Wall.LocalExistence
public import DiffusionWaves.Wall.Restart
public import DiffusionWaves.Wall.Glue

public import DiffusionWaves.Wall.Growth

public import GasFollowsEuler.Steps.StripAuxC

import Mathlib.Tactic

@[expose] public section

/-! # The loss along the paths above the wall -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.StripTools

open scoped ENNReal Topology

/-- `k` for `|v| ≤ R`, and zero for larger velocities. -/
noncomputable def ubCut (R : ℝ) (k : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := if ‖z.2‖ ≤ R then k r z else 0

theorem ub_cut_measurable (R : ℝ) {k : ℝ → Phase → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (ubCut R k)) :=
  Measurable.ite (measurableSet_le (by fun_prop : Measurable fun q : ℝ × Phase => ‖q.2.2‖) measurable_const) hk
    measurable_const

/-- The source `Q(f, f)`. -/
noncomputable def ubSrc (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := Q (fun u => f r (z.1, u)) z.2

/-- The mean speed of the gas with bounded velocities relative to the path. -/
theorem ub_mean_lower {ℓ C R κ : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hκ : κ ∈ Ioo (0 : ℝ) 1) {k : Phase → ℝ}
    (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) (x b : ℝ)
    (h₁ : ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (k z))
    (h₂ : (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ}, ENNReal.ofReal (k z)) ≤
      ENNReal.ofReal (C⁻¹ / 2)) :
    ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) ≤
      ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * if ‖z.2‖ ≤ R then k z else 0) := by
  have hκ0 := hκ.1
  have hCi : 0 < C⁻¹ := by positivity
  set bad : Set Vec3 := {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ} with hbad
  set good : Set Vec3 := {v : Vec3 | ‖v‖ ≤ R ∧ κ ≤ |v 0 - b|} with hgood
  have hgm : MeasurableSet good :=
    (measurableSet_le (by fun_prop : Measurable fun v : Vec3 => ‖v‖) measurable_const).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun v : Vec3 => |v 0 - b|))
  have hun : Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3) ⊆ Icc x (x + 2 * ℓ) ×ˢ good ∪ Icc x (x + 2 * ℓ) ×ˢ bad := by
    rintro ⟨y, v⟩ ⟨hy, -⟩
    by_cases h : v ∈ bad
    · exact Or.inr ⟨hy, h⟩
    · refine Or.inl ⟨hy, ?_⟩
      simp only [hbad, mem_ofPred_eq, not_or, not_lt] at h
      exact h
  have h3 : ENNReal.ofReal (C⁻¹ / 2) ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z) := by
    have h4 : ENNReal.ofReal (C⁻¹ / 2) + ENNReal.ofReal (C⁻¹ / 2) ≤
        (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z)) + ENNReal.ofReal (C⁻¹ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact (h₁.trans (lintegral_mono_set hun)).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl h₂))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h4
  have hsp : ∀ v ∈ good, κ * (1 + |b|) / (1 + 2 * R) ≤ |v 0 - b| := by
    rintro v ⟨hv1, hv2⟩
    have hv0 : |v 0| ≤ R := le_trans (by simpa using PiLp.norm_apply_le v 0) hv1
    rw [div_le_iff₀ (by linarith)]
    by_cases hb : |b| ≤ 2 * R
    · exact mul_le_mul hv2 (by linarith) (by positivity) (abs_nonneg _)
    · push Not at hb
      have h5 : |b| / 2 ≤ |v 0 - b| := by
        have h6 : |b| ≤ |v 0 - b| + |v 0| := by
          have h7 := abs_sub_abs_le_abs_sub b (v 0)
          rw [abs_sub_comm] at h7; linarith
        linarith
      have h8 : κ * (1 + |b|) ≤ 1 * (1 + |b|) := mul_le_mul_of_nonneg_right hκ.2.le (by positivity)
      have h9 : |b| / 2 * (1 + 2 * R) ≤ |v 0 - b| * (1 + 2 * R) := mul_le_mul_of_nonneg_right h5 (by linarith)
      nlinarith [abs_nonneg b]
  calc ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) =
        ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R)) * ENNReal.ofReal (C⁻¹ / 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R)) * ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z) := by
        gcongr
    _ = ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * k z) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (|z.2 0 - b| * if ‖z.2‖ ≤ R then k z else 0) := by
        refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_Icc.prod hgm)).mono fun z hz => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ite_eq_left hz.2.1]
        exact mul_le_mul_of_nonneg_right (hsp z.2 hz.2) (hk0 z)
    _ ≤ _ := lintegral_mono_set (prod_mono le_rfl (subset_univ _))

theorem ub_src_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (ubSrc f)) := meas_Q hf

/-- `∫ ⟨w⟩ f dw` at `(t, x)`. -/
noncomputable def ubAng (f : ℝ → Phase → ℝ) (r x : ℝ) : ℝ≥0∞ := ∫⁻ w : Vec3, ENNReal.ofReal (ang w * f r (x, w))

theorem ub_angMass_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => ubAng f q.1 q.2 := by
  have hang : Measurable ang := measurable_ang
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
    hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => ((q.1.1, (q.1.2, q.2)) : ℝ × Phase))
  have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => ENNReal.ofReal (ang q.2 * f q.1.1 (q.1.2, q.2)) := by fun_prop
  exact h2.lintegral_prod_right' (ν := (volume : Measure Vec3))

/-- The integral of the collision frequency is the one in the extended sense. -/
theorem ub_nu_integral {t₀ T N : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z) {z : Phase}
    {s t : ℝ}
    (hz : ∀ᵐ r ∂(volume.restrict (Icc s t)), ubAng f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal N)
    (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun q => nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2) volume s t ∧
    0 ≤ ∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 ∧
    ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) =
      ENNReal.ofReal (∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2) := by
  set ν : ℝ → ℝ := fun q => nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 with hν
  have hm0 : Measurable fun q : ℝ × Vec3 => ‖z.2 - q.2‖ * f q.1 (z.1 + (q.1 - t₀) * z.2 0, q.2) :=
    (by fun_prop : Measurable fun q : ℝ × Vec3 => ‖z.2 - q.2‖).mul (hf.comp (by fun_prop :
      Measurable fun q : ℝ × Vec3 => ((q.1, (z.1 + (q.1 - t₀) * z.2 0, q.2)) : ℝ × Phase)))
  have hνm : Measurable ν := hm0.stronglyMeasurable.integral_prod_right'.measurable
  have hsub : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs htT
  have hB : 0 ≤ 2 * ang z.2 := by have := ang_pos z.2; positivity
  have hae : ∀ᵐ r ∂(volume.restrict (Icc s t)), 0 ≤ ν r ∧ ν r ≤ 2 * ang z.2 * max N 0 ∧
      ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) = ENNReal.ofReal (ν r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hz] with r hr hrz
    have hr0 := hf0 r (hsub hr)
    have hms : Measurable fun w : Vec3 => ‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w) :=
      (by fun_prop : Measurable fun w : Vec3 => ‖z.2 - w‖).mul (hf.comp (by fun_prop :
        Measurable fun w : Vec3 => ((r, (z.1 + (r - t₀) * z.2 0, w)) : ℝ × Phase)))
    have h0 : ∀ w : Vec3, 0 ≤ ‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w) := fun w => mul_nonneg (norm_nonneg _) (hr0 _)
    have h1 : ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) ≤
        ENNReal.ofReal (2 * ang z.2 * max N 0) := by
      calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (2 * ang z.2) * ENNReal.ofReal (ang w * f r (z.1 + (r - t₀) * z.2 0, w)) := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_mul hB]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul z.2 w) (hr0 _)
        _ = ENNReal.ofReal (2 * ang z.2) * ubAng f r (z.1 + (r - t₀) * z.2 0) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * ang z.2) * ENNReal.ofReal (max N 0) := by
            gcongr
            exact hrz.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        _ = _ := (ENNReal.ofReal_mul hB).symm
    have h2 : ν r = (∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w))).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hms.aestronglyMeasurable
    refine ⟨h2 ▸ ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [h2]; exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB (le_max_right _ _)) h1
    · rw [h2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)]
  have hint : Integrable ν (volume.restrict (Icc s t)) := by
    have hc : Integrable (fun _ : ℝ => 2 * ang z.2 * max N 0) (volume.restrict (Icc s t)) :=
      integrableOn_const (measure_Icc_lt_top.ne)
    refine hc.mono' hνm.aestronglyMeasurable (hae.mono fun r hr => ?_)
    rw [Real.norm_of_nonneg hr.1]; exact hr.2.1
  have heq : ∫ q in s..t, ν q = ∫ q in Icc s t, ν q := by
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 hint, ?_⟩
  rw [heq]
  refine ⟨integral_nonneg_of_ae (hae.mono fun r hr => hr.1), ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun r hr => hr.1)]
  exact lintegral_congr_ae (hae.mono fun r hr => hr.2.2)

/-- The relative speed is at least a part of its first component. -/
theorem ub_speed_lower {R c₁ : ℝ} (hR : 1 ≤ R) (hc : 0 < c₁) (v : Vec3) :
    ∃ k : ℝ, 0 < k ∧ (∀ w : Vec3, ‖w‖ ≤ R → k * |w 0 - v 0| ≤ ‖v - w‖) ∧
      c₁ / (8 * (1 + 2 * R)) * ang v ≤ k * (c₁ / 2 * (1 + |v 0|)) := by
  have hang : ang v ≤ 1 + ‖v‖ := by
    have h1 := ang_sq v
    have h2 := ang_pos v
    have h3 := norm_nonneg v
    nlinarith
  have hcomp : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := by
    intro w
    rw [norm_sub_rev, ← PiLp.sub_apply]
    simpa using PiLp.norm_apply_le (w - v) 0
  have hR' : 0 < 1 + 2 * R := by linarith
  by_cases hv : ‖v‖ ≤ 2 * R
  · refine ⟨1, one_pos, fun w _ => by rw [one_mul]; exact hcomp w, ?_⟩
    have h1 : c₁ / (8 * (1 + 2 * R)) * ang v ≤ c₁ / (8 * (1 + 2 * R)) * (1 + 2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : c₁ / (8 * (1 + 2 * R)) * (1 + 2 * R) = c₁ / 8 := by field_simp
    have h3 := mul_nonneg hc.le (abs_nonneg (v 0))
    rw [h2] at h1
    linarith
  · push Not at hv
    have hv0 : 0 < ‖v‖ := by linarith
    have hd : 0 < |v 0| + R := by have := abs_nonneg (v 0); linarith
    refine ⟨‖v‖ / (2 * (|v 0| + R)), by positivity, fun w hw => ?_, ?_⟩
    · have h1 : |w 0 - v 0| ≤ |v 0| + R := by
        have h2 : |w 0| ≤ R := le_trans (by simpa using PiLp.norm_apply_le w 0) hw
        have h3 := abs_sub (w 0) (v 0)
        linarith
      have h4 : ‖v‖ / (2 * (|v 0| + R)) * |w 0 - v 0| ≤ ‖v‖ / (2 * (|v 0| + R)) * (|v 0| + R) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h5 : ‖v‖ / (2 * (|v 0| + R)) * (|v 0| + R) = ‖v‖ / 2 := by field_simp
      have h6 := norm_sub_norm_le v w
      linarith
    · have h1 : c₁ / (8 * (1 + 2 * R)) * ang v ≤ c₁ / (8 * (1 + 2 * R)) * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans ?_
      have h2 : c₁ / (8 * (1 + 2 * R)) * (2 * ‖v‖) = c₁ * ‖v‖ / 4 * (1 / (1 + 2 * R)) := by field_simp; norm_num
      have h3 : ‖v‖ / (2 * (|v 0| + R)) * (c₁ / 2 * (1 + |v 0|)) = c₁ * ‖v‖ / 4 * ((1 + |v 0|) / (|v 0| + R)) := by
        field_simp; norm_num
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hR' hd]
      have h4 := mul_nonneg (abs_nonneg (v 0)) (by linarith : 0 ≤ R)
      nlinarith

/-- The mean flux in the strip is at most the flux along the path, plus the mass in the strip at both ends, plus the integral of the source. -/
theorem ub_flux_lower {T L : ℝ} (hL : 0 < L) {F q : ℝ → Phase → ℝ} (hFm : Measurable (Function.uncurry F)) (hqm : Measurable (Function.uncurry q))
    (hF0 : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ F t z) (hmild : WallMild T F q) (b a s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hpath : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    ENNReal.ofReal (1 / L) * (∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * F r z)) ≤
      (∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * F r (a + b * r, w))) +
        ((∫⁻ z in Icc (a + b * s) (a + b * s + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F s z)) +
          (∫⁻ z in Icc (a + b * t) (a + b * t + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F t z)) +
          ∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z|) := by
  have h0 : ∀ r ∈ Icc s t, ∀ z, 0 ≤ rightPart a b s t F r z := fun r hr z => by
    have hI : ∀ {u : ℝ}, u ∈ Icc s t → u ∈ Icc 0 T := fun hu => ⟨hs.trans hu.1, hu.2.trans ht⟩
    unfold rightPart
    split_ifs with h1 h2
    · exact hF0 r (hI hr) z
    · exact hF0 _ (hI h2.2) _
    · exact le_rfl
  obtain ⟨-, h⟩ := FluxTools.flux_every_path hL (rightPart_meas a b s t hFm) (rightSource_meas a b hqm) h0
    (rightPart_mild hmild hs hst ht hpath) b (a + b * s) s t le_rfl hst le_rfl
  have hx : ∀ r, a + b * s + b * (r - s) = a + b * r := fun r => by ring
  simp only [hx] at h
  have hFe : ∀ r (z : Phase), z ∈ Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3) → rightPart a b s t F r z = F r z := fun r z hz =>
    ite_eq_left (by linarith [hz.1.1])
  have hqe : ∀ r (z : Phase), z ∈ Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3) → rightSource a b q r z = q r z := fun r z hz =>
    ite_eq_left (by linarith [hz.1.1])
  have hsm : ∀ r, MeasurableSet (Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3)) := fun r => measurableSet_Icc.prod MeasurableSet.univ
  have e1 : ∀ r (w : Vec3), rightPart a b s t F r (a + b * r, w) = F r (a + b * r, w) := fun r w => ite_eq_left (by linarith)
  have e2 : ∀ r, (∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * rightPart a b s t F r z)) =
      ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * F r z) := fun r =>
    setLIntegral_congr_fun (hsm r) fun z hz => by simp only [hFe r z hz]
  have e3 : ∀ r, (∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (rightPart a b s t F r z)) =
      ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r z) := fun r =>
    setLIntegral_congr_fun (hsm r) fun z hz => by simp only [hFe r z hz]
  have e4 : ∀ r, (∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |rightSource a b q r z|) =
      ∫⁻ z in Icc (a + b * r) (a + b * r + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z| := fun r =>
    setLIntegral_congr_fun (hsm r) fun z hz => by simp only [hqe r z hz]
  simpa only [e1, e2, e3, e4] using h

/-- The bounds for the gas in intervals, with one length for all of them. -/
theorem ub_gas {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (h : ℝ) :
    ∃ B ≥ (1 : ℝ), ∃ ℓ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ R ≥ (1 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      mirrorEnt g (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        (∀ a, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * fill ρ θ g z)) ≤ ENNReal.ofReal C) ∧
        (∀ lam ≥ C, (∫⁻ z : Phase, ENNReal.ofReal ((lam + ‖z.2‖ ^ 2) * max (fill ρ θ g z - tailGauss B lam z.2) 0)) ≤ ENNReal.ofReal C) ∧
        (∀ a, ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (fill ρ θ g z)) ∧
        (∀ a b, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ}, ENNReal.ofReal (fill ρ θ g z)) ≤
          ENNReal.ofReal (C⁻¹ / 2)) := by
  have hB : (1 : ℝ) ≤ max 1 (max ρ θ) := le_max_left _ _
  obtain ⟨ℓ, hℓ, C, hC, hc⟩ := gas_in_interval (lt_min hρ hθ) hB (le_max_left 1 h)
  have hCi : 0 < C⁻¹ / 2 := by have : 0 < C := by linarith
                               positivity
  obtain ⟨R, hR, κ, hκ, hsmall⟩ := small_masses (lt_min hρ hθ) hB (le_max_left 1 h) hℓ (C⁻¹ / 2) hCi
  refine ⟨max 1 (max ρ θ), hB, ℓ, hℓ, C, hC, R, hR, κ, hκ, fun g hg hg0 hent => ?_⟩
  obtain ⟨S, hSd⟩ : ∃ S : State, S = ⟨ρ, 0, θ⟩ := ⟨_, rfl⟩
  have hS : S.InBox (min ρ θ) (max 1 (max ρ θ)) := by
    rw [hSd]
    refine ⟨min_le_left _ _, (le_max_left ρ θ).trans (le_max_right _ _), ?_, min_le_right _ _, (le_max_right ρ θ).trans (le_max_right _ _)⟩
    simp only [abs_zero]
    linarith
  have hMe : (fun z : Phase => S.gas z.2) = eqGas ρ 0 θ := by
    funext z; simp [hSd, State.gas, eqGas]
  have hent' : relEnt (fill ρ θ g) (fun z : Phase => S.gas z.2) ≤ ENNReal.ofReal (max 1 h) := by
    refine le_trans (le_of_eq ?_) (hent.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    rw [hMe]
    unfold relEnt mirrorEnt
    have ha : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst
    rw [← lintegral_indicator ha]
    refine lintegral_congr fun z => ?_
    by_cases hz : 0 < z.1
    · rw [indicator_of_mem (show z ∈ aboveMirror from hz), fill_pos hz]
    · rw [indicator_of_notMem (show z ∉ aboveMirror from hz)]
      have hne : eqGas ρ 0 θ z ≠ 0 := (maxwellian_pos hρ hθ 0 z.2).ne'
      simp [fill, hz, relDensity, hne]
  obtain ⟨h1, h2, h3⟩ := hc (fill ρ θ g) (fun _ => S) (fill_meas hg) (fill_nonneg hρ hθ hg0) (hMe.symm ▸ eqGas_meas ρ θ) (fun _ => hS) hent'
  obtain ⟨h4, -⟩ := hsmall (fill ρ θ g) (fun _ => S) (fill_meas hg) (fill_nonneg hρ hθ hg0) (hMe.symm ▸ eqGas_meas ρ θ) (fun _ => hS) hent'
  exact ⟨h1, h3, h2, h4⟩

/-- Along almost every path the density is bounded at almost all times above the wall. -/
theorem ub_path_density {p α ρ θ S : ℝ} (hp : 6 < p) (hS : 0 ≤ S) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) :
    ∃ N : ℝ, ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc 0 S), 0 < z.1 + r * z.2 0 → ubAng f r (z.1 + r * z.2 0) ≤ ENNReal.ofReal N := by
  obtain ⟨W, hW⟩ := hf.bounded S ⟨hS, le_rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ≥0∞, I = ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1))) := ⟨_, rfl⟩
  have hIf : I ≠ ⊤ := by rw [hI]; exact (lintegral_ang_rpow_neg_lt_top (by linarith)).ne
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  refine ⟨max W 0 * I.toReal, ?_⟩
  have hN : ENNReal.ofReal (max W 0 * I.toReal) = ENNReal.ofReal (max W 0) * I := by
    rw [ENNReal.ofReal_mul hW0, ENNReal.ofReal_toReal hIf]
  rw [hN]
  have h := PacketAux.ae_time_paths (a := 0) (b := S) (t₀ := 0) (P := fun r z => 0 < z.1 → ubAng f r z.1 ≤ ENNReal.ofReal (max W 0) * I)
    (by
      have hx : Measurable fun k : ℝ × Phase => k.2.1 + (k.1 - 0) * k.2.2 0 := by fun_prop
      have hset : {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → ubAng f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0) ≤ ENNReal.ofReal (max W 0) * I} =
          {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0}ᶜ ∪ {k : ℝ × Phase | ubAng f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0) ≤ ENNReal.ofReal (max W 0) * I} := by
        ext k; exact imp_iff_not_or
      change MeasurableSet {k : ℝ × Phase | 0 < k.2.1 + (k.1 - 0) * k.2.2 0 → ubAng f k.1 (k.2.1 + (k.1 - 0) * k.2.2 0) ≤ ENNReal.ofReal (max W 0) * I}
      rw [hset]
      exact (measurableSet_lt measurable_const hx).compl.union
        (measurableSet_le ((ub_angMass_measurable hf.meas).comp (measurable_fst.prodMk hx)) measurable_const))
    (fun r hr => by
      refine Measure.quasiMeasurePreserving_fst.ae (p := fun x : ℝ => 0 < x → ubAng f r x ≤ ENNReal.ofReal (max W 0) * I) ?_
      filter_upwards [wall_slices hW0 ((hW r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))] with x hx hx0
      rw [hI]
      exact ang_decay (fun v => hf.nonneg r hr _) hW0 (hx hx0))
  filter_upwards [h] with z hz
  filter_upwards [hz] with r hr h0
  simp only [PacketAux.transport, sub_zero] at hr
  exact hr h0

/-- The equation for the gas with bounded velocities. -/
theorem ub_cut_mild {p α ρ θ S R : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) :
    WallMild S (ubCut R f) (ubCut R (ubSrc f)) := by
  filter_upwards [hf.mild] with z hz s hs t ht hst hpos hs0 ht0
  by_cases h : ‖z.2‖ ≤ R
  · simp only [ubCut, h, ite_true]
    exact hz s hs t ht hst hpos hs0 ht0
  · simp only [ubCut, h, ite_false, intervalIntegral.integral_zero, add_zero]
    exact ⟨intervalIntegrable_const, trivial⟩

theorem ub_cut_abs_phase (R : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    ENNReal.ofReal |ubCut R (ubSrc f) r z| ≤ ENNReal.ofReal |Q (fun w => f r (z.1, w)) z.2| := by
  refine ENNReal.ofReal_le_ofReal ?_
  unfold ubCut
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- The source in a strip above the wall. -/
theorem ub_src_strip {p α ρ θ T ℓ R : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) {s t a b : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hpath : ∀ r ∈ Icc s t, 0 ≤ a + b * r) :
    (∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * r) (a + b * r + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal |ubCut R (ubSrc f) r z|) ≤
      stripImbalance ℓ 0 f s t a b := by
  unfold stripImbalance
  simp only [sub_zero]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  have hrT : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T ⟨hrT.1.trans hrT.2, le_rfl⟩
  have hW := (hW₀ r hrT).trans (ENNReal.ofReal_le_ofReal (le_max_left W₀ 0))
  have hQm : Measurable (fun z : Phase => ENNReal.ofReal |Q (fun w => f r (z.1, w)) z.2|) :=
    (continuous_abs.measurable.comp ((PacketAux.measurable_Q_phase hf.meas).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  refine (lintegral_mono fun z => ub_cut_abs_phase R f r z).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, MeasureTheory.lintegral_prod _ hQm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (wall_slices (le_max_right W₀ 0) hW), ae_restrict_of_ae ae_space_ne, ae_restrict_mem measurableSet_Icc] with x hx hx0 hxI
  have hx1 : 0 < x := lt_of_le_of_ne ((hpath r hr).trans hxI.1) (Ne.symm hx0)
  exact PacketAux.lintegral_abs_Q_slice_le hp (le_max_right W₀ 0) (hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun u => hf.nonneg r hrT _) (hx hx1)

set_option maxHeartbeats 1600000 in
/-- **The loss along the paths above the wall.** -/
theorem ub_loss {ℓ C R κ : ℝ} (hℓ : 1 ≤ ℓ) (hC : 1 ≤ C) (hR : 1 ≤ R) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ), ∀ (p α ρ θ S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 6 < p → 0 < ρ → 0 < θ → 0 ≤ S →
      IsWallSolution p α ρ θ (Icc 0 S) f f₀ →
      (∀ r ∈ Icc 0 S, ∀ a, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * fill ρ θ (f r) z)) ≤ ENNReal.ofReal C) →
      (∀ r ∈ Icc 0 S, ∀ a, ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (fill ρ θ (f r) z)) →
      (∀ r ∈ Icc 0 S, ∀ a b, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ}, ENNReal.ofReal (fill ρ θ (f r) z)) ≤
          ENNReal.ofReal (C⁻¹ / 2)) →
        ∀ᵐ z : Phase ∂volume, ∀ s t, 0 ≤ s → s ≤ t → t ≤ S → (∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) →
          IntervalIntegrable (fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) volume s t ∧
          0 ≤ (∫ q in s..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) ∧
          (s + T₁ ≤ t → stripImbalance ℓ 0 f s t z.1 (z.2 0) ≤ 1 →
            c * (t - s) ≤ ∫ q in s..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) := by
  have hκ0 := hκ.1
  have hC0 : 0 < C := by linarith
  have hCi : 0 < C⁻¹ := by positivity
  have hR' : 0 < 1 + 2 * R := by linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = κ / (4 * ℓ * C * (1 + 2 * R)) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  refine ⟨c₁ / (8 * (1 + 2 * R)), by positivity, max 1 (2 * (2 * C + 1) / c₁), le_max_left _ _, ?_⟩
  intro p α ρ θ S f f₀ hp hρ hθ hS hf he hlow hbad
  obtain ⟨N, hN⟩ := ub_path_density hp hS hf
  filter_upwards [hN, ae_phase_first_ne] with z hz hz0 s t hs hst ht hpath
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc 0 S := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hpos : ∀ᵐ r ∂volume.restrict (Icc s t), 0 < z.1 + r * z.2 0 := by
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ -z.1 / z.2 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with r hr hrI
    refine lt_of_le_of_ne (by rw [mul_comm]; exact hpath r hrI) fun h => hr ?_
    rw [eq_div_iff hz0]; linarith
  have hzr : ∀ᵐ r ∂volume.restrict (Icc s t), ubAng f r (z.1 + (r - 0) * z.2 0) ≤ ENNReal.ofReal N := by
    have h1 : ∀ᵐ r ∂volume.restrict (Icc s t), 0 < z.1 + r * z.2 0 → ubAng f r (z.1 + r * z.2 0) ≤ ENNReal.ofReal N := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hz
    filter_upwards [h1, hpos] with r h2 h3
    rw [sub_zero]; exact h2 h3
  have hnu := ub_nu_integral (t₀ := 0) (T := S) hf.meas hf.nonneg hzr hs hst ht
  simp only [sub_zero] at hnu
  obtain ⟨hnui, hnu0, hnue⟩ := hnu
  refine ⟨hnui, hnu0, fun hT himb => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = z.2 0 := ⟨_, rfl⟩
  have hδ : 0 ≤ t - s := by linarith
  have hT2 : 2 * C + 1 ≤ c₁ / 2 * (t - s) := by
    have h1 : 2 * (2 * C + 1) / c₁ ≤ t - s := (le_max_right 1 _).trans (by linarith)
    rw [div_le_iff₀ hc₁0] at h1; linarith
  have hflux := ub_flux_lower (T := S) (L := 2 * ℓ) (by linarith) (ub_cut_measurable R hf.meas) (ub_cut_measurable R (ub_src_measurable hf.meas))
    (fun r hr y => by
      unfold ubCut; split_ifs
      · exact hf.nonneg r hr y
      · exact le_rfl) (ub_cut_mild hf) (z.2 0) z.1 s t hs hst ht hpath
  obtain ⟨flux, hfl⟩ : ∃ flux, flux = ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * ubCut R f r (z.1 + z.2 0 * r, w)) := ⟨_, rfl⟩
  rw [← hfl] at hflux
  have hfill : ∀ r ∈ Icc s t, ∀ᵐ y : Phase ∂volume.restrict (Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3)),
      fill ρ θ (f r) y = f r y := fun r hr => by
    have hne : ∀ᵐ y : Phase ∂volume, y.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae ae_space_ne
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with y hy hyI
    exact fill_pos (lt_of_le_of_ne ((hpath r hr).trans hyI.1.1) (Ne.symm hy))
  have hmean : ENNReal.ofReal (c₁ * (1 + |z.2 0|) * (t - s)) ≤ ENNReal.ofReal (1 / (2 * ℓ)) *
      ∫⁻ r in Icc s t, ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (|y.2 0 - z.2 0| * ubCut R f r y) := by
    have h1 : ∫⁻ _ in Icc s t, ENNReal.ofReal (κ * (1 + |z.2 0|) / (1 + 2 * R) * (C⁻¹ / 2)) ≤
        ∫⁻ r in Icc s t, ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (|y.2 0 - z.2 0| * ubCut R f r y) := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
      have hr' := hmem r hr
      refine (ub_mean_lower hC hR hκ (fill_meas (show Measurable (f r) from hf.meas.comp measurable_prodMk_left)) (fill_nonneg hρ hθ (hf.nonneg r hr')) (z.1 + z.2 0 * r)
        (z.2 0) (hlow r hr' _) (hbad r hr' _ _)).trans (le_of_eq ?_)
      refine lintegral_congr_ae ?_
      filter_upwards [hfill r hr] with y hy
      rw [hy]; rfl
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hc₁]; field_simp; norm_num
  have hmass : ∀ r ∈ Icc s t, ∫⁻ y in Icc (z.1 + z.2 0 * r) (z.1 + z.2 0 * r + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ubCut R f r y) ≤ ENNReal.ofReal C := by
    intro r hr
    refine le_trans (lintegral_mono_ae ?_) (he r (hmem r hr) (z.1 + z.2 0 * r))
    filter_upwards [hfill r hr] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hy]
    have h2 := hf.nonneg r (hmem r hr) y
    have h3 : 1 ≤ ang y.2 ^ 2 := one_le_pow₀ (one_le_ang y.2)
    unfold ubCut
    split_ifs
    · nlinarith
    · positivity
  have hsrc := (ub_src_strip (ℓ := ℓ) (R := R) hp hf hs ht hpath).trans himb
  have hlowf : ENNReal.ofReal (c₁ / 2 * (1 + |z.2 0|) * (t - s)) ≤ flux := by
    have h1 : ENNReal.ofReal (c₁ / 2 * (1 + |z.2 0|) * (t - s)) + ENNReal.ofReal (c₁ / 2 * (1 + |z.2 0|) * (t - s)) ≤
        flux + ENNReal.ofReal (c₁ / 2 * (1 + |z.2 0|) * (t - s)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h2 : c₁ / 2 * (1 + |z.2 0|) * (t - s) + c₁ / 2 * (1 + |z.2 0|) * (t - s) = c₁ * (1 + |z.2 0|) * (t - s) := by ring
      rw [h2]
      refine hmean.trans (hflux.trans (add_le_add le_rfl ?_))
      refine (add_le_add (add_le_add (hmass s ⟨le_rfl, hst⟩) (hmass t ⟨hst, le_rfl⟩)) hsrc).trans ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ c₁ / 2 * |z.2 0| * (t - s) := by positivity
      nlinarith
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
  obtain ⟨k, hk0, hk1, hk2⟩ := ub_speed_lower hR hc₁0 z.2
  have hfin : ENNReal.ofReal k * flux ≤ ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + r * z.2 0, w)) := by
    rw [hfl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul hk0.le, mul_comm (z.2 0) r]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hf.nonneg r (hmem r hr) (z.1 + r * z.2 0, w)
    unfold ubCut
    split_ifs with h2
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk1 w h2) h1
    · rw [mul_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) h1
  rw [hnue] at hfin
  refine (ENNReal.ofReal_le_ofReal_iff hnu0).mp (le_trans ?_ hfin)
  calc ENNReal.ofReal (c₁ / (8 * (1 + 2 * R)) * (t - s)) ≤
        ENNReal.ofReal (k * (c₁ / 2 * (1 + |z.2 0|) * (t - s))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hk2) hδ
        exact le_mul_of_one_le_right (by positivity) (one_le_ang z.2)
    _ = ENNReal.ofReal k * ENNReal.ofReal (c₁ / 2 * (1 + |z.2 0|) * (t - s)) := ENNReal.ofReal_mul hk0.le
    _ ≤ _ := by gcongr

end DiffusionWaves
