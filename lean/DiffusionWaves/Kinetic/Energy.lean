-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Defs

public import DiffusionWaves.Line.Bound

import DiffusionWaves.Kinetic.EnergyAuxS

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Lemma 5.3:** the energy of the smooth part. -/
theorem energy_bounds (H : CitedInputs) {p P h γ C₀ : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hC₀ : 1 ≤ C₀) :
    ∃ cm ∈ Ioo (0 : ℝ) γ, ∀ c₂ ∈ Ioc (0 : ℝ) cm, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ εs ∈ Ioc (0 : ℝ) ε₀,
      ∀ (a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ), 0 ≤ a → a < b →
      IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
      (∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal εs) → Split p γ C₀ εs a b f d₁ g s →
        (∀ t ∈ Ico a b, IntervalIntegrable (Del g) volume a t ∧ ∫ r in a..t, Del g r ≤ C) ∧
        (∀ t ∈ Ico a b, E1 g s t + E2 g t ≤ C * mBar c₂ a g t) ∧
        ∀ t₀ ∈ Ico a b, ∀ t₁ ∈ Ico t₀ b, ∀ n : ℝ, (∀ t ∈ Icc t₀ t₁, ∀ x, vsq 1 (g t x) ≤ n ^ 2) →
          (∀ t ∈ Icc t₀ t₁, E1 g s t + ∫ r in t₀..t₁, (psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
              psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) ≤
            C * (E1 g s t₀ + n ^ 2 * (∫ r in t₀..t₁, Del g r) + Real.exp (-(γ * (t₀ - a))))) ∧
          ∀ t ∈ Icc t₀ t₁, E2 g t + ∫ r in t₀..t₁, (psq 1 (dX^[3] (g r)) +
              psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v)) ≤
            C * (E2 g t₀ + n ^ 2 * (∫ r in t₀..t₁, psq 1 (dX^[2] (g r))) + Real.exp (-(γ * (t₀ - a)))) := by
  obtain ⟨κ, ε₁, c, C, A₀, G⟩ := FB.EN.exists_gd H hC₀
  obtain ⟨Ce, hCe, hent⟩ := FB.EN.ent_x hp
  obtain ⟨cψ, Cψ, P⟩ := FB.EN.exists_pc
  obtain ⟨cv, hcv, hvs⟩ := FB.EN.vsq1
  obtain ⟨I, hI, hdc⟩ := FB.dc_nn
  have hγ0 : 0 < γ := hγ.1
  have hC := G.hC
  have hc := G.hc
  have hA := G.hA
  have hA1 := G.hA1
  have hcψ := P.hc
  have hCψ := P.hC
  have hC00 : 0 < C₀ := by linarith
  have hC0 : 0 < C := by linarith
  -- the constants
  set K₁ := Cψ * ((C₀ / 4 + C * (Ce * (h + C₀) + C₀)) / c) with hK₁
  set K₂ := (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * C₀ * (1 + 1 / cψ) with hK₂
  set K₃ := (2 * (2 * C * C₀) + (C * C₀ + C * (2 * C * C₀) + C * (1 / γ + C₀) ^ 2)) * (1 + 1 / c) with hK₃
  set K₄ := K₃ * (1 + Cψ) * (1 + 1 / cv * (1 / cψ)) with hK₄
  have k1 : 0 ≤ K₁ := by positivity
  have k2 : 0 ≤ K₂ := by positivity
  have k3 : 0 ≤ K₃ := by positivity
  have k4 : 0 ≤ K₄ := by positivity
  refine ⟨min (γ / 2) (min (c / 4) (1 / 2)), ⟨by positivity, (min_le_left _ _).trans_lt (by linarith)⟩, fun c₂ hc₂ => ?_⟩
  have h1 : c₂ ≤ γ := (hc₂.2.trans (min_le_left _ _)).trans (by linarith)
  have h2 : c₂ ≤ c / 4 := hc₂.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : c₂ ≤ 1 / 2 := hc₂.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨1 + K₁ + K₂ + K₄, by linarith, min (1 / 2) (A₀ / (C₀ * (I + 1))), ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro εs hεs a b f f₀ d₁ g s ha hab hf _ hh₀ hne hS
  -- the smooth part is small
  have hη : C₀ * εs ≤ A₀ / (I + 1) := by
    calc _ ≤ C₀ * (A₀ / (C₀ * (I + 1))) := by gcongr; exact hεs.2.trans (min_le_right _ _)
      _ = _ := by field_simp
  have hη0 : 0 ≤ C₀ * εs := mul_nonneg hC00.le hεs.1.le
  have hη1 : C₀ * εs ≤ 1 := hη.trans ((div_le_self hA.le (by linarith)).trans hA1)
  have hη2 : I * (C₀ * εs) ^ 2 ≤ A₀ ^ 2 := by
    calc _ ≤ I * (A₀ / (I + 1)) ^ 2 := by gcongr
      _ = I / (I + 1) ^ 2 * A₀ ^ 2 := by field_simp
      _ ≤ 1 * A₀ ^ 2 := by
        gcongr
        rw [div_le_one (by positivity)]
        nlinarith
      _ = _ := one_mul _
  have small : ∀ T ∈ Ico a b, ∀ r ∈ Icc a T, ∀ x, FB.Dc (C₀ * εs) (FB.EN.zg a T g r 0 x) := fun T hT r hr x =>
    FB.Dg_zero_dc hS hT (t₁ := a) hη0 (fun t ht x v => hS.g_sup t ⟨ht.1, ht.2.trans_lt hT.2⟩ x v) hr.1 x
  have hz : ∀ T ∈ Ico a b, ∀ r ∈ Icc a T, ∀ x, FB.nn 1 (FB.EN.zg a T g r 0 x) ≤ ENNReal.ofReal (A₀ ^ 2) := fun T hT r hr x =>
    (hdc 1 (by norm_num) _ _ (small T hT r hr x)).trans (ENNReal.ofReal_le_ofReal hη2)
  refine ⟨fun T hT => ⟨FB.EN.Del_ii hS hT, ?_⟩, fun T hT => ?_, fun t₀ ht₀ T hT' n hn => ?_⟩
  · -- the first part
    have key := FB.EN.part1 hS hT hγ0 G (hz T hT) hCe hh hent hf.meas (fun r hr z => hf.nonneg r (ha.trans hr.1) z)
      (fun r hr => (hne r ⟨hr.1, hr.2.trans_lt hT.2⟩).trans (ENNReal.ofReal_le_ofReal (hεs.2.trans ((min_le_left _ _).trans (by norm_num)))))
      (fun r hr x => (small T hT r hr x).mono hη1) (FB.EN.prod_le hp ha hf hh₀ hT.1)
    have h4 : ∫ r in a..T, Del g r ≤ Cψ * ∫ r in a..T, FB.EN.nD (FB.EN.zg a T g r 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine FB.EN.int_mono_ae hT.1 (FB.EN.Del_ii hS hT) ((FB.EN.z_ii hS hT 1).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (FB.EN.Del_bd hS hT P (Ioc_subset_Icc_self hr)).2
    have h5 : ∫ r in a..T, FB.EN.nD (FB.EN.zg a T g r 1) ≤ (C₀ / 4 + C * (Ce * (h + C₀) + C₀)) / c := by
      rw [le_div_iff₀ hc]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hCψ.le
    linarith
  · -- the second part
    have TT : T ∈ Icc a T := right_mem_Icc.mpr hT.1
    have key := FB.EN.part2 hS hT hγ0 G (hz T hT) hc₂.1 h1 h2 h3
    have low := FB.EN.mBar_low hS hT P c₂
    rw [FB.EN.E1_eq hS hT TT, FB.EN.E2_eq hS hT TT]
    have m0 : 0 ≤ mBar c₂ a g T := by
      unfold mBar
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun r => Real.exp (-(c₂ * (T - r))) * Del g r) hT.1 fun r _ =>
        mul_nonneg (Real.exp_pos _).le (FB.EN.psq1_nonneg _)
      have := Real.exp_pos (-(c₂ * (T - a)))
      linarith
    have q0 : 0 ≤ (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * C₀ := by positivity
    have h4 := key.trans (mul_le_mul_of_nonneg_left low q0)
    have h5 : (3 * C + 3 * C * (4 * C / c + 1) + 4 * C + 1) * C₀ * ((1 + 1 / cψ) * mBar c₂ a g T) = K₂ * mBar c₂ a g T := by rw [hK₂]; ring
    rw [h5] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right (by linarith) m0)
  · -- the third part
    have hT : T ∈ Ico a b := ⟨ht₀.1.trans hT'.1, hT'.2⟩
    have h₀ : t₀ ∈ Icc a T := ⟨ht₀.1, hT'.1⟩
    have hzm : ∀ r ∈ Icc t₀ T, ∀ x, FB.nn 1 (FB.EN.zg a T g r 0 x) ≤ ENNReal.ofReal (1 / cv * n ^ 2) := by
      intro r hr x
      have rI : r ∈ Icc a T := ⟨ht₀.1.trans hr.1, hr.2⟩
      have hfin := (hz T hT r rI x).trans_lt ENNReal.ofReal_lt_top
      have h4 := hvs _ (small T hT r rI x).meas hfin
      have h5 : FB.EN.zg a T g r 0 x = g r x := FB.Dg_mem rI 0 x
      have h6 := hn r hr x
      rw [h5] at h4 hfin ⊢
      refine (ENNReal.le_ofReal_iff_toReal_le hfin.ne (by positivity)).mpr ?_
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hcv]
      linarith
    have hm : 0 ≤ 1 / cv * n ^ 2 := by positivity
    obtain ⟨p1, p2⟩ := FB.EN.part3 hS hT hγ0 G (hz T hT) h₀ hm hzm
    have e0 := Real.exp_pos (-(γ * (t₀ - a)))
    -- the passage to the norms of the statement
    have pass : ∀ {X I' I'' X₀ J J' : ℝ}, 0 ≤ X → 0 ≤ X₀ → 0 ≤ J' → 0 ≤ I' → I'' ≤ Cψ * I' → J ≤ 1 / cψ * J' →
        X + I' ≤ K₃ * (X₀ + 1 / cv * n ^ 2 * J + Real.exp (-(γ * (t₀ - a)))) →
        X + I'' ≤ (1 + K₁ + K₂ + K₄) * (X₀ + n ^ 2 * J' + Real.exp (-(γ * (t₀ - a)))) := by
      intro X I' I'' X₀ J J' hX hX0 hJ hI' hI hJJ hle
      set e := Real.exp (-(γ * (t₀ - a)))
      set Y := X₀ + n ^ 2 * J' + e with hY
      have nJ : 0 ≤ n ^ 2 * J' := by positivity
      have Y0 : 0 ≤ Y := by positivity
      have a1 : X₀ + 1 / cv * n ^ 2 * J + e ≤ (1 + 1 / cv * (1 / cψ)) * Y := by
        have b1 : 1 / cv * n ^ 2 * J ≤ 1 / cv * n ^ 2 * (1 / cψ * J') := by gcongr
        have b2 : 1 / cv * n ^ 2 * (1 / cψ * J') = 1 / cv * (1 / cψ) * (n ^ 2 * J') := by ring
        have b3 : 1 / cv * (1 / cψ) * (n ^ 2 * J') ≤ 1 / cv * (1 / cψ) * Y := by
          gcongr
          rw [hY]; linarith
        have b4 : (1 + 1 / cv * (1 / cψ)) * Y = Y + 1 / cv * (1 / cψ) * Y := by ring
        rw [b4]
        linarith
      have a2 : X + I'' ≤ (1 + Cψ) * (X + I') := by nlinarith
      calc X + I'' ≤ (1 + Cψ) * (X + I') := a2
        _ ≤ (1 + Cψ) * (K₃ * ((1 + 1 / cv * (1 / cψ)) * Y)) := by
          gcongr
          exact hle.trans (by gcongr)
        _ = K₄ * Y := by rw [hK₄]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) Y0
    have nn : ∀ u, 0 ≤ FB.EN.nX u := FB.EN.nX_nonneg
    have nd : ∀ u, 0 ≤ FB.EN.nD u := FB.EN.nD_nonneg
    have nr : ∀ u, 0 ≤ FB.EN.nR u := FB.EN.nR_nonneg
    have tI : ∀ t ∈ Icc t₀ T, t ∈ Icc a T := fun t ht => ⟨ht₀.1.trans ht.1, ht.2⟩
    constructor
    · intro t ht
      rw [FB.EN.E1_eq hS hT (tI t ht), FB.EN.E1_eq hS hT h₀]
      exact pass (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (add_nonneg (add_nonneg (nn _) (nn _)) (nn _))
        (intervalIntegral.integral_nonneg hT'.1 fun r _ => FB.EN.psq1_nonneg _)
        (intervalIntegral.integral_nonneg hT'.1 fun r _ => add_nonneg (add_nonneg (nd _) (nr _)) (nr _))
        (FB.EN.dis1 hS hT P hγ0 hC₀ h₀) (FB.EN.J1_le hS hT P h₀) (p1 t ht)
    · intro t ht
      rw [FB.EN.E2_eq hS hT (tI t ht), FB.EN.E2_eq hS hT h₀]
      exact pass (add_nonneg (nn _) (nn _)) (add_nonneg (nn _) (nn _))
        (intervalIntegral.integral_nonneg hT'.1 fun r _ => FB.EN.psq1_nonneg _)
        (intervalIntegral.integral_nonneg hT'.1 fun r _ => add_nonneg (nd _) (nr _))
        (FB.EN.dis2 hS hT P h₀) (FB.EN.J2_le hS hT P h₀) (p2 t ht)

end DiffusionWaves
