-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseMeanAuxRigid

public import DiffusionWaves.Wall.CloseMeanAuxSeq

import Mathlib.Tactic

@[expose] public section

/-!
# Sequences above the wall with small dissipation: the limit
-/

namespace DiffusionWaves.CloseMean

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.GoodTimesAux

open scoped ENNReal Topology

/-- The convergence at the end of the time interval, for the particles that did not leave the wall shortly before. -/
lemma final_half {p W : ℝ} {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {M : Vec3 → ℝ} (hM : Measurable M)
    (hstrong : ∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 Λ ×ˢ (univ : Set Vec3)),
      ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|) atTop (𝓝 0)) (R Λ : ℝ) (hR0 : 0 ≤ R) (hΛ : 0 ≤ Λ) :
    Tendsto (fun k => ∫⁻ z in Ioc R Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R},
      ENNReal.ofReal (ang z.2 ^ 2 * |g (φ k) 1 z - M z.2|)) atTop (𝓝 0) := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hvol : (volume : Measure ℝ) (Ioo (1 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Ioo]; norm_num
  have h2half : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  let Qk : ℕ → ℝ≥0∞ := fun k => ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3),
    ENNReal.ofReal |Qat (g (φ k)) s z|
  let Sk : ℕ → ℝ≥0∞ := fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 (Λ + R) ×ˢ (univ : Set Vec3)),
    ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|
  have hlim : Tendsto (fun k => ENNReal.ofReal (1 + R ^ 2) * (Qk k + 2 * Sk k)) atTop (𝓝 0) := by
    have h1 : Tendsto Qk atTop (𝓝 0) := (hg.coll (Λ + R)).comp hφ.tendsto_atTop
    have h2 : Tendsto Sk atTop (𝓝 0) := hstrong (Λ + R) (by linarith)
    have h3 := ENNReal.Tendsto.const_mul (a := 2) h2 (Or.inr (by norm_num))
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + R ^ 2)) (h1.add h3) (Or.inr ENNReal.ofReal_ne_top)
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun k => ?_
  have hgm := hg.meas (φ k)
  let B : Set Phase := Ioc R Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R}
  let E : Set Phase := Ioc 0 (Λ + R) ×ˢ (univ : Set Vec3)
  have hB : MeasurableSet B := measurableSet_Ioc.prod (measurableSet_le measurable_norm measurable_const)
  have hE : MeasurableSet E := measurableSet_Ioc.prod MeasurableSet.univ
  have hdm : ∀ t : ℝ, Measurable (fun z : Phase => ENNReal.ofReal |g (φ k) t z - M z.2|) := fun t =>
    (core_meas_abs ((meas_f_time hgm t).sub (hM.comp measurable_snd))).ennreal_ofReal
  let Y : ℝ≥0∞ := ∫⁻ z in B, ENNReal.ofReal |g (φ k) 1 z - M z.2|
  -- the paths that end in `B` stay above the wall
  have hback : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ z ∈ B, sh (t - 1) z ∈ E := by
    intro t ht z hz
    refine ⟨?_, mem_univ _⟩
    have hv0 : |z.2 0| ≤ R := by
      have := PiLp.norm_apply_le z.2 (0 : Fin 3)
      rw [Real.norm_eq_abs] at this
      exact this.trans hz.2
    have h3 : |(t - 1) * z.2 0| ≤ R := by
      rw [abs_mul]
      have h4 : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc |t - 1| * |z.2 0| ≤ 1 * R := mul_le_mul h4 hv0 (abs_nonneg _) zero_le_one
        _ = R := one_mul R
    have h5 := abs_le.mp h3
    have h6 := hz.1
    rw [sh_fst]
    exact ⟨by linarith [h6.1, h5.1], by linarith [h6.2, h5.2]⟩
  have hYt : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), Y ≤ Qk k + ∫⁻ z in E, ENNReal.ofReal |g (φ k) t z - M z.2| := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm1 : Measurable (fun z : Phase => ENNReal.ofReal |g (φ k) 1 z - g (φ k) t (sh (t - 1) z)|) :=
      (core_meas_abs ((meas_f_time hgm 1).sub ((meas_f_time hgm t).comp (measurable_sh _)))).ennreal_ofReal
    calc Y ≤ ∫⁻ z in B, (ENNReal.ofReal |g (φ k) 1 z - g (φ k) t (sh (t - 1) z)| +
          ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2|) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ = (∫⁻ z in B, ENNReal.ofReal |g (φ k) 1 z - g (φ k) t (sh (t - 1) z)|) +
          ∫⁻ z in B, ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2| := lintegral_add_left hm1 _
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · refine transport_half hgm hm1 h1I hB
              (prod_mono (fun x hx => ⟨by linarith [hx.1, hx.2], hx.2⟩) le_rfl) ?_
            filter_upwards [hg.path (φ k)] with z hz hzB
            have h1 : sh (t - 1) (sh 1 z) = sh t z := by rw [sh_add]; congr 1; ring
            have h2 := (hback t ht _ hzB).1.1
            rw [h1] at h2 ⊢
            exact hz 1 h1I t htI (hR0.trans_lt hzB.1.1) h2
          · calc (∫⁻ z in B, ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2|)
                = ∫⁻ z, B.indicator (fun z => ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2|) z :=
                  (lintegral_indicator hB _).symm
              _ ≤ ∫⁻ z, E.indicator (fun z => ENNReal.ofReal |g (φ k) t z - M z.2|) (sh (t - 1) z) := by
                  refine lintegral_mono fun z => ?_
                  by_cases hz : z ∈ B
                  · rw [indicator_of_mem hz, indicator_of_mem (hback t ht z hz)]
                    exact le_rfl
                  · rw [indicator_of_notMem hz]; exact bot_le
              _ = ∫⁻ z, E.indicator (fun z => ENNReal.ofReal |g (φ k) t z - M z.2|) z :=
                  (sh_mp (t - 1)).lintegral_comp ((hdm t).indicator hE)
              _ = _ := lintegral_indicator hE _
  have hY : Y ≤ Qk k + 2 * Sk k := by
    have hSm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|) :=
      (core_meas_abs (hgm.sub (hM.comp measurable_snd.snd))).ennreal_ofReal
    have h1 : Y * ENNReal.ofReal (1 / 2) ≤ Qk k * ENNReal.ofReal (1 / 2) + Sk k := by
      calc Y * ENNReal.ofReal (1 / 2) = ∫⁻ _ in Ioo (1 / 4 : ℝ) (3 / 4), Y := by rw [setLIntegral_const, hvol]
        _ ≤ ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), (Qk k + ∫⁻ z in E, ENNReal.ofReal |g (φ k) t z - M z.2|) :=
            setLIntegral_mono' measurableSet_Ioo hYt
        _ = Qk k * ENNReal.ofReal (1 / 2) + Sk k := by
            rw [lintegral_add_left measurable_const, setLIntegral_const, hvol]
            congr 1
            exact (win_prod hSm _ _).symm
    calc Y = 2 * (Y * ENNReal.ofReal (1 / 2)) := by rw [mul_comm Y, ← mul_assoc, h2half, one_mul]
      _ ≤ 2 * (Qk k * ENNReal.ofReal (1 / 2) + Sk k) := mul_le_mul_right h1 _
      _ = Qk k + 2 * Sk k := by rw [mul_add, mul_comm (Qk k), ← mul_assoc, h2half, one_mul]
  calc (∫⁻ z in B, ENNReal.ofReal (ang z.2 ^ 2 * |g (φ k) 1 z - M z.2|))
      ≤ ∫⁻ z in B, ENNReal.ofReal (1 + R ^ 2) * ENNReal.ofReal |g (φ k) 1 z - M z.2| := by
        refine setLIntegral_mono' hB fun z hz => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [ang_sq]
        have := pow_le_pow_left₀ (norm_nonneg _) hz.2 2
        linarith
    _ = ENNReal.ofReal (1 + R ^ 2) * Y := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right hY _

/-- **The limit of a sequence** above the wall. -/
theorem half_limit (H : CitedInputs) {p W : ℝ} {H₁ : ℝ≥0∞} (hp : 6 < p) (hW : 0 ≤ W) (hH : H₁ < ⊤) {g : ℕ → ℝ → Phase → ℝ}
    (hg : HalfSeq p W g) {ρ₁ θ₁ : ℝ} {u₁ : Vec3} (hρ₁ : 0 < ρ₁) (hθ₁ : 0 < θ₁)
    (hent : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, (∫⁻ z in Ioi (0 : ℝ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (relDensity (g n t z) (maxwellian ρ₁ u₁ θ₁ z.2))) ≤ H₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R Λ : ℝ, 0 ≤ R → 0 ≤ Λ → Tendsto (fun k => ∫⁻ z in Ioc R Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R},
      ENNReal.ofReal (ang z.2 ^ 2 * |g (φ k) 1 z - maxwellian ρ₁ u₁ θ₁ z.2|)) atTop (𝓝 0) := by
  let M : Vec3 → ℝ := maxwellian ρ₁ u₁ θ₁
  have hM : Measurable M := core_M_meas _ _ _
  have hM0 : ∀ v, 0 < M v := maxwellian_pos hρ₁ hθ₁ u₁
  obtain ⟨φ, G₀, hφ, hGm, hG0, hstrong, hloc⟩ := strong_half H hp hW hg
  have hfin := entropy_half hH hg hGm hstrong hM hM0 hent
  have hGM := rigid_half hGm hG0 hρ₁ hθ₁ hfin hloc
  refine ⟨φ, hφ, fun R Λ hR hΛ => final_half hg hφ hM (fun Λ hΛ => ?_) R Λ hR hΛ⟩
  refine (hstrong Λ hΛ).congr fun k => ?_
  have hm1 : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g (φ k) q.1 q.2 - G₀ (sh (-q.1) q.2)|) :=
    (core_meas_abs ((hg.meas (φ k)).sub
      (hGm.comp (measurable_sh_uncurry.comp (measurable_fst.neg.prodMk measurable_snd))))).ennreal_ofReal
  have hm2 : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|) :=
    (core_meas_abs ((hg.meas (φ k)).sub (hM.comp measurable_snd.snd))).ennreal_ofReal
  rw [win_prod hm1, win_prod hm2]
  refine lintegral_congr_ae ?_
  filter_upwards [hGM] with t ht
  refine setLIntegral_congr_fun_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_
  filter_upwards [ht] with z hz hzS
  rw [hz hzS.1.1]

end DiffusionWaves.CloseMean
