-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseMeanAuxWaves

import Mathlib.Tactic

@[expose] public section

/-!
# Rigidity on the half line

A solution of the free transport equation on `x > 0` that is at almost every point a Maxwellian or zero, and whose entropy relative to a Maxwellian
`M` is finite, is equal to `M`. For large `x` this follows from the independence of travelling waves. The free paths carry it to all `x > 0`, because
two Maxwellians that agree on an open set are equal.
-/

namespace DiffusionWaves.CloseMean

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.GoodTimesAux

open scoped ENNReal Topology

private lemma log_maxw {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v w : Vec3) :
    ∃ a b c : ℝ, ∀ s : ℝ, Real.log (maxwellian ρ u θ (v + s • w)) = a + b * s + c * s ^ 2 := by
  have hC : 0 < ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by have := Real.pi_pos; positivity
  refine ⟨Real.log (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) - ‖v - u‖ ^ 2 / (2 * θ), -(2 * inner ℝ (v - u) w) / (2 * θ),
    -(‖w‖ ^ 2) / (2 * θ), fun s => ?_⟩
  unfold maxwellian
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h2 : v + s • w - u = (v - u) + s • w := by abel
  rw [h2, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma maxw_cont (ρ θ : ℝ) (u : Vec3) : Continuous (maxwellian ρ u θ) := by
  unfold maxwellian
  fun_prop

/-- Two Maxwellians that agree almost everywhere on an open set are equal. -/
lemma maxw_eq {ρ θ ρ₁ θ₁ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hρ₁ : 0 < ρ₁) (hθ₁ : 0 < θ₁) {u u₁ : Vec3} {U : Set Vec3} (hU : IsOpen U)
    (hU0 : U.Nonempty) (h : ∀ᵐ v : Vec3 ∂volume, v ∈ U → maxwellian ρ u θ v = maxwellian ρ₁ u₁ θ₁ v) (v : Vec3) :
    maxwellian ρ u θ v = maxwellian ρ₁ u₁ θ₁ v := by
  have hopen : IsOpen (U ∩ {v | maxwellian ρ u θ v ≠ maxwellian ρ₁ u₁ θ₁ v}) :=
    hU.inter (isOpen_ne_fun (maxw_cont _ _ _) (maxw_cont _ _ _))
  have hnull : (volume : Measure Vec3) (U ∩ {v | maxwellian ρ u θ v ≠ maxwellian ρ₁ u₁ θ₁ v}) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.mp h)
    exact fun hc => hw.2 (hc hw.1)
  have hempty := hopen.measure_eq_zero_iff (μ := (volume : Measure Vec3)) |>.mp hnull
  have hall : ∀ w ∈ U, maxwellian ρ u θ w = maxwellian ρ₁ u₁ θ₁ w := fun w hw => by
    by_contra hc
    exact (hempty ▸ (⟨hw, hc⟩ : w ∈ U ∩ {v | maxwellian ρ u θ v ≠ maxwellian ρ₁ u₁ θ₁ v}) : w ∈ (∅ : Set Vec3))
  obtain ⟨v₀, hv₀⟩ := hU0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU v₀ hv₀
  obtain ⟨w, hw⟩ : ∃ w, w = v - v₀ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = r / (2 * (‖w‖ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; have := norm_nonneg w; positivity
  have hin : ∀ s : ℝ, |s| ≤ δ → v₀ + s • w ∈ U := fun s hs => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 := norm_nonneg w
    calc |s| * ‖w‖ ≤ δ * ‖w‖ := mul_le_mul_of_nonneg_right hs h1
      _ ≤ δ * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = r / 2 := by rw [hδ]; field_simp
      _ < r := by linarith)
  obtain ⟨a, b, c, h1⟩ := log_maxw hρ hθ u v₀ w
  obtain ⟨a', b', c', h2⟩ := log_maxw hρ₁ hθ₁ u₁ v₀ w
  have e : ∀ s : ℝ, |s| ≤ δ → a + b * s + c * s ^ 2 = a' + b' * s + c' * s ^ 2 := fun s hs => by
    rw [← h1, ← h2, hall _ (hin s hs)]
  have e0 := e 0 (by simpa using hδ0.le)
  have e1 := e δ (by rw [abs_of_pos hδ0])
  have e2 := e (-δ) (by rw [abs_neg, abs_of_pos hδ0])
  have ha : a = a' := by simpa using e0
  have hb : b = b' := by
    have : (b - b') * δ = 0 := by nlinarith
    linarith [(mul_eq_zero.mp this).resolve_right hδ0.ne']
  have hc : c = c' := by
    have : (c - c') * δ ^ 2 = 0 := by nlinarith
    linarith [(mul_eq_zero.mp this).resolve_right (pow_pos hδ0 2).ne']
  have h3 := h1 1
  rw [ha, hb, hc, ← h2 1, one_smul, hw, add_sub_cancel] at h3
  exact Real.log_injOn_pos (maxwellian_pos hρ hθ u v) (maxwellian_pos hρ₁ hθ₁ u₁ v) h3

/-- A finite difference in the velocity of travelling waves that is zero for `x > 0`. -/
private lemma wave_apply_half {n : ℕ} (hn : n ≤ 4) {k : Phase → ℝ} (hk : Measurable k) (c s : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (hs : Function.Injective s) (hs3 : ∀ i, |s i| ≤ 3) (hv : ∀ᵐ v : Vec3 ∂volume, VanishR (fun y => k (y, v)) |v 0|)
    (h : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioi (0 : ℝ)))), ∀ᵐ v : Vec3 ∂volume,
      ∑ i, c i * k (q.2 - q.1 * (v 0 + s i), v + s i • e1) = 0) (i₀ : Fin n) (hi₀ : s i₀ = 0) :
    ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, 13 * (|v 0| + 3) < y → k (y, v) = 0 := by
  have hc0 : Measurable (fun v : Vec3 => v 0) := measurable_coord0
  have hset : MeasurableSet {z : (ℝ × ℝ) × Vec3 | ∑ i, c i * k (z.1.2 - z.1.1 * (z.2 0 + s i), z.2 + s i • e1) = 0} := by
    refine measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    refine (hk.comp ?_).const_mul _
    exact (measurable_fst.snd.sub (measurable_fst.fst.mul ((hc0.comp measurable_snd).add_const _))).prodMk
      (measurable_snd.add_const _)
  have h1 := (Measure.ae_ae_comm (p := fun (q : ℝ × ℝ) (v : Vec3) =>
    ∑ i, c i * k (q.2 - q.1 * (v 0 + s i), v + s i • e1) = 0) hset).mp h
  have h2 : ∀ᵐ v : Vec3 ∂volume, ∀ i, VanishR (fun y => k (y, v + s i • e1)) |(v + s i • e1) 0| :=
    ae_all_iff.mpr fun i => ae_add_vec hv (s i • e1)
  filter_upwards [h1, h2] with v h3 h4
  have h5 := Measure.ae_ae_of_ae_prod h3
  rw [ae_restrict_iff' measurableSet_Ioo] at h5
  obtain ⟨A, hA⟩ : ∃ A, A = |v 0| + 3 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hαA : ∀ i, |v 0 + s i| ≤ A := fun i => by rw [hA]; exact (abs_add_le _ _).trans (by linarith [hs3 i])
  have h6 := waves_half hA0 n (1 / 4) (3 / 4) A (by norm_num) (by norm_num) (by norm_num) (fun i => v 0 + s i)
    (fun i j hij => hs (add_left_cancel hij)) hαA (fun i y => c i * k (y, v + s i • e1))
    (fun i => (hk.comp (measurable_id.prodMk measurable_const)).const_mul _)
    (fun i ε hε => by
      have h7 := (h4 i).mono (Y' := A) (by
        have : (v + s i • e1) 0 = v 0 + s i := by simp [e1_zero]
        rw [this]; exact hαA i) (ε / |c i|) (div_pos hε (abs_pos.mpr (hc i)))
      refine lt_of_le_of_lt (measure_mono fun y hy => ?_) h7
      simp only [mem_setOf_eq] at hy ⊢
      rw [abs_mul] at hy
      refine ⟨hy.1, ?_⟩
      rw [div_lt_iff₀ (abs_pos.mpr (hc i)), mul_comm]
      exact hy.2)
    (by
      filter_upwards [h5] with t ht htI
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ht htI)] with x hx hxA
      exact hx (hA0.trans_lt hxA)) i₀
  filter_upwards [h6] with y hy hyA
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have h8 := hy (by
    rw [← hA] at hyA
    nlinarith)
  rw [hi₀, zero_smul, add_zero] at h8
  exact (mul_eq_zero.mp h8).resolve_left (hc i₀)

/-- For large `x` the function is the Maxwellian `M`. -/
private lemma rigid_far {G₀ : Phase → ℝ} (hG : Measurable G₀) (hG0 : ∀ z, 0 ≤ G₀ z) {ρ₁ θ₁ : ℝ} {u₁ : Vec3} (hρ₁ : 0 < ρ₁)
    (hθ₁ : 0 < θ₁)
    (hent : (∫⁻ z in {z : Phase | |z.2 0| < z.1}, ENNReal.ofReal (relDensity (G₀ z) (maxwellian ρ₁ u₁ θ₁ z.2))) < ⊤)
    (hloc : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioi (0 : ℝ)))),
      (∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
        ∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = maxwellian ρ u temp v) :
    ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, 13 * (|v 0| + 3) < y → G₀ (y, v) = maxwellian ρ₁ u₁ θ₁ v := by
  let M : Vec3 → ℝ := maxwellian ρ₁ u₁ θ₁
  have hM : Measurable M := core_M_meas _ _ _
  have hM0 : ∀ v, 0 < M v := maxwellian_pos hρ₁ hθ₁ u₁
  have hDm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (G₀ z) (M z.2))) :=
    (measurable_relDensity.comp (hG.prodMk (hM.comp measurable_snd))).ennreal_ofReal
  have hSm : MeasurableSet {z : Phase | |z.2 0| < z.1} :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_coord0.comp measurable_snd)) measurable_fst
  let F : Phase → ℝ≥0∞ := {z : Phase | |z.2 0| < z.1}.indicator (fun z => ENNReal.ofReal (relDensity (G₀ z) (M z.2)))
  have hFm : Measurable F := hDm.indicator hSm
  have hslice : ∀ᵐ v : Vec3 ∂volume, (∫⁻ y : ℝ, F (y, v)) < ⊤ := by
    have h1 : (∫⁻ v : Vec3, ∫⁻ y : ℝ, F (y, v)) ≠ ⊤ := by
      rw [← lintegral_indicator hSm, Measure.volume_eq_prod, lintegral_prod_symm _ hFm.aemeasurable] at hent
      exact hent.ne
    exact ae_lt_top hFm.lintegral_prod_left' h1
  have hfin : ∀ᵐ v : Vec3 ∂volume, ∀ δ > (0 : ℝ), volume {y : ℝ | |v 0| < y ∧ δ ≤ relDensity (G₀ (y, v)) (M v)} < ⊤ := by
    filter_upwards [hslice] with v hv δ hδ
    have hm : Measurable (fun y : ℝ => F (y, v)) := hFm.comp (measurable_id.prodMk measurable_const)
    have h1 := mul_meas_ge_le_lintegral (μ := (volume : Measure ℝ)) hm (ENNReal.ofReal δ)
    have h2 : volume {y : ℝ | ENNReal.ofReal δ ≤ F (y, v)} < ⊤ := by
      by_contra h3
      rw [not_lt, top_le_iff] at h3
      rw [h3, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne'] at h1
      exact absurd (lt_of_le_of_lt h1 hv) (lt_irrefl _)
    refine lt_of_le_of_lt (measure_mono fun y hy => ?_) h2
    have h3 : F (y, v) = ENNReal.ofReal (relDensity (G₀ (y, v)) (M v)) :=
      indicator_of_mem (show (y, v) ∈ {z : Phase | |z.2 0| < z.1} from hy.1) _
    change ENNReal.ofReal δ ≤ F (y, v)
    rw [h3]
    exact ENNReal.ofReal_le_ofReal hy.2
  -- the function is positive
  let j : Phase → ℝ := fun z => if G₀ z = 0 then 1 else 0
  have hjm : Measurable j := Measurable.ite (measurableSet_eq_fun hG measurable_const) measurable_const measurable_const
  have hjv : ∀ᵐ v : Vec3 ∂volume, VanishR (fun y => j (y, v)) |v 0| := by
    filter_upwards [hfin] with v hv ε hε
    refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (hv (M v) (hM0 v))
    simp only [mem_setOf_eq, j] at hy ⊢
    refine ⟨hy.1, ?_⟩
    by_cases h : G₀ (y, v) = 0
    · rw [h]; unfold relDensity; simp
    · rw [if_neg h, abs_zero] at hy; exact absurd hy.2 (not_lt.mpr hε.le)
  have hs0 : ∀ v : Vec3, ∀ s : ℝ, (v + s • e1) 0 = v 0 + s := fun v s => by simp [e1_zero]
  have hj0 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, 13 * (|v 0| + 3) < y → j (y, v) = 0 := by
    refine wave_apply_half (by norm_num) hjm ![1, -1] ![0, 1] (fun i => by fin_cases i <;> simp)
      (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all) (fun i => by fin_cases i <;> norm_num) hjv ?_ 0 rfl
    filter_upwards [hloc] with q hq
    have key : ∀ b : ℝ, (∀ᵐ v : Vec3 ∂volume, j (q.2 - q.1 * v 0, v) = b) → ∀ᵐ v : Vec3 ∂volume,
        ∑ i, (![1, -1] : Fin 2 → ℝ) i * j (q.2 - q.1 * (v 0 + (![0, 1] : Fin 2 → ℝ) i),
          v + (![0, 1] : Fin 2 → ℝ) i • e1) = 0 := by
      intro b hb
      filter_upwards [ae_add_vec hb ((0 : ℝ) • e1), ae_add_vec hb ((1 : ℝ) • e1)] with v h1 h2
      rw [hs0] at h1 h2
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h1, h2]; ring
    rcases hq with hq | ⟨ρ, θ, u, hρ, hθ, hq⟩
    · refine key 1 ?_
      filter_upwards [hq] with v hv
      simp only [j, if_pos hv]
    · refine key 0 ?_
      filter_upwards [hq] with v hv
      have : G₀ (q.2 - q.1 * v 0, v) ≠ 0 := by rw [hv]; exact (maxwellian_pos hρ hθ u v).ne'
      simp only [j, if_neg this]
  -- the logarithm of the quotient is zero
  let k : Phase → ℝ := fun z => Real.log (G₀ z / M z.2)
  have hkm : Measurable k := (hG.div (hM.comp measurable_snd)).log
  have hkv : ∀ᵐ v : Vec3 ∂volume, VanishR (fun y => k (y, v)) |v 0| := by
    filter_upwards [hfin] with v hv ε hε
    obtain ⟨c, hc, hfar⟩ := relDensity_far hε
    refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (hv (c * M v) (mul_pos hc (hM0 v)))
    simp only [mem_setOf_eq, k] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rcases (hG0 (y, v)).eq_or_lt with h | h
    · rw [← h, zero_div, Real.log_zero, abs_zero] at hy; exact absurd hy.2 (not_lt.mpr hε.le)
    · exact hfar _ _ h (hM0 v) hy.2
  have hk0 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, 13 * (|v 0| + 3) < y → k (y, v) = 0 := by
    refine wave_apply_half (by norm_num) hkm ![-1, 3, -3, 1] ![0, 1, 2, 3] (fun i => by fin_cases i <;> simp)
      (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)
      (fun i => by fin_cases i <;> simp [abs_of_pos] <;> norm_num) hkv ?_ 0 rfl
    filter_upwards [hloc] with q hq
    have key : ∀ b : Vec3 → ℝ, (∀ v, b (v + (3 : ℝ) • e1) - 3 * b (v + (2 : ℝ) • e1) + 3 * b (v + (1 : ℝ) • e1) -
          b (v + (0 : ℝ) • e1) = 0) → (∀ᵐ v : Vec3 ∂volume, k (q.2 - q.1 * v 0, v) = b v) → ∀ᵐ v : Vec3 ∂volume,
        ∑ i, (![-1, 3, -3, 1] : Fin 4 → ℝ) i * k (q.2 - q.1 * (v 0 + (![0, 1, 2, 3] : Fin 4 → ℝ) i),
          v + (![0, 1, 2, 3] : Fin 4 → ℝ) i • e1) = 0 := by
      intro b hb' hb
      filter_upwards [ae_add_vec hb ((0 : ℝ) • e1), ae_add_vec hb ((1 : ℝ) • e1), ae_add_vec hb ((2 : ℝ) • e1),
        ae_add_vec hb ((3 : ℝ) • e1)] with v h0 h1 h2 h3
      rw [hs0] at h0 h1 h2 h3
      have h4 := hb' v
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h0, h1, h2, h3]
      linarith
    rcases hq with hq | ⟨ρ, θ, u, hρ, hθ, hq⟩
    · refine key (fun _ => 0) (fun v => by ring) ?_
      filter_upwards [hq] with v hv
      simp only [k, hv, zero_div, Real.log_zero]
    · refine key (fun v => Real.log (maxwellian ρ u θ v) - Real.log (M v)) (fun v => ?_) ?_
      · have h1 := log_third_diff hρ hθ u v
        have h2 := log_third_diff hρ₁ hθ₁ u₁ v
        simp only [M]
        linarith
      · filter_upwards [hq] with v hv
        simp only [k, hv]
        exact Real.log_div (maxwellian_pos hρ hθ u v).ne' (hM0 v).ne'
  filter_upwards [hj0, hk0] with v h2 h3
  filter_upwards [h2, h3] with y h4 h5 hy
  replace h4 := h4 hy
  replace h5 := h5 hy
  have h6 : G₀ (y, v) ≠ 0 := fun h => by simp only [j, if_pos h] at h4; exact one_ne_zero h4
  have h7 : 0 < G₀ (y, v) := lt_of_le_of_ne (hG0 _) h6.symm
  have h8 : G₀ (y, v) / M v = 1 := Real.eq_one_of_pos_of_log_eq_zero (div_pos h7 (hM0 v)) h5
  exact (div_eq_one_iff_eq (hM0 v).ne').mp h8

/-- A Maxwellian that agrees with `M` on an open set of velocities is `M`. -/
private lemma fill {G₀ : Phase → ℝ} (hG : Measurable G₀) {ρ₁ θ₁ : ℝ} {u₁ : Vec3} (hρ₁ : 0 < ρ₁) (hθ₁ : 0 < θ₁) {t X₀ : ℝ} (hX : 0 ≤ X₀)
    (hloc : ∀ᵐ x : ℝ ∂volume, 0 < x → ((∀ᵐ v : Vec3 ∂volume, G₀ (x - t * v 0, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧ ∀ᵐ v : Vec3 ∂volume, G₀ (x - t * v 0, v) = maxwellian ρ u temp v))
    (O : Set Phase) (hO : ∀ x > X₀, ∃ U : Set Vec3, IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U, (x, v) ∈ O)
    (hk : ∀ᵐ z : Phase ∂volume, z ∈ O → G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2) :
    ∀ᵐ z : Phase ∂volume, X₀ < z.1 → G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2 := by
  have hform : ∀ (x : ℝ) (v : Vec3), sh (-t) ((x, v) : Phase) = (x - t * v 0, v) := fun x v => by
    unfold sh; simp only; congr 1; ring
  have h1 : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, (x, v) ∈ O → G₀ (sh (-t) (x, v)) = maxwellian ρ₁ u₁ θ₁ v :=
    Measure.ae_ae_of_ae_prod hk
  have h2 : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, X₀ < x → G₀ (sh (-t) (x, v)) = maxwellian ρ₁ u₁ θ₁ v := by
    filter_upwards [h1, hloc] with x hx hl
    by_cases hxX : X₀ < x
    swap
    · exact Eventually.of_forall fun v h => absurd h hxX
    obtain ⟨U, hU, hU0, hUO⟩ := hO x hxX
    rcases hl (hX.trans_lt hxX) with hz | ⟨ρ, θ, u, hρ, hθ, hm⟩
    · exfalso
      have h3 : ∀ᵐ v : Vec3 ∂volume, v ∉ U := by
        filter_upwards [hx, hz] with v h4 h5 hvU
        have h6 := h4 (hUO v hvU)
        rw [hform, h5] at h6
        exact (maxwellian_pos hρ₁ hθ₁ u₁ v).ne h6
      have h4 : (volume : Measure Vec3) U = 0 := by simpa using ae_iff.mp h3
      exact hU0.ne_empty ((hU.measure_eq_zero_iff (μ := (volume : Measure Vec3))).mp h4)
    · have h3 := maxw_eq hρ hθ hρ₁ hθ₁ (u := u) (u₁ := u₁) hU hU0 (by
        filter_upwards [hx, hm] with v h4 h5 hvU
        rw [← h5, ← hform]
        exact h4 (hUO v hvU))
      filter_upwards [hm] with v h4 _
      rw [hform, h4, h3]
  have hset : MeasurableSet {z : Phase | X₀ < z.1 → G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2} := by
    have h3 : MeasurableSet {z : Phase | G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2} :=
      measurableSet_eq_fun (hG.comp (measurable_sh _)) ((core_M_meas _ _ _).comp measurable_snd)
    have h4 : MeasurableSet {z : Phase | X₀ < z.1} := measurableSet_lt measurable_const measurable_fst
    have h5 : {z : Phase | X₀ < z.1 → G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2} =
        {z : Phase | X₀ < z.1}ᶜ ∪ {z : Phase | G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2} := by
      ext z; exact imp_iff_not_or
    rw [h5]
    exact h4.compl.union h3
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset]
  exact h2

/-- **Rigidity on the half line.** Here `G₀` is the datum at the time zero, continued along the free paths. -/
theorem rigid_half {G₀ : Phase → ℝ} (hG : Measurable G₀) (hG0 : ∀ z, 0 ≤ G₀ z) {ρ₁ θ₁ : ℝ} {u₁ : Vec3} (hρ₁ : 0 < ρ₁)
    (hθ₁ : 0 < θ₁)
    (hent : (∫⁻ z in {z : Phase | |z.2 0| < z.1}, ENNReal.ofReal (relDensity (G₀ z) (maxwellian ρ₁ u₁ θ₁ z.2))) < ⊤)
    (hloc : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioi (0 : ℝ)))),
      (∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
        ∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = maxwellian ρ u temp v) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)), ∀ᵐ z : Phase ∂volume, 0 < z.1 → G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2 := by
  have hfar := rigid_far hG hG0 hρ₁ hθ₁ hent hloc
  have hc0 : Measurable (fun v : Vec3 => v 0) := measurable_coord0
  have hfar' : ∀ᵐ z : Phase ∂volume, 13 * (|z.2 0| + 3) < z.1 → G₀ z = maxwellian ρ₁ u₁ θ₁ z.2 := by
    have h3 : MeasurableSet {z : Phase | G₀ z = maxwellian ρ₁ u₁ θ₁ z.2} :=
      measurableSet_eq_fun hG ((core_M_meas _ _ _).comp measurable_snd)
    have h4 : MeasurableSet {z : Phase | 13 * (|z.2 0| + 3) < z.1} :=
      measurableSet_lt (((continuous_abs.measurable.comp (hc0.comp measurable_snd)).add_const 3).const_mul 13) measurable_fst
    have hset : MeasurableSet {z : Phase | 13 * (|z.2 0| + 3) < z.1 → G₀ z = maxwellian ρ₁ u₁ θ₁ z.2} := by
      have h5 : {z : Phase | 13 * (|z.2 0| + 3) < z.1 → G₀ z = maxwellian ρ₁ u₁ θ₁ z.2} =
          {z : Phase | 13 * (|z.2 0| + 3) < z.1}ᶜ ∪ {z : Phase | G₀ z = maxwellian ρ₁ u₁ θ₁ z.2} := by
        ext z; exact imp_iff_not_or
      rw [h5]
      exact h4.compl.union h3
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset]
    exact (Measure.ae_ae_comm (p := fun (y : ℝ) (v : Vec3) => 13 * (|v 0| + 3) < y → G₀ (y, v) = maxwellian ρ₁ u₁ θ₁ v) hset).mpr hfar
  have hloc' : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)), ∀ᵐ x : ℝ ∂volume, 0 < x →
      ((∀ᵐ v : Vec3 ∂volume, G₀ (x - t * v 0, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧ ∀ᵐ v : Vec3 ∂volume, G₀ (x - t * v 0, v) = maxwellian ρ u temp v) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hloc] with t ht
    exact (ae_restrict_iff' measurableSet_Ioi).mp ht
  -- far from the wall
  have h1 : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)), ∀ᵐ z : Phase ∂volume, 60 < z.1 →
      G₀ (sh (-t) z) = maxwellian ρ₁ u₁ θ₁ z.2 := by
    filter_upwards [hloc', ae_restrict_mem measurableSet_Ioo] with t ht htI
    refine fill hG hρ₁ hθ₁ (by norm_num) ht {z : Phase | 13 * (|z.2 0| + 3) < (sh (-t) z).1} (fun x hx => ?_) ?_
    · refine ⟨{v : Vec3 | |v 0| < 1}, isOpen_lt (by fun_prop) continuous_const, ⟨0, by simp⟩, fun v hv => ?_⟩
      have h2 := abs_lt.mp (show |v 0| < 1 from hv)
      have h3 : |v 0| < 1 := hv
      change 13 * (|v 0| + 3) < x + -t * v 0
      have h4 : |t * v 0| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by linarith [htI.1] : 0 < t)]
        nlinarith [htI.1, htI.2, abs_nonneg (v 0)]
      have h5 := (abs_le.mp h4).2
      have h6 : x > 60 := hx
      linarith
    · filter_upwards [ae_sh (-t) hfar'] with z hz hzO
      exact hz hzO
  -- near the wall
  have h1' := (ae_restrict_iff' measurableSet_Ioo).mp h1
  filter_upwards [hloc', ae_restrict_mem measurableSet_Ioo] with t ht htI
  obtain ⟨t', ht'I, ht'⟩ : ∃ t' ∈ Ioo t (3 / 4), ∀ᵐ z : Phase ∂volume, 60 < z.1 → G₀ (sh (-t') z) = maxwellian ρ₁ u₁ θ₁ z.2 := by
    have hpos : (volume : Measure ℝ) (Ioo t (3 / 4)) ≠ 0 := by
      rw [Real.volume_Ioo]; simpa using htI.2
    have h2 : ∃ᶠ r in ae (volume : Measure ℝ), r ∈ Ioo t (3 / 4) := frequently_ae_mem_iff.mpr hpos
    obtain ⟨r, h3, h4⟩ := (h2.and_eventually h1').exists
    exact ⟨r, h3, h4 ⟨htI.1.trans h3.1, h3.2⟩⟩
  have hd : 0 < t' - t := by linarith [ht'I.1]
  refine fill hG hρ₁ hθ₁ le_rfl ht {z : Phase | 60 < (sh (t' - t) z).1} (fun x hx => ?_) ?_
  · refine ⟨{v : Vec3 | 60 / (t' - t) < v 0}, isOpen_lt continuous_const (by fun_prop), ⟨(60 / (t' - t) + 1) • e1, ?_⟩, fun v hv => ?_⟩
    · simp [e1_zero]
    · have h2 : 60 / (t' - t) < v 0 := hv
      rw [div_lt_iff₀ hd] at h2
      change 60 < x + (t' - t) * v 0
      have h6 : x > 0 := hx
      linarith
  · filter_upwards [ae_sh (t' - t) ht'] with z hz hzO
    have h2 := hz hzO
    rw [sh_add, show t' - t + -t' = -t by ring] at h2
    exact h2

end DiffusionWaves.CloseMean
