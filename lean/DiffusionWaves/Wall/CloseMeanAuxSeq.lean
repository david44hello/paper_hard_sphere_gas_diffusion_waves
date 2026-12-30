-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.GoodTimesAuxSeq

import Mathlib.Tactic

@[expose] public section

/-!
# Sequences above the wall with small dissipation: strong convergence

The functions `g_n` are given for `x > 0`, and nothing is assumed about them at `x = 0`. A free path inside `x > 0` is compared with its value at the
time zero, or at the time one if it comes from the wall.
-/

namespace DiffusionWaves.CloseMean

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.GoodTimesAux

open scoped ENNReal Topology

/-- The hypotheses on the sequence. -/
structure HalfSeq (p W : ℝ) (g : ℕ → ℝ → Phase → ℝ) : Prop where
  meas : ∀ n, Measurable (Function.uncurry (g n))
  nonneg : ∀ n t z, 0 ≤ g n t z
  bound : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * g n t z ≤ W
  path : ∀ n, ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, 0 < (sh t z).1 → 0 < (sh t' z).1 →
    ENNReal.ofReal |g n t (sh t z) - g n t' (sh t' z)| ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |Qat (g n) s (sh s z)|
  coll : ∀ L : ℝ, Tendsto (fun n => ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3),
    ENNReal.ofReal |Qat (g n) s z|) atTop (𝓝 0)
  diss : Tendsto (fun n => ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x : ℝ, entProd (fun v => g n s (x, v))) atTop (𝓝 0)

/-- A quantity that is bounded along the free paths by the collisions is bounded in the mean by the collisions. -/
lemma transport_half {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) {h : Phase → ℝ≥0∞} (hh : Measurable h) {t Λ R : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {B : Set Phase} (hB : MeasurableSet B) (hBs : B ⊆ Icc (-Λ) Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R})
    (hpath : ∀ᵐ z : Phase ∂volume, sh t z ∈ B → h (sh t z) ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |Qat g s (sh s z)|) :
    (∫⁻ z in B, h z) ≤
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat g s z| := by
  let E : Set Phase := Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3)
  have hE : MeasurableSet E := measurableSet_Icc.prod MeasurableSet.univ
  have hq := Qat_meas hg
  let k : ℝ × Phase → ℝ≥0∞ := fun q => E.indicator (fun z => ENNReal.ofReal |Qat g q.1 z|) q.2
  have hk : Measurable k := by
    have h1 : k = (univ ×ˢ E).indicator (fun q : ℝ × Phase => ENNReal.ofReal |Qat g q.1 q.2|) := by
      ext q
      by_cases hz : q.2 ∈ E
      · rw [indicator_of_mem (show q ∈ univ ×ˢ E from ⟨mem_univ _, hz⟩)]
        exact indicator_of_mem hz _
      · rw [indicator_of_notMem (show q ∉ univ ×ˢ E from fun h => hz h.2)]
        exact indicator_of_notMem hz _
    rw [h1]
    exact hq.indicator (MeasurableSet.univ.prod hE)
  have hks : Measurable (fun q : ℝ × Phase => k (q.1, sh q.1 q.2)) :=
    hk.comp (measurable_fst.prodMk measurable_sh_uncurry)
  calc (∫⁻ z in B, h z) = ∫⁻ z, B.indicator h z := (lintegral_indicator hB _).symm
    _ = ∫⁻ z, B.indicator h (sh t z) := ((sh_mp t).lintegral_comp (hh.indicator hB)).symm
    _ ≤ ∫⁻ z : Phase, ∫⁻ s in Icc (0 : ℝ) 1, k (s, sh s z) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpath] with z hz
        by_cases hzB : sh t z ∈ B
        · rw [indicator_of_mem hzB]
          have hR : ‖z.2‖ ≤ R := (hBs hzB).2
          have hv0 : |z.2 0| ≤ R := by
            have := PiLp.norm_apply_le z.2 (0 : Fin 3)
            rw [Real.norm_eq_abs] at this
            exact this.trans hR
          have hmem : ∀ s ∈ Icc (0 : ℝ) 1, sh s z ∈ E := by
            intro s hs
            refine ⟨?_, mem_univ _⟩
            have h2 : (sh s z).1 = (sh t z).1 + (s - t) * z.2 0 := by simp only [sh_fst]; ring
            have h3 : |(s - t) * z.2 0| ≤ R := by
              rw [abs_mul]
              have h4 : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
              calc |s - t| * |z.2 0| ≤ 1 * R := mul_le_mul h4 hv0 (abs_nonneg _) zero_le_one
                _ = R := one_mul R
            have h5 := abs_le.mp h3
            have h6 := (hBs hzB).1
            rw [h2]
            exact ⟨by linarith [h6.1, h5.1], by linarith [h6.2, h5.2]⟩
          refine (hz hzB).trans (le_of_eq ?_)
          refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
          simp only [k]
          rw [indicator_of_mem (hmem s hs)]
        · rw [indicator_of_notMem hzB]; exact bot_le
    _ = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z : Phase, k (s, sh s z) :=
        lintegral_lintegral_swap (hks.comp measurable_swap).aemeasurable
    _ = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in E, ENNReal.ofReal |Qat g s z| := by
        refine lintegral_congr fun s => ?_
        have h1 : Measurable (fun z => k (s, z)) := hk.comp (measurable_const.prodMk measurable_id)
        rw [(sh_mp s).lintegral_comp h1]
        exact lintegral_indicator hE _

/-- The weighted datum of the free transport, cut at `W`: the value at the time zero, or at the time one for the paths that come from the wall. -/
noncomputable def hdat (p W : ℝ) (g : ℕ → ℝ → Phase → ℝ) (n : ℕ) (z : Phase) : ℝ :=
  min (ang z.2 ^ p * (if 0 < z.1 then g n 0 z else g n 1 (sh 1 z))) W

lemma hdat_meas {p W : ℝ} {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) (n : ℕ) : Measurable (hdat p W g n) :=
  (((measurable_ang'.comp measurable_snd).pow_const p).mul (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (meas_f_time (hg.meas n) 0) ((meas_f_time (hg.meas n) 1).comp (measurable_sh 1)))).min measurable_const

lemma hdat_bd {p W : ℝ} (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) (n : ℕ) (z : Phase) :
    0 ≤ hdat p W g n z ∧ hdat p W g n z ≤ W := by
  refine ⟨le_min (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) ?_) hW, min_le_right _ _⟩
  split_ifs
  · exact hg.nonneg n 0 z
  · exact hg.nonneg n 1 _

/-- Along the paths above the wall the solution is near the free transport. -/
lemma hdat_path {p W : ℝ} {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) (n : ℕ) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (sh t z).1 →
      ENNReal.ofReal |g n t (sh t z) - adv p (hdat p W g n) t (sh t z)| ≤
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |Qat (g n) s (sh s z)| := by
  filter_upwards [hg.path n, hg.bound n 0 ⟨le_rfl, zero_le_one⟩, ae_sh 1 (hg.bound n 1 ⟨zero_le_one, le_rfl⟩)] with z hz h0 h1 t ht hpos
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcancel : ∀ b : ℝ, ang z.2 ^ (-p) * (ang z.2 ^ p * b) = b := fun b => by
    rw [← mul_assoc, ← Real.rpow_add (ang_pos _), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [adv_sh]
  unfold hdat
  by_cases hx : 0 < z.1
  · rw [if_pos hx, min_eq_left h0, hcancel]
    have h2 := hz t ht 0 hI0 hpos (by rw [sh_zero]; exact hx)
    rwa [sh_zero] at h2
  · rw [if_neg hx, min_eq_left (by simpa only [sh_snd] using h1), hcancel]
    refine hz t ht 1 hI1 hpos ?_
    rw [sh_fst] at hpos ⊢
    have h3 : 0 < t * z.2 0 := by linarith [not_lt.mp hx]
    have h4 : 0 < z.2 0 := by
      by_contra hc
      nlinarith [mul_nonneg ht.1 (neg_nonneg.mpr (not_lt.mp hc))]
    nlinarith [ht.2]

private lemma split_half (Λ R : ℝ) (F : Phase → ℝ≥0∞) : (∫⁻ z in Ioc 0 Λ ×ˢ (univ : Set Vec3), F z) ≤
    (∫⁻ z in Ioc 0 Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R}, F z) + ∫⁻ z in Icc (-Λ) Λ ×ˢ {v : Vec3 | R < ‖v‖}, F z := by
  refine le_trans (lintegral_mono_set fun z hz => ?_) (lintegral_union_le _ _ _)
  rcases le_or_gt ‖z.2‖ R with h | h
  · exact Or.inl ⟨hz.1, h⟩
  · exact Or.inr ⟨⟨by linarith [hz.1.1, hz.1.2], hz.1.2⟩, h⟩

/-- The solutions are near solutions of the free transport equation. -/
lemma diff_half {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    Tendsto (fun n => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 Λ ×ˢ (univ : Set Vec3)),
      ENNReal.ofReal |g n q.1 q.2 - adv p (hdat p W g n) q.1 q.2|) atTop (𝓝 0) := by
  refine tendsto_zero_of_split fun δ hδ => ?_
  obtain ⟨R, hR, htail⟩ := tail_slab hp hW (2 * Λ) (by linarith) hδ
  refine ⟨_, hg.coll (Λ + R), fun n => ?_⟩
  have hm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g n q.1 q.2 - adv p (hdat p W g n) q.1 q.2|) :=
    (core_meas_abs ((hg.meas n).sub (adv_meas p (hdat_meas hg n)))).ennreal_ofReal
  rw [win_prod hm]
  refine time_window_le fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (split_half Λ R _).trans (add_le_add ?_ ?_)
  · refine transport_half (hg.meas n) (hm.comp (measurable_const.prodMk measurable_id)) ht'
      (measurableSet_Ioc.prod (measurableSet_le measurable_norm measurable_const))
      (prod_mono (fun x hx => ⟨by linarith [hx.1, hx.2], hx.2⟩) le_rfl) ?_
    filter_upwards [hdat_path hg n] with z hz hzB
    exact hz t ht' hzB.1.1
  · refine le_trans (lintegral_mono_ae ?_) (htail (-Λ) Λ (by linarith)
      (fun z => g n t z - adv p (hdat p W g n) t z) ?_)
    · refine Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_ang_sq _)
    · filter_upwards [hg.bound n t ht'] with z hz
      have h1 := adv_bound (p := p) (hdat_bd hW hg n) t z
      have ha : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
      have h2 : 0 ≤ ang z.2 ^ p * g n t z := mul_nonneg ha (hg.nonneg n t z)
      have h3 : 0 ≤ ang z.2 ^ p * adv p (hdat p W g n) t z := mul_nonneg ha h1.1
      have h4 : ang z.2 ^ p * |g n t z - adv p (hdat p W g n) t z| =
          |ang z.2 ^ p * g n t z - ang z.2 ^ p * adv p (hdat p W g n) t z| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ha]
      rw [h4]
      exact abs_le.mpr ⟨by linarith [h1.2], by linarith⟩

/-- **Strong convergence** of a subsequence, and the form of the limit. -/
lemma strong_half (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) :
    ∃ (φ : ℕ → ℕ) (G₀ : Phase → ℝ), StrictMono φ ∧ Measurable G₀ ∧ (∀ z, 0 ≤ G₀ z) ∧
      (∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 Λ ×ˢ (univ : Set Vec3)),
        ENNReal.ofReal |g (φ k) q.1 q.2 - G₀ (sh (-q.1) q.2)|) atTop (𝓝 0)) ∧
      ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioi (0 : ℝ)))),
        (∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = 0) ∨
        ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
          ∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = maxwellian ρ u temp v := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨φ, h, hφ, hhm, hhb, hlim⟩ := weak_star (μ := (volume : Measure Phase)) hW (hdat p W g) (hdat_meas hg)
    (hdat_bd hW hg)
  let G₀ : Phase → ℝ := fun z => ang z.2 ^ (-p) * h z
  have hGm : Measurable G₀ := ((measurable_ang'.comp measurable_snd).pow_const _).mul hhm
  have hGadv : ∀ t z, adv p h t z = G₀ (sh (-t) z) := fun t z => rfl
  have hcell : ∀ a : ℝ, 0 ≤ a → Tendsto (fun k => ∫⁻ q in cell₃ a, ENNReal.ofReal |g (φ k) q.1 q.2 - adv p h q.1 q.2|)
      atTop (𝓝 0) ∧
      ∀ᵐ q : ℝ × ℝ ∂volume.restrict (cell₂ a), (∀ᵐ v : Vec3 ∂volume, adv p h q.1 (q.2, v) = 0) ∨
        ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
          ∀ᵐ v : Vec3 ∂volume, adv p h q.1 (q.2, v) = maxwellian ρ u temp v := by
    intro a ha
    let L : ℝ := a + 2
    have hL : 0 ≤ L := by unfold L; positivity
    have hsub0 : Ioc a (a + 1) ⊆ Ioc 0 L := fun x hx => ⟨by linarith [hx.1], by unfold L; linarith [hx.2]⟩
    have hsub1 : Ioc a (a + 1) ⊆ Ioo (-L) L := fun x hx => ⟨by unfold L; linarith [hx.1], by unfold L; linarith [hx.2]⟩
    have hsub3' : cell₃ a ⊆ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 L ×ˢ (univ : Set Vec3)) :=
      prod_mono le_rfl (prod_mono hsub0 le_rfl)
    have hsub3 : cell₃ a ⊆ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-L) L ×ˢ (univ : Set Vec3)) :=
      prod_mono le_rfl (prod_mono (hsub1.trans Ioo_subset_Icc_self) le_rfl)
    have hIoo : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine cell_strong H hp hW (g := fun k => g (φ k)) (γ := fun k => adv p (hdat p W g (φ k))) (G := adv p h)
      (fun k => hg.meas _) (fun k => adv_meas p (hdat_meas hg _)) (adv_meas p hhm) (fun k => hg.nonneg _)
      (fun k t ht => hg.bound _ t (hIoo ht)) (fun k t z => adv_le hp0 (hdat_bd hW hg _) t z)
      (fun t z => adv_bound hhb t z) a ?_ ?_ ?_ ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((diff_half hp hW hg L hL).comp hφ.tendsto_atTop) (fun _ => bot_le) fun k => ?_
      exact lintegral_mono_set hsub3'
    · intro χ hχ hχ'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (adv_avg H.averaging hp0 hW (fun k => hdat_meas hg (φ k)) hhm (fun k => hdat_bd hW hg (φ k)) hhb hlim χ L hχ hχ')
        (fun _ => bot_le) fun k => ?_
      exact lintegral_mono_set (prod_mono le_rfl hsub1)
    · intro ψ hψ
      have hsub4 : cell₃ a ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase) :=
        prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)
      have h1 := adv_weak hp0 (fun k => hdat_meas hg (φ k)) hhm (fun k => hdat_bd hW hg (φ k)) hhb hlim
        ((cell₃ a).indicator ψ) (((integrable_indicator_iff (cell₃_meas a)).mpr hψ).integrableOn)
      have h2 : ∀ F : ℝ × Phase → ℝ, (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), F q * (cell₃ a).indicator ψ q) =
          ∫ q in cell₃ a, F q * ψ q := by
        intro F
        have h3 : (fun q => F q * (cell₃ a).indicator ψ q) = (cell₃ a).indicator (fun q => F q * ψ q) := by
          ext q; by_cases hq : q ∈ cell₃ a <;> simp [hq]
        rw [h3, setIntegral_indicator (cell₃_meas a), inter_eq_self_of_subset_right hsub4]
      simp_rw [h2] at h1
      exact h1
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hg.coll L).comp hφ.tendsto_atTop) (fun _ => bot_le) fun k => ?_
      refine (lintegral_mono_set (hsub3.trans (prod_mono hIoo le_rfl))).trans (le_of_eq ?_)
      exact win_prod (Qat_meas (hg.meas (φ k))) _ _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hg.diss.comp hφ.tendsto_atTop) (fun _ => bot_le) fun k => ?_
      refine (lintegral_mono_set (prod_mono hIoo (subset_univ _))).trans (le_of_eq ?_)
      rw [win_prod (meas_entProd (hg.meas (φ k)))]
      simp only [Measure.restrict_univ, Function.comp_apply]
  have hcov : ∀ x : ℝ, 0 < x → x ∈ Ioc (((⌈x⌉₊ - 1 : ℕ) : ℝ)) (((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1) := fun x hx => by
    have h1 : x ≤ ⌈x⌉₊ := Nat.le_ceil _
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    have h3 : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
    have h4 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by push_cast [Nat.cast_sub h3]; ring
    rw [h4]
    exact ⟨by linarith, by linarith⟩
  refine ⟨φ, G₀, hφ, hGm, fun z => mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (hhb z).1, ?_, ?_⟩
  · intro Λ hΛ
    obtain ⟨N, hN⟩ := exists_nat_ge (Λ + 1)
    have hcov' : Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 Λ ×ˢ (univ : Set Vec3)) ⊆ ⋃ i : Fin N, cell₃ ((i : ℕ) : ℝ) := by
      intro q hq
      have hx := hcov q.2.1 hq.2.1.1
      have h5 : ⌈q.2.1⌉₊ - 1 < N := by
        have : ((⌈q.2.1⌉₊ - 1 : ℕ) : ℝ) < N := by linarith [hx.1, hq.2.1.2]
        exact_mod_cast this
      exact mem_iUnion.mpr ⟨⟨_, h5⟩, hq.1, hx, mem_univ _⟩
    have hsum : Tendsto (fun k => ∑ i : Fin N, ∫⁻ q in cell₃ ((i : ℕ) : ℝ),
        ENNReal.ofReal |g (φ k) q.1 q.2 - adv p h q.1 q.2|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ => (hcell ((i : ℕ) : ℝ) (Nat.cast_nonneg _)).1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) fun k => ?_
    refine (lintegral_mono_set hcov').trans ((lintegral_iUnion_le _ _).trans (le_of_eq ?_))
    rw [tsum_fintype]
    rfl
  · have h1 : ((volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod ((volume : Measure ℝ).restrict (Ioi 0)) =
        volume.restrict (⋃ i : ℕ, cell₂ (i : ℝ)) := by
      have h2 : (⋃ i : ℕ, cell₂ (i : ℝ)) = Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioi (0 : ℝ) := by
        ext q
        simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨hi.1, lt_of_le_of_lt (Nat.cast_nonneg i) hi.2.1⟩
        · intro hq
          exact ⟨_, hq.1, hcov q.2 hq.2⟩
      rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [h1, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [(hcell i (Nat.cast_nonneg _)).2] with q hq
    have h3 : ∀ v : Vec3, adv p h q.1 (q.2, v) = G₀ (q.2 - q.1 * v 0, v) := fun v => by
      rw [hGadv]; unfold sh; congr 2; simp only; ring
    simp_rw [h3] at hq
    exact hq

/-- The entropy of the limit is finite. -/
lemma entropy_half {p W : ℝ} {H₁ : ℝ≥0∞} (hH : H₁ < ⊤) {g : ℕ → ℝ → Phase → ℝ} (hg : HalfSeq p W g) {G₀ : Phase → ℝ} (hGm : Measurable G₀)
    {φ : ℕ → ℕ}
    (hstrong : ∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 Λ ×ˢ (univ : Set Vec3)),
      ENNReal.ofReal |g (φ k) q.1 q.2 - G₀ (sh (-q.1) q.2)|) atTop (𝓝 0))
    {M : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 < M v)
    (hent : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, (∫⁻ z in Ioi (0 : ℝ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (relDensity (g n t z) (M z.2))) ≤ H₁) :
    (∫⁻ z in {z : Phase | |z.2 0| < z.1}, ENNReal.ofReal (relDensity (G₀ z) (M z.2))) < ⊤ := by
  have hIoo : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let E : ℕ → Set (ℝ × Phase) := fun N => Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc 0 (N : ℝ) ×ˢ (univ : Set Vec3))
  let G : ℝ × Phase → ℝ := fun q => G₀ (sh (-q.1) q.2)
  have hGm' : Measurable G := hGm.comp (measurable_sh_uncurry.comp (measurable_fst.neg.prodMk measurable_snd))
  let F : ℝ × Phase → ℝ≥0∞ := fun q => ENNReal.ofReal (relDensity (G q) (M q.2.2))
  have hFm : Measurable F := (measurable_relDensity.comp (hGm'.prodMk (hM.comp measurable_snd.snd))).ennreal_ofReal
  have h1 : ∀ N : ℕ, (∫⁻ q in E N, F q) ≤ H₁ := by
    intro N
    have hgm : ∀ k, Measurable (fun q : ℝ × Phase => g (φ k) q.1 q.2) := fun k => hg.meas (φ k)
    have h2 : TendstoInMeasure (volume.restrict (E N)) (fun k q => g (φ k) q.1 q.2) atTop G := by
      refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) one_ne_zero ENNReal.one_ne_top ?_
      refine (hstrong N (Nat.cast_nonneg N)).congr fun k => ?_
      rw [eLpNorm_one_eq_lintegral_enorm ((hgm k).sub hGm').aestronglyMeasurable]
      refine lintegral_congr fun q => ?_
      rw [Real.enorm_eq_ofReal_abs]
      rfl
    obtain ⟨ns, hnsm, hns⟩ := h2.exists_seq_tendsto_ae
    let f : ℕ → ℝ × Phase → ℝ≥0∞ := fun k q => ENNReal.ofReal (relDensity (g (φ (ns k)) q.1 q.2) (M q.2.2))
    have hfm : ∀ k, Measurable (f k) := fun k =>
      (measurable_relDensity.comp ((hg.meas _).prodMk (hM.comp measurable_snd.snd))).ennreal_ofReal
    have h3 : (∫⁻ q in E N, F q) = ∫⁻ q in E N, liminf (fun k => f k q) atTop := by
      refine lintegral_congr_ae ?_
      filter_upwards [hns] with q hq
      have h5 := relDensity_tendsto hq (tendsto_const_nhds (x := M q.2.2)) (hM0 _) (fun _ => hM0 _)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp h5).liminf_eq.symm
    rw [h3]
    refine (lintegral_liminf_le hfm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun k => ?_)).trans (liminf_const H₁).le
    rw [win_prod (hfm k)]
    refine time_window_le fun t ht => ?_
    exact (lintegral_mono_set (Set.prod_mono Ioc_subset_Ioi_self le_rfl)).trans (hent (φ (ns k)) t (hIoo ht))
  have h2 : (∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set Vec3)), F q) ≤ H₁ := by
    have h3 : (⋃ N, E N) = Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set Vec3)) := by
      ext q
      simp only [mem_iUnion]
      constructor
      · rintro ⟨N, hN⟩; exact ⟨hN.1, hN.2.1.1, mem_univ _⟩
      · intro hq
        obtain ⟨N, hN⟩ := exists_nat_ge q.2.1
        exact ⟨N, hq.1, ⟨hq.2.1, hN⟩, mem_univ _⟩
    rw [← h3, setLIntegral_iUnion_of_directed]
    · exact iSup_le h1
    · refine directed_of_isDirected_le fun N N' hNN => ?_
      have : (N : ℝ) ≤ N' := Nat.cast_le.mpr hNN
      exact prod_mono le_rfl (prod_mono (Ioc_subset_Ioc_right this) le_rfl)
  rw [win_prod hFm] at h2
  let D : Phase → ℝ≥0∞ := {z : Phase | |z.2 0| < z.1}.indicator (fun z => ENNReal.ofReal (relDensity (G₀ z) (M z.2)))
  have hSm : MeasurableSet {z : Phase | |z.2 0| < z.1} :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_coord0.comp measurable_snd)) measurable_fst
  have hDm : Measurable D := (measurable_relDensity.comp (hGm.prodMk (hM.comp measurable_snd))).ennreal_ofReal.indicator hSm
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set Vec3)) := measurableSet_Ioi.prod MeasurableSet.univ
  have h3 : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), (∫⁻ z, D z) ≤ ∫⁻ z in Ioi (0 : ℝ) ×ˢ (univ : Set Vec3), F (t, z) := by
    intro t ht
    rw [← (sh_mp (-t)).lintegral_comp hDm, ← lintegral_indicator hS]
    refine lintegral_mono fun z => ?_
    by_cases hz : sh (-t) z ∈ {z : Phase | |z.2 0| < z.1}
    · have hz' : z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Vec3) := by
        refine ⟨?_, mem_univ _⟩
        have h4 : |z.2 0| < z.1 + -t * z.2 0 := hz
        change 0 < z.1
        have h5 : t * |z.2 0| ≤ |z.2 0| := by nlinarith [abs_nonneg (z.2 0), ht.2]
        have h6 : -(t * |z.2 0|) ≤ t * z.2 0 := by nlinarith [neg_abs_le (z.2 0), ht.1]
        linarith
      rw [indicator_of_mem hz']
      exact (indicator_of_mem hz _).le
    · have : D (sh (-t) z) = 0 := indicator_of_notMem hz _
      rw [this]; exact bot_le
  have h4 : (∫⁻ z, D z) * volume (Ioo (1 / 4 : ℝ) (3 / 4)) ≤ H₁ := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Ioo h3).trans h2
  rw [← lintegral_indicator hSm]
  by_contra h5
  rw [not_lt, top_le_iff] at h5
  have h6 : (volume : Measure ℝ) (Ioo (1 / 4 : ℝ) (3 / 4)) ≠ 0 := by
    rw [Real.volume_Ioo]; norm_num
  have h7 : (∫⁻ z, D z) = ⊤ := h5
  rw [h7, ENNReal.top_mul h6] at h4
  exact absurd (lt_of_le_of_lt h4 hH) (lt_irrefl _)

end DiffusionWaves.CloseMean
