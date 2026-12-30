-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.UniformBoundAuxDefs

public import DiffusionWaves.Wall.UniformBoundAuxLoss

public import DiffusionWaves.Wall.UniformBoundAuxHit

public import DiffusionWaves.Wall.UniformBoundAuxLeg

public import DiffusionWaves.Cited

import Mathlib.Tactic

@[expose] public section

/-! # The estimates on the free paths above the wall -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

/-- The estimates on the paths `x + t v₁` hold for almost every path that ends above the wall, and for the reflected ones. -/
theorem ub_rays_of_paths {p α ρ θ a S M η K : ℝ} {f : ℝ → Phase → ℝ}
    (h : ∀ᵐ z : Phase ∂volume, ubRayEstimates p α ρ θ a S M η K (z.1 + S * z.2 0) z.2 f) (flip : Bool) :
    ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
      ubRayEstimates p α ρ θ a S M η K (if flip then -z.1 else z.1) (if flip then mirrorV z.2 else z.2) f := by
  have h1 : ∀ᵐ z : Phase ∂volume, ubRayEstimates p α ρ θ a S M η K z.1 z.2 f := by
    filter_upwards [(transport_mp (-S)).quasiMeasurePreserving.ae h] with z hz
    have he : z.1 + -S * z.2 0 + S * z.2 0 = z.1 := by ring
    simp only [transport, he] at hz
    exact hz
  refine ae_restrict_of_ae ?_
  cases flip
  · simpa only [Bool.false_eq_true, ite_false] using h1
  · simpa only [ite_true] using ae_reflect h1

set_option maxHeartbeats 1600000 in
/-- The free-path estimates and the diffuse part of the boundary trace. -/
theorem ub_free_estimates {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ L > (0 : ℝ), ∃ ℓ ≥ (1 : ℝ), ∃ ε > (0 : ℝ),
      ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ),
      ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ →
        L ≤ S → ubSmallStrips ℓ L ε S f →
        ∀ M ≥ (1 : ℝ),
          (∀ r ∈ Icc (S - L) S, mirrorNorm p (f r) ≤ ENNReal.ofReal M) →
          ∀ flip : Bool, ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
            ubRayEstimates p α ρ θ (S - L / 2) S M η K
              (if flip then -z.1 else z.1)
              (if flip then mirrorV z.2 else z.2) f := by
  obtain ⟨η, Cp, hη, hη', hCp, hZ⟩ := cited.gainLoss p hp
  obtain ⟨B, hB, ℓ, hℓ, C, hC, R₀, hR₀, κ, hκ, hgas⟩ := ub_gas hρ hθ h
  obtain ⟨c₃, hc₃, T₁, hT₁, hloss⟩ := ub_loss hℓ hC hR₀ hκ
  obtain ⟨Kw, hKw, hKb⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  have hwall : 0 ≤ wallFlux ρ θ :=
    setIntegral_nonneg (measurableSet_lt measurable_const (by fun_prop)) fun v hv => mul_nonneg (le_of_lt hv) (maxwellian_pos hρ hθ 0 v).le
  obtain ⟨Cw, hCwd⟩ : ∃ Cw, Cw = Kw / wallFlux ρ θ := ⟨_, rfl⟩
  have hCw : 0 ≤ Cw := by rw [hCwd]; exact div_nonneg hKw.le hwall
  have hCwb : ∀ v, ang v ^ p * (maxwellian ρ 0 θ v / wallFlux ρ θ) ≤ Cw := fun v => by
    rw [hCwd, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (hKb v) hwall
  obtain ⟨m, hm, hhit⟩ := ub_hit hp hρ hθ hh (ε := 1 / (2 * (Cw + 1))) (by positivity)
  have hCwε : Cw * (1 / (2 * (Cw + 1))) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨L, hLd⟩ : ∃ L, L = 4 * max T₁ (m / c₃) := ⟨_, rfl⟩
  have hLT : T₁ ≤ L / 4 := by rw [hLd]; linarith [le_max_left T₁ (m / c₃)]
  have hLm : m ≤ c₃ * (L / 4) := by
    have h1 : m / c₃ ≤ L / 4 := by rw [hLd]; linarith [le_max_right T₁ (m / c₃)]
    rw [div_le_iff₀ hc₃] at h1; linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨C', hC', hhitS⟩ := hhit (L / 2) (by positivity) L hL1
  obtain ⟨d, hd, ε, hε, hbudget⟩ := budget_parameters (half_pos hη) hCp hL1
  obtain ⟨R, hR, Λ, hΛ, hparam⟩ := packet_parameters hη hC hd
  obtain ⟨K, hK, hgain⟩ := gain_packet_estimate (L := Λ) cited.carleman hp hη' hCp hZ hB hR (hC.trans hΛ) hε
  obtain ⟨C₂, hC₂, hbudget'⟩ := hbudget K hK
  have hCwC : 0 ≤ Cw * C' := mul_nonneg hCw hC'
  refine ⟨L, hL0, ℓ, hℓ, min 1 d, lt_min one_pos hd, η, ⟨hη, hη'⟩, C₂ + Cw * C', by linarith, ?_⟩
  intro α P S f f₀ hα hclass hLS hstrips A hA hbd
  have hf := hclass.sol
  have hA0 : 0 ≤ A := by linarith
  have hS0 : 0 ≤ S := by linarith
  have ha : 0 ≤ S - L := by linarith
  have hU : 0 ≤ (L + 3) * d := by positivity
  have hgasS : ∀ s ∈ Icc 0 S, _ := fun s hs =>
    hgas (f s) (hf.meas.comp (measurable_prodMk_left (x := s))) (hf.nonneg s hs) (wall_entropy_le hp hρ hθ hα hclass s hs)
  have himb : ∀ s t x u, S - L ≤ s → s ≤ t → t ≤ S → (∀ r ∈ Icc s t, 0 ≤ x + u * r) → stripImbalance ℓ 0 f s t x u ≤ ENNReal.ofReal d :=
    fun s t x u hs hst ht hpath => (hstrips s t x u hs hst ht hpath).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have himb1 : ∀ s t x u, S - L ≤ s → s ≤ t → t ≤ S → (∀ r ∈ Icc s t, 0 ≤ x + u * r) → stripImbalance ℓ 0 f s t x u ≤ 1 :=
    fun s t x u hs hst ht hpath => (hstrips s t x u hs hst ht hpath).trans
      ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (le_of_eq ENNReal.ofReal_one))
  have hlossS := hloss p α ρ θ S f f₀ hp hρ hθ hS0 hf (fun s hs => (hgasS s hs).1) (fun s hs => (hgasS s hs).2.2.1) (fun s hs => (hgasS s hs).2.2.2)
  have hfluxS := fun (z : Phase) (s t : ℝ) (hs : S - L ≤ s) (hst : s ≤ t) (ht : t ≤ S) (hpath : ∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) =>
    ub_packet_flux (η := η) (R := R) (B := B) (L := Λ) hL1 hp hρ hθ hℓ hC hd hparam hf ha le_rfl (show S ≤ S - L + L by linarith)
      (fun s hs => (hgasS s hs).1) (fun s hs => (hgasS s hs).2.1 Λ hΛ) himb z hs hst ht hpath
  have hgainS := wall_gain_paths hA0 hf ha le_rfl hbd (hgain A hA0)
  have hstart : ∀ᵐ z : Phase ∂volume, 0 < z.1 + (S - L / 2) * z.2 0 → ang z.2 ^ p * |f (S - L / 2) (z.1 + (S - L / 2) * z.2 0, z.2)| ≤ A :=
    (transport_mp (S - L / 2)).quasiMeasurePreserving.ae (norm_ae hA0 (hbd _ ⟨by linarith, by linarith⟩))
  have hnowall : ∀ᵐ z : Phase ∂volume, z.1 + (S - L / 2) * z.2 0 ≠ 0 :=
    (transport_mp (S - L / 2)).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ae_space_ne)
  have hhitA : ∀ᵐ t : ℝ ∂volume, t ∈ Icc (S - L + L / 2) S → hitFlux (fun w => f t (0, w)) ≤ 1 / (2 * (Cw + 1)) * A + C' := by
    refine hhitS α P S f f₀ hα hclass (S - L) S A ha le_rfl (by linarith) hA hbd ?_
    filter_upwards [hlossS] with z hz t ht hpath
    have hpath' : ∀ r ∈ Icc (S - L) t, 0 ≤ z.1 + z.2 0 * r := fun r hr => by rw [mul_comm]; exact hpath r hr
    have hst : S - L ≤ t := by linarith [ht.1]
    obtain ⟨h1, -, h3⟩ := hz (S - L) t ha hst ht.2 hpath'
    refine ⟨h1, le_trans ?_ (h3 (by linarith [ht.1]) (himb1 _ _ _ _ le_rfl hst ht.2 hpath'))⟩
    exact hLm.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hc₃.le)
  have hlaw : ∀ᵐ k : ℝ × Vec3 ∂volume, k.1 ∈ Icc (S - L / 2) S → 0 < k.2 0 →
      f k.1 (0, k.2) = (1 - α) * f k.1 (0, mirrorV k.2) + α * ubDiffuse ρ θ f k.1 k.2 ∧
        hitFlux (fun w => f k.1 (0, w)) ≤ 1 / (2 * (Cw + 1)) * A + C' := by
    have hfm : Measurable fun k : ℝ × Vec3 => f k.1 (0, k.2) := at_meas hf.meas measurable_fst measurable_const measurable_snd
    have hfr : Measurable fun k : ℝ × Vec3 => f k.1 (0, mirrorV k.2) :=
      at_meas hf.meas measurable_fst measurable_const (reflect_mp.measurable.comp measurable_snd)
    have hmax : Measurable fun k : ℝ × Vec3 => maxwellian ρ 0 θ k.2 := by unfold maxwellian; fun_prop
    have hhf : Measurable fun k : ℝ × Vec3 => hitFlux (fun w => f k.1 (0, w)) := (hitFlux_meas hf.meas).comp measurable_fst
    have hdm : Measurable fun k : ℝ × Vec3 => ubDiffuse ρ θ f k.1 k.2 := (hmax.div_const (wallFlux ρ θ)).mul hhf
    have hset : MeasurableSet {k : ℝ × Vec3 | k.1 ∈ Icc (S - L / 2) S → 0 < k.2 0 →
        f k.1 (0, k.2) = (1 - α) * f k.1 (0, mirrorV k.2) + α * ubDiffuse ρ θ f k.1 k.2 ∧
          hitFlux (fun w => f k.1 (0, w)) ≤ 1 / (2 * (Cw + 1)) * A + C'} := by
      refine MeasurableSet.imp (measurable_fst measurableSet_Icc) (MeasurableSet.imp (measurableSet_lt measurable_const (by fun_prop)) ?_)
      have e1 := measurableSet_eq_fun hfm (((measurable_const (a := 1 - α)).mul hfr).add ((measurable_const (a := α)).mul hdm))
      have e2 := measurableSet_le hhf (measurable_const (a := 1 / (2 * (Cw + 1)) * A + C'))
      exact e1.inter e2
    refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
    filter_upwards [hf.wall, hhitA] with t h1 h2
    by_cases ht : t ∈ Icc (S - L / 2) S
    · filter_upwards [h1 ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])] with v hv _ hv0
      refine ⟨(hv hv0).trans ?_, h2 ⟨by linarith [ht.1], ht.2⟩⟩
      simp only [ubDiffuse, mul_assoc]
    · exact Eventually.of_forall fun v h0 => absurd h0 ht
  refine fun flip => ub_rays_of_paths ?_ flip
  filter_upwards [hf.mild, hgainS, hstart, hnowall, hlossS, ae_phase_first_ne,
    ae_path_of_time (A := fun t v => t ∈ Icc (S - L / 2) S → 0 < v 0 →
      f t (0, v) = (1 - α) * f t (0, mirrorV v) + α * ubDiffuse ρ θ f t v ∧
        hitFlux (fun w => f t (0, w)) ≤ 1 / (2 * (Cw + 1)) * A + C') hlaw]
    with z hz hzg hzs hzn hzl hz0 hzw
  beta_reduce at hzw
  have hX : ∀ r, ubX S (z.1 + S * z.2 0) z.2 r = z.1 + r * z.2 0 := fun r => by unfold ubX; ring
  have hY : ubY p S (z.1 + S * z.2 0) z.2 f = fun r => ang z.2 ^ p * f r (z.1 + r * z.2 0, z.2) := by
    funext r; simp only [ubY, hX]
  have hN : ubNu S (z.1 + S * z.2 0) z.2 f = fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2 := by
    funext r; simp only [ubNu, hX]
  refine ⟨fun h0 => ?_, fun r hr hr0 hv0 => ?_, ?_⟩
  · rw [hX] at h0
    have h1 := hzs (lt_of_le_of_ne h0 (Ne.symm hzn))
    rw [abs_of_nonneg (hf.nonneg _ ⟨by linarith, by linarith⟩ _)] at h1
    rw [hY]; exact h1
  · rw [hX] at hr0
    have hre : -z.1 / z.2 0 = r := by rw [div_eq_iff hv0.ne']; linarith
    rw [hre] at hzw
    obtain ⟨h1, h2⟩ := hzw hr hv0
    refine ⟨h1, ?_⟩
    have hj0 : 0 ≤ hitFlux (fun w => f r (0, w)) := hitFlux_nonneg fun w => hf.nonneg r ⟨by linarith [hr.1], hr.2⟩ _
    calc ang z.2 ^ p * ubDiffuse ρ θ f r z.2 = ang z.2 ^ p * (maxwellian ρ 0 θ z.2 / wallFlux ρ θ) * hitFlux (fun w => f r (0, w)) := by
          simp only [ubDiffuse, mul_assoc]
      _ ≤ Cw * (1 / (2 * (Cw + 1)) * A + C') := mul_le_mul (hCwb z.2) h2 hj0 hCw
      _ = Cw * (1 / (2 * (Cw + 1))) * A + Cw * C' := by ring
      _ ≤ 1 / 2 * A + Cw * C' := by gcongr
      _ ≤ _ := by linarith
  · intro s t has hst htb hxs hxt
    rw [hX] at hxs hxt
    rw [hY, hN]
    have hs0 : 0 ≤ s := by linarith
    have hsL : S - L ≤ s := by linarith
    have hpos : ∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0 := fun r hr => by
      rcases lt_or_gt_of_ne hz0 with h1 | h1
      · nlinarith [mul_pos (sub_pos.2 hr.2) (neg_pos.2 h1)]
      · nlinarith [mul_pos (sub_pos.2 hr.1) h1]
    have hnonneg : ∀ r ∈ Icc s t, 0 ≤ z.1 + r * z.2 0 := fun r hr => by
      rcases eq_or_lt_of_le hr.1 with h | h
      · rw [← h]; exact hxs
      rcases eq_or_lt_of_le hr.2 with h' | h'
      · rw [h']; exact hxt
      · exact (hpos r ⟨h, h'⟩).le
    have hnonneg' : ∀ u ∈ Icc s t, ∀ r ∈ Icc u t, 0 ≤ z.1 + z.2 0 * r := fun u hu r hr => by
      rw [mul_comm]; exact hnonneg r ⟨hu.1.trans hr.1, hr.2⟩
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ t := by simp [ae_iff, measure_singleton]
    obtain ⟨h1, h2⟩ := ub_leg_piece (η := η) (R := R) (B := B) (Λ := Λ) (D := L) hCp hε hK hA0 hU (hbudget' A hA0) hf hs0 hst htb (by linarith) z
      (fun r hr => hz s ⟨hs0, hst.trans htb⟩ r ⟨hs0.trans hr.1, hr.2.trans htb⟩ hr.1 (fun q hq => hpos q ⟨hq.1, hq.2.trans_le hr.2⟩) hxs (hnonneg r hr))
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hsL htb) hzg, ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with r hr hrt hrI
        exact hr (hpos r ⟨hrI.1, lt_of_le_of_ne hrI.2 hrt⟩))
      (fun u hu => hfluxS z u t (hsL.trans hu.1) hu.2 htb (hnonneg' u hu))
      (hzl s t hs0 hst htb (hnonneg' s ⟨le_rfl, hst⟩)).1
    refine ⟨h1, fun u hu => ?_⟩
    obtain ⟨-, h3, h4⟩ := hzl u t (hs0.trans hu.1) hu.2 htb (hnonneg' u hu)
    refine ⟨h3, fun hlong => ?_, fun c _ hc => ?_⟩
    · have hlong' : L / 4 ≤ t - u := by linarith
      have h5 := h4 (by linarith) (himb1 u t z.1 (z.2 0) (hsL.trans hu.1) hu.2 htb (hnonneg' u hu))
      exact hm.trans (hLm.trans ((mul_le_mul_of_nonneg_left hlong' hc₃.le).trans h5))
    · have h5 := h2 u hu c hc
      simp only at h5 ⊢
      linarith

end DiffusionWaves
