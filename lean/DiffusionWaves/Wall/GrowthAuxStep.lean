-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.GrowthAuxPacket

public import DiffusionWaves.Wall.GrowthAuxWall

public import DiffusionWaves.Cited

import Mathlib.Tactic

@[expose] public section

/-!
# The growth of the norm in short times

A path is followed backward. It consists of at most two pieces above the wall. On each piece the comparison of the whole line holds, and at the
contact the value is a convex combination of the value before it and of a term with the flux at the wall.
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.PacketAux

open scoped ENNReal Topology

/-- The bound for the gain at almost all times on almost every path, as long as it is above the wall. -/
theorem wall_gain_paths {p α ρ θ S η Cp R B L ε K A a b : ℝ} (hA : 0 ≤ A) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S) (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A)
    (hgain : ∀ g : Vec3 → ℝ, VelAdm p A g → ∀ᵐ v : Vec3 ∂volume,
      ang v ^ p * Qplus g g v ≤ (1 - η) * A * nu g v + ((A * Cp + K) * packetFlux η R B L v g + (ε * A + K))) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂volume.restrict (Ioc a b), 0 < z.1 + r * z.2 0 →
      ang z.2 ^ p * Qplus (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 ≤
        (1 - η) * A * nu (fun w => f r (z.1 + r * z.2 0, w)) z.2 +
          ((A * Cp + K) * packetFlux η R B L z.2 (fun w => f r (z.1 + r * z.2 0, w)) + (ε * A + K)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Phase → Prop, P = fun r z => ang z.2 ^ p * Qplus (fun w => f r (z.1, w)) (fun w => f r (z.1, w)) z.2 ≤
      (1 - η) * A * nu (fun w => f r (z.1, w)) z.2 + ((A * Cp + K) * packetFlux η R B L z.2 (fun w => f r (z.1, w)) + (ε * A + K)) := ⟨_, rfl⟩
  have hmeas {X : Type} [MeasurableSpace X] (r : X → ℝ) (z : X → Phase) (hr : Measurable r) (hz : Measurable z) :
      MeasurableSet {x | 0 < (z x).1 → P (r x) (z x)} := by
    have hv : Measurable fun x => (z x).2 := hz.snd
    have hg : Measurable (Function.uncurry fun (x : X) (w : Vec3) => f (r x) ((z x).1, w)) :=
      hf.meas.comp ((hr.comp measurable_fst).prodMk ((hz.fst.comp measurable_fst).prodMk measurable_snd))
    obtain ⟨hq, hn⟩ := gain_measurable hv hg
    have hd := packet_flux_measurable (η := η) (R := R) (B := B) (L := L) hv hg
    have hw : Measurable (fun x => ang (z x).2 ^ p) := by unfold ang angR; fun_prop
    have h1 : MeasurableSet {x | P (r x) (z x)} := by
      rw [hP]
      exact measurableSet_le (hw.mul hq) ((measurable_const.mul hn).add ((measurable_const.mul hd).add measurable_const))
    have hset : {x | 0 < (z x).1 → P (r x) (z x)} = {x | 0 < (z x).1}ᶜ ∪ {x | P (r x) (z x)} := by
      ext x; exact imp_iff_not_or
    rw [hset]
    exact (measurableSet_lt measurable_const hz.fst).compl.union h1
  have h := ae_time_paths (a := a) (b := b) (t₀ := 0) (P := fun r z => 0 < z.1 → P r z)
    (hmeas (fun k : ℝ × Phase => k.1) (fun k => transport (k.1 - 0) k.2) measurable_fst (by unfold transport; fun_prop)) (fun r hr => by
      have hrS : r ∈ Icc 0 S := ⟨ha.trans hr.1, hr.2.trans hb⟩
      have hm := hmeas (fun _ : Phase => r) id measurable_const measurable_id
      change ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure Vec3)), 0 < z.1 → P r z
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      filter_upwards [wall_slices hA (hbd r hr)] with x hx
      by_cases hx0 : 0 < x
      · filter_upwards [hgain (fun w => f r (x, w)) ⟨slice_meas hf.meas r x, fun w => hf.nonneg r hrS _, hx hx0⟩] with v hv _
        rw [hP]; exact hv
      · exact Eventually.of_forall fun v h0 => absurd h0 hx0)
  filter_upwards [h] with z hz
  filter_upwards [hz] with r hr h0
  simp only [transport, sub_zero, hP] at hr
  exact hr h0

/-- One piece of a path above the wall. -/
theorem wall_piece {p α ρ θ S η Cp R B L ε K A M U C₂ a b σ e : ℝ} (hCp : 0 < Cp) (hε : 0 < ε) (hK : 1 ≤ K) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hbudget : (A * Cp + K) * U + (ε * A + K) * 1 ≤ η / 4 * A + C₂)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S) (hlen : b ≤ a + 1) (z : Phase)
    (hmild : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, s ≤ t → (∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0) → 0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + t * z.2 0 →
      IntervalIntegrable (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) volume s t ∧
      f t (z.1 + t * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) + ∫ r in s..t, Q (fun w => f r (z.1 + r * z.2 0, w)) z.2)
    (hgain : ∀ᵐ r ∂volume.restrict (Ioc a b), 0 < z.1 + r * z.2 0 →
      ang z.2 ^ p * Qplus (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 ≤
        (1 - η) * A * nu (fun w => f r (z.1 + r * z.2 0, w)) z.2 +
          ((A * Cp + K) * packetFlux η R B L z.2 (fun w => f r (z.1 + r * z.2 0, w)) + (ε * A + K)))
    (hflux : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) →
      (∫⁻ r in Icc s t, ENNReal.ofReal (packetFlux η R B L z.2 (fun w => f r (z.1 + r * z.2 0, w)))) ≤ ENNReal.ofReal U)
    (haσ : a ≤ σ) (hσe : σ ≤ e) (heb : e ≤ b) (hpos : ∀ r ∈ Ioo σ e, 0 < z.1 + r * z.2 0) (hσ0 : 0 ≤ z.1 + σ * z.2 0) (he0 : 0 ≤ z.1 + e * z.2 0)
    (hstart : ang z.2 ^ p * f σ (z.1 + σ * z.2 0, z.2) ≤ M) :
    ang z.2 ^ p * f e (z.1 + e * z.2 0, z.2) ≤ max M ((1 - η) * A) + (η / 4 * A + C₂) := by
  have hI : ∀ {r : ℝ}, r ∈ Icc σ e → r ∈ Icc 0 S := fun hr => ⟨ha.trans (haσ.trans hr.1), hr.2.trans (heb.trans hb)⟩
  have hx : ∀ r : ℝ, z.1 + σ * z.2 0 + (r - σ) * z.2 0 = z.1 + r * z.2 0 := fun r => by ring
  have hp0 : ∀ r ∈ Icc σ e, 0 ≤ z.1 + r * z.2 0 := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h]; exact hσ0
    rcases eq_or_lt_of_le hr.2 with h' | h'
    · rw [h']; exact he0
    · exact (hpos r ⟨h, h'⟩).le
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ e := by simp [ae_iff, measure_singleton]
  have h := growth_on_path (p := p) (η := η) (Cp := Cp) (R := R) (B := B) (L := L) (ε := ε) (K := K) (A := A) (M := M) (U := U) (D := 1) (C₂ := C₂)
    (t₀ := σ) (a := σ) (b := e) hCp hε hK hA hU le_rfl hσe (by linarith) hbudget hf.meas (fun s hs => hf.nonneg s (hI hs))
    ((z.1 + σ * z.2 0, z.2) : Phase)
    (by simp only [transport, hx]; rw [abs_of_nonneg (hf.nonneg σ (hI ⟨le_rfl, hσe⟩) _)]; exact hstart)
    (fun s hs => by
      simp only [hx, inv_one, one_mul]
      exact hmild σ (hI ⟨le_rfl, hσe⟩) s (hI hs) hs.1 (fun r hr => hpos r ⟨hr.1, hr.2.trans_le hs.2⟩) hσ0 (hp0 s hs))
    (by
      simp only [hx]
      exact hflux σ e haσ hσe heb fun r hr => by have := hp0 r hr; rwa [mul_comm] at this)
    (by
      simp only [hx]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc haσ heb) hgain, ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with r hr hre hrI
      exact hr (hpos r ⟨hrI.1, lt_of_le_of_ne hrI.2 hre⟩))
  simp only [transport, hx] at h
  rwa [abs_of_nonneg (hf.nonneg e (hI ⟨hσe, le_rfl⟩) _)] at h

set_option maxHeartbeats 1600000 in
/-- The parameters and the bound for one step. -/
theorem wall_step {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ → ∀ a b A M, 0 ≤ a → b ≤ S → b ≤ a + τ → 1 ≤ A → 0 ≤ M →
        (∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) → mirrorNorm p (f a) ≤ ENNReal.ofReal M →
          ∀ t ∈ Ioc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal ((1 - η / 2) * A + C₃ * M + C₂) := by
  obtain ⟨η, Cp, hη, hη', hCp, hZ⟩ := cited.gainLoss p hp
  obtain ⟨B, hB, ℓ, hℓ, C, hC, hgas⟩ := wall_gas hρ hθ h
  obtain ⟨d, hd, ε, hε, hbudget⟩ := budget_parameters hη hCp (le_refl 1)
  obtain ⟨R, hR, L, hL, hparam⟩ := packet_parameters hη hC hd
  obtain ⟨_, _, -, hshort⟩ := wall_collisions hp hρ hθ hh hℓ
  obtain ⟨δ, hδ, hcoll⟩ := hshort (d / 2) (by linarith)
  obtain ⟨K, hK, hgain⟩ := gain_packet_estimate (L := L) cited.carleman hp hη' hCp hZ hB hR (hC.trans hL) hε
  obtain ⟨C₂, hC₂, hbudget'⟩ := hbudget K hK
  obtain ⟨Kw, hKw, hKb⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  have hwall : 0 ≤ wallFlux ρ θ :=
    setIntegral_nonneg (measurableSet_lt measurable_const (by fun_prop)) fun v hv => mul_nonneg (le_of_lt hv) (maxwellian_pos hρ hθ 0 v).le
  obtain ⟨Cw, hCwd⟩ : ∃ Cw, Cw = Kw / wallFlux ρ θ := ⟨_, rfl⟩
  have hCw : 0 ≤ Cw := by rw [hCwd]; exact div_nonneg hKw.le hwall
  have hCwb : ∀ v, ang v ^ p * (maxwellian ρ 0 θ v / wallFlux ρ θ) ≤ Cw := fun v => by
    rw [hCwd, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (hKb v) hwall
  obtain ⟨τ, hτ, Ch, hCh, hhit⟩ := wall_hit hp hρ hθ hh (ε := η / (4 * (Cw + 1))) (by positivity)
  have hCwε : Cw * (η / (4 * (Cw + 1))) ≤ η / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨η, ⟨hη, hη'⟩, min δ τ, ⟨lt_min hδ.1 hτ.1, (min_le_right _ _).trans hτ.2⟩, 2 * C₂, by linarith, 1 + Cw * Ch,
    le_add_of_nonneg_right (mul_nonneg hCw hCh), ?_⟩
  intro α P S f f₀ hα hclass a b A M ha hb hlen hA hM hbd hbM
  have hf := hclass.sol
  have hA0 : 0 ≤ A := by linarith
  have hlenδ : b ≤ a + δ := hlen.trans (by linarith [min_le_left δ τ])
  have hlenτ : b ≤ a + τ := hlen.trans (by linarith [min_le_right δ τ])
  have hlen1 : b ≤ a + 1 := by linarith [hτ.2]
  have hU : 0 ≤ (1 + 3) * d := by positivity
  have hgasS : ∀ s ∈ Icc 0 S, _ := fun s hs =>
    hgas (f s) (hf.meas.comp (measurable_prodMk_left (x := s))) (hf.nonneg s hs) (wall_entropy_le hp hρ hθ hα hclass s hs)
  have himb : ∀ s t x u, a ≤ s → s ≤ t → t ≤ b → (∀ r ∈ Icc s t, 0 ≤ x + u * r) → stripImbalance ℓ 0 f s t x u ≤ ENNReal.ofReal d := by
    intro s t x u hs hst ht hpath
    refine (imbalance_le_coll hf.meas fun r hr => hf.nonneg r ⟨ha.trans (hs.trans hr.1), hr.2.trans (ht.trans hb)⟩).trans ?_
    have h1 := hcoll α P S f f₀ hα hclass s t x u (ha.trans hs) hst (ht.trans hb) (by linarith) hpath
    calc 2 * stripColl ℓ 0 f s t x u ≤ 2 * ENNReal.ofReal (d / 2) := by gcongr
      _ = ENNReal.ofReal d := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  have hfluxS := fun (z : Phase) (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hpath : ∀ r ∈ Icc s t, 0 ≤ z.1 + z.2 0 * r) =>
    wall_packet_flux (η := η) (R := R) (B := B) (L := L) hp hρ hθ hℓ hC hd hparam hf ha hb hlen1
      (fun s hs => (hgasS s hs).1) (fun s hs => (hgasS s hs).2 L hL) himb z hs hst ht hpath
  have hgainS := wall_gain_paths hA0 hf ha hb hbd (hgain A hA0)
  have hstart : ∀ᵐ z : Phase ∂volume, 0 < z.1 + a * z.2 0 → ang z.2 ^ p * |f a (z.1 + a * z.2 0, z.2)| ≤ M :=
    (transport_mp a).quasiMeasurePreserving.ae (norm_ae hM hbM)
  have hnowall : ∀ᵐ z : Phase ∂volume, z.1 + a * z.2 0 ≠ 0 :=
    (transport_mp a).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ae_space_ne)
  -- the law at the wall and the flux at the time of the contact
  have hlaw : ∀ᵐ k : ℝ × Vec3 ∂volume, k.1 ∈ Ioc a b → 0 < k.2 0 →
      f k.1 (0, k.2) = (1 - α) * f k.1 (0, mirrorV k.2) + α * (maxwellian ρ 0 θ k.2 / wallFlux ρ θ) * hitFlux (fun w => f k.1 (0, w)) ∧
        hitFlux (fun w => f k.1 (0, w)) ≤ η / (4 * (Cw + 1)) * A + Ch * M := by
    have hfm : Measurable fun k : ℝ × Vec3 => f k.1 (0, k.2) := at_meas hf.meas measurable_fst measurable_const measurable_snd
    have hfr : Measurable fun k : ℝ × Vec3 => f k.1 (0, mirrorV k.2) :=
      at_meas hf.meas measurable_fst measurable_const (reflect_mp.measurable.comp measurable_snd)
    have hmax : Measurable fun k : ℝ × Vec3 => maxwellian ρ 0 θ k.2 := by unfold maxwellian; fun_prop
    have hhf : Measurable fun k : ℝ × Vec3 => hitFlux (fun w => f k.1 (0, w)) := (hitFlux_meas hf.meas).comp measurable_fst
    have hset : MeasurableSet {k : ℝ × Vec3 | k.1 ∈ Ioc a b → 0 < k.2 0 →
        f k.1 (0, k.2) = (1 - α) * f k.1 (0, mirrorV k.2) + α * (maxwellian ρ 0 θ k.2 / wallFlux ρ θ) * hitFlux (fun w => f k.1 (0, w)) ∧
          hitFlux (fun w => f k.1 (0, w)) ≤ η / (4 * (Cw + 1)) * A + Ch * M} := by
      refine MeasurableSet.imp (measurable_fst measurableSet_Ioc) (MeasurableSet.imp (measurableSet_lt measurable_const (by fun_prop)) ?_)
      have e1 := measurableSet_eq_fun hfm ((measurable_const (a := 1 - α)).mul hfr |>.add (((measurable_const (a := α)).mul (hmax.div_const (wallFlux ρ θ))).mul hhf))
      have e2 := measurableSet_le hhf (measurable_const (a := η / (4 * (Cw + 1)) * A + Ch * M))
      exact e1.inter e2
    refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
    filter_upwards [hf.wall, hhit α P S f f₀ hα hclass a b A M ha hb hlenτ hA hM hbd hbM] with t h1 h2
    by_cases ht : t ∈ Ioc a b
    · filter_upwards [h1 ⟨ha.trans ht.1.le, ht.2.trans hb⟩ (ha.trans_lt ht.1)] with v hv _ hv0
      exact ⟨hv hv0, h2 ht⟩
    · exact Eventually.of_forall fun v h0 => absurd h0 ht
  have hmain : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Ioc a b, 0 < z.1 + t * z.2 0 →
      ang z.2 ^ p * f t (z.1 + t * z.2 0, z.2) ≤ (1 - η / 2) * A + (1 + Cw * Ch) * M + 2 * C₂ := by
    filter_upwards [hf.mild, hgainS, hstart, hnowall, ae_reflect hf.mild, ae_reflect hgainS, ae_reflect hstart,
      ae_path_of_time (A := fun t v => t ∈ Ioc a b → 0 < v 0 →
        f t (0, v) = (1 - α) * f t (0, mirrorV v) + α * (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux (fun w => f t (0, w)) ∧
          hitFlux (fun w => f t (0, w)) ≤ η / (4 * (Cw + 1)) * A + Ch * M) hlaw]
      with z hz hzg hzs hzn hr hrg hrs hzl t ht ht0
    beta_reduce at hzl
    have hCM : 0 ≤ Cw * Ch * M := by positivity
    have hηA : 0 ≤ η * A := mul_nonneg hη.le hA0
    have hηA' : 0 ≤ (1 - η) * A := mul_nonneg (by linarith) hA0
    have haS : a ∈ Icc 0 S := ⟨ha, ht.1.le.trans (ht.2.trans hb)⟩
    rcases lt_or_gt_of_ne hzn with hneg | hpos
    swap
    · -- the path is above the wall since the time `a`
      have hin : ∀ r ∈ Ioo a t, 0 < z.1 + r * z.2 0 := fun r hr' => by
        rcases le_total 0 (z.2 0) with h1 | h1
        · nlinarith [mul_nonneg (sub_nonneg.2 hr'.1.le) h1]
        · nlinarith [mul_nonneg (sub_nonneg.2 hr'.2.le) (neg_nonneg.2 h1)]
      have h1 := hzs hpos
      rw [abs_of_nonneg (hf.nonneg a haS _)] at h1
      have h2 := wall_piece hCp hε hK hA0 hU (hbudget' A hA0) hf ha hb hlen1 z hz hzg (hfluxS z) le_rfl ht.1.le ht.2 hin hpos.le ht0.le h1
      have h3 : max M ((1 - η) * A) ≤ M + (1 - η) * A := max_le (by linarith) (by linarith)
      nlinarith
    · -- the path meets the wall at the time `c`
      have hv0 : 0 < z.2 0 := by
        by_contra h1
        nlinarith [mul_nonneg (sub_nonneg.2 ht.1.le) (neg_nonneg.2 (not_lt.1 h1))]
      obtain ⟨c, hc⟩ : ∃ c, c = -z.1 / z.2 0 := ⟨_, rfl⟩
      have hc0 : z.1 + c * z.2 0 = 0 := by rw [hc]; field_simp; ring
      have hac : a < c := by by_contra h1; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h1)) hv0.le]
      have hct : c < t := by by_contra h1; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h1)) hv0.le]
      have hcS : c ∈ Icc 0 S := ⟨ha.trans hac.le, hct.le.trans (ht.2.trans hb)⟩
      have hR0 : mirrorV z.2 0 = -z.2 0 := reflect_first z.2
      have hrx : ∀ r : ℝ, -z.1 + r * mirrorV z.2 0 = (c - r) * z.2 0 := fun r => by rw [hR0]; linear_combination -hc0
      -- the piece before the contact
      have h1 := hrs (by simp only [hrx]; exact mul_pos (sub_pos.2 hac) hv0)
      rw [abs_of_nonneg (hf.nonneg a haS _)] at h1
      have h2 := wall_piece hCp hε hK hA0 hU (hbudget' A hA0) hf ha hb hlen1 (-z.1, mirrorV z.2) hr hrg (hfluxS (-z.1, mirrorV z.2)) le_rfl hac.le (hct.le.trans ht.2)
        (fun r hr' => by simp only [hrx]; exact mul_pos (sub_pos.2 hr'.2) hv0) (by simp only [hrx]; exact (mul_pos (sub_pos.2 hac) hv0).le)
        (by simp only [hrx]; simp) h1
      simp only [hrx, sub_self, zero_mul, reflect_ang] at h2
      -- the contact
      obtain ⟨h3, h4⟩ := hzl (by rw [← hc]; exact ⟨hac, hct.le.trans ht.2⟩) hv0
      rw [← hc] at h3 h4
      have hj0 : 0 ≤ hitFlux (fun w => f c (0, w)) := hitFlux_nonneg fun w => hf.nonneg c hcS _
      obtain ⟨T, hT⟩ : ∃ T, T = (1 + Cw * Ch) * M + (1 - η) * A + (η / 4 * A + C₂) := ⟨_, rfl⟩
      have h5 : ang z.2 ^ p * f c (0, mirrorV z.2) ≤ T := by
        have : max M ((1 - η) * A) ≤ M + (1 - η) * A := max_le (by linarith) (by linarith)
        rw [hT]; linarith
      have h6 : ang z.2 ^ p * (maxwellian ρ 0 θ z.2 / wallFlux ρ θ) * hitFlux (fun w => f c (0, w)) ≤ T := by
        calc _ ≤ Cw * (η / (4 * (Cw + 1)) * A + Ch * M) := mul_le_mul (hCwb z.2) h4 hj0 hCw
          _ = Cw * (η / (4 * (Cw + 1))) * A + Cw * Ch * M := by ring
          _ ≤ η / 4 * A + Cw * Ch * M := by gcongr
          _ ≤ T := by rw [hT]; linarith
      have h7 : ang z.2 ^ p * f c (z.1 + c * z.2 0, z.2) ≤ T := by
        rw [hc0, h3]
        calc _ = (1 - α) * (ang z.2 ^ p * f c (0, mirrorV z.2)) +
              α * (ang z.2 ^ p * (maxwellian ρ 0 θ z.2 / wallFlux ρ θ) * hitFlux (fun w => f c (0, w))) := by ring
          _ ≤ (1 - α) * T + α * T := add_le_add (mul_le_mul_of_nonneg_left h5 (by linarith [hα.2])) (mul_le_mul_of_nonneg_left h6 hα.1)
          _ = T := by ring
      -- the piece after the contact
      have h8 := wall_piece hCp hε hK hA0 hU (hbudget' A hA0) hf ha hb hlen1 z hz hzg (hfluxS z) hac.le hct.le ht.2
        (fun r hr' => by nlinarith [mul_pos (sub_pos.2 hr'.1) hv0]) hc0.ge ht0.le h7
      have h9 : max T ((1 - η) * A) ≤ T := max_le le_rfl (by
        have h10 : 0 ≤ Cw * Ch * M + M := by linarith
        rw [hT]; linarith)
      rw [hT] at h8 h9
      linarith
  intro t ht
  refine norm_le_of_ae ?_
  filter_upwards [(transport_mp (-t)).quasiMeasurePreserving.ae hmain] with z hz hz0
  have he : z.1 + -t * z.2 0 + t * z.2 0 = z.1 := by ring
  have h1 := hz t ht (by simp only [transport, he]; exact hz0)
  simp only [transport, he] at h1
  rw [abs_of_nonneg (hf.nonneg t ⟨ha.trans ht.1.le, ht.2.trans hb⟩ _)]
  exact h1

/-- **The growth in short times.** -/
theorem wall_growth_short {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ Γ ≥ (1 : ℝ), ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ →
      ∀ a t, 0 ≤ a → a ≤ t → t ≤ S → t ≤ a + τ → mirrorNorm p (f t) ≤ ENNReal.ofReal Γ * (mirrorNorm p (f a) + 1) := by
  obtain ⟨η, hη, τ, hτ, C₂, hC₂, C₃, hC₃, hstep⟩ := wall_step hp hρ hθ hh
  have hη0 := hη.1
  have hΓ : 0 ≤ 2 / η * (C₃ + C₂) := by positivity
  refine ⟨τ, hτ, 1 + 2 / η * (C₃ + C₂), by linarith, ?_⟩
  intro α P S f f₀ hα hf a b ha hab hb hlen
  obtain ⟨W, hW⟩ := hf.sol.bounded b ⟨ha.trans hab, hb⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ≥0∞, U = ⨆ r ∈ Icc a b, mirrorNorm p (f r) := ⟨_, rfl⟩
  have hUt : U ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := W)) ?_
    rw [hU]; exact iSup₂_le fun r hr => hW r ⟨ha.trans hr.1, hr.2⟩
  have hrU : ∀ r ∈ Icc a b, mirrorNorm p (f r) ≤ U := fun r hr => by
    rw [hU]; exact le_iSup₂ (f := fun r (_ : r ∈ Icc a b) => mirrorNorm p (f r)) r hr
  obtain ⟨A, hA⟩ : ∃ A, A = max 1 U.toReal := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (mirrorNorm p (f a)).toReal := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact le_max_left _ _
  have hM0 : 0 ≤ M := by rw [hM]; exact ENNReal.toReal_nonneg
  have hMe : mirrorNorm p (f a) = ENNReal.ofReal M := by
    rw [hM, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hUt (hrU a ⟨le_rfl, hab⟩))]
  have hUA : U ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal hUt, hA]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hC₃M : 0 ≤ C₃ * M := by positivity
  have hX : 0 ≤ (1 - η / 2) * A + C₃ * M + C₂ := by nlinarith [hη.2]
  have hUX : U ≤ ENNReal.ofReal ((1 - η / 2) * A + C₃ * M + C₂) := by
    rw [hU]
    refine iSup₂_le fun r hr => ?_
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h, hMe]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [hη.2, mul_nonneg (sub_nonneg.2 hC₃) hM0]
    · exact hstep α P S f f₀ hα hf a b A M ha hb hlen hA1 hM0 (fun t ht => (hrU t ht).trans hUA) hMe.le r ⟨h, hr.2⟩
  have hUr : U.toReal ≤ (1 - η / 2) * A + C₃ * M + C₂ := ENNReal.toReal_le_of_le_ofReal hX hUX
  have hfinal : A ≤ (1 + 2 / η * (C₃ + C₂)) * (M + 1) := by
    have h1 : 0 ≤ 2 / η * (C₃ + C₂) * M := mul_nonneg hΓ hM0
    rcases le_total U.toReal 1 with h2 | h2
    · rw [hA, max_eq_left h2]; nlinarith
    · have h3 : A = U.toReal := by rw [hA, max_eq_right h2]
      rw [← h3] at hUr
      have h4 : A ≤ 2 / η * (C₃ * M + C₂) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη0]; linarith
      have h5 : 2 / η * (C₃ * M + C₂) ≤ 2 / η * ((C₃ + C₂) * (M + 1)) := by
        have h6 : 0 ≤ 2 / η := by positivity
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hC₂ hM0]) h6
      nlinarith
  calc mirrorNorm p (f b) ≤ ENNReal.ofReal A := (hrU b ⟨hab, le_rfl⟩).trans hUA
    _ ≤ ENNReal.ofReal ((1 + 2 / η * (C₃ + C₂)) * (M + 1)) := ENNReal.ofReal_le_ofReal hfinal
    _ = _ := by rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add hM0 zero_le_one, ENNReal.ofReal_one, hMe]

end DiffusionWaves
