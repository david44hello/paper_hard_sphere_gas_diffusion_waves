-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Collisions

public import DiffusionWaves.Wall.LocalExistence
public import DiffusionWaves.Wall.Restart
public import DiffusionWaves.Wall.Glue

public import DiffusionWaves.Wall.Growth

public import DiffusionWaves.Wall.UniformBoundAuxFree

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

private lemma ub_restrict {p α ρ θ P h S : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) :
    InClass p α ρ θ P h (Icc 0 S) f f₀ := by
  refine ⟨?_, hf.norm, hf.ent⟩
  refine
    { meas := hf.sol.meas
      nonneg := fun t ht => hf.sol.nonneg t ht.1
      bounded := fun t ht => hf.sol.bounded t ht.1
      init := hf.sol.init
      mild := ?_
      wall := ?_ }
  · filter_upwards [hf.sol.mild] with z hz
    intro s hs t ht
    exact hz s hs.1 t ht.1
  · filter_upwards [hf.sol.wall] with t ht
    intro hmem
    exact ht hmem.1

private lemma ub_norm_initial {p α ρ θ P h : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) :
    mirrorNorm p (f 0) = mirrorNorm p f₀ := by
  unfold mirrorNorm
  apply Filter.limsup_congr
  filter_upwards [hf.sol.init] with z hz
  simp only [hz]

private lemma ub_ent_initial {p α ρ θ P h : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) :
    mirrorEnt (f 0) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
  refine le_trans (le_of_eq ?_) hf.ent
  unfold mirrorEnt
  apply lintegral_congr_ae
  filter_upwards [hf.sol.init] with z hz
  simp only [hz]

private lemma ub_norm_finite {p α ρ θ P h : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) {t : ℝ} (ht : 0 ≤ t) :
    mirrorNorm p (f t) ≠ ⊤ := by
  obtain ⟨W, hW⟩ := hf.sol.bounded t ht
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW t ⟨ht, le_rfl⟩)

private lemma ub_real_le {x : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (hx : x ≤ ENNReal.ofReal b) : x.toReal ≤ b := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rwa [ENNReal.toReal_ofReal hb] at h

private lemma ub_ofReal_le {x : ℝ≥0∞} {b : ℝ} (hx : x ≠ ⊤)
    (h : x.toReal ≤ b) : x ≤ ENNReal.ofReal b := by
  exact (ENNReal.ofReal_toReal hx).symm.le.trans (ENNReal.ofReal_le_ofReal h)

private noncomputable def ubEnt (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  (mirrorEnt (f t) (eqGas ρ 0 θ)).toReal

private noncomputable def ubNorm (p : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  (mirrorNorm p (f t)).toReal

private lemma ub_entropy_drop {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {α P h : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hf : InClass p α ρ θ P h (Ici 0) f f₀)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ubEnt ρ θ f t ≤ ubEnt ρ θ f a ∧
      ∀ δ : ℝ, ubEnt ρ θ f a ≤ ubEnt ρ θ f t + δ →
        wallProd f a t ≤ ENNReal.ofReal δ := by
  have hs : IsWallSolution p α ρ θ (Icc 0 t) f f₀ :=
    (ub_restrict (S := t) hf).sol
  have h0 := wall_entropy hp hρ hθ hα hs (a := 0) le_rfl ha hat
  have hEa : mirrorEnt (f a) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    exact (le_add_of_nonneg_right (show 0 ≤ wallProd f 0 a from bot_le)).trans
      (h0.trans (ub_ent_initial hf))
  have hfin : mirrorEnt (f a) (eqGas ρ 0 θ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEa
  have hdrop := wall_entropy hp hρ hθ hα hs ha hat le_rfl
  have hsumfin := ne_top_of_le_ne_top hfin hdrop
  obtain ⟨htfin, hdFin⟩ := ENNReal.add_ne_top.mp hsumfin
  have hreal := ENNReal.toReal_mono hfin hdrop
  rw [ENNReal.toReal_add htfin hdFin] at hreal
  unfold ubEnt
  constructor
  · exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hreal
  · intro δ hδ
    apply ub_ofReal_le hdFin
    linarith

private lemma ub_mirror_zero (v : Vec3) : mirrorV v 0 = -v 0 := by
  simp [mirrorV, e1, PiLp.sub_apply, PiLp.smul_apply, stdBasis_apply]; ring

private lemma ub_mirror_ang (v : Vec3) : ang (mirrorV v) = ang v := by
  have hnorm : ‖mirrorV v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec3, norm_sq_vec3]
    simp [mirrorV, e1, PiLp.sub_apply, PiLp.smul_apply, stdBasis_apply]; ring
  have hsq : ang (mirrorV v) ^ 2 = ang v ^ 2 := by
    rw [ang_sq, ang_sq, hnorm]
  have hmul : (ang (mirrorV v) - ang v) * (ang (mirrorV v) + ang v) = 0 := by
    nlinarith only [hsq]
  have hpos : 0 < ang (mirrorV v) + ang v := add_pos (ang_pos _) (ang_pos _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')

/-- The last crossing of a level before the final time. -/
private lemma ub_last_crossing {s t R : ℝ} {Y : ℝ → ℝ}
    (hy : ContinuousOn Y (Icc s t))
    (hlo : ∃ r ∈ Icc s t, Y r < R) (hhi : R < Y t) :
    ∃ u ∈ Icc s t, Y u = R ∧ ∀ r ∈ Icc u t, R ≤ Y r := by
  let g : Icc s t → ℝ := fun r => Y r
  have hg : Continuous g := hy.domRestrict
  let Z : Set (Icc s t) := g ⁻¹' {R}
  have hZ : IsCompact Z := by
    exact (isClosed_singleton.preimage hg).isCompact
  have cross : ∀ r ∈ Icc s t, Y r < R →
      ∃ w : Icc s t, w ∈ Z ∧ r < (w : ℝ) := by
    intro r hr hlow
    have hcont : ContinuousOn Y (Icc r t) :=
      hy.mono (Icc_subset_Icc hr.1 le_rfl)
    have him : R ∈ Y '' Icc r t :=
      intermediate_value_Icc hr.2 hcont ⟨hlow.le, hhi.le⟩
    obtain ⟨w, hw, hwr⟩ := him
    have hlt : r < w := by
      refine lt_of_le_of_ne hw.1 ?_
      intro heq
      subst w
      exact hlow.ne hwr
    exact ⟨⟨w, hr.1.trans hw.1, hw.2⟩, hwr, hlt⟩
  obtain ⟨r, hr, hlow⟩ := hlo
  obtain ⟨w, hw, _⟩ := cross r hr hlow
  have hne : Z.Nonempty := ⟨w, hw⟩
  obtain ⟨u, hu, hmax⟩ := hZ.exists_isMaxOn hne
    (continuous_subtypeVal.continuousOn)
  refine ⟨u, u.property, hu, ?_⟩
  intro q hq
  by_contra h
  have hq' : q ∈ Icc s t := ⟨u.property.1.trans hq.1, hq.2⟩
  obtain ⟨v, hv, hqv⟩ := cross q hq' (lt_of_not_ge h)
  have hvu : (v : ℝ) ≤ (u : ℝ) := hmax hv
  exact (not_lt.mpr (hvu.trans hq.1)) hqv

private lemma ub_leg_level {a b B E s t c : ℝ} {X Y n : ℝ → ℝ}
    (hleg : ubLeg a b B E X Y n)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hxs : 0 ≤ X s) (hxt : 0 ≤ X t)
    (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hstart : Y s ≤ B + c ∨
      ((b - a) / 2 ≤ t - s ∧ Y s ≤ B + c + c)) :
    Y t ≤ B + c + E := by
  obtain ⟨hy, hest⟩ := hleg s t has hst htb hxs hxt
  by_cases ht : Y t ≤ B + c
  · linarith
  have ht' : B + c < Y t := lt_of_not_ge ht
  by_cases hall : ∀ r ∈ Icc s t, B + c ≤ Y r
  · obtain ⟨hN, hlarge, hgain⟩ := hest s ⟨le_rfl, hst⟩
    have hq := hgain c hc hall
    rcases hstart with hinit | ⟨hlen, hinit⟩
    · have hprod := mul_nonneg hc hN
      linarith
    · have hprod := mul_le_mul_of_nonneg_left (hlarge hlen) hc
      linarith
  · have hlo : ∃ r ∈ Icc s t, Y r < B + c := by
      by_contra hn
      apply hall
      intro r hr
      exact le_of_not_gt fun h => hn ⟨r, hr, h⟩
    obtain ⟨u, hu, heq, habove⟩ := ub_last_crossing hy hlo ht'
    obtain ⟨hN, _, hgain⟩ := hest u hu
    have hq := hgain c hc habove
    have hprod := mul_nonneg hc hN
    linarith

/-- A long piece halves the excess. A short piece costs only the error. -/
private lemma ub_leg_compare {a b B E s t Z : ℝ} {X Y n : ℝ → ℝ}
    (hleg : ubLeg a b B E X Y n)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hxs : 0 ≤ X s) (hxt : 0 ≤ X t)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hstart : Y s ≤ B + Z) :
    Y t ≤ B + Z + E ∧
      ((b - a) / 2 ≤ t - s → Y t ≤ B + Z / 2 + E) := by
  constructor
  · exact ub_leg_level hleg has hst htb hxs hxt hE hZ (Or.inl hstart)
  · intro hlen
    apply ub_leg_level hleg has hst htb hxs hxt hE (show 0 ≤ Z / 2 by linarith)
    exact Or.inr ⟨hlen, by linarith⟩

private lemma ub_wall_mix {p α ρ θ r H : ℝ} {v : Vec3}
    {f : ℝ → Phase → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1)
    (heq : f r (0, v) =
      (1 - α) * f r (0, mirrorV v) + α * ubDiffuse ρ θ f r v)
    (hin : ang (mirrorV v) ^ p * f r (0, mirrorV v) ≤ H)
    (hd : ang v ^ p * ubDiffuse ρ θ f r v ≤ H) :
    ang v ^ p * f r (0, v) ≤ H := by
  rw [ub_mirror_ang] at hin
  calc
    ang v ^ p * f r (0, v) =
        (1 - α) * (ang v ^ p * f r (0, mirrorV v)) +
          α * (ang v ^ p * ubDiffuse ρ θ f r v) := by
            rw [heq]
            ring
    _ ≤ (1 - α) * H + α * H :=
      add_le_add (mul_le_mul_of_nonneg_left hin (sub_nonneg.mpr hα.2))
        (mul_le_mul_of_nonneg_left hd hα.1)
    _ = H := by ring

private lemma ub_reflected_position (b x r : ℝ) (v : Vec3) :
    ubX b (-x) (mirrorV v) r = -ubX b x v r := by
  unfold ubX
  rw [ub_mirror_zero]
  ring

private lemma ub_contact {a b x : ℝ} {v : Vec3}
    (hx : 0 < x) (ha : ubX b x v a < 0) (hab : a ≤ b) :
    0 < v 0 ∧ ∃ r ∈ Icc a b, ubX b x v r = 0 := by
  have hv : 0 < v 0 := by
    by_contra hn
    have hv' : v 0 ≤ 0 := le_of_not_gt hn
    have hmul := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) hv'
    unfold ubX at ha
    linarith
  have hb : 0 < ubX b x v b := by
    simpa [ubX] using hx
  have hcont : ContinuousOn (ubX b x v) (Icc a b) := by
    unfold ubX
    fun_prop
  have hi : (0 : ℝ) ∈ ubX b x v '' Icc a b :=
    intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
  obtain ⟨r, hr, heq⟩ := hi
  exact ⟨hv, r, hr, heq⟩

/-- A path has at most one reflection. One of its pieces is long. -/
private lemma ub_join_pieces {p α ρ θ a b M η K x : ℝ} {v : Vec3}
    {f : ℝ → Phase → ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hx : 0 < x)
    (hM : 1 ≤ M) (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hK : 1 ≤ K)
    (hd : ubRayEstimates p α ρ θ a b M η K x v f)
    (hr : ubRayEstimates p α ρ θ a b M η K (-x) (mirrorV v) f) :
    ang v ^ p * f b (x, v) ≤
      (1 - η) * M + η * M / 2 + 2 * (η * M / 8 + K) := by
  let B := (1 - η) * M
  let Z := η * M
  let E := η * M / 8 + K
  have hM0 : 0 ≤ M := by linarith
  have hZ : 0 ≤ Z := mul_nonneg hη.1.le hM0
  have hE : 0 ≤ E := by
    change 0 ≤ Z / 8 + K
    linarith
  have hBZ : B + Z = M := by
    dsimp [B, Z]
    ring
  have hdiff : M / 2 + K ≤ B + E := by
    have hhalf := mul_le_mul_of_nonneg_right hη.2.le hM0
    dsimp [B, E]
    nlinarith only [hhalf, hM0]
  have hxb : 0 ≤ ubX b x v b := by
    simpa [ubX] using hx.le
  have hfinal : ubY p b x v f b ≤ B + Z / 2 + 2 * E := by
    by_cases hxa : 0 ≤ ubX b x v a
    · have hstart : ubY p b x v f a ≤ B + Z := by
        rw [hBZ]
        exact hd.1 hxa
      have hpiece := ub_leg_compare hd.2.2 le_rfl hab le_rfl hxa hxb hE hZ hstart
      have hlong := hpiece.2 (by linarith)
      change ubY p b x v f b ≤ B + Z / 2 + E at hlong
      linarith
    · have hneg : ubX b x v a < 0 := lt_of_not_ge hxa
      obtain ⟨hv, r, hrab, hxr⟩ := ub_contact hx hneg hab
      have hxra : 0 ≤ ubX b (-x) (mirrorV v) a := by
        rw [ub_reflected_position]
        linarith
      have hxrr : ubX b (-x) (mirrorV v) r = 0 := by
        rw [ub_reflected_position, hxr, neg_zero]
      have hstart : ubY p b (-x) (mirrorV v) f a ≤ B + Z := by
        rw [hBZ]
        exact hr.1 hxra
      have hpre := ub_leg_compare hr.2.2 le_rfl hrab.1 hrab.2 hxra
        hxrr.ge hE hZ hstart
      obtain ⟨hwall, hsource⟩ := hd.2.1 r hrab hxr hv
      have hmix : ∀ c ≥ (0 : ℝ),
          ubY p b (-x) (mirrorV v) f r ≤ B + c + E →
          ubY p b x v f r ≤ B + c + E := by
        intro c hc hin
        unfold ubY at hin ⊢
        rw [hxrr] at hin
        rw [hxr]
        apply ub_wall_mix hα hwall hin
        exact hsource.trans (by linarith)
      by_cases hlong : (b - a) / 2 ≤ r - a
      · have hbefore : ubY p b (-x) (mirrorV v) f r ≤ B + Z / 2 + E :=
          hpre.2 hlong
        have hafter := hmix (Z / 2) (by linarith) hbefore
        have hinit : ubY p b x v f r ≤ B + (Z / 2 + E) := by
          linarith
        have hpost := ub_leg_compare hd.2.2 hrab.1 hrab.2 le_rfl
          hxr.ge hxb hE (show 0 ≤ Z / 2 + E by linarith) hinit
        have hh : ubY p b x v f b ≤ B + (Z / 2 + E) + E := hpost.1
        linarith
      · have hlen : (b - a) / 2 ≤ b - r := by linarith
        have hbefore : ubY p b (-x) (mirrorV v) f r ≤ B + Z + E := hpre.1
        have hafter := hmix Z hZ hbefore
        have hinit : ubY p b x v f r ≤ B + (Z + E) := by
          linarith
        have hpost := ub_leg_compare hd.2.2 hrab.1 hrab.2 le_rfl
          hxr.ge hxb hE (show 0 ≤ Z + E by linarith) hinit
        have hh : ubY p b x v f b ≤ B + (Z + E) / 2 + E := hpost.2 hlen
        linarith
  simpa only [ubY, ubX, sub_self, zero_mul, add_zero, B, Z, E] using hfinal

private lemma ub_threshold {η K U : ℝ} (hη : 0 < η)
    (hU : max 1 ((8 * K + 4) / η) ≤ U) :
    (1 - η) * (U + 1) + η * (U + 1) / 2 +
      2 * (η * (U + 1) / 8 + K) ≤ U := by
  have h : (8 * K + 4) / η ≤ U := (le_max_right _ _).trans hU
  have h' := (div_le_iff₀ hη).mp h
  nlinarith only [h', hη]

/-- On a window with small collision imbalance, a sufficiently large
upper bound for the norm improves by one at the last time. -/
private lemma ub_strip_decrement {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ L > (0 : ℝ), ∃ ℓ ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ →
        L ≤ S → ubSmallStrips ℓ L ε S f →
        ∀ U ≥ A, (∀ r ∈ Icc (S - L) S, mirrorNorm p (f r) ≤ ENNReal.ofReal (U + 1)) →
          ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
            ang z.2 ^ p * |f S z| ≤ U := by
  obtain ⟨L, hL, ℓ, hℓ, ε, hε, η, hη, K, hK, hfree⟩ :=
    ub_free_estimates hp hρ hθ hh
  let A := max 1 ((8 * K + 4) / η)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨L, hL, ℓ, hℓ, ε, hε, A, hA, ?_⟩
  intro α P S f f₀ hα hf hS hstrips U hU hnorm
  have hM : 1 ≤ U + 1 := by linarith
  have hest := hfree α P S f f₀ hα hf hS hstrips (U + 1) hM hnorm
  have hmeas : MeasurableSet aboveMirror := by
    unfold aboveMirror
    exact measurableSet_lt measurable_const measurable_fst
  have hpos : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), 0 < z.1 :=
    ae_restrict_mem hmeas
  filter_upwards [hpos, hest false, hest true] with z hz hd hr
  have hd' : ubRayEstimates p α ρ θ (S - L / 2) S (U + 1) η K
      z.1 z.2 f := by
    simpa only [Bool.false_eq_true, ite_false] using hd
  have hr' : ubRayEstimates p α ρ θ (S - L / 2) S (U + 1) η K
      (-z.1) (mirrorV z.2) f := by
    simpa only [ite_true] using hr
  have hpoint := ub_join_pieces hα (show S - L / 2 ≤ S by linarith)
    hz hM hη hK hd' hr'
  have hnonneg := hf.sol.nonneg S ⟨by linarith, le_rfl⟩ z
  rw [abs_of_nonneg hnonneg]
  exact hpoint.trans (ub_threshold hη.1 hU)

private lemma ub_small_parameter {C L ε : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ENNReal.ofReal C *
      (ENNReal.ofReal (1 + L) * ENNReal.ofReal δ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ε := by
  let δ := (ε / C) ^ 2 / (1 + L)
  have hL' : 0 < 1 + L := by linarith
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ, ?_⟩
  have hmul : (1 + L) * δ = (ε / C) ^ 2 := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ hL'.ne']
  have hcancel : C * (ε / C) = ε := by
    rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  rw [← ENNReal.ofReal_mul hL'.le, hmul,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (ε / C))
      (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_nonneg hε.le hC.le),
    ← ENNReal.ofReal_mul hC.le, hcancel]

/-- Small entropy production controls all the shorter strips in the window. -/
private lemma ub_window {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ L > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ (α P S : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Icc 0 S) f f₀ →
        L ≤ S → wallProd f (S - L) S ≤ ENNReal.ofReal δ →
        ∀ U ≥ A, (∀ r ∈ Icc (S - L) S, mirrorNorm p (f r) ≤ ENNReal.ofReal (U + 1)) →
          mirrorNorm p (f S) ≤ ENNReal.ofReal U := by
  obtain ⟨L, hL, ℓ, hℓ, ε, hε, A, hA, hdec⟩ :=
    ub_strip_decrement hp hρ hθ hh
  obtain ⟨C, hC, hcoll, _⟩ := wall_collisions hp hρ hθ hh hℓ
  obtain ⟨δ, hδ, hsmall⟩ :=
    ub_small_parameter (show 0 < C by linarith) hL hε
  refine ⟨L, hL, δ, hδ, A, hA, ?_⟩
  intro α P S f f₀ hα hf hS hprod U hU hnorm
  have hstrips : ubSmallStrips ℓ L ε S f := by
    intro s t a b hs hst ht hpath
    have hs0 : 0 ≤ s := by linarith
    have hk := ((hcoll α P S f f₀ hα hf s t hs0 hst ht).2 a b hpath).2
    have hd : wallProd f s t ≤ ENNReal.ofReal δ := by
      refine le_trans ?_ hprod
      unfold wallProd
      exact lintegral_mono_set (Icc_subset_Icc hs ht)
    have hlen : ENNReal.ofReal (1 + (t - s)) ≤ ENNReal.ofReal (1 + L) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    refine hk.trans (le_trans ?_ hsmall)
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ENNReal.ofReal C from bot_le)
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact mul_le_mul hlen hd bot_le bot_le
  have hpoint := hdec α P S f f₀ hα hf hS hstrips U hU hnorm
  change sInf {x : ℝ≥0∞ | ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
    ENNReal.ofReal (ang z.2 ^ p * |f S z|) ≤ x} ≤ ENNReal.ofReal U
  apply sInf_le
  change ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
    ENNReal.ofReal (ang z.2 ^ p * |f S z|) ≤ ENNReal.ofReal U
  filter_upwards [hpoint] with z hz
  exact ENNReal.ofReal_le_ofReal hz

private structure UBControl (m e : ℝ → ℝ) (G L δ A : ℝ) : Prop where
  bounded : ∀ t ≥ 0, ∃ U : ℝ, ∀ s ∈ Icc 0 t, m s ≤ U
  ent_nonneg : ∀ t, 0 ≤ e t
  ent_mono : ∀ a t, 0 ≤ a → a ≤ t → e t ≤ e a
  growth : ∀ a t, 0 ≤ a → a ≤ t → t ≤ a + L → m t ≤ G * (m a + 1)
  good : ∀ t, L ≤ t → e (t - L) ≤ e t + δ →
    ∀ U ≥ A, (∀ s ∈ Icc (t - L) t, m s ≤ U + 1) → m t ≤ U

private lemma ub_control {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ G ≥ (1 : ℝ), ∃ L > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ (α P : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
          UBControl (ubNorm p f) (ubEnt ρ θ f) G L δ A := by
  obtain ⟨L, hL, δ, hδ, A, hA, hwindow⟩ := ub_window hp hρ hθ hh
  obtain ⟨G, hG, hgrowth⟩ := wall_growth hp hρ hθ hh hL
  refine ⟨G, hG, L, hL, δ, hδ, A, hA, ?_⟩
  intro α P f f₀ hα hf
  have hG0 : 0 ≤ G := by linarith
  constructor
  · intro t ht
    obtain ⟨W, hW⟩ := hf.sol.bounded t ht
    refine ⟨(ENNReal.ofReal W).toReal, ?_⟩
    intro s hs
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW s hs)
  · intro t
    exact ENNReal.toReal_nonneg
  · intro a t ha hat
    exact (ub_entropy_drop hp hρ hθ hα hf ha hat).1
  · intro a t ha hat hlen
    have hg := hgrowth α P t f f₀ hα (ub_restrict hf) a t ha hat le_rfl hlen
    have hfa := ub_norm_finite hf ha
    have hsum : mirrorNorm p (f a) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfa, ENNReal.one_ne_top⟩
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum) hg
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG0,
      ENNReal.toReal_add hfa ENNReal.one_ne_top, ENNReal.toReal_one] at hr
    exact hr
  · intro t ht he U hU hm
    have ha : 0 ≤ t - L := by linarith
    have hat : t - L ≤ t := by linarith
    have hd := (ub_entropy_drop hp hρ hθ hα hf ha hat).2 δ he
    apply ub_real_le (show 0 ≤ U by linarith)
    apply hwindow α P t f f₀ hα (ub_restrict hf) ht hd U hU
    intro s hs
    exact ub_ofReal_le (ub_norm_finite hf (ha.trans hs.1)) (hm s hs)

/-- Descend from any finite upper bound in steps of one. -/
private lemma ub_descend (P : ℝ → Prop) {A : ℝ}
    (hex : ∃ U, P U)
    (hmono : ∀ x y, x ≤ y → P x → P y)
    (hstep : ∀ x ≥ A, P (x + 1) → P x) : P A := by
  obtain ⟨U, hU⟩ := hex
  obtain ⟨n, hn⟩ := exists_nat_gt (U - A)
  have aux : ∀ k : ℕ, P (A + (k : ℝ)) → P A := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      intro hk
      apply ih
      apply hstep (A + (k : ℝ)) (by
        have : 0 ≤ (k : ℝ) := by positivity
        linarith)
      simpa only [Nat.cast_succ, add_assoc] using hk
  exact aux n (hmono U (A + (n : ℝ)) (by linarith) hU)

private lemma ub_scale {G B : ℝ} (hG : 1 ≤ G) (hB : 1 ≤ B) (n : ℕ) :
    B ≤ (2 * G) ^ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    have hpos : 0 ≤ (2 * G) ^ n * B := by linarith
    have hfactor : 0 ≤ 2 * G - 1 := by linarith
    nlinarith [mul_nonneg hfactor hpos]

/-- Each window where the decrement fails spends at least `δ` of entropy. -/
private lemma ub_level {m e : ℝ → ℝ} {G L δ A B : ℝ}
    (d : UBControl m e G L δ A) (hG : 1 ≤ G) (hL : 0 < L)
    (hA : 1 ≤ A) (hB : A ≤ B) (hstart : G * (m 0 + 1) ≤ B) :
    ∀ n : ℕ, ∀ t ≥ 0, e 0 < e t + (n : ℝ) * δ →
      m t ≤ (2 * G) ^ n * B := by
  have hB1 : 1 ≤ B := hA.trans hB
  have hG0 : 0 ≤ G := by linarith
  intro n
  induction n with
  | zero =>
    intro t ht he
    rw [Nat.cast_zero, zero_mul, add_zero] at he
    exact (not_lt.mpr (d.ent_mono 0 t le_rfl ht) he).elim
  | succ n ih =>
    intro t ht he
    have hprev := ub_scale hG hB1 n
    have hcur := ub_scale hG hB1 (n + 1)
    have hprefix : ∀ s ∈ Icc (0 : ℝ) t, m s ≤ (2 * G) ^ (n + 1) * B := by
      refine ub_descend (fun U => ∀ s ∈ Icc (0 : ℝ) t, m s ≤ U)
        (A := (2 * G) ^ (n + 1) * B) (d.bounded t ht) ?_ ?_
      · intro x y hxy hx s hs
        exact (hx s hs).trans hxy
      · intro U hU hu s hs
        have hs0 : 0 ≤ s := hs.1
        have hst : s ≤ t := hs.2
        rcases le_total s L with hshort | hlong
        · exact (d.growth 0 s le_rfl hs0 (by linarith)).trans
            (hstart.trans (hcur.trans hU))
        · by_cases hgood : e (s - L) ≤ e s + δ
          · apply d.good s hlong hgood U (hB.trans (hcur.trans hU))
            intro r hr
            exact hu r ⟨(show 0 ≤ s - L by linarith).trans hr.1, hr.2.trans hst⟩
          · have hbad : e s + δ < e (s - L) := lt_of_not_ge hgood
            have hbudget : e 0 < e (s - L) + (n : ℝ) * δ := by
              rw [Nat.cast_succ, add_mul, one_mul] at he
              linarith [d.ent_mono s t hs0 hst]
            have hm := ih (s - L) (by linarith) hbudget
            have hprev1 : 1 ≤ (2 * G) ^ n * B := hB1.trans hprev
            calc
              m s ≤ G * (m (s - L) + 1) :=
                d.growth (s - L) s (by linarith) (by linarith) (by linarith)
              _ ≤ G * ((2 * G) ^ n * B + (2 * G) ^ n * B) :=
                mul_le_mul_of_nonneg_left (add_le_add hm hprev1) hG0
              _ = (2 * G) ^ (n + 1) * B := by
                rw [pow_succ]
                ring
              _ ≤ U := hU
    exact hprefix t ⟨ht, le_rfl⟩

/-- Eventually the entropy drop on every window is small. -/
private lemma ub_entropy_tail {m e : ℝ → ℝ} {G L δ A : ℝ}
    (d : UBControl m e G L δ A) (hδ : 0 < δ) :
    ∃ a ≥ (0 : ℝ), ∀ t ≥ 0, e a ≤ e t + δ := by
  let S := e '' Ici (0 : ℝ)
  have hne : S.Nonempty := ⟨e 0, 0, le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact d.ent_nonneg t
  have hlt : sInf S < sInf S + δ := by linarith
  obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨a, ha, rfl⟩ := hy
  refine ⟨a, ha, ?_⟩
  intro t ht
  have hin : e t ∈ S := ⟨t, ht, rfl⟩
  exact hylt.le.trans (add_le_add_left (csInf_le hb hin) δ)

/-- After the entropy has settled, descend to the universal bound. -/
private lemma ub_eventual {m e : ℝ → ℝ} {G L δ A W : ℝ}
    (d : UBControl m e G L δ A) (hL : 0 < L) (hδ : 0 < δ)
    (hW : ∀ t ≥ 0, m t ≤ W) :
    ∃ b ≥ (0 : ℝ), ∀ t ≥ b, m t ≤ A := by
  obtain ⟨a, ha, htail⟩ := ub_entropy_tail d hδ
  refine ub_descend (fun U => ∃ b ≥ (0 : ℝ), ∀ t ≥ b, m t ≤ U)
    (A := A) ⟨W, 0, le_rfl, hW⟩ ?_ ?_
  · intro x y hxy hx
    obtain ⟨b, hb, h⟩ := hx
    exact ⟨b, hb, fun t ht => (h t ht).trans hxy⟩
  · intro U hU hu
    obtain ⟨b, hb, h⟩ := hu
    refine ⟨a + b + L, by linarith, ?_⟩
    intro t ht
    have hta : a ≤ t - L := by linarith
    have he := (d.ent_mono a (t - L) ha hta).trans (htail t (by linarith))
    apply d.good t (by linarith) he U hU
    intro s hs
    exact h s ((show b ≤ t - L by linarith).trans hs.1)

theorem wall_bound {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ C' ≥ (1 : ℝ), ∃ Cinf ≥ (1 : ℝ), ∀ (α P : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 →
      InClass p α ρ θ P h (Ici 0) f f₀ → (∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal C' * max 1 (mirrorNorm p f₀)) ∧
        limsup (fun t => mirrorNorm p (f t)) atTop ≤ ENNReal.ofReal Cinf := by
  obtain ⟨G, hG, L, hL, δ, hδ, A, hA, hcontrol⟩ := ub_control hp hρ hθ hh
  obtain ⟨n, hn⟩ := exists_nat_gt (h / δ)
  have hbudget : h < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  let C' := (2 * G) ^ n * (A + 2 * G)
  have hbase : 1 ≤ A + 2 * G := by linarith
  have hC' : 1 ≤ C' := hbase.trans (ub_scale hG hbase n)
  refine ⟨C', hC', A, hA, ?_⟩
  intro α P f f₀ hα hf
  have d := hcontrol α P f f₀ hα hf
  have hinit : ubEnt ρ θ f 0 ≤ h := ub_real_le hh (ub_ent_initial hf)
  have hKfin : max 1 (mirrorNorm p f₀) ≠ ⊤ := by
    apply ne_of_lt
    exact max_lt ENNReal.one_lt_top (hf.norm.trans_lt ENNReal.ofReal_lt_top)
  let K := (max 1 (mirrorNorm p f₀)).toReal
  have hK : 1 ≤ K := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ K :=
      ENNReal.toReal_mono hKfin (le_max_left _ _)
    simpa only [ENNReal.toReal_one] using h1
  have hm0 : ubNorm p f 0 ≤ K := by
    unfold ubNorm
    rw [ub_norm_initial hf]
    exact ENNReal.toReal_mono hKfin (le_max_right _ _)
  let B := (A + 2 * G) * K
  have hA0 : 0 ≤ A := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hB : A ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg hA0 (sub_nonneg.mpr hK), mul_nonneg hG0 hK0]
  have hstart : G * (ubNorm p f 0 + 1) ≤ B := by
    calc
      G * (ubNorm p f 0 + 1) ≤ G * (K + K) :=
        mul_le_mul_of_nonneg_left (add_le_add hm0 hK) hG0
      _ ≤ B := by
        dsimp [B]
        nlinarith [mul_nonneg hA0 hK0]
  have hreal : ∀ t ≥ 0, ubNorm p f t ≤ C' * K := by
    intro t ht
    have he : ubEnt ρ θ f 0 < ubEnt ρ θ f t + (n : ℝ) * δ := by
      linarith [d.ent_nonneg t]
    have hm := ub_level d hG hL hA hB hstart n t ht he
    calc
      ubNorm p f t ≤ (2 * G) ^ n * B := hm
      _ = C' * K := by
        dsimp [B, C']
        ring
  constructor
  · intro t ht
    calc
      mirrorNorm p (f t) ≤ ENNReal.ofReal (C' * K) :=
        ub_ofReal_le (ub_norm_finite hf ht) (hreal t ht)
      _ = ENNReal.ofReal C' * max 1 (mirrorNorm p f₀) := by
        dsimp only [K]
        rw [ENNReal.ofReal_mul (show 0 ≤ C' by linarith),
          ENNReal.ofReal_toReal hKfin]
  · obtain ⟨b, hb, htail⟩ := ub_eventual d hL hδ hreal
    change sInf {x : ℝ≥0∞ | ∀ᶠ t : ℝ in atTop, mirrorNorm p (f t) ≤ x} ≤
      ENNReal.ofReal A
    apply sInf_le
    change ∀ᶠ t : ℝ in atTop, mirrorNorm p (f t) ≤ ENNReal.ofReal A
    filter_upwards [eventually_ge_atTop b] with t ht
    exact ub_ofReal_le (ub_norm_finite hf (hb.trans ht)) (htail t ht)

end DiffusionWaves
