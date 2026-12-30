-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.Entropy

public import GasFollowsEuler.Steps.NormBound

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

private lemma line_parts {x y z : ℝ≥0∞} (h : x + y ≤ z) : x ≤ z ∧ y ≤ z := by
  constructor
  · simpa only [add_zero] using
      (add_le_add (le_refl x) (show (0 : ℝ≥0∞) ≤ y from bot_le)).trans h
  · simpa only [zero_add] using
      (add_le_add (show (0 : ℝ≥0∞) ≤ x from bot_le) (le_refl y)).trans h

private lemma line_restrict {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    IsSolution 1 p 0 (Icc 0 T) f f₀ := by
  refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1, fun t ht => hf.bounded t ht.1,
    hf.init, ?_⟩
  filter_upwards [hf.mild] with z hz
  exact fun t ht => hz t ht.1

private lemma line_entropy_at {p ρ θ h T : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    (he : relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    relEnt (f t) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
  have hinit : relEnt (f 0) (eqGas ρ 0 θ) = relEnt f₀ (eqGas ρ 0 θ) := by
    unfold relEnt
    apply lintegral_congr_ae
    filter_upwards [hf.init] with z hz
    simp only [hz]
  have hs := entropy_line hp hρ hθ hf (a := 0) le_rfl ht htT
  rw [hinit] at hs
  exact (line_parts hs).1.trans he

/-- The entropy hypothesis of the norm bound holds for a solution whose entropy relative to `M` is finite at the start. -/
theorem entropyHyp_of_datum {p ρ θ h κ T : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) (hκ : 0 ≤ κ) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) (hT : 0 ≤ T) (he : relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h) :
    EntropyHyp (min ρ θ) (max (max ρ θ) 1) (max h 1) κ 0 T f (fun _ _ => ⟨ρ, 0, θ⟩) := by
  constructor
  · change Measurable (fun q : ℝ × Phase => maxwellian ρ ((0 : ℝ) • e1) θ q.2.2)
    simp only [zero_smul]
    unfold maxwellian
    fun_prop
  · intro t ht x
    refine ⟨min_le_left _ _, (le_max_left ρ θ).trans (le_max_left _ _), ?_,
      min_le_right _ _, (le_max_right ρ θ).trans (le_max_left _ _)⟩
    change |(0 : ℝ)| ≤ max (max ρ θ) 1
    rw [abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  · intro t ht
    change relEnt (f t) (fun z : Phase => maxwellian ρ ((0 : ℝ) • e1) θ z.2) ≤ _
    simp only [zero_smul]
    exact (line_entropy_at hp hρ hθ hf he ht.1 ht.2).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro s t hs hst ht
    have hd := entropy_line hp hρ hθ hf hs hst ht
    have hb := line_entropy_at hp hρ hθ hf he hs (hst.trans ht)
    refine (line_parts hd).2.trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hk := mul_nonneg hκ (sub_nonneg.mpr hst)
    linarith [le_max_left h (1 : ℝ)]

private lemma line_hyp {p ρ θ h κ T : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hh : 0 ≤ h) (hκ : 0 ≤ κ) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) (hT : 0 ≤ T)
    (he : relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h) :
    EntropyHyp (min (min ρ θ) 1) (max (max ρ θ) 1) (max h 1) κ 0 T f
      (fun _ _ => ⟨ρ, 0, θ⟩) := by
  have ha := entropyHyp_of_datum hp hρ hθ hh hκ hf hT he
  refine ⟨ha.meas, ?_, ha.ent, ha.prod⟩
  intro t ht x
  obtain ⟨a, b, c, d, e⟩ := ha.box t ht x
  exact ⟨(min_le_left _ _).trans a, b, c, (min_le_left _ _).trans d, e⟩

private def lineDrop (f : ℝ → Phase → ℝ) (E : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    E t ≤ E s ∧ totalProd f s t ≤ ENNReal.ofReal (E s - E t)

private lemma line_energy {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hh : 0 ≤ h) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h) :
    ∃ E : ℝ → ℝ, (∀ t, 0 ≤ E t) ∧ E 0 ≤ h ∧ lineDrop f E := by
  let D : ℝ → ℝ≥0∞ := fun t => relEnt (f t) (eqGas ρ 0 θ)
  have hb (t : ℝ) (ht : 0 ≤ t) : D t ≤ ENNReal.ofReal h :=
    line_entropy_at hp hρ hθ (line_restrict (T := t) hf) he ht le_rfl
  have hfin (t : ℝ) (ht : 0 ≤ t) : D t ≠ ⊤ :=
    ((hb t ht).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun t => (D t).toReal, fun t => ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal hh] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb 0 le_rfl)
  · intro s t hs hst
    have hd : D t + totalProd f s t ≤ D s :=
      entropy_line hp hρ hθ (line_restrict (T := t) hf) hs hst le_rfl
    have hprod : totalProd f s t ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin s hs) (line_parts hd).2
    have hr := ENNReal.toReal_mono (hfin s hs) hd
    rw [ENNReal.toReal_add (hfin t (hs.trans hst)) hprod] at hr
    constructor
    · have hn : 0 ≤ (totalProd f s t).toReal := ENNReal.toReal_nonneg
      change (D t).toReal ≤ (D s).toReal
      linarith
    · calc
        totalProd f s t = ENNReal.ofReal (totalProd f s t).toReal :=
          (ENNReal.ofReal_toReal hprod).symm
        _ ≤ ENNReal.ofReal ((D s).toReal - (D t).toReal) :=
          ENNReal.ofReal_le_ofReal (by linarith)

-- The entropy drops over two consecutive steps telescope.

private lemma line_bad_indices {h δ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hn : 2 * h / δ < (n : ℝ))
    (u : ℕ → ℝ) (hu : Antitone u) (hu0 : u 0 ≤ h)
    (hpos : ∀ k, 0 ≤ u k) (N : ℕ) :
    ∃ J : Finset ℕ, J.card ≤ n ∧
      ∀ k : ℕ, k ∉ J → k < N → u k - u (k + 2) ≤ δ := by
  classical
  let J := (Finset.range N).filter (fun k => δ < u k - u (k + 2))
  have htel (m : ℕ) :
      ∑ k ∈ Finset.range m, (u k - u (k + 2)) =
        u 0 + u 1 - (u m + u (m + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      change u 0 + u 1 - (u m + u (m + 1)) + (u m - u (m + 2)) =
        u 0 + u 1 - (u (m + 1) + u (m + 2))
      ring
  have hsum : (J.card : ℝ) * δ ≤ 2 * h := by
    calc
      (J.card : ℝ) * δ = ∑ _k ∈ J, δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ J, (u k - u (k + 2)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact (Finset.mem_filter.mp hk).2.le
      _ ≤ ∑ k ∈ Finset.range N, (u k - u (k + 2)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact (Finset.mem_filter.mp hk).1
        · intro k _ _
          exact sub_nonneg.mpr (hu (by omega))
      _ = u 0 + u 1 - (u N + u (N + 1)) := htel N
      _ ≤ 2 * h := by
        have h1 : u 1 ≤ u 0 := hu (by omega)
        linarith [hpos N, hpos (N + 1)]
  refine ⟨J, ?_, ?_⟩
  · have hcard : (J.card : ℝ) ≤ (n : ℝ) :=
      ((le_div_iff₀ hδ).mpr hsum).trans hn.le
    exact_mod_cast hcard
  · intro k hk hkN
    exact le_of_not_gt fun hgt =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hgt⟩)

private lemma line_windows {h δ L : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hL : 0 < L) (hn : 2 * h / δ < (n : ℝ))
    {f : ℝ → Phase → ℝ} {E : ℝ → ℝ} (hpos : ∀ t, 0 ≤ E t)
    (h0 : E 0 ≤ h) (hd : lineDrop f E) (T : ℝ) :
    ∃ J : Finset ℕ, J.card ≤ n ∧
      ∀ k : ℕ, k ∉ J → 0 + k * L ≤ T →
        totalProd f (0 + k * L) (min T (0 + (k + 2) * L)) ≤ ENNReal.ofReal δ := by
  let u : ℕ → ℝ := fun k => E ((k : ℝ) * L)
  have hu : Antitone u := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact (hd ((i : ℝ) * L) ((j : ℝ) * L)
      (mul_nonneg (Nat.cast_nonneg _) hL.le)
      (mul_le_mul_of_nonneg_right hij' hL.le)).1
  have hu0 : u 0 ≤ h := by simpa [u] using h0
  obtain ⟨N, hN⟩ := exists_nat_gt (T / L)
  obtain ⟨J, hcard, hJ⟩ :=
    line_bad_indices hδ hn u hu hu0 (fun k => hpos _) N
  refine ⟨J, hcard, ?_⟩
  intro k hk hkt
  simp only [zero_add] at hkt ⊢
  have hkN' : (k : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt ((le_div_iff₀ hL).mpr hkt) hN
  have hkN : k < N := by exact_mod_cast hkN'
  have hb := hJ k hk hkN
  dsimp only [u] at hb
  push_cast at hb
  try push_cast
  have hs : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have hle : (k : ℝ) * L ≤ ((k : ℝ) + 2) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  let r := min T (((k : ℝ) + 2) * L)
  have hkr : (k : ℝ) * L ≤ r := le_min hkt hle
  have hmono := (hd r (((k : ℝ) + 2) * L) (hs.trans hkr) (min_le_right _ _)).1
  refine (hd ((k : ℝ) * L) r hs hkr).2.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (sub_le_sub_left hmono (E ((k : ℝ) * L))).trans hb

private lemma line_uniform (H : CitedInputs) {p ρ θ h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ C' ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
      ∀ P : ℝ, 1 ≤ P → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal (C' * P) := by
  have hm : 0 < min (min ρ θ) 1 := lt_min (lt_min hρ hθ) zero_lt_one
  have hB : 1 ≤ max (max ρ θ) 1 := le_max_right _ _
  have hH : 1 ≤ max h 1 := le_max_right _ _
  obtain ⟨κ, hκ, δ, hδ, L, hL, Γ, hΓ, hnorm⟩ := norm_bound H hp hm hB hH
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * h / δ)
  have hG : 1 ≤ Γ ^ (n + 2) := one_le_pow₀ hΓ
  refine ⟨Γ ^ (n + 2) * 2, by linarith, ?_⟩
  intro f f₀ hf he P hP hP₀
  obtain ⟨E, hpos, h0, hd⟩ := line_energy hp hρ hθ hh hf he
  intro t ht
  have hs := line_restrict (T := t) hf
  have ha := line_hyp hp hρ hθ hh hκ.1.le hs ht he
  obtain ⟨J, hcard, hJ⟩ :=
    line_windows hδ.1 (zero_lt_one.trans_le hL) hn hpos h0 hd t
  have hb := (hnorm 0 t f f₀ (fun _ _ => ⟨ρ, 0, θ⟩) ht hs ha).2
    n J hcard hJ P hP hP₀ t ⟨ht, le_rfl⟩
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

private lemma line_near_inf {D : Set ℝ} (hne : D.Nonempty) (hbb : BddBelow D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ D, ∀ b ∈ D, a ≤ b + ε := by
  have hex : ∃ a ∈ D, a < sInf D + ε := by
    by_contra! h
    have hle : sInf D + ε ≤ sInf D := le_csInf hne h
    linarith
  obtain ⟨a, ha, hlt⟩ := hex
  refine ⟨a, ha, ?_⟩
  intro b hb
  linarith [csInf_le hbb hb]

-- Near the infimum of the entropy all subsequent intervals have small production.

private lemma line_late_prod {f : ℝ → Phase → ℝ} {E : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ E t) (hd : lineDrop f E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a ≥ (0 : ℝ), ∀ s t, a ≤ s → s ≤ t → totalProd f s t ≤ ENNReal.ofReal δ := by
  let D := E '' Ici (0 : ℝ)
  have hne : D.Nonempty := ⟨E 0, 0, le_rfl, rfl⟩
  have hbb : BddBelow D := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact hpos t
  obtain ⟨_, ⟨a, ha, rfl⟩, hnear⟩ := line_near_inf hne hbb hδ
  change 0 ≤ a at ha
  refine ⟨a, ha, ?_⟩
  intro s t has hst
  have hsa := (hd a s ha has).1
  have hat : 0 ≤ t := (ha.trans has).trans hst
  have het := hnear (E t) ⟨t, hat, rfl⟩
  exact (hd s t (ha.trans has) hst).2.trans
    (ENNReal.ofReal_le_ofReal (by linarith))

-- The infimum of the eventual bounds is controlled by the affine contraction.

private lemma line_limsup (U : ℝ → ℝ≥0∞) {q C L a W : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 1 ≤ C) (hW : 0 ≤ W)
    (hu : ∀ t ≥ 0, U t ≤ ENNReal.ofReal W)
    (hc : ∀ t, a + L ≤ t → ∀ A : ℝ, 0 ≤ A →
      (∀ s ∈ Icc (t - L) t, U s ≤ ENNReal.ofReal A) →
        U t ≤ ENNReal.ofReal (q * A + C)) :
    limsup U atTop ≤ ENNReal.ofReal ((C + 1) / (1 - q)) := by
  let D : Set ℝ := {A | 0 ≤ A ∧ ∃ b : ℝ, ∀ t ≥ b, U t ≤ ENNReal.ofReal A}
  have hne : D.Nonempty := ⟨W, hW, 0, hu⟩
  have hbb : BddBelow D := ⟨0, fun _ h => h.1⟩
  obtain ⟨A, hA, hnear⟩ := line_near_inf hne hbb (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨hA0, b, hb⟩ := hA
  have hnext : q * A + C ∈ D := by
    refine ⟨add_nonneg (mul_nonneg hq0 hA0) (zero_le_one.trans hC),
      max a b + L, ?_⟩
    intro t ht
    refine hc t (by linarith [le_max_left a b]) A hA0 ?_
    intro s hs
    exact hb s (by linarith [hs.1, le_max_right a b])
  have hineq := hnear (q * A + C) hnext
  have hbound : A ≤ (C + 1) / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    linarith only [hineq]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hbound)
  unfold Filter.limsup Filter.limsSup
  apply sInf_le
  change ∀ᶠ t : ℝ in atTop, U t ≤ ENNReal.ofReal A
  filter_upwards [eventually_ge_atTop b] with t ht
  exact hb t ht

private lemma line_asymptotic (H : CitedInputs) {p ρ θ h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ Cinf ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p 0 (Ici 0) f f₀ →
      relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
      ∀ W : ℝ, 0 ≤ W → (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
        limsup (fun t => phaseNorm p (f t)) atTop ≤ ENNReal.ofReal Cinf := by
  have hm : 0 < min (min ρ θ) 1 := lt_min (lt_min hρ hθ) zero_lt_one
  have hB : 1 ≤ max (max ρ θ) 1 := le_max_right _ _
  have hH : 1 ≤ max h 1 := le_max_right _ _
  obtain ⟨κ, hκ, c₃, hc₃, T₀, hT₀, hloss⟩ := loss_along_paths hp hm hB hH
  obtain ⟨η, hη, hcontr⟩ := contraction H hp hm hB hH hc₃.1
  obtain ⟨L, hL, δ, hδ, C₂, hC₂, hc⟩ := hcontr T₀ hT₀
  let q := 1 - η / 2
  have hq0 : 0 ≤ q := by
    dsimp [q]
    linarith [hη.2]
  have hq1 : q < 1 := by
    dsimp [q]
    linarith [hη.1]
  refine ⟨(C₂ + 1) / (1 - q), ?_, ?_⟩
  · apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    linarith
  · intro f f₀ hf he W hW hu
    obtain ⟨E, hpos, _, hd⟩ := line_energy hp hρ hθ hh hf he
    obtain ⟨a, ha, hprod⟩ := line_late_prod hpos hd hδ
    refine line_limsup (fun t => phaseNorm p (f t)) (a := a) (L := L)
      hq0 hq1 hC₂ hW hu ?_
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hs := line_restrict (T := t) hf
    have heh := line_hyp hp hρ hθ hh hκ.1.le hs ht0 he
    have hl := hloss 0 t f f₀ (fun _ _ => ⟨ρ, 0, θ⟩) ht0 hs heh
    have hpδ : totalProd f (t - L) t ≤ ENNReal.ofReal δ :=
      hprod (t - L) t (by linarith) (by linarith)
    exact hc κ 0 t f f₀ (fun _ _ => ⟨ρ, 0, θ⟩) hκ.1 hκ.2.le ht0 hs heh hl
      t (by linarith) le_rfl hpδ

private lemma line_datum_norm {p : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    ∃ P : ℝ, 1 ≤ P ∧ phaseNorm p f₀ ≤ ENNReal.ofReal P ∧
      ENNReal.ofReal P = max 1 (phaseNorm p f₀) := by
  obtain ⟨W, hW⟩ := hf.bounded 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have h0 := hW 0 ⟨le_rfl, le_rfl⟩
  have hi : phaseNorm p (f 0) = phaseNorm p f₀ := by
    unfold phaseNorm essSup Filter.limsup
    apply congrArg Filter.limsSup
    apply Filter.map_congr
    filter_upwards [hf.init] with z hz
    simp only [hz]
  rw [hi] at h0
  let V := max 1 (phaseNorm p f₀)
  have hv : V ≤ ENNReal.ofReal (max 1 W) := by
    refine max_le ?_ (h0.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) W)
  have hfin : V ≠ ⊤ := (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have heq : ENNReal.ofReal V.toReal = V := ENNReal.ofReal_toReal hfin
  refine ⟨V.toReal, ?_, ?_, heq⟩
  · have h1 : (1 : ℝ≥0∞) ≤ V := le_max_left _ _
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hfin h1
  · rw [heq]
    exact le_max_right _ _

/-- **Theorem 2.2.** The norm is bounded uniformly in time. The numbers depend only on `p`, `M` and a bound `h` for the entropy. -/
theorem theorem_2_2 (H : CitedInputs) {p ρ θ h : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hh : 0 ≤ h) :
    ∃ C' ≥ (1 : ℝ), ∃ Cinf ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ →
      relEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C' * max 1 (phaseNorm p f₀)) ∧
        limsup (fun t => phaseNorm p (f t)) atTop ≤ ENNReal.ofReal Cinf := by
  obtain ⟨C', hC', hbound⟩ := line_uniform H hp hρ hθ hh
  obtain ⟨Cinf, hCinf, hlim⟩ := line_asymptotic H hp hρ hθ hh
  refine ⟨C', hC', Cinf, hCinf, ?_⟩
  intro f f₀ hf he
  obtain ⟨P, hP, hP₀, hPeq⟩ := line_datum_norm hf
  have hu := hbound f f₀ hf he P hP hP₀
  have hC0 : 0 ≤ C' := zero_le_one.trans hC'
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  constructor
  · intro t ht
    have hb := hu t ht
    rw [ENNReal.ofReal_mul hC0, hPeq] at hb
    exact hb
  · exact hlim f f₀ hf he (C' * P) (mul_nonneg hC0 hP0) hu

end DiffusionWaves
