-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Collisions

public import DiffusionWaves.Wall.LocalExistence
public import DiffusionWaves.Wall.Restart
public import DiffusionWaves.Wall.Glue

public import DiffusionWaves.Wall.Growth

public import DiffusionWaves.Wall.UniformBound

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A solution on `[0, S]` can be continued to `[0, S + 1]`. -/
theorem wall_continue {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {f₀ : Phase → ℝ}
    (hn : mirrorNorm p f₀ < ⊤) (he : mirrorEnt f₀ (eqGas ρ 0 θ) < ⊤) {S : ℝ} (hS : 0 ≤ S) {f : ℝ → Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) : ∃ k : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Icc 0 (S + 1)) k f₀ ∧ ∀ t ∈ Icc 0 S, k t = f t := by
  obtain ⟨Γ, hΓ, hgrow⟩ := wall_growth hp hρ hθ (h := (mirrorEnt f₀ (eqGas ρ 0 θ)).toReal) (T := 1) ENNReal.toReal_nonneg one_pos
  obtain ⟨W, hW⟩ := hf.bounded S ⟨hS, le_rfl⟩
  have hclass : ∀ {S' : ℝ} {k : ℝ → Phase → ℝ}, IsWallSolution p α ρ θ (Icc 0 S') k f₀ →
      InClass p α ρ θ (mirrorNorm p f₀).toReal (mirrorEnt f₀ (eqGas ρ 0 θ)).toReal (Icc 0 S') k f₀ := fun hk =>
    ⟨hk, (ENNReal.ofReal_toReal hn.ne).ge, (ENNReal.ofReal_toReal he.ne).ge⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Γ * (max W 0 + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; have := le_max_right W 0; positivity
  obtain ⟨τ, hτ, _, hloc⟩ := wall_local hp hρ hθ hP0
  have hstep : ∀ m : ℕ, ∃ k : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Icc 0 (S + min (m * τ) 1)) k f₀ ∧ ∀ t ∈ Icc 0 S, k t = f t := by
    intro m
    induction m with
    | zero => exact ⟨f, by simpa using hf, fun t _ => rfl⟩
    | succ m ih =>
      obtain ⟨k, hk, hkf⟩ := ih
      obtain ⟨S', hS'⟩ : ∃ S', S' = S + min (m * τ) 1 := ⟨_, rfl⟩
      rw [← hS'] at hk
      have h0 : 0 ≤ min (m * τ) 1 := le_min (by positivity) zero_le_one
      have hSS : S ≤ S' := by linarith
      have hS1 : S' ≤ S + 1 := by rw [hS']; linarith [min_le_right (m * τ) 1]
      have hS'0 : 0 ≤ S' := hS.trans hSS
      have hbound : mirrorNorm p (k S') ≤ ENNReal.ofReal P := by
        refine (hgrow α _ S' k f₀ hα (hclass hk) S S' hS hSS le_rfl hS1).trans ?_
        rw [hkf S ⟨hS, le_rfl⟩, hP, ENNReal.ofReal_mul (zero_le_one.trans hΓ), ENNReal.ofReal_add (le_max_right _ _) zero_le_one, ENNReal.ofReal_one]
        gcongr
        exact (hW S ⟨hS, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      obtain ⟨g, hg, -⟩ := hloc α hα (k S') (hk.meas.comp (measurable_const.prodMk measurable_id)) (hk.nonneg S' ⟨hS'0, le_rfl⟩) hbound
      obtain ⟨T, hT⟩ : ∃ T, T = S + min ((m + 1 : ℕ) * τ) 1 - S' := ⟨_, rfl⟩
      have hT0 : 0 ≤ T := by
        rw [hT, hS']
        have : min (m * τ) 1 ≤ min ((m + 1 : ℕ) * τ) 1 := min_le_min_right 1 (by push_cast; nlinarith)
        linarith
      have hTτ : T ≤ τ := by
        rw [hT, hS']
        have : min ((m + 1 : ℕ) * τ) 1 ≤ min (m * τ) 1 + τ := by
          push_cast
          rcases le_total (m * τ) 1 with h | h
          · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
        linarith
      obtain ⟨k', hk', hkk, -⟩ := wall_glue hp hρ hθ hS'0 hT0 hk (hg.restrict (Icc_subset_Icc_right hTτ))
      refine ⟨k', ?_, fun t ht => (hkk t ⟨ht.1, ht.2.trans hSS⟩).trans (hkf t ht)⟩
      rwa [show S' + T = S + min ((m + 1 : ℕ) * τ) 1 by rw [hT]; ring] at hk'
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / τ)
  obtain ⟨k, hk, hkf⟩ := hstep m
  rw [min_eq_right ((div_le_iff₀ hτ).1 hm)] at hk
  exact ⟨k, hk, hkf⟩

/-- The solution exists for all times. -/
theorem wall_global {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : mirrorNorm p f₀ < ⊤) (he : mirrorEnt f₀ (eqGas ρ 0 θ) < ⊤) : ∃ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f f₀ := by
  let X : ℕ → Type := fun n => {f : ℝ → Phase → ℝ // IsWallSolution p α ρ θ (Icc 0 (n : ℝ)) f f₀}
  have hzero : ∃ f, IsWallSolution p α ρ θ (Icc 0 ((0 : ℕ) : ℝ)) f f₀ := by
    obtain ⟨τ, hτ, _, hloc⟩ := wall_local hp hρ hθ (P := (mirrorNorm p f₀).toReal + 1) (by positivity)
    obtain ⟨f, hf, -⟩ := hloc α hα f₀ hm h0 ((ENNReal.ofReal_toReal hn.ne).ge.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    exact ⟨f, hf.restrict (Icc_subset_Icc_right (by simpa using hτ.le))⟩
  have hnext : ∀ (n : ℕ) (f : X n), ∃ k : X (n + 1), ∀ t ∈ Icc 0 (n : ℝ), k.1 t = f.1 t := fun n f => by
    obtain ⟨k, hk, hkf⟩ := wall_continue hp hρ hθ hα hn he n.cast_nonneg f.2
    exact ⟨⟨k, by push_cast; exact hk⟩, hkf⟩
  choose ext hext using hnext
  let F : ∀ n, X n := fun n => Nat.rec ⟨hzero.choose, hzero.choose_spec⟩ (fun n f => ext n f) n
  have hF : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc 0 (n : ℝ), (F m).1 t = (F n).1 t := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact fun t _ => rfl
    | succ m hnm ih => exact fun t ht => (hext m (F m) t ⟨ht.1, ht.2.trans (by exact_mod_cast hnm)⟩).trans (ih t ht)
  obtain ⟨f, hfe⟩ : ∃ f : ℝ → Phase → ℝ, f = fun t => (F ⌈t⌉₊).1 t := ⟨_, rfl⟩
  have hfF : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 (n : ℝ) → f t = (F n).1 t := fun n t ht => by
    rw [hfe]; exact (hF _ n (Nat.ceil_le.2 ht.2) t ⟨ht.1, Nat.le_ceil t⟩).symm
  have hmem : ∀ {t : ℝ}, 0 ≤ t → t ∈ Icc 0 ((⌈t⌉₊ : ℕ) : ℝ) := fun ht => ⟨ht, Nat.le_ceil _⟩
  refine ⟨f, ?_, fun t ht => ?_, fun T hT => ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun q : ℕ × (ℝ × Phase) => Function.uncurry (F q.1).1 q.2 := measurable_from_prod_countable_right fun n => (F n).2.meas
    have h2 : Measurable fun q : ℝ × Phase => ((⌈q.1⌉₊, q) : ℕ × (ℝ × Phase)) := (Nat.measurable_ceil.comp measurable_fst).prodMk measurable_id
    rw [hfe]; exact h1.comp h2
  · rw [hfF _ t (hmem ht)]; exact (F _).2.nonneg t (hmem ht)
  · obtain ⟨W, hW⟩ := (F ⌈T⌉₊).2.bounded T (hmem hT)
    refine ⟨W, fun t ht => ?_⟩
    rw [hfF ⌈T⌉₊ t ⟨ht.1, ht.2.trans (Nat.le_ceil T)⟩]
    exact hW t ht
  · rw [hfF 0 0 (by simp)]; exact (F 0).2.init
  · have hall : ∀ᵐ z : Phase ∂volume, ∀ n : ℕ, _ := ae_all_iff.2 fun n => (F n).2.mild
    filter_upwards [hall] with z hz s hs t ht hst hpos hs0 ht0
    have htn := hmem ht
    have hsn : s ∈ Icc 0 ((⌈t⌉₊ : ℕ) : ℝ) := ⟨hs, hst.trans htn.2⟩
    obtain ⟨g1, g2⟩ := hz ⌈t⌉₊ s hsn t htn hst hpos hs0 ht0
    have he : EqOn (fun r => Q (fun w => (F ⌈t⌉₊).1 r (z.1 + r * z.2 0, w)) z.2) (fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) (uIcc s t) :=
      fun r hr => by
        rw [uIcc_of_le hst] at hr
        simp only [hfF ⌈t⌉₊ r ⟨le_trans hs hr.1, hr.2.trans htn.2⟩]
    refine ⟨g1.congr (fun r hr => he (uIoc_subset_uIcc hr)), ?_⟩
    rw [hfF _ t htn, hfF _ s hsn, g2, intervalIntegral.integral_congr he]
  · have hall : ∀ᵐ t : ℝ ∂volume, ∀ n : ℕ, _ := ae_all_iff.2 fun n => (F n).2.wall
    filter_upwards [hall] with t h ht ht0
    have := h ⌈t⌉₊ (hmem ht) ht0
    rwa [← hfF _ t (hmem ht)] at this

end DiffusionWaves
