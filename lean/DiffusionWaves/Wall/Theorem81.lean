-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseMean
public import DiffusionWaves.Wall.CloseNorm

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma wall81_restrict {p α ρ θ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀) (T : ℝ) :
    IsWallSolution p α ρ θ (Icc 0 T) f f₀ := by
  refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1, fun t ht => hf.bounded t ht.1,
    hf.init, ?_, ?_⟩
  · filter_upwards [hf.mild] with z hz
    intro s hs t ht
    exact hz s hs.1 t ht.1
  · filter_upwards [hf.wall] with t ht
    intro h
    exact ht h.1

/-- The decrease of a finite entropy bounds the production on late intervals. -/
private lemma wall81_tail (E : ℝ → ℝ≥0∞) (D : ℝ → ℝ → ℝ≥0∞)
    (h0 : E 0 < ⊤)
    (hdrop : ∀ a t : ℝ, 0 ≤ a → a ≤ t → E t + D a t ≤ E a)
    {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, D (t - Λ) t ≤ ENNReal.ofReal δ := by
  have hmono (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) : E t ≤ E a := by
    calc
      E t = E t + 0 := (add_zero _).symm
      _ ≤ E t + D a t := add_le_add le_rfl bot_le
      _ ≤ E a := hdrop a t ha hat
  have hfin (t : ℝ) (ht : 0 ≤ t) : E t < ⊤ :=
    lt_of_le_of_lt (hmono 0 t le_rfl ht) h0
  let S : Set ℝ := {x | ∃ t : ℝ, 0 ≤ t ∧ (E t).toReal = x}
  have hne : S.Nonempty := ⟨(E 0).toReal, 0, le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact ENNReal.toReal_nonneg
  have hnear : ∃ s : ℝ, 0 ≤ s ∧ (E s).toReal < sInf S + δ := by
    by_contra h
    have hle : sInf S + δ ≤ sInf S := by
      apply le_csInf hne
      rintro _ ⟨t, ht, rfl⟩
      exact le_of_not_gt (fun hlt => h ⟨t, ht, hlt⟩)
    exact (not_le_of_gt (lt_add_of_pos_right _ hδ)) hle
  obtain ⟨s, hs, hsmall⟩ := hnear
  filter_upwards [eventually_ge_atTop (s + Λ)] with t ht
  have hsa : s ≤ t - Λ := le_sub_iff_add_le.mpr ht
  have ha : 0 ≤ t - Λ := hs.trans hsa
  have hat : t - Λ ≤ t := sub_le_self _ hΛ
  have ht0 : 0 ≤ t := ha.trans hat
  have hd := hdrop (t - Λ) t ha hat
  have hD : D (t - Λ) t ≠ ⊤ := by
    have hlt := lt_of_le_of_lt hd (hfin (t - Λ) ha)
    intro htop
    simp [htop] at hlt
  have hd' := ENNReal.toReal_mono (hfin (t - Λ) ha).ne hd
  rw [ENNReal.toReal_add (hfin t ht0).ne hD] at hd'
  have hupper : (E (t - Λ)).toReal ≤ (E s).toReal :=
    ENNReal.toReal_mono (hfin s hs).ne (hmono s (t - Λ) hs hsa)
  have hlower : sInf S ≤ (E t).toReal :=
    csInf_le hb (show (E t).toReal ∈ S from ⟨t, ht0, rfl⟩)
  have hsum : (E t).toReal + (D (t - Λ) t).toReal ≤ (E t).toReal + δ :=
    calc
      (E t).toReal + (D (t - Λ) t).toReal ≤ (E (t - Λ)).toReal := hd'
      _ ≤ (E s).toReal := hupper
      _ ≤ sInf S + δ := hsmall.le
      _ ≤ (E t).toReal + δ := add_le_add hlower le_rfl
  calc
    D (t - Λ) t = ENNReal.ofReal (D (t - Λ) t).toReal :=
      (ENNReal.ofReal_toReal hD).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (le_of_add_le_add_left hsum)

private lemma wall81_prod_small {p ρ θ α P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀)
    {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, wallProd f (t - Λ) t ≤ ENNReal.ofReal δ := by
  have heq : mirrorEnt (f 0) (eqGas ρ 0 θ) = mirrorEnt f₀ (eqGas ρ 0 θ) := by
    unfold mirrorEnt
    apply lintegral_congr_ae
    filter_upwards [hf.sol.init] with z hz
    change f 0 z = f₀ z at hz
    simp only [hz]
  have hinit : mirrorEnt (f 0) (eqGas ρ 0 θ) < ⊤ := by
    rw [heq]
    exact lt_of_le_of_lt hf.ent ENNReal.ofReal_lt_top
  refine wall81_tail (fun t => mirrorEnt (f t) (eqGas ρ 0 θ)) (wallProd f)
    hinit ?_ hΛ hδ
  intro a t ha hat
  exact wall_entropy hp hρ hθ hα (wall81_restrict hf.sol t) ha hat le_rfl

private lemma wall81_converges {p ρ θ α P h : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 ≤ h)
    (hα : α ∈ Icc (0 : ℝ) 1) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) :
    Tendsto (fun t => mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact False.elim ((not_lt_of_ge bot_le) ha)
  · intro b hb
    obtain ⟨c, hc0, hcb⟩ := exists_between hb
    have hct : c < ⊤ := lt_of_lt_of_le hcb le_top
    have hc : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hct.ne
    obtain ⟨Λ, hΛ, δ, hδ, hclose⟩ := wall_close hp hρ hθ hP hh hc
    have hprod := wall81_prod_small hp hρ hθ hα hf (zero_le_one.trans hΛ) hδ.1
    filter_upwards [eventually_ge_atTop Λ, hprod] with t ht hsmall
    have hle := hclose α f f₀ hα hf t ht hsmall
    rw [ENNReal.ofReal_toReal hct.ne] at hle
    exact lt_of_le_of_lt hle hcb

/-- **Theorem 8.1.** A gas above a wall of Maxwell's type that has the temperature and the velocity of `M`: the solution exists for all times and is the
only one, its norm is bounded uniformly in time, and it converges to `M`. The bounds do not depend on `α ∈ [0, 1]`, and the one for the upper limit
does not depend on the norm of the datum. -/
theorem theorem_8_1 {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {h : ℝ} (hh : 0 < h) :
    ∃ Winf : ℝ, ∀ P > (0 : ℝ), ∃ W : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      mirrorNorm p f₀ ≤ ENNReal.ofReal P → mirrorEnt f₀ (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        ∃ f : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsWallSolution p α ρ θ (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
          (∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧ limsup (fun t => mirrorNorm p (f t)) atTop ≤ ENNReal.ofReal Winf ∧
          Tendsto (fun t => mirrorNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 0) := by
  obtain ⟨C, hC, Winf, _, hbound⟩ := wall_bound hp hρ hθ hh.le
  refine ⟨Winf, ?_⟩
  intro P hP
  refine ⟨C * max 1 P, ?_⟩
  intro α hα f₀ hm h0 hn he
  obtain ⟨f, hf⟩ := wall_global hp hρ hθ hα hm h0
    (lt_of_le_of_lt hn ENNReal.ofReal_lt_top)
    (lt_of_le_of_lt he ENNReal.ofReal_lt_top)
  have hclass : InClass p α ρ θ P h (Ici 0) f f₀ := ⟨hf, hn, he⟩
  obtain ⟨huniform, hlim⟩ := hbound α P f f₀ hα hclass
  refine ⟨f, hf, ?_, ?_, hlim, wall81_converges hp hρ hθ hP hh.le hα hclass⟩
  · intro g hg t ht
    exact wall_unique hp hρ hθ hα (wall81_restrict hg t) (wall81_restrict hf t)
      t ⟨ht, le_rfl⟩
  · intro t ht
    rw [ENNReal.ofReal_mul (zero_le_one.trans hC)]
    refine (huniform t ht).trans ?_
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ENNReal.ofReal C from bot_le)
    apply max_le
    · simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) P)
    · exact hn.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 P))

end DiffusionWaves
