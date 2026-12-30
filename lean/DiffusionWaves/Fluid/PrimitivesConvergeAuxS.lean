-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxF

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

variable {P : FluidPar} {C T : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ}

/-- **The shear waves.** -/
theorem shear_late (hF : LateFlow P C T F J)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ)) {K : ℝ} {w R Z : ℝ → ℝ → ℝ}
    (hw : Tame (Ioi (T - 1)) w) (hR : Tame (Ioi (T - 1)) R) (hform : ErrorForm P C T F J R)
    (heq : ∀ s ∈ Ioi (T - 1), ∀ y, dt w s y = dy (fun s' x => P.μ₂ * dy w s' x + R s' x) s y)
    (hwU : ∀ s y, |w s y| ≤ F.absU s y)
    (hl : ∀ s ≥ T, Tendsto (Z s) atBot (𝓝 0))
    (hd : ∀ s ≥ T, ∀ a b, Z s b - Z s a = ∫ y in a..b, w s y)
    (hZ : ∀ s ≥ T, ∀ y, |Z s y| ≤ K) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x : ℝ, ∀ ψ : ℝ → ℝ → ℝ,
      BackDensity P.μ₂ 0 a t x (fun _ _ => 0) ψ →
        Integrable (fun y => ψ a y * Z a y) ∧ |Z t x - ∫ y, ψ a y * Z a y| ≤ ε := by
  refine slow_late (c := 0) (k := 1) (K := K) (U := w) (R := R) (H := fun _ _ => 0) (e := fun _ _ => 0)
    (f := fun s' x => P.μ₂ * dy w s' x + R s' x) hF hs P.μ₂_pos zero_le_one hform ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hl hd hZ
  · exact fun a ha => .jet _ (tame_later ha hw) 0 0
  · exact fun a ha => .add (.mul (.const _) (.jet _ (tame_later ha hw) 0 1)) (.jet _ (tame_later ha hR) 0 0)
  · exact fun a ha => .const 0
  · intro s hs' y
    rw [heq s hs' y, zero_mul, add_zero]
  · intro s hs' y
    have h : dy (fun _ _ => (0 : ℝ)) s y = 0 := by simp [dy]
    rw [h]
    ring
  · intro s hs' y
    obtain ⟨hJ, hN, _⟩ := parts hF hs' y
    rw [abs_zero, one_mul, one_mul]
    exact ⟨hJ, (hwU s y).trans (by linarith)⟩
  · intro s hs' y _
    obtain ⟨hJ, hN, _⟩ := parts hF hs' y
    rw [abs_zero]
    positivity
  · intro s hs'
    have hs₀ : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
    have h := ((tame_bot hw 1 hs₀).const_mul P.μ₂).add (tame_bot hR 0 hs₀)
    rw [mul_zero, add_zero] at h
    exact h

/-- **The entropy wave.** -/
theorem entropy_late (hF : LateFlow P C T F J)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ)) {K : ℝ} {Z : ℝ → ℝ → ℝ}
    (hl : ∀ s ≥ T, Tendsto (Z s) atBot (𝓝 0))
    (hd : ∀ s ≥ T, ∀ a b, Z s b - Z s a = ∫ y in a..b, F.St P s y)
    (hZ : ∀ s ≥ T, ∀ y, |Z s y| ≤ K) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x : ℝ, ∀ ψ : ℝ → ℝ → ℝ,
      BackDensity P.α 0 a t x (fun _ _ => 0) ψ →
        Integrable (fun y => ψ a y * Z a y) ∧ |Z t x - ∫ y, ψ a y * Z a y| ≤ ε := by
  have hα := P.α_pos
  have hμ := P.μ₁_pos
  have adp : ∀ a, F.Solves P (Ioi (a - 1)) → lsqAlg P a F (dy F.p) := fun a hS =>
    .congr (.jet F.p' hS.tame_p 0 1) (fun s hs' y => (lsq_z_deriv hS s hs' y).1.symm)
  have aSt : ∀ a, F.Solves P (Ioi (a - 1)) → lsqAlg P a F (F.St P) := fun a hS =>
    .add (.jet _ hS.tame_S 0 0) (.mul (.const P.α) (.jet _ hS.tame_u 0 1))
  have af : ∀ a, F.Solves P (Ioi (a - 1)) → lsqAlg P a F
      (fun s y => psdJS P F s y + P.α * (dy (psdJu P F) s y - dy F.p s y)) := fun a hS => by
    obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := psd_algs hS
    exact .add h₂ (.mul (.const _) (lsq_alg_sub (lsq_alg_closed hS h₁).2 (adp a hS)))
  have aH : ∀ a, F.Solves P (Ioi (a - 1)) → lsqAlg P a F
      (fun s y => P.α * psdJu P F s y + (-P.α ^ 2) * dy F.u s y) := fun a hS => by
    obtain ⟨_, _, _, _, _, h₁, _, _⟩ := psd_algs hS
    exact .add (.mul (.const _) h₁) (.mul (.const _) (.jet _ hS.tame_u 0 1))
  have hS := hF.solves
  obtain ⟨au, aS, ap, _, _, aJu, aJS, _⟩ := psd_algs hS
  have ady : lsqAlg P T F (dy F.u) := .jet _ hS.tame_u 0 1
  refine slow_late (c := 1) (k := P.α * (P.μ₁ + 1) + P.α ^ 2 + 2 * P.α + 1) (K := K) (U := F.St P)
    (R := F.RS) (H := fun s y => P.α * psdJu P F s y + (-P.α ^ 2) * dy F.u s y)
    (e := fun s y => P.α * (dy F.p s y / F.p s y - dy F.p s y))
    (f := fun s y => psdJS P F s y + P.α * (dy (psdJu P F) s y - dy F.p s y))
    hF hs hα (by positivity) hF.err_S (fun a ha => aSt a (hF.later ha).solves)
    (fun a ha => af a (hF.later ha).solves) (fun a ha => aH a (hF.later ha).solves) ?_ ?_ ?_ ?_ ?_ hl hd hZ
  · intro s hs' y
    have e₀ : dt F.u s = fun x => dy (psdJu P F) s x - dy F.p s x := by
      funext x
      have h : dt F.u s x + dy F.p s x = dy (psdJu P F) s x := hS.eq_u s hs' x
      linarith
    have e₁ : dt (dy F.u) s y = dy (dy (psdJu P F)) s y - dy (dy F.p) s y := by
      rw [← lsq_partial_comm isOpen_Ioi hS.tame_u.1 s hs' y]
      change deriv (dt F.u s) y = _
      rw [e₀]
      exact ((psd_alg_d hS (lsq_alg_closed hS aJu).2 hs' y).2.sub (psd_alg_d hS (adp T hS) hs' y).2).deriv
    have e₂ : dt F.S s y = dy (psdJS P F) s y + F.src s y := hS.eq_S s hs' y
    have e₃ : dt (F.St P) s y = dt F.S s y + P.α * dt (dy F.u) s y :=
      ((psd_alg_d hS aS hs' y).1.add ((psd_alg_d hS ady hs' y).1.const_mul P.α)).deriv
    have e₄ : dy (fun s y => psdJS P F s y + P.α * (dy (psdJu P F) s y - dy F.p s y)) s y =
        dy (psdJS P F) s y + P.α * (dy (dy (psdJu P F)) s y - dy (dy F.p) s y) :=
      ((psd_alg_d hS aJS hs' y).2.add (((psd_alg_d hS (lsq_alg_closed hS aJu).2 hs' y).2.sub
        (psd_alg_d hS (adp T hS) hs' y).2).const_mul P.α)).deriv
    rw [e₃, e₄, e₁, e₂]
    ring
  · intro s hs' y
    have hs₀ : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
    have e₁ : dy (F.St P) s y = dy F.S s y + P.α * dy (dy F.u) s y :=
      ((psd_alg_d hS aS hs₀ y).2.add ((psd_alg_d hS ady hs₀ y).2.const_mul P.α)).deriv
    have e₂ : dy (fun s y => P.α * psdJu P F s y + (-P.α ^ 2) * dy F.u s y) s y =
        P.α * dy (psdJu P F) s y + (-P.α ^ 2) * dy (dy F.u) s y :=
      (((psd_alg_d hS aJu hs₀ y).2.const_mul _).add ((psd_alg_d hS ady hs₀ y).2.const_mul _)).deriv
    rw [e₁, e₂]
    unfold psdJS
    ring
  · intro s hs' y
    obtain ⟨hJ, hN, hJ₁, _, hJ₃, _⟩ := parts hF hs' y
    have hU : F.absDU 1 s y = |dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| + |dy F.w₂ s y| +
      |dy F.S s y| := rfl
    have hR : F.absDR 0 s y = |F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y| := rfl
    have hU₀ : F.absU s y = |F.p' s y| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| + |F.S s y| := rfl
    have g₁ : |dy F.u s y| ≤ J s y := by
      linarith [abs_nonneg (dy F.p' s y), abs_nonneg (dy F.w₁ s y), abs_nonneg (dy F.w₂ s y),
        abs_nonneg (dy F.S s y)]
    have g₂ : |F.Ru s y| ≤ J s y := by
      linarith [abs_nonneg (F.R₁ s y), abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]
    have g₃ : |F.S s y| ≤ F.absU s y := by
      linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
    have g₄ : |psdJu P F s y| ≤ (P.μ₁ + 1) * J s y := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hμ]
      have := mul_le_mul_of_nonneg_left g₁ hμ.le
      linarith
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg (sq_nonneg P.α)]
      have i₁ := mul_le_mul_of_nonneg_left g₄ hα.le
      have i₂ := mul_le_mul_of_nonneg_left g₁ (sq_nonneg P.α)
      have i₃ : 0 ≤ (2 * P.α + 1) * J s y := by positivity
      linarith
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hα]
      have i₁ := mul_le_mul_of_nonneg_left g₁ hα.le
      have i₂ : 0 ≤ (P.α * (P.μ₁ + 1) + P.α ^ 2 + 2 * P.α) * F.absU s y := by positivity
      have i₃ : 0 ≤ (P.α * (P.μ₁ + 1) + P.α ^ 2 + P.α + 1) * J s y := by positivity
      linarith
  · intro s hs' y hu
    have hs₀ : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
    obtain ⟨hJ, hN, hJ₁, _⟩ := parts hF hs' y
    have hU : F.absDU 1 s y = |dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| + |dy F.w₂ s y| +
      |dy F.S s y| := rfl
    rw [(lsq_z_deriv hS s hs₀ y).1] at hU
    have hU₀ : F.absU s y = |F.p s y - 1| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| + |F.S s y| := rfl
    have g₁ : |dy F.p s y| ≤ J s y := by
      linarith [abs_nonneg (dy F.u s y), abs_nonneg (dy F.w₁ s y), abs_nonneg (dy F.w₂ s y),
        abs_nonneg (dy F.S s y)]
    have g₂ : |F.p s y - 1| ≤ F.absU s y := by
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    have hp : 1 / 2 ≤ F.p s y := by linarith [(abs_le.mp (g₂.trans hu)).1]
    have hp₀ : 0 < F.p s y := by linarith
    have he : P.α * (dy F.p s y / F.p s y - dy F.p s y) =
        -(P.α * (dy F.p s y * (F.p s y - 1) / F.p s y)) := by
      field_simp
      ring
    change |P.α * (dy F.p s y / F.p s y - dy F.p s y)| ≤ _
    rw [he, abs_neg, abs_mul, abs_of_pos hα, abs_div, abs_mul, abs_of_pos hp₀]
    have h₁ : |dy F.p s y| * |F.p s y - 1| ≤ J s y * F.absU s y :=
      mul_le_mul g₁ g₂ (abs_nonneg _) hJ
    have h₀ : 0 ≤ J s y * F.absU s y := mul_nonneg hJ hN
    have h₂ : |dy F.p s y| * |F.p s y - 1| / F.p s y ≤ 2 * (J s y * F.absU s y) := by
      rw [div_le_iff₀ hp₀]
      nlinarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ hα.le
    have h₄ : 0 ≤ (P.α * (P.μ₁ + 1) + P.α ^ 2 + 1) * (J s y * F.absU s y) := by positivity
    linarith
  · intro s hs'
    have hs₀ : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
    have h₁ : Tendsto (F.p s) atBot (𝓝 1) := by
      have h := (tame_bot hS.tame_p 0 hs₀).add_const 1
      rw [zero_add] at h
      refine h.congr fun y => ?_
      simp [Flow.p']
    have h₂ : Tendsto (dy F.p s) atBot (𝓝 0) :=
      (tame_bot hS.tame_p 1 hs₀).congr fun y => (lsq_z_deriv hS s hs₀ y).1
    have h₃ : Tendsto (dy (psdJu P F) s) atBot (𝓝 0) := by
      have h := ((tame_bot hS.tame_u 2 hs₀).const_mul P.μ₁).add (tame_bot hS.tame_Ru 1 hs₀)
      rw [mul_zero, add_zero] at h
      refine h.congr fun y => ?_
      exact ((((lsq_mixed_deriv isOpen_Ioi hS.tame_u 0 1 s hs₀ y).2.const_mul P.μ₁).add
        (lsq_mixed_deriv isOpen_Ioi hS.tame_Ru 0 0 s hs₀ y).2).deriv).symm
    have h := ((((tame_bot hS.tame_S 1 hs₀).add (h₂.div h₁ one_ne_zero)).const_mul P.α).add
      (tame_bot hS.tame_RS 0 hs₀)).add ((h₃.sub h₂).const_mul P.α)
    simp only [mul_zero, add_zero, sub_zero, zero_div] at h
    exact h

end PConv

end DiffusionWaves
