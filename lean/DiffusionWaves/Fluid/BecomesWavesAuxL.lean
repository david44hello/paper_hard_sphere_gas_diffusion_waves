-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxK

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

lemma bwStAxes (P : FluidPar) {C T s : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    dt (F.St P) s y = dt F.S s y + P.α * dt (dy F.u) s y ∧
    dy (F.St P) s y = dy F.S s y + P.α * dy (dy F.u) s y ∧
    dy (dy (F.St P)) s y = dy (dy F.S) s y + P.α * dy (dy (dy F.u)) s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have hu : qsExpr T s s F.u := .jet hF.solves.tame_u 0 0
  have hS : qsExpr T s s F.S := .jet hF.solves.tame_S 0 0
  have h₂ : dy (F.St P) s = fun z => dy F.S s z + P.α * dy (dy F.u) s z := by
    funext z
    exact ((qsOpenDeriv hS.smooth hs' z).2.add
      ((qsOpenDeriv hu.step.2.smooth hs' z).2.const_mul P.α)).deriv
  refine ⟨((qsOpenDeriv hS.smooth hs' y).1.add
    ((qsOpenDeriv hu.step.2.smooth hs' y).1.const_mul P.α)).deriv, congrFun h₂ y, ?_⟩
  change deriv (dy (F.St P) s) y = _
  rw [h₂]
  exact ((qsOpenDeriv hS.step.2.smooth hs' y).2.add
    ((qsOpenDeriv hu.step.2.step.2.smooth hs' y).2.const_mul P.α)).deriv

set_option maxHeartbeats 1600000 in
/-- For a small `ε` all pointwise bounds hold with one constant. -/
lemma bwPointwise (P : FluidPar) {C κ : ℝ} (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ L ≥ (1 : ℝ), ∃ ρ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ρ,
      ∀ (T s : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ),
      LateFlow P C T F Jst → T ≤ s →
      (∀ y, F.absU s y ≤ C * ε ∧ F.absDU 1 s y ≤ C * ε ^ (3 / 2 : ℝ)) →
      (∀ y, F.absDU 2 s y ≤ 2 * C * ε) →
      bwPoint P F L κ ε s := by
  obtain ⟨L₀, hL₀, ρ₀, hρ₀, hpt⟩ := qsPointwise P hC hκ
  obtain ⟨M₁, hM₁, δ₁, hδ₁, hc₁⟩ := qsCoefficients P
  obtain ⟨M₂, hM₂, δ₂, hδ₂, hc₂⟩ := bwCoefficients P
  have hC₀ : 0 < C := by linarith
  have hα := P.α_pos
  have hμ := P.μ₁_pos
  have hD := qsDpos P
  have hγ := qsGamma P
  have hg : 0 < Real.sqrt P.γ := Real.sqrt_pos.2 hγ
  have hcp : 0 < P.cp := div_pos hγ (sub_pos.2 P.one_lt_γ)
  have hk : 0 < bwK P := by unfold bwK; positivity
  let M := M₁ + M₂
  have hM₀ : 0 < M := by unfold M; linarith
  have hMM : M₁ ≤ M := by unfold M; linarith
  have hMM' : M₂ ≤ M := by unfold M; linarith
  let k := bwK P
  let a₂ := C * (1 + P.α)
  let a₁ := C * (1 + 2 * P.α)
  let a₃ := L₀ * (C + 1)
  let E₀ := |qsA P| + |qsB P|
  let a₄ := 1 + M₁ * M₁ + M₁ * C
  let dc := qsDtConst P C M₁
  let a₅ := dc + P.α * (P.μ₁ + 2) + P.D * (1 + P.α)
  let R₀ := |qsRemConst P C M₁|
  have hdc : 0 ≤ dc := by unfold dc qsDtConst; positivity
  let Λ := R₀ * (1 + k * a₂) + k * a₂ * M ^ 2 + k * a₁ * L₀ + k * a₃ * a₅ + M ^ 2 * C +
    Real.sqrt P.γ * k + k * Real.sqrt P.γ * (M ^ 2 * C + E₀ * (1 + P.α * C)) + k * M * a₃ +
    2 * k * P.D * (a₄ + (E₀ * C + P.α * a₄ * C + 2 * P.α * E₀ * C))
  let Lt := P.α * (M₁ * C) + 1 + |P.α * (P.μ₁ - P.α)| + P.α
  have hk' : 0 < k := hk
  have hL₀' : 0 < L₀ := by linarith
  have hM₁' : 0 < M₁ := by linarith
  have ha₂ : 0 ≤ a₂ := by unfold a₂; positivity
  have ha₁ : 0 ≤ a₁ := by unfold a₁; positivity
  have ha₃ : 0 ≤ a₃ := by unfold a₃; positivity
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  have ha₄ : 0 ≤ a₄ := by unfold a₄; positivity
  have ha₅ : 0 ≤ a₅ := by unfold a₅; positivity
  have hR₀ : 0 ≤ R₀ := abs_nonneg _
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hLt : 0 ≤ Lt := by unfold Lt; positivity
  let L₁ := L₀ * (1 + k * a₂)
  let L₂ := L₀ + k * (a₃ * a₂)
  have hL₁ : 0 ≤ L₁ := by unfold L₁; positivity
  have hL₂ : 0 ≤ L₂ := by unfold L₂; positivity
  let L := 1 + L₁ + L₂ + Λ + M₂ + Lt
  have l₁ : L₁ ≤ L := by unfold L; linarith
  have l₂ : L₂ ≤ L := by unfold L; linarith
  have l₃ : Λ ≤ L := by unfold L; linarith
  have l₄ : M₂ ≤ L := by unfold L; linarith
  have l₅ : Lt ≤ L := by unfold L; linarith
  refine ⟨L, by unfold L; linarith, min ρ₀ (min 1 (min (δ₁ / C) (δ₂ / C))), by positivity, ?_⟩
  intro ε hε T s F Jst hF hs hsize hsize₂
  have he := hε.1
  have he' := hε.2
  simp only [lt_min_iff] at he'
  obtain ⟨hr₀, he1, hr₁, hr₂⟩ := he'
  have hδ₁' : C * ε < δ₁ := by rw [mul_comm]; exact (lt_div_iff₀ hC₀).mp hr₁
  have hδ₂' : C * ε < δ₂ := by rw [mul_comm]; exact (lt_div_iff₀ hC₀).mp hr₂
  have q := hpt ε ⟨he, hr₀⟩ T s F Jst hF hs hsize
  let e := ε * Real.sqrt ε
  have hert : Real.sqrt ε ≤ 1 := by
    nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg ε]
  have hert' : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg ε]
  have he₀ : 0 ≤ e := by unfold e; positivity
  have hee : ε ^ 2 ≤ e := by unfold e; nlinarith
  have hee' : e ≤ ε := by unfold e; nlinarith
  have hepow : ε ^ (3 / 2 : ℝ) = e := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hU (y : ℝ) : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
  have hd₀ (j : ℕ) (y : ℝ) : 0 ≤ F.absDU j s y := by unfold Flow.absDU; positivity
  have hR₀' (j : ℕ) (y : ℝ) : 0 ≤ F.absDR j s y := by unfold Flow.absDR; positivity
  have hd (y : ℝ) : F.absDU 1 s y ≤ C * ε := by
    refine (hsize y).2.trans ?_
    rw [hepow]
    exact mul_le_mul_of_nonneg_left hee' hC₀.le
  have hpS (y : ℝ) : |F.p s y - 1| ≤ F.absU s y ∧ |F.S s y| ≤ F.absU s y := by
    constructor
    · unfold Flow.absU Flow.p'
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    · unfold Flow.absU
      exact le_add_of_nonneg_left (by positivity)
  have hc (y : ℝ) : qsCoef P M₁ (F.absU s y) (F.p s y) (F.S s y) :=
    hc₁ _ _ _ (hpS y).1 (hpS y).2 ((hsize y).1.trans_lt hδ₁')
  have hc' (y : ℝ) : bwCoef P M₂ (F.absU s y) (F.p s y) (F.S s y) :=
    hc₂ _ _ _ (hpS y).1 (hpS y).2 ((hsize y).1.trans_lt hδ₂')
  have hrp (y : ℝ) : F.rp P s y = F.u s y + qsRiem P (F.p s y) := rfl
  have hrm (y : ℝ) : F.rm P s y = F.u s y - qsRiem P (F.p s y) := rfl
  have hN (y : ℝ) : F.absDU 2 s y ≤ |qsQ F ε s y| + |F.absDR 1 s y| ∧
      ε * F.absDU 1 s y ≤ |qsQ F ε s y| + |F.absDR 1 s y| ∧
      F.absDR 0 s y ≤ |qsQ F ε s y| + |F.absDR 1 s y| ∧
      F.absDR 1 s y ≤ |qsQ F ε s y| + |F.absDR 1 s y| := by
    have h₁ := le_abs_self (qsQ F ε s y)
    have h₂ := le_abs_self (F.absDR 1 s y)
    have h₃ := abs_nonneg (qsQ F ε s y)
    have h₄ := mul_nonneg he.le (hd₀ 1 y)
    unfold qsQ at h₁ h₃ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [hd₀ 2 y, hR₀' 0 y, hR₀' 1 y]
  have hSt (y : ℝ) : |F.St P s y| ≤ a₂ * ε := by
    refine (qsAbsAdd ((hpS y).2.trans (hsize y).1)
      (qsAbsMul (le_of_eq (abs_of_pos hα)) ((qsDUbounds P hF hs y).2.1.trans (hd y)))).trans ?_
    exact le_of_eq (by unfold a₂; ring)
  have hW (y : ℝ) : |qsW P F s y| ≤ a₃ * ε := by
    refine (q.start y).trans ?_
    have h := mul_le_mul_of_nonneg_left (add_le_add (hsize y).1 hee') hL₀'.le
    refine h.trans (le_of_eq (by unfold a₃; ring))
  have hcut (y : ℝ) : |1 - k * F.St P s y| ≤ 1 + k * a₂ := by
    refine (qsAbsSub (le_of_eq abs_one)
      (qsAbsMul (le_of_eq (abs_of_pos hk')) (hSt y))).trans ?_
    have : k * (a₂ * ε) ≤ k * a₂ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) he1.le
    linarith
  refine ⟨q.beta, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine (qsAbsMul (q.flux y) (hcut y)).trans ?_
    have h := mul_le_mul_of_nonneg_right l₁
      (by positivity : 0 ≤ |qsQ F ε s y| + |F.absDR 1 s y|)
    refine le_trans (le_of_eq ?_) h
    unfold L₁
    ring
  · intro y
    obtain ⟨hp₁, hu₁, hS₁, hp₂, hu₂, hS₂⟩ := qsDUbounds P hF hs y
    obtain ⟨hu₃, hRu₂, hRu₁, hRS⟩ := bwThird P hF hs y
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hN y
    obtain ⟨s₁, s₂, s₃⟩ := bwStAxes P hF hs y
    have hNN : |qsQ F ε s y| + |F.absDR 1 s y| ≤
        |qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| + |F.absDR 2 s y| := by
      linarith [abs_nonneg (F.absDU 3 s y), abs_nonneg (F.absDR 2 s y)]
    have b₁ := bwErrorBounds P hF hs hC hM₁ he he1.le y (hsize y).1 (hd y) (hc y)
    have b₁' : |qsRem P F s y - qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y) *
        dy (F.St P) s y| ≤ R₀ * (ε * F.absU s y * F.absDU 1 s y + |F.src s y| +
          ε * (|qsQ F ε s y| + |F.absDR 1 s y|)) := by
      have hn : 0 ≤ ε * F.absU s y * F.absDU 1 s y + |F.src s y| +
          ε * |qsQ F ε s y| + ε * |F.absDR 1 s y| := by
        have := hU y
        have := hd₀ 1 y
        positivity
      refine b₁.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hn).trans ?_)
      exact le_of_eq (by unfold R₀; ring)
    have b₄ : |dy (F.St P) s y| ≤ F.absDU 1 s y + P.α * F.absDU 2 s y := by
      rw [s₂]
      exact qsAbsAdd hS₁ (qsAbsMul (le_of_eq (abs_of_pos hα)) hu₂)
    have b₄' : |dy (F.St P) s y| ≤ a₁ * ε := by
      refine b₄.trans ?_
      have := mul_le_mul_of_nonneg_left (hsize₂ y) hα.le
      unfold a₁
      linarith [hd y]
    have b₆ : |qsW P F s y - F.rp P s y| ≤
        M ^ 2 * F.absU s y ^ 2 + E₀ * F.absDU 1 s y := by
      have h₁ : qsW P F s y - F.rp P s y =
          -((1 - qsH P (F.S s y)) * qsRiem P (F.p s y)) -
          (qsA P * dy F.u s y + qsB P * dy F.S s y) := by
        unfold qsW qsH qsE qsRiem Flow.rp
        ring
      rw [h₁]
      have h₂ := qsAbsMul (hc y).hsmall (hc y).riem
      rw [← abs_neg] at h₂
      refine (qsAbsSub h₂ (qsAbsAdd (qsAbsScale (qsA P) hu₁) (qsAbsScale (qsB P) hS₁))).trans ?_
      have h₃ : M₁ ^ 2 * F.absU s y ^ 2 ≤ M ^ 2 * F.absU s y ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM₁'.le hMM 2) (sq_nonneg _)
      refine le_trans (le_of_eq ?_) (add_le_add_left h₃ _)
      unfold E₀
      ring
    have b₇ : |dy (qsW P F) s y| ≤ a₄ * F.absDU 1 s y + E₀ * F.absDU 2 s y := by
      rw [(qsWaveAxes P hF hs y).2]
      have hG : |qsG P (F.p s y) (F.S s y)| ≤ M₁ * M₁ := by
        unfold qsG
        rw [div_eq_mul_inv]
        exact qsAbsMul (hc y).h (hc y).sound
      have hV : |qsV P (F.p s y) (F.S s y)| ≤ M₁ * C := by
        refine (hc y).v.trans (mul_le_mul_of_nonneg_left ((hsize y).1.trans ?_) hM₁'.le)
        exact mul_le_of_le_one_right hC₀.le he1.le
      refine (qsAbsSub (qsAbsSub (qsAbsAdd (qsAbsAdd hu₁ (qsAbsMul hG hp₁)) (qsAbsMul hV hS₁))
        (qsAbsScale (qsA P) hu₂)) (qsAbsScale (qsB P) hS₂)).trans ?_
      unfold a₄ E₀
      exact le_of_eq (by ring)
    have b₈ : |dt (F.St P) s y - P.D * dy (dy (F.St P)) s y| ≤ a₅ *
        (|qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| + |F.absDR 2 s y|) := by
      rw [s₁, s₃, bwDtDy P hF hs y]
      have ht := qsDtBound P hF hs hC hM₁ he he1.le y (hd y) (hc y).inv
      let N' := |qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| + |F.absDR 2 s y|
      have m₁ : F.absDU 2 s y ≤ N' := n₁.trans hNN
      have m₂ : F.absDU 3 s y ≤ N' := by
        unfold N'
        linarith [le_abs_self (F.absDU 3 s y), abs_nonneg (F.absDR 2 s y),
          abs_nonneg (qsQ F ε s y), abs_nonneg (F.absDR 1 s y)]
      have m₃ : F.absDR 2 s y ≤ N' := by
        unfold N'
        linarith [le_abs_self (F.absDR 2 s y), abs_nonneg (F.absDU 3 s y),
          abs_nonneg (qsQ F ε s y), abs_nonneg (F.absDR 1 s y)]
      have ht' : |dt F.S s y| ≤ dc * N' := ht.trans (mul_le_mul_of_nonneg_left hNN hdc)
      refine (qsAbsSub (qsAbsAdd ht' (qsAbsMul (le_of_eq (abs_of_pos hα))
        (qsAbsSub (qsAbsAdd (qsAbsMul (le_of_eq (abs_of_pos hμ)) (hu₃.trans m₂))
          (hRu₂.trans m₃)) (hp₂.trans m₁)))) (qsAbsMul (le_of_eq (abs_of_pos hD))
          (qsAbsAdd (hS₂.trans m₁) (qsAbsMul (le_of_eq (abs_of_pos hα)) (hu₃.trans m₂))))).trans ?_
      change _ ≤ a₅ * N'
      unfold a₅
      exact le_of_eq (by ring)
    have b₁₂ : |qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y)| ≤
        M ^ 2 * F.absU s y := by
      refine (qsAbsMul (hc y).vel (hc y).v).trans ?_
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM₁'.le hMM 2) (hU y)
      linarith
    have key := bwRemAlgebra (k := k) (g := Real.sqrt P.γ) (D := P.D) (α := P.α) (a₂ := a₂)
      (M := M) (L₀ := L₀) (R₀ := R₀) (a₁ := a₁) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) (E₀ := E₀)
      (C := C) (ε := ε) (U := F.absU s y) (d := F.absDU 1 s y) (e₂ := F.absDU 2 s y)
      (N := |qsQ F ε s y| + |F.absDR 1 s y|)
      (N' := |qsQ F ε s y| + |F.absDR 1 s y| + |F.absDU 3 s y| + |F.absDR 2 s y|)
      (σ := |dy (F.St P) s y|) (r := |F.rm P s y|) (src := |F.src s y|)
      (Rem := qsRem P F s y) (Flux := qsFlux P F s y) (St := F.St P s y)
      (St' := dy (F.St P) s y) (W := qsW P F s y) (W' := dy (qsW P F) s y)
      (Q := dt (F.St P) s y - P.D * dy (dy (F.St P)) s y)
      (vV := qsVel P (F.p s y) (F.S s y) * qsV P (F.p s y) (F.S s y))
      (β := F.betaW P s y) (rp := F.rp P s y) (rm := F.rm P s y)
      (riem := qsRiem P (F.p s y)) (h' := qsVel P (F.p s y) (F.S s y) * qsH' P (F.S s y))
      (c := Real.sqrt P.γ / (2 * P.cp))
      hk'.le hg.le hD.le hα.le ha₂ hM₀.le hL₀'.le hR₀ ha₁ ha₃ ha₄ ha₅ hE₀ hC₀.le he he1.le
      (hU y) (hd₀ 1 y) (hd₀ 2 y) (by positivity) hNN n₁ (abs_nonneg _) (hsize y).1 (hd y)
      (hsize₂ y) rfl rfl (by rw [hrp, hrm]; ring)
      (by unfold k bwK; field_simp; ring)
      b₁' (q.flux y) (hSt y) b₄' b₄ (hW y) b₆ b₇ b₈ (by unfold qsV; ring)
      ((hc' y).react.trans (mul_le_mul_of_nonneg_right hMM' (hU y)))
      ((hc y).riem.trans (mul_le_mul_of_nonneg_right hMM (hU y))) b₁₂
      ((hc y).beta.trans (mul_le_mul_of_nonneg_right hMM (hU y))) rfl
    refine key.trans (mul_le_mul_of_nonneg_right l₃ ?_)
    have := hU y
    have := hd₀ 1 y
    positivity
  · intro y z
    have h₁ : F.rp P s y - bwW P F s z =
        (F.rp P s y - qsW P F s z) + k * (qsW P F s z * F.St P s z) := by
      unfold bwW k
      ring
    rw [h₁]
    have h₂ := qsAbsMul (le_of_eq (abs_of_pos hk')) (qsAbsMul (hW z) (hSt z))
    refine (qsAbsAdd (q.finish y z) h₂).trans ?_
    change L₀ * e * (1 + |z - y|) + _ ≤ L * e * (1 + |z - y|)
    have h₃ := mul_le_mul_of_nonneg_left hee (by positivity : 0 ≤ k * (a₃ * a₂))
    have h₄ : 0 ≤ k * (a₃ * a₂) * e * |z - y| := by positivity
    have h₅ := mul_le_mul_of_nonneg_right l₂ (by positivity : 0 ≤ e * (1 + |z - y|))
    refine le_trans ?_ (h₅.trans (le_of_eq (by ring)))
    unfold L₂
    linarith
  · intro y
    have h₁ : F.rp P s y - F.z P 0 s y = -bwMassF P (F.p s y, F.S s y) := by
      rw [hrp]
      unfold bwMassF Flow.z Flow.τ
      ring
    rw [h₁, abs_neg]
    exact (hc' y).mass.trans (mul_le_mul_of_nonneg_right l₄ (sq_nonneg _))
  · intro y
    have h₁ : F.betaW P s y - (P.γ + 1) / 4 * (F.rp P s y - F.rm P s y) =
        qsVel P (F.p s y) (F.S s y) - Real.sqrt P.γ - (P.γ + 1) / 2 * qsRiem P (F.p s y) := by
      rw [hrp, hrm]
      unfold Flow.betaW qsVel qsE
      ring
    rw [h₁]
    exact (hc' y).speed.trans (mul_le_mul_of_nonneg_right l₄ (by positivity))
  · intro y
    obtain ⟨hp₁, _, _, _, hu₂, _⟩ := qsDUbounds P hF hs y
    obtain ⟨_, _, hRu₁, hRS⟩ := bwThird P hF hs y
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hN y
    have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
    have hpp := hF.solves.p_pos s hs' y
    let N := |qsQ F ε s y| + |F.absDR 1 s y|
    have h₁ : |((F.p s y)⁻¹ - 1) * dy F.p s y| ≤ M₁ * C * N := by
      have h₂ : (F.p s y)⁻¹ - 1 = -((F.p s y)⁻¹ * (F.p s y - 1)) := by
        field_simp
        ring
      rw [h₂]
      have h₃ := qsAbsMul (hc y).inv (hpS y).1
      rw [← abs_neg] at h₃
      refine (qsAbsMul h₃ hp₁).trans ?_
      have h₄ := mul_le_mul_of_nonneg_left (hsize y).1
        (mul_nonneg hM₁'.le (hd₀ 1 y))
      have h₅ := mul_le_mul_of_nonneg_left n₂ (by positivity : 0 ≤ M₁ * C)
      change _ ≤ M₁ * C * N at h₅
      linarith
    have h₆ : F.Ft P s y = P.α * (((F.p s y)⁻¹ - 1) * dy F.p s y) + F.RS s y +
        P.α * (P.μ₁ - P.α) * dy (dy F.u) s y + P.α * dy F.Ru s y := by
      unfold Flow.Ft
      change _ = _ + P.α * (P.μ₁ - P.α) * (dy^[2] F.u) s y + _
      ring
    rw [h₆]
    refine (qsAbsAdd (qsAbsAdd (qsAbsAdd (qsAbsMul (le_of_eq (abs_of_pos hα)) h₁)
      (hRS.trans n₃)) (qsAbsScale (P.α * (P.μ₁ - P.α)) (hu₂.trans n₁)))
      (qsAbsMul (le_of_eq (abs_of_pos hα)) (hRu₁.trans n₄))).trans ?_
    have h := mul_le_mul_of_nonneg_right l₅ (by positivity : 0 ≤ N)
    refine le_trans (le_of_eq ?_) h
    unfold Lt N
    ring

end

end BecomesWavesAux

end DiffusionWaves
