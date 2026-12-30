-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxB

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

lemma young {η : ℝ} (hη : 0 < η) (A x r : ℝ) :
    A * (|x| * |r|) ≤ η * x ^ 2 + A ^ 2 / (4 * η) * r ^ 2 := by
  have h₁ := sq_abs x
  have h₂ := sq_abs r
  have h₃ : η * x ^ 2 + A ^ 2 / (4 * η) * r ^ 2 - A * (|x| * |r|) =
      (2 * η * |x| - A * |r|) ^ 2 / (4 * η) := by
    rw [← h₁, ← h₂]
    field_simp
    ring
  have h₄ : 0 ≤ (2 * η * |x| - A * |r|) ^ 2 / (4 * η) := by positivity
  linarith

/-- The factor of the pressure in the sound wave. -/
noncomputable def qk (P : FluidPar) (x q : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * lsqP₁ ((P.γ - 1) / (2 * P.γ)) x -
    Real.sqrt P.γ * (lsqP₁ (-(1 / P.γ)) x * Real.exp q)

/-- The factor of the square of the pressure. -/
noncomputable def qg (P : FluidPar) (x q : ℝ) : ℝ :=
  -P.γ * (lsqP₂ (-(1 / P.γ)) x * Real.exp q) + (P.γ + 1) / 8 * qk P x q ^ 2

lemma qg_zero (P : FluidPar) : qg P 0 0 = 0 := by
  have hg : 0 < P.γ := lt_trans zero_lt_one P.one_lt_γ
  have hm : P.γ - 1 ≠ 0 := (sub_pos.mpr P.one_lt_γ).ne'
  have hc₂ := Real.sq_sqrt hg.le
  have h₁ : qk P 0 0 = 2 * Real.sqrt P.γ / P.γ := by
    simp only [qk, lsqP₁, lsqFirst, if_true, Real.exp_zero]
    field_simp
    ring
  unfold qg
  rw [h₁]
  simp only [lsqP₂, lsqSecond, if_true, Real.exp_zero]
  rw [div_pow, mul_pow, hc₂]
  field_simp
  ring

lemma q_near (P : FluidPar) {η : ℝ} (hη : 0 < η) : ∃ δ > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ x q : ℝ,
    |x| ≤ δ → |q| ≤ δ → |qg P x q| ≤ η ∧ |qk P x q| ≤ B ∧ |lsqP₁ (-(1 / P.γ)) x| ≤ B ∧
      |lsqP₁ (-(1 / P.γ) - 1) x| ≤ B ∧ |lsqE₁ q| ≤ B ∧ |lsqE₂ q| ≤ B ∧ Real.exp q ≤ 3 ∧
        1 / 2 ≤ 1 + x := by
  have hx : ContinuousAt (fun z : ℝ × ℝ => z.1) (0, 0) := continuousAt_fst
  have hq : ContinuousAt (fun z : ℝ × ℝ => z.2) (0, 0) := continuousAt_snd
  have hp (a : ℝ) : ContinuousAt (fun z : ℝ × ℝ => lsqP₁ a z.1) (0, 0) :=
    (lsq_pow_cont a).1.tendsto.comp hx.tendsto
  have hp₂ (a : ℝ) : ContinuousAt (fun z : ℝ × ℝ => lsqP₂ a z.1) (0, 0) :=
    (lsq_pow_cont a).2.tendsto.comp hx.tendsto
  have he₁ : ContinuousAt (fun z : ℝ × ℝ => lsqE₁ z.2) (0, 0) := lsq_exp_cont.1.tendsto.comp hq.tendsto
  have he₂ : ContinuousAt (fun z : ℝ × ℝ => lsqE₂ z.2) (0, 0) := lsq_exp_cont.2.tendsto.comp hq.tendsto
  have he : ContinuousAt (fun z : ℝ × ℝ => Real.exp z.2) (0, 0) := by fun_prop
  have hk : ContinuousAt (fun z : ℝ × ℝ => qk P z.1 z.2) (0, 0) := by
    unfold qk
    exact (continuousAt_const.mul (hp _)).sub (continuousAt_const.mul ((hp _).mul he))
  have hg : ContinuousAt (fun z : ℝ × ℝ => qg P z.1 z.2) (0, 0) := by
    unfold qg
    exact (continuousAt_const.mul ((hp₂ _).mul he)).add (continuousAt_const.mul (hk.pow 2))
  have bd {f : ℝ × ℝ → ℝ} (hf : ContinuousAt f (0, 0)) : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)),
      |f z| < |f (0, 0)| + 1 := hf.abs.eventually (gt_mem_nhds (lt_add_one _))
  have h₀ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), |qg P z.1 z.2| < η := by
    have h := hg.abs.eventually (gt_mem_nhds (show |qg P 0 0| < η by rw [qg_zero, abs_zero]; exact hη))
    exact h
  have h₁ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), Real.exp z.2 < 3 :=
    he.eventually (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), (-(1 / 2) : ℝ) < z.1 :=
    hx.eventually (lt_mem_nhds (by norm_num))
  have hall := h₀.and ((bd hk).and ((bd (hp (-(1 / P.γ)))).and ((bd (hp (-(1 / P.γ) - 1))).and
    ((bd he₁).and ((bd he₂).and (h₁.and h₂))))))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ / 2, by positivity, 1 + |qk P 0 0| + |lsqP₁ (-(1 / P.γ)) 0| +
    |lsqP₁ (-(1 / P.γ) - 1) 0| + |lsqE₁ 0| + |lsqE₂ 0|, ?_, ?_⟩
  · linarith [abs_nonneg (qk P 0 0), abs_nonneg (lsqP₁ (-(1 / P.γ)) 0),
      abs_nonneg (lsqP₁ (-(1 / P.γ) - 1) 0), abs_nonneg (lsqE₁ 0), abs_nonneg (lsqE₂ 0)]
  · intro x q hx' hq'
    have hd : dist (x, q) ((0 : ℝ), (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      constructor <;> dsimp only <;> linarith
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h hd
    have := abs_nonneg (qk P 0 0)
    have := abs_nonneg (lsqP₁ (-(1 / P.γ)) 0)
    have := abs_nonneg (lsqP₁ (-(1 / P.γ) - 1) 0)
    have := abs_nonneg (lsqE₁ 0)
    have := abs_nonneg (lsqE₂ 0)
    dsimp only at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
    exact ⟨a₁.le, by linarith, by linarith, by linarith, by linarith, by linarith, a₇.le, by linarith⟩

lemma cp_ge (P : FluidPar) : 1 ≤ P.cp := by
  have hm : 0 < P.γ - 1 := sub_pos.mpr P.one_lt_γ
  unfold FluidPar.cp
  rw [le_div_iff₀ hm]
  linarith

/-- The local terms of the sound wave in the normal form. -/
lemma core_form {P : FluidPar} {I : Set ℝ} {F : Flow} (hF : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    lsqCore P F (fun _ _ => 0) s y =
      -P.γ * (lsqP₂ (-(1 / P.γ)) (F.p' s y) * F.p' s y ^ 2 * Real.exp (F.S s y / P.cp) +
        -(1 / P.γ) * F.p' s y * lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp) +
          lsqE₂ (F.S s y / P.cp) * (F.S s y / P.cp) ^ 2) +
      P.D * Real.sqrt P.γ * (lsqP₁ (-(1 / P.γ)) (F.p' s y) * F.p' s y * Real.exp (F.S s y / P.cp) +
        lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp)) * (dy F.S s y / P.cp) +
      (-(Real.sqrt P.γ / P.cp) * P.α * F.p' s y / (1 + F.p' s y) +
        P.D * Real.sqrt P.γ * -(1 / P.γ) *
          (lsqP₁ (-(1 / P.γ) - 1) (F.p' s y) * F.p' s y * Real.exp (F.S s y / P.cp) +
            lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp))) * dy F.p s y := by
  have h := lsq_norm_core_eq hF (Or.inl ⟨rfl, rfl⟩ : lsqChoice P F 1 (fun _ _ => 0)) s hs y
  have hb : lsqNormBeta P (F.p' s y) (F.S s y / P.cp) 1 (lsqVector F s y) = 0 := by
    unfold lsqNormBeta
    ring
  rw [← h]
  unfold lsqNormCore
  dsimp only
  rw [hb, zero_mul, zero_mul, add_zero, add_zero]
  rfl

lemma z_form (P : FluidPar) (F : Flow) (s y : ℝ) :
    F.z P 0 s y = F.u s y + Real.sqrt P.γ * (F.S s y / P.cp -
      (lsqP₁ (-(1 / P.γ)) (F.p' s y) * F.p' s y * Real.exp (F.S s y / P.cp) +
        lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp))) ∧
    F.z P 0 s y = qk P (F.p' s y) (F.S s y / P.cp) * F.p' s y + (F.rm P s y + Real.sqrt P.γ *
      (F.S s y / P.cp - lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp))) := by
  have h₁ : lsqP₁ (-(1 / P.γ)) (F.p' s y) * F.p' s y * Real.exp (F.S s y / P.cp) +
      lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp) = F.τ P s y - 1 :=
    lsq_norm_tau_eq P F s y (-(1 / P.γ))
  have h₂ : lsqP₁ ((P.γ - 1) / (2 * P.γ)) (F.p' s y) * F.p' s y =
      F.p s y ^ ((P.γ - 1) / (2 * P.γ)) - 1 := by
    simpa [Flow.p'] using lsq_pow_id ((P.γ - 1) / (2 * P.γ)) (F.p' s y)
  have h₀ : F.z P 0 s y = F.u s y + Real.sqrt P.γ * (F.S s y / P.cp -
      (lsqP₁ (-(1 / P.γ)) (F.p' s y) * F.p' s y * Real.exp (F.S s y / P.cp) +
        lsqE₁ (F.S s y / P.cp) * (F.S s y / P.cp))) := by
    rw [h₁]
    rfl
  refine ⟨h₀, ?_⟩
  rw [h₀]
  have h₃ : F.rm P s y = F.u s y - 2 * Real.sqrt P.γ / (P.γ - 1) *
      (F.p s y ^ ((P.γ - 1) / (2 * P.γ)) - 1) := rfl
  rw [h₃, ← h₂]
  unfold qk
  ring

set_option maxHeartbeats 1600000 in
/-- The quadratic part of the equation of the sound wave. Up to a small multiple of `|U|²` only the other waves are left. -/
theorem sound_quad (P : FluidPar) {η : ℝ} (hη : 0 < η) : ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ),
    ∀ (I : Set ℝ) (F : Flow), F.Solves P I → ∀ s ∈ I, ∀ y, F.absU s y ≤ δ →
      |lsqCore P F (fun _ _ => 0) s y + (P.γ + 1) / 8 * F.z P 0 s y ^ 2| ≤
        η * F.absU s y ^ 2 + M * (F.rm P s y ^ 2 + F.S s y ^ 2) +
          M * (F.absU s y * F.absDU 1 s y) ∧
      |F.z P 0 s y| ≤ M * F.absU s y := by
  obtain ⟨δ, hδ, B, hB, hn⟩ := q_near P (show 0 < η / 4 by positivity)
  have hg : 0 < P.γ := lt_trans zero_lt_one P.one_lt_γ
  have hα := P.α_pos
  have hcp := cp_ge P
  have hcp₀ : 0 < P.cp := by linarith
  obtain ⟨c, hcd⟩ : ∃ c, c = Real.sqrt P.γ := ⟨_, rfl⟩
  have hc : 0 < c := hcd ▸ Real.sqrt_pos.2 hg
  obtain ⟨h₈, hh₈⟩ : ∃ h, h = (P.γ + 1) / 8 := ⟨_, rfl⟩
  have hh : 0 < h₈ := by rw [hh₈]; positivity
  obtain ⟨m, hmd⟩ : ∃ m, m = 1 + c * (1 + B) := ⟨_, rfl⟩
  have hm : 1 ≤ m := by rw [hmd]; linarith [mul_pos hc (show 0 < 1 + B by linarith)]
  obtain ⟨A₁, hA₁d⟩ : ∃ A, A = 2 * h₈ * B * m := ⟨_, rfl⟩
  have hA₁ : 0 ≤ A₁ := by rw [hA₁d]; positivity
  obtain ⟨M₁, hM₁d⟩ : ∃ M, M = A₁ ^ 2 / (4 * (η / 8)) + 2 * h₈ * m ^ 2 + B ^ 2 / (4 * (η / 4)) + P.γ * B :=
    ⟨_, rfl⟩
  obtain ⟨M₂, hM₂d⟩ : ∃ M, M = |P.D| * c * (4 * B) + c * P.α * 2 + |P.D| * c * (1 / P.γ) * (4 * B) :=
    ⟨_, rfl⟩
  obtain ⟨M₃, hM₃d⟩ : ∃ M, M = 1 + c * (1 + 4 * B) := ⟨_, rfl⟩
  have hM₁ : 0 ≤ M₁ := by rw [hM₁d]; positivity
  have hM₂ : 0 ≤ M₂ := by rw [hM₂d]; positivity
  have hM₃ : 0 ≤ M₃ := by rw [hM₃d]; positivity
  refine ⟨δ, hδ, M₁ + M₂ + M₃, by positivity, ?_⟩
  intro I F hF s hs y hu
  have hcore := core_form hF hs y
  obtain ⟨hz₁, hz₂⟩ := z_form P F s y
  have hN : F.absU s y = |F.p' s y| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| + |F.S s y| := rfl
  have hJ : F.absDU 1 s y = |dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| + |dy F.w₂ s y| +
    |dy F.S s y| := rfl
  rw [(lsq_z_deriv hF s hs y).1] at hJ
  rw [← hcd] at hcore hz₁ hz₂
  rw [← hh₈]
  generalize F.absDU 1 s y = J at hJ ⊢
  generalize F.absU s y = N at hN hu ⊢
  generalize F.rm P s y = r at hz₂ ⊢
  generalize dy F.p s y = py at hJ hcore
  generalize dy F.S s y = Sy at hJ hcore
  generalize F.z P 0 s y = z at hz₁ hz₂ ⊢
  generalize lsqCore P F (fun _ _ => 0) s y = K at hcore ⊢
  generalize F.p' s y = x at hN hcore hz₁ hz₂
  generalize F.u s y = u at hN hz₁
  obtain ⟨q, hqd⟩ : ∃ q, q = F.S s y / P.cp := ⟨_, rfl⟩
  rw [← hqd] at hcore hz₁ hz₂
  have hqS : |q| ≤ |F.S s y| := by
    rw [hqd, abs_div, abs_of_pos hcp₀]
    exact div_le_self (abs_nonneg _) hcp
  generalize F.S s y = S at hN hqS ⊢
  have p₁ := abs_nonneg (F.w₁ s y)
  have p₂ := abs_nonneg (F.w₂ s y)
  have p₃ := abs_nonneg (dy F.w₁ s y)
  have p₄ := abs_nonneg (dy F.w₂ s y)
  have p₅ := abs_nonneg (dy F.u s y)
  have p₆ := abs_nonneg x
  have p₇ := abs_nonneg S
  have p₈ := abs_nonneg u
  have p₉ := abs_nonneg py
  have p₀ := abs_nonneg Sy
  have hxN : |x| ≤ N := by linarith
  have hSN : |S| ≤ N := by linarith
  have huN : |u| ≤ N := by linarith
  have hpJ : |py| ≤ J := by linarith
  have hsJ : |Sy| ≤ J := by linarith
  have hN₀ : 0 ≤ N := p₆.trans hxN
  have hJ₀ : 0 ≤ J := p₉.trans hpJ
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hn x q (hxN.trans hu) ((hqS.trans hSN).trans hu)
  have hB₀ : 0 ≤ B := by linarith
  have hexp := (Real.exp_pos q).le
  have tau {v : ℝ} (hv : |v| ≤ B) : |v * x * Real.exp q + lsqE₁ q * q| ≤ 4 * B * N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hexp]
    have h₁ : |v| * |x| * Real.exp q ≤ B * N * 3 :=
      mul_le_mul (mul_le_mul hv hxN p₆ hB₀) n₇ hexp (by positivity)
    have h₂ : |lsqE₁ q| * |q| ≤ B * N := mul_le_mul n₅ (hqS.trans hSN) (abs_nonneg _) hB₀
    linarith
  have t₁ := tau n₃
  have t₂ := tau n₄
  generalize lsqP₁ (-(1 / P.γ)) x * x * Real.exp q + lsqE₁ q * q = τ₁ at t₁ hcore hz₁
  generalize lsqP₁ (-(1 / P.γ) - 1) x * x * Real.exp q + lsqE₁ q * q = τ₂ at t₂ hcore
  obtain ⟨w, hw⟩ : ∃ w, w = r + c * (q - lsqE₁ q * q) := ⟨_, rfl⟩
  rw [← hw] at hz₂
  have hwb : |w| ≤ m * (|r| + |S|) := by
    rw [hw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hc]
    have h₁ : |q - lsqE₁ q * q| ≤ (1 + B) * |S| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul n₅ hqS (abs_nonneg _) hB₀
      linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hc.le
    have h₃ : 0 ≤ c * (1 + B) * |r| := by positivity
    rw [hmd]
    linarith
  let T := P.D * c * τ₁ * (Sy / P.cp) +
    (-(c / P.cp) * P.α * x / (1 + x) + P.D * c * -(1 / P.γ) * τ₂) * py
  have hid : K + h₈ * z ^ 2 = qg P x q * x ^ 2 + h₈ * (2 * qk P x q * x * w) + h₈ * w ^ 2 +
      x * lsqE₁ q * q - P.γ * lsqE₂ q * q ^ 2 + T := by
    rw [hcore, hz₂]
    unfold qg T
    rw [← hh₈]
    field_simp
    ring
  have e₁ : |qg P x q * x ^ 2| ≤ η / 4 * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_right n₁ (sq_nonneg x)
  have e₂ : |h₈ * (2 * qk P x q * x * w)| ≤ A₁ * (|x| * |r|) + A₁ * (|x| * |S|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hh, abs_two]
    have h₁ : 2 * |qk P x q| * |x| * |w| ≤ 2 * B * |x| * (m * (|r| + |S|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n₂ (by norm_num)) p₆) hwb
        (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hh.le
    rw [hA₁d]
    linarith
  have e₃ : |h₈ * w ^ 2| ≤ 2 * h₈ * m ^ 2 * (r ^ 2 + S ^ 2) := by
    rw [abs_mul, abs_of_pos hh, abs_of_nonneg (sq_nonneg w)]
    have h₁ : w ^ 2 ≤ (m * (|r| + |S|)) ^ 2 := by
      rw [← sq_abs w]
      exact pow_le_pow_left₀ (abs_nonneg _) hwb 2
    have h₂ : (|r| + |S|) ^ 2 ≤ 2 * (r ^ 2 + S ^ 2) := by
      rw [← sq_abs r, ← sq_abs S]
      nlinarith [sq_nonneg (|r| - |S|)]
    have h₃ : w ^ 2 ≤ m ^ 2 * (2 * (r ^ 2 + S ^ 2)) := by
      rw [mul_pow] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    have h₄ := mul_le_mul_of_nonneg_left h₃ hh.le
    linarith
  have e₄ : |x * lsqE₁ q * q| ≤ B * (|x| * |S|) := by
    rw [abs_mul, abs_mul]
    have h₁ : |x| * |lsqE₁ q| * |q| ≤ |x| * B * |S| :=
      mul_le_mul (mul_le_mul_of_nonneg_left n₅ p₆) hqS (abs_nonneg _) (by positivity)
    linarith
  have e₅ : |P.γ * lsqE₂ q * q ^ 2| ≤ P.γ * B * S ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hg, abs_of_nonneg (sq_nonneg q)]
    have h₁ : q ^ 2 ≤ S ^ 2 := sq_le_sq.mpr hqS
    exact mul_le_mul (mul_le_mul_of_nonneg_left n₆ hg.le) h₁ (sq_nonneg _) (by positivity)
  have e₆ : |T| ≤ M₂ * (N * J) := by
    have h₁ : |P.D * c * τ₁ * (Sy / P.cp)| ≤ |P.D| * c * (4 * B * N) * J := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_div, abs_of_pos hcp₀]
      exact mul_le_mul (mul_le_mul_of_nonneg_left t₁ (by positivity))
        ((div_le_self p₀ hcp).trans hsJ) (by positivity) (by positivity)
    have h₂ : |-(c / P.cp) * P.α * x / (1 + x)| ≤ c * P.α * (2 * N) := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hc, abs_of_pos hcp₀,
        abs_of_pos hα, abs_of_pos (by linarith : 0 < 1 + x), div_le_iff₀ (by linarith)]
      have h₃ : c / P.cp ≤ c := div_le_self hc.le hcp
      have h₄ : c / P.cp * P.α * |x| ≤ c * P.α * N :=
        mul_le_mul (mul_le_mul_of_nonneg_right h₃ hα.le) hxN p₆ (by positivity)
      have h₅ : 0 ≤ c * P.α * N := by positivity
      nlinarith
    have h₃ : |P.D * c * -(1 / P.γ) * τ₂| ≤ |P.D| * c * (1 / P.γ) * (4 * B * N) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc, abs_of_pos (by positivity : 0 < 1 / P.γ)]
      exact mul_le_mul_of_nonneg_left t₂ (by positivity)
    have h₄ : |(-(c / P.cp) * P.α * x / (1 + x) + P.D * c * -(1 / P.γ) * τ₂) * py| ≤
        (c * P.α * (2 * N) + |P.D| * c * (1 / P.γ) * (4 * B * N)) * J := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h₂ h₃)) hpJ p₉ (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₄).trans (le_of_eq ?_))
    rw [hM₂d]
    ring
  have y₁ := young (show 0 < η / 8 by positivity) A₁ x r
  have y₂ := young (show 0 < η / 8 by positivity) A₁ x S
  have y₃ := young (show 0 < η / 4 by positivity) B x S
  have hx₂ : x ^ 2 ≤ N ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ p₆ hxN 2
  constructor
  · have g₁ : 0 ≤ A₁ ^ 2 / (4 * (η / 8)) := by positivity
    have g₂ : 0 ≤ (B ^ 2 / (4 * (η / 4)) + P.γ * B) * r ^ 2 := by positivity
    have g₃ : 0 ≤ (M₂ + M₃) * (r ^ 2 + S ^ 2) := by positivity
    have g₄ : 0 ≤ (M₁ + M₃) * (N * J) := by positivity
    have g₅ := mul_le_mul_of_nonneg_left hx₂ hη.le
    have g₆ : 0 ≤ η * x ^ 2 := by positivity
    have hsum : |K + h₈ * z ^ 2| ≤ |qg P x q * x ^ 2| + |h₈ * (2 * qk P x q * x * w)| + |h₈ * w ^ 2| +
        |x * lsqE₁ q * q| + |P.γ * lsqE₂ q * q ^ 2| + |T| := by
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    have hfin : (M₁ + M₂ + M₃) * (r ^ 2 + S ^ 2) + (M₁ + M₂ + M₃) * (N * J) =
        A₁ ^ 2 / (4 * (η / 8)) * r ^ 2 + A₁ ^ 2 / (4 * (η / 8)) * S ^ 2 +
        2 * h₈ * m ^ 2 * (r ^ 2 + S ^ 2) + (B ^ 2 / (4 * (η / 4)) + P.γ * B) * r ^ 2 +
        B ^ 2 / (4 * (η / 4)) * S ^ 2 + P.γ * B * S ^ 2 + (M₂ + M₃) * (r ^ 2 + S ^ 2) +
        (M₁ + M₃) * (N * J) + M₂ * (N * J) := by
      rw [hM₁d]
      ring
    linarith
  · have h₁ : |z| ≤ M₃ * N := by
      rw [hz₁]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hc]
      have h₂ : |q - τ₁| ≤ N + 4 * B * N :=
        (abs_sub _ _).trans (add_le_add (hqS.trans hSN) t₁)
      have h₃ := mul_le_mul_of_nonneg_left h₂ hc.le
      rw [hM₃d]
      linarith
    have h₂ : 0 ≤ (M₁ + M₂) * N := by positivity
    linarith

end PConv

end DiffusionWaves
