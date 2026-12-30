-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The derivatives of the smooth part at late times

Two good times in a long interval make the first derivative small and the second one much smaller.
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma psq_nonneg (k : ℕ) (h : ℝ → Vec3 → ℝ) : 0 ≤ psq k h := integral_nonneg fun z => by
  have := SplitAux.nuM_pos z.2; positivity

/-- What the energy estimates say for one splitting. -/
structure EB (CE c₂ γ a b : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) : Prop where
  tot : ∀ t ∈ Ico a b, IntervalIntegrable (Del g) volume a t ∧ ∫ r in a..t, Del g r ≤ CE
  bar : ∀ t ∈ Ico a b, E1 g s t + E2 g t ≤ CE * mBar c₂ a g t
  loc : ∀ t₀ ∈ Ico a b, ∀ t₁ ∈ Ico t₀ b, ∀ n : ℝ, (∀ t ∈ Icc t₀ t₁, ∀ x, vsq 1 (g t x) ≤ n ^ 2) →
          (∀ t ∈ Icc t₀ t₁, E1 g s t + ∫ r in t₀..t₁, (psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
              psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) ≤
            CE * (E1 g s t₀ + n ^ 2 * (∫ r in t₀..t₁, Del g r) + Real.exp (-(γ * (t₀ - a))))) ∧
          ∀ t ∈ Icc t₀ t₁, E2 g t + ∫ r in t₀..t₁, (psq 1 (dX^[3] (g r)) +
              psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v)) ≤
            CE * (E2 g t₀ + n ^ 2 * (∫ r in t₀..t₁, psq 1 (dX^[2] (g r))) + Real.exp (-(γ * (t₀ - a))))

lemma psq_zero_le {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hS : Split p γ C ε a b f d₁ g s)
    {t : ℝ} (ht : t ∈ Ico a b) (j : ℕ) : Integrable (fun z : Phase => (dX^[j] (g t)) z.1 z.2 ^ 2) ∧
      psq 0 (dX^[j] (g t)) ≤ SplitAux.nu0⁻¹ * psq 1 (dX^[j] (g t)) := by
  obtain ⟨B, hB, -⟩ := hS.g_tame j t ht
  have h1 := (hB t ⟨ht.1, le_rfl⟩).2.1
  have hn := SplitAux.nu0_pos
  have hj : Measurable fun z : Phase => (dX^[j] (g t)) z.1 z.2 := by
    have := FB.Dg_jm hS ht j
    have h2 := this.comp (by fun_prop : Measurable fun z : Phase => (t, z))
    have e : (fun z : Phase => (dX^[j] (g t)) z.1 z.2) = (fun q : ℝ × Phase => FB.Dg a t g j q.1 q.2.1 q.2.2) ∘ fun z : Phase => (t, z) := by
      funext z; simp only [Function.comp]; rw [FB.Dg_mem ⟨ht.1, le_rfl⟩]
    rw [e]; exact h2
  have hnm : Measurable fun z : Phase => nuM z.2 := SplitAux.nuM_meas.comp measurable_snd
  have i0 : Integrable (fun z : Phase => (dX^[j] (g t)) z.1 z.2 ^ 2) := by
    refine (h1.const_mul (SplitAux.nu0 ^ 2)⁻¹).mono' (hj.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hn.le (SplitAux.nu0_le z.2) 2
  have i1 : Integrable (fun z : Phase => nuM z.2 ^ 1 * (dX^[j] (g t)) z.1 z.2 ^ 2) := by
    refine (h1.const_mul SplitAux.nu0⁻¹).mono' ((hnm.pow_const 1).mul (hj.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have h3 := SplitAux.nuM_pos z.2
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, pow_one]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [inv_mul_eq_div, le_div_iff₀ hn, pow_two]
    exact mul_le_mul_of_nonneg_left (SplitAux.nu0_le z.2) h3.le
  refine ⟨i0, ?_⟩
  unfold psq
  rw [← integral_const_mul]
  refine integral_mono (by simpa only [pow_zero, one_mul] using i0) (i1.const_mul _) fun z => ?_
  simp only [pow_zero, one_mul, pow_one]
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [inv_mul_eq_div, one_le_div hn]
  exact SplitAux.nu0_le z.2

lemma fin_arith {CE A k X τ : ℝ} (hCE : 0 ≤ CE) (hA : 0 ≤ A) (hk : 0 ≤ k) (hτ : 0 ≤ τ) :
    CE * (A * X ^ 2 + X * (k * X) + τ) ≤ CE * (A + k + 1) * (X ^ 2 + τ) := by
  have h1 : A * X ^ 2 + X * (k * X) + τ ≤ (A + k + 1) * (X ^ 2 + τ) := by
    have h2 : 0 ≤ (A + k) * τ := by positivity
    nlinarith [sq_nonneg X]
  calc _ ≤ CE * ((A + k + 1) * (X ^ 2 + τ)) := mul_le_mul_of_nonneg_left h1 hCE
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The derivatives at late times.** -/
theorem energy_late {CE c₂ : ℝ} (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) : ∃ K ≥ (1 : ℝ), ∀ {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → EB CE c₂ γ a b g s → 0 < γ → 0 ≤ C → ∀ T ∈ Ico a b, ∀ α₁ β₁ α₂ β₂ w X τ n : ℝ,
      a ≤ α₁ → α₁ + w ≤ β₁ → β₁ ≤ α₂ → α₂ + w ≤ β₂ → β₂ ≤ T → 0 < w → w⁻¹ ≤ X → n ^ 2 ≤ X → Real.exp (-(γ * (α₁ - a))) ≤ τ → τ ≤ X → X ≤ 1 →
        (∀ t ∈ Icc α₁ T, ∀ x, vsq 1 (g t x) ≤ n ^ 2) → ∀ r ∈ Icc β₂ T,
          psq 0 (dX (g r)) ≤ K * X ∧ psq 0 (dX^[2] (g r)) ≤ K * (X ^ 2 + τ) := by
  have hn0 := SplitAux.nu0_pos
  set k₁ := (1 + 2 * CE) / c₂ with hk₁
  have k₁0 : 0 < k₁ := by positivity
  set k₂ := CE * (CE * k₁ + CE + 1) with hk₂
  have k₂0 : 0 < k₂ := by positivity
  set k₃ := CE * (CE * k₁ + k₂ + 1) with hk₃
  have k₃0 : 0 < k₃ := by positivity
  set k₄ := CE * (SplitAux.nu0⁻¹ * (k₂ + k₃) + k₂ + 1) with hk₄
  have k₄0 : 0 < k₄ := by positivity
  refine ⟨k₂ + k₄ + 1, by linarith, ?_⟩
  intro p γ C ε a b f d₁ g s hS hE hγ hC T hT α₁ β₁ α₂ β₂ w X τ n ha h11 h12 h22 h2T hw hwX hnX hτ hτX hX1 hn r hr
  have hX0 : 0 < X := (inv_pos.mpr hw).trans_le hwX
  have hτ0 : 0 < τ := (Real.exp_pos _).trans_le hτ
  obtain ⟨i2, iW, iT⟩ := five_int hS hT hγ hC
  have haT := hT.1
  -- a good time for the energies
  obtain ⟨hD, hDle⟩ := hE.tot T hT
  obtain ⟨s₁, hs₁, hs₁m⟩ := mean_small (m := mBar c₂ a g) hc₂ hD (fun r => psq_nonneg _ _) hDle (fun t _ => rfl) ha
    (by linarith : α₁ < β₁) (by linarith : β₁ ≤ T)
  have m1 : mBar c₂ a g s₁ ≤ k₁ * X := hs₁m.trans (by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hwX) k₁0.le
    exact inv_anti₀ hw (by linarith))
  have has₁ : a ≤ s₁ := ha.trans hs₁.1
  have hs₁T : s₁ ≤ T := hs₁.2.trans (by linarith)
  have hs₁b : s₁ ∈ Ico a b := ⟨has₁, hs₁T.trans_lt hT.2⟩
  have hE1n : ∀ t, 0 ≤ E1 g s t := fun t => add_nonneg (add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)) (psq_nonneg _ _)
  have hE2n : ∀ t, 0 ≤ E2 g t := fun t => add_nonneg (psq_nonneg _ _) (psq_nonneg _ _)
  have b0 := hE.bar s₁ hs₁b
  have b1 : E1 g s s₁ + E2 g s₁ ≤ CE * k₁ * X := b0.trans (by rw [mul_assoc]; gcongr)
  have hexp : ∀ q, α₁ ≤ q → Real.exp (-(γ * (q - a))) ≤ τ := fun q hq => (Real.exp_le_exp.mpr (by nlinarith)).trans hτ
  obtain ⟨l1, l2⟩ := hE.loc s₁ hs₁b T ⟨hs₁T, hT.2⟩ n fun t ht => hn t ⟨hs₁.1.trans ht.1, ht.2⟩
  have sub : ∀ {F : ℝ → ℝ} {u v : ℝ}, IntervalIntegrable F volume a T → a ≤ u → u ≤ v → v ≤ T → IntervalIntegrable F volume u v := fun hF hu huv hv =>
    hF.mono_set (by rw [uIcc_of_le huv, uIcc_of_le haT]; exact Icc_subset_Icc hu hv)
  have mono : ∀ {F : ℝ → ℝ} {u v u' v' : ℝ}, IntervalIntegrable F volume a T → (∀ r, 0 ≤ F r) → a ≤ u' → u' ≤ u → u ≤ v → v ≤ v' → v' ≤ T →
      ∫ r in u..v, F r ≤ ∫ r in u'..v', F r := fun hF h0 h1 h2 h3 h4 h5 =>
    intervalIntegral.integral_mono_interval h2 h3 h4 (Eventually.of_forall h0) (sub hF h1 (h2.trans (h3.trans h4)) h5)
  set P2 : ℝ → ℝ := fun r => psq 1 (dX^[2] (g r)) with hP2
  set P3 : ℝ → ℝ := fun r => psq 1 (dX^[3] (g r)) with hP3
  set W1 : ℝ → ℝ := fun r => psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) with hW1
  set W2 : ℝ → ℝ := fun r => psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v) with hW2
  set WT : ℝ → ℝ := fun r => psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v) with hWT
  have n2 : ∀ r, 0 ≤ P2 r := fun r => psq_nonneg _ _
  have n3 : ∀ r, 0 ≤ P3 r := fun r => psq_nonneg _ _
  have nW1 : ∀ r, 0 ≤ W1 r := fun r => psq_nonneg _ _
  have nW2 : ∀ r, 0 ≤ W2 r := fun r => psq_nonneg _ _
  have nWT : ∀ r, 0 ≤ WT r := fun r => psq_nonneg _ _
  have iP2 : IntervalIntegrable P2 volume a T := i2 2
  have iP3 : IntervalIntegrable P3 volume a T := i2 3
  have iW1 : IntervalIntegrable W1 volume a T := iW 1
  have iW2 : IntervalIntegrable W2 volume a T := iW 2
  have iWT : IntervalIntegrable WT volume a T := iT
  -- the first derivative
  have dD : ∫ r in s₁..T, Del g r ≤ CE := (mono hD (fun r => psq_nonneg _ _) le_rfl has₁ hs₁T le_rfl le_rfl).trans hDle
  have r1 : CE * (E1 g s s₁ + n ^ 2 * (∫ r in s₁..T, Del g r) + Real.exp (-(γ * (s₁ - a)))) ≤ k₂ * X := by
    have e1 : E1 g s s₁ ≤ CE * k₁ * X := by linarith [hE2n s₁]
    have e2 : n ^ 2 * (∫ r in s₁..T, Del g r) ≤ X * CE :=
      mul_le_mul hnX dD (intervalIntegral.integral_nonneg hs₁T fun r _ => psq_nonneg _ _) hX0.le
    have e3 := (hexp s₁ hs₁.1).trans hτX
    calc _ ≤ CE * (CE * k₁ * X + X * CE + X) := by gcongr
      _ = _ := by rw [hk₂]; ring
  have c1 : ∀ t ∈ Icc s₁ T, E1 g s t + ∫ r in s₁..T, (P2 r + W1 r + WT r) ≤ k₂ * X := fun t ht => (l1 t ht).trans r1
  have c2 : ∫ r in s₁..T, P2 r ≤ ∫ r in s₁..T, (P2 r + W1 r + WT r) :=
    intervalIntegral.integral_mono_on hs₁T (sub iP2 has₁ hs₁T le_rfl) (sub ((iP2.add iW1).add iWT) has₁ hs₁T le_rfl) fun r _ => by linarith [nW1 r, nWT r]
  have J2 : ∫ r in s₁..T, P2 r ≤ k₂ * X := by linarith [c1 s₁ ⟨le_rfl, hs₁T⟩, hE1n s₁]
  have J2n : 0 ≤ ∫ r in s₁..T, P2 r := intervalIntegral.integral_nonneg hs₁T fun r _ => n2 r
  -- the second derivative
  have r2 : CE * (E2 g s₁ + n ^ 2 * (∫ r in s₁..T, P2 r) + Real.exp (-(γ * (s₁ - a)))) ≤ k₃ * X := by
    have e1 : E2 g s₁ ≤ CE * k₁ * X := by linarith [hE1n s₁]
    have e2 : n ^ 2 * (∫ r in s₁..T, P2 r) ≤ 1 * (k₂ * X) := mul_le_mul (hnX.trans hX1) J2 J2n zero_le_one
    have e3 := (hexp s₁ hs₁.1).trans hτX
    calc _ ≤ CE * (CE * k₁ * X + 1 * (k₂ * X) + X) := by gcongr
      _ = _ := by rw [hk₃]; ring
  have c3 : ∫ r in s₁..T, P3 r ≤ ∫ r in s₁..T, (P3 r + W2 r) :=
    intervalIntegral.integral_mono_on hs₁T (sub iP3 has₁ hs₁T le_rfl) (sub (iP3.add iW2) has₁ hs₁T le_rfl) fun r _ => by linarith [nW2 r]
  have J3 : ∫ r in s₁..T, P3 r ≤ k₃ * X := by linarith [(l2 s₁ ⟨le_rfl, hs₁T⟩).trans r2, hE2n s₁]
  have h12' : s₁ ≤ α₂ := hs₁.2.trans h12
  have hαβ : α₂ < β₂ := by linarith
  have J23 : ∫ r in α₂..β₂, (P2 r + P3 r) ≤ (k₂ + k₃) * X := by
    refine (mono (iP2.add iP3) (fun r => add_nonneg (n2 r) (n3 r)) has₁ h12' hαβ.le h2T le_rfl).trans ?_
    rw [intervalIntegral.integral_add (sub iP2 has₁ hs₁T le_rfl) (sub iP3 has₁ hs₁T le_rfl)]
    linarith
  obtain ⟨s₂, hs₂, hs₂m⟩ := small_value hαβ (sub (iP2.add iP3) (has₁.trans h12') hαβ.le h2T) J23
  have has₂ : a ≤ s₂ := has₁.trans (h12'.trans hs₂.1)
  have hs₂T : s₂ ≤ T := hs₂.2.trans h2T
  have hs₂b : s₂ ∈ Ico a b := ⟨has₂, hs₂T.trans_lt hT.2⟩
  have m2 : P2 s₂ + P3 s₂ ≤ (k₂ + k₃) * X ^ 2 := by
    refine hs₂m.trans ?_
    have : (β₂ - α₂)⁻¹ ≤ X := (inv_anti₀ hw (by linarith)).trans hwX
    calc _ = (k₂ + k₃) * X * (β₂ - α₂)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (k₂ + k₃) * X * X := by gcongr
      _ = _ := by ring
  have m3 : E2 g s₂ ≤ SplitAux.nu0⁻¹ * (k₂ + k₃) * X ^ 2 := by
    have h1 := (psq_zero_le hS hs₂b 2).2
    have h2 := (psq_zero_le hS hs₂b 3).2
    calc E2 g s₂ ≤ SplitAux.nu0⁻¹ * P2 s₂ + SplitAux.nu0⁻¹ * P3 s₂ := add_le_add h1 h2
      _ = SplitAux.nu0⁻¹ * (P2 s₂ + P3 s₂) := by ring
      _ ≤ SplitAux.nu0⁻¹ * ((k₂ + k₃) * X ^ 2) := by gcongr
      _ = _ := by ring
  have hs₁s₂ : s₁ ≤ s₂ := h12'.trans hs₂.1
  obtain ⟨-, l4⟩ := hE.loc s₂ hs₂b T ⟨hs₂T, hT.2⟩ n fun t ht => hn t ⟨hs₁.1.trans (hs₁s₂.trans ht.1), ht.2⟩
  have hrs : r ∈ Icc s₂ T := ⟨hs₂.2.trans hr.1, hr.2⟩
  have r3 : E2 g r ≤ k₄ * (X ^ 2 + τ) := by
    have e0 := l4 r hrs
    have e1 : 0 ≤ ∫ r in s₂..T, (P3 r + W2 r) := intervalIntegral.integral_nonneg hs₂T fun r _ => add_nonneg (n3 r) (nW2 r)
    have e2 : n ^ 2 * (∫ r in s₂..T, P2 r) ≤ X * (k₂ * X) :=
      mul_le_mul hnX ((mono iP2 n2 has₁ hs₁s₂ hs₂T le_rfl le_rfl).trans J2) (intervalIntegral.integral_nonneg hs₂T fun r _ => n2 r) hX0.le
    have e3 := hexp s₂ (hs₁.1.trans hs₁s₂)
    calc E2 g r ≤ E2 g r + ∫ r in s₂..T, (P3 r + W2 r) := le_add_of_nonneg_right e1
      _ ≤ _ := e0
      _ ≤ CE * (SplitAux.nu0⁻¹ * (k₂ + k₃) * X ^ 2 + X * (k₂ * X) + τ) := by gcongr
      _ ≤ _ := by rw [hk₄]; exact fin_arith (by linarith) (by positivity) k₂0.le hτ0.le
  have hX2 : 0 ≤ X ^ 2 + τ := by positivity
  constructor
  · have h1 := c1 r ⟨hs₁s₂.trans hrs.1, hrs.2⟩
    have h2 : 0 ≤ ∫ r in s₁..T, (P2 r + W1 r + WT r) := J2n.trans c2
    have h3 : psq 0 (dX (g r)) ≤ E1 g s r := by unfold E1; linarith [psq_nonneg 0 (dX^[2] (g r)), psq_nonneg 0 (gT g s r)]
    nlinarith
  · have h3 : psq 0 (dX^[2] (g r)) ≤ E2 g r := by unfold E2; linarith [psq_nonneg 0 (dX^[3] (g r))]
    refine h3.trans (r3.trans (mul_le_mul_of_nonneg_right (by linarith) hX2))

end DiffusionWaves.GF
