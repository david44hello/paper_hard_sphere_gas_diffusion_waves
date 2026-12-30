-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxR

import Mathlib.Tactic

@[expose] public section

/-!
# The energies in the notation of the statement
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

lemma zg_eq {a T : ℝ} {g : ℝ → ℝ → Vec3 → ℝ} {r : ℝ} (hr : r ∈ Icc a T) (j : ℕ) : zg a T g r j = dX^[j] (g r) := by
  funext x; exact Dg_mem hr j x

lemma Tt_eq {a T : ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {r : ℝ} (hr : r ∈ Icc a T) : Tt a T g s 0 r = gT g s r := by
  funext x v
  change Lop (Dg a T g 0 r x) v + Gam (Dg a T g 0 r x) (Dg a T g 0 r x) v + Dg a T s 0 r x v - v 0 * Dg a T g 1 r x v = _
  rw [Dg_mem hr, Dg_mem hr, Dg_mem hr]
  rfl

/-- The constants in the comparison of the weights `ν` and `⟨v⟩`. -/
structure Pc (cψ Cψ : ℝ) : Prop where
  hc : 0 < cψ
  hC : 0 < Cψ
  h : ∀ u : ℝ → Vec3 → ℝ, Pm u → NN 1 u < ⊤ → cψ * nD u ≤ psq 1 u ∧ psq 1 u ≤ Cψ * nD u

lemma exists_pc : ∃ cψ Cψ : ℝ, Pc cψ Cψ := by
  obtain ⟨c, hc, C, hC, h⟩ := psq1
  exact ⟨c, C, hc, hC, h⟩

section Kin

variable {p γ C₀ ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C₀ ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

lemma E1_eq {r : ℝ} (hr : r ∈ Icc a T) : E1 g s r = nX (zg a T g r 1) + nX (zg a T g r 2) + nX (Tt a T g s 0 r) := by
  have Z := g_fam hS hT r
  have m1 : Pm (dX (g r)) := by have := Z.mz 1; rwa [zg_eq hr] at this
  have m2 : Pm (dX^[2] (g r)) := by have := Z.mz 2; rwa [zg_eq hr] at this
  have m3 : Pm (gT g s r) := by rw [← Tt_eq hr]; exact pm_of_jm (T_jm hS hT 0) r
  unfold E1
  rw [psq0_eq m1, psq0_eq m2, psq0_eq m3, zg_eq hr, zg_eq hr, Tt_eq hr]
  rfl

lemma E2_eq {r : ℝ} (hr : r ∈ Icc a T) : E2 g r = nX (zg a T g r 2) + nX (zg a T g r 3) := by
  have Z := g_fam hS hT r
  have m2 : Pm (dX^[2] (g r)) := by have := Z.mz 2; rwa [zg_eq hr] at this
  have m3 : Pm (dX^[3] (g r)) := by have := Z.mz 3; rwa [zg_eq hr] at this
  unfold E2
  rw [psq0_eq m2, psq0_eq m3, zg_eq hr, zg_eq hr]
  rfl

lemma Del_eq {r : ℝ} (hr : r ∈ Icc a T) : Del g r = psq 1 (zg a T g r 1) := by rw [zg_eq hr]; rfl

lemma Del_ii : IntervalIntegrable (Del g) volume a T := by
  have h := psq1_ii hT.1 (tn_mono (show 1 ≤ 2 by norm_num) (g_tn2 hS hT 1))
  refine h.congr fun r hr => ?_
  rw [uIoc_of_le hT.1] at hr
  exact (Del_eq hS hT (Ioc_subset_Icc_self hr)).symm

variable {cψ Cψ : ℝ} (P : Pc cψ Cψ)

include P

lemma Del_bd {r : ℝ} (hr : r ∈ Icc a T) : cψ * nD (zg a T g r 1) ≤ Del g r ∧ Del g r ≤ Cψ * nD (zg a T g r 1) := by
  have Z := g_fam hS hT r
  rw [Del_eq hS hT hr]
  exact P.h _ (Z.mz 1) (Z.f1 1)

lemma D2_bd {r : ℝ} (hr : r ∈ Icc a T) : cψ * nD (zg a T g r 2) ≤ psq 1 (dX^[2] (g r)) := by
  have Z := g_fam hS hT r
  rw [← zg_eq hr]
  exact (P.h _ (Z.mz 2) (Z.f1 2)).1

/-- The integral of the dissipation in the first inequality. -/
lemma dis1 (hγ : 0 < γ) (hC₀ : 1 ≤ C₀) {t₀ : ℝ} (h₀ : t₀ ∈ Icc a T) :
    ∫ r in t₀..T, (psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
      psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) ≤
    Cψ * ∫ r in t₀..T, (nD (zg a T g r 2) + nR (zg a T g r 1) + nR (Tt a T g s 0 r)) := by
  have TT : T ∈ Icc t₀ T := right_mem_Icc.mpr h₀.2
  have t2 := tn_mono (show 1 ≤ 2 by norm_num) (g_tn2 hS hT 2)
  have tR := zR_tn hS hT 1
  have tT := TR_tn hS hT hγ hC₀
  have e : ∀ r ∈ uIcc t₀ T, psq 1 (dX^[2] (g r)) + psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) +
      psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v) = psq 1 (Dg a T g 2 r) + psq 1 (pr (zg a T g r 1)) + psq 1 (pr (Tt a T g s 0 r)) := by
    intro r hr
    rw [uIcc_of_le h₀.2] at hr
    have rI : r ∈ Icc a T := ⟨h₀.1.trans hr.1, hr.2⟩
    have e2 : Dg a T g 2 r = dX^[2] (g r) := zg_eq rI 2
    rw [e2, zg_eq rI, Tt_eq rI]
    rfl
  rw [intervalIntegral.integral_congr e, ← intervalIntegral.integral_const_mul]
  have i1 := ((psq1_ii hT.1 t2).add (psq1_ii hT.1 tR)).add (psq1_ii hT.1 tT)
  have i2 := (((z_ii hS hT 2).add (zR_ii hS hT 1)).add (TR_ii hS hT hγ hC₀)).const_mul Cψ
  refine int_mono_ae h₀.2 (ii_sub i1 h₀ TT) (ii_sub i2 h₀ TT) ?_
  have fT : ∀ᵐ r ∂(volume.restrict (Ioc a T)), NN 1 (pr (Tt a T g s 0 r)) < ⊤ := ae_lt_top (jm_NN tT.1 1) tT.2.ne
  have fR : ∀ᵐ r ∂(volume.restrict (Ioc a T)), NN 1 (pr (zg a T g r 1)) < ⊤ := ae_lt_top (jm_NN tR.1 1) tR.2.ne
  filter_upwards [ae_sub fT h₀ TT, ae_sub fR h₀ TT] with r h1 h2
  have Z := g_fam hS hT r
  have k1 := (P.h _ (Z.mz 2) (Z.f1 2)).2
  have k2 := (P.h _ (pm_pr (Z.mz 1)) h2).2
  have k3 := (P.h _ (pm_pr (pm_of_jm (T_jm hS hT 0) r)) h1).2
  change psq 1 (Dg a T g 2 r) ≤ _ at k1
  change _ ≤ Cψ * nR (zg a T g r 1) at k2
  change _ ≤ Cψ * nR (Tt a T g s 0 r) at k3
  linarith

/-- The integral of the dissipation in the second inequality. -/
lemma dis2 {t₀ : ℝ} (h₀ : t₀ ∈ Icc a T) :
    ∫ r in t₀..T, (psq 1 (dX^[3] (g r)) + psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v)) ≤
    Cψ * ∫ r in t₀..T, (nD (zg a T g r 3) + nR (zg a T g r 2)) := by
  have TT : T ∈ Icc t₀ T := right_mem_Icc.mpr h₀.2
  have t2 := tn_mono (show 1 ≤ 2 by norm_num) (g_tn2 hS hT 3)
  have tR := zR_tn hS hT 2
  have e : ∀ r ∈ uIcc t₀ T, psq 1 (dX^[3] (g r)) + psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v) =
      psq 1 (Dg a T g 3 r) + psq 1 (pr (zg a T g r 2)) := by
    intro r hr
    rw [uIcc_of_le h₀.2] at hr
    have rI : r ∈ Icc a T := ⟨h₀.1.trans hr.1, hr.2⟩
    have e2 : Dg a T g 3 r = dX^[3] (g r) := zg_eq rI 3
    rw [e2, zg_eq rI]
    rfl
  rw [intervalIntegral.integral_congr e, ← intervalIntegral.integral_const_mul]
  have i1 := (psq1_ii hT.1 t2).add (psq1_ii hT.1 tR)
  have i2 := ((z_ii hS hT 3).add (zR_ii hS hT 2)).const_mul Cψ
  refine int_mono_ae h₀.2 (ii_sub i1 h₀ TT) (ii_sub i2 h₀ TT) ?_
  have fR : ∀ᵐ r ∂(volume.restrict (Ioc a T)), NN 1 (pr (zg a T g r 2)) < ⊤ := ae_lt_top (jm_NN tR.1 1) tR.2.ne
  filter_upwards [ae_sub fR h₀ TT] with r h2
  have Z := g_fam hS hT r
  have k1 := (P.h _ (Z.mz 3) (Z.f1 3)).2
  have k2 := (P.h _ (pm_pr (Z.mz 2)) h2).2
  change psq 1 (Dg a T g 3 r) ≤ _ at k1
  change _ ≤ Cψ * nR (zg a T g r 2) at k2
  linarith

lemma J1_le {t₀ : ℝ} (h₀ : t₀ ∈ Icc a T) : ∫ r in t₀..T, nD (zg a T g r 1) ≤ 1 / cψ * ∫ r in t₀..T, Del g r := by
  have TT : T ∈ Icc t₀ T := right_mem_Icc.mpr h₀.2
  rw [← intervalIntegral.integral_const_mul]
  refine int_mono_ae h₀.2 (ii_sub (z_ii hS hT 1) h₀ TT) ((ii_sub (Del_ii hS hT) h₀ TT).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have := (Del_bd hS hT P ⟨h₀.1.trans hr.1.le, hr.2⟩).1
  have hc := P.hc
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

lemma J2_le {t₀ : ℝ} (h₀ : t₀ ∈ Icc a T) : ∫ r in t₀..T, nD (zg a T g r 2) ≤ 1 / cψ * ∫ r in t₀..T, psq 1 (dX^[2] (g r)) := by
  have TT : T ∈ Icc t₀ T := right_mem_Icc.mpr h₀.2
  have t2 := tn_mono (show 1 ≤ 2 by norm_num) (g_tn2 hS hT 2)
  have i1 : IntervalIntegrable (fun r => psq 1 (dX^[2] (g r))) volume a T := (psq1_ii hT.1 t2).congr fun r hr => by
    rw [uIoc_of_le hT.1] at hr
    have e2 : Dg a T g 2 r = dX^[2] (g r) := zg_eq (Ioc_subset_Icc_self hr) 2
    simp only [e2]
  rw [← intervalIntegral.integral_const_mul]
  refine int_mono_ae h₀.2 (ii_sub (z_ii hS hT 2) h₀ TT) ((ii_sub i1 h₀ TT).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have := D2_bd hS hT P ⟨h₀.1.trans hr.1.le, hr.2⟩
  have hc := P.hc
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

/-- The mean of the dissipation over the near past. -/
lemma mBar_low (c₂ : ℝ) : Real.exp (-(c₂ * (T - a))) + ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * nD (zg a T g r 1) ≤
    (1 + 1 / cψ) * mBar c₂ a g T := by
  have hc := P.hc
  have haT := hT.1
  have cw : ContinuousOn (fun r => Real.exp (-(c₂ * (T - r)))) (uIcc a T) := (by fun_prop : Continuous fun r => Real.exp (-(c₂ * (T - r)))).continuousOn
  have h1 : ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * nD (zg a T g r 1) ≤ 1 / cψ * ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Del g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine int_mono_ae haT ((z_ii hS hT 1).continuousOn_mul cw) (((Del_ii hS hT).continuousOn_mul cw).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h2 := (Del_bd hS hT P (Ioc_subset_Icc_self hr)).1
    have h3 := Real.exp_pos (-(c₂ * (T - r)))
    have h4 : nD (zg a T g r 1) ≤ 1 / cψ * Del g r := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
    calc _ ≤ Real.exp (-(c₂ * (T - r))) * (1 / cψ * Del g r) := by gcongr
      _ = _ := by ring
  have h2 : 0 ≤ ∫ r in a..T, Real.exp (-(c₂ * (T - r))) * Del g r := intervalIntegral.integral_nonneg haT fun r _ =>
    mul_nonneg (Real.exp_pos _).le (psq1_nonneg _)
  have h3 : 0 ≤ 1 / cψ * Real.exp (-(c₂ * (T - a))) := by positivity
  unfold mBar
  rw [add_mul, one_mul, mul_add]
  linarith

end Kin

end DiffusionWaves.FB.EN
