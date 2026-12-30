-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTa

public import DiffusionWaves.Kinetic.FluidBoundsAuxTb

import Mathlib.Tactic

@[expose] public section

/-!
# The number `N(t)`, and the size of the moments
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-! ### The largest distance up to the time `t` -/

/-- The numbers that are at least `N₀` and that bound `q` on `[t₀, t]`. -/
def Ns (q : ℝ → ℝ≥0∞) (N₀ t₀ t : ℝ) : Set ℝ := {B : ℝ | N₀ ≤ B ∧ ∀ r ∈ Icc t₀ t, q r ≤ ENNReal.ofReal B}

/-- The largest value of `q` on `[t₀, t]`, and at least `N₀`. -/
noncomputable def Nf (q : ℝ → ℝ≥0∞) (N₀ t₀ t : ℝ) : ℝ := sInf (Ns q N₀ t₀ t)

section Nf

variable {q : ℝ → ℝ≥0∞} {N₀ t₀ t b ε : ℝ}

lemma Ns_bdd : BddBelow (Ns q N₀ t₀ t) := ⟨N₀, fun _ hB => hB.1⟩

lemma Nf_min {B : ℝ} (hB : N₀ ≤ B) (h : ∀ r ∈ Icc t₀ t, q r ≤ ENNReal.ofReal B) : Nf q N₀ t₀ t ≤ B := csInf_le Ns_bdd ⟨hB, h⟩

variable (hq : ∀ t ∈ Ico t₀ b, q t ≤ ENNReal.ofReal ε)

include hq

lemma Ns_mem (ht : t ∈ Ico t₀ b) : max N₀ ε ∈ Ns q N₀ t₀ t :=
  ⟨le_max_left _ _, fun r hr => (hq r ⟨hr.1, hr.2.trans_lt ht.2⟩).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

lemma Nf_ge (ht : t ∈ Ico t₀ b) : N₀ ≤ Nf q N₀ t₀ t := le_csInf ⟨_, Ns_mem hq ht⟩ fun _ hB => hB.1

lemma Nf_le (ht : t ∈ Ico t₀ b) : Nf q N₀ t₀ t ≤ max N₀ ε := csInf_le Ns_bdd (Ns_mem hq ht)

lemma Nf_bd (hN₀ : 0 ≤ N₀) (ht : t ∈ Ico t₀ b) {r : ℝ} (hr : r ∈ Icc t₀ t) : q r ≤ ENNReal.ofReal (Nf q N₀ t₀ t) := by
  have hfin : q r ≠ ⊤ := ((hq r ⟨hr.1, hr.2.trans_lt ht.2⟩).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (le_csInf ⟨_, Ns_mem hq ht⟩ fun B hB => ?_)
  exact ENNReal.toReal_le_of_le_ofReal (hN₀.trans hB.1) (hB.2 r hr)

lemma Nf_mono : MonotoneOn (Nf q N₀ t₀) (Ico t₀ b) := fun _ _ y hy hxy =>
  csInf_le_csInf Ns_bdd ⟨_, Ns_mem hq hy⟩ fun _ hB => ⟨hB.1, fun r hr => hB.2 r ⟨hr.1, hr.2.trans hxy⟩⟩

lemma Nf_start (hb : t₀ < b) (h0 : q t₀ ≤ ENNReal.ofReal N₀) : Nf q N₀ t₀ t₀ = N₀ :=
  le_antisymm (Nf_min le_rfl fun r hr => by rw [le_antisymm hr.2 hr.1]; exact h0) (Nf_ge hq ⟨le_rfl, hb⟩)

end Nf

/-! ### The moments are in `L²` -/

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

/-- The moments of the deviation are in `L²` of the plane. -/
lemma qm_l2 (hG : Gs p ε a b f f₀) (hS : Split p γ C ε a b f d₁ g s) (hγ : 0 < γ) (k : Fin 9) :
    (∫⁻ r, ∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) < ⊤ := by
  obtain ⟨K, hK, h1⟩ := dm_sq hG.hp
  obtain ⟨M, hM, h2⟩ := mg_sq
  have h0 : ∀ r, r ∉ Ico a b → (∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) = 0 := fun r hr => by
    have e : ∀ x, qm a b f k r x = 0 := fun x => by
      unfold qm mF DD
      simp only [indicator_of_notMem hr, zero_mul, integral_zero]
    simp only [e]
    simp
  have hin : ∀ r ∈ Ico a b, (∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) ≤ 2 * K * roughSq p d₁ r + 2 * M * ENNReal.ofReal C := fun r hr => by
    have hrr : r ∈ Icc a r := ⟨hr.1, le_rfl⟩
    have h3 : (∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) ≤ ∫⁻ x, (2 * K * pR p a r d₁ r x + 2 * M * nn 0 (Dg a r g 0 r x)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [qm_split hG hS hr hrr] with x hx
      rw [hx k]
      refine (ofReal_add_sq _ _).trans ?_
      rw [mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul' le_rfl (h1 a r d₁ hS.meas_d₁ k r x)) (mul_le_mul' le_rfl (h2 _ (Dg_meas hS hr 0 r x) k))
    refine h3.trans ?_
    have mR : Measurable fun x => pR p a r d₁ r x := (pR_jm hS.meas_d₁ p a r).comp measurable_prodMk_left
    rw [lintegral_add_left (mR.const_mul _), lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hK),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hM), pR_x hS hrr]
    refine add_le_add le_rfl (mul_le_mul' le_rfl ((cE hS hr hrr 0).trans (ENNReal.ofReal_le_ofReal ?_)))
    exact hS.g_sq r hr
  have e : (∫⁻ r, ∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2)) = ∫⁻ r in Ico a b, ∫⁻ x, ENNReal.ofReal (qm a b f k r x ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ico a b
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, h0 r hr]
  rw [e]
  have h5 : (∫⁻ r in Ico a b, roughSq p d₁ r) ≤ ENNReal.ofReal C := by
    refine le_trans (setLIntegral_mono' measurableSet_Ico fun r hr => ?_) hS.rough_sq
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    have : 0 ≤ r - a := sub_nonneg.mpr hr.1
    positivity
  refine (setLIntegral_mono' measurableSet_Ico hin).trans_lt ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hK), setLIntegral_const]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_ne_top (by norm_num) hK).lt_top (h5.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top).lt_top (by simp)

lemma mm_LC (hG : Gs p ε a b f f₀) (hS : Split p γ C ε a b f d₁ g s) (hγ : 0 < γ) (k : Fin 9) (n : ℕ) : LC univ n (mm a b f k) :=
  mol_LC (hG.qm_av k) (qm_l2 hG hS hγ k) n ts_chi ts_chi

lemma mm_smooth (hG : Gs p ε a b f f₀) (k : Fin 9) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mm a b f k t) :=
  (mol_smooth ts_chi ts_chi (hG.qm_av k)).comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (t, x))

end Kin

/-- The averaged moments and their first derivatives are bounded by the distance in the time before. -/
lemma mm_size {p : ℝ} (hp : 6 < p) : ∃ κ ≥ (1 : ℝ), ∀ {ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Gs p ε a b f f₀ → ∀ t ν : ℝ, 0 ≤ ν →
    (∀ r ∈ Icc (t - 1) t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ν) → ∀ k x,
      |mm a b f k t x| ≤ κ * ν ∧ |(dy^[1] (mm a b f k)) t x| ≤ κ * ν := by
  obtain ⟨A0, hA0, h0⟩ := mol_sup ts_chi ts_chi
  obtain ⟨A1, hA1, h1⟩ := mol_sup ts_chi ts_chi.deriv
  have hc := cq_nonneg p
  have hκ : 0 ≤ (A0 + A1) * cq p := by positivity
  refine ⟨(A0 + A1) * cq p + 1, by linarith, ?_⟩
  intro ε a b f f₀ hG t ν hν hn k x
  have hb : ∀ r ∈ Icc (t - 3 / 4) (t - 1 / 4), ∀ᵐ x, |qm a b f k r x| ≤ cq p * ν := fun r hr =>
    qm_le hp hG.sol.meas (DD_bd' hν fun _ => hn r ⟨by linarith [hr.1], by linarith [hr.2]⟩) k
  have hcν : 0 ≤ cq p * ν := by positivity
  have z0 : 0 ≤ A0 * (cq p * ν) := by positivity
  have z1 : 0 ≤ A1 * (cq p * ν) := by positivity
  constructor
  · refine (h0 _ _ _ t (hG.qm_av k) hcν hb x).trans ?_
    linarith
  · have e : (dy^[1] (mm a b f k)) t x = Mol chi (deriv chi) (qm a b f k) t x := by
      change dy (mm a b f k) t x = _
      unfold mm
      rw [mol_dy ts_chi ts_chi (hG.qm_av k)]
    rw [e]
    refine (h1 _ _ _ t (hG.qm_av k) hcν hb x).trans ?_
    linarith

/-- The norm with the weight `ν` of a function of the class. -/
lemma vsq_dc : ∃ I ≥ (1 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → vsq 1 h ≤ (I * A) ^ 2 := by
  obtain ⟨I, hI, h1⟩ := dc_nn
  have hn1 := SplitAux.nu1_pos
  have hz : 0 ≤ SplitAux.nu1 * I := by positivity
  refine ⟨SplitAux.nu1 * I + 1, by linarith, fun A h H => ?_⟩
  unfold vsq
  refine int_le_of_lint (fun v => by have := SplitAux.nuM_pos v; positivity) (sq_nonneg _) ?_
  have h2 : (∫⁻ v, ENNReal.ofReal (nuM v ^ 1 * h v ^ 2)) ≤ ENNReal.ofReal SplitAux.nu1 * nn 1 h := by
    unfold nn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul hn1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := SplitAux.nuM_le v
    rw [pow_one, pow_one, ← mul_assoc]
    gcongr
  refine h2.trans ((mul_le_mul' le_rfl (h1 1 (by norm_num) A h H)).trans ?_)
  rw [← ENNReal.ofReal_mul hn1.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : SplitAux.nu1 * I ≤ (SplitAux.nu1 * I + 1) ^ 2 := by nlinarith
  calc SplitAux.nu1 * (I * A ^ 2) = SplitAux.nu1 * I * A ^ 2 := by ring
    _ ≤ (SplitAux.nu1 * I + 1) ^ 2 * A ^ 2 := by gcongr
    _ = _ := by ring

/-- The norm without a weight. -/
lemma vsq_nn {h : Vec3 → ℝ} {B : ℝ} (hB : 0 ≤ B) (H : nn 0 h ≤ ENNReal.ofReal B) : vsq 0 h ≤ B := by
  unfold vsq
  refine int_le_of_lint (fun v => by have := SplitAux.nuM_pos v; positivity) hB (le_trans (le_of_eq ?_) H)
  unfold nn
  simp only [pow_zero, one_mul]

end DiffusionWaves.FT
