-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTc

public import DiffusionWaves.Kinetic.FluidBoundsAuxTd

public import DiffusionWaves.Kinetic.FluidBoundsAuxTf

import Mathlib.Tactic

@[expose] public section

/-!
# The integrals of the densities over the time
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The integral over the times in `[u, v]`. -/
noncomputable def Wd (P : ℝ → ℝ → ℝ≥0∞) (u v : ℝ) : ℝ≥0∞ := ∫⁻ r in Icc u v, ∫⁻ x, P r x

lemma Jt_Wd (P : ℝ → ℝ → ℝ≥0∞) (t : ℝ) : Jt P t = Wd P (t - 1) t := rfl

lemma Wd_add {P Q : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (u v : ℝ) :
    Wd (fun r x => P r x + Q r x) u v = Wd P u v + Wd Q u v := by
  have m : Measurable fun r => ∫⁻ x, P r x := hP.lintegral_prod_right'
  unfold Wd
  rw [← lintegral_add_left m]
  exact lintegral_congr fun r => lintegral_add_left (hP.comp measurable_prodMk_left) _

lemma Wd_mul {P : ℝ → ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (u v : ℝ) : Wd (fun r x => c * P r x) u v = c * Wd P u v := by
  unfold Wd
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun r => lintegral_const_mul' _ _ hc

lemma Wd_mono {P Q : ℝ → ℝ → ℝ≥0∞} (h : ∀ r x, P r x ≤ Q r x) (u v : ℝ) : Wd P u v ≤ Wd Q u v :=
  lintegral_mono fun r => lintegral_mono fun x => h r x

lemma Wd_sub (P : ℝ → ℝ → ℝ≥0∞) {u v u' v' : ℝ} (hu : u' ≤ u) (hv : v ≤ v') : Wd P u v ≤ Wd P u' v' := lintegral_mono_set (Icc_subset_Icc hu hv)

lemma Jt_time {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t₁ t₂ : ℝ) : (∫⁻ t in Icc t₁ t₂, Jt P t) ≤ Wd P (t₁ - 1) t₂ :=
  time_int (p := fun r => ∫⁻ x, P r x) hP.lintegral_prod_right' t₁ t₂

lemma two_add {a b : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ ENNReal.ofReal x) (hb : b ≤ ENNReal.ofReal y) :
    a + b ≤ ENNReal.ofReal (x + y) := by rw [ENNReal.ofReal_add hx hy]; exact add_le_add ha hb

section Dens

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b) (hγ : 0 < γ) (hC : 0 ≤ C) {u v X : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ T)
  (hX : Real.exp (-(γ * (u - a))) ≤ X)

include hS hT hγ hC hu huv hv

include hX in

lemma wR : Wd (pR p a T d₁) u v ≤ ENNReal.ofReal (C * X) :=
  (cR hS hT hγ hC hu hv).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hX hC))

include hX in

lemma wS : Wd (pS a T s) u v ≤ ENNReal.ofReal (C * (C * X)) := by
  refine (cS hS hT hu hv).trans ?_
  rw [ENNReal.ofReal_mul hC]
  exact mul_le_mul' le_rfl (wR hS hT hγ hC hu huv hv hX)

lemma part_le {F G : ℝ → ℝ} (hF : IntervalIntegrable F volume u v) (hG : IntervalIntegrable G volume u v) (h : ∀ r, F r ≤ G r) {Z : ℝ}
    (hZ : ∫ r in u..v, G r ≤ Z) {Q : ℝ≥0∞} (hQ : Q ≤ ENNReal.ofReal SplitAux.nu0⁻¹ * ENNReal.ofReal (∫ r in u..v, F r)) :
    Q ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * Z) := by
  refine hQ.trans ?_
  rw [← ENNReal.ofReal_mul (inv_pos.mpr SplitAux.nu0_pos).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on huv hF hG fun r _ => h r).trans hZ)
    (inv_pos.mpr SplitAux.nu0_pos).le)

lemma D_int' : IntervalIntegrable (fun r => psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v)) volume u v ∧
    IntervalIntegrable (fun r => psq 1 (dX^[3] (g r))) volume u v ∧
    IntervalIntegrable (fun r => psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v)) volume u v := by
  obtain ⟨i1, i2, i3⟩ := five_int hS hT hγ hC
  have sub : ∀ {F : ℝ → ℝ}, IntervalIntegrable F volume a T → IntervalIntegrable F volume u v := fun hF =>
    hF.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hT.1]; exact Icc_subset_Icc hu hv)
  exact ⟨sub i3, sub (i1 3), sub (i2 2)⟩

include hX in

/-- The density for the second derivatives and the errors. -/
lemma wPA (hD : ∫ r in u..v, D1 g s r ≤ X) {η : ℝ} (hη : η ^ 2 * (∫ r in u..v, Del g r) ≤ X) :
    Wd (PA p a T d₁ g s η) u v ≤ ENNReal.ofReal ((C + C * C + 4 * SplitAux.nu0⁻¹) * X) := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have X0 : 0 ≤ X := (Real.exp_pos _).le.trans hX
  obtain ⟨j1, j2, j3, j4, j5⟩ := D_int hS hT hγ hC hu huv hv
  obtain ⟨k1, k2, k3⟩ := D_int' hS hT hγ hC hu huv hv
  have n1 : ∀ r, 0 ≤ psq 1 (dX^[2] (g r)) := fun r => psq_nonneg _ _
  have n2 : ∀ r, 0 ≤ psq 1 (fun x v => dX (g r) x v - Proj (dX (g r) x) v) := fun r => psq_nonneg _ _
  have n3 : ∀ r, 0 ≤ psq 1 (fun x v => gT g s r x v - Proj (gT g s r x) v) := fun r => psq_nonneg _ _
  have w1 := wR hS hT hγ hC hu huv hv hX
  have w2 := wS hS hT hγ hC hu huv hv hX
  have w3 : Wd (pT a T g s) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) :=
    part_le hS hT hγ hC hu huv hv k1 j1 (fun r => by unfold D1; linarith [n1 r, n2 r]) hD (cT hS hT hγ hC hu huv hv)
  have w4 : Wd (pW a T g 1) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) :=
    part_le hS hT hγ hC hu huv hv j5 j1 (fun r => by unfold D1; linarith [n1 r, n3 r]) hD (cW hS hT 1 hu huv hv)
  have w5 : Wd (fun r x => nn 0 (Dg a T g 2 r x)) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) :=
    (Wd_mono (fun r x => nn_mono (by norm_num) _) u v).trans
      (part_le hS hT hγ hC hu huv hv j4 j1 (fun r => by unfold D1; linarith [n2 r, n3 r]) hD (cG hS hT 2 hu huv hv))
  have w6 : Wd (fun r x => ENNReal.ofReal (η ^ 2) * pG a T g 1 r x) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) := by
    rw [Wd_mul ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (cG hS hT 1 hu huv hv)).trans ?_
    rw [← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc η ^ 2 * (SplitAux.nu0⁻¹ * ∫ r in u..v, psq 1 (dX^[1] (g r))) = SplitAux.nu0⁻¹ * (η ^ 2 * ∫ r in u..v, Del g r) := by
          rw [show (fun r => psq 1 (dX^[1] (g r))) = Del g from rfl]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hη hn.le
  have z1 : 0 ≤ C * X := by positivity
  have z2 : 0 ≤ C * (C * X) := by positivity
  have z3 : 0 ≤ SplitAux.nu0⁻¹ * X := by positivity
  unfold PA
  rw [Wd_add (m_R hS hT), Wd_add (m_S hS hT), Wd_add (m_T hS hT), Wd_add (m_W hS hT 1), Wd_add (m_n hS hT 2 0)]
  refine (two_add z1 (by positivity) w1 (two_add z2 (by positivity) w2 (two_add z3 (by positivity) w3 (two_add z3 (by positivity) w4
    (two_add z3 z3 w5 w6))))).trans (le_of_eq ?_)
  congr 1; ring

include hX in

/-- The density for the third derivatives. -/
lemma wPC (hD : ∫ r in u..v, D2 g r ≤ X) {η : ℝ} (hη : η ^ 2 * (∫ r in u..v, psq 1 (dX^[2] (g r))) ≤ X) :
    Wd (PC p a T d₁ g η) u v ≤ ENNReal.ofReal ((C + 3 * SplitAux.nu0⁻¹) * X) := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have X0 : 0 ≤ X := (Real.exp_pos _).le.trans hX
  obtain ⟨j1, j2, j3, j4, j5⟩ := D_int hS hT hγ hC hu huv hv
  obtain ⟨k1, k2, k3⟩ := D_int' hS hT hγ hC hu huv hv
  have n1 : ∀ r, 0 ≤ psq 1 (dX^[3] (g r)) := fun r => psq_nonneg _ _
  have n2 : ∀ r, 0 ≤ psq 1 (fun x v => (dX^[2] (g r)) x v - Proj ((dX^[2] (g r)) x) v) := fun r => psq_nonneg _ _
  have w1 := wR hS hT hγ hC hu huv hv hX
  have w2 : Wd (fun r x => nn 0 (Dg a T g 3 r x)) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) :=
    (Wd_mono (fun r x => nn_mono (by norm_num) _) u v).trans
      (part_le hS hT hγ hC hu huv hv k2 j2 (fun r => by unfold D2; linarith [n2 r]) hD (cG hS hT 3 hu huv hv))
  have w3 : Wd (pW a T g 2) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) :=
    part_le hS hT hγ hC hu huv hv k3 j2 (fun r => by unfold D2; linarith [n1 r]) hD (cW hS hT 2 hu huv hv)
  have w4 : Wd (fun r x => ENNReal.ofReal (η ^ 2) * nn 0 (Dg a T g 2 r x)) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) := by
    rw [Wd_mul ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl ((Wd_mono (fun r x => nn_mono (by norm_num) _) u v).trans (cG hS hT 2 hu huv hv))).trans ?_
    rw [← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc η ^ 2 * (SplitAux.nu0⁻¹ * ∫ r in u..v, psq 1 (dX^[2] (g r))) = SplitAux.nu0⁻¹ * (η ^ 2 * ∫ r in u..v, psq 1 (dX^[2] (g r))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hη hn.le
  have z1 : 0 ≤ C * X := by positivity
  have z3 : 0 ≤ SplitAux.nu0⁻¹ * X := by positivity
  unfold PC
  rw [Wd_add (m_R hS hT), Wd_add (m_n hS hT 3 0), Wd_add (m_W hS hT 2)]
  refine (two_add z1 (by positivity) w1 (two_add z3 (by positivity) w2 (two_add z3 z3 w3 w4))).trans (le_of_eq ?_)
  congr 1; ring

include hX in

/-- The density for the first derivatives, in terms of the dissipation. -/
lemma wPB {Z : ℝ} (hD : ∫ r in u..v, Del g r ≤ Z) : Wd (PB p a T d₁ g) u v ≤ ENNReal.ofReal (C * X + SplitAux.nu0⁻¹ * Z) := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have X0 : 0 ≤ X := (Real.exp_pos _).le.trans hX
  have Z0 : 0 ≤ Z := (intervalIntegral.integral_nonneg huv fun y _ => del_nonneg g y).trans hD
  have w1 := wR hS hT hγ hC hu huv hv hX
  have w2 : Wd (fun r x => nn 0 (Dg a T g 1 r x)) u v ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * Z) :=
    (Wd_mono (fun r x => nn_mono (by norm_num) _) u v).trans
      (part_le hS hT hγ hC hu huv hv (D_int hS hT hγ hC hu huv hv).2.2.1 (D_int hS hT hγ hC hu huv hv).2.2.1 (fun r => le_rfl) hD (cG hS hT 1 hu huv hv))
  unfold PB
  rw [Wd_add (m_R hS hT)]
  exact two_add (by positivity) (by positivity) w1 w2

/-- A bound at every time gives a bound for a unit interval of the time. -/
lemma wsup {j : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) (h1 : v - u ≤ 1) (hD : ∀ r ∈ Icc u v, psq 0 (dX^[j] (g r)) ≤ Z) :
    Wd (fun r x => nn 0 (Dg a T g j r x)) u v ≤ ENNReal.ofReal Z := by
  unfold Wd
  refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => ENNReal.ofReal Z) fun r hr =>
    (cE hS hT ⟨hu.trans hr.1, hr.2.trans hv⟩ j).trans (ENNReal.ofReal_le_ofReal (hD r hr))).trans ?_
  rw [setLIntegral_const, Real.volume_Icc]
  refine mul_le_of_le_one_right bot_le ?_
  rw [ENNReal.ofReal_le_one]; exact h1

include hX in

lemma wPB' {Z : ℝ} (hZ : 0 ≤ Z) (h1 : v - u ≤ 1) (hD : ∀ r ∈ Icc u v, psq 0 (dX (g r)) ≤ Z) :
    Wd (PB p a T d₁ g) u v ≤ ENNReal.ofReal (C * X + Z) := by
  have X0 : 0 ≤ X := (Real.exp_pos _).le.trans hX
  unfold PB
  rw [Wd_add (m_R hS hT)]
  exact two_add (by positivity) hZ (wR hS hT hγ hC hu huv hv hX) (wsup hS hT hγ hC hu huv hv (j := 1) hZ h1 hD)

lemma wP0 (h1 : v - u ≤ 1) : Wd (P0 p a T d₁ g) u v ≤ ENNReal.ofReal (C + C) := by
  have hX : Real.exp (-(γ * (u - a))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hu)])
  have h2 := wR hS hT hγ hC hu huv hv hX
  rw [mul_one] at h2
  unfold P0
  rw [Wd_add (m_R hS hT)]
  exact two_add hC hC h2 (wsup hS hT hγ hC hu huv hv (j := 0) hC h1 fun r hr => hS.g_sq r ⟨hu.trans hr.1, (hr.2.trans hv).trans_lt hT.2⟩)

end Dens

lemma bx_Jt (P : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) : bx P t x ≤ Jt P t := lintegral_mono fun _ => setLIntegral_le_lintegral _ _

/-- **The size of the smooth part at a point**, in terms of the energy and of the first moments. -/
theorem g_pt (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) : ∃ K ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ),
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ ε₁ → ∀ t ∈ Icc (a + 1) T,
        (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ X B : ℝ, 0 ≤ X → 0 ≤ B → Jt (PA p a T d₁ g s η) t ≤ ENNReal.ofReal X →
          (∫ r in (t - 1)..t, Del g r) ≤ X → psq 0 (dX (g t)) ≤ X → (∀ j : Fin 9, j ≤ 4 → ∀ x, |mm a b f j t x| ≤ B) →
            ∀ x, vsq 0 (g t x) ≤ K * (X + B ^ 2) := by
  obtain ⟨K, hK, ε₁, hε₁, h1⟩ := g_size H hV hp
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ K = ENNReal.ofReal k := ⟨K.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hK).symm⟩
  have hκ : 0 ≤ k * (SplitAux.nu0⁻¹ + 9) := by positivity
  refine ⟨k * (SplitAux.nu0⁻¹ + 9) + 1, by linarith, ε₁, hε₁, ?_⟩
  intro γ C ε a b T f f₀ d₁ g s hG hS hT hγ hC η hη t ht hDc X B hX hB hPA hDel hE hm x
  have htT : t ∈ Icc a T := ⟨by linarith [ht.1], ht.2⟩
  have ha1 : a ≤ t - 1 := by linarith [ht.1]
  have h2 := h1 hG hS hT hγ hC η hη t ht hDc x
  have b1 : bx (pT a T g s) t x ≤ ENNReal.ofReal X := (bx_Jt _ t x).trans ((Wd_mono (fun r q => by
    unfold PA; exact le_add_left (le_add_left le_self_add)) (t - 1) t).trans hPA)
  have b2 : bx (pS a T s) t x ≤ ENNReal.ofReal X := (bx_Jt _ t x).trans ((Wd_mono (fun r q => by
    unfold PA; exact le_add_left le_self_add) (t - 1) t).trans hPA)
  have b3 : bx (pR p a T d₁) t x ≤ ENNReal.ofReal X := (bx_Jt _ t x).trans ((Wd_mono (fun r q => by
    unfold PA; exact le_self_add) (t - 1) t).trans hPA)
  have b4 : bx (pG a T g 1) t x ≤ ENNReal.ofReal (SplitAux.nu0⁻¹ * X) := by
    refine (bx_Jt _ t x).trans ((cG hS hT 1 ha1 (by linarith) ht.2).trans ?_)
    rw [← ENNReal.ofReal_mul hn.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDel hn.le)
  have b5 : (∫⁻ q in Icc (x - 1) x, nn 0 (Dg a T g 1 t q)) ≤ ENNReal.ofReal X :=
    (setLIntegral_le_lintegral _ _).trans ((cE hS hT htT 1).trans (ENNReal.ofReal_le_ofReal hE))
  have b6 : ∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≤ 4), ENNReal.ofReal (mm a b f j t x ^ 2) ≤ ENNReal.ofReal (5 * B ^ 2) := by
    have hc : (Finset.univ.filter (fun j : Fin 9 => j ≤ 4)).card = 5 := by decide
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (B ^ 2)) fun j hj => ?_).trans (le_of_eq ?_)
    · rw [← sq_abs]
      exact of_mono (abs_nonneg _) (hm j (Finset.mem_filter.mp hj).2 x)
    · rw [hc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
      norm_num
  have h3 := h2.trans (mul_le_mul' le_rfl (two_add (by positivity) (by positivity) (two_add (by positivity) hX (two_add (by positivity) hX (two_add (by positivity) hX
    (two_add hX (by positivity) b1 b4) b2) b3) b5) b6))
  rw [hk, ← ENNReal.ofReal_mul hk0, Dg_mem htT] at h3
  refine (vsq_nn (by positivity) h3).trans ?_
  have z1 : 0 ≤ k * SplitAux.nu0⁻¹ * B ^ 2 := by positivity
  have z2 : 0 ≤ k * X := by positivity
  have z3 : 0 ≤ k * B ^ 2 := by positivity
  nlinarith [sq_nonneg B]

end DiffusionWaves.FT
