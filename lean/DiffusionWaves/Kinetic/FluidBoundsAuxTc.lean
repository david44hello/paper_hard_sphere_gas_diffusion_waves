-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTa

public import DiffusionWaves.Kinetic.FluidBoundsAuxTb

public import Mathlib.Algebra.Order.Chebyshev

import Mathlib.Tactic

@[expose] public section

/-!
# The integrals in the mass coordinate

The squares of the norms of the flow, of its derivatives and of its errors at a time `t` are bounded by integrals of the smooth part and of the
rough part over the times in `[t - 1, t]`.
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The integral over the times in `[t - 1, t]`. -/
noncomputable def Jt (P : ℝ → ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ r in Icc (t - 1) t, ∫⁻ x, P r x

lemma Jt_bx {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t : ℝ) : (∫⁻ x, bx P t x) = Jt P t := bx_int hP t

lemma iter_dy (K : ℝ → ℝ → ℝ) (t : ℝ) (j : ℕ) : deriv^[j] (K t) = (dy^[j] K) t := by
  induction j generalizing K with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (dy K)

/-! ### Squares of sums -/

lemma of_sq2 (x y : ℝ) : ENNReal.ofReal ((x + y) ^ 2) ≤ 2 * (ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (y ^ 2)) := by
  rw [mul_add]; exact ofReal_add_sq x y

/-- A sum of terms with squares at most `K B`. -/
lemma of_sq2_le {x y : ℝ} {K L B : ℝ≥0∞} (hx : ENNReal.ofReal (x ^ 2) ≤ K * B) (hy : ENNReal.ofReal (y ^ 2) ≤ L * B) :
    ENNReal.ofReal ((x + y) ^ 2) ≤ 2 * (K + L) * B := by
  refine (of_sq2 x y).trans ?_
  rw [mul_assoc, add_mul]
  gcongr

lemma of_smul_le {x c : ℝ} {K B : ℝ≥0∞} (hx : ENNReal.ofReal (x ^ 2) ≤ K * B) : ENNReal.ofReal ((c * x) ^ 2) ≤ ENNReal.ofReal (c ^ 2) * K * B := by
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c), mul_assoc]
  gcongr

lemma of_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (y ^ 2) :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h 2)

/-! ### The moments -/

/-- The sums of the derivatives of the moments. -/
lemma s_pt {p : ℝ} (hp : 6 < p) (j : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ t ∈ Icc (a + 1) T,
      ∀ o : MomT, (∀ k x, mm a b f k t x = o.m k x) → ∀ x,
        ENNReal.ofReal (o.s j x ^ 2) ≤ K * bx (fun r x => pR p a T d₁ r x + nn 0 (Dg a T g j r x)) t x := by
  obtain ⟨K, hK, h1⟩ := mm_sq hp j
  refine ⟨9 * (9 * K), ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hK), ?_⟩
  intro γ C ε a b T f f₀ d₁ g s hG hS hT t ht o ho x
  have hm : ∀ k, deriv^[j] (o.m k) x = (dy^[j] (mm a b f k)) t x := fun k => by
    rw [← iter_dy, show mm a b f k t = o.m k from funext (ho k)]
  have h2 : o.s j x ^ 2 ≤ 9 * ∑ k, ((dy^[j] (mm a b f k)) t x) ^ 2 := by
    unfold MomT.s
    refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs, hm]
    norm_num
  rw [bx_add (pR_jm hS.meas_d₁ p a T)]
  calc ENNReal.ofReal (o.s j x ^ 2) ≤ ENNReal.ofReal (9 * ∑ k, ((dy^[j] (mm a b f k)) t x) ^ 2) := ENNReal.ofReal_le_ofReal h2
    _ = 9 * ∑ k, ENNReal.ofReal (((dy^[j] (mm a b f k)) t x) ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]; norm_num
    _ ≤ 9 * ∑ _k : Fin 9, K * (bx (pR p a T d₁) t x + bx (fun t x => nn 0 (Dg a T g j t x)) t x) := by
        gcongr with k; exact h1 hG hS hT t ht k x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The sums of the derivatives of the moments of the fluxes. -/
lemma f_pt (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) (j : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ t ∈ Icc (a + 1) T,
      ∀ o : MomT, (∀ k x, mm a b f k t x = o.m k x) → ∀ x,
        ENNReal.ofReal (o.f j x ^ 2) ≤ K * bx (fun r x => pR p a T d₁ r x + pW a T g j r x) t x := by
  obtain ⟨K, hK, h1⟩ := mf_sq H hV hp j
  refine ⟨4 * (4 * K), ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hK), ?_⟩
  intro γ C ε a b T f f₀ d₁ g s hG hS hT t ht o ho x
  have hm : ∀ k, deriv^[j] (o.m k) x = (dy^[j] (mm a b f k)) t x := fun k => by
    rw [← iter_dy, show mm a b f k t = o.m k from funext (ho k)]
  have h2 : o.f j x ^ 2 ≤ 4 * ∑ i, ((dy^[j] (mm a b f (fl i))) t x) ^ 2 := by
    have e : o.f j x = ∑ i : Fin 4, |(dy^[j] (mm a b f (fl i))) t x| := by
      rw [Fin.sum_univ_four]; unfold MomT.f; rw [hm, hm, hm, hm]; rfl
    rw [e]
    refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs]
    norm_num
  rw [bx_add (pR_jm hS.meas_d₁ p a T)]
  calc ENNReal.ofReal (o.f j x ^ 2) ≤ ENNReal.ofReal (4 * ∑ i, ((dy^[j] (mm a b f (fl i))) t x) ^ 2) := ENNReal.ofReal_le_ofReal h2
    _ = 4 * ∑ i, ENNReal.ofReal (((dy^[j] (mm a b f (fl i))) t x) ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]; norm_num
    _ ≤ 4 * ∑ _i : Fin 4, K * (bx (pR p a T d₁) t x + bx (pW a T g j) t x) := by
        gcongr with i; exact h1 hG hS hT t ht i x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ### The densities -/

/-- The density for the second derivatives and for the errors. -/
noncomputable def PA (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (η r x : ℝ) : ℝ≥0∞ :=
  pR p a T d₁ r x + (pS a T s r x + (pT a T g s r x + (pW a T g 1 r x + (nn 0 (Dg a T g 2 r x) + ENNReal.ofReal (η ^ 2) * pG a T g 1 r x))))

/-- The density for the first derivatives. -/
noncomputable def PB (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (r x : ℝ) : ℝ≥0∞ := pR p a T d₁ r x + nn 0 (Dg a T g 1 r x)

/-- The density for the third derivatives. -/
noncomputable def PC (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (η r x : ℝ) : ℝ≥0∞ :=
  pR p a T d₁ r x + (nn 0 (Dg a T g 3 r x) + (pW a T g 2 r x + ENNReal.ofReal (η ^ 2) * nn 0 (Dg a T g 2 r x)))

/-- The density for the flow itself. -/
noncomputable def P0 (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (r x : ℝ) : ℝ≥0∞ := pR p a T d₁ r x + nn 0 (Dg a T g 0 r x)

section Meas

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

lemma m_R : Measurable (Function.uncurry (pR p a T d₁)) := pR_jm hS.meas_d₁ p a T

lemma m_n (j m : ℕ) : Measurable (Function.uncurry fun r x => nn m (Dg a T g j r x)) := jm_nn (Dg_jm hS hT j) m

lemma m_G (j : ℕ) : Measurable (Function.uncurry (pG a T g j)) := jm_nn (Dg_jm hS hT j) 1

lemma m_W (j : ℕ) : Measurable (Function.uncurry (pW a T g j)) := jm_nn (jm_orth (Dg_jm hS hT j)) 0

lemma m_T : Measurable (Function.uncurry (pT a T g s)) := jm_nn (jm_orth (Tc_jm hS hT)) 0

lemma m_S : Measurable (Function.uncurry (pS a T s)) := jm_nn (Ds_jm hS hT) 0

lemma m_PA (η : ℝ) : Measurable (Function.uncurry (PA p a T d₁ g s η)) :=
  (m_R hS hT).add ((m_S hS hT).add ((m_T hS hT).add ((m_W hS hT 1).add ((m_n hS hT 2 0).add ((m_G hS hT 1).const_mul _)))))

lemma m_PB : Measurable (Function.uncurry (PB p a T d₁ g)) := (m_R hS hT).add (m_n hS hT 1 0)

lemma m_PC (η : ℝ) : Measurable (Function.uncurry (PC p a T d₁ g η)) :=
  (m_R hS hT).add ((m_n hS hT 3 0).add ((m_W hS hT 2).add ((m_n hS hT 2 0).const_mul _)))

lemma m_P0 : Measurable (Function.uncurry (P0 p a T d₁ g)) := (m_R hS hT).add (m_n hS hT 0 0)

end Meas

lemma bx_le {P P' : ℝ → ℝ → ℝ≥0∞} (h : ∀ r q, P r q ≤ P' r q) (t x : ℝ) : bx P t x ≤ bx P' t x := bx_mono fun r _ q => h r q

lemma le_up {x : ℝ} {K P Q : ℝ≥0∞} (h : ENNReal.ofReal (x ^ 2) ≤ K * P) (hP : P ≤ Q) : ENNReal.ofReal (x ^ 2) ≤ K * Q := h.trans (by gcongr)

/-- The errors in the fluxes at a point in terms of the density. -/
lemma RR_le {p a T η : ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (t x : ℝ) :
    RR p a T d₁ g s η t x ≤ 5 * bx (PA p a T d₁ g s η) t x := by
  have h1 : bx (pT a T g s) t x ≤ bx (PA p a T d₁ g s η) t x := bx_le (fun r q => by
    unfold PA; exact le_add_left (le_add_left le_self_add)) t x
  have h2 : bx (pW a T g 1) t x ≤ bx (PA p a T d₁ g s η) t x := bx_le (fun r q => by
    unfold PA; exact le_add_left (le_add_left (le_add_left le_self_add))) t x
  have h3 : bx (pS a T s) t x ≤ bx (PA p a T d₁ g s η) t x := bx_le (fun r q => by unfold PA; exact le_add_left le_self_add) t x
  have h4 : bx (pR p a T d₁) t x ≤ bx (PA p a T d₁ g s η) t x := bx_le (fun r q => by unfold PA; exact le_self_add) t x
  have h5 : ENNReal.ofReal (η ^ 2) * bx (pG a T g 1) t x ≤ bx (PA p a T d₁ g s η) t x := by
    rw [← bx_const_mul ENNReal.ofReal_ne_top]
    exact bx_le (fun r q => by unfold PA; exact le_add_left (le_add_left (le_add_left (le_add_left le_add_self)))) t x
  unfold RR
  calc _ ≤ bx (PA p a T d₁ g s η) t x + bx (PA p a T d₁ g s η) t x + bx (PA p a T d₁ g s η) t x + bx (PA p a T d₁ g s η) t x +
        bx (PA p a T d₁ g s η) t x := by gcongr
    _ = _ := by ring

/-! ### The change of variables -/

lemma cv {J : Set ℝ} {V : FluidPar} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT} (h : FD J V Y m F t o)
    {K G : ℝ → ℝ} {A : ℝ} (hK : ∀ y, |K y| ≤ A * G (Xi Y t y)) :
    (∫⁻ y, ENNReal.ofReal (K y ^ 2)) ≤ ENNReal.ofReal (2 * A ^ 2) * ∫⁻ x, ENNReal.ofReal (G x ^ 2) := by
  have h1 : ∀ y, ENNReal.ofReal (K y ^ 2) ≤ ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (G (Xi Y t y) ^ 2) := fun y => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← sq_abs (K y)]
    exact of_mono (abs_nonneg _) (hK y)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.mc.lint h.ht fun x => ENNReal.ofReal (G x ^ 2), mul_comm 2, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  gcongr
  exact h.mc.hi t h.ht x

end DiffusionWaves.FT
