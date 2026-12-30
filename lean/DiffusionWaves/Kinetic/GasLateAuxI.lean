-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# The functions `n` and `n'`

The errors in the fluxes are derivatives of two functions, up to terms of second order. Both functions and all first derivatives are bounded by one
function `GG`.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The function that bounds all squares. -/
noncomputable def GG (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (ω t x : ℝ) : ℝ≥0∞ :=
  bx (fun r q => nn 0 (Tc a T g s r q)) t x + bx (pG a T g 1) t x + bx (fun r q => nn 0 (Dg a T g 2 r q)) t x +
    ENNReal.ofReal (t ^ 4) * (bx (pS a T s) t x + bx (pR p a T d₁) t x) + ENNReal.ofReal ω * bx (fun r q => nn 0 (Dg a T g 0 r q)) t x

section Order

variable {p a T ω t x : ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

lemma gg_1 (ht : 1 ≤ t) (m1 : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q))) (m2 : Measurable (Function.uncurry (pG a T g 1))) :
    bx (PP a T g s) t x ≤ GG p a T d₁ g s ω t x := by
  have h1 : bx (PP a T g s) t x = bx (fun r q => nn 0 (Tc a T g s r q)) t x + bx (pG a T g 1) t x + bx (pS a T s) t x := by
    have m3 : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q) + pG a T g 1 r q) := m1.add m2
    unfold PP
    rw [bx_add m3, bx_add m1]
  rw [h1]
  unfold GG
  have h2 : bx (pS a T s) t x ≤ ENNReal.ofReal (t ^ 4) * (bx (pS a T s) t x + bx (pR p a T d₁) t x) := by
    have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ 4) := by rw [ENNReal.one_le_ofReal]; exact one_le_pow₀ ht
    calc _ = 1 * bx (pS a T s) t x := (one_mul _).symm
      _ ≤ _ := mul_le_mul' h3 le_self_add
  set A := bx (fun r q => nn 0 (Tc a T g s r q)) t x
  set B := bx (pG a T g 1) t x
  set D := bx (fun r q => nn 0 (Dg a T g 2 r q)) t x
  calc A + B + bx (pS a T s) t x ≤ A + B + ENNReal.ofReal (t ^ 4) * (bx (pS a T s) t x + bx (pR p a T d₁) t x) := by gcongr
    _ ≤ A + B + D + ENNReal.ofReal (t ^ 4) * (bx (pS a T s) t x + bx (pR p a T d₁) t x) := add_le_add le_self_add le_rfl
    _ ≤ _ := le_self_add

lemma gg_T : bx (fun r q => nn 0 (Tc a T g s r q)) t x ≤ GG p a T d₁ g s ω t x :=
  (((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add)

lemma gg_D1 : bx (fun r q => nn 0 (Dg a T g 1 r q)) t x ≤ GG p a T d₁ g s ω t x := by
  have h1 : bx (fun r q => nn 0 (Dg a T g 1 r q)) t x ≤ bx (pG a T g 1) t x := bx_mono fun r _ q => nn_mono (by norm_num) _
  exact h1.trans (((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add)

lemma gg_D2 : bx (fun r q => nn 0 (Dg a T g 2 r q)) t x ≤ GG p a T d₁ g s ω t x := (le_add_self.trans le_self_add).trans le_self_add

lemma gg_SR : ENNReal.ofReal (t ^ 4) * (bx (pS a T s) t x + bx (pR p a T d₁) t x) ≤ GG p a T d₁ g s ω t x := le_add_self.trans le_self_add

lemma gg_0 {c : ℝ} (hc : c ≤ ω) : ENNReal.ofReal c * bx (fun r q => nn 0 (Dg a T g 0 r q)) t x ≤ GG p a T d₁ g s ω t x :=
  (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _).trans le_add_self

/-- A function whose product with `t⁴` is bounded. -/
lemma small_rt {X G : ℝ≥0∞} (ht : 1 ≤ t) (h : ENNReal.ofReal (t ^ 4) * X ≤ G) : ENNReal.ofReal t * rt X ≤ ENNReal.ofReal t⁻¹ * rt G ∧
    rt X ≤ ENNReal.ofReal t⁻¹ * rt G := by
  have ht0 : 0 < t := by linarith
  have h1 : ENNReal.ofReal (t ^ 2) * rt X ≤ rt G := by
    have h2 := rt_mono h
    rwa [rt_mul, show t ^ 4 = (t ^ 2) ^ 2 by ring, ENNReal.ofReal_pow (by positivity), sq_rt] at h2
  have h3 : ENNReal.ofReal t * rt X ≤ ENNReal.ofReal t⁻¹ * rt G := by
    calc _ = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (t ^ 2) * rt X) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
      _ ≤ _ := mul_le_mul_right h1 _
  refine ⟨h3, le_trans ?_ h3⟩
  calc _ = 1 * rt X := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left (by rw [ENNReal.one_le_ofReal]; exact ht) _

end Order

/-! ### The quadratic form of functions -/

lemma abs5 (A : ℝ) (hA : 0 ≤ A) (q : ℝ) (m m' : Fin 9 → ℝ)
    (h : |q| ≤ A * ((|m 0| + |m 1| + |m 2| + |m 3| + |m 4|) * (|m' 0| + |m' 1| + |m' 2| + |m' 3| + |m' 4|))) :
    ‖q‖ₑ ≤ ENNReal.ofReal A * ((‖m 0‖ₑ + ‖m 1‖ₑ + ‖m 2‖ₑ + ‖m 3‖ₑ + ‖m 4‖ₑ) * (‖m' 0‖ₑ + ‖m' 1‖ₑ + ‖m' 2‖ₑ + ‖m' 3‖ₑ + ‖m' 4‖ₑ)) := by
  have e : ∀ m : Fin 9 → ℝ, ‖m 0‖ₑ + ‖m 1‖ₑ + ‖m 2‖ₑ + ‖m 3‖ₑ + ‖m 4‖ₑ = ENNReal.ofReal (|m 0| + |m 1| + |m 2| + |m 3| + |m 4|) := fun m => by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [e, e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal h

lemma cc_le (x : Fin 9 → ℝ) (i : Fin 5) : |cc x i| ≤ 3 * (|x 0| + |x 1| + |x 2| + |x 3| + |x 4|) := by
  have h0 := abs_nonneg (x 0)
  have h1 := abs_nonneg (x 1)
  have h2 := abs_nonneg (x 2)
  have h3 := abs_nonneg (x 3)
  have h4 := abs_nonneg (x 4)
  have a0 := abs_le.mp (le_refl |x 0|)
  have a4 := abs_le.mp (le_refl |x 4|)
  fin_cases i
  · change |x 0 - 3 * ((x 4 - 3 * x 0) / 6)| ≤ _
    rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a4.1, a4.2]
  · change |x 1| ≤ _; linarith
  · change |x 2| ≤ _; linarith
  · change |x 3| ≤ _; linarith
  · change |(x 4 - 3 * x 0) / 6| ≤ _
    rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a4.1, a4.2]

lemma cc_d {m : Fin 9 → ℝ → ℝ} {m' : Fin 9 → ℝ} {z : ℝ} (h : ∀ k, HasDerivAt (m k) (m' k) z) (i : Fin 5) :
    HasDerivAt (fun z => cc (fun k => m k z) i) (cc m' i) z := by
  fin_cases i
  · exact (h 0).sub ((((h 4).sub ((h 0).const_mul 3)).div_const 6).const_mul 3)
  · exact h 1
  · exact h 2
  · exact h 3
  · exact ((h 4).sub ((h 0).const_mul 3)).div_const 6

/-- The derivative of the quadratic form. -/
lemma qf_d (β : Fin 5 → Fin 5 → ℝ) : ∃ A ≥ (0 : ℝ), ∀ {m : Fin 9 → ℝ → ℝ} {m' : Fin 9 → ℝ} {z : ℝ}, (∀ k, HasDerivAt (m k) (m' k) z) →
    ∃ q, HasDerivAt (fun z => qf β fun k => m k z) q z ∧ |q| ≤ A * ((|m 0 z| + |m 1 z| + |m 2 z| + |m 3 z| + |m 4 z|) *
      (|m' 0| + |m' 1| + |m' 2| + |m' 3| + |m' 4|)) := by
  refine ⟨∑ i, ∑ j, |β i j| * 18, by positivity, fun {m m' z} h => ?_⟩
  refine ⟨∑ i, ∑ j, β i j * (cc m' i * cc (fun k => m k z) j + cc (fun k => m k z) i * cc m' j), ?_, ?_⟩
  · unfold qf
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ((cc_d h i).mul (cc_d h j)).const_mul (β i j)
  · set S := |m 0 z| + |m 1 z| + |m 2 z| + |m 3 z| + |m 4 z| with hS
    set S' := |m' 0| + |m' 1| + |m' 2| + |m' 3| + |m' 4| with hS'
    have hS0 : 0 ≤ S := by positivity
    have hS0' : 0 ≤ S' := by positivity
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := cc_le m' i
    have h2 : |cc (fun k => m k z) j| ≤ 3 * S := cc_le _ j
    have h3 : |cc (fun k => m k z) i| ≤ 3 * S := cc_le _ i
    have h4 := cc_le m' j
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (3 * S') * (3 * S) + (3 * S) * (3 * S') := by gcongr
      _ = _ := by ring

/-! ### Means of the smooth part -/

lemma mol_T_sq {χ : Vec3 → ℝ} (hχ : Pg 3 χ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ t x,
        ENNReal.ofReal (Mol chi chi (fun t x => mw χ (Tc a T g s t x)) t x ^ 2) ≤ M * bx (fun r q => nn 0 (Tc a T g s r q)) t x := by
  obtain ⟨A, hA, h1⟩ := mol_sq ts_chi ts_chi
  obtain ⟨M, hM, h2⟩ := mw_sq hχ
  refine ⟨ENNReal.ofReal A * M, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM, fun {p γ C ε a b T f d₁ g s} hS hT hγ hC t x => ?_⟩
  obtain ⟨C'', av⟩ := mwT_av hS hT hχ hγ hC
  refine (h1 C'' _ av t x).trans ?_
  rw [mul_assoc, ← bx_const_mul hM]
  exact mul_le_mul_right (bx_mono fun r _ q => h2 _ (Tc_pg hS hT hγ hC r q).1) _

lemma mw_sub' {k : ℕ} {φ ψ : Vec3 → ℝ} (hφ : Pg k φ) (hψ : Pg k ψ) {h : Vec3 → ℝ} (hh : Pg 0 h) : mw (fun v => φ v - ψ v) h = mw φ h - mw ψ h := by
  have h1 : Pg k fun v => φ v * h v := by simpa using hφ.mul hh
  have h2 : Pg k fun v => ψ v * h v := by simpa using hψ.mul hh
  unfold mw
  rw [← pg_sub_int h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

/-- The mean with the full weight is the mean with the cut-off, up to a small part. -/
lemma cut_mean {χ : Vec3 → ℝ} (hχ : Pg 3 χ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ t ≥ (1 : ℝ), ∀ (j : ℕ) x,
      ENNReal.ofReal ((Mol chi chi (fun t x => mw (fun v => v 0 * χ v) (Dg a T g j t x)) t x -
        Mol chi chi (fun t x => mw (cu χ t) (Dg a T g j t x)) t x) ^ 2) ≤ M * (ENNReal.ofReal (t⁻¹ ^ 4) * bx (fun r q => nn 0 (Dg a T g j r q)) t x) := by
  obtain ⟨A, hA, h1⟩ := mol_sq ts_chi ts_chi
  obtain ⟨M, hM, h2⟩ := cu_tail hχ
  obtain ⟨K, hK⟩ := cu_wv hχ
  have pψ : Pg 4 fun v => v 0 * χ v := by simpa using (pg_co 0).mul hχ
  refine ⟨ENNReal.ofReal A * M, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM, fun {p γ C ε a b T f d₁ g s} hS hT t ht j x => ?_⟩
  obtain ⟨C1, a1⟩ := mwD_av hS hT pψ j
  obtain ⟨C2, a2⟩ := mT_av hS hT hK j
  have hD : ∀ r q, Pg 0 (Dg a T g j r q) := fun r q => by obtain ⟨B, hB⟩ := Dg_dc hS hT j; exact (hB r q).pg
  have a3 : Av (C1 + C2) fun t x => mw (fun v => v 0 * χ v - cu χ t v) (Dg a T g j t x) := by
    have e : (fun t x => mw (fun v => v 0 * χ v - cu χ t v) (Dg a T g j t x)) =
        fun t x => mw (fun v => v 0 * χ v) (Dg a T g j t x) - mw (cu χ t) (Dg a T g j t x) := by
      funext t x; exact mw_sub' pψ (hK.p t) (hD t x)
    rw [e]
    refine ⟨a1.meas.sub a2.meas, ?_⟩
    filter_upwards [a1.bd, a2.bd] with q h3 h4
    exact (abs_sub _ _).trans (add_le_add h3 h4)
  have e : Mol chi chi (fun t x => mw (fun v => v 0 * χ v) (Dg a T g j t x)) t x - Mol chi chi (fun t x => mw (cu χ t) (Dg a T g j t x)) t x =
      Mol chi chi (fun t x => mw (fun v => v 0 * χ v - cu χ t v) (Dg a T g j t x)) t x := by
    rw [mol_lin ts_chi ts_chi a3 a1 a2 1 (-1) (Eventually.of_forall fun r => by rw [mw_sub' pψ (hK.p _) (hD _ _)]; ring)]
    ring
  rw [e]
  refine (h1 _ _ a3 t x).trans ?_
  have h3 : bx (fun r q => ENNReal.ofReal (mw (fun v => v 0 * χ v - cu χ r v) (Dg a T g j r q) ^ 2)) t x ≤
      bx (fun r q => (M * ENNReal.ofReal (t⁻¹ ^ 4)) * nn 0 (Dg a T g j r q)) t x := by
    refine bx_mono fun r hr q => (h2 r _ (Dg_meas hS hT j r q)).trans ?_
    refine mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
    have ht' : (1 : ℝ) ≤ t := ht
    have h4 : 0 ≤ r := by linarith [hr.1]
    rw [abs_of_nonneg h4]
    have h5 : t ≤ 1 + r := by linarith [hr.1]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) h5) 4
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [bx_const_mul (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)]
  ring

/-- **The mean of the part that is orthogonal to the null space.** -/
lemma sec_mean (H : CitedInputs) {p : ℝ} (hp : 6 < p) {k : ℕ} {ψ : Vec3 → ℝ} (hψ : Pg k ψ) : ∃ β : Fin 5 → Fin 5 → ℝ, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∃ η₀ > (0 : ℝ), ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ η₀ → ∀ t ∈ Icc (a + 1) T,
      (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x, (∀ k, |mm a b f k t x| ≤ η) → ∀ (Q : ℝ → ℝ → ℝ) (M : ℝ), Av M Q →
        (∀ r y, Q r y = ∫ v, sM v * (ψ v * (Dg a T g 0 r y v - Proj (Dg a T g 0 r y) v))) →
          ‖Mol chi chi Q t x - qf β (fun k => mm a b f k t x)‖ₑ ≤ K * (dd p a T d₁ g s t x +
            rt (bx (PP a T g s) t x + ENNReal.ofReal (η ^ 4) * bx (fun r q => nn 0 (Dg a T g 0 r q)) t x)) := by
  obtain ⟨C₁, hC₁, ε₁, hε₁, β, sp⟩ := sec_pair H hψ
  obtain ⟨K₀, hK₀, hdf⟩ := df_w hp
  obtain ⟨K₁, hK₁⟩ := df_qf β K₀
  obtain ⟨A, hA, hkm⟩ := km_le
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  obtain ⟨M₅, hM₅, h5⟩ := mg_sq
  set c := ENNReal.ofReal (5 * Cg ^ 2) * (5 * M₅) with hc
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hM₅)
  set α := ENNReal.ofReal A with hα
  have hαt : α ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨β, ENNReal.ofReal K₁ + rt (C₁ * (α * (1 + c))), ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, rt_top (ENNReal.mul_ne_top hC₁
    (ENNReal.mul_ne_top hαt (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hct⟩)))⟩, min ε₁ 1, by positivity,
    fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη t ht hD x hm Q M hQ eQ => ?_⟩
  obtain ⟨df, -⟩ := hdf hG hS hT hγ hC η (hη.trans (min_le_right _ _)) t ht hD x hm
  have dq := hK₁ df
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm 0)
  set X : Fin 9 → ℝ × ℝ → ℝ := fun k w => mg (Dg a T g 0 w.1 w.2) k with hX
  have e1 := km_int hQ t x
  have iq := dq.int
  have iQ : Integrable (fun w : ℝ × ℝ => Q w.1 w.2) (km t x) := by
    refine Integrable.of_bound hQ.meas.aestronglyMeasurable M ?_
    unfold km
    exact (withDensity_absolutelyContinuous _ _).ae_le hQ.bd
  set N0 : ℝ → ℝ → ℝ≥0∞ := fun r q => nn 0 (Dg a T g 0 r q) with hN0
  have mN : Measurable (Function.uncurry N0) := jm_nn (Dg_jm hS hT 0) 0
  have mP := PP_meas (g := g) (s := s) hS hT
  have pt : ∀ᵐ w ∂km t x, ‖Q w.1 w.2 - qf β (fun k => X k w)‖ₑ ≤ rt (C₁ * (PP a T g s w.1 w.2 + c * ENNReal.ofReal (η ^ 4) * N0 w.1 w.2)) := by
    refine km_ae' fun r hr y => ?_
    have hD' := hD r hr y
    obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
    refine enorm_le_rt ?_
    have h2 := sp η _ (Dg a T g 1 r y) (Dg a T s 0 r y) (hη.trans (min_le_left _ _)) hD' (h1 r y).pg (Ds_pg hS hT hγ hC r y)
    rw [eQ]
    refine h2.trans (mul_le_mul_right (add_le_add (le_of_eq (rfl : _ = PP a T g s r y)) ?_) C₁)

    set h := Dg a T g 0 r y with hh
    have h50 := m5_nonneg h
    have mgb := fun j => hmg η _ hD' j
    have sqb : ∀ j, mg h j ^ 2 ≤ (Cg * η) ^ 2 := fun j => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mgb j) 2
    have m5b : m5 h ≤ 5 * (Cg * η) ^ 2 := by unfold m5; linarith [sqb 0, sqb 1, sqb 2, sqb 3, sqb 4]
    have m5n : ENNReal.ofReal (m5 h) ≤ 5 * M₅ * nn 0 h := by
      unfold m5
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      have q := h5 h (Dg_meas hS hT 0 r y)
      calc _ ≤ M₅ * nn 0 h + M₅ * nn 0 h + M₅ * nn 0 h + M₅ * nn 0 h + M₅ * nn 0 h := by gcongr <;> exact q _
        _ = _ := by ring
    calc ENNReal.ofReal ((η * m5 h) ^ 2) ≤ ENNReal.ofReal ((5 * Cg ^ 2 * η ^ 4) * m5 h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (η * m5 h) ^ 2 = η ^ 2 * m5 h * m5 h := by ring
            _ ≤ η ^ 2 * (5 * (Cg * η) ^ 2) * m5 h := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (5 * Cg ^ 2) * ENNReal.ofReal (η ^ 4) * ENNReal.ofReal (m5 h) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (5 * Cg ^ 2) * ENNReal.ofReal (η ^ 4) * (5 * M₅ * nn 0 h) := mul_le_mul_right m5n _
      _ = _ := by rw [hc]; ring
  have mrt : Measurable rt := by unfold rt; exact measurable_id.pow_const _
  have mB : Measurable fun w : ℝ × ℝ => PP a T g s w.1 w.2 + c * ENNReal.ofReal (η ^ 4) * N0 w.1 w.2 := mP.add (mN.const_mul _)
  set P := bx (PP a T g s) t x with hPd
  set Z := ENNReal.ofReal (η ^ 4) * bx N0 t x with hZ
  have hF : ‖∫ w, (Q w.1 w.2 - qf β (fun k => X k w)) ∂km t x‖ₑ ≤ rt (C₁ * (α * (1 + c))) * rt (P + Z) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae pt).trans ?_)
    refine (l1_rt (mrt.comp (mB.const_mul C₁)).aemeasurable).trans ?_
    simp only [Function.comp_def, rt_sq]
    rw [← rt_mul]
    refine rt_mono ?_
    rw [lintegral_const_mul' _ _ hC₁, show C₁ * (α * (1 + c)) * (P + Z) = C₁ * (α * (1 + c) * (P + Z)) from mul_assoc _ _ _]
    refine mul_le_mul_right ?_ C₁
    have mP' : Measurable fun w : ℝ × ℝ => PP a T g s w.1 w.2 := mP
    rw [lintegral_add_left mP', lintegral_const_mul' _ _ (ENNReal.mul_ne_top hct ENNReal.ofReal_ne_top)]
    calc _ ≤ α * P + c * ENNReal.ofReal (η ^ 4) * (α * bx N0 t x) := by
          gcongr
          · exact hkm _ mP t x
          · exact hkm _ mN t x
      _ = α * P + α * c * Z := by rw [hZ]; ring
      _ ≤ (α * P + α * c * Z) + (α * Z + α * c * P) := le_self_add
      _ = _ := by ring
  have e : Mol chi chi Q t x - qf β (fun k => mm a b f k t x) = (∫ w, (Q w.1 w.2 - qf β (fun k => X k w)) ∂km t x) +
      ((∫ w, qf β (fun k => X k w) ∂km t x) - qf β (fun k => mm a b f k t x)) := by
    rw [integral_sub iQ iq, e1]; ring
  rw [e]
  refine (enorm_add_le _ _).trans ((add_le_add hF dq.mean).trans ?_)
  set D := dd p a T d₁ g s t x
  calc _ ≤ (ENNReal.ofReal K₁ + rt (C₁ * (α * (1 + c)))) * rt (P + Z) + (ENNReal.ofReal K₁ + rt (C₁ * (α * (1 + c)))) * D :=
        add_le_add (mul_le_mul_left le_add_self _) (mul_le_mul_left le_self_add _)
    _ = _ := by ring

end DiffusionWaves.FB.GL
