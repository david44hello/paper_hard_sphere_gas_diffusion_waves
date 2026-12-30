-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTe

public import DiffusionWaves.Kinetic.FluidBoundsAuxZD

import Mathlib.Tactic

@[expose] public section

/-!
# The derivatives of the flow of the second and of the third order at one time
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB FT GF

open scoped ENNReal Topology

/-- The density for the second derivatives. -/
noncomputable def PQ (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g : ℝ → ℝ → Vec3 → ℝ) (r x : ℝ) : ℝ≥0∞ := pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)

/-- The third derivatives of the flow. -/
lemma flow_three (V : FluidPar) : ∃ A ≥ (0 : ℝ), ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT},
    FD J V Y m F t o → ∀ y, F.absDU 3 t y ≤ A * wM 3 o (Xi Y t y) := by
  obtain ⟨Ap, hAp, bp⟩ := KU_bd j_Kp
  obtain ⟨AS, hAS, bS⟩ := KU_bd j_KS
  obtain ⟨A0, hA0, b0⟩ := KU_bd (j_Ku 0)
  obtain ⟨A1, hA1, b1⟩ := KU_bd (j_Ku 1)
  obtain ⟨A2, hA2, b2⟩ := KU_bd (j_Ku 2)
  refine ⟨Ap + A0 + A1 + A2 + AS, by positivity, fun {J Y m F t o} h y => ?_⟩
  obtain ⟨gp, sp, ep, sS, eS, hu⟩ := h.U
  obtain ⟨-, -, -, p3⟩ := h.ders gp sp ep y
  obtain ⟨-, -, -, S3⟩ := h.ders h.rep.S sS eS y
  obtain ⟨-, -, -, u3⟩ := h.ders h.rep.u (hu 0).1 (hu 0).2 y
  obtain ⟨-, -, -, v3⟩ := h.ders h.rep.w₁ (hu 1).1 (hu 1).2 y
  obtain ⟨-, -, -, w3⟩ := h.ders h.rep.w₂ (hu 2).1 (hu 2).2 y
  set x := Xi Y t y
  have n3 := wM_nonneg 3 o x
  unfold Flow.absDU
  rw [p3, u3, v3, w3, S3]
  calc _ ≤ Ap * wM 3 o x + A0 * wM 3 o x + A1 * wM 3 o x + A2 * wM 3 o x + AS * wM 3 o x := by
        gcongr
        exacts [(bp o x).2.2, (b0 o x).2.2, (b1 o x).2.2, (b2 o x).2.2, (bS o x).2.2]
    _ = _ := by ring

lemma fl_meas {p a b : ℝ} {f : ℝ → Phase → ℝ} (V : FluidPar) (hL : ∀ k, LC univ 2 (mm a b f k)) {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT}
    (hF : FD J V Y (mm a b f) F t o) (i : Fin 4) : Measurable fun x => Phx (mm a b f) i t x - tgm V (mm a b f) i t x := by
  have h1 : ∀ k, Continuous fun x => mm a b f k t x := fun k => sm_slice isOpen_univ (hL k).base.1 (mem_univ t)
  have h2 : ∀ k, Continuous fun x => dy (mm a b f k) t x := fun k => sm_slice isOpen_univ (hL k).2.2.base.1 (mem_univ t)
  have h3 : Measurable fun x => tgm V (mm a b f) i t x := by
    have e : (fun x => tgm V (mm a b f) i t x) = fun x => (vc V i).2.2.1 * dy (mm a b f (vc V i).1) t x + (vc V i).2.2.2 * dy (mm a b f (vc V i).2.1) t x :=
      funext fun x => tgm_vc V _ i t x
    rw [e]
    exact (((h2 _).const_mul _).add ((h2 _).const_mul _)).measurable
  have h4 : Continuous fun x => Phx (mm a b f) i t x := sm_slice hF.fs.isOpen (hF.fs.lΦ i 0).base.1 hF.ht
  exact h4.measurable.sub h3

set_option maxHeartbeats 1000000 in
/-- **The derivatives of higher order and the errors.** -/
theorem flow_two {V : FluidPar} {p : ℝ} (hp : 6 < p) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → (∀ k, LC univ 2 (mm a b f k)) →
        ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT}, FD J V Y (mm a b f) F t o → t ∈ Icc (a + 1) T →
          (∀ x, o.s 1 x ≤ κ * o.η) →
            (∫⁻ y, ENNReal.ofReal (F.absDU 2 t y ^ 2)) ≤ K * Jt (PQ p a T d₁ g) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDU 3 t y ^ 2)) ≤ K * Jt (PC p a T d₁ g o.η) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDR 0 t y ^ 2)) ≤ K * ((∑ i, ∫⁻ x, ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2)) +
              ENNReal.ofReal (o.η ^ 2) * Jt (PB p a T d₁ g) t) := by
  obtain ⟨S1, hS1, s1⟩ := s_pt hp 1
  obtain ⟨S2, hS2, s2⟩ := s_pt hp 2
  obtain ⟨S3, hS3, s3⟩ := s_pt hp 3
  obtain ⟨A, hA, ders⟩ := flow_ders V
  obtain ⟨A₃, hA₃, der3⟩ := flow_three V
  obtain ⟨A', hA', hR0⟩ := flow_R0 V
  have ofr : ∀ {x : ℝ}, ENNReal.ofReal x ≠ ⊤ := ENNReal.ofReal_ne_top
  have ad : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x + y ≠ ⊤ := fun h h' => ENNReal.add_ne_top.mpr ⟨h, h'⟩
  have ml : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x * y ≠ ⊤ := fun h h' => ENNReal.mul_ne_top h h'
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S2 + 59049 * S2) := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = 2 * (S3 + ENNReal.ofReal (κ ^ 2) * S2) := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R3, R3 = 2 * (G3 + ENNReal.ofReal (κ ^ 2) * (59049 * S2)) := ⟨_, rfl⟩
  have tW : W ≠ ⊤ := by rw [hW]; exact ml (by norm_num) (ad hS2 (ml (by norm_num) hS2))
  have tG3 : G3 ≠ ⊤ := by rw [hG3]; exact ml (by norm_num) (ad hS3 (ml ofr hS2))
  have tR3 : R3 ≠ ⊤ := by rw [hR3]; exact ml (by norm_num) (ad tG3 (ml ofr (ml (by norm_num) hS2)))
  obtain ⟨K, hK⟩ : ∃ K, K = ENNReal.ofReal (2 * A ^ 2) * W + ENNReal.ofReal (2 * A₃ ^ 2) * R3 + ENNReal.ofReal (2 * A' ^ 2) * (2 * (4 + S1)) := ⟨_, rfl⟩
  have tK : K ≠ ⊤ := by rw [hK]; exact ad (ad (ml ofr tW) (ml ofr tR3)) (ml ofr (ml (by norm_num) (ad (by norm_num) hS1)))
  refine ⟨K, tK, ?_⟩
  intro γ C ε a b T f f₀ d₁ g s hG hS hT hLC J Y F t o hF ht hs1
  have ho := hF.ho
  have η0 := o.η0
  have η1 : o.η ≤ 1 := o.η1.trans (by norm_num)
  have mB := m_PB hS hT
  have mC := m_PC hS hT o.η
  have mQ : Measurable (Function.uncurry (PQ p a T d₁ g)) := (m_R hS hT).add (m_n hS hT 2 0)
  have four : (∫⁻ x, ENNReal.ofReal ((o.s 1 x ^ 2) ^ 2)) ≤ 59049 * S2 * (ENNReal.ofReal (o.η ^ 2) * Jt (PQ p a T d₁ g) t) :=
    s_four (p := p) (d₁ := d₁) (g := g) hS2 mQ ho hLC (s2 hG hS hT t ht o ho)
  have i2 : (∫⁻ x, ENNReal.ofReal (o.s 2 x ^ 2)) ≤ S2 * Jt (PQ p a T d₁ g) t := fin_x hS2 mQ (s2 hG hS hT t ht o ho)
  have i1 : (∫⁻ x, ENNReal.ofReal (o.s 1 x ^ 2)) ≤ S1 * Jt (PB p a T d₁ g) t := fin_x hS1 mB (s1 hG hS hT t ht o ho)
  have ms : ∀ j, Measurable (o.s j) := s_meas o
  have aW : (∫⁻ x, ENNReal.ofReal (wM 2 o x ^ 2)) ≤ W * Jt (PQ p a T d₁ g) t := by
    have h1 : ∀ x, ENNReal.ofReal (wM 2 o x ^ 2) ≤ 2 * (ENNReal.ofReal (o.s 2 x ^ 2) + ENNReal.ofReal ((o.s 1 x ^ 2) ^ 2)) := fun x => of_sq2 _ _
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left ((ms 2).pow_const 2).ennreal_ofReal, hW, mul_assoc, add_mul, mul_assoc]
    gcongr
    refine four.trans ?_
    rw [mul_assoc]
    gcongr
    exact eta_mul_le η0 η1
  have eC : ∀ r q, ENNReal.ofReal (o.η ^ 2) * PQ p a T d₁ g r q ≤ PC p a T d₁ g o.η r q := fun r q => by
    unfold PQ
    rw [mul_add]
    unfold PC
    exact add_le_add (eta_mul_le η0 η1) (le_add_left le_add_self)
  have eJ : ENNReal.ofReal (o.η ^ 2) * Jt (PQ p a T d₁ g) t ≤ Jt (PC p a T d₁ g o.η) t := by
    unfold Jt
    rw [← lintegral_const_mul' _ _ ofr]
    refine lintegral_mono fun r => ?_
    rw [← lintegral_const_mul' _ _ ofr]
    exact lintegral_mono fun q => eC r q
  have c3 : ∀ x, ENNReal.ofReal (o.s 3 x ^ 2) ≤ S3 * bx (PC p a T d₁ g o.η) t x := fun x => le_up (s3 hG hS hT t ht o ho x) (bx_le (fun r q => by
    unfold PC; exact add_le_add le_rfl le_self_add) t x)
  have i3 : (∫⁻ x, ENNReal.ofReal (o.s 3 x ^ 2)) ≤ S3 * Jt (PC p a T d₁ g o.η) t := fin_x hS3 mC c3
  have aR3 : (∫⁻ x, ENNReal.ofReal (wM 3 o x ^ 2)) ≤ R3 * Jt (PC p a T d₁ g o.η) t := by
    have big : ∀ x, wM 3 o x ≤ (o.s 3 x + κ * (o.η * o.s 2 x)) + κ * o.s 1 x ^ 2 := fun x => by
      change o.s 3 x + o.s 2 x * o.s 1 x + o.s 1 x ^ 3 ≤ _
      have h1 := hs1 x
      have n1 := o.s_nonneg 1 x
      have n2 := o.s_nonneg 2 x
      have g1 : o.s 2 x * o.s 1 x ≤ o.s 2 x * (κ * o.η) := by gcongr
      have g2 : o.s 1 x ^ 3 ≤ κ * o.s 1 x ^ 2 := by
        calc o.s 1 x ^ 3 = o.s 1 x * o.s 1 x ^ 2 := by ring
          _ ≤ κ * o.s 1 x ^ 2 := by
            gcongr
            exact h1.trans (mul_le_of_le_one_right hκ η1)
      linarith
    have h1 : ∀ x, ENNReal.ofReal (wM 3 o x ^ 2) ≤ 2 * (2 * (ENNReal.ofReal (o.s 3 x ^ 2) + ENNReal.ofReal (κ ^ 2) * (ENNReal.ofReal (o.η ^ 2) * ENNReal.ofReal (o.s 2 x ^ 2))) +
        ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal ((o.s 1 x ^ 2) ^ 2)) := fun x => by
      refine ((of_mono (wM_nonneg _ _ _) (big x)).trans (of_sq2 _ _)).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← mul_pow, ← mul_pow]
      gcongr
      exact of_sq2 _ _
    refine (lintegral_mono h1).trans ?_
    have m3 := ((ms 3).pow_const 2).ennreal_ofReal
    have m2 := ((ms 2).pow_const 2).ennreal_ofReal
    have m1 := (((ms 1).pow_const 2).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ (m1.const_mul _), lintegral_const_mul' _ _ (by norm_num), lintegral_add_left m3,
      lintegral_const_mul' _ _ ofr, lintegral_const_mul' _ _ ofr, lintegral_const_mul' _ _ ofr, hR3, hG3]
    calc _ ≤ 2 * (2 * (S3 * Jt (PC p a T d₁ g o.η) t + ENNReal.ofReal (κ ^ 2) * (ENNReal.ofReal (o.η ^ 2) * (S2 * Jt (PQ p a T d₁ g) t))) +
          ENNReal.ofReal (κ ^ 2) * (59049 * S2 * (ENNReal.ofReal (o.η ^ 2) * Jt (PQ p a T d₁ g) t))) := by gcongr
      _ = 2 * (2 * (S3 * Jt (PC p a T d₁ g o.η) t + ENNReal.ofReal (κ ^ 2) * (S2 * (ENNReal.ofReal (o.η ^ 2) * Jt (PQ p a T d₁ g) t))) +
          ENNReal.ofReal (κ ^ 2) * (59049 * S2 * (ENNReal.ofReal (o.η ^ 2) * Jt (PQ p a T d₁ g) t))) := by ring
      _ ≤ 2 * (2 * (S3 * Jt (PC p a T d₁ g o.η) t + ENNReal.ofReal (κ ^ 2) * (S2 * Jt (PC p a T d₁ g o.η) t)) +
          ENNReal.ofReal (κ ^ 2) * (59049 * S2 * Jt (PC p a T d₁ g o.η) t)) := by gcongr
      _ = _ := by ring
  have le1 : ∀ {c : ℝ} {k : ℝ≥0∞} {I E B : ℝ≥0∞}, I ≤ ENNReal.ofReal c * E → E ≤ k * B → ENNReal.ofReal c * k ≤ K → I ≤ K * B := fun h1 h2 h3 =>
    h1.trans ((mul_le_mul' le_rfl h2).trans (by rw [← mul_assoc]; exact mul_le_mul' h3 le_rfl))
  have nDU : ∀ j y, 0 ≤ F.absDU j t y := fun j y => by unfold Flow.absDU; positivity
  have nDR : ∀ j y, 0 ≤ F.absDR j t y := fun j y => by unfold Flow.absDR; positivity
  refine ⟨?_, ?_, ?_⟩
  · refine le1 (cv hF (A := A) (G := wM 2 o) fun y => by rw [abs_of_nonneg (nDU 2 y)]; exact (ders hF y).2.1) aW ?_
    rw [hK, add_assoc]; exact le_self_add
  · refine le1 (cv hF (A := A₃) (G := wM 3 o) fun y => by rw [abs_of_nonneg (nDU 3 y)]; exact der3 hF y) aR3 ?_
    rw [hK, add_assoc]; exact le_add_left le_self_add
  · refine le1 (cv hF (A := A') (G := fun x => (∑ i, |Phx (mm a b f) i t x - tgm V (mm a b f) i t x|) + o.η * o.s 1 x) fun y => by
      rw [abs_of_nonneg (nDR 0 y)]; exact hR0 hF y) (k := 2 * (4 + S1)) ?_ (by rw [hK]; exact le_add_self)
    have mz : ∀ i, Measurable fun x => ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2) := fun i =>
      ((fl_meas (p := p) V hLC hF i).pow_const 2).ennreal_ofReal
    have h1 : ∀ x, ENNReal.ofReal (((∑ i, |Phx (mm a b f) i t x - tgm V (mm a b f) i t x|) + o.η * o.s 1 x) ^ 2) ≤
        2 * (4 * (∑ i, ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2)) + ENNReal.ofReal (o.η ^ 2) * ENNReal.ofReal (o.s 1 x ^ 2)) := fun x => by
      refine (of_sq2 _ _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      gcongr
      have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun i => |Phx (mm a b f) i t x - tgm V (mm a b f) i t x|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h3
      push_cast at h3
      refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      norm_num
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ ((((ms 1).pow_const 2).ennreal_ofReal).const_mul _), lintegral_const_mul' _ _ (by norm_num),
      lintegral_finsetSum _ (fun i _ => mz i), lintegral_const_mul' _ _ ofr]
    set Z := ∑ i, ∫⁻ x, ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2)
    calc _ ≤ 2 * (4 * Z + ENNReal.ofReal (o.η ^ 2) * (S1 * Jt (PB p a T d₁ g) t)) := by gcongr
      _ = 2 * (4 * Z + S1 * (ENNReal.ofReal (o.η ^ 2) * Jt (PB p a T d₁ g) t)) := by ring
      _ ≤ 2 * ((4 + S1) * Z + (4 + S1) * (ENNReal.ofReal (o.η ^ 2) * Jt (PB p a T d₁ g) t)) := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by ring

end DiffusionWaves.GQ
