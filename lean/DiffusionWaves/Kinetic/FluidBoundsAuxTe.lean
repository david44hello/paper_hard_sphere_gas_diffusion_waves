-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTc

import Mathlib.Tactic

@[expose] public section

/-!
# The norms of the flow in the mass coordinate
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

lemma fin_x {G : ℝ → ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤) {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) {t : ℝ}
    (h : ∀ x, ENNReal.ofReal (G x ^ 2) ≤ K * bx P t x) : (∫⁻ x, ENNReal.ofReal (G x ^ 2)) ≤ K * Jt P t := by
  rw [← Jt_bx hP, ← lintegral_const_mul' _ _ hK]
  exact lintegral_mono h

lemma abs_iter_dy_le (o : MomT) {m : Fin 9 → ℝ → ℝ → ℝ} {t : ℝ} (ho : ∀ k x, m k t x = o.m k x) (j : ℕ) (k : Fin 9) (x : ℝ) :
    |(dy^[j] (m k)) t x| ≤ o.s j x := by
  rw [← iter_dy, show m k t = o.m k from funext (ho k)]
  exact o.le_s j k x

lemma s_meas (o : MomT) (j : ℕ) : Measurable (o.s j) := by
  unfold MomT.s
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((o.smooth k).iterate_deriv j).continuous.abs.measurable

/-- The integral of the fourth power of the first derivatives. -/
lemma s_four {p a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g : ℝ → ℝ → Vec3 → ℝ} {t : ℝ} {o : MomT} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hP : Measurable (Function.uncurry fun r x => pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)))
    (ho : ∀ k x, mm a b f k t x = o.m k x) (hL : ∀ k, LC univ 2 (mm a b f k))
    (h2 : ∀ x, ENNReal.ofReal (o.s 2 x ^ 2) ≤ K * bx (fun r x => pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)) t x) :
    (∫⁻ x, ENNReal.ofReal ((o.s 1 x ^ 2) ^ 2)) ≤ 59049 * K * (ENNReal.ofReal (o.η ^ 2) * Jt (fun r x => pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)) t) := by
  have e1 : ∀ x, (o.s 1 x ^ 2) ^ 2 ≤ 729 * ∑ k, ((dy^[1] (mm a b f k)) t x) ^ 4 := fun x => by
    have e : o.s 1 x = ∑ k, |(dy^[1] (mm a b f k)) t x| := by
      unfold MomT.s
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← iter_dy, show mm a b f k t = o.m k from funext (ho k)]
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 9))) (f := fun k => |(dy^[1] (mm a b f k)) t x|)
    have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 9))) (f := fun k => |(dy^[1] (mm a b f k)) t x| ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
    push_cast at h3 h4
    rw [e]
    have h5 : ∑ k, (|(dy^[1] (mm a b f k)) t x| ^ 2) ^ 2 = ∑ k, ((dy^[1] (mm a b f k)) t x) ^ 4 :=
      Finset.sum_congr rfl fun k _ => by rw [sq_abs, ← pow_mul]
    rw [h5] at h4
    calc _ ≤ (9 * ∑ k, |(dy^[1] (mm a b f k)) t x| ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h3 2
      _ = 81 * (∑ k, |(dy^[1] (mm a b f k)) t x| ^ 2) ^ 2 := by ring
      _ ≤ 81 * (9 * ∑ k, ((dy^[1] (mm a b f k)) t x) ^ 4) := by gcongr
      _ = _ := by ring
  have hc : ∀ k, Continuous fun x => (dy^[1] (mm a b f k)) t x := fun k => sm_slice isOpen_univ (hL k).2.2.base.1 (mem_univ t)
  have hms : ∀ k ∈ (Finset.univ : Finset (Fin 9)), Measurable fun x => ENNReal.ofReal (((dy^[1] (mm a b f k)) t x) ^ 4) := fun k _ =>
    ((hc k).pow 4).measurable.ennreal_ofReal
  have e2 : ∀ k, (∫⁻ x, ENNReal.ofReal (((dy^[1] (mm a b f k)) t x) ^ 4)) ≤
      ENNReal.ofReal (9 * o.η ^ 2) * (K * Jt (fun r x => pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)) t) := fun k => by
    refine (gn_LC isOpen_univ (hL k) (mem_univ t) (η := o.η) fun x => by rw [ho]; exact o.le k x).trans ?_
    gcongr
    refine fin_x hK hP fun x => (le_trans ?_ (h2 x))
    rw [← sq_abs]
    exact of_mono (abs_nonneg _) (abs_iter_dy_le o ho 2 k x)
  calc _ ≤ ∫⁻ x, 729 * ∑ k, ENNReal.ofReal (((dy^[1] (mm a b f k)) t x) ^ 4) := lintegral_mono fun x => by
        refine (ENNReal.ofReal_le_ofReal (e1 x)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]; norm_num
    _ = 729 * ∑ k, ∫⁻ x, ENNReal.ofReal (((dy^[1] (mm a b f k)) t x) ^ 4) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum _ hms]
    _ ≤ 729 * ∑ _k : Fin 9, ENNReal.ofReal (9 * o.η ^ 2) * (K * Jt (fun r x => pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)) t) := by
        gcongr with k; exact e2 k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        push_cast; ring

lemma eta_mul_le {x : ℝ≥0∞} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : ENNReal.ofReal (η ^ 2) * x ≤ x := by
  refine mul_le_of_le_one_left bot_le ?_
  rw [ENNReal.ofReal_le_one]
  exact pow_le_one₀ h0 h1

lemma sum4_sq (z : Fin 4 → ℝ) {K B : ℝ≥0∞} (h : ∀ i, ENNReal.ofReal (z i ^ 2) ≤ K * B) : ENNReal.ofReal ((∑ i, |z i|) ^ 2) ≤ 16 * K * B := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun i => |z i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
  push_cast at h1
  calc _ ≤ ENNReal.ofReal (4 * ∑ i, z i ^ 2) := ENNReal.ofReal_le_ofReal h1
    _ = 4 * ∑ i, ENNReal.ofReal (z i ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]; norm_num
    _ ≤ 4 * ∑ _i : Fin 4, K * B := by gcongr with i; exact h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The norms of the flow at a time.** -/
theorem flow_int (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ ε₁ > (0 : ℝ),
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → (∀ k, LC univ 2 (mm a b f k)) →
        ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT}, FD J V Y (mm a b f) F t o → t ∈ Icc (a + 1) T → o.η ≤ ε₁ →
          (∀ r ∈ Icc (t - 1) t, ∀ y, Dc o.η (Dg a T g 0 r y)) → (∀ x, o.s 1 x ≤ κ * o.η) →
            (∫⁻ y, ENNReal.ofReal (F.absU t y ^ 2)) ≤ K * Jt (P0 p a T d₁ g) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDU 1 t y ^ 2)) ≤ K * Jt (PB p a T d₁ g) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDU 2 t y ^ 2)) ≤ K * Jt (PA p a T d₁ g s o.η) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDR 0 t y ^ 2)) ≤ K * Jt (PA p a T d₁ g s o.η) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDR 1 t y ^ 2)) ≤ K * Jt (PA p a T d₁ g s o.η) t ∧
            (∫⁻ y, ENNReal.ofReal ((dy^[3] F.u) t y ^ 2)) ≤ K * Jt (PC p a T d₁ g o.η) t ∧
            (∫⁻ y, ENNReal.ofReal (F.absDR 2 t y ^ 2)) ≤ K * Jt (PC p a T d₁ g o.η) t := by
  obtain ⟨S0, hS0, s0⟩ := s_pt hp 0
  obtain ⟨S1, hS1, s1⟩ := s_pt hp 1
  obtain ⟨S2, hS2, s2⟩ := s_pt hp 2
  obtain ⟨S3, hS3, s3⟩ := s_pt hp 3
  obtain ⟨Q1, hQ1, f1⟩ := f_pt H hV hp 1
  obtain ⟨Q2, hQ2, f2⟩ := f_pt H hV hp 2
  obtain ⟨L, hL, ε₁, hε₁, fl⟩ := flux_est H hV hp
  obtain ⟨A, hA, ders⟩ := flow_ders V
  obtain ⟨A', hA', hR0⟩ := flow_R0 V
  have ofr : ∀ {x : ℝ}, ENNReal.ofReal x ≠ ⊤ := ENNReal.ofReal_ne_top
  have m2 : ∀ {x : ℝ≥0∞}, x ≠ ⊤ → 2 * x ≠ ⊤ := fun h => ENNReal.mul_ne_top (by norm_num) h
  have ad : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x + y ≠ ⊤ := fun h h' => ENNReal.add_ne_top.mpr ⟨h, h'⟩
  have ml : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x * y ≠ ⊤ := fun h h' => ENNReal.mul_ne_top h h'
  -- the constants
  obtain ⟨W2, hW2⟩ : ∃ W2, W2 = 2 * (S2 + ENNReal.ofReal (κ ^ 2) * S1) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = 2 * (Q1 + S1) := ⟨_, rfl⟩
  obtain ⟨R0, hR0'⟩ : ∃ R0, R0 = 2 * (16 * (L * 5) + S1) := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = 2 * (F1 + W2) := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = 2 * (2 * (S3 + Q2) + ENNReal.ofReal ((κ + 1) ^ 2) * S2) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = 2 * (G3 + ENNReal.ofReal ((κ + 1) ^ 2) * (59049 * S2)) := ⟨_, rfl⟩
  have tW2 : W2 ≠ ⊤ := by rw [hW2]; exact m2 (ad hS2 (ml ofr hS1))
  have tF1 : F1 ≠ ⊤ := by rw [hF1]; exact m2 (ad hQ1 hS1)
  have tR0 : R0 ≠ ⊤ := by rw [hR0']; exact m2 (ad (ml (by norm_num) (ml hL (by norm_num))) hS1)
  have tR1 : R1 ≠ ⊤ := by rw [hR1]; exact m2 (ad tF1 tW2)
  have tG3 : G3 ≠ ⊤ := by rw [hG3]; exact m2 (ad (m2 (ad hS3 hQ2)) (ml ofr hS2))
  have tR2 : R2 ≠ ⊤ := by rw [hR2]; exact m2 (ad tG3 (ml ofr (ml (by norm_num) hS2)))
  obtain ⟨K, hK⟩ : ∃ K, K = ENNReal.ofReal (2 * 60 ^ 2) * S0 + ENNReal.ofReal (2 * A ^ 2) * S1 + ENNReal.ofReal (2 * A ^ 2) * W2 +
      ENNReal.ofReal (2 * A' ^ 2) * R0 + ENNReal.ofReal (2 * A ^ 2) * R1 + ENNReal.ofReal (2 * A ^ 2) * R2 := ⟨_, rfl⟩
  have tK : K ≠ ⊤ := by
    rw [hK]; exact ad (ad (ad (ad (ad (ml ofr hS0) (ml ofr hS1)) (ml ofr tW2)) (ml ofr tR0)) (ml ofr tR1)) (ml ofr tR2)
  refine ⟨K, tK, ε₁, hε₁, ?_⟩
  intro γ C ε a b T f f₀ d₁ g s hG hS hT hγ hC hLC J Y F t o hF ht hη hDc hs1
  have ho := hF.ho
  have η0 := o.η0
  have η1 : o.η ≤ 1 := o.η1.trans (by norm_num)
  have mA := m_PA hS hT o.η
  have mB := m_PB hS hT
  have mC := m_PC hS hT o.η
  have m0 := m_P0 hS hT
  -- the terms at a point, first the ones with two derivatives
  have a2 : ∀ x, ENNReal.ofReal (o.s 2 x ^ 2) ≤ S2 * bx (PA p a T d₁ g s o.η) t x := fun x => le_up (s2 hG hS hT t ht o ho x) (bx_le (fun r q => by
    unfold PA; exact add_le_add le_rfl (le_add_left (le_add_left (le_add_left le_self_add)))) t x)
  have a1 : ∀ x, ENNReal.ofReal ((o.η * o.s 1 x) ^ 2) ≤ S1 * bx (PA p a T d₁ g s o.η) t x := fun x => by
    refine (of_smul_le (s1 hG hS hT t ht o ho x)).trans ?_
    rw [mul_comm (ENNReal.ofReal _) S1, mul_assoc, ← bx_const_mul ofr]
    gcongr
    refine bx_le (fun r q => ?_) t x
    rw [mul_add]
    unfold PA
    refine add_le_add (eta_mul_le η0 η1) (le_add_left (le_add_left (le_add_left (le_add_left ?_))))
    gcongr
    exact nn_mono (by norm_num) _
  have sq1 : ∀ x, o.s 1 x ^ 2 ≤ κ * (o.η * o.s 1 x) := fun x => by
    have := hs1 x
    have h0 := o.s_nonneg 1 x
    calc o.s 1 x ^ 2 = o.s 1 x * o.s 1 x := by ring
      _ ≤ κ * o.η * o.s 1 x := by gcongr
      _ = _ := by ring
  have a11 : ∀ x, ENNReal.ofReal ((o.s 1 x ^ 2) ^ 2) ≤ ENNReal.ofReal (κ ^ 2) * S1 * bx (PA p a T d₁ g s o.η) t x := fun x =>
    (of_mono (sq_nonneg _) (sq1 x)).trans (of_smul_le (a1 x))
  have aW2 : ∀ x, ENNReal.ofReal (wM 2 o x ^ 2) ≤ W2 * bx (PA p a T d₁ g s o.η) t x := fun x => by
    rw [hW2]; exact of_sq2_le (a2 x) (a11 x)
  have aF1 : ∀ x, ENNReal.ofReal (wF 1 o x ^ 2) ≤ F1 * bx (PA p a T d₁ g s o.η) t x := fun x => by
    rw [hF1]
    refine of_sq2_le (le_up (f1 hG hS hT t ht o ho x) (bx_le (fun r q => ?_) t x)) (a1 x)
    unfold PA; exact add_le_add le_rfl (le_add_left (le_add_left le_self_add))
  have aR0 : ∀ x, ENNReal.ofReal (((∑ i, |Phx (mm a b f) i t x - tgm V (mm a b f) i t x|) + o.η * o.s 1 x) ^ 2) ≤ R0 * bx (PA p a T d₁ g s o.η) t x := fun x => by
    rw [hR0']
    refine of_sq2_le (sum4_sq _ fun i => ?_) (a1 x)
    refine (fl hG hS hT hγ hC o.η η0 hη t ht hDc x (fun k => by rw [ho]; exact o.le k x) i).trans ?_
    rw [mul_assoc]
    gcongr
    exact RR_le t x
  have aR1 : ∀ x, ENNReal.ofReal ((wF 1 o x + wM 2 o x) ^ 2) ≤ R1 * bx (PA p a T d₁ g s o.η) t x := fun x => by
    rw [hR1]; exact of_sq2_le (aF1 x) (aW2 x)
  -- the terms with three derivatives
  have c3 : ∀ x, ENNReal.ofReal (o.s 3 x ^ 2) ≤ S3 * bx (PC p a T d₁ g o.η) t x := fun x => le_up (s3 hG hS hT t ht o ho x) (bx_le (fun r q => by
    unfold PC; exact add_le_add le_rfl le_self_add) t x)
  have c2 : ∀ x, ENNReal.ofReal (o.f 2 x ^ 2) ≤ Q2 * bx (PC p a T d₁ g o.η) t x := fun x => le_up (f2 hG hS hT t ht o ho x) (bx_le (fun r q => by
    unfold PC; exact add_le_add le_rfl (le_add_left le_self_add)) t x)
  have eC : ∀ r q, ENNReal.ofReal (o.η ^ 2) * (pR p a T d₁ r q + nn 0 (Dg a T g 2 r q)) ≤ PC p a T d₁ g o.η r q := fun r q => by
    rw [mul_add]
    unfold PC
    exact add_le_add (eta_mul_le η0 η1) (le_add_left le_add_self)
  have c1 : ∀ x, ENNReal.ofReal ((o.η * o.s 2 x) ^ 2) ≤ S2 * bx (PC p a T d₁ g o.η) t x := fun x => by
    refine (of_smul_le (s2 hG hS hT t ht o ho x)).trans ?_
    rw [mul_comm (ENNReal.ofReal _) S2, mul_assoc, ← bx_const_mul ofr]
    gcongr
    exact bx_le eC t x
  have cG : ∀ x, ENNReal.ofReal (((o.s 3 x + o.f 2 x) + (κ + 1) * (o.η * o.s 2 x)) ^ 2) ≤ G3 * bx (PC p a T d₁ g o.η) t x := fun x => by
    rw [hG3]; exact of_sq2_le (of_sq2_le (c3 x) (c2 x)) (of_smul_le (c1 x))
  have m22 : Measurable (Function.uncurry fun r x => pR p a T d₁ r x + nn 0 (Dg a T g 2 r x)) := (m_R hS hT).add (m_n hS hT 2 0)
  have four := s_four (p := p) (d₁ := d₁) (g := g) hS2 m22 ho hLC (s2 hG hS hT t ht o ho)
  have four' : (∫⁻ x, ENNReal.ofReal (((κ + 1) * o.s 1 x ^ 2) ^ 2)) ≤ ENNReal.ofReal ((κ + 1) ^ 2) * (59049 * S2) * Jt (PC p a T d₁ g o.η) t := by
    have e : ∀ x, ENNReal.ofReal (((κ + 1) * o.s 1 x ^ 2) ^ 2) = ENNReal.ofReal ((κ + 1) ^ 2) * ENNReal.ofReal ((o.s 1 x ^ 2) ^ 2) := fun x => by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [e]
    rw [lintegral_const_mul' _ _ ofr, mul_assoc]
    gcongr
    refine four.trans ?_
    gcongr
    unfold Jt
    rw [← lintegral_const_mul' _ _ ofr]
    refine lintegral_mono fun r => ?_
    rw [← lintegral_const_mul' _ _ ofr]
    exact lintegral_mono fun q => eC r q
  have big : ∀ x, wF 2 o x + wM 3 o x ≤ ((o.s 3 x + o.f 2 x) + (κ + 1) * (o.η * o.s 2 x)) + (κ + 1) * o.s 1 x ^ 2 := fun x => by
    change (o.f 2 x + o.η * o.s 2 x + o.s 1 x ^ 2) + (o.s 3 x + o.s 2 x * o.s 1 x + o.s 1 x ^ 3) ≤ _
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
  have aR2 : (∫⁻ x, ENNReal.ofReal ((wF 2 o x + wM 3 o x) ^ 2)) ≤ R2 * Jt (PC p a T d₁ g o.η) t := by
    have h1 : ∀ x, ENNReal.ofReal ((wF 2 o x + wM 3 o x) ^ 2) ≤ 2 * (ENNReal.ofReal (((o.s 3 x + o.f 2 x) + (κ + 1) * (o.η * o.s 2 x)) ^ 2) +
        ENNReal.ofReal (((κ + 1) * o.s 1 x ^ 2) ^ 2)) := fun x =>
      (of_mono (add_nonneg (wF_nonneg _ _ _) (wM_nonneg _ _ _)) (big x)).trans (of_sq2 _ _)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ ((((s_meas o 1).pow_const 2).const_mul (κ + 1)).pow_const 2).ennreal_ofReal, hR2, mul_assoc, add_mul]
    gcongr
    exact fin_x tG3 mC cG
  -- the change of variables
  have le1 : ∀ {c : ℝ} {k : ℝ≥0∞} {I E B : ℝ≥0∞}, I ≤ ENNReal.ofReal c * E → E ≤ k * B → ENNReal.ofReal c * k ≤ K → I ≤ K * B := fun h1 h2 h3 =>
    h1.trans ((mul_le_mul' le_rfl h2).trans (by rw [← mul_assoc]; exact mul_le_mul' h3 le_rfl))
  have nU : ∀ y, 0 ≤ F.absU t y := fun y => by unfold Flow.absU; positivity
  have nDU : ∀ j y, 0 ≤ F.absDU j t y := fun j y => by unfold Flow.absDU; positivity
  have nDR : ∀ j y, 0 ≤ F.absDR j t y := fun j y => by unfold Flow.absDR; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le1 (cv hF (A := 60) (G := o.s 0) fun y => by rw [abs_of_nonneg (nU y)]; exact (flow_U hF y).1) (fin_x hS0 m0 (s0 hG hS hT t ht o ho)) ?_
    rw [hK, add_assoc, add_assoc, add_assoc, add_assoc]; exact le_self_add
  · refine le1 (cv hF (A := A) (G := wM 1 o) fun y => by rw [abs_of_nonneg (nDU 1 y)]; exact (ders hF y).1) (fin_x hS1 mB (s1 hG hS hT t ht o ho)) ?_
    rw [hK, add_assoc, add_assoc, add_assoc, add_assoc]; exact le_add_left le_self_add
  · refine le1 (cv hF (A := A) (G := wM 2 o) fun y => by rw [abs_of_nonneg (nDU 2 y)]; exact (ders hF y).2.1) (fin_x tW2 mA aW2) ?_
    rw [hK, add_assoc, add_assoc, add_assoc, add_assoc]; exact le_add_left (le_add_left le_self_add)
  · refine le1 (cv hF (A := A') (G := fun x => (∑ i, |Phx (mm a b f) i t x - tgm V (mm a b f) i t x|) + o.η * o.s 1 x) fun y => by
      rw [abs_of_nonneg (nDR 0 y)]; exact hR0 hF y) (fin_x tR0 mA aR0) ?_
    rw [hK, add_assoc, add_assoc, add_assoc, add_assoc]; exact le_add_left (le_add_left (le_add_left le_self_add))
  · refine le1 (cv hF (A := A) (G := fun x => wF 1 o x + wM 2 o x) fun y => by rw [abs_of_nonneg (nDR 1 y)]; exact (ders hF y).2.2.2.1) (fin_x tR1 mA aR1) ?_
    rw [hK, add_assoc, add_assoc, add_assoc, add_assoc]; exact le_add_left (le_add_left (le_add_left (le_add_left le_self_add)))
  · refine le1 (cv hF (A := A) (G := fun x => wF 2 o x + wM 3 o x) fun y => (ders hF y).2.2.1.trans ?_) aR2 ?_
    · gcongr; exact le_add_of_nonneg_left (wF_nonneg _ _ _)
    · rw [hK]; exact le_add_self
  · refine le1 (cv hF (A := A) (G := fun x => wF 2 o x + wM 3 o x) fun y => by rw [abs_of_nonneg (nDR 2 y)]; exact (ders hF y).2.2.2.2) aR2 ?_
    rw [hK]; exact le_add_self

end DiffusionWaves.FT
