-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxI

import Mathlib.Tactic

@[expose] public section

/-!
# The errors in the fluxes as derivatives
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The mean of the moment with a weight. -/
noncomputable def Nx (Ψ : ℝ → Vec3 → ℝ) (a b : ℝ) (f : ℝ → Phase → ℝ) : ℝ → ℝ → ℝ := Mol chi chi (qT a b f Ψ)

/-- The function `n`. -/
noncomputable def n1 (χ : Vec3 → ℝ) (β : Fin 5 → Fin 5 → ℝ) (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  Nx (fun _ => χ) a b f t x - qf β fun k => mm a b f k t x

/-- The main part of a flux, integrated in `x`. -/
noncomputable def Lm (V : FluidPar) (i : Fin 4) (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  (vc V i).2.2.1 * mm a b f (vc V i).1 t x + (vc V i).2.2.2 * mm a b f (vc V i).2.1 t x

/-- The function `n'`. -/
noncomputable def n2 (V : FluidPar) (i : Fin 4) (χ : Vec3 → ℝ) (β : Fin 5 → Fin 5 → ℝ) (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  Nx (cu χ) a b f t x - Lm V i a b f t x - qf β fun k => mm a b f k t x

lemma mm_hasDx {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : Gs p ε a b f f₀) (k : Fin 9) (t x : ℝ) :
    HasDerivAt (fun x => mm a b f k t x) (dy (mm a b f k) t x) x := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (mm a b f k)) := mol_smooth ts_chi ts_chi (h.qm_av k)
  have h2 : DifferentiableAt ℝ (fun x => mm a b f k t x) x :=
    ((h1.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (t, x))).differentiable (by simp)) x
  exact h2.hasDerivAt

lemma mm_hasDt {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : Gs p ε a b f f₀) (k : Fin 9) (t x : ℝ) :
    HasDerivAt (fun t => mm a b f k t x) (dt (mm a b f k) t x) t := by
  have h1 := mol_hasDt ts_chi ts_chi (h.qm_av k) t x
  have h2 : dt (mm a b f k) t x = Mol (deriv chi) chi (qm a b f k) t x := by unfold mm; rw [mol_dt ts_chi ts_chi (h.qm_av k)]
  rw [h2]; exact h1

lemma nx_hasD {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : Gs p ε a b f f₀) {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (hΨ : Wv Ψ K) (t x : ℝ) :
    HasDerivAt (fun x => Nx Ψ a b f t x) (Mol chi (deriv chi) (qT a b f Ψ) t x) x ∧
    HasDerivAt (fun t => Nx Ψ a b f t x) (Mol (deriv chi) chi (qT a b f Ψ) t x) t := by
  obtain ⟨C, av⟩ := qT_av hΨ h
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (Nx Ψ a b f)) := mol_smooth ts_chi ts_chi av
  have h2 : DifferentiableAt ℝ (fun x => Nx Ψ a b f t x) x :=
    ((h1.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (t, x))).differentiable (by simp)) x
  refine ⟨?_, mol_hasDt ts_chi ts_chi av t x⟩
  have h3 := h2.hasDerivAt
  have h4 : deriv (fun x => Nx Ψ a b f t x) x = Mol chi (deriv chi) (qT a b f Ψ) t x := by
    have h5 := congrFun (congrFun (mol_dy ts_chi ts_chi av) t) x
    exact h5
  rwa [h4] at h3

lemma lm_hasDx {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : Gs p ε a b f f₀) (V : FluidPar) (i : Fin 4) (t x : ℝ) :
    HasDerivAt (fun x => Lm V i a b f t x) (tgm V (mm a b f) i t x) x := by
  rw [tgm_vc]
  exact ((mm_hasDx h _ t x).const_mul _).add ((mm_hasDx h _ t x).const_mul _)

/-- The sum of the five absolute values. -/
noncomputable def sum5 (m : Fin 9 → ℝ) : ℝ≥0∞ := ‖m 0‖ₑ + ‖m 1‖ₑ + ‖m 2‖ₑ + ‖m 3‖ₑ + ‖m 4‖ₑ

lemma sum5_le {m : Fin 9 → ℝ} {B : ℝ≥0∞} (h : ∀ k : Fin 9, k ≤ 4 → ‖m k‖ₑ ≤ B) : sum5 m ≤ 5 * B := by
  unfold sum5
  calc _ ≤ B + B + B + B + B := by
        gcongr
        · exact h 0 (by decide)
        · exact h 1 (by decide)
        · exact h 2 (by decide)
        · exact h 3 (by decide)
        · exact h 4 (by decide)
    _ = _ := by ring

lemma en_neg {x : ℝ} {B : ℝ≥0∞} (h : ‖x‖ₑ ≤ B) : ‖-x‖ₑ ≤ B := by rw [enorm_neg]; exact h

lemma en_c {c x : ℝ} {W B : ℝ≥0∞} (hc : ‖c‖ₑ ≤ W) (h : ‖x‖ₑ ≤ B) : ‖c * x‖ₑ ≤ W * B := by rw [eNorm_mul]; exact mul_le_mul' hc h

set_option maxHeartbeats 2000000 in
/-- **The errors in the fluxes.** -/
theorem point_all (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) :
    ∃ (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ), (∀ i, Pg 3 (χ i)) ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 50 ∧
      ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
      Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ η₀ → ∀ ω : ℝ, ∀ t ∈ Icc (a + 1) T, 1 ≤ t →
      (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → η ^ 4 ≤ ω → t⁻¹ ^ 4 ≤ ω → ∀ x, (∀ k, |mm a b f k t x| ≤ η) → GG p a T d₁ g s ω t x ≤ 1 →
        (∀ k, ‖dy (mm a b f k) t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x) ∧ ‖(dy^[2] (mm a b f k)) t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x)) ∧
        ∀ i, ‖Phx (mm a b f) i t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x) ∧
          ‖n1 (χ i) (β i) a b f t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x) ∧ ‖n2 V i (χ i) (β' i) a b f t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x) ∧
          ‖dy (n1 (χ i) (β i) a b f) t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x) ∧
          ‖dy (n2 V i (χ i) (β' i) a b f) t x‖ₑ ≤ K * rt (GG p a T d₁ g s ω t x) ∧
          ‖Phx (mm a b f) i t x - tgm V (mm a b f) i t x - dt (n1 (χ i) (β i) a b f) t x - dy (n2 V i (χ i) (β' i) a b f) t x‖ₑ ≤
            K * (mu a b f t x * rt (GG p a T d₁ g s ω t x) + GG p a T d₁ g s ω t x + ENNReal.ofReal t⁻¹ * rt (GG p a T d₁ g s ω t x)) := by
  obtain ⟨χ, hL, tab⟩ := lin_table H hV
  have pχ := fun i => (hL i).pg
  have pψ : ∀ i, Pg 4 fun v => v 0 * χ i v := fun i => by simpa using (pg_co 0).mul (pχ i)
  have tc := ts_chi
  have td := ts_chi.deriv
  -- the constants
  obtain ⟨Kf, hKf, ηf, hηf, hηf1, hfl⟩ := flux_mean H hL tab hp
  obtain ⟨K₀, hK₀, hdf⟩ := df_w hp
  have s1 := fun i => sec_mean H hp (pχ i)
  have s2 := fun i => sec_mean H hp (pψ i)
  choose β Ks hKs ηs hηs hs1 using s1
  choose β' Ks' hKs' ηs' hηs' hs2 using s2
  have w1 := fun i => wv_const (pχ i)
  have w2 := fun i => cu_wv (pχ i)
  choose W1 hW1 using w1
  choose W2 hW2 using w2
  have r00 := fun i => rough_mol hp (hW1 i) tc tc
  have r01 := fun i => rough_mol hp (hW1 i) tc td
  have r10 := fun i => rough_mol hp (hW1 i) td tc
  have q00 := fun i => rough_mol hp (hW2 i) tc tc
  have q01 := fun i => rough_mol hp (hW2 i) tc td
  choose R1 hR1 r00 using r00
  choose R2 hR2 r01 using r01
  choose R3 hR3 r10 using r10
  choose R4 hR4 q00 using q00
  choose R5 hR5 q01 using q01
  have mT := fun i => mol_T_sq (pχ i)
  choose M1 hM1 mT using mT
  have mD1 := fun i => mol_mw_sq (hW1 i)
  have mD2 := fun i => mol_mw_sq (hW2 i)
  choose M2 hM2 mD1 using mD1
  choose M3 hM3 mD2 using mD2
  have ct := fun i => cut_mean (pχ i)
  choose M4 hM4 ct using ct
  have dq1 := fun i => qf_d (β i)
  have dq2 := fun i => qf_d (β' i)
  choose A1 hA1 dq1 using dq1
  choose A2 hA2 dq2 using dq2
  obtain ⟨L1, hL1, mm1⟩ := mm_sq hp 1
  obtain ⟨L2, hL2, mm2⟩ := mm_sq hp 2
  obtain ⟨W, hW, hvc⟩ := vc_bd V
  -- one constant for all
  set Kz : ℝ≥0∞ := 1 + Kf + ENNReal.ofReal K₀ + (∑ i, (Ks i + Ks' i + rt (R1 i) + rt (R2 i) + rt (R3 i) + rt (R4 i) + rt (R5 i) + rt (M1 i) + rt (M2 i) +
    rt (M3 i) + rt (M4 i) + ENNReal.ofReal (A1 i) + ENNReal.ofReal (A2 i))) + rt (2 * L1) + rt (2 * L2) + ENNReal.ofReal W with hKz
  have hKzt : Kz ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hKf⟩, ENNReal.ofReal_ne_top⟩, ENNReal.sum_ne_top.mpr fun i _ => ?_⟩,
      rt_top (ENNReal.mul_ne_top (by norm_num) hL1)⟩, rt_top (ENNReal.mul_ne_top (by norm_num) hL2)⟩, ENNReal.ofReal_ne_top⟩
    simp only [ne_eq, ENNReal.add_eq_top, not_or]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKs i, hKs' i⟩, rt_top (hR1 i)⟩, rt_top (hR2 i)⟩, rt_top (hR3 i)⟩, rt_top (hR4 i)⟩, rt_top (hR5 i)⟩, rt_top (hM1 i)⟩,
      rt_top (hM2 i)⟩, rt_top (hM3 i)⟩, rt_top (hM4 i)⟩, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩
  have z1 : 1 ≤ Kz := by
    have : Kz = 1 + (Kf + ENNReal.ofReal K₀ + (∑ i, (Ks i + Ks' i + rt (R1 i) + rt (R2 i) + rt (R3 i) + rt (R4 i) + rt (R5 i) + rt (M1 i) + rt (M2 i) +
      rt (M3 i) + rt (M4 i) + ENNReal.ofReal (A1 i) + ENNReal.ofReal (A2 i))) + rt (2 * L1) + rt (2 * L2) + ENNReal.ofReal W) := by rw [hKz]; ring
    rw [this]; exact le_self_add
  have zsum : ∀ i, Ks i + Ks' i + rt (R1 i) + rt (R2 i) + rt (R3 i) + rt (R4 i) + rt (R5 i) + rt (M1 i) + rt (M2 i) +
      rt (M3 i) + rt (M4 i) + ENNReal.ofReal (A1 i) + ENNReal.ofReal (A2 i) ≤ Kz := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => Ks i + Ks' i + rt (R1 i) + rt (R2 i) + rt (R3 i) + rt (R4 i) + rt (R5 i) + rt (M1 i) + rt (M2 i) +
      rt (M3 i) + rt (M4 i) + ENNReal.ofReal (A1 i) + ENNReal.ofReal (A2 i)) (fun _ _ => zero_le) (Finset.mem_univ i)
    refine h1.trans ?_
    rw [hKz]
    exact ((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add
  have zi : ∀ i, Ks i ≤ Kz ∧ Ks' i ≤ Kz ∧ rt (R1 i) ≤ Kz ∧ rt (R2 i) ≤ Kz ∧ rt (R3 i) ≤ Kz ∧ rt (R4 i) ≤ Kz ∧ rt (R5 i) ≤ Kz ∧ rt (M1 i) ≤ Kz ∧
      rt (M2 i) ≤ Kz ∧ rt (M3 i) ≤ Kz ∧ rt (M4 i) ≤ Kz ∧ ENNReal.ofReal (A1 i) ≤ Kz ∧ ENNReal.ofReal (A2 i) ≤ Kz := fun i => by
    have h := zsum i
    have l : ∀ {x y : ℝ≥0∞}, x + y ≤ Kz → x ≤ Kz ∧ y ≤ Kz := fun h => ⟨le_self_add.trans h, le_add_self.trans h⟩
    obtain ⟨h, a13⟩ := l h
    obtain ⟨h, a12⟩ := l h
    obtain ⟨h, a11⟩ := l h
    obtain ⟨h, a10⟩ := l h
    obtain ⟨h, a9⟩ := l h
    obtain ⟨h, a8⟩ := l h
    obtain ⟨h, a7⟩ := l h
    obtain ⟨h, a6⟩ := l h
    obtain ⟨h, a5⟩ := l h
    obtain ⟨h, a4⟩ := l h
    obtain ⟨h, a3⟩ := l h
    obtain ⟨a1, a2⟩ := l h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  have zz' : Kf ≤ Kz ∧ ENNReal.ofReal K₀ ≤ Kz ∧ rt (2 * L1) ≤ Kz ∧ rt (2 * L2) ≤ Kz ∧ ENNReal.ofReal W ≤ Kz := by
    have l : ∀ {x y : ℝ≥0∞}, x + y ≤ Kz → x ≤ Kz ∧ y ≤ Kz := fun h => ⟨le_self_add.trans h, le_add_self.trans h⟩
    obtain ⟨h, b5⟩ := l (le_of_eq hKz.symm)
    obtain ⟨h, b4⟩ := l h
    obtain ⟨h, b3⟩ := l h
    obtain ⟨h, -⟩ := l h
    obtain ⟨h, b2⟩ := l h
    obtain ⟨-, b1⟩ := l h
    exact ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨zf, z0, zL1, zL2, zW⟩ := zz'
  set KK : ℝ≥0∞ := 200 * Kz ^ 3 with hKK
  obtain ⟨η₁, hη₁, hη₁s⟩ : ∃ η₁ > (0 : ℝ), ∀ i, η₁ ≤ ηs i ∧ η₁ ≤ ηs' i := by
    refine ⟨min (min (min (ηs 0) (ηs 1)) (min (ηs 2) (ηs 3))) (min (min (ηs' 0) (ηs' 1)) (min (ηs' 2) (ηs' 3))), ?_, fun i => ?_⟩
    · have := hηs 0; have := hηs 1; have := hηs 2; have := hηs 3
      have := hηs' 0; have := hηs' 1; have := hηs' 2; have := hηs' 3
      positivity
    · fin_cases i <;> constructor <;> simp
  refine ⟨χ, β, β', pχ, KK, ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hKzt), min ηf η₁, by positivity, (min_le_left _ _).trans hηf1,
    fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη ω t ht ht1 hD hω1 hω2 x hm hG1 => ?_⟩
  have ht0 : 0 < t := by linarith
  have htb : t ∈ Ico (a + 1) b := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have hηf' : η ≤ ηf := hη.trans (min_le_left _ _)
  have hη1 : η ≤ η₁ := hη.trans (min_le_right _ _)
  have hη50 : η ≤ 1 / 50 := hηf'.trans hηf1
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm 0)
  set G := GG p a T d₁ g s ω t x with hGd
  set e := rt G with he
  set τ := ENNReal.ofReal t⁻¹ with hτ
  have hτ1 : τ ≤ 1 := by rw [hτ, ENNReal.ofReal_le_one]; exact inv_le_one_of_one_le₀ ht1
  have he1 : e ≤ 1 := by
    calc e ≤ rt 1 := rt_mono hG1
      _ = 1 := by unfold rt; exact ENNReal.one_rpow _
  have hee : e * e = G := rt_mul_self G
  have hGe : G ≤ e := by calc G = e * e := hee.symm
                           _ ≤ 1 * e := mul_le_mul_left he1 _
                           _ = e := one_mul _
  have hte : τ * e ≤ e := by calc τ * e ≤ 1 * e := mul_le_mul_left hτ1 _
                               _ = e := one_mul _
  -- the parts of `G`
  have mTc : Measurable (Function.uncurry fun r q => nn 0 (Tc a T g s r q)) := jm_nn (Tc_jm hS hT) 0
  have mpG : Measurable (Function.uncurry (pG a T g 1)) := jm_nn (Dg_jm hS hT 1) 1
  have gP : bx (PP a T g s) t x ≤ G := gg_1 ht1 mTc mpG
  have gT : bx (fun r q => nn 0 (Tc a T g s r q)) t x ≤ G := gg_T
  have gD1 : bx (fun r q => nn 0 (Dg a T g 1 r q)) t x ≤ G := gg_D1
  have gD2 : bx (fun r q => nn 0 (Dg a T g 2 r q)) t x ≤ G := gg_D2
  have gSR : ENNReal.ofReal (t ^ 4) * (bx (pS a T s) t x + bx (pR p a T d₁) t x) ≤ G := gg_SR
  have gS : ENNReal.ofReal (t ^ 4) * bx (pS a T s) t x ≤ G := (mul_le_mul_right le_self_add _).trans gSR
  have gR : ENNReal.ofReal (t ^ 4) * bx (pR p a T d₁) t x ≤ G := (mul_le_mul_right le_add_self _).trans gSR
  have g0η : ENNReal.ofReal (η ^ 4) * bx (fun r q => nn 0 (Dg a T g 0 r q)) t x ≤ G := gg_0 hω1
  have g0t : ENNReal.ofReal (t⁻¹ ^ 4) * bx (fun r q => nn 0 (Dg a T g 0 r q)) t x ≤ G := gg_0 hω2
  obtain ⟨sR, sR'⟩ := small_rt ht1 gR
  obtain ⟨-, sS⟩ := small_rt ht1 gS
  have hbR : bx (pR p a T d₁) t x ≤ G := by
    refine le_trans ?_ gR
    calc _ = 1 * bx (pR p a T d₁) t x := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (by rw [ENNReal.one_le_ofReal]; exact one_le_pow₀ ht1) _
  have hdd : dd p a T d₁ g s t x ≤ G + τ * e := add_le_add gP sR'
  have hdd2 : dd p a T d₁ g s t x ≤ 2 * e := hdd.trans (by rw [two_mul]; exact add_le_add hGe hte)
  -- a square bounded by a part of `G`
  have sq : ∀ {y : ℝ} {M X : ℝ≥0∞}, ENNReal.ofReal (y ^ 2) ≤ M * X → rt M ≤ Kz → X ≤ G → ‖y‖ₑ ≤ Kz * e := fun h h1 h2 => by
    refine (enorm_le_rt h).trans ?_
    rw [rt_mul]; exact mul_le_mul' h1 (rt_mono h2)
  -- the rough parts
  have ro : ∀ {y : ℝ} {M : ℝ≥0∞}, ENNReal.ofReal (y ^ 2) ≤ M * (ENNReal.ofReal (t ^ 2) * bx (pR p a T d₁) t x) → rt M ≤ Kz → ‖y‖ₑ ≤ Kz * (τ * e) := fun h h1 => by
    refine (enorm_le_rt h).trans ?_
    rw [rt_mul]
    refine mul_le_mul' h1 (le_trans (le_of_eq ?_) sR)
    rw [rt_mul, ENNReal.ofReal_pow ht0.le, sq_rt]
  have roe : Kz * (τ * e) ≤ Kz * e := mul_le_mul_right hte _
  -- the derivatives of the moments
  have dm1 : ∀ k, ‖dy (mm a b f k) t x‖ₑ ≤ Kz * e := fun k => by
    have h := mm1 hG hS hT t ht k x
    refine sq (M := 2 * L1) (X := G) (h.trans ?_) zL1 le_rfl
    calc _ ≤ L1 * (G + G) := mul_le_mul_right (add_le_add hbR gD1) _
      _ = _ := by ring
  have dm2 : ∀ k, ‖(dy^[2] (mm a b f k)) t x‖ₑ ≤ Kz * e := fun k => by
    have h := mm2 hG hS hT t ht k x
    refine sq (M := 2 * L2) (X := G) (h.trans ?_) zL2 le_rfl
    calc _ ≤ L2 * (G + G) := mul_le_mul_right (add_le_add hbR gD2) _
      _ = _ := by ring
  have z2 : Kz ≤ Kz ^ 2 := by calc Kz = Kz * 1 := (mul_one _).symm
                                _ ≤ Kz * Kz := mul_le_mul_right z1 _
                                _ = _ := (pow_two _).symm
  have z3 : Kz ^ 2 ≤ Kz ^ 3 := by calc Kz ^ 2 = Kz ^ 2 * 1 := (mul_one _).symm
                                    _ ≤ Kz ^ 2 * Kz := mul_le_mul_right z1 _
                                    _ = _ := (pow_succ _ _).symm
  have z13 : Kz ≤ Kz ^ 3 := z2.trans z3
  have fin : ∀ {q : ℕ} {Y : ℝ≥0∞}, q ≤ 200 → Y ≤ (q : ℝ≥0∞) * Kz ^ 3 * e → Y ≤ KK * e := fun {q Y} hq h => by
    refine h.trans (mul_le_mul_left (mul_le_mul_left ?_ _) _)
    exact_mod_cast hq
  set μ := mu a b f t x with hμ
  have hμ1 : μ ≤ 1 := by
    have h1 : ∀ k : Fin 9, k ≤ 4 → ‖mm a b f k t x‖ₑ ≤ ENNReal.ofReal (1 / 50) := fun k _ => by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal ((hm k).trans hη50)
    refine (sum5_le (m := fun k => mm a b f k t x) h1).trans ?_
    rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_one]
    norm_num
  -- the derivative of a quadratic form
  have dmt : ∀ k : Fin 9, k ≤ 4 → ‖dt (mm a b f k) t x‖ₑ ≤ 7 * (Kz * e) := fun k hk => by
    obtain ⟨c0, c1, c2, c3, c4⟩ := hG.cons htb x
    have one7 : Kz * e ≤ 7 * (Kz * e) := by calc _ = 1 * (Kz * e) := (one_mul _).symm
                                              _ ≤ _ := mul_le_mul_left (by norm_num) _
    rcases five k hk with h | h | h | h | h <;> rw [h]
    · rw [show dt (mm a b f 0) t x = -dy (mm a b f 1) t x by linarith, enorm_neg]; exact (dm1 1).trans one7
    · rw [show dt (mm a b f 1) t x = -(dy (mm a b f 5) t x + 1 / 3 * dy (mm a b f 4) t x) by linarith, enorm_neg]
      refine (enorm_add_le _ _).trans ((add_le_add (dm1 5) (en_c (W := 1) (by rw [Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_le_one]; norm_num)
        (dm1 4))).trans ?_)
      calc _ = 2 * (Kz * e) := by ring
        _ ≤ _ := mul_le_mul_left (by norm_num) _
    · rw [show dt (mm a b f 2) t x = -dy (mm a b f 6) t x by linarith, enorm_neg]; exact (dm1 6).trans one7
    · rw [show dt (mm a b f 3) t x = -dy (mm a b f 7) t x by linarith, enorm_neg]; exact (dm1 7).trans one7
    · rw [show dt (mm a b f 4) t x = -(2 * dy (mm a b f 8) t x + 5 * dy (mm a b f 1) t x) by linarith, enorm_neg]
      refine (enorm_add_le _ _).trans ((add_le_add (en_c (W := 2) (le_of_eq (by rw [Real.eNorm_eq_ofReal (by norm_num)]; norm_num)) (dm1 8))
        (en_c (W := 5) (le_of_eq (by rw [Real.eNorm_eq_ofReal (by norm_num)]; norm_num)) (dm1 1))).trans (le_of_eq (by ring)))
  have qx : ∀ {A : ℝ} {q : ℝ} {m' : Fin 9 → ℝ} {B : ℝ≥0∞}, 0 ≤ A → ENNReal.ofReal A ≤ Kz → (∀ k : Fin 9, k ≤ 4 → ‖m' k‖ₑ ≤ B) →
      |q| ≤ A * ((|mm a b f 0 t x| + |mm a b f 1 t x| + |mm a b f 2 t x| + |mm a b f 3 t x| + |mm a b f 4 t x|) *
        (|m' 0| + |m' 1| + |m' 2| + |m' 3| + |m' 4|)) → ‖q‖ₑ ≤ Kz * (μ * (5 * B)) := fun hA h1 h2 h3 =>
    (abs5 _ hA _ (fun k => mm a b f k t x) _ h3).trans (mul_le_mul' h1 (mul_le_mul_right (sum5_le h2) _))
  refine ⟨fun k => ⟨?_, ?_⟩, fun i => ?_⟩
  · exact fin (q := 1) (by norm_num) (by simpa using (dm1 k).trans (mul_le_mul_left z13 _))
  · exact fin (q := 1) (by norm_num) (by simpa using (dm2 k).trans (mul_le_mul_left z13 _))
  obtain ⟨zs, zs', zr1, zr2, zr3, zr4, zr5, zm1, zm2, zm3, zm4, za1, za2⟩ := zi i
  -- the derivatives of `N` and `N'`
  obtain ⟨nx1, nt1⟩ := nx_hasD hG (hW1 i) t x
  obtain ⟨nx2, -⟩ := nx_hasD hG (hW2 i) t x
  obtain ⟨qa, da, ba⟩ := dq1 i (m := fun k x => mm a b f k t x) (fun k => mm_hasDx hG k t x)
  obtain ⟨qb, db, bb⟩ := dq1 i (m := fun k t => mm a b f k t x) (fun k => mm_hasDt hG k t x)
  obtain ⟨qc, dc', bc⟩ := dq2 i (m := fun k x => mm a b f k t x) (fun k => mm_hasDx hG k t x)
  have eqa : ‖qa‖ₑ ≤ Kz * (μ * (5 * (Kz * e))) := qx (hA1 i) za1 (fun k _ => dm1 k) ba
  have eqb : ‖qb‖ₑ ≤ Kz * (μ * (5 * (7 * (Kz * e)))) := qx (hA1 i) za1 dmt bb
  have eqc : ‖qc‖ₑ ≤ Kz * (μ * (5 * (Kz * e))) := qx (hA2 i) za2 (fun k _ => dm1 k) bc
  have dn1x : dy (n1 (χ i) (β i) a b f) t x = Mol chi (deriv chi) (qT a b f fun _ => χ i) t x - qa := (nx1.sub da).deriv
  have dn1t : dt (n1 (χ i) (β i) a b f) t x = Mol (deriv chi) chi (qT a b f fun _ => χ i) t x - qb := (nt1.sub db).deriv
  have dn2x : dy (n2 V i (χ i) (β' i) a b f) t x = Mol chi (deriv chi) (qT a b f (cu (χ i))) t x - tgm V (mm a b f) i t x - qc :=
    ((nx2.sub (lm_hasDx hG V i t x)).sub dc').deriv
  -- the means of the deviation
  have m1x := mol_qT hS hT (hW1 i) hG tc td ht x
  have m1t := mol_qT hS hT (hW1 i) hG td tc ht x
  have m10 := mol_qT hS hT (hW1 i) hG tc tc ht x
  have m2x := mol_qT hS hT (hW2 i) hG tc td ht x
  have m20 := mol_qT hS hT (hW2 i) hG tc tc ht x
  rw [mT_x hS hT (hW1 i)] at m1x
  rw [mT_x hS hT (hW2 i)] at m2x
  have mtt := mol_mw_t hS hT (pχ i) hγ hC ht x
  have m1t' : Mol (deriv chi) chi (qT a b f fun _ => χ i) t x = Mol (deriv chi) chi (dT a T d₁ fun _ => χ i) t x +
      Mol chi chi (fun t x => mw (χ i) (Tc a T g s t x)) t x := by rw [m1t]; congr 1
  have ρ1 := ro (r00 i hG hS hT t ht1 x) zr1
  have ρ2 := ro (r01 i hG hS hT t ht1 x) zr2
  have ρ3 := ro (r10 i hG hS hT t ht1 x) zr3
  have ρ4 := ro (q00 i hG hS hT t ht1 x) zr4
  have ρ5 := ro (q01 i hG hS hT t ht1 x) zr5
  have t1 := sq (mT i hS hT hγ hC t x) zm1 gT
  have t2 := sq (mD1 i hS hT 1 t x) zm2 gD1
  have t3 := sq (mD2 i hS hT 1 t x) zm3 gD1
  -- the cut-off
  set c1 := Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 1 t x)) t x - Mol chi chi (fun t x => mw (cu (χ i) t) (Dg a T g 1 t x)) t x with hc1
  set c0 := Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 0 t x)) t x - Mol chi chi (fun t x => mw (cu (χ i) t) (Dg a T g 0 t x)) t x with hc0
  have ec0 : ‖c0‖ₑ ≤ Kz * e := sq (ct i hS hT t ht1 0 x) zm4 g0t
  have ec1 : ‖c1‖ₑ ≤ Kz * (τ * e) := by
    refine (enorm_le_rt (ct i hS hT t ht1 1 x)).trans ?_
    rw [rt_mul]
    refine mul_le_mul' zm4 ?_
    have h1 : ENNReal.ofReal (t⁻¹ ^ 4) ≤ τ ^ 2 := by
      rw [hτ, ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht1) (by norm_num))
    calc _ ≤ rt (τ ^ 2 * G) := rt_mono (mul_le_mul' h1 gD1)
      _ = _ := by rw [rt_mul, sq_rt]
  -- the flux
  have F := hfl hG hS hT hγ hC η hηf' t ht hD x hm i
  set Φ := Phx (mm a b f) i t x with hΦ
  set T1 := Mol chi chi (fun t x => mw (χ i) (Tc a T g s t x)) t x with hT1
  set D1 := Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 1 t x)) t x with hD1
  set D1c := Mol chi chi (fun t x => mw (cu (χ i) t) (Dg a T g 1 t x)) t x with hD1c
  have F' : ‖Φ - T1 - D1‖ₑ ≤ Kz * (G + τ * e + μ * e + τ * e) := by
    refine F.trans (mul_le_mul' zf ?_)
    exact add_le_add (add_le_add hdd (mul_le_mul_right (rt_mono gP) _)) sS
  have F2 : G + τ * e + μ * e + τ * e ≤ 4 * e := by
    calc _ ≤ e + e + 1 * e + e := by gcongr
      _ = _ := by ring
  have eD1 : D1 = c1 + D1c := by rw [hc1]; ring
  have bD1 : ‖D1‖ₑ ≤ 2 * (Kz * e) := by
    rw [eD1]
    refine (enorm_add_le _ _).trans ((add_le_add (ec1.trans roe) t3).trans (le_of_eq (two_mul _).symm))
  have bΦ : ‖Φ‖ₑ ≤ 7 * (Kz * e) := by
    have e1 : Φ = (Φ - T1 - D1) + (T1 + D1) := by ring
    rw [e1]
    calc _ ≤ Kz * (4 * e) + (Kz * e + 2 * (Kz * e)) :=
          (enorm_add_le _ _).trans (add_le_add (F'.trans (mul_le_mul_right F2 _)) ((enorm_add_le _ _).trans (add_le_add t1 bD1)))
      _ = _ := by ring
  -- the parts that are orthogonal to the null space
  have pD0 : ∀ r y, Pg 0 (Dg a T g 0 r y) := fun r y => by obtain ⟨B, hB⟩ := Dg_dc hS hT 0; exact (hB r y).pg
  obtain ⟨Mq, aq⟩ := mwD_av hS hT (pχ i) 0
  have S1 := hs1 i hG hS hT hγ hC η (hη1.trans (hη₁s i).1) t ht hD x hm (fun t x => mw (χ i) (Dg a T g 0 t x)) Mq aq (fun r y => by
    have q1 : Pg 5 fun v => χ i v * Dg a T g 0 r y v := ((pχ i).mul (pD0 r y)).up (by norm_num)
    have q2 : Pg 5 fun v => χ i v * Proj (Dg a T g 0 r y) v := (pχ i).mul (pg_Proj (pD0 r y))
    have h1 := ls_proj (hL i) (pD0 r y)
    have h2 := pg_sub_int q1 q2
    rw [h1, sub_zero] at h2
    unfold mw
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring))
  have hS2e : rt (bx (PP a T g s) t x + ENNReal.ofReal (η ^ 4) * bx (fun r q => nn 0 (Dg a T g 0 r q)) t x) ≤ 2 * e := by
    calc _ ≤ rt (2 ^ 2 * G) := rt_mono (by
            calc _ ≤ G + G := add_le_add gP g0η
              _ = 2 * G := (two_mul _).symm
              _ ≤ _ := mul_le_mul_left (by norm_num) _)
      _ = _ := by rw [rt_mul, sq_rt]
  have hSe : ∀ {q : ℝ} {Ko : ℝ≥0∞}, Ko ≤ Kz → ‖q‖ₑ ≤ Ko * (dd p a T d₁ g s t x + rt (bx (PP a T g s) t x + ENNReal.ofReal (η ^ 4) *
      bx (fun r q => nn 0 (Dg a T g 0 r q)) t x)) → ‖q‖ₑ ≤ Kz * (4 * e) := fun h h1 => h1.trans (mul_le_mul' h (by
        calc _ ≤ 2 * e + 2 * e := add_le_add hdd2 hS2e
          _ = _ := by ring))
  have S1' := hSe zs S1
  -- the second one
  obtain ⟨-, hRk⟩ := hdf hG hS hT hγ hC η (hη50.trans (by norm_num)) t ht hD x hm
  obtain ⟨Mψ, aψ⟩ := mwD_av hS hT (pψ i) 0
  set k1 := (vc V i).1 with hk1
  set k2 := (vc V i).2.1 with hk2
  set v1 := (vc V i).2.2.1 with hv1
  set v2 := (vc V i).2.2.2 with hv2
  obtain ⟨Mk1, ak1⟩ := mgD_av hS hT 0 k1
  obtain ⟨Mk2, ak2⟩ := mgD_av hS hT 0 k2
  set Qf : ℝ → ℝ → ℝ := fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 0 t x) - (v1 * mg (Dg a T g 0 t x) k1 + v2 * mg (Dg a T g 0 t x) k2) with hQf
  have aL : Av (|v1| * Mk1 + |v2| * Mk2) fun t x => v1 * mg (Dg a T g 0 t x) k1 + v2 * mg (Dg a T g 0 t x) k2 := by
    refine ⟨(ak1.meas.const_mul v1).add (ak2.meas.const_mul v2), ?_⟩
    filter_upwards [ak1.bd, ak2.bd] with q h1 h2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  have aQ : Av (Mψ + (|v1| * Mk1 + |v2| * Mk2)) Qf := by
    refine ⟨aψ.meas.sub aL.meas, ?_⟩
    filter_upwards [aψ.bd, aL.bd] with q h1 h2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have S2 := hs2 i hG hS hT hγ hC η (hη1.trans (hη₁s i).2) t ht hD x hm Qf _ aQ (fun r y => by
    have q1 : Pg 6 fun v => χ i v * (v 0 * Dg a T g 0 r y v) := ((pχ i).mul ((pg_co 0).mul (pD0 r y))).up (by norm_num)
    have q2 : Pg 6 fun v => χ i v * (v 0 * Proj (Dg a T g 0 r y) v) := (pχ i).mul ((pg_co 0).mul (pg_Proj (pD0 r y)))
    have h1 := ls_flux hL tab i (pD0 r y)
    rw [tgt_vc] at h1
    have h2 := pg_sub_int q1 q2
    rw [h1] at h2
    have h3 : mw (fun v => v 0 * χ i v) (Dg a T g 0 r y) = ∫ v, sM v * (χ i v * (v 0 * Dg a T g 0 r y v)) := by
      unfold mw; exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    simp only [hQf]
    rw [h3, ← h2]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring))
  have S2' := hSe zs' S2
  have eQf : Mol chi chi Qf t x = Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 0 t x)) t x -
      (v1 * Mol chi chi (fun t x => mg (Dg a T g 0 t x) k1) t x + v2 * Mol chi chi (fun t x => mg (Dg a T g 0 t x) k2) t x) := by
    have h1 := mol_lin tc tc aQ aψ aL 1 (-1) (Eventually.of_forall fun r => by simp only [hQf]; ring) t x
    rw [h1, mol_lin tc tc aL ak1 ak2 v1 v2 (Eventually.of_forall fun r => rfl) t x]; ring
  have ek : ∀ k, mm a b f k t x = Mol chi chi (dm a T d₁ k) t x + Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x := fun k => by
    have := mm_dyj hG hS hT ht 0 k x
    simpa using this
  have rk : ∀ k, ‖Mol chi chi (dm a T d₁ k) t x‖ₑ ≤ Kz * e := fun k => (hRk k).trans (mul_le_mul' z0 (sR'.trans hte))
  have vb : ‖v1‖ₑ ≤ Kz ∧ ‖v2‖ₑ ≤ Kz := by
    constructor <;> rw [Real.eNorm_eq_ofReal_abs]
    · exact (ENNReal.ofReal_le_ofReal (hvc i).1).trans zW
    · exact (ENNReal.ofReal_le_ofReal (hvc i).2).trans zW
  have btg : ‖tgm V (mm a b f) i t x‖ₑ ≤ 2 * (Kz * (Kz * e)) := by
    rw [tgm_vc]
    refine (enorm_add_le _ _).trans ((add_le_add (en_c vb.1 (dm1 _)) (en_c vb.2 (dm1 _))).trans (le_of_eq (two_mul _).symm))
  have hμe : ∀ B : ℝ≥0∞, Kz * (μ * B) ≤ Kz * B := fun B => mul_le_mul_right (by
    calc μ * B ≤ 1 * B := mul_le_mul_left hμ1 _
      _ = B := one_mul _) _
  have k23 : ∀ {q : ℝ≥0∞}, Kz * q ≤ Kz ^ 3 * q := fun {q} => mul_le_mul_left z13 _
  have kk3 : ∀ {q : ℝ≥0∞}, Kz * (Kz * q) ≤ Kz ^ 3 * q := fun {q} => by
    calc _ = Kz ^ 2 * q := by ring
      _ ≤ _ := mul_le_mul_left z3 _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fin (q := 7) (by norm_num) (bΦ.trans ?_)
    calc _ ≤ 7 * (Kz ^ 3 * e) := mul_le_mul_right k23 _
      _ = _ := by push_cast; ring
  · -- the size of `n`
    have e1 : n1 (χ i) (β i) a b f t x = Mol chi chi (dT a T d₁ fun _ => χ i) t x +
        (Mol chi chi (fun t x => mw (χ i) (Dg a T g 0 t x)) t x - qf (β i) fun k => mm a b f k t x) := by
      unfold n1 Nx; rw [m10]; ring
    rw [e1]
    refine fin (q := 5) (by norm_num) (((enorm_add_le _ _).trans (add_le_add (ρ1.trans roe) S1')).trans ?_)
    calc _ = 5 * (Kz * e) := by ring
      _ ≤ 5 * (Kz ^ 3 * e) := mul_le_mul_right k23 _
      _ = _ := by push_cast; ring
  · -- the size of `n'`
    have e1 : n2 V i (χ i) (β' i) a b f t x = (Mol chi chi (dT a T d₁ (cu (χ i))) t x + -c0) + ((Mol chi chi Qf t x - qf (β' i) fun k => mm a b f k t x) +
        -(v1 * Mol chi chi (dm a T d₁ k1) t x + v2 * Mol chi chi (dm a T d₁ k2) t x)) := by
      unfold n2 Nx Lm; rw [m20, eQf, ← hk1, ← hk2, ← hv1, ← hv2, ek k1, ek k2, hc0]; ring
    rw [e1]
    refine fin (q := 8) (by norm_num) (((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (ρ4.trans roe) (en_neg (ec0))))
      ((enorm_add_le _ _).trans (add_le_add S2' (en_neg
        ((enorm_add_le _ _).trans (add_le_add (en_c vb.1 (rk k1)) (en_c vb.2 (rk k2))))))))).trans ?_)
    calc _ = 6 * (Kz * e) + 2 * (Kz * (Kz * e)) := by ring
      _ ≤ 6 * (Kz ^ 3 * e) + 2 * (Kz ^ 3 * e) := add_le_add (mul_le_mul_right k23 _) (mul_le_mul_right kk3 _)
      _ = _ := by push_cast; ring
  · rw [dn1x, m1x, sub_eq_add_neg]
    refine fin (q := 7) (by norm_num) (((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (ρ2.trans roe) t2))
      (en_neg (eqa.trans (hμe _))))).trans ?_)
    calc _ = 2 * (Kz * e) + 5 * (Kz * (Kz * e)) := by ring
      _ ≤ 2 * (Kz ^ 3 * e) + 5 * (Kz ^ 3 * e) := add_le_add (mul_le_mul_right k23 _) (mul_le_mul_right kk3 _)
      _ = _ := by push_cast; ring
  · rw [dn2x, m2x, show ∀ u v w z : ℝ, u + v - w - z = (u + v) + (-w + -z) from fun u v w z => by ring]
    refine fin (q := 9) (by norm_num) (((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (ρ5.trans roe) t3))
      ((enorm_add_le _ _).trans (add_le_add (en_neg (btg)) (en_neg (eqc.trans (hμe _))))))).trans ?_)
    calc _ = 2 * (Kz * e) + 7 * (Kz * (Kz * e)) := by ring
      _ ≤ 2 * (Kz ^ 3 * e) + 7 * (Kz ^ 3 * e) := add_le_add (mul_le_mul_right k23 _) (mul_le_mul_right kk3 _)
      _ = _ := by push_cast; ring
  · -- the error
    have e1 : Φ - tgm V (mm a b f) i t x - dt (n1 (χ i) (β i) a b f) t x - dy (n2 V i (χ i) (β' i) a b f) t x =
        (Φ - T1 - D1) + (((-Mol (deriv chi) chi (dT a T d₁ fun _ => χ i) t x + -Mol chi (deriv chi) (dT a T d₁ (cu (χ i))) t x) + c1) + (qb + qc)) := by
      rw [dn1t, dn2x, m1t', m2x, eD1]; ring
    rw [e1]
    refine ((enorm_add_le _ _).trans (add_le_add F' ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add
      ((enorm_add_le _ _).trans (add_le_add (en_neg (ρ3)) (en_neg (ρ5)))) ec1)) ((enorm_add_le _ _).trans
        (add_le_add eqb eqc)))))).trans ?_
    set Q := μ * e + G + τ * e with hQ
    calc _ = Kz * G + 5 * (Kz * (τ * e)) + Kz * (μ * e) + 40 * (Kz * (Kz * (μ * e))) := by ring
      _ ≤ Kz ^ 3 * G + 5 * (Kz ^ 3 * (τ * e)) + Kz ^ 3 * (μ * e) + 40 * (Kz ^ 3 * (μ * e)) :=
          add_le_add (add_le_add (add_le_add k23 (mul_le_mul_right k23 _)) k23) (mul_le_mul_right kk3 _)
      _ ≤ Kz ^ 3 * Q + 5 * (Kz ^ 3 * Q) + Kz ^ 3 * Q + 40 * (Kz ^ 3 * Q) := by
          have h1 : G ≤ Q := (le_add_self (a := G)).trans le_self_add
          have h2 : τ * e ≤ Q := le_add_self
          have h3 : μ * e ≤ Q := le_self_add.trans le_self_add
          exact add_le_add (add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right (mul_le_mul_right h2 _) _)) (mul_le_mul_right h3 _))
            (mul_le_mul_right (mul_le_mul_right h3 _) _)
      _ = 47 * (Kz ^ 3 * Q) := by ring
      _ ≤ 200 * (Kz ^ 3 * Q) := mul_le_mul_left (by norm_num) _
      _ = _ := by rw [hKK]; ring

end DiffusionWaves.FB.GL
