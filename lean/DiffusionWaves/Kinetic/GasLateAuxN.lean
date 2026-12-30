-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxK

public import DiffusionWaves.Kinetic.GasLateAuxF

public import DiffusionWaves.Kinetic.GasLateAuxJ

public import DiffusionWaves.Kinetic.FluidBoundsAuxJ

import Mathlib.Tactic

@[expose] public section

/-!
# Regularity, and independence of the time interval

The means at the time `t` do not depend on the end of the time interval. So they are defined for all late times.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Independence of the end of the interval -/

lemma mol_b {α β : ℝ → ℝ} (hα : Ts α) {Q Q' : ℝ → ℝ → ℝ} {t : ℝ} (h : ∀ r < t, ∀ x, Q r x = Q' r x) (x : ℝ) : Mol α β Q t x = Mol α β Q' t x := by
  unfold Mol
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  beta_reduce
  by_cases hr : r ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [h (t - r) (by linarith [hr.1])]
  · simp only [hα.supp r hr, zero_mul, integral_zero]

lemma DD_b {a b b' : ℝ} (f : ℝ → Phase → ℝ) {r : ℝ} (h : r < b) (h' : r < b') (z : Phase) : DD a b f r z = DD a b' f r z := by
  unfold DD
  by_cases ha : a ≤ r
  · rw [indicator_of_mem (show r ∈ Ico a b from ⟨ha, h⟩), indicator_of_mem (show r ∈ Ico a b' from ⟨ha, h'⟩)]
  · rw [indicator_of_notMem (fun hr : r ∈ Ico a b => ha hr.1), indicator_of_notMem (fun hr : r ∈ Ico a b' => ha hr.1)]

lemma qT_b {a b b' : ℝ} (f : ℝ → Phase → ℝ) (Ψ : ℝ → Vec3 → ℝ) {r : ℝ} (h : r < b) (h' : r < b') (x : ℝ) : qT a b f Ψ r x = qT a b' f Ψ r x := by
  unfold qT
  exact integral_congr_ae (Eventually.of_forall fun v => by beta_reduce; rw [DD_b f h h'])

lemma nx_b {a b b' : ℝ} (f : ℝ → Phase → ℝ) (Ψ : ℝ → Vec3 → ℝ) {t : ℝ} (h : t ≤ b) (h' : t ≤ b') (x : ℝ) : Nx Ψ a b f t x = Nx Ψ a b' f t x :=
  mol_b ts_chi (fun r hr x => qT_b f Ψ (hr.trans_le h) (hr.trans_le h') x) x

lemma mm_b {a b b' : ℝ} (f : ℝ → Phase → ℝ) (k : Fin 9) {t : ℝ} (h : t ≤ b) (h' : t ≤ b') (x : ℝ) : mm a b f k t x = mm a b' f k t x := nx_b f _ h h' x

lemma n1_b {a b b' : ℝ} (f : ℝ → Phase → ℝ) (χ : Vec3 → ℝ) (β : Fin 5 → Fin 5 → ℝ) {t : ℝ} (h : t ≤ b) (h' : t ≤ b') (x : ℝ) :
    n1 χ β a b f t x = n1 χ β a b' f t x := by
  have e : (fun k => mm a b f k t x) = fun k => mm a b' f k t x := funext fun k => mm_b f k h h' x
  unfold n1; rw [nx_b f _ h h', e]

lemma n2_b (V : FluidPar) (i : Fin 4) {a b b' : ℝ} (f : ℝ → Phase → ℝ) (χ : Vec3 → ℝ) (β : Fin 5 → Fin 5 → ℝ) {t : ℝ} (h : t ≤ b) (h' : t ≤ b') (x : ℝ) :
    n2 V i χ β a b f t x = n2 V i χ β a b' f t x := by
  have e : (fun k => mm a b f k t x) = fun k => mm a b' f k t x := funext fun k => mm_b f k h h' x
  unfold n2 Lm; rw [nx_b f _ h h', mm_b f _ h h', mm_b f _ h h', e]

lemma phx_b {a b b' : ℝ} (f : ℝ → Phase → ℝ) (i : Fin 4) {t : ℝ} (h : t ≤ b) (h' : t ≤ b') (x : ℝ) : Phx (mm a b f) i t x = Phx (mm a b' f) i t x := by
  rw [Phx_Pc, Phx_Pc]
  congr 1
  funext k; exact mm_b f k h h' x

/-- A family of functions that does not depend on the end of the interval, as one function. -/
noncomputable def exb (F : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := F (t + 1) t x

/-! ### Regularity -/

lemma tame_glue {c B : ℝ} {k : ℝ → ℝ → ℝ} (h : ∀ b > B, Tame (Ioo c b) k) : Tame (Ioi c) k := by
  constructor
  · intro z hz
    have hz1 : c < z.1 := hz.1
    have h1 := (h (max B z.1 + 1) (by linarith [le_max_left B z.1])).1 z ⟨⟨hz1, by linarith [le_max_right B z.1]⟩, mem_univ _⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin_of_mem_nhds ?_
    exact (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hz1, by linarith [le_max_right B z.1]⟩, mem_univ _⟩
  · intro m j K hK hc
    obtain ⟨M, hM⟩ := hc.bddAbove
    refine (h (max B M + 1) (by linarith [le_max_left B M])).2 m j K (fun t ht => ⟨hK ht, ?_⟩) hc
    linarith [hM ht, le_max_right B M]

lemma cont_glue {c B : ℝ} {k : ℝ → ℝ → ℝ} (h : ∀ b > B, ContinuousOn (Function.uncurry k) (Ioo c b ×ˢ univ)) :
    ContinuousOn (Function.uncurry k) (Ioi c ×ˢ univ) := by
  intro z hz
  have hz1 : c < z.1 := hz.1
  have h1 := h (max B z.1 + 1) (by linarith [le_max_left B z.1]) z ⟨⟨hz1, by linarith [le_max_right B z.1]⟩, mem_univ _⟩
  refine h1.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
  exact (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hz1, by linarith [le_max_right B z.1]⟩, mem_univ _⟩

lemma solves_glue {V : FluidPar} {F : Flow} {c B : ℝ} (h : ∀ b > B, F.Solves V (Ioo c b)) : F.Solves V (Ioi c) := by
  have pt : ∀ t ∈ Ioi c, ∃ b > B, t ∈ Ioo c b := fun t ht =>
    ⟨max B t + 1, by linarith [le_max_left B t], ht, by linarith [le_max_right B t]⟩
  exact {
    isOpen := isOpen_Ioi
    p_pos := fun t ht y => by obtain ⟨b, hb, h1⟩ := pt t ht; exact (h b hb).p_pos t h1 y
    tame_p := tame_glue fun b hb => (h b hb).tame_p
    tame_u := tame_glue fun b hb => (h b hb).tame_u
    tame_w₁ := tame_glue fun b hb => (h b hb).tame_w₁
    tame_w₂ := tame_glue fun b hb => (h b hb).tame_w₂
    tame_S := tame_glue fun b hb => (h b hb).tame_S
    tame_Ru := tame_glue fun b hb => (h b hb).tame_Ru
    tame_R₁ := tame_glue fun b hb => (h b hb).tame_R₁
    tame_R₂ := tame_glue fun b hb => (h b hb).tame_R₂
    tame_RS := tame_glue fun b hb => (h b hb).tame_RS
    tame_src := tame_glue fun b hb => (h b hb).tame_src
    eq_τ := fun t ht y => by obtain ⟨b, hb, h1⟩ := pt t ht; exact (h b hb).eq_τ t h1 y
    eq_u := fun t ht y => by obtain ⟨b, hb, h1⟩ := pt t ht; exact (h b hb).eq_u t h1 y
    eq_w₁ := fun t ht y => by obtain ⟨b, hb, h1⟩ := pt t ht; exact (h b hb).eq_w₁ t h1 y
    eq_w₂ := fun t ht y => by obtain ⟨b, hb, h1⟩ := pt t ht; exact (h b hb).eq_w₂ t h1 y
    eq_S := fun t ht y => by obtain ⟨b, hb, h1⟩ := pt t ht; exact (h b hb).eq_S t h1 y }

lemma LC.fsum {J : Set ℝ} (hJ : IsOpen J) {n : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι) {K : ι → ℝ → ℝ → ℝ} (h : ∀ i, LC J n (K i))
    (h0 : LC J n fun _ _ => (0 : ℝ)) : LC J n fun t x => ∑ i ∈ S, K i t x := by
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add hJ ih

lemma qf_LC {J : Set ℝ} (hJ : IsOpen J) {n : ℕ} {m : Fin 9 → ℝ → ℝ → ℝ} (h : ∀ k, LC J n (m k)) (β : Fin 5 → Fin 5 → ℝ) :
    LC J n fun t x => qf β fun k => m k t x := by
  have h0 : LC J n fun _ _ => (0 : ℝ) := ((h 0).smul hJ 0).congr hJ fun t _ x => (zero_mul _).symm
  have hc : ∀ i, LC J n fun t x => cc (fun k => m k t x) i := fun i => by
    have h5 : LC J n fun t x => (m 4 t x - 3 * m 0 t x) / 6 :=
      (((h 4).sub hJ ((h 0).smul hJ 3)).smul hJ (1 / 6)).congr hJ fun t _ x => by ring
    fin_cases i
    · exact (h 0).sub hJ (h5.smul hJ 3)
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h5
  unfold qf
  exact LC.fsum hJ _ (fun i => LC.fsum hJ _ (fun j => (LC.mul hJ (hc i).toBC (hc j)).smul hJ (β i j)) h0) h0

section L2

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hG : Gs p ε a b f f₀) (hS : Split p γ C ε a b f d₁ g s)

include hG hS

/-- The moments on a shorter interval are square integrable. -/
lemma qT_L2 (hγ : 0 < γ) {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (hΨ : Wv Ψ K) {b' : ℝ} (hb : b' < b) :
    (∫⁻ r, ∫⁻ x, ENNReal.ofReal (qT a b' f Ψ r x ^ 2)) < ⊤ := by
  have hab : a < b := by linarith [hG.hab]
  set T := max a b' with hTd
  have hT : T ∈ Ico a b := ⟨le_max_left _ _, max_lt hab hb⟩
  obtain ⟨M, hM, hd⟩ := dT_sq hG.hp hΨ
  have pa : Pg 4 fun v => K * ang v ^ 4 := ⟨(FB.measurable_ang.pow_const 4).const_mul _, K, fun v => by
    rw [abs_of_nonneg (mul_nonneg hΨ.nonneg (by have := ang_pos v; positivity))]⟩
  set N := nn 0 (fun v => sM v * (K * ang v ^ 4)) with hN
  have hNt : N ≠ ⊤ := (pa.nn 0).ne
  have hd1 := hS.meas_d₁
  set B : ℝ → ℝ≥0∞ := fun r => (2 * (M * ENNReal.ofReal ((1 + |T|) ^ 2))) * roughSq p d₁ r + 2 * (N * ENNReal.ofReal C) with hB
  have key : ∀ r, (∫⁻ x, ENNReal.ofReal (qT a b' f Ψ r x ^ 2)) ≤ (Icc a T).indicator B r := by
    intro r
    by_cases hr : r ∈ Ico a b'
    · have hrT : r ∈ Icc a T := ⟨hr.1, hr.2.le.trans (le_max_right _ _)⟩
      rw [indicator_of_mem hrT]
      have h1 : (∫⁻ x, ENNReal.ofReal (qT a b' f Ψ r x ^ 2)) ≤ ∫⁻ x, ((2 * (M * ENNReal.ofReal ((1 + |T|) ^ 2))) * pR p a T d₁ r x +
          2 * (N * nn 0 (Dg a T g 0 r x))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [qT_split hS hT hΨ hG hrT] with x hx
        rw [qT_b f Ψ hr.2 (hr.2.trans hb), hx]
        refine (ofReal_add_sq _ _).trans (add_le_add ?_ (mul_le_mul_right ?_ _))
        · rw [mul_assoc]
          refine mul_le_mul_right ((hd a T d₁ hd1 r x).trans (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _)) _
          have ha := hG.ha
          have h0 : 0 ≤ r := ha.trans hr.1
          rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hrT.2)]
          exact pow_le_pow_left₀ (by positivity) (by linarith [hrT.2]) 2
        · have h2 := csL (φ := fun v => sM v * Ψ r v) (measurable_sM.mul (hΨ.m r)) (Dg_meas hS hT 0 r x)
          simp only [mul_assoc] at h2
          unfold mw
          refine h2.trans (mul_le_mul_left (nn_le fun v => ?_) _)
          have h3 := sM_pos v
          have h4 := ang_pos v
          rw [abs_mul, abs_of_pos h3, abs_of_nonneg (mul_nonneg h3.le (mul_nonneg hΨ.nonneg (by positivity)))]
          exact mul_le_mul_of_nonneg_left (hΨ.pg r v) h3.le
      refine h1.trans ?_
      have m1 : Measurable fun x => (2 * (M * ENNReal.ofReal ((1 + |T|) ^ 2))) * pR p a T d₁ r x :=
        ((pR_jm hd1 p a T).comp measurable_prodMk_left).const_mul _
      rw [lintegral_add_left m1, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)),
        lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ hNt, nn_psq hS hT hrT 0]
      refine add_le_add (mul_le_mul_right (pR_rough hS T r) _) (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _)
      exact hS.g_sq r ⟨hr.1, hr.2.trans hb⟩
    · have e : ∀ x, qT a b' f Ψ r x = 0 := fun x => by
        unfold qT DD
        simp only [indicator_of_notMem hr, zero_mul, integral_zero]
      simp [e]
  refine lt_of_le_of_lt (lintegral_mono key) ?_
  rw [lintegral_indicator measurableSet_Icc, hB, lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top))]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)).lt_top
    ((rough_tail hS hγ le_rfl hT.2).trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [lintegral_const]
  refine ENNReal.mul_lt_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hNt ENNReal.ofReal_ne_top)).lt_top ?_
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

lemma Gs.sub {b' : ℝ} (hb : a + 2 < b') (hbb : b' ≤ b) : Gs p ε a b' f f₀ :=
  ⟨hG.hp, hG.ha, hb, hG.hε, hG.sol, fun t ht => hG.near t ⟨ht.1, ht.2.trans_le hbb⟩⟩

lemma nx_LC (hγ : 0 < γ) {Ψ : ℝ → Vec3 → ℝ} {K : ℝ} (hΨ : Wv Ψ K) {b' : ℝ} (hb : a + 2 < b') (hbb : b' < b) (n : ℕ) : LC univ n (Nx Ψ a b' f) := by
  obtain ⟨C', av⟩ := qT_av hΨ (Gs.sub hG hS hb hbb.le)
  exact mol_LC av (qT_L2 hG hS hγ hΨ hbb) n ts_chi ts_chi

lemma mm_LC (hγ : 0 < γ) {b' : ℝ} (hb : a + 2 < b') (hbb : b' < b) (n : ℕ) (k : Fin 9) : LC univ n (mm a b' f k) := by
  obtain ⟨K, hK⟩ := wv_const (pg_phi k)
  exact nx_LC hG hS hγ hK hb hbb n

lemma mm_L2 (hγ : 0 < γ) {b' : ℝ} (hbb : b' < b) (k : Fin 9) : (∫⁻ r, ∫⁻ x, ENNReal.ofReal (qm a b' f k r x ^ 2)) < ⊤ := by
  obtain ⟨K, hK⟩ := wv_const (pg_phi k)
  exact qT_L2 hG hS hγ hK hbb

lemma n1_LC (hγ : 0 < γ) {χ : Vec3 → ℝ} (hχ : Pg 3 χ) (β : Fin 5 → Fin 5 → ℝ) {b' : ℝ} (hb : a + 2 < b') (hbb : b' < b) (n : ℕ) :
    LC univ n (n1 χ β a b' f) := by
  obtain ⟨K, hK⟩ := wv_const hχ
  exact (nx_LC hG hS hγ hK hb hbb n).sub isOpen_univ (qf_LC isOpen_univ (fun k => mm_LC hG hS hγ hb hbb n k) β)

lemma n2_LC (hγ : 0 < γ) (V : FluidPar) (i : Fin 4) {χ : Vec3 → ℝ} (hχ : Pg 3 χ) (β : Fin 5 → Fin 5 → ℝ) {b' : ℝ} (hb : a + 2 < b') (hbb : b' < b) (n : ℕ) :
    LC univ n (n2 V i χ β a b' f) := by
  obtain ⟨K, hK⟩ := cu_wv hχ
  have m := fun k => mm_LC hG hS hγ hb hbb n k
  exact ((nx_LC hG hS hγ hK hb hbb n).sub isOpen_univ (((m _).smul isOpen_univ _).add isOpen_univ ((m _).smul isOpen_univ _))).sub isOpen_univ
    (qf_LC isOpen_univ m β)

end L2

/-! ### The functions of the mass coordinate -/

/-- The functions that are part of `J_*`. -/
noncomputable def JX (V : FluidPar) (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ) (a : ℝ) (f : ℝ → Phase → ℝ) (b t x : ℝ) : ℝ :=
  (∑ k, |dy (mm a b f k) t x|) + ∑ i, (|Phx (mm a b f) i t x| + |n1 (χ i) (β i) a b f t x| + |n2 V i (χ i) (β' i) a b f t x| +
    |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x|)

/-- The same in the mass coordinate, for all late times. -/
noncomputable def Jby (V : FluidPar) (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ) (a : ℝ) (f : ℝ → Phase → ℝ) : ℝ → ℝ → ℝ :=
  cy (massY (a + 1) f) (exb (JX V χ β β' a f))

noncomputable def Ny (χ : Fin 4 → Vec3 → ℝ) (β : Fin 4 → Fin 5 → Fin 5 → ℝ) (a : ℝ) (f : ℝ → Phase → ℝ) (i : Fin 4) : ℝ → ℝ → ℝ :=
  cy (massY (a + 1) f) (exb fun b => n1 (χ i) (β i) a b f)

noncomputable def Ny' (V : FluidPar) (χ : Fin 4 → Vec3 → ℝ) (β' : Fin 4 → Fin 5 → Fin 5 → ℝ) (a : ℝ) (f : ℝ → Phase → ℝ) (i : Fin 4) : ℝ → ℝ → ℝ :=
  cy (massY (a + 1) f) (exb fun b => n2 V i (χ i) (β' i) a b f)

section Mass

variable {V : FluidPar} {χ : Fin 4 → Vec3 → ℝ} {β β' : Fin 4 → Fin 5 → Fin 5 → ℝ} {a : ℝ} {f : ℝ → Phase → ℝ}

lemma ny_eq (b : ℝ) (i : Fin 4) : ∀ t ∈ Ioo (a + 1) b, ∀ y, Ny χ β a f i t y = cy (massY (a + 1) f) (n1 (χ i) (β i) a b f) t y := fun t ht y =>
  n1_b f _ _ (by linarith) ht.2.le _

lemma ny'_eq (b : ℝ) (i : Fin 4) : ∀ t ∈ Ioo (a + 1) b, ∀ y, Ny' V χ β' a f i t y = cy (massY (a + 1) f) (n2 V i (χ i) (β' i) a b f) t y := fun t ht y =>
  n2_b V i f _ _ (by linarith) ht.2.le _

lemma jx_b {b b' t : ℝ} (h : t ≤ b) (h' : t ≤ b') (x : ℝ) : JX V χ β β' a f b t x = JX V χ β β' a f b' t x := by
  have e1 : ∀ k, dy (mm a b f k) t x = dy (mm a b' f k) t x := fun k => by
    unfold dy; rw [show mm a b f k t = mm a b' f k t from funext fun x => mm_b f k h h' x]
  have e2 : ∀ i, dy (n1 (χ i) (β i) a b f) t x = dy (n1 (χ i) (β i) a b' f) t x := fun i => by
    unfold dy; rw [show n1 (χ i) (β i) a b f t = n1 (χ i) (β i) a b' f t from funext fun x => n1_b f _ _ h h' x]
  have e3 : ∀ i, dy (n2 V i (χ i) (β' i) a b f) t x = dy (n2 V i (χ i) (β' i) a b' f) t x := fun i => by
    unfold dy; rw [show n2 V i (χ i) (β' i) a b f t = n2 V i (χ i) (β' i) a b' f t from funext fun x => n2_b V i f _ _ h h' x]
  unfold JX
  simp only [e1, e2, e3, phx_b f _ h h', n1_b f _ _ h h', n2_b V _ f _ _ h h']

lemma jby_eq (b : ℝ) : ∀ t ∈ Ioo (a + 1) b, ∀ y, Jby V χ β β' a f t y = cy (massY (a + 1) f) (JX V χ β β' a f b) t y := fun t ht y =>
  jx_b (by linarith) ht.2.le _

lemma jby_nonneg (t y : ℝ) : 0 ≤ Jby V χ β β' a f t y := by unfold Jby cy exb JX; positivity

/-- What is known for each time interval. -/
structure Rg (V : FluidPar) (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ) (a b : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  fs : FS (Ioo (a + 1) b) (rhx (mm a b f)) (thx (mm a b f)) (ux (mm a b f)) (Phx (mm a b f))
  mc : MC (Ioo (a + 1) b) (rhx (mm a b f)) (ux (mm a b f) 0) (massY (a + 1) f)
  rep : Rep (Ioo (a + 1) b) V (massY (a + 1) f) (rhx (mm a b f)) (thx (mm a b f)) (ux (mm a b f)) (Phx (mm a b f)) (gasFlow V (a + 1) f)
  lm : ∀ n k, LC univ n (mm a b f k)
  l1 : ∀ i n, LC univ n (n1 (χ i) (β i) a b f)
  l2 : ∀ i n, LC univ n (n2 V i (χ i) (β' i) a b f)

lemma rg_mk {p γ C ε b : ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} (hG : Gs p ε a b f f₀) (hS : Split p γ C ε a b f d₁ g s)
    (hε : cq p * ε ≤ 1 / 50) (hγ : 0 < γ) (hχ : ∀ i, Pg 3 (χ i)) {b' : ℝ} (hb : a + 2 < b') (hbb : b' < b) : Rg V χ β β' a b' f := by
  have hG' := Gs.sub hG hS hb hbb.le
  have h2 := fun k => mm_L2 hG hS hγ hbb k
  have hJ : IsOpen (Ioo (a + 1) b') := isOpen_Ioo
  have hJa : Ioo (a + 1) b' ⊆ Ico (a + 1) b' := Ioo_subset_Ico_self
  exact ⟨hG'.fs hε h2 hJ hJa, hG'.mc hε h2 hJ hJa, hG'.rep hε h2 hJ hJa V, fun n k => mm_LC hG hS hγ hb hbb n k,
    fun i n => n1_LC hG hS hγ (hχ i) _ hb hbb n, fun i n => n2_LC hG hS hγ V i (hχ i) _ hb hbb n⟩

variable {b : ℝ} (h : Rg V χ β β' a b f)

include h

lemma Rg.tn (i : Fin 4) : Tame (Ioo (a + 1) b) (Ny χ β a f i) :=
  tame_of_LC fun n => (h.mc.lc_cy ((h.l1 i n).mono (subset_univ _))).congr isOpen_Ioo (ny_eq b i)

lemma Rg.tn' (i : Fin 4) : Tame (Ioo (a + 1) b) (Ny' V χ β' a f i) :=
  tame_of_LC fun n => (h.mc.lc_cy ((h.l2 i n).mono (subset_univ _))).congr isOpen_Ioo (ny'_eq b i)

lemma Rg.sm1 (i : Fin 4) : Sm (Ioo (a + 1) b) (n1 (χ i) (β i) a b f) := (LC.base ((h.l1 i 0).mono (subset_univ _))).1

lemma Rg.sm2 (i : Fin 4) : Sm (Ioo (a + 1) b) (n2 V i (χ i) (β' i) a b f) := (LC.base ((h.l2 i 0).mono (subset_univ _))).1

lemma Rg.smm (k : Fin 9) : Sm (Ioo (a + 1) b) (mm a b f k) := (LC.base ((h.lm 0 k).mono (subset_univ _))).1

lemma Rg.cJ : ContinuousOn (Function.uncurry (Jby V χ β β' a f)) (Ioo (a + 1) b ×ˢ univ) := by
  have hJ : IsOpen (Ioo (a + 1) b) := isOpen_Ioo
  have c : ∀ {K : ℝ → ℝ → ℝ}, Sm (Ioo (a + 1) b) K → ContinuousOn (fun z : ℝ × ℝ => |cy (massY (a + 1) f) K z.1 z.2|) (Ioo (a + 1) b ×ˢ univ) :=
    fun hK => (ContDiffOn.continuousOn (h.mc.sm_cy hK)).abs
  have h1 : ContinuousOn (fun z : ℝ × ℝ => (∑ k, |cy (massY (a + 1) f) (dy (mm a b f k)) z.1 z.2|) +
      ∑ i, (|cy (massY (a + 1) f) (Phx (mm a b f) i) z.1 z.2| + |cy (massY (a + 1) f) (n1 (χ i) (β i) a b f) z.1 z.2| +
        |cy (massY (a + 1) f) (n2 V i (χ i) (β' i) a b f) z.1 z.2| + |cy (massY (a + 1) f) (dy (n1 (χ i) (β i) a b f)) z.1 z.2| +
          |cy (massY (a + 1) f) (dy (n2 V i (χ i) (β' i) a b f)) z.1 z.2|)) (Ioo (a + 1) b ×ˢ univ) := by
    refine (continuousOn_finsetSum _ fun k _ => c ((h.smm k).dy hJ)).add (continuousOn_finsetSum _ fun i _ => ?_)
    exact ((((c (h.fs.lΦ i 0).1).add (c (h.sm1 i))).add (c (h.sm2 i))).add (c ((h.sm1 i).dy hJ))).add (c ((h.sm2 i).dy hJ))
  refine h1.congr fun z hz => ?_
  exact jby_eq b z.1 hz.1 z.2

end Mass

end DiffusionWaves.FB.GL
