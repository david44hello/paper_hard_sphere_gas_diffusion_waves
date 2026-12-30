-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxN

public import DiffusionWaves.Kinetic.FluidBoundsAuxH

import Mathlib.Tactic

@[expose] public section

/-!
# The derivatives of the averaged moments

They are means of the moments of the derivatives of the smooth part, up to the rough part.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

lemma ts_iter {β : ℝ → ℝ} (h : Ts β) (j : ℕ) : Ts (deriv^[j] β) := by
  induction j generalizing β with
  | zero => exact h
  | succ j ih => exact ih h.deriv

lemma mol_dyj {α : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {C : ℝ} (hα : Ts α) (h : Av C Q) (j : ℕ) :
    ∀ {β : ℝ → ℝ}, Ts β → dy^[j] (Mol α β Q) = Mol α (deriv^[j] β) Q := by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro β hβ
    rw [Function.iterate_succ_apply, mol_dy hα hβ h, ih hβ.deriv]
    rfl

/-- The size of a mean. -/
lemma mol_sup {α β : ℝ → ℝ} (hα : Ts α) (hβ : Ts β) : ∃ A > (0 : ℝ), ∀ (C η : ℝ) (Q : ℝ → ℝ → ℝ) (t : ℝ), Av C Q → 0 ≤ η →
    (∀ r ∈ Icc (t - 3 / 4) (t - 1 / 4), ∀ᵐ x, |Q r x| ≤ η) → ∀ x, |Mol α β Q t x| ≤ A * η := by
  obtain ⟨A, hA, hk⟩ := ker_box hα hβ
  refine ⟨A, hA, fun C η Q t h hη hb x => ?_⟩
  have hae : ∀ᵐ p : ℝ × ℝ, p.1 ∈ Icc (t - 3 / 4) (t - 1 / 4) → |Q p.1 p.2| ≤ η := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun r => ?_)
    · have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (t - 3 / 4) (t - 1 / 4)} := measurable_fst measurableSet_Icc
      have h2 : MeasurableSet {p : ℝ × ℝ | |Q p.1 p.2| ≤ η} := measurableSet_le (continuous_abs.measurable.comp h.meas) measurable_const
      have e : {p : ℝ × ℝ | p.1 ∈ Icc (t - 3 / 4) (t - 1 / 4) → |Q p.1 p.2| ≤ η} =
          {p : ℝ × ℝ | p.1 ∈ Icc (t - 3 / 4) (t - 1 / 4)}ᶜ ∪ {p : ℝ × ℝ | |Q p.1 p.2| ≤ η} := by
        ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact h1.compl.union h2
    · by_cases hr : r ∈ Icc (t - 3 / 4) (t - 1 / 4)
      · filter_upwards [hb r hr] with x hx _ using hx
      · exact Eventually.of_forall fun x h1 => absurd h1 hr
  rw [mol_prod hα hβ h, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (box_int (A * η) t x) ?_).trans (le_of_eq ?_)
  · filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hk t x p
    by_cases hb : p ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
    · rw [indicator_of_mem hb] at h1 ⊢
      by_cases hr : p.1 ∈ Icc (t - 3 / 4) (t - 1 / 4)
      · exact mul_le_mul h1 (hp hr) (abs_nonneg _) hA.le
      · have : α (t - p.1) = 0 := hα.supp _ fun h1 => hr ⟨by linarith [h1.2], by linarith [h1.1]⟩
        rw [this]
        simp only [zero_mul, abs_zero]
        positivity
    · rw [indicator_of_notMem hb] at h1 ⊢
      rw [le_antisymm h1 (abs_nonneg _), zero_mul]
  · rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const]
    have : (volume : Measure (ℝ × ℝ)).real (Icc (t - 1) t ×ˢ Icc (x - 1) x) = 1 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      norm_num
    rw [this, one_smul]

/-- The index of a flux. -/
def fl : Fin 4 → Fin 9 := ![5, 6, 7, 8]

lemma phi_fl (i : Fin 4) : phi (fl i) = zz i := by fin_cases i <;> rfl

/-- The moments of the fluxes see only the part that is orthogonal to the null space. -/
lemma mg_orth (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) (i : Fin 4) {k : ℕ} {h : Vec3 → ℝ} (hh : Pg k h) :
    mg h (fl i) = mg (fun v => h v - Proj h v) (fl i) := by
  have gz : LinInv.Gr 3 3 (zz i) := ⟨zz_meas i, fun v => by rw [rp3]; exact zz_bd i v⟩
  have o := LinInv.orth_inv (by norm_num) gz (orth_zz H hV i) (mg h 0 - 3 * pd h) ![mg h 1, mg h 2, mg h 3] (pd h)
  have e : ∫ v, sM v * (zz i v * Proj h v) = 0 := by
    rw [← o]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Proj_eq hh, ← sM_sq]
    ring
  have p1 : Pg (3 + max k 2) fun v => zz i v * h v := (pg_zz i).mul (hh.up (le_max_left _ _))
  have p2 : Pg (3 + max k 2) fun v => zz i v * Proj h v := (pg_zz i).mul ((pg_Proj hh).up (le_max_right _ _))
  have := pg_sub_int p1 p2
  rw [e, sub_zero] at this
  unfold mg
  rw [phi_fl, ← this]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hG : Gs p ε a b f f₀) (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hG hS hT

/-- The moments of the deviation are the sums of the moments of the two parts. -/
lemma qm_split {t : ℝ} (ht : t ∈ Icc a T) : ∀ᵐ x : ℝ, ∀ k, qm a b f k t x = dm a T d₁ k t x + mg (Dg a T g 0 t x) k := by
  have htb : t ∈ Ico a b := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have h1 := hS.decomp t htb
  rw [Measure.volume_eq_prod] at h1
  obtain ⟨B, hB⟩ := Dg_dc hS hT 0
  filter_upwards [Measure.ae_ae_of_ae_prod h1, DD_pbd hG.sol.meas (hG.DD_bd t)] with x hx hD k
  have i1 := mF_int hD hG.hp k
  have i2 := ((pg_phi k).mul (hB t x).pg).int
  have e : (fun v => dc a T d₁ t (x, v) * phi k v) =ᵐ[volume] fun v => DD a b f t (x, v) * phi k v - sM v * (phi k v * Dg a T g 0 t x v) := by
    filter_upwards [hx] with v hv
    have e1 : DD a b f t (x, v) = f t (x, v) - eqGas 1 0 1 (x, v) := by unfold DD; rw [indicator_of_mem htb]; rfl
    have e2 : dc a T d₁ t (x, v) = d₁ t (x, v) := by unfold dc; rw [indicator_of_mem ht]
    rw [e1, e2, hv, Dg_mem ht]
    simp only [Function.iterate_zero, id]
    ring
  unfold dm qm mF mg
  rw [integral_congr_ae e, integral_sub i1 i2]
  ring

lemma dm_av (k : Fin 9) : ∃ C', Av C' (dm a T d₁ k) := by
  obtain ⟨Cg, hCg⟩ := mgD_av hS hT 0 k
  refine ⟨cq p * ε + Cg, dm_jm hS.meas_d₁ a T k, ?_⟩
  have hC0 : 0 ≤ Cg := by
    obtain ⟨q, hq⟩ := hCg.bd.exists
    exact (abs_nonneg _).trans hq
  have hc := mul_nonneg (cq_nonneg p) hG.hε
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp (dm_jm hS.meas_d₁ a T k)) measurable_const)).mpr ?_
  have h1 := hCg.bd
  rw [Measure.volume_eq_prod] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with t ht'
  by_cases ht : t ∈ Icc a T
  · filter_upwards [qm_split hG hS hT ht, qm_le hG.hp hG.sol.meas (hG.DD_bd t) k, ht'] with x h2 h3 h4
    have e : dm a T d₁ k t x = qm a b f k t x - mg (Dg a T g 0 t x) k := by rw [h2 k]; ring
    change |dm a T d₁ k t x| ≤ _
    rw [e]
    exact (abs_sub _ _).trans (add_le_add h3 h4)
  · refine Eventually.of_forall fun x => ?_
    have e : dm a T d₁ k t x = 0 := by
      unfold dm dc
      simp only [indicator_of_notMem ht, zero_mul, integral_zero]
    change |dm a T d₁ k t x| ≤ _
    rw [e, abs_zero]
    positivity

/-- The derivatives of the averaged moments. -/
lemma mm_dyj {t : ℝ} (ht : t ∈ Icc (a + 1) T) (j : ℕ) (k : Fin 9) (x : ℝ) : (dy^[j] (mm a b f k)) t x =
    Mol chi (deriv^[j] chi) (dm a T d₁ k) t x + Mol chi chi (fun t x => mg (Dg a T g j t x) k) t x := by
  have tc := ts_chi
  have tj := ts_iter tc j
  obtain ⟨Cd, avd⟩ := dm_av hG hS hT k
  obtain ⟨Cg, avg⟩ := mgD_av hS hT 0 k
  have hsum : Av (Cd + Cg) fun t x => dm a T d₁ k t x + mg (Dg a T g 0 t x) k := by
    refine ⟨avd.meas.add avg.meas, ?_⟩
    filter_upwards [avd.bd, avg.bd] with q h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have parts : ∀ (j i : ℕ) {β : ℝ → ℝ}, Ts β → Mol chi (deriv^[j] β) (fun t x => mg (Dg a T g i t x) k) t x =
      Mol chi β (fun t x => mg (Dg a T g (i + j) t x) k) t x := by
    intro j
    induction j with
    | zero => intro i β _; rfl
    | succ j ih =>
      intro i β hβ
      obtain ⟨C1, a1⟩ := mgD_av hS hT (i + j) k
      obtain ⟨C2, a2⟩ := mgD_av hS hT (i + j + 1) k
      rw [Function.iterate_succ_apply, ih i hβ.deriv]
      exact mol_parts tc hβ a1 a2 (fun t x => mgD_deriv hS hT (i + j) k t x)
        (fun t => continuous_iff_continuousAt.mpr fun x => (mgD_deriv hS hT (i + j + 1) k t x).continuousAt) t x
  have e1 : (dy^[j] (mm a b f k)) t x = Mol chi (deriv^[j] chi) (qm a b f k) t x := by
    unfold mm; rw [mol_dyj tc (hG.qm_av k) j tc]
  rw [e1, mol_congr tc tj (hG.qm_av k) hsum (fun r hr => (qm_split hG hS hT ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩).mono
    fun x hx => hx k) x, mol_lin tc tj hsum avd avg 1 1 (Eventually.of_forall fun r => by ring), one_mul, one_mul, parts j 0 tc, zero_add]

end Kin

/-- The rough part of the averaged moments. -/
lemma mol_dm_sq {p : ℝ} (hp : 6 < p) (j : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ k t x,
      ENNReal.ofReal (Mol chi (deriv^[j] chi) (dm a T d₁ k) t x ^ 2) ≤ K * bx (pR p a T d₁) t x := by
  obtain ⟨A, hA, h1⟩ := mol_sq ts_chi (ts_iter ts_chi j)
  obtain ⟨K, hK, h2⟩ := dm_sq hp
  refine ⟨ENNReal.ofReal A * K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT k t x => ?_⟩
  obtain ⟨C', av⟩ := dm_av hG hS hT k
  refine (h1 C' _ av t x).trans ?_
  rw [mul_assoc, ← bx_const_mul hK]
  exact mul_le_mul_right (bx_mono fun r _ q => h2 a T d₁ hS.meas_d₁ k r q) _

/-- The derivatives of the averaged moments, in terms of the smooth part and the rough part. -/
lemma mm_sq {p : ℝ} (hp : 6 < p) (j : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ t ∈ Icc (a + 1) T, ∀ k x,
      ENNReal.ofReal ((dy^[j] (mm a b f k)) t x ^ 2) ≤ K * (bx (pR p a T d₁) t x + bx (fun t x => nn 0 (Dg a T g j t x)) t x) := by
  obtain ⟨A, hA, h1⟩ := mol_sq ts_chi ts_chi
  obtain ⟨K, hK, h2⟩ := mol_dm_sq hp j
  obtain ⟨M, hM, h3⟩ := mg_sq
  refine ⟨2 * K + 2 * (ENNReal.ofReal A * M), ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hK,
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)⟩, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT t ht k x => ?_⟩
  obtain ⟨C', av⟩ := mgD_av hS hT j k
  rw [mm_dyj hG hS hT ht]
  have e2 : ENNReal.ofReal (Mol chi chi (fun t x => mg (Dg a T g j t x) k) t x ^ 2) ≤ ENNReal.ofReal A * M * bx (fun t x => nn 0 (Dg a T g j t x)) t x := by
    refine (h1 C' _ av t x).trans ?_
    rw [mul_assoc, ← bx_const_mul hM]
    exact mul_le_mul_right (bx_mono fun r _ q => h3 _ (Dg_meas hS hT j r q) k) _
  calc _ ≤ _ := ofReal_add_sq _ _
    _ ≤ 2 * (K * bx (pR p a T d₁) t x) + 2 * (ENNReal.ofReal A * M * bx (fun t x => nn 0 (Dg a T g j t x)) t x) := by
        gcongr; exact h2 hG hS hT k t x
    _ = 2 * K * bx (pR p a T d₁) t x + 2 * (ENNReal.ofReal A * M) * bx (fun t x => nn 0 (Dg a T g j t x)) t x := by ring
    _ ≤ (2 * K + 2 * (ENNReal.ofReal A * M)) * bx (pR p a T d₁) t x + (2 * K + 2 * (ENNReal.ofReal A * M)) *
        bx (fun t x => nn 0 (Dg a T g j t x)) t x := add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
    _ = _ := by ring

/-- The same for the moments of the fluxes: only the orthogonal part occurs. -/
lemma mf_sq (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) (j : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → ∀ t ∈ Icc (a + 1) T, ∀ i x,
      ENNReal.ofReal ((dy^[j] (mm a b f (fl i))) t x ^ 2) ≤ K * (bx (pR p a T d₁) t x + bx (pW a T g j) t x) := by
  obtain ⟨A, hA, h1⟩ := mol_sq ts_chi ts_chi
  obtain ⟨K, hK, h2⟩ := mol_dm_sq hp j
  obtain ⟨M, hM, h3⟩ := mg_sq
  refine ⟨2 * K + 2 * (ENNReal.ofReal A * M), ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hK,
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)⟩, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT t ht i x => ?_⟩
  obtain ⟨C', av⟩ := mgD_av hS hT j (fl i)
  obtain ⟨B, hB⟩ := Dg_dc hS hT j
  rw [mm_dyj hG hS hT ht]
  have e2 : ENNReal.ofReal (Mol chi chi (fun t x => mg (Dg a T g j t x) (fl i)) t x ^ 2) ≤ ENNReal.ofReal A * M * bx (pW a T g j) t x := by
    refine (h1 C' _ av t x).trans ?_
    rw [mul_assoc, ← bx_const_mul hM]
    refine mul_le_mul_right (bx_mono fun r _ q => ?_) _
    rw [mg_orth H hV i (hB r q).pg]
    exact h3 _ ((Dg_meas hS hT j r q).sub (pg_Proj (hB r q).pg).1) (fl i)
  calc _ ≤ _ := ofReal_add_sq _ _
    _ ≤ 2 * (K * bx (pR p a T d₁) t x) + 2 * (ENNReal.ofReal A * M * bx (pW a T g j) t x) := by
        gcongr; exact h2 hG hS hT (fl i) t x
    _ = 2 * K * bx (pR p a T d₁) t x + 2 * (ENNReal.ofReal A * M) * bx (pW a T g j) t x := by ring
    _ ≤ (2 * K + 2 * (ENNReal.ofReal A * M)) * bx (pR p a T d₁) t x + (2 * K + 2 * (ENNReal.ofReal A * M)) *
        bx (pW a T g j) t x := add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
    _ = _ := by ring

end DiffusionWaves.FB
