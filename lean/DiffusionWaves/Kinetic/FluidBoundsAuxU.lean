-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxQ

public import DiffusionWaves.Kinetic.FluidBoundsAuxR

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes of the mean of a gas

They are the viscous fluxes, up to errors that are bounded by the orthogonal parts of the derivatives.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-- The viscous fluxes as linear functions of the derivatives of the moments. -/
noncomputable def tgm (V : FluidPar) (m : Fin 9 → ℝ → ℝ → ℝ) : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun t x => V.μ₁ * dy (m 1) t x, fun t x => V.μ₂ * dy (m 2) t x, fun t x => V.μ₂ * dy (m 3) t x,
    fun t x => 5 / 2 * V.α * ((dy (m 4) t x - 3 * dy (m 0) t x) / 3)]

/-- The coefficients of the viscous fluxes. -/
noncomputable def vc (V : FluidPar) : Fin 4 → Fin 9 × Fin 9 × ℝ × ℝ :=
  ![(1, 0, V.μ₁, 0), (2, 0, V.μ₂, 0), (3, 0, V.μ₂, 0), (4, 0, 5 / 6 * V.α, -(5 / 2 * V.α))]

lemma tgm_vc (V : FluidPar) (m : Fin 9 → ℝ → ℝ → ℝ) (i : Fin 4) (t x : ℝ) :
    tgm V m i t x = (vc V i).2.2.1 * dy (m (vc V i).1) t x + (vc V i).2.2.2 * dy (m (vc V i).2.1) t x := by
  fin_cases i <;> simp [tgm, vc] <;> ring

lemma tgt_vc (V : FluidPar) (D : Vec3 → ℝ) (i : Fin 4) :
    tgt V D i = (vc V i).2.2.1 * mg D (vc V i).1 + (vc V i).2.2.2 * mg D (vc V i).2.1 := by
  fin_cases i <;> simp [tgt, vc] <;> ring

lemma vc_bd (V : FluidPar) : ∃ K ≥ (0 : ℝ), ∀ i, |(vc V i).2.2.1| ≤ K ∧ |(vc V i).2.2.2| ≤ K :=
  ⟨∑ i, (|(vc V i).2.2.1| + |(vc V i).2.2.2|), Finset.sum_nonneg fun _ _ => by positivity, fun i => by
    have : |(vc V i).2.2.1| + |(vc V i).2.2.2| ≤ ∑ i, (|(vc V i).2.2.1| + |(vc V i).2.2.2|) :=
      Finset.single_le_sum (f := fun i => |(vc V i).2.2.1| + |(vc V i).2.2.2|) (fun _ _ => by positivity) (Finset.mem_univ i)
    constructor <;> linarith [abs_nonneg (vc V i).2.2.1, abs_nonneg (vc V i).2.2.2]⟩

lemma Nq_meas {m : Fin 9 → ℝ → ℝ → ℝ} (hm : ∀ k, Measurable (Function.uncurry (m k))) (i : Fin 4) :
    Measurable (Function.uncurry fun r y => Nq (fun k => m k r y) i) := by
  have h := fun k => (hm k : Measurable fun z : ℝ × ℝ => m k z.1 z.2)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  fin_cases i
  · change Measurable fun z : ℝ × ℝ => (1 + m 0 z.1 z.2)⁻¹ * (m 1 z.1 z.2 * m 1 z.1 z.2) -
      1 / 3 * ((1 + m 0 z.1 z.2)⁻¹ * (m 1 z.1 z.2 * m 1 z.1 z.2 + (m 2 z.1 z.2 * m 2 z.1 z.2 + m 3 z.1 z.2 * m 3 z.1 z.2)))
    fun_prop
  · change Measurable fun z : ℝ × ℝ => (1 + m 0 z.1 z.2)⁻¹ * (m 1 z.1 z.2 * m 2 z.1 z.2)
    fun_prop
  · change Measurable fun z : ℝ × ℝ => (1 + m 0 z.1 z.2)⁻¹ * (m 1 z.1 z.2 * m 3 z.1 z.2)
    fun_prop
  · change Measurable fun z : ℝ × ℝ => (1 + m 0 z.1 z.2)⁻¹ * (m 1 z.1 z.2 * (5 / 6 * m 4 z.1 z.2 - 5 / 2 * m 0 z.1 z.2)) -
      1 / 3 * ((1 + m 0 z.1 z.2)⁻¹ * ((1 + m 0 z.1 z.2)⁻¹ * (m 1 z.1 z.2 * (m 1 z.1 z.2 * m 1 z.1 z.2 + (m 2 z.1 z.2 * m 2 z.1 z.2 +
        m 3 z.1 z.2 * m 3 z.1 z.2)))))
    fun_prop

/-- A function that is cut off outside of the time interval `[t - 1, t]`. -/
noncomputable def ct (t : ℝ) (Q : ℝ → ℝ → ℝ) (r y : ℝ) : ℝ := (Icc (t - 1) t).indicator (fun r => Q r y) r

lemma ct_av {t W : ℝ} {Q : ℝ → ℝ → ℝ} (hW : 0 ≤ W) (hQ : Measurable (Function.uncurry Q)) (hb : ∀ r ∈ Icc (t - 1) t, ∀ y, |Q r y| ≤ W) : Av W (ct t Q) := by
  have h2 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc (t - 1) t} := measurable_fst measurableSet_Icc
  have e : Function.uncurry (ct t Q) = {q : ℝ × ℝ | q.1 ∈ Icc (t - 1) t}.indicator (Function.uncurry Q) := by
    funext q
    by_cases hq : q.1 ∈ Icc (t - 1) t
    · rw [indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.1 ∈ Icc (t - 1) t} from hq)]
      simp only [Function.uncurry, ct]
      rw [indicator_of_mem hq]
    · rw [indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.1 ∈ Icc (t - 1) t} from hq)]
      simp only [Function.uncurry, ct]
      rw [indicator_of_notMem hq]
  refine ⟨by rw [e]; exact hQ.indicator h2, Eventually.of_forall fun q => ?_⟩
  unfold ct
  by_cases hq : q.1 ∈ Icc (t - 1) t
  · rw [indicator_of_mem hq]; exact hb _ hq _
  · rw [indicator_of_notMem hq, abs_zero]; exact hW

lemma ct_mem {t r : ℝ} (hr : r ∈ Icc (t - 1) t) (Q : ℝ → ℝ → ℝ) (y : ℝ) : ct t Q r y = Q r y := by unfold ct; rw [indicator_of_mem hr]

lemma ct_notMem {t r : ℝ} (hr : r ∉ Icc (t - 1) t) (Q : ℝ → ℝ → ℝ) (y : ℝ) : ct t Q r y = 0 := by unfold ct; rw [indicator_of_notMem hr]

lemma mol_ct {t W C : ℝ} {Q : ℝ → ℝ → ℝ} (hQ : Av C Q) (h : Av W (ct t Q)) (x : ℝ) : Mol chi chi Q t x = Mol chi chi (ct t Q) t x :=
  mol_congr ts_chi ts_chi hQ h (fun r hr => Eventually.of_forall fun y => (ct_mem ⟨by linarith [hr.1], by linarith [hr.2]⟩ Q y).symm) x

/-- The square of the distance. -/
lemma d5_sq (c c' : Fin 9 → ℝ) : ENNReal.ofReal (d5 c c' ^ 2) ≤ 5 * (ENNReal.ofReal ((c 0 - c' 0) ^ 2) + ENNReal.ofReal ((c 1 - c' 1) ^ 2) +
    ENNReal.ofReal ((c 2 - c' 2) ^ 2) + ENNReal.ofReal ((c 3 - c' 3) ^ 2) + ENNReal.ofReal ((c 4 - c' 4) ^ 2)) := by
  have := sq5 |c 0 - c' 0| |c 1 - c' 1| |c 2 - c' 2| |c 3 - c' 3| |c 4 - c' 4|
  unfold d5
  simpa only [sq_abs] using this

lemma lint5 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ f₅ : α → ℝ≥0∞} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) : (∫⁻ w, (f₁ w + f₂ w + f₃ w + f₄ w + f₅ w) ∂μ) =
      (∫⁻ w, f₁ w ∂μ) + (∫⁻ w, f₂ w ∂μ) + (∫⁻ w, f₃ w ∂μ) + (∫⁻ w, f₄ w ∂μ) + ∫⁻ w, f₅ w ∂μ := by
  have h12 : Measurable fun w => f₁ w + f₂ w := h₁.add h₂
  have h13 : Measurable fun w => f₁ w + f₂ w + f₃ w := h12.add h₃
  have h14 : Measurable fun w => f₁ w + f₂ w + f₃ w + f₄ w := h13.add h₄
  rw [lintegral_add_left h14, lintegral_add_left h13, lintegral_add_left h12, lintegral_add_left h₁]

/-- **The core of the estimate.** -/
lemma core {p : ℝ} (hp : 6 < p) (V : FluidPar) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ c₀ ≥ (1 : ℝ), ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C →
      ∀ η : ℝ, 0 ≤ η → c₀ * η ≤ 1 / 50 → ∀ t ∈ Icc (a + 1) T, (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x,
        (∀ k, |mm a b f k t x| ≤ η) → ∀ (i : Fin 4) (q : ℝ → ℝ → ℝ≥0∞), (∀ r ∈ Icc (t - 1) t, ∀ y,
          ENNReal.ofReal ((Nq (fun k => mg (Dg a T g 0 r y) k) i - mg (Dg a T g 0 r y) (fl i) - tgt V (Dg a T g 1 r y) i) ^ 2) ≤ q r y) →
          ENNReal.ofReal ((Nq (fun k => mm a b f k t x) i - mm a b f (fl i) t x - tgm V (mm a b f) i t x) ^ 2) ≤
            K * (bx q t x + bx (pR p a T d₁) t x +
              ENNReal.ofReal (η ^ 2) * (bx (fun t x => nn 0 (Dg a T g 1 t x)) t x + bx (pS a T s) t x)) := by
  obtain ⟨A, hA, hk⟩ := ker_box ts_chi ts_chi
  obtain ⟨A₁, hA₁, hms⟩ := mol_sq ts_chi ts_chi
  obtain ⟨A₂, hA₂, hsup⟩ := mol_sup ts_chi ts_chi
  obtain ⟨K₀, hK₀, hd0⟩ := mol_dm_sq hp 0
  obtain ⟨K₁, hK₁, hd1⟩ := mol_dm_sq hp 1
  obtain ⟨Ko, hKo, hosc⟩ := osc_sq
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  obtain ⟨W, hW, hvc⟩ := vc_bd V
  set c₀ : ℝ := Cg + A₂ * Cg with hc₀
  have hc1 : 1 ≤ c₀ := by nlinarith [mul_pos hA₂ (by linarith : 0 < Cg)]
  set K : ℝ≥0∞ := 5 * (ENNReal.ofReal A₁ + ENNReal.ofReal 4 * (5 * (5 * K₀)) + K₀ + 2 * (ENNReal.ofReal (W ^ 2) * K₁) + 2 * (ENNReal.ofReal (W ^ 2) * K₁) +
    ENNReal.ofReal ((100 * c₀) ^ 2) * (5 * (5 * Ko))) with hKd
  have hKt : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by norm_num) ?_
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hK₀))⟩, hK₀⟩,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₁)⟩,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₁)⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hKo))⟩
  refine ⟨K, hKt, c₀, hc1, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη hη1 t ht hDc x hmm i q hq => ?_⟩
  have inI : ∀ r ∈ Icc (t - 3 / 4) (t - 1 / 4), r ∈ Icc (t - 1) t := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set gm : Fin 9 → ℝ → ℝ → ℝ := fun k r y => mg (Dg a T g 0 r y) k with hgm
  set M : Fin 9 → ℝ := fun k => Mol chi chi (gm k) t x with hM
  set δ : Fin 9 → ℝ := fun k => Mol chi chi (dm a T d₁ k) t x with hδ
  have η1 : η ≤ c₀ * η := le_mul_of_one_le_left hη hc1
  have hη0 : 0 ≤ c₀ * η := by positivity
  -- sizes
  have gb : ∀ r ∈ Icc (t - 1) t, ∀ y k, |gm k r y| ≤ c₀ * η := fun r hr y k => (hmg η _ (hDc r hr y) k).trans (by
    have : 0 ≤ A₂ * Cg * η := by positivity
    linarith)
  have av0 := fun k => mgD_av hS hT 0 k
  have av1 := fun k => mgD_av hS hT 1 k
  have Mb : ∀ k, |M k| ≤ c₀ * η := fun k => by
    obtain ⟨C', av⟩ := av0 k
    refine (hsup C' (Cg * η) _ t av (by positivity) (fun r hr => Eventually.of_forall fun y => hmg η _ (hDc r (inI r hr) y) k) x).trans ?_
    have : 0 ≤ Cg * η := by positivity
    linarith
  have split0 : ∀ k, mm a b f k t x = δ k + M k := fun k => mm_dyj hG hS hT ht 0 k x
  have split1 : ∀ k, dy (mm a b f k) t x = Mol chi (deriv chi) (dm a T d₁ k) t x + Mol chi chi (fun t x => mg (Dg a T g 1 t x) k) t x :=
    fun k => mm_dyj hG hS hT ht 1 k x
  have lip := Nq_lip hη0 hη1 i
  -- the three functions in the square
  have mgm : ∀ k, Measurable (Function.uncurry (gm k)) := fun k => mgD_jm hS hT 0 k
  have mN := Nq_meas mgm i
  have mt : Measurable (Function.uncurry fun r y => tgt V (Dg a T g 1 r y) i) := by
    have e : (Function.uncurry fun r y => tgt V (Dg a T g 1 r y) i) = fun z : ℝ × ℝ => (vc V i).2.2.1 * mg (Dg a T g 1 z.1 z.2) (vc V i).1 +
        (vc V i).2.2.2 * mg (Dg a T g 1 z.1 z.2) (vc V i).2.1 := by funext z; exact tgt_vc V _ i
    rw [e]
    exact ((mgD_jm hS hT 1 (vc V i).1).const_mul _).add ((mgD_jm hS hT 1 (vc V i).2.1).const_mul _)
  obtain ⟨B₁, hB₁⟩ := Dg_dc hS hT 1
  have hB10 := (hB₁ 0 0).nonneg
  have tb : ∀ r y, |tgt V (Dg a T g 1 r y) i| ≤ 2 * (W * (Cg * B₁)) := fun r y => by
    rw [tgt_vc]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_mul_le' (hvc i).1 (hmg B₁ _ (hB₁ r y) (vc V i).1)
    have h2 := abs_mul_le' (hvc i).2 (hmg B₁ _ (hB₁ r y) (vc V i).2.1)
    linarith
  set N' := ct t (fun r y => Nq (fun k => gm k r y) i) with hN'
  set t' := ct t (fun r y => tgt V (Dg a T g 1 r y) i) with ht'
  set Q' := ct t (fun r y => Nq (fun k => gm k r y) i - gm (fl i) r y - tgt V (Dg a T g 1 r y) i) with hQ'
  have Nb : ∀ r ∈ Icc (t - 1) t, ∀ y, |Nq (fun k => gm k r y) i| ≤ 100 * (c₀ * η) := fun r hr y =>
    (lip (fun k => gm k r y) (fun k => gm k r y) (fun k _ => gb r hr y k) (fun k _ => gb r hr y k)).1
  have aN : Av _ N' := ct_av (W := 100 * (c₀ * η)) (by positivity) mN Nb
  have at' : Av _ t' := ct_av (W := 2 * (W * (Cg * B₁))) (by positivity) mt fun r _ y => tb r y
  have aQ : Av _ Q' := ct_av (W := 100 * (c₀ * η) + c₀ * η + 2 * (W * (Cg * B₁))) (by positivity) ((mN.sub (mgm (fl i))).sub mt) fun r hr y => by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (Nb r hr y) (gb r hr y (fl i)))) (tb r y))
  obtain ⟨Cf, af⟩ := av0 (fl i)
  have agf : Av (c₀ * η) (ct t (gm (fl i))) := ct_av hη0 (mgm (fl i)) fun r hr y => gb r hr y (fl i)
  have aQt : Av _ (fun r y => Q' r y + t' r y) := ⟨aQ.meas.add at'.meas, by
    filter_upwards [aQ.bd, at'.bd] with z h1 h2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)⟩
  have eM : M (fl i) = Mol chi chi N' t x - (Mol chi chi Q' t x + Mol chi chi t' t x) := by
    have e1 : M (fl i) = Mol chi chi (ct t (gm (fl i))) t x := mol_ct af agf x
    rw [e1, mol_lin ts_chi ts_chi agf aN aQt 1 (-1) (Eventually.of_forall fun z => ?_), mol_lin ts_chi ts_chi aQt aQ at' 1 1
      (Eventually.of_forall fun z => by ring)]
    · ring
    · by_cases hz : z.1 ∈ Icc (t - 1) t
      · simp only [hN', hQ', ht', ct_mem hz]; ring
      · simp only [hN', hQ', ht', ct_notMem hz]; ring
  have et : Mol chi chi t' t x = (vc V i).2.2.1 * Mol chi chi (fun t x => mg (Dg a T g 1 t x) (vc V i).1) t x +
      (vc V i).2.2.2 * Mol chi chi (fun t x => mg (Dg a T g 1 t x) (vc V i).2.1) t x := by
    obtain ⟨C1, a1⟩ := av1 (vc V i).1
    obtain ⟨C2, a2⟩ := av1 (vc V i).2.1
    have a3 : Av (2 * (W * (Cg * B₁))) fun r y => tgt V (Dg a T g 1 r y) i := ⟨mt, Eventually.of_forall fun z => tb z.1 z.2⟩
    rw [← mol_ct a3 at' x]
    exact mol_lin ts_chi ts_chi a3 a1 a2 _ _ (Eventually.of_forall fun z => tgt_vc V _ i) t x
  set X₁ := Nq (fun k => mm a b f k t x) i - Nq M i with hX₁
  set X₂ := Nq M i - Mol chi chi N' t x with hX₂
  have id : Nq (fun k => mm a b f k t x) i - mm a b f (fl i) t x - tgm V (mm a b f) i t x = X₁ + X₂ + Mol chi chi Q' t x + -δ (fl i) +
      -((vc V i).2.2.1 * Mol chi (deriv chi) (dm a T d₁ (vc V i).1) t x + (vc V i).2.2.2 * Mol chi (deriv chi) (dm a T d₁ (vc V i).2.1) t x) := by
    rw [tgm_vc, split1, split1, split0 (fl i), eM, et, hX₁, hX₂]
    ring
  set bR := bx (pR p a T d₁) t x with hbR
  set bD := bx (fun t x => nn 0 (Dg a T g 1 t x)) t x + bx (pS a T s) t x with hbD
  -- the bounds of the five terms
  have b1 : ENNReal.ofReal (X₁ ^ 2) ≤ ENNReal.ofReal 4 * (5 * (5 * K₀)) * bR := by
    have h1 := (lip (fun k => mm a b f k t x) M (fun k _ => (hmm k).trans η1) (fun k _ => Mb k)).2
    have h2 : X₁ ^ 2 ≤ 4 * d5 (fun k => mm a b f k t x) M ^ 2 := by
      have := d5_nonneg (fun k => mm a b f k t x) M
      rw [← sq_abs]
      calc _ ≤ (2 * d5 (fun k => mm a b f k t x) M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans (by gcongr; linarith)) 2
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
    refine mul_le_mul_right ((d5_sq _ _).trans ?_) _
    have h3 : ∀ k, ENNReal.ofReal ((mm a b f k t x - M k) ^ 2) ≤ K₀ * bR := fun k => by
      rw [split0, add_sub_cancel_right]
      exact hd0 hG hS hT k t x
    calc _ ≤ 5 * (K₀ * bR + K₀ * bR + K₀ * bR + K₀ * bR + K₀ * bR) := by gcongr <;> exact h3 _
      _ = _ := by ring
  have b2 : ENNReal.ofReal (X₂ ^ 2) ≤ ENNReal.ofReal ((100 * c₀) ^ 2) * (5 * (5 * Ko)) * (ENNReal.ofReal (η ^ 2) * bD) := by
    set κ : ℝ × ℝ → ℝ := fun w => chi (t - w.1) * chi (x - w.2) with hκ
    have mκ : Measurable κ := ker_meas ts_chi ts_chi t x
    have κ0 : ∀ w, 0 ≤ κ w := fun w => mul_nonneg (chi_nonneg _) (chi_nonneg _)
    have iκ : Integrable κ := (box_int A t x).mono' mκ.aestronglyMeasurable (Eventually.of_forall fun w => hk t x w)
    have oneκ : ∫ w, κ w = 1 := by
      rw [Measure.volume_eq_prod, integral_prod_mul (fun r => chi (t - r)) (fun q => chi (x - q)), e1chi, e1chi, one_mul]
    have lκ : (∫⁻ w, ENNReal.ofReal (κ w)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal iκ (Eventually.of_forall κ0), oneκ, ENNReal.ofReal_one]
    have iN := molI_int ts_chi ts_chi aN t x
    have e : X₂ = ∫ w : ℝ × ℝ, κ w * (Nq M i - N' w.1 w.2) := by
      rw [hX₂, mol_prod ts_chi ts_chi aN]
      have : (fun w : ℝ × ℝ => κ w * (Nq M i - N' w.1 w.2)) = fun w => κ w * Nq M i - κ w * N' w.1 w.2 := by funext w; ring
      rw [this, integral_sub (iκ.mul_const _) iN, integral_mul_const, oneκ, one_mul]
    have mu : Measurable fun w : ℝ × ℝ => Nq M i - N' w.1 w.2 := measurable_const.sub aN.meas
    have h1 := cs_weight (μ := (volume : Measure (ℝ × ℝ))) mκ mu κ0
    rw [lκ, one_mul] at h1
    rw [ofReal_sq_abs, e]
    refine (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans (h1.trans ?_)
    have h2 : ∀ w : ℝ × ℝ, ENNReal.ofReal (κ w * (Nq M i - N' w.1 w.2) ^ 2) ≤ ENNReal.ofReal ((100 * (c₀ * η)) ^ 2) *
        (5 * (ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm 0 w.1 w.2 - M 0) ^ 2) + ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm 1 w.1 w.2 - M 1) ^ 2) +
          ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm 2 w.1 w.2 - M 2) ^ 2) + ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm 3 w.1 w.2 - M 3) ^ 2) +
          ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm 4 w.1 w.2 - M 4) ^ 2))) := by
      intro w
      by_cases hw : w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
      · have h3 := (lip (fun k => gm k w.1 w.2) M (fun k _ => gb w.1 hw.1 w.2 k) (fun k _ => Mb k)).2
        have h4 : (Nq M i - N' w.1 w.2) ^ 2 ≤ (100 * (c₀ * η)) ^ 2 * d5 (fun k => gm k w.1 w.2) M ^ 2 := by
          simp only [hN', ct_mem hw.1]
          rw [← mul_pow, ← sq_abs, abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [ENNReal.ofReal_mul (κ0 w)]
        calc _ ≤ ENNReal.ofReal (κ w) * (ENNReal.ofReal ((100 * (c₀ * η)) ^ 2) * ENNReal.ofReal (d5 (fun k => gm k w.1 w.2) M ^ 2)) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]; gcongr
          _ ≤ ENNReal.ofReal (κ w) * (ENNReal.ofReal ((100 * (c₀ * η)) ^ 2) * _) := mul_le_mul_right (mul_le_mul_right (d5_sq _ _) _) _
          _ = _ := by ring
      · have h3 := hk t x w
        rw [indicator_of_notMem hw] at h3
        have z : κ w = 0 := abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))
        rw [z]; simp
    have h5 : ∀ j : Fin 9, j ≤ 4 → (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm j w.1 w.2 - M j) ^ 2)) ≤ Ko * bD :=
      fun j hj => hosc hS hT hγ hC t ht x j hj
    have mj : ∀ j, Measurable fun w : ℝ × ℝ => ENNReal.ofReal (κ w) * ENNReal.ofReal ((gm j w.1 w.2 - M j) ^ 2) := fun j =>
      mκ.ennreal_ofReal.mul (((show Measurable fun w : ℝ × ℝ => gm j w.1 w.2 from mgm j).sub_const _).pow_const 2).ennreal_ofReal
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num), lint5 (mj 0) (mj 1) (mj 2) (mj 3)]
    calc _ ≤ ENNReal.ofReal ((100 * (c₀ * η)) ^ 2) * (5 * (Ko * bD + Ko * bD + Ko * bD + Ko * bD + Ko * bD)) := by
          gcongr <;> exact h5 _ (by decide)
      _ = _ := by
          rw [show (100 * (c₀ * η)) ^ 2 = (100 * c₀) ^ 2 * η ^ 2 by ring, ENNReal.ofReal_mul (by positivity)]; ring
  have b3 : ENNReal.ofReal (Mol chi chi Q' t x ^ 2) ≤ ENNReal.ofReal A₁ * bx q t x := by
    refine (hms _ _ aQ t x).trans (mul_le_mul_right (bx_mono fun r hr y => ?_) _)
    simp only [hQ', ct_mem hr]
    exact hq r hr y
  have b4 : ENNReal.ofReal ((-δ (fl i)) ^ 2) ≤ K₀ * bR := by rw [neg_sq]; exact hd0 hG hS hT (fl i) t x
  have b5 : ENNReal.ofReal ((-((vc V i).2.2.1 * Mol chi (deriv chi) (dm a T d₁ (vc V i).1) t x +
      (vc V i).2.2.2 * Mol chi (deriv chi) (dm a T d₁ (vc V i).2.1) t x)) ^ 2) ≤ (2 * (ENNReal.ofReal (W ^ 2) * K₁) + 2 * (ENNReal.ofReal (W ^ 2) * K₁)) * bR := by
    rw [neg_sq]
    refine (ofReal_add_sq _ _).trans ?_
    have h1 : ∀ (c : ℝ) (k : Fin 9), |c| ≤ W → ENNReal.ofReal ((c * Mol chi (deriv chi) (dm a T d₁ k) t x) ^ 2) ≤ ENNReal.ofReal (W ^ 2) * (K₁ * bR) := by
      intro c k hc
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hd1 hG hS hT k t x)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    calc _ ≤ 2 * (ENNReal.ofReal (W ^ 2) * (K₁ * bR)) + 2 * (ENNReal.ofReal (W ^ 2) * (K₁ * bR)) := by
          gcongr
          · exact h1 _ _ (hvc i).1
          · exact h1 _ _ (hvc i).2
      _ = _ := by ring
  rw [id]
  refine (sq5 _ _ _ _ _).trans ?_
  set α₁ := ENNReal.ofReal 4 * (5 * (5 * K₀))
  set α₂ := ENNReal.ofReal ((100 * c₀) ^ 2) * (5 * (5 * Ko))
  set α₅ := 2 * (ENNReal.ofReal (W ^ 2) * K₁)
  set H := ENNReal.ofReal (η ^ 2) * bD
  set S := ENNReal.ofReal A₁ + α₁ + K₀ + α₅ + α₅ + α₂ with hSd
  calc _ ≤ 5 * (α₁ * bR + α₂ * H + ENNReal.ofReal A₁ * bx q t x + K₀ * bR + (α₅ + α₅) * bR) := by gcongr
    _ = 5 * (ENNReal.ofReal A₁ * bx q t x + (α₁ + K₀ + α₅ + α₅) * bR + α₂ * H) := by ring
    _ ≤ 5 * (S * bx q t x + S * bR + S * H) := by
        gcongr
        · rw [hSd]; simp only [add_assoc]; exact le_self_add
        · rw [hSd]
          calc α₁ + K₀ + α₅ + α₅ ≤ ENNReal.ofReal A₁ + (α₁ + K₀ + α₅ + α₅) + α₂ := le_add_self.trans le_self_add
            _ = _ := by ring
        · rw [hSd]; exact le_add_self
    _ = _ := by rw [hKd]; ring

end DiffusionWaves.FB
