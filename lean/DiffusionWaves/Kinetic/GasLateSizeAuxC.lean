-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxR

public import DiffusionWaves.Kinetic.GasLateSizeAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# The estimates at one point

All derivatives and errors at a point are bounded by the energy near that point.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

/-- The sum of the first five moments. -/
noncomputable def m5 (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  |mm a b f 0 t x| + |mm a b f 1 t x| + |mm a b f 2 t x| + |mm a b f 3 t x| + |mm a b f 4 t x|

set_option maxHeartbeats 2000000 in
/-- **The estimates at one point.** -/
theorem flow_at (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) :
    ∃ (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ), (∀ i, Pg 3 (χ i)) ∧ ∃ K ≥ (1 : ℝ), ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 50 ∧
      ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
        Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → Rg V χ β β' a b f → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η ω : ℝ, 0 ≤ η → η ≤ η₀ →
        ∀ t ∈ Ioc (a + 1) T, 1 ≤ t → (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → η ^ 4 ≤ ω → t⁻¹ ^ 4 ≤ ω → (∀ k x, |mm a b f k t x| ≤ η) →
        ∀ y, GG p a T d₁ g s ω t (Xi (massY (a + 1) f) t y) ≤ 1 →
          (gasFlow V (a + 1) f).absU t y ≤ K * m5 a b f t (Xi (massY (a + 1) f) t y) ∧
          J0 (gasFlow V (a + 1) f) (Jby V χ β β' a f) t y + (gasFlow V (a + 1) f).absDR 1 t y ≤
            K * Real.sqrt (GG p a T d₁ g s ω t (Xi (massY (a + 1) f) t y)).toReal ∧
          ∀ i, |Rr (gasFlow V (a + 1) f) i t y - dt (Ny χ β a f i) t y - dy (Ny' V χ β' a f i) t y| ≤
            K * ((gasFlow V (a + 1) f).absU t y * J0 (gasFlow V (a + 1) f) (Jby V χ β β' a f) t y) +
            K * ((gasFlow V (a + 1) f).absU t y * Real.sqrt (GG p a T d₁ g s ω t (Xi (massY (a + 1) f) t y)).toReal +
              Real.sqrt (GG p a T d₁ g s ω t (Xi (massY (a + 1) f) t y)).toReal ^ 2 +
              Real.sqrt (GG p a T d₁ g s ω t (Xi (massY (a + 1) f) t y)).toReal / t) := by
  obtain ⟨χ, β, β', hχ, Kp, hKp, η₀, hη₀, hη₀1, pt⟩ := point_all H hV hp
  obtain ⟨A, hA, fc⟩ := flow_conv V
  set k := Kp.toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set k' := 29 * k + A * (22 * k + 81 * k ^ 2) with hk'
  have hk'0 : 0 ≤ k' := by positivity
  have hkA : 0 ≤ k * A := by positivity
  refine ⟨χ, β, β', hχ, A + k' + k * A, by linarith, η₀, hη₀, hη₀1, fun {γ C ε a b T f f₀ d₁ g s} hG hS hrg hTa hγ hC η ω b1 hηt t ht ht1 b5 b3 b4 hm y hG1 => ?_⟩
  set F := gasFlow V (a + 1) f with hF
  set Y := massY (a + 1) f with hY
  set GT : ℝ → ℝ → ℝ≥0∞ := fun t x => GG p a T d₁ g s ω t x with hGT
  have ht0 : 0 < t := by linarith
  have htJ : t ∈ Ioo (a + 1) b := ⟨ht.1, ht.2.trans_lt hTa.2⟩
  have hη50 : η ≤ 1 / 50 := hηt.trans hη₀1
  have main : F.absU t y ≤ A * m5 a b f t (Xi Y t y) ∧
      J0 F (Jby V χ β β' a f) t y + F.absDR 1 t y ≤ k' * Real.sqrt (GT t (Xi Y t y)).toReal ∧
      ∀ i, |Rr F i t y - dt (Ny χ β a f i) t y - dy (Ny' V χ β' a f i) t y| ≤ A * (F.absU t y * J0 F (Jby V χ β β' a f) t y) +
        k * A * (F.absU t y * Real.sqrt (GT t (Xi Y t y)).toReal + Real.sqrt (GT t (Xi Y t y)).toReal ^ 2 + Real.sqrt (GT t (Xi Y t y)).toReal / t) := by
    set o := mo hrg t η b1 hη50 hm with ho
    have fd := mo_fd hrg htJ η b1 hη50 hm
    set x := Xi Y t y with hx
    obtain ⟨P1, P2⟩ := pt hG hS hTa hγ hC η hηt ω t ⟨ht.1.le, ht.2⟩ ht1 b5 b3 b4 x (fun k => hm k x) hG1
    obtain ⟨c1, c2, c3, c4⟩ := fc fd y
    have hGf : GT t x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG1
    set e := Real.sqrt (GT t x).toReal with he
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    have he1 : e ≤ 1 := by
      rw [he]
      exact Real.sqrt_le_one.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hG1))
    have r1 : ∀ k', |dy (mm a b f k') t x| ≤ k * e := fun k' => toR hKp hGf (P1 k').1
    have r2 : ∀ k', |(dy^[2] (mm a b f k')) t x| ≤ k * e := fun k' => toR hKp hGf (P1 k').2
    have r3 : ∀ i, |Phx (mm a b f) i t x| ≤ k * e := fun i => toR hKp hGf (P2 i).1
    have r4 : ∀ i, |n1 (χ i) (β i) a b f t x| ≤ k * e := fun i => toR hKp hGf (P2 i).2.1
    have r5 : ∀ i, |n2 V i (χ i) (β' i) a b f t x| ≤ k * e := fun i => toR hKp hGf (P2 i).2.2.1
    have r6 : ∀ i, |dy (n1 (χ i) (β i) a b f) t x| ≤ k * e := fun i => toR hKp hGf (P2 i).2.2.2.1
    have r7 : ∀ i, |dy (n2 V i (χ i) (β' i) a b f) t x| ≤ k * e := fun i => toR hKp hGf (P2 i).2.2.2.2.1
    have es1 : o.s 1 x = ∑ k, |dy (mm a b f k) t x| := rfl
    have es2 : o.s 2 x = ∑ k, |(dy^[2] (mm a b f k)) t x| := rfl
    have s1 : o.s 1 x ≤ 9 * (k * e) := by
      rw [es1]; refine (Finset.sum_le_sum fun k' _ => r1 k').trans (le_of_eq ?_); simp
    have s2 : o.s 2 x ≤ 9 * (k * e) := by
      rw [es2]; refine (Finset.sum_le_sum fun k' _ => r2 k').trans (le_of_eq ?_); simp
    have s10 := s1_nonneg o x
    have sΦ : ∑ i, |Phx (mm a b f) i t x| ≤ 4 * (k * e) := by
      refine (Finset.sum_le_sum fun i _ => r3 i).trans (le_of_eq ?_); simp
    have eJ : Jby V χ β β' a f t y = JX V χ β β' a f b t x := jby_eq b t htJ y
    have hJX : JX V χ β β' a f b t x ≤ 29 * (k * e) := by
      unfold JX
      have h1 : ∑ i, (|Phx (mm a b f) i t x| + |n1 (χ i) (β i) a b f t x| + |n2 V i (χ i) (β' i) a b f t x| +
          |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x|) ≤ ∑ _i : Fin 4, 5 * (k * e) :=
        Finset.sum_le_sum fun i _ => by linarith [r3 i, r4 i, r5 i, r6 i, r7 i]
      have h2 : ∑ _i : Fin 4, 5 * (k * e) = 20 * (k * e) := by simp; ring
      linarith
    have hke : 0 ≤ k * e := by positivity
    have hsq : o.s 1 x ^ 2 ≤ 81 * k ^ 2 * e := by
      calc o.s 1 x ^ 2 ≤ (9 * (k * e)) ^ 2 := pow_le_pow_left₀ s10 s1 2
        _ = 81 * k ^ 2 * (e * e) := by ring
        _ ≤ 81 * k ^ 2 * (1 * e) := by gcongr
        _ = _ := by ring
    refine ⟨?_, ?_, fun i => ?_⟩
    · exact c2
    · unfold J0
      rw [eJ]
      have h1 : A * (o.s 1 x + o.s 2 x + o.s 1 x ^ 2 + ∑ i, |Phx (mm a b f) i t x|) ≤ A * (22 * (k * e) + 81 * k ^ 2 * e) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : k' * e = 29 * (k * e) + A * (22 * (k * e) + 81 * k ^ 2 * e) := by rw [hk']; ring
      rw [h2]
      linarith
    · have hO : IsOpen (Ioo (a + 1) b) := isOpen_Ioo
      rw [dt_congr hO (ny_eq b i) t htJ, dy_congr (ny'_eq b i) t htJ]
      refine (c4 i _ _ (hrg.sm1 i) (hrg.sm2 i)).trans ?_
      have hU0 := absU_nonneg F t y
      have h1 : o.s 1 x + |Phx (mm a b f) i t x| + |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x| ≤
          J0 F (Jby V χ β β' a f) t y := by
        unfold J0
        rw [eJ, es1]
        have h3 : 0 ≤ F.absDU 1 t y + F.absDU 2 t y + F.absDR 0 t y :=
          add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _)
        have h4 := Finset.single_le_sum (f := fun i => |Phx (mm a b f) i t x| + |n1 (χ i) (β i) a b f t x| + |n2 V i (χ i) (β' i) a b f t x| +
          |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x|) (fun i _ => by positivity) (Finset.mem_univ i)
        unfold JX
        beta_reduce at h4
        linarith [abs_nonneg (n1 (χ i) (β i) a b f t x), abs_nonneg (n2 V i (χ i) (β' i) a b f t x)]
      have h2 : |Phx (mm a b f) i t x - tgm V (mm a b f) i t x - dt (n1 (χ i) (β i) a b f) t x - dy (n2 V i (χ i) (β' i) a b f) t x| ≤
          k * A * (F.absU t y * e + e ^ 2 + e / t) := by
        have h3 := (P2 i).2.2.2.2.2
        obtain ⟨mt, mr⟩ := mu_toReal a b f t x
        have hfin : Kp * (mu a b f t x * rt (GT t x) + GT t x + ENNReal.ofReal t⁻¹ * rt (GT t x)) ≠ ⊤ :=
          ENNReal.mul_ne_top hKp (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top mt (rt_top hGf), hGf⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rt_top hGf)⟩)
        have h4 := ENNReal.toReal_mono hfin h3
        rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top mt (rt_top hGf), hGf⟩)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rt_top hGf)), ENNReal.toReal_add (ENNReal.mul_ne_top mt (rt_top hGf)) hGf, ENNReal.toReal_mul,
          ENNReal.toReal_mul, rt_toReal, mr, ENNReal.toReal_ofReal (by positivity)] at h4
        have h5 : |mm a b f 0 t x| + |mm a b f 1 t x| + |mm a b f 2 t x| + |mm a b f 3 t x| + |mm a b f 4 t x| ≤ A * F.absU t y := c1
        have h6 : (GT t x).toReal = e ^ 2 := by rw [he, Real.sq_sqrt ENNReal.toReal_nonneg]
        have h7 : |Phx (mm a b f) i t x - tgm V (mm a b f) i t x - dt (n1 (χ i) (β i) a b f) t x - dy (n2 V i (χ i) (β' i) a b f) t x| ≤
            k * ((|mm a b f 0 t x| + |mm a b f 1 t x| + |mm a b f 2 t x| + |mm a b f 3 t x| + |mm a b f 4 t x|) * e + (GT t x).toReal + t⁻¹ * e) := by
          simpa using h4
        refine h7.trans ?_
        rw [h6, mul_assoc k A]
        refine mul_le_mul_of_nonneg_left ?_ hk0
        have h8 : 0 ≤ e ^ 2 := sq_nonneg e
        have h9 : 0 ≤ t⁻¹ * e := by positivity
        have h10 : e / t = t⁻¹ * e := by rw [div_eq_inv_mul]
        rw [h10]
        have h11 := mul_le_mul_of_nonneg_right h5 he0
        nlinarith
      have h3 : A * (F.absU t y * (o.s 1 x + |Phx (mm a b f) i t x| + |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x|)) ≤
          A * (F.absU t y * J0 F (Jby V χ β β' a f) t y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hU0) (by linarith)
      linarith
  obtain ⟨e1, e2, e3⟩ := main
  have hU0 := absU_nonneg F t y
  have hJ0 : 0 ≤ J0 F (Jby V χ β β' a f) t y :=
    add_nonneg (jby_nonneg t y) (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _))
  have hm0 : 0 ≤ m5 a b f t (Xi Y t y) := by unfold m5; positivity
  have he0 := Real.sqrt_nonneg (GT t (Xi Y t y)).toReal
  exact ⟨e1.trans (mul_le_mul_of_nonneg_right (by linarith) hm0), e2.trans (mul_le_mul_of_nonneg_right (by linarith) he0),
    fun i => (e3 i).trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hU0 hJ0)) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))⟩

end DiffusionWaves.FB.GL
