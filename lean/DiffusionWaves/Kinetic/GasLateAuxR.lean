-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxQ

public import DiffusionWaves.Kinetic.GasLateAuxN

public import DiffusionWaves.Fluid.Meetings

import Mathlib.Tactic

@[expose] public section

/-!
# The estimates in one time interval
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux DiffusionWaves.GF

open scoped ENNReal Topology

/-! ### Real numbers -/

lemma rt_toReal (G : ℝ≥0∞) : (rt G).toReal = Real.sqrt G.toReal := by
  unfold rt; rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

lemma toR {q : ℝ} {K G : ℝ≥0∞} (hK : K ≠ ⊤) (hG : G ≠ ⊤) (h : ‖q‖ₑ ≤ K * rt G) : |q| ≤ K.toReal * Real.sqrt G.toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK (rt_top hG)) h
  rw [ENNReal.toReal_mul, rt_toReal] at h1
  simpa using h1

lemma mu_toReal (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : mu a b f t x ≠ ⊤ ∧
    (mu a b f t x).toReal = |mm a b f 0 t x| + |mm a b f 1 t x| + |mm a b f 2 t x| + |mm a b f 3 t x| + |mm a b f 4 t x| := by
  have e : mu a b f t x = ENNReal.ofReal (|mm a b f 0 t x| + |mm a b f 1 t x| + |mm a b f 2 t x| + |mm a b f 3 t x| + |mm a b f 4 t x|) := by
    unfold mu
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [e]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)⟩

/-! ### One interval -/

section Win

variable {V : FluidPar} {χ : Fin 4 → Vec3 → ℝ} {β β' : Fin 4 → Fin 5 → Fin 5 → ℝ} {a b : ℝ} {f : ℝ → Phase → ℝ}

/-- The moments at one time. -/
noncomputable def mo (hrg : Rg V χ β β' a b f) (t : ℝ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 50) (hm : ∀ k x, |mm a b f k t x| ≤ η) : MomT where
  m := fun k x => mm a b f k t x
  η := η
  η0 := h0
  η1 := h1
  smooth := fun k => by
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (mm a b f k)) := by
      have := (LC.base (hrg.lm 0 k)).1
      unfold Sm at this
      rwa [univ_prod_univ, contDiffOn_univ] at this
    exact h2.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (t, x))
  le := hm

lemma mo_fd (hrg : Rg V χ β β' a b f) {t : ℝ} (ht : t ∈ Ioo (a + 1) b) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 50) (hm : ∀ k x, |mm a b f k t x| ≤ η) :
    FD (Ioo (a + 1) b) V (massY (a + 1) f) (mm a b f) (gasFlow V (a + 1) f) t (mo hrg t η h0 h1 hm) :=
  ⟨hrg.fs, hrg.mc, hrg.rep, ht, fun _ _ => rfl⟩

/-- The sizes of `n` and `n'` in the mass coordinate. -/
lemma ny_le (hrg : Rg V χ β β' a b f) {t : ℝ} (ht : t ∈ Ioo (a + 1) b) (i : Fin 4) (y : ℝ) :
    |Ny χ β a f i t y| + |Ny' V χ β' a f i t y| + |dy (Ny χ β a f i) t y| + |dy (Ny' V χ β' a f i) t y| ≤ 2 * Jby V χ β β' a f t y := by
  have hO : IsOpen (Ioo (a + 1) b) := isOpen_Ioo
  rw [ny_eq b i t ht, ny'_eq b i t ht, dy_congr (ny_eq b i) t ht, dy_congr (ny'_eq b i) t ht, hrg.mc.dy_cy (hrg.sm1 i) t ht, hrg.mc.dy_cy (hrg.sm2 i) t ht,
    jby_eq b t ht]
  unfold cy
  set x := Xi (massY (a + 1) f) t y
  have hr : |(rhx (mm a b f) t x)⁻¹| ≤ 2 := inv_two (hrg.fs.ρlo t ht x)
  have h1 : |(rhx (mm a b f) t x)⁻¹ * dy (n1 (χ i) (β i) a b f) t x| ≤ 2 * |dy (n1 (χ i) (β i) a b f) t x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have h2 : |(rhx (mm a b f) t x)⁻¹ * dy (n2 V i (χ i) (β' i) a b f) t x| ≤ 2 * |dy (n2 V i (χ i) (β' i) a b f) t x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have h3 : |Phx (mm a b f) i t x| + |n1 (χ i) (β i) a b f t x| + |n2 V i (χ i) (β' i) a b f t x| +
      |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x| ≤ JX V χ β β' a f b t x := by
    unfold JX
    have h4 := Finset.single_le_sum (f := fun i => |Phx (mm a b f) i t x| + |n1 (χ i) (β i) a b f t x| + |n2 V i (χ i) (β' i) a b f t x| +
      |dy (n1 (χ i) (β i) a b f) t x| + |dy (n2 V i (χ i) (β' i) a b f) t x|) (fun i _ => by positivity) (Finset.mem_univ i)
    have h5 : 0 ≤ ∑ k, |dy (mm a b f k) t x| := by positivity
    linarith
  linarith [abs_nonneg (Phx (mm a b f) i t x), abs_nonneg (n1 (χ i) (β i) a b f t x), abs_nonneg (n2 V i (χ i) (β' i) a b f t x)]

end Win

set_option maxHeartbeats 2000000 in
/-- **The estimates in one time interval.** -/
theorem win_mk (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p γ C CE c₂ Cs Cr a : ℝ} (hp : 6 < p) (hγ : 0 < γ) (hC : 0 ≤ C) (hCE : 1 ≤ CE)
    (hc₂ : 0 < c₂) (hCs : 1 ≤ Cs) (hCr : 0 < Cr) (ha : 1 ≤ a) :
    ∃ (χ : Fin 4 → Vec3 → ℝ) (β β' : Fin 4 → Fin 5 → Fin 5 → ℝ), (∀ i, Pg 3 (χ i)) ∧ ∃ K ≥ (1 : ℝ), ∃ T₀ ≥ a + 3,
      ∀ {ε b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
        Kn p γ C ε a b CE c₂ Cs Cr f f₀ d₁ g s → Rg V χ β β' a b f → ∀ T₁ ≥ T₀, ∀ T ∈ Ico T₁ b,
          (∃ G, Wn K T₁ T (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) G) ∧
          ∀ t ∈ Icc T₁ T, ∀ y, (gasFlow V (a + 1) f).absU t y ≤ K * t ^ (-(1 / 4) : ℝ) := by
  obtain ⟨χ, β, β', hχ, Kp, hKp, η₀, hη₀, hη₀1, pt⟩ := point_all H hV hp
  obtain ⟨Kt, hKt, T₀, hT₀, td⟩ := time_data (p := p) hγ hC hCE hc₂ hCs hCr ha
  obtain ⟨A, hA, fc⟩ := flow_conv V
  set k := Kp.toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set k' := 29 * k + A * (22 * k + 81 * k ^ 2) with hk'
  have hk'0 : 0 ≤ k' := by positivity
  set K := 1 + 2 * Kt + k' ^ 2 + k * A + A + 5 * A * Kt with hK
  have hKt0 : 0 < Kt := by linarith
  have hKK : 1 ≤ K := by
    have : 0 ≤ 2 * Kt + k' ^ 2 + k * A + A + 5 * A * Kt := by positivity
    rw [hK]; linarith
  -- a time after which everything is small
  set T₂ := max T₀ ((Kt / η₀) ^ 4 + Kt ^ 2) with hT₂
  refine ⟨χ, β, β', hχ, K, hKK, T₂, hT₀.le.trans (le_max_left _ _), fun {ε b f f₀ d₁ g s} kn hrg T₁ hT₁ T hT => ?_⟩
  have hT₁0 : T₀ ≤ T₁ := (le_max_left _ _).trans hT₁
  have hTa : T ∈ Ico a b := ⟨by linarith [hT.1], hT.2⟩
  obtain ⟨ηf, ωf, hat, htot⟩ := td kn T hTa
  set F := gasFlow V (a + 1) f with hF
  set Y := massY (a + 1) f with hY
  set GT : ℝ → ℝ → ℝ≥0∞ := fun t x => GG p a T d₁ g s (ωf t) t x with hGT
  -- the data at one time
  have data : ∀ t ∈ Icc T₁ T, t ∈ Icc T₀ T ∧ t ∈ Ioo (a + 1) b ∧ 1 ≤ t ∧ ηf t ≤ η₀ ∧ ∀ x, GT t x ≤ 1 := by
    intro t ht
    have h1 : t ∈ Icc T₀ T := ⟨hT₁0.trans ht.1, ht.2⟩
    have ht1 : 1 ≤ t := by linarith [h1.1]
    have ht0 : 0 < t := by linarith
    have h2 : (Kt / η₀) ^ 4 + Kt ^ 2 ≤ t := (le_max_right _ _).trans (hT₁.le.trans ht.1)
    obtain ⟨-, h3, -, -, -, -, -, h4⟩ := hat t h1
    refine ⟨h1, ⟨by linarith [h1.1], ht.2.trans_lt hT.2⟩, ht1, h3.trans ?_, fun x => (h4 x).trans ?_⟩
    · have h5 : Kt / η₀ ≤ t ^ (1 / 4 : ℝ) := by
        have h6 : (Kt / η₀) ^ 4 ≤ t := by linarith [sq_nonneg Kt]
        calc Kt / η₀ = ((Kt / η₀) ^ 4) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h6 (by norm_num)
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)]
      rw [div_le_iff₀ hη₀] at h5
      linarith
    · rw [ENNReal.ofReal_le_one, Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ht0 _), ← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have : 0 ≤ (Kt / η₀) ^ 4 := by positivity
      linarith
  have GTf : ∀ t ∈ Icc T₁ T, ∀ x, GT t x ≠ ⊤ := fun t ht x => ne_top_of_le_ne_top ENNReal.one_ne_top ((data t ht).2.2.2.2 x)
  -- the estimates at one point
  have main : ∀ t ∈ Icc T₁ T, ∀ y, F.absU t y ≤ 5 * A * Kt * t ^ (-(1 / 4) : ℝ) ∧
      J0 F (Jby V χ β β' a f) t y + F.absDR 1 t y ≤ k' * Real.sqrt (GT t (Xi Y t y)).toReal ∧
      ∀ i, |Rr F i t y - dt (Ny χ β a f i) t y - dy (Ny' V χ β' a f i) t y| ≤ A * (F.absU t y * J0 F (Jby V χ β β' a f) t y) +
        k * A * (F.absU t y * Real.sqrt (GT t (Xi Y t y)).toReal + Real.sqrt (GT t (Xi Y t y)).toReal ^ 2 + Real.sqrt (GT t (Xi Y t y)).toReal / t) := by
    intro t ht y
    obtain ⟨ht', htJ, ht1, hηt, hG1⟩ := data t ht
    have ht0 : 0 < t := by linarith
    obtain ⟨b1, b2, b3, b4, b5, b6, -, -⟩ := hat t ht'
    have hη50 : ηf t ≤ 1 / 50 := hηt.trans hη₀1
    have hm : ∀ k x, |mm a b f k t x| ≤ ηf t := fun k x => b6 x k
    set o := mo hrg t (ηf t) b1 hη50 hm with ho
    have fd := mo_fd hrg htJ (ηf t) b1 hη50 hm
    set x := Xi Y t y with hx
    obtain ⟨P1, P2⟩ := pt kn.gs kn.sp hTa hγ hC (ηf t) hηt (ωf t) t ⟨by linarith [ht'.1], ht.2⟩ ht1 b5 b3 b4 x (fun k => b6 x k) (hG1 x)
    obtain ⟨c1, c2, c3, c4⟩ := fc fd y
    have hGf := GTf t ht x
    set e := Real.sqrt (GT t x).toReal with he
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    have he1 : e ≤ 1 := by
      rw [he]
      exact Real.sqrt_le_one.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hG1 x))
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
    · refine c2.trans ?_
      have h1 : s5 o x ≤ 5 * ηf t := by
        unfold s5; linarith [hm 0 x, hm 1 x, hm 2 x, hm 3 x, hm 4 x, show |o.m 0 x| = |mm a b f 0 t x| from rfl, show |o.m 1 x| = |mm a b f 1 t x| from rfl,
          show |o.m 2 x| = |mm a b f 2 t x| from rfl, show |o.m 3 x| = |mm a b f 3 t x| from rfl, show |o.m 4 x| = |mm a b f 4 t x| from rfl]
      calc _ ≤ A * (5 * (Kt * t ^ (-(1 / 4) : ℝ))) := mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by linarith)
        _ = _ := by ring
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
  have J00 : ∀ t y, 0 ≤ J0 F (Jby V χ β β' a f) t y := fun t y =>
    add_nonneg (jby_nonneg t y) (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _))
  have lin : ∀ t ∈ Icc T₁ T, (∫⁻ y, GT t (Xi Y t y)) ≤ 2 * ∫⁻ x, GT t x := by
    intro t ht
    obtain ⟨-, htJ, -, -, -⟩ := data t ht
    rw [hrg.mc.lint htJ (GT t), ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun x => mul_le_mul_left ?_ _
    calc _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (hrg.fs.ρhi t htJ x)
      _ = 2 := by norm_num
  refine ⟨⟨fun t y => GT t (Xi Y t y), ?_⟩, fun t ht y => (main t ht y).1.trans ?_⟩
  · refine ⟨fun t ht => ?_, fun t ht y => ?_, ?_, fun t ht y => ?_, fun i t ht y => ?_⟩
    · obtain ⟨-, -, -, -, -, -, h1, -⟩ := hat t (data t ht).1
      have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
      refine (lin t ht).trans ((mul_le_mul_right h1 _).trans ?_)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _))
      have : 0 ≤ 1 + k' ^ 2 + k * A + A + 5 * A * Kt := by positivity
      rw [hK]; linarith
    · obtain ⟨-, -, -, -, -, -, -, h1⟩ := hat t (data t ht).1
      have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
      refine (h1 _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)))
      have : 0 ≤ 1 + Kt + k' ^ 2 + k * A + A + 5 * A * Kt := by positivity
      rw [hK]; linarith
    · refine (setLIntegral_mono' measurableSet_Icc lin).trans ?_
      rw [lintegral_const_mul' _ _ (by norm_num)]
      refine (mul_le_mul_right ((lintegral_mono_set (Icc_subset_Icc hT₁0 le_rfl)).trans htot) _).trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ 1 + k' ^ 2 + k * A + A + 5 * A * Kt := by positivity
      rw [hK]; linarith
    · have h1 := (main t ht y).2.1
      have h2 : 0 ≤ J0 F (Jby V χ β β' a f) t y + F.absDR 1 t y := add_nonneg (J00 t y) (absDR_nonneg _ _ _ _)
      calc _ ≤ (k' * Real.sqrt (GT t (Xi Y t y)).toReal) ^ 2 := pow_le_pow_left₀ h2 h1 2
        _ = k' ^ 2 * (GT t (Xi Y t y)).toReal := by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            have : 0 ≤ 1 + 2 * Kt + k * A + A + 5 * A * Kt := by positivity
            rw [hK]; linarith
    · have h1 := (main t ht y).2.2 i
      have hU0 := absU_nonneg F t y
      have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
      have he0 := Real.sqrt_nonneg (GT t (Xi Y t y)).toReal
      have a1 : A ≤ K := by
        have : 0 ≤ 1 + 2 * Kt + k' ^ 2 + k * A + 5 * A * Kt := by positivity
        rw [hK]; linarith
      have a2 : k * A ≤ K := by
        have : 0 ≤ 1 + 2 * Kt + k' ^ 2 + A + 5 * A * Kt := by positivity
        rw [hK]; linarith
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right a1 (mul_nonneg hU0 (J00 t y))) (mul_le_mul_of_nonneg_right a2 (by positivity)))
  · have ht0 : 0 < t := by linarith [(data t ht).2.2.1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    have : 0 ≤ 1 + 2 * Kt + k' ^ 2 + k * A + A := by positivity
    rw [hK]; linarith

/-! ### The meetings -/

lemma meet_lint {u : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hu : MeetWork.MeetFinite t₀ t₁ u) (h0 : ∀ t y, 0 ≤ u t y) :
    (∫⁻ t in Icc t₀ t₁, ∫⁻ y, ENNReal.ofReal (u t y)) = ENNReal.ofReal (∫ t in t₀..t₁, ∫ y, u t y) := by
  have h1 : (∫⁻ t in Icc t₀ t₁, ∫⁻ y, ENNReal.ofReal (u t y)) = ∫⁻ t in Icc t₀ t₁, ENNReal.ofReal (∫ y, u t y) :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => (ofReal_integral_eq_lintegral_ofReal (hu.1 t ht) (Eventually.of_forall (h0 t))).symm
  have h2 : IntegrableOn (fun t => ∫ y, u t y) (Icc t₀ t₁) := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).mp hu.2
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun t => integral_nonneg (h0 t)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h01]

open MeetWork in
/-- The bounded number of meetings, as an integral in `[0, ∞]`. -/
theorem meet_total (V : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
    NearBounds V C₀ t₀ b N₀ N Δ F → ∀ t ∈ Ico t₀ b, N t ≤ κ →
      (∫⁻ s in Icc t₀ t, ∫⁻ y, ENNReal.ofReal (F.S s y ^ 2 * (F.rp V s y ^ 2 + F.rm V s y ^ 2) + F.rp V s y ^ 2 * F.rm V s y ^ 2)) ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, κ₁, hκ₁, hmeet⟩ := meetings V hC₀
  obtain ⟨ρ, hρ, Cq, η, ξ, hη, hsharp⟩ := exists_quadraticEntropy V
  have hq : MeetQuadratic V ρ Cq η ξ := by
    intro x hx y hy
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hsharp x hx y hy
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨K, hK, κ₃, hκ₃, hwave⟩ := meet_acoustic_currents V hC₀ hρ hη hq
  refine ⟨2 * C₁, by positivity, min κ₁ (min κ₃ (1 / (2 * C₀))), ⟨lt_min hκ₁.1 (lt_min hκ₃.1 (by positivity)), (min_le_left _ _).trans_lt hκ₁.2⟩,
    fun t₀ b N₀ N Δ F h t ht hn => ?_⟩
  have hn₁ : N t ≤ κ₁ := hn.trans (min_le_left _ _)
  have hn₂ : N t ≤ κ₃ := hn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hn₃ : N t ≤ 1 / (2 * C₀) := hn.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd := meet_dissipation hC₀ h ht (hn₁.trans hκ₁.2.le)
  have hp : ∀ s ∈ Icc t₀ t, ∀ y, 1 / 2 ≤ F.p s y := fun s hs y => (meet_small_U hC₀ h ht hn₃ hs y).2.1
  have f1 : MeetFinite t₀ t (meetMixed V F) := (meet_stationary_regular h ht hp).entropy.finite
  obtain ⟨W, hw, -⟩ := hwave t₀ b N₀ N Δ F h t ht hn₂ hd
  have f2 := hw.finite
  obtain ⟨m1, m2, -⟩ := hmeet t₀ b N₀ N Δ F h t₀ ⟨le_rfl, h.lt⟩ t ht hn₁
  set u : ℝ → ℝ → ℝ := fun s y => F.S s y ^ 2 * (F.rp V s y ^ 2 + F.rm V s y ^ 2) with hu
  set v : ℝ → ℝ → ℝ := fun s y => F.rp V s y ^ 2 * F.rm V s y ^ 2 with hv
  have f1' : MeetFinite t₀ t u := f1
  have f2' : MeetFinite t₀ t v := f2
  have esum : ∀ s ∈ Icc t₀ t, ∫ y, (u s y + v s y) = (∫ y, u s y) + ∫ y, v s y := fun s hs => integral_add (f1'.1 s hs) (f2'.1 s hs)
  have f3 : MeetFinite t₀ t fun s y => u s y + v s y := by
    refine ⟨fun s hs => (f1'.1 s hs).add (f2'.1 s hs), (f1'.2.add f2'.2).congr fun s hs => ?_⟩
    rw [uIoc_of_le ht.1] at hs
    exact (esum s ⟨hs.1.le, hs.2⟩).symm
  rw [meet_lint ht.1 f3 fun s y => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ s in t₀..t, ∫ y, (u s y + v s y) = (∫ s in t₀..t, ∫ y, u s y) + ∫ s in t₀..t, ∫ y, v s y := by
    rw [← intervalIntegral.integral_add f1'.2 f2'.2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    exact esum s hs
  rw [e]
  linarith

end DiffusionWaves.FB.GL
