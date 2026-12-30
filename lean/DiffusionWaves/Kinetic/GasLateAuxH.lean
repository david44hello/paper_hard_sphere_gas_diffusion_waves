-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxG

import Mathlib.Tactic

@[expose] public section

/-!
# The means of the fluxes

The identity for the fluxes at a point is integrated over a square. The nonlinear functions of the moments change by the mean of the squares of the
derivatives only.
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The first derivatives of the smooth part and its source. -/
noncomputable def PP (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) : ℝ≥0∞ := nn 0 (Tc a T g s t x) + pG a T g 1 t x + pS a T s t x

/-- The defect of a mean. -/
noncomputable def dd (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) : ℝ≥0∞ :=
  bx (PP a T g s) t x + rt (bx (pR p a T d₁) t x)

section Kin

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  (hS : Split p γ C ε a b f d₁ g s) {T : ℝ} (hT : T ∈ Ico a b)

include hS hT

lemma PP_meas : Measurable (Function.uncurry (PP a T g s)) :=
  ((jm_nn (Tc_jm hS hT) 0).add (jm_nn (Dg_jm hS hT 1) 1)).add (jm_nn (Ds_jm hS hT) 0)

end Kin

lemma le_PP (a T : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (t x : ℝ) : nn 0 (Tc a T g s t x) ≤ PP a T g s t x ∧ nn 0 (Dg a T g 1 t x) ≤ PP a T g s t x ∧
    pS a T s t x ≤ PP a T g s t x := by
  unfold PP
  refine ⟨le_self_add.trans le_self_add, ((nn_mono (by norm_num) _).trans (le_add_self (a := pG a T g 1 t x))).trans le_self_add, le_add_self⟩

/-- The variance of a moment over a square. -/
lemma osc9 : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ},
    Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ t ∈ Icc (a + 1) T, ∀ x, ∀ j : Fin 9,
      (∫⁻ w, ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - Mol chi chi (fun t x => mg (Dg a T g 0 t x) j) t x) ^ 2) ∂km t x) ≤
        K * bx (PP a T g s) t x := by
  obtain ⟨A, hA, hk⟩ := ker_box ts_chi ts_chi
  obtain ⟨M, hM, hmg⟩ := mg_sq
  set α := ENNReal.ofReal A with hα
  have hαt : α ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨2 * α * M + 2 * α ^ 3 * M, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hαt) hM,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hαt)) hM⟩, fun {p γ C ε a b T f d₁ g s} hS hT hγ hC t ht x j => ?_⟩
  have m1 := mgD_jm hS hT 1 j
  have mT := mgT_jm hS hT hγ hC j
  have m0 := mgD_jm hS hT 0 j
  set E : ℝ → ℝ≥0∞ := fun q => ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ with hE
  set B := bx (fun r q => ‖mg (Dg a T g 1 r q) j‖ₑ) t x with hB
  have mE2 : Measurable fun q => ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ ^ 2 := by
    have : Measurable fun z : ℝ × ℝ => ‖mg (Tc a T g s z.2 z.1) j‖ₑ ^ 2 := (mT.comp measurable_swap).eNorm.pow_const 2
    exact this.lintegral_prod_right'
  have hE2 : ∀ q, E q ^ 2 ≤ ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ ^ 2 := fun q =>
    ivl_sq (mT.comp measurable_prodMk_right).eNorm t
  have p1 : ∀ᵐ w : ℝ × ℝ, ENNReal.ofReal (chi (t - w.1) * chi (x - w.2)) *
      ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - Mol chi chi (fun t x => mg (Dg a T g 0 t x) j) t x) ^ 2) ≤
      (Icc (t - 1) t ×ˢ Icc (x - 1) x).indicator (fun w => α * (2 * (∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r w.2) j‖ₑ ^ 2) + 2 * (α * B) ^ 2)) w := by
    filter_upwards [osc hS hT hγ hC hA hk ht x j] with w hw
    have h1 := hk t x w
    by_cases hb : w ∈ Icc (t - 1) t ×ˢ Icc (x - 1) x
    · rw [indicator_of_mem hb] at h1 ⊢
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h1)) ?_
      rw [ofReal_sq_abs]
      refine (pow_le_pow_left (hw hb) 2).trans ?_
      exact (ennsq _ _).trans (add_le_add (mul_le_mul_right (hE2 w.2) _) le_rfl)
    · rw [indicator_of_notMem hb] at h1 ⊢
      rw [abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))]; simp
  have mX : Measurable fun w : ℝ × ℝ => ENNReal.ofReal ((mg (Dg a T g 0 w.1 w.2) j - Mol chi chi (fun t x => mg (Dg a T g 0 t x) j) t x) ^ 2) :=
    ((m0.sub_const _).pow_const 2).ennreal_ofReal
  unfold km
  rw [lintegral_withDensity_eq_lintegral_mul _ (km_dens t x) mX]
  refine (lintegral_mono_ae p1).trans ?_
  rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), box_lint mE2 α _ hαt]
  set G := bx (PP a T g s) t x with hGd
  have eT : (∫⁻ q in Icc (x - 1) x, ∫⁻ r in Icc (t - 1) t, ‖mg (Tc a T g s r q) j‖ₑ ^ 2) ≤ M * G := by
    have mTT : Measurable fun z : ℝ × ℝ => ‖mg (Tc a T g s z.2 z.1) j‖ₑ ^ 2 := (mT.comp measurable_swap).eNorm.pow_const 2
    rw [lintegral_lintegral_swap mTT.aemeasurable, hGd, ← bx_const_mul hM]
    refine bx_mono (P := fun r q => ‖mg (Tc a T g s r q) j‖ₑ ^ 2) fun r _ q => ?_
    rw [← ofReal_sq_abs]
    exact (hmg _ (Tc_pg hS hT hγ hC r q).1 j).trans (mul_le_mul_right (le_PP a T g s r q).1 _)
  have eB : B ^ 2 ≤ M * G := by
    refine (bx_sq (F := fun r q => ‖mg (Dg a T g 1 r q) j‖ₑ) m1.eNorm t x).trans ?_
    rw [hGd, ← bx_const_mul hM]
    refine bx_mono fun r _ q => ?_
    rw [← ofReal_sq_abs]
    exact (hmg _ (Dg_meas hS hT 1 r q) j).trans (mul_le_mul_right (le_PP a T g s r q).2.1 _)
  calc _ ≤ α * (2 * (M * G) + 2 * (α * B) ^ 2) := by gcongr
    _ = 2 * α * M * G + 2 * α ^ 3 * B ^ 2 := by ring
    _ ≤ 2 * α * M * G + 2 * α ^ 3 * (M * G) := by gcongr
    _ = _ := by ring

lemma ofR_toReal {K : ℝ≥0∞} (hK : K ≠ ⊤) {c : ℝ} (h : K.toReal ≤ c) : K ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal hK]; exact ENNReal.ofReal_le_ofReal h

/-- The moments over a square and the averaged moments. -/
lemma df_w {p : ℝ} (hp : 6 < p) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ 1 → ∀ t ∈ Icc (a + 1) T,
      (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x, (∀ k, |mm a b f k t x| ≤ η) →
        (∀ k, Df (km t x) K₀ (dd p a T d₁ g s t x) (fun w => mg (Dg a T g 0 w.1 w.2) k) (mm a b f k t x)) ∧
        ∀ k, ‖Mol chi chi (dm a T d₁ k) t x‖ₑ ≤ ENNReal.ofReal K₀ * rt (bx (pR p a T d₁) t x) := by
  obtain ⟨K₁, hK₁, ho⟩ := osc9
  obtain ⟨K₂, hK₂, hd⟩ := mol_dm_sq hp 0
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  set K₀ := 1 + Cg + (rt K₂).toReal + 2 * K₁.toReal + 2 * (1 + Cg) * (rt K₂).toReal with hK₀
  have q1 : 0 ≤ (rt K₂).toReal := ENNReal.toReal_nonneg
  have q2 : 0 ≤ K₁.toReal := ENNReal.toReal_nonneg
  refine ⟨K₀, by positivity, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη t ht hD x hm => ?_⟩
  have hrough : ∀ k, ‖Mol chi chi (dm a T d₁ k) t x‖ₑ ≤ rt K₂ * rt (bx (pR p a T d₁) t x) := fun k => by
    rw [← rt_mul]; exact enorm_le_rt (hd hG hS hT k t x)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm 0)
  refine ⟨fun k => ?_, fun k => (hrough k).trans (mul_le_mul_left (ofR_toReal (rt_top hK₂) (by
    rw [hK₀]
    have : 0 ≤ 2 * (1 + Cg) * (rt K₂).toReal := by positivity
    linarith)) _)⟩
  obtain ⟨Cg', av⟩ := mgD_av hS hT 0 k
  set X : ℝ × ℝ → ℝ := fun w => mg (Dg a T g 0 w.1 w.2) k with hX
  set M := Mol chi chi (fun t x => mg (Dg a T g 0 t x) k) t x with hM
  set R := Mol chi chi (dm a T d₁ k) t x with hR
  set D := dd p a T d₁ g s t x with hDd
  have hXb : ∀ᵐ w ∂km t x, |X w| ≤ Cg := km_ae' fun r hr y => (hmg η _ (hD r hr y) k).trans (by nlinarith)
  have hint : ∫ w, X w ∂km t x = M := km_int av t x
  have mX : Measurable X := mgD_jm hS hT 0 k
  have emm : mm a b f k t x = R + M := by
    have := mm_dyj hG hS hT ht 0 k x
    simpa using this
  have hMb : |M| ≤ Cg := by
    rw [← hint, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Cg) (hXb.mono fun w hw => hw)).trans (le_of_eq ?_)
    simp
  have hRb : |R| ≤ 1 + Cg := by
    have e : R = mm a b f k t x - M := by rw [emm]; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add ((hm k).trans hη) hMb)
  have hRe := hrough k
  have hrD : rt (bx (pR p a T d₁) t x) ≤ D := le_add_self
  refine ⟨by positivity, mX.aemeasurable, hXb.mono fun w hw => hw.trans ?_, (hm k).trans (hη.trans ?_), ?_, ?_⟩
  · rw [hK₀]
    have : 0 ≤ 2 * (1 + Cg) * (rt K₂).toReal := by positivity
    linarith
  · rw [hK₀]
    have : 0 ≤ 2 * (1 + Cg) * (rt K₂).toReal := by positivity
    linarith
  · change ‖(∫ w, X w ∂km t x) - _‖ₑ ≤ _
    rw [hint, emm, show M - (R + M) = -R by ring, enorm_neg]
    refine hRe.trans (mul_le_mul' (ofR_toReal (rt_top hK₂) ?_) hrD)
    rw [hK₀]
    have : 0 ≤ 2 * (1 + Cg) * (rt K₂).toReal := by positivity
    linarith
  · have h1 : ∀ w, ENNReal.ofReal ((X w - mm a b f k t x) ^ 2) ≤ 2 * ENNReal.ofReal ((X w - M) ^ 2) + 2 * ENNReal.ofReal (R ^ 2) := fun w => by
      have e : X w - mm a b f k t x = (X w - M) + -R := by rw [emm]; ring
      rw [e]
      refine (ofReal_add_sq _ _).trans (le_of_eq ?_)
      rw [neg_sq]
    have h2 : ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (1 + Cg) * (rt K₂ * D) := by
      rw [ofReal_sq_abs, pow_two]
      refine mul_le_mul' ?_ (hRe.trans (mul_le_mul_right hrD _))
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hRb
    have h3 := ho hS hT hγ hC t ht x k
    calc _ ≤ ∫⁻ w, (2 * ENNReal.ofReal ((X w - M) ^ 2) + 2 * ENNReal.ofReal (R ^ 2)) ∂km t x := lintegral_mono h1
      _ = 2 * (∫⁻ w, ENNReal.ofReal ((X w - M) ^ 2) ∂km t x) + 2 * ENNReal.ofReal (R ^ 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num), lintegral_const, measure_univ, mul_one]
      _ ≤ 2 * (K₁ * D) + 2 * (ENNReal.ofReal (1 + Cg) * (rt K₂ * D)) := by
          gcongr
          exact h3.trans (mul_le_mul_right le_self_add _)
      _ = (2 * K₁ + 2 * (ENNReal.ofReal (1 + Cg) * rt K₂)) * D := by ring
      _ ≤ _ := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_toReal hK₁, ← ENNReal.ofReal_toReal (rt_top hK₂), ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hK₀]
          linarith

/-- The square root of the sum of the squares of the conserved moments. -/
lemma m5_rt (h : Vec3 → ℝ) : rt (ENNReal.ofReal (m5 h)) ≤ ‖mg h 0‖ₑ + ‖mg h 1‖ₑ + ‖mg h 2‖ₑ + ‖mg h 3‖ₑ + ‖mg h 4‖ₑ := by
  have e : ENNReal.ofReal (m5 h) = ‖mg h 0‖ₑ ^ 2 + ‖mg h 1‖ₑ ^ 2 + ‖mg h 2‖ₑ ^ 2 + ‖mg h 3‖ₑ ^ 2 + ‖mg h 4‖ₑ ^ 2 := by
    unfold m5
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ofReal_sq_abs]
  rw [e]
  refine (rt_add _ _).trans (add_le_add ((rt_add _ _).trans (add_le_add ((rt_add _ _).trans (add_le_add ((rt_add _ _).trans ?_) ?_)) ?_)) ?_) <;>
    simp only [sq_rt, le_refl]

/-- The size of the averaged conserved moments. -/
noncomputable def mu (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ≥0∞ :=
  ‖mm a b f 0 t x‖ₑ + ‖mm a b f 1 t x‖ₑ + ‖mm a b f 2 t x‖ₑ + ‖mm a b f 3 t x‖ₑ + ‖mm a b f 4 t x‖ₑ

lemma rt_two (x y : ℝ≥0∞) : rt x * rt y ≤ x + y := by
  rcases le_total x y with h | h
  · calc _ ≤ rt y * rt y := mul_le_mul_left (rt_mono h) _
      _ = y := rt_mul_self y
      _ ≤ _ := le_add_self
  · calc _ ≤ rt x * rt x := mul_le_mul_right (rt_mono h) _
      _ = x := rt_mul_self x
      _ ≤ _ := le_self_add

set_option maxHeartbeats 1000000 in
/-- **The mean of the identity for the fluxes.** -/
theorem flux_mean (H : CitedInputs) {V : FluidPar} {χ : Fin 4 → Vec3 → ℝ} (hL : ∀ i, LS (zz i) (χ i))
    (tab : ∀ i j, avg (fun v => χ i v * zz j v) = if i = j then ![V.μ₁, V.μ₂, V.μ₂, 5 / 2 * V.α] i else 0) {p : ℝ} (hp : 6 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 50 ∧ ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ η₀ → ∀ t ∈ Icc (a + 1) T,
      (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x, (∀ k, |mm a b f k t x| ≤ η) → ∀ i,
        ‖Phx (mm a b f) i t x - Mol chi chi (fun t x => mw (χ i) (Tc a T g s t x)) t x -
          Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 1 t x)) t x‖ₑ ≤
          K * (dd p a T d₁ g s t x + mu a b f t x * rt (bx (PP a T g s) t x) + rt (bx (pS a T s) t x)) := by
  obtain ⟨C₁, hC₁, ε₁, hε₁, fp⟩ := flux_point H hL tab
  obtain ⟨K₀, hK₀, hdf⟩ := df_w hp
  obtain ⟨K₁, hK₁⟩ := df_Pc K₀
  obtain ⟨A, hA, hkm⟩ := km_le
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  set α := ENNReal.ofReal A with hα
  set κ := ENNReal.ofReal K₀ with hκ
  have ht1 : α ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht2 : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal K₁ + C₁ * (rt α + 5 * κ + 6 * α + rt α), ?_, min ε₁ (1 / (50 * Cg)), by positivity, ?_,
    fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη t ht hD x hm i => ?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hC₁ ?_⟩
    simp only [ne_eq, ENNReal.add_eq_top, not_or]
    exact ⟨⟨⟨rt_top ht1, ENNReal.mul_ne_top (by norm_num) ht2⟩, ENNReal.mul_ne_top (by norm_num) ht1⟩, rt_top ht1⟩
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hη1 : Cg * η ≤ 1 / 50 := by
    have := hη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm 0)
  have hη2 : η ≤ 1 / 50 := le_trans (by nlinarith) hη1
  obtain ⟨df, -⟩ := hdf hG hS hT hγ hC η (by linarith) t ht hD x hm
  set D := dd p a T d₁ g s t x with hDd
  set P := bx (PP a T g s) t x with hP
  set S := bx (pS a T s) t x with hSd
  set X : Fin 9 → ℝ × ℝ → ℝ := fun k w => mg (Dg a T g 0 w.1 w.2) k with hX
  have hXb : ∀ᵐ w ∂km t x, ∀ k, |X k w| ≤ 1 / 50 := km_ae' fun r hr y k => (hmg η _ (hD r hr y) k).trans hη1
  have h0 : ∀ᵐ w ∂km t x, 1 / 2 ≤ 1 + X 0 w := hXb.mono fun w hw => by linarith [(abs_le.mp (hw 0)).1]
  have h0' : 1 / 2 ≤ 1 + mm a b f 0 t x := by linarith [(abs_le.mp (hm 0)).1]
  have dP := hK₁ df h0 h0' i
  -- the two means as integrals
  have pχ := (hL i).pg
  have pψ : Pg 4 fun v => v 0 * χ i v := by simpa using (pg_co 0).mul pχ
  obtain ⟨M1, a1⟩ := mwT_av hS hT pχ hγ hC
  obtain ⟨M2, a2⟩ := mwD_av hS hT pψ 1
  have e1 := km_int a1 t x
  have e2 := km_int a2 t x
  have ib : ∀ {M : ℝ} {Q : ℝ → ℝ → ℝ}, Measurable (Function.uncurry Q) → (∀ t x, |Q t x| ≤ M) → Integrable (fun w : ℝ × ℝ => Q w.1 w.2) (km t x) :=
    fun hQ hb => Integrable.of_bound hQ.aestronglyMeasurable _ (Eventually.of_forall fun w => hb w.1 w.2)
  obtain ⟨M1', b1⟩ := mwT_le hS hT pχ hγ hC
  obtain ⟨M2', b2⟩ := mwD_le hS hT pψ 1
  have i1 := ib a1.meas b1
  have i2 := ib a2.meas b2
  have iP := dP.int
  -- the identity at each point
  have pt : ∀ᵐ w ∂km t x, ‖Pc (fun k => X k w) i - mw (χ i) (Tc a T g s w.1 w.2) - mw (fun v => v 0 * χ i v) (Dg a T g 1 w.1 w.2)‖ₑ ≤
      C₁ * (rt (ENNReal.ofReal (m5 (Dg a T g 0 w.1 w.2))) * rt (PP a T g s w.1 w.2) + PP a T g s w.1 w.2 + rt (pS a T s w.1 w.2)) := by
    refine km_ae' fun r hr y => ?_
    have hD' := hD r hr y
    obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
    have pD : Pg 0 (Dg a T g 1 r y) := (h1 r y).pg
    have h2 := fp η _ _ _ (hη.trans (min_le_left _ _)) hD' pD (Ds_pg hS hT hγ hC r y) i
    obtain ⟨Kp, hKp⟩ := gg_pbd 7 hD'.pg
    have st := state_mom hKp (by norm_num) hη1 (fun k t x => mg (Dg a T g 0 t x) k) r y (fun j => gg_mom hD'.pg j) (fun j => hmg η _ hD' j)
    obtain ⟨-, -, -, s0, s1, s2, s3, -, -⟩ := st
    obtain ⟨f0, f1, f2, f3⟩ := Fl_eq (gg (Dg a T g 0 r y))
    have e : Pc (fun k => X k (r, y)) i = Fl (gg (Dg a T g 0 r y)) i := by
      rw [← Phx_Pc (fun k t x => mg (Dg a T g 0 t x) k) i r y]
      fin_cases i
      · exact (f0.trans s0).symm
      · exact (f1.trans s1).symm
      · exact (f2.trans s2).symm
      · exact (f3.trans s3).symm
    have e3 : mw (fun v => v 0 * χ i v) (Dg a T g 1 r y) = tgt V (Dg a T g 1 r y) i +
        ∫ v, sM v * (χ i v * (v 0 * (Dg a T g 1 r y v - Proj (Dg a T g 1 r y) v))) := by
      have q1 : Pg 6 fun v => χ i v * (v 0 * Proj (Dg a T g 1 r y) v) := pχ.mul ((pg_co 0).mul (pg_Proj pD))
      have q2 : Pg 6 fun v => χ i v * (v 0 * (Dg a T g 1 r y v - Proj (Dg a T g 1 r y) v)) :=
        pχ.mul ((pg_co 0).mul ((pD.up (by norm_num)).sub (pg_Proj pD)))
      rw [← ls_flux hL tab i pD, ← pg_add_int q1 q2]
      unfold mw
      exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [e, e3, ← sub_sub]
    exact h2
  set Fd : ℝ × ℝ → ℝ := fun w => Pc (fun k => X k w) i - mw (χ i) (Tc a T g s w.1 w.2) - mw (fun v => v 0 * χ i v) (Dg a T g 1 w.1 w.2) with hFd
  have eF : ∫ w, Fd w ∂km t x = (∫ w, Pc (fun k => X k w) i ∂km t x) - Mol chi chi (fun t x => mw (χ i) (Tc a T g s t x)) t x -
      Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 1 t x)) t x := by
    have h1 : ∫ w, Fd w ∂km t x = (∫ w, (Pc (fun k => X k w) i - mw (χ i) (Tc a T g s w.1 w.2)) ∂km t x) -
        ∫ w, mw (fun v => v 0 * χ i v) (Dg a T g 1 w.1 w.2) ∂km t x := integral_sub (iP.sub i1) i2
    have h2 : (∫ w, (Pc (fun k => X k w) i - mw (χ i) (Tc a T g s w.1 w.2)) ∂km t x) = (∫ w, Pc (fun k => X k w) i ∂km t x) -
        ∫ w, mw (χ i) (Tc a T g s w.1 w.2) ∂km t x := integral_sub iP i1
    rw [h1, h2, e1, e2]
  -- the integrals of the bounds
  have mPP := PP_meas (g := g) (s := s) hS hT
  have mPw : Measurable fun w : ℝ × ℝ => PP a T g s w.1 w.2 := mPP
  have mSS : Measurable (Function.uncurry (pS a T s)) := jm_nn (Ds_jm hS hT) 0
  have mrt : Measurable rt := by unfold rt; exact measurable_id.pow_const _
  have mPr : Measurable fun w : ℝ × ℝ => rt (PP a T g s w.1 w.2) := mrt.comp mPw
  have mXk : ∀ k, Measurable (X k) := fun k => mgD_jm hS hT 0 k
  have iPP : (∫⁻ w, PP a T g s w.1 w.2 ∂km t x) ≤ α * P := hkm _ mPP t x
  have iPr : (∫⁻ w, rt (PP a T g s w.1 w.2) ∂km t x) ≤ rt α * rt P := by
    refine (l1_rt mPr.aemeasurable).trans ?_
    simp only [rt_sq]
    rw [← rt_mul]; exact rt_mono iPP
  have iSr : (∫⁻ w, rt (pS a T s w.1 w.2) ∂km t x) ≤ rt α * rt S := by
    refine (l1_rt (mrt.comp mSS).aemeasurable).trans ?_
    simp only [Function.comp_def, Function.uncurry, rt_sq]
    rw [← rt_mul]; exact rt_mono (hkm _ mSS t x)
  have iosc : ∀ k, (∫⁻ w, ‖X k w - mm a b f k t x‖ₑ * rt (PP a T g s w.1 w.2) ∂km t x) ≤ κ * D + α * P := fun k => by
    refine (cs_rt ((mXk k).sub_const _).eNorm.aemeasurable mPr.aemeasurable).trans ?_
    refine le_trans (mul_le_mul' (rt_mono (?_ : _ ≤ κ * D)) (rt_mono (?_ : _ ≤ α * P))) (rt_two _ _)
    · have := (df k).var
      simpa only [ofReal_sq_abs] using this
    · simpa only [rt_sq] using iPP
  have i5 : (∫⁻ w, rt (ENNReal.ofReal (m5 (Dg a T g 0 w.1 w.2))) * rt (PP a T g s w.1 w.2) ∂km t x) ≤
      mu a b f t x * (rt α * rt P) + 5 * (κ * D + α * P) := by
    have h1 : ∀ w, rt (ENNReal.ofReal (m5 (Dg a T g 0 w.1 w.2))) * rt (PP a T g s w.1 w.2) ≤ mu a b f t x * rt (PP a T g s w.1 w.2) +
        (‖X 0 w - mm a b f 0 t x‖ₑ * rt (PP a T g s w.1 w.2) + (‖X 1 w - mm a b f 1 t x‖ₑ * rt (PP a T g s w.1 w.2) +
          (‖X 2 w - mm a b f 2 t x‖ₑ * rt (PP a T g s w.1 w.2) + (‖X 3 w - mm a b f 3 t x‖ₑ * rt (PP a T g s w.1 w.2) +
            ‖X 4 w - mm a b f 4 t x‖ₑ * rt (PP a T g s w.1 w.2))))) := fun w => by
      have h2 : ∀ k, ‖mg (Dg a T g 0 w.1 w.2) k‖ₑ ≤ ‖X k w - mm a b f k t x‖ₑ + ‖mm a b f k t x‖ₑ := fun k => by
        have e : mg (Dg a T g 0 w.1 w.2) k = (X k w - mm a b f k t x) + mm a b f k t x := by simp only [hX]; ring
        calc _ = ‖(X k w - mm a b f k t x) + mm a b f k t x‖ₑ := by rw [← e]
          _ ≤ _ := enorm_add_le _ _
      calc _ ≤ ((‖X 0 w - mm a b f 0 t x‖ₑ + ‖mm a b f 0 t x‖ₑ) + (‖X 1 w - mm a b f 1 t x‖ₑ + ‖mm a b f 1 t x‖ₑ) +
            (‖X 2 w - mm a b f 2 t x‖ₑ + ‖mm a b f 2 t x‖ₑ) + (‖X 3 w - mm a b f 3 t x‖ₑ + ‖mm a b f 3 t x‖ₑ) +
            (‖X 4 w - mm a b f 4 t x‖ₑ + ‖mm a b f 4 t x‖ₑ)) * rt (PP a T g s w.1 w.2) := by
            refine mul_le_mul_left ((m5_rt _).trans ?_) _
            gcongr <;> exact h2 _
        _ = _ := by unfold mu; ring
    have mk : ∀ k, Measurable fun w => ‖X k w - mm a b f k t x‖ₑ * rt (PP a T g s w.1 w.2) := fun k => ((mXk k).sub_const _).eNorm.mul mPr
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left (mPr.const_mul _), lintegral_add_left (mk 0), lintegral_add_left (mk 1), lintegral_add_left (mk 2), lintegral_add_left (mk 3),
      lintegral_const_mul _ mPr]
    refine add_le_add (mul_le_mul_right iPr _) ?_
    calc _ ≤ (κ * D + α * P) + ((κ * D + α * P) + ((κ * D + α * P) + ((κ * D + α * P) + (κ * D + α * P)))) :=
          add_le_add (iosc 0) (add_le_add (iosc 1) (add_le_add (iosc 2) (add_le_add (iosc 3) (iosc 4))))
      _ = _ := by ring
  have hFl : ‖∫ w, Fd w ∂km t x‖ₑ ≤ C₁ * ((mu a b f t x * (rt α * rt P) + 5 * (κ * D + α * P)) + α * P + rt α * rt S) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae pt).trans ?_)
    rw [lintegral_const_mul' _ _ hC₁]
    refine mul_le_mul_right ?_ _
    have mSr : Measurable fun w : ℝ × ℝ => rt (pS a T s w.1 w.2) := mrt.comp mSS
    rw [lintegral_add_right _ mSr, lintegral_add_right _ mPw]

    exact add_le_add (add_le_add i5 iPP) iSr
  have hm1 := dP.mean
  have e : Phx (mm a b f) i t x - Mol chi chi (fun t x => mw (χ i) (Tc a T g s t x)) t x -
      Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 1 t x)) t x =
      -((∫ w, Pc (fun k => X k w) i ∂km t x) - Pc (fun k => mm a b f k t x) i) + ∫ w, Fd w ∂km t x := by
    rw [eF, Phx_Pc]; ring
  rw [e]
  refine (enorm_add_le _ _).trans ?_
  rw [enorm_neg]
  refine (add_le_add hm1 hFl).trans ?_
  have hPD : P ≤ D := le_self_add
  set m := mu a b f t x with hmu
  set Q := D + m * rt P + rt S with hQ
  have q1 : D ≤ Q := le_self_add.trans le_self_add
  have q2 : m * rt P ≤ Q := (le_add_self (a := m * rt P)).trans le_self_add
  have q3 : rt S ≤ Q := le_add_self
  calc _ = ENNReal.ofReal K₁ * D + C₁ * (rt α * (m * rt P) + 5 * κ * D + 6 * α * P + rt α * rt S) := by ring
    _ ≤ ENNReal.ofReal K₁ * Q + C₁ * (rt α * Q + 5 * κ * Q + 6 * α * Q + rt α * Q) := by
        gcongr
        exact hPD.trans q1
    _ = _ := by ring

end DiffusionWaves.FB.GL
