-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasQuietAuxE

public import DiffusionWaves.Kinetic.GasLateAuxH

public import DiffusionWaves.Kinetic.FluidBoundsAuxTc

import Mathlib.Tactic

@[expose] public section

/-!
# The errors in the fluxes in terms of the orthogonal parts of the means
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB FT FB.GL

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-- The functions that are inverse to the fluxes are orthogonal to the null space. -/
lemma chi_orth {ζ χ : Vec3 → ℝ} (h : LS ζ χ) {k : ℕ} {D : Vec3 → ℝ} (hD : Pg k D) : mw χ (Proj D) = 0 := by
  obtain ⟨K, hK⟩ := h.gr
  have o := LinInv.orth_inv (by norm_num) hK h.orth (mg D 0 - 3 * pd D) ![mg D 1, mg D 2, mg D 3] (pd D)
  rw [← o]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Proj_eq hD, ← sM_sq]
  ring

lemma mw_pp {k l : ℕ} {ψ D : Vec3 → ℝ} (hψ : Pg k ψ) (hD : Pg l D) : mw ψ D = mw ψ (Proj D) + mw ψ (Pp D) := by
  have q1 := hψ.mul ((pg_Proj hD).up (le_max_right l 2))
  have q2 := hψ.mul (pg_Pp hD)
  unfold mw
  rw [← pg_add_int q1 q2]
  exact integral_congr_ae (Eventually.of_forall fun v => by simp only [Pp]; ring)

lemma ofR_four (x y z w : ℝ) : ENNReal.ofReal ((x + y + z + w) ^ 2) ≤
    4 * (ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (y ^ 2) + ENNReal.ofReal (z ^ 2) + ENNReal.ofReal (w ^ 2)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w), sq_nonneg (y - z), sq_nonneg (y - w), sq_nonneg (z - w)]

lemma enn_four (x y z w : ℝ≥0∞) : (x + y + z + w) ^ 2 ≤ 8 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  have h1 := ennsq (x + y + z) w
  have h2 := ennsq (x + y) z
  have h3 := ennsq x y
  calc _ ≤ 2 * (2 * (2 * x ^ 2 + 2 * y ^ 2) + 2 * z ^ 2) + 2 * w ^ 2 := by
        refine h1.trans ?_
        gcongr
        refine h2.trans ?_
        gcongr
    _ = 8 * (x ^ 2 + y ^ 2) + (4 * z ^ 2 + 2 * w ^ 2) := by ring
    _ ≤ 8 * (x ^ 2 + y ^ 2) + (8 * z ^ 2 + 8 * w ^ 2) := by gcongr <;> norm_num
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The errors in the fluxes at a point.** -/
theorem flux_err (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ η₀ > (0 : ℝ), ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ η₀ → ∀ t ∈ Icc (a + 1) T,
      (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x, (∀ k, |mm a b f k t x| ≤ η) → ∀ i,
        ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2) ≤
          K * (bx (PP a T g s) t x ^ 2 + ENNReal.ofReal (η ^ 2) * bx (PP a T g s) t x + bx (pS a T s) t x + bx (pR p a T d₁) t x +
            nn 0 (Pp (MV (deriv chi) chi (Dg a T g 0) t x)) + nn 0 (Pp (MV chi (deriv chi) (Dg a T g 0) t x))) := by
  obtain ⟨χ, hL, tab⟩ := lin_table H hV
  obtain ⟨K₁, hK₁, η₀, hη₀, -, fm⟩ := flux_mean H hL tab hp
  have h2 := fun i => mw_sq (hL i).pg
  choose A₂ hA₂ h2 using h2
  have pψ : ∀ i, Pg 4 fun v => v 0 * χ i v := fun i => by simpa using (pg_co 0).mul (hL i).pg
  have h3 := fun i => mw_sq (pψ i)
  choose A₃ hA₃ h3 using h3
  obtain ⟨A₄, hA₄, h4⟩ := mol_dm_sq hp 1
  set cV : ℝ≥0∞ := ∑ i : Fin 4, (ENNReal.ofReal ((vc V i).2.2.1 ^ 2) + ENNReal.ofReal ((vc V i).2.2.2 ^ 2)) with hcV
  have tcV : cV ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have lcV : ∀ i, ENNReal.ofReal ((vc V i).2.2.1 ^ 2) + ENNReal.ofReal ((vc V i).2.2.2 ^ 2) ≤ cV := fun i =>
    Finset.single_le_sum (f := fun i : Fin 4 => ENNReal.ofReal ((vc V i).2.2.1 ^ 2) + ENNReal.ofReal ((vc V i).2.2.2 ^ 2)) (fun _ _ => zero_le) (Finset.mem_univ i)
  have l2 : ∀ i, A₂ i ≤ ∑ i, A₂ i := fun i => Finset.single_le_sum (f := A₂) (fun _ _ => zero_le) (Finset.mem_univ i)
  have l3 : ∀ i, A₃ i ≤ ∑ i, A₃ i := fun i => Finset.single_le_sum (f := A₃) (fun _ _ => zero_le) (Finset.mem_univ i)
  set B₂ := ∑ i, A₂ i
  set B₃ := ∑ i, A₃ i
  have t2 : B₂ ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hA₂ i
  have t3 : B₃ ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hA₃ i
  set K : ℝ≥0∞ := 4 * (K₁ ^ 2 * 200 + B₂ + B₃ + 2 * (cV * A₄)) with hK
  refine ⟨K, ?_, η₀, hη₀, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη t ht hD x hm i => ?_⟩
  · refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, t2⟩, t3⟩, ?_⟩)
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hK₁) (by norm_num)
    · exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top tcV hA₄)
  have tc := ts_chi
  have j0 := Dg_jm hS hT 0
  obtain ⟨K0, -, hK0⟩ := D0_le hS hT 0
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hm 0)
  set P := bx (PP a T g s) t x with hP
  set S := bx (pS a T s) t x with hSd
  set R := bx (pR p a T d₁) t x with hR
  set u := MV (deriv chi) chi (Dg a T g 0) t x with hu
  set w := MV chi (deriv chi) (Dg a T g 0) t x with hw
  obtain ⟨B₀, hB₀⟩ := Dg_dc hS hT 0
  obtain ⟨M₁, -, m₁⟩ := mv_dc tc.deriv tc
  obtain ⟨M₂, -, m₂⟩ := mv_dc tc tc.deriv
  have du : Dc (M₁ * B₀) u := m₁ B₀ _ j0 hB₀ t x
  have dw : Dc (M₂ * B₀) w := m₂ B₀ _ j0 hB₀ t x
  -- the mean of the derivative in the time
  have e1 : Mol chi chi (fun t x => mw (χ i) (Tc a T g s t x)) t x = mw (χ i) (Pp u) := by
    rw [← mol_mw_t hS hT (hL i).pg hγ hC ht x, ← zero_add (mw (χ i) (Pp u)), ← chi_orth (hL i) du.pg, ← mw_pp (hL i).pg du.pg]
    exact (mv_mom tc.deriv tc j0 (hK0 0) (hL i).pg t x).symm
  -- the mean of the derivative in `x`
  have e2 : Mol chi chi (fun t x => mw (fun v => v 0 * χ i v) (Dg a T g 1 t x)) t x = tgt V w i + mw (fun v => v 0 * χ i v) (Pp w) := by
    have h5 : mw (fun v => v 0 * χ i v) (Proj w) = tgt V w i := by
      rw [← ls_flux hL tab i dw.pg]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
    rw [← mol_mw_x hS hT (pψ i) t x, ← h5, ← mw_pp (pψ i) dw.pg]
    exact (mv_mom tc tc.deriv j0 (hK0 0) (pψ i) t x).symm
  -- the main part of the flux
  have e3 : ∀ k, dy (mm a b f k) t x = Mol chi (deriv chi) (dm a T d₁ k) t x + mg w k := fun k => by
    have h5 := mm_dyj hG hS hT ht 1 k x
    simp only [Function.iterate_one] at h5
    rw [h5, hw, mv_mg tc tc.deriv j0 (hK0 0) k t x]
    congr 1
    exact (mol_mw_x hS hT (pg_phi k) t x).symm
  set r₁ := Mol chi (deriv chi) (dm a T d₁ (vc V i).1) t x with hr₁
  set r₂ := Mol chi (deriv chi) (dm a T d₁ (vc V i).2.1) t x with hr₂
  have e4 : tgm V (mm a b f) i t x = tgt V w i + ((vc V i).2.2.1 * r₁ + (vc V i).2.2.2 * r₂) := by
    rw [tgm_vc, tgt_vc, e3, e3]; ring
  have f0 := fm hG hS hT hγ hC η hη t ht hD x hm i
  rw [e1, e2] at f0
  set E := Phx (mm a b f) i t x - mw (χ i) (Pp u) - (tgt V w i + mw (fun v => v 0 * χ i v) (Pp w)) with hE
  have e5 : Phx (mm a b f) i t x - tgm V (mm a b f) i t x = E + mw (χ i) (Pp u) + mw (fun v => v 0 * χ i v) (Pp w) +
      -((vc V i).2.2.1 * r₁ + (vc V i).2.2.2 * r₂) := by rw [e4, hE]; ring
  rw [e5]
  refine (ofR_four _ _ _ _).trans ?_
  -- the four parts
  have hmu : mu a b f t x ≤ 5 * ENNReal.ofReal η := by
    have h5 : ∀ k, ‖mm a b f k t x‖ₑ ≤ ENNReal.ofReal η := fun k => by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hm k)
    unfold mu
    calc _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
          gcongr <;> exact h5 _
      _ = _ := by ring
  have b1 : ENNReal.ofReal (E ^ 2) ≤ K₁ ^ 2 * 200 * (P ^ 2 + ENNReal.ofReal (η ^ 2) * P + S + R) := by
    rw [ofReal_sq_abs]
    calc _ ≤ (K₁ * ((P + rt R) + 5 * ENNReal.ofReal η * rt P + rt S)) ^ 2 := by
          gcongr
          refine f0.trans ?_
          unfold dd
          gcongr
      _ ≤ K₁ ^ 2 * (8 * (P ^ 2 + rt R ^ 2 + (5 * ENNReal.ofReal η * rt P) ^ 2 + rt S ^ 2)) := by
          rw [mul_pow]; gcongr; exact enn_four _ _ _ _
      _ = K₁ ^ 2 * (8 * (P ^ 2 + R + 25 * (ENNReal.ofReal (η ^ 2) * P) + S)) := by
          rw [mul_pow, mul_pow, rt_sq, rt_sq, rt_sq, ENNReal.ofReal_pow hη0]; ring
      _ ≤ K₁ ^ 2 * (8 * (25 * P ^ 2 + 25 * R + 25 * (ENNReal.ofReal (η ^ 2) * P) + 25 * S)) := by
          have h6 : ∀ X : ℝ≥0∞, X ≤ 25 * X := fun X => le_mul_of_one_le_left zero_le (by norm_num)
          gcongr <;> exact h6 _
      _ = _ := by ring
  have b2 : ENNReal.ofReal (mw (χ i) (Pp u) ^ 2) ≤ B₂ * nn 0 (Pp u) := (h2 i _ (pg_Pp du.pg).1).trans (mul_le_mul_left (l2 i) _)
  have b3 : ENNReal.ofReal (mw (fun v => v 0 * χ i v) (Pp w) ^ 2) ≤ B₃ * nn 0 (Pp w) := (h3 i _ (pg_Pp dw.pg).1).trans (mul_le_mul_left (l3 i) _)
  have b4 : ENNReal.ofReal ((-((vc V i).2.2.1 * r₁ + (vc V i).2.2.2 * r₂)) ^ 2) ≤ 2 * (cV * A₄) * R := by
    have h5 : ∀ k, ENNReal.ofReal (Mol chi (deriv chi) (dm a T d₁ k) t x ^ 2) ≤ A₄ * R := fun k => by
      have := h4 hG hS hT k t x
      simpa only [Function.iterate_one] using this
    rw [neg_sq]
    refine (ofReal_add_sq _ _).trans ?_
    rw [mul_pow, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    calc _ ≤ 2 * (ENNReal.ofReal ((vc V i).2.2.1 ^ 2) * (A₄ * R)) + 2 * (ENNReal.ofReal ((vc V i).2.2.2 ^ 2) * (A₄ * R)) := by
          gcongr
          · exact h5 _
          · exact h5 _
      _ = 2 * ((ENNReal.ofReal ((vc V i).2.2.1 ^ 2) + ENNReal.ofReal ((vc V i).2.2.2 ^ 2)) * (A₄ * R)) := by ring
      _ ≤ 2 * (cV * (A₄ * R)) := by gcongr; exact lcV i
      _ = _ := by ring
  set Q := P ^ 2 + ENNReal.ofReal (η ^ 2) * P + S + R + nn 0 (Pp u) + nn 0 (Pp w) with hQ
  have q1 : P ^ 2 + ENNReal.ofReal (η ^ 2) * P + S + R ≤ Q := le_self_add.trans le_self_add
  have q2 : nn 0 (Pp u) ≤ Q := le_add_self.trans le_self_add
  have q3 : nn 0 (Pp w) ≤ Q := le_add_self
  have q4 : R ≤ Q := le_add_self.trans q1
  calc _ ≤ 4 * (K₁ ^ 2 * 200 * Q + B₂ * Q + B₃ * Q + 2 * (cV * A₄) * Q) := by
        gcongr
        · exact b1.trans (by gcongr)
        · exact b2.trans (by gcongr)
        · exact b3.trans (by gcongr)
        · exact b4.trans (by gcongr)
    _ = _ := by rw [hK]; ring

lemma bx_meas {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (r : ℝ) : Measurable fun x => bx P r x := by
  have e1 : (fun x => bx P r x) = fun x => ∫⁻ q in Icc (x - 1) x, ∫⁻ r' in Icc (r - 1) r, P r' q := by
    funext x
    unfold bx
    exact lintegral_lintegral_swap hP.aemeasurable
  rw [e1]
  set G : ℝ → ℝ≥0∞ := fun q => ∫⁻ r' in Icc (r - 1) r, P r' q with hG
  have mG : Measurable G := (hP.comp measurable_swap).lintegral_prod_right'
  have e2 : ∀ x, (∫⁻ q in Icc (x - 1) x, G q) = ∫⁻ q, {z : ℝ × ℝ | z.1 - 1 ≤ z.2 ∧ z.2 ≤ z.1}.indicator (fun z => G z.2) (x, q) := fun x => by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun q => ?_
    simp only [indicator, mem_Icc, mem_setOf_eq]
  simp only [e2]
  have ms : MeasurableSet {z : ℝ × ℝ | z.1 - 1 ≤ z.2 ∧ z.2 ≤ z.1} :=
    (measurableSet_le (measurable_fst.sub_const 1) measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  exact Measurable.lintegral_prod_right' ((mG.comp measurable_snd).indicator ms)

lemma int_six {K c : ℝ≥0∞} (hK : K ≠ ⊤) (hc : c ≠ ⊤) {A B D E G : ℝ → ℝ≥0∞} (mA : Measurable A) (mB : Measurable B) (mD : Measurable D) (mE : Measurable E) :
    (∫⁻ x, K * (A x ^ 2 + c * A x + B x + D x + E x + G x)) =
      K * ((∫⁻ x, A x ^ 2) + c * (∫⁻ x, A x) + (∫⁻ x, B x) + (∫⁻ x, D x) + (∫⁻ x, E x) + ∫⁻ x, G x) := by
  have m1 : Measurable fun x => A x ^ 2 := mA.pow_const 2
  have m2 : Measurable fun x => A x ^ 2 + c * A x := m1.add (mA.const_mul c)
  have m3 : Measurable fun x => A x ^ 2 + c * A x + B x := m2.add mB
  have m4 : Measurable fun x => A x ^ 2 + c * A x + B x + D x := m3.add mD
  have m5 : Measurable fun x => A x ^ 2 + c * A x + B x + D x + E x := m4.add mE
  rw [lintegral_const_mul' _ _ hK, lintegral_add_left m5, lintegral_add_left m4, lintegral_add_left m3, lintegral_add_left m2, lintegral_add_left m1,
    lintegral_const_mul' _ _ hc]

lemma int_sq_le {P : ℝ → ℝ → ℝ≥0∞} (hP : Measurable (Function.uncurry P)) (t : ℝ) : (∫⁻ x, bx P t x ^ 2) ≤ Jt P t ^ 2 := by
  calc _ ≤ ∫⁻ x, Jt P t * bx P t x := lintegral_mono fun x => by
        rw [pow_two]
        exact mul_le_mul_left (lintegral_mono fun r => setLIntegral_le_lintegral _ _) _
    _ = _ := by rw [lintegral_const_mul _ (bx_meas hP t), Jt_bx hP, pow_two]

set_option maxHeartbeats 4000000 in
/-- **The errors in the fluxes at one time.** -/

theorem flux_err_int (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ η₀ > (0 : ℝ), ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C → ∀ η : ℝ, η ≤ η₀ → ∀ t ∈ Icc (a + 1) T,
      (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → (∀ k x, |mm a b f k t x| ≤ η) → ∀ i,
        (∫⁻ x, ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2)) ≤
          K * (Jt (PP a T g s) t ^ 2 + ENNReal.ofReal (η ^ 2) * Jt (PP a T g s) t + Jt (pS a T s) t + Jt (pR p a T d₁) t +
            (∫⁻ x, nn 0 (Pp (MV (deriv chi) chi (Dg a T g 0) t x))) + ∫⁻ x, nn 0 (Pp (MV chi (deriv chi) (Dg a T g 0) t x))) := by
  obtain ⟨K, hK, η₀, hη₀, he⟩ := flux_err H hV hp
  refine ⟨K, hK, η₀, hη₀, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη t ht hD hm i => ?_⟩
  have mP := PP_meas (g := g) (s := s) hS hT
  have mS := m_S hS hT
  have mR := m_R hS hT
  have j0 := Dg_jm hS hT 0
  have b4 : Measurable fun x => nn 0 (Pp (MV (deriv chi) chi (Dg a T g 0) t x)) :=
    (jm_nn (jm_Pp (mv_jm ts_chi.deriv ts_chi j0)) 0).comp (measurable_prodMk_left (x := t))
  have h1 := lintegral_mono (μ := (volume : Measure ℝ)) fun x => he hG hS hT hγ hC η hη t ht hD x (fun k => hm k x) i
  have h2 := int_six (G := fun x => nn 0 (Pp (MV chi (deriv chi) (Dg a T g 0) t x))) hK (ENNReal.ofReal_ne_top (r := η ^ 2)) (bx_meas mP t) (bx_meas mS t)
    (bx_meas mR t) b4
  refine h1.trans (h2.le.trans ?_)
  rw [Jt_bx mP, Jt_bx mS, Jt_bx mR]
  have h3 := int_sq_le mP t
  gcongr

end DiffusionWaves.GQ
