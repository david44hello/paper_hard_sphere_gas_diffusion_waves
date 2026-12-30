-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.EnergyAuxI

public import GasFollowsEuler.Steps.MeansAuxQ

import Mathlib.Tactic

@[expose] public section

/-!
# The collision term and the entropy production

The moments of `𝓛 g + Γ(g, g)` are bounded by the entropy production of the gas and by the rough part.
-/

namespace DiffusionWaves.FB.EN

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

lemma sM_ee {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (v : Vec3) : sM v * ee h v = Q (gg h) v := by
  obtain ⟨Ks, hKs, hsd⟩ := dc_sM
  have z1 : Gam sM sM v = 0 := by
    unfold Gam
    have e : (fun w => sM w * sM w) = stdGas := funext sM_sq
    rw [e, show Qbilin stdGas stdGas v = Q stdGas v by unfold Qbilin Q; ring]
    unfold stdGas
    rw [Q_maxwellian_eq_zero, mul_zero]
  have a1 := Gam_square hsd H v
  rw [z1] at a1
  have e : (fun w => sM w * (sM w + h w)) = gg h := by funext w; rw [mul_add, sM_sq]; rfl
  have a2 : sM v * Gam (fun w => sM w + h w) (fun w => sM w + h w) v = Q (gg h) v := by
    unfold Gam
    rw [e, ← mul_assoc, mul_inv_cancel₀ (sM_pos v).ne', one_mul]
    unfold Qbilin Q; ring
  rw [← a2, a1]
  unfold ee
  rw [Lop_eq]
  ring

/-- The gas `M + M^{1/2} h` has a bounded norm. -/
lemma gg_bd {p : ℝ} (hp : 0 ≤ p) : ∃ K > (0 : ℝ), ∀ h : Vec3 → ℝ, Dc 1 h → PBd p K (gg h) := by
  obtain ⟨K₁, hK₁, h₁⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  obtain ⟨K₂, hK₂, h₂⟩ := maxwellian_weighted_bound p 1 2 0 hp one_pos two_pos
  obtain ⟨κ, hκ, he⟩ := sM_eq
  refine ⟨K₁ + κ * K₂, by positivity, fun h H => ⟨?_, Eventually.of_forall fun v => ?_⟩⟩
  · exact CorrAux.continuous_stdGas.measurable.add (measurable_sM.mul H.meas)
  · have hv := Real.rpow_pos_of_pos (ang_pos v) p
    have hs := sM_pos v
    have hM := CorrAux.stdGas_pos v
    rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hv]
    have b1 : |gg h v| ≤ stdGas v + sM v := by
      unfold gg
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hM, abs_mul, abs_of_pos hs]
      have := H.le v
      nlinarith
    calc _ ≤ (stdGas v + sM v) * ang v ^ p := by gcongr
      _ = ang v ^ p * maxwellian 1 0 1 v + κ * (ang v ^ p * maxwellian 1 0 2 v) := by rw [he]; unfold stdGas; ring
      _ ≤ _ := by gcongr; exacts [h₁ v, h₂ v]

/-- The first moment of a function in terms of a weighted square mean. -/
lemma wInt_sq {p : ℝ} (hp : 6 < p) : ∃ C > (0 : ℝ), ∀ (K : ℝ) (d : Vec3 → ℝ), PBd p K d →
    ENNReal.ofReal (wInt 1 d ^ 2) ≤ ENNReal.ofReal C * ∫⁻ v, ENNReal.ofReal (ang v ^ (p + 3) * d v ^ 2) := by
  have hlt := lintegral_ang_rpow_neg_lt_top (by linarith : (3 : ℝ) < p + 1)
  refine ⟨(∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p + 1)))).toReal + 1, by positivity, fun K d hd => ?_⟩
  have ha := measurable_ang
  have hm := hd.meas
  have h0 : ‖wInt 1 d‖ₑ ≤ ∫⁻ v, ‖ang v ^ (-((p + 1) / 2))‖ₑ * ‖ang v ^ ((p + 3) / 2) * d v‖ₑ := by
    unfold wInt
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun v => ?_))
    rw [← eNorm_mul, ← mul_assoc, ← Real.rpow_add (ang_pos v), show -((p + 1) / 2) + (p + 3) / 2 = 1 by ring, eNorm_mul, eNorm_mul]
    congr 1
    simp only [Real.eNorm_eq_ofReal_abs, abs_abs]
  rw [ofReal_sq_abs]
  refine (pow_le_pow_left h0 2).trans ?_
  refine (lintegral_mul_sq_le (μ := (volume : Measure Vec3)) (by fun_prop) (by fun_prop)).trans (mul_le_mul' ?_ (le_of_eq ?_))
  · rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hlt.ne]
    refine le_add_right (le_of_eq (lintegral_congr fun v => ?_))
    rw [← ofReal_sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (ang_pos v).le]
    congr 2
    push_cast; ring
  · refine lintegral_congr fun v => ?_
    rw [← ofReal_sq_abs, mul_pow, ← Real.rpow_natCast (ang v ^ ((p + 3) / 2)), ← Real.rpow_mul (ang_pos v).le]
    congr 3
    push_cast; ring

/-- The integral of `Q(f, f)` with a bounded weight. -/
lemma ent_sq {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {Ψ : ℝ} (hΨ : 0 < Ψ) : ∃ C > (0 : ℝ), ∀ (f ψ : Vec3 → ℝ), VelAdm p W f → Measurable ψ →
    (∀ v, |ψ v| ≤ Ψ) → ENNReal.ofReal ((∫ v, Q f v * ψ v) ^ 2) ≤ ENNReal.ofReal C * entProd f := by
  obtain ⟨c, hc, h⟩ := MeansAux.lintegral_abs_Q_le hp hW
  refine ⟨16 * Ψ ^ 2 * (c.toReal + 1), by positivity, fun f ψ hf mψ hψ => ?_⟩
  by_cases hE : entProd f = ⊤
  · rw [hE, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  set e := (entProd f).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  set L := |∫ v, Q f v * ψ v| with hL
  have L0 : 0 ≤ L := abs_nonneg _
  have key : ∀ η : ℝ, 0 < η → L ≤ Ψ * (η * (c.toReal + 1) + 4 / η * e) := by
    intro η hη
    have h1 : ENNReal.ofReal L ≤ ENNReal.ofReal Ψ * ∫⁻ v, ENNReal.ofReal |Q f v| := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hL, ← Real.eNorm_eq_ofReal_abs]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hΨ.le, abs_mul, mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hψ v) (abs_nonneg _))
    have h2 := h1.trans (mul_le_mul_right (h f hf η hη) _)
    rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hΨ.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine h2.trans ?_
    gcongr
    linarith
  rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs, ← hL]
  have c1 : 0 < c.toReal + 1 := by have := ENNReal.toReal_nonneg (a := c); linarith
  rcases L0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have h1 := key (L / (2 * Ψ * (c.toReal + 1))) (by positivity)
    have e1 : Ψ * (L / (2 * Ψ * (c.toReal + 1)) * (c.toReal + 1) + 4 / (L / (2 * Ψ * (c.toReal + 1))) * e) =
        L / 2 + 8 * Ψ ^ 2 * (c.toReal + 1) * e / L := by field_simp; ring
    rw [e1] at h1
    have h2 : L / 2 ≤ 8 * Ψ ^ 2 * (c.toReal + 1) * e / L := by linarith
    rw [le_div_iff₀ h0] at h2
    nlinarith

/-- **The moments of the collision term** at a point. -/
theorem ent_v {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) : ∃ C > (0 : ℝ), ∀ (f h : Vec3 → ℝ), VelAdm p W f → Dc 1 h →
    ENNReal.ofReal (∑ i, ml (ee h) i ^ 2) ≤ ENNReal.ofReal C * (entProd f + ∫⁻ v, ENNReal.ofReal (ang v ^ (p + 3) * (f v - gg h v) ^ 2)) := by
  obtain ⟨K, hK, hg⟩ := gg_bd (p := p) (by linarith)
  obtain ⟨Ψ, hΨ, hψ⟩ := pp_bdd
  obtain ⟨C₁, hC₁, h1⟩ := ent_sq hp hW hΨ
  obtain ⟨C₂, hC₂, h2⟩ := wInt_sq hp
  set J := ∫ v : Vec3, ang v ^ (-(p - 1)) with hJ
  have J0 : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  set N := 4 * Ψ * ((3 * K + W) * J) with hN
  have N0 : 0 ≤ N := by positivity
  refine ⟨9 * (2 * C₁ + 2 * N ^ 2 * C₂), by positivity, fun f h hf H => ?_⟩
  set F := gg h with hF
  have bF := hg h H
  have bf := PBd.of_adm hW hf
  set d := fun v => f v - F v with hd
  have bd : PBd p (W + K) d := bf.sub bF
  set D := ∫⁻ v, ENNReal.ofReal (ang v ^ (p + 3) * d v ^ 2) with hD
  have m1 : (1 : ℝ) < p - 3 := by linarith
  have w1 := bF.wInt_le m1
  have w2 := bd.wInt_le m1
  have w3 := wInt_nonneg 1 d
  have w4 := wInt_nonneg 1 F
  have each : ∀ i : Fin 9, ENNReal.ofReal (ml (ee h) i ^ 2) ≤ ENNReal.ofReal (2 * C₁ + 2 * N ^ 2 * C₂) * (entProd f + D) := by
    intro i
    by_cases hi : i ≤ 4
    · rw [ml_zero (pg_ee H) (fun j hj => ee_orth H j hj) i hi]; simp
    · have hi5 : 5 ≤ i := by revert hi; fin_cases i <;> decide
      have b := hψ i hi5
      have mψ := (pg_pp i).1
      have b0 : ∀ v, |pp i v| ≤ Ψ * ang v ^ (0 : ℝ) := fun v => by rw [Real.rpow_zero, mul_one]; exact b v
      have m0 : (0 : ℝ) + 1 < p - 3 := by linarith
      have eF : (fun v => F v + d v) = f := by funext v; simp only [hd]; ring
      have a1 := collB_add_left bF bd bf le_rfl m0 hΨ.le mψ b0
      have a2 := collB_add_left bF bd bF le_rfl m0 hΨ.le mψ b0
      have a3 := collB_add_left bF bd bd le_rfl m0 hΨ.le mψ b0
      rw [eF] at a1 a2 a3
      have s1 := collB_symm (pp i) F f
      have s2 := collB_symm (pp i) d f
      have s3 := collB_symm (pp i) d F
      have e1 : ml (ee h) i = collB (pp i) F F := by
        rw [← collB_self]
        unfold ml
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only
        rw [← sM_ee H v]; ring
      have e2 : collB (pp i) F F = collB (pp i) f f - (2 * collB (pp i) F d + collB (pp i) d d) := by linarith
      have b1 := abs_collB_le bF bd le_rfl m0 hΨ.le mψ b0
      have b2 := abs_collB_le bd bd le_rfl m0 hΨ.le mψ b0
      rw [zero_add] at b1 b2
      have b3 : |2 * collB (pp i) F d + collB (pp i) d d| ≤ N * wInt 1 d := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
        calc _ ≤ 2 * (4 * Ψ * (wInt 1 F * wInt 1 d)) + 4 * Ψ * (wInt 1 d * wInt 1 d) := by gcongr
          _ = 4 * Ψ * (2 * wInt 1 F + wInt 1 d) * wInt 1 d := by ring
          _ ≤ 4 * Ψ * (2 * (K * J) + (W + K) * J) * wInt 1 d := by gcongr
          _ = _ := by rw [hN]; ring
      have b4 : (2 * collB (pp i) F d + collB (pp i) d d) ^ 2 ≤ N ^ 2 * wInt 1 d ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b3 2
      have b5 : ml (ee h) i ^ 2 ≤ 2 * collB (pp i) f f ^ 2 + 2 * N ^ 2 * wInt 1 d ^ 2 := by
        rw [e1, e2]
        nlinarith [sq_nonneg (collB (pp i) f f + (2 * collB (pp i) F d + collB (pp i) d d))]
      have c1 := h1 f (pp i) hf mψ b
      rw [collB_self] at c1
      have c2 := h2 _ d bd
      refine (ENNReal.ofReal_le_ofReal b5).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
      calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C₁ * entProd f) + ENNReal.ofReal (2 * N ^ 2) * (ENNReal.ofReal C₂ * D) := by gcongr
        _ = ENNReal.ofReal (2 * C₁) * entProd f + ENNReal.ofReal (2 * N ^ 2 * C₂) * D := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 * C₁ + 2 * N ^ 2 * C₂) * entProd f + ENNReal.ofReal (2 * C₁ + 2 * N ^ 2 * C₂) * D := by
          gcongr
          · have : 0 ≤ 2 * N ^ 2 * C₂ := by positivity
            linarith
          · linarith
        _ = _ := by rw [mul_add]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine (Finset.sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
  have e9 : ENNReal.ofReal (9 * (2 * C₁ + 2 * N ^ 2 * C₂)) = 9 * ENNReal.ofReal (2 * C₁ + 2 * N ^ 2 * C₂) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e9, Nat.cast_ofNat, mul_assoc 9]

/-- The moments of the collision term, integrated over `x`. -/
theorem ent_x {p : ℝ} (hp : 6 < p) : ∃ C > (0 : ℝ), ∀ (f d : Phase → ℝ) (u : ℝ → Vec3 → ℝ), Measurable f → (∀ z, 0 ≤ f z) →
    phaseNorm p (fun z => f z - eqGas 1 0 1 z) ≤ ENNReal.ofReal 1 → Pm u → (∀ x, Dc 1 (u x)) →
    (∀ᵐ z : Phase, f z - eqGas 1 0 1 z = d z + sM z.2 * u z.1 z.2) →
    ENNReal.ofReal (∫ x, ∑ i, ml (ee (u x)) i ^ 2) ≤ ENNReal.ofReal C * ((∫⁻ x : ℝ, entProd fun v => f (x, v)) +
      ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * d z ^ 2)) := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound p 1 1 0 (by linarith) one_pos one_pos
  obtain ⟨C, hC, h⟩ := ent_v hp (W := K + 1) (by positivity)
  refine ⟨C, hC, fun f d u mf f0 hn mu bu he => ?_⟩
  have adm : ∀ᵐ x : ℝ, VelAdm p (K + 1) fun v => f (x, v) := by
    have h1 := PacketAux.phase_bound_ae zero_le_one hn
    rw [Measure.volume_eq_prod] at h1
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
    refine ⟨mf.comp measurable_prodMk_left, fun v => f0 _, ?_⟩
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hx] with v hv
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hb v
    have h3 := Real.rpow_pos_of_pos (ang_pos v) p
    have h4 := maxwellian_pos one_pos one_pos (0 : Vec3) v
    have h5 : |f (x, v)| ≤ |f (x, v) - eqGas 1 0 1 (x, v)| + maxwellian 1 0 1 v := by
      have : f (x, v) = (f (x, v) - eqGas 1 0 1 (x, v)) + maxwellian 1 0 1 v := by unfold eqGas; ring
      calc _ = |(f (x, v) - eqGas 1 0 1 (x, v)) + maxwellian 1 0 1 v| := by rw [← this]
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_pos h4])
    calc _ ≤ ang v ^ p * (|f (x, v) - eqGas 1 0 1 (x, v)| + maxwellian 1 0 1 v) := by gcongr
      _ = ang v ^ p * |f (x, v) - eqGas 1 0 1 (x, v)| + ang v ^ p * maxwellian 1 0 1 v := by ring
      _ ≤ _ := by linarith
  have hgg : Measurable fun z : Phase => f z - gg (u z.1) z.2 := by
    have m1 : Measurable fun z : Phase => sM z.2 * u z.1 z.2 := (measurable_sM.comp measurable_snd).mul mu
    exact mf.sub ((CorrAux.continuous_stdGas.measurable.comp measurable_snd).add m1)
  have ha : Measurable fun z : Phase => ang z.2 ^ (p + 3) := (measurable_ang.comp measurable_snd).pow_const _
  have eD : ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * d z ^ 2) =
      ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (p + 3) * (f (x, v) - gg (u x) v) ^ 2) := by
    have m2 : Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ (p + 3) * (f z - gg (u z.1) z.2) ^ 2) :=
      (ha.mul (hgg.pow_const 2)).ennreal_ofReal
    have e1 : ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * d z ^ 2) =
        ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 3) * (f z - gg (u z.1) z.2) ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [he] with z hz
      have : d z = f z - gg (u z.1) z.2 := by
        unfold gg
        have : eqGas 1 0 1 z = stdGas z.2 := rfl
        rw [this] at hz
        linarith
      rw [this]
    rw [e1, Measure.volume_eq_prod, lintegral_prod _ m2.aemeasurable]
  have m3 : Measurable fun x : ℝ => ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (p + 3) * (f (x, v) - gg (u x) v) ^ 2) :=
    (ha.mul (hgg.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  rw [eD, ← lintegral_add_right _ m3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h6 : ENNReal.ofReal (∫ x, ∑ i, ml (ee (u x)) i ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (∑ i, ml (ee (u x)) i ^ 2) := by
    by_cases hi : Integrable fun x => ∑ i, ml (ee (u x)) i ^ 2
    · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    · rw [integral_undef hi]; simp
  refine h6.trans (lintegral_mono_ae ?_)
  filter_upwards [adm] with x hx
  exact h _ _ hx (bu x)

end DiffusionWaves.FB.EN
