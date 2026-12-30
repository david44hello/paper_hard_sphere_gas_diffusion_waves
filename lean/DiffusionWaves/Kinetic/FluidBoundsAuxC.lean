-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes of a gas near `M`

The part `k` that is not a local Maxwellian is bounded by `𝓛 h + Γ(h, h)`, and the fluxes are, up to small errors, the pairing of this
function with the four solutions `χ`.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The function `𝓛 h + Γ(h, h)`. -/
noncomputable def ee (h : Vec3 → ℝ) (v : Vec3) : ℝ := Lop h v + Gam h h v

/-- `Γ` in the space with the weight `⟨v⟩^{-1}`. -/
lemma Gam_ni : ∃ C > (0 : ℝ), ∀ (A : ℝ) (h₁ h₂ : Vec3 → ℝ), Dc A h₁ → Measurable h₂ →
    ni (Gam h₁ h₂) ≤ ENNReal.ofReal (C * A ^ 2) * nn 1 h₂ := by
  obtain ⟨C, hC, h⟩ := Gam_sq 0 (by norm_num)
  exact ⟨C, hC, fun A h₁ h₂ H₁ m₂ => h A h₁ h₂ H₁ m₂⟩

/-- The rest `2 Γ(m, k) + Γ(k, k)`. -/
noncomputable def rr (m k : Vec3 → ℝ) (v : Vec3) : ℝ := 2 * Gam m k v + Gam k k v

lemma rr_ni : ∃ C > (0 : ℝ), ∀ (A : ℝ) (m k : Vec3 → ℝ), Dc A m → Dc A k → ni (rr m k) ≤ ENNReal.ofReal (C * A ^ 2) * nn 1 k := by
  obtain ⟨C, hC, h⟩ := Gam_ni
  refine ⟨10 * C, by positivity, fun A m k hm hk => ?_⟩
  have h1 := h A m k hm hk.meas
  have h2 := h A k k hk hk.meas
  have m1 := (measurable_Gam hm.meas hk.meas).const_mul 2
  have m2 := measurable_Gam hk.meas hk.meas
  have h3 := ni_add m1 m2
  have h4 := ni_smul 2 (Gam m k)
  calc ni (rr m k) ≤ 2 * ni (fun v => 2 * Gam m k v) + 2 * ni (Gam k k) := h3
    _ ≤ 2 * (ENNReal.ofReal (2 ^ 2) * (ENNReal.ofReal (C * A ^ 2) * nn 1 k)) + 2 * (ENNReal.ofReal (C * A ^ 2) * nn 1 k) := by
        rw [h4]; gcongr
    _ = ENNReal.ofReal (10 * C * A ^ 2) * nn 1 k := by
        have e1 : ENNReal.ofReal (2 ^ 2) = 4 := by norm_num
        have e2 : ENNReal.ofReal (10 * C * A ^ 2) = 10 * ENNReal.ofReal (C * A ^ 2) := by
          rw [show 10 * C * A ^ 2 = 10 * (C * A ^ 2) by ring, ENNReal.ofReal_mul (p := 10) (by norm_num)]
          norm_num
        rw [e1, e2]
        ring

/-- The spectral gap: an orthogonal `k` is bounded by `𝓛 k`. -/
lemma gap_ni (H : CitedInputs) : ∃ C > (0 : ℝ), ∀ (A : ℝ) (k : Vec3 → ℝ), Dc A k → ∫ v, sM v * k v = 0 →
    (∀ i : Fin 3, ∫ v, sM v * k v * v i = 0) → ∫ v, ‖v‖ ^ 2 * (sM v * k v) = 0 → nn 1 k ≤ ENNReal.ofReal C * ni (Lop k) := by
  obtain ⟨c, hc, hg⟩ := (lem_grad H.carleman H.maxwellians 1 1 0 one_pos one_pos).2
  obtain ⟨cn, hcn, hn⟩ := nu_lower
  obtain ⟨Cn, hCn, hnu⟩ := nu_upper
  obtain ⟨I, hI, hdc⟩ := dc_nn
  refine ⟨(1 / (c * cn)) ^ 2, by positivity, fun A k hk h0 h1 h2 => ?_⟩
  have hs := measurable_sM
  have hgm : Measurable fun v => sM v * k v := hs.mul hk.meas
  have hfin : nn 1 k < ⊤ := (hdc 1 (by norm_num) A k hk).trans_lt ENNReal.ofReal_lt_top
  have i1 : Integrable fun v => ang v * k v ^ 2 := by
    refine ⟨(measurable_ang.mul (hk.meas.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
    have := hfin
    unfold nn at this
    simpa only [pow_one] using this
  have e1 : ∀ v, nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v = nu stdGas v * k v ^ 2 := by
    intro v
    have h3 := sM_sq v
    have h4 := (sM_pos v).ne'
    change nu stdGas v * (sM v * k v) ^ 2 / stdGas v = _
    rw [← h3]
    field_simp
  have i2 : Integrable fun v => nu stdGas v * k v ^ 2 := by
    refine (i1.const_mul Cn).mono' (LinInv.measurable_nu.mul (hk.meas.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have := LinInv.nu_pos v
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    exact hnu v
  have i3 : Integrable fun v => (sM v * k v) • v := by
    refine ((hk.pg.mul (pg_co 0)).int.norm.add ((hk.pg.mul (pg_co 1)).int.norm.add (hk.pg.mul (pg_co 2)).int.norm)).mono'
      (hgm.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul]
    have hle : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [norm_sq_vec3]
      have a0 := abs_nonneg (v 0)
      have a1 := abs_nonneg (v 1)
      have a2 := abs_nonneg (v 2)
      rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
      nlinarith [mul_nonneg a0 a1, mul_nonneg a0 a2, mul_nonneg a1 a2]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    calc _ ≤ |sM v| * |k v| * (|v 0| + |v 1| + |v 2|) := by gcongr
      _ = _ := by ring
  have hG := hg (fun v => sM v * k v) hgm (by
      change Integrable fun v => nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v
      simp only [e1]; exact i2) h0 (momentum_zero i3 h1) h2
  have e2 : ∀ v, linOpL (maxwellian 1 0 1) (fun v => sM v * k v) v * (sM v * k v) / maxwellian 1 0 1 v = k v * Lop k v := by
    intro v
    have h3 := sM_sq v
    have h4 := (sM_pos v).ne'
    have h5 := LinInv.Qplus_symm stdGas (fun v => sM v * k v) v
    change linOpL stdGas (fun v => sM v * k v) v * (sM v * k v) / stdGas v = _
    unfold linOpL linOpK Lop Qbilin
    rw [h5, ← h3]
    field_simp
    ring
  change c * (∫ v, nu (maxwellian 1 0 1) v * (sM v * k v) ^ 2 / maxwellian 1 0 1 v) ≤
    -(∫ v, linOpL (maxwellian 1 0 1) (fun v => sM v * k v) v * (sM v * k v) / maxwellian 1 0 1 v) at hG
  simp only [e1, e2] at hG
  set a := ∫ v, ang v * k v ^ 2 with ha
  have ha0 : 0 ≤ a := integral_nonneg fun v => by have := ang_pos v; positivity
  have ea : nn 1 k = ENNReal.ofReal a := by
    rw [ha, ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun v => by have := ang_pos v; positivity)]
    unfold nn
    simp only [pow_one]
  have g1 : cn * a ≤ ∫ v, nu stdGas v * k v ^ 2 := by
    rw [ha, ← integral_const_mul]
    refine integral_mono (i1.const_mul cn) i2 fun v => ?_
    simp only
    rw [← mul_assoc]
    gcongr
    exact hn v
  have g2 : (c * cn * a) ^ 2 ≤ (∫ v, k v * Lop k v) ^ 2 := by
    rw [← neg_sq (∫ v, k v * Lop k v)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ = c * (cn * a) := by ring
      _ ≤ _ := by gcongr
      _ ≤ _ := hG
  have g3 := (ENNReal.ofReal_le_ofReal g2).trans (csW hk.meas (measurable_Lop hk.meas))
  rw [ea] at g3 ⊢
  rcases ha0.eq_or_lt with h | h
  · rw [← h]; simp
  · by_cases ht : ni (Lop k) = ⊤
    · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
    · rw [← ENNReal.ofReal_toReal ht] at g3 ⊢
      set E := (ni (Lop k)).toReal
      have hE : 0 ≤ E := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_mul ha0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at g3
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (c * cn) ^ 2 * a ≤ E := by
        refine le_of_mul_le_mul_left ?_ h
        nlinarith
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith

/-- An absorbed error: `𝓛 k` can be replaced by `𝓛 k + 2 Γ(m, k) + Γ(k, k)` for small `m` and `k`. -/
lemma k_bound (H : CitedInputs) : ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (A : ℝ) (m k : Vec3 → ℝ), A ≤ ε → Dc A m → Dc A k →
    ∫ v, sM v * k v = 0 → (∀ i : Fin 3, ∫ v, sM v * k v * v i = 0) → ∫ v, ‖v‖ ^ 2 * (sM v * k v) = 0 →
      nn 1 k ≤ ENNReal.ofReal C * ni fun v => Lop k v + rr m k v := by
  obtain ⟨C, hC, hg⟩ := gap_ni H
  obtain ⟨R, hR, hr⟩ := rr_ni
  obtain ⟨I, hI, hdc⟩ := dc_nn
  refine ⟨4 * C, by positivity, min 1 (1 / (4 * C * R)), by positivity, fun A m k hA hm hk h0 h1 h2 => ?_⟩
  have hA0 := hm.nonneg
  have hA1 : A ≤ 1 := hA.trans (min_le_left _ _)
  have hA2 : 4 * C * R * A ^ 2 ≤ 1 := by
    have : A ≤ 1 / (4 * C * R) := hA.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg hA0 (by positivity : 0 ≤ 4 * C * R)]
  have hfin : nn 1 k < ⊤ := (hdc 1 (by norm_num) A k hk).trans_lt ENNReal.ofReal_lt_top
  have mr : Measurable (rr m k) := ((measurable_Gam hm.meas hk.meas).const_mul 2).add (measurable_Gam hk.meas hk.meas)
  have mL := measurable_Lop hk.meas
  set E := ni fun v => Lop k v + rr m k v with hE
  have s1 : ni (Lop k) ≤ 2 * E + 2 * ni (rr m k) := by
    have := ni_add (f := fun v => Lop k v + rr m k v) (g := fun v => (-1) * rr m k v) (mL.add mr) (mr.const_mul _)
    rw [ni_smul] at this
    simpa using this
  have s2 := (hg A k hk h0 h1 h2).trans (mul_le_mul_right (s1.trans (add_le_add le_rfl (mul_le_mul_right (hr A m k hm hk) 2))) _)
  have ht2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have s3 : ENNReal.ofReal C * (2 * E + 2 * (ENNReal.ofReal (R * A ^ 2) * nn 1 k)) =
      ENNReal.ofReal (2 * C) * E + ENNReal.ofReal (2 * C * R * A ^ 2) * nn 1 k := by
    rw [ht2, show 2 * C * R * A ^ 2 = C * (2 * (R * A ^ 2)) by ring, show 2 * C = C * 2 by ring, ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul two_pos.le]
    ring
  rw [s3] at s2
  by_cases hEt : E = ⊤
  · rw [hEt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal hEt] at s2 ⊢
  set a := (nn 1 k).toReal
  set e := E.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at s2
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 2 * C * R * A ^ 2 * a ≤ 1 / 2 * a := by gcongr; linarith
  linarith

/-! ### The splitting into a local Maxwellian and a rest -/

/-- The gas `M + M^{1/2} h`. -/
noncomputable def gg (h : Vec3 → ℝ) (v : Vec3) : ℝ := stdGas v + sM v * h v

lemma std_pbd (q : ℕ) : ∃ K, PBd (q : ℝ) K stdGas := by
  obtain ⟨K, -, h⟩ := maxwellian_weighted_bound (q : ℝ) 1 1 0 (by positivity) one_pos one_pos
  refine ⟨K, CorrAux.continuous_stdGas.measurable, Eventually.of_forall fun v => ?_⟩
  rw [abs_of_pos (CorrAux.stdGas_pos v), Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) _), mul_comm]
  exact h v

lemma sMh_pbd (q : ℕ) {h : Vec3 → ℝ} (H : Pg 0 h) : ∃ K, PBd (q : ℝ) K fun v => sM v * h v := by
  obtain ⟨hm, B, hB⟩ := H
  obtain ⟨S, hS, hs⟩ := sM_bd q
  have hB0 : 0 ≤ B := by have := (abs_nonneg _).trans (hB 0); simpa using this
  refine ⟨S * B, measurable_sM.mul hm, Eventually.of_forall fun v => ?_⟩
  have h1 := hB v
  rw [pow_zero, mul_one] at h1
  have h2 := sM_pos v
  have h3 := pow_pos (ang_pos v) q
  rw [abs_mul, abs_of_pos h2, Real.rpow_neg (ang_pos v).le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h3]
  calc _ ≤ sM v * B * ang v ^ q := by gcongr
    _ = ang v ^ q * sM v * B := by ring
    _ ≤ _ := by gcongr; exact hs v

lemma gg_pbd (q : ℕ) {h : Vec3 → ℝ} (H : Pg 0 h) : ∃ K, PBd (q : ℝ) K (gg h) := by
  obtain ⟨K, hK⟩ := std_pbd q
  obtain ⟨K', hK'⟩ := sMh_pbd q H
  exact ⟨_, hK.add hK'⟩

lemma std_mom (j : Fin 9) : mF stdGas j = ![1, 0, 0, 0, 3, 0, 0, 0, 0] j := by
  have h0 := avg_one
  have h2 := avg_sq
  have hc := avg_coord
  have hcc := avg_coord2
  obtain ⟨o₁, o₄⟩ := orth_zeta
  fin_cases j
  · exact h0
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact h2
  · exact (orth_iff.mp o₁).1
  · have : avg (fun v => v 0 * v 1) = 0 := by simpa using hcc 0 1
    exact this
  · have : avg (fun v => v 0 * v 2) = 0 := by simpa using hcc 0 2
    exact this
  · exact (orth_iff.mp o₄).1

lemma gg_mom {h : Vec3 → ℝ} (H : Pg 0 h) (j : Fin 9) : mF (gg h) j = ![1, 0, 0, 0, 3, 0, 0, 0, 0] j + mg h j := by
  obtain ⟨K, hK⟩ := std_pbd 7
  rw [← std_mom]
  unfold mF mg
  have i2 := ((pg_phi j).mul H).int
  rw [← integral_add (mF_int hK (by norm_num) j) i2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [gg]
  ring

lemma mg_le : ∃ C ≥ (1 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → ∀ j, |mg h j| ≤ C * A := by
  have h0 : 0 ≤ ∫ v, ang v ^ 3 * sM v := integral_nonneg fun v => by have := ang_pos v; have := sM_pos v; positivity
  refine ⟨3 * (∫ v, ang v ^ 3 * sM v) + 1, by linarith, fun A h H j => ?_⟩
  have hA := H.nonneg
  unfold mg
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((sM_int 3).const_mul (3 * A)) (Eventually.of_forall fun v => ?_)).trans ?_
  · have h1 := sM_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
    calc _ ≤ sM v * (3 * ang v ^ 3 * A) := by
          have := ang_pos v
          gcongr
          · exact phi_bd j v
          · exact H.le v
      _ = _ := by ring
  · rw [integral_const_mul]
    nlinarith

/-- The splitting `h = m + k`: here `M + M^{1/2} m` is the local Maxwellian of `M + M^{1/2} h`. -/
lemma split_h (H : CitedInputs) : ∃ C ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), A ≤ ε → Dc A h →
    (‖meanV (gg h)‖ ≤ C * A ∧ (∀ i, |meanV (gg h) i| ≤ C * A) ∧ |tempV (gg h) - 1| ≤ C * A ∧ C * A ≤ 1 ∧ 1 / 2 ≤ dens (gg h) ∧
      1 / 2 ≤ tempV (gg h)) ∧
    ∃ m k : Vec3 → ℝ, Dc (C * A) m ∧ Dc (C * A) k ∧ (∀ v, h v = m v + k v) ∧ (∀ v, sM v * k v = gg h v - locMax (gg h) v) ∧
      (∀ v, ee h v = Lop k v + rr m k v) ∧ nn 1 k ≤ ENNReal.ofReal C * ni (ee h) ∧
      nn 0 m ≤ ENNReal.ofReal (C * (mg h 0 ^ 2 + mg h 1 ^ 2 + mg h 2 ^ 2 + mg h 3 ^ 2 + mg h 4 ^ 2)) := by
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  obtain ⟨Cm, hCm, hmc⟩ := max_close
  obtain ⟨Ck, hCk, εk, hεk, hkb⟩ := k_bound H
  obtain ⟨I, hI, hdc⟩ := dc_nn
  obtain ⟨Ks, hKs, hsd⟩ := dc_sM
  set C : ℝ := 5 * Cg + Cm * Cg + 1 + Ck + I * Cm ^ 2 * 5 with hC
  have hC1 : 1 ≤ C := by nlinarith [mul_pos hCm (by linarith : 0 < Cg), mul_pos hI (pow_pos hCm 2)]
  refine ⟨C, hC1, min (1 / (50 * Cg)) (min (1 / C) (εk / C)), by positivity, fun A h hA H' => ?_⟩
  have hA0 := H'.nonneg
  have hA1 : Cg * A ≤ 1 / 50 := by
    have := hA.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hA2 : C * A ≤ 1 := by
    have := (hA.trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hA3 : C * A ≤ εk := by
    have := (hA.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hCgC : 5 * Cg + Cm * Cg + 1 ≤ C := by nlinarith [mul_pos hI (pow_pos hCm 2)]
  obtain ⟨K, hK⟩ := gg_pbd 7 H'.pg
  -- the moments and the parameters, for each bound of the moments
  have par : ∀ δ : ℝ, δ ≤ 1 / 50 → (∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ δ) → _ := fun δ hδ hj =>
    par_general (F := gg h) (δ := δ) hK (by norm_num) (by linarith)
      (by rw [gg_mom H'.pg]; simpa using hj 0 (by decide)) (by rw [gg_mom H'.pg]; simpa using hj 1 (by decide))
      (by rw [gg_mom H'.pg]; simpa using hj 2 (by decide)) (by rw [gg_mom H'.pg]; simpa using hj 3 (by decide))
      (by rw [gg_mom H'.pg]; simpa using hj 4 (by decide))
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := par (Cg * A) hA1 fun j _ => hmg A h H' j
  have hd0 : 0 < dens (gg h) := by linarith
  have ht0 : 0 < tempV (gg h) := by linarith
  have hCA : 5 * (Cg * A) ≤ C * A := by nlinarith [mul_pos hCm (by linarith : 0 < Cg), mul_pos hI (pow_pos hCm 2)]
  refine ⟨⟨by nlinarith [norm_nonneg (meanV (gg h))], fun i => (p2 i).trans (by nlinarith), by linarith, hA2, p5, p7⟩, ?_⟩
  set m : Vec3 → ℝ := fun v => (locMax (gg h) v - stdGas v) / sM v with hm
  have mdc : ∀ δ : ℝ, δ ≤ 1 / 50 → (∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ δ) → Dc (Cm * δ) m := by
    intro δ hδ hj
    obtain ⟨q1, q2, q3, q4, -⟩ := par δ hδ hj
    refine ⟨((measurable_maxwellian _ _ _).sub CorrAux.continuous_stdGas.measurable).div measurable_sM, fun v => ?_⟩
    have hs := sM_pos v
    simp only [hm]
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact hmc _ _ δ _ hδ q1 q3 q4 v
  have m1 := mdc (Cg * A) hA1 fun j _ => hmg A h H' j
  have m2 : Dc (C * A) m := m1.mono (by nlinarith [mul_nonneg hA0 (by linarith : 0 ≤ Cg)])
  set k : Vec3 → ℝ := fun v => h v - m v with hk
  have k1 : Dc (C * A) k := (H'.sub m1).mono (by nlinarith [mul_nonneg hA0 (by linarith : 0 ≤ Cg)])
  have ek : ∀ v, sM v * k v = gg h v - locMax (gg h) v := fun v => by
    have hs := (sM_pos v).ne'
    simp only [hk, hm, gg]
    field_simp
    ring
  -- the equation for `k`
  have hsm : ∀ v, sM v * (sM v + m v) = locMax (gg h) v := fun v => by
    have hs := (sM_pos v).ne'
    simp only [hm]
    rw [mul_add, sM_sq]
    field_simp
    ring
  have z1 : ∀ v, Gam sM sM v = 0 := fun v => by
    unfold Gam
    have e : (fun w => sM w * sM w) = stdGas := funext sM_sq
    rw [e, show Qbilin stdGas stdGas v = Q stdGas v by unfold Qbilin Q; ring]
    unfold stdGas
    rw [Q_maxwellian_eq_zero, mul_zero]
  have z2 : ∀ v, Gam (fun w => sM w + m w) (fun w => sM w + m w) v = 0 := fun v => by
    unfold Gam
    have e : (fun w => sM w * (sM w + m w)) = locMax (gg h) := funext hsm
    rw [e, show Qbilin (locMax (gg h)) (locMax (gg h)) v = Q (locMax (gg h)) v by unfold Qbilin Q; ring]
    unfold locMax
    rw [Q_maxwellian_eq_zero, mul_zero]
  have eq : ∀ v, ee h v = Lop k v + rr m k v := by
    intro v
    have a1 := Gam_square hsd H' v
    have a2 := Gam_square (hsd.add m2) k1 v
    have a3 := Gam_add_left hsd m2 k1 v
    have e : (fun w => sM w + m w + k w) = fun w => sM w + h w := by funext w; simp only [hk]; ring
    rw [e, a1, z1, z2, a3] at a2
    unfold ee rr
    rw [Lop_eq, Lop_eq]
    linarith
  -- the orthogonality
  obtain ⟨K₂, hK₂⟩ := locMax_pbd hd0 ht0
  have o0 : ∫ v, sM v * k v = 0 := by
    simp only [ek]
    rw [integral_sub (hK.integrable_self (by norm_num)) (hK₂.integrable_self (by norm_num))]
    unfold locMax
    rw [integral_maxwellian ht0]
    exact sub_self _
  have o1 : ∀ i : Fin 3, ∫ v, sM v * k v * v i = 0 := by
    intro i
    simp only [ek, sub_mul]
    rw [integral_sub (hK.integrable_apply (by norm_num) i) (hK₂.integrable_apply (by norm_num) i),
      integral_apply_eq hK (by norm_num) hd0.ne', ← integral_smul_apply (hK₂.integrable_smul (by norm_num))]
    unfold locMax
    rw [integral_maxwellian_smul ht0]
    simp
  have o2 : ∫ v, ‖v‖ ^ 2 * (sM v * k v) = 0 := by
    have hdl : dens (locMax (gg h)) = dens (gg h) := integral_maxwellian ht0 _
    have hml : meanV (locMax (gg h)) = meanV (gg h) := by
      unfold meanV
      rw [hdl]
      unfold locMax
      rw [integral_maxwellian_smul ht0, smul_smul, inv_mul_cancel₀ hd0.ne', one_smul]
      rfl
    have htl : 3 * dens (gg h) * tempV (locMax (gg h)) = 3 * dens (gg h) * tempV (gg h) := by
      have := integral_sub_sq_eq (g := locMax (gg h)) (by rw [hdl]; exact hd0.ne')
      rw [hdl, hml] at this
      rw [← this, ← integral_maxwellian_norm_sub_sq (ρ := dens (gg h)) ht0 (meanV (gg h))]
      exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
    have t1 := mF_temp hK (by norm_num) hd0.ne'
    have t2 := mF_temp hK₂ (by norm_num) (by rw [hdl]; exact hd0.ne')
    rw [hdl, hml, htl] at t2
    have t3 : mF (gg h) 4 = mF (locMax (gg h)) 4 := by linarith
    simp only [ek, mul_sub]
    have i1 : Integrable fun v => ‖v‖ ^ 2 * gg h v := (hK.integrable_norm_sq (by norm_num)).congr (Eventually.of_forall fun v => mul_comm _ _)
    have i2 : Integrable fun v => ‖v‖ ^ 2 * locMax (gg h) v :=
      (hK₂.integrable_norm_sq (by norm_num)).congr (Eventually.of_forall fun v => mul_comm _ _)
    rw [integral_sub i1 i2, sub_eq_zero]
    simp_rw [mul_comm (‖_‖ ^ 2)]
    exact t3
  refine ⟨m, k, m2, k1, fun v => by simp only [hk]; ring, ek, eq, ?_, ?_⟩
  · have := hkb (C * A) m k hA3 m2 k1 o0 o1 o2
    rw [show (fun v => Lop k v + rr m k v) = ee h from (funext eq).symm] at this
    refine this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    nlinarith [mul_pos hCm (by linarith : 0 < Cg), mul_pos hI (pow_pos hCm 2)]
  · set S := mg h 0 ^ 2 + mg h 1 ^ 2 + mg h 2 ^ 2 + mg h 3 ^ 2 + mg h 4 ^ 2 with hS
    have hS0 : 0 ≤ S := by positivity
    have hj : ∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ Real.sqrt S := by
      intro j hj
      refine Real.abs_le_sqrt ?_
      have h0 := sq_nonneg (mg h 0)
      have h1 := sq_nonneg (mg h 1)
      have h2 := sq_nonneg (mg h 2)
      have h3 := sq_nonneg (mg h 3)
      have h4 := sq_nonneg (mg h 4)
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert hj; revert j; decide
      rcases this with h | h | h | h | h <;> rw [h] <;> linarith
    by_cases hs : Real.sqrt S ≤ 1 / 50
    · refine (hdc 0 (by norm_num) _ m (mdc _ hs hj)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_pow, Real.sq_sqrt hS0]
      have : I * Cm ^ 2 ≤ C := by nlinarith [mul_pos hCm (by linarith : 0 < Cg), mul_pos hI (pow_pos hCm 2)]
      nlinarith
    · have hmax : S ≤ 5 * (Cg * A) ^ 2 := by
        have : ∀ j, mg h j ^ 2 ≤ (Cg * A) ^ 2 := fun j => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmg A h H' j) 2
        linarith [this 0, this 1, this 2, this 3, this 4]
      have h1 : 1 / 50 < Real.sqrt S := not_le.mp hs
      have h2 : (1 / 50 : ℝ) ^ 2 < S := by
        rw [← Real.sq_sqrt hS0]; exact pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
      refine (hdc 0 (by norm_num) _ m m1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : (Cg * A) ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ (by positivity) hA1 2
      have : I * Cm ^ 2 ≤ C := by nlinarith [mul_pos hCm (by linarith : 0 < Cg), mul_pos hI (pow_pos hCm 2)]
      calc _ = I * Cm ^ 2 * (Cg * A) ^ 2 := by ring
        _ ≤ C * S := mul_le_mul this (by linarith) (by positivity) (by linarith)

end DiffusionWaves.FB
