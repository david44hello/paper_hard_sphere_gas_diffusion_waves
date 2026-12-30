-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplitTame

public import DiffusionWaves.Kinetic.Defs

@[expose] public section

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A smooth probability density with small support. -/
lemma exists_mol {ε : ℝ} (hε : 0 < ε) : ∃ φ : ℝ → ℝ, Mol ε φ ∧ Tst φ := by
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨β.normed volume, ⟨β.continuous_normed.measurable, fun y => β.nonneg_normed y, β.integrable_normed, β.integral_normed, fun y hy => ?_⟩,
    β.contDiff_normed, β.hasCompactSupport_normed⟩
  have h1 : y ∉ Function.support (β.normed volume) := by
    rw [β.support_normed_eq]
    intro h2
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at h2
    exact absurd h2 (not_lt.2 hy.le)
  simpa using h1

/-- The bound of the norm at almost every point. -/
lemma ae_wt {p A : ℝ} (hA : 0 ≤ A) {g : Phase → ℝ} (h : phaseNorm p g ≤ ENNReal.ofReal A) : ∀ᵐ z : Phase, |g z| ≤ A * wt p z.2 := by
  have h1 : ∀ᵐ z : Phase, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := ENNReal.ae_le_essSup _
  filter_upwards [h1] with z hz
  have h2 := (ENNReal.ofReal_le_ofReal_iff hA).1 (hz.trans h)
  have h3 := wt_pos p z.2
  calc |g z| = (ang z.2 ^ p * wt p z.2) * |g z| := by rw [wt_cancel, one_mul]
    _ = (ang z.2 ^ p * |g z|) * wt p z.2 := by ring
    _ ≤ A * wt p z.2 := mul_le_mul_of_nonneg_right h2 h3.le

/-- The norm from a bound at every point. -/
lemma norm_of_wt {p A : ℝ} {g : Phase → ℝ} (h : ∀ z, |g z| ≤ A * wt p z.2) : phaseNorm p g ≤ ENNReal.ofReal A := by
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
  have h3 : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
  calc ang z.2 ^ p * |g z| ≤ ang z.2 ^ p * (A * wt p z.2) := mul_le_mul_of_nonneg_left (h z) h3
    _ = A * (ang z.2 ^ p * wt p z.2) := by ring
    _ = A := by rw [wt_cancel, mul_one]

lemma ang_ge_one (v : Vec3) : 1 ≤ ang v := by nlinarith [ang_sq v, ang_pos v, sq_nonneg ‖v‖]

lemma sq_le_ang {q : ℝ} (hq : 0 ≤ q) (v : Vec3) (e : ℝ) : ENNReal.ofReal (e ^ 2) ≤ ENNReal.ofReal (ang v ^ q * e ^ 2) :=
  ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg e) (Real.one_le_rpow (ang_ge_one v) hq))

lemma aE_sq (f : STV → ℝ) (z : STV) : aE f z ^ 2 = ENNReal.ofReal (f z ^ 2) := by
  unfold aE; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The square mean of the rough part in the form of the definition. -/
lemma rough_int {p a b γ M : ℝ} (hM : 0 ≤ M) {d₁ : STV → ℝ} (h : N2 a b γ (rh p) (aE d₁) ≤ ENNReal.ofReal M) :
    (∫⁻ t in Ico a b, ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * roughSq p (fun t z => d₁ (t, z)) t) ≤ ENNReal.ofReal (nu0⁻¹ * M ^ 2) := by
  have hn := nu0_pos
  have h1 : I2 a b (fun z => ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * (rh p z.2.2 * aE d₁ z ^ 2)) ≤ ENNReal.ofReal M ^ 2 := le_sq_of_half h
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hn.le), ENNReal.ofReal_pow hM]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← I2_const ENNReal.ofReal_ne_top]
  unfold I2
  refine lintegral_mono fun t => ?_
  unfold roughSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  dsimp only
  have ha := ang_pos z.2
  suffices key : ENNReal.ofReal (ang z.2 ^ (p + 3) * d₁ (t, z) ^ 2) ≤ ENNReal.ofReal nu0⁻¹ * (rh p z.2 * ENNReal.ofReal (d₁ (t, z) ^ 2)) by
    calc _ ≤ ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * (ENNReal.ofReal nu0⁻¹ * (rh p z.2 * ENNReal.ofReal (d₁ (t, z) ^ 2))) := mul_le_mul_right key _
      _ = _ := by rw [aE_sq]; ring
  unfold rh
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hn.le) (mul_nonneg (nuM_pos _).le (Real.rpow_nonneg ha.le _)))]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have e : ang z.2 ^ (p + 3) = ang z.2 * ang z.2 ^ (p + 2) := by
    rw [show p + 3 = 1 + (p + 2) by ring, Real.rpow_add ha, Real.rpow_one]
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha.le _)
  rw [inv_mul_eq_div, le_div_iff₀ hn, mul_comm]
  exact nu0_ang z.2

/-- The kernel applied to the rough part is square integrable in time and space. -/
lemma kern_fin {p a b l γ B Cb : ℝ} (hp : 0 ≤ p) (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (hl : 0 ≤ l) (hγ : 0 ≤ γ) {k : Vec3 → Vec3 → ℝ} (hk : NK B Cb k)
    {d₁ : STV → ℝ} (hd : Measurable d₁) (h : N2 a b γ (rh p) (aE d₁) ≠ ⊤) : N2 a b (-l) (rn 1) (aE (opR k d₁)) ≠ ⊤ := by
  have hn := nu0_pos
  have hn1 := nu1_pos
  obtain ⟨sb, -, hbox⟩ := box_schur (p := p) hp hB
  have h1 := hbox (np_sq p a b γ) (aE_meas hd)
  have h2 : N2 a b γ (rh' p) (lft (kop (kBx B)) (aE d₁)) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) h1
  have hpt : ∀ z, aE (opR k d₁) z ≤ ENNReal.ofReal Cb * lft (kop (kBx B)) (aE d₁) z := fun z => by
    refine (opR_abs (l := fun v w => ENNReal.ofReal Cb * kBx B v w) (fun v w => ?_) d₁ z).trans (le_of_eq ?_)
    · by_cases hv : ‖v‖ ≤ B
      · by_cases hw : ‖w‖ ≤ B
        · unfold kBx; rw [bx_one hv, bx_one hw, mul_one, mul_one]; exact ENNReal.ofReal_le_ofReal (hk.bdd v w)
        · rw [hk.supp v w (Or.inr (not_le.1 hw)), abs_zero, ENNReal.ofReal_zero]; exact bot_le
      · rw [hk.supp v w (Or.inl (not_le.1 hv)), abs_zero, ENNReal.ofReal_zero]; exact bot_le
    · unfold lft kop
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun w => mul_assoc _ _ _
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := nu1 * Cb)) h2) (half_le ?_)
  rw [← I2_const (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine I2_mono fun z hz => ?_
  have ha := ang_ge_one z.2.2
  have ha0 := ang_pos z.2.2
  have hv := nuM_pos z.2.2
  have h3 : rn 1 z.2.2 ≤ ENNReal.ofReal (nu1 ^ 2) * rh' p z.2.2 := by
    unfold rn rh'
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ang z.2.2 ^ 2 ≤ ang z.2.2 ^ (p + 2) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ha (by push_cast; linarith)
    have h5 : nuM z.2.2 ^ 2 ≤ nu1 ^ 2 * ang z.2.2 ^ (p + 2) := by
      calc _ ≤ (nu1 * ang z.2.2) ^ 2 := pow_le_pow_left₀ hv.le (nuM_le _) 2
        _ = nu1 ^ 2 * ang z.2.2 ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    calc nuM z.2.2 ^ 1 = (nuM z.2.2)⁻¹ * nuM z.2.2 ^ 2 := by field_simp
      _ ≤ (nuM z.2.2)⁻¹ * (nu1 ^ 2 * ang z.2.2 ^ (p + 2)) := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hv.le)
      _ = _ := by ring
  have h6 : ENNReal.ofReal (Real.exp (2 * -l * (z.1 - a))) ≤ ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hz.1)))
  calc _ ≤ ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * ((ENNReal.ofReal (nu1 ^ 2) * rh' p z.2.2) * (ENNReal.ofReal Cb * lft (kop (kBx B)) (aE d₁) z) ^ 2) :=
        mul_le_mul' h6 (mul_le_mul' h3 (pow_le_pow_left' (hpt z) 2))
    _ = _ := by rw [ENNReal.ofReal_mul hn1.le, ENNReal.ofReal_pow hn1.le]; ring

/-- The square mean of the source with the weight `ν`. -/
lemma src_I2 {a b γ p Cs M : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ) (hCs : 0 ≤ Cs) {s d₁ : STV → ℝ} (hsupp : ∀ z : STV, Cs ≤ ‖z.2.2‖ → s z = 0)
    (hsq : ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (s (t, z) ^ 2)) ≤ ENNReal.ofReal Cs * ∫⁻ z : Phase, ENNReal.ofReal (d₁ (t, z) ^ 2))
    (hd : (∫⁻ t in Ico a b, ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * roughSq p (fun t z => d₁ (t, z)) t) ≤ ENNReal.ofReal M) :
    I2 a b (fun z => aE d₁ z ^ 2) ≤ ENNReal.ofReal M ∧ I2 a b (fun z => rn 1 z.2.2 * aE s z ^ 2) ≤ ENNReal.ofReal (nu1 * (1 + Cs) * Cs * M) := by
  have hn1 := nu1_pos
  have h0 : ∀ t ∈ Ico a b, (∫⁻ z : Phase, aE d₁ (t, z) ^ 2) ≤ ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * roughSq p (fun t z => d₁ (t, z)) t := fun t ht => by
    have h1 : (∫⁻ z : Phase, aE d₁ (t, z) ^ 2) ≤ roughSq p (fun t z => d₁ (t, z)) t :=
      lintegral_mono fun z => by rw [aE_sq]; exact sq_le_ang (by linarith) z.2 _
    refine h1.trans (le_mul_of_one_le_left bot_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.2 ht.1)))
  have h1 : I2 a b (fun z => aE d₁ z ^ 2) ≤ ENNReal.ofReal M := (setLIntegral_mono' measurableSet_Ico h0).trans hd
  refine ⟨h1, ?_⟩
  have hc : 0 ≤ nu1 * (1 + Cs) * Cs := by positivity
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← I2_const ENNReal.ofReal_ne_top]
  unfold I2
  refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (nu1 * (1 + Cs)) * ENNReal.ofReal (s (t, z) ^ 2) := lintegral_mono fun z => by
        change rn 1 z.2 * aE s (t, z) ^ 2 ≤ _
        rw [aE_sq]
        by_cases hz : Cs ≤ ‖z.2‖
        · rw [hsupp (t, z) hz]; simp
        · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [pow_one]
          exact (nuM_le _).trans (mul_le_mul_of_nonneg_left (ang_le_box (not_le.1 hz).le) hn1.le)
    _ = ENNReal.ofReal (nu1 * (1 + Cs)) * ∫⁻ z : Phase, ENNReal.ofReal (s (t, z) ^ 2) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (nu1 * (1 + Cs)) * (ENNReal.ofReal Cs * ∫⁻ z : Phase, ENNReal.ofReal (d₁ (t, z) ^ 2)) := mul_le_mul_right (hsq t ht) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        simp only [aE_sq]

end DiffusionWaves.SplitAux
