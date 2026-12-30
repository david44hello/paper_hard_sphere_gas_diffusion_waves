-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxF

import Mathlib.Tactic

@[expose] public section

/-!
# The part of a gas that is not a local Maxwellian

For `F = M + M^{1/2} h` with a small `h` the difference to the local Maxwellian is bounded by `𝓛 h + Γ(h, h)`.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### Inequalities for `L²` norms -/

/-- `∫ ⟨v⟩^{-1} h² dv`. -/
noncomputable def ni (h : Vec3 → ℝ) : ℝ≥0∞ := nn 1 fun v => h v / ang v

lemma ofReal_add_sq (x y : ℝ) : ENNReal.ofReal ((x + y) ^ 2) ≤ 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - y)])

lemma nn_meas {m : ℕ} {f : Vec3 → ℝ} (hf : Measurable f) : Measurable fun v => ENNReal.ofReal (ang v ^ m * f v ^ 2) := by
  have := measurable_ang
  fun_prop

lemma nn_add (m : ℕ) {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    nn m (fun v => f v + g v) ≤ 2 * nn m f + 2 * nn m g := by
  unfold nn
  rw [← lintegral_const_mul _ (nn_meas hf), ← lintegral_const_mul _ (nn_meas hg), ← lintegral_add_left ((nn_meas hf).const_mul _)]
  refine lintegral_mono fun v => ?_
  have hv := (pow_pos (ang_pos v) m).le
  simp only [ENNReal.ofReal_mul hv]
  calc _ ≤ ENNReal.ofReal (ang v ^ m) * (2 * ENNReal.ofReal (f v ^ 2) + 2 * ENNReal.ofReal (g v ^ 2)) := by
        gcongr; exact ofReal_add_sq _ _
    _ = _ := by ring

lemma nn_mono {m n : ℕ} (hmn : m ≤ n) (f : Vec3 → ℝ) : nn m f ≤ nn n f := by
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have := pow_le_pow_right₀ (one_le_ang v) hmn
  gcongr

lemma nn_le {m : ℕ} {f g : Vec3 → ℝ} (h : ∀ v, |f v| ≤ |g v|) : nn m f ≤ nn m g := by
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h v) 2
  rw [sq_abs, sq_abs] at h1
  have := (pow_pos (ang_pos v) m).le
  gcongr

lemma nn_smul (m : ℕ) (c : ℝ) (f : Vec3 → ℝ) : nn m (fun v => c * f v) = ENNReal.ofReal (c ^ 2) * nn m f := by
  unfold nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

lemma ni_add {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g) : ni (fun v => f v + g v) ≤ 2 * ni f + 2 * ni g := by
  unfold ni
  have := nn_add 1 (f := fun v => f v / ang v) (g := fun v => g v / ang v) (hf.div measurable_ang) (hg.div measurable_ang)
  refine le_trans (le_of_eq ?_) this
  congr 1
  funext v
  ring

lemma ni_smul (c : ℝ) (f : Vec3 → ℝ) : ni (fun v => c * f v) = ENNReal.ofReal (c ^ 2) * ni f := by
  unfold ni
  rw [← nn_smul]
  simp only [mul_div_assoc]

lemma ni_le (f : Vec3 → ℝ) : ni f ≤ nn 0 f := by
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h0 := ang_pos v
  have h1 := one_le_ang v
  have e : ang v ^ 1 * (f v / ang v) ^ 2 = f v ^ 2 / ang v := by field_simp
  rw [e, pow_zero, one_mul]
  exact div_le_self (sq_nonneg _) h1

/-- The Cauchy-Schwarz inequality. -/
lemma csL {φ ψ : Vec3 → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ENNReal.ofReal ((∫ v, φ v * ψ v) ^ 2) ≤ nn 0 φ * nn 0 ψ := by
  rw [ofReal_sq_abs]
  refine (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
  have h := lintegral_mul_sq_le (μ := (volume : Measure Vec3)) (a := fun v => ‖φ v‖ₑ) (b := fun v => ‖ψ v‖ₑ)
    hφ.eNorm.aemeasurable hψ.eNorm.aemeasurable
  simp only [← eNorm_mul, ← ofReal_sq_abs] at h
  unfold nn
  simpa only [pow_zero, one_mul] using h

/-- The Cauchy-Schwarz inequality with the weights `⟨v⟩` and `⟨v⟩^{-1}`. -/
lemma csW {φ ψ : Vec3 → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ENNReal.ofReal ((∫ v, φ v * ψ v) ^ 2) ≤ nn 1 φ * ni ψ := by
  have ha := measurable_ang
  have h := csL (φ := fun v => Real.sqrt (ang v) * φ v) (ψ := fun v => Real.sqrt (ang v) * (ψ v / ang v)) (by fun_prop) (by fun_prop)
  have e : (fun v => Real.sqrt (ang v) * φ v * (Real.sqrt (ang v) * (ψ v / ang v))) = fun v => φ v * ψ v := by
    funext v
    have h0 := ang_pos v
    have h1 := Real.mul_self_sqrt h0.le
    calc _ = (Real.sqrt (ang v) * Real.sqrt (ang v)) * (φ v * (ψ v / ang v)) := by ring
      _ = _ := by rw [h1]; field_simp
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  · refine lintegral_congr fun v => ?_
    rw [mul_pow, Real.sq_sqrt (ang_pos v).le, pow_zero, pow_one, one_mul]
  · refine lintegral_congr fun v => ?_
    rw [mul_pow, Real.sq_sqrt (ang_pos v).le, pow_zero, pow_one, one_mul]

lemma dc_nn : ∃ I > (0 : ℝ), ∀ (m : ℕ), m ≤ 4 → ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → nn m h ≤ ENNReal.ofReal (I * A ^ 2) := by
  have hI := int_ang_inv (k := 4) le_rfl
  have hI0 : 0 ≤ ∫ v : Vec3, (ang v ^ 4)⁻¹ := integral_nonneg fun v => by have := ang_pos v; positivity
  refine ⟨(∫ v : Vec3, (ang v ^ 4)⁻¹) + 1, by positivity, fun m hm A h H => ?_⟩
  have h1 : nn m h ≤ ∫⁻ v : Vec3, ENNReal.ofReal (A ^ 2 * (ang v ^ 4)⁻¹) := by
    refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    have h0 := ang_pos v
    have b3 : h v ^ 2 ≤ A ^ 2 * ((ang v ^ 4)⁻¹) ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H.bd v) 2
    have h4 : ang v ^ m ≤ ang v ^ 4 := pow_le_pow_right₀ (one_le_ang v) hm
    calc _ ≤ ang v ^ 4 * (A ^ 2 * ((ang v ^ 4)⁻¹) ^ 2) := by gcongr
      _ = _ := by field_simp
  refine h1.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (Eventually.of_forall fun v => by
    have := ang_pos v
    positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg A])

/-! ### Functions of polynomial growth -/

/-- `f` is measurable and `|f| ≤ K ⟨v⟩^k` for some `K`. -/
def Pg (k : ℕ) (f : Vec3 → ℝ) : Prop := Measurable f ∧ ∃ K : ℝ, ∀ v, |f v| ≤ K * ang v ^ k

lemma Pg.up {k l : ℕ} {f : Vec3 → ℝ} (h : Pg k f) (hkl : k ≤ l) : Pg l f := by
  obtain ⟨hm, K, hK⟩ := h
  refine ⟨hm, |K|, fun v => (hK v).trans ?_⟩
  have h1 := pow_le_pow_right₀ (one_le_ang v) hkl
  have h0 := (pow_pos (ang_pos v) k).le
  calc _ ≤ |K| * ang v ^ k := by gcongr; exact le_abs_self K
    _ ≤ _ := by gcongr

lemma Pg.add {k : ℕ} {f g : Vec3 → ℝ} (h : Pg k f) (h' : Pg k g) : Pg k fun v => f v + g v := by
  obtain ⟨hm, K, hK⟩ := h
  obtain ⟨hm', K', hK'⟩ := h'
  exact ⟨hm.add hm', K + K', fun v => (abs_add_le _ _).trans ((add_le_add (hK v) (hK' v)).trans (le_of_eq (by ring)))⟩

lemma Pg.mul {k l : ℕ} {f g : Vec3 → ℝ} (h : Pg k f) (h' : Pg l g) : Pg (k + l) fun v => f v * g v := by
  obtain ⟨hm, K, hK⟩ := h
  obtain ⟨hm', K', hK'⟩ := h'
  refine ⟨hm.mul hm', K * K', fun v => ?_⟩
  rw [abs_mul, pow_add]
  exact (mul_le_mul (hK v) (hK' v) (abs_nonneg _) ((abs_nonneg _).trans (hK v))).trans (le_of_eq (by ring))

lemma Pg.const (c : ℝ) : Pg 0 fun _ => c := ⟨measurable_const, |c|, fun v => by simp⟩

lemma Pg.smul {k : ℕ} {f : Vec3 → ℝ} (h : Pg k f) (c : ℝ) : Pg k fun v => c * f v := by
  simpa using (Pg.const c).mul h

lemma Pg.neg {k : ℕ} {f : Vec3 → ℝ} (h : Pg k f) : Pg k fun v => -f v := by simpa using h.smul (-1)

lemma Pg.sub {k : ℕ} {f g : Vec3 → ℝ} (h : Pg k f) (h' : Pg k g) : Pg k fun v => f v - g v := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Pg.int {k : ℕ} {f : Vec3 → ℝ} (h : Pg k f) : Integrable fun v => sM v * f v := by
  obtain ⟨hm, K, hK⟩ := h
  exact sM_mul_int hm hK

lemma Dc.pg {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) : Pg 0 h := ⟨H.meas, A, fun v => by simpa using H.le v⟩

lemma pg_phi (k : Fin 9) : Pg 3 (phi k) := ⟨phi_meas k, 3, phi_bd k⟩

lemma pg_co (i : Fin 3) : Pg 1 fun v : Vec3 => v i := ⟨measurable_coord i, 1, fun v => by simpa using co_le v i⟩

lemma pg_sM : Pg 0 sM := by
  obtain ⟨K, hK, h⟩ := dc_sM
  exact h.pg

/-- `M^{1/2}` times a function of polynomial growth is in every weighted `L²` space. -/
lemma Pg.nn {k : ℕ} {f : Vec3 → ℝ} (h : Pg k f) (m : ℕ) : FB.nn m (fun v => sM v * f v) < ⊤ := by
  obtain ⟨hm, K, hK⟩ := h
  obtain ⟨S, hS, hs⟩ := sM_bd 0
  simp only [pow_zero, one_mul] at hs
  have hi := (sM_int (m + 2 * k)).const_mul (S * K ^ 2)
  refine lt_of_le_of_lt (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (?_ : _ ≤ S * K ^ 2 * (ang v ^ (m + 2 * k) * sM v))) ?_
  · have h0 := ang_pos v
    have h1 := sM_pos v
    have h2 : f v ^ 2 ≤ K ^ 2 * (ang v ^ k) ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK v) 2
    calc _ = ang v ^ m * (sM v * sM v * f v ^ 2) := by ring
      _ ≤ ang v ^ m * (S * sM v * (K ^ 2 * (ang v ^ k) ^ 2)) := by gcongr; exact hs v
      _ = _ := by rw [pow_add, pow_mul']; ring
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => by
      have h0 := ang_pos v
      have h1 := sM_pos v
      positivity)]
    exact ENNReal.ofReal_lt_top

/-! ### The parameters of the local Maxwellian -/

/-- The moments of `M^{1/2} h`. -/
noncomputable def mg (h : Vec3 → ℝ) (j : Fin 9) : ℝ := ∫ v, sM v * (phi j v * h v)

lemma par_general {p K δ : ℝ} {F : Vec3 → ℝ} (hF : PBd p K F) (hp : 6 < p) (hδ : δ ≤ 1 / 10) (h0 : |mF F 0 - 1| ≤ δ)
    (h1 : |mF F 1| ≤ δ) (h2 : |mF F 2| ≤ δ) (h3 : |mF F 3| ≤ δ) (h4 : |mF F 4 - 3| ≤ δ) :
    |dens F - 1| ≤ δ ∧ (∀ i, |meanV F i| ≤ 2 * δ) ∧ ‖meanV F‖ ≤ 4 * δ ∧ |tempV F - 1| ≤ 5 * δ ∧ 1 / 2 ≤ dens F ∧ dens F ≤ 2 ∧
      1 / 2 ≤ tempV F ∧ tempV F ≤ 2 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [mF_dens] at h0
  have a0 := abs_le.mp h0
  have hd : 1 / 2 ≤ dens F := by linarith
  have hd2 : dens F ≤ 2 := by linarith
  have hne : dens F ≠ 0 := by linarith
  obtain ⟨e1, e2, e3⟩ := mF_vel hF hp hne
  have e4 := mF_temp hF hp hne
  have hu : ∀ {x m : ℝ}, m = dens F * x → |m| ≤ δ → |x| ≤ 2 * δ := by
    intro x m hm hle
    rw [hm, abs_mul, abs_of_pos (by linarith)] at hle
    nlinarith [abs_nonneg x]
  have u0 := hu e1 h1
  have u1 := hu e2 h2
  have u2 := hu e3 h3
  have s0 : meanV F 0 ^ 2 ≤ (2 * δ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) u0 2
  have s1 : meanV F 1 ^ 2 ≤ (2 * δ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) u1 2
  have s2 : meanV F 2 ^ 2 ≤ (2 * δ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) u2 2
  have hn : ‖meanV F‖ ≤ 4 * δ := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [norm_sq_vec3]
    nlinarith
  have a4 := abs_le.mp h4
  set N := meanV F 0 ^ 2 + meanV F 1 ^ 2 + meanV F 2 ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hN1 : N ≤ 12 * δ ^ 2 := by nlinarith
  have hN2 : dens F * N ≤ 24 / 10 * δ := by nlinarith
  have hN3 : 0 ≤ dens F * N := by nlinarith
  have ht : |tempV F - 1| ≤ 5 * δ := by
    have e : 3 * dens F * (tempV F - 1) = (mF F 4 - 3) - 3 * (dens F - 1) - dens F * N := by linear_combination e4
    have : |3 * dens F * (tempV F - 1)| ≤ 6.4 * δ := by rw [e, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by linarith)] at this
    nlinarith [abs_nonneg (tempV F - 1)]
  have at' := abs_le.mp ht
  exact ⟨h0, fun i => by fin_cases i <;> assumption, hn, ht, hd, hd2, by linarith, by linarith⟩

/-- Gaussian decay of the Maxwellians near `M`. -/
lemma max_small : ∃ K > (0 : ℝ), ∀ (ρ θ : ℝ) (u : Vec3), 0 ≤ ρ → ρ ≤ 2 → ‖u‖ ≤ 1 / 10 → |θ - 1| ≤ 1 / 10 → ∀ v,
    maxwellian ρ u θ v ≤ K * (ang v ^ 6)⁻¹ * sM v := by
  obtain ⟨κ, hκ, he⟩ := sM_eq
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound (6 : ℕ) 1 4 0 (by positivity) one_pos (by norm_num)
  set c₂ : ℝ := (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2) with hc₂
  set c₄ : ℝ := (2 * Real.pi * 4) ^ (-(3 : ℝ) / 2) with hc₄
  have h2 : 0 < c₂ := by positivity
  have h4 : 0 < c₄ := by positivity
  refine ⟨2 * Real.exp 1 * (K / c₄) / (κ * c₂), by positivity, fun ρ θ u hρ0 hρ hu hθ v => ?_⟩
  have hθ' := abs_le.mp hθ
  have hθ0 : 0 < θ := by linarith
  have hv := ang_pos v
  have hpi := Real.two_le_pi
  have p1 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
  have q1 : -‖v - u‖ ^ 2 / (2 * θ) ≤ 1 + (-‖v‖ ^ 2 / (2 * 2) + -‖v‖ ^ 2 / (2 * 4)) := by
    have hn : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      calc ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hn2 : ‖v‖ ≤ ‖v - u‖ + 1 / 10 := by linarith
    have hsq : ‖v‖ ^ 2 ≤ 11 / 10 * ‖v - u‖ ^ 2 + 11 / 100 := by
      have := pow_le_pow_left₀ (norm_nonneg v) hn2 2
      nlinarith [sq_nonneg (‖v - u‖ - 1)]
    rw [div_le_iff₀ (by positivity)]
    have h5 : 0 ≤ ‖v‖ ^ 2 := by positivity
    have h6 : θ * ‖v‖ ^ 2 ≤ 11 / 10 * ‖v‖ ^ 2 := by nlinarith
    nlinarith
  have q2 : c₄ * Real.exp (-‖v‖ ^ 2 / (2 * 4)) ≤ K * (ang v ^ 6)⁻¹ := by
    have h6 := hb v
    rw [Real.rpow_natCast] at h6
    unfold maxwellian at h6
    rw [sub_zero, one_mul, ← hc₄] at h6
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have e2 : sM v = κ * (c₂ * Real.exp (-‖v‖ ^ 2 / (2 * 2))) := by
    rw [he]; unfold maxwellian; rw [sub_zero, one_mul]
  have hx2 := Real.exp_pos (-‖v‖ ^ 2 / (2 * 2))
  have hx4 := Real.exp_pos (-‖v‖ ^ 2 / (2 * 4))
  calc maxwellian ρ u θ v = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) := rfl
    _ ≤ 2 * 1 * Real.exp (1 + (-‖v‖ ^ 2 / (2 * 2) + -‖v‖ ^ 2 / (2 * 4))) := by gcongr
    _ = 2 * Real.exp 1 * Real.exp (-‖v‖ ^ 2 / (2 * 2)) * (c₄ * Real.exp (-‖v‖ ^ 2 / (2 * 4))) / c₄ := by
        rw [Real.exp_add, Real.exp_add]; field_simp
    _ ≤ 2 * Real.exp 1 * Real.exp (-‖v‖ ^ 2 / (2 * 2)) * (K * (ang v ^ 6)⁻¹) / c₄ := by gcongr
    _ = _ := by rw [e2]; field_simp

/-- The difference of a Maxwellian near `M` to `M`. -/
lemma max_close : ∃ C > (0 : ℝ), ∀ (ρ θ δ : ℝ) (u : Vec3), δ ≤ 1 / 50 → |ρ - 1| ≤ δ → ‖u‖ ≤ 4 * δ → |θ - 1| ≤ 5 * δ → ∀ v,
    |maxwellian ρ u θ v - stdGas v| ≤ C * δ * (ang v ^ 4)⁻¹ * sM v := by
  obtain ⟨K, hK, hb⟩ := max_small
  refine ⟨9 * 2 ^ 4 * 10 * (2 * K), by positivity, fun ρ θ δ u hδ hρ hu hθ v => ?_⟩
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hρ
  have a1 := abs_le.mp hρ
  have a2 := abs_le.mp hθ
  have hv := ang_pos v
  have hs := sM_pos v
  have b1 : ParBox 2 ρ u θ := ⟨by norm_num; linarith, by linarith, by linarith, by norm_num; linarith, by linarith⟩
  have b2 : ParBox 2 1 (0 : Vec3) 1 := ⟨by norm_num, by norm_num, by simp, by norm_num, by norm_num⟩
  have hl := logM_sub_le (by norm_num) b1 b2 v
  have hd : parDist ρ u θ 1 0 1 ≤ 10 * δ := by
    unfold parDist; rw [sub_zero]; linarith
  have m1 := hb ρ θ u (by linarith) (by linarith) (by linarith) (by linarith) v
  have m2 := hb 1 1 0 zero_le_one one_le_two (by simp) (by simp) v
  unfold stdGas
  have hx := abs_exp_sub_exp_le (logM ρ u θ v) (logM 1 0 1 v)
  rw [← exp_logM (by linarith) (by linarith), ← exp_logM one_pos one_pos] at hx
  have p1 : 0 ≤ maxwellian ρ u θ v := (maxwellian_pos (by linarith) (by linarith) u v).le
  have p2 : 0 ≤ maxwellian 1 0 1 v := (maxwellian_pos one_pos one_pos 0 v).le
  calc _ ≤ _ := hx
    _ ≤ (9 * 2 ^ 4 * (10 * δ) * ang v ^ 2) * (K * (ang v ^ 6)⁻¹ * sM v + K * (ang v ^ 6)⁻¹ * sM v) := by
        refine mul_le_mul (hl.trans ?_) (add_le_add m1 m2) (by positivity) (by positivity)
        gcongr
    _ = _ := by field_simp; ring

end DiffusionWaves.FB
