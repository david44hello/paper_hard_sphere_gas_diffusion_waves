-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.GasMassesAuxA

public import DiffusionWaves.Kinetic.FluidBoundsAuxH

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.EntropyCrudeAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The total excess does not depend on the time

For a collision invariant `ψ` the integral of `ψ (f(t) - M)` is the one of `ψ (f₀ - M)`. The proof uses the balance with a cut-off function
that is one for `|x| ≤ L²`, and splits the flux at `⟨v⟩ = L`.
-/

namespace DiffusionWaves.GM

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The weighted excess. -/
noncomputable def wt (g : Phase → ℝ) (z : Phase) : ℝ := (1 + ‖z.2‖ ^ 2) * (g z - eqGas 1 0 1 z)

lemma wt_abs (g : Phase → ℝ) (z : Phase) : ang z.2 ^ 2 * |g z - eqGas 1 0 1 z| = ‖wt g z‖ := by
  unfold wt
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖z.2‖ ^ 2), ang_sq]

lemma remove_cutoff {g : Phase → ℝ} {B : ℝ} (hg : Measurable g)
    (hb : ∀ n : ℕ, (∫⁻ z in {z : Phase | |z.1| ≤ (n : ℝ)}, ‖g z‖ₑ) ≤ ENNReal.ofReal B) :
    Integrable g volume ∧ (∫⁻ z, ‖g z‖ₑ) ≤ ENNReal.ofReal B := by
  let S (n : ℕ) := {z : Phase | |z.1| ≤ (n : ℝ)}
  let u (n : ℕ) := (S n).indicator (fun z => ‖g z‖ₑ)
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_fst.abs measurable_const
  have hu : ∀ n, Measurable (u n) := fun n => hg.eNorm.indicator (hS n)
  have hmono : Monotone u := by
    intro m n hmn z
    by_cases hz : z ∈ S m
    · have hz' : z ∈ S n := by
        change |z.1| ≤ (m : ℝ) at hz
        change |z.1| ≤ (n : ℝ)
        exact hz.trans (Nat.cast_le.mpr hmn)
      simp [u, hz, hz']
    · simp [u, hz]
  have heq : (fun z => ‖g z‖ₑ) = fun z => ⨆ n : ℕ, u n z := by
    funext z
    obtain ⟨n, hn⟩ := exists_nat_ge |z.1|
    have hz : z ∈ S n := hn
    refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun j => ?_)
    · simp [u, hz]
    · by_cases hj : z ∈ S j <;> simp [u, hj]
  have htotal : (∫⁻ z, ‖g z‖ₑ) ≤ ENNReal.ofReal B := by
    rw [heq, lintegral_iSup hu hmono]
    refine iSup_le fun n => ?_
    unfold u
    rw [lintegral_indicator (hS n)]
    exact hb n
  exact ⟨⟨hg.aestronglyMeasurable, lt_of_le_of_lt htotal ENNReal.ofReal_lt_top⟩, htotal⟩

/-- The excess is integrable, uniformly on bounded time intervals. -/
theorem excess_bound {p : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hi : Integrable (wt f₀) volume) (T : ℝ) (hT : 0 ≤ T) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, Integrable (wt (f t)) volume ∧ (∫⁻ z, ‖wt (f t) z‖ₑ) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, h⟩ := local_control hp hf hi T hT
  exact ⟨B, hB, fun t ht => remove_cutoff (h t ht).1 (h t ht).2⟩

/-- The deviation is small for large velocities. -/
lemma split_bound {p N L : ℝ} (hp : 6 < p) (hN : 0 ≤ N) (hL : 1 ≤ L) {v : Vec3} {d : ℝ} (hd : |d| ≤ N * ang v ^ (-p)) :
    ang v ^ 3 * |d| ≤ L * (ang v ^ 2 * |d|) + N * L ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2)) := by
  have hL0 : 0 < L := by linarith
  have h0 := ang_pos v
  have h1 : 0 ≤ N * L ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2)) :=
    mul_nonneg (mul_nonneg hN (Real.rpow_nonneg hL0.le _)) (Real.rpow_nonneg h0.le _)
  have h2 : 0 ≤ ang v ^ 2 * |d| := by positivity
  rcases le_total (ang v) L with h | h
  · have : ang v ^ 3 * |d| = ang v * (ang v ^ 2 * |d|) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h h2
    linarith
  · have e1 : ang v ^ 3 * ang v ^ (-p) = ang v ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2)) := by
      rw [← Real.rpow_natCast (ang v) 3, ← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; push_cast; ring
    have e2 : ang v ^ (-((p - 6) / 2)) ≤ L ^ (-((p - 6) / 2)) := Real.rpow_le_rpow_of_nonpos hL0 h (by linarith)
    calc ang v ^ 3 * |d| ≤ ang v ^ 3 * (N * ang v ^ (-p)) := by gcongr
      _ = N * (ang v ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2))) := by rw [← e1]; ring
      _ ≤ N * (L ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg h0.le _)) hN
      _ ≤ _ := by linarith [mul_nonneg hL0.le h2]

/-- The flux of the excess through the layer in which the cut-off function varies. -/
lemma flux_bound {p N B L R C Ψ : ℝ} (hp : 6 < p) (hN : 0 ≤ N) (hB : 0 ≤ B) (hL : 1 ≤ L) (hR : 0 < R) (hC : 0 ≤ C) (hΨ : 0 ≤ Ψ)
    {D : Phase → ℝ} {ψ : Vec3 → ℝ} {c : ℝ → ℝ} (hD : ∀ᵐ z : Phase, |D z| ≤ N * ang z.2 ^ (-p))
    (hDi : Integrable (fun z : Phase => ang z.2 ^ 2 * |D z|) volume) (hDB : (∫ z : Phase, ang z.2 ^ 2 * |D z|) ≤ B)
    (hψ : ∀ v, |ψ v| ≤ Ψ * ang v ^ 2) (hc : ∀ x, |c x| ≤ C / R) (hc0 : ∀ x, x ∉ Icc (-(2 * R)) (2 * R) → c x = 0) :
    |∫ z : Phase, z.2 0 * c z.1 * (D z * ψ z.2)| ≤
      C / R * Ψ * (L * B + 4 * R * (N * L ^ (-((p - 6) / 2)) * ∫ v : Vec3, ang v ^ (-(p / 2)))) := by
  have hL0 : 0 < L := by linarith
  set K := N * L ^ (-((p - 6) / 2)) with hK
  have hK0 : 0 ≤ K := mul_nonneg hN (Real.rpow_nonneg hL0.le _)
  let χ : ℝ → ℝ := (Icc (-(2 * R)) (2 * R)).indicator fun _ => (1 : ℝ)
  have iχ : Integrable χ volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have eχ : ∫ x, χ x = 4 * R := by
    simp only [χ]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hv : Integrable (fun v : Vec3 => ang v ^ (-(p / 2))) volume := integrable_ang_rpow_neg (by linarith)
  have i2 : Integrable (fun z : Phase => χ z.1 * (K * ang z.2 ^ (-(p / 2)))) volume := by
    rw [Measure.volume_eq_prod]; exact iχ.mul_prod (hv.const_mul K)
  have e2 : (∫ z : Phase, χ z.1 * (K * ang z.2 ^ (-(p / 2)))) = 4 * R * (K * ∫ v : Vec3, ang v ^ (-(p / 2))) := by
    have h1 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))
      (f := χ) (g := fun v : Vec3 => K * ang v ^ (-(p / 2)))
    rw [eχ, integral_const_mul] at h1
    rw [Measure.volume_eq_prod]; exact h1
  have i3 : Integrable (fun z : Phase => C / R * Ψ * (L * (ang z.2 ^ 2 * |D z|) + χ z.1 * (K * ang z.2 ^ (-(p / 2))))) volume :=
    ((hDi.const_mul L).add i2).const_mul _
  have hCR : 0 ≤ C / R := by positivity
  have hpt : ∀ᵐ z : Phase, ‖z.2 0 * c z.1 * (D z * ψ z.2)‖ ≤
      C / R * Ψ * (L * (ang z.2 ^ 2 * |D z|) + χ z.1 * (K * ang z.2 ^ (-(p / 2)))) := by
    filter_upwards [hD] with z hz
    have h3 := split_bound hp hN hL hz
    have h4 := FB.co_le z.2 0
    have h0 := ang_pos z.2
    by_cases hx : z.1 ∈ Icc (-(2 * R)) (2 * R)
    · have e : χ z.1 = 1 := indicator_of_mem hx _
      rw [e, one_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      calc |z.2 0| * |c z.1| * (|D z| * |ψ z.2|) ≤ ang z.2 * (C / R) * (|D z| * (Ψ * ang z.2 ^ 2)) := by
            gcongr
            · exact hc z.1
            · exact hψ z.2
        _ = C / R * Ψ * (ang z.2 ^ 3 * |D z|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    · have e : χ z.1 = 0 := indicator_of_notMem hx _
      rw [e, hc0 z.1 hx]
      simp only [mul_zero, zero_mul, norm_zero, add_zero]
      positivity
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 hpt).trans ?_
  rw [integral_const_mul, integral_add (hDi.const_mul L) i2, integral_const_mul, e2]
  gcongr

/-- The collisions do not contribute. -/
lemma coll_zero {p N : ℝ} (hp : 6 < p) {g : Phase → ℝ} (mQ : Measurable fun z : Phase => Q (fun w => g (z.1, w)) z.2)
    (hs : ∀ᵐ x : ℝ, PBd p N fun v => g (x, v)) {χ : ℝ → ℝ} (hχ : Continuous χ) (iχ : Integrable χ volume)
    (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ : ℝ) :
    Integrable (fun z : Phase => χ z.1 * (Q (fun w => g (z.1, w)) z.2 * LinInv.inv a₀ b₀ d₀ z.2)) volume ∧
      (∫ z : Phase, χ z.1 * (Q (fun w => g (z.1, w)) z.2 * LinInv.inv a₀ b₀ d₀ z.2)) = 0 := by
  have gψ := LinInv.gr_inv a₀ b₀ d₀
  have hΨ := gψ.nonneg
  generalize |a₀| + (|b₀ 0| + |b₀ 1| + |b₀ 2|) + |d₀| = Ψ at gψ hΨ
  have orth := fun x (hx : PBd p N fun v => g (x, v)) => FB.inv_orth hx hp a₀ b₀ d₀
  generalize LinInv.inv a₀ b₀ d₀ = ψ at gψ orth ⊢
  generalize hG : (fun z : Phase => Q (fun w => g (z.1, w)) z.2) = G at mQ
  have eG : ∀ x v, Q (fun w => g (x, w)) v = G (x, v) := fun x v => congrFun hG (x, v)
  have eG' : ∀ z : Phase, Q (fun w => g (z.1, w)) z.2 = G z := fun z => congrFun hG z
  simp only [eG']
  have mG : Measurable fun z : Phase => G z * ψ z.2 := mQ.mul (gψ.meas.comp measurable_snd)
  have bQ : ∀ᵐ x : ℝ, (∫⁻ v : Vec3, ‖G (x, v) * ψ v‖ₑ) ≤
      ENNReal.ofReal (4 * Ψ * ((N * ∫ v : Vec3, ang v ^ (-(p - 3))) * (N * ∫ v : Vec3, ang v ^ (-(p - 3))))) := by
    filter_upwards [hs] with x hx
    have h1 := FB.Q_abs hx hp hΨ gψ.meas gψ.bd
    have h2 := hx.wInt_le (k := 3) (by linarith)
    have h3 := wInt_nonneg 3 fun v => g (x, v)
    simp only [eG] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h2 h3 (h3.trans h2)) (by positivity)
  have i1 : Integrable (fun z : Phase => χ z.1 * (G z * ψ z.2)) volume := FB.slice_int ENNReal.ofReal_lt_top mG hχ.measurable iχ bQ
  refine ⟨i1, ?_⟩
  have i1' := i1
  rw [Measure.volume_eq_prod] at i1'
  rw [Measure.volume_eq_prod, integral_prod _ i1']
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hs] with x hx
  have e := orth x hx
  simp only [eG] at e
  rw [integral_const_mul, e, mul_zero]

/-- The flux with a weight in `x` is integrable. -/
lemma flux_int {p K Ψ : ℝ} (hp : 6 < p) (hΨ : 0 ≤ Ψ) {g : Phase → ℝ} (mg : Measurable g) (hg : ∀ᵐ x : ℝ, PBd p K fun v => g (x, v))
    {φ : Vec3 → ℝ} (gv : Measurable φ) (bv : ∀ v, |φ v| ≤ Ψ * ang v ^ (3 : ℝ)) {c : ℝ → ℝ} (hc : Continuous c) (ic : Integrable c volume) :
    Integrable (fun z : Phase => c z.1 * (g z * φ z.2)) volume := by
  refine FB.slice_int (C := ENNReal.ofReal (Ψ * (K * ∫ v : Vec3, ang v ^ (-(p - 3))))) ENNReal.ofReal_lt_top
    (mg.mul (gv.comp measurable_snd)) hc.measurable ic ?_
  filter_upwards [hg] with x hx
  have i2 := hx.integrable_mul (k := 3) (by linarith) gv bv
  have h3 := (hx.integrable (k := 3) (by linarith)).const_mul Ψ
  have h4 := hx.wInt_le (k := 3) (by linarith)
  have h2 : (∫ v : Vec3, ‖g (x, v) * φ v‖) ≤ Ψ * (K * ∫ v : Vec3, ang v ^ (-(p - 3))) := by
    refine (integral_mono i2.norm h3 fun v => ?_).trans ?_
    · dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      calc |g (x, v)| * |φ v| ≤ |g (x, v)| * (Ψ * ang v ^ (3 : ℝ)) := mul_le_mul_of_nonneg_left (bv v) (abs_nonneg _)
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h4 hΨ
  rw [← ofReal_integral_norm_eq_lintegral_eNorm i2]
  exact ENNReal.ofReal_le_ofReal h2

/-- The flux of the equilibrium does not contribute. -/
lemma flux_eq_zero {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (φ : Vec3 → ℝ) :
    (∫ z : Phase, deriv χ z.1 * (eqGas 1 0 1 z * φ z.2)) = 0 := by
  have h1 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))
    (f := deriv χ) (g := fun v : Vec3 => stdGas v * φ v)
  have h2 : ∫ x, deriv χ x = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := χ) (fun x => ?_)
      ((hχ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hχs.deriv) (hχ.continuous.integrable_of_hasCompactSupport hχs)
    exact (hχ.differentiable one_ne_zero x).hasDerivAt
  rw [h2, zero_mul] at h1
  rw [Measure.volume_eq_prod]
  exact h1

/-- The balance for a function of the velocity. -/
lemma vel_balance {p T : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {ψ : Vec3 → ℝ} {Ψ : ℝ} (hψm : Measurable ψ)
    (hψ2 : ∀ v, |ψ v| ≤ Ψ * ang v ^ 2) (hΨ : 0 ≤ Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ z : Phase, χ z.1 * (f t z * ψ z.2)) - (∫ z : Phase, χ z.1 * (f 0 z * ψ z.2)) =
      ∫ r in (0 : ℝ)..t, ∫ z : Phase, (χ z.1 * (Q (fun w => f r (z.1, w)) z.2 * ψ z.2) + z.2 0 * deriv χ z.1 * (f r z * ψ z.2)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hT hf
  have h0 : ∀ v : Vec3, |(0 : ℝ)| ≤ Ψ * ang v ^ 2 := fun v => by
    rw [abs_zero]; exact mul_nonneg hΨ (sq_nonneg _)
  have tb := test_balance hp hT hf hy hχ hχs (k := fun _ _ v => ψ v) (hψm.comp measurable_snd)
    (fun _ _ _ _ => contDiffAt_const) (Ck := Ψ)
    (fun t _ y' v => ⟨hψ2 v, by rw [deriv_const]; exact h0 v, by rw [deriv_const]; exact h0 v⟩) le_rfl ht.1 ht.2
  simp only [deriv_const, mul_zero, add_zero] at tb
  exact tb

lemma Q_slice_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (r : ℝ) :
    Measurable fun z : Phase => Q (fun w => f r (z.1, w)) z.2 := by
  have h1 := MassCoordAux.measurable_Qf hf
  have h2 : Measurable fun z : Phase => (r, z) := measurable_prodMk_left
  have h3 := h1.comp h2
  exact h3

/-- The integral over the phase space at a fixed time. -/
lemma flux_slice {p N Ψ : ℝ} (hp : 6 < p) (hΨ : 0 ≤ Ψ) {g G : Phase → ℝ} (mg : Measurable g)
    (hs : ∀ᵐ x : ℝ, PBd p N fun v => g (x, v)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {ψ : Vec3 → ℝ} (hψm : Measurable ψ) (hψ2 : ∀ v, |ψ v| ≤ Ψ * ang v ^ 2)
    (i1 : Integrable (fun z : Phase => χ z.1 * (G z * ψ z.2)) volume) (z1 : (∫ z : Phase, χ z.1 * (G z * ψ z.2)) = 0) :
    (∫ z : Phase, (χ z.1 * (G z * ψ z.2) + z.2 0 * deriv χ z.1 * (g z * ψ z.2))) =
      ∫ z : Phase, z.2 0 * deriv χ z.1 * ((g z - eqGas 1 0 1 z) * ψ z.2) := by
  obtain ⟨K, hK⟩ := FB.std_pbd' (p := p) (by linarith)
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have iχ' : Integrable (deriv χ) volume := hχ'.integrable_of_hasCompactSupport hχs.deriv
  have gv : Measurable fun v : Vec3 => v 0 * ψ v := (LinInv.measurable_coord 0).mul hψm
  have bv : ∀ v : Vec3, |v 0 * ψ v| ≤ Ψ * ang v ^ (3 : ℝ) := fun v => by
    rw [abs_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |v 0| * |ψ v| ≤ ang v * (Ψ * ang v ^ 2) :=
          mul_le_mul (FB.co_le v 0) (hψ2 v) (abs_nonneg _) (ang_pos v).le
      _ = Ψ * ang v ^ 3 := by ring
  have i3 := flux_int hp hΨ mg hs gv bv hχ' iχ'
  have mM : Measurable (eqGas 1 0 1) := CorrAux.continuous_stdGas.measurable.comp measurable_snd
  have hsM : ∀ᵐ x : ℝ, PBd p K fun v => eqGas 1 0 1 (x, v) := Eventually.of_forall fun x => hK
  have i4 := flux_int hp hΨ mM hsM gv bv hχ' iχ'
  have z4 := flux_eq_zero hχ hχs fun v => v 0 * ψ v
  have e : (fun z : Phase => χ z.1 * (G z * ψ z.2) + z.2 0 * deriv χ z.1 * (g z * ψ z.2)) =
      fun z => χ z.1 * (G z * ψ z.2) + deriv χ z.1 * (g z * (z.2 0 * ψ z.2)) := by funext z; ring
  have e' : (fun z : Phase => z.2 0 * deriv χ z.1 * ((g z - eqGas 1 0 1 z) * ψ z.2)) =
      fun z => deriv χ z.1 * (g z * (z.2 0 * ψ z.2)) - deriv χ z.1 * (eqGas 1 0 1 z * (z.2 0 * ψ z.2)) := by funext z; ring
  rw [e, e', integral_add i1 i3, z1, zero_add, integral_sub i3 i4, z4, sub_zero]

lemma slice_pbd {p T N : ℝ} (hN : 0 ≤ N) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) (hfb : ∀ s ∈ Icc 0 T, phaseNorm p (f s) ≤ ENNReal.ofReal N) {r : ℝ} (hrT : r ∈ Icc 0 T) :
    ∀ᵐ x : ℝ, PBd p N fun v => f r (x, v) := by
  filter_upwards [LocalAux.uniq_ae_slice (hfb r hrT)] with x hx
  exact PBd.of_adm hN ⟨hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
    fun v => hf.nonneg r hrT _, hx⟩

/-- The balance with a cut-off function in `x`, for a collision invariant. -/
lemma cut_balance {p T N : ℝ} (hp : 6 < p) (hN : 0 ≤ N) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) (hfb : ∀ s ∈ Icc 0 T, phaseNorm p (f s) ≤ ENNReal.ofReal N)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ z : Phase, χ z.1 * (f t z * LinInv.inv a₀ b₀ d₀ z.2)) - (∫ z : Phase, χ z.1 * (f 0 z * LinInv.inv a₀ b₀ d₀ z.2)) =
      ∫ r in (0 : ℝ)..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * ((f r z - eqGas 1 0 1 z) * LinInv.inv a₀ b₀ d₀ z.2) := by
  have gψ := LinInv.gr_inv a₀ b₀ d₀
  have hΨ := gψ.nonneg
  have hψ2 : ∀ v, |LinInv.inv a₀ b₀ d₀ v| ≤ (|a₀| + (|b₀ 0| + |b₀ 1| + |b₀ 2|) + |d₀|) * ang v ^ 2 := fun v => by
    have := gψ.bd v; rwa [Real.rpow_two] at this
  have iχ : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχs
  refine (vel_balance hp hf hχ hχs gψ.meas hψ2 hΨ ht).trans (intervalIntegral.integral_congr fun r hr => ?_)
  rw [uIcc_of_le ht.1] at hr
  have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
  have hs := slice_pbd hN hf hfb hrT
  obtain ⟨i1, z1⟩ := coll_zero hp (Q_slice_meas hf.meas r) hs hχ.continuous iχ a₀ b₀ d₀
  exact flux_slice (G := fun z => Q (fun w => f r (z.1, w)) z.2) hp hΨ (measurable_curry_left hf.meas r) hs hχ hχs gψ.meas hψ2 i1 z1

lemma cutoff_convergence {g : Phase → ℝ} (hg : Integrable g volume) {χ : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (χ n))
    (hb : ∀ n x, |χ n x| ≤ 1) (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ z : Phase, χ n z.1 * g z) atTop (𝓝 (∫ z, g z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => ((hm n).comp measurable_fst).aestronglyMeasurable.mul hg.aestronglyMeasurable) hg.norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n z.1)
  · simpa using (hl z.1).mul_const (g z)

/-- The excess with a weight that grows at most like `⟨v⟩²`. -/
lemma excess_int {g : Phase → ℝ} (hg : Integrable (wt g) volume) {ψ : Vec3 → ℝ} {Ψ : ℝ} (hm : Measurable ψ)
    (hψ : ∀ v, |ψ v| ≤ Ψ * ang v ^ 2) : Integrable (fun z : Phase => (g z - eqGas 1 0 1 z) * ψ z.2) volume := by
  have e : (fun z : Phase => (g z - eqGas 1 0 1 z) * ψ z.2) = fun z => wt g z * (ψ z.2 / ang z.2 ^ 2) := by
    funext z
    have h0 := ang_pos z.2
    unfold wt
    rw [← ang_sq]; field_simp
  rw [e]
  refine hg.mul_bdd (c := Ψ) ((hm.comp measurable_snd).div ((ErrDenseAux.measurable_ang.comp measurable_snd).pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h0 := ang_pos z.2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
  exact hψ z.2

set_option maxHeartbeats 1600000 in
/-- **The total excess does not depend on the time.** -/
theorem excess_conserved {p : ℝ} (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hi : Integrable (wt f₀) volume) (a₀ : ℝ) (b₀ : Fin 3 → ℝ) (d₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z : Phase, (f t z - eqGas 1 0 1 z) * LinInv.inv a₀ b₀ d₀ z.2) =
      ∫ z : Phase, (f₀ z - eqGas 1 0 1 z) * LinInv.inv a₀ b₀ d₀ z.2 := by
  have h00 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hf' : IsSolution 1 p 0 (Icc 0 t) f f₀ := Global.isSolution_mono Icc_subset_Ici_self hf
  obtain ⟨B, hB, hb⟩ := excess_bound hp hf hi t ht
  obtain ⟨W, hW⟩ := hf'.bounded t htt
  obtain ⟨N, hN, hWN⟩ : ∃ N : ℝ, 0 ≤ N ∧ W ≤ N := ⟨max 0 W, le_max_left _ _, le_max_right _ _⟩
  have hfb : ∀ s ∈ Icc 0 t, phaseNorm p (f s) ≤ ENNReal.ofReal N := fun s hs => (hW s hs).trans (ENNReal.ofReal_le_ofReal hWN)
  obtain ⟨K, hK, hMK⟩ := maxwellian_weighted_bound p 1 1 0 (by linarith) one_pos one_pos
  have gψ := LinInv.gr_inv a₀ b₀ d₀
  set ψ := LinInv.inv a₀ b₀ d₀ with hψd
  set Ψ := |a₀| + (|b₀ 0| + |b₀ 1| + |b₀ 2|) + |d₀| with hΨd
  have hΨ : 0 ≤ Ψ := by positivity
  have hψ2 : ∀ v, |ψ v| ≤ Ψ * ang v ^ 2 := fun v => by
    have := gψ.bd v; rwa [Real.rpow_two] at this
  have hD : ∀ s ∈ Icc 0 t, ∀ᵐ z : Phase, |f s z - eqGas 1 0 1 z| ≤ (N + K) * ang z.2 ^ (-p) := by
    intro s hs
    filter_upwards [ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f s z|)) (μ := volume)] with z hz
    have h1 := LocalAux.uniq_decay (ang_pos z.2) hN (hz.trans (hfb s hs))
    have h2 : |eqGas 1 0 1 z| ≤ K * ang z.2 ^ (-p) := by
      have h3 := hMK z.2
      have h4 : 0 < maxwellian 1 0 1 z.2 := maxwellian_pos one_pos one_pos 0 z.2
      change |maxwellian 1 0 1 z.2| ≤ _
      rw [abs_of_pos h4, Real.rpow_neg (ang_pos z.2).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p), mul_comm]
      exact h3
    exact (abs_sub _ _).trans (by linarith)
  -- the cut-off functions
  obtain ⟨C, hC, cut⟩ := EntAux.exists_cutoff
  have hL : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR : ∀ n : ℕ, (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := fun n => one_le_pow₀ (hL n)
  choose χ c1 c2 c3 c4 c5 c6 c7 c8 using fun n : ℕ => cut (((n : ℝ) + 1) ^ 2) (hR n)
  have cb : ∀ n x, |χ n x| ≤ 1 := fun n x => by rw [abs_of_nonneg (c3 n x)]; exact c4 n x
  have hat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have cl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hat.eventually_ge_atTop |x|] with n hn
    have h1 : |x| ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [hL n]
    exact (c5 n x (abs_le.mp h1)).symm
  set I := ∫ v : Vec3, ang v ^ (-(p / 2)) with hI
  -- the flux
  let E : ℕ → ℝ := fun n => C * Ψ * (((n : ℝ) + 1)⁻¹ * B + 4 * ((N + K) * ((n : ℝ) + 1) ^ (-((p - 6) / 2)) * I))
  have hE : Tendsto (fun n => E n * t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hat
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-((p - 6) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < (p - 6) / 2 by linarith)).comp hat
    have h3 := (((h1.mul_const B).add (((h2.const_mul (N + K)).mul_const I).const_mul 4)).const_mul (C * Ψ)).mul_const t
    simpa using h3
  have flux : ∀ n : ℕ, ∀ r ∈ Icc 0 t,
      |∫ z : Phase, z.2 0 * deriv (χ n) z.1 * ((f r z - eqGas 1 0 1 z) * ψ z.2)| ≤ E n := by
    intro n r hr
    have hL0 : 0 < (n : ℝ) + 1 := by linarith [hL n]
    obtain ⟨j1, j2⟩ := hb r hr
    have j3 : Integrable (fun z : Phase => ang z.2 ^ 2 * |f r z - eqGas 1 0 1 z|) volume := by
      simp only [wt_abs]; exact j1.norm
    have j4 : (∫ z : Phase, ang z.2 ^ 2 * |f r z - eqGas 1 0 1 z|) ≤ B := by
      simp only [wt_abs]
      rw [integral_norm_eq_lintegral_eNorm j1.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hB j2
    refine (flux_bound hp (by linarith) hB (hL n) (by linarith [hR n]) (by linarith) hΨ (hD r hr) j3 j4 hψ2 (c7 n) (c8 n)).trans
      (le_of_eq ?_)
    simp only [E, ← hI]
    field_simp
  have step : ∀ n : ℕ, |(∫ z : Phase, χ n z.1 * ((f t z - eqGas 1 0 1 z) * ψ z.2)) -
      ∫ z : Phase, χ n z.1 * ((f 0 z - eqGas 1 0 1 z) * ψ z.2)| ≤ E n * t := by
    intro n
    have bal := cut_balance hp hN hf' hfb (c1 n) (c2 n) a₀ b₀ d₀ htt
    have iM : Integrable (fun z : Phase => χ n z.1 * (eqGas 1 0 1 z * ψ z.2)) volume := by
      have h1 : Integrable (χ n) volume := (c1 n).continuous.integrable_of_hasCompactSupport (c2 n)
      have h2 : Integrable (fun v : Vec3 => stdGas v * ψ v) volume := gψ.int (by norm_num)
      have h3 := h1.mul_prod h2
      rw [← Measure.volume_eq_prod] at h3
      exact h3
    have sp : ∀ s ∈ Icc 0 t, (∫ z : Phase, χ n z.1 * (f s z * ψ z.2)) =
        (∫ z : Phase, χ n z.1 * ((f s z - eqGas 1 0 1 z) * ψ z.2)) + ∫ z : Phase, χ n z.1 * (eqGas 1 0 1 z * ψ z.2) := by
      intro s hs
      have i1 := excess_int (hb s hs).1 gψ.meas hψ2
      have i2 : Integrable (fun z : Phase => χ n z.1 * ((f s z - eqGas 1 0 1 z) * ψ z.2)) volume :=
        i1.bdd_mul (c := 1) ((c1 n).continuous.measurable.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact cb n z.1)
      rw [← integral_add i2 iM]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [sp t htt, sp 0 h00, add_sub_add_right_eq_sub] at bal
    rw [bal, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E n) fun r hr => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le ht] at hr
      rw [Real.norm_eq_abs]
      exact flux n r ⟨hr.1.le, hr.2⟩
    · rw [sub_zero, abs_of_nonneg ht]
  have l1 := cutoff_convergence (excess_int (hb t htt).1 gψ.meas hψ2) (fun n => (c1 n).continuous.measurable) cb cl
  have l2 := cutoff_convergence (excess_int (hb 0 h00).1 gψ.meas hψ2) (fun n => (c1 n).continuous.measurable) cb cl
  have hle := le_of_tendsto_of_tendsto (l1.sub l2).abs hE (Eventually.of_forall step)
  have h1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hf'.init] with z hz
  rw [hz]

end DiffusionWaves.GM
