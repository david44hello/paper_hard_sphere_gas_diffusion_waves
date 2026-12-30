-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxA

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- The velocity moments are chosen independently of the square. -/

abbrev NineVel := Vec3 → ℝ

def NineNear (p ρ θ R : ℝ) (F : NineVel) : Prop :=
  ∀ᵐ v : Vec3 ∂volume,
    ang v ^ p * |F v - maxwellian ρ 0 θ v| ≤ 1 ∧
    (‖v‖ < R → maxwellian ρ 0 θ v / 2 ≤ F v ∧
      F v ≤ 2 * maxwellian ρ 0 θ v ∧
      |Real.log (F v / maxwellian ρ 0 θ v)| ≤ 1)

noncomputable def nineSlice (f : ℝ → Phase → ℝ) (q : NinePoint)
    (v : Vec3) : ℝ :=
  f q.1 (q.2, v)

noncomputable def nineMoment (ρ θ R : ℝ) (ψ F : NineVel) : ℝ :=
  ∫ v in Metric.ball (0 : Vec3) R,
    ψ v * Real.log (F v / maxwellian ρ 0 θ v)

noncomputable def nineSource (R : ℝ) (ψ F : NineVel) : ℝ :=
  ∫ v in Metric.ball (0 : Vec3) R, ψ v * (Q F v / F v)

noncomputable def nineFluxTest (ψ : NineVel) (v : Vec3) : ℝ :=
  v 0 * ψ v

def nineIndex : Fin 5 → Fin 9 := ![0, 2, 3, 5, 7]

noncomputable def nineModes (ρ θ R : ℝ) (ψ : Fin 9 → NineVel)
    (F : NineVel) (i : Fin 5) : ℝ :=
  nineMoment ρ θ R (ψ (nineIndex i)) F

noncomputable def nineTime (u : Fin 5 → ℝ) : Fin 9 → ℝ :=
  ![u 0, 0, u 1, u 2, 0, u 3, 0, u 4, 0]

noncomputable def nineSpace (u : Fin 5 → ℝ) : Fin 9 → ℝ :=
  ![0, u 1, u 0, 0, u 2, 0, u 3, 0, u 4]

noncomputable def nineRhs (ρ θ R : ℝ) (ψ : Fin 9 → NineVel)
    (F : NineVel) (j : Fin 9) : Fin 3 → ℝ :=
  ![nineSource R (ψ j) F,
    nineTime (nineModes ρ θ R ψ F) j - nineMoment ρ θ R (ψ j) F,
    nineSpace (nineModes ρ θ R ψ F) j - nineMoment ρ θ R (nineFluxTest (ψ j)) F]

lemma nineLogEntropy {a m : ℝ} (hm : 0 < m)
    (ha : m / 2 ≤ a) (ha' : a ≤ 2 * m) :
    m * Real.log (a / m) ^ 2 ≤ 32 * relDensity a m := by
  have ha₀ : 0 < a := by linarith
  let b := (a + m) / 2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 2 * m := by unfold b; linarith
  have hb₁ : a - b = (a - m) / 2 := by unfold b; ring
  have hb₂ : b - m = (a - m) / 2 := by unfold b; ring
  have he₁ : 0 ≤ relDensity a b :=
    relEntropy_integrand_nonneg ha₀.le hb
  have he₂ : 0 ≤ relDensity b m :=
    relEntropy_integrand_nonneg hb.le hm
  have he : relDensity a m =
      relDensity a b + relDensity b m + (a - b) * Real.log (b / m) := by
    unfold relDensity
    rw [Real.log_div ha₀.ne' hm.ne', Real.log_div ha₀.ne' hb.ne',
      Real.log_div hb.ne' hm.ne']
    ring
  have hcross : (a - m) ^ 2 ≤ 8 * m * ((a - b) * Real.log (b / m)) := by
    rw [hb₁]
    rcases le_total m a with h | h
    · have hbm : m ≤ b := by unfold b; linarith
      have hl : 0 ≤ Real.log (b / m) :=
        Real.log_nonneg ((le_div_iff₀ hm).mpr (by simpa using hbm))
      have hi := Real.log_le_sub_one_of_pos (div_pos hm hb)
      rw [Real.log_div hm.ne' hb.ne'] at hi
      have hi' : -Real.log (b / m) ≤ m / b - 1 := by
        rw [Real.log_div hb.ne' hm.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hi' hb.le
      rw [mul_sub, mul_div_cancel₀ _ hb.ne', mul_one] at hmul
      have hbound : a - m ≤ 4 * m * Real.log (b / m) := by
        nlinarith only [hmul, hb₂, mul_le_mul_of_nonneg_right hb' hl]
      nlinarith only [mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr h)]
    · have hl := Real.log_le_sub_one_of_pos (div_pos hb hm)
      have hmul := mul_le_mul_of_nonneg_left hl hm.le
      rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at hmul
      have hbound : 4 * m * Real.log (b / m) ≤ a - m := by
        linarith
      nlinarith only [mul_le_mul_of_nonpos_left hbound (sub_nonpos.mpr h)]
  have hd : (a - m) ^ 2 ≤ 8 * m * relDensity a m := by
    rw [he]
    nlinarith only [hcross, mul_nonneg hm.le he₁, mul_nonneg hm.le he₂]
  have hl := Real.log_le_sub_one_of_pos (div_pos ha₀ hm)
  have hl' := mul_le_mul_of_nonneg_left hl hm.le
  rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at hl'
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos ha₀ hm))
  rw [Real.log_inv, inv_div] at hi
  have hi' := mul_le_mul_of_nonneg_left hi ha₀.le
  rw [mul_sub, mul_div_cancel₀ _ ha₀.ne', mul_one] at hi'
  have hs : (m * Real.log (a / m)) ^ 2 ≤ 4 * (a - m) ^ 2 := by
    rcases le_total 0 (Real.log (a / m)) with h | h
    · have h₀ := mul_nonneg hm.le h
      have h₁ : m * Real.log (a / m) ≤ 2 * (a - m) := by linarith
      nlinarith only [mul_le_mul h₁ h₁ h₀ (h₀.trans h₁)]
    · have h₀ := mul_nonneg hm.le (neg_nonneg.mpr h)
      have h₁ : m * (-Real.log (a / m)) ≤ 2 * (m - a) := by
        nlinarith only [hi', mul_le_mul_of_nonneg_right
          (show m ≤ 2 * a by linarith) (neg_nonneg.mpr h)]
      nlinarith only [mul_le_mul h₁ h₁ h₀ (h₀.trans h₁)]
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [hs, hd]

lemma nineDissipLog {a b c : ℝ} (hc : 0 < c)
    (ha : c ≤ a) (hb : c ≤ b) :
    ENNReal.ofReal (c * (Real.log a - Real.log b) ^ 2) ≤ dissipTerm a b := by
  have ha₀ := hc.trans_le ha
  have hb₀ := hc.trans_le hb
  unfold dissipTerm
  rw [if_neg (by simp [ha₀.ne']), if_neg (by simp [ha₀.not_ge, hb₀.not_ge]),
    Real.log_div ha₀.ne' hb₀.ne']
  apply ENNReal.ofReal_le_ofReal
  rcases le_total b a with h | h
  · have hl := Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)
    rw [Real.log_div ha₀.ne' hb₀.ne'] at hl
    have hmul := mul_le_mul_of_nonneg_left hl hb₀.le
    rw [mul_sub b (a / b) 1, mul_div_cancel₀ _ hb₀.ne', mul_one] at hmul
    have hlog := sub_nonneg.mpr (Real.log_le_log hb₀ h)
    have hbound := (mul_le_mul_of_nonneg_right hb hlog).trans hmul
    nlinarith only [mul_le_mul_of_nonneg_right hbound hlog]
  · have hl := Real.log_le_sub_one_of_pos (div_pos hb₀ ha₀)
    rw [Real.log_div hb₀.ne' ha₀.ne'] at hl
    have hmul := mul_le_mul_of_nonneg_left hl ha₀.le
    rw [mul_sub a (b / a) 1, mul_div_cancel₀ _ ha₀.ne', mul_one] at hmul
    have hlog := sub_nonneg.mpr (Real.log_le_log ha₀ h)
    have hbound := (mul_le_mul_of_nonneg_right ha hlog).trans hmul
    nlinarith only [mul_le_mul_of_nonneg_right hbound hlog]

noncomputable abbrev nineBall (R : ℝ) : Measure Vec3 :=
  volume.restrict (Metric.ball (0 : Vec3) R)

noncomputable def ninePhi (ρ θ : ℝ) (F : NineVel) (v : Vec3) : ℝ :=
  Real.log (F v / maxwellian ρ 0 θ v)

noncomputable def nineEnergy (R : ℝ) (g : Vec3 → ℝ) : ℝ :=
  ∫ v, g v ^ 2 ∂nineBall R

lemma nineBallInt (R : ℝ) {g : Vec3 → ℝ} (hg : Continuous g) :
    Integrable g (nineBall R) := by
  have hi : IntegrableOn g (Metric.closedBall (0 : Vec3) R) :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact hi.mono_set Metric.ball_subset_closedBall

lemma nineBallLp (R : ℝ) {g : Vec3 → ℝ} (hg : Continuous g) :
    MemLp g 2 (nineBall R) :=
  (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (nineBallInt R (hg.pow 2))

lemma nineEnergy_nonneg (R : ℝ) (g : Vec3 → ℝ) :
    0 ≤ nineEnergy R g :=
  integral_nonneg fun v => sq_nonneg (g v)

lemma nineEnergy_eq {R : ℝ} {g : Vec3 → ℝ}
    (hg : MemLp g 2 (nineBall R)) :
    ENNReal.ofReal (nineEnergy R g) =
      ∫⁻ v, ENNReal.ofReal (g v ^ 2) ∂nineBall R :=
  ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
    (Eventually.of_forall fun v => sq_nonneg (g v))

/- The nine polynomials and their duals on the ball. -/

noncomputable def nineBasis (v : Vec3) : Fin 9 → ℝ :=
  ![1, v 0 ^ 2, v 0, v 1, v 0 * v 1, v 2, v 0 * v 2, ‖v‖ ^ 2, v 0 * ‖v‖ ^ 2]

noncomputable def ninePoly (a : Fin 9 → ℝ) (v : Vec3) : ℝ :=
  ∑ i, a i * nineBasis v i

lemma nineBasis_cont (i : Fin 9) :
    Continuous (fun v : Vec3 => nineBasis v i) := by
  fin_cases i <;> simp [nineBasis] <;> fun_prop

lemma ninePoly_cont (a : Fin 9 → ℝ) : Continuous (ninePoly a) := by
  unfold ninePoly
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (nineBasis_cont i)

lemma ninePoly_formula (a : Fin 9 → ℝ) (v : Vec3) :
    ninePoly a v =
      a 0 + a 1 * v 0 ^ 2 + a 2 * v 0 + a 3 * v 1 +
      a 4 * (v 0 * v 1) + a 5 * v 2 + a 6 * (v 0 * v 2) +
      a 7 * ‖v‖ ^ 2 + a 8 * (v 0 * ‖v‖ ^ 2) := by
  simp [ninePoly, nineBasis, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 800000 in
lemma ninePoly_unique {R : ℝ} (hR : 1 ≤ R) (a : Fin 9 → ℝ)
    (ha : ∀ v ∈ Metric.ball (0 : Vec3) R, ninePoly a v = 0) :
    a = 0 := by
  have he (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 < 1) :
      a 0 + a 1 * x ^ 2 + a 2 * x + a 3 * y +
      a 4 * (x * y) + a 5 * z + a 6 * (x * z) +
      a 7 * (x ^ 2 + y ^ 2 + z ^ 2) +
      a 8 * (x * (x ^ 2 + y ^ 2 + z ^ 2)) = 0 := by
    let v := x • stdBasis 0 + y • stdBasis 1 + z • stdBasis 2
    have h₀ : v 0 = x := by
      simp [v, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply]
    have h₁ : v 1 = y := by
      simp [v, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply]
    have h₂ : v 2 = z := by
      simp [v, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply]
    have hn : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [norm_sq_vec3, h₀, h₁, h₂]
    have hv : v ∈ Metric.ball (0 : Vec3) R := by
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg v]
    simpa only [ninePoly_formula, hn, h₀, h₁, h₂] using ha v hv
  have e₀ := he 0 0 0 (by norm_num)
  have e₁ := he (1 / 2) 0 0 (by norm_num)
  have e₂ := he (-(1 / 2)) 0 0 (by norm_num)
  have e₃ := he (1 / 4) 0 0 (by norm_num)
  have e₄ := he 0 (1 / 2) 0 (by norm_num)
  have e₅ := he 0 (-(1 / 2)) 0 (by norm_num)
  have e₆ := he 0 0 (1 / 2) (by norm_num)
  have e₇ := he (1 / 4) (1 / 4) 0 (by norm_num)
  have e₈ := he (1 / 4) 0 (1 / 4) (by norm_num)
  norm_num at e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  have h₀ : a 0 = 0 := by linarith only [e₀]
  have h₃ : a 3 = 0 := by linarith only [e₄, e₅]
  have h₇ : a 7 = 0 := by linarith only [h₀, h₃, e₄]
  have h₅ : a 5 = 0 := by linarith only [h₀, h₇, e₆]
  have h₁ : a 1 = 0 := by linarith only [h₀, h₇, e₁, e₂]
  have h₂ : a 2 = 0 := by linarith only [h₀, h₁, h₇, e₁, e₃]
  have h₈ : a 8 = 0 := by linarith only [h₀, h₁, h₂, h₇, e₁]
  have h₄ : a 4 = 0 := by
    linarith only [h₀, h₁, h₂, h₃, h₇, h₈, e₇]
  have h₆ : a 6 = 0 := by
    linarith only [h₀, h₁, h₂, h₅, h₇, h₈, e₈]
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇
  · exact h₈

lemma nineEnergy_zero {R : ℝ} {g : Vec3 → ℝ} (hg : Continuous g)
    (hz : nineEnergy R g = 0) :
    ∀ v ∈ Metric.ball (0 : Vec3) R, g v = 0 := by
  intro v hv
  by_contra hn
  have hp : 0 < g v ^ 2 := sq_pos_of_ne_zero hn
  let c := g v ^ 2 / 2
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < g v ^ 2 := by unfold c; linarith
  have ho : IsOpen (Metric.ball (0 : Vec3) R ∩ {w | c < g w ^ 2}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (hg.pow 2))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ⟨hv, hc'⟩)
  have hsub : Metric.ball v δ ⊆ Metric.ball (0 : Vec3) R :=
    fun w hw => (hd hw).1
  have hi : IntegrableOn (fun w => g w ^ 2) (Metric.ball (0 : Vec3) R) :=
    nineBallInt R (hg.pow 2)
  have hci : IntegrableOn (fun _ : Vec3 => c) (Metric.ball v δ) := by
    have hci' : IntegrableOn (fun _ : Vec3 => c) (Metric.closedBall v δ) :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact hci'.mono_set Metric.ball_subset_closedBall
  have hle : (∫ _w in Metric.ball v δ, c) ≤ nineEnergy R g := by
    calc
      _ ≤ ∫ w in Metric.ball v δ, g w ^ 2 := by
        apply integral_mono_ae hci (hi.mono_set hsub)
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
        exact (hd hw).2.le
      _ ≤ _ := setIntegral_mono_set hi
        (Eventually.of_forall fun w => sq_nonneg (g w))
        (Eventually.of_forall fun w hw => hsub hw)
  have hfin : volume (Metric.ball v δ) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall v δ).measure_lt_top
  have hpos : 0 < volume (Metric.ball v δ) :=
    Metric.isOpen_ball.measure_pos volume ⟨v, Metric.mem_ball_self hδ⟩
  have hreal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [setIntegral_const, smul_eq_mul, Measure.real, hz] at hle
  exact (mul_pos hreal hc).not_ge hle

noncomputable def nineGram (R : ℝ) :
    (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun a i := ∫ v, ninePoly a v * nineBasis v i ∂nineBall R
  map_add' a b := by
    funext i
    have he (v : Vec3) : ninePoly (a + b) v = ninePoly a v + ninePoly b v := by
      simp only [ninePoly, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [Pi.add_apply, he, add_mul]
    exact integral_add
      (nineBallInt R ((ninePoly_cont a).mul (nineBasis_cont i)))
      (nineBallInt R ((ninePoly_cont b).mul (nineBasis_cont i)))
  map_smul' c a := by
    funext i
    have he (v : Vec3) : ninePoly (c • a) v = c * ninePoly a v := by
      simp only [ninePoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    change (∫ v, ninePoly (c • a) v * nineBasis v i ∂nineBall R) =
      c * ∫ v, ninePoly a v * nineBasis v i ∂nineBall R
    simp only [he, mul_assoc, integral_const_mul]

lemma nineGram_formula (R : ℝ) (a b : Fin 9 → ℝ) :
    (∫ v, ninePoly a v * ninePoly b v ∂nineBall R) =
      ∑ i, b i * nineGram R a i := by
  have he : (fun v => ninePoly a v * ninePoly b v) =
      fun v => ∑ i, b i * (ninePoly a v * nineBasis v i) := by
    funext v
    rw [show ninePoly b v = ∑ i, b i * nineBasis v i from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : Fin 9) :
      Integrable (fun v => b i * (ninePoly a v * nineBasis v i)) (nineBall R) :=
    (nineBallInt R ((ninePoly_cont a).mul (nineBasis_cont i))).const_mul (b i)
  rw [he, integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]
  rfl

def NineDual (R : ℝ) (ψ : Fin 9 → NineVel) : Prop :=
  ∀ j (a : Fin 9 → ℝ),
    (∫ v, ψ j v * ninePoly a v ∂nineBall R) = a j

lemma nineDual_exists {R : ℝ} (hR : 1 ≤ R) :
    ∃ ψ : Fin 9 → NineVel, (∀ j, Continuous (ψ j)) ∧ NineDual R ψ := by
  have hinj : Function.Injective (nineGram R) := by
    intro a b hab
    have hz : nineGram R (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have he : nineEnergy R (ninePoly (a - b)) = 0 := by
      unfold nineEnergy
      simp only [sq, nineGram_formula, hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact sub_eq_zero.mp
      (ninePoly_unique hR (a - b) (nineEnergy_zero (ninePoly_cont _) he))
  have hsurj : Function.Surjective (nineGram R) :=
    LinearMap.injective_iff_surjective.mp hinj
  have hex (j : Fin 9) :
      ∃ a, nineGram R a = fun i => if i = j then (1 : ℝ) else 0 :=
    hsurj _
  choose a ha using hex
  refine ⟨fun j => ninePoly (a j), fun j => ninePoly_cont _, ?_⟩
  intro j b
  rw [nineGram_formula, ha]
  simp

noncomputable def nineFluid (u : Fin 5 → ℝ) : Vec3 → ℝ :=
  ninePoly (nineTime u)

lemma nineFluid_formula (u : Fin 5 → ℝ) (v : Vec3) :
    nineFluid u v =
      u 0 + u 1 * v 0 + u 2 * v 1 + u 3 * v 2 + u 4 * ‖v‖ ^ 2 := by
  simp [nineFluid, ninePoly_formula, nineTime] <;> ring

lemma nineFluid_flux (u : Fin 5 → ℝ) (v : Vec3) :
    v 0 * nineFluid u v = ninePoly (nineSpace u) v := by
  rw [nineFluid_formula, ninePoly_formula]
  simp [nineSpace] <;> ring

lemma nineDual_flux {R : ℝ} {ψ : Fin 9 → NineVel} (hd : NineDual R ψ)
    (j : Fin 9) (u : Fin 5 → ℝ) :
    (∫ v, nineFluxTest (ψ j) v * nineFluid u v ∂nineBall R) = nineSpace u j := by
  have he (v : Vec3) :
      nineFluxTest (ψ j) v * nineFluid u v =
        ψ j v * ninePoly (nineSpace u) v := by
    rw [← nineFluid_flux]
    unfold nineFluxTest
    ring
  simp only [he]
  exact hd j (nineSpace u)

/- Estimates for velocity moments. -/

lemma nineCS {R B : ℝ} {f g : Vec3 → ℝ}
    (hf : MemLp f 2 (nineBall R)) (hg : MemLp g 2 (nineBall R))
    (hB : 1 + nineEnergy R f ≤ B) :
    ENNReal.ofReal ((∫ v, f v * g v ∂nineBall R) ^ 2) ≤
      ENNReal.ofReal B * ∫⁻ v, ENNReal.ofReal (g v ^ 2) ∂nineBall R := by
  let A := 1 + nineEnergy R f
  let b := ∫ v, f v * g v ∂nineBall R
  have hA : 0 < A := by
    unfold A
    linarith [nineEnergy_nonneg R f]
  have hi : Integrable (fun v => f v * g v) (nineBall R) := hf.integrable_mul hg
  have hs : 0 ≤ ∫ v, (A ^ 2 * g v ^ 2 + b ^ 2 * f v ^ 2 -
      (2 * A * b) * (f v * g v)) ∂nineBall R := by
    apply integral_nonneg
    intro v
    change 0 ≤ A ^ 2 * g v ^ 2 + b ^ 2 * f v ^ 2 - 2 * A * b * (f v * g v)
    nlinarith only [sq_nonneg (A * g v - b * f v)]
  have ig : Integrable (fun v => A ^ 2 * g v ^ 2) (nineBall R) :=
    hg.integrable_sq.const_mul _
  have jf : Integrable (fun v => b ^ 2 * f v ^ 2) (nineBall R) :=
    hf.integrable_sq.const_mul _
  have isum : Integrable (fun v => A ^ 2 * g v ^ 2 + b ^ 2 * f v ^ 2)
      (nineBall R) := ig.add jf
  have ip : Integrable (fun v => 2 * A * b * (f v * g v)) (nineBall R) :=
    hi.const_mul _
  rw [integral_sub isum ip, integral_add ig jf,
    integral_const_mul, integral_const_mul, integral_const_mul] at hs
  change 0 ≤ A ^ 2 * nineEnergy R g + b ^ 2 * nineEnergy R f -
    2 * A * b * b at hs
  have he : nineEnergy R f = A - 1 := by unfold A; ring
  rw [he] at hs
  have hmain : b ^ 2 ≤ A * nineEnergy R g := by
    apply le_of_mul_le_mul_left _ hA
    nlinarith only [hs, sq_nonneg b]
  have hB' : 0 ≤ B := hA.le.trans hB
  rw [← nineEnergy_eq hg, ← ENNReal.ofReal_mul hB']
  exact ENNReal.ofReal_le_ofReal
    (hmain.trans (mul_le_mul_of_nonneg_right hB (nineEnergy_nonneg R g)))

lemma ninePhiLp {p ρ θ R : ℝ} {F : NineVel}
    (hm : Measurable F) (hn : NineNear p ρ θ R F) :
    MemLp (ninePhi ρ θ F) 2 (nineBall R) := by
  have hφ : Measurable (ninePhi ρ θ F) := by
    unfold ninePhi
    apply Measurable.log
    exact hm.div (by unfold maxwellian; fun_prop)
  apply (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mpr
  have hi := nineBallInt R (g := fun _ => (1 : ℝ)) continuous_const
  apply hi.mono' (hφ.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hn,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hball
  have hvR : ‖v‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  have hlog : |ninePhi ρ θ F v| ≤ 1 := (hv.2 hvR).2.2
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hlog

lemma nineCancel {c d : ℝ} {X Y : ℝ≥0∞} (hc : 0 < c)
    (h : ENNReal.ofReal c * X ≤ ENNReal.ofReal d * Y) :
    X ≤ ENNReal.ofReal (c⁻¹ * d) * Y := by
  calc
    X = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * X) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
        inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal d * Y) :=
      mul_le_mul_of_nonneg_left h bot_le
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]

lemma nineChain {A B C : ℝ} {X Y Z : ℝ≥0∞}
    (hA : 0 ≤ A) (hC : A * B ≤ C)
    (hX : X ≤ ENNReal.ofReal A * Y) (hY : Y ≤ ENNReal.ofReal B * Z) :
    X ≤ ENNReal.ofReal C * Z := by
  refine hX.trans ?_
  calc
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B * Z) :=
      mul_le_mul_of_nonneg_left hY bot_le
    _ = ENNReal.ofReal (A * B) * Z := by
      rw [ENNReal.ofReal_mul hA, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC) bot_le

lemma nineBall_le (R : ℝ) (g : Vec3 → ℝ≥0∞) :
    (∫⁻ v, g v ∂nineBall R) ≤ ∫⁻ v, g v := by
  have h : (∫⁻ v in Metric.ball (0 : Vec3) R, g v) ≤
      ∫⁻ v in (univ : Set Vec3), g v :=
    lintegral_mono_set (subset_univ _)
  simpa only [Measure.restrict_univ] using h

lemma ninePhiEntropy {p ρ θ R m : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hm : 0 < m) (hmin : ∀ v : Vec3, ‖v‖ < R → m ≤ maxwellian ρ 0 θ v)
    {F : NineVel} (hn : NineNear p ρ θ R F) :
    (∫⁻ v, ENNReal.ofReal (ninePhi ρ θ F v ^ 2) ∂nineBall R) ≤
      ENNReal.ofReal (m⁻¹ * 32) *
        ∫⁻ v, ENNReal.ofReal (relDensity (F v) (maxwellian ρ 0 θ v)) := by
  apply nineCancel hm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (nineBall_le R _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hn,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hball
  have hvR : ‖v‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨hl, hu, _⟩ := hv.2 hvR
  rw [← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (hmin v hvR) (sq_nonneg _)).trans
      (nineLogEntropy (maxwellian_pos hρ hθ 0 v) hl hu))

lemma nineTestConstant (R : ℝ) (ψ : Fin 9 → NineVel) :
    ∃ B ≥ (1 : ℝ), ∀ j,
      1 + nineEnergy R (ψ j) ≤ B ∧
      1 + nineEnergy R (nineFluxTest (ψ j)) ≤ B := by
  let b := fun j => nineEnergy R (ψ j) + nineEnergy R (nineFluxTest (ψ j))
  have hb (j : Fin 9) : 0 ≤ b j :=
    add_nonneg (nineEnergy_nonneg _ _) (nineEnergy_nonneg _ _)
  refine ⟨1 + ∑ j, b j, le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => hb j), ?_⟩
  intro j
  have h := Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_univ j)
  have h' : nineEnergy R (ψ j) + nineEnergy R (nineFluxTest (ψ j)) ≤
      ∑ i, b i := h
  constructor <;> linarith [nineEnergy_nonneg R (ψ j),
    nineEnergy_nonneg R (nineFluxTest (ψ j))]

lemma nineErrorMoment {ρ θ R B : ℝ} {F φ : NineVel} {u : Fin 5 → ℝ}
    (hφ : Continuous φ) (hB : 1 + nineEnergy R φ ≤ B)
    (hl : MemLp (ninePhi ρ θ F) 2 (nineBall R))
    {c : ℝ} (hc : (∫ v, φ v * nineFluid u v ∂nineBall R) = c) :
    ENNReal.ofReal ((c - nineMoment ρ θ R φ F) ^ 2) ≤
      ENNReal.ofReal B *
        ∫⁻ v, ENNReal.ofReal ((ninePhi ρ θ F v - nineFluid u v) ^ 2) ∂nineBall R := by
  have hp := nineBallLp R hφ
  have hu : MemLp (nineFluid u) 2 (nineBall R) :=
    nineBallLp R (ninePoly_cont _)
  have he : c - nineMoment ρ θ R φ F =
      -(∫ v, φ v * (ninePhi ρ θ F v - nineFluid u v) ∂nineBall R) := by
    have hi₁ : Integrable (fun v => φ v * ninePhi ρ θ F v) (nineBall R) :=
      hp.integrable_mul hl
    have hi₂ : Integrable (fun v => φ v * nineFluid u v) (nineBall R) :=
      hp.integrable_mul hu
    simp only [mul_sub]
    rw [integral_sub hi₁ hi₂, hc]
    change c - nineMoment ρ θ R φ F = -(nineMoment ρ θ R φ F - c)
    ring
  rw [he, neg_sq]
  exact nineCS hp (hl.sub hu) hB

/- The quadratic form restricted to collisions within the ball. -/

open scoped Classical in
noncomputable def nineForm (S : Set Vec3) (φ : NineVel) : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ *
      (if v ∈ S ∧ w ∈ S ∧ vPost v w σ.1 ∈ S ∧ wPost v w σ.1 ∈ S
       then ENNReal.ofReal (collDiff φ v w σ.1 ^ 2) else 0) ∂sphereProb

lemma nineCollisionLog {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (F : NineVel) (v w : Vec3) (σ : Sphere2)
    (hv : 0 < F v) (hw : 0 < F w)
    (hv' : 0 < F (vPost v w σ.1)) (hw' : 0 < F (wPost v w σ.1)) :
    collDiff (ninePhi ρ θ F) v w σ.1 =
      -(Real.log (F v * F w) -
        Real.log (F (vPost v w σ.1) * F (wPost v w σ.1))) := by
  have hM (u : Vec3) := (maxwellian_pos hρ hθ 0 u).ne'
  have he := congrArg Real.log (maxwellian_mul_post ρ θ 0 v w σ)
  rw [Real.log_mul (hM _) (hM _), Real.log_mul (hM _) (hM _)] at he
  unfold collDiff ninePhi
  rw [Real.log_div hv'.ne' (hM _), Real.log_div hw'.ne' (hM _),
    Real.log_div hv.ne' (hM _), Real.log_div hw.ne' (hM _),
    Real.log_mul hv.ne' hw.ne', Real.log_mul hv'.ne' hw'.ne']
  linarith only [he]

lemma nineForm_le {ρ θ m : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hm : 0 < m) {S : Set Vec3} {F : NineVel}
    (hF : ∀ v ∈ S, m ≤ F v) :
    nineForm S (ninePhi ρ θ F) ≤
      ENNReal.ofReal ((m ^ 2)⁻¹ * 4) * entProd F := by
  classical
  have hc := sq_pos_of_pos hm
  apply nineCancel hc
  have h4 : ENNReal.ofReal 4 * (1 / 4 : ℝ≥0∞) = 1 := by
    rw [show ENNReal.ofReal 4 = 4 by norm_num]
    change (4 : ℝ≥0∞) * (1 * (4 : ℝ≥0∞)⁻¹) = 1
    rw [one_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  unfold entProd nineForm
  rw [← mul_assoc, h4, one_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro σ
  dsimp only
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  split_ifs with h
  · obtain ⟨hv, hw, hv', hw'⟩ := h
    have ha : m ^ 2 ≤ F v * F w := by
      rw [sq]
      exact mul_le_mul (hF v hv) (hF w hw) hm.le (hm.le.trans (hF v hv))
    have hb : m ^ 2 ≤ F (vPost v w σ.1) * F (wPost v w σ.1) := by
      rw [sq]
      exact mul_le_mul (hF _ hv') (hF _ hw') hm.le (hm.le.trans (hF _ hv'))
    rw [← ENNReal.ofReal_mul hc.le,
      nineCollisionLog hρ hθ F v w σ (hm.trans_le (hF _ hv))
        (hm.trans_le (hF _ hw)) (hm.trans_le (hF _ hv')) (hm.trans_le (hF _ hw')),
      neg_sq]
    exact nineDissipLog hc ha hb
  · rw [mul_zero]
    exact bot_le

set_option maxHeartbeats 1200000 in
lemma ninePostZero (bad : Vec3 × Vec3 → ℝ≥0∞) (hb : Measurable bad)
    (h : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, bad (v, w) = 0) :
    ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, ∀ᵐ σ : Sphere2 ∂sphereProb,
      ‖v - w‖ ≤ 0 ∨ bad (vPost v w σ.1, wPost v w σ.1) = 0 := by
  let Z : Vec3 → Vec3 → Sphere2 → ℝ≥0∞ := fun v w σ =>
    ENNReal.ofReal ‖v - w‖ * bad (vPost v w σ.1, wPost v w σ.1)
  have hpost : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      (vPost q.1.1 q.1.2 q.2.1, wPost q.1.1 q.1.2 q.2.1)) := by
    unfold vPost wPost
    fun_prop
  have hdist : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖) := by fun_prop
  have hZ : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      Z q.1.1 q.1.2 q.2) := by
    have hbp := hb.comp hpost
    exact hdist.mul hbp
  have hZw : Measurable (fun q : Vec3 × Vec3 =>
      ∫⁻ σ : Sphere2, Z q.1 q.2 σ ∂sphereProb) :=
    hZ.lintegral_prod_right'
  have hZv : Measurable (fun v : Vec3 =>
      ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Z v w σ ∂sphereProb) :=
    hZw.lintegral_prod_right'
  have hex := collision_exchange_lintegral
    (fun v w _ _ => bad (v, w)) (hb.comp measurable_fst)
  have hz : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      Z v w σ ∂sphereProb) = 0 := by
    refine hex.symm.trans ?_
    calc
      _ = ∫⁻ _v : Vec3, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [h] with v hv
        calc
          _ = ∫⁻ _w : Vec3, (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            filter_upwards [hv] with w hw
            simp only [hw, mul_zero, lintegral_zero]
          _ = 0 := lintegral_zero
      _ = 0 := lintegral_zero
  have hv₀ := (lintegral_eq_zero_iff hZv).mp hz
  filter_upwards [hv₀] with v hv
  have hm₁ : Measurable (fun w : Vec3 =>
      ∫⁻ σ : Sphere2, Z v w σ ∂sphereProb) := by
    have ht := hZw.comp
      (show Measurable (fun w : Vec3 => (v, w)) by fun_prop)
    exact ht
  have hw₀ := (lintegral_eq_zero_iff hm₁).mp hv
  filter_upwards [hw₀] with w hw
  have hm₂ : Measurable (fun σ : Sphere2 => Z v w σ) := by
    have ht := hZ.comp
      (show Measurable (fun σ : Sphere2 => ((v, w), σ)) by fun_prop)
    exact ht
  have hσ₀ := (lintegral_eq_zero_iff hm₂).mp hw
  filter_upwards [hσ₀] with σ hσ
  change ENNReal.ofReal ‖v - w‖ *
    bad (vPost v w σ.1, wPost v w σ.1) = 0 at hσ
  rcases mul_eq_zero.mp hσ with h₁ | h₂
  · exact Or.inl (ENNReal.ofReal_eq_zero.mp h₁)
  · exact Or.inr h₂

lemma nineForm_full {R : ℝ} {S : Set Vec3}
    (hS : MeasurableSet S) (hae : ∀ᵐ v ∂nineBall R, v ∈ S)
    (φ : NineVel) :
    nineForm (Metric.ball (0 : Vec3) R) φ ≤ nineForm S φ := by
  classical
  let B := Metric.ball (0 : Vec3) R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hs : ∀ᵐ v : Vec3 ∂volume, v ∈ B → v ∈ S :=
    (ae_restrict_iff' hB).mp hae
  let U := (B ×ˢ B) \ (S ×ˢ S)
  let bad : Vec3 × Vec3 → ℝ≥0∞ := U.indicator (fun _ => 1)
  have hU : MeasurableSet U := (hB.prod hB).diff (hS.prod hS)
  have hb : Measurable bad := measurable_const.indicator hU
  have hz : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, bad (v, w) = 0 := by
    filter_upwards [hs] with v hv
    filter_upwards [hs] with w hw
    have hn : (v, w) ∉ U :=
      fun h => h.2 ⟨hv h.1.1, hw h.1.2⟩
    exact Set.indicator_of_notMem hn _
  have hp := ninePostZero bad hb hz
  unfold nineForm
  apply lintegral_mono_ae
  filter_upwards [hs, hp] with v hv hv'
  apply lintegral_mono_ae
  filter_upwards [hs, hv'] with w hw hw'
  apply lintegral_mono_ae
  filter_upwards [hw'] with σ hσ
  rcases hσ with hzero | hpost
  · rw [ENNReal.ofReal_eq_zero.mpr hzero, zero_mul, zero_mul]
  · apply mul_le_mul_of_nonneg_left _ bot_le
    by_cases h : v ∈ B ∧ w ∈ B ∧ vPost v w σ.1 ∈ B ∧ wPost v w σ.1 ∈ B
    · have hpair : (vPost v w σ.1, wPost v w σ.1) ∈ S ×ˢ S := by
        by_contra hn
        have hu : (vPost v w σ.1, wPost v w σ.1) ∈ U :=
          ⟨⟨h.2.2.1, h.2.2.2⟩, hn⟩
        unfold bad at hpost
        rw [Set.indicator_of_mem hu] at hpost
        exact one_ne_zero hpost
      have h' : v ∈ S ∧ w ∈ S ∧ vPost v w σ.1 ∈ S ∧ wPost v w σ.1 ∈ S :=
        ⟨hv h.1, hw h.2.1, hpair.1, hpair.2⟩
      change (if v ∈ B ∧ w ∈ B ∧ vPost v w σ.1 ∈ B ∧ wPost v w σ.1 ∈ B
        then ENNReal.ofReal (collDiff φ v w σ.1 ^ 2) else 0) ≤ _
      rw [if_pos h, if_pos h']
    · change (if v ∈ B ∧ w ∈ B ∧ vPost v w σ.1 ∈ B ∧ wPost v w σ.1 ∈ B
        then ENNReal.ofReal (collDiff φ v w σ.1 ^ 2) else 0) ≤ _
      rw [if_neg h]
      exact bot_le

lemma nineFluid_invariant (u : Fin 5 → ℝ) (v w : Vec3) (σ : Sphere2) :
    collDiff (nineFluid u) v w σ.1 = 0 := by
  have hcoord (i : Fin 3) :
      vPost v w σ.1 i + wPost v w σ.1 i = v i + w i := by
    have h := congrArg (fun z : Vec3 => z i) (vPost_add_wPost v w σ.1)
    simpa using h
  unfold collDiff
  simp only [nineFluid_formula]
  linear_combination u 1 * hcoord 0 + u 2 * hcoord 1 +
    u 3 * hcoord 2 + u 4 * norm_sq_vPost_add_wPost v w σ

lemma nineForm_rescale (S : Set Vec3) (φ : NineVel)
    (u : Fin 5 → ℝ) (c : ℝ) :
    nineForm S (fun v => c * (φ v - nineFluid u v)) =
      ENNReal.ofReal (c ^ 2) * nineForm S φ := by
  classical
  unfold nineForm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  try dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  try dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro σ
  try dsimp only
  have he : collDiff (fun z => c * (φ z - nineFluid u z)) v w σ.1 =
      c * collDiff φ v w σ.1 := by
    have h := nineFluid_invariant u v w σ
    unfold collDiff at h ⊢
    linear_combination -c * h
  rw [mul_left_comm (ENNReal.ofReal (c ^ 2))]
  split_ifs
  · rw [he, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  · simp only [mul_zero]

/- Free paths and the measure on a square times the ball. -/

noncomputable def ninePath (z : Phase) (t : ℝ) : NinePoint :=
  (t, z.1 + t * z.2 0)

noncomputable abbrev nineJoint (s x r R : ℝ) :
    Measure (NinePoint × Vec3) :=
  (volume.restrict (nineSquare s x r)).prod (nineBall R)

end DiffusionWaves
