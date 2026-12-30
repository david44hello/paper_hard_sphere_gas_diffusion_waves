-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxF

public import DiffusionWaves.Kinetic.FluidBoundsAuxM

public import GasFollowsEuler.Steps.GrowthAux

import Mathlib.Tactic

@[expose] public section

/-!
# The moments of the mean of a gas

The deviation of a gas from `M`, cut off outside of a time interval, its moments, and the moments of the means over squares.
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- A gas near `M` for the times `a ≤ t < b`. -/
structure Gs (p ε a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  hp : 6 < p
  ha : 0 ≤ a
  hab : a + 2 < b
  hε : 0 ≤ ε
  sol : IsSolution 1 p 0 (Ici 0) f f₀
  near : ∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε

/-- The deviation `f - M` for the times in `[a, b)`, and zero for the other times. -/
noncomputable def DD (a b : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ := (Ico a b).indicator (fun t => f t z - stdGas z.2) t

/-- The moments of the deviation. -/
noncomputable def qm (a b : ℝ) (f : ℝ → Phase → ℝ) (k : Fin 9) (t x : ℝ) : ℝ := mF (fun v => DD a b f t (x, v)) k

/-- The constant in the bound for the moments. -/
noncomputable def cq (p : ℝ) : ℝ := 3 * ∫ v : Vec3, ang v ^ (-(p - 3))

lemma cq_nonneg (p : ℝ) : 0 ≤ cq p := by
  unfold cq
  have : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  positivity

lemma mF_le {p K : ℝ} {F : Vec3 → ℝ} (hF : PBd p K F) (hp : 6 < p) (k : Fin 9) : |mF F k| ≤ cq p * K := by
  have h1 := hF.abs_integral_mul_le (k := 3) (Φ := 3) (P := phi k) (by linarith) fun v => by rw [rp3]; exact phi_bd k v
  have h2 := hF.wInt_le (k := 3) (by linarith)
  unfold mF cq
  linarith

variable {p ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma DD_meas (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (DD a b f)) := by
  have h1 : Measurable fun q : ℝ × Phase => f q.1 q.2 - stdGas q.2.2 :=
    hf.sub (CorrAux.continuous_stdGas.measurable.comp (measurable_snd.comp measurable_snd))
  have h2 : MeasurableSet {q : ℝ × Phase | q.1 ∈ Ico a b} := measurable_fst measurableSet_Ico
  have e : Function.uncurry (DD a b f) = {q : ℝ × Phase | q.1 ∈ Ico a b}.indicator fun q => f q.1 q.2 - stdGas q.2.2 := by
    funext q
    by_cases hq : q.1 ∈ Ico a b
    · rw [indicator_of_mem (show q ∈ {q : ℝ × Phase | q.1 ∈ Ico a b} from hq)]
      simp only [Function.uncurry, DD]
      rw [indicator_of_mem hq]
    · rw [indicator_of_notMem (show q ∉ {q : ℝ × Phase | q.1 ∈ Ico a b} from hq)]
      simp only [Function.uncurry, DD]
      rw [indicator_of_notMem hq]
  rw [e]
  exact h1.indicator h2

lemma DD_bd' {η : ℝ} (hη : 0 ≤ η) {t : ℝ} (h : t ∈ Ico a b → phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal η) :
    ∀ᵐ z : Phase, |DD a b f t z| ≤ η * ang z.2 ^ (-p) := by
  by_cases ht : t ∈ Ico a b
  · filter_upwards [PacketAux.phase_bound_ae hη (h ht)] with z hz
    unfold DD
    rw [indicator_of_mem ht, Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _), mul_comm]
    exact hz
  · refine Eventually.of_forall fun z => ?_
    unfold DD
    rw [indicator_of_notMem ht, abs_zero]
    exact mul_nonneg hη (Real.rpow_nonneg (ang_pos _).le _)

lemma Gs.DD_bd (h : Gs p ε a b f f₀) (t : ℝ) : ∀ᵐ z : Phase, |DD a b f t z| ≤ ε * ang z.2 ^ (-p) := DD_bd' h.hε (h.near t)

lemma DD_pbd (hf : Measurable (Function.uncurry f)) {η : ℝ} {t : ℝ} (h : ∀ᵐ z : Phase, |DD a b f t z| ≤ η * ang z.2 ^ (-p)) :
    ∀ᵐ x : ℝ, PBd p η fun v => DD a b f t (x, v) := by
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact ⟨(DD_meas hf).comp (by fun_prop : Measurable fun v : Vec3 => (t, ((x, v) : Phase))), hx⟩

lemma qm_meas (hf : Measurable (Function.uncurry f)) (k : Fin 9) : Measurable (Function.uncurry (qm a b f k)) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => DD a b f q.1.1 (q.1.2, q.2) * phi k q.2 :=
    ((DD_meas hf).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase)))).mul
      ((phi_meas k).comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma qm_le (hp : 6 < p) (hf : Measurable (Function.uncurry f)) {η : ℝ} {t : ℝ} (h : ∀ᵐ z : Phase, |DD a b f t z| ≤ η * ang z.2 ^ (-p))
    (k : Fin 9) : ∀ᵐ x : ℝ, |qm a b f k t x| ≤ cq p * η := by
  filter_upwards [DD_pbd hf h] with x hx
  exact mF_le hx hp k

lemma Gs.qm_av (h : Gs p ε a b f f₀) (k : Fin 9) : Av (cq p * ε) (qm a b f k) := by
  refine ⟨qm_meas h.sol.meas k, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun t => qm_le h.hp h.sol.meas (h.DD_bd t) k)
  exact measurableSet_le (continuous_abs.measurable.comp (qm_meas h.sol.meas k)) measurable_const

/-- The moments of the means. -/
noncomputable def mm (a b : ℝ) (f : ℝ → Phase → ℝ) (k : Fin 9) : ℝ → ℝ → ℝ := Mol chi chi (qm a b f k)

/-- The mean of the deviation. -/
noncomputable def DM (a b : ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) (v : Vec3) : ℝ :=
  ∫ r : ℝ × ℝ, chi r.1 * chi r.2 * DD a b f (t - r.1) (x - r.2, v)

/-- The shift of the variables preserves the measure. -/
lemma shift_all (t x : ℝ) : MeasurePreserving (fun q : (ℝ × ℝ) × Vec3 => (t - q.1.1, ((x - q.1.2, q.2) : Phase))) volume volume := by
  have h1 := ((Measure.measurePreserving_sub_left (volume : Measure ℝ) t).prod (Measure.measurePreserving_sub_left (volume : Measure ℝ) x)).prod
    (MeasurePreserving.id (volume : Measure Vec3))
  exact (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure Vec3)).comp h1

lemma chi_meas : Measurable chi := ts_chi.smooth.continuous.measurable

lemma chi_integrable : Integrable chi := ts_chi.smooth.continuous.integrable_of_hasCompactSupport ts_chi.compact

lemma chi2_int : Integrable fun r : ℝ × ℝ => chi r.1 * chi r.2 := chi_integrable.mul_prod chi_integrable

lemma chi2_one : ∫ r : ℝ × ℝ, chi r.1 * chi r.2 = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_mul, chi_int, one_mul]

section Fubini

variable (h : Gs p ε a b f f₀) (t x : ℝ)

include h

lemma Gs.DD_all : ∀ᵐ q : (ℝ × ℝ) × Vec3, |DD a b f (t - q.1.1) (x - q.1.2, q.2)| ≤ ε * ang q.2 ^ (-p) := by
  have h1 : ∀ᵐ q : ℝ × Phase, |DD a b f q.1 q.2| ≤ ε * ang q.2.2 ^ (-p) := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun t => h.DD_bd t)
    exact measurableSet_le (continuous_abs.measurable.comp (DD_meas h.sol.meas))
      (((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const _).const_mul _)
  exact (shift_all t x).quasiMeasurePreserving.ae h1

lemma Gs.DDt_meas : Measurable fun q : (ℝ × ℝ) × Vec3 => chi q.1.1 * chi q.1.2 * DD a b f (t - q.1.1) (x - q.1.2, q.2) :=
  ((chi_meas.comp (by fun_prop)).mul (chi_meas.comp (by fun_prop))).mul
    ((DD_meas h.sol.meas).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (t - q.1.1, ((x - q.1.2, q.2) : Phase))))

lemma Gs.DDt_slice : ∀ᵐ v : Vec3, ∀ᵐ r : ℝ × ℝ, |DD a b f (t - r.1) (x - r.2, v)| ≤ ε * ang v ^ (-p) := by
  have h1 := h.DD_all t x
  rw [Measure.volume_eq_prod] at h1
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure (ℝ × ℝ)))).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

lemma Gs.DDt_int : ∀ᵐ v : Vec3, Integrable (fun r : ℝ × ℝ => chi r.1 * chi r.2 * DD a b f (t - r.1) (x - r.2, v)) ∧
    |DM a b f t x v| ≤ ε * ang v ^ (-p) := by
  filter_upwards [h.DDt_slice t x] with v hv
  have hd := chi2_int.mul_const (ε * ang v ^ (-p))
  have hb : ∀ᵐ r : ℝ × ℝ, ‖chi r.1 * chi r.2 * DD a b f (t - r.1) (x - r.2, v)‖ ≤ chi r.1 * chi r.2 * (ε * ang v ^ (-p)) := by
    filter_upwards [hv] with r hr
    have h1 := mul_nonneg (chi_nonneg r.1) (chi_nonneg r.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    gcongr
  refine ⟨hd.mono' ((h.DDt_meas t x).comp measurable_prodMk_right).aestronglyMeasurable hb, ?_⟩
  unfold DM
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hd hb).trans (le_of_eq ?_)
  rw [integral_mul_const, chi2_one, one_mul]

lemma Gs.DM_pbd : PBd p ε (DM a b f t x) := by
  refine ⟨?_, (h.DDt_int t x).mono fun v hv => hv.2⟩
  have := ((h.DDt_meas t x).comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (ℝ × ℝ)))
  exact this.measurable

/-- The moments of the mean are the means of the moments. -/
lemma Gs.DM_mom (k : Fin 9) : mF (DM a b f t x) k = mm a b f k t x := by
  have hm : Measurable fun q : (ℝ × ℝ) × Vec3 => chi q.1.1 * chi q.1.2 * DD a b f (t - q.1.1) (x - q.1.2, q.2) * phi k q.2 :=
    (h.DDt_meas t x).mul ((phi_meas k).comp measurable_snd)
  have hg : Integrable fun v : Vec3 => ε * (3 * ang v ^ (-(p - 3))) :=
    ((integrable_ang_rpow_neg (α := p - 3) (by linarith [h.hp])).const_mul 3).const_mul ε
  have hi : Integrable (fun q : (ℝ × ℝ) × Vec3 => chi q.1.1 * chi q.1.2 * DD a b f (t - q.1.1) (x - q.1.2, q.2) * phi k q.2)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure Vec3)) := by
    refine (chi2_int.mul_prod hg).mono' hm.aestronglyMeasurable ?_
    have h1 := h.DD_all t x
    rw [Measure.volume_eq_prod] at h1
    filter_upwards [h1] with q hq
    have h2 := mul_nonneg (chi_nonneg q.1.1) (chi_nonneg q.1.2)
    have h3 := ang_pos q.2
    have h4 : 0 ≤ ε * ang q.2 ^ (-p) := (abs_nonneg _).trans hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h2]
    calc _ ≤ chi q.1.1 * chi q.1.2 * (ε * ang q.2 ^ (-p)) * (3 * ang q.2 ^ 3) := by gcongr; exact phi_bd k q.2
      _ = _ := by
        rw [show -(p - 3) = -p + 3 by ring, Real.rpow_add h3, rp3]; ring
  have h1 : mF (DM a b f t x) k = ∫ v : Vec3, ∫ r : ℝ × ℝ, chi r.1 * chi r.2 * DD a b f (t - r.1) (x - r.2, v) * phi k v := by
    unfold mF DM
    exact integral_congr_ae (Eventually.of_forall fun v => (integral_mul_const _ _).symm)
  rw [h1, ← integral_integral_swap hi]
  have h2 : ∀ r : ℝ × ℝ, (∫ v : Vec3, chi r.1 * chi r.2 * DD a b f (t - r.1) (x - r.2, v) * phi k v) =
      chi r.1 * chi r.2 * qm a b f k (t - r.1) (x - r.2) := by
    intro r
    unfold qm mF
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  simp only [h2]
  have hi2 : Integrable (fun r : ℝ × ℝ => chi r.1 * chi r.2 * qm a b f k (t - r.1) (x - r.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have := hi.integral_prod_left
    simp only [h2] at this
    exact this
  rw [Measure.volume_eq_prod, integral_prod _ hi2]
  rfl

/-- The mean of `f` at the times `t ≥ a + 1`. -/
lemma Gs.moll_eq (ht : t ∈ Ico (a + 1) b) : ∀ᵐ v : Vec3, moll f t (x, v) = stdGas v + DM a b f t x v := by
  filter_upwards [h.DDt_int t x] with v hv
  have h1 : ∀ r : ℝ × ℝ, chi r.1 * chi r.2 * f (t - r.1) (x - r.2, v) =
      chi r.1 * chi r.2 * stdGas v + chi r.1 * chi r.2 * DD a b f (t - r.1) (x - r.2, v) := by
    intro r
    by_cases hr : r.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · have h2 : t - r.1 ∈ Ico a b := ⟨by linarith [ht.1, hr.2], by linarith [ht.2, hr.1]⟩
      unfold DD
      rw [indicator_of_mem h2]
      ring
    · rw [ts_chi.supp _ hr]; ring
  have i1 := chi2_int.mul_const (stdGas v)
  have i2 : Integrable (fun r : ℝ × ℝ => chi r.1 * chi r.2 * f (t - r.1) (x - r.2, v)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simp only [h1]
    exact i1.add hv.1
  have h3 : moll f t (x, v) = ∫ r : ℝ × ℝ, chi r.1 * chi r.2 * f (t - r.1) (x - r.2, v) := by
    rw [Measure.volume_eq_prod, integral_prod _ i2]
    rfl
  rw [h3]
  simp only [h1]
  rw [integral_add i1 hv.1, integral_mul_const, chi2_one, one_mul]
  rfl

end Fubini

end DiffusionWaves.FB
