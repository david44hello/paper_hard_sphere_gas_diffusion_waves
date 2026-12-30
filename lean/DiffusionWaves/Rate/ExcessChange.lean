-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Excess

public import DiffusionWaves.Line.ScaleGas

public import GasFollowsEuler.Steps.ErrDenseAux

public import GasFollowsEuler.Steps.EntropyCutoffAuxB

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open GasFollowsEuler.ErrDenseAux (PBd)

open scoped ENNReal Topology

/-- The integral over an interval of `x` of the moment with the weight `P`. -/
noncomputable def boxMoment (D : Phase → ℝ) (y₁ y₂ : ℝ) (P : Vec3 → ℝ) : ℝ := ∫ y in y₁..y₂, ∫ w : Vec3, D (y, w) * P w

private lemma vel_change {s : ℝ} (hs : 0 < s) (U : Vec3) (F : Vec3 → ℝ) : ∫ v : Vec3, F (s • v + U) = (s ^ 3)⁻¹ * ∫ w, F w := by
  have h := Measure.integral_comp_smul (volume : Measure Vec3) (fun w => F (w + U)) s
  rw [h, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hs 3)), smul_eq_mul,
    integral_add_right_eq_self (μ := (volume : Measure Vec3)) F U]

/-- A weight that grows at most like `|v|²`. -/
def QuadWeight (P : Vec3 → ℝ) : Prop := Measurable P ∧ ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ v, |P v| ≤ Φ * ang v ^ (2 : ℝ)

private lemma one_le_ang_two (v : Vec3) : 1 ≤ ang v ^ (2 : ℝ) := Real.one_le_rpow (one_le_ang v) (by norm_num)

lemma quad_one : QuadWeight fun _ => 1 := ⟨measurable_const, 1, zero_le_one, fun v => by simpa using one_le_ang_two v⟩

lemma quad_coord (i : Fin 3) : QuadWeight fun v => v i := by
  refine ⟨by fun_prop, 1, zero_le_one, fun v => ?_⟩
  have h1 : |v i| ≤ ang v := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v i).trans (norm_le_ang v)
  rw [Real.rpow_two, one_mul]
  nlinarith [one_le_ang v]

lemma quad_sq : QuadWeight fun v => ‖v‖ ^ 2 := by
  refine ⟨by fun_prop, 1, zero_le_one, fun v => ?_⟩
  rw [Real.rpow_two, one_mul, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_ang v) 2

lemma QuadWeight.lin {P P' : Vec3 → ℝ} (hP : QuadWeight P) (hP' : QuadWeight P') (c : ℝ) : QuadWeight fun v => P v + c * P' v := by
  obtain ⟨hm, Φ, hΦ, hb⟩ := hP
  obtain ⟨hm', Φ', hΦ', hb'⟩ := hP'
  refine ⟨hm.add (hm'.const_mul c), Φ + |c| * Φ', by positivity, fun v => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, add_mul, mul_assoc]
  exact add_le_add (hb v) (mul_le_mul_of_nonneg_left (hb' v) (abs_nonneg c))

variable {p W : ℝ} {D : Phase → ℝ}

private lemma moment_interval (hp : 6 < p) (hD : Measurable D) (hb : ∀ᵐ x : ℝ, PBd p W fun v => D (x, v)) {P : Vec3 → ℝ}
    (hP : QuadWeight P) (y₁ y₂ : ℝ) : IntervalIntegrable (fun y => ∫ w : Vec3, D (y, w) * P w) volume y₁ y₂ := by
  obtain ⟨hPm, Φ, hΦ, hPb⟩ := hP
  have hm : StronglyMeasurable fun y : ℝ => ∫ w : Vec3, D (y, w) * P w :=
    StronglyMeasurable.integral_prod_right' (f := fun z : Phase => D z * P z.2) (hD.mul (hPm.comp measurable_snd)).stronglyMeasurable
  have hbd : ∀ᵐ y : ℝ, ‖∫ w : Vec3, D (y, w) * P w‖ ≤ Φ * (W * ∫ v : Vec3, ang v ^ (-(p - 2))) := by
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs]
    exact (hy.abs_integral_mul_le (k := 2) (by linarith) hPb).trans (mul_le_mul_of_nonneg_left (hy.wInt_le (by linarith)) hΦ)
  exact (intervalIntegrable_const (c := Φ * (W * ∫ v : Vec3, ang v ^ (-(p - 2))))).mono_fun' hm.aestronglyMeasurable
    (ae_restrict_of_ae hbd)

private lemma boxMoment_lin (hp : 6 < p) (hD : Measurable D) (hb : ∀ᵐ x : ℝ, PBd p W fun v => D (x, v)) {P P' : Vec3 → ℝ}
    (hP : QuadWeight P) (hP' : QuadWeight P') (c y₁ y₂ : ℝ) :
    boxMoment D y₁ y₂ (fun v => P v + c * P' v) = boxMoment D y₁ y₂ P + c * boxMoment D y₁ y₂ P' := by
  unfold boxMoment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (moment_interval hp hD hb hP y₁ y₂)
    ((moment_interval hp hD hb hP' y₁ y₂).const_mul c)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hb] with y hy _
  obtain ⟨hPm, Φ, _, hPb⟩ := hP
  obtain ⟨hPm', Φ', _, hPb'⟩ := hP'
  rw [← integral_const_mul, ← integral_add (hy.integrable_mul (k := 2) (by linarith) hPm hPb)
    ((hy.integrable_mul (k := 2) (by linarith) hPm' hPb').const_mul c)]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

private lemma boxMoment_change {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (k : ℝ) (U : Vec3) (D : Phase → ℝ) {P₁ P₂ : Vec3 → ℝ}
    (hP : ∀ v, P₂ (s • v + U) = P₁ v) (x₁ x₂ : ℝ) :
    (∫ x in x₁..x₂, ∫ v : Vec3, k * D (a * x, s • v + U) * P₁ v) = k * (s ^ 3)⁻¹ * a⁻¹ * boxMoment D (a * x₁) (a * x₂) P₂ := by
  have h1 : ∀ x : ℝ, ∫ v : Vec3, k * D (a * x, s • v + U) * P₁ v = k * (s ^ 3)⁻¹ * ∫ w : Vec3, D (a * x, w) * P₂ w := fun x => by
    rw [mul_assoc, ← vel_change hs U (fun w => D (a * x, w) * P₂ w), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hP]; ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => ∫ w : Vec3, D (y, w) * P₂ w) ha.ne', smul_eq_mul]
  unfold boxMoment; ring

/-- The bound for the excess after a change of the units and in a frame that moves. -/
theorem excess_change {a s k K₀ : ℝ} (hp : 6 < p) (ha : 0 < a) (hs : 0 < s) (hk : 0 ≤ k) (U : Vec3) (hK : 0 < K₀) :
    ∃ K > (0 : ℝ), ∀ (f₀ M f₁ M₁ : Phase → ℝ) (W : ℝ), Measurable f₀ → Measurable M →
      (∀ᵐ x : ℝ, PBd p W fun v => f₀ (x, v) - M (x, v)) →
      (∀ x v, f₁ (x, v) - M₁ (x, v) = k * (f₀ (a * x, s • v + U) - M (a * x, s • v + U))) →
      ExcessBound K₀ f₀ M → ExcessBound K f₁ M₁ := by
  set B := k * (s ^ 3)⁻¹ * a⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  set N := 1 + 2 * (|U 0| + |U 1| + |U 2|) + ‖U‖ ^ 2 with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 2 * (|U 0| + |U 1| + |U 2|) + ‖U‖ ^ 2 := by positivity
    linarith
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  refine ⟨B * ((1 + s⁻¹ + s⁻¹ ^ 2) * (N * K₀)) + 1, by positivity, fun f₀ M f₁ M₁ W hf hM hb hrel hE x₁ x₂ hx => ?_⟩
  obtain ⟨e0, e1, e2⟩ := hE (a * x₁) (a * x₂) (mul_lt_mul_of_pos_left hx ha)
  have hNK : 0 < N * K₀ := by positivity
  have hUi : ∀ i : Fin 3, |U i| ≤ N - 1 := fun i => by
    have h0 := abs_nonneg (U 0)
    have h1 := abs_nonneg (U 1)
    have h2 := abs_nonneg (U 2)
    have h3 := sq_nonneg ‖U‖
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  obtain ⟨D, hD⟩ : ∃ D : Phase → ℝ, D = fun z => f₀ z - M z := ⟨_, rfl⟩
  have hDm : Measurable D := hD ▸ hf.sub hM
  have hDb : ∀ᵐ x : ℝ, PBd p W fun v => D (x, v) := by rw [hD]; exact hb
  have m0 : |boxMoment D (a * x₁) (a * x₂) fun _ => 1| ≤ K₀ := by
    unfold boxMoment; rw [hD]; simpa only [mul_one] using e0
  have m1 : ∀ i : Fin 3, |boxMoment D (a * x₁) (a * x₂) fun v => v i| ≤ K₀ := fun i => by
    unfold boxMoment; rw [hD]; exact e1 i
  have m2 : |boxMoment D (a * x₁) (a * x₂) fun v => ‖v‖ ^ 2| ≤ K₀ := by
    unfold boxMoment; rw [hD]; exact e2
  have hrel' : ∀ x v, f₁ (x, v) - M₁ (x, v) = k * D (a * x, s • v + U) := fun x v => by rw [hrel, hD]
  have hfin : ∀ {X Y : ℝ}, |X| ≤ Y → Y ≤ (1 + s⁻¹ + s⁻¹ ^ 2) * (N * K₀) →
      |B * X| ≤ B * ((1 + s⁻¹ + s⁻¹ ^ 2) * (N * K₀)) + 1 := fun {X Y} h1 h2 => by
    rw [abs_mul, abs_of_nonneg hB0]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hB0).trans (le_add_of_nonneg_right zero_le_one)
  have hterm : ∀ {c X : ℝ}, |X| ≤ K₀ → |c * X| ≤ |c| * K₀ := fun {c X} h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg c)
  have hs1 : 0 ≤ s⁻¹ * (N * K₀) := by positivity
  have hs2 : 0 ≤ s⁻¹ ^ 2 * (N * K₀) := by positivity
  refine ⟨?_, fun i => ?_, ?_⟩
  · have h := boxMoment_change ha hs k U D (P₁ := fun _ => 1) (P₂ := fun _ => 1) (fun _ => rfl) x₁ x₂
    simp only [mul_one] at h
    simp only [hrel']
    rw [h]
    refine hfin m0 ?_
    nlinarith
  · have hw := boxMoment_lin hp hDm hDb (quad_coord i) quad_one (-U i) (a * x₁) (a * x₂)
    have h := boxMoment_change ha hs (k * s⁻¹) U D (P₁ := fun v => s * v i) (P₂ := fun v => v i + -U i * 1)
      (fun v => by simp) x₁ x₂
    have he : ∀ x : ℝ, ∀ v : Vec3, k * s⁻¹ * D (a * x, s • v + U) * (s * v i) = k * D (a * x, s • v + U) * v i := fun x v => by
      field_simp
    simp only [he] at h
    simp only [hrel']
    rw [h, hw, show k * s⁻¹ * (s ^ 3)⁻¹ * a⁻¹ = B * s⁻¹ by rw [hB]; ring, mul_assoc]
    have h0 := hterm (c := -U i) m0
    have h1 : |s⁻¹ * (boxMoment D (a * x₁) (a * x₂) (fun v => v i) + -U i * boxMoment D (a * x₁) (a * x₂) fun _ => 1)| ≤
        s⁻¹ * (N * K₀) := by
      rw [abs_mul, abs_of_pos hsi]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hsi.le
      rw [abs_neg] at h0
      have := mul_le_mul_of_nonneg_right (hUi i) hK.le
      linarith [m1 i]
    refine hfin h1 ?_
    nlinarith
  · have q1 := quad_sq.lin (quad_coord 0) (-2 * U 0)
    have q2 := q1.lin (quad_coord 1) (-2 * U 1)
    have q3 := q2.lin (quad_coord 2) (-2 * U 2)
    have w1 := boxMoment_lin hp hDm hDb quad_sq (quad_coord 0) (-2 * U 0) (a * x₁) (a * x₂)
    have w2 := boxMoment_lin hp hDm hDb q1 (quad_coord 1) (-2 * U 1) (a * x₁) (a * x₂)
    have w3 := boxMoment_lin hp hDm hDb q2 (quad_coord 2) (-2 * U 2) (a * x₁) (a * x₂)
    have w4 := boxMoment_lin hp hDm hDb q3 quad_one (‖U‖ ^ 2) (a * x₁) (a * x₂)
    have hsq : ∀ w : Vec3, ‖w‖ ^ 2 + -2 * U 0 * w 0 + -2 * U 1 * w 1 + -2 * U 2 * w 2 + ‖U‖ ^ 2 * 1 = ‖w - U‖ ^ 2 := fun w => by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.sub_apply]; ring
    have h := boxMoment_change ha hs (k * s⁻¹ ^ 2) U D (P₁ := fun v => s ^ 2 * ‖v‖ ^ 2)
      (P₂ := fun w => ‖w‖ ^ 2 + -2 * U 0 * w 0 + -2 * U 1 * w 1 + -2 * U 2 * w 2 + ‖U‖ ^ 2 * 1)
      (fun v => by
        simp only [hsq]
        rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]) x₁ x₂
    have he : ∀ x : ℝ, ∀ v : Vec3, k * s⁻¹ ^ 2 * D (a * x, s • v + U) * (s ^ 2 * ‖v‖ ^ 2) = k * D (a * x, s • v + U) * ‖v‖ ^ 2 :=
      fun x v => by field_simp
    simp only [he] at h
    simp only [hrel']
    rw [h, w4, w3, w2, w1, show k * s⁻¹ ^ 2 * (s ^ 3)⁻¹ * a⁻¹ = B * s⁻¹ ^ 2 by rw [hB]; ring, mul_assoc]
    have habs : ∀ i : Fin 3, |-2 * U i| = 2 * |U i| := fun i => by rw [abs_mul]; norm_num
    have t0 := abs_le.1 (hterm (c := -2 * U 0) (m1 0))
    have t1 := abs_le.1 (hterm (c := -2 * U 1) (m1 1))
    have t2 := abs_le.1 (hterm (c := -2 * U 2) (m1 2))
    have t3 := abs_le.1 (hterm (c := ‖U‖ ^ 2) m0)
    have t4 := abs_le.1 m2
    rw [habs] at t0 t1 t2
    rw [abs_of_nonneg (sq_nonneg ‖U‖)] at t3
    have hsum : N * K₀ = K₀ + 2 * |U 0| * K₀ + 2 * |U 1| * K₀ + 2 * |U 2| * K₀ + ‖U‖ ^ 2 * K₀ := by rw [hN]; ring
    refine hfin (Y := s⁻¹ ^ 2 * (N * K₀)) ?_ (by nlinarith)
    rw [abs_mul, abs_of_pos (pow_pos hsi 2)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (pow_pos hsi 2).le <;> rw [hsum] <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

/-- The bound for the excess does not see sets of measure zero. -/
theorem excess_congr {K₀ : ℝ} {f₀ g₀ M : Phase → ℝ} (h : f₀ =ᵐ[volume] g₀) (hE : ExcessBound K₀ f₀ M) : ExcessBound K₀ g₀ M := by
  have h' : ∀ᵐ z : Phase ∂((volume : Measure ℝ).prod (volume : Measure Vec3)), f₀ z = g₀ z := h
  have hs := Measure.ae_ae_of_ae_prod h'
  have hP : ∀ (P : Vec3 → ℝ) (x₁ x₂ : ℝ), (∫ x in x₁..x₂, ∫ v : Vec3, (g₀ (x, v) - M (x, v)) * P v) =
      ∫ x in x₁..x₂, ∫ v : Vec3, (f₀ (x, v) - M (x, v)) * P v := fun P x₁ x₂ => by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hs] with x hx _
    refine integral_congr_ae ?_
    filter_upwards [hx] with v hv
    rw [hv]
  intro x₁ x₂ hx
  obtain ⟨e0, e1, e2⟩ := hE x₁ x₂ hx
  refine ⟨?_, fun i => ?_, ?_⟩
  · have := hP (fun _ => 1) x₁ x₂
    simp only [mul_one] at this
    rwa [this]
  · rw [hP (fun v => v i)]; exact e1 i
  · rw [hP (fun v => ‖v‖ ^ 2)]; exact e2

end DiffusionWaves
