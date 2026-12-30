-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupremumPart3

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

lemma fluid_parts (F : Flow) (t y : ℝ) (j : ℕ) :
    |(dy^[j] F.p') t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.u) t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.S) t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.Ru) t y| ≤ F.absDR j t y ∧
    |(dy^[j] F.RS) t y| ≤ F.absDR j t y := by
  unfold Flow.absDU Flow.absDR
  have hp := abs_nonneg ((dy^[j] F.p') t y)
  have hu := abs_nonneg ((dy^[j] F.u) t y)
  have hw₁ := abs_nonneg ((dy^[j] F.w₁) t y)
  have hw₂ := abs_nonneg ((dy^[j] F.w₂) t y)
  have hS := abs_nonneg ((dy^[j] F.S) t y)
  have hr := abs_nonneg ((dy^[j] F.Ru) t y)
  have hr₁ := abs_nonneg ((dy^[j] F.R₁) t y)
  have hr₂ := abs_nonneg ((dy^[j] F.R₂) t y)
  have hrs := abs_nonneg ((dy^[j] F.RS) t y)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma pressure_dy {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {t : ℝ} (ht : t ∈ J) :
    dy F.p' t = dy F.p t := by
  funext y
  exact ((pressure_slices h ht y).2.1.hasDerivAt.sub_const 1).deriv

lemma cost_add {x y a b X : ℝ}
    (hx : |x| ≤ a * X) (hy : |y| ≤ b * X) :
    |x + y| ≤ (a + b) * X := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma cost_sub {x y a b X : ℝ}
    (hx : |x| ≤ a * X) (hy : |y| ≤ b * X) :
    |x - y| ≤ (a + b) * X := by
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

lemma cost_mul (c : ℝ) {x a X : ℝ} (hx : |x| ≤ a * X) :
    |c * x| ≤ |c| * a * X := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

noncomputable def fluxWeight (F : Flow) (M t y : ℝ) : ℝ :=
  M * F.absDU 1 t y + F.absDU 2 t y + F.absDR 0 t y + F.absDR 1 t y

lemma fluxWeight_sq (F : Flow) (M t y : ℝ) :
    fluxWeight F M t y ^ 2 ≤ 4 * fluidRate F (M ^ 2) t y := by
  let x := M * F.absDU 1 t y
  let y₁ := F.absDU 2 t y
  let z := F.absDR 0 t y
  let w := F.absDR 1 t y
  have h : (x + y₁ + z + w) ^ 2 ≤ 4 * (x ^ 2 + (y₁ ^ 2 + z ^ 2 + w ^ 2)) := by
    nlinarith only [sq_nonneg (x - y₁), sq_nonneg (x - z), sq_nonneg (x - w),
      sq_nonneg (y₁ - z), sq_nonneg (y₁ - w), sq_nonneg (z - w)]
  dsimp only [x, y₁, z, w] at h
  rw [mul_pow] at h
  exact h

lemma cost_square {F : Flow} {M t y e A : ℝ}
    (h : |e| ≤ A * fluxWeight F M t y) :
    e ^ 2 ≤ (4 * A ^ 2) * fluidRate F (M ^ 2) t y := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hs
  refine hs.trans ?_
  calc
    _ ≤ A ^ 2 * (4 * fluidRate F (M ^ 2) t y) :=
      mul_le_mul_of_nonneg_left (fluxWeight_sq F M t y) (sq_nonneg _)
    _ = _ := by ring

lemma flux_components {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {t y M C : ℝ} (ht : t ∈ J)
    (hC : 1 ≤ C) (hM : 0 < M) (hM₁ : M ≤ 1)
    (hsmall : C * M ≤ 1 / 2)
    (hU : F.absU t y ≤ C * M) (hD : F.absDU 1 t y ≤ C * M)
    (hsrc : |F.src t y| ≤ C * (F.absDU 1 t y * F.J t y)) :
    |sFlux P F t y - P.α * (dy F.S t y + dy F.p t y)| ≤
      (P.α * (2 * C) + 1) * fluxWeight F M t y ∧
    |dt F.u t y + dy F.p t y| ≤ (P.μ₁ + 1) * fluxWeight F M t y ∧
    |dt F.S t y| ≤
      (P.α * (1 + (2 + 4 * C)) + 1 + C ^ 2) * fluxWeight F M t y ∧
    |F.src t y| ≤ (2 * C) * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2) := by
  let X := fluxWeight F M t y
  let D := F.absDU 1 t y
  let R := F.absDR 0 t y
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hα := P.α_pos
  have hμ := P.μ₁_pos
  have hDn : 0 ≤ D := by dsimp [D, Flow.absDU]; positivity
  have hRn : 0 ≤ R := by dsimp [R, Flow.absDR]; positivity
  have hTn : 0 ≤ F.absDU 2 t y := by unfold Flow.absDU; positivity
  have hEn : 0 ≤ F.absDR 1 t y := by unfold Flow.absDR; positivity
  have hMD := mul_nonneg hM.le hDn
  have hX : M * D + F.absDU 2 t y + R + F.absDR 1 t y = X := rfl
  have hMX : M * D ≤ X := by linarith
  have hTX : F.absDU 2 t y ≤ X := by linarith
  have hRX : R ≤ X := by linarith
  have hEX : F.absDR 1 t y ≤ X := by linarith
  have hX₀ := hRn.trans hRX
  have hp' : |F.p t y - 1| ≤ C * M := (fluid_parts F t y 0).1.trans hU
  have hp : 1 / 2 ≤ F.p t y := by
    linarith [(abs_le.mp hp').1]
  have hp₀ := h.p_pos t ht y
  have hinv : |(F.p t y)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp₀), inv_eq_one_div, div_le_iff₀ hp₀]
    linarith
  have hdy := pressure_dy h ht
  have hdp : |dy F.p t y| ≤ D := by
    rw [← hdy]
    exact (fluid_parts F t y 1).1
  have hddp : |dy (dy F.p) t y| ≤ X := by
    have he : dy (dy F.p') t y = dy (dy F.p) t y :=
      congrArg (fun g : ℝ → ℝ => deriv g y) hdy
    rw [← he]
    exact (fluid_parts F t y 2).1.trans hTX
  have hddu : |dy (dy F.u) t y| ≤ X :=
    (fluid_parts F t y 2).2.1.trans hTX
  have hddS : |dy (dy F.S) t y| ≤ X :=
    (fluid_parts F t y 2).2.2.1.trans hTX
  have hRS : |F.RS t y| ≤ X := (fluid_parts F t y 0).2.2.2.2.trans hRX
  have hdRu : |dy F.Ru t y| ≤ X := (fluid_parts F t y 1).2.2.2.1.trans hEX
  have hdRS : |dy F.RS t y| ≤ X := (fluid_parts F t y 1).2.2.2.2.trans hEX
  have hprod : D * (C * M) ≤ C * X := by
    calc
      _ = C * (M * D) := by ring
      _ ≤ C * X := mul_le_mul_of_nonneg_left hMX hC₀.le
  have hpd : |dy F.p t y / F.p t y - dy F.p t y| ≤ (2 * C) * X := by
    have he : dy F.p t y / F.p t y - dy F.p t y =
        -(dy F.p t y * (F.p t y - 1) * (F.p t y)⁻¹) := by
      field_simp
      <;> ring
    rw [he, abs_neg, abs_mul, abs_mul]
    calc
      _ ≤ D * (C * M) * 2 := by gcongr
      _ ≤ C * X * 2 := mul_le_mul_of_nonneg_right hprod (by norm_num)
      _ = _ := by ring
  have hdq : |dy (dy F.p) t y * (F.p t y)⁻¹ -
      dy F.p t y ^ 2 * ((F.p t y)⁻¹) ^ 2| ≤ (2 + 4 * C) * X := by
    apply cost_sub
    · rw [abs_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul hddp hinv (abs_nonneg _) hX₀
    · rw [abs_mul, abs_pow, abs_pow]
      have hsq : |dy F.p t y| ^ 2 ≤ C * X := by
        rw [pow_two]
        exact (mul_le_mul hdp (hdp.trans hD) (abs_nonneg _) hDn).trans hprod
      calc
        _ ≤ C * X * 2 ^ 2 := by gcongr
        _ = _ := by ring
  have hsrcX : |F.src t y| ≤ C ^ 2 * X := by
    have hj : F.J t y = D + R := rfl
    have hmR : M * R ≤ R := mul_le_of_le_one_left hRn hM₁
    have hsum : M * (D + R) ≤ X := by
      rw [mul_add]
      linarith
    refine hsrc.trans ?_
    rw [hj]
    calc
      _ ≤ C * (C * M * (D + R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hD (add_nonneg hDn hRn)) hC₀.le
      _ = C ^ 2 * (M * (D + R)) := by ring
      _ ≤ C ^ 2 * X := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hu : dt F.u t y + dy F.p t y =
      P.μ₁ * dy (dy F.u) t y + dy F.Ru t y := by
    rw [h.eq_u t ht y]
    have h₁ := (tame_slices (y := y) h.isOpen h.tame_u ht).2.2
    have h₂ := (tame_slices (y := y) h.isOpen h.tame_Ru ht).2.1
    exact ((h₁.hasDerivAt.const_mul P.μ₁).add h₂.hasDerivAt).deriv
  have hS : dt F.S t y =
      P.α * (dy (dy F.S) t y +
        (dy (dy F.p) t y * (F.p t y)⁻¹ -
          dy F.p t y ^ 2 * ((F.p t y)⁻¹) ^ 2)) +
      dy F.RS t y + F.src t y := by
    obtain ⟨_, hp₁, hp₂⟩ := pressure_slices h ht y
    have h₁ := (tame_slices (y := y) h.isOpen h.tame_S ht).2.2
    have h₂ := (tame_slices (y := y) h.isOpen h.tame_RS ht).2.1
    have hq : HasDerivAt (fun x => dy F.p t x / F.p t x)
        (dy (dy F.p) t y * (F.p t y)⁻¹ -
          dy F.p t y ^ 2 * ((F.p t y)⁻¹) ^ 2) y := by
      have he : (deriv (dy F.p t) y * F.p t y -
          dy F.p t y * deriv (F.p t) y) / F.p t y ^ 2 =
          dy (dy F.p) t y * (F.p t y)⁻¹ -
            dy F.p t y ^ 2 * ((F.p t y)⁻¹) ^ 2 := by
        change (dy (dy F.p) t y * F.p t y -
          dy F.p t y * dy F.p t y) / F.p t y ^ 2 = _
        field_simp
        <;> ring
      rw [← he]
      exact hp₂.hasDerivAt.div hp₁.hasDerivAt hp₀.ne'
    rw [h.eq_S t ht y]
    exact congrArg (fun x : ℝ => x + F.src t y)
      (((h₁.hasDerivAt.add hq).const_mul P.α).add h₂.hasDerivAt).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : sFlux P F t y - P.α * (dy F.S t y + dy F.p t y) =
        P.α * (dy F.p t y / F.p t y - dy F.p t y) + F.RS t y := by
      unfold sFlux
      ring
    rw [he]
    have hc := cost_mul P.α hpd
    rw [abs_of_pos hα] at hc
    exact cost_add hc (by simpa only [one_mul] using hRS)
  · rw [hu]
    have hc := cost_mul P.μ₁ (show |dy (dy F.u) t y| ≤ 1 * X by simpa using hddu)
    rw [abs_of_pos hμ, mul_one] at hc
    exact cost_add hc (by simpa only [one_mul] using hdRu)
  · rw [hS]
    have hc := cost_mul P.α
      (cost_add (show |dy (dy F.S) t y| ≤ 1 * X by simpa using hddS) hdq)
    rw [abs_of_pos hα] at hc
    exact cost_add (cost_add hc (by simpa only [one_mul] using hdRS)) hsrcX
  · refine hsrc.trans ?_
    change C * (D * (D + R)) ≤ 2 * C * (D ^ 2 + R ^ 2)
    calc
      _ ≤ C * (2 * (D ^ 2 + R ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (D - R)]) hC₀.le
      _ = _ := by ring

noncomputable def powerRem (a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  (x.1 + 1) ^ a * Real.exp (b * x.2) - 1 - (a * x.1 + b * x.2)

lemma powerRem_zero (a b : ℝ) :
    powerRem a b 0 = 0 := by
  simp [powerRem]

lemma powerRem_smooth (a b : ℝ) {x : ℝ × ℝ} (hx : 0 < x.1 + 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (powerRem a b) x := by
  unfold powerRem
  fun_prop (disch := first | exact hx | exact hx.ne' | positivity)

lemma powerRem_line (a b : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => powerRem a b (t • x)) 0 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => t * x.1) x.1 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).mul_const x.1
  have h₂ : HasDerivAt (fun t : ℝ => t * x.2) x.2 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).mul_const x.2
  have hp : HasDerivAt (fun t : ℝ => (t * x.1 + 1) ^ a) (a * x.1) 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using!
      (h₁.add_const 1).rpow_const (p := a) (Or.inl (by norm_num))
  have he := (h₂.const_mul b).exp
  have hd := (((hp.mul he).sub_const 1).sub
    ((h₁.const_mul a).add (h₂.const_mul b)))
  simpa [powerRem] using! hd

lemma powerRem_deriv_zero (a b : ℝ) :
    fderiv ℝ (powerRem a b) 0 = 0 := by
  have hd := (powerRem_smooth a b (x := 0) (by norm_num)).differentiableAt
    (by norm_num)
  refine ContinuousLinearMap.ext fun x => ?_
  have hl : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const x
  have hf : HasFDerivAt (powerRem a b) (fderiv ℝ (powerRem a b) 0)
      ((fun t : ℝ => t • x) 0) := by
    simpa using hd.hasFDerivAt
  have h₁ := hf.comp_hasDerivAt (0 : ℝ) hl
  have h₂ := h₁.unique (powerRem_line a b x)
  exact h₂

lemma powerRem_bound (a b : ℝ) :
    ∃ D ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ x : ℝ × ℝ, ‖x‖ ≤ ε →
      |powerRem a b x| ≤ D * ‖x‖ ^ 2 ∧
      ‖fderiv ℝ (powerRem a b) x‖ ≤ D * ‖x‖ := by
  have h₂ : ContDiffAt ℝ 2 (powerRem a b) 0 :=
    (powerRem_smooth a b (x := 0) (by norm_num)).of_le (by norm_num)
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (powerRem a b)) 0 :=
    h₂.fderiv_right (by norm_num)
  obtain ⟨K, S, hS, hK⟩ := h₁.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hS
  let ε := min (ρ / 2) (1 / 2)
  let D : ℝ := (K : ℝ) + 1
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hD : 1 ≤ D := by dsimp [D]; exact le_add_of_nonneg_left K.coe_nonneg
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hmem (z : ℝ × ℝ) (hz : ‖z‖ ≤ ε) : z ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hh : ε ≤ ρ / 2 := min_le_left _ _
    linarith
  have hb (z : ℝ × ℝ) (hz : ‖z‖ ≤ ε) :
      ‖fderiv ℝ (powerRem a b) z‖ ≤ D * ‖z‖ := by
    have h := hK.dist_le_mul z (hmem z hz) 0
      (hmem 0 (by simpa using hε.le))
    rw [powerRem_deriv_zero, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  refine ⟨D, hD, ε, hε, ?_⟩
  intro x hx
  refine ⟨?_, hb x hx⟩
  let B := Metric.closedBall (0 : ℝ × ℝ) ‖x‖
  have hconv : Convex ℝ B := convex_closedBall _ _
  have hnorm (z : ℝ × ℝ) (hz : z ∈ B) : ‖z‖ ≤ ‖x‖ := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hz
  have hd (z : ℝ × ℝ) (hz : z ∈ B) :
      DifferentiableAt ℝ (powerRem a b) z := by
    have hfst : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_left _ _
    have hsmall : ε ≤ 1 / 2 := min_le_right _ _
    have hp : 0 < z.1 + 1 := by linarith [hnorm z hz, neg_le_abs z.1]
    exact (powerRem_smooth a b hp).differentiableAt (by norm_num)
  have hbound (z : ℝ × ℝ) (hz : z ∈ B) :
      ‖fderiv ℝ (powerRem a b) z‖ ≤ D * ‖x‖ :=
    (hb z ((hnorm z hz).trans hx)).trans
      (mul_le_mul_of_nonneg_left (hnorm z hz) hD₀)
  have hzero : (0 : ℝ × ℝ) ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
  have hxB : x ∈ B := by simp [B]
  have he := hconv.norm_image_sub_le_of_norm_fderiv_le hd hbound hzero hxB
  simpa only [powerRem_zero, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using he

lemma pressure_expansion (P : FluidPar) (c : ℝ) (hc : c ^ 2 = P.γ) :
    ∃ D ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ (F : Flow) (J : Set ℝ),
      F.Solves P J → ∀ t ∈ J, ∀ y, F.absU t y ≤ ε →
      |(soundMode P F c).z t y - (soundMode P F c).v t y| ≤ D * F.absU t y ^ 2 ∧
      |(soundMode P F c).Q t y| ≤ D * F.absU t y ^ 2 ∧
      |c * dy (linPressure P F) t y - dy F.p t y / c| ≤
        D * F.absU t y * F.absDU 1 t y := by
  let a := -(1 / P.γ)
  let b := 1 / P.cp
  let e := (P.γ - 1) / (2 * P.γ)
  obtain ⟨A, hA, ε₁, hε₁, h₁⟩ := powerRem_bound a b
  obtain ⟨B, hB, ε₂, hε₂, h₂⟩ := powerRem_bound e 0
  have hγ : 0 < P.γ := zero_lt_one.trans P.one_lt_γ
  have hγ₁ := sub_pos.mpr P.one_lt_γ
  have hc₀ : c ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hc
    exact hγ.ne hc
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let D := 1 + |c| * A + |2 * c / (P.γ - 1)| * B + |P.γ| * A
  have hca : 0 ≤ |c| * A := by positivity
  have hcb : 0 ≤ |2 * c / (P.γ - 1)| * B := by positivity
  have hga : 0 ≤ |P.γ| * A := by positivity
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨D, hD, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro F J h t ht y hU
  let x : ℝ → ℝ × ℝ := fun z => (F.p' t z, F.S t z)
  let v : ℝ × ℝ := (dy F.p t y, dy F.S t y)
  have hx : ‖x y‖ ≤ F.absU t y := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (fluid_parts F t y 0).1 (fluid_parts F t y 0).2.2.1
  have hv : ‖v‖ ≤ F.absDU 1 t y := by
    dsimp only [v]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, ← pressure_dy h ht]
    exact max_le (fluid_parts F t y 1).1 (fluid_parts F t y 1).2.2.1
  have hUn := (norm_nonneg _).trans hx
  have hVn := (norm_nonneg _).trans hv
  obtain ⟨hval, hder⟩ := h₁ (x y) (hx.trans (hU.trans (min_le_left _ _)))
  have hval₂ := (h₂ (x y) (hx.trans (hU.trans (min_le_right _ _)))).1
  have ha' : |powerRem a b (x y)| ≤ A * F.absU t y ^ 2 :=
    hval.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx 2) hA₀)
  have hb' : |powerRem e 0 (x y)| ≤ B * F.absU t y ^ 2 :=
    hval₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx 2) hB₀)
  have hlin (z : ℝ) :
      linPressure P F t z = F.p' t z / P.γ - powerRem a b (x z) := by
    dsimp only [linPressure, powerRem, x, a, b, Flow.τ, Flow.p']
    have e₁ : 1 / P.cp * F.S t z = F.S t z / P.cp := by ring
    rw [sub_add_cancel, e₁]
    ring
  have hr : (soundMode P F c).z t y - (soundMode P F c).v t y =
      -(c * powerRem a b (x y)) - 2 * c / (P.γ - 1) * powerRem e 0 (x y) := by
    dsimp only [soundMode]
    rw [hlin]
    have hj : powerRem e 0 (x y) =
        F.p t y ^ e - 1 - e * F.p' t y := by
      simp [powerRem, x, Flow.p']
    rw [hj]
    dsimp only [e]
    field_simp
    <;> ring
  have hq : (soundMode P F c).Q t y = -(P.γ * powerRem a b (x y)) := by
    dsimp only [soundMode]
    rw [hlin, hc]
    field_simp
    <;> ring
  have hpx : 0 < (x y).1 + 1 := by
    simpa [x, Flow.p'] using h.p_pos t ht y
  have hd := (powerRem_smooth a b hpx).differentiableAt (by norm_num)
  have hp : HasDerivAt (F.p' t) (dy F.p t y) y :=
    (pressure_slices h ht y).2.1.hasDerivAt.sub_const 1
  have hS : HasDerivAt (F.S t) (dy F.S t y) y :=
    (tame_slices (y := y) h.isOpen h.tame_S ht).2.1.hasDerivAt
  have hpath : HasDerivAt x v y := hp.prodMk hS
  let l := fderiv ℝ (powerRem a b) (x y)
  have hdy : dy (linPressure P F) t y = dy F.p t y / P.γ - l v := by
    change deriv (linPressure P F t) y = _
    rw [funext hlin]
    exact ((hp.div_const P.γ).sub
      (hd.hasFDerivAt.comp_hasDerivAt y hpath)).deriv
  have hl : |l v| ≤ A * F.absU t y * F.absDU 1 t y := by
    rw [← Real.norm_eq_abs]
    refine (l.le_opNorm v).trans ?_
    exact mul_le_mul (hder.trans (mul_le_mul_of_nonneg_left hx hA₀)) hv
      (norm_nonneg _) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    calc
      _ ≤ |c| * (A * F.absU t y ^ 2) +
          |2 * c / (P.γ - 1)| * (B * F.absU t y ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left ha' (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb' (abs_nonneg _))
      _ = (|c| * A + |2 * c / (P.γ - 1)| * B) * F.absU t y ^ 2 := by ring
      _ ≤ D * F.absU t y ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (sq_nonneg _)
  · rw [hq, abs_neg, abs_mul]
    refine (mul_le_mul_of_nonneg_left ha' (abs_nonneg P.γ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (sq_nonneg _)
  · have he : c * dy (linPressure P F) t y - dy F.p t y / c = -(c * l v) := by
      rw [hdy, ← hc]
      field_simp
      <;> ring
    rw [he, abs_neg, abs_mul]
    calc
      _ ≤ |c| * (A * F.absU t y * F.absDU 1 t y) :=
        mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = |c| * A * F.absU t y * F.absDU 1 t y := by ring
      _ ≤ D * F.absU t y * F.absDU 1 t y := by
        have hle : |c| * A ≤ D := by dsimp [D]; linarith
        gcongr

private def ModeRegularAt (W : ScalarMode) (t y : ℝ) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry W.z) (t, y) ∧
  ContDiffAt ℝ 2 (Function.uncurry W.k) (t, y) ∧
  ContinuousAt (Function.uncurry W.E) (t, y) ∧
  ContinuousAt (Function.uncurry W.Q) (t, y) ∧
  ContinuousAt (Function.uncurry W.f) (t, y)

set_option maxHeartbeats 800000 in
private lemma coupled_regular {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {t c : ℝ} (ht : t ∈ J) (y : ℝ)
    (hc : c ^ 2 = P.γ) :
    ModeRegularAt (soundMode P F c) t y ∧
    ModeRegularAt (entropyMode P F) t y := by
  have hγ := zero_lt_one.trans P.one_lt_γ
  have hc₀ : c ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hc
    exact hγ.ne hc
  have hcp : P.cp ≠ 0 :=
    (div_pos hγ (sub_pos.mpr P.one_lt_γ)).ne'
  have jet (g : ℝ → ℝ → ℝ) (hg : Tame J g) :
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (t, y) :=
    tame_jet h.isOpen hg ht 0
  have con (a : ℝ) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => a) (t, y) :=
    contDiffAt_const
  have hu := jet _ h.tame_u
  have hS := jet _ h.tame_S
  have hp' := jet _ h.tame_p
  have hRu := jet _ h.tame_Ru
  have hRS := jet _ h.tame_RS
  have hf := jet _ h.tame_src
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F.p) (t, y) := by
    have he : F.p = fun s x => F.p' s x + 1 := by
      funext s x
      simp [Flow.p']
    rw [he]
    exact hp'.add (con 1)
  have hn : Function.uncurry F.p (t, y) ≠ 0 := (h.p_pos t ht y).ne'
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ => F.p x.1 x.2 ^ (-(1 / P.γ))) (t, y) :=
    hp.rpow_const_of_ne hn
  have hsdiv := hS.div (con P.cp) hcp
  have hτ : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (F.τ P)) (t, y) :=
    hpow.mul hsdiv.exp
  have hl : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (linPressure P F)) (t, y) :=
    hsdiv.sub (hτ.sub (con 1))
  have hdp := smooth_space hp
  have hdS := smooth_space hS
  have hddu := smooth_space (smooth_space hu)
  have hddS := smooth_space hdS
  have htu := smooth_time hu
  have htS := smooth_time hS
  have hsf : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (sFlux P F)) (t, y) :=
    ((con P.α).mul (hdS.add (hdp.div hp hn))).add hRS
  have h₁ := hsf.sub ((con P.α).mul (hdS.add hdp))
  have h₂ := htu.add hdp
  have h₃ := ((con c).mul (smooth_space hl)).sub (hdp.div (con c) hc₀)
  have h₄ := ((con (soundCorr P c)).mul hddu).add
    ((con (P.α / P.cp)).mul hddS)
  have he₁ := hRu.add ((con (c / P.cp)).mul h₁)
  have he₂ := (he₁.sub ((con (soundDiff P)).mul h₃)).sub
    ((con (soundCorr P c)).mul h₂)
  have he₃ := (he₂.sub ((con (P.α / P.cp)).mul htS)).add
    ((con (soundDiff P)).mul h₄)
  have he₄ := (h₁.add ((con P.α).mul h₂)).sub ((con (P.α ^ 2)).mul hddu)
  have hz := hu.add ((con c).mul hl)
  have hk := ((con (soundCorr P c)).mul hu).add ((con (P.α / P.cp)).mul hS)
  have hq := ((con (c ^ 2)).mul hl).sub hp'
  exact ⟨⟨hz.of_le (by norm_num), hk.of_le (by norm_num),
    he₃.continuousAt, hq.continuousAt, ((con (c / P.cp)).mul hf).continuousAt⟩,
    ⟨hS.of_le (by norm_num), ((con (-P.α)).mul hu).of_le (by norm_num),
      he₄.continuousAt, continuousAt_const, hf.continuousAt⟩⟩

private noncomputable def modeTrace (W : ScalarMode) (t y : ℝ) : ℝ :=
  |W.z t y - W.v t y| + |dy W.z t y| + |dy W.k t y|

set_option maxHeartbeats 600000 in
private lemma coupled_trace (P : FluidPar) (c : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ T : ℝ, ∀ (F : Flow) (J : Set ℝ), F.Solves P J →
      ∀ t ∈ J, ∀ y, F.absU t y ≤ 1 →
      |(soundMode P F c).z t y - (soundMode P F c).v t y| ≤
        D * F.absU t y ^ 2 →
      |c * dy (linPressure P F) t y - dy F.p t y / c| ≤
        D * F.absU t y * F.absDU 1 t y →
      modeTrace (soundMode P F c) t y ≤
        T * (F.absDU 1 t y + F.absU t y ^ 2) ∧
      modeTrace (entropyMode P F) t y ≤
        T * (F.absDU 1 t y + F.absU t y ^ 2) := by
  let T₁ := D + (1 + (D + |c⁻¹|)) +
    (|soundCorr P c| * 1 + |P.α / P.cp| * 1)
  let T₂ := 1 + |-P.α| * 1
  refine ⟨max T₁ T₂, ?_⟩
  intro F J h t ht y hU herr hlin
  let X := F.absDU 1 t y + F.absU t y ^ 2
  have hn : 0 ≤ F.absDU 1 t y := by unfold Flow.absDU; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hdX : F.absDU 1 t y ≤ X := le_add_of_nonneg_right (sq_nonneg _)
  have huX : F.absU t y ^ 2 ≤ X := le_add_of_nonneg_left hn
  have hdu : |dy F.u t y| ≤ 1 * X := by
    rw [one_mul]
    exact (fluid_parts F t y 1).2.1.trans hdX
  have hdS : |dy F.S t y| ≤ 1 * X := by
    rw [one_mul]
    exact (fluid_parts F t y 1).2.2.1.trans hdX
  have hdp : |dy F.p t y| ≤ 1 * X := by
    rw [one_mul, ← pressure_dy h ht]
    exact (fluid_parts F t y 1).1.trans hdX
  have hrem : |(soundMode P F c).z t y - (soundMode P F c).v t y| ≤ D * X :=
    herr.trans (mul_le_mul_of_nonneg_left huX hD)
  have hpress : |c * dy (linPressure P F) t y - dy F.p t y / c| ≤ D * X := by
    refine hlin.trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD hU) hn).trans
      (mul_le_mul_of_nonneg_left hdX hD)
  have hdiv := cost_mul c⁻¹ hdp
  rw [inv_mul_eq_div, mul_one] at hdiv
  have hl := cost_add hpress hdiv
  rw [sub_add_cancel] at hl
  have hz := cost_add hdu hl
  have hk := cost_add (cost_mul (soundCorr P c) hdu)
    (cost_mul (P.α / P.cp) hdS)
  have huy := (tame_slices (y := y) h.isOpen h.tame_u ht).2.1
  have hSy := (tame_slices (y := y) h.isOpen h.tame_S ht).2.1
  have hτy := (tau_slices h ht y).2
  have hly : DifferentiableAt ℝ (linPressure P F t) y :=
    (hSy.div_const P.cp).sub (hτy.sub_const 1)
  have hzy : dy (soundMode P F c).z t y =
      dy F.u t y + c * dy (linPressure P F) t y :=
    (huy.hasDerivAt.add (hly.hasDerivAt.const_mul c)).deriv
  have hky : dy (soundMode P F c).k t y =
      soundCorr P c * dy F.u t y + P.α / P.cp * dy F.S t y :=
    ((huy.hasDerivAt.const_mul (soundCorr P c)).add
      (hSy.hasDerivAt.const_mul (P.α / P.cp))).deriv
  have hey : dy (entropyMode P F).k t y = -P.α * dy F.u t y :=
    (huy.hasDerivAt.const_mul (-P.α)).deriv
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left T₁ T₂) hX)
    unfold modeTrace
    rw [hzy, hky]
    refine (add_le_add (add_le_add hrem hz) hk).trans ?_
    dsimp only [T₁]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right T₁ T₂) hX)
    unfold modeTrace
    rw [hey]
    change |F.S t y - F.S t y| + |dy F.S t y| + |-P.α * dy F.u t y| ≤ T₂ * X
    rw [sub_self, abs_zero, zero_add]
    refine (add_le_add hdS (cost_mul (-P.α) hdu)).trans ?_
    dsimp only [T₂]
    exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
private lemma coupled_flux (P : FluidPar) (c : ℝ) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D) :
    ∃ E B : ℝ, ∀ (F : Flow) (J : Set ℝ), F.Solves P J →
      ∀ t ∈ J, ∀ y M : ℝ, 0 < M → M ≤ 1 → C * M ≤ 1 / 2 →
      F.absU t y ≤ C * M → F.absDU 1 t y ≤ C * M →
      |F.src t y| ≤ C * (F.absDU 1 t y * F.J t y) →
      |c * dy (linPressure P F) t y - dy F.p t y / c| ≤
        D * F.absU t y * F.absDU 1 t y →
      |(soundMode P F c).E t y| ≤ E * fluxWeight F M t y ∧
      |(entropyMode P F).E t y| ≤ E * fluxWeight F M t y ∧
      |(soundMode P F c).f t y| ≤ B * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2) ∧
      |(entropyMode P F).f t y| ≤ B * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2) := by
  let a := P.α * (2 * C) + 1
  let b := P.μ₁ + 1
  let d := P.α * (1 + (2 + 4 * C)) + 1 + C ^ 2
  let E₁ := 1 + |c / P.cp| * a + |soundDiff P| * (D * C) +
    |soundCorr P c| * b + |P.α / P.cp| * d +
    |soundDiff P| * (|soundCorr P c| * 1 + |P.α / P.cp| * 1)
  let E₂ := a + |P.α| * b + |P.α ^ 2| * 1
  let B₁ := |c / P.cp| * (2 * C)
  let B₂ := 2 * C
  refine ⟨max E₁ E₂, max B₁ B₂, ?_⟩
  intro F J h t ht y M hM hM₁ hsmall hU hV hsrc hlin
  obtain ⟨hs, hu, hS, hf⟩ :=
    flux_components h ht hC hM hM₁ hsmall hU hV hsrc
  let X := fluxWeight F M t y
  let Z := F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hV₀ : 0 ≤ F.absDU 1 t y := by unfold Flow.absDU; positivity
  have hT₀ : 0 ≤ F.absDU 2 t y := by unfold Flow.absDU; positivity
  have hR₀ : 0 ≤ F.absDR 0 t y := by unfold Flow.absDR; positivity
  have hR₁ : 0 ≤ F.absDR 1 t y := by unfold Flow.absDR; positivity
  have hMV := mul_nonneg hM.le hV₀
  have hX : 0 ≤ X := by dsimp only [X, fluxWeight]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hMX : M * F.absDU 1 t y ≤ X := by
    dsimp only [X, fluxWeight]
    linarith only [hT₀, hR₀, hR₁]
  have hTX : F.absDU 2 t y ≤ X := by
    dsimp only [X, fluxWeight]
    linarith only [hMV, hR₀, hR₁]
  have hRX : F.absDR 0 t y ≤ X := by
    dsimp only [X, fluxWeight]
    linarith only [hMV, hT₀, hR₁]
  have hr : |F.Ru t y| ≤ 1 * X := by
    rw [one_mul]
    exact (fluid_parts F t y 0).2.2.2.1.trans hRX
  have hddu : |dy (dy F.u) t y| ≤ 1 * X := by
    rw [one_mul]
    exact (fluid_parts F t y 2).2.1.trans hTX
  have hddS : |dy (dy F.S) t y| ≤ 1 * X := by
    rw [one_mul]
    exact (fluid_parts F t y 2).2.2.1.trans hTX
  have hp : |c * dy (linPressure P F) t y - dy F.p t y / c| ≤ (D * C) * X := by
    refine hlin.trans ?_
    calc
      _ ≤ D * (C * M) * F.absDU 1 t y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hD) hV₀
      _ = D * C * (M * F.absDU 1 t y) := by ring
      _ ≤ D * C * X := mul_le_mul_of_nonneg_left hMX (by positivity)
  have he₁ : |(soundMode P F c).E t y| ≤ E₁ * X :=
    cost_add
      (cost_sub
        (cost_sub
          (cost_sub (cost_add hr (cost_mul (c / P.cp) hs))
            (cost_mul (soundDiff P) hp))
          (cost_mul (soundCorr P c) hu))
        (cost_mul (P.α / P.cp) hS))
      (cost_mul (soundDiff P)
        (cost_add (cost_mul (soundCorr P c) hddu) (cost_mul (P.α / P.cp) hddS)))
  have he₂ : |(entropyMode P F).E t y| ≤ E₂ * X :=
    cost_sub (cost_add hs (cost_mul P.α hu)) (cost_mul (P.α ^ 2) hddu)
  have hf₁ : |(soundMode P F c).f t y| ≤ B₁ * Z := cost_mul (c / P.cp) hf
  exact ⟨he₁.trans (mul_le_mul_of_nonneg_right (le_max_left E₁ E₂) hX),
    he₂.trans (mul_le_mul_of_nonneg_right (le_max_right E₁ E₂) hX),
    hf₁.trans (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) hZ),
    hf.trans (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) hZ)⟩

private def ModeEstimates (W : ScalarMode) (F : Flow)
    (M T D E B t y : ℝ) : Prop :=
  ModeRegularAt W t y ∧
  modeTrace W t y ≤ T * (F.absDU 1 t y + F.absU t y ^ 2) ∧
  |W.Q t y| ≤ D * F.absU t y ^ 2 ∧
  |W.E t y| ≤ E * fluxWeight F M t y ∧
  |W.f t y| ≤ B * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2)

private lemma control_of_estimates {W : ScalarMode} {F : Flow}
    {r s M T D E B K : ℝ}
    (hT : T ≤ K) (hD : D ≤ K) (hE : 4 * E ^ 2 ≤ K) (hB : B ≤ K)
    (h : ∀ t ∈ Icc r s, ∀ y, ModeEstimates W F M T D E B t y) :
    FluxControl W F r s M K := by
  refine ⟨fun t ht y => (h t ht y).1.1,
    fun t ht y => (h t ht y).1.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, y⟩ ht
    exact (h t ht.1 y).1.2.2.1.continuousWithinAt
  · rintro ⟨t, y⟩ ht
    exact (h t ht.1 y).1.2.2.2.1.continuousWithinAt
  · rintro ⟨t, y⟩ ht
    exact (h t ht.1 y).1.2.2.2.2.continuousWithinAt
  · intro t ht y
    have hn : 0 ≤ F.absDU 1 t y := by unfold Flow.absDU; positivity
    exact (h t ht y).2.1.trans (mul_le_mul_of_nonneg_right hT (by positivity))
  · intro t ht y
    exact (h t ht y).2.2.1.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  · intro t ht y
    exact (cost_square (h t ht y).2.2.2.1).trans
      (mul_le_mul_of_nonneg_right hE (by unfold fluidRate; positivity))
  · intro t ht y
    exact (h t ht y).2.2.2.2.trans
      (mul_le_mul_of_nonneg_right hB (by positivity))

private lemma coupled_fixed (P : FluidPar) {C : ℝ} (hC : 1 ≤ C)
    (c : ℝ) (hc : c ^ 2 = P.γ) :
    ∃ K ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ K' ≥ K,
      ∀ (F : Flow) (J : Set ℝ), F.Solves P J →
      ∀ r s M : ℝ, Icc r s ⊆ J → 0 < M → M ≤ 1 → C * M ≤ ε →
      (∀ t ∈ Icc r s, ∀ y, F.absU t y ≤ C * M ∧ F.absDU 1 t y ≤ C * M) →
      (∀ t ∈ Icc r s, ∀ y, |F.src t y| ≤ C * (F.absDU 1 t y * F.J t y)) →
      FluxControl (soundMode P F c) F r s M K' ∧
      FluxControl (entropyMode P F) F r s M K' := by
  obtain ⟨D, hD, ε, hε, hp⟩ := pressure_expansion P c hc
  have hD₀ := zero_le_one.trans hD
  obtain ⟨T, ht⟩ := coupled_trace P c hD₀
  obtain ⟨E, B, he⟩ := coupled_flux P c hC hD₀
  refine ⟨max 1 (max T (max D (max (4 * E ^ 2) B))), le_max_left _ _,
    min ε (1 / 2), lt_min hε (by norm_num), ?_⟩
  intro K hK F J h r s M hI hM hM₁ hsmall hU hsrc
  simp only [max_le_iff] at hK
  obtain ⟨_, hTK, hDK, hEK, hBK⟩ := hK
  have hε' := hsmall.trans (min_le_left _ _)
  have hhalf := hsmall.trans (min_le_right _ _)
  have hdata (t : ℝ) (ht' : t ∈ Icc r s) (y : ℝ) :
      ModeEstimates (soundMode P F c) F M T D E B t y ∧
      ModeEstimates (entropyMode P F) F M T D E B t y := by
    have hj := hI ht'
    obtain ⟨hu, hd⟩ := hU t ht' y
    obtain ⟨hz, hq, hl⟩ := hp F J h t hj y (hu.trans hε')
    obtain ⟨ht₁, ht₂⟩ := ht F J h t hj y
      (hu.trans (hhalf.trans (by norm_num))) hz hl
    obtain ⟨he₁, he₂, hf₁, hf₂⟩ :=
      he F J h t hj y M hM hM₁ hhalf hu hd (hsrc t ht' y) hl
    obtain ⟨hr₁, hr₂⟩ := coupled_regular h hj y hc
    refine ⟨⟨hr₁, ht₁, hq, he₁, hf₁⟩, ⟨hr₂, ht₂, ?_, he₂, hf₂⟩⟩
    simp only [entropyMode, abs_zero]
    positivity
  exact ⟨control_of_estimates hTK hDK hEK hBK
      (fun t ht' y => (hdata t ht' y).1),
    control_of_estimates hTK hDK hEK hBK
      (fun t ht' y => (hdata t ht' y).2)⟩

/-- Taylor estimates at the constant state and the differentiated fluxes. -/
theorem coupled_controls (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K ≥ (1 : ℝ), ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ (F : Flow) (J : Set ℝ), F.Solves P J →
      ∀ r s M : ℝ, Icc r s ⊆ J → 0 < M → M ≤ η →
      (∀ t ∈ Icc r s, ∀ y, F.absU t y ≤ C₀ * M ∧ F.absDU 1 t y ≤ C₀ * M) →
      (∀ t ∈ Icc r s, ∀ y, |F.src t y| ≤ C₀ * (F.absDU 1 t y * F.J t y)) →
      (∀ c : ℝ, c ^ 2 = P.γ → FluxControl (soundMode P F c) F r s M K) ∧
      FluxControl (entropyMode P F) F r s M K := by
  have hγ : 0 ≤ P.γ := (zero_lt_one.trans P.one_lt_γ).le
  have hsqrt := Real.sq_sqrt hγ
  obtain ⟨K₁, hK₁, ε₁, hε₁, h₁⟩ :=
    coupled_fixed P hC₀ (Real.sqrt P.γ) hsqrt
  obtain ⟨K₂, hK₂, ε₂, hε₂, h₂⟩ :=
    coupled_fixed P hC₀ (-Real.sqrt P.γ) (by rw [neg_sq, hsqrt])
  have hC : 0 < C₀ := zero_lt_one.trans_le hC₀
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let η := min (1 / 2 : ℝ) (ε / C₀)
  have hη : η ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), η, hη, ?_⟩
  intro F J h r s M hI hM hsmall hU hsrc
  have hM₁ := hsmall.trans hη.2.le
  have hCM : C₀ * M ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 (hsmall.trans (min_le_right _ _))
  obtain ⟨hp, he⟩ := h₁ (max K₁ K₂) (le_max_left _ _) F J h r s M hI hM hM₁
    (hCM.trans (min_le_left _ _)) hU hsrc
  have hm := (h₂ (max K₁ K₂) (le_max_right _ _) F J h r s M hI hM hM₁
    (hCM.trans (min_le_right _ _)) hU hsrc).1
  refine ⟨?_, he⟩
  intro c hc
  have hz : (c - Real.sqrt P.γ) * (c + Real.sqrt P.γ) = 0 := by
    nlinarith only [hc, hsqrt]
  rcases mul_eq_zero.mp hz with hz | hz
  · rw [sub_eq_zero.mp hz]
    exact hp
  · have hneg : c = -Real.sqrt P.γ := by linarith
    rw [hneg]
    exact hm

end SupWork

end DiffusionWaves
