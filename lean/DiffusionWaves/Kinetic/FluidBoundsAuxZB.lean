-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxZ

public import DiffusionWaves.Kinetic.FluidBoundsAuxU

import Mathlib.Tactic

@[expose] public section

/-!
# Bounds for the fluid in the mass coordinate
-/

namespace DiffusionWaves.FB

open Set Filter

lemma xcongr {m m' : Fin 9 → ℝ → ℝ → ℝ} {t t' x : ℝ} (h : ∀ k, m k t x = m' k t' x) : rhx m t x = rhx m' t' x ∧
    (∀ i, ux m i t x = ux m' i t' x) ∧ nU (ux m) t x = nU (ux m') t' x ∧ thx m t x = thx m' t' x ∧ ∀ i, Phx m i t x = Phx m' i t' x := by
  have hr : rhx m t x = rhx m' t' x := by unfold rhx; rw [h]
  have hu : ∀ i, ux m i t x = ux m' i t' x := by
    intro i
    fin_cases i
    · change (rhx m t x)⁻¹ * m 1 t x = (rhx m' t' x)⁻¹ * m' 1 t' x; rw [hr, h]
    · change (rhx m t x)⁻¹ * m 2 t x = (rhx m' t' x)⁻¹ * m' 2 t' x; rw [hr, h]
    · change (rhx m t x)⁻¹ * m 3 t x = (rhx m' t' x)⁻¹ * m' 3 t' x; rw [hr, h]
  have hN : nU (ux m) t x = nU (ux m') t' x := by unfold nU; rw [hu, hu, hu]
  refine ⟨hr, hu, hN, by unfold thx; rw [hr, hN, h], fun i => ?_⟩
  fin_cases i
  · change rhx m t x * (ux m 0 t x * ux m 0 t x) - 1 / 3 * (rhx m t x * nU (ux m) t x) - m 5 t x =
      rhx m' t' x * (ux m' 0 t' x * ux m' 0 t' x) - 1 / 3 * (rhx m' t' x * nU (ux m') t' x) - m' 5 t' x
    rw [hr, hu, hN, h]
  · change rhx m t x * (ux m 0 t x * ux m 1 t x) - m 6 t x = rhx m' t' x * (ux m' 0 t' x * ux m' 1 t' x) - m' 6 t' x
    rw [hr, hu, hu, h]
  · change rhx m t x * (ux m 0 t x * ux m 2 t x) - m 7 t x = rhx m' t' x * (ux m' 0 t' x * ux m' 2 t' x) - m' 7 t' x
    rw [hr, hu, hu, h]
  · change (ux m 0 t x * m 5 t x + (ux m 1 t x * m 6 t x + ux m 2 t x * m 7 t x)) + 5 / 6 * ((3 + m 4 t x) * ux m 0 t x) -
        5 / 2 * (rhx m t x * ux m 0 t x) - rhx m t x * nU (ux m) t x * ux m 0 t x - m 8 t x =
      (ux m' 0 t' x * m' 5 t' x + (ux m' 1 t' x * m' 6 t' x + ux m' 2 t' x * m' 7 t' x)) + 5 / 6 * ((3 + m' 4 t' x) * ux m' 0 t' x) -
        5 / 2 * (rhx m' t' x * ux m' 0 t' x) - rhx m' t' x * nU (ux m') t' x * ux m' 0 t' x - m' 8 t' x
    rw [hr, hN, hu, hu, hu, h, h, h, h, h]

/-- The derivative in the mass coordinate, as an operation on functions of `(t, x)`. -/
noncomputable def Dm (m : Fin 9 → ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := (rhx m t x)⁻¹ * dy K t x

/-- The data of a flow at one time. -/
structure FD (J : Set ℝ) (V : FluidPar) (Y : ℝ → ℝ → ℝ) (m : Fin 9 → ℝ → ℝ → ℝ) (F : Flow) (t : ℝ) (o : MomT) : Prop where
  fs : FS J (rhx m) (thx m) (ux m) (Phx m)
  mc : MC J (rhx m) (ux m 0) Y
  rep : Rep J V Y (rhx m) (thx m) (ux m) (Phx m) F
  ht : t ∈ J
  ho : ∀ k x, m k t x = o.m k x

variable {J : Set ℝ} {V : FluidPar} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT}

lemma FD.x (h : FD J V Y m F t o) (x : ℝ) : rhx m t x = rhx (mt o) 0 x ∧ (∀ i, ux m i t x = ux (mt o) i 0 x) ∧
    nU (ux m) t x = nU (ux (mt o)) 0 x ∧ thx m t x = thx (mt o) 0 x ∧ ∀ i, Phx m i t x = Phx (mt o) i 0 x :=
  xcongr (m' := mt o) (t' := 0) fun k => h.ho k x

lemma FD.smD (h : FD J V Y m F t o) {K : ℝ → ℝ → ℝ} (hK : Sm J K) : Sm J (Dm m K) :=
  ((h.fs.bri 0).1).mul (hK.dy h.fs.isOpen)

lemma FD.eqD (h : FD J V Y m F t o) {K : ℝ → ℝ → ℝ} {Ko : MomT → ℝ → ℝ} (e : ∀ x, K t x = Ko o x) (x : ℝ) : Dm m K t x = Do Ko o x := by
  unfold Dm Do dy
  rw [(h.x x).1, show K t = Ko o from funext e]

/-- The derivatives of a field in the mass coordinate. -/
lemma FD.ders (h : FD J V Y m F t o) {G K : ℝ → ℝ → ℝ} {Ko : MomT → ℝ → ℝ} (hG : ∀ t ∈ J, ∀ y, G t y = cy Y K t y) (hK : Sm J K)
    (e : ∀ x, K t x = Ko o x) (y : ℝ) : G t y = Ko o (Xi Y t y) ∧ (dy^[1] G) t y = Do Ko o (Xi Y t y) ∧
      (dy^[2] G) t y = Do (Do Ko) o (Xi Y t y) ∧ (dy^[3] G) t y = Do (Do (Do Ko)) o (Xi Y t y) := by
  have hJ := h.fs.isOpen
  have d1 : ∀ t ∈ J, ∀ y, dy G t y = cy Y (Dm m K) t y := fun t ht y => by rw [dy_congr hG t ht, h.mc.dy_cy hK t ht]; rfl
  have s1 := h.smD hK
  have d2 : ∀ t ∈ J, ∀ y, dy (dy G) t y = cy Y (Dm m (Dm m K)) t y := fun t ht y => by rw [dy_congr d1 t ht, h.mc.dy_cy s1 t ht]; rfl
  have s2 := h.smD s1
  have d3 : ∀ t ∈ J, ∀ y, dy (dy (dy G)) t y = cy Y (Dm m (Dm m (Dm m K))) t y := fun t ht y => by
    rw [dy_congr d2 t ht, h.mc.dy_cy s2 t ht]; rfl
  have e1 := h.eqD e
  have e2 := h.eqD (K := Dm m K) (Ko := Do Ko) e1
  have e3 := h.eqD (K := Dm m (Dm m K)) (Ko := Do (Do Ko)) e2
  refine ⟨by rw [hG t h.ht]; exact e _, ?_, ?_, ?_⟩
  · exact (d1 t h.ht y).trans (e1 _)
  · exact (d2 t h.ht y).trans (e2 _)
  · exact (d3 t h.ht y).trans (e3 _)

/-- The five components of `U`. -/
noncomputable def Kp (o : MomT) (x : ℝ) : ℝ := rhx (mt o) 0 x * thx (mt o) 0 x - 1

noncomputable def KS (o : MomT) (x : ℝ) : ℝ := 3 / 2 * Real.log (thx (mt o) 0 x) - Real.log (rhx (mt o) 0 x)

noncomputable def Ku (i : Fin 3) (o : MomT) (x : ℝ) : ℝ := ux (mt o) i 0 x

lemma j_Kp : JW 3 wM Kp := (j_p.add (JW.const wM_wt (-1)) wM_nonneg).congr fun o x => by unfold Kp; ring

lemma j_KS : JW 3 wM KS := j_S

lemma j_Ku (i : Fin 3) : JW 3 wM (Ku i) := j_u i

/-- The errors. -/
noncomputable def KR (V : FluidPar) : Fin 4 → MomT → ℝ → ℝ :=
  ![fun o x => Phx (mt o) 0 0 x - V.μ₁ * Do (Ku 0) o x, fun o x => Phx (mt o) 1 0 x - V.μ₂ * Do (Ku 1) o x,
    fun o x => Phx (mt o) 2 0 x - V.μ₂ * Do (Ku 2) o x,
    fun o x => (thx (mt o) 0 x)⁻¹ * Phx (mt o) 3 0 x - V.α * (Do KS o x + (rhx (mt o) 0 x)⁻¹ * ((thx (mt o) 0 x)⁻¹ * Do Kp o x))]

lemma FD.U (h : FD J V Y m F t o) :
    (∀ t ∈ J, ∀ y, F.p' t y = cy Y (fun t x => rhx m t x * thx m t x - 1) t y) ∧ Sm J (fun t x => rhx m t x * thx m t x - 1) ∧
      (∀ x, rhx m t x * thx m t x - 1 = Kp o x) ∧ Sm J (fun t x => 3 / 2 * Real.log (thx m t x) - Real.log (rhx m t x)) ∧
      (∀ x, 3 / 2 * Real.log (thx m t x) - Real.log (rhx m t x) = KS o x) ∧ ∀ i, Sm J (ux m i) ∧ ∀ x, ux m i t x = Ku i o x := by
  refine ⟨fun t ht y => by unfold Flow.p'; rw [h.rep.p t ht]; rfl, (h.fs.lp 0).1, fun x => ?_, (h.fs.lS 0).1, fun x => ?_,
    fun i => ⟨(h.fs.lu i 0).1, fun x => (h.x x).2.1 i⟩⟩
  · unfold Kp; rw [(h.x x).1, (h.x x).2.2.2.1]
  · unfold KS; rw [(h.x x).1, (h.x x).2.2.2.1]

/-- The fields of the errors. -/
lemma FD.R (h : FD J V Y m F t o) (i : Fin 4) : ∃ K : ℝ → ℝ → ℝ, (∀ t ∈ J, ∀ y, (![F.Ru, F.R₁, F.R₂, F.RS] i) t y = cy Y K t y) ∧ Sm J K ∧
    ∀ x, K t x = KR V i o x := by
  obtain ⟨-, sp1, ep, sS, eS, hu⟩ := h.U
  have hJ := h.fs.isOpen
  have dp1 : ∀ t ∈ J, ∀ y, dy (cy Y fun t x => rhx m t x * thx m t x) t y = dy (cy Y fun t x => rhx m t x * thx m t x - 1) t y := by
    intro t _ y; unfold dy cy; rw [deriv_sub_const]
  have sc : ∀ c : ℝ, Sm J fun _ _ => c := fun c => contDiffOn_const
  have mom : ∀ (i : Fin 3) (c : ℝ) (G : ℝ → ℝ → ℝ) (j : Fin 4), (∀ t ∈ J, ∀ y, G t y = cy Y (Phx m j) t y - c * dy (cy Y (ux m i)) t y) →
      ∃ K : ℝ → ℝ → ℝ, (∀ t ∈ J, ∀ y, G t y = cy Y K t y) ∧ Sm J K ∧ ∀ x, K t x = Phx (mt o) j 0 x - c * Do (Ku i) o x := by
    intro i c G j hG
    refine ⟨fun t x => Phx m j t x - c * Dm m (ux m i) t x, fun t ht y => ?_, ((h.fs.lΦ j 0).1).sub ((sc c).mul (h.smD (hu i).1)), fun x => ?_⟩
    · rw [hG t ht, h.mc.dy_cy (hu i).1 t ht]; rfl
    · beta_reduce
      rw [(h.x x).2.2.2.2 j, h.eqD (hu i).2]
  fin_cases i
  · exact mom 0 V.μ₁ F.Ru 0 h.rep.Ru
  · exact mom 1 V.μ₂ F.R₁ 1 h.rep.R₁
  · exact mom 2 V.μ₂ F.R₂ 2 h.rep.R₂
  · refine ⟨fun t x => (thx m t x)⁻¹ * Phx m 3 t x - V.α * (Dm m (fun t x => 3 / 2 * Real.log (thx m t x) - Real.log (rhx m t x)) t x +
      (rhx m t x)⁻¹ * ((thx m t x)⁻¹ * Dm m (fun t x => rhx m t x * thx m t x - 1) t x)), fun t ht y => ?_, ?_, fun x => ?_⟩
    · change F.RS t y = _
      rw [h.rep.RS t ht, dp1 t ht, h.mc.dy_cy sS t ht, h.mc.dy_cy sp1 t ht]
      simp only [cy, Dm, mul_inv]
      ring
    · exact (((h.fs.bti 0).1).mul (h.fs.lΦ 3 0).1).sub ((sc V.α).mul ((h.smD sS).add (((h.fs.bri 0).1).mul (((h.fs.bti 0).1).mul (h.smD sp1)))))
    · change _ = (thx (mt o) 0 x)⁻¹ * Phx (mt o) 3 0 x - V.α * (Do KS o x + (rhx (mt o) 0 x)⁻¹ * ((thx (mt o) 0 x)⁻¹ * Do Kp o x))
      have q1 := h.eqD (K := fun t x => 3 / 2 * Real.log (thx m t x) - Real.log (rhx m t x)) (Ko := KS) eS x
      have q2 := h.eqD (K := fun t x => rhx m t x * thx m t x - 1) (Ko := Kp) ep x
      beta_reduce
      rw [q1, q2, (h.x x).2.2.2.2 3, (h.x x).1, (h.x x).2.2.2.1]

/-! ### The derivatives of the errors -/

/-- The derivatives of the errors in the mass coordinate. -/
lemma KR_bd (V : FluidPar) (i : Fin 4) : ∃ A ≥ (0 : ℝ), ∀ (o : MomT) x, |Do (KR V i) o x| ≤ A * (wF 1 o x + wM 2 o x) ∧
    |Do (Do (KR V i)) o x| ≤ A * (wF 2 o x + wM 3 o x) := by
  -- each error is a flux minus a first derivative
  have dec : ∃ P D : MomT → ℝ → ℝ, JW 2 wF P ∧ JW 2 (fun i => wM (i + 1)) D ∧ ∀ o x, KR V i o x = P o x + D o x := by
    have s : ∀ (c : ℝ) {K : MomT → ℝ → ℝ}, JW 3 wM K → JW 2 (fun i => wM (i + 1)) fun o x => -c * Do K o x :=
      fun c K h => (j_Do2 h).smul (fun i => wM_nonneg (i + 1)) (-c)
    fin_cases i
    · exact ⟨_, _, f_Ph 0, s V.μ₁ (j_Ku 0), fun o x => by
        change Phx (mt o) 0 0 x - V.μ₁ * Do (Ku 0) o x = Phx (mt o) 0 0 x + -V.μ₁ * Do (Ku 0) o x; ring⟩
    · exact ⟨_, _, f_Ph 1, s V.μ₂ (j_Ku 1), fun o x => by
        change Phx (mt o) 1 0 x - V.μ₂ * Do (Ku 1) o x = Phx (mt o) 1 0 x + -V.μ₂ * Do (Ku 1) o x; ring⟩
    · exact ⟨_, _, f_Ph 2, s V.μ₂ (j_Ku 2), fun o x => by
        change Phx (mt o) 2 0 x - V.μ₂ * Do (Ku 2) o x = Phx (mt o) 2 0 x + -V.μ₂ * Do (Ku 2) o x; ring⟩
    · have a := JW.mulS wM_wt j_ti.down (j_Do2 j_Kp)
      have b := JW.mulS wM_wt j_ri.down a
      have c := ((j_Do2 j_KS).add b fun i => wM_nonneg (i + 1)).smul (fun i => wM_nonneg (i + 1)) (-V.α)
      exact ⟨_, _, j_ti.down.mulF (f_Ph 3), c, fun o x => by
        change (thx (mt o) 0 x)⁻¹ * Phx (mt o) 3 0 x - V.α * (Do KS o x + (rhx (mt o) 0 x)⁻¹ * ((thx (mt o) 0 x)⁻¹ * Do Kp o x)) =
          (thx (mt o) 0 x)⁻¹ * Phx (mt o) 3 0 x + -V.α * (Do KS o x + (rhx (mt o) 0 x)⁻¹ * ((thx (mt o) 0 x)⁻¹ * Do Kp o x))
        ring⟩
  obtain ⟨P, D, hP, hD, e⟩ := dec
  have p1 := f_Do hP
  have p2 := f_Do2 hP
  have d1 : JW 1 (fun i => wM (i + 2)) (Do D) :=
    JW.mul (u := wM) (v := fun i => wM (i + 2)) j_ri.down.down hD.2 wM_nonneg (fun i => wM_nonneg (i + 2)) (fun i => wM_nonneg (i + 2)) wM1
  have d2 : JW 0 (fun i => wM (i + 3)) (Do (Do D)) := by
    refine JW.mul (u := wM) (v := fun i => wM (i + 3)) j_ri.down.down.down d1.2 wM_nonneg (fun i => wM_nonneg (i + 3)) (fun i => wM_nonneg (i + 3))
      ⟨1, zero_le_one, fun i j hij o x => ?_⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    simp [wM]
  have dadd : ∀ {A B C : MomT → ℝ → ℝ}, (∀ o x, C o x = A o x + B o x) → (∀ o, ContDiff ℝ (⊤ : ℕ∞) (A o)) → (∀ o, ContDiff ℝ (⊤ : ℕ∞) (B o)) →
      ∀ o x, Do C o x = Do A o x + Do B o x := by
    intro A B C h hA hB o x
    unfold Do
    rw [show C o = fun x => A o x + B o x from funext (h o), deriv_fun_add (((hA o).differentiable (by simp)) x) (((hB o).differentiable (by simp)) x)]
    ring
  have e1 := dadd e hP.base.1 hD.base.1
  have e2 := dadd e1 p1.base.1 d1.base.1
  obtain ⟨-, A₁, hA₁, b1⟩ := p1.base
  obtain ⟨-, A₂, hA₂, b2⟩ := p2.base
  obtain ⟨-, A₃, hA₃, b3⟩ := d1.base
  obtain ⟨-, A₄, hA₄, b4⟩ := d2.base
  refine ⟨A₁ + A₂ + A₃ + A₄, by positivity, fun o x => ⟨?_, ?_⟩⟩
  · rw [e1]
    have q1 := wF_nonneg 1 o x
    have q2 := wM_nonneg 2 o x
    have h1 := b1 o x
    have h3 := b3 o x
    simp only [zero_add] at h1 h3
    refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
    nlinarith [mul_nonneg hA₂ q1, mul_nonneg hA₃ q1, mul_nonneg hA₄ q1, mul_nonneg hA₁ q2, mul_nonneg hA₂ q2, mul_nonneg hA₄ q2]
  · rw [e2]
    have q1 := wF_nonneg 2 o x
    have q2 := wM_nonneg 3 o x
    have h1 := b2 o x
    have h3 := b4 o x
    simp only [zero_add] at h1 h3
    refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
    nlinarith [mul_nonneg hA₁ q1, mul_nonneg hA₃ q1, mul_nonneg hA₄ q1, mul_nonneg hA₁ q2, mul_nonneg hA₂ q2, mul_nonneg hA₃ q2]

/-- The derivatives of the components of `U`. -/
lemma KU_bd {K : MomT → ℝ → ℝ} (h : JW 3 wM K) : ∃ A ≥ (0 : ℝ), ∀ (o : MomT) x, |Do K o x| ≤ A * wM 1 o x ∧ |Do (Do K) o x| ≤ A * wM 2 o x ∧
    |Do (Do (Do K)) o x| ≤ A * wM 3 o x := by
  obtain ⟨-, A₁, hA₁, b1⟩ := (j_Do2 h).base
  obtain ⟨-, A₂, hA₂, b2⟩ := (j_Do3 h).base
  obtain ⟨-, A₃, hA₃, b3⟩ := (j_Do4 h).base
  refine ⟨A₁ + A₂ + A₃, by positivity, fun o x => ⟨?_, ?_, ?_⟩⟩
  · refine (b1 o x).trans (mul_le_mul_of_nonneg_right (by linarith) (wM_nonneg _ _ _))
  · refine (b2 o x).trans (mul_le_mul_of_nonneg_right (by linarith) (wM_nonneg _ _ _))
  · refine (b3 o x).trans (mul_le_mul_of_nonneg_right (by linarith) (wM_nonneg _ _ _))

/-- **The bounds for the derivatives of the flow.** -/
lemma flow_ders (V : FluidPar) : ∃ A ≥ (0 : ℝ), ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT},
    FD J V Y m F t o → ∀ y, F.absDU 1 t y ≤ A * wM 1 o (Xi Y t y) ∧ F.absDU 2 t y ≤ A * wM 2 o (Xi Y t y) ∧
      |(dy^[3] F.u) t y| ≤ A * wM 3 o (Xi Y t y) ∧ F.absDR 1 t y ≤ A * (wF 1 o (Xi Y t y) + wM 2 o (Xi Y t y)) ∧
      F.absDR 2 t y ≤ A * (wF 2 o (Xi Y t y) + wM 3 o (Xi Y t y)) := by
  obtain ⟨Ap, hAp, bp⟩ := KU_bd j_Kp
  obtain ⟨AS, hAS, bS⟩ := KU_bd j_KS
  obtain ⟨A0, hA0, b0⟩ := KU_bd (j_Ku 0)
  obtain ⟨A1, hA1, b1⟩ := KU_bd (j_Ku 1)
  obtain ⟨A2, hA2, b2⟩ := KU_bd (j_Ku 2)
  obtain ⟨B0, hB0, r0⟩ := KR_bd V 0
  obtain ⟨B1, hB1, r1⟩ := KR_bd V 1
  obtain ⟨B2, hB2, r2⟩ := KR_bd V 2
  obtain ⟨B3, hB3, r3⟩ := KR_bd V 3
  refine ⟨(Ap + A0 + A1 + A2 + AS) + (B0 + B1 + B2 + B3), by positivity, fun {J Y m F t o} h y => ?_⟩
  obtain ⟨gp, sp, ep, sS, eS, hu⟩ := h.U
  obtain ⟨-, p1, p2, -⟩ := h.ders gp sp ep y
  obtain ⟨-, S1, S2, -⟩ := h.ders h.rep.S sS eS y
  obtain ⟨-, u1, u2, u3⟩ := h.ders h.rep.u (hu 0).1 (hu 0).2 y
  obtain ⟨-, v1, v2, -⟩ := h.ders h.rep.w₁ (hu 1).1 (hu 1).2 y
  obtain ⟨-, w1, w2, -⟩ := h.ders h.rep.w₂ (hu 2).1 (hu 2).2 y
  obtain ⟨K0, g0, s0, e0⟩ := h.R 0
  obtain ⟨K1, g1, s1, e1⟩ := h.R 1
  obtain ⟨K2, g2, s2, e2⟩ := h.R 2
  obtain ⟨K3, g3, s3, e3⟩ := h.R 3
  obtain ⟨-, f01, f02, -⟩ := h.ders g0 s0 e0 y
  obtain ⟨-, f11, f12, -⟩ := h.ders g1 s1 e1 y
  obtain ⟨-, f21, f22, -⟩ := h.ders g2 s2 e2 y
  obtain ⟨-, f31, f32, -⟩ := h.ders g3 s3 e3 y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f01 f02 f11 f12 f21 f22 f31 f32
  set x := Xi Y t y
  have n1 := wM_nonneg 1 o x
  have n2 := wM_nonneg 2 o x
  have n3 := wM_nonneg 3 o x
  have m1 := wF_nonneg 1 o x
  have m2 := wF_nonneg 2 o x
  set S := Ap + A0 + A1 + A2 + AS with hS
  set B := B0 + B1 + B2 + B3 with hB
  have hS0 : 0 ≤ S := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Flow.absDU
    rw [p1, u1, v1, w1, S1]
    calc _ ≤ Ap * wM 1 o x + A0 * wM 1 o x + A1 * wM 1 o x + A2 * wM 1 o x + AS * wM 1 o x := by
          gcongr
          exacts [(bp o x).1, (b0 o x).1, (b1 o x).1, (b2 o x).1, (bS o x).1]
      _ = S * wM 1 o x := by rw [hS]; ring
      _ ≤ _ := by gcongr; linarith
  · unfold Flow.absDU
    rw [p2, u2, v2, w2, S2]
    calc _ ≤ Ap * wM 2 o x + A0 * wM 2 o x + A1 * wM 2 o x + A2 * wM 2 o x + AS * wM 2 o x := by
          gcongr
          exacts [(bp o x).2.1, (b0 o x).2.1, (b1 o x).2.1, (b2 o x).2.1, (bS o x).2.1]
      _ = S * wM 2 o x := by rw [hS]; ring
      _ ≤ _ := by gcongr; linarith
  · rw [u3]
    refine (b0 o x).2.2.trans (mul_le_mul_of_nonneg_right ?_ n3)
    rw [hS]; linarith
  · unfold Flow.absDR
    rw [f01, f11, f21, f31]
    calc _ ≤ B0 * (wF 1 o x + wM 2 o x) + B1 * (wF 1 o x + wM 2 o x) + B2 * (wF 1 o x + wM 2 o x) + B3 * (wF 1 o x + wM 2 o x) := by
          gcongr
          exacts [(r0 o x).1, (r1 o x).1, (r2 o x).1, (r3 o x).1]
      _ = B * (wF 1 o x + wM 2 o x) := by rw [hB]; ring
      _ ≤ _ := by gcongr; linarith
  · unfold Flow.absDR
    rw [f02, f12, f22, f32]
    calc _ ≤ B0 * (wF 2 o x + wM 3 o x) + B1 * (wF 2 o x + wM 3 o x) + B2 * (wF 2 o x + wM 3 o x) + B3 * (wF 2 o x + wM 3 o x) := by
          gcongr
          exacts [(r0 o x).2, (r1 o x).2, (r2 o x).2, (r3 o x).2]
      _ = B * (wF 2 o x + wM 3 o x) := by rw [hB]; ring
      _ ≤ _ := by gcongr; linarith

end DiffusionWaves.FB
