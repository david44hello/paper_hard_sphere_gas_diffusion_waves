-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietSoundAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace QuietSoundAux

noncomputable section

/-! Bounds for the coefficients near the state at rest. -/

lemma qsLocalLinear {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) :
    ∃ M ≥ (1 : ℝ), ∀ᶠ z in 𝓝 x,
      |f z - f x| ≤ M * ‖z - x‖ ∧ |f z| ≤ M := by
  let A := fderiv ℝ f x
  have ho := (hasFDerivAt_iff_isLittleO.mp hf.hasFDerivAt).def
    (show (0 : ℝ) < 1 by norm_num)
  have hc := hf.continuousAt.eventually
    (Metric.ball_mem_nhds (f x) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨1 + ‖A‖ + |f x|, by linarith [norm_nonneg A, abs_nonneg (f x)], ?_⟩
  filter_upwards [ho, hc] with z hz hz'
  have h₁ : ‖f z - f x - A (z - x)‖ ≤ 1 * ‖z - x‖ := hz
  have h₂ := A.le_opNorm (z - x)
  have h₃ := norm_add_le (f z - f x - A (z - x)) (A (z - x))
  rw [sub_add_cancel] at h₃
  have h₄ : ‖f z - f x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz'
  constructor
  · rw [← Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (f x)) (norm_nonneg (z - x))]
  · have h₅ := abs_add_le (f z - f x) (f x)
    rw [sub_add_cancel] at h₅
    rw [Real.norm_eq_abs] at h₄
    linarith [norm_nonneg A]

lemma qsDiffDiv {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun z => f z / g z) x := by
  refine (hf.mul (hg.inv h0)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [div_eq_mul_inv]

lemma qsDiffConst {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    DifferentiableAt ℝ (fun z => f z / c) x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

lemma qsFiniteLinear (l : List (ℝ × ℝ → ℝ)) (x : ℝ × ℝ)
    (hl : ∀ f ∈ l, DifferentiableAt ℝ f x) :
    ∃ M ≥ (1 : ℝ), ∀ᶠ z in 𝓝 x, ∀ f ∈ l,
      |f z - f x| ≤ M * ‖z - x‖ ∧ |f z| ≤ M := by
  induction l with
  | nil => exact ⟨1, le_rfl, Eventually.of_forall fun _ _ h => by simp at h⟩
  | cons f l ih =>
    obtain ⟨A, hA, ha⟩ := qsLocalLinear (hl f (by simp))
    obtain ⟨B, hB, hb⟩ := ih (fun g hg => hl g (by simp [hg]))
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    filter_upwards [ha, hb] with z hz hz'
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨hz.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _)), hz.2.trans (le_max_left _ _)⟩
    · exact ⟨(hz' g hg).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (norm_nonneg _)), (hz' g hg).2.trans (le_max_right _ _)⟩

structure qsCoef (P : FluidPar) (M U p S : ℝ) : Prop where
  riem : |qsRiem P p| ≤ M * U
  entropy : |1 - qsE P S| ≤ M * U
  h : |qsH P S| ≤ M
  hsmall : |1 - qsH P S| ≤ M * U
  inv : |p⁻¹| ≤ M
  sound : |(P.sound p)⁻¹| ≤ M
  vel : |qsVel P p S| ≤ M
  beta : |qsVel P p S - Real.sqrt P.γ| ≤ M * U
  quad : |P.sound p * qsH P S / 4| ≤ M
  v : |qsV P p S| ≤ M * U
  tc : |qsTC P p S - qsK P| ≤ M * U
  pc : |qsPC P p S| ≤ M * U

set_option maxHeartbeats 800000 in
lemma qsCoefficients (P : FluidPar) :
    ∃ M ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ p S U : ℝ,
      |p - 1| ≤ U → |S| ≤ U → U < δ → qsCoef P M U p S := by
  let x : ℝ × ℝ := (1, 0)
  let l : List (ℝ × ℝ → ℝ) :=
    [fun z => qsRiem P z.1,
     fun z => qsE P z.2,
     fun z => qsH P z.2,
     fun z => z.1⁻¹,
     fun z => (P.sound z.1)⁻¹,
     fun z => qsVel P z.1 z.2,
     fun z => P.sound z.1 * qsH P z.2 / 4,
     fun z => qsV P z.1 z.2,
     fun z => qsTC P z.1 z.2,
     fun z => qsPC P z.1 z.2]
  have hγ := qsGamma P
  have hc : P.sound 1 ≠ 0 := (qsSoundPos P one_pos).ne'
  have he : 1 + qsE P 0 ≠ 0 := by unfold qsE; positivity
  have hd : ∀ f ∈ l, DifferentiableAt ℝ f x := by
    have hp : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1) x :=
      differentiableAt_fst
    have hs : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2) x :=
      differentiableAt_snd
    have hpow (r : ℝ) : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 ^ r) x :=
      hp.rpow_const (Or.inl (by simp [x]))
    have hR : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsRiem P z.1) x :=
      ((hpow _).sub_const 1).const_mul _
    have hE : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsE P z.2) x :=
      (qsDiffConst hs P.cp).neg.exp
    have hH : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsH P z.2) x :=
      qsDiffDiv (differentiableAt_const _) (hE.const_add 1) he
    have hH' : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsH' P z.2) x :=
      qsDiffDiv (qsDiffConst (hE.const_mul 2) P.cp) ((hE.const_add 1).pow 2)
        (pow_ne_zero _ he)
    have hsound : DifferentiableAt ℝ (fun z : ℝ × ℝ => P.sound z.1) x :=
      (hpow _).const_mul _
    have hG : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsG P z.1 z.2) x :=
      qsDiffDiv hH hsound hc
    have hV : DifferentiableAt ℝ (fun z : ℝ × ℝ => qsV P z.1 z.2) x :=
      hH'.mul hR
    intro f hf
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hR
    · exact hE
    · exact hH
    · exact hp.inv (by simp [x])
    · exact hsound.inv hc
    · exact qsDiffConst (hsound.mul (hE.const_add 1)) 2
    · exact qsDiffConst (hsound.mul hH) 4
    · exact hV
    · exact (hG.mul (hp.const_mul _)).add hV
    · exact ((qsDiffDiv (differentiableAt_const _) hp (by simp [x])).add_const _).sub
        (hG.const_mul _)
  obtain ⟨M, hM, hm⟩ := qsFiniteLinear l x hd
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨M, hM, δ, hδ, ?_⟩
  intro p S U hp hS hU
  let z : ℝ × ℝ := (p, S)
  have hn : ‖z - x‖ ≤ U := by
    simp only [z, x, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs, sub_zero]
    exact max_le hp hS
  have hz : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hn.trans_lt hU
  have h (f : ℝ × ℝ → ℝ) (hf : f ∈ l) :
      |f z - f x| ≤ M * U ∧ |f z| ≤ M := by
    have h' := hball hz f hf
    exact ⟨h'.1.trans (mul_le_mul_of_nonneg_left hn (by linarith)), h'.2⟩
  have hR := h (fun z => qsRiem P z.1) (by simp [l])
  have hE := h (fun z => qsE P z.2) (by simp [l])
  have hH := h (fun z => qsH P z.2) (by simp [l])
  have hvel := h (fun z => qsVel P z.1 z.2) (by simp [l])
  have hV := h (fun z => qsV P z.1 z.2) (by simp [l])
  have hTC := h (fun z => qsTC P z.1 z.2) (by simp [l])
  have hPC := h (fun z => qsPC P z.1 z.2) (by simp [l])
  have eR : qsRiem P 1 = 0 := by simp [qsRiem]
  have eE : qsE P 0 = 1 := by simp [qsE]
  have eH : qsH P 0 = 1 := by rw [qsH, eE]; norm_num
  have ec : P.sound 1 = Real.sqrt P.γ := by simp [FluidPar.sound]
  have ev : qsVel P 1 0 = Real.sqrt P.γ := by
    rw [qsVel, ec, eE]
    ring
  have eV : qsV P 1 0 = 0 := by simp [qsV, eR]
  have eT : qsTC P 1 0 = qsK P := by
    rw [qsTC, qsG, eH, ec, eV, qsK]
    ring
  have eP : qsPC P 1 0 = 0 := by
    rw [qsPC, qsG, eH, ec, qsK, qsA, FluidPar.D]
    ring
  refine ⟨?_, ?_, hH.2, ?_, (h (fun z => z.1⁻¹) (by simp [l])).2,
    (h (fun z => (P.sound z.1)⁻¹) (by simp [l])).2, hvel.2, ?_,
    (h (fun z => P.sound z.1 * qsH P z.2 / 4) (by simp [l])).2,
    ?_, ?_, ?_⟩
  · simpa only [x, z, eR, sub_zero] using hR.1
  · rw [abs_sub_comm]
    simpa only [x, z, eE] using hE.1
  · rw [abs_sub_comm]
    simpa only [x, z, eH] using hH.1
  · simpa only [x, z, ev] using hvel.1
  · simpa only [x, z, eV, sub_zero] using hV.1
  · simpa only [x, z, eT] using hTC.1
  · simpa only [x, z, eP, sub_zero] using hPC.1

end

end QuietSoundAux

end DiffusionWaves
