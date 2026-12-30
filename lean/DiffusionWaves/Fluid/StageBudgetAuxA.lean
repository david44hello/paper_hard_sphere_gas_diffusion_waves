-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxA

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ}

/- Functions of the pressure. -/

def Reg (φ : ℝ → ℝ) : Prop := ∀ x : ℝ, -1 < x → ContDiffAt ℝ (⊤ : ℕ∞) φ x

lemma Reg.deriv {φ : ℝ → ℝ} (h : Reg φ) : Reg (deriv φ) := by
  intro x hx
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ φ) x := (h x hx).fderiv_right (by simp)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ φ z 1) x := hf.clm_apply contDiffAt_const
  exact hc

lemma Reg.has {φ : ℝ → ℝ} (h : Reg φ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt φ (_root_.deriv φ x) x :=
  ((h x hx).differentiableAt (by simp)).hasDerivAt

lemma Reg.bound {φ : ℝ → ℝ} (h : Reg φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |x| ≤ 3 / 4 →
      |φ x| ≤ M ∧ |_root_.deriv φ x| ≤ M ∧ |φ x - φ 0| ≤ M * |x| := by
  have hK : ∀ x ∈ Icc (-(3 / 4) : ℝ) (3 / 4), -1 < x := fun x hx => by linarith [hx.1]
  have hc : ContinuousOn φ (Icc (-(3 / 4) : ℝ) (3 / 4)) :=
    fun x hx => (h x (hK x hx)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (_root_.deriv φ) (Icc (-(3 / 4) : ℝ) (3 / 4)) :=
    fun x hx => (h.deriv x (hK x hx)).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have h0 : (0 : ℝ) ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := by constructor <;> norm_num
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  refine ⟨A + B, add_nonneg hA0 hB0, fun x hx => ?_⟩
  have hx' : x ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := abs_le.mp hx
  have h₁ : |φ x| ≤ A := hA x hx'
  have h₂ : |_root_.deriv φ x| ≤ B := hB x hx'
  have h₃ : ‖φ x - φ 0‖ ≤ B * ‖x - 0‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h.has (hK z hz)).differentiableAt) hB h0 hx'
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h₃
  exact ⟨by linarith, by linarith,
    h₃.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

noncomputable def soundf (P : FluidPar) (x : ℝ) : ℝ := P.sound (x + 1)

noncomputable def heatf (P : FluidPar) (x : ℝ) : ℝ := (P.γ - 1) * (x + 1) / P.sound (x + 1)

noncomputable def invf (x : ℝ) : ℝ := (x + 1)⁻¹

lemma reg_rpow (e : ℝ) : Reg (fun x => (x + 1) ^ e) := by
  intro x hx
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x + 1) x := by fun_prop
  exact h.rpow_const_of_ne (by linarith : x + 1 ≠ 0)

lemma gamma_pos (P : FluidPar) : 0 < P.γ := by linarith [P.one_lt_γ]

lemma sound_pos (P : FluidPar) {p : ℝ} (hp : 0 < p) : 0 < P.sound p :=
  mul_pos (Real.sqrt_pos.mpr (gamma_pos P)) (Real.rpow_pos_of_pos hp _)

lemma reg_sound (P : FluidPar) : Reg (soundf P) :=
  fun x hx => contDiffAt_const.mul (reg_rpow _ x hx)

lemma reg_heat (P : FluidPar) : Reg (heatf P) := by
  intro x hx
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (P.γ - 1) * (x + 1)) x := by fun_prop
  exact h.div (reg_sound P x hx) (sound_pos P (by linarith)).ne'

lemma reg_inv : Reg invf := by
  intro x hx
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x + 1) x := by fun_prop
  exact h.inv (by linarith)

/- Composition with a function of the pressure. -/

variable {K : Set ℝ} {f f' g : ℝ → ℝ → ℝ}

lemma Bd.comp_reg {φ : ℝ → ℝ} (hφ : Reg φ) (hf : Env K f)
    (hs : ∀ s ∈ K, ∀ y, |f s y| ≤ 3 / 4) :
    Bd K (fun s y => φ (f s y)) := by
  obtain ⟨M, hM, hm⟩ := hφ.bound
  refine ⟨?_, M, hM, fun s hs' y => (hm _ (hs s hs' y)).1⟩
  intro s hs'
  have hc : ContinuousOn φ (Icc (-(3 / 4) : ℝ) (3 / 4)) :=
    fun x hx => (hφ x (by linarith [hx.1])).continuousAt.continuousWithinAt
  let T : ℝ → ℝ := fun x => φ (max (-(3 / 4)) (min (3 / 4) x))
  have hT : Continuous T := by
    apply hc.comp_continuous (by fun_prop)
    intro x
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he : (fun y => φ (f s y)) = fun y => T (f s y) := by
    funext y
    have h := abs_le.mp (hs s hs' y)
    simp only [T, min_eq_right h.2, max_eq_right h.1]
  rw [he]
  exact hT.measurable.comp (hf.meas s hs')

lemma Nice.comp_reg {φ : ℝ → ℝ} (hφ : Reg φ) (h0 : φ 0 = 0) (hf : Nice K f f')
    (hs : ∀ s ∈ K, ∀ y, |f s y| ≤ 3 / 4) :
    Nice K (fun s y => φ (f s y)) (fun s y => deriv φ (f s y) * f' s y) := by
  refine ⟨?_, ?_, Env.bmul (Bd.comp_reg hφ.deriv hf.env hs) hf.envt⟩
  · intro s hs' y
    have h := (abs_le.mp (hs s hs' y)).1
    exact (hφ.has (by linarith)).comp s (hf.der s hs' y)
  · obtain ⟨M, hM, hm⟩ := hφ.bound
    refine (hf.env.smul M).of_le (Bd.comp_reg hφ hf.env hs).meas ?_
    intro s hs' y
    have h := (hm _ (hs s hs' y)).2.2
    rw [h0, sub_zero] at h
    rwa [abs_mul, abs_of_nonneg hM]

lemma Nice.of_eq (hK : IsOpen K) (hf : Nice K f f') (h : ∀ s ∈ K, ∀ y, g s y = f s y) :
    Nice K g f' := by
  refine ⟨?_, hf.env.congr h, hf.envt⟩
  intro s hs y
  apply (hf.der s hs y).congr_of_eventuallyEq
  filter_upwards [hK.mem_nhds hs] with r hr
  exact h r hr y

lemma Nice.self (hf : Nice K f f') : Nice K f (dt f) :=
  hf.congr (fun _ hs y => hf.eq_dt hs y)

end StageWork

end DiffusionWaves
