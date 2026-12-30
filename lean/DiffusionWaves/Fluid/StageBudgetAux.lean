-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart2A

public import DiffusionWaves.Fluid.MeetRegularity

public import DiffusionWaves.Fluid.MeetBalanceAux

public import DiffusionWaves.Fluid.Meetings

public import DiffusionWaves.Fluid.Supremum

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

namespace StageL2

lemma mul_integrable {f g : ℝ → ℝ} (hf : StageL2 f)
    (hg : StageL2 g) : Integrable (fun x => f x * g x) volume := by
  apply (hf.2.add hg.2).mono' (hf.1.mul hg.1).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  have h := sq_nonneg (|f x| - |g x|)
  have h' := sq_nonneg (|f x| + |g x|)
  have hf' := sq_abs (f x)
  have hg' := sq_abs (g x)
  nlinarith only [h, h', hf', hg']

end StageL2

def StageBdd (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M

namespace StageBdd

lemma const (c : ℝ) : StageBdd (fun _ => c) :=
  ⟨measurable_const, |c|, abs_nonneg _, fun _ => le_rfl⟩

lemma add {f g : ℝ → ℝ} (hf : StageBdd f) (hg : StageBdd g) :
    StageBdd (fun x => f x + g x) := by
  obtain ⟨mf, A, ha, hA⟩ := hf
  obtain ⟨mg, B, hb, hB⟩ := hg
  exact ⟨mf.add mg, A + B, add_nonneg ha hb,
    fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

lemma mul {f g : ℝ → ℝ} (hf : StageBdd f) (hg : StageBdd g) :
    StageBdd (fun x => f x * g x) := by
  obtain ⟨mf, A, ha, hA⟩ := hf
  obtain ⟨mg, B, hb, hB⟩ := hg
  refine ⟨mf.mul mg, A * B, mul_nonneg ha hb, ?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ha

lemma pow {f : ℝ → ℝ} (hf : StageBdd f) (j : ℕ) :
    StageBdd (fun x => f x ^ j) := by
  obtain ⟨mf, A, ha, hA⟩ := hf
  refine ⟨mf.pow_const j, A ^ j, pow_nonneg ha _, ?_⟩
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hA x) _

lemma abs {f : ℝ → ℝ} (hf : StageBdd f) :
    StageBdd (fun x => |f x|) := by
  obtain ⟨mf, A, ha, hA⟩ := hf
  refine ⟨mf.abs, A, ha, ?_⟩
  intro x
  rw [abs_abs]
  exact hA x

lemma mul_L2 {f g : ℝ → ℝ} (hf : StageBdd f) (hg : StageL2 g) :
    StageL2 (fun x => f x * g x) := by
  obtain ⟨mf, A, ha, hA⟩ := hf
  refine ⟨mf.mul hg.1, ?_⟩
  apply (hg.2.const_mul (A ^ 2)).mono'
    ((mf.mul hg.1).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg (f x * g x)), mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
  rw [sq_abs] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end StageBdd

namespace StageL2

lemma mul_bdd {f g : ℝ → ℝ} (hf : StageL2 f) (hg : StageBdd g) :
    StageL2 (fun x => f x * g x) := by
  have h := hg.mul_L2 hf
  simpa only [mul_comm] using h

lemma bdd_of_deriv {f g : ℝ → ℝ} (hf : StageL2 f)
    (hg : StageL2 g) (hd : ∀ x, HasDerivAt f (g x) x) :
    StageBdd f := by
  let H := fun x => 2 * f x * g x
  have hi : Integrable H volume := (hf.scale 2).mul_integrable hg
  have hder : ∀ x, HasDerivAt (fun y => f y ^ 2) (H x) x := by
    intro x
    have h := (hd x).mul (hd x)
    rw [show (fun y => f y ^ 2) = (fun y => f y * f y) by
      funext y
      exact pow_two _]
    rw [show H x = g x * f x + f x * g x by unfold H; ring]
    exact h
  let M := ∫ x, ‖H x‖
  have hM : 0 ≤ M := integral_nonneg (fun x => norm_nonneg _)
  have hinterval : ∀ a b : ℝ, a ≤ b → |f b ^ 2 - f a ^ 2| ≤ M := by
    intro a b hab
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => f x ^ 2) (f' := H) (a := a) (b := b)
      (fun x _ => hder x) hi.intervalIntegrable
    rw [← he, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact setIntegral_le_integral hi.norm
      (Filter.Eventually.of_forall (fun x => norm_nonneg _))
  refine ⟨hf.1, f 0 ^ 2 + M + 1, by positivity, ?_⟩
  intro x
  have hx : f x ^ 2 ≤ f 0 ^ 2 + M := by
    rcases le_total 0 x with h | h
    · linarith only [(abs_le.mp (hinterval 0 x h)).2]
    · linarith only [(abs_le.mp (hinterval x 0 h)).1]
  have hsq := sq_nonneg (|f x| - 1)
  have hfx := sq_abs (f x)
  nlinarith only [hx, hsq, hfx, sq_nonneg (f 0), hM]

end StageL2

lemma stage_tame_smooth {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hf : Tame J f) {t : ℝ} (ht : t ∈ J)
    (j k : ℕ) : ContDiff ℝ k ((dy^[j] f) t) := by
  induction j generalizing k with
  | zero =>
    rw [Function.iterate_zero_apply]
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hm : (t, y) ∈ J ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
    have hu := hf.1.contDiffAt ((hJ.prod isOpen_univ).mem_nhds hm)
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (t, x)) y := by
      fun_prop
    have hu' : ContDiffAt ℝ (⊤ : ℕ∞) (f t) y := hu.comp y hp
    exact hu'.of_le (by simp)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change ContDiff ℝ k (deriv ((dy^[j] f) t))
    have hh := ih (k + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hh
    first
    | exact hh.deriv le_rfl
    | exact hh.deriv
    | exact (contDiff_succ_iff_deriv.mp hh).2.2
    | exact (contDiff_succ_iff_deriv.mp hh).2

lemma stage_tame_hasDeriv {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hf : Tame J f) {t : ℝ} (ht : t ∈ J)
    (j : ℕ) (y : ℝ) :
    HasDerivAt ((dy^[j] f) t) ((dy^[j + 1] f) t y) y := by
  rw [Function.iterate_succ_apply']
  exact ((stage_tame_smooth hJ hf ht j 1).differentiable (by simp) y).hasDerivAt

lemma stage_tame_bdd {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hf : Tame J f) {t : ℝ} (ht : t ∈ J)
    (j : ℕ) : StageBdd ((dy^[j] f) t) := by
  exact (stage_tame_L2 hJ hf ht j).bdd_of_deriv
    (stage_tame_L2 hJ hf ht (j + 1)) (stage_tame_hasDeriv hJ hf ht j)

namespace StageSlab

lemma R_L2 (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (j : ℕ) : StageL2 (I.F.absDR j t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hu := (stage_tame_L2 hs.isOpen hs.tame_Ru h j).abs
  have hw₁ := (stage_tame_L2 hs.isOpen hs.tame_R₁ h j).abs
  have hw₂ := (stage_tame_L2 hs.isOpen hs.tame_R₂ h j).abs
  have hS := (stage_tame_L2 hs.isOpen hs.tame_RS h j).abs
  exact ((hu.add hw₁).add hw₂).add hS

lemma J_L2 (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    StageL2 (I.F.J t) := by
  exact (I.U_L2 ht 1).add (I.R_L2 ht 0)

lemma U_bdd (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (j : ℕ) : StageBdd (I.F.absDU j t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hp := (stage_tame_bdd hs.isOpen hs.tame_p h j).abs
  have hu := (stage_tame_bdd hs.isOpen hs.tame_u h j).abs
  have hw₁ := (stage_tame_bdd hs.isOpen hs.tame_w₁ h j).abs
  have hw₂ := (stage_tame_bdd hs.isOpen hs.tame_w₂ h j).abs
  have hS := (stage_tame_bdd hs.isOpen hs.tame_S h j).abs
  exact (((hp.add hu).add hw₁).add hw₂).add hS

lemma J_bdd (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    StageBdd (I.F.J t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hu := (stage_tame_bdd hs.isOpen hs.tame_Ru h 0).abs
  have hw₁ := (stage_tame_bdd hs.isOpen hs.tame_R₁ h 0).abs
  have hw₂ := (stage_tame_bdd hs.isOpen hs.tame_R₂ h 0).abs
  have hS := (stage_tame_bdd hs.isOpen hs.tame_RS h 0).abs
  exact (I.U_bdd ht 1).add (((hu.add hw₁).add hw₂).add hS)

lemma src_integrable (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    Integrable (fun y => |I.F.src t y|) volume := by
  have hi := ((I.U_L2 ht 1).mul_integrable (I.J_L2 ht)).const_mul C₀
  have hm : Measurable (I.F.src t) :=
    (stage_tame_diff I.h.solves.isOpen I.h.solves.tame_src
      (I.mem_open ht)).continuous.measurable
  apply hi.mono' hm.abs.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_abs]
  exact I.h.src_le t (I.mem_near ht) y

lemma z_bdd (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    StageBdd (I.z t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hS := stage_tame_bdd hs.isOpen hs.tame_S h 1
  have hu := stage_tame_bdd hs.isOpen hs.tame_u h 2
  have hz := (StageBdd.const I.Λ⁻¹).mul
    (hS.add ((StageBdd.const P.α).mul hu)).abs
  have heq : I.z t = fun y =>
      I.Λ⁻¹ * |(dy^[1] I.F.S) t y + P.α * (dy^[2] I.F.u) t y| := by
    funext y
    unfold z
    rw [I.st_deriv ht y, div_eq_mul_inv, mul_comm]
    rfl
  rw [heq]
  exact hz

lemma st_second_L2 (I : StageSlab P C₀) {t : ℝ}
    (ht : t ∈ I.times) :
    StageL2 ((dy^[2] (I.F.St P)) t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have he : dy (I.F.St P) t = fun y =>
      dy I.F.S t y + P.α * (dy^[2] I.F.u) t y :=
    funext (I.st_deriv ht)
  have he' : (dy^[2] (I.F.St P)) t = fun y =>
      (dy^[2] I.F.S) t y + P.α * (dy^[3] I.F.u) t y := by
    funext y
    change deriv (dy (I.F.St P) t) y = _
    rw [he]
    exact ((stage_tame_hasDeriv hs.isOpen hs.tame_S h 1 y).add
      ((stage_tame_hasDeriv hs.isOpen hs.tame_u h 2 y).const_mul P.α)).deriv
  rw [he']
  exact (stage_tame_L2 hs.isOpen hs.tame_S h 2).add
    ((stage_tame_L2 hs.isOpen hs.tame_u h 3).scale P.α)

lemma pressure_lower (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {t : ℝ} (ht : t ∈ I.times) (y : ℝ) :
    1 / 2 ≤ I.F.p t y := by
  have hb : |I.F.p' t y| ≤ I.F.absU t y := by
    unfold Flow.absU
    linarith [abs_nonneg (I.F.u t y), abs_nonneg (I.F.w₁ t y),
      abs_nonneg (I.F.w₂ t y), abs_nonneg (I.F.S t y)]
  have hp := (abs_le.mp (hb.trans ((I.U_bound hC ht y).1.trans hn))).1
  unfold Flow.p' at hp
  linarith only [hp]

lemma ft_deriv_L2 (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {t : ℝ} (ht : t ∈ I.times) :
    StageL2 (dy (I.F.Ft P) t) := by
  have hs := I.h.solves
  have h := I.mem_open ht
  let p₁ := (dy^[1] I.F.p') t
  let p₂ := (dy^[2] I.F.p') t
  let q := fun y => 1 / I.F.p t y - 1
  let v := fun y => -1 / I.F.p t y ^ 2
  have hp : ∀ y, HasDerivAt (I.F.p t) (p₁ y) y := by
    intro y
    have he : I.F.p t = fun x => I.F.p' t x + 1 := by
      funext x
      simp [Flow.p']
    rw [he]
    exact (stage_tame_hasDeriv hs.isOpen hs.tame_p h 0 y).add_const 1
  have hp' : dy I.F.p t = p₁ := funext (fun y => (hp y).deriv)
  have hp₀ : ∀ y, 0 < I.F.p t y := hs.p_pos t h
  have hpc : Continuous (I.F.p t) :=
    continuous_iff_continuousAt.mpr (fun y => (hp y).continuousAt)
  have hq : ∀ y, HasDerivAt q (v y * p₁ y) y := by
    intro y
    have hd := ((hasDerivAt_const y (1 : ℝ)).div (hp y)
      (hp₀ y).ne').sub_const 1
    have he : v y * p₁ y =
        (0 * I.F.p t y - 1 * p₁ y) / I.F.p t y ^ 2 := by
      unfold v
      ring
    rw [he]
    exact hd
  have bq : StageBdd q := by
    refine ⟨(continuous_iff_continuousAt.mpr
      (fun y => (hq y).continuousAt)).measurable, 1, by norm_num, ?_⟩
    intro y
    have hl := I.pressure_lower hC hn ht y
    have hu : 1 / I.F.p t y ≤ 2 := by
      rw [div_le_iff₀ (hp₀ y)]
      linarith only [hl]
    have hz : 0 ≤ 1 / I.F.p t y := (div_pos one_pos (hp₀ y)).le
    unfold q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have bv : StageBdd v := by
    refine ⟨measurable_const.div (hpc.measurable.pow_const 2),
      4, by norm_num, ?_⟩
    intro y
    have hl := I.pressure_lower hC hn ht y
    unfold v
    rw [abs_div, abs_neg, abs_one, abs_of_pos (pow_pos (hp₀ y) 2),
      div_le_iff₀ (pow_pos (hp₀ y) 2)]
    nlinarith only [hl, sq_nonneg (I.F.p t y - 1 / 2)]
  have hp₁ : StageL2 p₁ := stage_tame_L2 hs.isOpen hs.tame_p h 1
  have bp₁ : StageBdd p₁ := stage_tame_bdd hs.isOpen hs.tame_p h 1
  have hp₂ : StageL2 p₂ := stage_tame_L2 hs.isOpen hs.tame_p h 2
  have he : I.F.Ft P t = fun y =>
      P.α * q y * p₁ y + I.F.RS t y +
        P.α * (P.μ₁ - P.α) * (dy^[2] I.F.u) t y +
          P.α * dy I.F.Ru t y := by
    funext y
    unfold Flow.Ft q
    rw [hp', one_div]
  have he' : dy (I.F.Ft P) t = fun y =>
      (P.α * (v y * p₁ y) * p₁ y + P.α * q y * p₂ y) +
        (dy^[1] I.F.RS) t y +
        P.α * (P.μ₁ - P.α) * (dy^[3] I.F.u) t y +
        P.α * (dy^[2] I.F.Ru) t y := by
    funext y
    change deriv (I.F.Ft P t) y = _
    rw [he]
    have h₁ := ((hq y).const_mul P.α).mul
      (stage_tame_hasDeriv hs.isOpen hs.tame_p h 1 y)
    have h₂ := h₁.add (stage_tame_hasDeriv hs.isOpen hs.tame_RS h 0 y)
    have h₃ := h₂.add ((stage_tame_hasDeriv hs.isOpen hs.tame_u h 2 y).const_mul
      (P.α * (P.μ₁ - P.α)))
    exact (h₃.add
      ((stage_tame_hasDeriv hs.isOpen hs.tame_Ru h 1 y).const_mul P.α)).deriv
  rw [he']
  have h₁ := ((bv.mul_L2 hp₁).scale P.α).mul_bdd bp₁
  have h₂ := ((StageBdd.const P.α).mul bq).mul_L2 hp₂
  have h₃ := stage_tame_L2 hs.isOpen hs.tame_RS h 1
  have h₄ := (stage_tame_L2 hs.isOpen hs.tame_u h 3).scale
    (P.α * (P.μ₁ - P.α))
  have h₅ := (stage_tame_L2 hs.isOpen hs.tame_Ru h 2).scale P.α
  exact (((h₁.add h₂).add h₃).add h₄).add h₅

def smoothDensity (I : StageSlab P C₀) (t : ℝ) :=
  sq (dy^[2] (I.F.St P)) t + sq (dy (I.F.Ft P)) t + sq I.F.src t

lemma g_L2_and_mass (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {t : ℝ} (ht : t ∈ I.times) :
    StageL2 (I.g t) ∧ I.k t = I.smoothDensity t / I.Λ ^ 2 := by
  have h₁ := I.st_second_L2 ht
  have h₂ := I.ft_deriv_L2 hC hn ht
  have h₃ : StageL2 (I.F.src t) :=
    stage_tame_L2 I.h.solves.isOpen I.h.solves.tame_src (I.mem_open ht) 0
  have he : (fun y => I.g t y ^ 2) = fun y =>
      ((dy^[2] (I.F.St P)) t y ^ 2 + dy (I.F.Ft P) t y ^ 2 +
        I.F.src t y ^ 2) / I.Λ ^ 2 := by
    funext y
    unfold g
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hm : Measurable (I.g t) := by
    have hm' := ((h₁.1.pow_const 2).add (h₂.1.pow_const 2)).add
      (h₃.1.pow_const 2)
    exact (Real.continuous_sqrt.measurable.comp hm').div measurable_const
  have hi₁ : Integrable (fun y =>
      (dy^[2] (I.F.St P)) t y ^ 2 + dy (I.F.Ft P) t y ^ 2) volume :=
    h₁.2.add h₂.2
  have hi₂ : Integrable (fun y =>
      (dy^[2] (I.F.St P)) t y ^ 2 + dy (I.F.Ft P) t y ^ 2 +
        I.F.src t y ^ 2) volume :=
    hi₁.add h₃.2
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [he]
    exact hi₂.div_const _
  · unfold k smoothDensity sq
    rw [he, integral_div, integral_add hi₁ h₃.2, integral_add h₁.2 h₂.2]

end StageSlab

def StageChargeInt (f : ℝ → Charge) : Prop :=
  Integrable (fun y => (f y).err) volume ∧
  Integrable (fun y => (f y).diss) volume ∧
  Integrable (fun y => (f y).rem) volume

namespace StageChargeInt

lemma join {f g : ℝ → Charge}
    (hf : StageChargeInt f) (hg : StageChargeInt g) :
    StageChargeInt (fun y => (f y).join (g y)) := by
  exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩

lemma direct {f : ℝ → ℝ} (hf : Integrable f volume) :
    StageChargeInt (fun y => Charge.direct (f y)) := by
  exact ⟨hf.abs, integrable_zero _ _ _, hf.abs⟩

lemma product {f g : ℝ → ℝ} (hf : StageL2 f) (hg : StageL2 g) :
    StageChargeInt (fun y => Charge.product (f y) (g y)) := by
  exact ⟨(hf.mul_integrable hg).abs, hf.2, hg.2⟩

lemma multiple {f : ℝ → ℝ} (hf : StageL2 f) (n : ℝ) :
    StageChargeInt (fun y => Charge.multiple n (f y)) := by
  exact ⟨hf.2.const_mul n, hf.2, integrable_zero _ _ _⟩

end StageChargeInt

namespace StageSlab

lemma wave_L2 (I : StageSlab P C₀) {D : ℝ} (hw : I.Waves D)
    {t : ℝ} (ht : t ∈ I.times) (w : Bool) :
    StageL2 (I.wave w t) := by
  have hm := (hw t ht w).1.measurable
  refine ⟨hm, ?_⟩
  apply ((I.absU_L2 ht).scale D).2.mono'
    (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hw t ht w).2 y).1 2

lemma wave_bdd (I : StageSlab P C₀) {D : ℝ} (hD : 0 < D)
    (hw : I.Waves D) {t : ℝ} (ht : t ∈ I.times) (w : Bool) :
    StageBdd (I.wave w t) := by
  exact ⟨(hw t ht w).1.measurable, D * I.n, mul_nonneg hD.le I.n_pos.le,
    fun y => ((hw t ht w).2 y).2.1⟩

lemma wave_deriv_L2 (I : StageSlab P C₀) {D : ℝ} (hw : I.Waves D)
    {t : ℝ} (ht : t ∈ I.times) (w : Bool) :
    StageL2 (dy (I.wave w) t) := by
  have hm : Measurable (dy (I.wave w) t) := measurable_deriv _
  refine ⟨hm, ?_⟩
  apply ((I.U_L2 ht 1).scale D).2.mono'
    (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hw t ht w).2 y).2.2 2

lemma integrable_a (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) :
    StageChargeInt (fun y => (I.point t y).termA) := by
  have hu := I.U_L2 ht 1
  have hu₂ := I.U_L2 ht 2
  have hr := I.R_L2 ht 0
  have hj := I.J_L2 ht
  have h₁ := (hu.scale (I.n ^ 19)).mul_integrable hj
  have h₂ := (hu.scale (I.n ^ 18)).mul_integrable hr
  have h₃ := (hu₂.scale (I.n ^ 18)).mul_integrable hj
  have h₄ := (I.src_integrable ht).const_mul (I.n ^ 19)
  exact StageChargeInt.direct (((h₁.add h₂).add h₃).add h₄)

lemma integrable_b (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (hr : StageBdd (fun y => (I.point t y).r)) :
    StageChargeInt (fun y => (I.point t y).termB) := by
  have hS : StageL2 (I.F.S t) :=
    stage_tame_L2 I.h.solves.isOpen I.h.solves.tame_S (I.mem_open ht) 0
  have h₁ := ((StageBdd.const I.n).mul (hr.pow 19)).mul_L2 hS.abs
  exact StageChargeInt.direct (h₁.mul_integrable (I.U_L2 ht 1))

lemma integrable_c (I : StageSlab P C₀) {D : ℝ} (hD : 0 < D)
    (hw : I.Waves D) {t : ℝ} (ht : t ∈ I.times) :
    StageChargeInt (fun y => (I.point t y).termC) := by
  have hu := (stage_tame_L2 I.h.solves.isOpen I.h.solves.tame_u
    (I.mem_open ht) 2).scale P.α
  have hc : ∀ w : Bool, StageChargeInt (fun y =>
      (I.point t y).termC' (I.wave w t y) (dy (I.wave w) t y)) := by
    intro w
    have hb := I.wave_bdd hD hw ht w
    have hd := I.wave_deriv_L2 hw ht w
    have h₁ := (hb.pow 9).mul_L2 hd
    have h₂ := ((hb.pow 9).mul_L2 (I.z_L2 ht)).mul_bdd
      (StageBdd.const I.Λ)
    have h₃ := ((hb.pow 18).mul_L2 hd).mul_integrable hu
    exact (StageChargeInt.product h₁ h₂).join (StageChargeInt.direct h₃)
  exact (hc true).join (hc false)

lemma integrable_d (I : StageSlab P C₀) {D : ℝ} (hD : 0 < D)
    (hw : I.Waves D) {t : ℝ} (ht : t ∈ I.times) :
    StageChargeInt (fun y => (I.point t y).termD) := by
  have hd : ∀ w : Bool, StageChargeInt (fun y =>
      (I.point t y).termD' (I.wave w t y) (dy (I.wave w) t y)) := by
    intro w
    have hb := I.wave_bdd hD hw ht w
    have h₁ := (hb.pow 9).mul_L2 (I.wave_deriv_L2 hw ht w)
    have h₂ := ((hb.pow 8).mul (I.U_bdd ht 1)).mul_L2 (I.J_L2 ht)
    exact StageChargeInt.product h₁ h₂
  exact (hd true).join (hd false)

lemma integrable_e (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (hr : StageBdd (fun y => (I.point t y).r)) :
    StageChargeInt (fun y => (I.point t y).termE) := by
  have hz := I.z_bdd ht
  have h₁ := (I.z_L2 ht).mul_bdd (hr.pow 10)
  have h₂ := (hz.mul (hr.pow 9)).mul_L2 (I.J_L2 ht)
  have h₃ := (((hz.pow 2).mul (hr.pow 18)).mul_L2
    (I.U_L2 ht 1)).mul_integrable (I.J_L2 ht)
  exact ((StageChargeInt.product h₁ h₂).join
    (StageChargeInt.direct h₃)).join (StageChargeInt.multiple h₁ I.n)

lemma integrable_f (I : StageSlab P C₀) {D : ℝ} (hD : 0 < D)
    (hw : I.Waves D) {t : ℝ} (ht : t ∈ I.times) :
    StageChargeInt (fun y => (I.point t y).termF) := by
  have hf : ∀ w v : Bool, StageChargeInt (fun y =>
      (I.point t y).termF' (I.wave w t y) (I.wave v t y)) := by
    intro w v
    have hb := I.wave_bdd hD hw ht w
    have h₁ := (I.z_L2 ht).mul_bdd (hb.pow 10)
    have h₂ := ((StageBdd.const I.Λ).mul (hb.pow 9)).mul_L2
      (I.wave_L2 hw ht v)
    exact StageChargeInt.product h₁ h₂
  exact (hf true false).join (hf false true)

lemma integrable_g (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (hr : StageBdd (fun y => (I.point t y).r)) (hg : StageL2 (I.g t)) :
    StageChargeInt (fun y => (I.point t y).termG) := by
  have h₁ := (I.z_L2 ht).mul_bdd (hr.pow 10)
  have h₂ := (hg.mul_bdd (hr.pow 9)).mul_bdd (hr.add (I.J_bdd ht))
  exact StageChargeInt.product h₁ h₂

lemma integrable_h (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times)
    (hr : StageBdd (fun y => (I.point t y).r)) :
    StageChargeInt (fun y => (I.point t y).termH) := by
  have h₁ := (I.z_L2 ht).mul_bdd (hr.pow 10)
  have h₂ := (((I.z_bdd ht).pow 3).mul (hr.pow 9)).mul_L2 (I.J_L2 ht)
  exact StageChargeInt.product h₁ h₂

lemma space_integrable (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {D : ℝ} (hD : 0 < D) (hw : I.Waves D) :
    I.SpaceIntegrable := by
  intro t ht
  have hr : StageBdd (fun y => (I.point t y).r) :=
    (I.wave_bdd hD hw ht true).abs.add (I.wave_bdd hD hw ht false).abs
  have hg := (I.g_L2_and_mass hC hn ht).1
  exact (((((((I.integrable_a ht).join (I.integrable_b ht hr)).join
    (I.integrable_c hD hw ht)).join (I.integrable_d hD hw ht)).join
    (I.integrable_e ht hr)).join (I.integrable_f hD hw ht)).join
    (I.integrable_g ht hr hg)).join (I.integrable_h ht hr)

lemma smoothDensity_nonneg (I : StageSlab P C₀) (t : ℝ) :
    0 ≤ I.smoothDensity t := by
  have hsq : ∀ f : ℝ → ℝ → ℝ, 0 ≤ sq f t :=
    fun f => integral_nonneg (fun y => sq_nonneg _)
  exact add_nonneg (add_nonneg (hsq _) (hsq _)) (hsq _)

end StageSlab

lemma stage_primitive_of_bound (I : StageSlab P C₀)
    {a M : ℝ} {f g : ℝ → ℝ} (ha : a ≤ I.t₁)
    (hc : ContinuousOn g (Icc a I.t₂))
    (hg : ∀ t, 0 ≤ g t)
    (he : ∀ t ∈ I.times, f t = g t)
    (hb : (∫ s in a..I.t₂, g s) ≤ M) :
    StagePrimitive I f M := by
  have ha₂ := ha.trans I.ht₂.1
  let π := fun s : ℝ => max a (min I.t₂ s)
  let G := fun s => g (π s)
  have hπ : Continuous π := by
    unfold π
    fun_prop
  have hmem : ∀ s, π s ∈ Icc a I.t₂ := by
    intro s
    exact ⟨le_max_left _ _, max_le ha₂ (min_le_left _ _)⟩
  have hG : Continuous G := hc.comp_continuous hπ hmem
  have hGe : ∀ s ∈ Icc a I.t₂, G s = g s := by
    intro s hs
    unfold G π
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hG₀ : ∀ s, 0 ≤ G s := fun s => hg _
  have hGb : (∫ s in a..I.t₂, G s) ≤ M := by
    have heq : (∫ s in a..I.t₂, G s) = ∫ s in a..I.t₂, g s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ha₂] at hs
      exact hGe s hs
    exact heq.le.trans hb
  refine ⟨fun t => ∫ s in I.t₁..t, G s, by simp, ?_⟩
  intro t ht
  have hGt : G t = f t :=
    (hGe t ⟨ha.trans ht.1, ht.2⟩).trans (he t ht).symm
  have hi : IntervalIntegrable G volume I.t₁ t :=
    hG.intervalIntegrable I.t₁ t
  have hd : HasDerivAt (fun x => ∫ s in I.t₁..x, G s) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right hi
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  rw [hGt] at hd
  refine ⟨hd, intervalIntegral.integral_nonneg ht.1 (fun s _ => hG₀ s), ?_⟩
  have hi₁ : IntervalIntegrable G volume a I.t₁ :=
    hG.intervalIntegrable a I.t₁
  have hi₂ : IntervalIntegrable G volume a t :=
    hG.intervalIntegrable a t
  have hi₃ : IntervalIntegrable G volume t I.t₂ :=
    hG.intervalIntegrable t I.t₂
  have h₁ := intervalIntegral.integral_add_adjacent_intervals hi₁ hi
  have h₂ := intervalIntegral.integral_add_adjacent_intervals hi₂ hi₃
  have h₃ : 0 ≤ ∫ s in a..I.t₁, G s :=
    intervalIntegral.integral_nonneg ha (fun s _ => hG₀ s)
  have h₄ : 0 ≤ ∫ s in t..I.t₂, G s :=
    intervalIntegral.integral_nonneg ht.2 (fun s _ => hG₀ s)
  linarith only [h₁, h₂, h₃, h₄, hGb]

lemma stage_k_primitive (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {C L : ℝ} (hs : I.SmoothBound C)
    (hL : C ≤ L) (hc : ContinuousOn I.smoothDensity (Icc I.t₀ I.t₂)) :
    StagePrimitive I I.k L := by
  apply stage_primitive_of_bound I (g := fun t => I.smoothDensity t / I.Λ ^ 2)
    I.ht₁.1 (hc.div_const _)
  · intro t
    exact div_nonneg (I.smoothDensity_nonneg t) (sq_nonneg _)
  · intro t ht
    exact (I.g_L2_and_mass hC hn ht).2
  · rw [intervalIntegral.integral_div]
    apply le_trans _ hL
    rw [div_le_iff₀ (pow_pos I.Λ_pos 2), I.Λ_sq]
    exact hs.2.1

structure StageMajor (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ y, ContinuousOn (fun t => f t y) K
  major : ∃ A : ℝ → ℝ, Integrable A volume ∧
    ∀ t ∈ K, ∀ y, |f t y| ≤ A y

structure StageEnvelope (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ y, ContinuousOn (fun t => f t y) K
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ K, ∀ y, |f t y| ≤ M
  major : ∃ A : ℝ → ℝ, Integrable A volume ∧
    ∀ t ∈ K, ∀ y, f t y ^ 2 ≤ A y

namespace StageMajor

variable {K : Set ℝ} {f g : ℝ → ℝ → ℝ}

lemma zero (K : Set ℝ) : StageMajor K (fun _ _ => 0) := by
  refine ⟨fun _ => continuousOn_const, fun _ => 0, integrable_zero _ _ _, ?_⟩
  intro t _ y
  simp

lemma add (hf : StageMajor K f) (hg : StageMajor K g) :
    StageMajor K (fun t y => f t y + g t y) := by
  obtain ⟨A, hA, ha⟩ := hf.major
  obtain ⟨B, hB, hb⟩ := hg.major
  refine ⟨fun y => (hf.cont y).add (hg.cont y),
    fun y => A y + B y, hA.add hB, ?_⟩
  intro t ht y
  exact (abs_add_le _ _).trans (add_le_add (ha t ht y) (hb t ht y))

lemma abs (hf : StageMajor K f) :
    StageMajor K (fun t y => |f t y|) := by
  obtain ⟨A, hA, ha⟩ := hf.major
  refine ⟨fun y => (hf.cont y).abs, A, hA, ?_⟩
  intro t ht y
  rw [abs_abs]
  exact ha t ht y

lemma scale (hf : StageMajor K f) (c : ℝ) :
    StageMajor K (fun t y => c * f t y) := by
  obtain ⟨A, hA, ha⟩ := hf.major
  refine ⟨fun y => continuousOn_const.mul (hf.cont y),
    fun y => |c| * A y, hA.const_mul |c|, ?_⟩
  intro t ht y
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha t ht y) (abs_nonneg _)

lemma of_le (hg : StageMajor K g)
    (hc : ∀ y, ContinuousOn (fun t => f t y) K)
    (hle : ∀ t ∈ K, ∀ y, |f t y| ≤ |g t y|) :
    StageMajor K f := by
  obtain ⟨A, hA, ha⟩ := hg.major
  exact ⟨hc, A, hA, fun t ht y => (hle t ht y).trans (ha t ht y)⟩

lemma integral_continuous (hf : StageMajor K f)
    (hi : ∀ t ∈ K, Integrable (f t) volume) :
    ContinuousOn (fun t => ∫ y, f t y) K := by
  intro t ht
  change Tendsto (fun s => ∫ y, f s y) (𝓝[K] t) (𝓝 (∫ y, f t y))
  obtain ⟨A, hA, ha⟩ := hf.major
  refine tendsto_integral_filter_of_dominated_convergence A ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hi s hs).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact ha s hs y
  · exact hA
  · filter_upwards with y
    exact hf.cont y t ht

end StageMajor

namespace StageEnvelope

variable {K : Set ℝ} {f g : ℝ → ℝ → ℝ}

lemma of_le (hg : StageEnvelope K g)
    (hc : ∀ y, ContinuousOn (fun t => f t y) K)
    (hle : ∀ t ∈ K, ∀ y, |f t y| ≤ |g t y|) :
    StageEnvelope K f := by
  obtain ⟨M, hM, hm⟩ := hg.bound
  obtain ⟨A, hA, ha⟩ := hg.major
  refine ⟨hc, ⟨M, hM, fun t ht y => (hle t ht y).trans (hm t ht y)⟩,
    A, hA, ?_⟩
  intro t ht y
  have hp := pow_le_pow_left₀ (abs_nonneg _) (hle t ht y) 2
  rw [sq_abs, sq_abs] at hp
  exact hp.trans (ha t ht y)

lemma abs (hf : StageEnvelope K f) :
    StageEnvelope K (fun t y => |f t y|) := by
  apply hf.of_le (fun y => (hf.cont y).abs)
  intro t _ y
  rw [abs_abs]

lemma add (hf : StageEnvelope K f) (hg : StageEnvelope K g) :
    StageEnvelope K (fun t y => f t y + g t y) := by
  obtain ⟨M, hM, hm⟩ := hf.bound
  obtain ⟨N, hN, hn⟩ := hg.bound
  obtain ⟨A, hA, ha⟩ := hf.major
  obtain ⟨B, hB, hb⟩ := hg.major
  refine ⟨fun y => (hf.cont y).add (hg.cont y),
    ⟨M + N, add_nonneg hM hN, ?_⟩,
    fun y => 2 * (A y + B y), (hA.add hB).const_mul 2, ?_⟩
  · intro t ht y
    exact (abs_add_le _ _).trans (add_le_add (hm t ht y) (hn t ht y))
  · intro t ht y
    nlinarith only [ha t ht y, hb t ht y, sq_nonneg (f t y - g t y)]

lemma scale (hf : StageEnvelope K f) (c : ℝ) :
    StageEnvelope K (fun t y => c * f t y) := by
  obtain ⟨M, hM, hm⟩ := hf.bound
  obtain ⟨A, hA, ha⟩ := hf.major
  refine ⟨fun y => continuousOn_const.mul (hf.cont y),
    ⟨|c| * M, by positivity, ?_⟩,
    fun y => c ^ 2 * A y, hA.const_mul (c ^ 2), ?_⟩
  · intro t ht y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hm t ht y) (abs_nonneg _)
  · intro t ht y
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (ha t ht y) (sq_nonneg _)

lemma right (hf : StageEnvelope K f) (c : ℝ) :
    StageEnvelope K (fun t y => f t y * c) := by
  simpa only [mul_comm] using hf.scale c

lemma bounded_mul (hg : StageEnvelope K g)
    (hc : ∀ y, ContinuousOn (fun t => f t y) K)
    {M : ℝ} (hm : ∀ t ∈ K, ∀ y, |f t y| ≤ M) :
    StageEnvelope K (fun t y => f t y * g t y) := by
  apply (hg.scale M).of_le (fun y => (hc y).mul (hg.cont y))
  intro t ht y
  show |f t y * g t y| ≤ |M * g t y|
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((hm t ht y).trans (le_abs_self _)) (abs_nonneg _)

lemma mul (hf : StageEnvelope K f) (hg : StageEnvelope K g) :
    StageEnvelope K (fun t y => f t y * g t y) := by
  obtain ⟨M, _, hm⟩ := hf.bound
  exact hg.bounded_mul hf.cont hm

lemma pow (hf : StageEnvelope K f) (j : ℕ) :
    StageEnvelope K (fun t y => f t y ^ (j + 1)) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have he : (fun t y => f t y ^ (j.succ + 1)) =
        (fun t y => f t y ^ (j + 1) * f t y) := by
      funext t y
      exact pow_succ _ _
    rw [he]
    exact ih.mul hf

lemma square (hf : StageEnvelope K f) :
    StageMajor K (fun t y => f t y ^ 2) := by
  obtain ⟨A, hA, ha⟩ := hf.major
  refine ⟨fun y => (hf.cont y).pow 2, A, hA, ?_⟩
  intro t ht y
  rw [abs_of_nonneg (sq_nonneg _)]
  exact ha t ht y

lemma product (hf : StageEnvelope K f) (hg : StageEnvelope K g) :
    StageMajor K (fun t y => f t y * g t y) := by
  obtain ⟨A, hA, ha⟩ := hf.major
  obtain ⟨B, hB, hb⟩ := hg.major
  refine ⟨fun y => (hf.cont y).mul (hg.cont y),
    fun y => A y + B y, hA.add hB, ?_⟩
  intro t ht y
  rw [abs_mul]
  have h := sq_nonneg (|f t y| - |g t y|)
  have h' := sq_nonneg (|f t y| + |g t y|)
  nlinarith only [h, h', sq_abs (f t y), sq_abs (g t y),
    ha t ht y, hb t ht y]

lemma sqrt_sum (hf : StageEnvelope K f) (hg : StageEnvelope K g) :
    StageEnvelope K (fun t y => Real.sqrt (f t y ^ 2 + g t y ^ 2)) := by
  apply (hf.abs.add hg.abs).of_le
  · intro y
    exact Real.continuous_sqrt.comp_continuousOn
      (((hf.cont y).pow 2).add ((hg.cont y).pow 2))
  · intro t _ y
    rw [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_abs (f t y), sq_abs (g t y),
      mul_nonneg (abs_nonneg (f t y)) (abs_nonneg (g t y))]

lemma sqrt_three {h : ℝ → ℝ → ℝ}
    (hf : StageEnvelope K f) (hg : StageEnvelope K g)
    (hh : StageEnvelope K h) :
    StageEnvelope K (fun t y =>
      Real.sqrt (f t y ^ 2 + g t y ^ 2 + h t y ^ 2)) := by
  have he : (fun t y =>
      Real.sqrt (Real.sqrt (f t y ^ 2 + g t y ^ 2) ^ 2 + h t y ^ 2)) =
      (fun t y => Real.sqrt (f t y ^ 2 + g t y ^ 2 + h t y ^ 2)) := by
    funext t y
    rw [Real.sq_sqrt (by positivity)]
  rw [← he]
  exact (hf.sqrt_sum hg).sqrt_sum hh

end StageEnvelope

lemma stage_tame_envelope {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J) (hf : Tame J f) {a b : ℝ} (hab : a ≤ b)
    (hK : Icc a b ⊆ J) (j : ℕ) :
    StageEnvelope (Icc a b) (dy^[j] f) := by
  have hv : MeetWork.MeetSmooth J (dy^[j] f) := (hf.meet_smooth hJ).iter_space hJ j
  have hvt : MeetWork.MeetSmooth J (dt (dy^[j] f)) := hv.time hJ
  obtain ⟨C₀, h₀⟩ := hf.2 0 j (Icc a b) hK isCompact_Icc
  obtain ⟨C₁, h₁⟩ := hf.2 0 (j + 1) (Icc a b) hK isCompact_Icc
  obtain ⟨C₂, h₂⟩ := hf.2 1 j (Icc a b) hK isCompact_Icc
  simp only [Function.iterate_zero, id_eq] at h₀ h₁
  simp only [Function.iterate_succ_apply'] at h₁
  simp only [Function.iterate_one] at h₂
  set v := dy^[j] f with hvd
  have hc : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) := fun q hq =>
    (hv q.1 (hK hq.1) q.2).continuousAt.continuousWithinAt
  have hct : ContinuousOn (Function.uncurry (dt v)) (Icc a b ×ˢ univ) := fun q hq =>
    (hvt q.1 (hK hq.1) q.2).continuousAt.continuousWithinAt
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  refine ⟨fun y => MeetWork.time_cont hc y, ⟨Real.sqrt (2 * C₀ + C₁), Real.sqrt_nonneg _, fun t ht y => ?_⟩, ?_⟩
  · refine Real.abs_le_sqrt ?_
    have hsm := stage_tame_smooth hJ hf (hK ht) j 1
    have h := MeetWork.meet_sobolev (hsm.differentiable one_ne_zero) (hsm.continuous_deriv le_rfl) (h₀ t ht).1 (h₁ t ht).1 y
    have h3 := (h₀ t ht).2
    have h4 := (h₁ t ht).2
    unfold sq at h3 h4
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4)
  · let w : MeetWork.MeetField := fun s y => v s y ^ 2 + dt v s y ^ 2
    have hw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ) := (hc.pow 2).add (hct.pow 2)
    have hw0 : ∀ s y, 0 ≤ w s y := fun s y => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hwb : MeetWork.MeetBudget a b (fun s y => |w s y|) ((b - a) * (C₀ + C₂)) := by
      refine ⟨fun _ => C₀ + C₂, intervalIntegrable_const, by rw [intervalIntegral.integral_const, smul_eq_mul], fun s hs => ?_⟩
      simp only [abs_of_nonneg (hw0 _ _)]
      refine ⟨(h₀ s hs).1.add (h₂ s hs).1, ?_⟩
      rw [integral_add (h₀ s hs).1 (h₂ s hs).1]
      exact add_le_add (h₀ s hs).2 (h₂ s hs).2
    have hwi := MeetWork.field_prod_int hw hab hwb
    refine ⟨fun y => v a y ^ 2 + ∫ s in Ioc a b, w s y, (h₀ a ha).1.add hwi.integral_prod_right, fun t ht y => ?_⟩
    have hd : ∀ s ∈ uIcc a t, HasDerivAt (fun s => v s y ^ 2) (2 * v s y * dt v s y) s := fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      have h := (hv.diff_t (hK ⟨hs.1, hs.2.trans ht.2⟩) y).hasDerivAt
      have h' := h.pow 2
      simpa [dt] using! h'
    have hcy := MeetWork.time_cont hc y
    have hcty := MeetWork.time_cont hct y
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hi1 : IntervalIntegrable (fun s => 2 * v s y * dt v s y) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact ((hcy.mono hsub).const_mul 2).mul (hcty.mono hsub)
    have hwy : ContinuousOn (fun s => w s y) (Icc a b) := MeetWork.time_cont hw y
    have hi2 : IntervalIntegrable (fun s => w s y) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact hwy.mono hsub
    have hi3 : IntervalIntegrable (fun s => w s y) volume t b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.2]
      exact hwy.mono (Icc_subset_Icc ht.1 le_rfl)
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1
    have h4 : (∫ s in a..t, 2 * v s y * dt v s y) ≤ ∫ s in a..t, w s y :=
      intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun s _ => by
        simp only [w]; nlinarith [sq_nonneg (v s y - dt v s y)]
    have h5 := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
    have h6 : 0 ≤ ∫ s in t..b, w s y := intervalIntegral.integral_nonneg ht.2 fun s _ => hw0 s y
    show v t y ^ 2 ≤ v a y ^ 2 + ∫ s in Ioc a b, w s y
    rw [← intervalIntegral.integral_of_le hab]
    linarith

namespace StageSlab

lemma tame_envelope (I : StageSlab P C₀) {f : ℝ → ℝ → ℝ}
    (hf : Tame (Ioo (I.t₀ - 1) I.b) f) (j : ℕ) :
    StageEnvelope I.times (dy^[j] f) := by
  exact stage_tame_envelope I.h.solves.isOpen hf I.ht₂.1
    (fun _ ht => I.mem_open ht) j

lemma U_envelope (I : StageSlab P C₀) (j : ℕ) :
    StageEnvelope I.times (I.F.absDU j) := by
  have hs := I.h.solves
  have hp := (I.tame_envelope hs.tame_p j).abs
  have hu := (I.tame_envelope hs.tame_u j).abs
  have hw₁ := (I.tame_envelope hs.tame_w₁ j).abs
  have hw₂ := (I.tame_envelope hs.tame_w₂ j).abs
  have hS := (I.tame_envelope hs.tame_S j).abs
  exact (((hp.add hu).add hw₁).add hw₂).add hS

lemma R_envelope (I : StageSlab P C₀) (j : ℕ) :
    StageEnvelope I.times (I.F.absDR j) := by
  have hs := I.h.solves
  have hu := (I.tame_envelope hs.tame_Ru j).abs
  have hw₁ := (I.tame_envelope hs.tame_R₁ j).abs
  have hw₂ := (I.tame_envelope hs.tame_R₂ j).abs
  have hS := (I.tame_envelope hs.tame_RS j).abs
  exact ((hu.add hw₁).add hw₂).add hS

lemma J_envelope (I : StageSlab P C₀) :
    StageEnvelope I.times I.F.J := by
  exact (I.U_envelope 1).add (I.R_envelope 0)

lemma src_major (I : StageSlab P C₀) :
    StageMajor I.times (fun t y => |I.F.src t y|) := by
  have hs : StageEnvelope I.times I.F.src :=
    I.tame_envelope I.h.solves.tame_src 0
  apply (((I.U_envelope 1).product I.J_envelope).scale C₀).of_le
  · exact fun y => (hs.cont y).abs
  · intro t ht y
    rw [abs_abs]
    exact (I.h.src_le t (I.mem_near ht) y).trans (le_abs_self _)

lemma st_second_eq (I : StageSlab P C₀)
    {t : ℝ} (ht : t ∈ I.times) (y : ℝ) :
    (dy^[2] (I.F.St P)) t y =
      (dy^[2] I.F.S) t y + P.α * (dy^[3] I.F.u) t y := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have he : dy (I.F.St P) t = fun y =>
      dy I.F.S t y + P.α * (dy^[2] I.F.u) t y :=
    funext (I.st_deriv ht)
  change deriv (dy (I.F.St P) t) y = _
  rw [he]
  exact ((stage_tame_hasDeriv hs.isOpen hs.tame_S h 1 y).add
    ((stage_tame_hasDeriv hs.isOpen hs.tame_u h 2 y).const_mul P.α)).deriv

lemma st_second_envelope (I : StageSlab P C₀) :
    StageEnvelope I.times (dy^[2] (I.F.St P)) := by
  have hs := I.h.solves
  have h := (I.tame_envelope hs.tame_S 2).add
    ((I.tame_envelope hs.tame_u 3).scale P.α)
  apply h.of_le
  · intro y
    exact (h.cont y).congr (fun t ht => I.st_second_eq ht y)
  · intro t ht y
    rw [I.st_second_eq ht y]

lemma z_envelope (I : StageSlab P C₀) :
    StageEnvelope I.times I.z := by
  have hs := I.h.solves
  have h := ((I.tame_envelope hs.tame_S 1).add
    ((I.tame_envelope hs.tame_u 2).scale P.α)).abs.right I.Λ⁻¹
  have he : ∀ t ∈ I.times, ∀ y,
      I.z t y = |(dy^[1] I.F.S) t y + P.α * (dy^[2] I.F.u) t y| * I.Λ⁻¹ := by
    intro t ht y
    unfold z
    rw [I.st_deriv ht y, div_eq_mul_inv]
    rfl
  apply h.of_le
  · intro y
    exact (h.cont y).congr (fun t ht => he t ht y)
  · intro t ht y
    rw [he t ht y]

lemma ft_deriv_eq (I : StageSlab P C₀) {t : ℝ} (ht : t ∈ I.times) (y : ℝ) :
    dy (I.F.Ft P) t y =
      (P.α * (-1 / I.F.p t y ^ 2 * (dy^[1] I.F.p') t y)) * (dy^[1] I.F.p') t y + (P.α * (1 / I.F.p t y - 1)) * (dy^[2] I.F.p') t y +
        (dy^[1] I.F.RS) t y + P.α * (P.μ₁ - P.α) * (dy^[3] I.F.u) t y + P.α * (dy^[2] I.F.Ru) t y := by
  have hs := I.h.solves
  have h := I.mem_open ht
  have hp : ∀ y, HasDerivAt (I.F.p t) ((dy^[1] I.F.p') t y) y := by
    intro y
    have he : I.F.p t = fun x => I.F.p' t x + 1 := by
      funext x
      simp [Flow.p']
    rw [he]
    exact (stage_tame_hasDeriv hs.isOpen hs.tame_p h 0 y).add_const 1
  have hp' : dy I.F.p t = (dy^[1] I.F.p') t := funext (fun y => (hp y).deriv)
  have hp₀ : ∀ y, 0 < I.F.p t y := hs.p_pos t h
  have hq : HasDerivAt (fun y => 1 / I.F.p t y - 1) (-1 / I.F.p t y ^ 2 * (dy^[1] I.F.p') t y) y := by
    have hd := ((hasDerivAt_const y (1 : ℝ)).div (hp y) (hp₀ y).ne').sub_const 1
    have he : -1 / I.F.p t y ^ 2 * (dy^[1] I.F.p') t y = (0 * I.F.p t y - 1 * (dy^[1] I.F.p') t y) / I.F.p t y ^ 2 := by ring
    rw [he]
    exact hd
  have he : I.F.Ft P t = fun y => P.α * (1 / I.F.p t y - 1) * (dy^[1] I.F.p') t y + I.F.RS t y +
      P.α * (P.μ₁ - P.α) * (dy^[2] I.F.u) t y + P.α * dy I.F.Ru t y := by
    funext y
    unfold Flow.Ft
    rw [hp', one_div]
  change deriv (I.F.Ft P t) y = _
  rw [he]
  have h₁ := (hq.const_mul P.α).mul (stage_tame_hasDeriv hs.isOpen hs.tame_p h 1 y)
  have h₂ := h₁.add (stage_tame_hasDeriv hs.isOpen hs.tame_RS h 0 y)
  have h₃ := h₂.add ((stage_tame_hasDeriv hs.isOpen hs.tame_u h 2 y).const_mul (P.α * (P.μ₁ - P.α)))
  exact (h₃.add ((stage_tame_hasDeriv hs.isOpen hs.tame_Ru h 1 y).const_mul P.α)).deriv

lemma p_time_cont (I : StageSlab P C₀) (y : ℝ) : ContinuousOn (fun t => I.F.p t y) I.times := by
  have h := ((I.tame_envelope I.h.solves.tame_p 0).cont y).add (continuousOn_const (c := (1 : ℝ)))
  refine h.congr fun t _ => ?_
  simp [Flow.p']

lemma ft_envelope (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) :
    StageEnvelope I.times (dy (I.F.Ft P)) := by
  have hs := I.h.solves
  have e1 := I.tame_envelope hs.tame_p 1
  have e2 := I.tame_envelope hs.tame_p 2
  obtain ⟨M, hM, hM1⟩ := e1.bound
  have hα := P.α_pos
  have hpc := I.p_time_cont
  have hp0 : ∀ t ∈ I.times, ∀ y, I.F.p t y ≠ 0 := fun t ht y => (hs.p_pos t (I.mem_open ht) y).ne'
  have c1 : ∀ y, ContinuousOn (fun t => P.α * (-1 / I.F.p t y ^ 2 * (dy^[1] I.F.p') t y)) I.times := fun y =>
    continuousOn_const.mul ((continuousOn_const.div ((hpc y).pow 2) fun t ht => pow_ne_zero 2 (hp0 t ht y)).mul (e1.cont y))
  have c2 : ∀ y, ContinuousOn (fun t => P.α * (1 / I.F.p t y - 1)) I.times := fun y =>
    continuousOn_const.mul ((continuousOn_const.div (hpc y) fun t ht => hp0 t ht y).sub continuousOn_const)
  have b1 : ∀ t ∈ I.times, ∀ y, |P.α * (-1 / I.F.p t y ^ 2 * (dy^[1] I.F.p') t y)| ≤ P.α * (4 * M) := fun t ht y => by
    have hl := I.pressure_lower hC hn ht y
    have h1 : |-1 / I.F.p t y ^ 2| ≤ 4 := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < I.F.p t y ^ 2), div_le_iff₀ (by positivity)]
      nlinarith only [hl]
    rw [abs_mul, abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (hM1 t ht y) (abs_nonneg _) (by norm_num)) hα.le
  have b2 : ∀ t ∈ I.times, ∀ y, |P.α * (1 / I.F.p t y - 1)| ≤ P.α * 1 := fun t ht y => by
    have hl := I.pressure_lower hC hn ht y
    have hp : 0 < I.F.p t y := by linarith
    have hu : 1 / I.F.p t y ≤ 2 := by rw [div_le_iff₀ hp]; linarith only [hl]
    have hz : 0 < 1 / I.F.p t y := by positivity
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hα.le
  have h := ((((e1.bounded_mul c1 b1).add (e2.bounded_mul c2 b2)).add (I.tame_envelope hs.tame_RS 1)).add
    ((I.tame_envelope hs.tame_u 3).scale (P.α * (P.μ₁ - P.α)))).add ((I.tame_envelope hs.tame_Ru 2).scale P.α)
  refine h.of_le (fun y => (h.cont y).congr fun t ht => I.ft_deriv_eq ht y) fun t ht y => ?_
  rw [I.ft_deriv_eq ht y]

lemma g_envelope (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) :
    StageEnvelope I.times I.g := by
  have hs : StageEnvelope I.times I.F.src :=
    I.tame_envelope I.h.solves.tame_src 0
  have h := (I.st_second_envelope.sqrt_three
    (I.ft_envelope hC hn) hs).right I.Λ⁻¹
  have he : I.g = fun t y => Real.sqrt ((dy^[2] (I.F.St P)) t y ^ 2 + dy (I.F.Ft P) t y ^ 2 + I.F.src t y ^ 2) * I.Λ⁻¹ := by
    funext t y
    exact div_eq_mul_inv _ _
  rw [he]
  exact h

lemma smoothDensity_continuous (I : StageSlab P C₀)
    (hC : 0 ≤ C₀) (hn : C₀ * I.n ≤ 1 / 2) :
    ContinuousOn I.smoothDensity I.times := by
  have hs : StageEnvelope I.times I.F.src :=
    I.tame_envelope I.h.solves.tame_src 0
  have hc₁ := I.st_second_envelope.square.integral_continuous
    (fun _ ht => (I.st_second_L2 ht).2)
  have hc₂ := (I.ft_envelope hC hn).square.integral_continuous
    (fun _ ht => (I.ft_deriv_L2 hC hn ht).2)
  have hc₃ := hs.square.integral_continuous
    (fun _ ht => (stage_tame_L2 I.h.solves.isOpen
      I.h.solves.tame_src (I.mem_open ht) 0).2)
  exact (hc₁.add hc₂).add hc₃

lemma smoothDensity_continuous_from_start (I : StageSlab P C₀)
    (hC : 0 ≤ C₀) (hn : C₀ * I.n ≤ 1 / 2) :
    ContinuousOn I.smoothDensity (Icc I.t₀ I.t₂) := by
  let J : StageSlab P C₀ := {
    I with
    t₁ := I.t₀
    ht₁ := ⟨le_rfl, I.h.lt⟩
    ht₂ := I.ht₂'
  }
  exact J.smoothDensity_continuous hC hn

lemma wave_time_continuous (I : StageSlab P C₀)
    (w : Bool) (y : ℝ) :
    ContinuousOn (fun t => I.wave w t y) I.times ∧
    ContinuousOn (fun t => dy (I.wave w) t y) I.times := by
  have hs := I.h.solves
  have hpc := I.p_time_cont y
  have hp0 : ∀ t ∈ I.times, ∀ y, 0 < I.F.p t y := fun t ht y => hs.p_pos t (I.mem_open ht) y
  have hu0 := (I.tame_envelope hs.tame_u 0).cont y
  have hu1 := (I.tame_envelope hs.tame_u 1).cont y
  have hp1 := (I.tame_envelope hs.tame_p 1).cont y
  have hr : ∀ e : ℝ, ContinuousOn (fun t => I.F.p t y ^ e) I.times := fun e => hpc.rpow_const fun t ht => Or.inl (hp0 t ht y).ne'
  have hd : ∀ t ∈ I.times, dy (I.wave w) t y = (dy^[1] I.F.u) t y + stageSign w * (2 * Real.sqrt P.γ / (P.γ - 1) *
      ((P.γ - 1) / (2 * P.γ) * I.F.p t y ^ ((P.γ - 1) / (2 * P.γ) - 1) * (dy^[1] I.F.p') t y)) := fun t ht => by
    have h := I.mem_open ht
    have hp : HasDerivAt (fun x => I.F.p' t x + 1) ((dy^[1] I.F.p') t y) y := (stage_tame_hasDeriv hs.isOpen hs.tame_p h 0 y).add_const 1
    have he : ∀ x, I.F.p' t x + 1 = I.F.p t x := fun x => by simp [Flow.p']
    have h1 := (((hp.rpow_const (p := (P.γ - 1) / (2 * P.γ)) (Or.inl (by rw [he]; exact (hp0 t ht y).ne'))).sub_const 1).const_mul
      (2 * Real.sqrt P.γ / (P.γ - 1))).const_mul (stageSign w)
    have h2 := (stage_tame_hasDeriv hs.isOpen hs.tame_u h 0 y).add h1
    have h3 : dy (I.wave w) t y = (dy^[1] I.F.u) t y + stageSign w * (2 * Real.sqrt P.γ / (P.γ - 1) *
        ((dy^[1] I.F.p') t y * ((P.γ - 1) / (2 * P.γ)) * (I.F.p' t y + 1) ^ ((P.γ - 1) / (2 * P.γ) - 1))) := by
      change deriv (I.wave w t) y = _
      rw [I.wave_eq w t]
      exact h2.deriv
    rw [h3, he]
    ring
  constructor
  · have h1 := hu0.add ((((hr ((P.γ - 1) / (2 * P.γ))).sub (continuousOn_const (c := (1 : ℝ)))).const_mul
      (2 * Real.sqrt P.γ / (P.γ - 1))).const_mul (stageSign w))
    refine h1.congr fun t _ => ?_
    rw [I.wave_eq w t]
    simp [stageAmp, Flow.p']
  · have h9 : ContinuousOn (fun t => (dy^[1] I.F.u) t y + stageSign w * (2 * Real.sqrt P.γ / (P.γ - 1) *
        ((P.γ - 1) / (2 * P.γ) * I.F.p t y ^ ((P.γ - 1) / (2 * P.γ) - 1) * (dy^[1] I.F.p') t y))) I.times :=
      hu1.add ((((hr _).const_mul _).mul hp1).const_mul _ |>.const_mul _)
    exact h9.congr hd

lemma wave_envelope (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) (w : Bool) :
    StageEnvelope I.times (I.wave w) := by
  apply ((I.U_envelope 0).scale D).of_le
  · exact fun y => (I.wave_time_continuous w y).1
  · intro t ht y
    exact (((hw t ht w).2 y).1).trans (le_abs_self _)

lemma wave_deriv_envelope (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) (w : Bool) :
    StageEnvelope I.times (dy (I.wave w)) := by
  apply ((I.U_envelope 1).scale D).of_le
  · exact fun y => (I.wave_time_continuous w y).2
  · intro t ht y
    exact (((hw t ht w).2 y).2.2).trans (le_abs_self _)

lemma r_envelope (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageEnvelope I.times (fun t y => (I.point t y).r) := by
  exact (I.wave_envelope hw true).abs.add (I.wave_envelope hw false).abs

lemma major_a (I : StageSlab P C₀) :
    StageMajor I.times (fun t y => (I.point t y).termA.rem) := by
  have hu := I.U_envelope 1
  have hu₂ := I.U_envelope 2
  have hr := I.R_envelope 0
  have hj := I.J_envelope
  have h₁ := (hu.scale (I.n ^ 19)).product hj
  have h₂ := (hu.scale (I.n ^ 18)).product hr
  have h₃ := (hu₂.scale (I.n ^ 18)).product hj
  have h₄ := I.src_major.scale (I.n ^ 19)
  exact (((h₁.add h₂).add h₃).add h₄).abs

lemma major_b (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termB.rem) := by
  have hS : StageEnvelope I.times I.F.S :=
    I.tame_envelope I.h.solves.tame_S 0
  have h := (((I.r_envelope hw).pow 18).scale I.n).mul hS.abs
  exact (h.product (I.U_envelope 1)).abs

lemma major_c (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termC.rem) := by
  have hu := (I.tame_envelope I.h.solves.tame_u 2).scale P.α
  have hc : ∀ w : Bool, StageMajor I.times (fun t y =>
      ((I.point t y).termC' (I.wave w t y) (dy (I.wave w) t y)).rem) := by
    intro w
    have ha := I.wave_envelope hw w
    have hd := I.wave_deriv_envelope hw w
    have h₁ := (((ha.pow 8).mul I.z_envelope).right I.Λ).square
    have h₂ := (((ha.pow 17).mul hd).product hu).abs
    exact h₁.add h₂
  exact (hc true).add (hc false)

lemma major_d (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termD.rem) := by
  have hd : ∀ w : Bool, StageMajor I.times (fun t y =>
      ((I.point t y).termD' (I.wave w t y) (dy (I.wave w) t y)).rem) := by
    intro w
    have ha := I.wave_envelope hw w
    exact (((ha.pow 7).mul (I.U_envelope 1)).mul I.J_envelope).square
  exact (hd true).add (hd false)

lemma major_e (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termE.rem) := by
  have hr := I.r_envelope hw
  have hz := I.z_envelope
  have h₁ := ((hz.mul (hr.pow 8)).mul I.J_envelope).square
  have h₂ := ((((hz.pow 1).mul (hr.pow 17)).mul
    (I.U_envelope 1)).product I.J_envelope).abs
  exact (h₁.add h₂).add (StageMajor.zero I.times)

lemma major_f (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termF.rem) := by
  have hf : ∀ w v : Bool, StageMajor I.times (fun t y =>
      ((I.point t y).termF' (I.wave w t y) (I.wave v t y)).rem) := by
    intro w v
    exact ((((I.wave_envelope hw w).pow 8).scale I.Λ).mul
      (I.wave_envelope hw v)).square
  exact (hf true false).add (hf false true)

lemma major_g (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {D : ℝ} (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termG.rem) := by
  have hr := I.r_envelope hw
  exact (((I.g_envelope hC hn).mul (hr.pow 8)).mul
    (hr.add I.J_envelope)).square

lemma major_h (I : StageSlab P C₀) {D : ℝ}
    (hw : I.Waves D) :
    StageMajor I.times (fun t y => (I.point t y).termH.rem) := by
  have hr := I.r_envelope hw
  exact (((I.z_envelope.pow 2).mul (hr.pow 8)).mul I.J_envelope).square

lemma m_continuous (I : StageSlab P C₀) (hC : 0 ≤ C₀)
    (hn : C₀ * I.n ≤ 1 / 2) {D : ℝ} (hD : 0 < D) (hw : I.Waves D) :
    ContinuousOn I.m I.times := by
  have hi := I.space_integrable hC hn hD hw
  have hm : StageMajor I.times (fun t y => (I.point t y).total.rem) :=
    ((((((I.major_a.add (I.major_b hw)).add (I.major_c hw)).add
      (I.major_d hw)).add (I.major_e hw)).add (I.major_f hw)).add
      (I.major_g hC hn hw)).add (I.major_h hw)
  exact hm.integral_continuous (fun t ht => (hi t ht).2.2)

end StageSlab

lemma stage_budget_continuity (B : StageSetup P C₀) :
    B.Uniform (fun _ I =>
      ContinuousOn I.smoothDensity (Icc I.t₀ I.t₂) ∧
      ContinuousOn I.m I.times) := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  have hC : 0 ≤ C₀ := by linarith [B.one]
  unfold StageSetup.Uniform
  filter_upwards [hw, eventually_ge_atTop C₀,
    eventually_gt_atTop (0 : ℝ)] with L hW hLC hL
  intro I hn hs
  have hsmall : C₀ * I.n ≤ 1 / 2 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
    have h₂ := mul_le_mul_of_nonneg_right hLC I.n_pos.le
    have h₃ := mul_nonneg hL.le I.n_pos.le
    nlinarith only [h₁, h₂, h₃]
  exact ⟨I.smoothDensity_continuous_from_start hC hsmall,
    I.m_continuous hC hsmall hD (hW I hn hs)⟩

end StageWork

end

end DiffusionWaves
