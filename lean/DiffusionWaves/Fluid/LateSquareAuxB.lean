-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateSquareAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

def lsqLinear (C T t H : ℝ) (Jst ψ : ℝ → ℝ → ℝ) : Prop :=
  lsqMass T t (fun s y => |dy ψ s y| * Jst s y) ≤ ENNReal.ofReal H ∧
  lsqMass T t (fun s y => ψ s y * Jst s y ^ 2) ≤ ENNReal.ofReal H ∧
  ∀ ζ₁ ζ₂ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ζ₁) →
    Measurable (Function.uncurry ζ₂) →
    (∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y) →
    (∫⁻ s in Ici T, ∫⁻ y, ENNReal.ofReal (ζ₁ s y)) ≤ ENNReal.ofReal C →
    (∫⁻ s in Ici T, (∫⁻ y, ENNReal.ofReal (ζ₂ s y ^ 2)) ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal C →
    lsqMass T t (fun s y => ψ s y * (ζ₁ s y + ζ₂ s y)) ≤ ENNReal.ofReal H

noncomputable def lsqSigned (P : FluidPar) (F : Flow)
    (Jst β ψ : ℝ → ℝ → ℝ) (A d M : ℝ) (s y : ℝ) : ℝ :=
  ψ s y * (A * d * lsqCore P F β s y +
    M * ((F.absU s y + |β s y|) * Jst s y))

lemma lsq_int_pair {T t : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : lsqInt T t f) (hg : lsqInt T t g) (a b : ℝ) :
    lsqInt T t (fun s y => a * f s y + b * g s y) ∧
    lsqVal T t (fun s y => a * f s y + b * g s y) =
      a * lsqVal T t f + b * lsqVal T t g := by
  have he : (fun s => ∫ y, a * f s y + b * g s y) =ᵐ[volume.restrict (Icc T t)]
      (fun s => a * (∫ y, f s y) + b * (∫ y, g s y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [integral_add ((hf.1 s hs).const_mul a) ((hg.1 s hs).const_mul b),
      integral_const_mul, integral_const_mul]
  refine ⟨⟨fun s hs => ((hf.1 s hs).const_mul a).add
    ((hg.1 s hs).const_mul b), ?_⟩, ?_⟩
  · exact ((hf.2.const_mul a).add (hg.2.const_mul b)).congr he.symm
  · unfold lsqVal
    rw [integral_congr_ae he, integral_add (hf.2.const_mul a) (hg.2.const_mul b),
      integral_const_mul, integral_const_mul]

lemma lsq_val_abs_bound {T t a H : ℝ} {f g : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hH : 0 ≤ H)
    (hp : ∀ s ∈ Icc T t, ∀ y, |f s y| ≤ a * g s y)
    (hg : lsqMass T t g ≤ ENNReal.ofReal H) :
    |lsqVal T t f| ≤ a * H := by
  have hor (d : ℝ) (hd : |d| ≤ 1) : d * lsqVal T t f ≤ a * H := by
    have hh : lsqVal T t (fun s y => (a⁻¹ * d) * f s y) ≤ H := by
      refine lsq_val_le hH ?_ hg
      intro s hs y
      rw [mul_assoc, inv_mul_le_iff₀ ha]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (hp s hs y)
    unfold lsqVal at hh ⊢
    simp only [integral_const_mul] at hh
    rw [mul_assoc, inv_mul_le_iff₀ ha] at hh
    exact hh
  exact abs_le.mpr ⟨by linarith [hor (-1) (by norm_num)],
    by linarith [hor 1 (by norm_num)]⟩

lemma lsq_alg_cont {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) :
    ContinuousOn (Function.uncurry f) (Ioi (T - 1) ×ˢ univ) := by
  induction hf with
  | const a => exact continuousOn_const
  | jet k hk m j => exact (lsq_jet_smooth isOpen_Ioi hk m j).continuousOn
  | power a =>
    have hp : ContinuousOn (Function.uncurry F.p) (Ioi (T - 1) ×ˢ univ) := by
      have he : Function.uncurry F.p =
          fun x : ℝ × ℝ => Function.uncurry F.p' x + 1 := by
        funext x
        simp [Function.uncurry, Flow.p']
      rw [he]
      exact hF.tame_p.1.continuousOn.add continuousOn_const
    exact hp.rpow continuousOn_const (fun x hx => Or.inl (hF.p_pos x.1 hx.1 x.2).ne')
  | expo a =>
    exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hF.tame_S.1.continuousOn)
  | add hf hg ih ig => exact ih.add ig
  | mul hf hg ih ig => exact ih.mul ig
  | congr hf he ih =>
    exact ih.congr fun x hx => he x.1 hx.1 x.2

lemma lsq_alg_sub {P : FluidPar} {T : ℝ} {F : Flow} {f g : ℝ → ℝ → ℝ}
    (hf : lsqAlg P T F f) (hg : lsqAlg P T F g) :
    lsqAlg P T F (fun s y => f s y - g s y) := by
  refine .congr (.add hf (.mul (.const (-1)) hg)) ?_
  intro s hs y
  ring

lemma lsq_alg_weighted {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ f : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hf : lsqAlg P T F f) :
    lsqInt T t (fun s y => ψ s y * f s y) := by
  obtain ⟨B, hb⟩ := lsq_alg_bound hu hf
  exact lsq_weighted_int htt hψ ((lsq_alg_cont hF.solves hf).mono lsq_slab) hb

lemma lsq_core_int {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    lsqInt T t (fun s y => ψ s y * lsqCore P F β s y) := by
  have hp : lsqAlg P T F F.p' := .jet _ hF.solves.tame_p 0 0
  have hv : lsqAlg P T F F.u := .jet _ hF.solves.tame_u 0 0
  have hS : lsqAlg P T F F.S := .jet _ hF.solves.tame_S 0 0
  have hdu : lsqAlg P T F (dy F.u) := .jet _ hF.solves.tame_u 0 1
  have hdS : lsqAlg P T F (dy F.S) := .jet _ hF.solves.tame_S 0 1
  have hdp : lsqAlg P T F (dy F.p) := by
    refine .congr (.jet F.p' hF.solves.tame_p 0 1) ?_
    intro s hs y
    exact (lsq_z_deriv hF.solves s hs y).1.symm
  have hτ : lsqAlg P T F (F.τ P) := by
    refine .congr (.mul (.power (-(1 / P.γ))) (.expo P.cp⁻¹)) ?_
    intro s hs y
    unfold Flow.τ
    rw [show F.S s y / P.cp = P.cp⁻¹ * F.S s y by rw [div_eq_mul_inv, mul_comm]]
  have hsc : lsqAlg P T F (fun s y => F.S s y / P.cp) := by
    refine .congr (.mul hS (.const P.cp⁻¹)) ?_
    intro s hs y
    exact div_eq_mul_inv _ _
  have hz : lsqAlg P T F (F.z P 0) :=
    .add hv (.mul (.const (Real.sqrt P.γ)) (lsq_alg_sub hsc
      (lsq_alg_sub hτ (.const 1))))
  have hdz := (lsq_alg_closed hF.solves hz).2
  have hrat : lsqAlg P T F (fun s y => dy F.p s y / F.p s y) := by
    refine .congr (.mul hdp (.power (-1))) ?_
    intro s hs y
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  let f : ℝ → ℝ → ℝ := fun s y =>
    P.μ₁ * dy F.u s y - F.p' s y +
    Real.sqrt P.γ / P.cp * (P.α * (dy F.S s y + dy F.p s y / F.p s y)) -
    Real.sqrt P.γ * F.u s y - P.D * dy (F.z P 0) s y - lsqA P * dy F.p s y
  let g : ℝ → ℝ → ℝ := fun s y =>
    F.z P 0 s y + (lsqA P * dy F.u s y + lsqB P * dy F.S s y)
  have hf : lsqAlg P T F f :=
    lsq_alg_sub (lsq_alg_sub (lsq_alg_sub
      (.add (lsq_alg_sub (.mul (.const P.μ₁) hdu) hp)
        (.mul (.const _) (.mul (.const P.α) (.add hdS hrat))))
      (.mul (.const _) hv)) (.mul (.const P.D) hdz)) (.mul (.const _) hdp)
  have hg : lsqAlg P T F g :=
    .add hz (.add (.mul (.const _) hdu) (.mul (.const _) hdS))
  obtain ⟨B, hB⟩ := lsq_alg_bound hu hf
  obtain ⟨D, hD⟩ := lsq_alg_bound hu hg
  let k : ℝ → ℝ → ℝ := fun s y =>
    f s y + (Real.sqrt P.γ + β s y) * g s y
  have he : lsqCore P F β = k := by
    funext s y
    unfold lsqCore k f g
    ring
  rw [he]
  have hc : ContinuousOn (Function.uncurry k) (Icc T t ×ˢ univ) :=
    ((lsq_alg_cont hF.solves hf).mono lsq_slab).add
      ((continuousOn_const.add hβ.continuousOn).mul
        ((lsq_alg_cont hF.solves hg).mono lsq_slab))
  refine lsq_weighted_int (M := B + (|Real.sqrt P.γ| + 1) * D) htt hψ hc ?_
  intro s hs y
  unfold k
  refine (abs_add_le _ _).trans (add_le_add (hB s hs y) ?_)
  rw [abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl (hb s hs y)))
    (hD s hs y) (abs_nonneg _) (by positivity)

lemma lsq_size_uniform {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F Jst)
    (s : ℝ) (hs : T ≤ s) (y : ℝ) :
    F.absU s y + Jst s y ≤ C := by
  have h₁ := hF.one_le.trans hs
  have hc : 0 ≤ C := by linarith
  have hpow : s ^ (-(1 / 4) : ℝ) ≤ 1 := by
    rw [Real.rpow_neg (by linarith : 0 ≤ s)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h₁ (by norm_num))
  exact (hF.size s hs y).trans (mul_le_of_le_one_right hc hpow)

noncomputable def lsqWork (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  ψ s y * ((F.absU s y + |β s y|) * Jst s y)

lemma lsq_work_nonneg {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    ∀ s ∈ Icc T t, ∀ y, 0 ≤ lsqWork F Jst β ψ s y := by
  intro s hs y
  unfold lsqWork
  exact mul_nonneg (hψ.pos s hs y).le
    (mul_nonneg (add_nonneg (lsq_U_nonneg _ _ _) (abs_nonneg _))
      (lsq_J_nonneg hF hs.1 y))

lemma lsq_work_int {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hC : 1 ≤ C)
    (hF : LateFlow P C T F Jst) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    lsqInt T t (lsqWork F Jst β ψ) := by
  have hp := (hF.solves.tame_p.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hv := (hF.solves.tame_u.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hw₁ := (hF.solves.tame_w₁.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hw₂ := (hF.solves.tame_w₂.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have hS := (hF.solves.tame_S.1.mono (lsq_slab (T := T) (t := t))).continuousOn
  have ha : ContinuousOn (Function.uncurry F.absU) (Icc T t ×ˢ univ) :=
    (((hp.abs.add hv.abs).add hw₁.abs).add hw₂.abs).add hS.abs
  let r : ℝ → ℝ := fun s => max T (min t s)
  have hr : Continuous r := by unfold r; fun_prop
  have hrmem (s : ℝ) : r s ∈ Icc T t :=
    ⟨le_max_left _ _, max_le htt.le (min_le_left _ _)⟩
  have hre (s : ℝ) (hs : s ∈ Icc T t) : r s = s := by
    simp [r, min_eq_right hs.2, max_eq_right hs.1]
  have hrc : Continuous (fun x : ℝ × ℝ => (r x.1, x.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  let k : ℝ × ℝ → ℝ := fun x =>
    ψ (r x.1) x.2 * (F.absU (r x.1) x.2 + |β (r x.1) x.2|)
  have hk : Continuous k :=
    (hψ.smooth.continuousOn.mul (ha.add hβ.continuousOn.abs)).comp_continuous
      hrc (fun x => ⟨hrmem x.1, mem_univ _⟩)
  let w : ℝ × ℝ → ℝ := fun x => k x * Jst x.1 x.2
  have hm : Measurable w := hk.measurable.mul hF.meas_J
  have he (s : ℝ) (hs : s ∈ Icc T t) :
      (fun y => w (s, y)) = lsqWork F Jst β ψ s := by
    funext y
    simp only [w, k, hre s hs, lsqWork, mul_assoc]
  have hbound (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      ‖lsqWork F Jst β ψ s y‖ ≤ ψ s y * (2 * C) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (lsq_work_nonneg hF hψ s hs y)]
    unfold lsqWork
    apply mul_le_mul_of_nonneg_left _ (hψ.pos s hs y).le
    have hj := lsq_J_nonneg hF hs.1 y
    have hj' : Jst s y ≤ C := by
      linarith [lsq_size_uniform hC hF s hs.1 y, lsq_U_nonneg F s y]
    exact mul_le_mul (by linarith [hu s hs y, hb s hs y]) hj' hj (by norm_num)
  have hi (s : ℝ) (hs : s ∈ Icc T t) :
      Integrable (lsqWork F Jst β ψ s) volume := by
    have hm' : Measurable (fun y : ℝ => w (s, y)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [he s hs] at hm'
    exact ((hψ.mass s hs).1.mul_const (2 * C)).mono' hm'.aestronglyMeasurable
      (ae_of_all _ (hbound s hs))
  refine ⟨hi, ?_⟩
  have hmi : StronglyMeasurable (fun s => ∫ y, w (s, y)) := by
    first
    | exact hm.stronglyMeasurable.integral_prod_right
    | exact hm.stronglyMeasurable.integral_prod_right'
  have hmeas : AEStronglyMeasurable
      (fun s => ∫ y, lsqWork F Jst β ψ s y) (volume.restrict (Icc T t)) := by
    refine hmi.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact congrArg (fun f : ℝ → ℝ => ∫ y, f y) (he s hs)
  have hconst : Integrable (fun _ : ℝ => 2 * C) (volume.restrict (Icc T t)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc
    ‖∫ y, lsqWork F Jst β ψ s y‖ ≤ ∫ y, ‖lsqWork F Jst β ψ s y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, ψ s y * (2 * C) :=
      integral_mono (hi s hs).norm ((hψ.mass s hs).1.mul_const _) (hbound s hs)
    _ = 2 * C := by rw [integral_mul_const, (hψ.mass s hs).2, one_mul]

noncomputable def lsqErr (R n n' ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ψ s y * (R s y - dt n s y - dy n' s y)

lemma lsq_err_pick {P : FluidPar} {C T t y₀ H : ℝ} {F : Flow}
    {Jst β ψ R : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hF : LateFlow P C T F Jst) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hlin : lsqLinear C T t H Jst ψ)
    (hw : lsqInt T t (lsqWork F Jst β ψ))
    (hR : Tame (Ioi (T - 1)) R) (he : ErrorForm P C T F Jst R) :
    ∃ n n' : ℝ → ℝ → ℝ, Tame (Ioi (T - 1)) n ∧ Tame (Ioi (T - 1)) n' ∧
      (∀ s ≥ T, ∀ y, |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ C * Jst s y) ∧
      |lsqVal T t (lsqErr R n n' ψ)| ≤ C * lsqVal T t (lsqWork F Jst β ψ) + H := by
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', hm₁, hm₂, hp, hz₁, hz₂⟩ := he
  refine ⟨n, n', hn, hn', fun s hs y => (hp s hs y).2.2.1, ?_⟩
  have hz := hlin.2.2 ζ₁ ζ₂ hm₁ hm₂
    (fun s hs y => ⟨(hp s hs y).1, (hp s hs y).2.1⟩) hz₁ hz₂
  have ha : lsqAlg P T F (fun s y => R s y - dt n s y - dy n' s y) :=
    lsq_alg_sub (lsq_alg_sub (.jet _ hR 0 0) (.jet _ hn 1 0)) (.jet _ hn' 0 1)
  have hi : lsqInt T t (lsqErr R n n' ψ) := lsq_alg_weighted hF htt hu hψ ha
  have hor (d : ℝ) (hd : |d| ≤ 1) :
      d * lsqVal T t (lsqErr R n n' ψ) ≤ C * lsqVal T t (lsqWork F Jst β ψ) + H := by
    have hh : lsqVal T t (fun s y => d * lsqErr R n n' ψ s y +
        (-C) * lsqWork F Jst β ψ s y) ≤ H := by
      refine lsq_val_le (by linarith) ?_ hz
      intro s hs y
      have hj := lsq_J_nonneg hF hs.1 y
      have hc : 0 ≤ C := by linarith
      have h₁ := (hp s hs.1 y).2.2.2
      have h₂ := mul_nonneg hc (mul_nonneg (abs_nonneg (β s y)) hj)
      have h₃ : d * (R s y - dt n s y - dy n' s y) ≤
          |R s y - dt n s y - dy n' s y| := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hd
      have h₄ : d * (R s y - dt n s y - dy n' s y) -
          C * ((F.absU s y + |β s y|) * Jst s y) ≤ ζ₁ s y + ζ₂ s y := by
        linarith
      unfold lsqErr lsqWork
      linarith only [mul_le_mul_of_nonneg_left h₄ (hψ.pos s hs y).le]
    rw [(lsq_int_pair hi hw d (-C)).2] at hh
    linarith
  exact abs_le.mpr ⟨by linarith [hor (-1) (by norm_num)],
    by linarith [hor 1 (by norm_num)]⟩

lemma lsq_src_point {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F Jst)
    (s : ℝ) (hs : T ≤ s) (y : ℝ) : |F.src s y| ≤ C * Jst s y ^ 2 := by
  have h₁ : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have hj := hF.J_le s hs y
  refine (hF.src_le s hs y).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [pow_two]
  unfold Flow.J
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def lsqSrcPrim (F : Flow) (s y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, F.src s x

lemma lsq_src_prim_bound {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst β ψ : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F Jst)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) :
    |lsqVal T t (fun s y => ψ s y * lsqSrcPrim F s y)| ≤ C * C := by
  have hc : 0 < C := by linarith
  let j : ℝ → ℝ → ℝ := fun s y => Jst s y ^ 2 + F.absDR 1 s y ^ 2
  have hline (s : ℝ) (hs : T ≤ s) (a b : ℝ) (hab : a ≤ b) :
      ENNReal.ofReal |∫ x in a..b, F.src s x| ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (j s x) := by
    rw [intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    calc
      _ ≤ ENNReal.ofReal (∫ x in Ioc a b, ‖F.src s x‖) :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ ≤ ∫⁻ x in Ioc a b, ENNReal.ofReal ‖F.src s x‖ :=
        lsq_integral_upper _
      _ ≤ ∫⁻ x, ENNReal.ofReal ‖F.src s x‖ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (j s x) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hc.le, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((lsq_src_point hC hF s hs x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hc.le))
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hp (s : ℝ) (hs : T ≤ s) (y : ℝ) :
      ENNReal.ofReal |lsqSrcPrim F s y| ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (j s x) := by
    unfold lsqSrcPrim
    rcases le_total 0 y with h | h
    · exact hline s hs 0 y h
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact hline s hs y 0 h
  have hm : lsqMass T t (fun s y => ψ s y * |lsqSrcPrim F s y|) ≤
      ENNReal.ofReal (C * C) := by
    unfold lsqMass
    rw [ENNReal.ofReal_mul hc.le]
    calc
      _ ≤ ∫⁻ s in Icc T t, ENNReal.ofReal C *
          (∫⁻ x, ENNReal.ofReal (j s x)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hψm : Measurable (ψ s) := by
          have hcs : Continuous (ψ s) :=
            hψ.smooth.continuousOn.comp_continuous
              (show Continuous (fun y : ℝ => (s, y)) by fun_prop)
              (fun _ => ⟨hs, mem_univ _⟩)
          exact hcs.measurable
        have hmass : (∫⁻ y, ENNReal.ofReal (ψ s y)) = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hψ.mass s hs).1
            (ae_of_all _ fun y => (hψ.pos s hs y).le), (hψ.mass s hs).2]
          simp
        calc
          _ ≤ ∫⁻ y, ENNReal.ofReal (ψ s y) *
              (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (j s x)) := by
            refine lintegral_mono fun y => ?_
            rw [ENNReal.ofReal_mul (hψ.pos s hs y).le]
            exact mul_le_mul' le_rfl (hp s hs.1 y)
          _ = _ := by
            rw [lintegral_mul_const _ hψm.ennreal_ofReal, hmass, one_mul]
      _ = ENNReal.ofReal C * ∫⁻ s in Icc T t, ∫⁻ x, ENNReal.ofReal (j s x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        apply mul_le_mul_right
        exact (lintegral_mono'
          (Measure.restrict_mono (Icc_subset_Ici_self) le_rfl) le_rfl).trans hF.J_total
  have hh := lsq_val_abs_bound (f := fun s y => ψ s y * lsqSrcPrim F s y)
    (a := 1) zero_lt_one (mul_nonneg hc.le hc.le)
    (fun s hs y => by rw [abs_mul, abs_of_pos (hψ.pos s hs y), one_mul]) hm
  simpa using hh

noncomputable def lsqRatio (P : FluidPar) : ℝ :=
  Real.sqrt P.γ / P.cp

noncomputable def lsqTest (P : FluidPar) (F : Flow)
    (n m : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..y, F.z P 0 s x) +
    lsqA P * F.u s y + lsqB P * F.S s y - n s y - lsqRatio P * m s y

noncomputable def lsqTestFlux (P : FluidPar) (F : Flow)
    (n n' m m' : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  lsqA P * (P.μ₁ * dy F.u s y + F.Ru s y) +
    lsqB P * (P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y) +
    n' s y + lsqRatio P * m' s y -
    Real.sqrt P.γ * (n s y + lsqRatio P * m s y) -
    P.D * (lsqA P * dy F.u s y + lsqB P * dy F.S s y -
      dy n s y - lsqRatio P * dy m s y)

noncomputable def lsqFluxCost (P : FluidPar) (C : ℝ) : ℝ :=
  |lsqA P| * (|P.μ₁| * 1 + 1) +
    |lsqB P| * (|P.α| * (1 + 2) + 1) +
    C + |lsqRatio P| * C +
    |Real.sqrt P.γ| * (C + |lsqRatio P| * C) +
    |P.D| * (|lsqA P| * 1 + |lsqB P| * 1 + C + |lsqRatio P| * C)

lemma lsq_flux_cost_nonneg (P : FluidPar) {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ lsqFluxCost P C := by
  unfold lsqFluxCost
  positivity

lemma lsq_test_flux_bound {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst n n' m m' : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hn : ∀ s ≥ T, ∀ y, |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ C * Jst s y)
    (hm : ∀ s ≥ T, ∀ y, |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ C * Jst s y)
    (s : ℝ) (hs : T ≤ s) (y : ℝ) (hu : F.absU s y ≤ 1 / 2) :
    |lsqTestFlux P F n n' m m' s y| ≤ lsqFluxCost P C * Jst s y := by
  let j := Jst s y
  have hj : 0 ≤ j := lsq_J_nonneg hF hs y
  have add {x z a b : ℝ} (hx : |x| ≤ a * j) (hz : |z| ≤ b * j) :
      |x + z| ≤ (a + b) * j := by
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add hx hz)
  have sub {x z a b : ℝ} (hx : |x| ≤ a * j) (hz : |z| ≤ b * j) :
      |x - z| ≤ (a + b) * j := by
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add hx hz)
  have mul (c : ℝ) {x a : ℝ} (hx : |x| ≤ a * j) :
      |c * x| ≤ (|c| * a) * j := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hs' : s ∈ Ioi (T - 1) := by exact show T - 1 < s by linarith
  have hdu : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have hh := hF.J_le s hs y
  change (|dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| +
    |dy F.w₂ s y| + |dy F.S s y|) + F.absDU 2 s y +
    (|F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y|) ≤ j at hh
  rw [(lsq_z_deriv hF.solves s hs' y).1] at hh
  have h₁ := abs_nonneg (dy F.p s y)
  have h₂ := abs_nonneg (dy F.u s y)
  have h₃ := abs_nonneg (dy F.w₁ s y)
  have h₄ := abs_nonneg (dy F.w₂ s y)
  have h₅ := abs_nonneg (dy F.S s y)
  have h₆ := abs_nonneg (F.Ru s y)
  have h₇ := abs_nonneg (F.R₁ s y)
  have h₈ := abs_nonneg (F.R₂ s y)
  have h₉ := abs_nonneg (F.RS s y)
  have hv : |dy F.u s y| ≤ 1 * j := by linarith
  have hS : |dy F.S s y| ≤ 1 * j := by linarith
  have hr : |F.Ru s y| ≤ 1 * j := by linarith
  have hr' : |F.RS s y| ≤ 1 * j := by linarith
  have hp : 1 / 2 ≤ F.p s y := by
    unfold Flow.absU Flow.p' at hu
    linarith [neg_le_abs (F.p s y - 1), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hrat : |dy F.p s y / F.p s y| ≤ 2 * j := by
    have hp' := hF.solves.p_pos s hs' y
    rw [abs_div, abs_of_pos hp', div_le_iff₀ hp']
    linarith [mul_le_mul_of_nonneg_left hp hj]
  have hparts (f g : ℝ → ℝ → ℝ)
      (h : |f s y| + |g s y| + |dy f s y| + |dy g s y| ≤ C * j) :
      |f s y| ≤ C * j ∧ |g s y| ≤ C * j ∧ |dy f s y| ≤ C * j := by
    have hf := abs_nonneg (f s y)
    have hg := abs_nonneg (g s y)
    have hf' := abs_nonneg (dy f s y)
    have hg' := abs_nonneg (dy g s y)
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hn₀, hn₁, hn₂⟩ := hparts n n' (hn s hs y)
  obtain ⟨hm₀, hm₁, hm₂⟩ := hparts m m' (hm s hs y)
  exact sub (sub (add (add (add
    (mul (lsqA P) (add (mul P.μ₁ hv) hr))
    (mul (lsqB P) (add (mul P.α (add hS hrat)) hr'))) hn₁)
    (mul (lsqRatio P) hm₁))
    (mul (Real.sqrt P.γ) (add hn₀ (mul (lsqRatio P) hm₀))))
    (mul P.D (sub (sub (add (mul (lsqA P) hv) (mul (lsqB P) hS)) hn₂)
      (mul (lsqRatio P) hm₂)))

noncomputable def lsqEndCost (P : FluidPar) (C : ℝ) : ℝ :=
  |lsqA P| * C + |lsqB P| * C + C * C + |lsqRatio P| * (C * C)

lemma lsq_test_bound {P : FluidPar} {C T t K : ℝ} {F : Flow}
    {Jst n n' m m' : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F Jst)
    (hprim : ∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K)
    (hn : ∀ s ≥ T, ∀ y, |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ C * Jst s y)
    (hm : ∀ s ≥ T, ∀ y, |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ C * Jst s y) :
    ∀ s ∈ Icc T t, ∀ y, |lsqTest P F n m s y| ≤ K + lsqEndCost P C := by
  intro s hs y
  have hc : 0 ≤ C := by linarith
  have hsize := lsq_size_uniform hC hF s hs.1 y
  have hj : Jst s y ≤ C := by linarith [lsq_U_nonneg F s y]
  have hu : F.absU s y ≤ C := by linarith [lsq_J_nonneg hF hs.1 y]
  unfold Flow.absU at hu
  have hv : |F.u s y| ≤ C := by
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hS : |F.S s y| ≤ C := by
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.u s y)]
  have hn' : |n s y| ≤ C * C := by
    linarith [hn s hs.1 y, abs_nonneg (n' s y), abs_nonneg (dy n s y),
      abs_nonneg (dy n' s y), mul_le_mul_of_nonneg_left hj hc]
  have hm' : |m s y| ≤ C * C := by
    linarith [hm s hs.1 y, abs_nonneg (m' s y), abs_nonneg (dy m s y),
      abs_nonneg (dy m' s y), mul_le_mul_of_nonneg_left hj hc]
  unfold lsqTest lsqEndCost
  refine (abs_sub _ _).trans ?_
  refine le_trans (add_le_add (abs_sub _ _) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (add_le_add
    (abs_add_le _ _) le_rfl) le_rfl) le_rfl) ?_
  rw [abs_mul, abs_mul, abs_mul]
  linarith only [hprim s hs 0 0 y, hn',
    mul_le_mul_of_nonneg_left hv (abs_nonneg (lsqA P)),
    mul_le_mul_of_nonneg_left hS (abs_nonneg (lsqB P)),
    mul_le_mul_of_nonneg_left hm' (abs_nonneg (lsqRatio P))]

noncomputable def lsqBetaErr (P : FluidPar) (n m β ψ : ℝ → ℝ → ℝ)
    (s y : ℝ) : ℝ :=
  ψ s y * (β s y * (dy n s y + lsqRatio P * dy m s y))

lemma lsq_beta_err_bound {P : FluidPar} {C T t y₀ : ℝ} {F : Flow}
    {Jst n n' m m' β ψ : ℝ → ℝ → ℝ} (hC : 1 ≤ C)
    (hF : LateFlow P C T F Jst)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hw : lsqInt T t (lsqWork F Jst β ψ))
    (hn : ∀ s ≥ T, ∀ y, |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ C * Jst s y)
    (hm : ∀ s ≥ T, ∀ y, |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ C * Jst s y) :
    |lsqVal T t (lsqBetaErr P n m β ψ)| ≤
      (C + |lsqRatio P| * C) * lsqVal T t (lsqWork F Jst β ψ) := by
  have hc : 0 < C := by linarith
  have hw₀ := lsq_work_nonneg hF hψ
  refine lsq_val_abs_bound (by positivity) (lsq_val_nonneg hw₀) ?_
    (lsq_mass_eq hw hw₀).le
  intro s hs y
  have hj := lsq_J_nonneg hF hs.1 y
  have hn' : |dy n s y| ≤ C * Jst s y := by
    linarith [hn s hs.1 y, abs_nonneg (n s y), abs_nonneg (n' s y),
      abs_nonneg (dy n' s y)]
  have hm' : |dy m s y| ≤ C * Jst s y := by
    linarith [hm s hs.1 y, abs_nonneg (m s y), abs_nonneg (m' s y),
      abs_nonneg (dy m' s y)]
  have he : |dy n s y + lsqRatio P * dy m s y| ≤
      (C + |lsqRatio P| * C) * Jst s y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add hn' (mul_le_mul_of_nonneg_left hm' (abs_nonneg _))
  unfold lsqBetaErr lsqWork
  rw [abs_mul, abs_of_pos (hψ.pos s hs y), abs_mul]
  calc
    _ ≤ ψ s y * ((F.absU s y + |β s y|) *
        ((C + |lsqRatio P| * C) * Jst s y)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (le_add_of_nonneg_left (lsq_U_nonneg _ _ _)) he
          (abs_nonneg _) (add_nonneg (lsq_U_nonneg _ _ _) (abs_nonneg _)))
        (hψ.pos s hs y).le
    _ = _ := by ring

end DiffusionWaves
