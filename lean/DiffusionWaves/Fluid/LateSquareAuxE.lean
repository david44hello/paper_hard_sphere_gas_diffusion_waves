-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateSquareAuxD

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

lemma lsq_alg_has {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) (s : ℝ) (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => f r y) (dt f s y) s ∧ HasDerivAt (f s) (dy f s y) y := by
  obtain ⟨g, h, _, _, hd⟩ := lsq_alg_deriv hF hf
  exact ⟨(hd s hs y).1.differentiableAt.hasDerivAt, (hd s hs y).2.differentiableAt.hasDerivAt⟩

lemma lsq_alg_slice {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f) (s : ℝ) (hs : s ∈ Ioi (T - 1)) :
    Continuous (f s) :=
  continuous_iff_continuousAt.mpr fun y => (lsq_alg_has hF hf s hs y).2.continuousAt

/-- The flux of the velocity. -/
noncomputable def lsqX (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ := P.μ₁ * dy F.u s y + F.Ru s y

/-- The flux of the entropy. -/
noncomputable def lsqY (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y

/-- The part of the test function without the primitive. -/
noncomputable def lsqLow (P : FluidPar) (F : Flow) (n m : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  lsqA P * F.u s y + lsqB P * F.S s y - n s y - lsqRatio P * m s y

/-- All coefficients are in the algebra of bounded functions. -/
structure LsqAlgs (P : FluidPar) (T : ℝ) (F : Flow) (n n' m m' : ℝ → ℝ → ℝ) : Prop where
  u : lsqAlg P T F F.u
  S : lsqAlg P T F F.S
  p' : lsqAlg P T F F.p'
  τ : lsqAlg P T F (F.τ P)
  src : lsqAlg P T F F.src
  z : lsqAlg P T F (F.z P 0)
  X : lsqAlg P T F (lsqX P F)
  Y : lsqAlg P T F (lsqY P F)
  gn : lsqAlg P T F n
  gn' : lsqAlg P T F n'
  gm : lsqAlg P T F m
  gm' : lsqAlg P T F m'
  flux : lsqAlg P T F (lsqFlux P F)
  low : lsqAlg P T F (lsqLow P F n m)
  test : lsqAlg P T F (lsqTestFlux P F n n' m m')

lemma lsq_algs {P : FluidPar} {T : ℝ} {F : Flow} {n n' m m' : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1)))
    (hn : Tame (Ioi (T - 1)) n) (hn' : Tame (Ioi (T - 1)) n')
    (hm : Tame (Ioi (T - 1)) m) (hm' : Tame (Ioi (T - 1)) m') : LsqAlgs P T F n n' m m' := by
  have hp : lsqAlg P T F F.p' := .jet _ hF.tame_p 0 0
  have hv : lsqAlg P T F F.u := .jet _ hF.tame_u 0 0
  have hS : lsqAlg P T F F.S := .jet _ hF.tame_S 0 0
  have hdu : lsqAlg P T F (dy F.u) := .jet _ hF.tame_u 0 1
  have hdS : lsqAlg P T F (dy F.S) := .jet _ hF.tame_S 0 1
  have hdp : lsqAlg P T F (dy F.p) := by
    refine .congr (.jet F.p' hF.tame_p 0 1) ?_
    intro s hs y
    exact (lsq_z_deriv hF s hs y).1.symm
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
  have hrat : lsqAlg P T F (fun s y => dy F.p s y / F.p s y) := by
    refine .congr (.mul hdp (.power (-1))) ?_
    intro s hs y
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  have hX : lsqAlg P T F (lsqX P F) := .add (.mul (.const _) hdu) (.jet _ hF.tame_Ru 0 0)
  have hY : lsqAlg P T F (lsqY P F) :=
    .add (.mul (.const _) (.add hdS hrat)) (.jet _ hF.tame_RS 0 0)
  have gn : lsqAlg P T F n := .jet _ hn 0 0
  have gn' : lsqAlg P T F n' := .jet _ hn' 0 0
  have gm : lsqAlg P T F m := .jet _ hm 0 0
  have gm' : lsqAlg P T F m' := .jet _ hm' 0 0
  have gdn : lsqAlg P T F (dy n) := .jet _ hn 0 1
  have gdm : lsqAlg P T F (dy m) := .jet _ hm 0 1
  exact {
    u := hv
    S := hS
    p' := hp
    τ := hτ
    src := .jet _ hF.tame_src 0 0
    z := hz
    X := hX
    Y := hY
    gn := gn
    gn' := gn'
    gm := gm
    gm' := gm'
    flux := lsq_alg_sub (.add (lsq_alg_sub hX hp) (.mul (.const _) hY)) (.mul (.const _) hv)
    low := lsq_alg_sub (lsq_alg_sub (.add (.mul (.const _) hv) (.mul (.const _) hS)) gn)
      (.mul (.const _) gm)
    test := lsq_alg_sub (lsq_alg_sub (.add (.add (.add (.mul (.const _) hX) (.mul (.const _) hY)) gn')
        (.mul (.const _) gm')) (.mul (.const _) (.add gn (.mul (.const _) gm))))
      (.mul (.const _) (lsq_alg_sub (lsq_alg_sub (.add (.mul (.const _) hdu) (.mul (.const _) hdS)) gdn)
        (.mul (.const _) gdm))) }

/-- The derivatives of the test function and of its flux, from the equations of the fluid. -/
lemma lsq_test_derivs {P : FluidPar} {T : ℝ} {F : Flow} {n n' m m' : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (H : LsqAlgs P T F n n' m m') (s : ℝ) (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    dt F.u s y + dy F.p s y = dy (lsqX P F) s y ∧
    dt F.S s y = dy (lsqY P F) s y + F.src s y ∧
    dt (F.z P 0) s y = dy (lsqFlux P F) s y + lsqRatio P * F.src s y ∧
    dt (lsqLow P F n m) s y =
      lsqA P * dt F.u s y + lsqB P * dt F.S s y - dt n s y - lsqRatio P * dt m s y ∧
    dy (lsqLow P F n m) s y =
      lsqA P * dy F.u s y + lsqB P * dy F.S s y - dy n s y - lsqRatio P * dy m s y ∧
    dy (lsqTestFlux P F n n' m m') s y =
      lsqA P * dy (lsqX P F) s y + lsqB P * dy (lsqY P F) s y + dy n' s y + lsqRatio P * dy m' s y -
        Real.sqrt P.γ * (dy n s y + lsqRatio P * dy m s y) - P.D * dy (dy (lsqLow P F n m)) s y := by
  have e₁ : dt F.u s y + dy F.p s y = dy (lsqX P F) s y := hF.eq_u s hs y
  have e₂ : dt F.S s y = dy (lsqY P F) s y + F.src s y := hF.eq_S s hs y
  have e₃ : dt (F.τ P) s y = dy F.u s y := hF.eq_τ s hs y
  have ep := (lsq_z_deriv hF s hs y).1
  have low (x : ℝ) : dy (lsqLow P F n m) s x =
      lsqA P * dy F.u s x + lsqB P * dy F.S s x - dy n s x - lsqRatio P * dy m s x :=
    (((((lsq_alg_has hF H.u s hs x).2.const_mul (lsqA P)).add
      ((lsq_alg_has hF H.S s hs x).2.const_mul (lsqB P))).sub (lsq_alg_has hF H.gn s hs x).2).sub
      ((lsq_alg_has hF H.gm s hs x).2.const_mul (lsqRatio P))).deriv
  refine ⟨e₁, e₂, ?_, ?_, low y, ?_⟩
  · have hz : dt (F.z P 0) s y = dt F.u s y + Real.sqrt P.γ * (dt F.S s y / P.cp - dt (F.τ P) s y) :=
      ((lsq_alg_has hF H.u s hs y).1.add ((((lsq_alg_has hF H.S s hs y).1.div_const P.cp).sub
        ((lsq_alg_has hF H.τ s hs y).1.sub_const 1)).const_mul (Real.sqrt P.γ))).deriv
    have hf : dy (lsqFlux P F) s y = dy (lsqX P F) s y - dy F.p' s y +
        Real.sqrt P.γ / P.cp * dy (lsqY P F) s y - Real.sqrt P.γ * dy F.u s y :=
      ((((lsq_alg_has hF H.X s hs y).2.sub (lsq_alg_has hF H.p' s hs y).2).add
        ((lsq_alg_has hF H.Y s hs y).2.const_mul (Real.sqrt P.γ / P.cp))).sub
        ((lsq_alg_has hF H.u s hs y).2.const_mul (Real.sqrt P.γ))).deriv
    rw [hz, hf, e₂, e₃, ep, ← e₁]
    unfold lsqRatio
    ring
  · exact (((((lsq_alg_has hF H.u s hs y).1.const_mul (lsqA P)).add
      ((lsq_alg_has hF H.S s hs y).1.const_mul (lsqB P))).sub (lsq_alg_has hF H.gn s hs y).1).sub
      ((lsq_alg_has hF H.gm s hs y).1.const_mul (lsqRatio P))).deriv
  · have hyy : HasDerivAt (fun x => lsqA P * dy F.u s x + lsqB P * dy F.S s x - dy n s x -
        lsqRatio P * dy m s x) (dy (dy (lsqLow P F n m)) s y) y := by
      have h := (lsq_alg_has hF (lsq_alg_closed hF H.low).2 s hs y).2
      have he : dy (lsqLow P F n m) s = fun x => lsqA P * dy F.u s x + lsqB P * dy F.S s x - dy n s x -
        lsqRatio P * dy m s x := funext low
      rw [he] at h
      exact h
    exact (((((((lsq_alg_has hF H.X s hs y).2.const_mul (lsqA P)).add
      ((lsq_alg_has hF H.Y s hs y).2.const_mul (lsqB P))).add (lsq_alg_has hF H.gn' s hs y).2).add
      ((lsq_alg_has hF H.gm' s hs y).2.const_mul (lsqRatio P))).sub
      (((lsq_alg_has hF H.gn s hs y).2.add
        ((lsq_alg_has hF H.gm s hs y).2.const_mul (lsqRatio P))).const_mul (Real.sqrt P.γ))).sub
      (hyy.const_mul P.D)).deriv

/-- The primitive of the time derivative of `z₁`. -/
lemma lsq_prim_flux {P : FluidPar} {T : ℝ} {F : Flow} {n n' m m' : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (H : LsqAlgs P T F n n' m m') (s : ℝ) (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    lsqPrim (dt (F.z P 0)) s y =
      lsqFlux P F s y - lsqFlux P F s 0 + lsqRatio P * lsqSrcPrim F s y := by
  have hc := lsq_alg_slice hF (lsq_alg_closed hF H.flux).2 s hs
  have hsrc := lsq_alg_slice hF H.src s hs
  have he : dt (F.z P 0) s = fun x => dy (lsqFlux P F) s x + lsqRatio P * F.src s x :=
    funext fun x => (lsq_test_derivs hF H s hs x).2.2.1
  unfold lsqPrim lsqSrcPrim
  rw [he]
  have h₁ : (∫ x in (0 : ℝ)..y, (dy (lsqFlux P F) s x + lsqRatio P * F.src s x)) =
      (∫ x in (0 : ℝ)..y, dy (lsqFlux P F) s x) + ∫ x in (0 : ℝ)..y, lsqRatio P * F.src s x :=
    intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((continuous_const.mul hsrc).intervalIntegrable _ _)
  have h₂ : (∫ x in (0 : ℝ)..y, dy (lsqFlux P F) s x) = lsqFlux P F s y - lsqFlux P F s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (lsq_alg_has hF H.flux s hs x).2) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h₁
  rw [h₂] at h₁
  exact h₁

/-- The integrand of the duality is the local part plus the errors. -/
lemma lsq_dual_point {P : FluidPar} {T : ℝ} {F : Flow} {n n' m m' β ψ : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (H : LsqAlgs P T F n n' m m') (s : ℝ) (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    lsqDual P.D (Real.sqrt P.γ) β ψ
        (fun s y => lsqPrim (dt (F.z P 0)) s y + dt (lsqLow P F n m) s y)
        (fun s y => F.z P 0 s y + dy (lsqLow P F n m) s y)
        (fun s y => dy (F.z P 0) s y + dy (dy (lsqLow P F n m)) s y)
        (lsqTestFlux P F n n' m m') (dy (lsqTestFlux P F n n' m m')) s y =
      ψ s y * lsqCore P F β s y + lsqErr F.Ru n n' ψ s y + lsqRatio P * lsqErr F.RS m m' ψ s y +
        lsqB P * (ψ s y * F.src s y) + lsqRatio P * (ψ s y * lsqSrcPrim F s y) -
        lsqBetaErr P n m β ψ s y - dy ψ s y * lsqTestFlux P F n n' m m' s y -
        ψ s y * lsqFlux P F s 0 := by
  obtain ⟨e₁, e₂, _, e₄, e₅, e₆⟩ := lsq_test_derivs hF H s hs y
  have e₃ := lsq_prim_flux hF H s hs y
  have hfl : lsqFlux P F s y = P.μ₁ * dy F.u s y + F.Ru s y - F.p' s y +
    Real.sqrt P.γ / P.cp *
      (P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y) -
    Real.sqrt P.γ * F.u s y := rfl
  rw [hfl] at e₃
  unfold lsqDual lsqErr lsqBetaErr lsqCore
  unfold lsqRatio at e₃ e₄ e₅ e₆ ⊢
  linear_combination ψ s y * (e₃ + e₄ + lsqA P * e₁ + lsqB P * e₂ +
    (Real.sqrt P.γ + β s y) * e₅ - e₆)

/-- The mean of the flux at zero is the drift. -/
lemma lsq_drift_int {P : FluidPar} {T t y₀ : ℝ} {F : Flow} {β ψ : ℝ → ℝ → ℝ} (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2) (hF : F.Solves P (Ioi (T - 1)))
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ) (hfl : lsqAlg P T F (lsqFlux P F)) :
    lsqInt T t (fun s y => ψ s y * lsqFlux P F s 0) ∧
      lsqVal T t (fun s y => ψ s y * lsqFlux P F s 0) = lsqDrift P F T t := by
  obtain ⟨B, hB⟩ := lsq_alg_bound hu hfl
  constructor
  · refine lsq_weighted_int (f := fun s _ => lsqFlux P F s 0) (M := B) htt hψ ?_ fun s hs _ => hB s hs 0
    exact ((lsq_alg_cont hF hfl).mono lsq_slab).comp (f := fun x : ℝ × ℝ => (x.1, (0 : ℝ)))
      (by fun_prop) (fun x hx => ⟨hx.1, mem_univ _⟩)
  · unfold lsqVal lsqDrift
    rw [intervalIntegral.integral_of_le htt.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    change (∫ y, ψ s y * lsqFlux P F s 0) = lsqFlux P F s 0
    rw [integral_mul_const, (hψ.mass s hs).2, one_mul]

/-- The divergence identity integrated over the time slab. -/
lemma lsq_test_ibp {P : FluidPar} {C T t y₀ N : ℝ} {F : Flow}
    {Jst n n' m m' β ψ : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (htt : T < t)
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2)
    (hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ))
    (hb : ∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1)
    (hby : ∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |dy β s y| ≤ B)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hn : Tame (Ioi (T - 1)) n) (hn' : Tame (Ioi (T - 1)) n')
    (hm : Tame (Ioi (T - 1)) m) (hm' : Tame (Ioi (T - 1)) m')
    (hN : ∀ s ∈ Icc T t, ∀ y, |lsqTest P F n m s y| ≤ N) :
    |lsqDrift P F T t -
      lsqVal T t (fun s y => ψ s y * lsqCore P F β s y) -
      lsqVal T t (lsqErr F.Ru n n' ψ) -
      lsqRatio P * lsqVal T t (lsqErr F.RS m m' ψ) -
      lsqB P * lsqVal T t (fun s y => ψ s y * F.src s y) -
      lsqRatio P * lsqVal T t (fun s y => ψ s y * lsqSrcPrim F s y) +
      lsqVal T t (lsqBetaErr P n m β ψ) +
      lsqVal T t (fun s y => dy ψ s y * lsqTestFlux P F n n' m m' s y)| ≤ 2 * N := by
  have hS := hF.solves
  have H := lsq_algs hS hn hn' hm hm'
  have hsub : ∀ s ∈ Icc T t, s ∈ Ioi (T - 1) := fun s hs => show T - 1 < s by linarith [hs.1]
  have hsubo : ∀ s ∈ Ioo T t, s ∈ Ioi (T - 1) := fun s hs => hsub s (Ioo_subset_Icc_self hs)
  have slab {f : ℝ → ℝ → ℝ} (hf : lsqAlg P T F f) :
      ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ) := (lsq_alg_cont hS hf).mono lsq_slab
  let z := F.z P 0
  let q := lsqLow P F n m
  let L := lsqTestFlux P F n n' m m'
  have hzt := (lsq_alg_closed hS H.z).1
  have hzy := (lsq_alg_closed hS H.z).2
  have hqt := (lsq_alg_closed hS H.low).1
  have hqy := (lsq_alg_closed hS H.low).2
  have hQe : lsqTest P F n m = fun s y => lsqPrim z s y + q s y := by
    funext s y
    unfold lsqTest lsqPrim q lsqLow z
    ring
  obtain ⟨B₁, hB₁⟩ := lsq_alg_bound hu hzt
  obtain ⟨B₂, hB₂⟩ := lsq_alg_bound hu hqt
  obtain ⟨B₃, hB₃⟩ := lsq_alg_bound hu (.add H.z hqy)
  obtain ⟨B₄, hB₄⟩ := lsq_alg_bound hu H.test
  obtain ⟨B₅, hB₅⟩ := lsq_alg_bound hu H.src
  obtain ⟨B, hB⟩ := hψ.decay
  let M := |B₁| + |B₂| + |B₃| + |B₄|
  have m₁ := abs_nonneg B₁
  have m₂ := abs_nonneg B₂
  have m₃ := abs_nonneg B₃
  have m₄ := abs_nonneg B₄
  have hdec (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      0 ≤ B * Real.exp (-|y|) ∧ ψ s y ≤ B * Real.exp (-|y|) ∧ |dy ψ s y| ≤ B * Real.exp (-|y|) := by
    have h := hB s hs y
    have h₀ := (hψ.pos s hs y).le
    have h₁ := abs_nonneg (dy ψ s y)
    have h₂ := abs_nonneg ((dy^[2] ψ) s y)
    exact ⟨by linarith, by linarith, by linarith⟩
  -- the parts are integrable
  have i₁ := lsq_core_int hF htt hu hβ hb hψ
  have i₂ : lsqInt T t (lsqErr F.Ru n n' ψ) := lsq_alg_weighted hF htt hu hψ
    (lsq_alg_sub (lsq_alg_sub (.jet _ hS.tame_Ru 0 0) (.jet _ hn 1 0)) (.jet _ hn' 0 1))
  have i₃ : lsqInt T t (lsqErr F.RS m m' ψ) := lsq_alg_weighted hF htt hu hψ
    (lsq_alg_sub (lsq_alg_sub (.jet _ hS.tame_RS 0 0) (.jet _ hm 1 0)) (.jet _ hm' 0 1))
  have i₄ : lsqInt T t (fun s y => ψ s y * F.src s y) := lsq_alg_weighted hF htt hu hψ H.src
  have i₅ : lsqInt T t (fun s y => ψ s y * lsqSrcPrim F s y) := by
    refine lsq_tail_lsqInt (M := B * |B₅|) htt
      (hψ.smooth.continuousOn.mul (lsq_prim_cont htt (slab H.src))) fun s hs y => ?_
    obtain ⟨d, d₀, _⟩ := hdec s hs y
    have h := lsq_prim_bound (f := F.src) (hB₅ s hs) y
    have h' : |lsqSrcPrim F s y| ≤ |B₅| * (1 + |y|) := by
      refine le_trans h ?_
      nlinarith [abs_nonneg y, le_abs_self B₅, abs_nonneg B₅,
        mul_le_mul_of_nonneg_right (le_abs_self B₅) (abs_nonneg y)]
    rw [abs_mul, abs_of_pos (hψ.pos s hs y)]
    calc _ ≤ B * Real.exp (-|y|) * (|B₅| * (1 + |y|)) := mul_le_mul d₀ h' (abs_nonneg _) d
      _ = _ := by unfold lsqTail; ring
  have i₆ : lsqInt T t (lsqBetaErr P n m β ψ) := by
    have ha : lsqAlg P T F (fun s y => dy n s y + lsqRatio P * dy m s y) :=
      .add (.jet _ hn 0 1) (.mul (.const _) (.jet _ hm 0 1))
    obtain ⟨A, hA⟩ := lsq_alg_bound hu ha
    refine lsq_weighted_int (f := fun s y => β s y * (dy n s y + lsqRatio P * dy m s y))
      (M := 1 * A) htt hψ (hβ.continuousOn.mul (slab ha)) fun s hs y => ?_
    rw [abs_mul]
    exact mul_le_mul (hb s hs y) (hA s hs y) (abs_nonneg _) zero_le_one
  have i₇ : lsqInt T t (fun s y => dy ψ s y * lsqTestFlux P F n n' m m' s y) := by
    refine lsq_tail_lsqInt (M := B * |B₄|) htt
      ((lsq_dy_slab htt hψ.smooth).mul (slab H.test)) fun s hs y => ?_
    obtain ⟨d, _, d₁⟩ := hdec s hs y
    rw [abs_mul]
    calc _ ≤ B * Real.exp (-|y|) * |B₄| :=
          mul_le_mul d₁ ((hB₄ s hs y).trans (le_abs_self _)) (abs_nonneg _) d
      _ ≤ B * Real.exp (-|y|) * |B₄| * (1 + |y|) :=
          le_mul_of_one_le_right (mul_nonneg d m₄) (by linarith [abs_nonneg y])
      _ = B * |B₄| * lsqTail y := by unfold lsqTail; ring
  obtain ⟨i₈, v₈⟩ := lsq_drift_int htt hu hS hψ H.flux
  obtain ⟨j₂, w₂⟩ := lsq_int_pair i₁ i₂ 1 1
  obtain ⟨j₃, w₃⟩ := lsq_int_pair j₂ i₃ 1 (lsqRatio P)
  obtain ⟨j₄, w₄⟩ := lsq_int_pair j₃ i₄ 1 (lsqB P)
  obtain ⟨j₅, w₅⟩ := lsq_int_pair j₄ i₅ 1 (lsqRatio P)
  obtain ⟨j₆, w₆⟩ := lsq_int_pair j₅ i₆ 1 (-1)
  obtain ⟨j₇, w₇⟩ := lsq_int_pair j₆ i₇ 1 (-1)
  obtain ⟨j₈, w₈⟩ := lsq_int_pair j₇ i₈ 1 (-1)
  let Qt : ℝ → ℝ → ℝ := fun s y => lsqPrim (dt z) s y + dt q s y
  let Qy : ℝ → ℝ → ℝ := fun s y => z s y + dy q s y
  let Qyy : ℝ → ℝ → ℝ := fun s y => dy z s y + dy (dy q) s y
  obtain ⟨hR, hv⟩ := lsq_int_congr (g := lsqDual P.D (Real.sqrt P.γ) β ψ Qt Qy Qyy L (dy L)) j₈
    (fun s hs y => by
      rw [show lsqDual P.D (Real.sqrt P.γ) β ψ Qt Qy Qyy L (dy L) s y = _ from
        lsq_dual_point hS H s (hsub s hs) y]
      ring)
  have hmain : |lsqVal T t (lsqDual P.D (Real.sqrt P.γ) β ψ Qt Qy Qyy L (dy L))| ≤ 2 * N := by
    refine lsq_duality (Q := fun s y => lsqPrim z s y + q s y) (M := M) htt hψ hβ hb hby
      ((lsq_prim_cont htt (slab H.z)).add (slab H.low)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hR
    · intro s hs y
      have h := hN s hs y
      rw [hQe] at h
      exact h
    · intro s hs y
      exact (lsq_prim_time (fun s hs => lsq_alg_slice hS H.z s (hsub s hs))
        (fun s hs => lsq_alg_slice hS hzt s (hsub s hs))
        (fun s hs y => (lsq_alg_has hS H.z s (hsub s hs) y).1) hB₁ hs y).add
        (lsq_alg_has hS H.low s (hsubo s hs) y).1
    · intro s hs y
      have hc := lsq_alg_slice hS H.z s (hsubo s hs)
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add
        (lsq_alg_has hS H.low s (hsubo s hs) y).2
    · intro s hs y
      exact (lsq_alg_has hS H.z s (hsubo s hs) y).2.add (lsq_alg_has hS hqy s (hsubo s hs) y).2
    · intro s hs y
      exact (lsq_alg_has hS H.test s (hsubo s hs) y).2
    · intro s hs
      have hc : Continuous (lsqPrim (dt z) s) :=
        (lsq_prim_cont htt (slab hzt)).comp_continuous (f := fun y : ℝ => (s, y)) (by fun_prop)
          (fun _ => ⟨Ioo_subset_Icc_self hs, mem_univ _⟩)
      exact hc.add (lsq_alg_slice hS hqt s (hsubo s hs))
    · intro s hs y
      have hs' := Ioo_subset_Icc_self hs
      have h₁ := lsq_prim_bound (f := dt z) (hB₁ s hs') y
      have h₂ := hB₂ s hs' y
      have h₃ := mul_le_mul_of_nonneg_right (le_abs_self B₁) (abs_nonneg y)
      have h₄ : 0 ≤ (|B₂| + |B₃| + |B₄|) * |y| := by positivity
      refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      unfold M
      linarith [le_abs_self B₂]
    · intro s hs y
      have h : B₃ ≤ M := by
        unfold M
        linarith [le_abs_self B₃]
      exact (hB₃ s (Ioo_subset_Icc_self hs) y).trans h
    · intro s hs y
      have h : B₄ ≤ M := by
        unfold M
        linarith [le_abs_self B₄]
      exact (hB₄ s (Ioo_subset_Icc_self hs) y).trans h
  rw [hv, w₈, w₇, w₆, w₅, w₄, w₃, w₂, v₈, ← abs_neg] at hmain
  refine le_of_eq_of_le (congrArg abs ?_) hmain
  ring

end DiffusionWaves
