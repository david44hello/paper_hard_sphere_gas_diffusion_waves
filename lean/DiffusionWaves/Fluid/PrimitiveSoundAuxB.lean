-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitiveSoundAuxA

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

lemma psd_alg_d {P : FluidPar} {T : ℝ} {F : Flow} {f : ℝ → ℝ → ℝ}
    (hF : F.Solves P (Ioi (T - 1))) (hf : lsqAlg P T F f)
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => f r y) (dt f s y) s ∧ HasDerivAt (f s) (dy f s y) y := by
  obtain ⟨g, h, _, _, hd⟩ := lsq_alg_deriv hF hf
  exact ⟨(hd s hs y).1.differentiableAt.hasDerivAt, (hd s hs y).2.differentiableAt.hasDerivAt⟩

/-- The viscous flux of the velocity. -/
noncomputable def psdJu (P : FluidPar) (F : Flow) (s x : ℝ) : ℝ :=
  P.μ₁ * dy F.u s x + F.Ru s x

/-- The flux of the entropy. -/
noncomputable def psdJS (P : FluidPar) (F : Flow) (s x : ℝ) : ℝ :=
  P.α * (dy F.S s x + dy F.p s x / F.p s x) + F.RS s x

lemma psd_algs {P : FluidPar} {T : ℝ} {F : Flow} (hF : F.Solves P (Ioi (T - 1))) :
    lsqAlg P T F F.u ∧ lsqAlg P T F F.S ∧ lsqAlg P T F F.p' ∧ lsqAlg P T F (F.τ P) ∧
      lsqAlg P T F (F.z P 0) ∧ lsqAlg P T F (psdJu P F) ∧ lsqAlg P T F (psdJS P F) ∧
        lsqAlg P T F (lsqFlux P F) := by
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
    .add hv (.mul (.const (Real.sqrt P.γ)) (lsq_alg_sub hsc (lsq_alg_sub hτ (.const 1))))
  have hrat : lsqAlg P T F (fun s y => dy F.p s y / F.p s y) := by
    refine .congr (.mul hdp (.power (-1))) ?_
    intro s hs y
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  have h₁ : lsqAlg P T F (psdJu P F) :=
    .add (.mul (.const P.μ₁) hdu) (.jet _ hF.tame_Ru 0 0)
  have h₂ : lsqAlg P T F (psdJS P F) :=
    .add (.mul (.const P.α) (.add hdS hrat)) (.jet _ hF.tame_RS 0 0)
  exact ⟨hv, hS, hp, hτ, hz, h₁, h₂,
    lsq_alg_sub (.add (lsq_alg_sub h₁ hp) (.mul (.const (Real.sqrt P.γ / P.cp)) h₂))
      (.mul (.const (Real.sqrt P.γ)) hv)⟩

/-- The conservation law of the wave that moves to the right. -/
lemma psd_z_time {P : FluidPar} {T : ℝ} {F : Flow} (hF : F.Solves P (Ioi (T - 1)))
    {s : ℝ} (hs : s ∈ Ioi (T - 1)) (y : ℝ) :
    HasDerivAt (fun r => F.z P 0 r y)
      (dy (lsqFlux P F) s y + lsqRatio P * F.src s y) s := by
  obtain ⟨hv, hS, hp, hτ, hz, h₁, h₂, h₃⟩ := psd_algs hF
  have hut := psd_alg_d hF hv hs y
  have hSt := psd_alg_d hF hS hs y
  have hτt := (psd_alg_d hF hτ hs y).1
  have hd := hut.1.add (((hSt.1.div_const P.cp).sub (hτt.sub_const 1)).const_mul (Real.sqrt P.γ))
  have hf : dy (lsqFlux P F) s y = dy (psdJu P F) s y - dy F.p' s y +
      Real.sqrt P.γ / P.cp * dy (psdJS P F) s y - Real.sqrt P.γ * dy F.u s y :=
    ((((psd_alg_d hF h₁ hs y).2.sub (psd_alg_d hF hp hs y).2).add
      ((psd_alg_d hF h₂ hs y).2.const_mul (Real.sqrt P.γ / P.cp))).sub
        (hut.2.const_mul (Real.sqrt P.γ))).deriv
  have e₁ : dt F.u s y + dy F.p s y = dy (psdJu P F) s y := hF.eq_u s hs y
  have e₂ : dt F.S s y = dy (psdJS P F) s y + F.src s y := hF.eq_S s hs y
  have e₃ : dt (F.τ P) s y = dy F.u s y := hF.eq_τ s hs y
  have e₄ := (lsq_z_deriv hF s hs y).1
  have he : dy (lsqFlux P F) s y + lsqRatio P * F.src s y =
      dt F.u s y + Real.sqrt P.γ * (dt F.S s y / P.cp - dt (F.τ P) s y) := by
    rw [hf, e₂, e₃, e₄, ← e₁]
    unfold lsqRatio
    ring
  rw [he]
  exact hd

lemma psd_prim_time_z {P : FluidPar} {T t : ℝ} {F : Flow} (hF : F.Solves P (Ioi (T - 1)))
    (hu : ∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2) {s : ℝ} (hs : s ∈ Ioo T t) (y : ℝ) :
    HasDerivAt (fun r => psdPrim (F.z P 0) r y)
      (lsqFlux P F s y - lsqFlux P F s 0 + lsqRatio P * lsqSrcPrim F s y) s := by
  have hI {r : ℝ} (hr : r ∈ Icc T t) : r ∈ Ioi (T - 1) := show T - 1 < r by linarith [hr.1]
  have hsl (r : ℝ) (hr : r ∈ Icc T t) {g : ℝ → ℝ → ℝ} (hg : lsqAlg P T F g) : Continuous (g r) :=
    continuous_iff_continuousAt.mpr fun x => (psd_alg_d hF hg (hI hr) x).2.continuousAt
  obtain ⟨hv, hS, hp, hτ, hz, h₁, h₂, h₃⟩ := psd_algs hF
  have hsrc : lsqAlg P T F F.src := .jet _ hF.tame_src 0 0
  have hdf := (lsq_alg_closed hF h₃).2
  have hg : lsqAlg P T F (fun s y => dy (lsqFlux P F) s y + lsqRatio P * F.src s y) :=
    .add hdf (.mul (.const _) hsrc)
  obtain ⟨B, hB⟩ := lsq_alg_bound hu hg
  have h := psd_prim_time (f := F.z P 0) (fun r hr => hsl r hr hz) (fun r hr => hsl r hr hg)
    (fun r hr x => psd_z_time hF (hI hr) x) hB hs y
  have hs' := Ioo_subset_Icc_self hs
  have he : psdPrim (fun s y => dy (lsqFlux P F) s y + lsqRatio P * F.src s y) s y =
      lsqFlux P F s y - lsqFlux P F s 0 + lsqRatio P * lsqSrcPrim F s y := by
    have i₁ : IntervalIntegrable (dy (lsqFlux P F) s) volume 0 y :=
      (hsl s hs' hdf).intervalIntegrable _ _
    have i₂ : IntervalIntegrable (fun x => lsqRatio P * F.src s x) volume 0 y :=
      (continuous_const.mul (hsl s hs' hsrc)).intervalIntegrable _ _
    change (∫ x in (0 : ℝ)..y, (dy (lsqFlux P F) s x + lsqRatio P * F.src s x)) = _
    rw [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (psd_alg_d hF h₃ (hI hs') x).2) i₁]
    rfl
  rwa [he] at h

/-- The dual equation of the corrected primitive, as an equality. -/
lemma psd_ibp {P : FluidPar} {C T t y₀ N : ℝ} {F : Flow}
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
    (∫ y, ψ t y * lsqTest P F n m t y) - (∫ y, ψ T y * lsqTest P F n m T y) + lsqDrift P F T t =
      lsqVal T t (fun s y => ψ s y * lsqCore P F β s y) +
      lsqVal T t (lsqErr F.Ru n n' ψ) +
      lsqRatio P * lsqVal T t (lsqErr F.RS m m' ψ) +
      lsqB P * lsqVal T t (fun s y => ψ s y * F.src s y) +
      lsqRatio P * lsqVal T t (fun s y => ψ s y * lsqSrcPrim F s y) -
      lsqVal T t (lsqBetaErr P n m β ψ) -
      lsqVal T t (fun s y => dy ψ s y * lsqTestFlux P F n n' m m' s y) := by
  have hFs := hF.solves
  have hI {r : ℝ} (hr : r ∈ Icc T t) : r ∈ Ioi (T - 1) := show T - 1 < r by linarith [hr.1]
  obtain ⟨hv, hS, hp, hτ, hz, h₁, h₂, h₃⟩ := psd_algs hFs
  have hsrc : lsqAlg P T F F.src := .jet _ hFs.tame_src 0 0
  have an : lsqAlg P T F n := .jet _ hn 0 0
  have an' : lsqAlg P T F n' := .jet _ hn' 0 0
  have am : lsqAlg P T F m := .jet _ hm 0 0
  have am' : lsqAlg P T F m' := .jet _ hm' 0 0
  have hslab {g : ℝ → ℝ → ℝ} (hg : lsqAlg P T F g) :
      ContinuousOn (Function.uncurry g) (Icc T t ×ˢ univ) := (lsq_alg_cont hFs hg).mono lsq_slab
  let a := lsqA P
  let b := lsqB P
  let c := Real.sqrt P.γ
  let l := lsqRatio P
  -- the derivatives of the test function and of the flux
  let k : ℝ → ℝ → ℝ := fun s y => a * F.u s y + b * F.S s y - n s y - l * m s y
  have hk : lsqAlg P T F k :=
    lsq_alg_sub (lsq_alg_sub (.add (.mul (.const _) hv) (.mul (.const _) hS)) an)
      (.mul (.const _) am)
  let Qt : ℝ → ℝ → ℝ := fun s y =>
    (lsqFlux P F s y - lsqFlux P F s 0 + l * lsqSrcPrim F s y) +
      (a * dt F.u s y + b * dt F.S s y - dt n s y - l * dt m s y)
  let Qy : ℝ → ℝ → ℝ := fun s y =>
    F.z P 0 s y + (a * dy F.u s y + b * dy F.S s y - dy n s y - l * dy m s y)
  let Qyy : ℝ → ℝ → ℝ := fun s y =>
    dy (F.z P 0) s y + (a * dy (dy F.u) s y + b * dy (dy F.S) s y - dy (dy n) s y -
      l * dy (dy m) s y)
  let L : ℝ → ℝ → ℝ := fun s y =>
    a * psdJu P F s y + b * psdJS P F s y + n' s y + l * m' s y - c * (n s y + l * m s y) -
      P.D * (a * dy F.u s y + b * dy F.S s y - dy n s y - l * dy m s y)
  let Ly : ℝ → ℝ → ℝ := fun s y =>
    a * dy (psdJu P F) s y + b * dy (psdJS P F) s y + dy n' s y + l * dy m' s y -
      c * (dy n s y + l * dy m s y) -
      P.D * (a * dy (dy F.u) s y + b * dy (dy F.S) s y - dy (dy n) s y - l * dy (dy m) s y)
  have cl {g : ℝ → ℝ → ℝ} (hg : lsqAlg P T F g) := lsq_alg_closed hFs hg
  have dd {g : ℝ → ℝ → ℝ} (hg : lsqAlg P T F g) {s : ℝ} (hs : s ∈ Icc T t) (y : ℝ) :=
    psd_alg_d hFs hg (hI hs) y
  have hkt : lsqAlg P T F (fun s y => a * dt F.u s y + b * dt F.S s y - dt n s y - l * dt m s y) :=
    lsq_alg_sub (lsq_alg_sub (.add (.mul (.const _) (cl hv).1) (.mul (.const _) (cl hS).1)) (cl an).1)
      (.mul (.const _) (cl am).1)
  have hky : lsqAlg P T F (fun s y => a * dy F.u s y + b * dy F.S s y - dy n s y - l * dy m s y) :=
    lsq_alg_sub (lsq_alg_sub (.add (.mul (.const _) (cl hv).2) (.mul (.const _) (cl hS).2)) (cl an).2)
      (.mul (.const _) (cl am).2)
  have hQya : lsqAlg P T F Qy := .add hz hky
  have hLa : lsqAlg P T F L :=
    lsq_alg_sub (lsq_alg_sub (.add (.add (.add (.mul (.const _) h₁) (.mul (.const _) h₂)) an')
      (.mul (.const _) am')) (.mul (.const _) (.add an (.mul (.const _) am)))) (.mul (.const _) hky)
  have hprimc := psd_prim_cont htt (hslab hz)
  have hsrcc := psd_prim_cont htt (hslab hsrc)
  have hTest : lsqTest P F n m = fun s y => psdPrim (F.z P 0) s y + k s y := by
    funext s y
    unfold lsqTest psdPrim k
    ring
  have hQc : ContinuousOn (Function.uncurry (lsqTest P F n m)) (Icc T t ×ˢ univ) := by
    rw [hTest]
    exact hprimc.add (hslab hk)
  have hQt (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) :
      HasDerivAt (fun r => lsqTest P F n m r y) (Qt s y) s := by
    have hs' := Ioo_subset_Icc_self hs
    rw [hTest]
    exact (psd_prim_time_z hFs hu hs y).add
      (((((dd hv hs' y).1.const_mul a).add ((dd hS hs' y).1.const_mul b)).sub (dd an hs' y).1).sub
        ((dd am hs' y).1.const_mul l))
  have hzs {s : ℝ} (hs : s ∈ Icc T t) : Continuous (F.z P 0 s) :=
    continuous_iff_continuousAt.mpr fun y => (dd hz hs y).2.continuousAt
  have hQy (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) : HasDerivAt (lsqTest P F n m s) (Qy s y) y := by
    have hs' := Ioo_subset_Icc_self hs
    rw [hTest]
    have hp' : HasDerivAt (psdPrim (F.z P 0) s) (F.z P 0 s y) y :=
      intervalIntegral.integral_hasDerivAt_right ((hzs hs').intervalIntegrable _ _)
        (hzs hs').aestronglyMeasurable.stronglyMeasurableAtFilter (hzs hs').continuousAt
    exact hp'.add
      (((((dd hv hs' y).2.const_mul a).add ((dd hS hs' y).2.const_mul b)).sub (dd an hs' y).2).sub
        ((dd am hs' y).2.const_mul l))
  have hkyy (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      HasDerivAt (fun y => a * dy F.u s y + b * dy F.S s y - dy n s y - l * dy m s y)
        (a * dy (dy F.u) s y + b * dy (dy F.S) s y - dy (dy n) s y - l * dy (dy m) s y) y :=
    ((((dd (cl hv).2 hs y).2.const_mul a).add ((dd (cl hS).2 hs y).2.const_mul b)).sub
      (dd (cl an).2 hs y).2).sub ((dd (cl am).2 hs y).2.const_mul l)
  have hQyy (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) : HasDerivAt (Qy s) (Qyy s y) y :=
    (dd hz (Ioo_subset_Icc_self hs) y).2.add (hkyy s (Ioo_subset_Icc_self hs) y)
  have hL (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) : HasDerivAt (L s) (Ly s y) y := by
    have hs' := Ioo_subset_Icc_self hs
    exact (((((((dd h₁ hs' y).2.const_mul a).add ((dd h₂ hs' y).2.const_mul b)).add
      (dd an' hs' y).2).add ((dd am' hs' y).2.const_mul l)).sub
        (((dd an hs' y).2.add ((dd am hs' y).2.const_mul l)).const_mul c))).sub
          ((hkyy s hs' y).const_mul P.D)
  -- the bounds
  obtain ⟨B₁, hB₁⟩ := lsq_alg_bound hu hQya
  obtain ⟨B₂, hB₂⟩ := lsq_alg_bound hu hLa
  obtain ⟨B₃, hB₃⟩ := lsq_alg_bound hu h₃
  obtain ⟨B₄, hB₄⟩ := lsq_alg_bound hu hkt
  obtain ⟨B₅, hB₅⟩ := lsq_alg_bound hu hsrc
  obtain ⟨B, hB⟩ := hψ.decay
  have hTI : T ∈ Icc T t := ⟨le_rfl, htt.le⟩
  have hB₁0 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ T hTI 0)
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ T hTI 0)
  have hB₃0 : 0 ≤ B₃ := (abs_nonneg _).trans (hB₃ T hTI 0)
  have hB₄0 : 0 ≤ B₄ := (abs_nonneg _).trans (hB₄ T hTI 0)
  have hB₅0 : 0 ≤ B₅ := (abs_nonneg _).trans (hB₅ T hTI 0)
  have hsp (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) : |lsqSrcPrim F s y| ≤ B₅ * |y| :=
    psd_prim_bound (hB₅ s hs) y
  let M := B₁ + B₂ + 2 * B₃ + B₄ + |l| * B₅
  have hlB : 0 ≤ |l| * B₅ := by positivity
  have hQt' (s : ℝ) (hs : s ∈ Ioo T t) (y : ℝ) : |Qt s y| ≤ M * (1 + |y|) := by
    have hs' := Ioo_subset_Icc_self hs
    have e₁ := hB₃ s hs' y
    have e₂ := hB₃ s hs' 0
    have e₃ : |l * lsqSrcPrim F s y| ≤ |l| * B₅ * |y| := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsp s hs' y) (abs_nonneg _)
    have e₄ := hB₄ s hs' y
    have hy := abs_nonneg y
    have e₅ : |Qt s y| ≤ B₃ + B₃ + |l| * B₅ * |y| + B₄ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ e₄)
      refine (abs_add_le _ _).trans (add_le_add ?_ e₃)
      exact (abs_sub _ _).trans (add_le_add e₁ e₂)
    refine e₅.trans ?_
    unfold M
    nlinarith [mul_nonneg hB₁0 hy, mul_nonneg hB₂0 hy, mul_nonneg hB₃0 hy, mul_nonneg hB₄0 hy]
  have hdec (s : ℝ) (hs : s ∈ Icc T t) (y : ℝ) :
      ψ s y ≤ B * Real.exp (-|y|) ∧ |dy ψ s y| ≤ B * Real.exp (-|y|) := by
    have h := hB s hs y
    have h₀ := (hψ.pos s hs y).le
    have h₁ := abs_nonneg (dy ψ s y)
    have h₂ := abs_nonneg ((dy^[2] ψ) s y)
    exact ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ B := by
    have h := (hψ.pos T hTI 0).le.trans (hdec T hTI 0).1
    simpa using h
  -- the parts of the dual equation are integrable
  have i₁ := lsq_core_int hF htt hu hβ hb hψ
  have i₂ : lsqInt T t (lsqErr F.Ru n n' ψ) := lsq_alg_weighted hF htt hu hψ
    (lsq_alg_sub (lsq_alg_sub (.jet _ hFs.tame_Ru 0 0) (cl an).1) (cl an').2)
  have i₃ : lsqInt T t (lsqErr F.RS m m' ψ) := lsq_alg_weighted hF htt hu hψ
    (lsq_alg_sub (lsq_alg_sub (.jet _ hFs.tame_RS 0 0) (cl am).1) (cl am').2)
  have i₄ : lsqInt T t (fun s y => ψ s y * F.src s y) := lsq_alg_weighted hF htt hu hψ hsrc
  have i₅ : lsqInt T t (fun s y => ψ s y * lsqSrcPrim F s y) := by
    refine psd_tail_lsqInt (M := B * B₅) htt (hψ.smooth.continuousOn.mul hsrcc) ?_
    intro s hs y
    rw [abs_mul, abs_of_pos (hψ.pos s hs y)]
    refine (mul_le_mul (hdec s hs y).1 (hsp s hs y) (abs_nonneg _) (by positivity)).trans ?_
    unfold psdTail
    have : 0 ≤ B * B₅ * Real.exp (-|y|) := by positivity
    linarith
  have hnm : lsqAlg P T F (fun s y => dy n s y + lsqRatio P * dy m s y) :=
    .add (cl an).2 (.mul (.const _) (cl am).2)
  have i₆ : lsqInt T t (lsqBetaErr P n m β ψ) := by
    obtain ⟨B₆, hB₆⟩ := lsq_alg_bound hu hnm
    refine lsq_weighted_int (M := 1 * B₆)
      (f := fun s y => β s y * (dy n s y + lsqRatio P * dy m s y)) htt hψ
      (hβ.continuousOn.mul (hslab hnm)) ?_
    intro s hs y
    rw [abs_mul]
    exact mul_le_mul (hb s hs y) (hB₆ s hs y) (abs_nonneg _) zero_le_one
  have i₇ : lsqInt T t (fun s y => dy ψ s y * lsqTestFlux P F n n' m m' s y) := by
    refine psd_tail_lsqInt (M := B * B₂) htt ((psd_dy_slab htt hψ.smooth).mul (hslab hLa)) ?_
    intro s hs y
    rw [abs_mul]
    refine (mul_le_mul (hdec s hs y).2 (hB₂ s hs y) (abs_nonneg _) (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left (psd_exp_le_tail y) (mul_nonneg hB0 hB₂0)
    linarith
  have hfl : ContinuousOn (fun x : ℝ × ℝ => lsqFlux P F x.1 0) (Icc T t ×ˢ univ) :=
    (hslab h₃).comp (f := fun x : ℝ × ℝ => (x.1, (0 : ℝ))) (by fun_prop)
      (fun x hx => ⟨hx.1, mem_univ _⟩)
  have i₈ : lsqInt T t (fun s y => ψ s y * lsqFlux P F s 0) :=
    lsq_weighted_int (f := fun s _ => lsqFlux P F s 0) htt hψ hfl (fun s hs _ => hB₃ s hs 0)
  have v₈ : lsqVal T t (fun s y => ψ s y * lsqFlux P F s 0) = lsqDrift P F T t := by
    unfold lsqVal lsqDrift
    rw [intervalIntegral.integral_of_le htt.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    change (∫ y, ψ s y * lsqFlux P F s 0) = _
    rw [integral_mul_const, (hψ.mass s hs).2, one_mul]
  obtain ⟨j₁, w₁⟩ := lsq_int_pair i₁ i₂ 1 1
  obtain ⟨j₂, w₂⟩ := lsq_int_pair j₁ i₃ 1 l
  obtain ⟨j₃, w₃⟩ := lsq_int_pair j₂ i₄ 1 b
  obtain ⟨j₄, w₄⟩ := lsq_int_pair j₃ i₅ 1 l
  obtain ⟨j₅, w₅⟩ := lsq_int_pair j₄ i₆ 1 (-1)
  obtain ⟨j₆, w₆⟩ := lsq_int_pair j₅ i₇ 1 (-1)
  obtain ⟨j₇, w₇⟩ := lsq_int_pair j₆ i₈ 1 (-1)
  have heq : ∀ s ∈ Icc T t, ∀ y, psdDual P.D c β ψ Qt Qy Qyy L Ly s y =
      1 * (1 * (1 * (1 * (1 * (1 * (1 * (ψ s y * lsqCore P F β s y) + 1 * lsqErr F.Ru n n' ψ s y) +
        l * lsqErr F.RS m m' ψ s y) + b * (ψ s y * F.src s y)) + l * (ψ s y * lsqSrcPrim F s y)) +
        -1 * lsqBetaErr P n m β ψ s y) + -1 * (dy ψ s y * lsqTestFlux P F n n' m m' s y)) +
        -1 * (ψ s y * lsqFlux P F s 0) := by
    intro s hs y
    have e₁ : dt F.u s y + dy F.p s y = dy (psdJu P F) s y := hFs.eq_u s (hI hs) y
    have e₂ : dt F.S s y = dy (psdJS P F) s y + F.src s y := hFs.eq_S s (hI hs) y
    have e₃ : lsqFlux P F s y = P.μ₁ * dy F.u s y + F.Ru s y - F.p' s y +
      l * (P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y) - c * F.u s y := rfl
    have e₄ : lsqTestFlux P F n n' m m' s y = L s y := rfl
    have e₅ : lsqCore P F β s y = P.μ₁ * dy F.u s y - F.p' s y +
      l * (P.α * (dy F.S s y + dy F.p s y / F.p s y)) - c * F.u s y +
      (c + β s y) * F.z P 0 s y - P.D * dy (F.z P 0) s y - a * dy F.p s y +
      (c + β s y) * (a * dy F.u s y + b * dy F.S s y) := rfl
    have e₆ : lsqBetaErr P n m β ψ s y = ψ s y * (β s y * (dy n s y + l * dy m s y)) := rfl
    rw [e₄, e₅, e₆]
    unfold psdDual lsqErr Qt Qy Qyy Ly
    rw [e₃]
    linear_combination (ψ s y * a) * e₁ + (ψ s y * b) * e₂
  obtain ⟨hR, w⟩ := psd_int_congr j₇ heq
  have hd := psd_duality (M := M) htt hψ hβ hb hby hQc hN hQt hQy hQyy hL ?_ hQt' ?_ ?_ hR
  · rw [w, w₇, w₆, w₅, w₄, w₃, w₂, w₁, v₈] at hd
    linarith
  · intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hc : ContinuousOn (Function.uncurry Qt) (Icc T t ×ˢ univ) :=
      (((hslab h₃).sub hfl).add (continuousOn_const.mul hsrcc)).add (hslab hkt)
    exact hc.comp_continuous (f := fun y : ℝ => (s, y)) (by fun_prop) (fun _ => ⟨hs', mem_univ _⟩)
  · intro s hs y
    exact (hB₁ s (Ioo_subset_Icc_self hs) y).trans (by unfold M; linarith)
  · intro s hs y
    exact (hB₂ s (Ioo_subset_Icc_self hs) y).trans (by unfold M; linarith)

end DiffusionWaves
