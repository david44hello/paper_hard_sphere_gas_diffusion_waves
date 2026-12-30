-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateTools

public import DiffusionWaves.Fluid.Goursat

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

private abbrev WaveFn := ℝ → ℝ → ℝ

private abbrev OnStrip (T t : ℝ) (g : WaveFn) :=
  ContinuousOn (Function.uncurry g) (Icc T t ×ˢ (univ : Set ℝ))

private noncomputable def diss (F : Flow) (s y : ℝ) : ℝ :=
  (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) ^ 2 + F.absDR 1 s y ^ 2

private noncomputable def meeting (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) +
    F.rp P s y ^ 2 * F.rm P s y ^ 2

private noncomputable def cost (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  diss F s y + meeting P F s y

private lemma diss_nonneg (F : Flow) (s y : ℝ) : 0 ≤ diss F s y := by
  unfold diss
  positivity

private lemma meeting_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ meeting P F s y := by
  unfold meeting
  positivity

private lemma cost_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ cost P F s y :=
  add_nonneg (diss_nonneg F s y) (meeting_nonneg P F s y)

private lemma source_le_diss {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hC : 0 ≤ C) (hF : LateFlow P C T F Jst) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    |F.src s y| ≤ C * diss F s y := by
  have h₁ : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  apply (hF.src_le s hs y).trans
  apply mul_le_mul_of_nonneg_left _ hC
  unfold Flow.J diss
  calc
    _ ≤ (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) *
        (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) := by
      apply mul_le_mul <;> linarith
    _ ≤ _ := by rw [← pow_two]; exact le_add_of_nonneg_right (sq_nonneg _)

private lemma product_le_cost (P : FluidPar) (F : Flow) (s y : ℝ) :
    (|F.rp P s y| + |F.rm P s y|) * |F.S s y| * |dy F.u s y| ≤ cost P F s y := by
  have hu : |dy F.u s y| ≤ F.absDU 1 s y := by
    simp only [Flow.absDU, Function.iterate_one]
    linarith [abs_nonneg (dy F.p' s y), abs_nonneg (dy F.w₁ s y),
      abs_nonneg (dy F.w₂ s y), abs_nonneg (dy F.S s y)]
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have hx : |dy F.u s y| ^ 2 ≤ diss F s y := by
    unfold diss
    exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith :
      |dy F.u s y| ≤ F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
  have hxy : (|F.rp P s y| * |F.S s y|) ^ 2 +
      (|F.rm P s y| * |F.S s y|) ^ 2 ≤ meeting P F s y := by
    simp only [mul_pow, sq_abs, meeting]
    nlinarith [mul_nonneg (sq_nonneg (F.rp P s y)) (sq_nonneg (F.rm P s y))]
  unfold cost
  nlinarith [sq_nonneg (|F.rp P s y| * |F.S s y| - |dy F.u s y|),
    sq_nonneg (|F.rm P s y| * |F.S s y| - |dy F.u s y|),
    meeting_nonneg P F s y]

private noncomputable def residual (q f : WaveFn) (s y : ℝ) : ℝ :=
  |dt q s y + dy f s y|

private noncomputable def front (P : FluidPar) (F : Flow) (d : ℝ) (s y : ℝ) : ℝ :=
  if d = 1 then F.rp P s y else -F.rm P s y

private noncomputable def stationary (F : Flow) (s y : ℝ) : ℝ :=
  F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2

private noncomputable def target (P : FluidPar) (F : Flow) (d e : ℝ) (s y : ℝ) : ℝ :=
  front P F d s y ^ 2 + e * stationary F s y

private noncomputable def entropyQ (P : FluidPar) (F : Flow) (η : WaveFn)
    (d e : ℝ) (s y : ℝ) : ℝ :=
  η (front P F d s y) (-front P F (-d) s y) + e * stationary F s y

private lemma target_nonneg (P : FluidPar) (F : Flow) {d e : ℝ} (he : e = 0 ∨ e = 1)
    (s y : ℝ) : 0 ≤ target P F d e s y := by
  unfold target stationary
  rcases he with rfl | rfl <;> positivity

private lemma pressure_power {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    |p ^ r - 1| ≤ |p - 1| := by
  rcases le_total 1 p with h | h
  · have h₁ := Real.one_le_rpow h hr
    have h₂ : p ^ r ≤ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le h hr'
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have h₁ := Real.rpow_le_one hp.le h hr
    have h₂ : p ≤ p ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp h hr'
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

private lemma front_control (P : FluidPar) :
    ∃ L ≥ (1 : ℝ), ∀ (F : Flow) (s y d : ℝ), 0 < F.p s y →
      |front P F d s y| + |-front P F (-d) s y| ≤ L * F.absU s y := by
  let k := 2 * Real.sqrt P.γ / (P.γ - 1)
  have hγ := P.one_lt_γ
  have hγ' : 0 < P.γ := by linarith
  have hk : 0 ≤ k := by
    unfold k
    exact div_nonneg (by positivity) (by linarith)
  refine ⟨2 * (1 + k), by linarith, ?_⟩
  intro F s y d hp
  let r := (P.γ - 1) / (2 * P.γ)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by positivity)
  have hr' : r ≤ 1 := by
    unfold r
    apply (div_le_iff₀ (by positivity : 0 < 2 * P.γ)).mpr
    linarith
  have hu : |F.u s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hp' : |F.p s y ^ r - 1| ≤ F.absU s y := by
    apply (pressure_power hp hr hr').trans
    change |F.p' s y| ≤ F.absU s y
    unfold Flow.absU
    linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hm : |k * (F.p s y ^ r - 1)| ≤ k * F.absU s y := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hp' hk
  have hfront : ∀ d', |front P F d' s y| ≤ (1 + k) * F.absU s y := by
    intro d'
    unfold front
    split
    · change |F.u s y + k * (F.p s y ^ r - 1)| ≤ _
      apply (abs_add_le _ _).trans
      linarith
    · rw [abs_neg]
      change |F.u s y - k * (F.p s y ^ r - 1)| ≤ _
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linarith
  rw [abs_neg]
  linarith [hfront d, hfront (-d)]

private lemma stationary_control (F : Flow) (s y : ℝ) :
    stationary F s y ≤ 3 * F.absU s y ^ 2 := by
  have hs : |F.S s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have hw : |F.w₁ s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hv : |F.w₂ s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.S s y)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h₁ h₂ h₃
  unfold stationary
  linarith

private lemma late_small {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ T₀ ≥ (1 : ℝ), ∀ s ≥ T₀, C * s ^ (-(1 / 4) : ℝ) ≤ ε := by
  have hC' : 0 < C := by linarith
  refine ⟨max 1 ((C / ε) ^ 4), le_max_left _ _, ?_⟩
  intro s hs
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
  have hx : (C / ε) ^ 4 ≤ s := (le_max_right _ _).trans hs
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (C / ε) ^ 4) hx
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ C / ε)] at hr
  norm_num at hr
  rw [Real.rpow_neg hs'.le, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity : 0 < s ^ (1 / 4 : ℝ))]
  have he := (div_le_iff₀ hε).mp hr
  linarith

private abbrev Regular (g : WaveFn) (s y : ℝ) :=
  ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (s, y)

private lemma regular_const (k s y : ℝ) :
    Regular (fun _ _ => k) s y := contDiffAt_const

private lemma regular_time {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (fun r => g r y) (dt g s y) s := by
  have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hp).differentiableAt.hasDerivAt

private lemma regular_space {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (g s) (dy g s y) y := by
  have hp : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hp).differentiableAt.hasDerivAt

private lemma regular_axes {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    dt g s y = fderiv ℝ (Function.uncurry g) (s, y) (1, 0) ∧
    dy g s y = fderiv ℝ (Function.uncurry g) (s, y) (0, 1) := by
  have hf := (h.differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hq : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have ht := hf.comp_hasDerivAt s hp
  have hy := hf.comp_hasDerivAt y hq
  exact ⟨ht.deriv, hy.deriv⟩

private lemma open_partials {g : WaveFn} {E : Set (ℝ × ℝ)}
    (ho : IsOpen E) (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dt g)) E ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy g)) E := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry g)) E :=
    hg.fderiv_of_isOpen ho (by simp)
  have hreg : ∀ z ∈ E, Regular g z.1 z.2 := by
    intro z hz
    exact hg.contDiffAt (ho.mem_nhds hz)
  constructor
  · have ht : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => fderiv ℝ (Function.uncurry g) z (1, 0)) E :=
      hf.clm_apply contDiffOn_const
    apply ht.congr
    intro z hz
    exact (regular_axes (hreg z hz)).1
  · have hy : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => fderiv ℝ (Function.uncurry g) z (0, 1)) E :=
      hf.clm_apply contDiffOn_const
    apply hy.congr
    intro z hz
    exact (regular_axes (hreg z hz)).2

private lemma tame_regular {I : Set ℝ} {g : WaveFn} (ho : IsOpen I)
    (hg : Tame I g) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    Regular g s y ∧ Regular (dy g) s y ∧ Regular (dy (dy g)) s y := by
  have hE := ho.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hn := hE.mem_nhds (show (s, y) ∈ I ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩)
  have h₁ := (open_partials hE hg.1).2
  have h₂ := (open_partials hE h₁).2
  exact ⟨hg.1.contDiffAt hn, h₁.contDiffAt hn, h₂.contDiffAt hn⟩

private lemma regular_strip {T t : ℝ} {g : WaveFn}
    (h : ∀ s ∈ Icc T t, ∀ y, Regular g s y) : OnStrip T t g := by
  intro z hz
  exact (h z.1 hz.1 z.2).continuousAt.continuousWithinAt

private noncomputable def composeWave (g a v : WaveFn) (s y : ℝ) : ℝ :=
  g (a s y) (v s y)

private lemma regular_compose {g a v : WaveFn} {s y : ℝ}
    (hg : Regular g (a s y) (v s y)) (ha : Regular a s y) (hv : Regular v s y) :
    Regular (composeWave g a v) s y := by
  let k : ℝ × ℝ → ℝ × ℝ := fun z => (a z.1 z.2, v z.1 z.2)
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k (s, y) := ha.prodMk hv
  have hg' : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (k (s, y)) := hg
  have h := hg'.comp (s, y) hk
  exact h

private lemma chain_two {g : WaveFn} {a v : ℝ → ℝ} {x a' v' : ℝ}
    (hg : Regular g (a x) (v x))
    (ha : HasDerivAt a a' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun r => g (a r) (v r))
      (dt g (a x) (v x) * a' + dy g (a x) (v x) * v') x := by
  let L := fderiv ℝ (Function.uncurry g) (a x, v x)
  have h := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (ha.prodMk hv)
  have he : L (a', v') = dt g (a x) (v x) * a' + dy g (a x) (v x) * v' := by
    rw [(regular_axes hg).1, (regular_axes hg).2]
    change L (a', v') = L (1, 0) * a' + L (0, 1) * v'
    rw [show (a', v') = a' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← he]
  exact h

private lemma compose_derivs {g a v : WaveFn} {s y : ℝ}
    (hg : Regular g (a s y) (v s y)) (ha : Regular a s y) (hv : Regular v s y) :
    dt (composeWave g a v) s y =
      dt g (a s y) (v s y) * dt a s y + dy g (a s y) (v s y) * dt v s y ∧
    dy (composeWave g a v) s y =
      dt g (a s y) (v s y) * dy a s y + dy g (a s y) (v s y) * dy v s y := by
  have ht := chain_two (g := g) (a := fun r => a r y) (v := fun r => v r y)
    (x := s) hg (regular_time ha) (regular_time hv)
  have hy := chain_two (g := g) (a := a s) (v := v s)
    (x := y) hg (regular_space ha) (regular_space hv)
  exact ⟨ht.deriv, hy.deriv⟩

private lemma mul_control {x y A B r j : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * j) :
    |x * y| ≤ A * B * (r * j) := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq
    (by ring)

private lemma add_control {x y A B r : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * r) :
    |x + y| ≤ (A + B) * r := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private lemma sub_control {x y A B r : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * r) :
    |x - y| ≤ (A + B) * r := by
  rw [sub_eq_add_neg]
  exact add_control hx (by rw [abs_neg]; exact hy)

private lemma const_control {x y A B r : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ B * r) :
    |x * y| ≤ A * B * r := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma enlarge_control {x A B r : ℝ}
    (hx : |x| ≤ A * r) (h : A ≤ B) (hr : 0 ≤ r) : |x| ≤ B * r :=
  hx.trans (mul_le_mul_of_nonneg_right h hr)

private noncomputable def uFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.μ₁ * dy F.u s y + F.Ru s y

private noncomputable def heatFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y

private noncomputable def shearFlux (P : FluidPar) (w R : WaveFn) (s y : ℝ) : ℝ :=
  P.μ₂ * dy w s y + R s y

private noncomputable def gradSize (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  Real.sqrt (cost P F s y)

private lemma gradSize_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ gradSize P F s y := Real.sqrt_nonneg _

private lemma gradSize_sq (P : FluidPar) (F : Flow) (s y : ℝ) :
    gradSize P F s y * gradSize P F s y = cost P F s y := by
  rw [← pow_two, gradSize, Real.sq_sqrt (cost_nonneg P F s y)]

private lemma component_gradients (P : FluidPar) (F : Flow) (s y : ℝ) :
    |dy F.p' s y| ≤ gradSize P F s y ∧ |dy F.u s y| ≤ gradSize P F s y ∧
    |dy F.S s y| ≤ gradSize P F s y ∧ |dy F.w₁ s y| ≤ gradSize P F s y ∧
    |dy F.w₂ s y| ≤ gradSize P F s y ∧ |F.Ru s y| ≤ gradSize P F s y ∧
    |F.RS s y| ≤ gradSize P F s y ∧ |F.R₁ s y| ≤ gradSize P F s y ∧
    |F.R₂ s y| ≤ gradSize P F s y := by
  have h : F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y ≤ gradSize P F s y := by
    apply Real.le_sqrt_of_sq_le
    unfold cost diss
    linarith [sq_nonneg (F.absDR 1 s y), meeting_nonneg P F s y]
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have hh : F.absDU 1 s y + F.absDR 0 s y ≤ gradSize P F s y := by linarith
  simp only [Flow.absDU, Flow.absDR, Function.iterate_one, Function.iterate_zero,
    id_eq] at hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hh, abs_nonneg (dy F.p' s y), abs_nonneg (dy F.u s y),
      abs_nonneg (dy F.S s y), abs_nonneg (dy F.w₁ s y), abs_nonneg (dy F.w₂ s y),
      abs_nonneg (F.Ru s y), abs_nonneg (F.RS s y), abs_nonneg (F.R₁ s y),
      abs_nonneg (F.R₂ s y)]

private lemma pressure_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    Regular F.p s y ∧ Regular (dy F.p) s y ∧ dy F.p s y = dy F.p' s y := by
  have he : Function.uncurry F.p =
      (fun z : ℝ × ℝ => Function.uncurry F.p' z + 1) := by
    funext z
    simp [Function.uncurry, Flow.p']
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F.p) (I ×ˢ univ) := by
    rw [he]
    exact h.tame_p.1.add contDiffOn_const
  have ho := h.isOpen.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hn := ho.mem_nhds (show (s, y) ∈ I ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩)
  have hp : Regular F.p s y := hc.contDiffAt hn
  refine ⟨hp, (open_partials ho hc).2.contDiffAt hn, ?_⟩
  exact ((regular_space hp).sub_const 1).deriv.symm

private lemma fluid_continuity {P : FluidPar} {C T t : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) :
    OnStrip T t (fun s y => F.absU s y ^ 2) ∧ OnStrip T t (diss F) := by
  have hr : ∀ g : WaveFn, Tame (Ioi (T - 1)) g →
      OnStrip T t (fun s y => |g s y|) ∧
      OnStrip T t (fun s y => |dy g s y|) ∧
      OnStrip T t (fun s y => |dy (dy g) s y|) := by
    intro g hg
    have h : ∀ s ∈ Icc T t, ∀ y,
        Regular g s y ∧ Regular (dy g) s y ∧ Regular (dy (dy g)) s y :=
      fun s hs y => tame_regular isOpen_Ioi hg
        (show T - 1 < s by linarith [hs.1]) y
    exact ⟨(regular_strip (fun s hs y => (h s hs y).1)).abs,
      (regular_strip (fun s hs y => (h s hs y).2.1)).abs,
      (regular_strip (fun s hs y => (h s hs y).2.2)).abs⟩
  obtain ⟨p, p₁, p₂⟩ := hr _ hF.solves.tame_p
  obtain ⟨u, u₁, u₂⟩ := hr _ hF.solves.tame_u
  obtain ⟨w, w₁, w₂⟩ := hr _ hF.solves.tame_w₁
  obtain ⟨v, v₁, v₂⟩ := hr _ hF.solves.tame_w₂
  obtain ⟨z, z₁, z₂⟩ := hr _ hF.solves.tame_S
  obtain ⟨r, r₁, _⟩ := hr _ hF.solves.tame_Ru
  obtain ⟨a, a₁, _⟩ := hr _ hF.solves.tame_R₁
  obtain ⟨b, b₁, _⟩ := hr _ hF.solves.tame_R₂
  obtain ⟨c, c₁, _⟩ := hr _ hF.solves.tame_RS
  have h₁ : OnStrip T t (F.absDU 1) :=
    (((p₁.add u₁).add w₁).add v₁).add z₁
  have h₂ : OnStrip T t (F.absDU 2) :=
    (((p₂.add u₂).add w₂).add v₂).add z₂
  have h₃ : OnStrip T t (F.absDR 0) := ((r.add a).add b).add c
  have h₄ : OnStrip T t (F.absDR 1) := ((r₁.add a₁).add b₁).add c₁
  exact ⟨((((p.add u).add w).add v).add z).pow 2,
    (((h₁.add h₂).add h₃).pow 2).add (h₄.pow 2)⟩

private noncomputable def viscBound (P : FluidPar) : ℝ :=
  1 + |P.μ₁| + |P.μ₂| + 3 * |P.α|

private structure ViscousPoint (P : FluidPar) (F : Flow) (s y : ℝ) : Prop where
  S : Regular F.S s y
  w₁ : Regular F.w₁ s y
  w₂ : Regular F.w₂ s y
  ju : Regular (uFlux P F) s y
  js : Regular (heatFlux P F) s y
  j₁ : Regular (shearFlux P F.w₁ F.R₁) s y
  j₂ : Regular (shearFlux P F.w₂ F.R₂) s y
  bu : |uFlux P F s y| ≤ viscBound P * gradSize P F s y
  bs : |heatFlux P F s y| ≤ viscBound P * gradSize P F s y
  b₁ : |shearFlux P F.w₁ F.R₁ s y| ≤ viscBound P * gradSize P F s y
  b₂ : |shearFlux P F.w₂ F.R₂ s y| ≤ viscBound P * gradSize P F s y
  eqS : dt F.S s y = dy (heatFlux P F) s y + F.src s y
  eq₁ : dt F.w₁ s y = dy (shearFlux P F.w₁ F.R₁) s y
  eq₂ : dt F.w₂ s y = dy (shearFlux P F.w₂ F.R₂) s y

private lemma viscous_point {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ)
    (hu : F.absU s y ≤ 1 / 2) : ViscousPoint P F s y := by
  obtain ⟨hp, hpy, he⟩ := pressure_regular h hs y
  obtain ⟨_, huy, _⟩ := tame_regular h.isOpen h.tame_u hs y
  obtain ⟨hS, hSy, _⟩ := tame_regular h.isOpen h.tame_S hs y
  obtain ⟨hw, hwy, _⟩ := tame_regular h.isOpen h.tame_w₁ hs y
  obtain ⟨hv, hvy, _⟩ := tame_regular h.isOpen h.tame_w₂ hs y
  have hRu := (tame_regular h.isOpen h.tame_Ru hs y).1
  have hRS := (tame_regular h.isOpen h.tame_RS hs y).1
  have hR₁ := (tame_regular h.isOpen h.tame_R₁ hs y).1
  have hR₂ := (tame_regular h.isOpen h.tame_R₂ hs y).1
  have hp₀ := h.p_pos s hs y
  have hp₁ : 1 / 2 ≤ F.p s y := by
    unfold Flow.absU Flow.p' at hu
    linarith [neg_le_abs (F.p s y - 1), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  obtain ⟨hpg, hug, hsg, hwg, hvg, hru, hrs, hrw, hrv⟩ :=
    component_gradients P F s y
  rw [← he] at hpg
  have hj := gradSize_nonneg P F s y
  have hd : |dy F.p s y / F.p s y| ≤ 2 * gradSize P F s y := by
    rw [abs_div, abs_of_pos hp₀, div_le_iff₀ hp₀]
    nlinarith
  have hb : ∀ μ x r : ℝ, |μ| + 1 ≤ viscBound P →
      |x| ≤ gradSize P F s y → |r| ≤ gradSize P F s y →
      |μ * x + r| ≤ viscBound P * gradSize P F s y := by
    intro μ x r hm hx hr
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hx (abs_nonneg μ)
    linarith [mul_le_mul_of_nonneg_right hm hj]
  have hm₁ : |P.μ₁| + 1 ≤ viscBound P := by
    unfold viscBound
    linarith [abs_nonneg P.μ₂, abs_nonneg P.α]
  have hm₂ : |P.μ₂| + 1 ≤ viscBound P := by
    unfold viscBound
    linarith [abs_nonneg P.μ₁, abs_nonneg P.α]
  refine {
    S := hS
    w₁ := hw
    w₂ := hv
    ju := ((regular_const P.μ₁ s y).mul huy).add hRu
    js := ((regular_const P.α s y).mul (hSy.add (hpy.div hp hp₀.ne'))).add hRS
    j₁ := ((regular_const P.μ₂ s y).mul hwy).add hR₁
    j₂ := ((regular_const P.μ₂ s y).mul hvy).add hR₂
    bu := hb _ _ _ hm₁ hug hru
    bs := ?_
    b₁ := hb _ _ _ hm₂ hwg hrw
    b₂ := hb _ _ _ hm₂ hvg hrv
    eqS := h.eq_S s hs y
    eq₁ := h.eq_w₁ s hs y
    eq₂ := h.eq_w₂ s hs y
  }
  unfold heatFlux
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hx : |dy F.S s y + dy F.p s y / F.p s y| ≤ 3 * gradSize P F s y := by
    apply (abs_add_le _ _).trans
    linarith
  have hm : 3 * |P.α| + 1 ≤ viscBound P := by
    unfold viscBound
    linarith [abs_nonneg P.μ₁, abs_nonneg P.μ₂]
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg P.α),
    mul_le_mul_of_nonneg_right hm hj]

private noncomputable def acousticQ (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) : WaveFn :=
  composeWave η (front P F d) (fun s y => -front P F (-d) s y)

private noncomputable def acousticV (P : FluidPar) (F : Flow) (ξ : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  d * acousticQ P F ξ d s y

private noncomputable def gain (P : FluidPar) (p : ℝ) : ℝ :=
  (P.γ - 1) * p / P.sound p

private noncomputable def coeffU (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  d * (acousticQ P F (dt η) d s y + acousticQ P F (dy η) d s y)

private noncomputable def coeffS (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  gain P (F.p s y) * (acousticQ P F (dt η) d s y - acousticQ P F (dy η) d s y)

private structure AcousticPoint (P : FluidPar) (F : Flow) (η ξ : WaveFn)
    (d K s y : ℝ) : Prop where
  q : Regular (acousticQ P F η d) s y
  v : Regular (acousticV P F ξ d) s y
  x : Regular (coeffU P F η d) s y
  z : Regular (coeffS P F η d) s y
  a : Regular (front P F d) s y
  b : Regular (front P F (-d)) s y
  bx : |coeffU P F η d s y| ≤ K * |front P F d s y|
  bz : |coeffS P F η d s y| ≤ K * |front P F d s y|
  bz₀ : |coeffS P F η d s y| ≤ K
  dx : |dy (coeffU P F η d) s y| ≤ K * gradSize P F s y
  dz : |dy (coeffS P F η d) s y| ≤ K * gradSize P F s y
  dq : |dy (acousticQ P F η d) s y| ≤
    K * (|front P F d s y| * gradSize P F s y)
  eq : |dt (acousticQ P F η d) s y + dy (acousticV P F ξ d) s y -
      coeffU P F η d s y * dy (uFlux P F) s y -
      coeffS P F η d s y * dt F.S s y| ≤ K * cost P F s y

private structure RiemannPoint (P : FluidPar) (F : Flow) (d B s y : ℝ) : Prop where
  a : Regular (front P F d) s y
  b : Regular (front P F (-d)) s y
  g : Regular (fun r x => gain P (F.p r x)) s y
  ay : |dy (front P F d) s y| ≤ B * gradSize P F s y
  by' : |dy (fun r x => -front P F (-d) r x) s y| ≤ B * gradSize P F s y
  bg : |gain P (F.p s y)| ≤ B
  gy : |dy (fun r x => gain P (F.p r x)) s y| ≤ B * gradSize P F s y
  eq : ∃ E : ℝ, |E| ≤ B * (|F.S s y| * |dy F.u s y|) ∧
    dt (front P F d) s y +
        d * P.chat (front P F d s y - -front P F (-d) s y) * dy (front P F d) s y =
      d * dy (uFlux P F) s y + gain P (F.p s y) * dt F.S s y + E ∧
    dt (fun r x => -front P F (-d) r x) s y -
        d * P.chat (front P F d s y - -front P F (-d) s y) *
          dy (fun r x => -front P F (-d) r x) s y =
      d * dy (uFlux P F) s y - gain P (F.p s y) * dt F.S s y - E

private noncomputable def soundShift (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

private lemma sound_pos (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    0 < P.sound p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  unfold FluidPar.sound
  positivity

private lemma sound_shift_deriv (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (soundShift P) (P.sound p)⁻¹ p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  let r := (P.γ - 1) / (2 * P.γ)
  have hr : r - 1 = -((P.γ + 1) / (2 * P.γ)) := by
    unfold r
    field_simp
    ring
  have hd := ((Real.hasDerivAt_rpow_const (x := p) (p := r)
    (Or.inl hp.ne')).sub_const 1).const_mul (2 * Real.sqrt P.γ / (P.γ - 1))
  have he : 2 * Real.sqrt P.γ / (P.γ - 1) * (r * p ^ (r - 1)) =
      (P.sound p)⁻¹ := by
    rw [hr, Real.rpow_neg hp.le]
    unfold FluidPar.sound r
    have hs := Real.sq_sqrt hγ.le
    have hp' : 0 < p ^ ((P.γ + 1) / (2 * P.γ)) := by positivity
    field_simp
    nlinarith
  rw [he] at hd
  exact hd

private lemma chat_shift (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    P.chat (2 * soundShift P p) = P.sound p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  have hc : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  let r := (P.γ - 1) / (2 * P.γ)
  have he : 1 + (P.γ - 1) / (4 * Real.sqrt P.γ) * (2 * soundShift P p) =
      p ^ r := by
    unfold soundShift r
    field_simp
    ring
  unfold FluidPar.chat FluidPar.sound
  rw [he, ← Real.rpow_mul hp.le]
  have hr : r * ((P.γ + 1) / (P.γ - 1)) = (P.γ + 1) / (2 * P.γ) := by
    unfold r
    field_simp
  rw [hr]

private lemma pressure_equation {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    dt F.p s y = (P.γ - 1) * F.p s y * dt F.S s y -
      P.sound (F.p s y) ^ 2 * Real.exp (-(F.S s y / P.cp)) * dy F.u s y := by
  have hp := h.p_pos s hs y
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ' : P.γ - 1 ≠ 0 := by linarith [P.one_lt_γ]
  let r := -(1 / P.γ)
  let p := F.p s y
  let z := F.S s y / P.cp
  have hp' : 0 < p := hp
  have hpw : 0 < p ^ r := by positivity
  have hz := Real.exp_pos z
  have hpt := regular_time (pressure_regular h hs y).1
  have hst := regular_time (tame_regular h.isOpen h.tame_S hs y).1
  have ht := ((Real.hasDerivAt_rpow_const (x := p) (p := r)
    (Or.inl hp.ne')).comp s hpt).mul ((hst.div_const P.cp).exp)
  have he : r * p ^ (r - 1) * dt F.p s y * Real.exp z +
      p ^ r * (Real.exp z * (dt F.S s y / P.cp)) = dy F.u s y := by
    exact ht.deriv.symm.trans (h.eq_τ s hs y)
  have hpow : p ^ (r - 1) = p ^ r / p := by
    rw [Real.rpow_sub hp', Real.rpow_one]
  rw [hpow] at he
  have hc : P.sound p ^ 2 = P.γ * p / p ^ r := by
    unfold FluidPar.sound
    rw [mul_pow, Real.sq_sqrt hγ.le, pow_two, ← Real.rpow_add hp']
    have hi : (P.γ + 1) / (2 * P.γ) + (P.γ + 1) / (2 * P.γ) = 1 - r := by
      unfold r
      field_simp <;> ring
    rw [hi, Real.rpow_sub hp', Real.rpow_one]
    ring
  change dt F.p s y = (P.γ - 1) * p * dt F.S s y -
    P.sound p ^ 2 * Real.exp (-z) * dy F.u s y
  rw [hc, Real.exp_neg, ← he]
  have hr : r = -(1 / P.γ) := rfl
  have hcp : P.cp = P.γ / (P.γ - 1) := rfl
  generalize p ^ r = w at hpw ⊢
  rw [hr, hcp]
  field_simp
  ring

private lemma exponential_error (P : FluidPar) {S : ℝ} (hs : |S| ≤ 1) :
    |1 - Real.exp (-(S / P.cp))| ≤
      ((1 + Real.exp |P.cp⁻¹|) * |P.cp⁻¹|) * |S| := by
  let x := -(S / P.cp)
  have hx : |x| = |P.cp⁻¹| * |S| := by
    unfold x
    rw [abs_neg, div_eq_mul_inv, abs_mul, mul_comm]
  have hx' : x ≤ |P.cp⁻¹| := by
    apply (le_abs_self _).trans
    rw [hx]
    simpa using mul_le_mul_of_nonneg_left hs (abs_nonneg P.cp⁻¹)
  have he := Real.exp_le_exp.mpr hx'
  have h₁ := Real.add_one_le_exp x
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x))
    (Real.exp_pos x).le
  rw [Real.exp_neg x, mul_inv_cancel₀ (Real.exp_pos x).ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self x) (Real.exp_pos x).le
  have h₄ := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  change |1 - Real.exp x| ≤ _
  rw [mul_assoc, ← hx]
  apply abs_le.mpr
  constructor <;> linarith [neg_le_abs x, abs_nonneg x,
    mul_nonneg (Real.exp_pos |P.cp⁻¹|).le (abs_nonneg x)]

private lemma acoustic_coefficients (P : FluidPar) :
    ∃ B ≥ (1 : ℝ), ∀ p ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ContDiffAt ℝ (⊤ : ℕ∞) (soundShift P) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (gain P) p ∧
      |(P.sound p)⁻¹| ≤ B ∧ |P.sound p| ≤ B ∧
      |gain P p| ≤ B ∧ |deriv (gain P) p| ≤ B := by
  have hc : ∀ p : ℝ, 0 < p → ContDiffAt ℝ (⊤ : ℕ∞) (P.sound) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (soundShift P) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (gain P) p := by
    intro p hp
    have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x) p := contDiffAt_id
    have hr : ∀ r : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ r) p := by
      intro r
      first
      | exact hi.rpow_const_of_ne hp.ne'
      | exact hi.rpow_const_of_ne (p := r) hp.ne'
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (P.sound) p :=
      contDiffAt_const.mul (hr ((P.γ + 1) / (2 * P.γ)))
    exact ⟨hs, contDiffAt_const.mul
      ((hr ((P.γ - 1) / (2 * P.γ))).sub contDiffAt_const),
      (contDiffAt_const.mul hi).div hs (sound_pos P hp).ne'⟩
  let k : ℝ → ℝ := fun p =>
    |(P.sound p)⁻¹| + |P.sound p| + |gain P p| + |deriv (gain P) p|
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (gain P) (Ioi 0) :=
    fun p hp => (hc p hp).2.2.contDiffWithinAt
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (gain P)) (Ioi 0) :=
    hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hk : ContinuousOn k (Icc (1 / 2 : ℝ) (3 / 2)) := by
    intro p hp
    have hp' : 0 < p := by linarith [hp.1]
    obtain ⟨hs, _, hg'⟩ := hc p hp'
    have h₁ := hs.continuousAt
    have h₂ := (hd.contDiffAt (isOpen_Ioi.mem_nhds hp')).continuousAt
    exact ((((h₁.inv₀ (sound_pos P hp').ne').abs.add h₁.abs).add
      hg'.continuousAt.abs).add h₂.abs).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro p hp
  have hp' : 0 < p := by linarith [hp.1]
  have h := (le_abs_self (k p)).trans (by
    simpa only [Real.norm_eq_abs] using (hB p hp).trans (le_max_right 1 B))
  unfold k at h
  refine ⟨(hc p hp').2.1, (hc p hp').2.2, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg ((P.sound p)⁻¹), abs_nonneg (P.sound p),
      abs_nonneg (gain P p), abs_nonneg (deriv (gain P) p)]

private lemma oriented_front (P : FluidPar) (F : Flow) {d : ℝ}
    (hd : d = 1 ∨ d = -1) :
    front P F d = (fun s y => d * F.u s y + soundShift P (F.p s y)) ∧
    (fun s y => -front P F (-d) s y) =
      (fun s y => d * F.u s y - soundShift P (F.p s y)) := by
  rcases hd with rfl | rfl <;> constructor <;> funext s y <;>
    norm_num [front, Flow.rp, Flow.rm, soundShift] <;> ring

private lemma oriented_equations {c d u p U S g E k : ℝ}
    (hc : 0 < c) (hd : d = 1 ∨ d = -1)
    (hk : k = 1 - E) :
    d * (U - p) + c⁻¹ * (c * g * S - c ^ 2 * E * u) +
        d * c * (d * u + c⁻¹ * p) = d * U + g * S + c * k * u ∧
    d * (U - p) - c⁻¹ * (c * g * S - c ^ 2 * E * u) -
        d * c * (d * u - c⁻¹ * p) = d * U - g * S - c * k * u := by
  subst k
  rcases hd with rfl | rfl <;> constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
private lemma riemann_points (P : FluidPar) :
    ∃ B ≥ (1 : ℝ), ∀ (F : Flow) (I : Set ℝ) (d s y : ℝ),
      F.Solves P I → s ∈ I → (d = 1 ∨ d = -1) → F.absU s y ≤ 1 / 2 →
      RiemannPoint P F d B s y := by
  obtain ⟨M, hM, hcoef⟩ := acoustic_coefficients P
  let L := (1 + Real.exp |P.cp⁻¹|) * |P.cp⁻¹|
  let B := 1 + M + M * L
  have hM₀ : 0 ≤ M := by linarith
  have hL : 0 ≤ L := by unfold L; positivity
  have hB : 1 + M ≤ B := le_add_of_nonneg_right (mul_nonneg hM₀ hL)
  have hB' : M ≤ B := by linarith
  refine ⟨B, by linarith, ?_⟩
  intro F I d s y h hs hd hu
  have hp := h.p_pos s hs y
  have hpI : F.p s y ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    unfold Flow.absU Flow.p' at hu
    constructor <;> linarith [le_abs_self (F.p s y - 1), neg_le_abs (F.p s y - 1),
      abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y),
      abs_nonneg (F.S s y)]
  have hS : |F.S s y| ≤ 1 := by
    unfold Flow.absU at hu
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  obtain ⟨hsh, hg, hi, hc, hbg, hdg⟩ := hcoef _ hpI
  obtain ⟨hrp, _, hep⟩ := pressure_regular h hs y
  have hru := (tame_regular h.isOpen h.tame_u hs y).1
  have hrs : Regular (fun r x => soundShift P (F.p r x)) s y :=
    hsh.comp (s, y) hrp
  have hrg : Regular (fun r x => gain P (F.p r x)) s y :=
    hg.comp (s, y) hrp
  have hdu : Regular (fun r x => d * F.u r x) s y :=
    (regular_const d s y).mul hru
  obtain ⟨ha, hv⟩ := oriented_front P F hd
  have hra : Regular (front P F d) s y := by
    rw [ha]
    exact hdu.add hrs
  have hrb : Regular (front P F (-d)) s y := by
    have he : front P F (-d) =
        (fun r x => -(d * F.u r x - soundShift P (F.p r x))) := by
      funext r x
      have hx := congrFun (congrFun hv r) x
      change -front P F (-d) r x = d * F.u r x - soundShift P (F.p r x) at hx
      linarith
    rw [he]
    exact (hdu.sub hrs).neg
  have hpt := (sound_shift_deriv P hp).comp s (regular_time hrp)
  have hpy := (sound_shift_deriv P hp).comp y (regular_space hrp)
  have hut := (regular_time hru).const_mul d
  have huy := (regular_space hru).const_mul d
  let c := P.sound (F.p s y)
  let v : WaveFn := fun r x => -front P F (-d) r x
  have hat : dt (front P F d) s y = d * dt F.u s y + c⁻¹ * dt F.p s y := by
    rw [ha]
    exact (hut.add hpt).deriv
  have hay : dy (front P F d) s y = d * dy F.u s y + c⁻¹ * dy F.p s y := by
    rw [ha]
    exact (huy.add hpy).deriv
  have hvt : dt v s y = d * dt F.u s y - c⁻¹ * dt F.p s y := by
    unfold v
    rw [hv]
    exact (hut.sub hpt).deriv
  have hvy : dy v s y = d * dy F.u s y - c⁻¹ * dy F.p s y := by
    unfold v
    rw [hv]
    exact (huy.sub hpy).deriv
  have hchat : P.chat (front P F d s y - -front P F (-d) s y) = c := by
    have hx : front P F d s y - -front P F (-d) s y =
        2 * soundShift P (F.p s y) := by
      have h₁ := congrFun (congrFun ha s) y
      have h₂ := congrFun (congrFun hv s) y
      change front P F d s y = d * F.u s y + soundShift P (F.p s y) at h₁
      change -front P F (-d) s y = d * F.u s y - soundShift P (F.p s y) at h₂
      linarith
    rw [hx]
    exact chat_shift P hp
  have hdabs : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  obtain ⟨hpg, hug, _⟩ := component_gradients P F s y
  rw [← hep] at hpg
  have hj := gradSize_nonneg P F s y
  have hx : |d * dy F.u s y| ≤ 1 * gradSize P F s y := by
    rw [abs_mul, hdabs, one_mul, one_mul]
    exact hug
  have hy : |c⁻¹ * dy F.p s y| ≤ M * gradSize P F s y := by
    rw [abs_mul]
    exact mul_le_mul hi hpg (abs_nonneg _) hM₀
  have hgy : dy (fun r x => gain P (F.p r x)) s y =
      deriv (gain P) (F.p s y) * dy F.p s y :=
    ((hg.differentiableAt (by simp)).hasDerivAt.comp y (regular_space hrp)).deriv
  refine {
    a := hra
    b := hrb
    g := hrg
    ay := ?_
    by' := ?_
    bg := hbg.trans hB'
    gy := ?_
    eq := ?_
  }
  · rw [hay]
    exact enlarge_control (add_control hx hy) hB hj
  · change |dy v s y| ≤ _
    rw [hvy]
    exact enlarge_control (sub_control hx hy) hB hj
  · rw [hgy, abs_mul]
    exact mul_le_mul (hdg.trans hB') hpg (abs_nonneg _) (by linarith)
  · let E := Real.exp (-(F.S s y / P.cp))
    refine ⟨c * (1 - E) * dy F.u s y, ?_, ?_⟩
    · have he : |1 - E| ≤ L * |F.S s y| := exponential_error P hS
      have hb : |c * (1 - E)| ≤ M * L * |F.S s y| :=
        const_control hc he
      rw [abs_mul]
      have hml : M * L ≤ B := by unfold B; linarith
      calc
        _ ≤ M * L * |F.S s y| * |dy F.u s y| :=
          mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = M * L * (|F.S s y| * |dy F.u s y|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hml (by positivity)
    · have hu' : dt F.u s y = dy (uFlux P F) s y - dy F.p s y := by
        have he : dt F.u s y + dy F.p s y = dy (uFlux P F) s y := h.eq_u s hs y
        linarith
      have hc₀ : 0 < c := sound_pos P hp
      have hg' : c * gain P (F.p s y) = (P.γ - 1) * F.p s y := by
        change c * ((P.γ - 1) * F.p s y / c) = _
        field_simp
      have hp' : dt F.p s y =
          c * gain P (F.p s y) * dt F.S s y - c ^ 2 * E * dy F.u s y := by
        rw [hg']
        exact pressure_equation h hs y
      change dt (front P F d) s y + d * _ * dy (front P F d) s y = _ ∧
        dt v s y - d * _ * dy v s y = _
      rw [hchat, hat, hay, hvt, hvy, hu', hp']
      exact oriented_equations hc₀ hd rfl

set_option maxHeartbeats 2000000 in
private lemma entropy_mixed {ρ a v : ℝ} {η : WaveFn}
    (hη : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry η)
      (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ))
    (ha : a ∈ Ioo (-ρ) ρ) (hv : v ∈ Ioo (-ρ) ρ) :
    dy (dt η) a v = dt (dy η) a v := by
  let E := Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ
  let G := fderiv ℝ (Function.uncurry η)
  have ho : IsOpen E := isOpen_Ioo.prod isOpen_Ioo
  have hn : E ∈ 𝓝 (a, v) := ho.mem_nhds ⟨ha, hv⟩
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G E :=
    hη.fderiv_of_isOpen ho (by simp)
  have hd := ((hG.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have ht : dt η a =ᶠ[𝓝 v] fun r => G (a, r) (1, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with r hr
    have h : Regular η a r :=
      hη.contDiffAt (ho.mem_nhds (show (a, r) ∈ E from ⟨ha, hr⟩))
    exact (regular_axes h).1
  have hy : (fun r => dy η r v) =ᶠ[𝓝 a] fun r => G (r, v) (0, 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with r hr
    have h : Regular η r v :=
      hη.contDiffAt (ho.mem_nhds (show (r, v) ∈ E from ⟨hr, hv⟩))
    exact (regular_axes h).2
  have hp : HasDerivAt (fun r : ℝ => (r, v)) ((1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a v)
  have hq : HasDerivAt (fun r : ℝ => (a, r)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v a).prodMk (hasDerivAt_id' v)
  have h₁ : deriv (fun r => G (a, r) (1, 0)) v =
      fderiv ℝ G (a, v) (0, 1) (1, 0) := by
    have h := (hd.comp_hasDerivAt v hq).clm_apply
      (hasDerivAt_const v ((1 : ℝ), (0 : ℝ)))
    simpa only [Function.comp_apply, map_zero, add_zero, zero_add] using h.deriv
  have h₂ : deriv (fun r => G (r, v) (0, 1)) a =
      fderiv ℝ G (a, v) (1, 0) (0, 1) := by
    have h := (hd.comp_hasDerivAt a hp).clm_apply
      (hasDerivAt_const a ((0 : ℝ), (1 : ℝ)))
    simpa only [Function.comp_apply, map_zero, add_zero, zero_add] using h.deriv
  have hsym : IsSymmSndFDerivAt ℝ (Function.uncurry η) (a, v) :=
    (hη.contDiffAt hn).isSymmSndFDerivAt (by simp)
  change deriv (dt η a) v = deriv (fun r => dy η r v) a
  rw [ht.deriv_eq, hy.deriv_eq, h₁, h₂]
  exact hsym (0, 1) (1, 0)

private lemma entropy_partial_bounds {P : FluidPar} {ρ A : ℝ} {η ξ : WaveFn}
    (hη : IsPlusEntropy P 2 ρ A η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r|)
    {a v : ℝ} (ha : a ∈ Ioo (-ρ) ρ) (hv : v ∈ Ioo (-ρ) ρ) :
    let H := 2 + |A| * (1 + 2 * ρ)
    |dt η a v| ≤ H * |a| ∧ |dy η a v| ≤ H * |a| ∧
    |dt (dt η) a v| ≤ H ∧ |dy (dt η) a v| ≤ H ∧
    |dt (dy η) a v| ≤ H ∧ |dy (dy η) a v| ≤ H := by
  have ha' := (abs_lt.mpr ha).le
  have hv' := (abs_lt.mpr hv).le
  have hρ := (abs_nonneg a).trans ha'
  have hA : A ≤ 2 + |A| * (1 + 2 * ρ) := by
    nlinarith [le_abs_self A, mul_nonneg (abs_nonneg A) hρ]
  obtain ⟨hm, hp⟩ := hder a ha v hv
  obtain ⟨h₁, h₂, h₃⟩ := hη.second a ha v hv
  norm_num at h₁ h₂ h₃
  have hb : A * (|a| + |v|) ≤ |A| * (2 * ρ) :=
    mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
  have h₄ : |dt (dt η) a v| ≤ 2 + |A| * (1 + 2 * ρ) := by
    change |deriv (fun x => deriv (fun x' => η x' v) x) a| ≤ _
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2, abs_nonneg A]
  have h₅ : |dt (dy η) a v| ≤ 2 + |A| * (1 + 2 * ρ) := by
    change |deriv (fun x => deriv (η x) v) a| ≤ _
    linarith [abs_nonneg A]
  have h₆ : |dy (dy η) a v| ≤ 2 + |A| * (1 + 2 * ρ) := by
    change |deriv (deriv (η a)) v| ≤ _
    linarith [abs_nonneg A]
  refine ⟨enlarge_control hp hA (abs_nonneg _), ?_, h₄, ?_, h₅, h₆⟩
  · apply hm.trans
    rw [← sq_abs a, pow_two, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh := mul_le_mul (le_abs_self A) ha' (abs_nonneg a) (abs_nonneg A)
    nlinarith [abs_nonneg A, mul_nonneg (abs_nonneg A) hρ]
  · rw [entropy_mixed hη.smooth_η ha hv]
    exact h₅

private lemma acoustic_identity {m n d c at' vt ay vy U S g E : ℝ}
    (ha : at' + d * c * ay = d * U + g * S + E)
    (hv : vt - d * c * vy = d * U - g * S - E) :
    m * at' + n * vt + d * (c * m * ay + -(c * n) * vy) -
      d * (m + n) * U - g * (m - n) * S = (m - n) * E := by
  linear_combination m * ha + n * hv

set_option maxHeartbeats 1000000 in
private lemma acoustic_points (P : FluidPar) {ρ A : ℝ}
    (hρ : 0 < ρ) {η ξ : WaveFn} (hη : IsPlusEntropy P 2 ρ A η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ A * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ A * |r|) :
    ∃ K ≥ (1 : ℝ), ∀ (F : Flow) (I : Set ℝ) (d s y : ℝ),
      F.Solves P I → s ∈ I → (d = 1 ∨ d = -1) → F.absU s y ≤ 1 / 2 →
      front P F d s y ∈ Ioo (-ρ) ρ → -front P F (-d) s y ∈ Ioo (-ρ) ρ →
      (|F.rp P s y| + |F.rm P s y|) * |F.S s y| * |dy F.u s y| ≤ cost P F s y →
      AcousticPoint P F η ξ d K s y := by
  obtain ⟨B, hB, hR⟩ := riemann_points P
  let H := 2 + |A| * (1 + 2 * ρ)
  let D := H * B + H * B
  let K := 1 + (H + H) + B * (H + H) + B * (H + H) * ρ +
    (D + D) + (B * ((H + H) * ρ) + B * (D + D)) + D + (H + H) * B
  have hH : 0 ≤ H := by unfold H; positivity
  have hB₀ : 0 ≤ B := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hn₁ : 0 ≤ B * (H + H) := by positivity
  have hn₂ : 0 ≤ B * (H + H) * ρ := by positivity
  have hn₃ : 0 ≤ B * ((H + H) * ρ) + B * (D + D) := by positivity
  have hn₄ : 0 ≤ (H + H) * B := by positivity
  have hK : 1 ≤ K := by unfold K; linarith
  have hK₁ : H + H ≤ K := by unfold K; linarith
  have hK₂ : B * (H + H) ≤ K := by unfold K; linarith
  have hK₃ : B * (H + H) * ρ ≤ K := by unfold K; linarith
  have hK₄ : D + D ≤ K := by unfold K; linarith
  have hK₅ : B * ((H + H) * ρ) + B * (D + D) ≤ K := by unfold K; linarith
  have hK₆ : D ≤ K := by linarith
  have hK₇ : (H + H) * B ≤ K := by unfold K; linarith
  refine ⟨K, hK, ?_⟩
  intro F I d s y h hs hd hu ha hv hprod
  have hr := hR F I d s y h hs hd hu
  let a := front P F d
  let v : WaveFn := fun r x => -front P F (-d) r x
  let m := composeWave (dt η) a v
  let n := composeWave (dy η) a v
  let g : WaveFn := fun r x => gain P (F.p r x)
  have hvreg : Regular v s y := hr.b.neg
  have hareg : Regular a s y := hr.a
  have hn : Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ∈ 𝓝 (a s y, v s y) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ha, hv⟩
  have hη' : Regular η (a s y) (v s y) := hη.smooth_η.contDiffAt hn
  have hξ' : Regular ξ (a s y) (v s y) := hη.smooth_ξ.contDiffAt hn
  obtain ⟨hmp, hnp⟩ := open_partials (isOpen_Ioo.prod isOpen_Ioo) hη.smooth_η
  have hmreg : Regular (dt η) (a s y) (v s y) := hmp.contDiffAt hn
  have hnreg : Regular (dy η) (a s y) (v s y) := hnp.contDiffAt hn
  have hm : Regular m s y := regular_compose hmreg hareg hvreg
  have hn' : Regular n s y := regular_compose hnreg hareg hvreg
  have hg : Regular g s y := hr.g
  have hq := compose_derivs hη' hareg hvreg
  have hx := compose_derivs hξ' hareg hvreg
  have hmd := (compose_derivs hmreg hareg hvreg).2
  have hnd := (compose_derivs hnreg hareg hvreg).2
  obtain ⟨hmb, hnb, hpp, hpm, hmp', hmm⟩ :=
    entropy_partial_bounds hη hder ha hv
  have hmb' : |m s y| ≤ H * |a s y| := hmb
  have hnb' : |n s y| ≤ H * |a s y| := hnb
  have hay : |dy a s y| ≤ B * gradSize P F s y := hr.ay
  have hvy : |dy v s y| ≤ B * gradSize P F s y := hr.by'
  have hm' : |dy m s y| ≤ D * gradSize P F s y := by
    unfold m
    rw [hmd]
    exact add_control (const_control hpp hay) (const_control hpm hvy)
  have hn'' : |dy n s y| ≤ D * gradSize P F s y := by
    unfold n
    rw [hnd]
    exact add_control (const_control hmp' hay) (const_control hmm hvy)
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hj := gradSize_nonneg P F s y
  have har : |a s y| ≤ ρ := (abs_lt.mpr ha).le
  have hmn := sub_control hmb' hnb'
  have hmn' : |m s y - n s y| ≤ (H + H) * ρ :=
    hmn.trans (mul_le_mul_of_nonneg_left har (by positivity))
  have hg' : |g s y| ≤ B := hr.bg
  have hgy : |dy g s y| ≤ B * gradSize P F s y := hr.gy
  have hu' : dy (coeffU P F η d) s y = d * (dy m s y + dy n s y) :=
    (((regular_space hm).add (regular_space hn')).const_mul d).deriv
  have hs' : dy (coeffS P F η d) s y =
      dy g s y * (m s y - n s y) + g s y * (dy m s y - dy n s y) :=
    ((regular_space hg).mul ((regular_space hm).sub (regular_space hn'))).deriv
  refine {
    q := regular_compose hη' hareg hvreg
    v := (regular_const d s y).mul (regular_compose hξ' hareg hvreg)
    x := (regular_const d s y).mul (hm.add hn')
    z := hg.mul (hm.sub hn')
    a := hr.a
    b := hr.b
    bx := ?_
    bz := ?_
    bz₀ := ?_
    dx := ?_
    dz := ?_
    dq := ?_
    eq := ?_
  }
  · change |d * (m s y + n s y)| ≤ K * |a s y|
    rw [abs_mul, hd', one_mul]
    exact enlarge_control (add_control hmb' hnb') hK₁ (abs_nonneg _)
  · exact enlarge_control (const_control hg' hmn) hK₂ (abs_nonneg _)
  · exact (const_control hg' hmn).trans
      ((mul_le_mul_of_nonneg_left har hn₁).trans hK₃)
  · rw [hu', abs_mul, hd', one_mul]
    exact enlarge_control (add_control hm' hn'') hK₄ hj
  · rw [hs']
    have h₁ : |dy g s y * (m s y - n s y)| ≤
        B * ((H + H) * ρ) * gradSize P F s y := by
      rw [abs_mul]
      exact (mul_le_mul hgy hmn' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact enlarge_control (add_control h₁
      (const_control hg' (sub_control hm' hn''))) hK₅ hj
  · change |dy (composeWave η a v) s y| ≤ K * (|a s y| * gradSize P F s y)
    rw [hq.2]
    exact enlarge_control (add_control (mul_control hmb' hay)
      (mul_control hnb' hvy)) hK₆ (by positivity)
  · obtain ⟨E, hE, he₁, he₂⟩ := hr.eq
    have hp : dt ξ (a s y) (v s y) =
        P.chat (a s y - v s y) * m s y := hη.flux_p _ ha _ hv
    have hmflux : dy ξ (a s y) (v s y) =
        -(P.chat (a s y - v s y) * n s y) := hη.flux_m _ ha _ hv
    have hdv : dy (acousticV P F ξ d) s y =
        d * dy (composeWave ξ a v) s y :=
      ((regular_space (regular_compose hξ' hareg hvreg)).const_mul d).deriv
    have hid : dt (acousticQ P F η d) s y + dy (acousticV P F ξ d) s y -
        coeffU P F η d s y * dy (uFlux P F) s y -
        coeffS P F η d s y * dt F.S s y = (m s y - n s y) * E := by
      change dt (composeWave η a v) s y + dy (acousticV P F ξ d) s y -
        d * (m s y + n s y) * dy (uFlux P F) s y -
        g s y * (m s y - n s y) * dt F.S s y = _
      rw [hq.1, hdv, hx.2, hp, hmflux]
      exact acoustic_identity he₁ he₂
    rw [hid]
    have haf : |a s y| ≤ |F.rp P s y| + |F.rm P s y| := by
      unfold a front
      split
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · rw [abs_neg]
        exact le_add_of_nonneg_left (abs_nonneg _)
    have hcost : |a s y| * (|F.S s y| * |dy F.u s y|) ≤ cost P F s y := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haf (abs_nonneg _)) (abs_nonneg _)).trans hprod
    exact (mul_control hmn hE).trans
      (mul_le_mul hK₇ hcost (by positivity) (by linarith))

private noncomputable def stationaryCoeff (e : ℝ) (w : WaveFn) (s y : ℝ) : ℝ :=
  2 * e * w s y

private noncomputable def correctedFlux (P : FluidPar) (F : Flow) (η ξ : WaveFn)
    (d e : ℝ) (s y : ℝ) : ℝ :=
  acousticV P F ξ d s y -
    (coeffU P F η d s y * uFlux P F s y +
      (coeffS P F η d s y + stationaryCoeff e F.S s y) * heatFlux P F s y +
      stationaryCoeff e F.w₁ s y * shearFlux P F.w₁ F.R₁ s y +
      stationaryCoeff e F.w₂ s y * shearFlux P F.w₂ F.R₂ s y)

private lemma square_chain {q S w v : ℝ → ℝ} {q' S' w' v' x : ℝ}
    (e : ℝ) (hq : HasDerivAt q q' x) (hS : HasDerivAt S S' x)
    (hw : HasDerivAt w w' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun r => q r + e * (S r ^ 2 + w r ^ 2 + v r ^ 2))
      (q' + 2 * e * S x * S' + 2 * e * w x * w' + 2 * e * v x * v') x := by
  have h := hq.add ((((hS.pow 2).add (hw.pow 2)).add (hv.pow 2)).const_mul e)
  convert h using 1 <;> first | rfl | norm_num <;> ring

private lemma four_products {x z w v j k l m A B r q : ℝ}
    (hx : |x| ≤ A * r) (hz : |z| ≤ A * r)
    (hw : |w| ≤ A * r) (hv : |v| ≤ A * r)
    (hj : |j| ≤ B * q) (hk : |k| ≤ B * q)
    (hl : |l| ≤ B * q) (hm : |m| ≤ B * q) :
    |x * j + z * k + w * l + v * m| ≤ 4 * (A * B) * (r * q) := by
  have h := add_control (add_control (add_control (mul_control hx hj)
    (mul_control hz hk)) (mul_control hw hl)) (mul_control hv hm)
  exact h.trans_eq (by ring)

private lemma stationary_size (F : Flow) {e : ℝ} (he : e = 0 ∨ e = 1)
    (a s y : ℝ) :
    let w := Real.sqrt (a ^ 2 + e * stationary F s y)
    |a| ≤ w ∧ |stationaryCoeff e F.S s y| ≤ 2 * w ∧
    |stationaryCoeff e F.w₁ s y| ≤ 2 * w ∧ |stationaryCoeff e F.w₂ s y| ≤ 2 * w := by
  have hz : 0 ≤ stationary F s y := by unfold stationary; positivity
  have ha : |a| ≤ Real.sqrt (a ^ 2 + e * stationary F s y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (by rcases he with rfl | rfl <;> positivity)
  refine ⟨ha, ?_⟩
  rcases he with rfl | rfl
  · simp [stationaryCoeff, Real.sqrt_nonneg]
  · have h : ∀ x : ℝ, x ^ 2 ≤ stationary F s y →
        |2 * 1 * x| ≤ 2 * Real.sqrt (a ^ 2 + 1 * stationary F s y) := by
      intro x hx
      rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      linarith [sq_nonneg a]
    refine ⟨h _ ?_, h _ ?_, h _ ?_⟩ <;> unfold stationary <;>
      linarith [sq_nonneg (F.S s y), sq_nonneg (F.w₁ s y), sq_nonneg (F.w₂ s y)]

private lemma stationary_coeff_deriv {e s y j : ℝ} {w : WaveFn}
    (he : e = 0 ∨ e = 1) (hw : Regular w s y) (hb : |dy w s y| ≤ j) :
    Regular (stationaryCoeff e w) s y ∧
    |dy (stationaryCoeff e w) s y| ≤ 2 * j := by
  refine ⟨(regular_const (2 * e) s y).mul hw, ?_⟩
  have hd : dy (stationaryCoeff e w) s y = 2 * e * dy w s y :=
    ((regular_space hw).const_mul (2 * e)).deriv
  rw [hd, abs_mul]
  exact mul_le_mul (by rcases he with rfl | rfl <;> norm_num) hb
    (abs_nonneg _) (by norm_num)

private lemma residual_identity
    (qt vy x z a b c xt zt at' bt ct j k l m jy ky ly my S' w' v' src : ℝ)
    (hS : S' = ky + src) (hw : w' = ly) (hv : v' = my) :
    qt + a * S' + b * w' + c * v' +
      (vy - (xt * j + x * jy + ((zt + at') * k + (z + a) * ky) +
        (bt * l + b * ly) + (ct * m + c * my))) =
      (qt + vy - x * jy - z * S') + (z + a) * src -
        (xt * j + (zt + at') * k + bt * l + ct * m) := by
  rw [hS, hw, hv]
  ring

private lemma acoustic_continuity {P : FluidPar} {F : Flow} {η ξ : WaveFn}
    {d K s y : ℝ} (hd : d = 1 ∨ d = -1)
    (ha : AcousticPoint P F η ξ d K s y)
    (hv : ViscousPoint P F s y) :
    Regular (meeting P F) s y := by
  have h : Regular (F.rp P) s y ∧ Regular (F.rm P) s y := by
    have hp : front P F 1 = F.rp P := by
      funext r x
      simp [front]
    have hm : (fun r x => -front P F (-1) r x) = F.rm P := by
      funext r x
      norm_num [front]
    have hr : Regular (front P F 1) s y ∧ Regular (front P F (-1)) s y := by
      have h₁ := ha.a
      have h₂ := ha.b
      rcases hd with rfl | rfl
      · exact ⟨h₁, h₂⟩
      · rw [neg_neg] at h₂
        exact ⟨h₂, h₁⟩
    rw [← hp, ← hm]
    exact ⟨hr.1, hr.2.neg⟩
  exact ((hv.S.pow 2).mul ((h.1.pow 2).add (h.2.pow 2))).add
    ((h.1.pow 2).mul (h.2.pow 2))

private lemma entropy_regular {P : FluidPar} {F : Flow} {η ξ : WaveFn}
    {d e K s y : ℝ} (ha : AcousticPoint P F η ξ d K s y)
    (hv : ViscousPoint P F s y) :
    Regular (entropyQ P F η d e) s y ∧ Regular (target P F d e) s y ∧
    Regular (correctedFlux P F η ξ d e) s y := by
  have hz : Regular (stationary F) s y :=
    ((hv.S.pow 2).add (hv.w₁.pow 2)).add (hv.w₂.pow 2)
  have hk := regular_const e s y
  have h₂ := regular_const (2 * e) s y
  have hS : Regular (stationaryCoeff e F.S) s y := h₂.mul hv.S
  have hw : Regular (stationaryCoeff e F.w₁) s y := h₂.mul hv.w₁
  have hu : Regular (stationaryCoeff e F.w₂) s y := h₂.mul hv.w₂
  exact ⟨ha.q.add (hk.mul hz), (ha.a.pow 2).add (hk.mul hz),
    ha.v.sub ((((ha.x.mul hv.ju).add ((ha.z.add hS).mul hv.js)).add
      (hw.mul hv.j₁)).add (hu.mul hv.j₂))⟩

private noncomputable def fullBound (P : FluidPar) (C K : ℝ) : ℝ :=
  K + (K + 2) * C + 4 * ((K + 2) * viscBound P) + 6

set_option maxHeartbeats 1000000 in
private lemma full_estimates {P : FluidPar} {F : Flow} {η ξ : WaveFn}
    {C K d e s y : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (he : e = 0 ∨ e = 1) (hu : F.absU s y ≤ 1 / 2)
    (hsrc : |F.src s y| ≤ C * diss F s y)
    (ha : AcousticPoint P F η ξ d K s y) (hv : ViscousPoint P F s y) :
    residual (entropyQ P F η d e) (correctedFlux P F η ξ d e) s y ≤
      fullBound P C K * cost P F s y ∧
    |correctedFlux P F η ξ d e s y - acousticV P F ξ d s y| +
      |dy (entropyQ P F η d e) s y| ≤
      fullBound P C K * (Real.sqrt (target P F d e s y) * gradSize P F s y) := by
  let q := acousticQ P F η d
  let V := acousticV P F ξ d
  let X := coeffU P F η d
  let Z := coeffS P F η d
  let a := stationaryCoeff e F.S
  let b := stationaryCoeff e F.w₁
  let c := stationaryCoeff e F.w₂
  let j := uFlux P F
  let k := heatFlux P F
  let l := shearFlux P F.w₁ F.R₁
  let m := shearFlux P F.w₂ F.R₂
  let W := Real.sqrt (target P F d e s y)
  let J := gradSize P F s y
  let R := cost P F s y
  let L := viscBound P
  have hK₀ : 0 ≤ K := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hL : 0 ≤ L := by unfold L viscBound; positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := gradSize_nonneg P F s y
  have hR : 0 ≤ R := cost_nonneg P F s y
  have hJJ : J * J = R := gradSize_sq P F s y
  have hSR : |F.src s y| ≤ C * R :=
    hsrc.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (meeting_nonneg P F s y)) hC₀)
  obtain ⟨_, _, hS, hw, hv', _⟩ := component_gradients P F s y
  obtain ⟨hra, hda⟩ := stationary_coeff_deriv he hv.S hS
  obtain ⟨hrb, hdb⟩ := stationary_coeff_deriv he hv.w₁ hw
  obtain ⟨hrc, hdc⟩ := stationary_coeff_deriv he hv.w₂ hv'
  obtain ⟨haf, hab, hbb, hcb⟩ := stationary_size F he (front P F d s y) s y
  have hX : |X s y| ≤ K * W := ha.bx.trans (mul_le_mul_of_nonneg_left haf hK₀)
  have hZ : |Z s y| ≤ K * W := ha.bz.trans (mul_le_mul_of_nonneg_left haf hK₀)
  have hXa : |X s y| ≤ (K + 2) * W := enlarge_control hX (by linarith) hW
  have hZa : |Z s y + a s y| ≤ (K + 2) * W := add_control hZ hab
  have hB : |b s y| ≤ (K + 2) * W := enlarge_control hbb (by linarith) hW
  have hD : |c s y| ≤ (K + 2) * W := enlarge_control hcb (by linarith) hW
  have hXa' : |dy X s y| ≤ (K + 2) * J := enlarge_control ha.dx (by linarith) hJ
  have hZa' : |dy Z s y + dy a s y| ≤ (K + 2) * J := add_control ha.dz hda
  have hB' : |dy b s y| ≤ (K + 2) * J := enlarge_control hdb (by linarith) hJ
  have hD' : |dy c s y| ≤ (K + 2) * J := enlarge_control hdc (by linarith) hJ
  have hval : |X s y * j s y + (Z s y + a s y) * k s y +
      b s y * l s y + c s y * m s y| ≤ 4 * ((K + 2) * L) * (W * J) :=
    four_products hXa hZa hB hD hv.bu hv.bs hv.b₁ hv.b₂
  have hgrad : |dy X s y * j s y + (dy Z s y + dy a s y) * k s y +
      dy b s y * l s y + dy c s y * m s y| ≤ 4 * ((K + 2) * L) * R := by
    rw [← hJJ]
    exact four_products hXa' hZa' hB' hD' hv.bu hv.bs hv.b₁ hv.b₂
  have hS₀ : |F.S s y| ≤ 1 := by
    unfold Flow.absU at hu
    linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  have ha₀ : |a s y| ≤ 2 := by
    change |2 * e * F.S s y| ≤ 2
    rw [abs_mul]
    simpa using mul_le_mul (show |2 * e| ≤ 2 by
      rcases he with rfl | rfl <;> norm_num) hS₀ (abs_nonneg _) (by norm_num)
  have hZa₀ : |Z s y + a s y| ≤ K + 2 :=
    (abs_add_le _ _).trans (add_le_add ha.bz₀ ha₀)
  have hsource : |(Z s y + a s y) * F.src s y| ≤ (K + 2) * C * R :=
    const_control hZa₀ hSR
  have hqt : dt (entropyQ P F η d e) s y =
      dt q s y + a s y * dt F.S s y + b s y * dt F.w₁ s y +
        c s y * dt F.w₂ s y :=
    (square_chain e (regular_time ha.q) (regular_time hv.S)
      (regular_time hv.w₁) (regular_time hv.w₂)).deriv
  have hqy : dy (entropyQ P F η d e) s y =
      dy q s y + a s y * dy F.S s y + b s y * dy F.w₁ s y +
        c s y * dy F.w₂ s y :=
    (square_chain e (regular_space ha.q) (regular_space hv.S)
      (regular_space hv.w₁) (regular_space hv.w₂)).deriv
  have hfy : dy (correctedFlux P F η ξ d e) s y =
      dy V s y - (dy X s y * j s y + X s y * dy j s y +
        ((dy Z s y + dy a s y) * k s y + (Z s y + a s y) * dy k s y) +
        (dy b s y * l s y + b s y * dy l s y) +
        (dy c s y * m s y + c s y * dy m s y)) :=
    ((regular_space ha.v).sub
      (((((regular_space ha.x).mul (regular_space hv.ju)).add
        (((regular_space ha.z).add (regular_space hra)).mul (regular_space hv.js))).add
        ((regular_space hrb).mul (regular_space hv.j₁))).add
        ((regular_space hrc).mul (regular_space hv.j₂)))).deriv
  constructor
  · unfold residual
    rw [hqt, hfy]
    have hid := residual_identity (dt q s y) (dy V s y) (X s y) (Z s y)
      (a s y) (b s y) (c s y) (dy X s y) (dy Z s y) (dy a s y) (dy b s y)
      (dy c s y) (j s y) (k s y) (l s y) (m s y) (dy j s y) (dy k s y)
      (dy l s y) (dy m s y) (dt F.S s y) (dt F.w₁ s y) (dt F.w₂ s y)
      (F.src s y) hv.eqS hv.eq₁ hv.eq₂
    rw [hid]
    have hbase : |dt q s y + dy V s y - X s y * dy j s y -
        Z s y * dt F.S s y| ≤ K * R := ha.eq
    apply (sub_control (add_control hbase hsource) hgrad).trans
    apply mul_le_mul_of_nonneg_right _ hR
    unfold fullBound L
    linarith
  · have hflux : |correctedFlux P F η ξ d e s y - acousticV P F ξ d s y| ≤
        4 * ((K + 2) * L) * (W * J) := by
      change |V s y - (X s y * j s y + (Z s y + a s y) * k s y +
        b s y * l s y + c s y * m s y) - V s y| ≤ _
      rw [sub_right_comm, sub_self, zero_sub, abs_neg]
      exact hval
    have hdq : |dy q s y| ≤ K * (W * J) :=
      ha.dq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right haf hJ) hK₀)
    have hsg : |dy F.S s y| ≤ 1 * J := by simpa only [one_mul] using hS
    have hwg : |dy F.w₁ s y| ≤ 1 * J := by simpa only [one_mul] using hw
    have hvg : |dy F.w₂ s y| ≤ 1 * J := by simpa only [one_mul] using hv'
    have hdy : |dy (entropyQ P F η d e) s y| ≤ (K + 6) * (W * J) := by
      rw [hqy]
      have h' := add_control (add_control (add_control hdq (mul_control hab hsg))
        (mul_control hbb hwg)) (mul_control hcb hvg)
      exact h'.trans_eq (by ring)
    apply (add_le_add hflux hdy).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hW hJ)
    unfold fullBound L
    linarith [mul_nonneg (by linarith : 0 ≤ K + 2) hC₀]

/-- The density of the dissipation and of the errors. -/
noncomputable def energyDiss (F : Flow) (s y : ℝ) : ℝ :=
  (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) ^ 2 + F.absDR 1 s y ^ 2

/-- The density of the meetings of different waves. -/
noncomputable def energyMeet (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) + F.rp P s y ^ 2 * F.rm P s y ^ 2

/-- The density of all losses of the fluid. -/
noncomputable def energyCost (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  energyDiss F s y + energyMeet P F s y

/-- The density `q` moves with the speed `v`, up to a small flux and up to the losses. -/
structure WaveLaw (P : FluidPar) (F : Flow) (A v : ℝ) (q f : ℝ → ℝ → ℝ) : Prop where
  reg_q : ∀ s ≥ A, ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry q) (s, y)
  reg_f : ∀ s ≥ A, ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (s, y)
  source : ∃ H ≥ (0 : ℝ), ∀ s ≥ A, ∀ y, |dt q s y + dy f s y| ≤ H * energyCost P F s y
  flux : ∀ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∃ A' ≥ A, ∀ s ≥ A', ∀ y,
    |f s y - v * q s y| ≤ δ * F.absU s y ^ 2 + K * energyCost P F s y
  size : ∃ M ≥ (0 : ℝ), ∀ s ≥ A, ∀ y, 0 ≤ q s y ∧ q s y ≤ M * F.absU s y ^ 2

private lemma energyCost_eq (P : FluidPar) (F : Flow) (s y : ℝ) :
    energyCost P F s y = cost P F s y := rfl

private lemma shift_lower (P : FluidPar) :
    ∃ M > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ p : ℝ, |p - 1| ≤ ε → |p - 1| ≤ M * |soundShift P p| := by
  have hd := sound_shift_deriv P one_pos
  have hc : 0 < (P.sound 1)⁻¹ := inv_pos.mpr (sound_pos P one_pos)
  generalize (P.sound 1)⁻¹ = c at hd hc
  have hz : soundShift P 1 = 0 := by simp [soundShift]
  have hs : ∀ᶠ p in 𝓝[≠] (1 : ℝ), c / 2 < slope (soundShift P) 1 p :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hs
  obtain ⟨ε, hε, h⟩ := hs
  refine ⟨2 / c, by positivity, ε / 2, by positivity, ?_⟩
  intro p hp
  by_cases he : p = 1
  · rw [he, sub_self, abs_zero]
    positivity
  have hsl := h (show dist p 1 < ε by rw [Real.dist_eq]; linarith) (show p ∈ ({1}ᶜ : Set ℝ) from he)
  rw [slope_def_field, hz, sub_zero] at hsl
  have hsl' := hsl.trans_le (le_abs_self _)
  have hp₀ : 0 < |p - 1| := abs_pos.mpr (sub_ne_zero.mpr he)
  rw [abs_div, lt_div_iff₀ hp₀] at hsl'
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

private lemma late_absU {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ T, ∀ s ≥ A, ∀ y, F.absU s y ≤ ε := by
  obtain ⟨T₀, hT₀, h⟩ := late_small (C := max C 1) (le_max_right _ _) hε
  refine ⟨max T T₀, le_max_left _ _, ?_⟩
  intro s hs y
  have hsT : s ≥ T := (le_max_left _ _).trans hs
  have hs₀ : 0 < s := lt_of_lt_of_le one_pos (hF.one_le.trans hsT)
  have hj : 0 ≤ Jst s y := by
    apply le_trans _ (hF.J_le s hsT y)
    unfold Flow.absDU Flow.absDR
    positivity
  have h₁ := hF.size s hsT y
  have h₂ := h s ((le_max_right _ _).trans hs)
  have h₃ : C * s ^ (-(1 / 4) : ℝ) ≤ max C 1 * s ^ (-(1 / 4) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  linarith

private lemma young_flux {H G δ U W R : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hR : 0 ≤ R) (hW : W ≤ G ^ 2 * U ^ 2) :
    H * (Real.sqrt W * Real.sqrt R) ≤ δ * U ^ 2 + (H * G) ^ 2 / (4 * δ) * R := by
  have h₁ : Real.sqrt W ≤ G * U := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow]; exact hW⟩
  have h₂ : H * (Real.sqrt W * Real.sqrt R) ≤ H * (G * U * Real.sqrt R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)) hH
  refine h₂.trans ?_
  have hz := Real.sq_sqrt hR
  generalize Real.sqrt R = z at hz
  rw [← hz]
  have hid : δ * U ^ 2 + (H * G) ^ 2 / (4 * δ) * z ^ 2 - H * (G * U * z) =
      (2 * δ * U - H * G * z) ^ 2 / (4 * δ) := by
    field_simp
    ring
  have : 0 ≤ (2 * δ * U - H * G * z) ^ 2 / (4 * δ) := by positivity
  linarith

private lemma abs_add_sq {a v L U : ℝ} (h : |a| + |v| ≤ L * U) :
    a ^ 2 ≤ L ^ 2 * U ^ 2 := by
  rw [← mul_pow, ← sq_abs a]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg v]) 2

/-- All facts at one late time for the entropy of the wave with the direction `d`. -/
private structure LateFacts (P : FluidPar) (F : Flow) (η ξ : WaveFn) (ρ D L H s y d e : ℝ) : Prop where
  regQ : Regular (entropyQ P F η d e) s y
  regF : Regular (correctedFlux P F η ξ d e) s y
  regM : Regular (meeting P F) s y
  source : |dt (entropyQ P F η d e) s y + dy (correctedFlux P F η ξ d e) s y| ≤ H * cost P F s y
  flux : |correctedFlux P F η ξ d e s y - d * ξ (front P F d s y) (-front P F (-d) s y)| ≤
    H * (Real.sqrt (target P F d e s y) * Real.sqrt (cost P F s y))
  sum : |front P F d s y| + |-front P F (-d) s y| ≤ L * F.absU s y
  inside : front P F d s y ∈ Ioo (-ρ) ρ ∧ -front P F (-d) s y ∈ Ioo (-ρ) ρ
  small : |D| * (|front P F d s y| + |-front P F (-d) s y|) ≤ 1 / 4

private lemma late_facts {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) {ρ D : ℝ} (hρ : 0 < ρ) {η ξ : WaveFn}
    (hη : IsPlusEntropy P 2 ρ D η ξ)
    (hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ D * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ D * |r|) :
    ∃ L ≥ (1 : ℝ), ∃ H ≥ (0 : ℝ), ∃ A ≥ T, ∀ s ≥ A, ∀ y d e : ℝ, (d = 1 ∨ d = -1) →
      (e = 0 ∨ e = 1) → LateFacts P F η ξ ρ D L H s y d e := by
  obtain ⟨L, hL, hfront⟩ := front_control P
  obtain ⟨K, hK, hac⟩ := acoustic_points P hρ hη hder
  have hL₀ : 0 < L := by linarith
  let ε := min (1 / 2) (min (ρ / (2 * L)) (1 / (4 * ((|D| + 1) * L))))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨A, hA, hu⟩ := late_absU hF hε
  have hC : 0 ≤ C := le_trans (integral_nonneg (fun y => sq_nonneg _)) (hF.U_sq T le_rfl)
  let C' := max C 1
  have hvb : 0 ≤ viscBound P := by unfold viscBound; positivity
  have hH : 0 ≤ fullBound P C' K := by
    have : 0 ≤ C' := hC.trans (le_max_left _ _)
    unfold fullBound
    positivity
  refine ⟨L, hL, fullBound P C' K, hH, A, hA, ?_⟩
  intro s hs y d e hd he
  have hsT : T ≤ s := le_trans hA hs
  have hsI : s ∈ Ioi (T - 1) := show T - 1 < s by linarith
  have hu₀ := hu s hs y
  have hu₁ : F.absU s y ≤ 1 / 2 := hu₀.trans (min_le_left _ _)
  have hsum := hfront F s y d (hF.solves.p_pos s hsI y)
  have hin : front P F d s y ∈ Ioo (-ρ) ρ ∧ -front P F (-d) s y ∈ Ioo (-ρ) ρ := by
    have hx := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp
      (hu₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ha : |front P F d s y| < ρ := by
      linarith [abs_nonneg (-front P F (-d) s y)]
    have hb : |-front P F (-d) s y| < ρ := by
      linarith [abs_nonneg (front P F d s y)]
    exact ⟨abs_lt.mp ha, abs_lt.mp hb⟩
  have hsmall : |D| * (|front P F d s y| + |-front P F (-d) s y|) ≤ 1 / 4 := by
    have hx := (le_div_iff₀ (by positivity : 0 < 4 * ((|D| + 1) * L))).mp
      (hu₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc
      _ ≤ (|D| + 1) * (|front P F d s y| + |-front P F (-d) s y|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (|D| + 1) * (L * F.absU s y) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := by linarith
  have ha := hac F _ d s y hF.solves hsI hd hu₁ hin.1 hin.2 (product_le_cost P F s y)
  have hv := viscous_point hF.solves hsI y hu₁
  have hr := entropy_regular (e := e) ha hv
  have hsrc : |F.src s y| ≤ C' * diss F s y :=
    (source_le_diss hC hF hsT y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (diss_nonneg F s y))
  have hest := full_estimates (le_max_right C 1) hK he hu₁ hsrc ha hv
  exact {
    regQ := hr.1
    regF := hr.2.2
    regM := acoustic_continuity hd ha hv
    source := hest.1
    flux := (le_add_of_nonneg_right (abs_nonneg _)).trans hest.2
    sum := hsum
    inside := hin
    small := hsmall
  }

private lemma target_upper {F : Flow} {P : FluidPar} {L s y d e : ℝ} (hL : 1 ≤ L)
    (he : e = 0 ∨ e = 1)
    (h : |front P F d s y| + |-front P F (-d) s y| ≤ L * F.absU s y) :
    target P F d e s y ≤ (L + 2) ^ 2 * F.absU s y ^ 2 := by
  have h₁ := abs_add_sq h
  have h₂ := stationary_control F s y
  have h₃ : 0 ≤ stationary F s y := by unfold stationary; positivity
  have h₄ : e * stationary F s y ≤ 3 * F.absU s y ^ 2 := by
    rcases he with rfl | rfl <;> nlinarith [sq_nonneg (F.absU s y)]
  unfold target
  nlinarith [mul_nonneg (by linarith : 0 ≤ L) (sq_nonneg (F.absU s y)), sq_nonneg (F.absU s y)]

private lemma absU_nonneg (F : Flow) (s y : ℝ) : 0 ≤ F.absU s y := by
  unfold Flow.absU
  positivity

private lemma acoustic_law {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : WaveFn}
    (hF : LateFlow P C T F Jst) {ρ D L H A d : ℝ} {η ξ : WaveFn} (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hd : d = 1 ∨ d = -1)
    (happrox : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |η r v - r ^ 2| ≤ D * (|r| + |v|) * r ^ 2 ∧
      |ξ r v - Real.sqrt P.γ * r ^ 2| ≤ D * (|r| + |v|) * r ^ 2)
    (h : ∀ s ≥ A, ∀ y, LateFacts P F η ξ ρ D L H s y d 0) :
    WaveLaw P F A (d * Real.sqrt P.γ) (entropyQ P F η d 0) (correctedFlux P F η ξ d 0) := by
  have hL₀ : 0 < L := by linarith
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨fun s hs y => (h s hs y).regQ, fun s hs y => (h s hs y).regF,
    ⟨H, hH, fun s hs y => (h s hs y).source⟩, ?_, ⟨2 * L ^ 2, by positivity, ?_⟩⟩
  · intro δ hδ
    let c := Real.sqrt P.γ
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    let E := (1 + c) * |D| * L ^ 3
    have hE : 0 ≤ E := by unfold E; positivity
    obtain ⟨A', hA', hu⟩ := late_absU hF (show 0 < δ / (2 * (E + 1)) by positivity)
    refine ⟨(H * (L + 2)) ^ 2 / (4 * (δ / 2)), by positivity, max A A', le_max_left _ _, ?_⟩
    intro s hs y
    have hf := h s ((le_max_left _ _).trans hs) y
    have hU := absU_nonneg F s y
    have h₁ := hf.flux.trans (young_flux (half_pos hδ) hH (by linarith : 0 ≤ L + 2) hU
      (cost_nonneg P F s y) (target_upper hL (Or.inl rfl) hf.sum))
    obtain ⟨hη, hξ⟩ := happrox _ hf.inside.1 _ hf.inside.2
    have hs₂ := abs_add_sq hf.sum
    have hsum := hf.sum
    have hUs := hu s ((le_max_right _ _).trans hs) y
    rw [energyCost_eq]
    change |correctedFlux P F η ξ d 0 s y - d * c * (η (front P F d s y) (-front P F (-d) s y) +
      0 * stationary F s y)| ≤ _
    clear hf
    generalize front P F d s y = a at *
    generalize -front P F (-d) s y = b at *
    generalize correctedFlux P F η ξ d 0 s y = f at *
    generalize F.absU s y = U at *
    have hm : D * (|a| + |b|) * a ^ 2 ≤ |D| * (L * U) * (L ^ 2 * U ^ 2) := by
      calc
        _ ≤ |D| * (|a| + |b|) * a ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
            (sq_nonneg _)
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) hs₂ (sq_nonneg _)
            (by positivity)
    have h₂ : |ξ a b - c * η a b| ≤ E * U * U ^ 2 := by
      have hη' : |c * (η a b - a ^ 2)| ≤ c * (|D| * (L * U) * (L ^ 2 * U ^ 2)) := by
        rw [abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hη.trans hm) hc
      have h' : |ξ a b - c * a ^ 2| ≤ |D| * (L * U) * (L ^ 2 * U ^ 2) := hξ.trans hm
      have e₁ := abs_le.mp hη'
      have e₂ := abs_le.mp h'
      have hid : E * U * U ^ 2 = |D| * (L * U) * (L ^ 2 * U ^ 2) +
          c * (|D| * (L * U) * (L ^ 2 * U ^ 2)) := by
        unfold E
        ring
      rw [hid]
      apply abs_le.mpr
      constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]
    have h₃ : E * U * U ^ 2 ≤ δ / 2 * U ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hx := (le_div_iff₀ (by positivity : 0 < 2 * (E + 1))).mp hUs
      linarith
    have h₄ : |d * (ξ a b - c * η a b)| ≤ δ / 2 * U ^ 2 := by
      rw [abs_mul, hd', one_mul]
      exact h₂.trans h₃
    rw [show f - d * c * (η a b + 0 * stationary F s y) =
      (f - d * ξ a b) + d * (ξ a b - c * η a b) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  · intro s hs y
    have hf := h s hs y
    obtain ⟨hη, _⟩ := happrox _ hf.inside.1 _ hf.inside.2
    have hs₂ := abs_add_sq hf.sum
    have hsm := hf.small
    change 0 ≤ η (front P F d s y) (-front P F (-d) s y) + 0 * stationary F s y ∧
      η (front P F d s y) (-front P F (-d) s y) + 0 * stationary F s y ≤ _
    rw [zero_mul, add_zero]
    clear hf
    generalize front P F d s y = a at *
    generalize -front P F (-d) s y = b at *
    have hm : D * (|a| + |b|) * a ^ 2 ≤ 1 / 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans hsm) (sq_nonneg _)
    have h' := abs_le.mp (hη.trans hm)
    constructor <;> nlinarith [sq_nonneg a, h'.1, h'.2]

private lemma acoustic_lower {P : FluidPar} {F : Flow} {ρ D L H s y d : ℝ} {η ξ : WaveFn}
    (happrox : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |η r v - r ^ 2| ≤ D * (|r| + |v|) * r ^ 2 ∧
      |ξ r v - Real.sqrt P.γ * r ^ 2| ≤ D * (|r| + |v|) * r ^ 2)
    (hf : LateFacts P F η ξ ρ D L H s y d 0) :
    front P F d s y ^ 2 ≤ 2 * entropyQ P F η d 0 s y := by
  obtain ⟨hη, _⟩ := happrox _ hf.inside.1 _ hf.inside.2
  have hsm := hf.small
  change _ ≤ 2 * (η (front P F d s y) (-front P F (-d) s y) + 0 * stationary F s y)
  rw [zero_mul, add_zero]
  clear hf
  generalize front P F d s y = a at *
  generalize -front P F (-d) s y = b at *
  have hm : D * (|a| + |b|) * a ^ 2 ≤ 1 / 4 * a ^ 2 :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans hsm) (sq_nonneg _)
  have h' := abs_le.mp (hη.trans hm)
  nlinarith [sq_nonneg a, h'.1, h'.2]

private lemma stationary_law {P : FluidPar} {F : Flow} {ρ D L H A : ℝ} {η ξ : WaveFn}
    (hL : 1 ≤ L) (hH : 0 ≤ H)
    (h : ∀ s ≥ A, ∀ y e : ℝ, (e = 0 ∨ e = 1) → LateFacts P F η ξ ρ D L H s y 1 e) :
    WaveLaw P F A 0 (fun s y => entropyQ P F η 1 1 s y - entropyQ P F η 1 0 s y)
      (fun s y => correctedFlux P F η ξ 1 1 s y - correctedFlux P F η ξ 1 0 s y) := by
  have h₀ := fun s (hs : s ≥ A) y => h s hs y 0 (Or.inl rfl)
  have h₁ := fun s (hs : s ≥ A) y => h s hs y 1 (Or.inr rfl)
  have hq : ∀ s y, entropyQ P F η 1 1 s y - entropyQ P F η 1 0 s y = stationary F s y := by
    intro s y
    unfold entropyQ
    ring
  refine ⟨fun s hs y => (h₁ s hs y).regQ.sub (h₀ s hs y).regQ,
    fun s hs y => (h₁ s hs y).regF.sub (h₀ s hs y).regF, ⟨2 * H, by positivity, ?_⟩, ?_,
    ⟨3, by norm_num, ?_⟩⟩
  · intro s hs y
    have ht : dt (fun s y => entropyQ P F η 1 1 s y - entropyQ P F η 1 0 s y) s y =
        dt (entropyQ P F η 1 1) s y - dt (entropyQ P F η 1 0) s y :=
      ((regular_time (h₁ s hs y).regQ).sub (regular_time (h₀ s hs y).regQ)).deriv
    have hy : dy (fun s y => correctedFlux P F η ξ 1 1 s y - correctedFlux P F η ξ 1 0 s y) s y =
        dy (correctedFlux P F η ξ 1 1) s y - dy (correctedFlux P F η ξ 1 0) s y :=
      ((regular_space (h₁ s hs y).regF).sub (regular_space (h₀ s hs y).regF)).deriv
    rw [ht, hy, energyCost_eq]
    have e₁ := abs_le.mp (h₁ s hs y).source
    have e₀ := abs_le.mp (h₀ s hs y).source
    apply abs_le.mpr
    constructor <;> linarith [e₁.1, e₁.2, e₀.1, e₀.2]
  · intro δ hδ
    refine ⟨2 * ((H * (L + 2)) ^ 2 / (4 * (δ / 2))), by positivity, A, le_rfl, ?_⟩
    intro s hs y
    have hU := absU_nonneg F s y
    have e₁ := (h₁ s hs y).flux.trans (young_flux (half_pos hδ) hH (by linarith : 0 ≤ L + 2) hU
      (cost_nonneg P F s y) (target_upper hL (Or.inr rfl) (h₁ s hs y).sum))
    have e₀ := (h₀ s hs y).flux.trans (young_flux (half_pos hδ) hH (by linarith : 0 ≤ L + 2) hU
      (cost_nonneg P F s y) (target_upper hL (Or.inl rfl) (h₀ s hs y).sum))
    have e₁ := abs_le.mp e₁
    have e₀ := abs_le.mp e₀
    rw [zero_mul, sub_zero, energyCost_eq]
    apply abs_le.mpr
    constructor <;> linarith [e₁.1, e₁.2, e₀.1, e₀.2]
  · intro s hs y
    rw [hq]
    exact ⟨by unfold stationary; positivity, stationary_control F s y⟩

private lemma five_squares (a b c d e : ℝ) :
    (|a| + |b| + |c| + |d| + |e|) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + (e ^ 2 + c ^ 2 + d ^ 2)) := by
  have h : ∀ x y z u v : ℝ,
      (x + y + z + u + v) ^ 2 ≤ 5 * (x ^ 2 + y ^ 2 + (v ^ 2 + z ^ 2 + u ^ 2)) := by
    intro x y z u v
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z),
      sq_nonneg (x - u), sq_nonneg (x - v), sq_nonneg (y - z),
      sq_nonneg (y - u), sq_nonneg (y - v), sq_nonneg (z - u),
      sq_nonneg (z - v), sq_nonneg (u - v)]
  simpa only [sq_abs] using h |a| |b| |c| |d| |e|

/-- **The three densities of the energy** and their laws for late times. -/
theorem exists_wave_laws {P : FluidPar} {C T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) :
    ∃ A ≥ T,
      (∀ t, ContinuousOn (Function.uncurry (energyDiss F)) (Icc A t ×ˢ (univ : Set ℝ))) ∧
      (∀ t, ContinuousOn (Function.uncurry (energyMeet P F)) (Icc A t ×ˢ (univ : Set ℝ))) ∧
      (∀ t, ContinuousOn (Function.uncurry (fun s y => F.absU s y ^ 2)) (Icc A t ×ˢ (univ : Set ℝ))) ∧
      ∃ q₁ f₁ q₂ f₂ q₃ f₃ : ℝ → ℝ → ℝ, ∃ B ≥ (0 : ℝ),
        WaveLaw P F A (Real.sqrt P.γ) q₁ f₁ ∧ WaveLaw P F A (-Real.sqrt P.γ) q₂ f₂ ∧
        WaveLaw P F A 0 q₃ f₃ ∧
        ∀ s ≥ A, ∀ y, F.absU s y ^ 2 ≤ B * (q₁ s y + q₂ s y + q₃ s y) := by
  obtain ⟨ρ, hρ, D, η, ξ, hη, haux⟩ := exists_quadraticEntropy P
  have hder : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |deriv (η r) v| ≤ D * r ^ 2 ∧ |deriv (fun x => η x v) r| ≤ D * |r| := by
    intro r hr v hv
    have h := haux r hr v hv
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  have happ : ∀ r ∈ Ioo (-ρ) ρ, ∀ v ∈ Ioo (-ρ) ρ,
      |η r v - r ^ 2| ≤ D * (|r| + |v|) * r ^ 2 ∧
      |ξ r v - Real.sqrt P.γ * r ^ 2| ≤ D * (|r| + |v|) * r ^ 2 := by
    intro r hr v hv
    exact ⟨(haux r hr v hv).1, (haux r hr v hv).2.1⟩
  obtain ⟨L, hL, H, hH, A₁, hA₁, hf⟩ := late_facts hF hρ hη hder
  obtain ⟨M, hM, ε, hε, hshift⟩ := shift_lower P
  obtain ⟨A₂, hA₂, hu⟩ := late_absU hF hε
  let A := max A₁ A₂
  have h₁ : ∀ s ≥ A, ∀ y d e : ℝ, (d = 1 ∨ d = -1) → (e = 0 ∨ e = 1) →
      LateFacts P F η ξ ρ D L H s y d e :=
    fun s hs => hf s ((le_max_left _ _).trans hs)
  have hAT : T ≤ A := le_trans hA₁ (le_max_left _ _)
  have l₁ := acoustic_law hF hL hH (Or.inl rfl) happ
    (fun s hs y => h₁ s hs y 1 0 (Or.inl rfl) (Or.inl rfl))
  have l₂ := acoustic_law hF hL hH (Or.inr rfl) happ
    (fun s hs y => h₁ s hs y (-1) 0 (Or.inr rfl) (Or.inl rfl))
  have l₃ := stationary_law hL hH (fun s hs y e he => h₁ s hs y 1 e (Or.inl rfl) he)
  rw [one_mul] at l₁
  rw [neg_one_mul] at l₂
  have hsub : ∀ t, Icc A t ×ˢ (univ : Set ℝ) ⊆ Icc T t ×ˢ univ :=
    fun t z hz => ⟨⟨hAT.trans hz.1.1, hz.1.2⟩, mem_univ _⟩
  refine ⟨A, hAT, fun t => (fluid_continuity (t := t) hF).2.mono (hsub t), fun t => ?_,
    fun t => (fluid_continuity (t := t) hF).1.mono (hsub t),
    _, _, _, _, _, _, 5 * (2 * (1 + M ^ 2)) + 5, by positivity, l₁, l₂, l₃, ?_⟩
  · exact regular_strip (fun s hs y => (h₁ s hs.1 y 1 0 (Or.inl rfl) (Or.inl rfl)).regM)
  · intro s hs y
    have b₁ := acoustic_lower happ (h₁ s hs y 1 0 (Or.inl rfl) (Or.inl rfl))
    have b₂ := acoustic_lower happ (h₁ s hs y (-1) 0 (Or.inr rfl) (Or.inl rfl))
    have hq : entropyQ P F η 1 1 s y - entropyQ P F η 1 0 s y = stationary F s y := by
      unfold entropyQ
      ring
    have hp : |F.p s y - 1| ≤ ε := by
      apply le_trans _ (hu s ((le_max_right _ _).trans hs) y)
      change |F.p' s y| ≤ F.absU s y
      unfold Flow.absU
      linarith [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
        abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
    have hz := hshift _ hp
    have e₁ : front P F 1 s y = F.u s y + soundShift P (F.p s y) := by
      simp only [front, ite_true]
      rfl
    have e₂ : front P F (-1) s y = -(F.u s y - soundShift P (F.p s y)) := by
      unfold front
      rw [if_neg (by norm_num)]
      rfl
    rw [e₁] at b₁
    rw [e₂] at b₂
    have h5 := five_squares (F.p' s y) (F.u s y) (F.w₁ s y) (F.w₂ s y) (F.S s y)
    change F.absU s y ^ 2 ≤ 5 * (F.p' s y ^ 2 + F.u s y ^ 2 + stationary F s y) at h5
    have hp2 : F.p' s y ^ 2 ≤ M ^ 2 * soundShift P (F.p s y) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [mul_pow, sq_abs, sq_abs] at hsq
      exact hsq
    have hst : 0 ≤ stationary F s y := by unfold stationary; positivity
    change F.absU s y ^ 2 ≤ (5 * (2 * (1 + M ^ 2)) + 5) * (entropyQ P F η 1 0 s y +
      entropyQ P F η (-1) 0 s y + (entropyQ P F η 1 1 s y - entropyQ P F η 1 0 s y))
    rw [hq]
    generalize entropyQ P F η 1 0 s y = X at b₁ ⊢
    generalize entropyQ P F η (-1) 0 s y = Y at b₂ ⊢
    generalize soundShift P (F.p s y) = z at b₁ b₂ hp2
    generalize F.u s y = u at b₁ b₂ h5
    generalize stationary F s y = Z at h5 hst ⊢
    generalize F.p' s y = w at h5 hp2
    have hXY : u ^ 2 + z ^ 2 ≤ X + Y := by nlinarith
    have hX : 0 ≤ X + Y := by nlinarith [sq_nonneg u, sq_nonneg z]
    have h6 : w ^ 2 + u ^ 2 ≤ (1 + M ^ 2) * (X + Y) := by
      nlinarith [sq_nonneg u, sq_nonneg z, mul_nonneg (sq_nonneg M) (sq_nonneg u),
        mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 1 + M ^ 2)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + M ^ 2) hX,
      mul_nonneg (by positivity : 0 ≤ 1 + M ^ 2) hst]

end DiffusionWaves
