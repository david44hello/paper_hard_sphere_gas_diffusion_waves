-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Goursat

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepAcoustic

abbrev WaveFn := ℝ → ℝ → ℝ

noncomputable def diss (F : Flow) (s y : ℝ) : ℝ :=
  (F.absDU 1 s y + F.absDU 2 s y + F.absDR 0 s y) ^ 2 + F.absDR 1 s y ^ 2

noncomputable def meeting (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  F.S s y ^ 2 * (F.rp P s y ^ 2 + F.rm P s y ^ 2) +
    F.rp P s y ^ 2 * F.rm P s y ^ 2

noncomputable def cost (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  diss F s y + meeting P F s y

lemma diss_nonneg (F : Flow) (s y : ℝ) : 0 ≤ diss F s y := by
  unfold diss
  positivity

lemma meeting_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ meeting P F s y := by
  unfold meeting
  positivity

lemma cost_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ cost P F s y :=
  add_nonneg (diss_nonneg F s y) (meeting_nonneg P F s y)

lemma product_le_cost (P : FluidPar) (F : Flow) (s y : ℝ) :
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

noncomputable def front (P : FluidPar) (F : Flow) (d : ℝ) (s y : ℝ) : ℝ :=
  if d = 1 then F.rp P s y else -F.rm P s y

abbrev Regular (g : WaveFn) (s y : ℝ) :=
  ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (s, y)

lemma regular_const (k s y : ℝ) :
    Regular (fun _ _ => k) s y := contDiffAt_const

lemma regular_time {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (fun r => g r y) (dt g s y) s := by
  have hp : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hp).differentiableAt.hasDerivAt

lemma regular_space {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
    HasDerivAt (g s) (dy g s y) y := by
  have hp : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hp).differentiableAt.hasDerivAt

lemma regular_axes {g : WaveFn} {s y : ℝ} (h : Regular g s y) :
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

lemma open_partials {g : WaveFn} {E : Set (ℝ × ℝ)}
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

lemma tame_regular {I : Set ℝ} {g : WaveFn} (ho : IsOpen I)
    (hg : Tame I g) {s : ℝ} (hs : s ∈ I) (y : ℝ) :
    Regular g s y ∧ Regular (dy g) s y ∧ Regular (dy (dy g)) s y := by
  have hE := ho.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hn := hE.mem_nhds (show (s, y) ∈ I ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩)
  have h₁ := (open_partials hE hg.1).2
  have h₂ := (open_partials hE h₁).2
  exact ⟨hg.1.contDiffAt hn, h₁.contDiffAt hn, h₂.contDiffAt hn⟩

noncomputable def composeWave (g a v : WaveFn) (s y : ℝ) : ℝ :=
  g (a s y) (v s y)

lemma regular_compose {g a v : WaveFn} {s y : ℝ}
    (hg : Regular g (a s y) (v s y)) (ha : Regular a s y) (hv : Regular v s y) :
    Regular (composeWave g a v) s y := by
  let k : ℝ × ℝ → ℝ × ℝ := fun z => (a z.1 z.2, v z.1 z.2)
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k (s, y) := ha.prodMk hv
  have hg' : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (k (s, y)) := hg
  have h := hg'.comp (s, y) hk
  exact h

lemma chain_two {g : WaveFn} {a v : ℝ → ℝ} {x a' v' : ℝ}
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

lemma compose_derivs {g a v : WaveFn} {s y : ℝ}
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

lemma mul_control {x y A B r j : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * j) :
    |x * y| ≤ A * B * (r * j) := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq
    (by ring)

lemma add_control {x y A B r : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * r) :
    |x + y| ≤ (A + B) * r := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma sub_control {x y A B r : ℝ}
    (hx : |x| ≤ A * r) (hy : |y| ≤ B * r) :
    |x - y| ≤ (A + B) * r := by
  rw [sub_eq_add_neg]
  exact add_control hx (by rw [abs_neg]; exact hy)

lemma const_control {x y A B r : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ B * r) :
    |x * y| ≤ A * B * r := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma enlarge_control {x A B r : ℝ}
    (hx : |x| ≤ A * r) (h : A ≤ B) (hr : 0 ≤ r) : |x| ≤ B * r :=
  hx.trans (mul_le_mul_of_nonneg_right h hr)

noncomputable def uFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.μ₁ * dy F.u s y + F.Ru s y

noncomputable def heatFlux (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  P.α * (dy F.S s y + dy F.p s y / F.p s y) + F.RS s y

noncomputable def shearFlux (P : FluidPar) (w R : WaveFn) (s y : ℝ) : ℝ :=
  P.μ₂ * dy w s y + R s y

noncomputable def gradSize (P : FluidPar) (F : Flow) (s y : ℝ) : ℝ :=
  Real.sqrt (cost P F s y)

lemma gradSize_nonneg (P : FluidPar) (F : Flow) (s y : ℝ) :
    0 ≤ gradSize P F s y := Real.sqrt_nonneg _

lemma gradSize_sq (P : FluidPar) (F : Flow) (s y : ℝ) :
    gradSize P F s y * gradSize P F s y = cost P F s y := by
  rw [← pow_two, gradSize, Real.sq_sqrt (cost_nonneg P F s y)]

lemma component_gradients (P : FluidPar) (F : Flow) (s y : ℝ) :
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

lemma pressure_regular {P : FluidPar} {F : Flow} {I : Set ℝ}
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

noncomputable def viscBound (P : FluidPar) : ℝ :=
  1 + |P.μ₁| + |P.μ₂| + 3 * |P.α|

structure ViscousPoint (P : FluidPar) (F : Flow) (s y : ℝ) : Prop where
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

lemma viscous_point {P : FluidPar} {F : Flow} {I : Set ℝ}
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

noncomputable def acousticQ (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) : WaveFn :=
  composeWave η (front P F d) (fun s y => -front P F (-d) s y)

noncomputable def acousticV (P : FluidPar) (F : Flow) (ξ : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  d * acousticQ P F ξ d s y

noncomputable def gain (P : FluidPar) (p : ℝ) : ℝ :=
  (P.γ - 1) * p / P.sound p

noncomputable def coeffU (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  d * (acousticQ P F (dt η) d s y + acousticQ P F (dy η) d s y)

noncomputable def coeffS (P : FluidPar) (F : Flow) (η : WaveFn)
    (d : ℝ) (s y : ℝ) : ℝ :=
  gain P (F.p s y) * (acousticQ P F (dt η) d s y - acousticQ P F (dy η) d s y)

structure AcousticPoint (P : FluidPar) (F : Flow) (η ξ : WaveFn)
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

structure RiemannPoint (P : FluidPar) (F : Flow) (d B s y : ℝ) : Prop where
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

noncomputable def soundShift (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

lemma sound_pos (P : FluidPar) {p : ℝ} (hp : 0 < p) :
    0 < P.sound p := by
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  unfold FluidPar.sound
  positivity

lemma sound_shift_deriv (P : FluidPar) {p : ℝ} (hp : 0 < p) :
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

lemma chat_shift (P : FluidPar) {p : ℝ} (hp : 0 < p) :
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

lemma pressure_equation {P : FluidPar} {F : Flow} {I : Set ℝ}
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

lemma exponential_error (P : FluidPar) {S : ℝ} (hs : |S| ≤ 1) :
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

lemma acoustic_coefficients (P : FluidPar) :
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

lemma oriented_front (P : FluidPar) (F : Flow) {d : ℝ}
    (hd : d = 1 ∨ d = -1) :
    front P F d = (fun s y => d * F.u s y + soundShift P (F.p s y)) ∧
    (fun s y => -front P F (-d) s y) =
      (fun s y => d * F.u s y - soundShift P (F.p s y)) := by
  rcases hd with rfl | rfl <;> constructor <;> funext s y <;>
    norm_num [front, Flow.rp, Flow.rm, soundShift] <;> ring

lemma oriented_equations {c d u p U S g E k : ℝ}
    (hc : 0 < c) (hd : d = 1 ∨ d = -1)
    (hk : k = 1 - E) :
    d * (U - p) + c⁻¹ * (c * g * S - c ^ 2 * E * u) +
        d * c * (d * u + c⁻¹ * p) = d * U + g * S + c * k * u ∧
    d * (U - p) - c⁻¹ * (c * g * S - c ^ 2 * E * u) -
        d * c * (d * u - c⁻¹ * p) = d * U - g * S - c * k * u := by
  subst k
  rcases hd with rfl | rfl <;> constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
lemma riemann_points (P : FluidPar) :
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
lemma entropy_mixed {ρ a v : ℝ} {η : WaveFn}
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

lemma entropy_partial_bounds {P : FluidPar} {ρ A : ℝ} {η ξ : WaveFn}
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

lemma acoustic_identity {m n d c at' vt ay vy U S g E : ℝ}
    (ha : at' + d * c * ay = d * U + g * S + E)
    (hv : vt - d * c * vy = d * U - g * S - E) :
    m * at' + n * vt + d * (c * m * ay + -(c * n) * vy) -
      d * (m + n) * U - g * (m - n) * S = (m - n) * E := by
  linear_combination m * ha + n * hv

set_option maxHeartbeats 1000000 in
lemma acoustic_points (P : FluidPar) {ρ A : ℝ}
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

end SteepAcoustic

end DiffusionWaves
