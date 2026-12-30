-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxD

public import DiffusionWaves.Fluid.LinearZero

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

/-- `f` agrees on the slab with a measurable function. -/
def SlabM (T t : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ → ℝ, Measurable (Function.uncurry g) ∧ ∀ s ∈ Icc T t, ∀ y, f s y = g s y

lemma SlabM.of_meas {T t : ℝ} {f : ℝ → ℝ → ℝ} (h : Measurable (Function.uncurry f)) : SlabM T t f :=
  ⟨f, h, fun _ _ _ => rfl⟩

lemma SlabM.of_cont {T t : ℝ} (htt : T ≤ t) {f : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry f) (Icc T t ×ˢ univ)) : SlabM T t f := by
  refine ⟨fun s y => f (max T (min t s)) y, ?_, ?_⟩
  · have hc : Continuous (fun x : ℝ × ℝ => f (max T (min t x.1)) x.2) :=
      h.comp_continuous (f := fun x : ℝ × ℝ => (max T (min t x.1), x.2)) (by fun_prop)
        (fun x => ⟨⟨le_max_left _ _, max_le htt (min_le_left _ _)⟩, mem_univ _⟩)
    exact hc.measurable
  · intro s hs y
    simp only [min_eq_right hs.2, max_eq_right hs.1]

lemma SlabM.add {T t : ℝ} {f g : ℝ → ℝ → ℝ} (hf : SlabM T t f) (hg : SlabM T t g) :
    SlabM T t (fun s y => f s y + g s y) := by
  obtain ⟨f', mf, ef⟩ := hf
  obtain ⟨g', mg, eg⟩ := hg
  exact ⟨fun s y => f' s y + g' s y, mf.add mg, fun s hs y => by beta_reduce; rw [ef s hs y, eg s hs y]⟩

lemma SlabM.mul {T t : ℝ} {f g : ℝ → ℝ → ℝ} (hf : SlabM T t f) (hg : SlabM T t g) :
    SlabM T t (fun s y => f s y * g s y) := by
  obtain ⟨f', mf, ef⟩ := hf
  obtain ⟨g', mg, eg⟩ := hg
  exact ⟨fun s y => f' s y * g' s y, mf.mul mg, fun s hs y => by beta_reduce; rw [ef s hs y, eg s hs y]⟩

lemma mass_smul {T t c m : ℝ} {f : ℝ → ℝ → ℝ} (hc : 0 ≤ c)
    (h : lsqMass T t f ≤ ENNReal.ofReal m) :
    lsqMass T t (fun s y => c * f s y) ≤ ENNReal.ofReal (c * m) := by
  unfold lsqMass at h ⊢
  simp only [ENNReal.ofReal_mul hc]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

lemma mass_step {T t c m n : ℝ} {f g : ℝ → ℝ → ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hf : SlabM T t f) (h₁ : lsqMass T t f ≤ ENNReal.ofReal m)
    (h₂ : lsqMass T t g ≤ ENNReal.ofReal n) :
    lsqMass T t (fun s y => c * f s y + g s y) ≤ ENNReal.ofReal (c * m + n) := by
  obtain ⟨f', mf, ef⟩ := hf
  have h₃ := mass_smul hc h₁
  have hm₁ : Measurable (Function.uncurry fun s y => ENNReal.ofReal (c * f' s y)) :=
    (mf.const_mul c).ennreal_ofReal
  have he : ∀ s ∈ Icc T t, (∫⁻ y, ENNReal.ofReal (c * f s y)) = ∫⁻ y, ENNReal.ofReal (c * f' s y) :=
    fun s hs => lintegral_congr fun y => by rw [ef s hs y]
  rw [ENNReal.ofReal_add (mul_nonneg hc hm) hn]
  refine le_trans ?_ (add_le_add h₃ h₂)
  unfold lsqMass
  calc
    _ ≤ ∫⁻ s in Icc T t, ((∫⁻ y, ENNReal.ofReal (c * f' s y)) + ∫⁻ y, ENNReal.ofReal (g s y)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hm₂ : Measurable fun y => ENNReal.ofReal (c * f' s y) :=
        hm₁.comp (show Measurable (fun y : ℝ => (s, y)) by fun_prop)
      rw [← lintegral_add_left hm₂]
      refine lintegral_mono fun y => ?_
      rw [ef s hs y]
      exact ENNReal.ofReal_add_le
    _ = (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (c * f' s y)) +
        ∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal (g s y) :=
      lintegral_add_left hm₁.lintegral_prod_right' _
    _ = _ := by
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (he s hs).symm

lemma mass_mono {T t : ℝ} {f g : ℝ → ℝ → ℝ} (h : ∀ s ∈ Icc T t, ∀ y, f s y ≤ g s y) :
    lsqMass T t f ≤ lsqMass T t g := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h s hs y)

lemma tame_later {T a : ℝ} (ha : T ≤ a) {k : ℝ → ℝ → ℝ} (hk : Tame (Ioi (T - 1)) k) :
    Tame (Ioi (a - 1)) k := by
  have h : Ioi (a - 1) ⊆ Ioi (T - 1) := Ioi_subset_Ioi (by linarith)
  exact ⟨hk.1.mono (prod_mono h le_rfl), fun m j K hK => hk.2 m j K (hK.trans h)⟩

section Late

variable {P : FluidPar} {C T : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ}

lemma small_late (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ)) :
    ∀ θ > (0 : ℝ), ∀ᶠ a in atTop, ∀ s ≥ a, ∀ y, F.absU s y + J s y ≤ θ := by
  intro θ hθ
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul C
  rw [mul_zero] at h
  obtain ⟨a₀, h₀⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hθ))
  filter_upwards [eventually_ge_atTop a₀, eventually_ge_atTop T] with a h₁ h₂
  intro s hs' y
  exact (hs s (h₂.trans hs') y).trans (h₀ s (h₁.trans hs'))

lemma parts (hF : LateFlow P C T F J) {s : ℝ} (hs : T ≤ s) (y : ℝ) :
    0 ≤ J s y ∧ 0 ≤ F.absU s y ∧ F.absDU 1 s y ≤ J s y ∧ F.absDU 2 s y ≤ J s y ∧
      F.absDR 0 s y ≤ J s y ∧ |F.src s y| ≤ |C| * J s y ^ 2 := by
  have h₀ : 0 ≤ F.absU s y := lsq_U_nonneg F s y
  have h₁ : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
  have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
  have h₃ : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
  have h := hF.J_le s hs y
  have hJ : 0 ≤ J s y := by linarith
  refine ⟨hJ, h₀, by linarith, by linarith, by linarith, ?_⟩
  refine (hF.src_le s hs y).trans ?_
  have h₄ : F.absDU 1 s y * F.J s y ≤ J s y * J s y := by
    unfold Flow.J
    exact mul_le_mul (by linarith) (by linarith) (by linarith) hJ
  have h₅ : 0 ≤ F.absDU 1 s y * F.J s y := by unfold Flow.J; positivity
  calc
    _ ≤ |C| * (F.absDU 1 s y * F.J s y) := mul_le_mul_of_nonneg_right (le_abs_self C) h₅
    _ ≤ |C| * (J s y * J s y) := mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
    _ = _ := by ring

/-- The errors that are linear in the derivatives. -/
noncomputable def linE (F : Flow) (J ζ₁ ζ₂ ψ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  |dy ψ s y| * J s y + ψ s y * F.absU s y * J s y + ψ s y * J s y ^ 2 + ψ s y * (ζ₁ s y + ζ₂ s y)

lemma lin_late (hF : LateFlow P C T F J)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ)) {R : ℝ → ℝ → ℝ}
    (hR : ErrorForm P C T F J R) {D : ℝ} (hD : 0 < D) (b : ℝ) :
    ∃ n n' ζ₁ ζ₂ : ℝ → ℝ → ℝ, Tame (Ioi (T - 1)) n ∧ Tame (Ioi (T - 1)) n' ∧
      Measurable (Function.uncurry ζ₁) ∧ Measurable (Function.uncurry ζ₂) ∧
      (∀ s ≥ T, ∀ y, 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y ∧
        |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ |C| * J s y ∧
        |R s y - dt n s y - dy n' s y| ≤ |C| * (F.absU s y * J s y) + (ζ₁ s y + ζ₂ s y)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ, BackDensity D b a t x (fun _ _ => 0) ψ →
        lsqMass a t (linE F J ζ₁ ζ₂ ψ) ≤ ENNReal.ofReal ε ∧
        lsqMass a t (fun s y => |F.src s y|) ≤ ENNReal.ofReal ε := by
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', hm₁, hm₂, hb, h₁, h₂⟩ := hR
  refine ⟨n, n', ζ₁, ζ₂, hn, hn', hm₁, hm₂, ?_, ?_⟩
  · intro s hs' y
    obtain ⟨z₁, z₂, b₁, b₂⟩ := hb s hs' y
    obtain ⟨hJ, hU, _⟩ := parts hF hs' y
    refine ⟨z₁, z₂, b₁.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hJ), b₂.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hU hJ)
    linarith
  · intro ε hε
    have h := linear_zero (bs := b) hF hs hD hm₁ hm₂
      (fun s hs' y => ⟨(hb s hs' y).1, (hb s hs' y).2.1⟩)
      (h₁.trans_lt ENNReal.ofReal_lt_top) (h₂.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨a₀, _, ha₀⟩ := h ε hε
    filter_upwards [eventually_ge_atTop a₀] with a ha
    exact ha₀ a ha

lemma src_mass {D b t x ε : ℝ} (hF : LateFlow P C T F J) (hε : 0 ≤ ε) {ψ : ℝ → ℝ → ℝ}
    (hψ : BackDensity D b T t x (fun _ _ => 0) ψ)
    (h : lsqMass T t (fun s y => |F.src s y|) ≤ ENNReal.ofReal ε) :
    lsqMass T t (fun s y => ψ s y * |psdPrim F.src s y|) ≤ ENNReal.ofReal ε := by
  have h₁ := slowsource (r := fun _ _ => 0) (R := 0) le_rfl hε (fun s hs y => (hψ.pos s hs y).le)
    hψ.mass hF.solves.tame_src.1.continuousOn h (by simp)
  rw [zero_add] at h₁
  refine le_trans (mass_mono fun s hs y => ?_) h₁
  rw [abs_mul, abs_of_pos (hψ.pos s hs y), zero_add]
  exact le_rfl

lemma slow_num {p d J N ζ X e W₁ pr c C k : ℝ} (hp : 0 ≤ p) (hJ : 0 ≤ J) (hN : 0 ≤ N) (hζ : 0 ≤ ζ)
    (hk : 0 ≤ k) (hX : |X| ≤ |C| * (N * J) + ζ) (he : |e| ≤ k * (N * J)) (hW : |W₁| ≤ k * J) :
    |p * (X + e + c * pr) - d * W₁| ≤
      |c| * (p * |pr|) + (|C| + k + 1) * (|d| * J + p * N * J + p * J ^ 2 + p * ζ) := by
  have h₁ : |p * (X + e + c * pr) - d * W₁| ≤ p * (|X| + |e| + |c| * |pr|) + |d| * |W₁| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hp) le_rfl
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (abs_add_le _ _) le_rfl
  have h₂ := mul_le_mul_of_nonneg_left hX hp
  have h₃ := mul_le_mul_of_nonneg_left he hp
  have h₄ := mul_le_mul_of_nonneg_left hW (abs_nonneg d)
  have hC := abs_nonneg C
  have a₁ : 0 ≤ p * N * J := by positivity
  have a₂ : 0 ≤ (|C| + k + 1) * (p * J ^ 2) := by positivity
  have a₃ : 0 ≤ (|C| + k) * (p * ζ) := by positivity
  have a₄ : 0 ≤ (|C| + 1) * (|d| * J) := by positivity
  linarith

/-- **The waves that do not move.** -/
theorem slow_late (hF : LateFlow P C T F J)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ)) {D c k K : ℝ} (hD : 0 < D)
    (hk : 0 ≤ k) {R U f H e Z : ℝ → ℝ → ℝ} (hR : ErrorForm P C T F J R)
    (hU : ∀ a ≥ T, lsqAlg P a F U) (hf : ∀ a ≥ T, lsqAlg P a F f) (hH : ∀ a ≥ T, lsqAlg P a F H)
    (heq : ∀ s ∈ Ioi (T - 1), ∀ y, dt U s y = dy f s y + c * F.src s y)
    (hfe : ∀ s ≥ T, ∀ y, f s y = D * dy U s y + R s y + dy H s y + e s y)
    (hb₁ : ∀ s ≥ T, ∀ y, |H s y| ≤ k * J s y ∧ |U s y| ≤ k * (F.absU s y + J s y))
    (hb₂ : ∀ s ≥ T, ∀ y, F.absU s y ≤ 1 / 2 → |e s y| ≤ k * (F.absU s y * J s y))
    (hfl : ∀ s ≥ T, Tendsto (f s) atBot (𝓝 0))
    (hl : ∀ s ≥ T, Tendsto (Z s) atBot (𝓝 0))
    (hd : ∀ s ≥ T, ∀ a b, Z s b - Z s a = ∫ y in a..b, U s y)
    (hZ : ∀ s ≥ T, ∀ y, |Z s y| ≤ K) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x : ℝ, ∀ ψ : ℝ → ℝ → ℝ,
      BackDensity D 0 a t x (fun _ _ => 0) ψ →
        Integrable (fun y => ψ a y * Z a y) ∧ |Z t x - ∫ y, ψ a y * Z a y| ≤ ε := by
  obtain ⟨κ, hκ, hheat⟩ := psd_heat_mean
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', mζ₁, mζ₂, hnb, hlin⟩ := lin_late hF hs hR hD 0
  intro ε hε
  have hC := abs_nonneg C
  let L := |C| + (|C| + D * |C| + k) + 1
  let Λ := |c| + L + (k * κ + 2 * (|c| + |C|)) + (|c| + |C|) + 1
  have hL : 0 ≤ L := by unfold L; positivity
  have hΛ : 0 < Λ := by unfold Λ; positivity
  let e₀ := min (ε / 4) 1
  have he₀ : 0 < e₀ := lt_min (by positivity) one_pos
  let θ := e₀ / Λ
  have hθ : 0 < θ := div_pos he₀ hΛ
  have hΛθ : Λ * θ = e₀ := mul_div_cancel₀ e₀ hΛ.ne'
  filter_upwards [hlin θ hθ, small_late hs θ hθ, small_late hs (1 / 2) (by norm_num),
    eventually_ge_atTop T] with a h₁ h₂ h₃ haT
  intro t ht x ψ hψ
  obtain ⟨m₁, m₂⟩ := h₁ t ht x ψ hψ
  have hFa := hF.later haT
  have hS := hFa.solves
  have ge {s : ℝ} (hs' : s ∈ Icc a t) : T ≤ s := haT.trans hs'.1
  have hu : ∀ s ∈ Icc a t, ∀ y, F.absU s y ≤ 1 / 2 := by
    intro s hs' y
    linarith [h₃ s hs'.1 y, (parts hF (ge hs') y).1]
  have hna : lsqAlg P a F n := .jet _ (tame_later haT hn) 0 0
  have hna' : lsqAlg P a F n' := .jet _ (tame_later haT hn') 0 0
  have hny := (lsq_alg_closed hS hna).2
  let V : ℝ → ℝ → ℝ := fun s y => (-1) * n s y
  let W : ℝ → ℝ → ℝ := fun s y => n' s y + D * dy n s y + H s y
  let q : ℝ → ℝ → ℝ := fun s y => c * F.src s y
  have hV : lsqAlg P a F V := .mul (.const (-1)) hna
  have hW : lsqAlg P a F W := .add (.add hna' (.mul (.const D) hny)) (hH a haT)
  have hq : lsqAlg P a F q := .mul (.const c) (.jet _ hS.tame_src 0 0)
  have hpq : ∀ s y, psdPrim q s y = c * psdPrim F.src s y := fun s y =>
    intervalIntegral.integral_const_mul _ _
  have hqm : (∫⁻ s in Icc a t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal (|c| * θ) := by
    refine le_trans (le_of_eq ?_) (mass_smul (abs_nonneg c) m₂)
    unfold lsqMass
    simp only [q, abs_mul]
  let E : ℝ → ℝ → ℝ := fun s y => |c| * (ψ s y * |psdPrim F.src s y|) + L * linE F J ζ₁ ζ₂ ψ s y
  have hEm : lsqMass a t E ≤ ENNReal.ofReal (|c| * θ + L * θ) := by
    refine mass_step (abs_nonneg c) hθ.le (by positivity) (.of_cont ht.le ?_)
      (src_mass hFa hθ.le hψ m₂) (mass_smul hL m₁)
    exact hψ.smooth.continuousOn.mul
      (psd_prim_cont ht (alg_slab hS (.jet _ hS.tame_src 0 0))).abs
  have hp : ∀ w : ℝ → ℝ → ℝ, (∀ s ∈ Icc a t, ∀ y, |w s y| ≤ K + 1) → ∀ s ∈ Icc a t, ∀ y,
      |ψ s y * ((fun _ => (1 : ℝ)) (w s y) *
          (f s y + psdPrim q s y + dt V s y + 0 * (U s y + dy V s y) -
            D * (dy U s y + dy (dy V) s y) - dy W s y) -
          D * ((fun _ => (0 : ℝ)) (w s y) * (U s y + dy V s y) ^ 2) -
          (fun _ => (0 : ℝ)) (w s y) * (U s y + dy V s y) * W s y) -
        dy ψ s y * ((fun _ => (1 : ℝ)) (w s y) * W s y)| ≤ E s y := by
    intro w _ s hs' y
    have hs₀ := mem_open hs'
    obtain ⟨z₁, z₂, b₁, b₂⟩ := hnb s (ge hs') y
    obtain ⟨hJ, hN, _⟩ := parts hF (ge hs') y
    have v₁ : dt V s y = (-1) * dt n s y := ((psd_alg_d hS hna hs₀ y).1.const_mul (-1)).deriv
    have v₂ : dy V s = fun y => (-1) * dy n s y :=
      funext fun y => ((psd_alg_d hS hna hs₀ y).2.const_mul (-1)).deriv
    have v₃ : dy (dy V) s y = (-1) * dy (dy n) s y := by
      change deriv (dy V s) y = _
      rw [v₂]
      exact ((psd_alg_d hS hny hs₀ y).2.const_mul (-1)).deriv
    have v₄ : dy W s y = dy n' s y + D * dy (dy n) s y + dy H s y :=
      (((psd_alg_d hS hna' hs₀ y).2.add ((psd_alg_d hS hny hs₀ y).2.const_mul D)).add
        (psd_alg_d hS (hH a haT) hs₀ y).2).deriv
    have hWb : |W s y| ≤ (|C| + D * |C| + k) * J s y := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (n' s y) (D * dy n s y)
      rw [abs_mul, abs_of_pos hD] at this
      have i₁ : |n' s y| ≤ |C| * J s y := by
        linarith [abs_nonneg (n s y), abs_nonneg (dy n s y), abs_nonneg (dy n' s y)]
      have i₂ : |dy n s y| ≤ |C| * J s y := by
        linarith [abs_nonneg (n s y), abs_nonneg (n' s y), abs_nonneg (dy n' s y)]
      have i₃ := mul_le_mul_of_nonneg_left i₂ hD.le
      have i₄ := (hb₁ s (ge hs') y).1
      linarith
    have he := hb₂ s (ge hs') y (hu s hs' y)
    have hkk : k ≤ |C| + D * |C| + k := by linarith [mul_nonneg hD.le hC]
    have hnum := slow_num (p := ψ s y) (d := dy ψ s y) (c := c) (pr := psdPrim F.src s y)
      (k := |C| + D * |C| + k) (hψ.pos s hs' y).le hJ hN (add_nonneg z₁ z₂) (by positivity) b₂
      (he.trans (mul_le_mul_of_nonneg_right hkk (mul_nonneg hN hJ))) hWb
    refine le_trans (le_of_eq ?_) hnum
    congr 1
    rw [v₁, v₃, v₄, hpq, hfe s (ge hs') y]
    ring
  have hclose := wave_close (κ := κ) hκ hheat (K := K) (δ := |c| * θ) (ν := |C| * θ) (ζ := k * θ)
    (g₁ := 1) hS ht hu hψ (hU a haT) (hf a haT) hq hV hW
    (fun s hs' y => heq s (lt_of_le_of_lt (by linarith) (show a - 1 < s from hs')) y)
    (fun s hs' => hl s (ge hs')) (fun s hs' => hd s (ge hs')) (fun s hs' => hfl s (ge hs'))
    (by positivity) hqm (fun s hs' => hZ s (ge hs'))
    (fun s hs' y => by
      obtain ⟨_, _, b₁, _⟩ := hnb s (ge hs') y
      obtain ⟨hJ, hN, _⟩ := parts hF (ge hs') y
      have h := h₂ s hs'.1 y
      change |(-1) * n s y| ≤ _
      rw [abs_mul, abs_neg, abs_one, one_mul]
      have i₁ : |n s y| ≤ |C| * J s y := by
        linarith [abs_nonneg (n' s y), abs_nonneg (dy n s y), abs_nonneg (dy n' s y)]
      exact i₁.trans (mul_le_mul_of_nonneg_left (by linarith) hC))
    (by positivity)
    (by
      have : |c| * θ + |C| * θ ≤ Λ * θ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hθ.le
        unfold Λ
        linarith [mul_nonneg hk hκ, abs_nonneg c]
      rw [hΛθ] at this
      exact this.trans (min_le_right _ _))
    (fun y => ((hb₁ t (ge ⟨ht.le, le_rfl⟩) y).2).trans
      (mul_le_mul_of_nonneg_left (h₂ t ht.le y) hk))
    (G := fun w => w) (G₁ := fun _ => 1) (G₂ := fun _ => 0) (fun w => hasDerivAt_id' w)
    (fun w => hasDerivAt_const w (1 : ℝ)) continuous_const (fun w _ => by simp)
    (ε := |c| * θ + L * θ) (by positivity) hp hEm
  refine ⟨hclose.1, hclose.2.trans ?_⟩
  have h₄ : |c| * θ + L * θ + 1 * (k * θ * κ + 2 * (|c| * θ + |C| * θ)) ≤ Λ * θ := by
    have : 0 ≤ (|c| + |C| + 1) * θ := by positivity
    unfold Λ
    linarith
  rw [hΛθ] at h₄
  refine h₄.trans ((min_le_left _ _).trans (by linarith))

end Late

end PConv

end DiffusionWaves
