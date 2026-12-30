-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupHeat

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

lemma moment_excess {x b : ℝ} (hb : 0 < b) :
    |x| ≤ b + x ^ 20 / b ^ 19 := by
  have hx : 0 ≤ x ^ 20 := by positivity
  rcases le_total |x| b with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hp : b ^ 19 ≤ |x| ^ 19 := by gcongr
    have hpow : |x| ^ 20 = x ^ 20 :=
      (show Even (20 : ℕ) from ⟨10, rfl⟩).pow_abs x
    have he : |x| ≤ x ^ 20 / b ^ 19 := by
      apply (le_div_iff₀ (by positivity : 0 < b ^ 19)).2
      calc
        |x| * b ^ 19 ≤ |x| * |x| ^ 19 :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = |x| ^ 20 := by ring
        _ = x ^ 20 := hpow
    exact he.trans (le_add_of_nonneg_left hb.le)

lemma scalar_estimate {A d₀ : ℝ} (hA : 0 < A) (hd₀ : 0 < d₀) :
    ∃ C > (0 : ℝ), ∀ (W : ScalarMode) (r s M L B a : ℝ),
      d₀ ≤ W.d → 0 < M → M ≤ 1 → 0 ≤ L → 0 ≤ B → 0 < a →
      ScalarBalance W r s → ScalarSize W r s M L A → ScalarStart W r s B →
      ∀ t ∈ Icc r s, ∀ y, |W.v t y| ≤ C * supError L a M B := by
  obtain ⟨C, hC, hc⟩ := heat_average hA hd₀
  refine ⟨C * (1 + A), by positivity, ?_⟩
  intro W r s M L B a hd hM hM₁ hL hB ha he hs hi t ht y
  have htest := hc W r s M L hd hM hM₁ hL he hs t ht
  have ham : 0 < a / M := by positivity
  have htail : 0 ≤ B / (a ^ 20 * M ^ 18) := by positivity
  have herr : 0 ≤ supError L a M B := by
    unfold supError
    positivity
  have hbound : ∀ H : ℝ, 0 ≤ H →
      (∀ v ∈ Icc r t, ∀ x, |W.Q v x| ≤ H) →
      H * Real.sqrt (t - r) ≤ A * (a * M) →
      |W.v t y| ≤ C * (1 + A) * supError L a M B := by
    intro H hH hQ hsmall
    have hz : Integrable (fun _ : ℝ => (0 : ℝ)) volume := integrable_zero _ _ _
    have hv := htest r ⟨le_rfl, ht.1⟩ H (A * L) hH (by positivity) hQ
      (fun _ => 0) hz (fun _ => le_rfl)
      (fun x => by simpa using hs.initial x) (fun _ _ => rfl) y
    simp only [integral_zero, zero_div, add_zero] at hv
    refine hv.trans ?_
    rw [mul_assoc C (1 + A)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold supError
    nlinarith [mul_nonneg hA.le htail, mul_nonneg ha.le hM.le]
  rcases hi with hzero | hmom
  · apply hbound 0 le_rfl
    · intro v hv x
      rw [hzero v ⟨hv.1, hv.2.trans ht.2⟩ x, abs_zero]
    · rw [zero_mul]
      positivity
  · by_cases hshort : t - r ≤ (a / M) ^ 2
    · apply hbound (A * M ^ 2) (by positivity)
      · intro v hv x
        exact hs.quadratic v ⟨hv.1, hv.2.trans ht.2⟩ x
      · have hsqrt : Real.sqrt (t - r) ≤ a / M :=
          (Real.sqrt_le_iff).2 ⟨ham.le, hshort⟩
        calc
          A * M ^ 2 * Real.sqrt (t - r) ≤ A * M ^ 2 * (a / M) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = A * (a * M) := by field_simp
    · let u := t - (a / M) ^ 2
      have hut : u < t := by
        dsimp [u]
        exact sub_lt_self _ (by positivity)
      have hru : r ≤ u := by
        dsimp [u]
        linarith
      have hu : u ∈ Icc r s := ⟨hru, hut.le.trans ht.2⟩
      have htime : Real.sqrt (t - u) = a / M := by
        have htu : t - u = (a / M) ^ 2 := by dsimp [u]; ring
        rw [htu, Real.sqrt_sq ham.le]
      obtain ⟨hint, hmoment⟩ := hmom u hu
      let w : ℝ → ℝ := fun x => W.v u x ^ 20 / (a * M) ^ 19
      have hw : Integrable w volume := hint.div_const _
      have hwn : ∀ x, 0 ≤ w x := by
        intro x
        dsimp [w]
        positivity
      have hwv : ∀ x, |W.v u x| ≤ a * M + w x := by
        intro x
        exact moment_excess (by positivity : 0 < a * M)
      have hQ : ∀ v ∈ Icc u t, ∀ x, |W.Q v x| ≤ A * M ^ 2 := by
        intro v hv x
        exact hs.quadratic v ⟨hru.trans hv.1, hv.2.trans ht.2⟩ x
      have hv := htest u ⟨hru, hut.le⟩ (A * M ^ 2) (a * M)
        (by positivity) (by positivity) hQ w hw hwn hwv
        (fun h => (hut.ne h).elim) y
      have hwint : (∫ x, w x) ≤ B / (a * M) ^ 19 := by
        dsimp [w]
        rw [integral_div]
        exact div_le_div_of_nonneg_right hmoment (by positivity)
      have hwe : (∫ x, w x) / Real.sqrt (t - u) ≤
          B / (a ^ 20 * M ^ 18) := by
        rw [htime]
        calc
          (∫ x, w x) / (a / M) ≤ (B / (a * M) ^ 19) / (a / M) :=
            div_le_div_of_nonneg_right hwint ham.le
          _ = B / (a ^ 20 * M ^ 18) := by
            field_simp
            <;> ring
      have hqe : A * M ^ 2 * Real.sqrt (t - u) = A * (a * M) := by
        rw [htime]
        field_simp
      refine hv.trans ?_
      rw [mul_assoc C (1 + A)]
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [hqe]
      unfold supError
      nlinarith [mul_nonneg hA.le hL, mul_nonneg hA.le htail]

noncomputable def soundDiff (P : FluidPar) : ℝ :=
  (P.μ₁ + (P.γ - 1) * P.α) / 2

noncomputable def soundCorr (P : FluidPar) (c : ℝ) : ℝ :=
  (P.μ₁ - soundDiff P) / c

noncomputable def linPressure (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  F.S t y / P.cp - (F.τ P t y - 1)

noncomputable def uFlux (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  P.μ₁ * dy F.u t y + F.Ru t y

noncomputable def sFlux (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  P.α * (dy F.S t y + dy F.p t y / F.p t y) + F.RS t y

noncomputable def soundMode (P : FluidPar) (F : Flow) (c : ℝ) :
    ScalarMode where
  c := c
  d := soundDiff P
  v := fun t y => F.u t y + 2 * c / (P.γ - 1) *
    (F.p t y ^ ((P.γ - 1) / (2 * P.γ)) - 1)
  z := fun t y => F.u t y + c * linPressure P F t y
  k := fun t y => soundCorr P c * F.u t y + P.α / P.cp * F.S t y
  G := fun t y => uFlux P F t y + c / P.cp * sFlux P F t y +
    (c ^ 2 * linPressure P F t y - F.p' t y)
  Q := fun t y => c ^ 2 * linPressure P F t y - F.p' t y
  E := fun t y =>
    F.Ru t y +
      c / P.cp * (sFlux P F t y - P.α * (dy F.S t y + dy F.p t y)) -
      soundDiff P * (c * dy (linPressure P F) t y - dy F.p t y / c) -
      soundCorr P c * (dt F.u t y + dy F.p t y) -
      P.α / P.cp * dt F.S t y +
      soundDiff P * (soundCorr P c * dy (dy F.u) t y +
        P.α / P.cp * dy (dy F.S) t y)
  f := fun t y => c / P.cp * F.src t y

noncomputable def entropyMode (P : FluidPar) (F : Flow) : ScalarMode where
  c := 0
  d := P.α
  v := F.S
  z := F.S
  k := fun t y => -P.α * F.u t y
  G := sFlux P F
  Q := fun _ _ => 0
  E := fun t y =>
    sFlux P F t y - P.α * (dy F.S t y + dy F.p t y) +
      P.α * (dt F.u t y + dy F.p t y) - P.α ^ 2 * dy (dy F.u) t y
  f := F.src

noncomputable def shearMode (P : FluidPar) (w R : ℝ → ℝ → ℝ) :
    ScalarMode where
  c := 0
  d := P.μ₂
  v := w
  z := w
  k := fun _ _ => 0
  G := fun t y => P.μ₂ * dy w t y + R t y
  Q := fun _ _ => 0
  E := R
  f := fun _ _ => 0

lemma soundDiff_pos (P : FluidPar) : 0 < soundDiff P := by
  have hγ := sub_pos.mpr P.one_lt_γ
  have hμ := P.μ₁_pos
  have hα := P.α_pos
  unfold soundDiff
  positivity

lemma sound_coefficients (P : FluidPar) {c : ℝ} (hc : c ^ 2 = P.γ) :
    P.μ₁ - soundDiff P = c * soundCorr P c ∧
    c / P.cp * P.α + soundCorr P c = soundDiff P / c := by
  have hγ : 0 < P.γ := lt_trans zero_lt_one P.one_lt_γ
  have hc₀ : c ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hc
    exact hγ.ne hc
  constructor
  · unfold soundCorr
    field_simp
  · have hp : c / P.cp * P.α * c = (P.γ - 1) * P.α := by
      calc
        c / P.cp * P.α * c = c ^ 2 * (P.γ - 1) * P.α / P.γ := by
          unfold FluidPar.cp
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
          ring
        _ = (P.γ - 1) * P.α := by
          rw [hc]
          field_simp
    apply (eq_div_iff hc₀).2
    rw [add_mul, hp]
    unfold soundCorr
    rw [div_mul_cancel₀ _ hc₀]
    unfold soundDiff
    ring

lemma tame_slices {J : Set ℝ} {g : ℝ → ℝ → ℝ} {t y : ℝ}
    (hJ : IsOpen J) (hg : Tame J g) (ht : t ∈ J) :
    DifferentiableAt ℝ (fun s => g s y) t ∧
    DifferentiableAt ℝ (g t) y ∧ DifferentiableAt ℝ (dy g t) y := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (t, y) :=
    hg.1.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)
  have h₂ : ContDiffAt ℝ 2 (Function.uncurry g) (t, y) :=
    h.of_le (by norm_num)
  have htime : ContDiffAt ℝ 2 (fun s => g s y) t := by
    have hc := h₂.comp t (show ContDiffAt ℝ 2 (fun s : ℝ => (s, y)) t by fun_prop)
    exact hc
  have hspace : ContDiffAt ℝ 2 (g t) y := by
    have hc := h₂.comp y (show ContDiffAt ℝ 2 (fun x : ℝ => (t, x)) y by fun_prop)
    exact hc
  have hd : ContDiffAt ℝ 1 (deriv (g t)) y := by
    simpa only [derivWithin_univ] using
      hspace.derivWithin (m := 1) (by norm_num)
  exact ⟨htime.differentiableAt (by norm_num),
    hspace.differentiableAt (by norm_num), hd.differentiableAt (by norm_num)⟩

lemma pressure_slices {P : FluidPar} {F : Flow} {J : Set ℝ}
    (hs : F.Solves P J) {t : ℝ} (ht : t ∈ J) (y : ℝ) :
    DifferentiableAt ℝ (fun s => F.p s y) t ∧
    DifferentiableAt ℝ (F.p t) y ∧ DifferentiableAt ℝ (dy F.p t) y := by
  have hp : F.p = fun s x => F.p' s x + 1 := by
    funext s x
    simp [Flow.p']
  obtain ⟨h₁, h₂, h₃⟩ := tame_slices (y := y) hs.isOpen hs.tame_p ht
  have hd : dy F.p t = dy F.p' t := by
    funext x
    have hx := (tame_slices (y := x) hs.isOpen hs.tame_p ht).2.1
    change deriv (F.p t) x = deriv (F.p' t) x
    rw [hp]
    exact (hx.hasDerivAt.add_const 1).deriv
  rw [hd]
  refine ⟨?_, ?_, h₃⟩
  · rw [hp]
    exact h₁.add_const _
  · rw [hp]
    exact h₂.add_const _

lemma tau_slices {P : FluidPar} {F : Flow} {J : Set ℝ}
    (hs : F.Solves P J) {t : ℝ} (ht : t ∈ J) (y : ℝ) :
    DifferentiableAt ℝ (fun s => F.τ P s y) t ∧
    DifferentiableAt ℝ (F.τ P t) y := by
  obtain ⟨hpt, hpy, _⟩ := pressure_slices hs ht y
  obtain ⟨hst, hsy, _⟩ := tame_slices (y := y) hs.isOpen hs.tame_S ht
  have hp := (hs.p_pos t ht y).ne'
  constructor
  · exact (hpt.rpow_const (Or.inl hp)).mul (hst.div_const P.cp).exp
  · exact (hpy.rpow_const (Or.inl hp)).mul (hsy.div_const P.cp).exp

lemma flux_slices {P : FluidPar} {F : Flow} {J : Set ℝ}
    (hs : F.Solves P J) {t : ℝ} (ht : t ∈ J) (y : ℝ) :
    DifferentiableAt ℝ (uFlux P F t) y ∧
    DifferentiableAt ℝ (sFlux P F t) y := by
  have hu := (tame_slices (y := y) hs.isOpen hs.tame_u ht).2.2
  have hS := (tame_slices (y := y) hs.isOpen hs.tame_S ht).2.2
  have hRu := (tame_slices (y := y) hs.isOpen hs.tame_Ru ht).2.1
  have hRS := (tame_slices (y := y) hs.isOpen hs.tame_RS ht).2.1
  obtain ⟨_, hp, hdp⟩ := pressure_slices hs ht y
  exact ⟨(hu.const_mul P.μ₁).add hRu,
    ((hS.add (hdp.div hp (hs.p_pos t ht y).ne')).const_mul P.α).add hRS⟩

lemma sound_balance {P : FluidPar} {F : Flow} {J : Set ℝ}
    (hs : F.Solves P J) {r s c : ℝ} (hI : Icc r s ⊆ J)
    (hc : c ^ 2 = P.γ) : ScalarBalance (soundMode P F c) r s := by
  intro t ht y
  have hj := hI ht
  obtain ⟨hut, huy, hud⟩ := tame_slices (y := y) hs.isOpen hs.tame_u hj
  obtain ⟨hst, hsy, hsd⟩ := tame_slices (y := y) hs.isOpen hs.tame_S hj
  obtain ⟨hτt, hτy⟩ := tau_slices hs hj y
  obtain ⟨hgu, hgs⟩ := flux_slices hs hj y
  obtain ⟨_, hpy, _⟩ := pressure_slices hs hj y
  have hpt : HasDerivAt (fun v => linPressure P F v y)
      (dt F.S t y / P.cp - dt (F.τ P) t y) t :=
    (hst.hasDerivAt.div_const P.cp).sub (hτt.hasDerivAt.sub_const 1)
  have hpy' : DifferentiableAt ℝ (linPressure P F t) y :=
    (hsy.div_const P.cp).sub (hτy.sub_const 1)
  have hqt : HasDerivAt (fun x => c ^ 2 * linPressure P F t x - F.p' t x)
      (c ^ 2 * dy (linPressure P F) t y - dy F.p t y) y :=
    (hpy'.hasDerivAt.const_mul (c ^ 2)).sub (hpy.hasDerivAt.sub_const 1)
  have hG : HasDerivAt ((soundMode P F c).G t)
      (dy (uFlux P F) t y + c / P.cp * dy (sFlux P F) t y +
        (c ^ 2 * dy (linPressure P F) t y - dy F.p t y)) y :=
    (hgu.hasDerivAt.add (hgs.hasDerivAt.const_mul (c / P.cp))).add hqt
  have hzt : dt (soundMode P F c).z t y =
      dt F.u t y + c * (dt F.S t y / P.cp - dt (F.τ P) t y) :=
    (hut.hasDerivAt.add (hpt.const_mul c)).deriv
  have hzy : dy (soundMode P F c).z t y =
      dy F.u t y + c * dy (linPressure P F) t y :=
    (huy.hasDerivAt.add (hpy'.hasDerivAt.const_mul c)).deriv
  have hgy : dy (soundMode P F c).G t y =
      dy (uFlux P F) t y + c / P.cp * dy (sFlux P F) t y +
        (c ^ 2 * dy (linPressure P F) t y - dy F.p t y) := hG.deriv
  have hkt : dt (soundMode P F c).k t y =
      soundCorr P c * dt F.u t y + P.α / P.cp * dt F.S t y :=
    ((hut.hasDerivAt.const_mul (soundCorr P c)).add
      (hst.hasDerivAt.const_mul (P.α / P.cp))).deriv
  have hky : ∀ x, dy (soundMode P F c).k t x =
      soundCorr P c * dy F.u t x + P.α / P.cp * dy F.S t x := by
    intro x
    have hu := (tame_slices (y := x) hs.isOpen hs.tame_u hj).2.1
    have hS := (tame_slices (y := x) hs.isOpen hs.tame_S hj).2.1
    exact ((hu.hasDerivAt.const_mul (soundCorr P c)).add
      (hS.hasDerivAt.const_mul (P.α / P.cp))).deriv
  have hkyy : dy (dy (soundMode P F c).k) t y =
      soundCorr P c * dy (dy F.u) t y + P.α / P.cp * dy (dy F.S) t y := by
    change deriv (dy (soundMode P F c).k t) y = _
    rw [funext hky]
    exact ((hud.hasDerivAt.const_mul (soundCorr P c)).add
      (hsd.hasDerivAt.const_mul (P.α / P.cp))).deriv
  refine ⟨hG.differentiableAt, ?_, ?_⟩
  · rw [hzt, hzy, hgy]
    have hu : dt F.u t y + dy F.p t y = dy (uFlux P F) t y :=
      hs.eq_u t hj y
    have hS : dt F.S t y = dy (sFlux P F) t y + F.src t y :=
      hs.eq_S t hj y
    rw [hs.eq_τ t hj y, hS, ← hu]
    dsimp only [soundMode]
    ring
  · rw [hzy, hkt, hky y, hkyy]
    obtain ⟨h₁, h₂⟩ := sound_coefficients P hc
    dsimp only [soundMode, uFlux]
    linear_combination (dy F.u t y) * h₁ + (dy F.p t y) * h₂

lemma entropy_balance {P : FluidPar} {F : Flow} {J : Set ℝ}
    (hs : F.Solves P J) {r s : ℝ} (hI : Icc r s ⊆ J) :
    ScalarBalance (entropyMode P F) r s := by
  intro t ht y
  have hj := hI ht
  obtain ⟨hut, _, hud⟩ := tame_slices (y := y) hs.isOpen hs.tame_u hj
  have hkt : dt (entropyMode P F).k t y = -P.α * dt F.u t y :=
    (hut.hasDerivAt.const_mul (-P.α)).deriv
  have hky : ∀ x, dy (entropyMode P F).k t x = -P.α * dy F.u t x := by
    intro x
    have hu := (tame_slices (y := x) hs.isOpen hs.tame_u hj).2.1
    exact (hu.hasDerivAt.const_mul (-P.α)).deriv
  have hkyy : dy (dy (entropyMode P F).k) t y = -P.α * dy (dy F.u) t y := by
    change deriv (dy (entropyMode P F).k t) y = _
    rw [funext hky]
    exact (hud.hasDerivAt.const_mul (-P.α)).deriv
  refine ⟨(flux_slices hs hj y).2, ?_, ?_⟩
  · dsimp only [entropyMode]
    rw [zero_mul, add_zero]
    exact hs.eq_S t hj y
  · rw [hkt, hkyy]
    dsimp only [entropyMode]
    ring

lemma shear_balance (P : FluidPar) {J : Set ℝ} (hJ : IsOpen J)
    {w R : ℝ → ℝ → ℝ} (hw : Tame J w) (hR : Tame J R)
    (he : ∀ t ∈ J, ∀ y,
      dt w t y = dy (fun s x => P.μ₂ * dy w s x + R s x) t y)
    {r s : ℝ} (hI : Icc r s ⊆ J) :
    ScalarBalance (shearMode P w R) r s := by
  intro t ht y
  have hj := hI ht
  have hd := (tame_slices (y := y) hJ hw hj).2.2
  have hr := (tame_slices (y := y) hJ hR hj).2.1
  refine ⟨(hd.const_mul P.μ₂).add hr, ?_, ?_⟩
  · dsimp only [shearMode]
    rw [zero_mul, add_zero, add_zero]
    exact he t hj y
  · have hz : dy (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
      funext v x
      simp [dy]
    simp [shearMode, dt, hz]

lemma XI_le_scale {t₀ N₀ : ℝ} {N : ℝ → ℝ} {r s δ : ℝ}
    (h₀ : 0 < N₀) (h₁ : N₀ < 1) (hr : N₀ ≤ N r)
    (hs : 0 ≤ N s) (hd : 0 ≤ δ) :
    XI t₀ N₀ N δ r s ≤ supScale (N r) (N s) δ ^ 2 := by
  have hx := h₀.le.trans hr
  have hfirst : (if r = t₀ then N₀ ^ 4 else N r ^ 2) ≤ N r ^ 2 := by
    split
    · have hsq : N₀ ^ 2 ≤ N₀ := by nlinarith
      calc
        N₀ ^ 4 = (N₀ ^ 2) ^ 2 := by ring
        _ ≤ N r ^ 2 := by gcongr; exact hsq.trans hr
    · exact le_rfl
  unfold XI supScale
  rw [← Real.sqrt_eq_rpow]
  have hcross : 0 ≤ N r * (Real.sqrt δ * N s) := by positivity
  calc
    _ ≤ N r ^ 2 + N s ^ 2 * δ := add_le_add_left hfirst _
    _ ≤ (N r + Real.sqrt δ * N s) ^ 2 := by
      nlinarith [congrArg (fun x : ℝ => N s ^ 2 * x) (Real.sq_sqrt hd)]
    _ ≤ (N r + (Real.sqrt δ + N s) * N s) ^ 2 := by
      gcongr
      exact le_add_of_nonneg_right hs

lemma scale_le {x m δ : ℝ} (hx : x ≤ m) (hm : 0 ≤ m)
    (hm₁ : m ≤ 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    supScale x m δ ≤ 3 * m := by
  have hs : Real.sqrt δ ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa⟩
  unfold supScale
  rw [← Real.sqrt_eq_rpow]
  nlinarith [mul_le_mul_of_nonneg_right hs hm]

lemma tame_square {J : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Tame J g) {t : ℝ} (ht : t ∈ J) (j : ℕ) :
    Integrable (fun y => (dy^[j] g) t y ^ 2) volume := by
  obtain ⟨_, h⟩ := hg.2 0 j {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  exact (h t (mem_singleton t)).1

lemma square_add_abs {f g : ℝ → ℝ}
    (hf : Integrable (fun y => f y ^ 2) volume)
    (hg : Integrable (fun y => g y ^ 2) volume)
    (hn : ∀ y, 0 ≤ f y) :
    Integrable (fun y => (f y + |g y|) ^ 2) volume := by
  have mf : AEStronglyMeasurable f volume := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (hn _)]
      using Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have mg : AEStronglyMeasurable (fun y => |g y|) volume := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs]
      using Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable
  refine ((hf.add hg).const_mul 2).mono' ((mf.add mg).pow 2) ?_
  filter_upwards with y
  change ‖(f y + |g y|) ^ 2‖ ≤ 2 * (f y ^ 2 + g y ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f y - |g y|), sq_abs (g y)]

lemma fluid_squares {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {t : ℝ} (ht : t ∈ J) (j : ℕ) :
    Integrable (fun y => F.absDU j t y ^ 2) volume ∧
    Integrable (fun y => F.absDR j t y ^ 2) volume := by
  have hp : Integrable (fun y => |(dy^[j] F.p') t y| ^ 2) volume := by
    simpa only [sq_abs] using tame_square h.tame_p ht j
  have hu := square_add_abs hp (tame_square h.tame_u ht j) (fun _ => abs_nonneg _)
  have hw₁ := square_add_abs hu (tame_square h.tame_w₁ ht j) (fun _ => by positivity)
  have hw₂ := square_add_abs hw₁ (tame_square h.tame_w₂ ht j) (fun _ => by positivity)
  have hS := square_add_abs hw₂ (tame_square h.tame_S ht j) (fun _ => by positivity)
  have hRu : Integrable (fun y => |(dy^[j] F.Ru) t y| ^ 2) volume := by
    simpa only [sq_abs] using tame_square h.tame_Ru ht j
  have hR₁ := square_add_abs hRu (tame_square h.tame_R₁ ht j) (fun _ => abs_nonneg _)
  have hR₂ := square_add_abs hR₁ (tame_square h.tame_R₂ ht j) (fun _ => by positivity)
  have hRS := square_add_abs hR₂ (tame_square h.tame_RS ht j) (fun _ => by positivity)
  exact ⟨hS, hRS⟩

lemma point_square {g G D : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (hG : Integrable G volume) (hD : Integrable D volume)
    (hgG : ∀ x, g x ^ 2 ≤ G x)
    (hdD : ∀ x, deriv g x ^ 2 ≤ D x) (y : ℝ) :
    g y ^ 2 ≤ 2 * (∫ x, G x) + ∫ x, D x := by
  have hGn : ∀ x, 0 ≤ G x := fun x => (sq_nonneg _).trans (hgG x)
  have hDn : ∀ x, 0 ≤ D x := fun x => (sq_nonneg _).trans (hdD x)
  have hc : ∀ x, |2 * g x * deriv g x| ≤ G x + D x := by
    intro x
    rw [abs_le]
    constructor <;>
      nlinarith [hgG x, hdD x, sq_nonneg (g x + deriv g x),
        sq_nonneg (g x - deriv g x)]
  have hi : Integrable (fun x => 2 * g x * deriv g x) volume := by
    refine (hG.add hD).mono' ?_ ?_
    · exact ((measurable_const.mul hg.continuous.measurable).mul
        (measurable_deriv g)).aestronglyMeasurable
    · filter_upwards with x
      exact (Real.norm_eq_abs _).trans_le (hc x)
  have hd : ∀ x, HasDerivAt (fun z => g z ^ 2) (2 * g x * deriv g x) x := by
    intro x
    have h : HasDerivAt (fun z => g z ^ 2) _ x := (hg x).hasDerivAt.pow 2
    simpa using h
  have hpoint : ∀ x ∈ Icc y (y + 1),
      g y ^ 2 - ((∫ z, G z) + ∫ z, D z) ≤ G x := by
    intro x hx
    have he : (∫ z in y..x, 2 * g z * deriv g z) = g x ^ 2 - g y ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
        hi.intervalIntegrable
    rw [intervalIntegral.integral_of_le hx.1] at he
    have hbound : (∫ z in Ioc y x, -(2 * g z * deriv g z)) ≤
        ∫ z, G z + D z := by
      calc
        _ ≤ ∫ z in Ioc y x, G z + D z :=
          integral_mono hi.neg.integrableOn (hG.add hD).integrableOn
            (fun z => (neg_le_abs _).trans (hc z))
        _ ≤ ∫ z, G z + D z :=
          setIntegral_le_integral (hG.add hD)
            (ae_of_all _ (fun z => add_nonneg (hGn z) (hDn z)))
    rw [integral_neg, he, integral_add hG hD] at hbound
    linarith [hgG x]
  have hy : y ≤ y + 1 := by linarith
  have hconst : IntervalIntegrable
      (fun _ : ℝ => g y ^ 2 - ((∫ z, G z) + ∫ z, D z)) volume y (y + 1) :=
    intervalIntegrable_const
  have havg := intervalIntegral.integral_mono_on hy hconst hG.intervalIntegrable hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show y + 1 - y = 1 by ring, one_mul,
    intervalIntegral.integral_of_le hy] at havg
  have hle : (∫ z in Ioc y (y + 1), G z) ≤ ∫ z, G z :=
    setIntegral_le_integral hG (ae_of_all _ hGn)
  linarith

lemma gradient_bound {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {t C L : ℝ} (ht : t ∈ J)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (he : sq (F.absDU 1) t + sq (F.absDU 2) t + sq (F.absDR 0) t ≤ C * L ^ 2)
    (y : ℝ) : F.absDU 1 t y ≤ 5 * (C + 1) * L := by
  have hG := (fluid_squares h ht 1).1
  have hD := (fluid_squares h ht 2).1
  have hn₂ : 0 ≤ sq (F.absDU 2) t := integral_nonneg (fun _ => sq_nonneg _)
  have hnR : 0 ≤ sq (F.absDR 0) t := integral_nonneg (fun _ => sq_nonneg _)
  have part : ∀ g : ℝ → ℝ → ℝ, Tame J g →
      (∀ j : ℕ, ∀ x, |(dy^[j] g) t x| ≤ F.absDU j t x) →
      |dy g t y| ≤ (C + 1) * L := by
    intro g hg hpart
    have hdiff : Differentiable ℝ (dy g t) :=
      fun x => (tame_slices (y := x) h.isOpen hg ht).2.2
    have hd₁ : ∀ x, dy g t x ^ 2 ≤ F.absDU 1 t x ^ 2 := by
      intro x
      rw [← sq_abs (dy g t x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpart 1 x) 2
    have hd₂ : ∀ x, deriv (dy g t) x ^ 2 ≤ F.absDU 2 t x ^ 2 := by
      intro x
      rw [← sq_abs (deriv (dy g t) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpart 2 x) 2
    have hpt : dy g t y ^ 2 ≤ 2 * sq (F.absDU 1) t + sq (F.absDU 2) t :=
      point_square hdiff hG hD hd₁ hd₂ y
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [hpt, he, hn₂, hnR, sq_nonneg (C * L), sq_nonneg L]
  have pieces (j : ℕ) (x : ℝ) :
      |(dy^[j] F.p') t x| ≤ F.absDU j t x ∧
      |(dy^[j] F.u) t x| ≤ F.absDU j t x ∧
      |(dy^[j] F.w₁) t x| ≤ F.absDU j t x ∧
      |(dy^[j] F.w₂) t x| ≤ F.absDU j t x ∧
      |(dy^[j] F.S) t x| ≤ F.absDU j t x := by
    unfold Flow.absDU
    have hp := abs_nonneg ((dy^[j] F.p') t x)
    have hu := abs_nonneg ((dy^[j] F.u) t x)
    have hw₁ := abs_nonneg ((dy^[j] F.w₁) t x)
    have hw₂ := abs_nonneg ((dy^[j] F.w₂) t x)
    have hS := abs_nonneg ((dy^[j] F.S) t x)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hp := part F.p' h.tame_p (fun j x => (pieces j x).1)
  have hu := part F.u h.tame_u (fun j x => (pieces j x).2.1)
  have hw₁ := part F.w₁ h.tame_w₁ (fun j x => (pieces j x).2.2.1)
  have hw₂ := part F.w₂ h.tame_w₂ (fun j x => (pieces j x).2.2.2.1)
  have hS := part F.S h.tame_S (fun j x => (pieces j x).2.2.2.2)
  change |dy F.p' t y| + |dy F.u t y| + |dy F.w₁ t y| +
    |dy F.w₂ t y| + |dy F.S t y| ≤ _
  linarith only [hp, hu, hw₁, hw₂, hS]

noncomputable def soundJump (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) * (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

lemma soundJump_bounds (P : FluidPar) :
    ∃ R ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ p : ℝ, |p - 1| ≤ ε →
      |soundJump P p| ≤ R * |p - 1| ∧ |p - 1| ≤ R * |soundJump P p| := by
  have hγ : 0 < P.γ := zero_lt_one.trans P.one_lt_γ
  have hγ₁ := sub_pos.mpr P.one_lt_γ
  let e := (P.γ - 1) / (2 * P.γ)
  let a := 2 * Real.sqrt P.γ / (P.γ - 1)
  let m := a * e
  have hm : 0 < m := by dsimp [m, a, e]; positivity
  have hp : HasDerivAt (fun x : ℝ => x ^ e) e 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).rpow_const
      (p := e) (Or.inl one_ne_zero)
  have hj : HasDerivAt (soundJump P) m 1 :=
    (hp.sub_const 1).const_mul a
  have hlim : Tendsto (slope (soundJump P) 1) (𝓝[≠] 1) (𝓝 m) :=
    hasDerivAt_iff_tendsto_slope.mp hj
  have hn : {x : ℝ | x ∈ ({1} : Set ℝ)ᶜ →
      slope (soundJump P) 1 x ∈ Ioo (m / 2) (2 * m)} ∈ 𝓝 (1 : ℝ) :=
    eventually_nhdsWithin_iff.mp
      (hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  let R := 1 + 2 * m + 2 / m
  have hR : 1 ≤ R := by dsimp [R]; linarith [show 0 < 2 / m by positivity]
  refine ⟨R, hR, ε / 2, by positivity, ?_⟩
  intro x hx
  by_cases he : x = 1
  · subst x
    simp [soundJump]
  have hmem : x ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  have hs : slope (soundJump P) 1 x ∈ Ioo (m / 2) (2 * m) :=
    hball hmem he
  have hj₁ : soundJump P 1 = 0 := by simp [soundJump]
  rw [slope_def_field, hj₁, sub_zero] at hs
  have hpos : 0 < soundJump P x / (x - 1) := by linarith [hs.1]
  have heq : soundJump P x / (x - 1) * |x - 1| = |soundJump P x| := by
    rw [← abs_of_pos hpos, ← abs_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
  have hl := mul_le_mul_of_nonneg_right hs.1.le (abs_nonneg (x - 1))
  have hu := mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg (x - 1))
  rw [heq] at hl hu
  constructor
  · refine hu.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    dsimp [R]
    linarith [show 0 < 2 / m by positivity]
  · have hrev : |x - 1| ≤ 2 / m * |soundJump P x| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith
    refine hrev.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    dsimp [R]
    linarith

lemma moment_integrable {v u p : ℝ → ℝ} {R D : ℝ}
    (hv : Continuous v)
    (hu : Integrable (fun y => u y ^ 2) volume)
    (hp : Integrable (fun y => p y ^ 2) volume)
    (h₁ : ∀ y, |v y| ≤ |u y| + R * |p y|)
    (h₂ : ∀ y, |v y| ≤ D) :
    Integrable (fun y => v y ^ 20) volume := by
  refine ((hu.add (hp.const_mul (R ^ 2))).const_mul (2 * D ^ 18)).mono'
    (hv.pow 20).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖v y ^ 20‖ ≤ 2 * D ^ 18 * (u y ^ 2 + R ^ 2 * p y ^ 2)
  rw [Real.norm_eq_abs, abs_pow]
  have hs : |v y| ^ 2 ≤ 2 * (u y ^ 2 + R ^ 2 * p y ^ 2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (h₁ y) 2
    have hdiff := sq_nonneg (|u y| - R * |p y|)
    have he : (R * |p y|) ^ 2 = R ^ 2 * p y ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith only [hsq, hdiff, he, sq_abs (u y)]
  calc
    |v y| ^ 20 = |v y| ^ 18 * |v y| ^ 2 := by ring
    _ ≤ D ^ 18 * (2 * (u y ^ 2 + R ^ 2 * p y ^ 2)) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h₂ y) 18) hs
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma sound_slice {P : FluidPar} {F : Flow} {J : Set ℝ}
    (h : F.Solves P J) {t R D B : ℝ} (ht : t ∈ J) (hR : 1 ≤ R)
    (hj : ∀ y, |soundJump P (F.p t y)| ≤ R * |F.p' t y| ∧
      |F.p' t y| ≤ R * |soundJump P (F.p t y)|)
    (hU : ∀ y, F.absU t y ≤ D) (hY : F.Y P t ≤ B) :
    (∀ y,
      |(soundMode P F (Real.sqrt P.γ)).v t y| ≤ (1 + R) * F.absU t y ∧
      |(soundMode P F (-Real.sqrt P.γ)).v t y| ≤ (1 + R) * F.absU t y ∧
      |F.p' t y| ≤ R * (|(soundMode P F (Real.sqrt P.γ)).v t y| +
        |(soundMode P F (-Real.sqrt P.γ)).v t y|)) ∧
    (Integrable (fun y => (soundMode P F (Real.sqrt P.γ)).v t y ^ 20) volume ∧
      (∫ y, (soundMode P F (Real.sqrt P.γ)).v t y ^ 20) ≤ B) ∧
    (Integrable (fun y => (soundMode P F (-Real.sqrt P.γ)).v t y ^ 20) volume ∧
      (∫ y, (soundMode P F (-Real.sqrt P.γ)).v t y ^ 20) ≤ B) := by
  let v := (soundMode P F (Real.sqrt P.γ)).v t
  let w := (soundMode P F (-Real.sqrt P.γ)).v t
  have hR₀ : 0 ≤ R := by linarith
  have hv (y : ℝ) : v y = F.u t y + soundJump P (F.p t y) := rfl
  have hw (y : ℝ) : w y = F.u t y - soundJump P (F.p t y) := by
    dsimp only [w, soundMode, soundJump]
    ring
  have h₁ (y : ℝ) : |v y| ≤ |F.u t y| + R * |F.p' t y| := by
    rw [hv]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hj y).1)
  have h₂ (y : ℝ) : |w y| ≤ |F.u t y| + R * |F.p' t y| := by
    rw [hw]
    exact (abs_sub _ _).trans (add_le_add le_rfl (hj y).1)
  have h₃ (y : ℝ) : |F.u t y| + R * |F.p' t y| ≤ (1 + R) * F.absU t y := by
    have hu : |F.u t y| ≤ F.absU t y := by
      unfold Flow.absU
      linarith [abs_nonneg (F.p' t y), abs_nonneg (F.w₁ t y),
        abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
    have hp : |F.p' t y| ≤ F.absU t y := by
      unfold Flow.absU
      linarith [abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y),
        abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
    rw [add_mul, one_mul]
    exact add_le_add hu (mul_le_mul_of_nonneg_left hp hR₀)
  have hbound (y : ℝ) := (h₃ y).trans
    (mul_le_mul_of_nonneg_left (hU y) (by positivity))
  have hc : Continuous (fun y => soundJump P (F.p t y)) := by
    apply Differentiable.continuous (𝕜 := ℝ)
    intro y
    have hp := (pressure_slices h ht y).2.1
    have hr : DifferentiableAt ℝ
        (fun x => F.p t x ^ ((P.γ - 1) / (2 * P.γ))) y :=
      hp.rpow_const (Or.inl (h.p_pos t ht y).ne')
    exact (hr.sub_const 1).const_mul _
  have hcu : Continuous (F.u t) :=
    (show Differentiable ℝ (F.u t) from
      fun y => (tame_slices (y := y) h.isOpen h.tame_u ht).2.1).continuous
  have hcv : Continuous v := hcu.add hc
  have hcw : Continuous w := by
    rw [funext hw]
    exact hcu.sub hc
  have hu : Integrable (fun y => F.u t y ^ 2) volume := tame_square h.tame_u ht 0
  have hp : Integrable (fun y => F.p' t y ^ 2) volume := tame_square h.tame_p ht 0
  have hi₁ := moment_integrable hcv hu hp h₁ (fun y => (h₁ y).trans (hbound y))
  have hi₂ := moment_integrable hcw hu hp h₂ (fun y => (h₂ y).trans (hbound y))
  have hsum : (∫ y, v y ^ 20) + (∫ y, w y ^ 20) ≤ B := by
    rw [← integral_add hi₁ hi₂, funext hw]
    exact hY
  have hn₁ : 0 ≤ ∫ y, v y ^ 20 := integral_nonneg (fun _ => by positivity)
  have hn₂ : 0 ≤ ∫ y, w y ^ 20 := integral_nonneg (fun _ => by positivity)
  refine ⟨?_, ⟨hi₁, by change (∫ y, v y ^ 20) ≤ B; linarith⟩,
    ⟨hi₂, by change (∫ y, w y ^ 20) ≤ B; linarith⟩⟩
  intro y
  refine ⟨(h₁ y).trans (h₃ y), (h₂ y).trans (h₃ y), ?_⟩
  have hdiff : v y - w y = 2 * soundJump P (F.p t y) := by
    rw [hv, hw]
    ring
  have hab := abs_sub (v y) (w y)
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hab
  refine (hj y).2.trans (mul_le_mul_of_nonneg_left ?_ hR₀)
  change |soundJump P (F.p t y)| ≤ |v y| + |w y|
  linarith [abs_nonneg (soundJump P (F.p t y))]

noncomputable def fluidRate (F : Flow) (a t y : ℝ) : ℝ :=
  a * F.absDU 1 t y ^ 2 +
    (F.absDU 2 t y ^ 2 + F.absDR 0 t y ^ 2 + F.absDR 1 t y ^ 2)

end SupWork

end DiffusionWaves
