-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetingsPart3

public import DiffusionWaves.Fluid.Smooth

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

namespace AcousticAux

noncomputable def meetEnergy (F : Flow) (t : ℝ) : ℝ :=
  sq (F.absDU 1) t +
    (sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t)

lemma meet_sq_nonneg (v : MeetField) (t : ℝ) : 0 ≤ sq v t :=
  integral_nonneg fun _ => sq_nonneg _

lemma meet_energy_nonneg (F : Flow) (t : ℝ) :
    0 ≤ meetEnergy F t :=
  add_nonneg (meet_sq_nonneg _ _)
    (add_nonneg (add_nonneg (meet_sq_nonneg _ _) (meet_sq_nonneg _ _))
      (meet_sq_nonneg _ _))

lemma meet_energy_int {P : FluidPar} {F : Flow} {a b C₀ : ℝ}
    (hr : MeetStationaryRegular P F a b)
    (hd : MeetDissipation C₀ a b F) :
    IntervalIntegrable (meetEnergy F) volume a b ∧
    (∫ t in a..b, meetEnergy F t) ≤ meetDissConstant C₀ := by
  have h₁ : IntervalIntegrable (sq (F.absDU 1)) volume a b := hr.int_U₁.2
  have h₂ : IntervalIntegrable (fun t =>
      sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t)
      volume a b := (hr.int_U₂.2.add hr.int_R.2).add hr.int_R₁.2
  refine ⟨h₁.add h₂, ?_⟩
  unfold meetEnergy meetDissConstant
  rw [intervalIntegral.integral_add h₁ h₂]
  exact add_le_add hd.1 hd.2

lemma meet_sobolev_component {I : Set ℝ} {a b : ℝ}
    {v w z : MeetField} (ho : IsOpen I) (hi : Icc a b ⊆ I)
    (hv : Tame I v) (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b)
    (hw : Integrable (meetSq w t) volume)
    (hz : Integrable (meetSq z t) volume)
    (hvw : ∀ x, |(dy^[j] v) t x| ≤ w t x)
    (hvz : ∀ x, |(dy^[j + 1] v) t x| ≤ z t x)
    {E : ℝ} (he : 2 * sq w t + sq z t ≤ E) (y : ℝ) :
    |(dy^[j] v) t y| ≤ Real.sqrt E := by
  let u := dy^[j] v
  have hs : MeetSmooth I u := (hv.meet_smooth ho).iter_space ho j
  have hd := hs.space ho
  have hlu : MeetL2 a b u := hv.meet_l2 hi 0 j
  have hld : MeetL2 a b (dy u) := by
    have h := hv.meet_l2 hi 0 (j + 1)
    rw [Function.iterate_succ_apply'] at h
    exact h
  obtain ⟨_, hu⟩ := hlu.mass (hs.cont hi)
  obtain ⟨_, hud⟩ := hld.mass (hd.cont hi)
  have hu₁ : sq u t ≤ sq w t := by
    refine integral_mono (hu t ht).1 hw ?_
    intro x
    change u t x ^ 2 ≤ w t x ^ 2
    have hx : |u t x| ≤ w t x := hvw x
    nlinarith only [mul_self_le_mul_self (abs_nonneg _) hx, sq_abs (u t x)]
  have hu₂ : sq (dy u) t ≤ sq z t := by
    refine integral_mono (hud t ht).1 hz ?_
    intro x
    change dy u t x ^ 2 ≤ z t x ^ 2
    have hx := hvz x
    rw [Function.iterate_succ_apply'] at hx
    have hx' : |dy u t x| ≤ z t x := hx
    nlinarith only [mul_self_le_mul_self (abs_nonneg _) hx',
      sq_abs (dy u t x)]
  have hsob : u t y ^ 2 ≤ 2 * sq u t + sq (dy u) t :=
    meet_sobolev (hs.diff_y (hi ht)) ((hd.cont hi).slice ht)
      (hu t ht).1 (hud t ht).1 y
  have hsq : u t y ^ 2 ≤ E := by
    linarith only [hsob, hu₁, hu₂, he]
  have hE := (sq_nonneg (u t y)).trans hsq
  change |u t y| ≤ Real.sqrt E
  nlinarith only [hsq, Real.sq_sqrt hE, Real.sqrt_nonneg E,
    abs_nonneg (u t y), sq_abs (u t y)]

lemma meet_U_components (F : Flow) (j : ℕ) (t y : ℝ) :
    |(dy^[j] F.p') t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.u) t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.w₁) t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.w₂) t y| ≤ F.absDU j t y ∧
    |(dy^[j] F.S) t y| ≤ F.absDU j t y := by
  unfold Flow.absDU
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [abs_nonneg ((dy^[j] F.p') t y),
      abs_nonneg ((dy^[j] F.u) t y), abs_nonneg ((dy^[j] F.w₁) t y),
      abs_nonneg ((dy^[j] F.w₂) t y), abs_nonneg ((dy^[j] F.S) t y)]

lemma meet_R_components (F : Flow) (j : ℕ) (t y : ℝ) :
    |(dy^[j] F.Ru) t y| ≤ F.absDR j t y ∧
    |(dy^[j] F.R₁) t y| ≤ F.absDR j t y ∧
    |(dy^[j] F.R₂) t y| ≤ F.absDR j t y ∧
    |(dy^[j] F.RS) t y| ≤ F.absDR j t y := by
  unfold Flow.absDR
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [abs_nonneg ((dy^[j] F.Ru) t y),
      abs_nonneg ((dy^[j] F.R₁) t y), abs_nonneg ((dy^[j] F.R₂) t y),
      abs_nonneg ((dy^[j] F.RS) t y)]

lemma meet_J_sup {P : FluidPar} {F : Flow} {I : Set ℝ}
    {a b : ℝ} (h : F.Solves P I) (hi : Icc a b ⊆ I)
    (hr : MeetStationaryRegular P F a b)
    {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ) :
    F.J t y ≤ 9 * Real.sqrt (2 * meetEnergy F t) := by
  have he₁ : 2 * sq (F.absDU 1) t + sq (F.absDU 2) t ≤
      2 * meetEnergy F t := by
    unfold meetEnergy
    linarith only [meet_sq_nonneg (F.absDU 2) t,
      meet_sq_nonneg (F.absDR 0) t, meet_sq_nonneg (F.absDR 1) t]
  have he₂ : 2 * sq (F.absDR 0) t + sq (F.absDR 1) t ≤
      2 * meetEnergy F t := by
    unfold meetEnergy
    linarith only [meet_sq_nonneg (F.absDU 1) t,
      meet_sq_nonneg (F.absDU 2) t, meet_sq_nonneg (F.absDR 1) t]
  have hu : ∀ v : MeetField, Tame I v →
      (∀ x, |(dy^[1] v) t x| ≤ F.absDU 1 t x) →
      (∀ x, |(dy^[2] v) t x| ≤ F.absDU 2 t x) →
      |(dy^[1] v) t y| ≤ Real.sqrt (2 * meetEnergy F t) := by
    intro v hv h₁ h₂
    exact meet_sobolev_component h.isOpen hi hv 1 ht
      (hr.int_U₁.1 t ht) (hr.int_U₂.1 t ht) h₁ h₂ he₁ y
  have he : ∀ v : MeetField, Tame I v →
      (∀ x, |(dy^[0] v) t x| ≤ F.absDR 0 t x) →
      (∀ x, |(dy^[1] v) t x| ≤ F.absDR 1 t x) →
      |(dy^[0] v) t y| ≤ Real.sqrt (2 * meetEnergy F t) := by
    intro v hv h₁ h₂
    exact meet_sobolev_component h.isOpen hi hv 0 ht
      (hr.int_R.1 t ht) (hr.int_R₁.1 t ht) h₁ h₂ he₂ y
  have hp := hu _ h.tame_p (fun x => (meet_U_components F 1 t x).1)
    (fun x => (meet_U_components F 2 t x).1)
  have hv := hu _ h.tame_u (fun x => (meet_U_components F 1 t x).2.1)
    (fun x => (meet_U_components F 2 t x).2.1)
  have hw₁ := hu _ h.tame_w₁ (fun x => (meet_U_components F 1 t x).2.2.1)
    (fun x => (meet_U_components F 2 t x).2.2.1)
  have hw₂ := hu _ h.tame_w₂ (fun x => (meet_U_components F 1 t x).2.2.2.1)
    (fun x => (meet_U_components F 2 t x).2.2.2.1)
  have hs := hu _ h.tame_S (fun x => (meet_U_components F 1 t x).2.2.2.2)
    (fun x => (meet_U_components F 2 t x).2.2.2.2)
  have hr₀ := he _ h.tame_Ru (fun x => (meet_R_components F 0 t x).1)
    (fun x => (meet_R_components F 1 t x).1)
  have hr₁ := he _ h.tame_R₁ (fun x => (meet_R_components F 0 t x).2.1)
    (fun x => (meet_R_components F 1 t x).2.1)
  have hr₂ := he _ h.tame_R₂ (fun x => (meet_R_components F 0 t x).2.2.1)
    (fun x => (meet_R_components F 1 t x).2.2.1)
  have hrs := he _ h.tame_RS (fun x => (meet_R_components F 0 t x).2.2.2)
    (fun x => (meet_R_components F 1 t x).2.2.2)
  unfold Flow.J Flow.absDU Flow.absDR
  linarith only [hp, hv, hw₁, hw₂, hs, hr₀, hr₁, hr₂, hrs]

noncomputable def meetErr (F : Flow) (C L : ℝ) (t : ℝ) : ℝ :=
  (9 * (|C| * L)) ^ 2 * (2 * meetEnergy F t)

lemma meet_err_bound {P : FluidPar} {F : Flow} {I : Set ℝ}
    {a b C L : ℝ} (h : F.Solves P I) (hi : Icc a b ⊆ I)
    (hr : MeetStationaryRegular P F a b) (hL : 0 ≤ L)
    {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ)
    (hj : |meetJp P F t y| + |meetJm P F t y| ≤ L * F.J t y) :
    |C| * (|meetJp P F t y| + |meetJm P F t y|) ≤
      Real.sqrt (meetErr F C L t) := by
  have h₁ := mul_le_mul_of_nonneg_left (meet_J_sup h hi hr ht y) hL
  have h₂ := mul_le_mul_of_nonneg_left (hj.trans h₁) (abs_nonneg C)
  unfold meetErr
  rw [Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ 9 * (|C| * L) by positivity)]
  linarith only [h₂]

lemma meet_err_int {P : FluidPar} {F : Flow} {a b C₀ : ℝ}
    (hr : MeetStationaryRegular P F a b)
    (hd : MeetDissipation C₀ a b F) (C L : ℝ) :
    IntervalIntegrable (meetErr F C L) volume a b ∧
    (∀ t ∈ Icc a b, 0 ≤ meetErr F C L t) ∧
    (∫ t in a..b, meetErr F C L t) ≤
      (9 * (|C| * L)) ^ 2 * (2 * meetDissConstant C₀) := by
  obtain ⟨hi, he⟩ := meet_energy_int hr hd
  refine ⟨(hi.const_mul 2).const_mul _, ?_, ?_⟩
  · intro t _
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (meet_energy_nonneg F t))
  · unfold meetErr
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _)

lemma meet_wave_mass {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow}
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b)
    (hr : MeetStationaryRegular P F t₀ t) :
    MeetMass t₀ t (meetWaveWeight P F) (2 * meetRConstant P ^ 2 * C₀) := by
  have hi : Icc t₀ t ⊆ Ioo (t₀ - 1) b := by
    intro s hs
    exact ⟨by linarith only [hs.1], hs.2.trans_lt ht.2⟩
  have hc := meet_weight_cont h.solves hi
  have hm : MeetMass t₀ t (meetSq F.absU) C₀ := by
    intro s hs
    exact ⟨hr.int_U s hs, h.U_sq s ⟨hs.1, hs.2.trans_lt ht.2⟩⟩
  refine (hm.scale (2 * meetRConstant P ^ 2) (by positivity)).dom
    (fun _ hs => hc.slice hs) ?_
  intro s hs y
  obtain ⟨hn, hu⟩ := meet_weight_bound P F (h.solves.p_pos s (hi hs) y)
  rw [abs_of_nonneg hn]
  exact hu

lemma meet_wave_product_cont {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {a b : ℝ} (hi : Icc a b ⊆ I) :
    MeetCont a b (meetSq (F.rp P) * meetSq (F.rm P)) := by
  intro t ht y
  have hp := ((meet_pressure_smooth h).1 t (hi ht) y).continuousAt
  have hu := ((h.tame_u.meet_smooth h.isOpen) t (hi ht) y).continuousAt
  have hx : ContinuousAt (fun z : ℝ × ℝ =>
      2 * Real.sqrt P.γ / (P.γ - 1) *
        (F.p z.1 z.2 ^ ((P.γ - 1) / (2 * P.γ)) - 1)) (t, y) :=
    continuousAt_const.mul
      ((hp.rpow_const (Or.inl (h.p_pos t (hi ht) y).ne')).sub continuousAt_const)
  exact ((hu.add hx).pow 2).mul ((hu.sub hx).pow 2)

lemma meet_wave_product_finite {P : FluidPar} {F : Flow} {I : Set ℝ}
    {a b M : ℝ} (h : F.Solves P I) (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hm : MeetMass a b (meetWaveWeight P F) M)
    (hs : ∀ t ∈ Icc a b, ∀ y, meetWaveWeight P F t y ≤ 1) :
    MeetFinite a b (meetSq (F.rp P) * meetSq (F.rm P)) := by
  have hc := meet_wave_product_cont h hi
  have hn : ∀ t ∈ Icc a b, ∀ y,
      0 ≤ (meetSq (F.rp P) * meetSq (F.rm P)) t y :=
    fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp : MeetMass a b (meetSq (F.rp P) * meetSq (F.rm P)) M := by
    refine hm.dom (fun _ ht => hc.slice ht) ?_
    intro t ht y
    rw [abs_of_nonneg (hn t ht y)]
    have hs' := hs t ht y
    change F.rp P t y ^ 2 + F.rm P t y ^ 2 ≤ 1 at hs'
    change F.rp P t y ^ 2 * F.rm P t y ^ 2 ≤
      F.rp P t y ^ 2 + F.rm P t y ^ 2
    have h₁ : F.rm P t y ^ 2 ≤ 1 := by
      linarith only [hs', sq_nonneg (F.rp P t y)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (F.rp P t y)),
      sq_nonneg (F.rm P t y)]
  exact hp.finite hab hc hn

lemma meet_radius {C ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0 : ℝ), ∀ x y : ℝ, |x| + |y| ≤ r →
      x ∈ Ioo (-ρ) ρ ∧ y ∈ Ioo (-ρ) ρ ∧
      |x| + |y| ≤ 1 ∧ C * (|x| + |y|) ≤ 1 / 4 ∧
      x ^ 2 + y ^ 2 ≤ 1 := by
  let r := min 1 (min (ρ / 2) (1 / (4 * (|C| + 1))))
  have hr : 0 < r := by
    unfold r
    positivity
  refine ⟨r, hr, ?_⟩
  intro x y hxy
  have h₁ := hxy.trans (show r ≤ 1 from min_le_left _ _)
  have h₂ : |x| + |y| ≤ ρ / 2 :=
    hxy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : |x| + |y| ≤ 1 / (4 * (|C| + 1)) :=
    hxy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx : |x| < ρ := by linarith only [h₂, hρ, abs_nonneg y]
  have hy : |y| < ρ := by linarith only [h₂, hρ, abs_nonneg x]
  refine ⟨abs_lt.mp hx, abs_lt.mp hy, h₁, ?_, ?_⟩
  · have hd := (le_div_iff₀ (by positivity : 0 < 4 * (|C| + 1))).mp h₃
    have hn := add_nonneg (abs_nonneg x) (abs_nonneg y)
    linarith only [hd, hn, mul_le_mul_of_nonneg_right (le_abs_self C) hn]
  · have hn := add_nonneg (abs_nonneg x) (abs_nonneg y)
    nlinarith only [mul_self_le_mul_self hn h₁,
      mul_nonneg (abs_nonneg x) (abs_nonneg y), sq_abs x, sq_abs y]

lemma meet_wave_smallness (P : FluidPar) {C₀ r δ : ℝ}
    (hC₀ : 1 ≤ C₀) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t ∈ Ico t₀ b, N t ≤ κ →
      ∀ s ∈ Icc t₀ t, ∀ y, 1 / 2 ≤ F.p s y ∧
        F.absU s y ≤ δ ∧ |F.rp P s y| + |F.rm P s y| ≤ r := by
  have hc : 0 < C₀ := by linarith
  have hR : 0 < meetRConstant P := by
    unfold meetRConstant
    positivity
  let κ := min (1 / (2 * C₀))
    (min (δ / C₀) (r / (2 * meetRConstant P * C₀)))
  have hk : 0 < κ := by
    unfold κ
    positivity
  have hk' : κ ≤ 1 / (2 * C₀) := min_le_left _ _
  have hk₁ : κ < 1 := by
    refine lt_of_le_of_lt hk' ?_
    apply (div_lt_iff₀ (by positivity : 0 < 2 * C₀)).mpr
    linarith
  refine ⟨κ, ⟨hk, hk₁⟩, ?_⟩
  intro t₀ b N₀ N Δ F h t ht hn s hs y
  have hs' : s ∈ Ico t₀ b := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsκ := (h.N_mono hs' ht hs.2).trans hn
  have hp := (meet_small_U hC₀ h ht (hn.trans hk') hs y).2.1
  have hu := (h.U_le s hs' y).1
  have hδ' : N s ≤ δ / C₀ :=
    hsκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr' : N s ≤ r / (2 * meetRConstant P * C₀) :=
    hsκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd := (le_div_iff₀ hc).mp hδ'
  have he := (le_div_iff₀ (by positivity :
    0 < 2 * meetRConstant P * C₀)).mp hr'
  obtain ⟨hx, hy⟩ := meet_r_bound P F
    (show 0 < F.p s y by linarith only [hp])
  refine ⟨hp, by linarith only [hu, hd], ?_⟩
  linarith only [hx, hy, he, mul_le_mul_of_nonneg_left hu hR.le]

lemma meet_pair_abs {a b j k D : ℝ}
    (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |a * j + b * k| ≤ D * (|j| + |k|) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

lemma meet_J_square (F : Flow) (t y : ℝ) :
    F.J t y ^ 2 ≤ 2 * meetDissField F t y := by
  obtain ⟨_, _, h⟩ := meet_diss_point F t y
  unfold Flow.J
  nlinarith only [h, sq_nonneg (F.absDU 1 t y - F.absDR 0 t y)]

lemma meet_flux_quadratic {P : FluidPar} {ρ C : ℝ} {η ξ : MeetField}
    (hq : MeetQuadratic P ρ C η ξ) {x y j k L J w G : ℝ}
    (hx : x ∈ Ioo (-ρ) ρ) (hy : y ∈ Ioo (-ρ) ρ)
    (hs : |x| + |y| ≤ 1) (hc : C * (|x| + |y|) ≤ 1 / 4)
    (hw : x ^ 2 ≤ w) (hj : |j| + |k| ≤ L * J)
    (hG : J ^ 2 ≤ 2 * G) :
    |ξ x y - meetCorrection η x y j k| ≤
      (Real.sqrt P.γ + 2) * w + (|C| * L) ^ 2 * G := by
  obtain ⟨_, hξ, hm, hp⟩ := hq x hx y hy
  have hx₁ : |x| ≤ 1 := by linarith only [hs, abs_nonneg y]
  have hx₂ : x ^ 2 ≤ |x| := by
    nlinarith only [mul_le_mul_of_nonneg_left hx₁ (abs_nonneg x), sq_abs x]
  have h₁ : |deriv (fun r => η r y) x| ≤ |C| * |x| :=
    hp.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  have h₂ : |deriv (η x) y| ≤ |C| * |x| :=
    hm.trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (sq_nonneg x)).trans (mul_le_mul_of_nonneg_left hx₂ (abs_nonneg C)))
  have hcorr : |meetCorrection η x y j k| ≤ |C| * |x| * (L * J) :=
    (meet_pair_abs h₁ h₂).trans
      (mul_le_mul_of_nonneg_left hj (by positivity))
  have hcorr' : |meetCorrection η x y j k| ≤
      x ^ 2 / 2 + (|C| * L) ^ 2 * G := by
    have hu := mul_le_mul_of_nonneg_left hG (sq_nonneg (|C| * L))
    nlinarith only [hcorr, hu, sq_abs x, sq_nonneg (|x| - |C| * L * J)]
  have hξ' : |ξ x y| ≤ Real.sqrt P.γ * x ^ 2 + x ^ 2 / 4 := by
    have he := abs_le.mp (hξ.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x)))
    have hn := mul_nonneg (Real.sqrt_nonneg P.γ) (sq_nonneg x)
    apply abs_le.mpr
    constructor <;> linarith only [he.1, he.2, hn]
  refine (abs_sub _ _).trans ?_
  have hw' := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg P.γ)
  linarith only [hξ', hcorr', hw, hw', sq_nonneg x]

lemma meet_partial_continuous {v : MeetField} {t : ℝ}
    (hv : ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry v) (t, y)) :
    Continuous (dt v t) ∧ Continuous (dy v t) := by
  let B := fderiv ℝ (Function.uncurry v)
  have hb : Continuous (fun y => B (t, y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hf : ContDiffAt ℝ (⊤ : ℕ∞) B (t, y) :=
      (hv y).fderiv_right (by simp)
    have he : ContinuousAt (fun x : ℝ => (t, x)) y :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hf.continuousAt.comp he
  have he₁ : dt v t = fun y => B (t, y) (1, 0) :=
    funext fun y => (meet_partial_t
      ((hv y).differentiableAt (by simp))).deriv
  have he₂ : dy v t = fun y => B (t, y) (0, 1) :=
    funext fun y => (meet_partial_y
      ((hv y).differentiableAt (by simp))).deriv
  rw [he₁, he₂]
  exact ⟨hb.clm_apply continuous_const, hb.clm_apply continuous_const⟩

lemma meet_regular_wave {P : FluidPar} {F : Flow}
    {a b C₀ M L D : ℝ} {d f : MeetField}
    (hr : MeetStationaryRegular P F a b)
    (hd : MeetDissipation C₀ a b F)
    (hm : MeetMass a b (meetWaveWeight P F) M)
    (hw : ∀ t ∈ Icc a b, ∀ y, meetWaveWeight P F t y ≤ 1)
    (hsd : ∀ t ∈ Icc a b, ∀ y,
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry d) (t, y))
    (hsf : ∀ t ∈ Icc a b, ∀ y,
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (t, y))
    (hd₀ : ∀ t ∈ Icc a b, ∀ y,
      0 ≤ d t y ∧ d t y ≤ 2 * meetWaveWeight P F t y)
    (hf : ∀ t ∈ Icc a b, ∀ y,
      |f t y| ≤ (Real.sqrt P.γ + 2) * meetWaveWeight P F t y +
        L ^ 2 * meetDissField F t y)
    (hD : 0 ≤ D)
    (hs : ∀ t ∈ Icc a b, ∀ y,
      |dt d t y + dy f t y| ≤
        D * (meetDissField F t y + meetWaveSource P F t y)) :
    MeetRegular a b d f := by
  have hc : MeetCont a b d := fun t ht y => (hsd t ht y).continuousAt
  have hc' : MeetCont a b f := fun t ht y => (hsf t ht y).continuousAt
  have hmass : MeetMass a b d (2 * M) := by
    refine (hm.scale 2 (by norm_num)).dom (fun _ ht => hc.slice ht) ?_
    intro t ht y
    rw [abs_of_nonneg (hd₀ t ht y).1]
    exact (hd₀ t ht y).2
  have hG := meet_diss_budget hd hr.int_U₁ hr.int_U₂ hr.int_R hr.int_R₁
  obtain ⟨T, hT⟩ := hm.budget
  have hflux := meetBudget_add
    (meetBudget_scale (Real.sqrt P.γ + 2) (by positivity) hT)
    (meetBudget_scale (L ^ 2) (sq_nonneg _) hG)
  have hfi : ∀ t ∈ Icc a b, Integrable (fun y => |f t y|) volume := by
    intro t ht
    obtain ⟨g, _, _, hg⟩ := hflux
    refine (hg t ht).1.mono' (hc'.abs.slice ht).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hf t ht y
  have hmix : MeetFinite a b (meetMixed P F) := hr.entropy.finite
  have hsrc := meetBudget_scale D hD
    (meetBudget_add (meetBudget_scale 2 (by norm_num) hG)
      (meetBudget_of_finite hmix))
  refine ⟨fun t ht y => (hsd t ht y).of_le (by simp),
    fun t ht y => (hsf t ht y).of_le (by simp),
    fun t ht => (hmass t ht).1, ⟨2, ?_⟩,
    ⟨_, meetBudget_mono hflux hfi hf⟩, ?_⟩
  · intro t ht y
    linarith only [(hd₀ t ht y).2, hw t ht y]
  · intro t ht
    obtain ⟨g, _, _, hg⟩ := hsrc
    have hct := (meet_partial_continuous (hsd t ht)).1
    have hcy := (meet_partial_continuous (hsf t ht)).2
    refine (hg t ht).1.mono' (hct.add hcy).abs.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_abs]
    refine (hs t ht y).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have hy := meet_mixed_young (show (0 : ℝ) < 1 by norm_num) P F t y
    rw [inv_one, one_mul, one_mul] at hy
    change meetDissField F t y + meetWaveSource P F t y ≤
      2 * meetDissField F t y + meetMixed P F t y
    linarith only [hy]

structure MeetAcousticPoint (P : FluidPar) (F : Flow)
    (η ξ : MeetField) (L t y : ℝ) : Prop where
  smooth_dp : ContDiffAt ℝ (⊤ : ℕ∞)
    (Function.uncurry (meetAcoustic P F η ξ (fun _ => 0)).dp) (t, y)
  smooth_dm : ContDiffAt ℝ (⊤ : ℕ∞)
    (Function.uncurry (meetAcoustic P F η ξ (fun _ => 0)).dm) (t, y)
  smooth_fp : ContDiffAt ℝ (⊤ : ℕ∞)
    (Function.uncurry (meetAcoustic P F η ξ (fun _ => 0)).fp) (t, y)
  smooth_fm : ContDiffAt ℝ (⊤ : ℕ∞)
    (Function.uncurry (meetAcoustic P F η ξ (fun _ => 0)).fm) (t, y)
  flux : |meetJp P F t y| + |meetJm P F t y| ≤ L * F.J t y
  source_p :
    |dt (meetAcoustic P F η ξ (fun _ => 0)).dp t y +
      dy (meetAcoustic P F η ξ (fun _ => 0)).fp t y| ≤
      L * (meetDissField F t y + meetWaveSource P F t y)
  source_m :
    |dt (meetAcoustic P F η ξ (fun _ => 0)).dm t y +
      dy (meetAcoustic P F η ξ (fun _ => 0)).fm t y| ≤
      L * (meetDissField F t y + meetWaveSource P F t y)

end AcousticAux

end MeetWork

end DiffusionWaves
