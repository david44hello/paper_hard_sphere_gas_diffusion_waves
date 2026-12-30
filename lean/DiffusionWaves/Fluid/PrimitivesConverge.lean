-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.CrossZero

public import DiffusionWaves.Fluid.LinearZero

public import DiffusionWaves.Fluid.LateSquare

public import DiffusionWaves.Fluid.WaveMass

public import DiffusionWaves.Fluid.WaveEquation

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxE

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxH

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxS

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- The five diffusion waves with the masses `m i`, in the mass coordinate. -/
noncomputable def starWave (P : FluidPar) (m : Fin 5 → ℝ) (i : Fin 5) (t y : ℝ) : ℝ :=
  match i with
  | 0 => soundWave P.γ P.D (m 0) t (y - Real.sqrt P.γ * t)
  | 1 => soundWave P.γ P.D (m 1) t (y + Real.sqrt P.γ * t)
  | 2 => heatWave P.α (m 2) t y
  | 3 => heatWave P.μ₂ (m 3) t y
  | 4 => heatWave P.μ₂ (m 4) t y

noncomputable section

private lemma diffusion_pos (P : FluidPar) : 0 < P.D := by
  have h₁ := P.μ₁_pos
  have h₂ := P.α_pos
  have h₃ : 0 < P.γ - 1 := sub_pos.mpr P.one_lt_γ
  unfold FluidPar.D
  positivity

private def cumulative (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Iic y, f x

private lemma cumulative_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    {f g : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ x, Tendsto (fun y => (Iic y).indicator f x) l (𝓝 (g x))) :
    Tendsto (cumulative f) l (𝓝 (∫ x, g x)) := by
  have hu : Tendsto (fun y => ∫ x, (Iic y).indicator f x) l
      (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · exact Eventually.of_forall fun y =>
        (hf.indicator measurableSet_Iic).aestronglyMeasurable
    · exact Eventually.of_forall fun y => Eventually.of_forall fun x => by
        by_cases hx : x ∈ Iic y
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
    · exact hf.norm
    · exact Eventually.of_forall h
  simp only [integral_indicator measurableSet_Iic] at hu
  exact hu

private lemma cumulative_top {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (cumulative f) atTop (𝓝 (∫ x, f x)) := by
  apply cumulative_limit hf
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop x] with y hy
  exact (Set.indicator_of_mem (show x ∈ Iic y from hy) f).symm

private lemma cumulative_bot {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (cumulative f) atBot (𝓝 0) := by
  have h := cumulative_limit (l := atBot) (g := fun _ => 0) hf (by
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot x] with y hy
    exact (Set.indicator_of_notMem
      (show x ∉ Iic y from not_le.mpr hy) f).symm)
  simpa using h

private lemma cumulative_sub_of_le {f : ℝ → ℝ} (hf : Integrable f)
    {a b : ℝ} (hab : a ≤ b) :
    cumulative f b - cumulative f a = ∫ x in a..b, f x := by
  unfold cumulative
  rw [intervalIntegral.integral_of_le hab]
  rw [← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Ioc]
  rw [← integral_sub (hf.indicator measurableSet_Iic)
    (hf.indicator measurableSet_Iic)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≤ a
  · have hxb := hx.trans hab
    simp [Set.indicator, hx, hxb, not_lt.mpr hx]
  · have hxa := lt_of_not_ge hx
    simp [Set.indicator, hx, hxa]

private lemma cumulative_sub {f : ℝ → ℝ} (hf : Integrable f) (a b : ℝ) :
    cumulative f b - cumulative f a = ∫ x in a..b, f x := by
  rcases le_total a b with h | h
  · exact cumulative_sub_of_le hf h
  · rw [intervalIntegral.integral_symm, ← cumulative_sub_of_le hf h]
    ring

private def PrimitiveOn (T : ℝ) (z Z : ℝ → ℝ → ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ t ≥ T, Tendsto (Z t) atBot (𝓝 0) ∧ Tendsto (Z t) atTop (𝓝 (M t)) ∧
    ∀ a b, Z t b - Z t a = ∫ y in a..b, z t y

private lemma cumulative_primitive {T : ℝ} {z : ℝ → ℝ → ℝ}
    (hi : ∀ t ≥ T, Integrable (z t)) :
    PrimitiveOn T z (fun t => cumulative (z t)) (fun t => ∫ y, z t y) := by
  intro t ht
  exact ⟨cumulative_bot (hi t ht), cumulative_top (hi t ht),
    cumulative_sub (hi t ht)⟩

private lemma primitive_abs {T K : ℝ} {z Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hZ : PrimitiveOn T z Z M)
    (hK : ∀ t ≥ T, ∀ a b, |∫ y in a..b, z t y| ≤ K)
    (t : ℝ) (ht : T ≤ t) (y : ℝ) :
    |Z t y| ≤ K := by
  obtain ⟨hl, _, hd⟩ := hZ t ht
  have hlim := ((tendsto_const_nhds (x := Z t y)).sub hl).abs
  have hle : ∀ᶠ a in atBot, |Z t y - Z t a| ≤ K := by
    filter_upwards with a
    rw [hd]
    exact hK t ht a y
  simpa using le_of_tendsto hlim hle

private lemma primitive_mirror {P : FluidPar} {F : Flow} {T : ℝ}
    {Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hZ : PrimitiveOn T (F.z P 1) Z M) :
    PrimitiveOn T (F.mirror.z P 0)
      (fun t y => Z t (-y) - M t) (fun t => -M t) := by
  intro t ht
  obtain ⟨hl, hr, hd⟩ := hZ t ht
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_def, sub_self] using
      (hr.comp tendsto_neg_atBot_atTop).sub_const (M t)
  · simpa only [Function.comp_def, zero_sub] using
      (hl.comp tendsto_neg_atTop_atBot).sub_const (M t)
  · intro a b
    have he : F.mirror.z P 0 t = fun y => -F.z P 1 t (-y) :=
      funext fun y => (F.mirror_waves P t y).2.2.1
    rw [he, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
    rw [← hd]
    ring

private lemma mirror_bound {P : FluidPar} {F : Flow} {T K : ℝ}
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K) :
    ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.mirror.z P i t y| ≤ K := by
  intro t ht i a b
  fin_cases i
  · change |∫ y in a..b, F.mirror.z P 0 t y| ≤ K
    have he : F.mirror.z P 0 t = fun y => -F.z P 1 t (-y) :=
      funext fun y => (F.mirror_waves P t y).2.2.1
    rw [he, intervalIntegral.integral_neg, abs_neg, intervalIntegral.integral_comp_neg]
    exact hK t ht 1 (-b) (-a)
  · change |∫ y in a..b, F.mirror.z P 1 t y| ≤ K
    have he : F.mirror.z P 1 t = fun y => -F.z P 0 t (-y) :=
      funext fun y => (F.mirror_waves P t y).2.2.2.1
    rw [he, intervalIntegral.integral_neg, abs_neg, intervalIntegral.integral_comp_neg]
    exact hK t ht 0 (-b) (-a)
  · change |∫ y in a..b, F.mirror.z P 2 t y| ≤ K
    have he : F.mirror.z P 2 t = fun y => F.z P 2 t (-y) :=
      funext fun y => (F.mirror_waves P t y).2.2.2.2.1
    rw [he, intervalIntegral.integral_comp_neg]
    exact hK t ht 2 (-b) (-a)
  · change |∫ y in a..b, F.mirror.z P 3 t y| ≤ K
    have he : F.mirror.z P 3 t = fun y => F.z P 3 t (-y) :=
      funext fun y => (F.mirror_waves P t y).2.2.2.2.2.1
    rw [he, intervalIntegral.integral_comp_neg]
    exact hK t ht 3 (-b) (-a)
  · change |∫ y in a..b, F.mirror.z P 4 t y| ≤ K
    have he : F.mirror.z P 4 t = fun y => F.z P 4 t (-y) :=
      funext fun y => (F.mirror_waves P t y).2.2.2.2.2.2.1
    rw [he, intervalIntegral.integral_comp_neg]
    exact hK t ht 4 (-b) (-a)

private lemma mirror_size {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ}
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) :
    ∀ t ≥ T, ∀ y, F.mirror.absU t y + Jst t (-y) ≤ C * t ^ (-(1 / 2) : ℝ) := by
  intro t ht y
  rw [(F.mirror_waves P t y).2.2.2.2.2.2.2]
  exact hs t ht (-y)

private def UniformSmall (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ y, |u t y| ≤ ε

private def DualSmall (D b : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x : ℝ, ∀ ψ : ℝ → ℝ → ℝ,
    BackDensity D b a t x (fun _ _ => 0) ψ →
      Integrable (fun y => ψ a y * u a y) ∧
      |u t x - ∫ y, ψ a y * u a y| ≤ ε

private lemma gaussian_path {q z : ℝ → ℝ} {s u v : ℝ}
    (hq : HasDerivAt q u s) (hz : HasDerivAt z v s) (hp : 0 < q s) :
    HasDerivAt (fun r => heatWave 1 1 (q r) (z r))
      ((-(u / (2 * q s)) + z s ^ 2 * u / (4 * q s ^ 2) -
        z s / (2 * q s) * v) * heatWave 1 1 (q s) (z s)) s := by
  have hπ := Real.pi_pos
  have hpos : 0 < 4 * Real.pi * 1 * q s := by positivity
  have hroot : HasDerivAt (fun r => Real.sqrt (4 * Real.pi * 1 * q r))
      (Real.sqrt (4 * Real.pi * 1 * q s) * (u / (2 * q s))) s := by
    have he :
        Real.sqrt (4 * Real.pi * 1 * q s) * (u / (2 * q s)) =
          (4 * Real.pi * 1 * u) / (2 * Real.sqrt (4 * Real.pi * 1 * q s)) := by
      apply (eq_div_iff (by positivity)).mpr
      calc
        _ = Real.sqrt (4 * Real.pi * 1 * q s) ^ 2 * u / q s := by ring
        _ = _ := by
          rw [Real.sq_sqrt hpos.le]
          field_simp
    rw [he]
    exact (hq.const_mul (4 * Real.pi * 1)).sqrt hpos.ne'
  have hnorm : HasDerivAt (fun r => 1 / Real.sqrt (4 * Real.pi * 1 * q r))
      (-(u / (2 * q s)) * (1 / Real.sqrt (4 * Real.pi * 1 * q s))) s := by
    have hn : Real.sqrt (4 * Real.pi * 1 * q s) ≠ 0 := by positivity
    convert (hasDerivAt_const s (1 : ℝ)).div hroot hn using 1 <;>
      first | rfl | (field_simp <;> ring)
  have hex : HasDerivAt (fun r => -(z r) ^ 2 / (4 * 1 * q r))
      (z s ^ 2 * u / (4 * q s ^ 2) - z s / (2 * q s) * v) s := by
    have hn : 4 * 1 * q s ≠ 0 := by positivity
    convert ((hz.pow 2).neg).div (hq.const_mul (4 * 1)) hn using 1 <;>
      first | rfl | (norm_num <;> field_simp <;> ring)
  unfold heatWave
  convert hnorm.mul hex.exp using 1 <;> first | rfl | ring

private lemma gaussian_space {ψ : ℝ → ℝ → ℝ} {s q c : ℝ} (hq : 0 < q)
    (he : ψ s = fun y => heatWave 1 1 q (y - c)) :
    (∀ y, HasDerivAt (ψ s) (-((y - c) / (2 * q)) * ψ s y) y) ∧
    (∀ y, dy (dy ψ) s y =
      (-(1 / (2 * q)) + (y - c) ^ 2 / (4 * q ^ 2)) * ψ s y) := by
  have hx : ∀ y, HasDerivAt (ψ s) (-((y - c) / (2 * q)) * ψ s y) y := by
    intro y
    rw [he]
    have h := gaussian_path (hasDerivAt_const y q)
      ((hasDerivAt_id' y).sub_const c) hq
    simp only [zero_div, mul_zero, neg_zero, add_zero, zero_sub, mul_one] at h
    exact h
  refine ⟨hx, ?_⟩
  intro y
  have h₁ : dy ψ s = fun r => -((r - c) / (2 * q)) * ψ s r :=
    funext fun r => (hx r).deriv
  have h₂ : HasDerivAt (fun r => -((r - c) / (2 * q)))
      (-(1 / (2 * q))) y :=
    (((hasDerivAt_id' y).sub_const c).div_const (2 * q)).neg
  have h₃ := (h₂.mul (hx y)).deriv
  change deriv (fun r => -((r - c) / (2 * q)) * ψ s r) y = _ at h₃
  change deriv (dy ψ s) y = _
  rw [h₁, h₃]
  field_simp
  <;> ring

private lemma gaussian_envelope {q : ℝ} (hq : 1 ≤ q) (z : ℝ) :
    heatWave 1 1 q z +
      |-(z / (2 * q)) * heatWave 1 1 q z| +
      |(-(1 / (2 * q)) + z ^ 2 / (4 * q ^ 2)) * heatWave 1 1 q z| ≤
        4 * Real.exp (9 * q - |z|) := by
  have hp : 0 < q := by linarith
  have hπ := Real.pi_pos
  have h₁ : 1 ≤ 2 * q := by linarith
  have h₂ : 1 ≤ 4 * q ^ 2 := by nlinarith
  have hr : 1 ≤ Real.sqrt (4 * Real.pi * 1 * q) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h := mul_le_mul_of_nonneg_left hq hπ.le
    linarith [Real.pi_gt_three]
  have hg : 0 ≤ heatWave 1 1 q z := by
    unfold heatWave
    positivity
  have hg' : heatWave 1 1 q z ≤ Real.exp (-z ^ 2 / (4 * 1 * q)) := by
    unfold heatWave
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (div_le_self (by norm_num) hr)
  let w := Real.exp |z|
  have hw : 1 ≤ w := by
    unfold w
    linarith [Real.add_one_le_exp |z|, abs_nonneg z]
  have hwz : |z| ≤ w := by
    unfold w
    linarith [Real.add_one_le_exp |z|]
  have hw₂ : z ^ 2 ≤ w ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hwz 2
  have hv₁ : |z| / (2 * q) ≤ w :=
    (div_le_self (abs_nonneg z) h₁).trans hwz
  have hv₂ : |-(1 / (2 * q)) + z ^ 2 / (4 * q ^ 2)| ≤ 1 + w ^ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * q)),
      abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / (4 * q ^ 2))]
    exact add_le_add (div_le_self (by norm_num) h₁)
      ((div_le_self (sq_nonneg z) h₂).trans hw₂)
  have hex : |z| + |z| + -z ^ 2 / (4 * 1 * q) ≤ 9 * q - |z| := by
    have hh : -z ^ 2 / (4 * 1 * q) ≤ 9 * q - 3 * |z| := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (|z| - 6 * q), sq_abs z]
    linarith
  calc
    _ = (1 + |z| / (2 * q) +
          |-(1 / (2 * q)) + z ^ 2 / (4 * q ^ 2)|) * heatWave 1 1 q z := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * q),
        abs_of_nonneg hg, abs_mul, abs_of_nonneg hg]
      ring
    _ ≤ 4 * w ^ 2 * Real.exp (-z ^ 2 / (4 * 1 * q)) := by
      apply mul_le_mul _ hg' hg (by positivity)
      nlinarith
    _ = 4 * Real.exp (|z| + |z| + -z ^ 2 / (4 * 1 * q)) := by
      unfold w
      rw [pow_two, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)

private lemma gaussian_translate_mass {q : ℝ} (hq : 0 < q) (c : ℝ) :
    Integrable (fun y => heatWave 1 1 q (y - c)) ∧
      (∫ y, heatWave 1 1 q (y - c)) = 1 := by
  have hm : (∫ y, heatWave 1 1 q (y - c)) = 1 := by
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self]
    exact heatWave_mass (by norm_num : (0 : ℝ) < 1) hq
  refine ⟨?_, hm⟩
  by_contra hn
  rw [integral_undef hn] at hm
  exact zero_ne_one hm

private lemma zero_drift_density {D a t : ℝ} (hD : 0 < D) (hat : a < t)
    (b x : ℝ) :
    ∃ ψ : ℝ → ℝ → ℝ, BackDensity D b a t x (fun _ _ => 0) ψ ∧
      ∀ y, ψ a y =
        heatWave 1 1 (1 + D * (t - a)) (y - (x - b * (t - a))) := by
  let ψ := fun s y => heatWave 1 1 (1 + D * (t - s)) (y - (x - b * (t - s)))
  have hσ : ∀ s ∈ Icc a t, 1 ≤ 1 + D * (t - s) := by
    intro s hs
    exact le_add_of_nonneg_right (mul_nonneg hD.le (sub_nonneg.mpr hs.2))
  have hpos : ∀ s ∈ Icc a t, 0 < 1 + D * (t - s) :=
    fun s hs => zero_lt_one.trans_le (hσ s hs)
  refine ⟨ψ, ?_, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hq := hpos p.1 hp.1
    have hπ := Real.pi_pos
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ =>
        1 / Real.sqrt (4 * Real.pi * 1 * (1 + D * (t - p.1))) *
          Real.exp (-(p.2 - (x - b * (t - p.1))) ^ 2 /
            (4 * 1 * (1 + D * (t - p.1))))) p
    fun_prop (disch := positivity)
  · intro s hs y
    have hq := hpos s hs
    have hπ := Real.pi_pos
    unfold ψ heatWave
    positivity
  · intro s hs
    exact gaussian_translate_mass (hpos s hs) (x - b * (t - s))
  · refine ⟨4 * Real.exp (9 * (1 + D * (t - a)) +
        (|x| + |b| * (t - a))), ?_⟩
    intro s hs y
    let q := 1 + D * (t - s)
    let c := x - b * (t - s)
    obtain ⟨hx, hxx⟩ := gaussian_space (ψ := ψ) (s := s) (c := c)
      (hpos s hs) rfl
    have hd : dy ψ s y = -((y - c) / (2 * q)) * ψ s y := (hx y).deriv
    change ψ s y + |dy ψ s y| + |dy (dy ψ) s y| ≤ _
    rw [hd, hxx y]
    apply (gaussian_envelope (hσ s hs) (y - c)).trans
    have hq : 1 + D * (t - s) ≤ 1 + D * (t - a) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 t) hD.le)
    have hc : |c| ≤ |x| + |b| * (t - a) := by
      unfold c
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 t) (abs_nonneg _))
    have hy : |y| ≤ |y - c| + |c| := by
      simpa only [sub_add_cancel] using abs_add_le (y - c) c
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith
  · intro s hs y
    have hs' : s ∈ Icc a t := ⟨hs.1.le, hs.2.le⟩
    let q := 1 + D * (t - s)
    let c := x - b * (t - s)
    have hr : HasDerivAt (fun r => t - r) (-1) s :=
      (hasDerivAt_id' s).const_sub t
    have hq : HasDerivAt (fun r => 1 + D * (t - r)) (-D) s := by
      have h := (hr.const_mul D).const_add 1
      simp only [mul_neg, mul_one] at h
      exact h
    have hz : HasDerivAt (fun r => y - (x - b * (t - r))) (-b) s := by
      have h := ((hr.const_mul b).const_sub x).const_sub y
      simp only [mul_neg, mul_one, neg_neg] at h
      exact h
    have hdt : dt ψ s y =
        (-(-D / (2 * q)) + (y - c) ^ 2 * (-D) / (4 * q ^ 2) -
          (y - c) / (2 * q) * (-b)) * ψ s y :=
      (gaussian_path hq hz (hpos s hs')).deriv
    obtain ⟨hx, hxx⟩ := gaussian_space (ψ := ψ) (s := s) (c := c)
      (hpos s hs') rfl
    have hadv : dy (fun r w => (b + 0) * ψ r w) s y =
        (b + 0) * (-((y - c) / (2 * q)) * ψ s y) :=
      ((hx y).const_mul (b + 0)).deriv
    change dt ψ s y + dy (fun r w => (b + 0) * ψ r w) s y +
      D * dy (dy ψ) s y = 0
    rw [hdt, hadv, hxx y]
    change _ + _ + D * ((-(1 / (2 * q)) + (y - c) ^ 2 / (4 * q ^ 2)) *
      ψ s y) = 0
    ring
  · funext y
    unfold ψ heatWave heatOne
    rw [Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi),
      ← Real.sqrt_eq_rpow]
    simp only [sub_self, mul_zero, add_zero, sub_zero, mul_one, one_div]

private lemma density_spreads {D : ℝ} (hD : 0 < D) (b a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, a < t ∧ ∀ x : ℝ, ∃ ψ : ℝ → ℝ → ℝ,
      BackDensity D b a t x (fun _ _ => 0) ψ ∧ ∀ y, ψ a y ≤ δ := by
  have hp := Real.pi_pos
  filter_upwards [eventually_gt_atTop a,
    eventually_ge_atTop (a + (δ⁻¹) ^ 2 / (4 * Real.pi * D))] with t ht hlarge
  refine ⟨ht, fun x => ?_⟩
  obtain ⟨ψ, hψ, he⟩ := zero_drift_density hD ht b x
  refine ⟨ψ, hψ, fun y => ?_⟩
  rw [he, heatWave]
  have hr : 0 < 1 + D * (t - a) := by
    have := sub_pos.mpr ht
    positivity
  have hsq : (δ⁻¹) ^ 2 ≤ 4 * Real.pi * 1 * (1 + D * (t - a)) := by
    have h := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi * D)).mp
      (show (δ⁻¹) ^ 2 / (4 * Real.pi * D) ≤ t - a by linarith)
    nlinarith
  have hs : δ⁻¹ ≤ Real.sqrt (4 * Real.pi * 1 * (1 + D * (t - a))) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact hsq
  have hexp : Real.exp (-(y - (x - b * (t - a))) ^ 2 /
      (4 * 1 * (1 + D * (t - a)))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)
  calc
    _ ≤ 1 / Real.sqrt (4 * Real.pi * 1 * (1 + D * (t - a))) * 1 :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ δ := by
      rw [mul_one, one_div]
      exact (inv_le_comm₀ (by positivity) hδ).mpr hs

private lemma small_weighted_average {ρ f : ℝ → ℝ} {B R ε δ : ℝ}
    (hρ : Integrable ρ) (hm : ∫ y, ρ y = 1)
    (hp : ∀ y, 0 ≤ ρ y) (hd : ∀ y, ρ y ≤ δ)
    (hi : Integrable (fun y => ρ y * f y))
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hb : ∀ y, |f y| ≤ B) (htail : ∀ y, R ≤ |y| → |f y| ≤ ε) :
    |∫ y, ρ y * f y| ≤ ε + δ * B *
      (∫ y, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) y) := by
  let w := (Icc (-R) R).indicator (fun _ => (1 : ℝ))
  have hw : Integrable w := by
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hmajor : ∀ y, |ρ y * f y| ≤ ε * ρ y + δ * B * w y := by
    intro y
    rw [abs_mul, abs_of_nonneg (hp y)]
    by_cases hy : y ∈ Icc (-R) R
    · have hw₁ : w y = 1 := Set.indicator_of_mem hy _
      rw [hw₁, mul_one]
      have h := mul_le_mul (hd y) (hb y) (abs_nonneg _) hδ
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hε (hp y)))
    · have hw₀ : w y = 0 := Set.indicator_of_notMem hy _
      have hy' : R ≤ |y| := by
        by_contra h
        have h' := abs_lt.mp (lt_of_not_ge h)
        exact hy ⟨h'.1.le, h'.2.le⟩
      rw [hw₀, mul_zero, add_zero, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (htail y hy') (hp y)
  calc
    |∫ y, ρ y * f y| ≤ ∫ y, |ρ y * f y| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun y => ρ y * f y))
    _ ≤ ∫ y, (ε * ρ y + δ * B * w y) :=
      integral_mono hi.abs ((hρ.const_mul ε).add (hw.const_mul (δ * B))) hmajor
    _ = _ := by
      rw [integral_add (hρ.const_mul ε) (hw.const_mul (δ * B)),
        integral_const_mul, integral_const_mul, hm, mul_one]

private lemma two_tails {f : ℝ → ℝ} {r ε : ℝ}
    (hl : Tendsto f atBot (𝓝 0)) (hr : Tendsto f atTop (𝓝 r))
    (hε : 0 < ε) (hsmall : |r| ≤ ε / 2) :
    ∃ R > (0 : ℝ), ∀ y, R ≤ |y| → |f y| ≤ ε := by
  have hl' : ∀ᶠ y in atBot, |f y| < ε := by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp hl ε hε)
  have hr' : ∀ᶠ y in atTop, |f y - r| < ε / 2 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp hr (ε / 2) (by positivity))
  obtain ⟨a, ha⟩ := eventually_atBot.1 hl'
  obtain ⟨b, hb⟩ := eventually_atTop.1 hr'
  refine ⟨max 1 (max (-a) b), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro y hy
  have h₁ : -a ≤ |y| := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have h₂ : b ≤ |y| := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at h₂
    have he := hb y h₂
    calc
      |f y| = |f y - r + r| := by rw [sub_add_cancel]
      _ ≤ |f y - r| + |r| := abs_add_le _ _
      _ ≤ ε := by linarith
  · rw [abs_of_nonpos h] at h₁
    exact (ha y (by linarith)).le

private lemma uniform_of_dual {D b B : ℝ} {u : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    (hD : 0 < D) (hB : 0 < B)
    (hb : ∀ᶠ a in atTop, ∀ y, |u a y| ≤ B)
    (hl : ∀ᶠ a in atTop, Tendsto (u a) atBot (𝓝 0))
    (hr : ∀ᶠ a in atTop, Tendsto (u a) atTop (𝓝 (r a)))
    (hm : Tendsto r atTop (𝓝 0))
    (hd : DualSmall D b u) :
    UniformSmall u := by
  intro η hη
  let ε := η / 3
  have hε : 0 < ε := by unfold ε; positivity
  have hm' : ∀ᶠ a in atTop, |r a| ≤ ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hm (ε / 2) (by positivity)] with a ha
    rw [Real.dist_eq, sub_zero] at ha
    exact ha.le
  obtain ⟨a, ha, hba, hla, hra, hma⟩ :=
    ((hd ε hε).and (hb.and (hl.and (hr.and hm')))).exists
  obtain ⟨R, _, hR⟩ := two_tails hla hra hε hma
  let W : ℝ := ∫ y, (Icc (-R) R).indicator (fun _ => (1 : ℝ)) y
  let δ := ε / (B * (|W| + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδW : δ * B * W ≤ ε := by
    calc
      δ * B * W ≤ δ * B * (|W| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self W]) (by positivity)
      _ = ε := by
        unfold δ
        have hw : 0 < |W| + 1 := by positivity
        field_simp
  filter_upwards [density_spreads hD b a hδ] with t ht
  intro x
  obtain ⟨ψ, hψ, hsup⟩ := ht.2 x
  obtain ⟨hi, he⟩ := ha t ht.1 x ψ hψ
  have ha' : a ∈ Icc a t := ⟨le_rfl, ht.1.le⟩
  obtain ⟨hρ, hmass⟩ := hψ.mass a ha'
  have hw := small_weighted_average hρ hmass
    (fun y => (hψ.pos a ha' y).le) hsup hi hB.le hε.le hδ.le hba hR
  change |∫ y, ψ a y * u a y| ≤ ε + δ * B * W at hw
  calc
    |u t x| =
        |(u t x - ∫ y, ψ a y * u a y) + ∫ y, ψ a y * u a y| := by
          rw [sub_add_cancel]
    _ ≤ |u t x - ∫ y, ψ a y * u a y| + |∫ y, ψ a y * u a y| :=
      abs_add_le _ _
    _ ≤ η := by
      unfold ε at *
      linarith

private def front (D b t y : ℝ) : ℝ :=
  errE ((y - b * t) / Real.sqrt (4 * D * t))

private lemma front_bot {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (b : ℝ) :
    Tendsto (front D b t) atBot (𝓝 0) := by
  have hd : 0 < Real.sqrt (4 * D * t) := by positivity
  have h : Tendsto (fun y : ℝ => (y - b * t) / Real.sqrt (4 * D * t))
      atBot atBot := by
    apply tendsto_atBot.2
    intro c
    filter_upwards [eventually_le_atBot (c * Real.sqrt (4 * D * t) + b * t)]
      with y hy
    exact (div_le_iff₀ hd).mpr (by linarith)
  exact errE_bot.comp h

private lemma front_top {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (b : ℝ) :
    Tendsto (front D b t) atTop (𝓝 1) := by
  have hd : 0 < Real.sqrt (4 * D * t) := by positivity
  have h : Tendsto (fun y : ℝ => (y - b * t) / Real.sqrt (4 * D * t))
      atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c * Real.sqrt (4 * D * t) + b * t)]
      with y hy
    exact (le_div_iff₀ hd).mpr (by linarith)
  exact errE_top.comp h

private lemma front_abs (D b t y : ℝ) : |front D b t y| ≤ 1 := by
  unfold front
  rw [abs_of_nonneg (errE_nonneg _)]
  exact errE_le_one _

private lemma heat_primitive_deriv {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (m y : ℝ) :
    HasDerivAt (fun x => m * front D 0 t x) (heatWave D m t y) y := by
  have hp := Real.pi_pos
  have hπ : Real.pi ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt Real.pi :=
    (eq_div_iff (by positivity : Real.sqrt Real.pi ≠ 0)).mpr pi_half
  have hd : 0 < 4 * D * t := by positivity
  have he : Real.sqrt (4 * Real.pi * D * t) =
      Real.sqrt Real.pi * Real.sqrt (4 * D * t) := by
    rw [← Real.sqrt_mul hp.le]
    congr 1
    ring
  have h := ((errE_hasDerivAt (y / Real.sqrt (4 * D * t))).comp y
    ((hasDerivAt_id' y).div_const (Real.sqrt (4 * D * t)))).const_mul m
  simp only [Function.comp_def] at h
  unfold front
  simp only [zero_mul, sub_zero]
  convert h using 1
  unfold heatWave
  rw [hπ, he, div_pow, Real.sq_sqrt hd.le, neg_div]
  ring

private def rate (P : FluidPar) : ℝ := (P.γ + 1) / (8 * P.D)

private lemma rate_pos (P : FluidPar) : 0 < rate P := by
  have hd := diffusion_pos P
  have hg : 0 < P.γ := by linarith [P.one_lt_γ]
  unfold rate
  positivity

private def cole (P : FluidPar) (z : ℝ) : ℝ :=
  Real.exp (-(rate P * z))

private lemma cole_pos (P : FluidPar) (z : ℝ) : 0 < cole P z :=
  Real.exp_pos _

private lemma cole_continuous (P : FluidPar) : Continuous (cole P) := by
  unfold cole
  fun_prop

private lemma cole_zero (P : FluidPar) : cole P 0 = 1 := by
  simp [cole]

private lemma cole_antitone (P : FluidPar) : Antitone (cole P) := by
  intro x y h
  unfold cole
  exact Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left h (rate_pos P).le))

private lemma cole_mass (P : FluidPar) (m : ℝ) :
    1 + hopfQ P.γ P.D m = cole P m := by
  unfold hopfQ cole rate
  rw [add_sub_cancel]
  congr 1
  ring

private def soundPrim (P : FluidPar) (m b t y : ℝ) : ℝ :=
  -(8 * P.D / (P.γ + 1)) *
    Real.log (hopfPhi P.γ P.D m t (y - b * t))

private lemma soundPrim_deriv (P : FluidPar) (m b : ℝ) {t : ℝ}
    (ht : 0 < t) (y : ℝ) :
    HasDerivAt (soundPrim P m b t)
      (soundWave P.γ P.D m t (y - b * t)) y := by
  have hd := diffusion_pos P
  rw [soundWave_formula hd ht]
  have h := (soundWave_hasDerivAt (γ := P.γ) (m := m) hd ht
    (y - b * t)).comp y ((hasDerivAt_id' y).sub_const (b * t))
  simp only [Function.comp_def, mul_one] at h
  exact h

private lemma phi_bot (P : FluidPar) (m b : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y => hopfPhi P.γ P.D m t (y - b * t)) atBot (𝓝 1) := by
  have h := (front_bot (diffusion_pos P) ht b).const_mul (hopfQ P.γ P.D m)
  simpa only [front, hopfPhi, mul_zero, add_zero] using h.const_add 1

private lemma phi_top (P : FluidPar) (m b : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y => hopfPhi P.γ P.D m t (y - b * t)) atTop (𝓝 (cole P m)) := by
  have h := (front_top (diffusion_pos P) ht b).const_mul (hopfQ P.γ P.D m)
  simpa only [front, hopfPhi, mul_one, cole_mass] using h.const_add 1

private lemma soundPrim_bot (P : FluidPar) (m b : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (soundPrim P m b t) atBot (𝓝 0) := by
  have h := ((phi_bot P m b ht).log (by norm_num : (1 : ℝ) ≠ 0)).const_mul
    (-(8 * P.D / (P.γ + 1)))
  simp only [Real.log_one, mul_zero] at h
  exact h

private lemma phi_reflect (P : FluidPar) (m t x : ℝ) :
    hopfPhi P.γ P.D (-m) t (-x) =
      hopfPhi P.γ P.D m t x / cole P m := by
  have hq : hopfQ P.γ P.D m = cole P m - 1 := by
    linarith [cole_mass P m]
  have hq' : hopfQ P.γ P.D (-m) = (cole P m)⁻¹ - 1 := by
    have h : cole P (-m) = (cole P m)⁻¹ := by
      unfold cole
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [← h]
    linarith [cole_mass P (-m)]
  have hn := (cole_pos P m).ne'
  unfold hopfPhi
  rw [hq, hq', neg_div, errE_neg]
  field_simp
  <;> ring

private lemma soundPrim_reflect (P : FluidPar) (m b t y : ℝ) :
    soundPrim P (-m) b t (-y) = soundPrim P m (-b) t y - m := by
  have hd := (diffusion_pos P).ne'
  have hg : P.γ + 1 ≠ 0 := by linarith [P.one_lt_γ]
  unfold soundPrim
  rw [show -y - b * t = -(y - -b * t) by ring, phi_reflect,
    Real.log_div (hopfPhi_pos _ _ _ _ _).ne' (cole_pos P m).ne']
  unfold cole rate
  rw [Real.log_exp]
  field_simp
  <;> ring

private lemma log_sub_bound {u v d : ℝ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v) :
    d * |Real.log u - Real.log v| ≤ |u - v| := by
  have hu' : 0 < u := hd.trans_le hu
  have hv' : 0 < v := hd.trans_le hv
  have haux : ∀ a b : ℝ, d ≤ a → d ≤ b →
      d * (Real.log a - Real.log b) ≤ |a - b| := by
    intro a b ha hb
    have ha' := hd.trans_le ha
    have hb' := hd.trans_le hb
    by_cases h : 0 ≤ Real.log a - Real.log b
    · calc
        d * (Real.log a - Real.log b) ≤ b * (Real.log a - Real.log b) :=
          mul_le_mul_of_nonneg_right hb h
        _ ≤ b * (a / b - 1) := by
          rw [← Real.log_div ha'.ne' hb'.ne']
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos ha' hb')) hb'.le
        _ = a - b := by field_simp
        _ ≤ |a - b| := le_abs_self _
    · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_ge h)).trans
        (abs_nonneg _)
  rcases le_total (Real.log v) (Real.log u) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux u v hu hv
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    simpa only [abs_sub_comm v u] using haux v u hv hu

private lemma recover_sound {P : FluidPar} {m b K : ℝ} {Z : ℝ → ℝ → ℝ}
    (hb : ∀ᶠ t in atTop, ∀ y, |Z t y| ≤ K)
    (he : UniformSmall (fun t y =>
      cole P (Z t y) - hopfPhi P.γ P.D m t (y - b * t))) :
    UniformSmall (fun t y => Z t y - soundPrim P m b t y) := by
  obtain ⟨d, hd, hd'⟩ := hopfPhi_lower P.γ P.D m
  let c := min d (cole P K)
  have hc : 0 < c := lt_min hd (cole_pos P K)
  have hr := rate_pos P
  intro η hη
  filter_upwards [hb, he (c * (rate P * η)) (by positivity)] with t hbt het
  intro y
  let v := hopfPhi P.γ P.D m t (y - b * t)
  have h₁ : c ≤ cole P (Z t y) :=
    (min_le_right _ _).trans
      (cole_antitone P ((le_abs_self _).trans (hbt y)))
  have h₂ : c ≤ v := (min_le_left _ _).trans (hd' t (y - b * t))
  have hl := (log_sub_bound hc h₁ h₂).trans (het y)
  have hl' := (mul_le_mul_iff_right₀ hc).mp hl
  have heq : Real.log (cole P (Z t y)) - Real.log v =
      -(rate P * (Z t y - soundPrim P m b t y)) := by
    have hd₀ := (diffusion_pos P).ne'
    have hg : P.γ + 1 ≠ 0 := by linarith [P.one_lt_γ]
    unfold cole soundPrim rate v
    rw [Real.log_exp]
    field_simp
    <;> ring
  rw [heq, abs_neg, abs_mul, abs_of_pos hr] at hl'
  exact (mul_le_mul_iff_right₀ hr).mp hl'

private lemma crossing_late {P : FluidPar} {C T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
      (∫⁻ s in Icc a t, ∫⁻ y, ENNReal.ofReal
        (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 +
          F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤ ENNReal.ofReal ε := by
  obtain ⟨κ, hκ, hc⟩ := cross_zero hF hs
  intro ε hε
  obtain ⟨a₀, _, ha₀⟩ := hc ε hε
  filter_upwards [eventually_ge_atTop a₀] with a ha
  intro t ht x ψ hψ
  apply ha₀ a ha t ht x (fun _ _ => 0) ψ _ _ hψ
  · exact contDiffOn_const
  · intro s _ y
    simpa using hκ.le

private lemma square_late {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hC : 1 ≤ C) (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K) :
    ∃ A ≥ (1 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
      (∫⁻ s in Icc a t, ∫⁻ y, ENNReal.ofReal
        (ψ s y * F.absU s y ^ 2)) ≤ ENNReal.ofReal A := by
  obtain ⟨a₀, _, B, hB, h⟩ := late_square P hC
  have hK' : 1 ≤ max 1 K := le_max_left _ _
  refine ⟨B * max 1 K, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hB hK'
  filter_upwards [eventually_ge_atTop a₀, eventually_ge_atTop T] with a ha ha'
  intro t ht x ψ hψ
  have hb : ∀ s ∈ Icc a t, ∀ i y₁ y₂,
      |∫ y in y₁..y₂, F.z P i s y| ≤ max 1 K := by
    intro s hs i y₁ y₂
    exact (hK s (ha'.trans hs.1) i y₁ y₂).trans (le_max_right _ _)
  have he := h (max 1 K) hK' a t x F Jst (fun _ _ => 0) ψ ha
    (hF.later ha') ht hb (Or.inl rfl) hψ
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using he

private lemma enlarge_error {P : FluidPar} {C C' T : ℝ} {F : Flow}
    {Jst R : ℝ → ℝ → ℝ} (h : ErrorForm P C T F Jst R)
    (hJ : ∀ s ≥ T, ∀ y, 0 ≤ Jst s y) (hC : C ≤ C') :
    ErrorForm P C' T F Jst R := by
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', hm₁, hm₂, hb, h₁, h₂⟩ := h
  refine ⟨n, n', ζ₁, ζ₂, hn, hn', hm₁, hm₂, ?_,
    h₁.trans (ENNReal.ofReal_le_ofReal hC),
    h₂.trans (ENNReal.ofReal_le_ofReal hC)⟩
  intro s hs y
  obtain ⟨hz₁, hz₂, hnn, he⟩ := hb s hs y
  have hu : 0 ≤ F.absU s y := by unfold Flow.absU; positivity
  refine ⟨hz₁, hz₂, hnn.trans (mul_le_mul_of_nonneg_right hC (hJ s hs y)), ?_⟩
  exact he.trans (add_le_add_left
    (add_le_add_left (mul_le_mul_of_nonneg_right hC
      (mul_nonneg hu (hJ s hs y))) _) _)

private lemma enlarge_flow {P : FluidPar} {C C' T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst) (hC : C ≤ C') :
    LateFlow P C' T F Jst := by
  have hJ : ∀ s ≥ T, ∀ y, 0 ≤ Jst s y := by
    intro s hs y
    apply le_trans _ (hF.J_le s hs y)
    unfold Flow.absDU Flow.absDR
    positivity
  refine ⟨hF.one_le, hF.solves, hF.meas_J, hF.J_le, ?_, ?_, ?_,
    hF.J_total.trans (ENNReal.ofReal_le_ofReal hC), ?_,
    hF.meet.trans (ENNReal.ofReal_le_ofReal hC),
    enlarge_error hF.err_u hJ hC, enlarge_error hF.err_S hJ hC,
    enlarge_error hF.err_1 hJ hC, enlarge_error hF.err_2 hJ hC⟩
  · intro t ht y
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (hF.one_le.trans ht)
    exact (hF.size t ht y).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact fun t ht => (hF.U_sq t ht).trans hC
  · intro t ht y
    apply (hF.src_le t ht y).trans
    apply mul_le_mul_of_nonneg_right hC
    unfold Flow.J Flow.absDU Flow.absDR
    positivity
  · intro t ht
    obtain ⟨J₁, J₂, hm₁, hm₂, hb, h₁, h₂⟩ := hF.J_split t ht
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (hF.one_le.trans ht)
    have he := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ t ^ (-(1 / 2) : ℝ)))
    exact ⟨J₁, J₂, hm₁, hm₂, hb, fun s hs => (h₁ s hs).trans he, h₂.trans he⟩

private lemma DualSmall.combine {D b α β : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : DualSmall D b u) (hv : DualSmall D b v) :
    DualSmall D b (fun t y => u t y - (α + β * v t y)) := by
  intro ε hε
  have hβ : 0 < 2 * (|β| + 1) := by positivity
  filter_upwards [hu (ε / 2) (by positivity), hv (ε / (2 * (|β| + 1))) (by positivity)] with a h₁ h₂
  intro t ht x ψ hψ
  obtain ⟨i₁, e₁⟩ := h₁ t ht x ψ hψ
  obtain ⟨i₂, e₂⟩ := h₂ t ht x ψ hψ
  obtain ⟨i₀, e₀⟩ := hψ.mass a ⟨le_rfl, ht.le⟩
  have i₃ := (i₀.mul_const α).add (i₂.const_mul β)
  have he : (fun y => ψ a y * (u a y - (α + β * v a y))) =
      fun y => ψ a y * u a y - (ψ a y * α + β * (ψ a y * v a y)) := by
    funext y
    ring
  have hi : (∫ y, ψ a y * (u a y - (α + β * v a y))) =
      (∫ y, ψ a y * u a y) - (α + β * ∫ y, ψ a y * v a y) := by
    rw [he]
    refine (integral_sub i₁ i₃).trans ?_
    congr 1
    refine (integral_add (i₀.mul_const α) (i₂.const_mul β)).trans ?_
    rw [integral_mul_const, integral_const_mul, e₀, one_mul]
  refine ⟨?_, ?_⟩
  · beta_reduce
    rw [he]
    exact i₁.sub i₃
  · beta_reduce
    rw [hi]
    have h₃ : |β * (v t x - ∫ y, ψ a y * v a y)| ≤ ε / 2 := by
      rw [abs_mul]
      calc
        _ ≤ (|β| + 1) * (ε / (2 * (|β| + 1))) :=
          mul_le_mul (by linarith) e₂ (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
    have h₄ : u t x - (α + β * v t x) - ((∫ y, ψ a y * u a y) - (α + β * ∫ y, ψ a y * v a y)) =
        (u t x - ∫ y, ψ a y * u a y) - β * (v t x - ∫ y, ψ a y * v a y) := by ring
    rw [h₄]
    refine (abs_sub _ _).trans ?_
    linarith

private lemma front_dual {D : ℝ} (hD : 0 < D) (b : ℝ) : DualSmall D b (front D b) :=
  PConv.step_small hD b

private def soundError (P : FluidPar) (m : ℝ) (Z : ℝ → ℝ → ℝ)
    (t y : ℝ) : ℝ :=
  cole P (Z t y) - hopfPhi P.γ P.D m t (y - Real.sqrt P.γ * t)

private lemma sound_dual_estimate {P : FluidPar} {C K T A : ℝ}
    {F : Flow} {Jst Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hZ : PrimitiveOn T (F.z P 0) Z M)
    (hb : ∀ t ≥ T, ∀ y, |Z t y| ≤ K)
    (hA : 1 ≤ A)
    (hsq : ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
      (∫⁻ s in Icc a t, ∫⁻ y, ENNReal.ofReal
        (ψ s y * F.absU s y ^ 2)) ≤ ENNReal.ofReal A)
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
      (∫⁻ s in Icc a t, ∫⁻ y, ENNReal.ofReal
        (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 +
          F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤ ENNReal.ofReal ε)
    (m : ℝ) :
    DualSmall P.D (Real.sqrt P.γ) (soundError P m Z) := by
  have hr : P.D * rate P = (P.γ + 1) / 8 := by
    have hd := (diffusion_pos P).ne'
    unfold rate
    field_simp
  have h : DualSmall P.D (Real.sqrt P.γ) (fun t y => cole P (Z t y)) :=
    PConv.sound_late hF hs (rate_pos P) hr (fun s hs' => (hZ s hs').1)
      (fun s hs' => (hZ s hs').2.2) hb hA hsq hc
  exact h.combine (α := 1) (β := hopfQ P.γ P.D m) (front_dual (diffusion_pos P) (Real.sqrt P.γ))

private lemma sound_dual {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hZ : PrimitiveOn T (F.z P 0) Z M) (m : ℝ) :
    DualSmall P.D (Real.sqrt P.γ) (soundError P m Z) := by
  have hF' := enlarge_flow hF (le_max_left C 1)
  obtain ⟨A, hA, hsq⟩ := square_late (le_max_right C 1) hF' hK
  have hb := primitive_abs hZ (fun t ht => hK t ht 0)
  exact sound_dual_estimate hF hs hZ hb hA hsq (crossing_late hF hs) m

private lemma sound_close {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {m : ℝ}
    (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hZ : PrimitiveOn T (F.z P 0) Z M)
    (hm : Tendsto M atTop (𝓝 m)) :
    UniformSmall (fun t y => Z t y - soundPrim P m (Real.sqrt P.γ) t y) := by
  have hbound := primitive_abs hZ (fun t ht => hK t ht 0)
  have hb : ∀ᶠ t in atTop, ∀ y, |Z t y| ≤ K := by
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hbound t ht
  apply recover_sound hb
  let B := cole P (-K) + (1 + |hopfQ P.γ P.D m|)
  have hB : 0 < B := by
    have h := cole_pos P (-K)
    unfold B
    positivity
  let r := fun t => cole P (M t) - cole P m
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := ((cole_continuous P).continuousAt.tendsto.comp hm).sub_const (cole P m)
    simpa only [r, Function.comp_def, sub_self] using h
  have h₁ : ∀ᶠ t in atTop, ∀ y, |soundError P m Z t y| ≤ B := by
    filter_upwards [hb] with t ht
    intro y
    have hz : -K ≤ Z t y := (abs_le.mp (ht y)).1
    have hφ : |hopfPhi P.γ P.D m t (y - Real.sqrt P.γ * t)| ≤
        1 + |hopfQ P.γ P.D m| := by
      unfold hopfPhi
      apply (abs_add_le _ _).trans
      rw [abs_one, abs_mul]
      exact add_le_add le_rfl
        (mul_le_of_le_one_right (abs_nonneg _)
          (front_abs P.D (Real.sqrt P.γ) t y))
    unfold soundError B
    apply (abs_sub _ _).trans
    rw [abs_of_pos (cole_pos P (Z t y))]
    exact add_le_add (cole_antitone P hz) hφ
  have h₂ : ∀ᶠ t in atTop, Tendsto (soundError P m Z t) atBot (𝓝 0) := by
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    have h := (cole_continuous P).continuousAt.tendsto.comp (hZ t ht).1
    have h' := h.sub (phi_bot P m (Real.sqrt P.γ) ht')
    simp only [Function.comp_def, cole_zero, sub_self] at h'
    exact h'
  have h₃ : ∀ᶠ t in atTop, Tendsto (soundError P m Z t) atTop (𝓝 (r t)) := by
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    have h := (cole_continuous P).continuousAt.tendsto.comp (hZ t ht).2.1
    exact h.sub (phi_top P m (Real.sqrt P.γ) ht')
  exact uniform_of_dual (diffusion_pos P) hB h₁ h₂ h₃ hr
    (sound_dual hF hK hs hZ m)

private lemma second_sound_close {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {m : ℝ}
    (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hZ : PrimitiveOn T (F.z P 1) Z M)
    (hm : Tendsto M atTop (𝓝 m)) :
    UniformSmall (fun t y => Z t y - soundPrim P m (-Real.sqrt P.γ) t y) := by
  have h := sound_close hF.mirror (mirror_bound hK) (mirror_size (P := P) hs)
    (primitive_mirror hZ) hm.neg
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [h (ε / 2) hε', Metric.tendsto_nhds.mp hm (ε / 2) hε']
    with t ht hm'
  intro y
  have he := ht (-y)
  rw [neg_neg, soundPrim_reflect] at he
  rw [Real.dist_eq] at hm'
  calc
    |Z t y - soundPrim P m (-Real.sqrt P.γ) t y| =
        |(Z t y - M t - (soundPrim P m (-Real.sqrt P.γ) t y - m)) +
          (M t - m)| := by congr 1; ring
    _ ≤ |Z t y - M t - (soundPrim P m (-Real.sqrt P.γ) t y - m)| +
        |M t - m| := abs_add_le _ _
    _ ≤ ε := by linarith

private def slowD (P : FluidPar) (i : Fin 5) : ℝ :=
  if i = 2 then P.α else P.μ₂

private lemma slowD_pos (P : FluidPar) (i : Fin 5) : 0 < slowD P i := by
  unfold slowD
  split
  · exact P.α_pos
  · exact P.μ₂_pos

private def slowError (D m : ℝ) (Z : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  Z t y - m * front D 0 t y

private lemma slow_dual_estimate {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hF : LateFlow P C T F Jst)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (i : Fin 5) (hi : 2 ≤ i)
    (hZ : PrimitiveOn T (F.z P i) Z M)
    (hb : ∀ t ≥ T, ∀ y, |Z t y| ≤ K) (m : ℝ) :
    DualSmall (slowD P i) 0 (slowError (slowD P i) m Z) := by
  have hl := fun s hs' => (hZ s hs').1
  have hd := fun s hs' => (hZ s hs').2.2
  have h : DualSmall (slowD P i) 0 Z := by
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact PConv.entropy_late hF hs hl hd hb
    · exact PConv.shear_late hF hs hF.solves.tame_w₁ hF.solves.tame_R₁ hF.err_1 hF.solves.eq_w₁
        (fun s y => by
          have hU : F.absU s y = |F.p' s y| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| + |F.S s y| := rfl
          linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y), abs_nonneg (F.w₂ s y),
            abs_nonneg (F.S s y)]) hl hd hb
    · exact PConv.shear_late hF hs hF.solves.tame_w₂ hF.solves.tame_R₂ hF.err_2 hF.solves.eq_w₂
        (fun s y => by
          have hU : F.absU s y = |F.p' s y| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| + |F.S s y| := rfl
          linarith [abs_nonneg (F.p' s y), abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
            abs_nonneg (F.S s y)]) hl hd hb
  have h' := h.combine (α := 0) (β := m) (front_dual (slowD_pos P i) 0)
  have he : slowError (slowD P i) m Z = fun t y => Z t y - (0 + m * front (slowD P i) 0 t y) := by
    funext t y
    unfold slowError
    ring
  rw [he]
  exact h'

private lemma slow_close {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst Z : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {m : ℝ}
    (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (i : Fin 5) (hi : 2 ≤ i)
    (hZ : PrimitiveOn T (F.z P i) Z M)
    (hm : Tendsto M atTop (𝓝 m)) :
    UniformSmall (fun t y => Z t y - m * front (slowD P i) 0 t y) := by
  let D := slowD P i
  have hD : 0 < D := slowD_pos P i
  have hbound := primitive_abs hZ (fun t ht => hK t ht i)
  let B := |K| + |m| + 1
  have hB : 0 < B := by unfold B; positivity
  let r := fun t => M t - m
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, sub_self] using hm.sub_const m
  have h₁ : ∀ᶠ t in atTop, ∀ y, |slowError D m Z t y| ≤ B := by
    filter_upwards [eventually_ge_atTop T] with t ht
    intro y
    have hZ' := (hbound t ht y).trans (le_abs_self K)
    have hE := mul_le_of_le_one_right (abs_nonneg m) (front_abs D 0 t y)
    unfold slowError B
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith
  have h₂ : ∀ᶠ t in atTop, Tendsto (slowError D m Z t) atBot (𝓝 0) := by
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    have h := (hZ t ht).1.sub ((front_bot hD ht' 0).const_mul m)
    simp only [mul_zero, sub_zero] at h
    exact h
  have h₃ : ∀ᶠ t in atTop, Tendsto (slowError D m Z t) atTop (𝓝 (r t)) := by
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    have h := (hZ t ht).2.1.sub ((front_top hD ht' 0).const_mul m)
    simp only [mul_one] at h
    exact h
  exact uniform_of_dual hD hB h₁ h₂ h₃ hr
    (slow_dual_estimate hF hs i hi hZ hbound m)

private def starPrimitive (P : FluidPar) (m : Fin 5 → ℝ) (i : Fin 5)
    (t y : ℝ) : ℝ :=
  match i with
  | 0 => soundPrim P (m 0) (Real.sqrt P.γ) t y
  | 1 => soundPrim P (m 1) (-Real.sqrt P.γ) t y
  | 2 => m 2 * front P.α 0 t y
  | 3 => m 3 * front P.μ₂ 0 t y
  | 4 => m 4 * front P.μ₂ 0 t y

private lemma starPrimitive_deriv (P : FluidPar) (m : Fin 5 → ℝ)
    (i : Fin 5) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (starPrimitive P m i t) (starWave P m i t y) y := by
  fin_cases i
  · exact soundPrim_deriv P (m 0) (Real.sqrt P.γ) ht y
  · have h := soundPrim_deriv P (m 1) (-Real.sqrt P.γ) ht y
    rw [neg_mul, sub_neg_eq_add] at h
    exact h
  · exact heat_primitive_deriv P.α_pos ht (m 2) y
  · exact heat_primitive_deriv P.μ₂_pos ht (m 3) y
  · exact heat_primitive_deriv P.μ₂_pos ht (m 4) y

private lemma starPrimitive_bot (P : FluidPar) (m : Fin 5 → ℝ)
    (i : Fin 5) {t : ℝ} (ht : 0 < t) :
    Tendsto (starPrimitive P m i t) atBot (𝓝 0) := by
  fin_cases i
  · exact soundPrim_bot P (m 0) (Real.sqrt P.γ) ht
  · exact soundPrim_bot P (m 1) (-Real.sqrt P.γ) ht
  · have h := (front_bot P.α_pos ht 0).const_mul (m 2)
    rw [mul_zero] at h
    exact h
  · have h := (front_bot P.μ₂_pos ht 0).const_mul (m 3)
    rw [mul_zero] at h
    exact h
  · have h := (front_bot P.μ₂_pos ht 0).const_mul (m 4)
    rw [mul_zero] at h
    exact h

private lemma primitive_integral_bound {f g G : ℝ → ℝ} {y ε : ℝ}
    (hf : Integrable f) (hG : ∀ x, HasDerivAt G (g x) x)
    (hl : Tendsto G atBot (𝓝 0)) (hε : 0 ≤ ε)
    (hb : |cumulative f y - G y| ≤ ε) :
    |∫ x in Iic y, (f x - g x)| ≤ ε := by
  by_cases hi : IntegrableOn (fun x => f x - g x) (Iic y)
  · have hg : IntegrableOn g (Iic y) := by
      have h := (hf.integrableOn (s := Iic y)).sub hi
      change IntegrableOn (f - (f - g)) (Iic y) at h
      rw [sub_sub_cancel] at h
      exact h
    have he : (∫ x in Iic y, g x) = G y - 0 := by
      apply integral_Iic_of_hasDerivAt_of_tendsto
      · exact (hG y).continuousAt.continuousWithinAt
      · exact fun x _ => hG x
      · exact hg
      · exact hl
    rw [integral_sub hf.integrableOn hg, he, sub_zero]
    exact hb
  · rw [integral_undef hi, abs_zero]
    exact hε

private lemma component_close {P : FluidPar} {C K T : ℝ} {F : Flow}
    {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i a b, |∫ y in a..b, F.z P i t y| ≤ K)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume)
    {m : Fin 5 → ℝ} (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i)))
    (i : Fin 5) :
    UniformSmall (fun t y => cumulative (F.z P i t) y - starPrimitive P m i t y) := by
  have hZ := fun j : Fin 5 =>
    cumulative_primitive (z := F.z P j) (T := T) (fun t ht => hi t ht j)
  fin_cases i
  · exact sound_close hF hK hs (hZ 0) (hm 0)
  · exact second_sound_close hF hK hs (hZ 1) (hm 1)
  · exact slow_close hF hK hs 2 (by decide) (hZ 2) (hm 2)
  · exact slow_close hF hK hs 3 (by decide) (hZ 3) (hm 3)
  · exact slow_close hF hK hs 4 (by decide) (hZ 4) (hm 4)

end

/-- **Proposition 7.5 (the primitives converge),** by the transformation of Hopf and Cole. -/
theorem primitives_converge {P : FluidPar} {C K T : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ} (hF : LateFlow P C T F Jst)
    (hK : ∀ t ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i t y| ≤ K) (hs : ∀ t ≥ T, ∀ y, F.absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ))
    (hi : ∀ t ≥ T, ∀ i, Integrable (F.z P i t) volume) {m : Fin 5 → ℝ} (hm : ∀ i, Tendsto (fun t => ∫ y, F.z P i t y) atTop (𝓝 (m i))) :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ i y, |∫ x in Iic y, (F.z P i t x - starWave P m i t x)| ≤ η := by
  intro η hη
  have hc : ∀ᶠ t in atTop, ∀ i y,
      |cumulative (F.z P i t) y - starPrimitive P m i t y| ≤ η := by
    apply eventually_all.mpr
    intro i
    exact component_close hF hK hs hi hm i η hη
  filter_upwards [hc, eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)]
    with t ht htT ht'
  intro i y
  exact primitive_integral_bound (hi t htT i)
    (starPrimitive_deriv P m i ht') (starPrimitive_bot P m i ht') hη.le (ht i y)

end DiffusionWaves
