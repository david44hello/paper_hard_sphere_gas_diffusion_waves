-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.WavesShape

public import DiffusionWaves.Fluid.WaveMass

public import DiffusionWaves.Fluid.WaveEquation

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private def WaveBd (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, |f x| ≤ C

private lemma wave_const_bd (c : ℝ) : WaveBd (fun _ => c) :=
  ⟨|c|, fun _ => le_rfl⟩

private lemma WaveBd.of_eq {f g : ℝ → ℝ} (hf : WaveBd f)
    (he : ∀ x, g x = f x) : WaveBd g := by
  rw [funext he]
  exact hf

private lemma WaveBd.mul {f g : ℝ → ℝ} (hf : WaveBd f) (hg : WaveBd g) :
    WaveBd (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun x => ?_⟩
  change |f x * g x| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

private lemma WaveBd.sub {f g : ℝ → ℝ} (hf : WaveBd f) (hg : WaveBd g) :
    WaveBd (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun x => ?_⟩
  change |f x - g x| ≤ C + D
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add (hC x) ?_)
  rw [abs_neg]
  exact hD x

private lemma WaveBd.div {f g : ℝ → ℝ} (hf : WaveBd f) {b : ℝ}
    (hb : 0 < b) (hg : ∀ x, b ≤ g x) :
    WaveBd (fun x => f x / g x) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C / b, fun x => ?_⟩
  change |f x / g x| ≤ C / b
  rw [abs_div, abs_of_pos (hb.trans_le (hg x))]
  calc
    _ ≤ C / g x :=
      div_le_div_of_nonneg_right (hC x) (hb.le.trans (hg x))
    _ ≤ C / b :=
      div_le_div_of_nonneg_left ((abs_nonneg _).trans (hC x)) hb (hg x)

private structure WaveReg (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) k
  val : WaveBd k
  moment : WaveBd (fun x => x * k x)
  dx : WaveBd (deriv k)
  wdx : WaveBd (fun x => x * deriv k x)

private lemma WaveReg.hasDeriv {k : ℝ → ℝ} (hk : WaveReg k) (x : ℝ) :
    HasDerivAt k (deriv k x) x := by
  exact ((hk.smooth.differentiable (by simp)) x).hasDerivAt

private lemma wave_gaussian_bounds {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |Real.exp (-x ^ 2 / a)| ≤ 1 ∧
      |x * Real.exp (-x ^ 2 / a)| ≤ a + 1 ∧
      |x * (x * Real.exp (-x ^ 2 / a))| ≤ a := by
  let u := x ^ 2 / a
  have hu : 0 ≤ u := div_nonneg (sq_nonneg _) ha.le
  have he : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have h₀ : Real.exp (-u) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr hu
  have h₂ : x ^ 2 * Real.exp (-u) ≤ a := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u),
      mul_comm a, ← div_le_iff₀ ha]
    change u ≤ Real.exp u
    linarith [Real.add_one_le_exp u]
  rw [neg_div]
  change |Real.exp (-u)| ≤ 1 ∧
    |x * Real.exp (-u)| ≤ a + 1 ∧
    |x * (x * Real.exp (-u))| ≤ a
  refine ⟨?_, ?_, ?_⟩
  · rwa [abs_of_nonneg he]
  · rw [abs_mul, abs_of_nonneg he]
    have hx : |x| ≤ x ^ 2 + 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
    calc
      _ ≤ (x ^ 2 + 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hx he
      _ ≤ a + 1 := by
        rw [add_mul, one_mul]
        exact add_le_add h₂ h₀
  · rw [← mul_assoc, ← pow_two, abs_of_nonneg (mul_nonneg (sq_nonneg x) he)]
    exact h₂

private lemma wave_heat_reg {D : ℝ} (hD : 0 < D) (m : ℝ) :
    WaveReg (heatWave D m 1) := by
  let a := 4 * D * 1
  let b := m / Real.sqrt (4 * Real.pi * D * 1)
  let g := fun x : ℝ => Real.exp (-x ^ 2 / a)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have h₀ : WaveBd g :=
    ⟨1, fun x => (wave_gaussian_bounds ha x).1⟩
  have h₁ : WaveBd (fun x => x * g x) :=
    ⟨a + 1, fun x => (wave_gaussian_bounds ha x).2.1⟩
  have h₂ : WaveBd (fun x => x * (x * g x)) :=
    ⟨a, fun x => (wave_gaussian_bounds ha x).2.2⟩
  have hk : WaveBd (heatWave D m 1) :=
    (wave_const_bd b).mul h₀
  have hx : WaveBd (fun x => x * heatWave D m 1 x) := by
    refine ((wave_const_bd b).mul h₁).of_eq ?_
    intro x
    change x * (b * g x) = b * (x * g x)
    ring
  have hd (x : ℝ) :
      deriv (heatWave D m 1) x =
        (-2 / a) * (x * heatWave D m 1 x) := by
    change deriv (fun z : ℝ => b * Real.exp (-z ^ 2 / a)) x =
      (-2 / a) * (x * (b * Real.exp (-x ^ 2 / a)))
    have h : HasDerivAt (fun z : ℝ => -z ^ 2 / a) ((-2 / a) * x) x := by
      convert (((hasDerivAt_id' x).pow 2).neg.div_const a) using 1 <;>
        norm_num <;> ring
    refine (h.exp.const_mul b).deriv.trans ?_
    ring
  refine ⟨?_, hk, hx, ((wave_const_bd (-2 / a)).mul hx).of_eq hd, ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ => b * Real.exp (-z ^ 2 / a))
    simp only [div_eq_mul_inv]
    fun_prop
  · refine ((wave_const_bd (-2 / a)).mul ((wave_const_bd b).mul h₂)).of_eq ?_
    intro x
    change x * deriv (heatWave D m 1) x = (-2 / a) * (b * (x * (x * g x)))
    rw [hd]
    change x * ((-2 / a) * (x * (b * g x))) =
      (-2 / a) * (b * (x * (x * g x)))
    ring

private lemma wave_err_smooth : ContDiff ℝ (⊤ : ℕ∞) errE := by
  rw [contDiff_infty_iff_deriv]
  constructor
  · exact fun x => (errE_hasDerivAt x).differentiableAt
  · have hd : deriv errE =
        fun x => Real.pi ^ (-(1 / 2) : ℝ) * Real.exp (-x ^ 2) :=
      funext fun x => (errE_hasDerivAt x).deriv
    rw [hd]
    fun_prop

private lemma wave_phi_smooth (γ D m : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hopfPhi γ D m 1) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : ℝ => 1 + hopfQ γ D m * errE (x / Real.sqrt (4 * D * 1)))
  apply contDiff_const.add
  apply contDiff_const.mul
  apply wave_err_smooth.comp
  simp only [div_eq_mul_inv]
  fun_prop

private lemma wave_phi_bd (γ D m : ℝ) :
    WaveBd (hopfPhi γ D m 1) := by
  refine ⟨1 + |hopfQ γ D m|, fun x => ?_⟩
  let z := x / Real.sqrt (4 * D * 1)
  change |1 + hopfQ γ D m * errE z| ≤ 1 + |hopfQ γ D m|
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_nonneg (errE_nonneg z)]
  exact add_le_add le_rfl
    (mul_le_of_le_one_right (abs_nonneg _) (errE_le_one z))

private lemma wave_quotient_reg {k p : ℝ → ℝ} (hk : WaveReg k)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hpb : WaveBd p)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x, b ≤ p x)
    (c q : ℝ) (hdp : ∀ x, HasDerivAt p (q * k x) x) :
    WaveReg (fun x => c * (q * k x / p x)) := by
  have hpne (x : ℝ) : p x ≠ 0 := (hb.trans_le (hl x)).ne'
  have hl₂ (x : ℝ) : b ^ 2 ≤ p x ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul (hl x) (hl x) hb.le (hb.le.trans (hl x))
  have hb₂ : 0 < b ^ 2 := by positivity
  have hc := wave_const_bd c
  have hq := wave_const_bd q
  have hv := hq.mul hk.val
  have hv' := hq.mul hk.dx
  have hw := hq.mul hk.moment
  have hw' := hq.mul hk.wdx
  have hd (x : ℝ) :
      deriv (fun z => c * (q * k z / p z)) x =
        c * ((q * deriv k x * p x - q * k x * (q * k x)) / p x ^ 2) := by
    exact ((((hk.hasDeriv x).const_mul q).div (hdp x) (hpne x)).const_mul c).deriv
  refine ⟨?_, hc.mul (hv.div hb hl), ?_, ?_, ?_⟩
  · exact contDiff_const.mul ((contDiff_const.mul hk.smooth).div hp hpne)
  · refine (hc.mul (hw.div hb hl)).of_eq ?_
    intro x
    change x * (c * (q * k x / p x)) = c * (q * (x * k x) / p x)
    ring
  · have hnum := (hv'.mul hpb).sub (hv.mul hv)
    exact (hc.mul (hnum.div (g := fun x => p x ^ 2) hb₂ hl₂)).of_eq hd
  · have hnum := (hw'.mul hpb).sub (hw.mul hv)
    refine (hc.mul (hnum.div (g := fun x => p x ^ 2) hb₂ hl₂)).of_eq ?_
    intro x
    change x * deriv (fun z => c * (q * k z / p z)) x =
      c * ((q * (x * deriv k x) * p x - q * (x * k x) * (q * k x)) / p x ^ 2)
    rw [hd]
    ring

private lemma wave_sound_reg {D : ℝ} (hD : 0 < D) (γ m : ℝ) :
    WaveReg (soundWave γ D m 1) := by
  obtain ⟨b, hb, hl⟩ := hopfPhi_lower γ D m
  have he : soundWave γ D m 1 =
      fun x => -(8 * D / (γ + 1)) *
        (hopfQ γ D m * heatWave D 1 1 x / hopfPhi γ D m 1 x) := by
    funext x
    exact soundWave_formula hD (by norm_num) x
  rw [he]
  exact wave_quotient_reg (wave_heat_reg hD 1)
    (wave_phi_smooth γ D m) (wave_phi_bd γ D m)
    hb (hl 1) (-(8 * D / (γ + 1))) (hopfQ γ D m)
    (fun x => hopfPhi_hasDerivAt hD (by norm_num) x)

private noncomputable def waveScale (t : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹

private lemma waveScale_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2) : ℝ) = waveScale t := by
  unfold waveScale
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]

private lemma waveScale_pos {t : ℝ} (ht : 0 < t) :
    0 < waveScale t :=
  inv_pos.mpr (Real.sqrt_pos.2 ht)

private lemma waveScale_sq {t : ℝ} (ht : 0 < t) :
    waveScale t ^ 2 = t⁻¹ := by
  unfold waveScale
  rw [inv_pow, Real.sq_sqrt ht.le]

private lemma waveScale_le {t : ℝ} (ht : 1 ≤ t) :
    waveScale t ≤ 1 := by
  have ht₀ : 0 < t := by linarith
  have h : waveScale t ^ 2 * t = 1 := by
    rw [waveScale_sq ht₀, inv_mul_cancel₀ ht₀.ne']
  have h' := mul_le_mul_of_nonneg_left ht (sq_nonneg (waveScale t))
  nlinarith

private lemma waveScale_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt waveScale (-(waveScale t ^ 3) / 2) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  unfold waveScale
  convert (Real.hasDerivAt_sqrt ht.ne').inv hs.ne' using 1 <;>
    field_simp <;> ring

private lemma wave_heat_scale {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (m x : ℝ) :
    heatWave D m t x = waveScale t * heatWave D m 1 (waveScale t * x) := by
  have he : -x ^ 2 / (4 * D * t) =
      -(waveScale t * x) ^ 2 / (4 * D * 1) := by
    rw [mul_pow, waveScale_sq ht]
    field_simp <;> ring
  unfold heatWave
  rw [he, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * D),
    mul_one (4 * Real.pi * D)]
  simp only [waveScale, div_eq_mul_inv, mul_inv_rev]
  ring

private def WaveForm (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (k : ℝ → ℝ) (v : ℝ), WaveReg k ∧
    ∀ t > (0 : ℝ), ∀ x, f t x = waveScale t * k (waveScale t * (x + v * t))

private lemma wave_heat_form {D : ℝ} (hD : 0 < D) (m : ℝ) :
    WaveForm (heatWave D m) := by
  refine ⟨heatWave D m 1, 0, wave_heat_reg hD m, ?_⟩
  intro t ht x
  simpa only [zero_mul, add_zero] using wave_heat_scale hD ht m x

private lemma wave_sound_form {D γ : ℝ} (hD : 0 < D) (hγ : 1 < γ)
    (m v : ℝ) :
    WaveForm (fun t x => soundWave γ D m t (x + v * t)) := by
  refine ⟨soundWave γ D m 1, v, wave_sound_reg hD γ m, ?_⟩
  intro t ht x
  simpa only [waveScale_eq ht] using
    (soundWave_scale (m := m) (x := x + v * t) hγ hD ht)

private lemma waveAt_form (V : FluidPar) (m : Fin 5 → ℝ) (i : Fin 5) :
    WaveForm (waveAt V m i) := by
  fin_cases i
  · change WaveForm
      (fun t x => soundWave (5 / 3) V.D (m 0) t (x - Real.sqrt (5 / 3) * t))
    simpa only [neg_mul, sub_eq_add_neg] using
      (wave_sound_form (γ := 5 / 3) V.D_pos (by norm_num)
        (m 0) (-Real.sqrt (5 / 3)))
  · change WaveForm
      (fun t x => soundWave (5 / 3) V.D (m 1) t (x + Real.sqrt (5 / 3) * t))
    exact wave_sound_form V.D_pos (by norm_num) (m 1) (Real.sqrt (5 / 3))
  · exact wave_heat_form V.α_pos (m 2)
  · exact wave_heat_form V.μ₂_pos (m 3)
  · exact wave_heat_form V.μ₂_pos (m 4)

private lemma wave_form_smooth {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {v : ℝ}
    (hk : WaveReg k)
    (hf : ∀ t > (0 : ℝ), ∀ x,
      f t x = waveScale t * k (waveScale t * (x + v * t))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioi 0 ×ˢ univ) := by
  let F := fun z : ℝ × ℝ =>
    waveScale z.1 * k (waveScale z.1 * (z.2 + v * z.1))
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi 0 ×ˢ univ) := by
    intro z hz
    have ht : 0 < z.1 := hz.1
    have hfst : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ => u.1) z := by
      fun_prop
    have hs : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : ℝ × ℝ => waveScale u.1) z := by
      exact (hfst.sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
    have hu : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u : ℝ × ℝ => u.2 + v * u.1) z := by
      fun_prop
    have harg := hs.mul hu
    have hcomp := hk.smooth.contDiffAt.comp z harg
    exact (hs.mul hcomp).contDiffWithinAt
  apply hF.congr
  intro z hz
  exact hf z.1 hz.1 z.2

private lemma wave_form_partials {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {v : ℝ}
    (hk : WaveReg k)
    (hf : ∀ t > (0 : ℝ), ∀ x,
      f t x = waveScale t * k (waveScale t * (x + v * t)))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let r := waveScale t
    let y := r * (x + v * t)
    deriv (fun s => f s x) t =
      r ^ 2 * (-(r / 2) * (k y + y * deriv k y) + v * deriv k y) ∧
    deriv (f t) x = r ^ 2 * deriv k y := by
  let r := waveScale t
  let y := r * (x + v * t)
  have hd := hk.hasDeriv y
  constructor
  · have he : (fun s => f s x) =ᶠ[𝓝 t]
        (fun s => waveScale s * k (waveScale s * (x + v * s))) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hf s hs x
    have hs := waveScale_deriv ht
    have hu : HasDerivAt (fun s : ℝ => x + v * s) v t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul v).const_add x
    have harg := hs.mul hu
    have hprod := hs.mul (hd.comp t harg)
    rw [he.deriv_eq]
    refine hprod.deriv.trans ?_
    simp only [Function.comp_apply, Pi.mul_apply, y, r] <;> ring
  · have he : f t = fun z => r * k (r * (z + v * t)) :=
      funext (hf t ht)
    have harg := ((hasDerivAt_id' x).add_const (v * t)).const_mul r
    have hprod := (hd.comp x harg).const_mul r
    rw [he]
    refine hprod.deriv.trans ?_
    simp only [Function.comp_apply, mul_one, y, r] <;> ring

private lemma wave_partial_bound {r a b y v B C E : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (ha : |a| ≤ B)
    (hb : |b| ≤ C) (hy : |y * b| ≤ E) :
    |-(r / 2) * (a + y * b) + v * b| + |b| ≤ B + E + |v| * C + C := by
  have hr' : |-(r / 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
    linarith
  refine add_le_add ((abs_add_le _ _).trans ?_) hb
  rw [abs_mul, abs_mul v b]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hb (abs_nonneg v))
  exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans
    ((abs_add_le _ _).trans (add_le_add ha hy))

private lemma wave_form_bound {f : ℝ → ℝ → ℝ} (h : WaveForm f) :
    ∃ A ≥ (1 : ℝ), ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioi 0 ×ˢ univ) ∧
      ∀ t ≥ (1 : ℝ), ∀ x, |f t x| ≤ A * t ^ (-(1 / 2) : ℝ) ∧
        |deriv (fun s => f s x) t| + |deriv (f t) x| ≤ A * t⁻¹ := by
  obtain ⟨k, v, hk, hf⟩ := h
  obtain ⟨B, hB⟩ := hk.val
  obtain ⟨C, hC⟩ := hk.dx
  obtain ⟨E, hE⟩ := hk.wdx
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  let A := 1 + (B + E + |v| * C + C)
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (by positivity)
  have hBA : B ≤ A := by
    dsimp [A]
    linarith [mul_nonneg (abs_nonneg v) hC₀]
  have hDA : B + E + |v| * C + C ≤ A := by
    dsimp [A]
    linarith
  refine ⟨A, hA, wave_form_smooth hk hf, ?_⟩
  intro t ht x
  have ht₀ : 0 < t := by linarith
  have hr := waveScale_pos ht₀
  let y := waveScale t * (x + v * t)
  constructor
  · rw [hf t ht₀ x, waveScale_eq ht₀, abs_mul, abs_of_pos hr, mul_comm A]
    exact mul_le_mul_of_nonneg_left ((hB y).trans hBA) hr.le
  · obtain ⟨hdt, hdx⟩ := wave_form_partials hk hf ht₀ x
    have hp := wave_partial_bound (v := v) (y := y) hr.le
      (waveScale_le ht) (hB y) (hC y) (hE y)
    rw [hdt, hdx, abs_mul, abs_mul (waveScale t ^ 2),
      abs_of_nonneg (sq_nonneg (waveScale t)), ← mul_add,
      waveScale_sq ht₀, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hp.trans hDA) (inv_nonneg.mpr ht₀.le)

/-- The five waves are smooth, of the size `t^{-1/2}`, and their first derivatives are of the size `t^{-1}`. -/
theorem wave_bounds (V : FluidPar) (m : Fin 5 → ℝ) : ∃ A ≥ (1 : ℝ), ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (waveAt V m i)) (Ioi 0 ×ˢ univ) ∧
    ∀ t ≥ (1 : ℝ), ∀ x, |waveAt V m i t x| ≤ A * t ^ (-(1 / 2) : ℝ) ∧
      |deriv (fun s => waveAt V m i s x) t| + |deriv (waveAt V m i t) x| ≤ A * t⁻¹ := by
  have h (i : Fin 5) := wave_form_bound (waveAt_form V m i)
  choose A hA hbound using h
  obtain ⟨B, hB⟩ := (Set.finite_range A).bddAbove
  have hle (i : Fin 5) : A i ≤ B := hB (Set.mem_range_self i)
  refine ⟨B, (hA 0).trans (hle 0), ?_⟩
  intro i
  refine ⟨(hbound i).1, ?_⟩
  intro t ht x
  have ht₀ : 0 < t := by linarith
  obtain ⟨hv, hd⟩ := (hbound i).2 t ht x
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right (hle i) (by positivity)),
    hd.trans (mul_le_mul_of_nonneg_right (hle i) (by positivity))⟩

end DiffusionWaves
