-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.WaveMass

public import DiffusionWaves.Fluid.WaveEquation

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped ENNReal Topology

namespace BecomesWavesAux

def WaveBd (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, |f x| ≤ C

lemma wave_const_bd (c : ℝ) : WaveBd (fun _ => c) :=
  ⟨|c|, fun _ => le_rfl⟩

lemma WaveBd.of_eq {f g : ℝ → ℝ} (hf : WaveBd f)
    (he : ∀ x, g x = f x) : WaveBd g := by
  rw [funext he]
  exact hf

lemma WaveBd.mul {f g : ℝ → ℝ} (hf : WaveBd f) (hg : WaveBd g) :
    WaveBd (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun x => ?_⟩
  change |f x * g x| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

lemma WaveBd.sub {f g : ℝ → ℝ} (hf : WaveBd f) (hg : WaveBd g) :
    WaveBd (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun x => ?_⟩
  change |f x - g x| ≤ C + D
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add (hC x) ?_)
  rw [abs_neg]
  exact hD x

lemma WaveBd.div {f g : ℝ → ℝ} (hf : WaveBd f) {b : ℝ}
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

structure WaveReg (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) k
  val : WaveBd k
  moment : WaveBd (fun x => x * k x)
  dx : WaveBd (deriv k)
  wdx : WaveBd (fun x => x * deriv k x)

lemma WaveReg.hasDeriv {k : ℝ → ℝ} (hk : WaveReg k) (x : ℝ) :
    HasDerivAt k (deriv k x) x := by
  exact ((hk.smooth.differentiable (by simp)) x).hasDerivAt

lemma wave_gaussian_bounds {a : ℝ} (ha : 0 < a) (x : ℝ) :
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

lemma wave_heat_reg {D : ℝ} (hD : 0 < D) (m : ℝ) :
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

lemma wave_err_smooth : ContDiff ℝ (⊤ : ℕ∞) errE := by
  rw [contDiff_infty_iff_deriv]
  constructor
  · exact fun x => (errE_hasDerivAt x).differentiableAt
  · have hd : deriv errE =
        fun x => Real.pi ^ (-(1 / 2) : ℝ) * Real.exp (-x ^ 2) :=
      funext fun x => (errE_hasDerivAt x).deriv
    rw [hd]
    fun_prop

lemma wave_phi_smooth (γ D m : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hopfPhi γ D m 1) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : ℝ => 1 + hopfQ γ D m * errE (x / Real.sqrt (4 * D * 1)))
  apply contDiff_const.add
  apply contDiff_const.mul
  apply wave_err_smooth.comp
  simp only [div_eq_mul_inv]
  fun_prop

lemma wave_phi_bd (γ D m : ℝ) :
    WaveBd (hopfPhi γ D m 1) := by
  refine ⟨1 + |hopfQ γ D m|, fun x => ?_⟩
  let z := x / Real.sqrt (4 * D * 1)
  change |1 + hopfQ γ D m * errE z| ≤ 1 + |hopfQ γ D m|
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_nonneg (errE_nonneg z)]
  exact add_le_add le_rfl
    (mul_le_of_le_one_right (abs_nonneg _) (errE_le_one z))

lemma wave_quotient_reg {k p : ℝ → ℝ} (hk : WaveReg k)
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

lemma wave_sound_reg {D : ℝ} (hD : 0 < D) (γ m : ℝ) :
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

noncomputable def waveScale (t : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹

lemma waveScale_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2) : ℝ) = waveScale t := by
  unfold waveScale
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]

lemma waveScale_pos {t : ℝ} (ht : 0 < t) :
    0 < waveScale t :=
  inv_pos.mpr (Real.sqrt_pos.2 ht)

lemma waveScale_sq {t : ℝ} (ht : 0 < t) :
    waveScale t ^ 2 = t⁻¹ := by
  unfold waveScale
  rw [inv_pow, Real.sq_sqrt ht.le]

lemma waveScale_le {t : ℝ} (ht : 1 ≤ t) :
    waveScale t ≤ 1 := by
  have ht₀ : 0 < t := by linarith
  have h : waveScale t ^ 2 * t = 1 := by
    rw [waveScale_sq ht₀, inv_mul_cancel₀ ht₀.ne']
  have h' := mul_le_mul_of_nonneg_left ht (sq_nonneg (waveScale t))
  nlinarith

lemma waveScale_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt waveScale (-(waveScale t ^ 3) / 2) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  unfold waveScale
  convert (Real.hasDerivAt_sqrt ht.ne').inv hs.ne' using 1 <;>
    field_simp <;> ring

lemma wave_heat_scale {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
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

lemma wave_form_smooth {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {v : ℝ}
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

lemma wave_form_partials {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {v : ℝ}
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

/-- A wave with a fixed profile `k`, the speed `-v` and the equation `∂_t f - v ∂_x f + l f ∂_x f = D ∂_x² f`. -/
def BwForm (D v l : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ k : ℝ → ℝ, WaveReg k ∧ WaveBd (deriv (deriv k)) ∧
    (∀ x, D * deriv (deriv k) x = -(1 / 2) * (k x + x * deriv k x) + l * (k x * deriv k x)) ∧
    ∀ t > (0 : ℝ), ∀ x, f t x = waveScale t * k (waveScale t * (x + v * t))

lemma bwProfile_bd {D l : ℝ} (hD : 0 < D) {k : ℝ → ℝ} (hk : WaveReg k)
    (he : ∀ x, D * deriv (deriv k) x =
      -(1 / 2) * (k x + x * deriv k x) + l * (k x * deriv k x)) :
    WaveBd (deriv (deriv k)) := by
  have h := ((wave_const_bd (l / D)).mul (hk.val.mul hk.dx)).sub
    ((wave_const_bd (1 / (2 * D))).mul (hk.val.sub ((wave_const_bd (-1)).mul hk.wdx)))
  refine h.of_eq fun x => ?_
  have h' := he x
  field_simp
  linarith

lemma bwHeat_form {D : ℝ} (hD : 0 < D) (m : ℝ) : BwForm D 0 0 (heatWave D m) := by
  have hk := wave_heat_reg hD m
  have hd (x : ℝ) : HasDerivAt (heatWave D m 1) (-(x / (2 * D)) * heatWave D m 1 x) x := by
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (4 * D * 1)) (-(2 * x) / (4 * D * 1)) x := by
      simpa using ((hasDerivAt_pow 2 x).neg).div_const (4 * D * 1)
    refine (h1.exp.const_mul (m / Real.sqrt (4 * Real.pi * D * 1))).congr_deriv ?_
    unfold heatWave
    field_simp
    ring
  have hd' : deriv (heatWave D m 1) = fun x => -(x / (2 * D)) * heatWave D m 1 x :=
    funext fun x => (hd x).deriv
  have he : ∀ x, D * deriv (deriv (heatWave D m 1)) x =
      -(1 / 2) * (heatWave D m 1 x + x * deriv (heatWave D m 1) x) +
        0 * (heatWave D m 1 x * deriv (heatWave D m 1) x) := by
    intro x
    have h2 : HasDerivAt (fun x => -(x / (2 * D)) * heatWave D m 1 x)
        (-(1 / (2 * D)) * heatWave D m 1 x +
          -(x / (2 * D)) * (-(x / (2 * D)) * heatWave D m 1 x)) x :=
      (((hasDerivAt_id x).div_const (2 * D)).neg).mul (hd x)
    rw [hd', h2.deriv]
    field_simp
    ring
  refine ⟨heatWave D m 1, hk, bwProfile_bd hD hk he, he, ?_⟩
  intro t ht x
  simpa only [zero_mul, add_zero] using wave_heat_scale hD ht m x

lemma bwSound_form {D γ : ℝ} (hD : 0 < D) (hγ : 1 < γ) (m v : ℝ) :
    BwForm D v ((γ + 1) / 4) (fun t x => soundWave γ D m t (x + v * t)) := by
  have hk := wave_sound_reg hD γ m
  have hs : ∀ t > (0 : ℝ), ∀ x,
      soundWave γ D m t x = waveScale t * soundWave γ D m 1 (waveScale t * (x + 0 * t)) := by
    intro t ht x
    simpa only [waveScale_eq ht, zero_mul, add_zero] using
      (soundWave_scale (m := m) (x := x) hγ hD ht)
  have he : ∀ x, D * deriv (deriv (soundWave γ D m 1)) x =
      -(1 / 2) * (soundWave γ D m 1 x + x * deriv (soundWave γ D m 1) x) +
        (γ + 1) / 4 * (soundWave γ D m 1 x * deriv (soundWave γ D m 1) x) := by
    intro x
    have h₁ := soundWave_eq (m := m) hγ hD 1 one_pos x
    have h₂ := (wave_form_partials hk hs one_pos x).1
    have hr : waveScale 1 = 1 := by simp [waveScale]
    simp only [hr] at h₂
    rw [h₂] at h₁
    rw [← h₁]
    simp only [zero_mul, add_zero, one_mul]
    ring
  refine ⟨soundWave γ D m 1, hk, bwProfile_bd hD hk he, he, ?_⟩
  intro t ht x
  simpa only [waveScale_eq ht] using
    (soundWave_scale (m := m) (x := x + v * t) hγ hD ht)

/-- The size of the wave and of its derivatives, and its equation. -/
lemma bwForm_bounds {D v l : ℝ} {f : ℝ → ℝ → ℝ} (h : BwForm D v l f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioi 0 ×ˢ (univ : Set ℝ)) ∧
    ∃ A ≥ (1 : ℝ), ∀ t > (0 : ℝ), ∀ x,
      |f t x| ≤ A * waveScale t ∧ |dy f t x| ≤ A * waveScale t ^ 2 ∧
      |dy (dy f) t x| ≤ A * waveScale t ^ 3 ∧
      dt f t x - v * dy f t x + l * (f t x * dy f t x) = D * dy (dy f) t x := by
  obtain ⟨k, hk, ⟨C₂, h₂⟩, he, hf⟩ := h
  obtain ⟨C₀, h₀⟩ := hk.val
  obtain ⟨C₁, h₁⟩ := hk.dx
  refine ⟨wave_form_smooth hk hf, 1 + |C₀| + |C₁| + |C₂|, by
    linarith [abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂], ?_⟩
  intro t ht x
  have hr := waveScale_pos ht
  have hy (z : ℝ) : dy f t z = waveScale t ^ 2 * deriv k (waveScale t * (z + v * t)) :=
    (wave_form_partials hk hf ht z).2
  have hdk : ContDiff ℝ (⊤ : ℕ∞) (deriv k) := (contDiff_infty_iff_deriv.1 hk.smooth).2
  have hyy : dy (dy f) t x =
      waveScale t ^ 3 * deriv (deriv k) (waveScale t * (x + v * t)) := by
    have hin : HasDerivAt (fun z => waveScale t * (z + v * t)) (waveScale t) x := by
      simpa using ((hasDerivAt_id x).add_const (v * t)).const_mul (waveScale t)
    have hdd := ((hdk.differentiable (by simp)) (waveScale t * (x + v * t))).hasDerivAt
    have h := (hdd.comp x hin).const_mul (waveScale t ^ 2)
    have hfun : dy f t = fun z => waveScale t ^ 2 * deriv k (waveScale t * (z + v * t)) :=
      funext hy
    change deriv (dy f t) x = _
    rw [hfun]
    refine h.deriv.trans ?_
    ring
  have hsz (c C : ℝ) (n : ℕ) (hc : |c| ≤ C) (hC : |C| ≤ 1 + |C₀| + |C₁| + |C₂|) :
      |waveScale t ^ n * c| ≤ (1 + |C₀| + |C₁| + |C₂|) * waveScale t ^ n := by
    rw [abs_mul, abs_of_pos (pow_pos hr n), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hc.trans (le_abs_self C)).trans hC)
      (pow_pos hr n).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf t ht]
    simpa using hsz _ C₀ 1 (h₀ _) (by linarith [abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂])
  · rw [hy]
    exact hsz _ C₁ 2 (h₁ _) (by linarith [abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂])
  · rw [hyy]
    exact hsz _ C₂ 3 (h₂ _) (by linarith [abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂])
  · have ht' : dt f t x = waveScale t ^ 2 *
        (-(waveScale t / 2) * (k (waveScale t * (x + v * t)) +
          waveScale t * (x + v * t) * deriv k (waveScale t * (x + v * t))) +
          v * deriv k (waveScale t * (x + v * t))) :=
      (wave_form_partials hk hf ht x).1
    rw [ht', hyy, hy, hf t ht]
    linear_combination -waveScale t ^ 3 * he (waveScale t * (x + v * t))

end BecomesWavesAux

end DiffusionWaves
