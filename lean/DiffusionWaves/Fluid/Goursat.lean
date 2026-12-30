-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Defs

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ContDiff

/-- The speed of sound as a function of `r = r_+ - r_-`. -/
noncomputable def FluidPar.chat (P : FluidPar) (r : ℝ) : ℝ :=
  Real.sqrt P.γ * (1 + (P.γ - 1) / (4 * Real.sqrt P.γ) * r) ^ ((P.γ + 1) / (P.γ - 1))

/-- `η` with the flux `ξ` is an entropy of the equations of sound for `|r_±| < ρ` whose lowest part is `r_+^q`: the Goursat problem
of the paper with `(k_+, k_-) = (1, 0)`, together with the properties of its solution that are used. -/
structure IsPlusEntropy (P : FluidPar) (q : ℕ) (ρ C : ℝ) (η ξ : ℝ → ℝ → ℝ) : Prop where
  smooth_η : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry η) (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ)
  smooth_ξ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ξ) (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ)
  flux_p : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, deriv (fun x => ξ x b) a = P.chat (a - b) * deriv (fun x => η x b) a
  flux_m : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, deriv (ξ a) b = -(P.chat (a - b) * deriv (η a) b)
  main : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, |η a b - a ^ q| ≤ C * (|a| + |b|) ^ (q + 1) ∧
    |ξ a b - Real.sqrt P.γ * a ^ q| ≤ C * (|a| + |b|) ^ (q + 1)
  deriv_p : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, |deriv (fun x => η x b) a - q * a ^ (q - 1)| ≤ C * (|a| + |b|) ^ q
  deriv_m : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ, |deriv (η a) b| ≤ C * (|a| + |b|) ^ q
  second : ∀ a ∈ Ioo (-ρ) ρ, ∀ b ∈ Ioo (-ρ) ρ,
    |deriv (fun x => deriv (fun x' => η x' b) x) a - q * (q - 1) * a ^ (q - 2)| ≤ C * (|a| + |b|) ^ (q - 1) ∧
    |deriv (fun x => deriv (η x) b) a| ≤ C * (|a| + |b|) ^ (q - 1) ∧ |deriv (deriv (η a)) b| ≤ C * (|a| + |b|) ^ (q - 1)

noncomputable section

private def coeff (d Q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -((n + d) * (n + Q + d) / ((n + 1) * (n + Q + 1))) * coeff d Q n

private def dc (c : ℕ → ℝ) (n : ℕ) : ℝ := (n + 1) * c (n + 1)

private def series (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, c n * x ^ n

private lemma coeff_eq (d Q : ℝ) (hQ : 0 < Q) (n : ℕ) :
    (n + Q + 1) * dc (coeff d Q) n +
      (n + d) * (n + Q + d) * coeff d Q n = 0 := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + Q + 1 ≠ 0 := by positivity
  rw [dc, coeff]
  field_simp
  <;> ring

private lemma coeff_bound (d Q : ℝ) (hd : 0 < d) (hQ : 0 < Q) (n : ℕ) :
    |coeff d Q n| ≤ ((1 + d) * (1 + Q + d)) ^ n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := by positivity
    have h₁ : (n : ℝ) + d ≤ (1 + d) * (n + 1) := by
      nlinarith [mul_nonneg hn hd.le]
    have h₂ : (n : ℝ) + Q + d ≤ (1 + Q + d) * (n + Q + 1) := by
      nlinarith [mul_nonneg hn hQ.le, mul_nonneg hn hd.le,
        mul_nonneg hQ.le hd.le, sq_nonneg Q]
    have hr : ((n : ℝ) + d) * (n + Q + d) / ((n + 1) * (n + Q + 1))
        ≤ (1 + d) * (1 + Q + d) := by
      apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * (n + Q + 1))).2
      calc
        _ ≤ ((1 + d) * (n + 1)) * ((1 + Q + d) * (n + Q + 1)) :=
          mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = _ := by ring
    rw [coeff, abs_mul, abs_neg, abs_of_pos (by positivity :
      0 < ((n : ℝ) + d) * (n + Q + d) / ((n + 1) * (n + Q + 1))), pow_succ']
    exact mul_le_mul hr ih (abs_nonneg _) (by positivity)

private lemma series_zero (c : ℕ → ℝ) : series c 0 = c 0 := by
  unfold series
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private def SeriesBound (c : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ j : ℕ, Summable (fun n : ℕ => (n : ℝ) ^ j * (|c n| * r ^ n))

private lemma series_bound_geom {c : ℕ → ℝ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hsmall : R * r < 1)
    (hc : ∀ n : ℕ, |c n| ≤ R ^ n) : SeriesBound c r := by
  intro j
  have hn : ‖R * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hR hr)]
    exact hsmall
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ j * (R * r) ^ n) := by
    simpa only [Nat.cast_pow, smul_eq_mul] using
      summable_pow_mul_geometric_of_norm_lt_one j hn
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs
  intro n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc n) (by positivity)) (by positivity)

private lemma series_bound_dc {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hc : SeriesBound c r) : SeriesBound (dc c) r := by
  intro j
  have hs := ((summable_nat_add_iff 1).mpr (hc (j + 1))).mul_left r⁻¹
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs
  intro n
  simp only [dc, Nat.cast_add, Nat.cast_one, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1) ^ j * (((n : ℝ) + 1) * |c (n + 1)| * r ^ n) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)
    _ = _ := by
      rw [pow_succ ((n : ℝ) + 1) j, pow_succ r n]
      field_simp
      <;> ring

private lemma series_majorant {c : ℕ → ℝ} {r : ℝ}
    (hc : SeriesBound c r) :
    Summable (fun n : ℕ => |c n| * r ^ n) := by
  simpa only [pow_zero, one_mul] using hc 0

private lemma series_term_bound {c : ℕ → ℝ} {r x : ℝ}
    (hx : x ∈ Ioo (-r) r) (n : ℕ) :
    ‖c n * x ^ n‖ ≤ |c n| * r ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg x) (abs_lt.mpr hx).le n) (abs_nonneg _)

private lemma series_summable {c : ℕ → ℝ} {r x : ℝ}
    (hc : SeriesBound c r) (hx : x ∈ Ioo (-r) r) :
    Summable (fun n : ℕ => c n * x ^ n) := by
  exact Summable.of_norm_bounded (series_majorant hc)
    (fun n => series_term_bound hx n)

private lemma series_derivative {c : ℕ → ℝ} {r x : ℝ}
    (hr : 0 < r) (hc : SeriesBound c r) (hx : x ∈ Ioo (-r) r) :
    HasDerivAt (series c) (series (dc c) x) x := by
  let g := fun (n : ℕ) (y : ℝ) => c (n + 1) * y ^ (n + 1)
  let g' := fun (n : ℕ) (y : ℝ) => dc c n * y ^ n
  have hd : ∀ n y, y ∈ Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    simpa only [g, g', dc, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow (n + 1) y).const_mul (c (n + 1))
  have hb : ∀ n y, y ∈ Ioo (-r) r → ‖g' n y‖ ≤ |dc c n| * r ^ n :=
    fun n _ hy => series_term_bound hy n
  have hs : Summable (fun n => g n x) :=
    (summable_nat_add_iff 1).mpr (series_summable hc hx)
  have ht : HasDerivAt (fun y => ∑' n, g n y) (∑' n, g' n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
      (series_majorant (series_bound_dc hr hc))
      (show IsOpen (Ioo (-r) r) from isOpen_Ioo) isPreconnected_Ioo
    all_goals first | exact hd | exact hb | exact hx | exact hs | exact x
  have he : series c =ᶠ[𝓝 x] (fun y => c 0 + ∑' n, g n y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    unfold series
    rw [(series_summable hc hy).tsum_eq_zero_add, pow_zero, mul_one]
  exact (ht.const_add (c 0)).congr_of_eventuallyEq he

private lemma series_smooth {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hc : SeriesBound c r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (series c) (Ioo (-r) r) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing c with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (series_derivative hr hc hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (series c) (Ioo (-r) r) :=
      fun x hx => (series_derivative hr hc hx).differentiableAt.differentiableWithinAt
    have hs : ContDiffOn ℝ n (deriv (series c)) (Ioo (-r) r) :=
      (@ih (dc c) (series_bound_dc hr hc)).congr
        (fun x hx => (series_derivative hr hc hx).deriv)
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    simp [hd, hs]

private lemma series_regular (c : ℕ → ℝ) (R : ℝ) (hR : 0 < R)
    (hc : ∀ n : ℕ, |c n| ≤ R ^ n) :
    ∃ r > (0 : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (series c) (Ioo (-r) r) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (series (dc c)) (Ioo (-r) r) ∧
      ∀ x ∈ Ioo (-r) r,
        HasDerivAt (series c) (series (dc c) x) x ∧
        HasDerivAt (series (dc c)) (series (dc (dc c)) x) x ∧
        Summable (fun n : ℕ => c n * x ^ n) ∧
        Summable (fun n : ℕ => dc c n * x ^ n) ∧
        Summable (fun n : ℕ => dc (dc c) n * x ^ n) := by
  let r := 1 / (2 * R)
  have hr : 0 < r := by unfold r; positivity
  have hsmall : R * r < 1 := by
    unfold r
    field_simp
    <;> linarith
  have h₀ := series_bound_geom hR hr hsmall hc
  have h₁ := series_bound_dc hr h₀
  have h₂ := series_bound_dc hr h₁
  refine ⟨r, hr, series_smooth hr h₀, series_smooth hr h₁, ?_⟩
  intro x hx
  exact ⟨series_derivative hr h₀ hx, series_derivative hr h₁ hx,
    series_summable h₀ hx, series_summable h₁ hx, series_summable h₂ hx⟩

private lemma hasSum_shift_zero {f : ℕ → ℝ} {s : ℝ}
    (hf : f 0 = 0) (hs : HasSum (fun n => f (n + 1)) s) :
    HasSum f s := by
  have ht : Summable f := (summable_nat_add_iff 1).mp hs.summable
  have he : (∑' n, f n) = s := by
    rw [ht.tsum_eq_zero_add, hf, zero_add, hs.tsum_eq]
  rw [← he]
  exact ht.hasSum

private lemma hasSum_weight (c : ℕ → ℝ) (x : ℝ)
    (h : Summable (fun n : ℕ => dc c n * x ^ n)) :
    HasSum (fun n : ℕ => (n : ℝ) * (c n * x ^ n)) (x * series (dc c) x) := by
  apply hasSum_shift_zero
  · simp
  · have hh : HasSum (fun n : ℕ => dc c n * x ^ n) (series (dc c) x) := h.hasSum
    convert hh.mul_left x using 1
    funext n
    simp only [dc, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private lemma hasSum_affine_weight (c : ℕ → ℝ) (x A : ℝ)
    (h : Summable (fun n : ℕ => c n * x ^ n))
    (h' : Summable (fun n : ℕ => dc c n * x ^ n)) :
    HasSum (fun n : ℕ => ((n : ℝ) + A) * (c n * x ^ n))
      (x * series (dc c) x + A * series c x) := by
  have hh : HasSum (fun n : ℕ => c n * x ^ n) (series c x) := h.hasSum
  convert (hasSum_weight c x h').add (hh.mul_left A) using 1
  funext n
  ring

private lemma series_ode (d Q : ℝ) (hQ : 0 < Q) (x : ℝ)
    (h₀ : Summable (fun n : ℕ => coeff d Q n * x ^ n))
    (h₁ : Summable (fun n : ℕ => dc (coeff d Q) n * x ^ n))
    (h₂ : Summable (fun n : ℕ => dc (dc (coeff d Q)) n * x ^ n)) :
    x * (1 + x) * series (dc (dc (coeff d Q))) x +
      ((Q + 1) * (1 + x) + 2 * d * x) * series (dc (coeff d Q)) x +
      d * (Q + d) * series (coeff d Q) x = 0 := by
  let c := coeff d Q
  have ht := hasSum_affine_weight (dc c) x (Q + 1) h₁ h₂
  have hu := hasSum_affine_weight (dc c) x (Q + 1 + 2 * d) h₁ h₂
  have hv : HasSum
      (fun n : ℕ => (n : ℝ) * (n + Q + 2 * d) * (c n * x ^ n))
      (x * (x * series (dc (dc c)) x + (Q + 1 + 2 * d) * series (dc c) x)) := by
    apply hasSum_shift_zero
    · simp
    · convert hu.mul_left x using 1
      funext n
      simp only [dc, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  have hw : HasSum (fun n : ℕ => c n * x ^ n) (series c x) := h₀.hasSum
  have hs := ht.add (hv.add (hw.mul_left (d * (Q + d))))
  have he :
      (fun n : ℕ =>
        ((n : ℝ) + (Q + 1)) * (dc c n * x ^ n) +
          ((n : ℝ) * (n + Q + 2 * d) * (c n * x ^ n) +
            d * (Q + d) * (c n * x ^ n))) = fun _ => (0 : ℝ) := by
    funext n
    have hn : ((n : ℝ) + Q + 1) * dc c n +
        (n + d) * (n + Q + d) * c n = 0 := coeff_eq d Q hQ n
    linear_combination (x ^ n) * hn
  have hz := hs.tsum_eq
  change (∑' n : ℕ, (((n : ℝ) + (Q + 1)) * (dc c n * x ^ n) +
    ((n : ℝ) * (n + Q + 2 * d) * (c n * x ^ n) +
      d * (Q + d) * (c n * x ^ n)))) = _ at hz
  rw [he, tsum_zero] at hz
  change x * (1 + x) * series (dc (dc c)) x +
    ((Q + 1) * (1 + x) + 2 * d * x) * series (dc c) x +
    d * (Q + d) * series c x = 0
  linear_combination -hz

private structure Profile (d Q : ℝ) (f w u : ℝ → ℝ) : Prop where
  f_zero : f 0 = 1
  w_zero : w 0 = 1
  u_zero : u 0 = -2 * d / (Q + 1)
  regular : ∀ᶠ x in 𝓝 (0 : ℝ),
    ContDiffAt ℝ (⊤ : ℕ∞) f x ∧
    ContDiffAt ℝ (⊤ : ℕ∞) w x ∧
    w x = f x + x * u x ∧
    HasDerivAt f ((Q + d) / 2 * u x) x ∧
    HasDerivAt w ((d - Q) / 2 * u x - 2 * d / (1 + x) * w x) x

private lemma profile_exists (d Q : ℝ) (hd : 0 < d) (hQ : 0 < Q) :
    ∃ f w u : ℝ → ℝ, Profile d Q f w u := by
  let c := coeff d Q
  let f := series c
  let v := series (dc c)
  let u := fun x : ℝ => 2 / (Q + d) * v x
  let w := fun x : ℝ => f x + x * u x
  obtain ⟨r, hr, hf, hv, hder⟩ :=
    series_regular c ((1 + d) * (1 + Q + d)) (by positivity)
      (coeff_bound d Q hd hQ)
  have hqd : Q + d ≠ 0 := by positivity
  have hq₁ : Q + 1 ≠ 0 := by positivity
  have hf₀ : f 0 = 1 := by simp [f, c, series_zero, coeff]
  refine ⟨f, w, u, hf₀, ?_, ?_, ?_⟩
  · simp [w, hf₀]
  · change 2 / (Q + d) * series (dc c) 0 = _
    rw [series_zero]
    simp only [c, dc, coeff, Nat.cast_zero, zero_add, one_mul]
    field_simp
    <;> ring
  · have hi : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    have hp : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x :=
      (continuousAt_const.add continuousAt_id).eventually
        (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0))
    filter_upwards [hi, hp] with x hx hx'
    obtain ⟨hfx, hvx, hs₀, hs₁, hs₂⟩ := hder x hx
    have hfc : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
      hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hvc : ContDiffAt ℝ (⊤ : ℕ∞) v x :=
      hv.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have huc : ContDiffAt ℝ (⊤ : ℕ∞) u x := contDiffAt_const.mul hvc
    have hwc : ContDiffAt ℝ (⊤ : ℕ∞) w x :=
      hfc.add (contDiffAt_id.mul huc)
    refine ⟨hfc, hwc, rfl, ?_, ?_⟩
    · change HasDerivAt f ((Q + d) / 2 * (2 / (Q + d) * v x)) x
      have he : (Q + d) / 2 * (2 / (Q + d) * v x) = v x := by
        field_simp
      rw [he]
      exact hfx
    · let v' := series (dc (dc c)) x
      have hu : HasDerivAt u (2 / (Q + d) * v') x :=
        hvx.const_mul (2 / (Q + d))
      have hw : HasDerivAt w (v x + (1 * u x + x * (2 / (Q + d) * v'))) x :=
        hfx.add ((hasDerivAt_id' x).mul hu)
      have ho : x * (1 + x) * v' +
          ((Q + 1) * (1 + x) + 2 * d * x) * v x +
          d * (Q + d) * f x = 0 :=
        series_ode d Q hQ x hs₀ hs₁ hs₂
      have hxp : 1 + x ≠ 0 := hx'.ne'
      have he : v x + (1 * u x + x * (2 / (Q + d) * v')) =
          (d - Q) / 2 * u x - 2 * d / (1 + x) * w x := by
        calc
          _ = (d - Q) / 2 * u x - 2 * d / (1 + x) * w x +
              2 / (Q + d) / (1 + x) *
                (x * (1 + x) * v' +
                  ((Q + 1) * (1 + x) + 2 * d * x) * v x +
                  d * (Q + d) * f x) := by
                    dsimp only [w, u]
                    field_simp
                    <;> ring
          _ = _ := by rw [ho]; ring
      rw [← he]
      exact hw

private def px (V : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ V z (1, 0)

private def py (V : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ V z (0, 1)

private lemma hasDeriv_px {V : ℝ × ℝ → ℝ} {a b : ℝ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V (a, b)) :
    HasDerivAt (fun x => V (x, b)) (px V (a, b)) a := by
  have h₁ : HasDerivAt (fun x : ℝ => (x, b)) (1, 0) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a h₁

private lemma hasDeriv_py {V : ℝ × ℝ → ℝ} {a b : ℝ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V (a, b)) :
    HasDerivAt (fun y => V (a, y)) (py V (a, b)) b := by
  have h₁ : HasDerivAt (fun y : ℝ => (a, y)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b h₁

private lemma smooth_px {V : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (px V) z := by
  unfold px
  exact (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

private lemma smooth_py {V : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (py V) z := by
  unfold py
  exact (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

private structure EntropyFactors (P : FluidPar) (q : ℕ)
    (F G : ℝ × ℝ → ℝ) : Prop where
  f_zero : F 0 = 1
  g_zero : G 0 = Real.sqrt P.γ
  jet : q = 2 → px G 0 - Real.sqrt P.γ * px F 0 = (P.γ + 1) / 6
  local_eq : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
    ContDiffAt ℝ (⊤ : ℕ∞) F z ∧
    ContDiffAt ℝ (⊤ : ℕ∞) G z ∧
    (q : ℝ) * G z + z.1 * px G z =
      P.chat (z.1 - z.2) * ((q : ℝ) * F z + z.1 * px F z) ∧
    py G z = -(P.chat (z.1 - z.2) * py F z)

private def coord (k : ℝ) (z : ℝ × ℝ) : ℝ :=
  k * z.1 / (1 - k * z.2)

private def factorF (k d : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - k * z.2) ^ (-d) * f (coord k z)

private def factorG (k d c : ℝ) (w : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  c * (1 + k * (z.1 - z.2)) ^ (2 * d) *
    ((1 - k * z.2) ^ (-d) * w (coord k z))

private lemma coord_zero (k : ℝ) : coord k 0 = 0 := by
  simp [coord]

private lemma factorF_zero (k d : ℝ) (f : ℝ → ℝ) (hf : f 0 = 1) :
    factorF k d f 0 = 1 := by
  simp [factorF, coord_zero, hf]

private lemma factorG_zero (k d c : ℝ) (w : ℝ → ℝ) (hw : w 0 = 1) :
    factorG k d c w 0 = c := by
  simp [factorG, coord_zero, hw]

private lemma profile_algebra (Q d k a y t x m c f w u : ℝ)
    (hy : y ≠ 0) (ht : t ≠ 0) (hx : 1 + x ≠ 0)
    (he : t = y * (1 + x)) (ha : k * a = x * y)
    (hw : w = f + x * u) :
    let fp := (Q + d) / 2 * u
    let wp := (d - Q) / 2 * u - 2 * d / (1 + x) * w
    Q * (c * (m * w)) +
        a * (c * (2 * d) * k / t * (m * w) + c * (m * (wp * (k / y)))) =
      c * (Q * (m * f) + a * (m * (fp * (k / y)))) ∧
    c * (2 * d) * (-k) / t * (m * w) +
        c * (m * d * k / y * w + m * (wp * (k * x / y))) =
      -(c * (m * d * k / y * f + m * (fp * (k * x / y)))) := by
  dsimp only
  subst t
  subst w
  constructor
  · field_simp
    <;> linear_combination (norm := ring) 2 * c * m * Q * u * (1 + x) * (-ha)
  · field_simp
    <;> ring

private lemma deriv_rpow_pos {f : ℝ → ℝ} {x v : ℝ}
    (hf : HasDerivAt f v x) (hp : 0 < f x) (p : ℝ) :
    HasDerivAt (fun s => f s ^ p) (f x ^ p * p * v / f x) x := by
  convert hf.rpow_const (p := p) (Or.inl hp.ne') using 1
  rw [Real.rpow_sub hp, Real.rpow_one]
  ring

private lemma factor_derivatives (k d c Q : ℝ) (f w u : ℝ → ℝ)
    (a b : ℝ) (hy : 0 < 1 - k * b) (ht : 0 < 1 + k * (a - b))
    (hf : HasDerivAt f ((Q + d) / 2 * u (coord k (a, b))) (coord k (a, b)))
    (hw : HasDerivAt w
      ((d - Q) / 2 * u (coord k (a, b)) -
        2 * d / (1 + coord k (a, b)) * w (coord k (a, b))) (coord k (a, b))) :
    let y := 1 - k * b
    let t := 1 + k * (a - b)
    let x := coord k (a, b)
    let m := y ^ (-d)
    let C := c * t ^ (2 * d)
    let fp := (Q + d) / 2 * u x
    let wp := (d - Q) / 2 * u x - 2 * d / (1 + x) * w x
    HasDerivAt (fun s => factorF k d f (s, b))
      (m * (fp * (k / y))) a ∧
    HasDerivAt (fun s => factorF k d f (a, s))
      (m * d * k / y * f x + m * (fp * (k * x / y))) b ∧
    HasDerivAt (fun s => factorG k d c w (s, b))
      (C * (2 * d) * k / t * (m * w x) + C * (m * (wp * (k / y)))) a ∧
    HasDerivAt (fun s => factorG k d c w (a, s))
      (C * (2 * d) * (-k) / t * (m * w x) +
        C * (m * d * k / y * w x + m * (wp * (k * x / y)))) b := by
  have hY : HasDerivAt (fun s : ℝ => 1 - k * s) (-k) b := by
    have hd : HasDerivAt (fun s : ℝ => 1 - k * s) (0 - k * 1) b :=
      (hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id' b).const_mul k)
    simpa only [mul_one, zero_sub] using hd
  have hXa : HasDerivAt (fun s => coord k (s, b)) (k / (1 - k * b)) a := by
    simpa only [coord, mul_one] using
      ((hasDerivAt_id' a).const_mul k).div_const (1 - k * b)
  have hXb : HasDerivAt (fun s => coord k (a, s))
      (k * coord k (a, b) / (1 - k * b)) b := by
    change HasDerivAt (fun s : ℝ => k * a / (1 - k * s))
      (k * (k * a / (1 - k * b)) / (1 - k * b)) b
    convert (hasDerivAt_const b (k * a)).div hY hy.ne' using 1
    field_simp
    <;> ring
  have hM : HasDerivAt (fun s : ℝ => (1 - k * s) ^ (-d))
      ((1 - k * b) ^ (-d) * d * k / (1 - k * b)) b := by
    convert deriv_rpow_pos hY hy (-d) using 1
    ring
  have hTa : HasDerivAt (fun s : ℝ => 1 + k * (s - b)) k a := by
    have hd : HasDerivAt (fun s : ℝ => 1 + k * (s - b))
        (0 + k * (1 - 0)) a :=
      (hasDerivAt_const a (1 : ℝ)).add
        (((hasDerivAt_id' a).sub (hasDerivAt_const a b)).const_mul k)
    simpa only [sub_zero, mul_one, zero_add] using hd
  have hTb : HasDerivAt (fun s : ℝ => 1 + k * (a - s)) (-k) b := by
    have hd : HasDerivAt (fun s : ℝ => 1 + k * (a - s))
        (0 + k * (0 - 1)) b :=
      (hasDerivAt_const b (1 : ℝ)).add
        (((hasDerivAt_const b a).sub (hasDerivAt_id' b)).const_mul k)
    simpa only [zero_sub, mul_neg, mul_one, zero_add] using hd
  have hCa : HasDerivAt (fun s : ℝ => c * (1 + k * (s - b)) ^ (2 * d))
      (c * (1 + k * (a - b)) ^ (2 * d) * (2 * d) * k /
        (1 + k * (a - b))) a := by
    convert (deriv_rpow_pos hTa ht (2 * d)).const_mul c using 1
    ring
  have hCb : HasDerivAt (fun s : ℝ => c * (1 + k * (a - s)) ^ (2 * d))
      (c * (1 + k * (a - b)) ^ (2 * d) * (2 * d) * (-k) /
        (1 + k * (a - b))) b := by
    convert (deriv_rpow_pos hTb ht (2 * d)).const_mul c using 1
    ring
  exact ⟨(hf.comp a hXa).const_mul ((1 - k * b) ^ (-d)),
    hM.mul (hf.comp b hXb),
    hCa.mul ((hw.comp a hXa).const_mul ((1 - k * b) ^ (-d))),
    hCb.mul (hM.mul (hw.comp b hXb))⟩

private lemma factors_smooth (k d c : ℝ) (f w : ℝ → ℝ) (z : ℝ × ℝ)
    (hy : 0 < 1 - k * z.2) (ht : 0 < 1 + k * (z.1 - z.2))
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (coord k z))
    (hw : ContDiffAt ℝ (⊤ : ℕ∞) w (coord k z)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (factorF k d f) z ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (factorG k d c w) z := by
  have hY : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - k * p.2) z :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_snd)
  have hT : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 + k * (p.1 - p.2)) z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_snd))
  have hX : ContDiffAt ℝ (⊤ : ℕ∞) (coord k) z :=
    (contDiffAt_const.mul contDiffAt_fst).div hY hy.ne'
  have hM : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (1 - k * p.2) ^ (-d)) z :=
    hY.rpow contDiffAt_const hy.ne'
  have hC : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => c * (1 + k * (p.1 - p.2)) ^ (2 * d)) z :=
    contDiffAt_const.mul (hT.rpow contDiffAt_const ht.ne')
  exact ⟨hM.mul (hf.comp z hX), hC.mul (hM.mul (hw.comp z hX))⟩

private lemma factors_local (k d c Q : ℝ) (f w u : ℝ → ℝ)
    (h : Profile d Q f w u) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) (factorF k d f) z ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (factorG k d c w) z ∧
      Q * factorG k d c w z + z.1 * px (factorG k d c w) z =
        c * (1 + k * (z.1 - z.2)) ^ (2 * d) *
          (Q * factorF k d f z + z.1 * px (factorF k d f) z) ∧
      py (factorG k d c w) z =
        -(c * (1 + k * (z.1 - z.2)) ^ (2 * d) * py (factorF k d f) z) := by
  have hY : ContinuousAt (fun z : ℝ × ℝ => 1 - k * z.2) 0 := by fun_prop
  have hT : ContinuousAt (fun z : ℝ × ℝ => 1 + k * (z.1 - z.2)) 0 := by fun_prop
  have hX : ContinuousAt (coord k) (0 : ℝ × ℝ) := by
    unfold coord
    exact (continuousAt_const.mul continuousAt_fst).div hY (by simp)
  have hXt : Tendsto (coord k) (𝓝 (0 : ℝ × ℝ)) (𝓝 0) := by
    simpa only [coord_zero] using hX.tendsto
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 < 1 - k * z.2 :=
    hY.eventually (lt_mem_nhds (by simp))
  have h₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 < 1 + k * (z.1 - z.2) :=
    hT.eventually (lt_mem_nhds (by simp))
  filter_upwards [h₁, h₂, hXt.eventually h.regular] with z hy ht hr
  obtain ⟨a, b⟩ := z
  obtain ⟨hfc, hwc, hw, hfd, hwd⟩ := hr
  obtain ⟨hF, hG⟩ := factors_smooth k d c f w (a, b) hy ht hfc hwc
  refine ⟨hF, hG, ?_⟩
  obtain ⟨hFp, hFm, hGp, hGm⟩ :=
    factor_derivatives k d c Q f w u a b hy ht hfd hwd
  have ep := (hasDeriv_px hF).unique hFp
  have em := (hasDeriv_py hF).unique hFm
  have gp := (hasDeriv_px hG).unique hGp
  have gm := (hasDeriv_py hG).unique hGm
  have ha : k * a = coord k (a, b) * (1 - k * b) := by
    change k * a = k * a / (1 - k * b) * (1 - k * b)
    exact (div_mul_cancel₀ _ hy.ne').symm
  have he : 1 + k * (a - b) = (1 - k * b) * (1 + coord k (a, b)) := by
    linear_combination ha
  have hx : 1 + coord k (a, b) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at he
    exact ht.ne' he
  rw [ep, em, gp, gm]
  exact profile_algebra Q d k a (1 - k * b) (1 + k * (a - b))
    (coord k (a, b)) ((1 - k * b) ^ (-d)) (c * (1 + k * (a - b)) ^ (2 * d))
    (f (coord k (a, b))) (w (coord k (a, b))) (u (coord k (a, b)))
    hy.ne' ht.ne' hx he ha hw

private lemma factors_jet (k d c Q : ℝ) (f w u : ℝ → ℝ)
    (h : Profile d Q f w u) (hQ : 0 < Q) :
    px (factorG k d c w) 0 - c * px (factorF k d f) 0 =
      c * k * (2 * d * Q / (Q + 1)) := by
  obtain ⟨hfc, hwc, _, hfd, hwd⟩ := h.regular.self_of_nhds
  have hx : coord k (0, 0) = 0 := by simp [coord]
  have hy : 0 < 1 - k * (0 : ℝ) := by simp
  have ht : 0 < 1 + k * ((0 : ℝ) - 0) := by simp
  have hfc' : ContDiffAt ℝ (⊤ : ℕ∞) f (coord k (0, 0)) := hx.symm ▸ hfc
  have hwc' : ContDiffAt ℝ (⊤ : ℕ∞) w (coord k (0, 0)) := hx.symm ▸ hwc
  obtain ⟨hF, hG⟩ := factors_smooth k d c f w (0, 0) hy ht hfc' hwc'
  obtain ⟨hFp, _, hGp, _⟩ :=
    factor_derivatives k d c Q f w u 0 0 hy ht
      (by rw [hx]; exact hfd) (by rw [hx]; exact hwd)
  change px (factorG k d c w) (0, 0) - c * px (factorF k d f) (0, 0) = _
  rw [(hasDeriv_px hG).unique hGp, (hasDeriv_px hF).unique hFp]
  simp only [hx, h.u_zero, h.w_zero, mul_zero, sub_zero, add_zero, Real.one_rpow,
    mul_one, one_mul, div_one]
  have hn : Q + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

private lemma factors_exists (P : FluidPar) {q : ℕ} (hq : 2 ≤ q) :
    ∃ F G : ℝ × ℝ → ℝ, EntropyFactors P q F G := by
  let c := Real.sqrt P.γ
  let k := (P.γ - 1) / (4 * c)
  let d := (P.γ + 1) / (2 * (P.γ - 1))
  have hg := P.one_lt_γ
  have hγ : 0 < P.γ := by linarith
  have hc : 0 < c := Real.sqrt_pos.2 hγ
  have hm : 0 < P.γ - 1 := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hQ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he : (P.γ + 1) / (P.γ - 1) = 2 * d := by
    unfold d
    field_simp
    <;> ring
  obtain ⟨f, w, u, h⟩ := profile_exists d (q : ℝ) hd hQ
  refine ⟨factorF k d f, factorG k d c w, factorF_zero k d f h.f_zero,
    factorG_zero k d c w h.w_zero, ?_, ?_⟩
  · intro hq₂
    change px (factorG k d c w) 0 - c * px (factorF k d f) 0 = _
    rw [factors_jet k d c (q : ℝ) f w u h hQ, hq₂]
    norm_num
    unfold k d
    field_simp
    <;> ring
  · have hl := factors_local k d c (q : ℝ) f w u h
    filter_upwards [hl] with z hz
    have heq : P.chat (z.1 - z.2) = c * (1 + k * (z.1 - z.2)) ^ (2 * d) := by
      unfold FluidPar.chat
      rw [he]
    rw [heq]
    exact hz

private def radius (z : ℝ × ℝ) : ℝ := |z.1| + |z.2|

private lemma radius_nonneg (z : ℝ × ℝ) : 0 ≤ radius z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma radius_fst (z : ℝ × ℝ) : |z.1| ≤ radius z :=
  le_add_of_nonneg_right (abs_nonneg _)

private def square (ρ : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ

private lemma square_eventually {p : ℝ × ℝ → Prop}
    (hp : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), p z) :
    ∃ ρ > (0 : ℝ), ∀ z ∈ square ρ, p z := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨ρ, hρ, fun z hz => hsub ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, max_lt_iff]
  exact ⟨abs_lt.mpr hz.1, abs_lt.mpr hz.2⟩

private lemma square_segment {ρ : ℝ} (hρ : 0 < ρ) {z : ℝ × ℝ}
    (hz : z ∈ square ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t * z.1, t * z.2) ∈ square ρ := by
  have h₁ : |t * z.1| ≤ |z.1| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have h₂ : |t * z.2| ≤ |z.2| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  exact ⟨abs_lt.mp (h₁.trans_lt (abs_lt.mpr hz.1)),
    abs_lt.mp (h₂.trans_lt (abs_lt.mpr hz.2))⟩

private lemma radius_segment (z : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radius (t * z.1, t * z.2) ≤ radius z := by
  simp only [radius, abs_mul, abs_of_nonneg ht.1]
  rw [← mul_add]
  exact mul_le_of_le_one_left (by positivity) ht.2

private structure BasicBounds (V : ℝ × ℝ → ℝ) (K : ℝ) (z : ℝ × ℝ) : Prop where
  smooth : ContDiffAt ℝ (⊤ : ℕ∞) V z
  val : |V z| ≤ K
  dx : |px V z| ≤ K
  dy : |py V z| ≤ K
  dxx : |px (px V) z| ≤ K
  dxy : |px (py V) z| ≤ K
  dyx : |py (px V) z| ≤ K
  dyy : |py (py V) z| ≤ K

private lemma BasicBounds.mono {V : ℝ × ℝ → ℝ} {K L : ℝ} {z : ℝ × ℝ}
    (h : BasicBounds V K z) (hKL : K ≤ L) : BasicBounds V L z :=
  ⟨h.smooth, h.val.trans hKL, h.dx.trans hKL, h.dy.trans hKL,
    h.dxx.trans hKL, h.dxy.trans hKL, h.dyx.trans hKL, h.dyy.trans hKL⟩

private lemma local_basic (V : ℝ × ℝ → ℝ)
    (h : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ (⊤ : ℕ∞) V z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), BasicBounds V K z := by
  let S := fun z =>
    |V z| + |px V z| + |py V z| + |px (px V) z| +
      |px (py V) z| + |py (px V) z| + |py (py V) z|
  have hv := h.self_of_nhds
  have hpx := smooth_px hv
  have hpy := smooth_py hv
  have hs : ContinuousAt S 0 := by
    unfold S
    exact ((((((hv.continuousAt.abs.add hpx.continuousAt.abs).add
      hpy.continuousAt.abs).add (smooth_px hpx).continuousAt.abs).add
      (smooth_px hpy).continuousAt.abs).add (smooth_py hpx).continuousAt.abs).add
      (smooth_py hpy).continuousAt.abs)
  have hs₀ : 0 ≤ S 0 := by unfold S; positivity
  refine ⟨S 0 + 1, by positivity, ?_⟩
  have he : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), S z < S 0 + 1 :=
    hs.eventually (gt_mem_nhds (by linarith : S 0 < S 0 + 1))
  filter_upwards [h, he] with z hz hsz
  have h₀ := abs_nonneg (V z)
  have h₁ := abs_nonneg (px V z)
  have h₂ := abs_nonneg (py V z)
  have h₃ := abs_nonneg (px (px V) z)
  have h₄ := abs_nonneg (px (py V) z)
  have h₅ := abs_nonneg (py (px V) z)
  have h₆ := abs_nonneg (py (py V) z)
  change |V z| + |px V z| + |py V z| + |px (px V) z| +
    |px (py V) z| + |py (px V) z| + |py (py V) z| < S 0 + 1 at hsz
  exact ⟨hz, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private lemma segment_derivative (V : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ)
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V (t * z.1, t * z.2)) :
    HasDerivAt (fun s : ℝ => V (s * z.1, s * z.2))
      (px V (t * z.1, t * z.2) * z.1 + py V (t * z.1, t * z.2) * z.2) t := by
  have hh : HasDerivAt (fun s : ℝ => (s * z.1, s * z.2)) (z.1, z.2) t := by
    simpa only [one_mul] using
      ((hasDerivAt_id' t).mul_const z.1).prodMk ((hasDerivAt_id' t).mul_const z.2)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hh
  have he : (z.1, z.2) = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have he' : fderiv ℝ V (t * z.1, t * z.2) (z.1, z.2) =
      px V (t * z.1, t * z.2) * z.1 + py V (t * z.1, t * z.2) * z.2 := by
    rw [he, map_add, map_smul, map_smul]
    simp only [px, py, smul_eq_mul]
    ring
  rw [← he']
  exact hd

private lemma segment_mvt (V : ℝ × ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ p ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) V p)
    (z : ℝ × ℝ) (hz : z ∈ square ρ) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      V z - V 0 =
        px V (t * z.1, t * z.2) * z.1 + py V (t * z.1, t * z.2) * z.2 := by
  let g := fun t : ℝ => V (t * z.1, t * z.2)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g
        (px V (t * z.1, t * z.2) * z.1 + py V (t * z.1, t * z.2) * z.2) t :=
    fun t ht => segment_derivative V z t (h _ (square_segment hρ hz ht))
  have hc : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hg : DifferentiableOn ℝ g (Ioo (0 : ℝ) 1) :=
    fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 1) hc hg
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨t, ht', ?_⟩
  rw [(hd t ht').deriv] at he
  change V z - V (0, 0) = _
  simpa [slope_def_field, g] using he.symm

private lemma variation_bound (V : ℝ × ℝ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ)
    (h : ∀ p ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) V p ∧
      |px V p| ≤ K ∧ |py V p| ≤ K)
    (z : ℝ × ℝ) (hz : z ∈ square ρ) :
    |V z - V 0| ≤ K * radius z := by
  obtain ⟨t, ht, he⟩ := segment_mvt V hρ (fun p hp => (h p hp).1) z hz
  obtain ⟨_, hx, hy⟩ := h _ (square_segment hρ hz ht)
  rw [he, radius, mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

private lemma factor_variation (V : ℝ × ℝ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ)
    (h : ∀ p ∈ square ρ, BasicBounds V K p)
    (z : ℝ × ℝ) (hz : z ∈ square ρ) :
    |V z - V 0| ≤ K * radius z :=
  variation_bound V hρ
    (fun p hp => ⟨(h p hp).smooth, (h p hp).dx, (h p hp).dy⟩) z hz

private lemma factor_taylor (V : ℝ × ℝ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (h : ∀ p ∈ square ρ, BasicBounds V K p)
    (z : ℝ × ℝ) (hz : z ∈ square ρ) :
    |V z - V 0 - px V 0 * z.1| ≤ K * (|z.2| + radius z ^ 2) := by
  obtain ⟨t, ht, he⟩ :=
    segment_mvt V hρ (fun p hp => (h p hp).smooth) z hz
  let p : ℝ × ℝ := (t * z.1, t * z.2)
  have hp : p ∈ square ρ := square_segment hρ hz ht
  have hx : |px V p - px V 0| ≤ K * radius p :=
    variation_bound (px V) hρ
      (fun x hx => ⟨smooth_px (h x hx).smooth, (h x hx).dxx, (h x hx).dyx⟩) p hp
  have hx' : |px V p - px V 0| ≤ K * radius z :=
    hx.trans (mul_le_mul_of_nonneg_left (radius_segment z ht) hK)
  have hy := (h p hp).dy
  have he' : V z - V 0 - px V 0 * z.1 =
      (px V p - px V 0) * z.1 + py V p * z.2 := by
    rw [he]
    dsimp only [p]
    ring
  rw [he']
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ K * radius z * radius z + K * |z.2| :=
      add_le_add (mul_le_mul hx' (radius_fst z) (abs_nonneg _)
        (mul_nonneg hK (radius_nonneg z)))
        (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ = _ := by ring

private def weighted (q : ℕ) (V : ℝ × ℝ → ℝ) (a b : ℝ) : ℝ :=
  a ^ q * V (a, b)

private lemma weighted_smooth (q : ℕ) (V : ℝ × ℝ → ℝ) {ρ : ℝ}
    (h : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) V z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (weighted q V)) (square ρ) := by
  intro z hz
  change ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ q * V p) (square ρ) z
  exact ((contDiffAt_fst.pow q).mul (h z hz)).contDiffWithinAt

private lemma weighted_px (q : ℕ) (V : ℝ × ℝ → ℝ) (a b : ℝ)
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V (a, b)) :
    deriv (fun x => weighted q V x b) a =
      (q : ℝ) * a ^ (q - 1) * V (a, b) + a ^ q * px V (a, b) := by
  exact ((hasDerivAt_pow q a).mul (hasDeriv_px h)).deriv

private lemma weighted_py (q : ℕ) (V : ℝ × ℝ → ℝ) (a b : ℝ)
    (h : ContDiffAt ℝ (⊤ : ℕ∞) V (a, b)) :
    deriv (weighted q V a) b = a ^ q * py V (a, b) := by
  exact ((hasDeriv_py h).const_mul (a ^ q)).deriv

private lemma weighted_pxx (q : ℕ) (hq : 2 ≤ q) (V : ℝ × ℝ → ℝ)
    {ρ : ℝ} (h : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) V z)
    (a b : ℝ) (ha : a ∈ Ioo (-ρ) ρ) (hb : b ∈ Ioo (-ρ) ρ) :
    deriv (fun x => deriv (fun x' => weighted q V x' b) x) a =
      ((q : ℝ) * (q - 1) * a ^ (q - 2) * V (a, b) +
        (q : ℝ) * a ^ (q - 1) * px V (a, b)) +
      ((q : ℝ) * a ^ (q - 1) * px V (a, b) + a ^ q * px (px V) (a, b)) := by
  have hv := h (a, b) ⟨ha, hb⟩
  have h₁ := ((hasDerivAt_pow (q - 1) a).const_mul (q : ℝ)).mul (hasDeriv_px hv)
  have h₂ := (hasDerivAt_pow q a).mul (hasDeriv_px (smooth_px hv))
  have hh := h₁.add h₂
  have he : (fun x => deriv (fun x' => weighted q V x' b) x) =ᶠ[𝓝 a]
      (fun x => (q : ℝ) * x ^ (q - 1) * V (x, b) + x ^ q * px V (x, b)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact weighted_px q V x b (h (x, b) ⟨hx, hb⟩)
  rw [he.deriv_eq]
  have hc : (↑(q - 1) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hn : q - 1 - 1 = q - 2 := by omega
  convert hh.deriv using 1
  rw [hc, hn]
  ring

private lemma weighted_pxy (q : ℕ) (V : ℝ × ℝ → ℝ)
    {ρ : ℝ} (h : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) V z)
    (a b : ℝ) (ha : a ∈ Ioo (-ρ) ρ) (hb : b ∈ Ioo (-ρ) ρ) :
    deriv (fun x => deriv (weighted q V x) b) a =
      (q : ℝ) * a ^ (q - 1) * py V (a, b) + a ^ q * px (py V) (a, b) := by
  have he : (fun x => deriv (weighted q V x) b) =ᶠ[𝓝 a]
      (fun x => x ^ q * py V (x, b)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact weighted_py q V x b (h (x, b) ⟨hx, hb⟩)
  rw [he.deriv_eq]
  exact ((hasDerivAt_pow q a).mul
    (hasDeriv_px (smooth_py (h (a, b) ⟨ha, hb⟩)))).deriv

private lemma weighted_pyy (q : ℕ) (V : ℝ × ℝ → ℝ)
    {ρ : ℝ} (h : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) V z)
    (a b : ℝ) (ha : a ∈ Ioo (-ρ) ρ) (hb : b ∈ Ioo (-ρ) ρ) :
    deriv (deriv (weighted q V a)) b = a ^ q * py (py V) (a, b) := by
  have he : deriv (weighted q V a) =ᶠ[𝓝 b]
      (fun y => a ^ q * py V (a, y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy
    exact weighted_py q V a y (h (a, y) ⟨ha, hy⟩)
  rw [he.deriv_eq]
  exact ((hasDeriv_py (smooth_py (h (a, b) ⟨ha, hb⟩))).const_mul (a ^ q)).deriv

private lemma weighted_flux (P : FluidPar) (q : ℕ) (hq : 2 ≤ q)
    (F G : ℝ × ℝ → ℝ) (a b : ℝ)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (a, b))
    (hG : ContDiffAt ℝ (⊤ : ℕ∞) G (a, b))
    (hp : (q : ℝ) * G (a, b) + a * px G (a, b) =
      P.chat (a - b) * ((q : ℝ) * F (a, b) + a * px F (a, b)))
    (hm : py G (a, b) = -(P.chat (a - b) * py F (a, b))) :
    deriv (fun x => weighted q G x b) a =
      P.chat (a - b) * deriv (fun x => weighted q F x b) a ∧
    deriv (weighted q G a) b = -(P.chat (a - b) * deriv (weighted q F a) b) := by
  constructor
  · rw [weighted_px q G a b hG, weighted_px q F a b hF]
    have he : a ^ q = a ^ (q - 1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [he]
    linear_combination (a ^ (q - 1)) * hp
  · rw [weighted_py q G a b hG, weighted_py q F a b hF, hm]
    ring

private lemma power_bound {a r v K : ℝ} (n : ℕ)
    (ha : |a| ≤ r) (hv : |v| ≤ K) :
    |a ^ n * v| ≤ K * r ^ n := by
  rw [abs_mul, abs_pow, mul_comm K]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha n) hv
    (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans ha) _)

private lemma power_bound_lower {a r v K : ℝ} {n m : ℕ}
    (hn : m ≤ n) (ha : |a| ≤ r) (hr : r ≤ 1) (hv : |v| ≤ K) :
    |a ^ n * v| ≤ K * r ^ m := by
  have hK := (abs_nonneg _).trans hv
  exact (power_bound n ha hv).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ((abs_nonneg _).trans ha) hr hn) hK)

private lemma power_linear_bound {a r v K : ℝ} (n : ℕ)
    (ha : |a| ≤ r) (hv : |v| ≤ K * r) :
    |a ^ n * v| ≤ K * r ^ (n + 1) := by
  calc
    _ ≤ K * r * r ^ n := power_bound n ha hv
    _ = _ := by rw [pow_succ]; ring

private lemma scalar_power_bound {a r v K A : ℝ} (n : ℕ)
    (hA : 0 ≤ A) (ha : |a| ≤ r) (hv : |v| ≤ K) :
    |A * a ^ n * v| ≤ A * K * r ^ n := by
  rw [mul_assoc, abs_mul, abs_of_nonneg hA, mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_bound n ha hv) hA

private lemma scalar_power_linear_bound {a r v K A : ℝ} (n : ℕ)
    (hA : 0 ≤ A) (ha : |a| ≤ r) (hv : |v| ≤ K * r) :
    |A * a ^ n * v| ≤ A * K * r ^ (n + 1) := by
  rw [mul_assoc, abs_mul, abs_of_nonneg hA, mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_linear_bound n ha hv) hA

private lemma weighted_main_bound (q : ℕ) (V : ℝ × ℝ → ℝ)
    {ρ K : ℝ} (hρ : 0 < ρ) (h : ∀ z ∈ square ρ, BasicBounds V K z)
    (a b : ℝ) (hz : (a, b) ∈ square ρ) :
    |weighted q V a b - V 0 * a ^ q| ≤ K * radius (a, b) ^ (q + 1) := by
  have hv := factor_variation V hρ h (a, b) hz
  have he : weighted q V a b - V 0 * a ^ q = a ^ q * (V (a, b) - V 0) := by
    unfold weighted
    ring
  rw [he]
  exact power_linear_bound q (radius_fst (a, b)) hv

private lemma weighted_first_bound (q : ℕ) (hq : 2 ≤ q) (F : ℝ × ℝ → ℝ)
    {ρ K : ℝ} (hρ : 0 < ρ) (h : ∀ z ∈ square ρ, BasicBounds F K z)
    (hf : F 0 = 1) (a b : ℝ) (hz : (a, b) ∈ square ρ) :
    |deriv (fun x => weighted q F x b) a - q * a ^ (q - 1)| ≤
        ((q : ℝ) * K + K) * radius (a, b) ^ q ∧
    |deriv (weighted q F a) b| ≤ K * radius (a, b) ^ q := by
  have hv := factor_variation F hρ h (a, b) hz
  rw [hf] at hv
  have hb := h (a, b) hz
  have ha := radius_fst (a, b)
  rw [weighted_px q F a b hb.smooth, weighted_py q F a b hb.smooth]
  constructor
  · have he : (q : ℝ) * a ^ (q - 1) * F (a, b) + a ^ q * px F (a, b) -
        q * a ^ (q - 1) =
        q * a ^ (q - 1) * (F (a, b) - 1) + a ^ q * px F (a, b) := by ring
    rw [he, add_mul]
    apply (abs_add_le _ _).trans
    have h₁ := scalar_power_linear_bound (q - 1)
      (show 0 ≤ (q : ℝ) by positivity) ha hv
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h₁
    exact add_le_add h₁ (power_bound q ha hb.dx)
  · exact power_bound q ha hb.dy

private def secondConstant (q : ℕ) (K : ℝ) : ℝ :=
  ((q : ℝ) * (q - 1) * K + (q : ℝ) * K) + ((q : ℝ) * K + K)

private lemma weighted_second_bound (q : ℕ) (hq : 2 ≤ q) (F : ℝ × ℝ → ℝ)
    {ρ K : ℝ} (hρ : 0 < ρ) (h : ∀ z ∈ square ρ, BasicBounds F K z)
    (hf : F 0 = 1) (a b : ℝ) (hz : (a, b) ∈ square ρ)
    (hr : radius (a, b) ≤ 1) :
    |deriv (fun x => deriv (fun x' => weighted q F x' b) x) a -
        q * (q - 1) * a ^ (q - 2)| ≤ secondConstant q K * radius (a, b) ^ (q - 1) ∧
    |deriv (fun x => deriv (weighted q F x) b) a| ≤
        ((q : ℝ) * K + K) * radius (a, b) ^ (q - 1) ∧
    |deriv (deriv (weighted q F a)) b| ≤ K * radius (a, b) ^ (q - 1) := by
  have hv := factor_variation F hρ h (a, b) hz
  rw [hf] at hv
  have hb := h (a, b) hz
  have ha := radius_fst (a, b)
  have hc : 0 ≤ (q : ℝ) := by positivity
  have hc₁ : 0 ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    linarith
  have hs : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) F z :=
    fun z hz => (h z hz).smooth
  rw [weighted_pxx q hq F hs a b hz.1 hz.2, weighted_pxy q F hs a b hz.1 hz.2,
    weighted_pyy q F hs a b hz.1 hz.2]
  have h₁ := scalar_power_linear_bound (q - 2) (mul_nonneg hc hc₁) ha hv
  rw [show q - 2 + 1 = q - 1 by omega] at h₁
  have h₂ := scalar_power_bound (q - 1) hc ha hb.dx
  have h₃ := power_bound_lower (n := q) (m := q - 1) (by omega) ha hr hb.dxx
  refine ⟨?_, ?_, ?_⟩
  · have he :
        ((q : ℝ) * (q - 1) * a ^ (q - 2) * F (a, b) +
          q * a ^ (q - 1) * px F (a, b)) +
        (q * a ^ (q - 1) * px F (a, b) + a ^ q * px (px F) (a, b)) -
          q * (q - 1) * a ^ (q - 2) =
        (q * (q - 1) * a ^ (q - 2) * (F (a, b) - 1) +
          q * a ^ (q - 1) * px F (a, b)) +
        (q * a ^ (q - 1) * px F (a, b) + a ^ q * px (px F) (a, b)) := by ring
    rw [he, secondConstant, add_mul, add_mul, add_mul]
    apply (abs_add_le _ _).trans
    exact add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      ((abs_add_le _ _).trans (add_le_add h₂ h₃))
  · rw [add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (scalar_power_bound (q - 1) hc ha hb.dy)
        (power_bound_lower (n := q) (m := q - 1) (by omega) ha hr hb.dxy))
  · exact power_bound_lower (n := q) (m := q - 1) (by omega) ha hr hb.dyy

private structure EntropySquare (P : FluidPar) (q : ℕ) (ρ K : ℝ)
    (F G : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < ρ
  bound_pos : 0 < K
  factors : EntropyFactors P q F G
  first : ∀ z ∈ square ρ, BasicBounds F K z
  second : ∀ z ∈ square ρ, BasicBounds G K z
  small : ∀ z ∈ square ρ, radius z ≤ 1
  plus : ∀ z ∈ square ρ, (q : ℝ) * G z + z.1 * px G z =
    P.chat (z.1 - z.2) * ((q : ℝ) * F z + z.1 * px F z)
  minus : ∀ z ∈ square ρ, py G z = -(P.chat (z.1 - z.2) * py F z)

private lemma entropy_square (P : FluidPar) {q : ℕ} (hq : 2 ≤ q) :
    ∃ ρ K : ℝ, ∃ F G : ℝ × ℝ → ℝ, EntropySquare P q ρ K F G := by
  obtain ⟨F, G, h⟩ := factors_exists P hq
  obtain ⟨A, hA, ha⟩ := local_basic F (h.local_eq.mono fun _ hz => hz.1)
  obtain ⟨B, hB, hb⟩ := local_basic G (h.local_eq.mono fun _ hz => hz.2.1)
  have hc : ContinuousAt radius (0 : ℝ × ℝ) :=
    continuousAt_fst.abs.add continuousAt_snd.abs
  have hr : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), radius z < 1 :=
    hc.eventually (gt_mem_nhds (by simp [radius]))
  obtain ⟨ρ, hρ, hs⟩ :=
    square_eventually (ha.and (hb.and (hr.and h.local_eq)))
  refine ⟨ρ, max A B, F, G, hρ, hA.trans_le (le_max_left _ _), h,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hs z hz).1.mono (le_max_left _ _)
  · intro z hz
    exact (hs z hz).2.1.mono (le_max_right _ _)
  · intro z hz
    exact (hs z hz).2.2.1.le
  · intro z hz
    exact (hs z hz).2.2.2.2.2.1
  · intro z hz
    exact (hs z hz).2.2.2.2.2.2

private def entropyConstant (P : FluidPar) (q : ℕ) (K : ℝ) : ℝ :=
  max K (max ((q : ℝ) * K + K)
    (max (secondConstant q K) ((1 + |Real.sqrt P.γ|) * K)))

private lemma entropyConstant_bounds (P : FluidPar) (q : ℕ) (K : ℝ) :
    K ≤ entropyConstant P q K ∧
    (q : ℝ) * K + K ≤ entropyConstant P q K ∧
    secondConstant q K ≤ entropyConstant P q K ∧
    (1 + |Real.sqrt P.γ|) * K ≤ entropyConstant P q K := by
  unfold entropyConstant
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

private lemma assemble_entropy (P : FluidPar) {q : ℕ} (hq : 2 ≤ q)
    {ρ K : ℝ} {F G : ℝ × ℝ → ℝ} (h : EntropySquare P q ρ K F G) :
    IsPlusEntropy P q ρ (entropyConstant P q K) (weighted q F) (weighted q G) := by
  obtain ⟨h₀, h₁, h₂, _⟩ := entropyConstant_bounds P q K
  have hF : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) F z :=
    fun z hz => (h.first z hz).smooth
  have hG : ∀ z ∈ square ρ, ContDiffAt ℝ (⊤ : ℕ∞) G z :=
    fun z hz => (h.second z hz).smooth
  refine ⟨weighted_smooth q F hF, weighted_smooth q G hG, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    have hz : (a, b) ∈ square ρ := ⟨ha, hb⟩
    exact (weighted_flux P q hq F G a b (hF _ hz) (hG _ hz)
      (h.plus _ hz) (h.minus _ hz)).1
  · intro a ha b hb
    have hz : (a, b) ∈ square ρ := ⟨ha, hb⟩
    exact (weighted_flux P q hq F G a b (hF _ hz) (hG _ hz)
      (h.plus _ hz) (h.minus _ hz)).2
  · intro a ha b hb
    have hz : (a, b) ∈ square ρ := ⟨ha, hb⟩
    have hf := weighted_main_bound q F h.pos h.first a b hz
    have hg := weighted_main_bound q G h.pos h.second a b hz
    rw [h.factors.f_zero, one_mul] at hf
    rw [h.factors.g_zero] at hg
    have hu := mul_le_mul_of_nonneg_right h₀
      (pow_nonneg (radius_nonneg (a, b)) (q + 1))
    exact ⟨hf.trans hu, hg.trans hu⟩
  · intro a ha b hb
    have hz : (a, b) ∈ square ρ := ⟨ha, hb⟩
    have hf := weighted_first_bound q hq F h.pos h.first h.factors.f_zero a b hz
    exact hf.1.trans
      (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (radius_nonneg (a, b)) q))
  · intro a ha b hb
    have hz : (a, b) ∈ square ρ := ⟨ha, hb⟩
    have hf := weighted_first_bound q hq F h.pos h.first h.factors.f_zero a b hz
    exact hf.2.trans
      (mul_le_mul_of_nonneg_right h₀ (pow_nonneg (radius_nonneg (a, b)) q))
  · intro a ha b hb
    have hz : (a, b) ∈ square ρ := ⟨ha, hb⟩
    obtain ⟨ha₁, ha₂, ha₃⟩ :=
      weighted_second_bound q hq F h.pos h.first h.factors.f_zero a b hz (h.small _ hz)
    have hr := pow_nonneg (radius_nonneg (a, b)) (q - 1)
    exact ⟨ha₁.trans (mul_le_mul_of_nonneg_right h₂ hr),
      ha₂.trans (mul_le_mul_of_nonneg_right h₁ hr),
      ha₃.trans (mul_le_mul_of_nonneg_right h₀ hr)⟩

private lemma quadratic_value (V : ℝ × ℝ → ℝ) {ρ K C : ℝ}
    (hρ : 0 < ρ) (h : ∀ z ∈ square ρ, BasicBounds V K z)
    (hC : K ≤ C) (a b : ℝ) (hz : (a, b) ∈ square ρ) :
    |weighted 2 V a b - V 0 * a ^ 2| ≤ C * (|a| + |b|) * a ^ 2 := by
  have hv := factor_variation V hρ h (a, b) hz
  have he : weighted 2 V a b - V 0 * a ^ 2 = (V (a, b) - V 0) * a ^ 2 := by
    unfold weighted
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_right
    (hv.trans (mul_le_mul_of_nonneg_right hC (radius_nonneg (a, b)))) (sq_nonneg a)

private lemma quadratic_deriv_m (V : ℝ × ℝ → ℝ) {K C : ℝ}
    (hC : K ≤ C) (a b : ℝ) (h : BasicBounds V K (a, b)) :
    |deriv (weighted 2 V a) b| ≤ C * a ^ 2 := by
  rw [weighted_py 2 V a b h.smooth, abs_mul, abs_of_nonneg (sq_nonneg a), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.dy.trans hC) (sq_nonneg a)

private lemma quadratic_deriv_p (V : ℝ × ℝ → ℝ) {K C : ℝ}
    (hC : 2 * K + K ≤ C) (a b : ℝ) (h : BasicBounds V K (a, b))
    (ha : |a| ≤ 1) :
    |deriv (fun x => weighted 2 V x b) a| ≤ C * |a| := by
  rw [weighted_px 2 V a b h.smooth]
  have h₁ := scalar_power_bound 1 (show (0 : ℝ) ≤ 2 by norm_num) (le_refl |a|) h.val
  have h₂ := power_bound_lower (n := 2) (m := 1) (by omega) (le_refl |a|) ha h.dx
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h₁ h₂ ⊢
  apply (abs_add_le _ _).trans
  calc
    _ ≤ 2 * K * |a| + K * |a| := add_le_add h₁ h₂
    _ = (2 * K + K) * |a| := by ring
    _ ≤ C * |a| := mul_le_mul_of_nonneg_right hC (abs_nonneg _)

private lemma quadratic_cubic (P : FluidPar) {ρ K C : ℝ} {F G : ℝ × ℝ → ℝ}
    (h : EntropySquare P 2 ρ K F G)
    (hC : (1 + |Real.sqrt P.γ|) * K ≤ C)
    (a b : ℝ) (hz : (a, b) ∈ square ρ) :
    |weighted 2 G a b - Real.sqrt P.γ * weighted 2 F a b -
        (P.γ + 1) / 6 * a ^ 3| ≤ C * (a ^ 2 * |b| + a ^ 2 * (|a| + |b|) ^ 2) := by
  let c := Real.sqrt P.γ
  let R := |b| + radius (a, b) ^ 2
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (sq_nonneg _)
  have hf : |F (a, b) - F 0 - px F 0 * a| ≤ K * R :=
    factor_taylor F h.pos h.bound_pos.le h.first (a, b) hz
  have hg : |G (a, b) - G 0 - px G 0 * a| ≤ K * R :=
    factor_taylor G h.pos h.bound_pos.le h.second (a, b) hz
  have he :
      weighted 2 G a b - c * weighted 2 F a b - (P.γ + 1) / 6 * a ^ 3 =
        ((G (a, b) - G 0 - px G 0 * a) -
          c * (F (a, b) - F 0 - px F 0 * a)) * a ^ 2 := by
    have hj : px G 0 - c * px F 0 = (P.γ + 1) / 6 := h.factors.jet rfl
    have hg₀ : G 0 = c := h.factors.g_zero
    rw [← hj, h.factors.f_zero, hg₀]
    unfold weighted
    ring
  change |weighted 2 G a b - c * weighted 2 F a b - (P.γ + 1) / 6 * a ^ 3| ≤ _
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg a)]
  have hsub :
      |(G (a, b) - G 0 - px G 0 * a) - c * (F (a, b) - F 0 - px F 0 * a)| ≤
        C * R := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    calc
      _ ≤ K * R + |c| * (K * R) :=
        add_le_add hg (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
      _ = (1 + |c|) * K * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right hC hR
  apply (mul_le_mul_of_nonneg_right hsub (sq_nonneg a)).trans
  dsimp only [R, radius]
  exact le_of_eq (by ring)

end

/-- The solution of the Goursat problem exists for every even `q ≥ 2`. -/
theorem exists_plusEntropy (P : FluidPar) {q : ℕ} (hq : 2 ≤ q) (he : Even q) :
    ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∃ η ξ : ℝ → ℝ → ℝ, IsPlusEntropy P q ρ C η ξ := by
  obtain ⟨ρ, K, F, G, h⟩ := entropy_square P hq
  exact ⟨ρ, h.pos, entropyConstant P q K, weighted q F, weighted q G,
    assemble_entropy P hq h⟩

/-- For `q = 2` the solution and its flux are divisible by `r_+²`, and the cubic part of `B_+ - c_* b_+` is `(γ+1)/6 r_+³`. -/
theorem exists_quadraticEntropy (P : FluidPar) :
    ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∃ b B : ℝ → ℝ → ℝ, IsPlusEntropy P 2 ρ C b B ∧
      ∀ r ∈ Ioo (-ρ) ρ, ∀ s ∈ Ioo (-ρ) ρ, |b r s - r ^ 2| ≤ C * (|r| + |s|) * r ^ 2 ∧
        |B r s - Real.sqrt P.γ * r ^ 2| ≤ C * (|r| + |s|) * r ^ 2 ∧ |deriv (b r) s| ≤ C * r ^ 2 ∧
        |deriv (fun x => b x s) r| ≤ C * |r| ∧
        |B r s - Real.sqrt P.γ * b r s - (P.γ + 1) / 6 * r ^ 3| ≤ C * (r ^ 2 * |s| + r ^ 2 * (|r| + |s|) ^ 2) := by
  obtain ⟨ρ, K, F, G, h⟩ := entropy_square P (q := 2) (by omega)
  refine ⟨ρ, h.pos, entropyConstant P 2 K, weighted 2 F, weighted 2 G,
    assemble_entropy P (by omega) h, ?_⟩
  obtain ⟨h₀, h₁, _, h₃⟩ := entropyConstant_bounds P 2 K
  norm_num at h₁
  intro r hr s hs
  have hz : (r, s) ∈ square ρ := ⟨hr, hs⟩
  have hf := quadratic_value F h.pos h.first h₀ r s hz
  have hg := quadratic_value G h.pos h.second h₀ r s hz
  rw [h.factors.f_zero, one_mul] at hf
  rw [h.factors.g_zero] at hg
  have hsmall : |r| ≤ 1 := (radius_fst (r, s)).trans (h.small _ hz)
  exact ⟨hf, hg, quadratic_deriv_m F h₀ r s (h.first _ hz),
    quadratic_deriv_p F h₁ r s (h.first _ hz) hsmall,
    quadratic_cubic P h h₃ r s hz⟩

end DiffusionWaves
