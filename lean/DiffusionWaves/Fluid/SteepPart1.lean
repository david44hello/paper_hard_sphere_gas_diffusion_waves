-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Meetings

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.MeasureTheory.Integral.Prod

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.FieldSimp

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

noncomputable def steepGap (P : FluidPar) : ℝ :=
  (P.γ + 1) / 24

lemma steepGap_pos (P : FluidPar) : 0 < steepGap P := by
  unfold steepGap
  linarith [P.one_lt_γ]

noncomputable def steepJump (P : FluidPar) (p : ℝ) : ℝ :=
  2 * Real.sqrt P.γ / (P.γ - 1) *
    (p ^ ((P.γ - 1) / (2 * P.γ)) - 1)

noncomputable def steepZ (P : FluidPar) (p u S : ℝ) : ℝ :=
  u + Real.sqrt P.γ *
    (S / P.cp - (p ^ (-(1 / P.γ)) * Real.exp (S / P.cp) - 1))

noncomputable def steepA (P : FluidPar) (p S : ℝ) : ℝ :=
  p - 1 + P.γ * (p ^ (-(1 / P.γ)) * Real.exp (S / P.cp) - 1) -
    P.γ * (S / P.cp)

def SteepEntropyBounds (P : FluidPar) (ρ C : ℝ)
    (η ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioo (-ρ) ρ, ∀ s ∈ Ioo (-ρ) ρ,
    |η r s - r ^ 2| ≤ C * (|r| + |s|) * r ^ 2 ∧
    |ξ r s - Real.sqrt P.γ * r ^ 2| ≤ C * (|r| + |s|) * r ^ 2 ∧
    |deriv (η r) s| ≤ C * r ^ 2 ∧
    |deriv (fun x => η x s) r| ≤ C * |r| ∧
    |ξ r s - Real.sqrt P.γ * η r s - (P.γ + 1) / 6 * r ^ 3| ≤
      C * (r ^ 2 * |s| + r ^ 2 * (|r| + |s|) ^ 2)

lemma steep_abs_close (x y : ℝ) :
    |x| ≤ |x - y| + |y| := by
  simpa only [sub_add_cancel] using abs_add_le (x - y) y

lemma steep_entropy_small (P : FluidPar) {ρ C : ℝ}
    {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ δ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ r s : ℝ, |r| + |s| ≤ δ →
      |η r s| ≤ 101 / 100 * r ^ 2 ∧
      |ξ r s - Real.sqrt P.γ * η r s - 4 * steepGap P * r ^ 3| ≤
        steepGap P * r ^ 2 * (|r| / 100 + M * |s|) := by
  have hd := steepGap_pos P
  let D := |C| + 1
  have hD : 0 < D := by
    unfold D
    positivity
  have hCD : C ≤ D := by
    unfold D
    linarith [le_abs_self C]
  let δ := min (ρ / 2) (min 1 (min (1 / 100 / D) (steepGap P / 100 / D)))
  have hδ : 0 < δ := by
    unfold δ
    exact lt_min (by positivity)
      (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  refine ⟨δ, hδ, 2 * D / steepGap P, by positivity, ?_⟩
  intro r s hrs
  have hδ₁ : |r| + |s| ≤ ρ / 2 := hrs.trans (min_le_left _ _)
  have hδ₂ : |r| + |s| ≤ min 1 (min (1 / 100 / D) (steepGap P / 100 / D)) :=
    hrs.trans (min_le_right _ _)
  have h₁ : |r| + |s| ≤ 1 := hδ₂.trans (min_le_left _ _)
  have h₂ : |r| + |s| ≤ 1 / 100 / D :=
    (hδ₂.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ : |r| + |s| ≤ steepGap P / 100 / D :=
    (hδ₂.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr : r ∈ Ioo (-ρ) ρ := by
    exact abs_lt.mp (by linarith [abs_nonneg s])
  have hs : s ∈ Ioo (-ρ) ρ := by
    exact abs_lt.mp (by linarith [abs_nonneg r])
  have hη := (he r hr s hs).1
  have hξ := (he r hr s hs).2.2.2.2
  have hD₁ : D * (|r| + |s|) ≤ 1 / 100 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp h₂
  have hD₂ : D * (|r| + |s|) ≤ steepGap P / 100 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp h₃
  have hD₃ : D * (|r| + |s|) ≤ D := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ hD.le
  constructor
  · have hc : C * (|r| + |s|) ≤ 1 / 100 :=
      (mul_le_mul_of_nonneg_right hCD (by positivity)).trans hD₁
    have hη' := hη.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg r))
    have ht := steep_abs_close (η r s) (r ^ 2)
    rw [abs_of_nonneg (sq_nonneg r)] at ht
    linarith
  · have hcoef : (P.γ + 1) / 6 = 4 * steepGap P := by
      unfold steepGap
      ring
    rw [hcoef] at hξ
    refine hξ.trans ?_
    calc
      C * (r ^ 2 * |s| + r ^ 2 * (|r| + |s|) ^ 2)
          ≤ D * (r ^ 2 * |s| + r ^ 2 * (|r| + |s|) ^ 2) :=
        mul_le_mul_of_nonneg_right hCD (by positivity)
      _ = r ^ 2 * (D * |s| +
            (D * (|r| + |s|) * |r| + D * (|r| + |s|) * |s|)) := by ring
      _ ≤ r ^ 2 * (D * |s| +
            (steepGap P / 100 * |r| + D * |s|)) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (le_refl _)
            (add_le_add
              (mul_le_mul_of_nonneg_right hD₂ (abs_nonneg r))
              (mul_le_mul_of_nonneg_right hD₃ (abs_nonneg s))))
          (sq_nonneg r)
      _ = steepGap P * r ^ 2 * (|r| / 100 + 2 * D / steepGap P * |s|) := by
        field_simp
        <;> ring

lemma steep_increasing {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (hg : ∀ t ∈ Icc a b, 0 ≤ g t) :
    f a ≤ f b := by
  have hi : IntervalIntegrable g volume a b := hc.intervalIntegrable a b
  have he : (∫ t in a..b, g t) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  have hn : (∫ t in a..b, (0 : ℝ)) ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hi hg
  rw [he] at hn
  simpa using hn

noncomputable def steepRem (x : ℝ) : ℝ :=
  Real.exp x - 1 - x

lemma steep_exp_small :
    ∃ ε > (0 : ℝ), ∀ x : ℝ, |x| ≤ ε →
      |steepRem x| ≤ 501 / 1000 * x ^ 2 ∧
      |steepRem x| ≤ 1 / 1000 * |x| := by
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt : ContinuousAt Real.exp 0)
      (2 / 1000) (by norm_num)
  let ε := min (δ / 2) (1 / 1000)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε₁ : ε ≤ δ / 2 := min_le_left _ _
  have hε₂ : ε ≤ 1 / 1000 := min_le_right _ _
  have hd₁ : ∀ t : ℝ, HasDerivAt
      (fun x => 1002 / 1000 * x - Real.exp x)
      (1002 / 1000 - Real.exp t) t := by
    intro t
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul (1002 / 1000 : ℝ)).sub
        (Real.hasDerivAt_exp t))
  have hc₁ : Continuous (fun t : ℝ => 1002 / 1000 - Real.exp t) :=
    continuous_const.sub Real.continuous_exp
  have hlin : ∀ a b : ℝ, -ε ≤ a → a ≤ b → b ≤ ε →
      1002 / 1000 * a - Real.exp a ≤ 1002 / 1000 * b - Real.exp b := by
    intro a b ha hab hb
    apply steep_increasing hd₁ hc₁ hab
    intro t ht
    have ht' : |t| ≤ ε := abs_le.mpr ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have h := @hnear t hdist
    rw [Real.dist_eq, Real.exp_zero] at h
    linarith [(abs_lt.mp h).2]
  have hd₂ : ∀ t : ℝ, HasDerivAt
      (fun x => 501 / 1000 * (x * x) - steepRem x)
      (501 / 1000 * (t + t) - (Real.exp t - 1)) t := by
    intro t
    unfold steepRem
    simpa only [one_mul, mul_one] using!
      ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul
        (501 / 1000 : ℝ)).sub
        (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)))
  have hc₂ : Continuous (fun t : ℝ =>
      501 / 1000 * (t + t) - (Real.exp t - 1)) :=
    (continuous_const.mul (continuous_id.add continuous_id)).sub
      (Real.continuous_exp.sub continuous_const)
  refine ⟨ε, hε, ?_⟩
  intro x hx
  have hx' := abs_le.mp hx
  have hzero : steepRem 0 = 0 := by simp [steepRem]
  have hquad : 0 ≤ 501 / 1000 * (x * x) - steepRem x := by
    rcases le_total 0 x with h | h
    · have hi := steep_increasing hd₂ hc₂ h (by
        intro t ht
        have hh := hlin 0 t (by linarith) ht.1 (ht.2.trans hx'.2)
        rw [Real.exp_zero] at hh
        linarith)
      simpa only [hzero, mul_zero, sub_zero] using hi
    · have hi := steep_increasing
        (f := fun t => -(501 / 1000 * (t * t) - steepRem t))
        (g := fun t => -(501 / 1000 * (t + t) - (Real.exp t - 1)))
        (fun t => (hd₂ t).neg) hc₂.neg h (by
          intro t ht
          have hh := hlin t 0 (hx'.1.trans ht.1) ht.2 hε.le
          rw [Real.exp_zero] at hh
          linarith)
      rw [hzero] at hi
      linarith
  have hn : 0 ≤ steepRem x := by
    unfold steepRem
    linarith [Real.add_one_le_exp x]
  have hx₂ : x ^ 2 ≤ 1 / 1000 * |x| := by
    rw [← sq_abs x, pow_two]
    exact mul_le_mul_of_nonneg_right (hx.trans hε₂) (abs_nonneg x)
  rw [abs_of_nonneg hn]
  constructor
  · linarith only [hquad]
  · linarith only [hquad, hx₂, abs_nonneg x]

lemma steep_abs_sub (x y : ℝ) :
    |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

lemma steep_thermo_scalar (P : FluidPar)
    {c k D l x w v j r s S : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hD : 0 < D) (hc₂ : c ^ 2 = P.γ)
    (hl : l = c * x) (hw : k * w = x) (hv : c * v = D * S - x)
    (hj : j = k * (Real.exp w - 1)) (hrs : r - s = 2 * j)
    (hlr : |steepRem l| ≤ 501 / 1000 * l ^ 2)
    (hwr : |steepRem w| ≤ 1 / 1000 * |w|)
    (hvr : |steepRem v| ≤ 501 / 1000 * v ^ 2)
    (hvr' : |steepRem v| ≤ 1 / 1000 * |v|) :
    |x - j - c * steepRem v| ≤
        |r| / 100 + (400 + 1300 * D ^ 2 + D) * (|s| + |S|) ∧
    |steepRem l + P.γ * steepRem v| ≤ steepGap P *
        (31 / 10 * r ^ 2 + (400 + 1300 * D ^ 2 + D) * (|s| + |S|) ^ 2) := by
  let W := |s| + |S|
  have hW : 0 ≤ W := by unfold W; positivity
  have hS : |S| ≤ W := le_add_of_nonneg_left (abs_nonneg s)
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hjx : |j - x| ≤ 1 / 1000 * |x| := by
    have he : j - x = k * steepRem w := by
      unfold steepRem
      rw [hj, ← hw]
      ring
    rw [he, abs_mul, abs_of_pos hk]
    calc
      k * |steepRem w| ≤ k * (1 / 1000 * |w|) :=
        mul_le_mul_of_nonneg_left hwr hk.le
      _ = 1 / 1000 * |x| := by
        rw [← hw, abs_mul, abs_of_pos hk]
        ring
  have hx : |x| ≤ 501 / 1000 * (|r| + W) := by
    have ht := steep_abs_close x j
    rw [abs_sub_comm x j] at ht
    have hj' := steep_abs_sub r s
    rw [hrs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hj'
    unfold W
    linarith only [ht, hjx, hj', abs_nonneg r, abs_nonneg s, abs_nonneg S]
  have hv₁ : |c * steepRem v| ≤ 1 / 1000 * (D * W + |x|) := by
    calc
      |c * steepRem v| = c * |steepRem v| := by
        rw [abs_mul, abs_of_pos hc]
      _ ≤ c * (1 / 1000 * |v|) := mul_le_mul_of_nonneg_left hvr' hc.le
      _ = 1 / 1000 * |c * v| := by
        rw [abs_mul, abs_of_pos hc]
        ring
      _ ≤ 1 / 1000 * (D * W + |x|) := by
        rw [hv]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (steep_abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hD]
        exact add_le_add (mul_le_mul_of_nonneg_left hS hD.le) (le_refl _)
  constructor
  · change |x - j - c * steepRem v| ≤
      |r| / 100 + (400 + 1300 * D ^ 2 + D) * W
    refine (steep_abs_sub _ _).trans ?_
    rw [abs_sub_comm x j]
    linarith only [hjx, hx, hv₁, abs_nonneg r, hW,
      show 0 ≤ D * W by positivity,
      show 0 ≤ D ^ 2 * W by positivity]
  · have hS₂ : S ^ 2 ≤ W ^ 2 := by
      rw [← sq_abs S]
      exact pow_le_pow_left₀ (abs_nonneg S) hS 2
    have hv₂ : P.γ * v ^ 2 ≤
        101 / 100 * x ^ 2 + 101 * D ^ 2 * W ^ 2 := by
      calc
        P.γ * v ^ 2 = (D * S - x) ^ 2 := by
          rw [← hv, mul_pow, hc₂]
        _ ≤ _ := by
          linarith only [sq_nonneg (x + 100 * (D * S)),
            mul_le_mul_of_nonneg_left hS₂ (sq_nonneg D)]
    have hx₂ := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hx₂
    have hA : |steepRem l + P.γ * steepRem v| ≤
        501 / 1000 * l ^ 2 + P.γ * (501 / 1000 * v ^ 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hγ]
      exact add_le_add hlr (mul_le_mul_of_nonneg_left hvr hγ.le)
    change |steepRem l + P.γ * steepRem v| ≤ steepGap P *
      (31 / 10 * r ^ 2 + (400 + 1300 * D ^ 2 + D) * W ^ 2)
    calc
      |steepRem l + P.γ * steepRem v|
          ≤ 501 / 1000 * l ^ 2 + P.γ * (501 / 1000 * v ^ 2) := hA
      _ ≤ 501 / 1000 * ((P.γ + 1) *
          (101 / 100 * x ^ 2 + 101 * D ^ 2 * W ^ 2)) := by
        rw [hl, mul_pow, hc₂]
        linarith only [hv₂,
          show 0 ≤ P.γ * x ^ 2 by positivity,
          show 0 ≤ P.γ * D ^ 2 * W ^ 2 by positivity]
      _ = steepGap P * (24 * (501 / 1000 *
          (101 / 100 * x ^ 2 + 101 * D ^ 2 * W ^ 2))) := by
        unfold steepGap
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (steepGap_pos P).le
        linarith only [hx₂, sq_nonneg (|r| - 100 * W), sq_abs r,
          sq_nonneg r, sq_nonneg W,
          show 0 ≤ D ^ 2 * W ^ 2 by positivity,
          show 0 ≤ D * W ^ 2 by positivity]

/-- The Taylor estimates in the pressure and entropy variables. -/
lemma steep_thermodynamic (P : FluidPar) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > (0 : ℝ), ∃ M > (0 : ℝ), ∀ p u S r s : ℝ,
      |p - 1| + |u| + |S| ≤ a →
      r = u + steepJump P p → s = u - steepJump P p →
      |r| + |s| ≤ δ ∧
      |steepZ P p u S - r| ≤ |r| / 100 + M * (|s| + |S|) ∧
      |steepA P p S| ≤ steepGap P *
        (31 / 10 * r ^ 2 + M * (|s| + |S|) ^ 2) := by
  obtain ⟨ε, hε, hexp⟩ := steep_exp_small
  let c := Real.sqrt P.γ
  let k := 2 * c / (P.γ - 1)
  let D := c / P.cp
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ₁ : 0 < P.γ - 1 := by linarith [P.one_lt_γ]
  have hcp : 0 < P.cp := div_pos hγ hγ₁
  have hc : 0 < c := Real.sqrt_pos.mpr hγ
  have hc₂ : c ^ 2 = P.γ := Real.sq_sqrt hγ.le
  have hk : 0 < k := by unfold k; positivity
  have hD : 0 < D := div_pos hc hcp
  let w := fun p : ℝ => Real.log p * ((P.γ - 1) / (2 * P.γ))
  let f := fun p : ℝ => |Real.log p| + |Real.log p / P.γ| +
    |w p| + |k * (Real.exp (w p) - 1)|
  have hlog : ContinuousAt Real.log 1 :=
    Real.continuousAt_log (by norm_num)
  have hw : ContinuousAt w 1 := hlog.mul continuousAt_const
  have hwexp : ContinuousAt (fun p => Real.exp (w p)) 1 :=
    Real.continuous_exp.continuousAt.comp hw
  have hj : ContinuousAt (fun p => k * (Real.exp (w p) - 1)) 1 :=
    continuousAt_const.mul (hwexp.sub continuousAt_const)
  have hf : ContinuousAt f 1 :=
    ((hlog.abs.add (hlog.div_const P.γ).abs).add hw.abs).add hj.abs
  have hf₀ : f 1 = 0 := by simp [f, w]
  obtain ⟨b, hb, hnear⟩ := Metric.continuousAt_iff.mp hf
    (min (ε / 2) (δ / 4)) (lt_min (by positivity) (by positivity))
  let a := min (1 / 2 : ℝ) (min (b / 2) (min (δ / 4) (ε / 2 * P.cp)))
  have ha : 0 < a := by
    unfold a
    exact lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨a, ha, 400 + 1300 * D ^ 2 + D, by positivity, ?_⟩
  intro p u S r s hu hr hs
  have ha₁ : |p - 1| + |u| + |S| ≤ 1 / 2 :=
    hu.trans (min_le_left _ _)
  have ha₂ : |p - 1| + |u| + |S| ≤
      min (b / 2) (min (δ / 4) (ε / 2 * P.cp)) :=
    hu.trans (min_le_right _ _)
  have ha₃ := ha₂.trans (min_le_left _ _)
  have ha₄ := (ha₂.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₅ := (ha₂.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hp : 0 < p := by
    linarith [neg_le_abs (p - 1), abs_nonneg u, abs_nonneg S]
  have hdist : dist p 1 < b := by
    rw [Real.dist_eq]
    linarith [abs_nonneg u, abs_nonneg S]
  have hfp : f p < min (ε / 2) (δ / 4) := by
    have ht := @hnear p hdist
    rw [Real.dist_eq, hf₀, sub_zero] at ht
    exact lt_of_le_of_lt (le_abs_self _) ht
  have hfp₁ := hfp.trans_le (min_le_left _ _)
  have hfp₂ := hfp.trans_le (min_le_right _ _)
  have hjump : steepJump P p = k * (Real.exp (w p) - 1) := by
    unfold steepJump
    rw [Real.rpow_def_of_pos hp]
  unfold f at hfp₁ hfp₂
  rw [← hjump] at hfp₁ hfp₂
  have hl : |Real.log p| ≤ ε := by
    linarith [abs_nonneg (Real.log p / P.γ), abs_nonneg (w p),
      abs_nonneg (steepJump P p)]
  have hw' : |w p| ≤ ε := by
    linarith [abs_nonneg (Real.log p), abs_nonneg (Real.log p / P.γ),
      abs_nonneg (steepJump P p)]
  have hj' : |steepJump P p| ≤ δ / 4 := by
    linarith [abs_nonneg (Real.log p), abs_nonneg (Real.log p / P.γ),
      abs_nonneg (w p)]
  have hu' : |u| ≤ δ / 4 := by
    linarith [abs_nonneg (p - 1), abs_nonneg S]
  have hS : |S / P.cp| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hcp]
    apply (div_le_iff₀ hcp).mpr
    linarith [abs_nonneg (p - 1), abs_nonneg u]
  let v := S / P.cp - Real.log p / P.γ
  let x := Real.log p / c
  have hv : |v| ≤ ε := by
    refine (steep_abs_sub _ _).trans ?_
    linarith [abs_nonneg (Real.log p), abs_nonneg (w p),
      abs_nonneg (steepJump P p)]
  have hkw : k * w p = x := by
    calc
      k * w p = c * Real.log p / P.γ := by
        unfold k w
        field_simp
        <;> ring
      _ = x := by
        unfold x
        rw [← hc₂]
        field_simp
  have hcv : c * v = D * S - x := by
    unfold v D x
    rw [← hc₂]
    field_simp
    <;> ring
  have hlx : Real.log p = c * x := by
    unfold x
    field_simp
  have hrs : r - s = 2 * steepJump P p := by
    rw [hr, hs]
    ring
  have htau : p ^ (-(1 / P.γ)) * Real.exp (S / P.cp) = Real.exp v := by
    rw [Real.rpow_def_of_pos hp, ← Real.exp_add]
    congr 1
    unfold v
    ring
  have hz : steepZ P p u S - r = x - steepJump P p - c * steepRem v := by
    unfold steepZ
    rw [hr, htau]
    change u + c * (S / P.cp - (Real.exp v - 1)) -
      (u + steepJump P p) = _
    have he : c * (S / P.cp) = D * S := by
      unfold D
      ring
    unfold steepRem
    linarith only [he, hcv]
  have hA : steepA P p S = steepRem (Real.log p) + P.γ * steepRem v := by
    have he : P.γ * v = P.γ * (S / P.cp) - Real.log p := by
      unfold v
      field_simp
      <;> ring
    unfold steepA steepRem
    rw [htau, Real.exp_log hp]
    linarith only [he]
  constructor
  · rw [hr, hs]
    linarith only [abs_add_le u (steepJump P p),
      steep_abs_sub u (steepJump P p), hu', hj']
  · rw [hz, hA]
    exact steep_thermo_scalar P hc hk hD hc₂ hlx hkw hcv hjump hrs
      (hexp _ hl).1 (hexp _ hw').2 (hexp _ hv).1 (hexp _ hv).2

lemma steep_scalar (d M r s S z A e f : ℝ)
    (hd : 0 < d) (hM : 0 < M)
    (hz : |z - r| ≤ |r| / 100 + M * (|s| + |S|))
    (hA : |A| ≤ d * (31 / 10 * r ^ 2 + M * (|s| + |S|) ^ 2))
    (he : |e| ≤ 101 / 100 * r ^ 2)
    (hf : |f - 4 * d * r ^ 3| ≤
      d * r ^ 2 * (|r| / 100 + M * (|s| + |S|))) :
    d / 2 * r ^ 4 ≤ z * f - A * e +
      2 * d * (40 * M ^ 2 + 2 * M) * (r ^ 2 * (s ^ 2 + S ^ 2)) := by
  let w := |s| + |S|
  let v := |r| / 100 + M * w
  have hw : 0 ≤ w := by
    unfold w
    positivity
  have hv : 0 ≤ v := by
    unfold v
    positivity
  have hz' : |z| ≤ v + |r| :=
    (steep_abs_close z r).trans (add_le_add hz (le_refl _))
  have hprod : |z * f - r * (4 * d * r ^ 3)| ≤
      d * r ^ 2 * (5 * |r| * v + v ^ 2) := by
    calc
      |z * f - r * (4 * d * r ^ 3)|
          = |z * (f - 4 * d * r ^ 3) + (z - r) * (4 * d * r ^ 3)| := by
            congr 1
            ring
      _ ≤ |z * (f - 4 * d * r ^ 3)| + |(z - r) * (4 * d * r ^ 3)| :=
        abs_add_le _ _
      _ = |z| * |f - 4 * d * r ^ 3| + |z - r| * (4 * d * |r| ^ 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 4 * d by positivity),
          abs_pow]
      _ ≤ (v + |r|) * (d * r ^ 2 * v) + v * (4 * d * |r| ^ 3) := by
        exact add_le_add
          (mul_le_mul hz' hf (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hz (by positivity))
      _ = d * r ^ 2 * (5 * |r| * v + v ^ 2) := by
        rw [pow_succ |r| 2, sq_abs]
        ring
  have hv' : 5 * |r| * v + v ^ 2 ≤ r ^ 2 / 3 + 40 * M ^ 2 * w ^ 2 := by
    unfold v
    have hsq := sq_nonneg (|r| / 2 - 6 * M * w)
    have hcross : 0 ≤ |r| * M * w := by positivity
    nlinarith only [hsq, sq_abs r, sq_nonneg r, sq_nonneg (M * w), hcross]
  have hAe : A * e ≤
      d * (31 / 10 * r ^ 2 + M * w ^ 2) * (101 / 100 * r ^ 2) := by
    calc
      A * e ≤ |A * e| := le_abs_self _
      _ = |A| * |e| := abs_mul _ _
      _ ≤ _ := mul_le_mul hA he (abs_nonneg _) (by positivity)
  have hw' : w ^ 2 ≤ 2 * (s ^ 2 + S ^ 2) := by
    unfold w
    nlinarith only [sq_nonneg (|s| - |S|), sq_abs s, sq_abs S]
  have h₁ := (abs_le.mp hprod).1
  have h₂ := mul_le_mul_of_nonneg_left hv'
    (show 0 ≤ d * r ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hw'
    (show 0 ≤ d * r ^ 2 * (40 * M ^ 2 + 2 * M) by positivity)
  have h₄ : 0 ≤ d * r ^ 4 := by positivity
  have h₅ : 0 ≤ d * M * r ^ 2 * w ^ 2 := by positivity
  linarith only [h₁, h₂, h₃, h₄, h₅, hAe]

noncomputable def steepPair (P : FluidPar) (η ξ : ℝ → ℝ → ℝ)
    (p u S r s : ℝ) : ℝ :=
  steepZ P p u S * (ξ r s - Real.sqrt P.γ * η r s) -
    steepA P p S * η r s

lemma steep_pair_lower (P : FluidPar) {ρ C : ℝ}
    {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ a > (0 : ℝ), ∃ H > (0 : ℝ), ∀ p u S r s : ℝ,
      |p - 1| + |u| + |S| ≤ a →
      r = u + steepJump P p → s = u - steepJump P p →
      steepGap P / 2 * r ^ 4 ≤
        steepPair P η ξ p u S r s + H * (r ^ 2 * (s ^ 2 + S ^ 2)) := by
  obtain ⟨δ, hδ, M₁, hM₁, hηξ⟩ := steep_entropy_small P hρ he
  obtain ⟨a, ha, M₂, hM₂, hth⟩ := steep_thermodynamic P hδ
  let M := M₁ + M₂
  have hM : 0 < M := add_pos hM₁ hM₂
  have h₁ : M₁ ≤ M := by
    unfold M
    linarith
  have h₂ : M₂ ≤ M := by
    unfold M
    linarith
  have hd := steepGap_pos P
  refine ⟨a, ha, 2 * steepGap P * (40 * M ^ 2 + 2 * M), by positivity, ?_⟩
  intro p u S r s hu hr hs
  obtain ⟨hrs, hz, hA⟩ := hth p u S r s hu hr hs
  obtain ⟨hη, hξ⟩ := hηξ r s hrs
  have hz' : |steepZ P p u S - r| ≤ |r| / 100 + M * (|s| + |S|) :=
    hz.trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  have hA' : |steepA P p S| ≤ steepGap P *
      (31 / 10 * r ^ 2 + M * (|s| + |S|) ^ 2) :=
    hA.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) hd.le)
  have hξ' : |ξ r s - Real.sqrt P.γ * η r s - 4 * steepGap P * r ^ 3| ≤
      steepGap P * r ^ 2 * (|r| / 100 + M * (|s| + |S|)) := by
    refine hξ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add (le_refl _)
      (mul_le_mul h₁ (le_add_of_nonneg_right (abs_nonneg S))
        (abs_nonneg s) hM.le)
  exact steep_scalar (steepGap P) M r s S (steepZ P p u S) (steepA P p S)
    (η r s) (ξ r s - Real.sqrt P.γ * η r s) hd hM hz' hA' hη hξ'

noncomputable def steepFourth (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  F.rp P t y ^ 4 + F.rm P t y ^ 4

noncomputable def steepMixS (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  F.S t y ^ 2 * (F.rp P t y ^ 2 + F.rm P t y ^ 2)

noncomputable def steepMixR (P : FluidPar) (F : Flow) (t y : ℝ) : ℝ :=
  F.rp P t y ^ 2 * F.rm P t y ^ 2

noncomputable def steepDensity (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  steepPair P η ξ (F.p t y) (F.u t y) (F.S t y) (F.rp P t y) (F.rm P t y) +
  steepPair P η ξ (F.p t y) (-F.u t y) (F.S t y) (-F.rm P t y) (-F.rp P t y)

lemma steep_density_lower (P : FluidPar) {ρ C : ℝ}
    {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ a > (0 : ℝ), ∃ H > (0 : ℝ), ∀ (F : Flow) (t y : ℝ),
      F.absU t y ≤ a →
      steepGap P / 2 * steepFourth P F t y ≤
        steepDensity P F η ξ t y +
          H * (steepMixS P F t y + 2 * steepMixR P F t y) := by
  obtain ⟨a, ha, H, hH, hp⟩ := steep_pair_lower P hρ he
  refine ⟨a, ha, H, hH, ?_⟩
  intro F t y hu
  have hu' : |F.p t y - 1| + |F.u t y| + |F.S t y| ≤ a := by
    unfold Flow.absU Flow.p' at hu
    linarith [abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
  have hu'' : |F.p t y - 1| + |-F.u t y| + |F.S t y| ≤ a := by
    rwa [abs_neg]
  have he₁ : -F.rm P t y = -F.u t y + steepJump P (F.p t y) := by
    unfold Flow.rm steepJump
    ring
  have he₂ : -F.rp P t y = -F.u t y - steepJump P (F.p t y) := by
    unfold Flow.rp steepJump
    ring
  have hplus := hp (F.p t y) (F.u t y) (F.S t y)
    (F.rp P t y) (F.rm P t y) hu' rfl rfl
  have hminus := hp (F.p t y) (-F.u t y) (F.S t y)
    (-F.rm P t y) (-F.rp P t y) hu'' he₁ he₂
  unfold steepFourth steepDensity steepMixS steepMixR
  linarith only [hplus, hminus]

noncomputable def steepQ (P : FluidPar) (F : Flow) (t : ℝ) : ℝ :=
  ∫ y, steepFourth P F t y

noncomputable def steepD₂ (F : Flow) (t : ℝ) : ℝ :=
  sq (F.absDU 2) t + sq (F.absDR 0) t + sq (F.absDR 1) t

noncomputable def steepLoss (P : FluidPar) (F : Flow) (t : ℝ) : ℝ :=
  (∫ y, steepMixS P F t y) + 2 * (∫ y, steepMixR P F t y) +
    sq (F.absDU 1) t + steepD₂ F t

lemma steep_q_nonneg (P : FluidPar) (F : Flow) (t : ℝ) :
    0 ≤ steepQ P F t := by
  unfold steepQ
  apply integral_nonneg
  intro y
  unfold steepFourth
  positivity

lemma steep_sq_nonneg (f : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ sq f t := by
  unfold sq
  exact integral_nonneg (fun y => sq_nonneg _)

lemma steep_loss_bounds (P : FluidPar) (F : Flow) (t : ℝ) :
    0 ≤ steepLoss P F t ∧
      (∫ y, steepMixS P F t y) + 2 * (∫ y, steepMixR P F t y) ≤
        steepLoss P F t := by
  have hs : 0 ≤ ∫ y, steepMixS P F t y := by
    apply integral_nonneg
    intro y
    unfold steepMixS
    positivity
  have hr : 0 ≤ ∫ y, steepMixR P F t y := by
    apply integral_nonneg
    intro y
    unfold steepMixR
    positivity
  have h₁ := steep_sq_nonneg (F.absDU 1) t
  have h₂ := steep_sq_nonneg (F.absDU 2) t
  have h₃ := steep_sq_nonneg (F.absDR 0) t
  have h₄ := steep_sq_nonneg (F.absDR 1) t
  unfold steepLoss steepD₂
  constructor <;> linarith

structure SteepRegular (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  fourth : ∀ t ∈ Icc a b, Integrable (steepFourth P F t) volume
  mixS : ∀ t ∈ Icc a b, Integrable (steepMixS P F t) volume
  mixR : ∀ t ∈ Icc a b, Integrable (steepMixR P F t) volume
  density : ∀ t ∈ Icc a b, Integrable (steepDensity P F η ξ t) volume
  timeQ : IntervalIntegrable (steepQ P F) volume a b
  timeS : IntervalIntegrable (fun t => ∫ y, steepMixS P F t y) volume a b
  timeR : IntervalIntegrable (fun t => ∫ y, steepMixR P F t y) volume a b
  timeD₁ : IntervalIntegrable (sq (F.absDU 1)) volume a b
  timeD₂ : IntervalIntegrable (steepD₂ F) volume a b

lemma steep_slice_lower (P : FluidPar) (F : Flow)
    (η ξ : ℝ → ℝ → ℝ) {a b H t : ℝ} (hH : 0 < H)
    (hreg : SteepRegular P F η ξ a b) (ht : t ∈ Icc a b)
    (hlower : ∀ y, steepGap P / 2 * steepFourth P F t y ≤
      steepDensity P F η ξ t y +
        H * (steepMixS P F t y + 2 * steepMixR P F t y)) :
    steepGap P / 2 * steepQ P F t ≤
      (∫ y, steepDensity P F η ξ t y) + H * steepLoss P F t := by
  have hq := hreg.fourth t ht
  have hs := hreg.mixS t ht
  have hr := hreg.mixR t ht
  have hi := hreg.density t ht
  have hm : Integrable
      (fun y => steepMixS P F t y + 2 * steepMixR P F t y) volume :=
    hs.add (hr.const_mul 2)
  calc
    steepGap P / 2 * steepQ P F t
        = ∫ y, steepGap P / 2 * steepFourth P F t y := by
          unfold steepQ
          rw [integral_const_mul]
    _ ≤ ∫ y, (steepDensity P F η ξ t y +
          H * (steepMixS P F t y + 2 * steepMixR P F t y)) :=
      integral_mono (hq.const_mul _) (hi.add (hm.const_mul H)) hlower
    _ = (∫ y, steepDensity P F η ξ t y) +
          H * ((∫ y, steepMixS P F t y) + 2 * (∫ y, steepMixR P F t y)) := by
      rw [integral_add hi (hm.const_mul H), integral_const_mul,
        integral_add hs (hr.const_mul 2), integral_const_mul]
    _ ≤ _ := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (steep_loss_bounds P F t).2 hH.le)

lemma steep_loss_integrable (P : FluidPar) (F : Flow)
    {η ξ : ℝ → ℝ → ℝ} {a b : ℝ} (hreg : SteepRegular P F η ξ a b) :
    IntervalIntegrable (steepLoss P F) volume a b := by
  exact ((hreg.timeS.add (hreg.timeR.const_mul 2)).add hreg.timeD₁).add hreg.timeD₂

lemma steep_XI_upper (P : FluidPar) {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (hC₀ : 1 ≤ C₀)
    (h : NearBounds P C₀ t₀ b N₀ N Δ F) {t : ℝ} (ht : t ∈ Ico t₀ b)
    (hN : N t ≤ 1) :
    XI t₀ N₀ N (∫ s in t₀..t, Δ s) t₀ t ≤ 1 + C₀ := by
  have hN' := h.N₀_le t ht
  have hn : 0 ≤ N t := h.N₀_pos.le.trans hN'
  have h₁ : N₀ ^ 4 ≤ 1 := pow_le_one₀ h.N₀_pos.le h.N₀_lt.le
  have h₂ : N t ^ 2 ≤ 1 := pow_le_one₀ hn hN
  have h₃ := mul_le_mul_of_nonneg_left (h.Δ_le t ht) (sq_nonneg (N t))
  have h₄ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ C₀ by linarith)
  unfold XI
  rw [if_pos rfl]
  linarith

noncomputable def steepLossConst (C₀ C : ℝ) : ℝ :=
  3 * C + C₀ * (C₀ + (1 + C₀)) + C₀ * (1 + C₀)

lemma steep_loss_upper (P : FluidPar) {C₀ t₀ b N₀ C : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} {η ξ : ℝ → ℝ → ℝ}
    (hC₀ : 1 ≤ C₀) (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b) (hN : N t ≤ 1)
    (hreg : SteepRegular P F η ξ t₀ t)
    (hs : ∫ s in t₀..t, ∫ y, steepMixS P F s y ≤ C)
    (hr : ∫ s in t₀..t, ∫ y, steepMixR P F s y ≤ C) :
    ∫ s in t₀..t, steepLoss P F s ≤ steepLossConst C₀ C := by
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have hC : 0 ≤ C₀ := by linarith
  have hx := steep_XI_upper P hC₀ h ht hN
  have h₁ := (h.R1 t₀ ht₀ t ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add (h.Δ_le t ht) hx) hC)
  have h₂ : ∫ s in t₀..t, steepD₂ F s ≤ C₀ * (1 + C₀) :=
    (h.R2_int t₀ ht₀ t ht).trans (mul_le_mul_of_nonneg_left hx hC)
  have hm := hreg.timeS.add (hreg.timeR.const_mul 2)
  unfold steepLoss steepLossConst
  rw [intervalIntegral.integral_add (hm.add hreg.timeD₁) hreg.timeD₂,
    intervalIntegral.integral_add hm hreg.timeD₁,
    intervalIntegral.integral_add hreg.timeS (hreg.timeR.const_mul 2),
    intervalIntegral.integral_const_mul]
  linarith only [hs, hr, h₁, h₂]

lemma steep_time_bound {a b M : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hb : ∀ t ∈ Icc a b, |∫ y, f t y| ≤ M) :
    IntervalIntegrable (fun t => ∫ y, f t y) volume a b := by
  let p := fun t : ℝ => max a (min t b)
  have hp : Continuous p :=
    continuous_const.max (continuous_id.min continuous_const)
  have hp₁ : ∀ t, p t ∈ Icc a b := by
    intro t
    exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hp₂ : ∀ t ∈ Icc a b, p t = t := by
    intro t ht
    simp only [p, min_eq_left ht.2, max_eq_right ht.1]
  have hpc : Continuous (fun z : ℝ × ℝ => f (p z.1) z.2) := by
    exact hc.comp_continuous
      ((hp.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨hp₁ z.1, mem_univ _⟩)
  have hsm : StronglyMeasurable (fun t => ∫ y, f (p t) y) :=
    hpc.stronglyMeasurable.integral_prod_right'
  have he : (fun t => ∫ y, f (p t) y) =ᵐ[volume.restrict (Icc a b)]
      (fun t => ∫ y, f t y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [hp₂ t ht]
  have hi : Integrable (fun _ : ℝ => M) (volume.restrict (Icc a b)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  apply hi.mono' (hsm.aestronglyMeasurable.congr he)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hb t ht

lemma steep_slice_cont {a b t : ℝ} {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) : Continuous (f t) := by
  exact hc.comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun y => ⟨ht, mem_univ y⟩)

lemma steep_dom {f g : ℝ → ℝ}
    (hc : Continuous f) (hg : Integrable g volume)
    (h : ∀ y, |f y| ≤ g y) : Integrable f volume := by
  apply hg.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact h y

structure SteepL2 (a b : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)
  bound : ∃ M : ℝ, ∀ t ∈ Icc a b,
    Integrable (fun y => f t y ^ 2) volume ∧ sq f t ≤ M

lemma SteepL2.abs {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SteepL2 a b f) :
    SteepL2 a b (fun t y => |f t y|) := by
  refine ⟨hf.cont.abs, ?_⟩
  simpa only [sq, sq_abs] using hf.bound

lemma SteepL2.add {a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : SteepL2 a b f) (hg : SteepL2 a b g) :
    SteepL2 a b (fun t y => f t y + g t y) := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨N, hN⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont, 2 * (M + N), ?_⟩
  intro t ht
  obtain ⟨hi, hm⟩ := hM t ht
  obtain ⟨hj, hn⟩ := hN t ht
  have hmaj : Integrable
      (fun y => 2 * (f t y ^ 2 + g t y ^ 2)) volume :=
    (hi.add hj).const_mul 2
  have hle : ∀ y, (f t y + g t y) ^ 2 ≤
      2 * (f t y ^ 2 + g t y ^ 2) := by
    intro y
    linarith only [sq_nonneg (f t y - g t y)]
  have hc : Continuous (fun y => (f t y + g t y) ^ 2) :=
    ((steep_slice_cont hf.cont ht).add (steep_slice_cont hg.cont ht)).pow 2
  have hk : Integrable (fun y => (f t y + g t y) ^ 2) volume := by
    apply steep_dom hc hmaj
    intro y
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hle y
  refine ⟨hk, (integral_mono hk hmaj hle).trans ?_⟩
  rw [integral_const_mul, integral_add hi hj]
  unfold sq at hm hn
  linarith only [hm, hn]

lemma SteepL2.time {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : SteepL2 a b f) (hab : a ≤ b) :
    IntervalIntegrable (sq f) volume a b := by
  obtain ⟨M, hM⟩ := hf.bound
  apply steep_time_bound (f := fun t y => f t y ^ 2) (M := M)
    hab (show ContinuousOn (Function.uncurry fun t y => f t y ^ 2) (Icc a b ×ˢ univ) from hf.cont.pow 2)
  intro t ht
  change |sq f t| ≤ M
  rw [abs_of_nonneg (steep_sq_nonneg f t)]
  exact (hM t ht).2

lemma SteepL2.control {a b D : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : SteepL2 a b f) (hab : a ≤ b) (hD : 0 ≤ D)
    (hc : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Icc a b, ∀ y, 0 ≤ g t y ∧ g t y ≤ D * f t y ^ 2) :
    (∀ t ∈ Icc a b, Integrable (g t) volume) ∧
      IntervalIntegrable (fun t => ∫ y, g t y) volume a b := by
  obtain ⟨M, hM⟩ := hf.bound
  have hslice : ∀ t ∈ Icc a b,
      Integrable (g t) volume ∧ |∫ y, g t y| ≤ D * M := by
    intro t ht
    obtain ⟨hi, hm⟩ := hM t ht
    have hmaj : Integrable (fun y => D * f t y ^ 2) volume :=
      hi.const_mul D
    have hj : Integrable (g t) volume := by
      apply steep_dom (steep_slice_cont hc ht) hmaj
      intro y
      rw [abs_of_nonneg (hg t ht y).1]
      exact (hg t ht y).2
    refine ⟨hj, ?_⟩
    rw [abs_of_nonneg (integral_nonneg (fun y => (hg t ht y).1))]
    refine (integral_mono hj hmaj (fun y => (hg t ht y).2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hD
  exact ⟨fun t ht => (hslice t ht).1,
    steep_time_bound hab hc (fun t ht => (hslice t ht).2)⟩

lemma steep_cont_dy {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hJ : IsOpen J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (J ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (dy f)) (J ×ˢ univ) := by
  have ho : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞) := by
    change (↑(⊤ : ℕ∞) : WithTop ℕ∞) + ↑(1 : ℕ∞) ≤ ↑(⊤ : ℕ∞)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have hd := hf.fderiv_of_isOpen ho hn
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => fderiv ℝ (Function.uncurry f) z ((0, 1) : ℝ × ℝ))
      (J ×ˢ univ) :=
    hd.clm_apply contDiffOn_const
  refine hc.congr ?_
  rintro ⟨t, y⟩ hty
  have hn₁ : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
    WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hdiff := (hf.differentiableOn (by simp) (t, y) hty).differentiableAt
    (ho.mem_nhds hty)
  have hi : HasDerivAt (fun x : ℝ => (t, x)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt y hi).deriv

lemma steep_tame_l2 {J : Set ℝ} {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (hJ : IsOpen J) (hsub : Icc a b ⊆ J)
    (hf : Tame J f) (j : ℕ) :
    SteepL2 a b (dy^[j] f) := by
  have hd : ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (dy^[n] f)) (J ×ˢ univ) := by
    intro n
    induction n with
    | zero => exact hf.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact steep_cont_dy hJ ih
  refine ⟨(hd j).continuousOn.mono ?_, ?_⟩
  · exact fun _ hz => ⟨hsub hz.1, hz.2⟩
  · exact hf.2 0 j (Icc a b) hsub isCompact_Icc

lemma steep_wave_square (P : FluidPar) :
    ∃ R > (0 : ℝ), ∀ (F : Flow) (t y : ℝ), 0 < F.p t y →
      F.rp P t y ^ 2 + F.rm P t y ^ 2 ≤ R * F.absU t y ^ 2 := by
  let k := 2 * Real.sqrt P.γ / (P.γ - 1)
  let α := (P.γ - 1) / (2 * P.γ)
  have hγ : 0 < P.γ := by linarith [P.one_lt_γ]
  have hγ₁ : 0 < P.γ - 1 := by linarith [P.one_lt_γ]
  have hk : 0 < k := by unfold k; positivity
  have ha : 0 ≤ α := by unfold α; positivity
  have ha₁ : α ≤ 1 := by
    unfold α
    apply (div_le_iff₀ (by positivity : 0 < 2 * P.γ)).mpr
    linarith
  refine ⟨2 * (1 + k) ^ 2, by positivity, ?_⟩
  intro F t y hp
  have hpow : |F.p t y ^ α - 1| ≤ |F.p t y - 1| := by
    rcases le_total 1 (F.p t y) with h | h
    · have h₁ := Real.one_le_rpow h ha
      have h₂ := Real.rpow_le_rpow_of_exponent_le h ha₁
      rw [Real.rpow_one] at h₂
      rw [abs_of_nonneg (sub_nonneg.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [h₂]
    · have h₁ := Real.rpow_le_one hp.le h ha
      have h₂ := Real.rpow_le_rpow_of_exponent_ge hp h ha₁
      rw [Real.rpow_one] at h₂
      rw [abs_of_nonpos (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [h₂]
  have hu : |F.u t y| ≤ F.absU t y := by
    unfold Flow.absU
    linarith [abs_nonneg (F.p' t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  have hp' : |F.p t y - 1| ≤ F.absU t y := by
    unfold Flow.absU Flow.p'
    linarith [abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  have hj : |steepJump P (F.p t y)| ≤ k * F.absU t y := by
    change |k * (F.p t y ^ α - 1)| ≤ _
    rw [abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (hpow.trans hp') hk.le
  have hr : |F.rp P t y| ≤ (1 + k) * F.absU t y := by
    change |F.u t y + steepJump P (F.p t y)| ≤ _
    linarith only [abs_add_le (F.u t y) (steepJump P (F.p t y)), hu, hj]
  have hs : |F.rm P t y| ≤ (1 + k) * F.absU t y := by
    change |F.u t y - steepJump P (F.p t y)| ≤ _
    linarith only [steep_abs_sub (F.u t y) (steepJump P (F.p t y)), hu, hj]
  have hr₂ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hs₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, mul_pow] at hr₂ hs₂
  linarith only [hr₂, hs₂]

lemma steep_pair_upper (P : FluidPar) {ρ C : ℝ}
    {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ a > (0 : ℝ), ∃ K > (0 : ℝ), ∀ p u S r s : ℝ,
      |p - 1| + |u| + |S| ≤ a →
      r = u + steepJump P p → s = u - steepJump P p →
      |r| < ρ ∧ r ^ 2 ≤ 1 ∧ S ^ 2 ≤ 1 ∧
        |steepPair P η ξ p u S r s| ≤ K * r ^ 2 := by
  obtain ⟨δ, hδ, M, hM, hsmall⟩ := steep_entropy_small P hρ he
  let ε := min δ (min 1 (ρ / 2))
  have hε : 0 < ε :=
    lt_min hδ (lt_min zero_lt_one (by positivity))
  obtain ⟨a, ha, H, hH, hth⟩ := steep_thermodynamic P hε
  let d := steepGap P
  have hd : 0 < d := steepGap_pos P
  let Z := 3 + 2 * H
  let A := d * (31 / 10 + 4 * H)
  let V := d * (1 / 100 + M) + 4 * d
  have hZ : 0 < Z := by unfold Z; positivity
  have hA : 0 < A := by unfold A; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨min a 1, lt_min ha zero_lt_one,
    Z * V + A * (101 / 100), by positivity, ?_⟩
  intro p u S r s hu hr hs
  obtain ⟨hrs, hz, hflux⟩ :=
    hth p u S r s (hu.trans (min_le_left _ _)) hr hs
  obtain ⟨hη, hξ⟩ := hsmall r s (hrs.trans (min_le_left _ _))
  have hrs₁ : |r| + |s| ≤ 1 :=
    (hrs.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrs₂ : |r| + |s| ≤ ρ / 2 :=
    (hrs.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr₁ : |r| ≤ 1 := by linarith [abs_nonneg s]
  have hs₁ : |s| ≤ 1 := by linarith [abs_nonneg r]
  have hS₁ : |S| ≤ 1 := by
    have hu₁ := hu.trans (min_le_right _ _)
    linarith only [hu₁, abs_nonneg (p - 1), abs_nonneg u]
  have hr₂ : r ^ 2 ≤ 1 := by
    rw [← sq_abs r]
    exact pow_le_one₀ (abs_nonneg r) hr₁
  have hS₂ : S ^ 2 ≤ 1 := by
    rw [← sq_abs S]
    exact pow_le_one₀ (abs_nonneg S) hS₁
  have hw : |s| + |S| ≤ 2 := by linarith
  have hz' : |steepZ P p u S| ≤ Z := by
    unfold Z
    linarith only [steep_abs_close (steepZ P p u S) r, hz, hr₁,
      mul_le_mul_of_nonneg_left hw hH.le]
  have hA' : |steepA P p S| ≤ A := by
    unfold A
    refine hflux.trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    have hw₂ := pow_le_pow_left₀ (by positivity : 0 ≤ |s| + |S|) hw 2
    linarith only [hr₂, mul_le_mul_of_nonneg_left hw₂ hH.le]
  have hv : |ξ r s - Real.sqrt P.γ * η r s| ≤ V * r ^ 2 := by
    refine (steep_abs_close _ (4 * d * r ^ 3)).trans ?_
    have h₁ : |r| / 100 + M * |s| ≤ 1 / 100 + M := by
      linarith only [hr₁, mul_le_mul_of_nonneg_left hs₁ hM.le]
    have h₂ : |4 * d * r ^ 3| ≤ 4 * d * r ^ 2 := by
      rw [abs_mul, abs_of_pos (show 0 < 4 * d by positivity),
        abs_pow, pow_succ |r| 2, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg r) hr₁) (by positivity)
    have h₃ := hξ.trans (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ d * r ^ 2 by positivity))
    unfold V
    linarith only [h₂, h₃]
  refine ⟨by linarith [abs_nonneg s], hr₂, hS₂, ?_⟩
  unfold steepPair
  refine (steep_abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ Z * (V * r ^ 2) + A * (101 / 100 * r ^ 2) :=
      add_le_add (mul_le_mul hz' hv (abs_nonneg _) hZ.le)
        (mul_le_mul hA' hη (abs_nonneg _) hA.le)
    _ = _ := by ring

lemma steep_pair_cont (P : FluidPar) {ρ C : ℝ}
    {η ξ : ℝ → ℝ → ℝ} (hent : IsPlusEntropy P 2 ρ C η ξ)
    {D : Set (ℝ × ℝ)} {p u S r s : ℝ × ℝ → ℝ}
    (hp : ContinuousOn p D) (hu : ContinuousOn u D)
    (hS : ContinuousOn S D) (hr : ContinuousOn r D)
    (hs : ContinuousOn s D) (hpos : ∀ x ∈ D, 0 < p x)
    (hsmall : ∀ x ∈ D, |r x| < ρ ∧ |s x| < ρ) :
    ContinuousOn (fun x => steepPair P η ξ (p x) (u x) (S x) (r x) (s x)) D := by
  have hmap : MapsTo (fun x => (r x, s x)) D
      (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) := by
    intro x hx
    exact ⟨abs_lt.mp (hsmall x hx).1, abs_lt.mp (hsmall x hx).2⟩
  have hη : ContinuousOn (fun x => η (r x) (s x)) D :=
    hent.smooth_η.continuousOn.comp (hr.prodMk hs) hmap
  have hξ : ContinuousOn (fun x => ξ (r x) (s x)) D :=
    hent.smooth_ξ.continuousOn.comp (hr.prodMk hs) hmap
  have hτ : ContinuousOn
      (fun x => p x ^ (-(1 / P.γ)) * Real.exp (S x / P.cp)) D :=
    (hp.rpow_const (fun x hx => Or.inl (hpos x hx).ne')).mul
      (Real.continuous_exp.comp_continuousOn (hS.div_const P.cp))
  have hz : ContinuousOn (fun x => steepZ P (p x) (u x) (S x)) D :=
    hu.add (continuousOn_const.mul
      ((hS.div_const P.cp).sub (hτ.sub continuousOn_const)))
  have hA : ContinuousOn (fun x => steepA P (p x) (S x)) D :=
    ((hp.sub continuousOn_const).add
      (continuousOn_const.mul (hτ.sub continuousOn_const))).sub
        (continuousOn_const.mul (hS.div_const P.cp))
  exact (hz.mul (hξ.sub (continuousOn_const.mul hη))).sub (hA.mul hη)

lemma steep_regular (P : FluidPar) {ρ C : ℝ}
    {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (hent : IsPlusEntropy P 2 ρ C η ξ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ a > (0 : ℝ), ∀ (t₀ T b : ℝ) (F : Flow),
      F.Solves P (Ioo (t₀ - 1) b) → T ∈ Ico t₀ b →
      (∀ t ∈ Icc t₀ T, ∀ y, F.absU t y ≤ a) →
      SteepRegular P F η ξ t₀ T := by
  obtain ⟨a, ha, K, hK, hpair⟩ := steep_pair_upper P hρ he
  obtain ⟨R, hR, hwave⟩ := steep_wave_square P
  refine ⟨a, ha, ?_⟩
  intro t₀ T b F h hT hsmall
  have hsub : Icc t₀ T ⊆ Ioo (t₀ - 1) b := by
    intro t ht
    exact ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hT.2⟩
  have hdu : ∀ j : ℕ, SteepL2 t₀ T (F.absDU j) := by
    intro j
    have hp := steep_tame_l2 h.isOpen hsub h.tame_p j
    have hu := steep_tame_l2 h.isOpen hsub h.tame_u j
    have hw₁ := steep_tame_l2 h.isOpen hsub h.tame_w₁ j
    have hw₂ := steep_tame_l2 h.isOpen hsub h.tame_w₂ j
    have hS := steep_tame_l2 h.isOpen hsub h.tame_S j
    exact (((hp.abs.add hu.abs).add hw₁.abs).add hw₂.abs).add hS.abs
  have hdr : ∀ j : ℕ, SteepL2 t₀ T (F.absDR j) := by
    intro j
    have hu := steep_tame_l2 h.isOpen hsub h.tame_Ru j
    have hw₁ := steep_tame_l2 h.isOpen hsub h.tame_R₁ j
    have hw₂ := steep_tame_l2 h.isOpen hsub h.tame_R₂ j
    have hS := steep_tame_l2 h.isOpen hsub h.tame_RS j
    exact ((hu.abs.add hw₁.abs).add hw₂.abs).add hS.abs
  have hU : SteepL2 t₀ T F.absU := hdu 0
  have hp' : SteepL2 t₀ T F.p' := steep_tame_l2 h.isOpen hsub h.tame_p 0
  have hu : SteepL2 t₀ T F.u := steep_tame_l2 h.isOpen hsub h.tame_u 0
  have hS : SteepL2 t₀ T F.S := steep_tame_l2 h.isOpen hsub h.tame_S 0
  let D := Icc t₀ T ×ˢ (univ : Set ℝ)
  have hpos : ∀ z ∈ D, 0 < F.p z.1 z.2 :=
    fun z hz => h.p_pos z.1 (hsub hz.1) z.2
  have hp : ContinuousOn (Function.uncurry F.p) D := by
    have hc : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) D := continuousOn_const
    refine (hp'.cont.add hc).congr ?_
    intro z _
    simp [Function.uncurry, Flow.p']
  have hj : ContinuousOn (fun z : ℝ × ℝ => steepJump P (F.p z.1 z.2)) D := by
    unfold steepJump
    exact continuousOn_const.mul
      ((hp.rpow_const (fun z hz => Or.inl (hpos z hz).ne')).sub continuousOn_const)
  have hr : ContinuousOn (Function.uncurry (F.rp P)) D := hu.cont.add hj
  have hs : ContinuousOn (Function.uncurry (F.rm P)) D := hu.cont.sub hj
  have hb : ∀ t ∈ Icc t₀ T, ∀ y,
      |F.rp P t y| < ρ ∧ |F.rm P t y| < ρ ∧
      F.rp P t y ^ 2 ≤ 1 ∧ F.rm P t y ^ 2 ≤ 1 ∧ F.S t y ^ 2 ≤ 1 ∧
      |steepDensity P F η ξ t y| ≤
        K * (F.rp P t y ^ 2 + F.rm P t y ^ 2) := by
    intro t ht y
    have hu₁ : |F.p t y - 1| + |F.u t y| + |F.S t y| ≤ a := by
      have hx := hsmall t ht y
      unfold Flow.absU Flow.p' at hx
      linarith only [hx, abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y)]
    have hu₂ : |F.p t y - 1| + |-F.u t y| + |F.S t y| ≤ a := by
      rwa [abs_neg]
    have he₁ : -F.rm P t y = -F.u t y + steepJump P (F.p t y) := by
      unfold Flow.rm steepJump
      ring
    have he₂ : -F.rp P t y = -F.u t y - steepJump P (F.p t y) := by
      unfold Flow.rp steepJump
      ring
    obtain ⟨hrρ, hr₂, hS₂, hplus⟩ :=
      hpair (F.p t y) (F.u t y) (F.S t y)
        (F.rp P t y) (F.rm P t y) hu₁ rfl rfl
    obtain ⟨hsρ, hs₂, _, hminus⟩ :=
      hpair (F.p t y) (-F.u t y) (F.S t y)
        (-F.rm P t y) (-F.rp P t y) hu₂ he₁ he₂
    rw [abs_neg] at hsρ
    rw [neg_sq] at hs₂ hminus
    refine ⟨hrρ, hsρ, hr₂, hs₂, hS₂, ?_⟩
    unfold steepDensity
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    exact add_le_add hplus hminus
  have hw : ∀ t ∈ Icc t₀ T, ∀ y,
      F.rp P t y ^ 2 + F.rm P t y ^ 2 ≤ R * F.absU t y ^ 2 :=
    fun t ht y => hwave F t y (h.p_pos t (hsub ht) y)
  have hfc : ContinuousOn (Function.uncurry (steepFourth P F)) D :=
    (hr.pow 4).add (hs.pow 4)
  have hsc : ContinuousOn (Function.uncurry (steepMixS P F)) D :=
    (hS.cont.pow 2).mul ((hr.pow 2).add (hs.pow 2))
  have hrc : ContinuousOn (Function.uncurry (steepMixR P F)) D :=
    (hr.pow 2).mul (hs.pow 2)
  have hf₁ : ∀ t ∈ Icc t₀ T, ∀ y,
      0 ≤ steepFourth P F t y ∧
        steepFourth P F t y ≤ R * F.absU t y ^ 2 := by
    intro t ht y
    obtain ⟨_, _, hr₂, hs₂, _, _⟩ := hb t ht y
    unfold steepFourth
    refine ⟨by positivity, le_trans ?_ (hw t ht y)⟩
    have h₁ := mul_le_of_le_one_right (sq_nonneg (F.rp P t y)) hr₂
    have h₂ := mul_le_of_le_one_right (sq_nonneg (F.rm P t y)) hs₂
    linarith only [h₁, h₂]
  have hs₁ : ∀ t ∈ Icc t₀ T, ∀ y,
      0 ≤ steepMixS P F t y ∧
        steepMixS P F t y ≤ R * F.absU t y ^ 2 := by
    intro t ht y
    have hS₂ := (hb t ht y).2.2.2.2.1
    unfold steepMixS
    exact ⟨by positivity,
      (mul_le_of_le_one_left (by positivity) hS₂).trans (hw t ht y)⟩
  have hr₁ : ∀ t ∈ Icc t₀ T, ∀ y,
      0 ≤ steepMixR P F t y ∧
        steepMixR P F t y ≤ R * F.absU t y ^ 2 := by
    intro t ht y
    have hs₂ := (hb t ht y).2.2.2.1
    unfold steepMixR
    refine ⟨by positivity, le_trans ?_ (hw t ht y)⟩
    exact (mul_le_of_le_one_right (sq_nonneg _) hs₂).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hfi, hft⟩ := hU.control hT.1 hR.le hfc hf₁
  obtain ⟨hsi, hst⟩ := hU.control hT.1 hR.le hsc hs₁
  obtain ⟨hri, hrt⟩ := hU.control hT.1 hR.le hrc hr₁
  have hdom : ∀ z ∈ D, |F.rp P z.1 z.2| < ρ ∧ |F.rm P z.1 z.2| < ρ :=
    fun z hz => ⟨(hb z.1 hz.1 z.2).1, (hb z.1 hz.1 z.2).2.1⟩
  have hdom' : ∀ z ∈ D, |-F.rm P z.1 z.2| < ρ ∧ |-F.rp P z.1 z.2| < ρ := by
    intro z hz
    rw [abs_neg, abs_neg]
    exact ⟨(hdom z hz).2, (hdom z hz).1⟩
  have hdc : ContinuousOn (Function.uncurry (steepDensity P F η ξ)) D :=
    (steep_pair_cont P hent hp hu.cont hS.cont hr hs hpos hdom).add
      (steep_pair_cont P hent hp hu.cont.neg hS.cont hs.neg hr.neg hpos hdom')
  have hdi : ∀ t ∈ Icc t₀ T, Integrable (steepDensity P F η ξ t) volume := by
    intro t ht
    obtain ⟨_, hM⟩ := hU.bound
    have hi : Integrable (fun y => K * R * F.absU t y ^ 2) volume :=
      (hM t ht).1.const_mul (K * R)
    apply steep_dom (steep_slice_cont hdc ht) hi
    intro y
    rw [mul_assoc]
    exact (hb t ht y).2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_left (hw t ht y) hK.le)
  exact ⟨hfi, hsi, hri, hdi, hft, hst, hrt, (hdu 1).time hT.1,
    (((hdu 2).time hT.1).add ((hdr 0).time hT.1)).add ((hdr 1).time hT.1)⟩

end SteepWork

end DiffusionWaves
