-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupHeatAuxA

public import DiffusionWaves.Fluid.SupHeatAuxB

public import DiffusionWaves.Fluid.SupHeatAuxC

public import DiffusionWaves.Fluid.SupHeatAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

/-- Real integrals from bounds of the integrals of nonnegative functions. -/
lemma integral_of_bound {h : ℝ × ℝ → ℝ} {S T : Set (ℝ × ℝ)} {B : ℝ} (hST : S ⊆ T)
    (hn : ∀ q, 0 ≤ h q) (hi : IntegrableOn h S) (hB : 0 ≤ B)
    (hb : (∫⁻ q in T, ENNReal.ofReal (h q)) ≤ ENNReal.ofReal B) :
    (∫ q in S, h q) ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB ((lintegral_mono_set hST).trans hb)

lemma iterated_eq {g : ℝ → ℝ → ℝ} {u t a b : ℝ} (hut : u ≤ t) (hab : a ≤ b)
    (hi : IntegrableOn (Function.uncurry g) (Ioc u t ×ˢ Ioc a b)) :
    (∫ s in u..t, ∫ y in a..b, g s y) =
      ∫ q in Ioc u t ×ˢ Ioc a b, Function.uncurry g q := by
  rw [intervalIntegral.integral_of_le hut, Measure.volume_eq_prod,
    setIntegral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ (fun s => ?_))
  exact intervalIntegral.integral_of_le hab

lemma root_cont {d t u : ℝ} (hd : 0 < d) :
    ContinuousOn (fun s : ℝ => (Real.sqrt (1 + d * (t - s)))⁻¹) (Icc u t) := by
  refine ContinuousOn.inv₀ (by fun_prop) (fun s hs => ?_)
  exact (Real.sqrt_pos.mpr (zero_lt_one.trans_le (bk_pos_time hd hs.2))).ne'

lemma env_cont {c d t p u : ℝ} (hd : 0 < d) :
    ContinuousOn (Function.uncurry (env c d t p)) (Icc u t ×ˢ univ) := by
  obtain ⟨-, hr⟩ := bk_cont (c := c) (p := p) (u := u) (t := t) hd
  have he : ContinuousOn (fun q : ℝ × ℝ =>
      -((q.2 - p - c * (q.1 - t)) ^ 2 * (1 + d * (t - q.1))⁻¹ / 8)) (Icc u t ×ˢ univ) :=
    (((show Continuous fun q : ℝ × ℝ => (q.2 - p - c * (q.1 - t)) ^ 2 by
      fun_prop).continuousOn.mul hr).div_const 8).neg
  exact Real.continuous_exp.comp_continuousOn he

/-- The integral of the tested equation. -/
lemma rate_total {W : ScalarMode} {κ u t n p V H R : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hκd : κ ≤ W.d) (hut : u ≤ t) (hn : 1 ≤ n)
    (hR : 0 < R) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hz : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.z) (v, x))
    (hk : ∀ v ∈ Icc u t, ∀ x, ContDiffAt ℝ 2 (Function.uncurry W.k) (v, x))
    (hE : ContinuousOn (Function.uncurry W.E) (Icc u t ×ˢ univ))
    (hQ : ContinuousOn (Function.uncurry W.Q) (Icc u t ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry W.f) (Icc u t ×ˢ univ))
    (hv : ∀ s ∈ Icc u t, ∀ y, |W.z s y - dy W.k s y| ≤ V)
    (hQH : ∀ s ∈ Icc u t, ∀ y, |W.Q s y| ≤ H)
    (henergy : (∫⁻ q in Icc u t ×ˢ (univ : Set ℝ), ENNReal.ofReal (W.E q.1 q.2 ^ 2)) ≤
      ENNReal.ofReal (R ^ 2))
    (hsource : (∫⁻ q in Icc u t ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (heatWeight t q.1 * |W.f q.1 q.2|)) ≤ ENNReal.ofReal R) :
    |∫ s in u..t, ∫ y in (p - n)..(p + n),
      testRate W (fun s y => bk W.c W.d t p s y * cut n p y)
      (fun s y => bks W.c W.d t p s y * cut n p y)
      (fun s y => bk₁ W.c W.d t p s y * cut n p y + bk W.c W.d t p s y * cut₁ n p y)
      (fun s y => bk₂ W.c W.d t p s y * cut n p y + bk₁ W.c W.d t p s y * cut₁ n p y +
        (bk₁ W.c W.d t p s y * cut₁ n p y + bk W.c W.d t p s y * cut₂ n p y)) s y| ≤
      6 * ((V * (4 * |W.c| + 16 * W.d) + 4 * H + 32 * R) / n *
        ((t - u) * Real.sqrt (1 + W.d * (t - u))) +
        H * (2 / κ * Real.sqrt (t - u)) + 2 * R * (2 / κ)) + (R + κ⁻¹ * R) := by
  have hd := hκ.trans_le hκd
  have hn₀ := zero_lt_one.trans_le hn
  have hab : p - n ≤ p + n := by linarith
  have hτ : 0 ≤ t - u := sub_nonneg.mpr hut
  have hF := testRate_cont hz hk hE hQ hf
    (kernel_test (c := W.c) (p := p) (u := u) (t := t) hd hn₀)
  have hpoint (s : ℝ) (hs : s ∈ Icc u t) (y : ℝ) (hy : y ∈ Icc (p - n) (p + n)) :=
    rate_point (W := W) hκ hκ₁ hκd hs.2 hn hy hR (hv s hs y) (hQH s hs y)
  set F := testRate W (fun s y => bk W.c W.d t p s y * cut n p y)
      (fun s y => bks W.c W.d t p s y * cut n p y)
      (fun s y => bk₁ W.c W.d t p s y * cut n p y + bk W.c W.d t p s y * cut₁ n p y)
      (fun s y => bk₂ W.c W.d t p s y * cut n p y + bk₁ W.c W.d t p s y * cut₁ n p y +
        (bk₁ W.c W.d t p s y * cut₁ n p y + bk W.c W.d t p s y * cut₂ n p y))
  set B := V * (4 * |W.c| + 16 * W.d) + 4 * H + 32 * R
  have hB : 0 ≤ B := by positivity
  let q : ℝ → ℝ := fun s => (Real.sqrt (1 + W.d * (t - s)))⁻¹
  have hq : ContinuousOn q (Icc u t) := root_cont hd
  have hq₀ (s : ℝ) : 0 ≤ q s := by dsimp only [q]; positivity
  let co : ℝ → ℝ := fun s => B / n + H * q s ^ 2 + 2 * R * q s ^ 4
  have hco₀ (s : ℝ) : 0 ≤ co s := by
    have := hq₀ s
    dsimp only [co]
    positivity
  have hco : ContinuousOn co (Icc u t) :=
    (continuousOn_const.add (continuousOn_const.mul (hq.pow 2))).add
      (continuousOn_const.mul (hq.pow 4))
  let g₁ : ℝ → ℝ → ℝ := fun s y => co s * env W.c W.d t p s y
  let g₂ : ℝ → ℝ → ℝ := fun s y => W.E s y ^ 2
  let g₃ : ℝ → ℝ → ℝ := fun s y => heatWeight t s * |W.f s y|
  have hfst : ∀ {k : ℝ → ℝ}, ContinuousOn k (Icc u t) →
      ContinuousOn (fun x : ℝ × ℝ => k x.1) (Icc u t ×ˢ (univ : Set ℝ)) := fun hk' =>
    hk'.comp continuous_fst.continuousOn (fun x hx => hx.1)
  have hw : ContinuousOn (heatWeight t) (Icc u t) := by
    have h := root_cont (u := u) (t := t) one_pos
    simp only [one_mul] at h
    exact h
  have hg₁ : ContinuousOn (Function.uncurry g₁) (Icc u t ×ˢ univ) :=
    (hfst hco).mul (env_cont hd)
  have hg₂ : ContinuousOn (Function.uncurry g₂) (Icc u t ×ˢ univ) := hE.pow 2
  have hg₃ : ContinuousOn (Function.uncurry g₃) (Icc u t ×ˢ univ) := (hfst hw).mul hf.abs
  have hrect {g : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry g) (Icc u t ×ˢ univ)) :
      IntegrableOn (Function.uncurry g) (Ioc u t ×ˢ Ioc (p - n) (p + n)) := by
    have := strip_integrable (p - n) (p + n) hut h
    rwa [uIoc_of_le hut, uIoc_of_le hab] at this
  have hsub : Ioc u t ×ˢ Ioc (p - n) (p + n) ⊆ Icc u t ×ˢ (univ : Set ℝ) :=
    prod_mono Ioc_subset_Icc_self (subset_univ _)
  have hi₁ := hrect hg₁
  have hi₂ := hrect hg₂
  have hi₃ := hrect hg₃
  have b₂ : (∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), Function.uncurry g₂ x) ≤ R ^ 2 :=
    integral_of_bound hsub (fun x => sq_nonneg _) hi₂ (sq_nonneg _) henergy
  have b₃ : (∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), Function.uncurry g₃ x) ≤ R :=
    integral_of_bound hsub
      (fun x => mul_nonneg (heatWeight_nonneg _ _) (abs_nonneg _)) hi₃ hR.le hsource
  have b₁ : (∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), Function.uncurry g₁ x) ≤
      6 * (B / n * ((t - u) * Real.sqrt (1 + W.d * (t - u))) +
        H * (2 / κ * Real.sqrt (t - u)) + 2 * R * (2 / κ)) := by
    rw [← iterated_eq hut hab hi₁]
    let k : ℝ → ℝ := fun s =>
      B / n * Real.sqrt (1 + W.d * (t - u)) + H * q s + 2 * R * q s ^ 3
    have hkc : ContinuousOn k (Icc u t) :=
      (continuousOn_const.add (continuousOn_const.mul hq)).add
        (continuousOn_const.mul (hq.pow 3))
    have hii {l : ℝ → ℝ} (h : ContinuousOn l (Icc u t)) :
        IntervalIntegrable l volume u t := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hut]
    have hle : (∫ s in u..t, ∫ y in (p - n)..(p + n), g₁ s y) ≤ ∫ s in u..t, 6 * k s := by
      rw [intervalIntegral.integral_of_le hut, intervalIntegral.integral_of_le hut]
      refine integral_mono_of_nonneg (ae_of_all _ (fun s => ?_))
        ((hii hkc).const_mul 6).1 ?_
      · refine intervalIntegral.integral_nonneg hab (fun y _ => ?_)
        exact mul_nonneg (hco₀ s) (Real.exp_pos _).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hr := Real.sqrt_pos.mpr (zero_lt_one.trans_le (bk_pos_time hd hs.2))
        have hmono : Real.sqrt (1 + W.d * (t - s)) ≤ Real.sqrt (1 + W.d * (t - u)) :=
          Real.sqrt_le_sqrt (by have := hs.1.le; gcongr)
        have hqs : q s * Real.sqrt (1 + W.d * (t - s)) = 1 := inv_mul_cancel₀ hr.ne'
        change (∫ y in (p - n)..(p + n), co s * env W.c W.d t p s y) ≤ 6 * k s
        rw [intervalIntegral.integral_const_mul]
        calc
          _ ≤ co s * (6 * Real.sqrt (1 + W.d * (t - s))) :=
            mul_le_mul_of_nonneg_left (env_interval hd hs.2 hab _ _) (hco₀ s)
          _ = 6 * (B / n * Real.sqrt (1 + W.d * (t - s)) +
              H * q s * (q s * Real.sqrt (1 + W.d * (t - s))) +
              2 * R * q s ^ 3 * (q s * Real.sqrt (1 + W.d * (t - s)))) := by
            dsimp only [co]
            ring
          _ ≤ 6 * k s := by
            rw [hqs, mul_one, mul_one]
            dsimp only [k]
            gcongr
    refine hle.trans ?_
    obtain ⟨w₁, w₃⟩ := width_integrals hκ hκ₁ hκd hut
    have i₁ : IntervalIntegrable (fun s => H * q s) volume u t := (hii hq).const_mul H
    have i₃ : IntervalIntegrable (fun s => 2 * R * q s ^ 3) volume u t :=
      (hii (hq.pow 3)).const_mul (2 * R)
    have i₀ : IntervalIntegrable
        (fun _ : ℝ => B / n * Real.sqrt (1 + W.d * (t - u))) volume u t :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    change (∫ s in u..t, (B / n * Real.sqrt (1 + W.d * (t - u)) + H * q s +
      2 * R * q s ^ 3)) ≤ _
    rw [intervalIntegral.integral_add (i₀.add i₁) i₃, intervalIntegral.integral_add i₀ i₁,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    refine add_le_add (add_le_add (le_of_eq (by ring)) ?_) ?_
    · exact mul_le_mul_of_nonneg_left w₁ hH
    · exact mul_le_mul_of_nonneg_left w₃ (by positivity)
  rw [iterated_eq hut hab (hrect hF)]
  have hi₂' := hi₂.div_const R
  have hi₃' := hi₃.const_mul κ⁻¹
  have hi₂₃ : IntegrableOn
      (fun x => Function.uncurry g₂ x / R + κ⁻¹ * Function.uncurry g₃ x)
      (Ioc u t ×ˢ Ioc (p - n) (p + n)) := hi₂'.add hi₃'
  calc
    _ ≤ ∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), |Function.uncurry F x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), (Function.uncurry g₁ x +
        (Function.uncurry g₂ x / R + κ⁻¹ * Function.uncurry g₃ x)) := by
      refine setIntegral_mono_on (hrect hF).abs (hi₁.add hi₂₃)
        (measurableSet_Ioc.prod measurableSet_Ioc) ?_
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact hpoint s (Ioc_subset_Icc_self hs) y (Ioc_subset_Icc_self hy)
    _ = (∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), Function.uncurry g₁ x) +
        ((∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), Function.uncurry g₂ x) / R +
          κ⁻¹ * ∫ x in Ioc u t ×ˢ Ioc (p - n) (p + n), Function.uncurry g₃ x) := by
      rw [integral_add hi₁ hi₂₃, integral_add hi₂' hi₃', integral_div,
        integral_const_mul]
    _ ≤ _ := by
      refine add_le_add b₁ (add_le_add ?_ (mul_le_mul_of_nonneg_left b₃ (by positivity)))
      rw [div_le_iff₀ hR, ← pow_two]
      exact b₂

end SupWork

end DiffusionWaves
