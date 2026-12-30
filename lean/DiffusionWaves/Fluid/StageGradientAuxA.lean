-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StagePart1

public import DiffusionWaves.Fluid.SupRate

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

/- Functions that are bounded and square integrable, uniformly in the time. -/

structure Bd (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ s ∈ K, Measurable (f s)
  bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K, ∀ y, |f s y| ≤ M

structure Env (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ s ∈ K, Measurable (f s)
  bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K, ∀ y, |f s y| ≤ M
  maj : ∃ A : ℝ → ℝ, Integrable A volume ∧ ∀ s ∈ K, ∀ y, f s y ^ 2 ≤ A y

variable {K : Set ℝ} {f g h : ℝ → ℝ → ℝ}

lemma Env.bd (hf : Env K f) : Bd K f := ⟨hf.meas, hf.bdd⟩

lemma Bd.const (K : Set ℝ) (c : ℝ) : Bd K (fun _ _ => c) :=
  ⟨fun _ _ => measurable_const, |c|, abs_nonneg _, fun _ _ _ => le_rfl⟩

lemma Bd.add (hf : Bd K f) (hg : Bd K g) : Bd K (fun s y => f s y + g s y) := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  obtain ⟨N, hN, hn⟩ := hg.bdd
  exact ⟨fun s hs => (hf.meas s hs).add (hg.meas s hs), M + N, add_nonneg hM hN,
    fun s hs y => (abs_add_le _ _).trans (add_le_add (hm s hs y) (hn s hs y))⟩

lemma Bd.mul (hf : Bd K f) (hg : Bd K g) : Bd K (fun s y => f s y * g s y) := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  obtain ⟨N, hN, hn⟩ := hg.bdd
  refine ⟨fun s hs => (hf.meas s hs).mul (hg.meas s hs), M * N, mul_nonneg hM hN, ?_⟩
  intro s hs y
  rw [abs_mul]
  exact mul_le_mul (hm s hs y) (hn s hs y) (abs_nonneg _) hM

lemma Bd.smul (hf : Bd K f) (c : ℝ) : Bd K (fun s y => c * f s y) :=
  (Bd.const K c).mul hf

lemma Bd.pow (hf : Bd K f) (j : ℕ) : Bd K (fun s y => f s y ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using Bd.const K 1
  | succ j ih => simpa only [pow_succ] using ih.mul hf

lemma Env.bmul (hf : Bd K f) (hg : Env K g) : Env K (fun s y => f s y * g s y) := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  obtain ⟨A, hA, ha⟩ := hg.maj
  refine ⟨(hf.mul hg.bd).meas, (hf.mul hg.bd).bdd, fun y => M ^ 2 * A y, hA.const_mul _, ?_⟩
  intro s hs y
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hm s hs y) 2
  rw [sq_abs] at h₁
  rw [mul_pow]
  exact mul_le_mul h₁ (ha s hs y) (sq_nonneg _) (sq_nonneg _)

lemma Env.mul (hf : Env K f) (hg : Env K g) : Env K (fun s y => f s y * g s y) :=
  Env.bmul hf.bd hg

lemma Env.mulb (hf : Env K f) (hg : Bd K g) : Env K (fun s y => f s y * g s y) := by
  have h := Env.bmul hg hf
  simpa only [mul_comm] using h

lemma Env.smul (hf : Env K f) (c : ℝ) : Env K (fun s y => c * f s y) :=
  Env.bmul (Bd.const K c) hf

lemma Env.add (hf : Env K f) (hg : Env K g) : Env K (fun s y => f s y + g s y) := by
  obtain ⟨A, hA, ha⟩ := hf.maj
  obtain ⟨B, hB, hb⟩ := hg.maj
  refine ⟨(hf.bd.add hg.bd).meas, (hf.bd.add hg.bd).bdd,
    fun y => 2 * (A y + B y), (hA.add hB).const_mul 2, ?_⟩
  intro s hs y
  nlinarith only [ha s hs y, hb s hs y, sq_nonneg (f s y - g s y)]

lemma Env.abs (hf : Env K f) : Env K (fun s y => |f s y|) := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  obtain ⟨A, hA, ha⟩ := hf.maj
  refine ⟨fun s hs => (hf.meas s hs).abs, ⟨M, hM, ?_⟩, A, hA, ?_⟩
  · intro s hs y
    rw [abs_abs]
    exact hm s hs y
  · intro s hs y
    rw [sq_abs]
    exact ha s hs y

lemma Env.mono {K' : Set ℝ} (hf : Env K f) (h : K' ⊆ K) : Env K' f := by
  obtain ⟨M, hM, hm⟩ := hf.bdd
  obtain ⟨A, hA, ha⟩ := hf.maj
  exact ⟨fun s hs => hf.meas s (h hs), ⟨M, hM, fun s hs => hm s (h hs)⟩,
    A, hA, fun s hs => ha s (h hs)⟩

lemma Env.of_le (hg : Env K g) (hm : ∀ s ∈ K, Measurable (f s))
    (hle : ∀ s ∈ K, ∀ y, |f s y| ≤ |g s y|) : Env K f := by
  obtain ⟨M, hM, hb⟩ := hg.bdd
  obtain ⟨A, hA, ha⟩ := hg.maj
  refine ⟨hm, ⟨M, hM, fun s hs y => (hle s hs y).trans (hb s hs y)⟩, A, hA, ?_⟩
  intro s hs y
  exact (sq_le_sq.mpr (hle s hs y)).trans (ha s hs y)

lemma Env.congr (hg : Env K g) (h : ∀ s ∈ K, ∀ y, f s y = g s y) : Env K f := by
  refine hg.of_le ?_ (fun s hs y => by rw [h s hs y])
  intro s hs
  have he : f s = g s := funext (h s hs)
  rw [he]
  exact hg.meas s hs

/-- The product of two such functions has an integrable majorant. -/
lemma Env.pair (hf : Env K f) (hg : Env K g) :
    ∃ A : ℝ → ℝ, Integrable A volume ∧ ∀ s ∈ K, ∀ y, |f s y * g s y| ≤ A y := by
  obtain ⟨A, hA, ha⟩ := hf.maj
  obtain ⟨B, hB, hb⟩ := hg.maj
  refine ⟨fun y => A y + B y, hA.add hB, ?_⟩
  intro s hs y
  rw [abs_mul]
  have h := sq_nonneg (|f s y| - |g s y|)
  have h' := sq_nonneg (|f s y| + |g s y|)
  nlinarith only [h, h', sq_abs (f s y), sq_abs (g s y), ha s hs y, hb s hs y]

lemma Env.integrable_mul (hf : Env K f) (hg : Env K g) {s : ℝ} (hs : s ∈ K) :
    Integrable (fun y => f s y * g s y) volume := by
  obtain ⟨A, hA, ha⟩ := hf.pair hg
  refine hA.mono' ((hf.meas s hs).mul (hg.meas s hs)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => ha s hs y

/- The same with the derivative in the time. -/

structure Nice (K : Set ℝ) (f f' : ℝ → ℝ → ℝ) : Prop where
  der : ∀ s ∈ K, ∀ y, HasDerivAt (fun r => f r y) (f' s y) s
  env : Env K f
  envt : Env K f'

variable {f' g' : ℝ → ℝ → ℝ}

lemma Nice.add (hf : Nice K f f') (hg : Nice K g g') :
    Nice K (fun s y => f s y + g s y) (fun s y => f' s y + g' s y) :=
  ⟨fun s hs y => (hf.der s hs y).add (hg.der s hs y), hf.env.add hg.env, hf.envt.add hg.envt⟩

lemma Nice.smul (hf : Nice K f f') (c : ℝ) :
    Nice K (fun s y => c * f s y) (fun s y => c * f' s y) :=
  ⟨fun s hs y => (hf.der s hs y).const_mul c, hf.env.smul c, hf.envt.smul c⟩

lemma Nice.mul (hf : Nice K f f') (hg : Nice K g g') :
    Nice K (fun s y => f s y * g s y) (fun s y => f' s y * g s y + f s y * g' s y) :=
  ⟨fun s hs y => (hf.der s hs y).mul (hg.der s hs y), hf.env.mul hg.env,
    (hf.envt.mul hg.env).add (hf.env.mul hg.envt)⟩

lemma Nice.pow (hf : Nice K f f') (j : ℕ) :
    Nice K (fun s y => f s y ^ (j + 1)) (fun s y => ((j : ℝ) + 1) * f s y ^ j * f' s y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y
    have h := (hf.der s hs y).fun_pow (j + 1)
    simpa using h
  · have h := Env.bmul (hf.env.bd.pow j) hf.env
    simpa only [pow_succ] using h
  · exact Env.bmul ((hf.env.bd.pow j).smul _) hf.envt

lemma Nice.congr (hf : Nice K f f') (h : ∀ s ∈ K, ∀ y, g' s y = f' s y) : Nice K f g' :=
  ⟨fun s hs y => (h s hs y) ▸ hf.der s hs y, hf.env, hf.envt.congr h⟩

lemma Nice.eq_dt (hf : Nice K f f') {s : ℝ} (hs : s ∈ K) (y : ℝ) : dt f s y = f' s y :=
  (hf.der s hs y).deriv

lemma Nice.mono {K' : Set ℝ} (hf : Nice K f f') (h : K' ⊆ K) : Nice K' f f' :=
  ⟨fun s hs => hf.der s (h hs), hf.env.mono h, hf.envt.mono h⟩

/-- A majorant in the space for all times of an interval. -/
lemma env_of_smooth {J : Set ℝ} (hJ : IsOpen J) (hf : MeetSmooth J f) {a b : ℝ}
    (hK : Icc a b ⊆ J)
    (h₀ : ∃ C : ℝ, ∀ t ∈ Icc a b, Integrable (fun y => f t y ^ 2) volume ∧ sq f t ≤ C)
    (h₁ : ∃ C : ℝ, ∀ t ∈ Icc a b, Integrable (fun y => dt f t y ^ 2) volume ∧ sq (dt f) t ≤ C)
    (h₂ : ∃ C : ℝ, ∀ t ∈ Icc a b, Integrable (fun y => dy f t y ^ 2) volume ∧ sq (dy f) t ≤ C) :
    Env (Icc a b) f := by
  have hc := hf.cont hK
  have hct := (hf.time hJ).cont hK
  have hcy := (hf.space hJ).cont hK
  refine ⟨fun s hs => (hc.slice hs).measurable, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h₀
    obtain ⟨D, hD⟩ := h₂
    refine ⟨2 * |C| + |D| + 1, by positivity, ?_⟩
    intro s hs y
    have h := meet_sobolev (hf.diff_y (hK hs)) (hcy.slice hs) (hC s hs).1 (hD s hs).1 y
    have hc' : (∫ x, f s x ^ 2) ≤ |C| := (hC s hs).2.trans (le_abs_self _)
    have hd' : (∫ x, deriv (f s) x ^ 2) ≤ |D| := (hD s hs).2.trans (le_abs_self _)
    have hq := sq_nonneg (|f s y| - 1)
    have hq' := sq_abs (f s y)
    nlinarith only [h, hc', hd', hq, hq', abs_nonneg C, abs_nonneg D]
  · let G : ℝ → ℝ → ℝ := fun s y => f s y ^ 2 + dt f s y ^ 2
    have hG₀ : ∀ s y, 0 ≤ G s y := fun s y => by positivity
    have hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) := by
      rintro ⟨s, y⟩ hs
      exact (((hc s hs.1 y).pow 2).add ((hct s hs.1 y).pow 2)).continuousWithinAt
    obtain ⟨C, hC⟩ := h₀
    obtain ⟨D, hD⟩ := h₁
    have hm : AEStronglyMeasurable (Function.uncurry G)
        (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure ℝ)) := by
      rw [← strip_measure]
      exact hGc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have hGi : Integrable (Function.uncurry G)
        (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure ℝ)) := by
      rw [integrable_prod_iff hm]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hC s hs).1.add (hD s hs).1
      · have hi : IntegrableOn (fun _ : ℝ => C + D) (Icc a b) volume :=
          continuousOn_const.integrableOn_compact isCompact_Icc
        refine hi.mono' hm.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have he : (∫ y, ‖Function.uncurry G (s, y)‖) = sq f s + sq (dt f) s := by
          unfold sq
          rw [← integral_add (hC s hs).1 (hD s hs).1]
          apply integral_congr_ae
          filter_upwards with y
          change ‖G s y‖ = _
          rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ s y)]
        rw [he, Real.norm_eq_abs, abs_of_nonneg]
        · exact add_le_add (hC s hs).2 (hD s hs).2
        · exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
            (integral_nonneg fun _ => sq_nonneg _)
    by_cases hab : a ≤ b
    swap
    · exact ⟨fun _ => 0, integrable_zero _ _ _, fun s hs => absurd (hs.1.trans hs.2) hab⟩
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    refine ⟨fun y => f a y ^ 2 + ∫ s in Icc a b, G s y,
      (hC a ha).1.add hGi.integral_prod_right, ?_⟩
    intro t ht y
    have hsl : ContinuousOn (fun s => G s y) (Icc a b) := by
      have hemb : ContinuousOn (fun s : ℝ => (s, y)) (Icc a b) := by fun_prop
      exact hGc.comp hemb (fun s hs => ⟨hs, mem_univ _⟩)
    have hsi : IntegrableOn (fun s => G s y) (Icc a b) volume :=
      hsl.integrableOn_compact isCompact_Icc
    let H : ℝ → ℝ := fun s => dt f s y * f s y + f s y * dt f s y
    have hHc : ContinuousOn H (uIcc a t) := by
      rw [uIcc_of_le ht.1]
      intro s hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hemb : ContinuousAt (fun s : ℝ => (s, y)) s := by fun_prop
      have e₁ : ContinuousAt (fun s => f s y) s := ContinuousAt.comp (f := fun s : ℝ => (s, y)) (hc s hs' y) hemb
      have e₂ : ContinuousAt (fun s => dt f s y) s := ContinuousAt.comp (f := fun s : ℝ => (s, y)) (hct s hs' y) hemb
      exact ((e₂.mul e₁).add (e₁.mul e₂)).continuousWithinAt
    have hft : (∫ s in a..t, H s) = f t y * f t y - f a y * f a y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f s y * f s y) ?_
        hHc.intervalIntegrable
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hd : HasDerivAt (fun s => f s y) (dt f s y) s := (hf.diff_t (hK hs') y).hasDerivAt
      exact hd.mul hd
    have hle : (∫ s in a..t, H s) ≤ ∫ s in Icc a b, G s y := by
      rw [intervalIntegral.integral_of_le ht.1]
      calc
        _ ≤ ∫ s in Ioc a t, G s y := by
          apply setIntegral_mono
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hHc.intervalIntegrable
          · exact hsi.mono_set (fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩)
          · intro s
            change dt f s y * f s y + f s y * dt f s y ≤ f s y ^ 2 + dt f s y ^ 2
            nlinarith only [sq_nonneg (f s y - dt f s y)]
        _ ≤ _ := setIntegral_mono_set hsi (Eventually.of_forall fun s => hG₀ s y)
          (Eventually.of_forall fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩)
    change f t y ^ 2 ≤ f a y ^ 2 + ∫ s in Icc a b, G s y
    nlinarith only [hft, hle]

lemma tame_nice {J : Set ℝ} (hJ : IsOpen J) (hf : Tame J f) {a b : ℝ}
    (hK : Icc a b ⊆ J) (j : ℕ) :
    Nice (Icc a b) (dy^[j] f) (dt (dy^[j] f)) := by
  have hs := hf.meet_smooth hJ
  have hsj := hs.iter_space hJ j
  have hb : ∀ m i, ∃ C : ℝ, ∀ t ∈ Icc a b,
      Integrable (fun y => (dt^[m] (dy^[i] f)) t y ^ 2) volume ∧
        sq (dt^[m] (dy^[i] f)) t ≤ C := fun m i => hf.2 m i _ hK isCompact_Icc
  have hd : ∀ t ∈ Icc a b, ∀ y, dy (dt (dy^[j] f)) t y = dt (dy^[j + 1] f) t y := by
    intro t ht y
    rw [← hsj.commute hJ (hK ht) y, Function.iterate_succ_apply']
  refine ⟨fun s hs' y => (hsj.diff_t (hK hs') y).hasDerivAt, ?_, ?_⟩
  · refine env_of_smooth hJ hsj hK (hb 0 j) (hb 1 j) ?_
    have h := hb 0 (j + 1)
    simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using h
  · refine env_of_smooth hJ (hsj.time hJ) hK (hb 1 j) (hb 2 j) ?_
    obtain ⟨C, hC⟩ := hb 1 (j + 1)
    refine ⟨C, fun t ht => ?_⟩
    have he : (fun y => dy (dt (dy^[j] f)) t y ^ 2) = fun y => dt (dy^[j + 1] f) t y ^ 2 := by
      funext y
      rw [hd t ht y]
    unfold sq
    rw [he]
    exact hC t ht

/-- The derivative in the time of an integral of three factors. -/
lemma deriv_triple {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hf : Nice J f f') (hg : Nice J g g') {W W' : ℝ → ℝ → ℝ}
    (hW : Bd J W) (hW' : Bd J W')
    (hd : ∀ s ∈ J, ∀ y, HasDerivAt (fun r => W r y) (W' s y) s) :
    Integrable (fun y => (f' t y * W t y + f t y * W' t y) * g t y +
      f t y * W t y * g' t y) volume ∧
    HasDerivAt (fun s => ∫ y, f s y * W s y * g s y)
      (∫ y, ((f' t y * W t y + f t y * W' t y) * g t y + f t y * W t y * g' t y)) t := by
  have e₁ := (hf.envt.mulb hW).add (hf.env.mulb hW')
  have e₂ := hf.env.mulb hW
  obtain ⟨A, hA, ha⟩ := e₁.pair hg.env
  obtain ⟨B, hB, hb⟩ := e₂.pair hg.envt
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => f s y * W s y * g s y)
    (F' := fun s y => (f' s y * W s y + f s y * W' s y) * g s y + f s y * W s y * g' s y)
    (bound := fun y => A y + B y) (hJ.mem_nhds ht) ?_ (e₂.integrable_mul hg.env ht) ?_ ?_
    (hA.add hB) ?_
  · filter_upwards [hJ.mem_nhds ht] with s hs
    exact (e₂.integrable_mul hg.env hs).aestronglyMeasurable
  · exact ((e₁.integrable_mul hg.env ht).add
      (e₂.integrable_mul hg.envt ht)).aestronglyMeasurable
  · filter_upwards with y s hs
    exact (abs_add_le _ _).trans (add_le_add (ha s hs y) (hb s hs y))
  · filter_upwards with y s hs
    exact ((hf.der s hs y).mul (hd s hs y)).mul (hg.der s hs y)

/-- The derivative in the time of the integral of a square over a fixed set. -/
lemma deriv_set_sq {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hf : Nice J f f') (E : Set ℝ) :
    HasDerivAt (fun s => ∫ x in E, f s x ^ 2) (∫ x in E, 2 * f t x * f' t x) t := by
  obtain ⟨A, hA, ha⟩ := (hf.env.smul 2).pair hf.envt
  have hi : ∀ s ∈ J, Integrable (fun x => f s x ^ 2) volume := by
    intro s hs
    simpa only [pow_two] using hf.env.integrable_mul hf.env hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => f s x ^ 2) (F' := fun s x => 2 * f s x * f' s x)
    (bound := A) (hJ.mem_nhds ht) ?_ (hi t ht).integrableOn ?_ ?_ hA.integrableOn ?_).2
  · filter_upwards [hJ.mem_nhds ht] with s hs
    exact (hi s hs).integrableOn.aestronglyMeasurable
  · exact ((hf.env.smul 2).integrable_mul hf.envt ht).integrableOn.aestronglyMeasurable
  · filter_upwards with x s hs
    exact ha s hs x
  · filter_upwards with x s hs
    have h := (hf.der s hs x).fun_pow 2
    simpa using h

/-- The primitives from both sides. -/
lemma primitive_left {v : ℝ → ℝ} (hv : Continuous v) (hi : Integrable v volume) (y : ℝ) :
    HasDerivAt (fun z => ∫ x in Iic z, v x) (v y) y := by
  have he : (fun z => ∫ x in Iic z, v x) =
      fun z => (∫ x in Iic (0 : ℝ), v x) + ∫ x in (0 : ℝ)..z, v x := by
    funext z
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [he]
  exact (hv.integral_hasStrictDerivAt 0 y).hasDerivAt.const_add _

lemma primitive_right {v : ℝ → ℝ} (hv : Continuous v) (hi : Integrable v volume) (y : ℝ) :
    HasDerivAt (fun z => ∫ x in Ici z, v x) (-v y) y := by
  have he : (fun z => ∫ x in Ici z, v x) =
      fun z => (∫ x, v x) - ∫ x in Iic z, v x := by
    funext z
    have h := intervalIntegral.integral_Iic_add_Ioi (b := z) hi.integrableOn hi.integrableOn
    rw [integral_Ici_eq_integral_Ioi]
    linarith only [h]
  rw [he]
  exact (primitive_left hv hi y).const_sub _

end StageWork

end DiffusionWaves
