-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateDefs

public import DiffusionWaves.Fluid.Defs

public import Mathlib

public import DiffusionWaves.Fluid.BackExistsAuxB

@[expose] public section

namespace DiffusionWaves.BackExists

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

lemma gaussian_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (gaussian a) (-(x / (2 * a)) * gaussian a x) x := by
  unfold gaussian
  have h := (((hasDerivAt_id' x).pow 2).const_mul (-(1 / (4 * a)))).exp.const_mul
    (Real.sqrt (4 * Real.pi * a))⁻¹
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma backBase_pow_bound (A : BackData) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ backStrip A,
      |(p.2 - A.y₀) ^ k * backBase A p| ≤ M * backEnv A p := by
  have hD := A.hD
  have hT := sub_pos.mpr A.hT
  have hC := backC_pos
  obtain ⟨aM, haMe⟩ : ∃ aM, aM = 1 + A.D * (A.t - A.T) := ⟨_, rfl⟩
  have haM : 0 < aM := by rw [haMe]; positivity
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = 8 * A.D / (4 * aM * (4 * aM + 8 * A.D)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθe]; positivity
  refine ⟨(1 + k.factorial / θ ^ k) * backC, by positivity, ?_⟩
  intro p hp
  obtain ⟨z, hz⟩ : ∃ z, z = p.2 - A.y₀ := ⟨_, rfl⟩
  obtain ⟨a, hae⟩ : ∃ a, a = 1 + A.D * (A.t - p.1) := ⟨_, rfl⟩
  have hr : 0 ≤ A.t - p.1 := sub_nonneg.mpr hp.1.2
  have hDr : 0 ≤ A.D * (A.t - p.1) := by positivity
  have ha1 : 1 ≤ a := by linarith
  have ha : 0 < a := by linarith
  have haa : a ≤ aM := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left hp.1.1 A.t) hD.le
    linarith
  have hpoly : |z| ^ k ≤ (1 + k.factorial / θ ^ k) * Real.exp (θ * z ^ 2) := by
    have h1 : |z| ^ k ≤ 1 + (z ^ 2) ^ k := by
      rcases le_total |z| 1 with h | h
      · have h' := pow_le_one₀ (n := k) (abs_nonneg z) h
        have h'' := pow_nonneg (sq_nonneg z) k
        linarith
      · have h' : |z| ≤ z ^ 2 := by nlinarith [sq_abs z]
        have h'' := pow_le_pow_left₀ (abs_nonneg z) h' k
        linarith
    have h2 := Real.pow_div_factorial_le_exp (θ * z ^ 2) (by positivity) k
    have hf : (0 : ℝ) < k.factorial := by positivity
    have h3 : (z ^ 2) ^ k ≤ k.factorial / θ ^ k * Real.exp (θ * z ^ 2) := by
      rw [mul_pow, div_le_iff₀ hf] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 := Real.one_le_exp (by positivity : 0 ≤ θ * z ^ 2)
    rw [add_mul, one_mul]
    linarith
  have hsq : (Real.sqrt (4 * Real.pi * a))⁻¹ ≤ backC := by
    unfold backC
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  have hexp : θ * z ^ 2 + -(1 / (4 * a)) * z ^ 2 ≤
      (A.t + 1 - p.1) / A.δ ^ 2 - z ^ 2 / (4 + 8 * A.D * (A.t + 1 - p.1)) := by
    have h0 : 0 ≤ (A.t + 1 - p.1) / A.δ ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have h1 : z ^ 2 / (4 + 8 * A.D * (A.t + 1 - p.1)) ≤ z ^ 2 / (4 * a + 8 * A.D) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [hae]
      nlinarith
    have h2 : θ ≤ 8 * A.D / (4 * a * (4 * a + 8 * A.D)) := by
      rw [hθe]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    have h3 : 8 * A.D / (4 * a * (4 * a + 8 * A.D)) =
        1 / (4 * a) - 1 / (4 * a + 8 * A.D) := by
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_right (h2.trans_eq h3) (sq_nonneg z)
    have h5 : z ^ 2 / (4 * a + 8 * A.D) = 1 / (4 * a + 8 * A.D) * z ^ 2 := by ring
    rw [h5] at h1
    linarith
  have henv : backEnv A p = Real.exp ((A.t + 1 - p.1) / A.δ ^ 2 -
      z ^ 2 / (4 + 8 * A.D * (A.t + 1 - p.1))) := by
    rw [hz]; rfl
  have hbase : backBase A p =
      (Real.sqrt (4 * Real.pi * a))⁻¹ * Real.exp (-(1 / (4 * a)) * z ^ 2) := by
    rw [hz, hae]; rfl
  rw [henv, hbase, ← hz, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (4 * Real.pi * a))⁻¹ *
      Real.exp (-(1 / (4 * a)) * z ^ 2))]
  calc
    _ ≤ ((1 + k.factorial / θ ^ k) * Real.exp (θ * z ^ 2)) *
        (backC * Real.exp (-(1 / (4 * a)) * z ^ 2)) := by gcongr
    _ = (1 + k.factorial / θ ^ k) * backC *
        Real.exp (θ * z ^ 2 + -(1 / (4 * a)) * z ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

def backMono (A : BackData) (c : ℝ → ℝ) (k : ℕ) (p : BackPoint) : ℝ :=
  c p.1 * ((p.2 - A.y₀) ^ k * backBase A p)

lemma backMono_nice (A : BackData) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc A.T A.t))
    (k : ℕ) : backNice A (backMono A c k) := by
  obtain ⟨M, hM, hb⟩ := backBase_pow_bound A k
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C| * M, by positivity, ?_, ?_⟩
  · unfold backMono
    apply ContinuousOn.mul
    · exact hc.comp continuous_fst.continuousOn (fun p hp => hp.1)
    · exact ContinuousOn.mul (by fun_prop) (backBase_continuous A)
  · intro p hp
    unfold backMono
    rw [abs_mul, mul_assoc]
    exact mul_le_mul ((hC p.1 hp.1).trans (le_abs_self C)) (hb p hp)
      (abs_nonneg _) (abs_nonneg _)

lemma backBase_hasDerivAt (A : BackData) {s : ℝ} (hs : s ∈ Icc A.T A.t) (y : ℝ) :
    HasDerivAt (fun x => backBase A (s, x))
      (-((y - A.y₀) / (2 * (1 + A.D * (A.t - s)))) * backBase A (s, y)) y := by
  have hD := A.hD
  have hr : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
  have ha : 0 < 1 + A.D * (A.t - s) := by positivity
  have h := (gaussian_deriv ha (y - A.y₀)).comp y ((hasDerivAt_id' y).sub_const A.y₀)
  exact h.congr_deriv (mul_one _)

lemma backMono_hasDerivAt (A : BackData) (c : ℝ → ℝ) (k : ℕ)
    {p : BackPoint} (hp : p ∈ backStrip A) :
    HasDerivAt (fun x => backMono A c k (p.1, x))
      ((backMono A (fun s => c s * k) (k - 1) +
        backMono A (fun s => -(c s / (2 * (1 + A.D * (A.t - s))))) (k + 1)) p) p.2 := by
  have h := ((((hasDerivAt_id' p.2).sub_const A.y₀).pow k).mul
    (backBase_hasDerivAt A hp.1 p.2)).const_mul (c p.1)
  refine HasDerivAt.congr_deriv (f := fun x => backMono A c k (p.1, x)) h ?_
  simp only [backMono, Pi.add_apply, Pi.pow_apply, mul_one]
  ring

lemma backMono_jet (A : BackData) (n : ℕ) :
    ∀ (c : ℝ → ℝ), ContinuousOn c (Icc A.T A.t) → ∀ k, backJet A n (backMono A c k) := by
  induction n with
  | zero => intro c hc k; exact backMono_nice A hc k
  | succ n ih =>
    intro c hc k
    refine ⟨backMono_nice A hc k,
      fun p hp => (backMono_hasDerivAt A c k hp).differentiableAt, ?_⟩
    apply backJet_congr (fun p hp => (backMono_hasDerivAt A c k hp).deriv)
    apply backJet_add
    · exact ih _ (hc.mul continuousOn_const) _
    · apply ih
      apply ContinuousOn.neg
      apply hc.div (by fun_prop)
      intro s hs
      have hD := A.hD
      have hr : 0 ≤ A.t - s := sub_nonneg.mpr hs.2
      positivity

lemma backBase_all_jets (A : BackData) (n : ℕ) :
    backJet A n (backBase A) := by
  apply backJet_congr _ (backMono_jet A n (fun _ => 1) continuousOn_const 0)
  intro p _
  simp [backMono]

lemma backSum_all_jets (A : BackData)
    (ha : backMultiplier A A.b) (n : ℕ) :
    backJet A n (backSum A) := by
  apply back_fixed_jet ha n ⟨_, backSum_est A⟩ (backBase_all_jets A n)
  intro p hp
  exact backSum_mild A p hp.1

lemma backSum_deriv_decay (A : BackData)
    (ha : backMultiplier A A.b) :
    ∃ C : ℝ, ∀ s ∈ Icc A.T A.t, ∀ y,
      |dy (backSolution A) s y| + |(dy^[2] (backSolution A)) s y| ≤
        C * Real.exp (-|y|) := by
  have hj := backSum_all_jets A ha 2
  obtain ⟨M, hM⟩ := hj.2.2.1
  obtain ⟨N, hN⟩ := hj.2.2.2.2
  obtain ⟨C, _, hc⟩ := backEnv_decay A
  refine ⟨(M + N) * C, ?_⟩
  intro s hs y
  have hp : (s, y) ∈ backStrip A := ⟨hs, mem_univ _⟩
  change |backY (backSum A) (s, y)| +
    |backY (backY (backSum A)) (s, y)| ≤ _
  apply (add_le_add (hM.bound _ hp) (hN.bound _ hp)).trans
  rw [← add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc _ hp) (add_nonneg hM.nonneg hN.nonneg)

end

end DiffusionWaves.BackExists
