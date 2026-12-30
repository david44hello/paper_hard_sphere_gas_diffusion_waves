-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Growth
public import DiffusionWaves.Wall.UniformBound
public import DiffusionWaves.Wall.Global

import DiffusionWaves.Cited

import DiffusionWaves.Wall.CloseMeanAuxLimit

import DiffusionWaves.Wall.CloseMeanAuxSplit

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Little entropy production means that the gas above the wall is close to `M`,** uniformly for all data of a class and for all `α`. First in the
mean on bounded intervals, then in the norm of the solution. -/
theorem wall_close_mean {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {P h L ε : ℝ} (hP : 0 < P) (hh : 0 ≤ h) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ t ≥ Λ, wallProd f (t - Λ) t ≤ ENNReal.ofReal δ → ∀ x₀ ≥ (0 : ℝ),
        (∫⁻ z in Ioo x₀ (x₀ + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |f t z - eqGas ρ 0 θ z|)) ≤ ENNReal.ofReal ε := by
  classical
  -- the bounds for the norm and the entropy
  obtain ⟨C', hC', _, _, hbound⟩ := wall_bound hp hρ hθ hh
  obtain ⟨W, hWd⟩ : ∃ W, W = C' * max 1 P := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWd]; have := le_max_left 1 P; positivity
  have hW : ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W := by
    intro α f f₀ hα hf t ht
    refine ((hbound α P f f₀ hα hf).1 t ht).trans ?_
    rw [hWd, ENNReal.ofReal_mul (zero_le_one.trans hC')]
    refine mul_le_mul_right (max_le ?_ (hf.norm.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))) _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hent : ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 → InClass p α ρ θ P h (Ici 0) f f₀ →
      ∀ t ≥ 0, mirrorEnt (f t) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := fun α f f₀ hα hf t ht =>
    wall_entropy_le hp hρ hθ hα ⟨hf.sol.restrict Icc_subset_Ici_self, hf.norm, hf.ent⟩ t ⟨ht, le_rfl⟩
  obtain ⟨CM, hCM, hMC⟩ := GoodTimesAux.core_M_bound p ρ θ 0 (by linarith) hρ hθ
  obtain ⟨A, hA⟩ : ∃ A, A = W + CM := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  -- the choice of `R` and of the length of the boxes
  obtain ⟨R, hR1, htail⟩ := GoodTimesAux.tail_slab hp hA0 L (by linarith) (show (0 : ℝ) < ε / 4 by positivity)
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ v : Vec3, ang v ^ (-4 : ℝ) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  obtain ⟨l, hl, hl1, hlR⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l * R * (A * J) ≤ ε / 4 := by
    have h1 : 0 < R * (A * J) + 1 := by positivity
    refine ⟨min 1 (ε / 4 / (R * (A * J) + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h2 : min 1 (ε / 4 / (R * (A * J) + 1)) * (R * (A * J) + 1) ≤ ε / 4 := by
      rw [← le_div_iff₀ h1]; exact min_le_right _ _
    have h3 : 0 ≤ min 1 (ε / 4 / (R * (A * J) + 1)) := le_min zero_le_one (by positivity)
    nlinarith
  -- a sequence of counterexamples
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), α ∈ Icc (0 : ℝ) 1 ∧ InClass p α ρ θ P h (Ici 0) f f₀ ∧ ∃ t ≥ (1 : ℝ),
      wallProd f (t - 1) t ≤ ENNReal.ofReal (1 / ((n : ℝ) + 2)) ∧ ∃ x₀ ≥ (0 : ℝ), ENNReal.ofReal ε <
        ∫⁻ z in Ioo x₀ (x₀ + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |f t z - eqGas ρ 0 θ z|) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨α, f, f₀, h1, h2, t, h3, h4, x₀, h5, h6⟩ := hcon 1 le_rfl (1 / ((n : ℝ) + 2))
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    exact ⟨α, f, f₀, h1, h2, t, h3, h4, x₀, h5, h6⟩
  choose α f f₀ hα hf τ hτ hD x₀ hx₀ hbad using hseq
  have hD0 : Tendsto (fun n => wallProd (f n) (τ n - 1) (τ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      simp only [one_div]
      exact h2.inv_tendsto_atTop
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) hD
  have hg := CloseMean.cut_seq hp hρ hθ hh hl1 hl hW0 hα hf hτ hx₀ (fun n => hW _ _ _ (hα n) (hf n)) hD0
  obtain ⟨φ, -, hconv⟩ := CloseMean.half_limit cited hp hW0 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hg hρ hθ
    (fun n t ht => CloseMean.cut_ent (hf n).sol hl1 hl (hτ n) (hx₀ n) (hent _ _ _ (hα n) (hf n)) ht)
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.mp (hconv R (L / l) hR0 (by positivity))) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.mpr (by positivity))).exists
  -- the three parts of the integral
  obtain ⟨n, hn⟩ : ∃ n, n = φ k := ⟨_, rfl⟩
  rw [← hn] at hk
  have hτ0 : 0 ≤ τ n := zero_le_one.trans (hτ n)
  let d : Phase → ℝ := fun z => if 0 < z.1 then f n (τ n) z - eqGas ρ 0 θ z else 0
  have hd : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d z| ≤ A := by
    filter_upwards [norm_ae hW0 (hW _ _ _ (hα n) (hf n) (τ n) hτ0)] with z hz
    by_cases hx : 0 < z.1
    · have h1 : d z = f n (τ n) z - eqGas ρ 0 θ z := if_pos hx
      rw [h1, hA]
      exact GoodTimesAux.core_difference_bound z.2 (hz hx) (hMC z.2)
    · have h1 : d z = 0 := if_neg hx
      rw [h1, abs_zero, mul_zero]
      exact hA0
  have hdx : ∀ᵐ z : Phase ∂volume, x₀ n ≤ z.1 → d z = f n (τ n) z - eqGas ρ 0 θ z := by
    have h1 : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 := by
      have h2 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae h2
    filter_upwards [h1] with z hz hxz
    exact if_pos (lt_of_le_of_ne ((hx₀ n).trans hxz) hz.symm)
  refine absurd (hbad n) (not_lt.mpr ?_)
  refine (CloseMean.three_parts (x₀ n) L R (x₀ n + l * R) _).trans ?_
  have p1 : (∫⁻ z in Ioc (x₀ n) (x₀ n + l * R) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |f n (τ n) z - eqGas ρ 0 θ z|)) ≤
      ENNReal.ofReal (ε / 4) := by
    have hlR0 : 0 ≤ l * R := mul_nonneg hl.le hR0
    refine le_trans (le_of_eq (setLIntegral_congr_fun_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_))
      ((CloseMean.short_part hp hA0 (show x₀ n ≤ x₀ n + l * R by linarith) hd).trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hdx] with z hz hzS
      rw [hz hzS.1.1.le]
    · rw [← hJ, add_sub_cancel_left]; exact hlR
  have p2 : (∫⁻ z in Icc (x₀ n) (x₀ n + L) ×ˢ {v : Vec3 | R < ‖v‖}, ENNReal.ofReal (ang z.2 ^ 2 * |f n (τ n) z - eqGas ρ 0 θ z|)) ≤
      ENNReal.ofReal (ε / 4) := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun_ae (measurableSet_Icc.prod (measurableSet_lt measurable_const measurable_norm)) ?_))
      (htail (x₀ n) (x₀ n + L) (by linarith) d hd)
    filter_upwards [hdx] with z hz hzS
    rw [hz hzS.1.1]
  have p3 := (CloseMean.main_part (x₀ := x₀ n) (hf n).sol hl1 hl (hτ n) (L := L) hR0).trans hk
  refine (add_le_add (add_le_add p1 p2) p3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end DiffusionWaves
