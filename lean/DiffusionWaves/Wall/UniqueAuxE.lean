-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.UniqueAuxD

import Mathlib.Tactic

@[expose] public section

/-! # The inequality for the weighted distance of two gases above the wall -/

namespace DiffusionWaves.WallUniq

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma uPhi_lower {r A : ℝ} (hA : 0 ≤ A) (y : Phase) : uW r y.1 * ang y.2 ^ 2 ≤ uPhi r A y := by
  unfold uPhi
  have h1 := left_nonneg y.2
  have h2 := (uW_pos 1 y.1).le
  have : 0 ≤ A * left y.2 * uW 1 y.1 := by positivity
  linarith

lemma uPhi_upper {r A : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) (y : Phase) : uPhi r A y ≤ (1 + A) * (uW r y.1 * ang y.2 ^ 2) := by
  unfold uPhi
  have h1 := left_nonneg y.2
  have h2 := (uW_pos 1 y.1).le
  have h3 := uW_mono hr y.1
  have h4 := left_le_one y.2
  have h5 : 1 ≤ ang y.2 ^ 2 := by nlinarith [one_le_ang y.2]
  have h6 : A * left y.2 * uW 1 y.1 ≤ A * (uW r y.1 * ang y.2 ^ 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc left y.2 * uW 1 y.1 ≤ 1 * uW 1 y.1 := mul_le_mul_of_nonneg_right h4 h2
      _ ≤ uW r y.1 := by rw [one_mul]; exact h3
      _ ≤ uW r y.1 * ang y.2 ^ 2 := le_mul_of_one_le_right (uW_pos r y.1).le h5
  linarith

lemma uPhi_nonneg {r A : ℝ} (hA : 0 ≤ A) (y : Phase) : 0 ≤ uPhi r A y :=
  (mul_nonneg (uW_pos r y.1).le (sq_nonneg _)).trans (uPhi_lower hA y)

lemma uPhi_measurable (r A : ℝ) : Measurable (uPhi r A) :=
  (((uW_measurable r).comp measurable_fst).mul ((measurable_ang.comp measurable_snd).pow_const 2)).add
    (((left_measurable.comp measurable_snd).const_mul A).mul ((uW_measurable 1).comp measurable_fst))

lemma uB_measurable (A : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) : Measurable (uB A f g) := by
  have h : Measurable (fun k : ℝ × Vec3 => (k.1, (((0 : ℝ), k.2) : Phase))) := by fun_prop
  exact ((hf.comp h).sub (hg.comp h)).abs.mul (((measurable_ang.comp measurable_snd).pow_const 2).add
    ((left_measurable.comp measurable_snd).const_mul A))

lemma uB_nonneg {A : ℝ} (hA : 0 ≤ A) (f g : ℝ → Phase → ℝ) (k : ℝ × Vec3) : 0 ≤ uB A f g k :=
  mul_nonneg (abs_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg hA (left_nonneg _)))

lemma hitSet_meas (t : ℝ) : MeasurableSet {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t} :=
  (measurable_snd left_meas).inter (measurable_fst measurableSet_Ioo)

lemma outSet_meas (t : ℝ) : MeasurableSet {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} :=
  (measurable_snd right_meas).inter (measurable_fst measurableSet_Ioo)

/-- The integral of the integrand at one time. -/
lemma uK_slice {p M r A s : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) (hA : 0 ≤ A) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ z, 0 ≤ f s z) (hg0 : ∀ z, 0 ≤ g s z)
    (hfb : mirrorNorm p (f s) ≤ ENNReal.ofReal M) (hgb : mirrorNorm p (g s) ≤ ENNReal.ofReal M) :
    (∫⁻ z : Phase, ‖uK r A f g s z‖ₑ) ≤ (1 + ENNReal.ofReal A) * (ENNReal.ofReal (r * Real.pi) * uKc p M) ∧
    (∫ z : Phase, uK r A f g s z) ≤ ((4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) +
      A * (6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1)) * uX r (cut f) (cut g) s + 2 * M * Real.pi * uTail p r := by
  have hF := cut_measurable hf
  have hG := cut_measurable hg
  have hFn := cut_norm hM hfb
  have hGn := cut_norm hM hgb
  obtain ⟨h1, h2⟩ := uG_lintegral (r := r) hp hM hr hF hG (cut_nonneg hf0) (cut_nonneg hg0) hFn hGn
  obtain ⟨h3, h4⟩ := uE_lintegral (r := r) hp hM hr hF hG (cut_nonneg hf0) (cut_nonneg hg0) hFn hGn
  have h5 := uG_integral (r := r) hp hM hr hF hG (cut_nonneg hf0) (cut_nonneg hg0) hFn hGn
  have h6 := uE_integral (r := r) hp hM hr hF hG (cut_nonneg hf0) (cut_nonneg hg0) hFn hGn
  constructor
  · calc (∫⁻ z : Phase, ‖uK r A f g s z‖ₑ)
        ≤ ∫⁻ z : Phase, (‖uG r (cut f) (cut g) s z‖ₑ + ENNReal.ofReal A * ‖uE (cut f) (cut g) s z‖ₑ) := by
          refine lintegral_mono fun z => ?_
          unfold uK
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_mul, Real.eNorm_eq_ofReal hA]
      _ = (∫⁻ z : Phase, ‖uG r (cut f) (cut g) s z‖ₑ) + ENNReal.ofReal A * ∫⁻ z : Phase, ‖uE (cut f) (cut g) s z‖ₑ := by
          rw [lintegral_add_left (uG_measurable_slice r s hF hG).eNorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (r * Real.pi) * uKc p M + ENNReal.ofReal A * (ENNReal.ofReal (r * Real.pi) * uKc p M) := by gcongr
      _ = _ := by ring
  · unfold uK
    rw [integral_add h1 (h3.const_mul A), integral_const_mul]
    have h7 := mul_le_mul_of_nonneg_left h6 hA
    linarith

lemma uK_measurable_slice (r A s : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) : Measurable (uK r A f g s) :=
  (uG_measurable_slice r s (cut_measurable hf) (cut_measurable hg)).add
    ((uE_measurable_slice s (cut_measurable hf) (cut_measurable hg)).const_mul A)

lemma uK_paths_measurable (r A : ℝ) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => uK r A f g q.1 (uShift q.1 q.2)) := by
  have h1 : Measurable (fun q : ℝ × Phase => (q.1, uShift q.1 q.2)) := by
    simp only [uShift_apply]; fun_prop
  exact (uK_measurable r A hf hg).comp h1

lemma uK_paths_integrable {p M r A T t : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) (hA : 0 ≤ A) {f g : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ f s z) (hg0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ g s z)
    (hfb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal M)
    (hgb : ∀ s ∈ Icc 0 T, mirrorNorm p (g s) ≤ ENNReal.ofReal M) (ht : t ∈ Icc 0 T) :
    Integrable (fun q : ℝ × Phase => uK r A f g q.1 (uShift q.1 q.2)) ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hm := uK_paths_measurable r A hf hg
  obtain ⟨B, hB⟩ : ∃ B, B = (1 + ENNReal.ofReal A) * (ENNReal.ofReal (r * Real.pi) * uKc p M) := ⟨_, rfl⟩
  have hfin : B < ⊤ := by
    rw [hB]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (uKc_lt_top hp))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [MeasureTheory.lintegral_prod _ hm.eNorm.aemeasurable]
  have hle : (∫⁻ s in Ioc 0 t, ∫⁻ z : Phase, ‖uK r A f g s (uShift s z)‖ₑ) ≤
      ∫⁻ _ in Ioc 0 t, B := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 := (uK_slice (r := r) hp hM hr hA hf hg (hf0 s hs') (hg0 s hs') (hfb s hs') (hgb s hs')).1
    rw [← hB] at h1
    have hms : Measurable (uK r A f g s) := uK_measurable_slice r A s hf hg
    have h2 : (∫⁻ z : Phase, ‖uK r A f g s (uShift s z)‖ₑ) = ∫⁻ z : Phase, ‖uK r A f g s z‖ₑ :=
      (uShift_mp s).lintegral_comp hms.eNorm
    rw [h2]
    exact h1
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hfin measure_Ioc_lt_top

/-- In a time interval what leaves the wall is at most what hits it. -/
lemma wall_time_le {p α ρ θ T t A : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A)
    (hAe : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * (maxwellian ρ 0 θ v / wallFlux ρ θ)))) ≤
      ENNReal.ofReal A) {f g : ℝ → Phase → ℝ} {f₀ g₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g g₀) (ht : t ∈ Icc 0 T) :
    (∫⁻ z : Phase, ENNReal.ofReal ({k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (-z.1 / z.2 0, z.2))) ≤
      ∫⁻ z : Phase, ENNReal.ofReal ({k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (-z.1 / z.2 0, z.2)) := by
  have hBm := uB_measurable A hf.meas hg.meas
  have hj : 0 ≤ wallFlux ρ θ := by
    refine setIntegral_nonneg right_meas fun v hv => mul_nonneg (le_of_lt hv) ?_
    unfold maxwellian; positivity
  have hm : Measurable (fun v : Vec3 => maxwellian ρ 0 θ v / wallFlux ρ θ) := by unfold maxwellian; fun_prop
  have hm0 : ∀ v : Vec3, 0 ≤ maxwellian ρ 0 θ v / wallFlux ρ θ := fun v => by
    refine div_nonneg ?_ hj
    unfold maxwellian; positivity
  rw [lintegral_wall_time (Ψ := fun k => ENNReal.ofReal ({k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) k))
      (hBm.indicator (outSet_meas t)).ennreal_ofReal,
    lintegral_wall_time (Ψ := fun k => ENNReal.ofReal ({k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) k))
      (hBm.indicator (hitSet_meas t)).ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [hf.wall, hg.wall] with s hfs hgs
  by_cases hs : s ∈ Ioo 0 t
  · have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have ha : Measurable (fun v : Vec3 => f s (0, v)) :=
      hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hb : Measurable (fun v : Vec3 => g s (0, v)) :=
      hg.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have h := wall_flux_le hα hA hm hm0 hAe ha hb (hfs hsI hs.1) (hgs hsI hs.1)
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rw [← lintegral_indicator right_meas]
      refine lintegral_congr fun v => ?_
      by_cases hv : 0 < v 0
      · rw [indicator_of_mem (show v ∈ {v : Vec3 | 0 < v 0} from hv),
          indicator_of_mem (show (s, v) ∈ {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} from ⟨hv, hs⟩),
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        have hl : left v = 0 := indicator_of_notMem (show v ∉ {v : Vec3 | v 0 < 0} from not_lt.2 hv.le) _
        unfold uB
        rw [hl]
        congr 1; dsimp only; ring
      · rw [indicator_of_notMem (show v ∉ {v : Vec3 | 0 < v 0} from hv),
          indicator_of_notMem (show (s, v) ∉ {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} from fun h => hv h.1)]
        simp
    · rw [← lintegral_indicator left_meas]
      refine lintegral_congr fun v => ?_
      by_cases hv : v 0 < 0
      · rw [indicator_of_mem (show v ∈ {v : Vec3 | v 0 < 0} from hv),
          indicator_of_mem (show (s, v) ∈ {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t} from ⟨hv, hs⟩),
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        have hl : left v = 1 := indicator_of_mem (show v ∈ {v : Vec3 | v 0 < 0} from hv) _
        unfold uB
        rw [hl]
        congr 1; dsimp only; ring
      · rw [indicator_of_notMem (show v ∉ {v : Vec3 | v 0 < 0} from hv),
          indicator_of_notMem (show (s, v) ∉ {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t} from fun h => hv h.1)]
        simp
  · refine le_trans (le_of_eq ?_) bot_le
    have h0 : ∀ v : Vec3, ENNReal.ofReal |v 0| *
        ENNReal.ofReal ({k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g) (s, v)) = 0 := fun v => by
      rw [indicator_of_notMem (show (s, v) ∉ {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} from fun h => hs h.2)]
      simp
    simp only [h0, lintegral_zero]
    rfl

/-- The weighted distance is at most the integral of its sources above the wall. -/
lemma uX_le_sources {p M α ρ θ T t r A : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hα : α ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A)
    (hAe : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * (maxwellian ρ 0 θ v / wallFlux ρ θ)))) ≤
      ENNReal.ofReal A) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g f₀)
    (hfb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal M)
    (hgb : ∀ s ∈ Icc 0 T, mirrorNorm p (g s) ≤ ENNReal.ofReal M) (ht : t ∈ Icc 0 T) :
    uX r (cut f) (cut g) t ≤ ∫ s in Ioc 0 t, ∫ z : Phase, uK r A f g s z := by
  have hF := cut_measurable hf.meas
  have hG := cut_measurable hg.meas
  have hGi := uK_paths_integrable (r := r) hp hM hr hA hf.meas hg.meas hf.nonneg hg.nonneg hfb hgb ht
  have hXi := (uX_integrable (r := r) hp hM hr hF hG (cut_norm hM (hfb t ht)) (cut_norm hM (hgb t ht))).1
  have hBm := uB_measurable A hf.meas hg.meas
  have hτm : Measurable (fun z : Phase => ((-z.1 / z.2 0, z.2) : ℝ × Vec3)) :=
    (measurable_fst.neg.div (by fun_prop)).prodMk measurable_snd
  -- the four terms
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Phase → ℝ, L₀ = fun y => |cut f t y - cut g t y| * uPhi r A y := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Phase → ℝ, H = fun z => {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g)
    (-z.1 / z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Phase → ℝ, N = fun z => {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t}.indicator (uB A f g)
    (-z.1 / z.2 0, z.2) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Phase → ℝ, I = fun z => ∫ s in Ioc 0 t, uK r A f g s (uShift s z) := ⟨_, rfl⟩
  have hbal : ∀ᵐ z : Phase ∂volume, L₀ (uShift t z) + H z = N z + I z := by
    rw [hL₀, hH, hN, hI]; exact path_balance r A hf hg ht
  have hL0 : ∀ y, 0 ≤ L₀ y := fun y => by rw [hL₀]; exact mul_nonneg (abs_nonneg _) (uPhi_nonneg hA y)
  have hH0 : ∀ z, 0 ≤ H z := fun z => by rw [hH]; exact indicator_nonneg (fun k _ => uB_nonneg hA f g k) _
  have hN0 : ∀ z, 0 ≤ N z := fun z => by rw [hN]; exact indicator_nonneg (fun k _ => uB_nonneg hA f g k) _
  have hHm : Measurable H := by rw [hH]; exact (hBm.indicator (hitSet_meas t)).comp hτm
  have hNm : Measurable N := by rw [hN]; exact (hBm.indicator (outSet_meas t)).comp hτm
  have hIi : Integrable I volume := by rw [hI]; exact hGi.integral_prod_right
  have hL₀i : Integrable L₀ volume := by
    have hm : Measurable L₀ := by
      rw [hL₀]
      exact ((measurable_curry_left hF t).sub (measurable_curry_left hG t)).abs.mul (uPhi_measurable r A)
    refine (hXi.const_mul (1 + A)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hL0 y), hL₀]
    calc |cut f t y - cut g t y| * uPhi r A y ≤ |cut f t y - cut g t y| * ((1 + A) * (uW r y.1 * ang y.2 ^ 2)) :=
          mul_le_mul_of_nonneg_left (uPhi_upper hA hr y) (abs_nonneg _)
      _ = _ := by ring
  have hLi : Integrable (fun z => L₀ (uShift t z)) volume := (uShift_mp t).integrable_comp_of_integrable hL₀i
  have hHi : Integrable H volume := by
    refine hIi.abs.mono' hHm.aestronglyMeasurable ?_
    filter_upwards [hbal] with z hz
    rw [Real.norm_of_nonneg (hH0 z)]
    by_cases hv : z.2 0 < 0
    · have h1 : N z = 0 := by
        rw [hN]
        exact indicator_of_notMem (show (-z.1 / z.2 0, z.2) ∉ {k : ℝ × Vec3 | 0 < k.2 0 ∧ k.1 ∈ Ioo 0 t} from
          fun h => absurd h.1 (not_lt.2 hv.le)) _
      have h2 := hL0 (uShift t z)
      have h3 := le_abs_self (I z)
      linarith
    · have h1 : H z = 0 := by
        rw [hH]
        exact indicator_of_notMem (show (-z.1 / z.2 0, z.2) ∉ {k : ℝ × Vec3 | k.2 0 < 0 ∧ k.1 ∈ Ioo 0 t} from
          fun h => hv h.1) _
      rw [h1]; exact abs_nonneg _
  have hwall : (∫⁻ z, ENNReal.ofReal (N z)) ≤ ∫⁻ z, ENNReal.ofReal (H z) := by
    rw [hN, hH]; exact wall_time_le hρ hθ hα hA hAe hf hg ht
  have hHfin : (∫⁻ z, ENNReal.ofReal (H z)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hHi (Eventually.of_forall hH0)]; exact ENNReal.ofReal_ne_top
  have hNi : Integrable N volume := by
    refine ⟨hNm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hN0)]
    exact lt_of_le_of_lt hwall (lt_top_iff_ne_top.2 hHfin)
  have hNH : (∫ z, N z) ≤ ∫ z, H z := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hN0) hNm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hH0) hHm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hHfin hwall
  have hsum : (∫ z, L₀ (uShift t z)) + ∫ z, H z = (∫ z, N z) + ∫ z, I z := by
    rw [← integral_add hLi hHi, ← integral_add hNi hIi]
    exact integral_congr_ae hbal
  have hXL : uX r (cut f) (cut g) t ≤ ∫ z, L₀ (uShift t z) := by
    rw [(uShift_mp t).integral_comp (uShift t).measurableEmbedding L₀]
    refine integral_mono hXi hL₀i fun y => ?_
    rw [hL₀]
    calc uW r y.1 * (ang y.2 ^ 2 * |cut f t y - cut g t y|) = |cut f t y - cut g t y| * (uW r y.1 * ang y.2 ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (uPhi_lower hA y) (abs_nonneg _)
  have hIe : (∫ z, I z) = ∫ s in Ioc 0 t, ∫ z : Phase, uK r A f g s z := by
    rw [hI, ← integral_prod_symm _ hGi, integral_prod _ hGi]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    exact (uShift_mp s).integral_comp (uShift s).measurableEmbedding (uK r A f g s)
  linarith

/-- The constant in the inequality for the weighted distance. -/
noncomputable def uC (p M A : ℝ) : ℝ := (4 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) +
  A * (6 * M * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1)

lemma uC_nonneg {p M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) : 0 ≤ uC p M A := by
  have hI : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  unfold uC; positivity

lemma wall_X_le {p M α ρ θ T t r A : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hr : 1 ≤ r) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hα : α ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A)
    (hAe : (∫⁻ v in {v : Vec3 | 0 < v 0}, ENNReal.ofReal (|v 0| * (ang v ^ 2 * (maxwellian ρ 0 θ v / wallFlux ρ θ)))) ≤
      ENNReal.ofReal A) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 T) f f₀) (hg : IsWallSolution p α ρ θ (Icc 0 T) g f₀)
    (hfb : ∀ s ∈ Icc 0 T, mirrorNorm p (f s) ≤ ENNReal.ofReal M)
    (hgb : ∀ s ∈ Icc 0 T, mirrorNorm p (g s) ≤ ENNReal.ofReal M) (ht : t ∈ Icc 0 T) :
    uX r (cut f) (cut g) t ≤ (2 * M * Real.pi * uTail p r) * T + uC p M A * ∫ s in (0 : ℝ)..t, uX r (cut f) (cut g) s := by
  have hF := cut_measurable hf.meas
  have hG := cut_measurable hg.meas
  have hGi := uK_paths_integrable (r := r) hp hM hr hA hf.meas hg.meas hf.nonneg hg.nonneg hfb hgb ht
  have he0 : 0 ≤ 2 * M * Real.pi * uTail p r := by
    have := uTail_nonneg p r
    have := Real.pi_pos
    positivity
  have hXii : IntervalIntegrable (uX r (cut f) (cut g)) volume 0 t := by
    refine uniq_ii (uX_measurable r hF hG)
      (C := (r * Real.pi) * (2 * M * ∫ v : Vec3, ang v ^ (-(p - 2)))) ht.1 fun s hs => ?_
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 := (uX_integrable (r := r) hp hM hr hF hG (cut_norm hM (hfb s hs')) (cut_norm hM (hgb s hs'))).2
    rw [abs_of_nonneg h1.1]; exact h1.2
  have hXi : Integrable (uX r (cut f) (cut g)) (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hXii
  have hci : Integrable (fun _ : ℝ => 2 * M * Real.pi * uTail p r) (volume.restrict (Ioc 0 t)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hKi : Integrable (fun s => ∫ z : Phase, uK r A f g s z) (volume.restrict (Ioc 0 t)) := by
    refine hGi.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
    exact (uShift_mp s).integral_comp (uShift s).measurableEmbedding (uK r A f g s)
  have hle : (∫ s in Ioc 0 t, ∫ z : Phase, uK r A f g s z) ≤
      ∫ s in Ioc 0 t, (uC p M A * uX r (cut f) (cut g) s + 2 * M * Real.pi * uTail p r) := by
    refine integral_mono_ae hKi ((hXi.const_mul _).add hci) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact (uK_slice (r := r) hp hM hr hA hf.meas hg.meas (hf.nonneg s hs') (hg.nonneg s hs') (hfb s hs') (hgb s hs')).2
  refine (uX_le_sources hp hM hr hρ hθ hα hA hAe hf hg hfb hgb ht).trans (hle.trans ?_)
  rw [intervalIntegral.integral_of_le ht.1, integral_add (hXi.const_mul _) hci, integral_const_mul, setIntegral_const,
    smul_eq_mul]
  have hvol : volume.real (Ioc 0 t) = t := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1]), sub_zero]
  rw [hvol]
  have h3 : t * (2 * M * Real.pi * uTail p r) ≤ T * (2 * M * Real.pi * uTail p r) :=
    mul_le_mul_of_nonneg_right ht.2 he0
  linarith

end DiffusionWaves.WallUniq
