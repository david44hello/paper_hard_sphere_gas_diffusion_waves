-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.Normalized

public import DiffusionWaves.Line.ScaleDefs
public import DiffusionWaves.Line.ScaleGas
public import DiffusionWaves.Line.ScaleSolution
public import DiffusionWaves.Line.ScaleNorm
public import DiffusionWaves.Line.ScaleEntropy

public import DiffusionWaves.Line.Shift

public import DiffusionWaves.Line.Theorem11

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def rateBlock (d : ℝ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal t * d t ^ 4

private lemma rateBlock_le (d : ℝ → ℝ≥0∞) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1))) :
    ENNReal.ofReal t * d t ^ 4 ≤ rateBlock d k := by
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

private lemma rate_cover {t : ℝ} (ht : 1 ≤ t) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ t ∧ t < 2 ^ (k + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact (hn.not_ge ht).elim
  | succ n ih =>
    rcases lt_or_ge t ((2 : ℝ) ^ n) with h | h
    · exact ih h
    · exact ⟨n, h, hn⟩

private lemma rate_ae (p : ℝ) (g : Phase → ℝ) :
    ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
  unfold phaseNorm
  exact ae_le_essSup (μ := volume) (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))

lemma rate_norm_congr (p : ℝ) {g g' : Phase → ℝ} (hg : g =ᵐ[volume] g') :
    phaseNorm p g = phaseNorm p g' := by
  unfold phaseNorm
  apply essSup_congr_ae
  filter_upwards [hg] with z hz
  simp only [hz]

lemma rate_ent_congr {g g' : Phase → ℝ} (hg : g =ᵐ[volume] g') (M : Phase → ℝ) :
    relEnt g M = relEnt g' M := by
  unfold relEnt
  apply lintegral_congr_ae
  filter_upwards [hg] with z hz
  simp only [hz]

private lemma rate_norm_triangle (p : ℝ) (g g' M : Phase → ℝ) :
    phaseNorm p (fun z => g z - M z) ≤
      phaseNorm p g + phaseNorm p g' + phaseNorm p (fun z => g' z - M z) := by
  unfold phaseNorm at *
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [rate_ae p g, rate_ae p g', rate_ae p (fun z => g' z - M z)]
    with z hg hg' hM
  have htri : |g z - M z| ≤ |g z| + |g' z| + |g' z - M z| := by
    refine (abs_sub_le (g z) (g' z) (M z)).trans (add_le_add ?_ le_rfl)
    simpa using abs_sub_le (g z) 0 (g' z)
  have hw : 0 ≤ ang z.2 ^ p := (Real.rpow_pos_of_pos (ang_pos z.2) p).le
  calc
    ENNReal.ofReal (ang z.2 ^ p * |g z - M z|) ≤
        ENNReal.ofReal (ang z.2 ^ p * (|g z| + |g' z| + |g' z - M z|)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htri hw)
    _ = ENNReal.ofReal (ang z.2 ^ p * |g z|) +
        ENNReal.ofReal (ang z.2 ^ p * |g' z|) +
        ENNReal.ofReal (ang z.2 ^ p * |g' z - M z|) := by
      rw [mul_add, mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := add_le_add (add_le_add hg hg') hM

lemma rate_shift_back {p ρ θ : ℝ} (hp : 0 ≤ p) (U : Vec3)
    (g : Phase → ℝ) (a : ℝ) :
    phaseNorm p (fun z => g z - eqGas ρ U θ z) ≤
      ENNReal.ofReal ((Real.sqrt 2 * ang (-U)) ^ p) *
        phaseNorm p (fun z => g (z.1 + a, z.2 + U) - eqGas ρ 0 θ z) := by
  have he : (fun z : Phase =>
      g ((z.1 + -a) + a, (z.2 + -U) + U) - eqGas ρ 0 θ (z.1 + -a, z.2 + -U)) =
      (fun z : Phase => g z - eqGas ρ U θ z) := by
    funext z
    unfold eqGas
    rw [← maxwellian_shift ρ θ U (z.2 + -U)]
    simp [add_assoc]
  have hs := phaseNorm_shift_le hp
    (fun z : Phase => g (z.1 + a, z.2 + U) - eqGas ρ 0 θ z) (-a) (-U)
  rw [he] at hs
  exact hs

lemma rate_scale_back {p ρ θ A : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hA : ∀ g : Phase → ℝ, phaseNorm p g ≤ ENNReal.ofReal A * phaseNorm p (rescale₀ ρ θ g))
    (F : ℝ → Phase → ℝ) (t : ℝ) :
    phaseNorm p (fun z => F t z - eqGas ρ 0 θ z) ≤
      ENNReal.ofReal A * phaseNorm p (fun z =>
        rescale ρ θ F (t / (ρ⁻¹ * θ ^ (-(1 / 2) : ℝ))) z - eqGas 1 0 1 z) := by
  have ha : 0 < ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) := by positivity
  have hc : ρ⁻¹ * θ ^ (-(1 / 2) : ℝ) * (t / (ρ⁻¹ * θ ^ (-(1 / 2) : ℝ))) = t := by
    rw [mul_comm, div_mul_cancel₀ t ha.ne']
  have he : rescale₀ ρ θ (fun z => F t z - eqGas ρ 0 θ z) =
      (fun z => rescale ρ θ F (t / (ρ⁻¹ * θ ^ (-(1 / 2) : ℝ))) z - eqGas 1 0 1 z) := by
    funext z
    rw [← rescale_eqGas hρ hθ z]
    simp only [rescale₀, rescale, hc, mul_sub]
  rw [← he]
  exact hA _

lemma rate_shift_ent {ρ θ : ℝ} (U : Vec3) {g : Phase → ℝ} (hg : Measurable g) :
    relEnt (fun z : Phase => g (z.1, z.2 + U)) (eqGas ρ 0 θ) =
      relEnt g (eqGas ρ U θ) := by
  have hm : Measurable (eqGas ρ U θ) := by
    unfold eqGas maxwellian
    fun_prop
  have hs := relEnt_shift g (eqGas ρ U θ) hg hm 0 U
  have hgas : (fun z : Phase => eqGas ρ U θ (z.1 + 0, z.2 + U)) = eqGas ρ 0 θ :=
    funext fun z => maxwellian_shift ρ θ U z.2
  rw [hgas] at hs
  simpa only [add_zero] using hs

private lemma rate_normalized_bounds (H : CitedInputs) {p P h : ℝ}
    (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) :
    ∃ W L : ℝ≥0∞, W ≠ ⊤ ∧ L ≠ ⊤ ∧
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        (∀ t ≥ (0 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ W) ∧
        (∑' k : ℕ, rateBlock (fun t => phaseNorm p (fun z => f t z - eqGas 1 0 1 z)) k) ≤ L := by
  obtain ⟨C, hC, hrate⟩ := rate_normalized H hp hP hh
  obtain ⟨D, hD, D', hD', hbound⟩ :=
    theorem_2_2 H hp (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hh.le
  let B := ENNReal.ofReal D * max 1 (ENNReal.ofReal P)
  refine ⟨B + B + ENNReal.ofReal C, ENNReal.ofReal C, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · unfold B
    finiteness
  intro f f₀ hf hf₀ he
  obtain ⟨hr, hs⟩ := hrate f f₀ hf hf₀ he
  have hb : ∀ t ≥ (0 : ℝ), phaseNorm p (f t) ≤ B := by
    intro t ht
    refine ((hbound f f₀ hf he).1 t ht).trans ?_
    exact mul_le_mul le_rfl (max_le_max le_rfl hf₀) bot_le bot_le
  have h1 : phaseNorm p (fun z => f 1 z - eqGas 1 0 1 z) ≤ ENNReal.ofReal C := by
    simpa using hr 1 le_rfl
  refine ⟨?_, hs⟩
  intro t ht
  exact (rate_norm_triangle p (f t) (f 1) (eqGas 1 0 1)).trans
    (add_le_add (add_le_add (hb t ht) (hb 1 (by norm_num))) h1)

set_option maxHeartbeats 800000 in
private lemma rate_transfer (H : CitedInputs) {p ρ θ P h : ℝ} (U : Vec3)
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) :
    ∃ a > (0 : ℝ), ∃ B W L : ℝ≥0∞, B ≠ ⊤ ∧ W ≠ ⊤ ∧ L ≠ ⊤ ∧
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        ∃ e : ℝ → ℝ≥0∞, (∀ s ≥ (0 : ℝ), e s ≤ W) ∧ (∑' k : ℕ, rateBlock e k) ≤ L ∧
          ∀ t ≥ (0 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ≤ B * e (t / a) := by
  have hp' : 0 ≤ p := by linarith
  obtain ⟨A, hA, hscale⟩ := phaseNorm_rescale hp' hρ hθ
  let J := (Real.sqrt 2 * ang U) ^ p
  have hJ : 0 < J :=
    Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (ang_pos U)) p
  have hA' : 0 < A := by linarith
  obtain ⟨W, L, hW, hL, hnorm⟩ :=
    rate_normalized_bounds H hp (mul_pos hA' (mul_pos hJ hP)) hh
  let B := ENNReal.ofReal ((Real.sqrt 2 * ang (-U)) ^ p) * ENNReal.ofReal A
  refine ⟨ρ⁻¹ * θ ^ (-(1 / 2) : ℝ), by positivity, B, W, L, ?_, hW, hL, ?_⟩
  · unfold B
    finiteness
  intro f f₀ hf hf₀ he
  have hm : Measurable (f 0) := by
    exact hf.meas.comp (show Measurable (fun z : Phase => ((0 : ℝ), z)) by fun_prop)
  have hf' : IsSolution 1 p 0 (Ici 0) f (f 0) := { hf with init := Filter.EventuallyEq.rfl }
  have h0 : phaseNorm p (f 0) ≤ ENNReal.ofReal P := by
    rw [rate_norm_congr p hf.init]
    exact hf₀
  have he0 : relEnt (f 0) (eqGas ρ U θ) ≤ ENNReal.ofReal h := by
    rw [rate_ent_congr hf.init]
    exact he
  let F : ℝ → Phase → ℝ := fun t z => f t (z.1 + (t - 0) * U 0, z.2 + U)
  let G : Phase → ℝ := fun z => f 0 (z.1, z.2 + U)
  have hF : IsSolution 1 p 0 (Ici 0) F G := solution_shift hp' hf' U
  have hGm : Measurable G := by
    exact hm.comp (show Measurable (fun z : Phase => (z.1, z.2 + U)) by fun_prop)
  have hG : phaseNorm p G ≤ ENNReal.ofReal J * ENNReal.ofReal P := by
    have hs : phaseNorm p G ≤ ENNReal.ofReal J * phaseNorm p (f 0) := by
      simpa only [G, J, add_zero] using phaseNorm_shift_le hp' (f 0) 0 U
    exact hs.trans (mul_le_mul le_rfl h0 bot_le bot_le)
  have hRG : phaseNorm p (rescale₀ ρ θ G) ≤ ENNReal.ofReal (A * (J * P)) := by
    rw [ENNReal.ofReal_mul hA'.le, ENNReal.ofReal_mul hJ.le]
    exact (hscale G).1.trans (mul_le_mul le_rfl hG bot_le bot_le)
  have hRE : relEnt (rescale₀ ρ θ G) (eqGas 1 0 1) ≤ ENNReal.ofReal h := by
    rw [relEnt_rescale hρ hθ hGm]
    change relEnt (fun z : Phase => f 0 (z.1, z.2 + U)) (eqGas ρ 0 θ) ≤ _
    rw [rate_shift_ent U hm]
    exact he0
  obtain ⟨hw, hl⟩ := hnorm _ _ (solution_rescale hp' hρ hθ hF) hRG hRE
  refine ⟨fun s => phaseNorm p (fun z => rescale ρ θ F s z - eqGas 1 0 1 z), hw, hl, ?_⟩
  intro t ht
  have hs := rate_shift_back (ρ := ρ) (θ := θ) hp' U (f t) ((t - 0) * U 0)
  have hr := rate_scale_back hρ hθ (fun g => (hscale g).2) F t
  unfold B
  rw [mul_assoc]
  exact hs.trans (mul_le_mul le_rfl hr bot_le bot_le)

private lemma rate_scaled_window {a : ℝ} (ha : 0 < a) {N m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ 2 ^ N / a) (hm' : (2 : ℝ) ^ N / a < 2 ^ (m + 1))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc ((2 : ℝ) ^ (k + N)) (2 ^ (k + N + 1))) :
    t / a ∈ Icc ((2 : ℝ) ^ (k + m)) (2 ^ (k + m + 1)) ∨
    t / a ∈ Icc ((2 : ℝ) ^ (k + (m + 1))) (2 ^ (k + (m + 1) + 1)) := by
  have hlo : (2 : ℝ) ^ (k + m) ≤ t / a := by
    calc
      (2 : ℝ) ^ (k + m) = 2 ^ k * 2 ^ m := pow_add _ _ _
      _ ≤ 2 ^ k * (2 ^ N / a) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2 ^ (k + N) / a := by rw [pow_add, mul_div_assoc]
      _ ≤ t / a := div_le_div_of_nonneg_right ht.1 ha.le
  have hhi : t / a ≤ (2 : ℝ) ^ (k + (m + 1) + 1) := by
    calc
      t / a ≤ (2 : ℝ) ^ (k + N + 1) / a := div_le_div_of_nonneg_right ht.2 ha.le
      _ = 2 ^ (k + 1) * (2 ^ N / a) := by
        rw [← mul_div_assoc, ← pow_add, show k + N + 1 = k + 1 + N by omega]
      _ ≤ 2 ^ (k + 1) * 2 ^ (m + 1) := mul_le_mul_of_nonneg_left hm'.le (by positivity)
      _ = 2 ^ (k + (m + 1) + 1) := by
        rw [← pow_add, show k + 1 + (m + 1) = k + (m + 1) + 1 by omega]
  rcases le_total (t / a) ((2 : ℝ) ^ (k + m + 1)) with h | h
  · exact Or.inl ⟨hlo, h⟩
  · exact Or.inr ⟨by simpa only [Nat.add_assoc] using h, hhi⟩

private lemma rate_scaled_block {a : ℝ} (ha : 0 < a) {N m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ 2 ^ N / a) (hm' : (2 : ℝ) ^ N / a < 2 ^ (m + 1))
    {B : ℝ≥0∞} {d e : ℝ → ℝ≥0∞} (hd : ∀ t ≥ (0 : ℝ), d t ≤ B * e (t / a)) (k : ℕ) :
    rateBlock d (k + N) ≤ ENNReal.ofReal a * B ^ 4 *
      (rateBlock e (k + m) + rateBlock e (k + (m + 1))) := by
  unfold rateBlock at *
  refine iSup_le fun t => iSup_le fun ht => ?_
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hwindow : ENNReal.ofReal (t / a) * e (t / a) ^ 4 ≤
      rateBlock e (k + m) + rateBlock e (k + (m + 1)) := by
    rcases rate_scaled_window ha hm hm' k ht with h | h
    · exact (rateBlock_le e _ h).trans (le_add_of_nonneg_right bot_le)
    · exact (rateBlock_le e _ h).trans (le_add_of_nonneg_left bot_le)
  calc
    ENNReal.ofReal t * d t ^ 4 ≤ ENNReal.ofReal t * (B * e (t / a)) ^ 4 :=
      mul_le_mul le_rfl (pow_le_pow_left₀ bot_le (hd t ht0) 4) bot_le bot_le
    _ = ENNReal.ofReal a * B ^ 4 * (ENNReal.ofReal (t / a) * e (t / a) ^ 4) := by
      have he : ENNReal.ofReal t = ENNReal.ofReal a * ENNReal.ofReal (t / a) := by
        rw [← ENNReal.ofReal_mul ha.le, mul_comm a, div_mul_cancel₀ t ha.ne']
      rw [he, mul_pow]
      ac_rfl
    _ ≤ _ := mul_le_mul le_rfl hwindow bot_le bot_le

private lemma rate_partial_le (u : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ Finset.range n, u k) ≤ ∑' k : ℕ, u k := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun m : ℕ => ∑ k ∈ Finset.range m, u k) n

private lemma rate_range_add (u : ℕ → ℝ≥0∞) (n m : ℕ) :
    (∑ k ∈ Finset.range (n + m), u k) =
      (∑ k ∈ Finset.range n, u k) + ∑ k ∈ Finset.range m, u (k + n) := by
  rw [Finset.sum_range_add] <;> simp only [Nat.add_comm]

set_option maxHeartbeats 800000 in
private lemma rate_tail_le (u : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' k : ℕ, u (k + n)) ≤ ∑' k : ℕ, u k := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m => ?_
  have h := rate_partial_le u (n + m)
  rw [rate_range_add] at h
  exact le_trans (le_add_of_nonneg_left bot_le) h

set_option maxHeartbeats 800000 in
private lemma rate_scaled_sum {a : ℝ} (ha : 0 < a) {B W L : ℝ≥0∞}
    (hB : B ≠ ⊤) (hW : W ≠ ⊤) (hL : L ≠ ⊤) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ d e : ℝ → ℝ≥0∞,
      (∀ s ≥ (0 : ℝ), e s ≤ W) → (∑' k : ℕ, rateBlock e k) ≤ L →
      (∀ t ≥ (0 : ℝ), d t ≤ B * e (t / a)) → (∑' k : ℕ, rateBlock d k) ≤ K := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt a (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m, hm, hm'⟩ := rate_cover ((one_le_div ha).2 hN.le)
  let A := ENNReal.ofReal a * B ^ 4
  let D := ENNReal.ofReal ((2 : ℝ) ^ N) * (B * W) ^ 4
  refine ⟨(∑ _k ∈ Finset.range N, D) + A * (L + L), ?_, ?_⟩
  · unfold D A
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    finiteness
  intro d e hw hl hd
  have hsmall : ∀ k ∈ Finset.range N, rateBlock d k ≤ D := by
    intro k hk
    have hk' : k + 1 ≤ N := Finset.mem_range.mp hk
    unfold rateBlock
    refine iSup_le fun t => iSup_le fun ht => ?_
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have htN : t ≤ (2 : ℝ) ^ N :=
      ht.2.trans (pow_le_pow_right₀ (by norm_num) hk')
    have hdt : d t ≤ B * W :=
      (hd t ht0).trans (mul_le_mul le_rfl (hw _ (div_nonneg ht0 ha.le)) bot_le bot_le)
    exact mul_le_mul (ENNReal.ofReal_le_ofReal htN)
      (pow_le_pow_left₀ bot_le hdt 4) bot_le bot_le
  have htail : (∑' k : ℕ, rateBlock d (k + N)) ≤ A * (L + L) := by
    calc
      (∑' k : ℕ, rateBlock d (k + N)) ≤
          ∑' k : ℕ, A * (rateBlock e (k + m) + rateBlock e (k + (m + 1))) :=
        ENNReal.tsum_le_tsum (fun k => rate_scaled_block ha hm hm' hd k)
      _ = A * ((∑' k : ℕ, rateBlock e (k + m)) +
          ∑' k : ℕ, rateBlock e (k + (m + 1))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ A * (L + L) := by
        exact mul_le_mul le_rfl (add_le_add
          ((rate_tail_le (rateBlock e) m).trans hl)
          ((rate_tail_le (rateBlock e) (m + 1)).trans hl)) bot_le bot_le
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun j => ?_
  calc
    (∑ k ∈ Finset.range j, rateBlock d k) ≤
        ∑ k ∈ Finset.range (N + j), rateBlock d k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (by omega)
      · exact fun _ _ _ => bot_le
    _ ≤ _ := by
      rw [rate_range_add]
      exact add_le_add (Finset.sum_le_sum hsmall)
        ((rate_partial_le (fun k => rateBlock d (k + N)) j).trans htail)

private lemma rate_fourth {t : ℝ} (ht : 0 ≤ t) (x : ℝ≥0∞) :
    (ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * x) ^ 4 = ENNReal.ofReal t * x ^ 4 := by
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg ht _),
    ← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

private lemma rate_term_le (d : ℝ → ℝ≥0∞) (k : ℕ) :
    rateBlock d k ≤ ∑' j : ℕ, rateBlock d j := by
  have hs : Summable (rateBlock d) := by apply ENNReal.summable
  exact hs.le_tsum k (fun _ _ => bot_le)

private lemma rate_pointwise {d : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hs : (∑' k : ℕ, rateBlock d k) ≤ K) {C : ℝ} (hC : 0 < C)
    (hCK : 1 + K ≤ ENNReal.ofReal C) :
    ∀ t ≥ (1 : ℝ), d t ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ)) := by
  intro t ht
  have ht0 : 0 < t := by linarith
  obtain ⟨k, hk, hk'⟩ := rate_cover ht
  let w := ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * d t
  have hw4 : w ^ 4 ≤ K := by
    unfold w
    rw [rate_fourth ht0.le]
    exact (rateBlock_le d k ⟨hk, hk'.le⟩).trans ((rate_term_le d k).trans hs)
  have hw : w ≤ ENNReal.ofReal C := by
    refine le_trans ?_ hCK
    rcases le_total w 1 with h | h
    · exact h.trans (le_add_of_nonneg_right bot_le)
    · have h' : w ≤ w ^ 4 := le_self_pow₀ h (by norm_num)
      exact (h'.trans hw4).trans (le_add_of_nonneg_left bot_le)
  calc
    d t = w * ENNReal.ofReal (t ^ (-(1 / 4) : ℝ)) := by
      unfold w
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (t ^ (-(1 / 4) : ℝ)) :=
      mul_le_mul hw le_rfl bot_le bot_le
    _ = ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ)) := (ENNReal.ofReal_mul hC.le).symm

private lemma rate_blocks_tendsto {d : ℝ → ℝ≥0∞}
    (hs : (∑' k : ℕ, rateBlock d k) ≠ ⊤) :
    Tendsto (rateBlock d) atTop (𝓝 0) := by
  have hf : ∀ k, rateBlock d k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hs (rate_term_le d k)
  have hr : Summable (fun k => (rateBlock d k).toReal) :=
    ENNReal.summable_toReal hs
  have hl := (ENNReal.continuous_ofReal.tendsto 0).comp hr.tendsto_atTop_zero
  simpa only [Function.comp_def, ENNReal.ofReal_zero,
    fun k => ENNReal.ofReal_toReal (hf k)] using hl

private lemma rate_little_o {d : ℝ → ℝ≥0∞}
    (hs : (∑' k : ℕ, rateBlock d k) ≠ ⊤) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * d t) atTop (𝓝 0) := by
  have hlim := rate_blocks_tendsto hs
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact (not_lt_of_ge (show 0 ≤ b from bot_le) hb).elim
  intro b hb
  have hb4 : 0 < b ^ 4 := pos_iff_ne_zero.mpr (pow_ne_zero 4 hb.ne')
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hb4))
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ N)] with t ht
  have ht1 : 1 ≤ t := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ht
  obtain ⟨k, hk, hk'⟩ := rate_cover ht1
  have hNk : N ≤ k := by
    by_contra! h
    have hle : (2 : ℝ) ^ (k + 1) ≤ 2 ^ N :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hk'.not_ge (hle.trans ht)
  have hlt : (ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * d t) ^ 4 < b ^ 4 := by
    rw [rate_fourth (by linarith : 0 ≤ t)]
    exact lt_of_le_of_lt (rateBlock_le d k ⟨hk, hk'.le⟩) (hN k hNk)
  exact lt_of_not_ge fun h => hlt.not_ge (pow_le_pow_left₀ bot_le h 4)

private lemma rate_integral_block (d : ℝ → ℝ≥0∞) (k : ℕ) :
    (∫⁻ t in Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4) ≤ rateBlock d k := by
  let a := (2 : ℝ) ^ k
  have ha : 0 < a := by unfold a; positivity
  have hcancel : ENNReal.ofReal a⁻¹ * ENNReal.ofReal a = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
      ENNReal.ofReal_one]
  have hbound : ∀ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)),
      d t ^ 4 ≤ ENNReal.ofReal a⁻¹ * rateBlock d k := by
    intro t ht
    have h : ENNReal.ofReal a * d t ^ 4 ≤ rateBlock d k :=
      (mul_le_mul (ENNReal.ofReal_le_ofReal ht.1) le_rfl bot_le bot_le).trans
        (rateBlock_le d k ht)
    calc
      d t ^ 4 = ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * d t ^ 4) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ _ := mul_le_mul le_rfl h bot_le bot_le
  calc
    (∫⁻ t in Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4) ≤
        ∫⁻ _t in Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal a⁻¹ * rateBlock d k := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hbound t ht
    _ = rateBlock d k := by
      rw [setLIntegral_const, Real.volume_Icc]
      have he : (2 : ℝ) ^ (k + 1) - 2 ^ k = a := by
        unfold a
        rw [pow_succ]
        ring
      rw [he, mul_right_comm, hcancel, one_mul]

private lemma rate_integral {d : ℝ → ℝ≥0∞} {W K : ℝ≥0∞}
    (hw : ∀ t ≥ (0 : ℝ), d t ≤ W) (hs : (∑' k : ℕ, rateBlock d k) ≤ K) :
    (∫⁻ t in Ici (0 : ℝ), d t ^ 4) ≤ W ^ 4 + K := by
  have hcover : Ici (0 : ℝ) ⊆ Icc 0 1 ∪ ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)) := by
    intro t ht
    rcases le_total t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    obtain ⟨k, hk, hk'⟩ := rate_cover h
    exact Or.inr (mem_iUnion.2 ⟨k, hk, hk'.le⟩)
  have hfirst : (∫⁻ t in Icc (0 : ℝ) 1, d t ^ 4) ≤ W ^ 4 := by
    calc
      (∫⁻ t in Icc (0 : ℝ) 1, d t ^ 4) ≤ ∫⁻ _t in Icc (0 : ℝ) 1, W ^ 4 := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact pow_le_pow_left₀ bot_le (hw t ht.1) 4
      _ = W ^ 4 := by simp [setLIntegral_const, Real.volume_Icc]
  have hrest : (∫⁻ t in ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4) ≤ K := by
    calc
      (∫⁻ t in ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4) ≤
          ∑' k : ℕ, ∫⁻ t in Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4 := by
        apply lintegral_iUnion_le
      _ ≤ ∑' k : ℕ, rateBlock d k := ENNReal.tsum_le_tsum (rate_integral_block d)
      _ ≤ K := hs
  calc
    (∫⁻ t in Ici (0 : ℝ), d t ^ 4) ≤
        ∫⁻ t in Icc 0 1 ∪ ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4 :=
      lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
    _ ≤ (∫⁻ t in Icc (0 : ℝ) 1, d t ^ 4) +
        ∫⁻ t in ⋃ k : ℕ, Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), d t ^ 4 := by
      apply lintegral_union_le
    _ ≤ W ^ 4 + K := add_le_add hfirst hrest

private lemma rate_conclusions {W K : ℝ≥0∞} (hW : W ≠ ⊤) (hK : K ≠ ⊤) :
    ∃ C > (0 : ℝ), ∀ d : ℝ → ℝ≥0∞,
      (∀ t ≥ (0 : ℝ), d t ≤ W) → (∑' k : ℕ, rateBlock d k) ≤ K →
      (∀ t ≥ (1 : ℝ), d t ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))) ∧
      (∑' k : ℕ, rateBlock d k) ≤ ENNReal.ofReal C ∧
      Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * d t) atTop (𝓝 0) ∧
      (∫⁻ t in Ici (0 : ℝ), d t ^ 4) ≤ ENNReal.ofReal C := by
  let C := 1 + (W ^ 4 + K).toReal
  have hC : 0 < C := by unfold C; positivity
  have hfin : W ^ 4 + K ≠ ⊤ := by finiteness
  have he : ENNReal.ofReal C = 1 + (W ^ 4 + K) := by
    unfold C
    rw [ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hfin]
  have hk : 1 + K ≤ ENNReal.ofReal C := by
    rw [he]
    exact add_le_add le_rfl (le_add_of_nonneg_left bot_le)
  refine ⟨C, hC, ?_⟩
  intro d hw hs
  refine ⟨rate_pointwise hs hC hk, hs.trans ?_, rate_little_o (ne_top_of_le_ne_top hK hs), ?_⟩
  · exact (le_add_of_nonneg_left bot_le).trans hk
  · rw [he]
    exact (rate_integral hw hs).trans (le_add_of_nonneg_left bot_le)

/-- **Theorem 1.2.** All data with given bounds converge to `M` together, with the rate `t^{-1/4}`, and a dyadic sum of fourth powers is bounded.
The constant depends only on `p`, `M`, `P` and `h`. -/
theorem theorem_1_2 (H : CitedInputs) {p ρ θ P h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hP : 0 < P) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
        (∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ≤ ENNReal.ofReal (C * t ^ (-(1 / 4) : ℝ))) ∧
        ∑' k : ℕ, ⨆ t ∈ Icc ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal t * phaseNorm p (fun z => f t z - eqGas ρ U θ z) ^ 4 ≤
          ENNReal.ofReal C ∧
        Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * phaseNorm p (fun z => f t z - eqGas ρ U θ z)) atTop (𝓝 0) ∧
        (∫⁻ t in Ici (0 : ℝ), phaseNorm p (fun z => f t z - eqGas ρ U θ z) ^ 4) ≤ ENNReal.ofReal C := by
  obtain ⟨a, ha, B, W, L, hB, hW, hL, htransfer⟩ := rate_transfer H U hp hρ hθ hP hh
  obtain ⟨K, hK, hsum⟩ := rate_scaled_sum ha hB hW hL
  obtain ⟨C, hC, hconcl⟩ := rate_conclusions (ENNReal.mul_ne_top hB hW) hK
  refine ⟨C, hC, ?_⟩
  intro f f₀ hf hf₀ he
  obtain ⟨e, hw, hl, hd⟩ := htransfer f f₀ hf hf₀ he
  let d := fun t => phaseNorm p (fun z => f t z - eqGas ρ U θ z)
  have hbound : ∀ t ≥ (0 : ℝ), d t ≤ B * W := by
    intro t ht
    exact (hd t ht).trans (mul_le_mul le_rfl (hw _ (div_nonneg ht ha.le)) bot_le bot_le)
  exact hconcl d hbound (hsum d e hw hl hd)

private lemma rate_global_existence (H : CitedInputs) {p ρ θ : ℝ} {U : Vec3}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {g : Phase → ℝ}
    (hm : Measurable g) (hn : ∀ z, 0 ≤ g z) (hb : phaseNorm p g < ⊤)
    (he : relEnt g (eqGas ρ U θ) < ⊤) :
    ∃ F : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) F g := by
  have hbound : ∀ x : ℝ≥0∞, x < ⊤ → ∃ r : ℝ, 0 < r ∧ x ≤ ENNReal.ofReal r := by
    intro x hx
    refine ⟨x.toReal + 1, by positivity, ?_⟩
    calc
      x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx.ne).symm
      _ ≤ ENNReal.ofReal (x.toReal + 1) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨P, hP, hbg⟩ := hbound _ hb
  obtain ⟨h, hh, heg⟩ := hbound _ he
  obtain ⟨W, hW⟩ := theorem_1_1 (U := U) H hp hρ hθ hP hh
  obtain ⟨F, hF, _⟩ := hW g hm hn hbg heg
  exact ⟨F, hF⟩

private lemma rate_restrict {p T : ℝ} {g : ℝ → Phase → ℝ} {g₀ : Phase → ℝ}
    (hg : IsSolution 1 p 0 (Ici 0) g g₀) :
    IsSolution 1 p 0 (Icc 0 T) g g₀ := by
  refine ⟨hg.meas, fun t ht => hg.nonneg t ht.1, fun t ht => hg.bounded t ht.1,
    hg.init, ?_⟩
  filter_upwards [hg.mild] with z hz
  exact fun t ht => hz t ht.1

private lemma rate_translate {p a T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a T) f (f a)) :
    IsSolution 1 p 0 (Icc 0 (T - a)) (fun t => f (t + a)) (f a) := by
  have hmem : ∀ t ∈ Icc 0 (T - a), t + a ∈ Icc a T := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hf.meas.comp (show Measurable (fun q : ℝ × Phase => (q.1 + a, q.2)) by fun_prop)
  · exact fun t ht => hf.nonneg (t + a) (hmem t ht)
  · intro t ht
    obtain ⟨W, hW⟩ := hf.bounded (t + a) (hmem t ht)
    refine ⟨W, ?_⟩
    intro s hs
    exact hW (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simpa only [zero_add] using hf.init
  filter_upwards [hf.mild] with z hz
  intro t ht
  obtain ⟨hi, he⟩ := hz (t + a) (hmem t ht)
  let q := fun s : ℝ => Q (fun w => f s (z.1 + (s - a) * z.2 0, w)) z.2
  change IntervalIntegrable q volume a (t + a) at hi
  change f (t + a) (z.1 + (t + a - a) * z.2 0, z.2) =
    f a z + (1 : ℝ)⁻¹ * ∫ s in a..(t + a), q s at he
  have hi' : IntervalIntegrable (fun s => q (s + a)) volume 0 t := by
    simpa using hi.comp_add_right a
  have hiq : (∫ s in (0 : ℝ)..t, q (s + a)) = ∫ s in a..(t + a), q s := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
  rw [← hiq] at he
  constructor
  · simpa only [q, add_sub_cancel_right, sub_zero] using hi'
  · simpa only [q, add_sub_cancel_right, sub_zero, zero_add] using he

private lemma rate_ancient_estimate (H : CitedInputs) {p ρ θ P h C : ℝ} {U : Vec3}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    (hf : ∀ a ≤ (0 : ℝ), IsSolution 1 p a (Icc a 0) f (f a))
    (hP : ∀ a ≤ (0 : ℝ), phaseNorm p (f a) ≤ ENNReal.ofReal P)
    (hh : ∀ a ≤ (0 : ℝ), relEnt (f a) (eqGas ρ U θ) ≤ ENNReal.ofReal h)
    (hr : ∀ (g : ℝ → Phase → ℝ) (g₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) g g₀ →
      phaseNorm p g₀ ≤ ENNReal.ofReal P → relEnt g₀ (eqGas ρ U θ) ≤ ENNReal.ofReal h →
      ∀ s ≥ (1 : ℝ), phaseNorm p (fun z => g s z - eqGas ρ U θ z) ≤
        ENNReal.ofReal (C * s ^ (-(1 / 4) : ℝ)))
    (t : ℝ) (ht : t ≤ 0) (s : ℝ) (hs : 1 ≤ s) :
    phaseNorm p (fun z => f t z - eqGas ρ U θ z) ≤
      ENNReal.ofReal (C * s ^ (-(1 / 4) : ℝ)) := by
  let a := t - s
  have ha : a ≤ 0 := by unfold a; linarith
  have hfa := hf a ha
  have hm : Measurable (f a) :=
    hfa.meas.comp (show Measurable (fun z : Phase => (a, z)) by fun_prop)
  have hn : ∀ z, 0 ≤ f a z := hfa.nonneg a ⟨le_rfl, ha⟩
  obtain ⟨g, hg⟩ := rate_global_existence H hp hρ hθ hm hn
    (lt_of_le_of_lt (hP a ha) ENNReal.ofReal_lt_top)
    (lt_of_le_of_lt (hh a ha) ENNReal.ofReal_lt_top)
  have hs' : s ∈ Icc 0 (0 - a) := by
    unfold a
    exact ⟨by linarith, by linarith⟩
  have heq := solution_unique hp (show (0 : ℝ) ≤ 0 - a by linarith)
    (rate_restrict hg) (rate_translate hfa) s hs'
  have hst : s + a = t := by unfold a; ring
  have heq' : g s =ᵐ[volume] f t := by
    simpa only [hst] using heq
  have hdiff : (fun z => g s z - eqGas ρ U θ z) =ᵐ[volume]
      (fun z => f t z - eqGas ρ U θ z) := by
    filter_upwards [heq'] with z hz
    simp only [hz]
  rw [← rate_norm_congr p hdiff]
  exact hr g (f a) hg (hP a ha) (hh a ha) s hs

private lemma rate_norm_zero {p : ℝ} {g M : Phase → ℝ}
    (h : phaseNorm p (fun z => g z - M z) ≤ 0) :
    g =ᵐ[volume] M := by
  filter_upwards [rate_ae p (fun z => g z - M z)] with z hz
  have hzero : ENNReal.ofReal (ang z.2 ^ p * |g z - M z|) = 0 :=
    le_antisymm (hz.trans h) bot_le
  have hw : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos z.2) p
  have hle := ENNReal.ofReal_eq_zero.mp hzero
  have habs : |g z - M z| ≤ 0 := by
    by_contra! hpos
    exact (mul_pos hw hpos).not_ge hle
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))

private lemma rate_vanish {x : ℝ≥0∞} {C : ℝ}
    (h : ∀ s ≥ (1 : ℝ), x ≤ ENNReal.ofReal (C * s ^ (-(1 / 4) : ℝ))) :
    x ≤ 0 := by
  have hr : Tendsto (fun s : ℝ => s ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hc : Tendsto (fun s : ℝ => C * s ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using hr.const_mul C
  have hl : Tendsto (fun s : ℝ => ENNReal.ofReal (C * s ^ (-(1 / 4) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hc
  exact ge_of_tendsto hl (eventually_atTop.2 ⟨1, h⟩)

/-- **Corollary 1.4.** A solution that has existed forever, with a bounded norm and a bounded relative entropy, is the Maxwellian. -/
theorem corollary_1_4 (H : CitedInputs) {p ρ θ P h : ℝ} {U : Vec3} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    (hf : ∀ t₀ ≤ (0 : ℝ), IsSolution 1 p t₀ (Icc t₀ 0) f (f t₀)) (hP : ∀ t ≤ (0 : ℝ), phaseNorm p (f t) ≤ ENNReal.ofReal P)
    (hh : ∀ t ≤ (0 : ℝ), relEnt (f t) (eqGas ρ U θ) ≤ ENNReal.ofReal h) : ∀ t ≤ (0 : ℝ), f t =ᵐ[volume] eqGas ρ U θ := by
  have hP' : 0 < max P 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh' : 0 < max h 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb : ∀ t ≤ (0 : ℝ), phaseNorm p (f t) ≤ ENNReal.ofReal (max P 1) :=
    fun t ht => (hP t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have he : ∀ t ≤ (0 : ℝ), relEnt (f t) (eqGas ρ U θ) ≤ ENNReal.ofReal (max h 1) :=
    fun t ht => (hh t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨C, hC, hr⟩ := theorem_1_2 (U := U) H hp hρ hθ hP' hh'
  intro t ht
  apply rate_norm_zero (p := p)
  apply rate_vanish (C := C)
  exact rate_ancient_estimate H hp hρ hθ hf hb he
    (fun g g₀ hg hg₀ hge => (hr g g₀ hg hg₀ hge).1) t ht

end DiffusionWaves
