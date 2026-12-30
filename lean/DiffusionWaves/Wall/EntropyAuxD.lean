-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.EntropyAuxA

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves.WallEnt

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-! ### The limit of the spatial cutoff -/

lemma cutoffFlux_le {ρ θ R B J : ℝ} {K : ℝ≥0∞} {g : Phase → ℝ}
    {G : Vec3 → ℝ≥0∞} (hR : 0 ≤ R) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hg : Measurable g) (hG : Measurable G)
    (h₁ : K * mirrorEnt g (eqGas ρ 0 θ) ≤ ENNReal.ofReal B)
    (h₂ : (∫⁻ v, G v) ≤ ENNReal.ofReal J)
    (h : ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ g z ≤ K * entDens ρ θ g z + G z.2) :
    cutoffFlux ρ θ g R ≤ ENNReal.ofReal (B + 2 * R * J) := by
  have hsub : volume.restrict (spatialBox R) ≤ volume.restrict aboveMirror :=
    Measure.restrict_mono (spatialBox_subset R) le_rfl
  have hd := entDens_meas ρ θ hg
  have hd' : (∫⁻ z in spatialBox R, entDens ρ θ g z) ≤ mirrorEnt g (eqGas ρ 0 θ) := by
    exact lintegral_mono' hsub (fun _ => le_rfl)
  unfold cutoffFlux
  calc
    _ ≤ ∫⁻ z in spatialBox R, K * entDens ρ θ g z + G z.2 :=
      lintegral_mono_ae (ae_mono hsub h)
    _ = K * (∫⁻ z in spatialBox R, entDens ρ θ g z) +
        ENNReal.ofReal (2 * R) * (∫⁻ v, G v) := by
      have hkd : Measurable (fun z : Phase => K * entDens ρ θ g z) :=
        measurable_const.mul hd
      rw [lintegral_add_left hkd, lintegral_const_mul K hd, spatialBox_integral R hG]
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal (2 * R) * ENNReal.ofReal J := by
      exact add_le_add ((mul_le_mul_of_nonneg_left hd' (by exact bot_le)).trans h₁)
        (mul_le_mul_of_nonneg_left h₂ (by exact bot_le))
    _ = _ := by
      rw [ENNReal.ofReal_add hB (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R)]

lemma cutoff_error_le {K ρ θ a b B J : ℝ} {f : ℝ → Phase → ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hJ : 0 ≤ J) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s ∈ Icc a b, cutoffFlux ρ θ (f s) n ≤ ENNReal.ofReal (B + 2 * (n : ℝ) * J)) :
    ENNReal.ofReal (K * (n : ℝ)⁻¹) * (∫⁻ s in Icc a b, cutoffFlux ρ θ (f s) n) ≤
      ENNReal.ofReal (K * (((n : ℝ)⁻¹ * B + 2 * J) * (b - a))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hi : (∫⁻ s in Icc a b, cutoffFlux ρ θ (f s) n) ≤
      ∫⁻ _s in Icc a b, ENNReal.ofReal (B + 2 * (n : ℝ) * J) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := a) (b := b))] with s hs
    exact h s hs
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by exact bot_le)
  calc
    _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ *
        (∫⁻ _s in Icc a b, ENNReal.ofReal (B + 2 * (n : ℝ) * J)) :=
      mul_le_mul_of_nonneg_left hi (by exact bot_le)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hn'.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

lemma remove_spatial_cutoff {K ρ θ a b B J : ℝ} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hK : 0 ≤ K) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hc : CutoffEstimate K ρ θ f a b)
    (hflux : ∀ n : ℕ, 1 ≤ n → ∀ s ∈ Icc a b,
      cutoffFlux ρ θ (f s) n ≤ ENNReal.ofReal (B + 2 * (n : ℝ) * J)) :
    mirrorEnt (f b) (eqGas ρ 0 θ) + wallProd f a b ≤
      mirrorEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal (K * (2 * J * (b - a))) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => K * (((n : ℝ)⁻¹ * B + 2 * J) * (b - a)))
      atTop (𝓝 (K * (2 * J * (b - a)))) := by
    simpa only [zero_mul, zero_add] using
      (((hi.mul_const B).add_const (2 * J)).mul_const (b - a)).const_mul K
  have he' : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (K * (((n : ℝ)⁻¹ * B + 2 * J) * (b - a)))) atTop
      (𝓝 (ENNReal.ofReal (K * (2 * J * (b - a))))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp he
  have hr := he'.const_add (mirrorEnt (f a) (eqGas ρ 0 θ))
  refine le_of_tendsto_of_tendsto (localEntropy_tendsto ρ θ hf a b) hr ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (hc n hn).trans (add_le_add le_rfl (cutoff_error_le hK hB hJ hn (hflux n hn)))

/-! ### Large and small velocities -/

noncomputable def fastPart (G : Vec3 → ℝ≥0∞) (k : ℕ) (v : Vec3) : ℝ≥0∞ :=
  if |v 0| ≤ (k : ℝ) then 0 else G v

lemma fastPart_meas {G : Vec3 → ℝ≥0∞} (hG : Measurable G) (k : ℕ) :
    Measurable (fastPart G k) := by
  unfold fastPart
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const hG

lemma fastPart_le (G : Vec3 → ℝ≥0∞) (k : ℕ) (v : Vec3) :
    fastPart G k v ≤ G v := by
  unfold fastPart
  split_ifs <;> simp

lemma fastPart_finite {G : Vec3 → ℝ≥0∞} (hfin : (∫⁻ v, G v) ≠ ⊤) (k : ℕ) :
    (∫⁻ v, fastPart G k v) ≠ ⊤ := by
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono (fastPart_le G k)) (lt_top_iff_ne_top.mpr hfin))

lemma fastPart_tendsto {G : Vec3 → ℝ≥0∞} (hG : Measurable G)
    (hfin : (∫⁻ v, G v) ≠ ⊤) :
    Tendsto (fun k : ℕ => (∫⁻ v, fastPart G k v).toReal) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => ∫⁻ v, fastPart G k v) atTop
      (𝓝 (∫⁻ _v : Vec3, (0 : ℝ≥0∞))) := by
    apply tendsto_lintegral_of_dominated_convergence G
    · exact fastPart_meas hG
    · exact fun k => Eventually.of_forall (fastPart_le G k)
    · exact hfin
    · filter_upwards [] with v
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge |v 0|
      filter_upwards [eventually_ge_atTop N] with k hk
      have hv : |v 0| ≤ (k : ℝ) := hN.trans (by exact_mod_cast hk)
      simp [fastPart, hv]
  rw [lintegral_zero] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht

lemma velocity_split {ρ θ : ℝ} {G : Vec3 → ℝ≥0∞} {g : Phase → ℝ}
    (h : ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ g z ≤ G z.2) (k : ℕ) :
    ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ g z ≤
        ENNReal.ofReal (k : ℝ) * entDens ρ θ g z + fastPart G k z.2 := by
  filter_upwards [h] with z hz
  by_cases hv : |z.2 0| ≤ (k : ℝ)
  · exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hv)
      (by exact bot_le : 0 ≤ entDens ρ θ g z)).trans
        (le_add_of_nonneg_right (by exact bot_le))
  · rw [fastPart, if_neg hv]
    exact hz.trans (le_add_of_nonneg_left (by exact bot_le))

lemma uniform_entropy {K ρ θ a t : ℝ} {f : ℝ → Phase → ℝ} (hK : 0 ≤ K)
    (hf : Measurable (Function.uncurry f)) (hat : a ≤ t)
    (ha : mirrorEnt (f a) (eqGas ρ 0 θ) ≠ ⊤)
    (hc : ∀ b ∈ Icc a t, CutoffEstimate K ρ θ f a b)
    {G : Vec3 → ℝ≥0∞} (hG : Measurable G) (hfin : (∫⁻ v, G v) ≠ ⊤)
    (hdom : ∀ s ∈ Icc a t, ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ (f s) z ≤ G z.2) :
    ∃ B ≥ (0 : ℝ), ∀ b ∈ Icc a t, mirrorEnt (f b) (eqGas ρ 0 θ) ≤ ENNReal.ofReal B := by
  let J := (∫⁻ v, G v).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hJe : (∫⁻ v, G v) ≤ ENNReal.ofReal J := by
    exact le_of_eq (ENNReal.ofReal_toReal hfin).symm
  let B := (mirrorEnt (f a) (eqGas ρ 0 θ)).toReal + K * (2 * J * (t - a))
  have hB : 0 ≤ B := by
    unfold B
    positivity
  refine ⟨B, hB, ?_⟩
  intro b hb
  have hflux : ∀ n : ℕ, 1 ≤ n → ∀ s ∈ Icc a b,
      cutoffFlux ρ θ (f s) n ≤ ENNReal.ofReal (0 + 2 * (n : ℝ) * J) := by
    intro n _ s hs
    have hs' : s ∈ Icc a t := ⟨hs.1, hs.2.trans hb.2⟩
    apply cutoffFlux_le (K := 0) (G := G) (by positivity) le_rfl hJ
      (time_slice_meas hf s) hG (by simp) hJe
    simpa only [zero_mul, zero_add] using hdom s hs'
  have he := remove_spatial_cutoff hf hK le_rfl hJ (hc b hb) hflux
  calc
    _ ≤ mirrorEnt (f b) (eqGas ρ 0 θ) + wallProd f a b :=
      le_add_of_nonneg_right (by exact bot_le)
    _ ≤ mirrorEnt (f a) (eqGas ρ 0 θ) + ENNReal.ofReal (K * (2 * J * (b - a))) := he
    _ ≤ ENNReal.ofReal B := by
      unfold B
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal ha]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith [hb.2] : b - a ≤ t - a) (by positivity)) hK))

lemma entropy_with_tail {K ρ θ a t B : ℝ} {f : ℝ → Phase → ℝ} (hK : 0 ≤ K)
    (hf : Measurable (Function.uncurry f)) (hc : CutoffEstimate K ρ θ f a t)
    (hB : 0 ≤ B) (hb : ∀ s ∈ Icc a t, mirrorEnt (f s) (eqGas ρ 0 θ) ≤ ENNReal.ofReal B)
    {G : Vec3 → ℝ≥0∞} (hG : Measurable G) (hfin : (∫⁻ v, G v) ≠ ⊤)
    (hdom : ∀ s ∈ Icc a t, ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ (f s) z ≤ G z.2) (k : ℕ) :
    mirrorEnt (f t) (eqGas ρ 0 θ) + wallProd f a t ≤
      mirrorEnt (f a) (eqGas ρ 0 θ) +
        ENNReal.ofReal (K * (2 * (∫⁻ v, fastPart G k v).toReal * (t - a))) := by
  let J := (∫⁻ v, fastPart G k v).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hJe : (∫⁻ v, fastPart G k v) ≤ ENNReal.ofReal J :=
    le_of_eq (ENNReal.ofReal_toReal (fastPart_finite hfin k)).symm
  apply remove_spatial_cutoff hf hK (by positivity : 0 ≤ (k : ℝ) * B) hJ hc
  intro n _ s hs
  have h₁ : ENNReal.ofReal (k : ℝ) * mirrorEnt (f s) (eqGas ρ 0 θ) ≤
      ENNReal.ofReal ((k : ℝ) * B) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (k : ℝ))]
    exact mul_le_mul_of_nonneg_left (hb s hs) (by exact bot_le)
  exact cutoffFlux_le (by positivity) (by positivity) hJ (time_slice_meas hf s)
    (fastPart_meas hG k) h₁ hJe (velocity_split (hdom s hs) k)

lemma entropy_of_cutoffs {K ρ θ a t : ℝ} {f : ℝ → Phase → ℝ} (hK : 0 ≤ K)
    (hf : Measurable (Function.uncurry f)) (hat : a ≤ t)
    (hc : ∀ b ∈ Icc a t, CutoffEstimate K ρ θ f a b)
    {G : Vec3 → ℝ≥0∞} (hG : Measurable G) (hfin : (∫⁻ v, G v) ≠ ⊤)
    (hdom : ∀ s ∈ Icc a t, ∀ᵐ z ∂(volume.restrict aboveMirror),
      ENNReal.ofReal |z.2 0| * entDens ρ θ (f s) z ≤ G z.2) :
    mirrorEnt (f t) (eqGas ρ 0 θ) + wallProd f a t ≤ mirrorEnt (f a) (eqGas ρ 0 θ) := by
  by_cases ha : mirrorEnt (f a) (eqGas ρ 0 θ) = ⊤
  · rw [ha]
    exact le_top
  obtain ⟨B, hB, hb⟩ := uniform_entropy hK hf hat ha hc hG hfin hdom
  have hk := entropy_with_tail hK hf (hc t ⟨hat, le_rfl⟩) hB hb hG hfin hdom
  have ht : Tendsto (fun k : ℕ => K * (2 * (∫⁻ v, fastPart G k v).toReal * (t - a)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((fastPart_tendsto hG hfin).const_mul 2).mul_const (t - a)).const_mul K
  have ht' : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (K * (2 * (∫⁻ v, fastPart G k v).toReal * (t - a)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hr : Tendsto (fun k : ℕ => mirrorEnt (f a) (eqGas ρ 0 θ) +
      ENNReal.ofReal (K * (2 * (∫⁻ v, fastPart G k v).toReal * (t - a)))) atTop
      (𝓝 (mirrorEnt (f a) (eqGas ρ 0 θ))) := by
    simpa only [add_zero] using ht'.const_add (mirrorEnt (f a) (eqGas ρ 0 θ))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hr (Eventually.of_forall hk)

end DiffusionWaves.WallEnt
