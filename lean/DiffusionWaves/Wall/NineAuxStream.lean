-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxB

public import GasFollowsEuler.Steps.EntropyCutoffAux

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/- The equation on one free path, tested with a function of compact support. -/

lemma nineStreamLine {m : ℝ} (hm : 0 < m) {g d η η' : ℝ → ℝ} {O K : Set ℝ} (hO : IsOpen O) (hOc : OrdConnected O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hη' : Continuous η') (hη : ∀ t, HasDerivAt η (η' t) t)
    (hz : ∀ t, t ∉ K → η t = 0 ∧ η' t = 0)
    (hnear : ∀ᵐ t : ℝ, t ∈ O → m / 2 ≤ g t ∧ g t ≤ 2 * m)
    (hpath : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, t ∈ O) →
      IntervalIntegrable d volume a b ∧ (∀ t ∈ Icc a b, g t = g a + ∫ u in a..t, d u) ∧
      ((∀ t ∈ Icc a b, m / 2 ≤ g t ∧ g t ≤ 2 * m) → Real.log (g b / m) - Real.log (g a / m) = ∫ t in a..b, d t / g t)) :
    ∫ t : ℝ, (d t / g t * η t + Real.log (g t / m) * η' t) = 0 := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · have h0 : (fun t : ℝ => d t / g t * η t + Real.log (g t / m) * η' t) = fun _ => 0 := by
      funext t
      obtain ⟨h1, h2⟩ := hz t (by rw [hE]; exact notMem_empty t)
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    rw [h0, integral_zero]
  have hi := hK.sInf_mem hne
  have hs := hK.sSup_mem hne
  have his : sInf K ≤ sSup K := csInf_le hK.bddBelow hs
  obtain ⟨e₁, he₁, hb₁⟩ := Metric.isOpen_iff.mp hO _ (hKO hi)
  obtain ⟨e₂, he₂, hb₂⟩ := Metric.isOpen_iff.mp hO _ (hKO hs)
  have ha'O : sInf K - e₁ / 2 ∈ O := hb₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hb'O : sSup K + e₂ / 2 ∈ O := hb₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hsub : Icc (sInf K - e₁ / 2) (sSup K + e₂ / 2) ⊆ O := hOc.out ha'O hb'O
  have hab' : sInf K - e₁ / 2 ≤ sSup K + e₂ / 2 := by linarith
  obtain ⟨hd', hg', -⟩ := hpath _ _ hab' hsub
  have hgc : ContinuousOn g (Icc (sInf K - e₁ / 2) (sSup K + e₂ / 2)) := by
    have h1 : ContinuousOn (fun t => g (sInf K - e₁ / 2) + ∫ u in (sInf K - e₁ / 2)..t, d u)
        (Icc (sInf K - e₁ / 2) (sSup K + e₂ / 2)) := by
      refine continuousOn_const.add ?_
      have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := d)
        (a := sInf K - e₁ / 2) (b := sSup K + e₂ / 2) (by
          rw [uIcc_of_le hab']
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab').mp hd')
      rwa [uIcc_of_le hab'] at h2
    exact h1.congr hg'
  -- the bounds hold at all points of the open interval
  have hall : ∀ t ∈ Ioo (sInf K - e₁ / 2) (sSup K + e₂ / 2), m / 2 ≤ g t ∧ g t ≤ 2 * m := by
    have hN : IsOpen (Ioo (sInf K - e₁ / 2) (sSup K + e₂ / 2) ∩ g ⁻¹' (Icc (m / 2) (2 * m))ᶜ) :=
      (hgc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isClosed_Icc.isOpen_compl
    have hN0 : volume (Ioo (sInf K - e₁ / 2) (sSup K + e₂ / 2) ∩ g ⁻¹' (Icc (m / 2) (2 * m))ᶜ) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hnear] with t ht hmem
      exact hmem.2 (ht (hsub (Ioo_subset_Icc_self hmem.1)))
    have hN1 := (hN.measure_eq_zero_iff volume).mp hN0
    intro t ht
    by_contra hn
    have h2 : t ∈ Ioo (sInf K - e₁ / 2) (sSup K + e₂ / 2) ∩ g ⁻¹' (Icc (m / 2) (2 * m))ᶜ := ⟨ht, hn⟩
    rw [hN1] at h2
    exact h2
  obtain ⟨a, ha⟩ : ∃ a, a = sInf K - e₁ / 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sSup K + e₂ / 4 := ⟨_, rfl⟩
  have hab : a ≤ b := by linarith
  have hin : ∀ t ∈ Icc a b, t ∈ Ioo (sInf K - e₁ / 2) (sSup K + e₂ / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnr : ∀ t ∈ Icc a b, m / 2 ≤ g t ∧ g t ≤ 2 * m := fun t ht => hall t (hin t ht)
  have hOab : ∀ t ∈ Icc a b, t ∈ O := fun t ht => hsub (Ioo_subset_Icc_self (hin t ht))
  obtain ⟨hd, -, -⟩ := hpath a b hab hOab
  have hq : IntervalIntegrable (fun t => d t / g t) volume a b := by
    have hc : ContinuousOn (fun t => (g t)⁻¹) (uIcc a b) := by
      rw [uIcc_of_le hab]
      refine (hgc.mono fun t ht => Ioo_subset_Icc_self (hin t ht)).inv₀ fun t ht => ?_
      linarith [(hnr t ht).1]
    simpa only [div_eq_mul_inv] using hd.mul_continuousOn hc
  have hL : ∀ t ∈ Icc a b, Real.log (g t / m) = Real.log (g a / m) + ∫ u in a..t, d u / g u := by
    intro t ht
    have h1 := (hpath a t ht.1 fun u hu => hOab u ⟨hu.1, hu.2.trans ht.2⟩).2.2 fun u hu => hnr u ⟨hu.1, hu.2.trans ht.2⟩
    linarith
  have hηI : ∀ t ∈ Icc a b, η t = η a + ∫ u in a..t, η' u := by
    intro t _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hη u) (hη'.intervalIntegrable a t)]
    ring
  have hprod := (ec_prod_ac hab hq (hη'.intervalIntegrable a b) hL hηI).2
  have haK : a ∉ K := fun h => by linarith [csInf_le hK.bddBelow h]
  have hbK : b ∉ K := fun h => by linarith [le_csSup hK.bddAbove h]
  rw [(hz a haK).1, (hz b hbK).1, mul_zero, mul_zero, zero_add] at hprod
  have hout : ∀ t, t ∉ Ioc a b → d t / g t * η t + Real.log (g t / m) * η' t = 0 := by
    intro t ht
    have htK : t ∉ K := fun h => ht ⟨by linarith [csInf_le hK.bddBelow h], by linarith [le_csSup hK.bddAbove h]⟩
    rw [(hz t htK).1, (hz t htK).2, mul_zero, mul_zero, add_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← intervalIntegral.integral_of_le hab]
  exact hprod.symm

/- The free flight as a change of the variables. -/

noncomputable def nineFlight (q : ℝ × Phase) : NinePoint × Vec3 := (ninePath q.2 q.1, q.2.2)

lemma nineFlight_mp : MeasurePreserving nineFlight ((volume : Measure ℝ).prod (volume : Measure Phase))
    ((volume : Measure NinePoint).prod (volume : Measure Vec3)) := by
  have h1 := ecShift_mp_prod (volume : Measure ℝ) 0
  have h2 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure Vec3)).symm
  have h3 := h2.comp h1
  have he : nineFlight = (MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × Vec3) ≃ᵐ (ℝ × ℝ) × Vec3) ∘
      fun q : ℝ × Phase => (q.1, ecShift (q.1 - 0) q.2) := by
    funext q
    simp only [Function.comp_apply, sub_zero]
    rfl
  rw [he]
  exact h3

lemma ninePd_line {ζ : NinePoint → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (z : Phase) (t : ℝ) :
    HasDerivAt (fun t => ζ (ninePath z t)) (pd 0 ζ (ninePath z t) + z.2 0 * pd 1 ζ (ninePath z t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ninePath z t) ((1 : ℝ), z.2 0) t := by
    unfold ninePath
    have h2 : HasDerivAt (fun t : ℝ => z.1 + t * z.2 0) (z.2 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (z.2 0)).const_add z.1
    exact (hasDerivAt_id t).prodMk h2
  have h3 := ((hζ.differentiable (by simp)) (ninePath z t)).hasFDerivAt.comp_hasDerivAt t h1
  refine h3.congr_deriv ?_
  have h4 : ((1 : ℝ), z.2 0) = ((1 : ℝ), (0 : ℝ)) + z.2 0 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h4, map_add, map_smul, smul_eq_mul]
  unfold pd
  simp

lemma ninePd_zero {ζ : NinePoint → ℝ} {q : NinePoint} (hq : q ∉ tsupport ζ) (k : Fin 2) : pd k ζ q = 0 := by
  have h1 : fderiv ℝ ζ q = 0 := by
    by_contra hn
    exact hq (support_fderiv_subset ℝ hn)
  unfold pd
  rw [h1]
  rfl

lemma nineStreamZero {ρ θ R s x r : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (hnear : ∀ᵐ a ∂nineJoint s x r R,
      maxwellian ρ 0 θ a.2 / 2 ≤ nineSlice f a.1 a.2 ∧
      nineSlice f a.1 a.2 ≤ 2 * maxwellian ρ 0 θ a.2)
    (hpath : ∀ᵐ z : Phase ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, ninePath z t ∈ nineSquare s x r) →
      let g := fun t => nineSlice f (ninePath z t) z.2
      let d := fun t => Q (nineSlice f (ninePath z t)) z.2
      let m := maxwellian ρ 0 θ z.2
      IntervalIntegrable d volume a b ∧
      (∀ t ∈ Icc a b, g t = g a + ∫ u in a..t, d u) ∧
      ((∀ t ∈ Icc a b, m / 2 ≤ g t ∧ g t ≤ 2 * m) →
        Real.log (g b / m) - Real.log (g a / m) =
          ∫ t in a..b, d t / g t))
    {ψ : NineVel} (hψ : Continuous ψ)
    {ζ : NinePoint → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hc : HasCompactSupport ζ) (hz : tsupport ζ ⊆ nineSquare s x r)
    (hi : Integrable (fun a : NinePoint × Vec3 =>
      ψ a.2 * (Q (nineSlice f a.1) a.2 / nineSlice f a.1 a.2) * ζ a.1 +
      ψ a.2 * ninePhi ρ θ (nineSlice f a.1) a.2 * pd 0 ζ a.1 +
      nineFluxTest ψ a.2 * ninePhi ρ θ (nineSlice f a.1) a.2 * pd 1 ζ a.1)
      (nineJoint s x r R)) :
    (∫ a, ψ a.2 * (Q (nineSlice f a.1) a.2 / nineSlice f a.1 a.2) * ζ a.1 +
      ψ a.2 * ninePhi ρ θ (nineSlice f a.1) a.2 * pd 0 ζ a.1 +
      nineFluxTest ψ a.2 * ninePhi ρ θ (nineSlice f a.1) a.2 * pd 1 ζ a.1
      ∂nineJoint s x r R) = 0 := by
  classical
  let S := nineSquare s x r
  let B := Metric.ball (0 : Vec3) R
  have hS : MeasurableSet S := nineSquare_meas s x r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hSB : MeasurableSet (S ×ˢ B) := hS.prod hB
  have hJ : nineJoint s x r R = ((volume : Measure NinePoint).prod (volume : Measure Vec3)).restrict (S ×ˢ B) := by
    unfold nineJoint nineBall
    rw [Measure.prod_restrict]
  let H : NinePoint × Vec3 → ℝ := fun a => ψ a.2 * (Q (nineSlice f a.1) a.2 / nineSlice f a.1 a.2) * ζ a.1 +
      ψ a.2 * ninePhi ρ θ (nineSlice f a.1) a.2 * pd 0 ζ a.1 +
      nineFluxTest ψ a.2 * ninePhi ρ θ (nineSlice f a.1) a.2 * pd 1 ζ a.1
  change (∫ a, H a ∂nineJoint s x r R) = 0
  change Integrable H (nineJoint s x r R) at hi
  rw [hJ] at hi hnear ⊢
  have hiI : Integrable ((S ×ˢ B).indicator H) ((volume : Measure NinePoint).prod (volume : Measure Vec3)) :=
    (integrable_indicator_iff hSB).mpr hi
  have hcomp : Integrable (fun q => (S ×ˢ B).indicator H (nineFlight q)) ((volume : Measure ℝ).prod (volume : Measure Phase)) :=
    (nineFlight_mp.integrable_comp hiI.aestronglyMeasurable).mpr hiI
  rw [← integral_indicator hSB, ← ec_mp_integral nineFlight_mp hiI.aestronglyMeasurable, integral_prod_symm _ hcomp]
  have hnear' := nineFlight_mp.quasiMeasurePreserving.ae ((ae_restrict_iff' hSB).mp hnear)
  have hnear2 : ∀ᵐ z : Phase ∂volume, ∀ᵐ t : ℝ, nineFlight (t, z) ∈ S ×ˢ B →
      maxwellian ρ 0 θ (nineFlight (t, z)).2 / 2 ≤ nineSlice f (nineFlight (t, z)).1 (nineFlight (t, z)).2 ∧
      nineSlice f (nineFlight (t, z)).1 (nineFlight (t, z)).2 ≤ 2 * maxwellian ρ 0 θ (nineFlight (t, z)).2 :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure Phase))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hnear')
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hpath, hnear2] with z hz₁ hz₂
  by_cases hv : z.2 ∈ B
  swap
  · have h0 : (fun t : ℝ => (S ×ˢ B).indicator H (nineFlight (t, z))) = fun _ => 0 := by
      funext t
      exact indicator_of_notMem (show nineFlight (t, z) ∉ S ×ˢ B from fun h => hv h.2) _
    rw [h0, integral_zero]
  have hpc : Continuous (ninePath z) := by
    unfold ninePath
    fun_prop
  let m := maxwellian ρ 0 θ z.2
  let g := fun t => nineSlice f (ninePath z t) z.2
  let d := fun t => Q (nineSlice f (ninePath z t)) z.2
  let O := {t : ℝ | ninePath z t ∈ S}
  let K := {t : ℝ | ninePath z t ∈ tsupport ζ}
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).preimage hpc
  have hOc : OrdConnected O := by
    refine ⟨fun t₁ h₁ t₂ h₂ t ht => ?_⟩
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ := h₁
    obtain ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ := h₂
    simp only [ninePath] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    refine ⟨⟨lt_of_lt_of_le a₁ ht.1, lt_of_le_of_lt ht.2 b₂⟩, ?_⟩
    change x < z.1 + t * z.2 0 ∧ z.1 + t * z.2 0 < x + r
    rcases le_total 0 (z.2 0) with h | h
    · have e₁ := mul_le_mul_of_nonneg_right ht.1 h
      have e₂ := mul_le_mul_of_nonneg_right ht.2 h
      exact ⟨by linarith, by linarith⟩
    · have e₁ := mul_le_mul_of_nonpos_right ht.1 h
      have e₂ := mul_le_mul_of_nonpos_right ht.2 h
      exact ⟨by linarith, by linarith⟩
  have hKO : K ⊆ O := fun t ht => hz ht
  have hK : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset (s := Icc (s - r) s) ((isClosed_tsupport ζ).preimage hpc) fun t ht => ?_
    have h1 := (hKO ht).1
    exact ⟨h1.1.le, h1.2.le⟩
  have hpdc (k : Fin 2) : Continuous (pd k ζ) := by
    change Continuous (fun q => fderiv ℝ ζ q (if k = 0 then ((1, 0) : NinePoint) else (0, 1)))
    exact (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hline := nineStreamLine (m := m) (maxwellian_pos hρ hθ 0 z.2) (g := g) (d := d)
    (η := fun t => ζ (ninePath z t)) (η' := fun t => pd 0 ζ (ninePath z t) + z.2 0 * pd 1 ζ (ninePath z t))
    hO hOc hK hKO (((hpdc 0).comp hpc).add (continuous_const.mul ((hpdc 1).comp hpc))) (fun t => ninePd_line hζ z t)
    (fun t ht => ⟨image_eq_zero_of_notMem_tsupport ht, by rw [ninePd_zero ht, ninePd_zero ht, mul_zero, add_zero]⟩)
    (by
      filter_upwards [hz₂] with t ht hmem
      exact ht ⟨hmem, hv⟩)
    (fun a b hab h => hz₁ a b hab h)
  have he : (fun t : ℝ => (S ×ˢ B).indicator H (nineFlight (t, z))) =
      fun t => ψ z.2 * (d t / g t * ζ (ninePath z t) + Real.log (g t / m) *
        (pd 0 ζ (ninePath z t) + z.2 0 * pd 1 ζ (ninePath z t))) := by
    funext t
    by_cases ht : ninePath z t ∈ S
    · rw [indicator_of_mem (show nineFlight (t, z) ∈ S ×ˢ B from ⟨ht, hv⟩)]
      change ψ z.2 * (d t / g t) * ζ (ninePath z t) + ψ z.2 * Real.log (g t / m) * pd 0 ζ (ninePath z t) +
        z.2 0 * ψ z.2 * Real.log (g t / m) * pd 1 ζ (ninePath z t) = _
      ring
    · rw [indicator_of_notMem (show nineFlight (t, z) ∉ S ×ˢ B from fun h => ht h.1)]
      have hn : ninePath z t ∉ tsupport ζ := fun h => ht (hz h)
      rw [image_eq_zero_of_notMem_tsupport hn, ninePd_zero hn, ninePd_zero hn]
      ring
  rw [he, integral_const_mul, hline, mul_zero]

end DiffusionWaves
