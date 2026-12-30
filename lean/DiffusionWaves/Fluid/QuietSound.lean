-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.QuietCross

public import DiffusionWaves.Fluid.LateSquare

public import DiffusionWaves.Fluid.QuietSoundAuxC

public import DiffusionWaves.Fluid.QuietSoundAuxD

public import DiffusionWaves.Fluid.QuietSoundAuxF

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

open QuietSoundAux in
/-- The sound wave `r_+` after a long time with the amplitude `ε` (the second part of the proof of Theorem 6.1). For `r_-` use the reflection. -/
theorem quiet_sound (P : FluidPar) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) : ∃ C' ≥ (1 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ η > (0 : ℝ),
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ (T t : ℝ) (F : Flow) (Jst : ℝ → ℝ → ℝ), T₀ ≤ T → LateFlow P C T F Jst → QuietFlow P C T Λ ε t F →
      (∀ s ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        ∀ s ∈ Icc (t - ε⁻¹) t, ∀ y, |F.rp P s y| ≤ (C' * Λ ^ (-(1 / 2) : ℝ) + η) * ε := by
  obtain ⟨Ts, hTs, S, hS, hsquare⟩ := late_square P hC
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hS0 : 0 < S := by linarith
  let A := max (S * K) (6 * C)
  have hSA : S * K ≤ A := le_max_left _ _
  have hCA : 6 * C ≤ A := le_max_right _ _
  have hA : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨κ, hκ, hsmall⟩ := quiet_small (qsDpos P) hA
  obtain ⟨B, hB, Tc, hTc, hcross⟩ := quiet_cross P hC hA
  obtain ⟨L, hL, ρ, hρ, hlocal⟩ := qsPointwise P hC hκ
  have hL0 : 0 < L := by linarith
  let M := L * (9 * A + B + 21)
  have hM : 1 ≤ M := by
    have h : 1 ≤ 9 * A + B + 21 := by linarith
    exact one_le_mul_of_one_le_of_one_le hL h
  refine ⟨M, hM, max Ts Tc, hTs.trans (le_max_left _ _), ?_⟩
  intro Λ hΛ η hη
  have hΛ0 : 0 < Λ := by linarith
  let r := Λ ^ (-(1 / 2) : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    unfold r
    have h := Real.rpow_le_rpow_of_exponent_le hΛ
      (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
    simpa using h
  obtain ⟨εs, hεs, hsm⟩ := hsmall Λ hΛ r hr
  obtain ⟨εc, hεc, hcr⟩ := hcross Λ hΛ (r ^ 2) (by positivity)
  let ε₀ := min εs (min εc (min ρ (min (r ^ 2) (1 / 8))))
  have hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have hs := hεs.1
      have hc := hεc.1
      unfold ε₀
      positivity
    · exact lt_of_le_of_lt (min_le_left _ _) hεs.2
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε T t F Jst hT hF hQ hz b hb y₀
  have he := hε.1
  have he' := hε.2
  unfold ε₀ at he'
  simp only [lt_min_iff] at he'
  have hes : ε ∈ Ioo (0 : ℝ) εs := ⟨he, he'.1⟩
  have hec : ε ∈ Ioo (0 : ℝ) εc := ⟨he, he'.2.1⟩
  have heρ : ε ∈ Ioo (0 : ℝ) ρ := ⟨he, he'.2.2.1⟩
  have her : ε < r ^ 2 := he'.2.2.2.1
  have he8 : ε < 1 / 8 := he'.2.2.2.2
  let H := Λ * ε ^ (-2 : ℝ)
  let l := t - H / 2
  let a := t - H / 4
  let d := t - H / 8
  let x := r * ε
  have hx : 0 < x := mul_pos hr he
  have htime := qsTime hΛ he he8 hb
  have hH : 0 < H := htime.1
  have hdb : d < b := htime.2
  have hla : l ≤ a := by unfold l a; linarith
  have had : a ≤ d := by unfold a d; linarith
  have hab : a < b := lt_of_le_of_lt had hdb
  have hlt : l ≤ t := by unfold l; linarith
  have hTl : T ≤ l := by
    have hq : T ≤ t - H := hQ.early
    unfold l
    linarith
  have hTa : T ≤ a := hTl.trans hla
  have hTsT : Ts ≤ T := (le_max_left _ _).trans hT
  have hTcT : Tc ≤ T := (le_max_right _ _).trans hT
  have hr2 : r ^ 2 = Λ⁻¹ := (qsScale hΛ he).1
  have hHx : H * x ^ 2 = 1 := (qsScale hΛ he).2
  have hlen : (d - a) * x ^ 2 = 1 / 8 := by
    unfold d a
    linarith
  have hrr : r ^ 2 ≤ r := by
    rw [pow_two]
    exact mul_le_of_le_one_left hr.le hr1
  have her' : ε ≤ r := her.le.trans hrr
  have he2 : ε ^ 2 ≤ x := by
    unfold x
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right her' he.le
  have hesqrt : ε * Real.sqrt ε ≤ x := by
    have hs : Real.sqrt ε ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le, her.le⟩
    unfold x
    rw [mul_comm r ε]
    exact mul_le_mul_of_nonneg_left hs he.le
  obtain ⟨ψ, hψ⟩ := qsDensity P hF hTa hab y₀
  obtain ⟨hUfull, _⟩ := qsSquare hK hS hTsT hTa hF hab hz hψ hsquare
  have hUfull' := hUfull.trans (ENNReal.ofReal_le_ofReal hSA)
  obtain ⟨u, hu, hstart⟩ := qsChoose
    (v := fun s => ∫⁻ y, ENNReal.ofReal (ψ s y * F.absU s y ^ 2))
    had hdb.le hA0 hx hlen hUfull'
  have hub : u < b := lt_of_le_of_lt hu.2 hdb
  have hTu : T ≤ u := hTa.trans hu.1
  have hψ' := qsRestrict hψ hu.1
  have hsub : Icc u b ⊆ Icc l t :=
    Icc_subset_Icc (hla.trans hu.1) hb.2
  have hpoint : ∀ s ∈ Icc u b, qsPoint P F L κ ε s := by
    intro s hs
    exact hlocal ε heρ T s F Jst hF (hTu.trans hs.1) (hQ.size s (hsub hs))
  obtain ⟨hU, henergy⟩ := qsSquare hK hS hTsT hTu hF hub hz hψ' hsquare
  have henergy' := henergy.trans hSA
  have hregular : qsRegular P F ε u b ψ := qsRegularity P hF hTu hub hψ'
  have hψc : qsCont u b ψ := hψ'.smooth.continuousOn
  have hβ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.betaW P))
      (Icc u b ×ˢ univ) := by
    have hsub' : Icc u b ⊆ Ioi (T - 1) := by
      intro s hs
      exact show T - 1 < s by linarith [hs.1]
    exact (qsSpeed P hF hTu hub).1.mono (Set.prod_mono hsub' (Subset.refl _))
  have hβκ : ∀ s ∈ Icc u b, ∀ y, |F.betaW P s y| ≤ κ :=
    fun s hs => (hpoint s hs).beta
  obtain ⟨hst, hd, hsrc⟩ :=
    (hcr ε hec T t F Jst hTcT hF hQ u hu b hb y₀ ψ).1 hψ' henergy'
  have hst' : (∫⁻ s in Icc u b, ∫⁻ y,
      ENNReal.ofReal (ψ s y * dy (F.St P) s y ^ 2)) ≤
      ENNReal.ofReal ((B + 1) * x ^ 2) := by
    rw [← hr2] at hst
    convert hst using 2
    unfold x
    ring
  have hsmallx : r ^ 2 * ε ≤ x := by
    unfold x
    exact mul_le_mul_of_nonneg_right hrr he.le
  have hd' := hd.trans (ENNReal.ofReal_le_ofReal hsmallx)
  have hsrc' := hsrc.trans (ENNReal.ofReal_le_ofReal hsmallx)
  obtain ⟨hint, htimeR⟩ := qsTameSq P hF hTl hlt
  have hq : ∀ s ∈ Icc u b, (∫⁻ y, ENNReal.ofReal (qsQ F ε s y ^ 2)) ≤
      ENNReal.ofReal (A * ε ^ 4) := by
    intro s hs
    obtain ⟨hi1, hi2, hiR, _⟩ := hint s (hsub hs)
    exact (qsQbound hC hQ (hsub hs) (qsSlice hregular.q hs) hi1 hi2 hiR).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCA (by positivity)))
  have hR : (∫⁻ s in Icc u b, ∫⁻ y, ENNReal.ofReal (F.absDR 1 s y ^ 2)) ≤
      ENNReal.ofReal (A * Λ * ε ^ 3) := by
    have hCA' : C ≤ A := by linarith
    refine (qsRbound hC hΛ he hQ hsub hlt
      (fun s hs => (hint s hs).2.2.2) htimeR).trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA' hΛ0.le)
      (by positivity)
  obtain ⟨hdq, hqψ⟩ := qsSmallApply hub.le hregular.q hβ hβκ hψ' henergy'
    hu hb (Or.inl hq) (hsm ε hes)
  obtain ⟨hdR, hRψ⟩ := qsSmallApply hub.le hregular.dr hβ hβκ hψ' henergy'
    hu hb (Or.inr hR) (hsm ε hes)
  have hpu : qsPaid u b (fun s y => ψ s y * F.absU s y ^ 2) A :=
    qsPaid.of_bound hub.le hA0 (hψc.mul (hregular.u.pow 2))
      (hU.trans (ENNReal.ofReal_le_ofReal hSA))
  have hpst : qsPaid u b (fun s y => ψ s y * dy (F.St P) s y ^ 2)
      ((B + 1) * x ^ 2) :=
    qsPaid.of_bound hub.le (by have : 0 < B := by linarith
                               positivity)
      (hψc.mul (hregular.st.pow 2)) hst'
  have hpd : qsPaid u b (fun s y => ψ s y * F.absDU 1 s y ^ 2) x :=
    qsPaid.of_bound hub.le hx.le (hψc.mul (hregular.du.pow 2)) hd'
  have hpsrc : qsPaid u b (fun s y => ψ s y * |F.src s y|) x :=
    qsPaid.of_bound hub.le hx.le (hψc.mul hregular.src.abs) hsrc'
  have hpq : qsPaid u b (fun s y => ψ s y * |qsQ F ε s y|) r :=
    qsPaid.of_bound hub.le hr.le (hψc.mul hregular.q.abs) hqψ
  have hpR : qsPaid u b (fun s y => ψ s y * |F.absDR 1 s y|) r :=
    qsPaid.of_bound hub.le hr.le (hψc.mul hregular.dr.abs) hRψ
  have hpdq : qsPaid u b (fun s y => |dy ψ s y| * |qsQ F ε s y|) x :=
    qsPaid.of_bound hub.le hx.le (hregular.dψ.abs.mul hregular.q.abs) hdq
  have hpdR : qsPaid u b (fun s y => |dy ψ s y| * |F.absDR 1 s y|) x :=
    qsPaid.of_bound hub.le hx.le (hregular.dψ.abs.mul hregular.dr.abs) hdR
  have hcost := qsCost hL hx he rfl he2 hψ'.pos hpoint
    hpu hpst hpd hpsrc hpq hpR hpdq hpdR
  obtain ⟨hw, hdual⟩ := qsDual P hF hTu hub hψ' hcost.1 hcost.bound
  have hui : u ∈ Icc u b := ⟨le_rfl, hub.le⟩
  have hbi : b ∈ Icc u b := ⟨hub.le, le_rfl⟩
  have hi := qsInitial hL hx hA0 hesqrt hub.le hψ' (hpoint u hui)
    (qsSlice hregular.u hui) (fun y => (hQ.size u (hsub hui) y).1) hstart
  have hf := qsFinal hL hx hesqrt hub.le hψ' (hpoint b hbi) hw
    (qsHeatMass P hF hTu hub)
  let m₁ := ∫ y, ψ u y * qsW P F u y
  let m₂ := ∫ y, ψ b y * qsW P F b y
  have htri : |F.rp P b y₀| ≤
      |F.rp P b y₀ - m₂| + |m₂ - m₁| + |m₁| := by
    calc
      _ = |(F.rp P b y₀ - m₂) + (m₂ - m₁) + m₁| := by ring_nf
      _ ≤ |(F.rp P b y₀ - m₂) + (m₂ - m₁)| + |m₁| := abs_add_le _ _
      _ ≤ _ := add_le_add_left (abs_add_le _ _) _
  refine htri.trans ?_
  refine (add_le_add (add_le_add hf hdual) hi).trans ?_
  calc
    _ = M * x := by unfold M; ring
    _ ≤ (M * Λ ^ (-(1 / 2) : ℝ) + η) * ε := by
      unfold x r
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) he.le

end DiffusionWaves
