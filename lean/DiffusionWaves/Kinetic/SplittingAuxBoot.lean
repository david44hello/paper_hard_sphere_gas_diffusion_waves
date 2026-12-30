-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxDecomp

import Mathlib.Tactic

@[expose] public section

/-! # The smooth part stays small -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A bound that holds almost everywhere holds everywhere for a continuous function. -/
lemma ae_cont {h : ℝ → ℝ} (hc : Continuous h) {R : ℝ} (hae : ∀ᵐ x, h x ≤ R) (x : ℝ) : h x ≤ R := by
  have hcl : IsClosed {x | h x ≤ R} := isClosed_le hc continuous_const
  have hd : Dense {x | h x ≤ R} := Measure.dense_of_ae hae
  have : x ∈ closure {x | h x ≤ R} := hd x
  rwa [hcl.closure_eq] at this

/-- A constant source in time. -/
lemma duK_const {q : STV → ℝ≥0∞} {z : STV} (a : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ r ∈ Ioc a z.1, q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) ≤ ENNReal.ofReal (κ * nuM z.2.2)) :
    duK expK a q z ≤ ENNReal.ofReal κ := by
  have hn := nuM_pos z.2.2
  have h1 := duK_exp (β := 0) (q := q) (z := z) hn a (A := ENNReal.ofReal (κ * nuM z.2.2)) ENNReal.ofReal_ne_top fun r hr => by
    simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]; exact h r hr
  simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hn).le]
  congr 1; field_simp

/-- For bounded velocities the operator `𝓛 + ν` is controlled by the polynomially weighted norm. -/
lemma Kt_low (H : CitedInputs) {p : ℝ} (hp : 6 < p) (C : ℝ) : ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ {u e : STV → ℝ} {κ : ℝ} {r x : ℝ}, PB p κ e →
    (∀ᵐ w : Vec3, sM w * u (r, x, w) = e (r, x, w)) → ∀ v : Vec3, nuM v ≤ C → |Kt u (r, x, v)| ≤ Q₀ * κ * (nuM v * wt 4 v) := by
  obtain ⟨Cr, hCr, hrow⟩ := row_all H hp
  have hn := nu0_pos
  have hsA := Real.sqrt_pos.mpr kA_pos
  -- bounded velocities
  set M := |C| / nu0 with hM
  have hM0 : 0 ≤ M := by positivity
  have hvM : ∀ v : Vec3, nuM v ≤ C → ‖v‖ ≤ M := fun v hv => by
    rw [hM, le_div_iff₀ hn]
    calc ‖v‖ * nu0 = nu0 * ‖v‖ := mul_comm _ _
      _ ≤ nu0 * ang v := mul_le_mul_of_nonneg_left (norm_le_ang v) hn.le
      _ ≤ nuM v := nu0_ang v
      _ ≤ |C| := hv.trans (le_abs_self C)
  set σ := (Real.sqrt kA * Real.exp (-M ^ 2 / 4))⁻¹ with hσ
  have hσ0 : 0 < σ := by positivity
  have hsinv : ∀ v : Vec3, ‖v‖ ≤ M → (sM v)⁻¹ ≤ σ := fun v hv => by
    refine inv_anti₀ (by positivity) ?_
    rw [sM_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hsA.le
    have := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith
  refine ⟨σ * Cr, by positivity, fun {u e κ r x} he hae v hv => ?_⟩
  have hκ := he.nonneg
  have hvs := sM_pos v
  have hnv := nuM_pos v
  have h1 : sM v * Kt u (r, x, v) = opR kap e (r, x, v) := by
    rw [← kap_ms u (r, x, v)]
    unfold opR
    refine integral_congr_ae (hae.mono fun w hw => ?_)
    unfold ms
    dsimp only
    rw [hw]
  have h2 : |opR kap e (r, x, v)| ≤ κ * (Cr * (nuM v * wt p v)) := by
    have h3 : ENNReal.ofReal |opR kap e (r, x, v)| ≤ ENNReal.ofReal (κ * (Cr * (nuM v * wt p v))) := by
      refine (opR_abs (l := kbE) (fun v w => ENNReal.ofReal_le_ofReal (kap_abs v w)) e (r, x, v)).trans ?_
      calc lft (kop kbE) (aE e) (r, x, v) ≤ kop kbE (fun w => ENNReal.ofReal κ * wE p w) v := kop_mono (fun w => by
            unfold wE aE; rw [← ENNReal.ofReal_mul hκ]; exact ENNReal.ofReal_le_ofReal (he.2 _)) _
        _ = ENNReal.ofReal κ * kop kbE (wE p) v := kop_const ENNReal.ofReal_ne_top _ _
        _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (Cr * (nuM v * wt p v)) := mul_le_mul_right (hrow _) _
        _ = _ := by rw [← ENNReal.ofReal_mul hκ]
    have hw := wt_pos p v
    have : 0 ≤ Cr := by linarith
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  have h4 : Kt u (r, x, v) = (sM v)⁻¹ * opR kap e (r, x, v) := by rw [← h1, ← mul_assoc, inv_mul_cancel₀ hvs.ne', one_mul]
  rw [h4, abs_mul, abs_of_pos (inv_pos.mpr hvs)]
  have hCr0 : 0 ≤ Cr := by linarith
  calc _ ≤ σ * (κ * (Cr * (nuM v * wt 4 v))) := by
        refine mul_le_mul (hsinv v (hvM v hv)) (h2.trans ?_) (abs_nonneg _) hσ0.le
        have := wt_anti (show (4 : ℝ) ≤ p by linarith) v
        gcongr
    _ = _ := by ring

/-- **The smooth part stays small.** -/
theorem smooth_small (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ {a b δ ε A₁ σ₁ Au : ℝ} {c d₁ u S : STV → ℝ}, 0 < δ → δ ≤ δ₀ → 0 ≤ ε → 0 ≤ A₁ → 0 ≤ σ₁ → PB p ε c → PB p A₁ d₁ →
      PB 4 Au u → Measurable S → (∀ z, |S z| ≤ σ₁ * wt 4 z.2.2) → (∀ t v, Continuous fun x => u (t, x, v)) →
      (∀ z : STV, z.1 ∈ Ico a b → u z = duh a (fun y => Kt u y + Gm (tr δ 4 u) (tr δ 4 u) y + S y) z) →
      (∀ T ≤ b, (∀ z : STV, z.1 ∈ Ico a T → |u z| ≤ δ * wt 4 z.2.2) → ∀ t ∈ Ico a T, ∀ᵐ z : Phase, c (t, z) = d₁ (t, z) + sM z.2 * u (t, z)) →
      C * (ε + A₁ + σ₁) ≤ δ → ∀ z : STV, z.1 ∈ Ico a b → |u z| ≤ C * (ε + A₁ + σ₁) * wt 4 z.2.2 := by
  obtain ⟨CK, hCK, hKr⟩ := hE_row
  obtain ⟨CG, hCG, hGr⟩ := gT_row
  have hn := nu0_pos
  obtain ⟨Q₀, hQ₀, hlow⟩ := Kt_low H hp (8 * CK)
  set C := 2 * (Q₀ + nu0⁻¹) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1 / (8 * CG), C, by positivity, hC0, fun {a b δ ε A₁ σ₁ Au c d₁ u S} hδ hδδ hε hA₁ hσ₁ hc hd₁ hu hSm hS hcont hueq hdec hCδ => ?_⟩
  have hδG : δ * CG ≤ 1 / 8 := by rw [le_div_iff₀ (by positivity)] at hδδ; linarith
  set τ := 1 / (8 * CK) with hτ
  have hτ0 : 0 < τ := by positivity
  set s := ε + A₁ + σ₁ with hs
  have hs0 : 0 ≤ s := by positivity
  have hAu := hu.nonneg
  have hKm : Measurable (Kt u) := Kt_meas hu.1
  -- one step in time
  have hstep : ∀ T ≤ b, (∀ z : STV, z.1 ∈ Ico a T → |u z| ≤ δ * wt 4 z.2.2) →
      ∀ z : STV, z.1 ∈ Ico a (min b (T + τ)) → |u z| ≤ C * s * wt 4 z.2.2 := fun T hTb hT => by
    set T' := min b (T + τ) with hT'
    have hident := hdec T hTb hT
    set e : STV → ℝ := fun z => c z - d₁ z with he
    have heP : PB p (ε + A₁) e := hc.sub hd₁
    set N := Ninf a T' 0 (sg 4) (aE u) with hN
    have hNfin : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sup_of (A := Au) fun z _ => by
      simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]; exact hu.2 z)
    set n := N.toReal with hnn
    have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
    have hNn : N = ENNReal.ofReal n := (ENNReal.ofReal_toReal hNfin).symm
    have hun : ∀ z : STV, z.1 ∈ Ico a T' → |u z| ≤ n * wt 4 z.2.2 := fun z hz => by
      have := sup_to (γ := 0) hn0 (le_of_eq hNn) hz
      simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using this
    -- the bound at one velocity, for almost every `x`
    have hclaim : ∀ t ∈ Ico a T', ∀ v : Vec3, ∀ x : ℝ, |u (t, x, v)| ≤ (3 / 8 * n + (Q₀ + nu0⁻¹) * s) * wt 4 v := fun t ht v => by
      have hw := wt_pos 4 v
      have hnv := nuM_pos v
      refine ae_cont (continuous_abs.comp (hcont t v)) ?_
      -- the low velocities, along almost every path
      have hae : ∀ᵐ x : ℝ, ∀ᵐ r ∂(volume.restrict (Ico a T)), nuM v ≤ 8 * CK → |Kt u (r, x - (t - r) * v 0, v)| ≤ Q₀ * (ε + A₁) * (nuM v * wt 4 v) := by
        have hm : MeasurableSet {q : ℝ × ℝ | nuM v ≤ 8 * CK → |Kt u (q.1, q.2 - (t - q.1) * v 0, v)| ≤ Q₀ * (ε + A₁) * (nuM v * wt 4 v)} := by
          have h1 : Measurable fun q : ℝ × ℝ => |Kt u (q.1, q.2 - (t - q.1) * v 0, v)| := continuous_abs.measurable.comp (hKm.comp (by fun_prop))
          have h2 : MeasurableSet {q : ℝ × ℝ | |Kt u (q.1, q.2 - (t - q.1) * v 0, v)| ≤ Q₀ * (ε + A₁) * (nuM v * wt 4 v)} := measurableSet_le h1 measurable_const
          by_cases hv : nuM v ≤ 8 * CK
          · simpa only [hv, true_imp_iff] using h2
          · simp only [hv, false_imp_iff, ofPred_true, setOf_true, MeasurableSet.univ]
        rw [← Measure.ae_ae_comm hm]
        filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
        have h3 : ∀ᵐ x : ℝ, ∀ᵐ w : Vec3, c (r, x, w) = d₁ (r, x, w) + sM w * u (r, x, w) := Measure.ae_ae_of_ae_prod (hident r hr)
        have h4 : ∀ᵐ x : ℝ, nuM v ≤ 8 * CK → |Kt u (r, x, v)| ≤ Q₀ * (ε + A₁) * (nuM v * wt 4 v) := h3.mono fun x hx hv =>
          hlow heP (hx.mono fun w hw => by simp only [he]; rw [hw]; ring) v hv
        exact (measurePreserving_sub_right volume ((t - r) * v 0)).quasiMeasurePreserving.ae h4
      filter_upwards [hae] with x hx
      set z : STV := (t, x, v) with hz
      have htb : z.1 ∈ Ico a b := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      have hpt : ∀ r ∈ Ioc a t, r ∈ Ico a T' := fun r hr => ⟨hr.1.le, hr.2.trans_lt ht.2⟩
      -- the three sources
      let F₁ : STV → ℝ≥0∞ := fun y => aE (Kt u) y
      let F₂ : STV → ℝ≥0∞ := fun y => aE (Gm (tr δ 4 u) (tr δ 4 u)) y
      let F₃ : STV → ℝ≥0∞ := fun y => aE S y
      have m1 : Measurable F₁ := aE_meas hKm
      have hTr := tr_PB hδ.le 4 hu.1
      have m2 : Measurable F₂ := aE_meas (Gm_meas hTr.1 hTr.1)
      have hu1 : ENNReal.ofReal |u z| ≤ duK expK a F₁ z + duK expK a F₂ z + duK expK a F₃ z := by
        have h1 : ENNReal.ofReal |u z| ≤ duK expK a (fun y => (F₁ y + F₂ y) + F₃ y) z := by
          rw [hueq z htb]
          refine (duh_abs a _ z).trans (duK_mono fun r _ => ?_)
          exact (aE_add (fun y => Kt u y + Gm (tr δ 4 u) (tr δ 4 u) y) S _).trans (add_le_add (aE_add (Kt u) (Gm (tr δ 4 u) (tr δ 4 u)) _) le_rfl)
        rwa [duK_add expK_meas a (show Measurable fun y => F₁ y + F₂ y from m1.add m2) F₃ z, duK_add expK_meas a m1 F₂ z] at h1
      -- the nonlinear term
      have b2 : duK expK a F₂ z ≤ ENNReal.ofReal (1 / 8 * n * wt 4 v) := by
        refine duK_const a (by positivity) fun r hr => ?_
        have hrT := hpt r hr
        refine (Gm_abs hTr.1 hTr _).trans ?_
        calc _ ≤ ENNReal.ofReal δ * gT (fun w => ENNReal.ofReal n * wE 4 w) v := by
              refine mul_le_mul_right (gT_mono (fun w => ?_) _) _
              unfold wE aE; rw [← ENNReal.ofReal_mul hn0]
              exact ENNReal.ofReal_le_ofReal ((tr_le hδ.le 4 u _).trans (hun _ hrT))
          _ = ENNReal.ofReal δ * (ENNReal.ofReal n * gT (wE 4) v) := by rw [gT_const ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal n * ENNReal.ofReal (CG * (nuM v * wt 4 v))) := by gcongr; exact hGr v
          _ ≤ _ := by
              rw [← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul hδ.le]
              refine ENNReal.ofReal_le_ofReal ?_
              calc δ * (n * (CG * (nuM v * wt 4 v))) = (δ * CG) * (n * wt 4 v * nuM v) := by ring
                _ ≤ 1 / 8 * (n * wt 4 v * nuM v) := mul_le_mul_of_nonneg_right hδG (by positivity)
                _ = _ := by ring
      -- the source
      have b3 : duK expK a F₃ z ≤ ENNReal.ofReal (nu0⁻¹ * σ₁ * wt 4 v) := by
        refine duK_const a (by positivity) fun r _ => ENNReal.ofReal_le_ofReal ((hS _).trans ?_)
        have h1 : 1 ≤ nu0⁻¹ * nuM v := by rw [inv_mul_eq_div, one_le_div hn]; exact nu0_le v
        calc σ₁ * wt 4 v ≤ (nu0⁻¹ * nuM v) * (σ₁ * wt 4 v) := le_mul_of_one_le_left (by positivity) h1
          _ = _ := by ring
      -- the linear term
      have hKn : ∀ r ∈ Ioc a t, |Kt u (r, x - (t - r) * v 0, v)| ≤ CK * n * wt 4 v := fun r hr => by
        have h1 : ENNReal.ofReal |Kt u (r, x - (t - r) * v 0, v)| ≤ ENNReal.ofReal (CK * n * wt 4 v) := by
          refine (Kt_abs u _).trans ?_
          calc _ ≤ kop hE (fun w => ENNReal.ofReal n * wE 4 w) v := kop_mono (fun w => by
                unfold wE aE; rw [← ENNReal.ofReal_mul hn0]; exact ENNReal.ofReal_le_ofReal (hun _ (hpt r hr))) _
            _ = ENNReal.ofReal n * kop hE (wE 4) v := kop_const ENNReal.ofReal_ne_top _ _
            _ ≤ ENNReal.ofReal n * ENNReal.ofReal (CK * wt 4 v) := mul_le_mul_right (hKr v) _
            _ = _ := by rw [← ENNReal.ofReal_mul hn0]; congr 1; ring
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      let G₁ : STV → ℝ≥0∞ := fun _ => ENNReal.ofReal ((Q₀ * (ε + A₁) * wt 4 v + 1 / 8 * n * wt 4 v) * nuM v)
      let G₂ : ℝ → ℝ≥0∞ := (Ici T).indicator fun _ => ENNReal.ofReal (CK * n * wt 4 v)
      have b1 : duK expK a F₁ z ≤ ENNReal.ofReal (Q₀ * (ε + A₁) * wt 4 v + 1 / 8 * n * wt 4 v) + ENNReal.ofReal (1 / 8 * n * wt 4 v) := by
        have h1 : duK expK a F₁ z ≤ duK expK a (fun y => G₁ y + G₂ y.1) z := by
          unfold duK
          refine lintegral_mono_ae ?_
          have hx2 : ∀ᵐ r ∂(volume.restrict (Ioc a t)), r < T → nuM v ≤ 8 * CK → |Kt u (r, x - (t - r) * v 0, v)| ≤ Q₀ * (ε + A₁) * (nuM v * wt 4 v) := by
            rw [ae_restrict_iff' measurableSet_Ico] at hx
            rw [ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [hx] with r hr hrt hrT hv
            exact hr ⟨hrt.1.le, hrT⟩ hv
          filter_upwards [hx2, ae_restrict_mem measurableSet_Ioc] with r hr hrt
          refine mul_le_mul_right ?_ _
          change ENNReal.ofReal |Kt u (r, x - (t - r) * v 0, v)| ≤ G₁ z + G₂ r
          by_cases hrT : r < T
          · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
            by_cases hv : nuM v ≤ 8 * CK
            · refine (hr hrT hv).trans ?_
              have : 0 ≤ 1 / 8 * n * wt 4 v * nuM v := by positivity
              nlinarith
            · push Not at hv
              refine (hKn r hrt).trans ?_
              have h2 : CK * n * wt 4 v ≤ 1 / 8 * n * wt 4 v * nuM v := by
                have h3 : 0 ≤ n * wt 4 v := by positivity
                nlinarith
              have : 0 ≤ Q₀ * (ε + A₁) * wt 4 v * nuM v := by positivity
              nlinarith
          · refine le_add_left ?_
            simp only [G₂]
            rw [indicator_of_mem (show r ∈ Ici T from not_lt.mp hrT)]
            exact ENNReal.ofReal_le_ofReal (hKn r hrt)
        have h2 : duK expK a (fun y => G₂ y.1) z ≤ ENNReal.ofReal (1 / 8 * n * wt 4 v) := by
          unfold duK
          calc _ ≤ ∫⁻ r in Ioc a t, G₂ r := by
                refine setLIntegral_mono' measurableSet_Ioc fun r hr => mul_le_of_le_one_left bot_le ?_
                unfold expK
                rw [ENNReal.ofReal_le_one]
                exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (nuM_pos _).le (sub_nonneg.mpr hr.2)))
            _ ≤ ∫⁻ r, (Icc T t).indicator (fun _ => ENNReal.ofReal (CK * n * wt 4 v)) r := by
                rw [← lintegral_indicator measurableSet_Ioc]
                refine lintegral_mono fun r => ?_
                by_cases hr : r ∈ Ioc a t
                · rw [indicator_of_mem hr]
                  by_cases hrT : r ∈ Ici T
                  · simp only [G₂]; rw [indicator_of_mem hrT, indicator_of_mem (show r ∈ Icc T t from ⟨hrT, hr.2⟩)]
                  · simp only [G₂]; rw [indicator_of_notMem hrT]; exact bot_le
                · rw [indicator_of_notMem hr]; exact bot_le
            _ = ENNReal.ofReal (CK * n * wt 4 v) * ENNReal.ofReal (t - T) := by
                rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
            _ ≤ _ := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have h3 : t - T ≤ τ := by have := ht.2.trans_le (min_le_right b (T + τ)); linarith
                calc CK * n * wt 4 v * (t - T) ≤ CK * n * wt 4 v * τ := mul_le_mul_of_nonneg_left h3 (by positivity)
                  _ = _ := by rw [hτ]; field_simp
        calc _ ≤ _ := h1
          _ = duK expK a G₁ z + duK expK a (fun y => G₂ y.1) z := duK_add expK_meas a (measurable_const : Measurable G₁) (fun y => G₂ y.1) z
          _ ≤ _ := add_le_add (duK_const a (by positivity) fun r _ => le_rfl) h2
      have hall := hu1.trans (add_le_add (add_le_add b1 b2) b3)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hall
      refine hall.trans ?_
      have h5 : Q₀ * (ε + A₁) ≤ Q₀ * s := mul_le_mul_of_nonneg_left (by rw [hs]; linarith) hQ₀.le
      have h6 : nu0⁻¹ * σ₁ ≤ nu0⁻¹ * s := mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (inv_pos.mpr hn).le
      calc _ = (3 / 8 * n + (Q₀ * (ε + A₁) + nu0⁻¹ * σ₁)) * wt 4 v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hw.le
    -- the supremum
    have hR0 : 0 ≤ 3 / 8 * n + (Q₀ + nu0⁻¹) * s := by positivity
    have hNle : n ≤ 3 / 8 * n + (Q₀ + nu0⁻¹) * s := by
      have h1 : N ≤ ENNReal.ofReal (3 / 8 * n + (Q₀ + nu0⁻¹) * s) := sup_of fun z hz => by
        simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]; exact hclaim z.1 hz z.2.2 z.2.1
      rw [hNn] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hR0).mp h1
    intro z hz
    refine (hun z hz).trans (mul_le_mul_of_nonneg_right ?_ (wt_pos 4 _).le)
    have : 0 ≤ (Q₀ + nu0⁻¹) * s := by positivity
    rw [hC]; linarith
  -- induction over the steps
  have hind : ∀ m : ℕ, ∀ z : STV, z.1 ∈ Ico a (min b (a + m * τ)) → |u z| ≤ C * s * wt 4 z.2.2 := fun m => by
    induction m with
    | zero =>
      intro z hz
      have h1 := hz.2.trans_le (min_le_right b _)
      push_cast at h1
      exact absurd hz.1 (by linarith)
    | succ m ih =>
      intro z hz
      have h2 := hstep (min b (a + m * τ)) (min_le_left _ _) (fun z hz => (ih z hz).trans (mul_le_mul_of_nonneg_right hCδ (wt_pos 4 _).le)) z
      refine h2 ⟨hz.1, hz.2.trans_le (le_min (min_le_left _ _) ?_)⟩
      rcases le_total b (a + m * τ) with h3 | h3
      · rw [min_eq_left h3]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h3]; refine (min_le_right _ _).trans (le_of_eq ?_); push_cast; ring
  intro z hz
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / τ)
  refine hind m z ⟨hz.1, lt_min hz.2 ?_⟩
  rw [div_lt_iff₀ hτ0] at hm
  linarith [hz.2]

end DiffusionWaves.SplitAux
