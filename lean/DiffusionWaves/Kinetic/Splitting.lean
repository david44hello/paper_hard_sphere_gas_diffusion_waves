-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Defs

public import DiffusionWaves.Line.Bound

public import DiffusionWaves.Line.Unit

public import DiffusionWaves.Kinetic.SplitSource

public import DiffusionWaves.Kinetic.SplitTime

public import DiffusionWaves.Kinetic.SplitPath

public import DiffusionWaves.Kinetic.SplitTame

public import DiffusionWaves.Kinetic.SplitSmall

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler SplitAux

open scoped ENNReal Topology

set_option maxHeartbeats 1600000 in
/-- **Lemma 5.2:** the splitting of a gas near `M` into a rough part and a smooth part. The constants do not depend on `a` and `b`. -/
theorem split_exists (H : CitedInputs) {p P h : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 ≤ h) :
    ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ εs ∈ Ioc (0 : ℝ) ε₀, ∀ (a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      0 ≤ a → a < b →
      IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
      (∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal εs) → ∃ d₁ g s, Split p γ C εs a b f d₁ g s := by
  have hp0 : 0 ≤ p := by linarith
  have hn0 := nu0_pos
  have hn1 := nu1_pos
  obtain ⟨γ, B, ε₁, ε₂, Cr, hγ0, hγ1, -, hB, hε₁, hε₂, hε₂1, hCr, hrough⟩ := rough_exists H hp
  obtain ⟨φ, hφ, hφT⟩ := exists_mol hε₁
  obtain ⟨Cs, hCs, hsupp, hsrc⟩ := src_facts hp hB hφ hφT
  obtain ⟨Ct, hCt, htime⟩ := src_time H hp hB hφ hφT
  obtain ⟨l, δt, hl, hδt, -, htr⟩ := trunc_exists
  obtain ⟨δs, Cm, hδs, hCm, hsmall⟩ := smooth_small H hp
  obtain ⟨Kd, δd, hKd, hδd, hdec⟩ := decomp_step H hp
  obtain ⟨δq, hδq, hsq⟩ := smooth_sq
  obtain ⟨Ce, hCe, hent⟩ := sq_of_ent hp hh
  have hB0 : 0 < B := by linarith
  have hCr0 : 0 < Cr := by linarith
  have hCs0 : 0 < Cs := by linarith
  obtain ⟨MR, hMR⟩ : ∃ MR, MR = nu0⁻¹ * (Cr * (1 + Ce)) ^ 2 := ⟨_, rfl⟩
  have hMR0 : 0 < MR := by rw [hMR]; positivity
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = Ce + MR + nu1 * (1 + Cs) * Cs * MR := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ nu1 * (1 + Cs) * Cs * MR := by positivity
  obtain ⟨Cq, hCq, hsq'⟩ := hsq M₁ (by rw [hM₁]; positivity)
  -- the size of the smooth part
  obtain ⟨δ, hδ0, hδδt, hδδs, hδδq, hδδd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δt ∧ δ ≤ δs ∧ δ ≤ δq ∧ Kd * δ ≤ δd / 2 := by
    refine ⟨min (min δt δs) (min δq (δd / (2 * Kd))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc Kd * _ ≤ Kd * (δd / (2 * Kd)) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hKd.le
      _ = δd / 2 := by field_simp
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + Cr + Cs * Cr := ⟨_, rfl⟩
  have hsr : 0 < Cs * Cr := by positivity
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨ε₀, hε₀0, hε₀1, hε₀2, hε₀d, hε₀m, hε₀W⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ε₀ ≤ ε₂ ∧ W * ε₀ ≤ δd / 2 ∧ Cm * (W * ε₀) ≤ δ ∧ W * ε₀ ≤ 1 := by
    have hx : 0 < min (min (1 / 2) ε₂) (min (δd / (2 * W)) (min (δ / (Cm * W)) (1 / W))) := by positivity
    refine ⟨_, hx, ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_, ?_⟩
    · calc _ ≤ W * (δd / (2 * W)) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hW0.le
        _ = δd / 2 := by field_simp
    · calc _ ≤ Cm * (W * (δ / (Cm * W))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hW0.le) hCm.le
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        _ = δ := by field_simp
    · calc _ ≤ W * (1 / W) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hW0.le
        _ = 1 := by field_simp
  -- the constant
  have hCmW : 0 < Cm * W := by positivity
  have hCsCe : 0 < Cs * Ce := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = Cr + MR + Cm * W + Cq + Cs + Cs * Cr + Cs * Ce + Ct := ⟨_, rfl⟩
  have cCr : Cr ≤ C := by rw [hC]; linarith
  have cMR : MR ≤ C := by rw [hC]; linarith
  have cCm : Cm * W ≤ C := by rw [hC]; linarith
  have cCq : Cq ≤ C := by rw [hC]; linarith
  have cCs : Cs ≤ C := by rw [hC]; linarith
  have cCsr : Cs * Cr ≤ C := by rw [hC]; linarith
  have cCse : Cs * Ce ≤ C := by rw [hC]; linarith
  have cCt : Ct ≤ C := by rw [hC]; linarith
  refine ⟨γ, ⟨hγ0, hγ1⟩, C, hCr.trans cCr, ε₀, ⟨hε₀0, hε₀1⟩, fun εs hεs a b f f₀ ha hab hf _ hfe hnear => ?_⟩
  obtain ⟨hεs0, hεsε⟩ := hεs
  have hεs1 : εs ≤ 1 := hεsε.trans hε₀1.le
  have hWε : W * εs ≤ W * ε₀ := mul_le_mul_of_nonneg_left hεsε hW0.le
  -- the perturbation, bounded at every point
  have hfm : Measurable fun z : STV => f z.1 z.2 - stdGas z.2.2 := by
    have h1 : Measurable fun z : STV => f z.1 z.2 := hf.meas
    exact h1.sub (std_meas.comp (by fun_prop))
  obtain ⟨c, hc⟩ : ∃ c : STV → ℝ, c = win a b (tr εs p fun z => f z.1 z.2 - stdGas z.2.2) := ⟨_, rfl⟩
  have hcm : Measurable c := by rw [hc]; exact win_meas (tr_PB hεs0.le p hfm).1
  have hcP : PB p εs c := ⟨hcm, fun z => by
    by_cases hz : z.1 ∈ Ico a b
    · rw [hc, win_on hz]; exact (tr_PB hεs0.le p hfm).2 z
    · rw [hc, win_off hz, abs_zero]; exact mul_nonneg hεs0.le (wt_pos _ _).le⟩
  have hcf : ∀ t ∈ Ico a b, ∀ᵐ z : Phase, c (t, z) = f t z - stdGas z.2 := fun t ht => by
    filter_upwards [ae_wt hεs0.le (hnear t ht)] with z hz
    rw [hc, win_on (z := (t, z)) ht]
    exact tr_eq (z := (t, z)) hz
  have hnon : ∀ z, 0 ≤ stdGas z.2.2 + c z := fun z => by
    have hM := std_pos z.2.2
    by_cases hz : z.1 ∈ Ico a b
    · have h1 : 0 ≤ f z.1 z.2 := hf.nonneg z.1 (ha.trans hz.1) z.2
      have h2 : 0 ≤ εs * wt p z.2.2 := mul_nonneg hεs0.le (wt_pos _ _).le
      rw [hc, win_on hz]
      unfold tr
      have h3 : -stdGas z.2.2 ≤ max (-(εs * wt p z.2.2)) (min (εs * wt p z.2.2) (f z.1 z.2 - stdGas z.2.2)) :=
        le_max_of_le_right (le_min (by linarith) (by linarith))
      linarith
    · rw [hc, win_off hz, add_zero]; exact hM.le
  -- the datum at the time `a`
  have haI : a ∈ Ico a b := ⟨le_rfl, hab⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (phaseNorm p fun z => f a z - eqGas 1 0 1 z).toReal := ⟨_, rfl⟩
  have hDfin : (phaseNorm p fun z => f a z - eqGas 1 0 1 z) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnear a haI)
  have hDe : (phaseNorm p fun z => f a z - eqGas 1 0 1 z) = ENNReal.ofReal D := by rw [hD, ENNReal.ofReal_toReal hDfin]
  have hD0 : 0 ≤ D := by rw [hD]; exact ENNReal.toReal_nonneg
  have hDε : D ≤ εs := by rw [hD]; exact ENNReal.toReal_le_of_le_ofReal hεs0.le (hnear a haI)
  have hCrD : Cr * D ≤ Cr * εs := mul_le_mul_of_nonneg_left hDε hCr0.le
  have hCrε : Cr * εs ≤ W * εs := mul_le_mul_of_nonneg_right (by rw [hW]; linarith) hεs0.le
  have hA1 : Cr * D ≤ 1 := by linarith
  have hA0 : 0 ≤ Cr * D := mul_nonneg hCr0.le hD0
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : Phase → ℝ, d₀ = fun z => tr D p (fun z => f z.1 z.2 - stdGas z.2.2) (a, z) := ⟨_, rfl⟩
  have hd₀m : Measurable d₀ := by rw [hd₀]; exact (tr_PB hD0 p hfm).1.comp measurable_prodMk_left
  have hd₀b : ∀ z, |d₀ z| ≤ D * wt p z.2 := fun z => by rw [hd₀]; exact (tr_PB hD0 p hfm).2 (a, z)
  have hd₀f : ∀ᵐ z : Phase, d₀ z = f a z - stdGas z.2 := by
    filter_upwards [ae_wt hD0 hDe.le] with z hz
    rw [hd₀]; exact tr_eq (z := (a, z)) hz
  have hd₀e : (∫⁻ z : Phase, ENNReal.ofReal (ang z.2 ^ (p + 2) * d₀ z ^ 2)) ≤ ENNReal.ofReal Ce :=
    hent hf hfe a ha d₀ hd₀f fun z => (hd₀b z).trans (mul_le_of_le_one_left (wt_pos _ _).le (hDε.trans hεs1))
  -- the rough part
  obtain ⟨d₁, hd₁m, hd₁0, hd₁eq, hd₁b, hd₁n⟩ := hrough φ hφ hεs0.le (hεsε.trans hε₀2) hD0 (hDε.trans (hεsε.trans hε₀2)) hCe.le c hcP d₀ hd₀m hd₀b hd₀e
  have hd₁t : ∀ t ∈ Ico a b, ∀ x v, |d₁ (t, x, v)| ≤ Cr * D * Real.exp (-(γ * (t - a))) * wt p v := fun t ht x v => by
    rw [mul_assoc (Cr * D)]; exact hd₁b (t, x, v) ht
  have hexp : ∀ t ∈ Ico a b, Real.exp (-(γ * (t - a))) ≤ 1 := fun t ht => Real.exp_le_one_iff.2 (by nlinarith [ht.1])
  have hd₁P : PB p (Cr * D) d₁ := ⟨hd₁m, fun z => by
    by_cases hz : z.1 ∈ Ico a b
    · refine (hd₁b z hz).trans (mul_le_mul_of_nonneg_left ?_ hA0)
      exact mul_le_of_le_one_left (wt_pos _ _).le (hexp z.1 hz)
    · rw [hd₁0 z hz, abs_zero]; exact mul_nonneg hA0 (wt_pos _ _).le⟩
  have hrint := rough_int (p := p) (by positivity) hd₁n
  rw [← hMR] at hrint
  -- the source
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB0
  have hK0 : ∀ z : STV, z.1 ∉ Ico a b → opR (kS B) d₁ z = 0 := fun z hz => by
    unfold opR
    have : ∀ w, kS B z.2.2 w * d₁ (z.1, z.2.1, w) = 0 := fun w => by rw [hd₁0 (z.1, z.2.1, w) hz, mul_zero]
    simp only [this, integral_zero]
  have hKfin := kern_fin (l := l) hp0 (by positivity) hCb.le hl.le hγ0.le hk hd₁m (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd₁n)
  obtain ⟨σ, hσ, hσe⟩ := src_curve (a := a) (b := b) hl.le (Bd.opR hk (hd₁P.bd hp0)) hK0 (by positivity : 0 ≤ 2 * B) (fun z hz => kS_out hB0 d₁ (not_le.2 hz)) hKfin hφT
  have hS : ∀ z, ev (σ 0) z = src φ B d₁ z.1 z.2.1 z.2.2 := fun z => by rw [hσe, zero_add]; rfl
  have hσt : ∀ x z, ev (σ x) z = ev (σ 0) (z.1, x + z.2.1, z.2.2) := fun x z => by rw [hσe, hσe]; simp only [zero_add]
  have hsm : ∀ t ∈ Ico a b, _ := fun t ht => hsrc d₁ hd₁m t (Cr * D * Real.exp (-(γ * (t - a)))) (by positivity) (hd₁t t ht)
  have hSw : ∀ z, |ev (σ 0) z| ≤ Cs * (Cr * D) * wt 4 z.2.2 := fun z => by
    have h4 := (wt_pos 4 z.2.2).le
    by_cases hz : z.1 ∈ Ico a b
    · rw [hS]
      refine ((hsm z.1 hz).2.1 z.2.1 z.2.2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCs0.le) h4)
      exact mul_le_of_le_one_right hA0 (hexp z.1 hz)
    · rw [ev_off (σ 0) hz, abs_zero]; positivity
  have hSm : Measurable (ev (σ 0)) := ev_meas _
  -- the smooth part
  obtain ⟨⟨oL, oK, oG, h1, h2, h3, h4, h5⟩, hex, hlip⟩ := htr (a := a) (b := b) hδ0 hδδt
  obtain ⟨g, hg⟩ := hex (σ 0)
  have hgP := ev4_PB hl.le g
  have hcont : ∀ t v, Continuous fun x => ev g (t, x, v) := fun t v => hg.cont hσ.continuous hσt hlip t v
  have hueq : ∀ z : STV, z.1 ∈ Ico a b → ev g z = duh a (fun y => Kt (ev g) y + Gm (tr δ 4 (ev g)) (tr δ 4 (ev g)) y + ev (σ 0) y) z := fun z hz => by
    rw [hg z, win_on hz]
  have hSeq : ∀ z, sM z.2.2 * ev (σ 0) z = cvR φ (opR (kS B) d₁) z := fun z => by
    rw [hS]; unfold src; rw [mul_inv_cancel_left₀ (sM_pos _).ne']
  have hceq := sol_eq H hp hf ha hcP hcf hnon hd₀f
  have hsum : εs + Cr * D + Cs * (Cr * D) ≤ W * εs := by
    have : Cs * (Cr * D) ≤ Cs * (Cr * εs) := mul_le_mul_of_nonneg_left hCrD hCs0.le
    rw [hW]; linarith
  have hident : ∀ T ≤ b, (∀ z : STV, z.1 ∈ Ico a T → |ev g z| ≤ δ * wt 4 z.2.2) → ∀ t ∈ Ico a T, ∀ᵐ z : Phase, c (t, z) = d₁ (t, z) + sM z.2 * ev g (t, z) :=
    fun T hT hub => hdec hB0 hδ0 hφ hcP hd₁P (ev_meas g) hSm hT (by
      have : 0 ≤ Cs * (Cr * D) := mul_nonneg hCs0.le hA0
      linarith) hceq hd₁eq hueq hSeq hub
  have hsz : Cm * (εs + Cr * D + Cs * (Cr * D)) ≤ Cm * W * εs := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hCm.le
  have hszδ : Cm * (εs + Cr * D + Cs * (Cr * D)) ≤ δ := hsz.trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hWε hCm.le).trans hε₀m)
  have hgsm := hsmall hδ0 hδδs hεs0.le hA0 (mul_nonneg hCs0.le hA0) hcP hd₁P hgP hSm hSw hcont hueq hident hszδ
  have hgδ : PB 4 δ (ev g) := ⟨ev_meas g, fun z => by
    by_cases hz : z.1 ∈ Ico a b
    · exact (hgsm z hz).trans (mul_le_mul_of_nonneg_right hszδ (wt_pos _ _).le)
    · rw [ev_off g hz, abs_zero]; exact mul_nonneg hδ0.le (wt_pos _ _).le⟩
  have htrg : tr δ 4 (ev g) = ev g := funext fun z => tr_eq (hgδ.2 z)
  have hg' : ∀ z, ev g z = win a b (duh a fun y => Kt (ev g) y + Gm (ev g) (ev g) y + ev (σ 0) y) z := fun z => by
    have := hg z; rwa [htrg] at this
  have hueq' : ∀ z : STV, z.1 ∈ Ico a b → ev g z = duh a (fun y => Kt (ev g) y + Gm (ev g) (ev g) y + ev (σ 0) y) z := fun z hz => by
    rw [hg' z, win_on hz]
  have hdecb := hident b le_rfl fun z _ => hgδ.2 z
  obtain ⟨hgsmooth, hgder⟩ := smooth_derivs oL oK oG h1 h2 h3 h4 h5 hσ hσt hgδ hg'
  -- the square mean of the smooth part
  have hsuppS : ∀ z : STV, Cs ≤ ‖z.2.2‖ → ev (σ 0) z = 0 := fun z hz => by rw [hS]; exact hsupp d₁ _ _ _ hz
  have hSj : ∀ t ∈ Ico a b, (∫⁻ z : Phase, ENNReal.ofReal (ev (σ 0) (t, z) ^ 2)) ≤ ENNReal.ofReal Cs * ∫⁻ z : Phase, ENNReal.ofReal (d₁ (t, z) ^ 2) := fun t ht => by
    simp only [hS]
    exact (hsm t ht).2.2 0 (by norm_num)
  obtain ⟨hI1, hI2⟩ := src_I2 hp0 hγ0.le hCs0.le hsuppS hSj hrint
  have hcsq : ∀ t ∈ Ico a b, (∫⁻ z : Phase, aE c (t, z) ^ 2) ≤ ENNReal.ofReal M₁ := fun t ht => by
    have h6 := hent hf hfe t (ha.trans ht.1) (fun z => c (t, z)) (hcf t ht) fun z => (hcP.2 (t, z)).trans (mul_le_of_le_one_left (wt_pos _ _).le hεs1)
    refine (lintegral_mono fun z => ?_).trans (h6.trans (ENNReal.ofReal_le_ofReal (by rw [hM₁]; linarith)))
    rw [aE_sq]; exact sq_le_ang (by linarith) z.2 _
  have hgsq : ∀ t ∈ Ico a b, (∫⁻ z : Phase, aE (ev g) (t, z) ^ 2) ≤ ENNReal.ofReal Cq :=
    hsq' hl hδ0.le hδδq hcm hd₁m hSm hgδ hueq' hdecb (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ev4_L2 g)) hcsq
      (hI1.trans (ENNReal.ofReal_le_ofReal (by rw [hM₁]; linarith))) (hI2.trans (ENNReal.ofReal_le_ofReal (by rw [hM₁]; linarith)))
  have hrsq : ∀ t : ℝ, (∫⁻ z : Phase, ENNReal.ofReal (d₁ (t, z) ^ 2)) ≤ roughSq p (fun t z => d₁ (t, z)) t := fun t =>
    lintegral_mono fun z => sq_le_ang (by linarith) z.2 _
  have hCsC : ENNReal.ofReal Cs ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal cCs
  have hKm : Measurable (opR (kS B) d₁) := opR_meas (kS_meas B) hd₁m
  have hangwt : ∀ v : Vec3, ang v ^ 4 * wt 4 v = 1 := fun v => by
    have := wt_cancel 4 v
    rwa [show ang v ^ (4 : ℝ) = ang v ^ 4 by norm_cast] at this
  obtain ⟨s', hs'm, hs'i, hs'b⟩ := htime hab hεs1 hA1 hcP hd₁P hd₀m (fun z => (hd₀b z).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD0 hCr) (wt_pos _ _).le)) hd₁eq
  refine ⟨fun t z => d₁ (t, z), fun t x v => ev g (t, x, v), src φ B d₁, ?_⟩
  exact {
    meas_d₁ := hd₁m
    meas_g := ev_meas g
    meas_s := by
      have h6 : Measurable fun z : STV => (sM z.2.2)⁻¹ * cvR φ (opR (kS B) d₁) z :=
        (sM_meas.comp (by fun_prop : Measurable fun z : STV => z.2.2)).inv.mul (cvR_meas hφ.meas hKm)
      exact h6
    decomp := fun t ht => by
      filter_upwards [hcf t ht, hdecb t ht] with z hz1 hz2
      rw [← hz2, hz1]; rfl
    rough_sup := fun t ht => by
      have h6 : phaseNorm p (fun z => d₁ (t, z)) ≤ ENNReal.ofReal (Cr * D * Real.exp (-(γ * (t - a)))) := norm_of_wt fun z => hd₁t t ht z.1 z.2
      refine h6.trans ?_
      rw [hDe, ← ENNReal.ofReal_mul (mul_nonneg (hCr0.le.trans cCr) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right cCr (mul_nonneg hD0 (Real.exp_pos (-(γ * (t - a)))).le)
      linarith
    rough_sq := hrint.trans (ENNReal.ofReal_le_ofReal cMR)
    g_zero := fun x v => by rw [hueq' (a, x, v) haI]; unfold duh; simp
    g_sup := fun t ht x v => by
      have h6 := hgsm (t, x, v) ht
      calc ang v ^ 4 * |ev g (t, x, v)| ≤ ang v ^ 4 * (Cm * W * εs * wt 4 v) := by
            refine mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_right hsz (wt_pos _ _).le)) (by have := ang_pos v; positivity)
        _ = Cm * W * εs * (ang v ^ 4 * wt 4 v) := by ring
        _ ≤ C * εs := by rw [hangwt, mul_one]; exact mul_le_mul_of_nonneg_right cCm hεs0.le
    g_sq := fun t ht => by
      have h6 : Measurable fun z : Phase => ev g (t, z) ^ 2 := ((ev_meas g).comp measurable_prodMk_left).pow_const 2
      have h7 := (int_of_lint h6 (fun z => sq_nonneg _) hCq.le (by simpa only [aE_sq] using hgsq t ht)).2
      unfold psq
      simp only [pow_zero, one_mul]
      exact h7.trans cCq
    g_smooth := fun t _ v => hgsmooth t v
    g_tame := fun j T hT => by
      obtain ⟨u, q, huq, hu⟩ := hgder j
      obtain ⟨Bt, h6, h7⟩ := tame_of_lift hl (u := u) (q := q) (fun z => by rw [huq, h1]) hT
      have h8 : ∀ (t x : ℝ) (v : Vec3), (dX^[j] fun x v => ev g (t, x, v)) x v = ev u (t, x, v) := fun t x v => hu (t, x, v)
      refine ⟨Bt, fun t ht => ?_, ?_⟩
      · obtain ⟨h9, h10, h11⟩ := h6 t ht
        refine ⟨fun x v => by rw [h8]; exact h9 x v, ?_, ?_⟩
        · simp only [h8]; exact h10
        · unfold psq; simp only [h8]; exact h11
      · simp only [h8]; exact h7
    s_supp := fun t x v hv => hsupp d₁ t x v (cCs.trans hv)
    s_smooth := fun t ht v => (hsm t ht).1 v
    s_sup := fun t ht x v => by
      have h6 := (hsm t ht).2.1 x v
      have hE := Real.exp_pos (-(γ * (t - a)))
      refine h6.trans ?_
      calc Cs * (Cr * D * Real.exp (-(γ * (t - a)))) * wt 4 v ≤ Cs * (Cr * D * Real.exp (-(γ * (t - a)))) * 1 :=
            mul_le_mul_of_nonneg_left (wt_le_one (by norm_num) v) (by positivity)
        _ = Cs * Cr * D * Real.exp (-(γ * (t - a))) := by ring
        _ ≤ C * Real.exp (-(γ * (t - a))) := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hsr.le (hDε.trans hεs1)).trans cCsr) hE.le
    s_sq := fun j hj t ht => ((hsm t ht).2.2 j hj).trans (mul_le_mul' hCsC (hrsq t))
    s_start := by
      have h6 : ∀ z, d₁ (a, z) = d₀ z := fun z => by
        rw [hd₁eq (a, z) haI]; unfold fre duh; simp
      refine ((hsm a haI).2.2 0 (by norm_num)).trans ?_
      calc _ ≤ ENNReal.ofReal Cs * ENNReal.ofReal Ce := by
            refine mul_le_mul_right ((lintegral_mono fun z => ?_).trans hd₀e) _
            rw [h6]; exact sq_le_ang (by linarith) z.2 _
        _ ≤ _ := by rw [← ENNReal.ofReal_mul hCs0.le]; exact ENNReal.ofReal_le_ofReal cCse
    s_time := ⟨s', hs'm, hs'i, fun t ht => (hs'b t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal cCt) le_rfl)⟩
    eq := fun x v t ht => by
      have h6 := path_eq H hgδ (ev4'_bd hl.le (σ 0)) hueq' x v ht
      simp only [hS] at h6
      exact h6 }

end DiffusionWaves
