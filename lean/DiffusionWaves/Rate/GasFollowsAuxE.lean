-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.GasFollowsAuxC

public import DiffusionWaves.Rate.GasFollowsAuxD

public import DiffusionWaves.Kinetic.GasLeFluidAuxL

import Mathlib.Tactic

@[expose] public section

/-!
# The gas and the waves at the end of a long quiet interval
-/

namespace DiffusionWaves.GW

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The distance between the fluid of the gas and the amplitudes. -/
noncomputable def fd (V : FluidPar) (ts : ℝ) (f : ℝ → Phase → ℝ) (α : Fin 5 → ℝ → ℝ → ℝ) (r x : ℝ) : ℝ :=
  |(gasFlow V ts f).rp V r (massY ts f r x) - α 0 r x| + |(gasFlow V ts f).rm V r (massY ts f r x) - α 1 r x| +
    |(gasFlow V ts f).S r (massY ts f r x) - α 2 r x| + |(gasFlow V ts f).w₁ r (massY ts f r x) - α 3 r x| +
      |(gasFlow V ts f).w₂ r (massY ts f r x) - α 4 r x|

/-- **The integral of the difference over a ball.** -/
lemma late_dif {p γ C₀ CE c₂ e₀ G : ℝ} (hp : 6 < p) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hG : 0 < G) (he₀ : cq p * e₀ ≤ 1 / 50) (R : ℝ)
    (hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 4 * ((t - a) / 16)) t, ∀ q, nn 0 (Dg a t g 1 r q) ≤ ENNReal.ofReal (G * ε ^ 3))
    (ho : ∀ κ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 5 * ((t - a) / 16)) t, ∀ᵐ x : ℝ,
        nn 0 (fun v => Dg a t g 0 r x v - Proj (Dg a t g 0 r x) v) ≤ ENNReal.ofReal ((κ * ε) ^ 2)) :
    ∃ K ≥ (1 : ℝ), ∀ κ ∈ Ioc (0 : ℝ) 1, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ (V : FluidPar), V.γ = 5 / 3 → ∀ (ts : ℝ) (α : Fin 5 → ℝ → ℝ → ℝ), Wv α ε (t - ε⁻¹) t →
        (∀ r ∈ Icc (t - ε⁻¹) t, ∀ x, fd V ts f α r x ≤ κ * ε) → ∀ r ∈ Icc (t - ε⁻¹) t, ∀ x, ∫ w in bll R, |dif g α r x w| ≤ K * (κ * ε) := by
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨Km, hKm, hm⟩ := mom_wave hp C₀ hC0.le
  obtain ⟨Kb, hKb, hb⟩ := ball_wave R
  have hKm0 : 0 < Km := by linarith
  have hKb0 : 0 < Kb := by linarith
  set Cs := C₀ * (1 + C₀) ^ 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  refine ⟨Kb * (5 * Km), by nlinarith, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := hκ.1
  filter_upwards [hd, ho κ hκ0, late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ ^ 2 / G by positivity), Ioo_mem_nhdsGT (show (0 : ℝ) < κ / Cs by positivity),
    Ioo_mem_nhdsGT hκ0, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)] with ε hdε hoε hs hε c1 c2 c3 c4 a b t f f₀ d₁ g s h V hV ts α hα hU r hr
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, w3, -⟩ := h.wid hε
  have ht := h.tb
  have r1 : a + 8 * ((t - a) / 16) ≤ r := by linarith [hr.1]
  have rT : r ∈ Icc a t := ⟨by linarith, hr.2⟩
  have rb : r ∈ Ico a b := ⟨rT.1, hr.2.trans_lt ht.2⟩
  have r0 : 0 < r := by linarith [h.gs.ha]
  have b1 : G * ε ≤ κ ^ 2 := by have := c1.2.le; rw [le_div_iff₀ hG] at this; linarith
  have b2 : Cs * ε ≤ κ := by have := c2.2.le; rw [le_div_iff₀ hCs0] at this; linarith
  have e4 : ε ^ 4 ≤ ε * ε := by
    calc ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      _ = _ := pow_two _
  have b0 : ε * ε ≤ κ * ε := mul_le_mul_of_nonneg_right c3.2.le hε0.le
  have b3 : ε ^ 4 ≤ κ * ε := e4.trans b0
  have b4 : Cs * ε ^ 4 ≤ κ * ε := by
    calc _ ≤ Cs * (ε * ε) := by gcongr
      _ = Cs * ε * ε := by ring
      _ ≤ _ := by gcongr
  have hroot := root_small hκ0 hε0 b1
  have hGe : 0 ≤ G * ε ^ 3 := by positivity
  have hκε : 0 < κ * ε := by positivity
  have e0 : Dg a t g 0 r = g r := funext fun x => Dg_mem rT 0 x
  have mom : ∀ (k : Fin 9), k ≤ 4 → ∀ x, |mg (g r x) k - lm (fun i => α i r x) k| ≤ 5 * Km * (κ * ε) := fun k hk x => by
    have h1 := hm h.gs h.sp hγ he₀ hV (T := t) (ts := ts) ht (t := r) (d := Real.sqrt (G * ε ^ 3)) (σ := Cs * ε ^ 4) (B := ε) (e := κ * ε)
      ⟨by linarith, hr.2⟩ (Real.sqrt_nonneg _) (by positivity) hκε.le (mul_le_of_le_one_left hε0.le hκ.2) c4.2.le
      (fun z hz q => by rw [Real.sq_sqrt hGe]; exact hdε a b t f f₀ d₁ g s h z ⟨by linarith [hz.1], hz.2.trans hr.2⟩ q)
      (fun z hz q => by
        rw [Dg_mem ⟨by linarith [hz.1], hz.2.trans hr.2⟩]
        exact (hs a b t f f₀ d₁ g s h z ⟨by linarith [hz.1], hz.2.trans hr.2⟩).2 q)
      x (c := fun i => α i r x) (fun i => hα.bd i r hr x) (hU r hr x) k hk
    rw [e0] at h1
    have h2 := (hs a b t f f₀ d₁ g s h (r - 1) ⟨by linarith, by linarith [hr.2]⟩).1
    refine h1.trans ?_
    calc _ ≤ Km * (κ * ε + κ * ε + κ * ε + κ * ε + κ * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ hKm0.le
          have : ε ^ 2 = ε * ε := pow_two _
          linarith
      _ = _ := by ring
  refine ae_all (dif_cont h.sp hα hr r0 rb R) ?_
  filter_upwards [hoε a b t f f₀ d₁ g s h r ⟨by linarith, hr.2⟩] with x hx
  rw [e0] at hx
  obtain ⟨B₀, hB₀⟩ := Dg_dc h.sp ht 0
  have h3 := hB₀ r x
  rw [e0] at h3
  have h4 := hb (c := fun i => α i r x) h3 (show 0 ≤ 5 * Km * (κ * ε) by positivity) (fun j hj => mom j hj x) (hx.trans (ENNReal.ofReal_le_ofReal (by
    refine pow_le_pow_left₀ hκε.le ?_ 2
    nlinarith)))
  calc _ ≤ Kb * (5 * Km * (κ * ε)) := h4
    _ = _ := by ring

/-- **The gas follows the waves at the end of the interval.** -/
theorem late_wave (H : CitedInputs) {p γ C₀ CE c₂ : ℝ} (hp : 6 < p) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) :
    ∃ E₀ > (0 : ℝ), ∀ e₀ ∈ Ioc (0 : ℝ) E₀, ∀ η > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
      (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ), Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ (V : FluidPar), V.γ = 5 / 3 →
        ∀ (ts : ℝ) (α : Fin 5 → ℝ → ℝ → ℝ), Wv α ε (t - ε⁻¹) t → (∀ r ∈ Icc (t - ε⁻¹) t, ∀ x, fd V ts f α r x ≤ ζ * ε) →
          phaseNorm p (fun z => f t z - eqGas 1 0 1 z - waveSum α t z) ≤ ENNReal.ofReal (η * ε) := by
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨A₀, hA₀, A₁, hA₁, hg⟩ := late_g H hp hC₀ hγ
  obtain ⟨R, hR, Kd, hKd, Ld, hLd, hda⟩ := lin_damp H
  obtain ⟨Kn, hKn, hn⟩ := dif_norm p
  obtain ⟨Kw, hKw, hw⟩ := dif_vb
  obtain ⟨Kq, hKq, hq⟩ := sour_le
  have hcq := cq_nonneg p
  have hA0 : 0 < A₁ := by linarith
  have hKd0 : 0 < Kd := by linarith
  set Cs := C₀ * (1 + C₀) ^ 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  refine ⟨min A₀ (min (1 / (50 * (cq p + 1))) (1 / C₀)), by positivity, fun e₀ he₀ η hη => ?_⟩
  have h1 : e₀ ≤ A₀ := he₀.2.trans (min_le_left _ _)
  have h2 : cq p * e₀ ≤ 1 / 50 := by
    have := he₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [he₀.1]
  have h3 : C₀ * e₀ ≤ 1 := by
    have := he₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hC0] at this
    linarith
  have G1 := hg CE c₂ e₀ ⟨he₀.1, h1⟩
  obtain ⟨G, hG, G2⟩ := late_grad hC₀ hγ hCE hc₂ hA₁ G1
  have G3 := late_orth H hC₀ hγ hA₁ hG G1 G2
  obtain ⟨Kb, hKb, G4⟩ := late_dif hp hC₀ hγ hG h2 R G2 G3
  have hKb0 : 0 < Kb := by linarith
  -- the size of the errors
  set Q := Kn * (1 + Kd * (Kb + 1)) + 1 with hQ
  have hQ0 : 0 < Q := by positivity
  set κ := min 1 (η / Q) with hκ
  have hκ0 : 0 < κ := by positivity
  have eκ : Q * κ ≤ η := by
    have : κ ≤ η / Q := min_le_right _ _
    rw [le_div_iff₀ hQ0] at this; linarith
  set Cq := Kq * (A₁ ^ 2 + Cs + 1) with hCq
  have hCq0 : 0 < Cq := by positivity
  refine ⟨κ, hκ0, ?_⟩
  filter_upwards [G1, G4 κ ⟨hκ0, min_le_left _ _⟩, late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, steps hLd hκ0 one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (A₁ + Kw) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ / Cq by positivity), Ioo_mem_nhdsGT hκ0] with ε g1 g4 hs hst hε c2 c3 c4 a b t f f₀ d₁ g s h V hV ts α hα hU
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, w3, -⟩ := h.wid hε
  have ht := h.tb
  have hi : 0 < ε⁻¹ := by positivity
  have b2 : A₁ * ε + Kw * ε ≤ 1 := by have := c2.2.le; rw [le_div_iff₀ (by positivity)] at this; linarith
  have b3 : Cq * ε ≤ κ := by have := c3.2.le; rw [le_div_iff₀ hCq0] at this; linarith
  have e2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
  have b4 : ε ^ 4 ≤ κ * ε := e2.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right c4.2.le hε0.le)
  obtain ⟨n, n1, n2⟩ := hst ε⁻¹ (by rw [one_mul])
  have hκε : 0 < κ * ε := by positivity
  have rmem : ∀ r ∈ Icc (t - ε⁻¹) t, r ∈ Icc (a + 2 * ((t - a) / 16)) t ∧ r ∈ Icc (a + (t - a) / 16) t := fun r hr =>
    ⟨⟨by linarith [hr.1], hr.2⟩, ⟨by linarith [hr.1], hr.2⟩⟩
  have gv : ∀ r ∈ Icc (t - ε⁻¹) t, ∀ x, SplitAux.VB 4 (A₁ * ε) (g r x) := fun r hr x =>
    ⟨g_meas h.sp r x, dc_wt (g1 a b t f f₀ d₁ g s h r (rmem r hr).1 x)⟩
  have dv := fun r (hr : r ∈ Icc (t - ε⁻¹) t) x => hw hα r hr x (gv r hr x)
  have src : ∀ r ∈ Icc (t - ε⁻¹) t, ∀ x v, |sour g s α r x v| ≤ κ * ε * (nuM v * SplitAux.wt 4 v) := fun r hr x v => by
    have h5 := hq (g := g) (s := s) (σ := Cs * ε ^ 4) hα r hr x (gv r hr x) (fun v => dc_wt ((hs a b t f f₀ d₁ g s h r (rmem r hr).2).2 x) v) v
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by have := SplitAux.nuM_pos v; have := SplitAux.wt_pos 4 v; positivity))
    calc Kq * ((A₁ * ε) ^ 2 + Cs * ε ^ 4 + ε ^ 2) ≤ Kq * ((A₁ * ε) ^ 2 + Cs * ε ^ 2 + ε ^ 2) := by gcongr
      _ = Cq * ε * ε := by rw [hCq]; ring
      _ ≤ _ := by gcongr
  have sol := dif_sol h.sp hα.sm (s₁ := t - ε⁻¹) (t₂ := t) (by linarith [h.gs.ha]) (by linarith) ht.2
  have key := hda sol (A₁ * ε + Kw * ε) (Kb * (κ * ε)) (κ * ε) (by positivity) hκε.le (by positivity) (fun r hr x => (dv r hr x).1)
    (fun r hr x => (dv r hr x).2) (g4 a b t f f₀ d₁ g s h V hV ts α hα hU) src n t ⟨by linarith, le_rfl⟩
  have fin := hn h.sp hC0.le he₀.1.le (h.gs.near a ⟨le_rfl, ht.1.trans_lt ht.2⟩) t ht _ (by positivity) key
  refine fin.trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 : (A₁ * ε + Kw * ε) * (1 / 2) ^ n ≤ κ * ε := (mul_le_mul b2 n2 (by positivity) zero_le_one).trans (one_mul _).le
  have k2 : C₀ * Real.exp (-(γ * (t - a))) * e₀ ≤ κ * ε := by
    have h4 := (hs a b t f f₀ d₁ g s h t ⟨by linarith, le_rfl⟩).1.trans b4
    calc _ = C₀ * e₀ * Real.exp (-(γ * (t - a))) := by ring
      _ ≤ 1 * (κ * ε) := mul_le_mul h3 h4 (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  calc _ ≤ Kn * (κ * ε + Kd * (Kb * (κ * ε) + κ * ε)) + κ * ε := by gcongr
    _ = Q * κ * ε := by rw [hQ]; ring
    _ ≤ _ := by gcongr

end DiffusionWaves.GW
