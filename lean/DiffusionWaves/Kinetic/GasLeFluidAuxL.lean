-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxK

import Mathlib.Tactic

@[expose] public section

/-!
# The norm of the gas at the end of a long quiet interval
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The square root of `G ε³` is small against `ε`. -/
lemma root_small {G κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (h : G * ε ≤ κ ^ 2) : Real.sqrt (G * ε ^ 3) ≤ κ * ε := by
  rw [Real.sqrt_le_left (by positivity)]
  calc G * ε ^ 3 = G * ε * ε ^ 2 := by ring
    _ ≤ κ ^ 2 * ε ^ 2 := by gcongr
    _ = _ := by ring

/-- **The orthogonal part.** -/
lemma late_orth (H : CitedInputs) {p γ C₀ CE c₂ e₀ A₁ G : ℝ} (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hA₁ : 1 ≤ A₁) (hG : 0 < G)
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 2 * ((t - a) / 16)) t, ∀ x, Dc (A₁ * ε) (g r x))
    (hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 4 * ((t - a) / 16)) t, ∀ q, nn 0 (Dg a t g 1 r q) ≤ ENNReal.ofReal (G * ε ^ 3)) :
    ∀ κ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 5 * ((t - a) / 16)) t, ∀ᵐ x : ℝ,
        nn 0 (fun v => Dg a t g 0 r x v - Proj (Dg a t g 0 r x) v) ≤ ENNReal.ofReal ((κ * ε) ^ 2) := by
  obtain ⟨Ko, hKo, ho⟩ := orth_small H
  intro κ hκ
  have hKo0 : 0 < Ko := by linarith
  have hA0 : 0 < A₁ := by linarith
  have hC0 : 0 < C₀ := by linarith
  set Cs := C₀ * (1 + C₀) ^ 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  -- the size of the energy
  set θ := κ ^ 2 / Ko with hθ
  have hθ0 : 0 < θ := by positivity
  set κ' := θ / (3 * Ko * A₁) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  filter_upwards [hg, hd, late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ' ^ 2 / G by positivity), Ioo_mem_nhdsGT (show (0 : ℝ) < θ / (3 * Ko * A₁ ^ 3) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < θ / (3 * Ko * (A₁ * Cs)) by positivity), Ioo_mem_nhdsGT (show (0 : ℝ) < θ / (16 * (Ko * A₁ ^ 2)) by positivity)]
    with ε hgε hdε hs hε c1 c2 c3 c4 a b t f f₀ d₁ g s h r hr
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, w3, -⟩ := h.wid hε
  have ht := h.tb
  have hw : 0 < (t - a) / 16 := by linarith
  have b1 : G * ε ≤ κ' ^ 2 := by have := c1.2.le; rw [le_div_iff₀ hG] at this; linarith
  have b2 : Ko * A₁ ^ 3 * ε ≤ θ / 3 := by have := c2.2.le; rw [le_div_iff₀ (by positivity)] at this; linarith
  have b3 : Ko * (A₁ * Cs) * ε ≤ θ / 3 := by have := c3.2.le; rw [le_div_iff₀ (by positivity)] at this; linarith
  have b4 : Ko * A₁ ^ 2 ≤ θ * ((t - a) / 16) := by
    have := c4.2.le
    rw [le_div_iff₀ (by positivity)] at this
    have h1 : θ * (1 / 16 * ε⁻¹) ≤ θ * ((t - a) / 16) := by gcongr
    refine le_trans ?_ h1
    have h2 : θ * (1 / 16 * ε⁻¹) = θ / 16 / ε := by field_simp
    rw [h2, le_div_iff₀ hε0]
    linarith
  have b5 : Ko * (A₁ * κ') = θ / 3 := by rw [hκ']; field_simp
  have hroot := root_small hκ'0 hε0 b1
  have hGe : 0 ≤ G * ε ^ 3 := by positivity
  have mem : ∀ z ∈ Icc (a + 4 * ((t - a) / 16)) r, z ∈ Icc a t := fun z hz => ⟨by linarith [hz.1], hz.2.trans hr.2⟩
  have key := ho h.sp ht hγ hC0.le (s₀ := a + 4 * ((t - a) / 16)) (t := r) (A := A₁ * ε) (d := Real.sqrt (G * ε ^ 3)) (σ := Cs * ε ^ 4) (E := θ * ε ^ 2)
    (by linarith) (by linarith [hr.1]) hr.2 (Real.sqrt_nonneg _)
    (fun z hz x => by rw [Dg_mem (mem z hz)]; exact hgε a b t f f₀ d₁ g s h z ⟨by linarith [hz.1], hz.2.trans hr.2⟩ x)
    (fun z hz x => by rw [Real.sq_sqrt hGe]; exact hdε a b t f f₀ d₁ g s h z ⟨hz.1, hz.2.trans hr.2⟩ x)
    (fun z hz x => by rw [Dg_mem (mem z hz)]; exact (hs a b t f f₀ d₁ g s h z ⟨by linarith [hz.1], hz.2.trans hr.2⟩).2 x)
    (by positivity)
    (by
      have q1 : A₁ * ε * Real.sqrt (G * ε ^ 3) ≤ A₁ * ε * (κ' * ε) := by gcongr
      have q2 : ε ^ 5 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have q3 : A₁ * ε * (Cs * ε ^ 4) ≤ A₁ * Cs * ε ^ 3 := by
        calc _ = A₁ * Cs * ε ^ 5 := by ring
          _ ≤ _ := by gcongr
      calc Ko * ((A₁ * ε) ^ 3 + A₁ * ε * Real.sqrt (G * ε ^ 3) + A₁ * ε * (Cs * ε ^ 4)) ≤
            Ko * ((A₁ * ε) ^ 3 + A₁ * ε * (κ' * ε) + A₁ * Cs * ε ^ 3) := by gcongr
        _ = (Ko * A₁ ^ 3 * ε + Ko * (A₁ * κ') + Ko * (A₁ * Cs) * ε) * ε ^ 2 := by ring
        _ ≤ (θ / 3 + θ / 3 + θ / 3) * ε ^ 2 := by gcongr; exact b5.le
        _ = _ := by ring)
    (by
      have q1 : θ * ((t - a) / 16) ≤ θ * (r - (a + 4 * ((t - a) / 16))) := by gcongr; linarith [hr.1]
      calc Ko * (A₁ * ε) ^ 2 = Ko * A₁ ^ 2 * ε ^ 2 := by ring
        _ ≤ θ * (r - (a + 4 * ((t - a) / 16))) * ε ^ 2 := mul_le_mul_of_nonneg_right (b4.trans q1) (sq_nonneg _)
        _ = _ := by ring)
  filter_upwards [key] with x hx
  refine hx.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hθ]; field_simp

/-- **The integral over a ball.** -/
lemma late_ball {p γ C₀ CE c₂ e₀ G : ℝ} (hp : 6 < p) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hG : 0 < G) (he₀ : cq p * e₀ ≤ 1 / 50) (R : ℝ)
    (hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 4 * ((t - a) / 16)) t, ∀ q, nn 0 (Dg a t g 1 r q) ≤ ENNReal.ofReal (G * ε ^ 3))
    (ho : ∀ κ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 5 * ((t - a) / 16)) t, ∀ᵐ x : ℝ,
        nn 0 (fun v => Dg a t g 0 r x v - Proj (Dg a t g 0 r x) v) ≤ ENNReal.ofReal ((κ * ε) ^ 2))
    {Km Kb : ℝ} (hKm : 1 ≤ Km) (hKb : 1 ≤ Kb)
    (hm : ∀ {γ ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
      {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C₀ ε a b f d₁ g s → 0 < γ → cq p * ε ≤ 1 / 50 → ∀ (V : FluidPar) {T ts : ℝ}, T ∈ Ico a b →
        ∀ {t d σ B : ℝ}, t ∈ Icc (a + 1) T → 0 ≤ d → 0 ≤ σ → B ≤ 1 / 2 →
          (∀ r ∈ Icc (t - 1) t, ∀ q, nn 0 (Dg a T g 1 r q) ≤ ENNReal.ofReal (d ^ 2)) → (∀ r ∈ Icc (t - 1) t, ∀ q, Dc σ (Dg a T s 0 r q)) →
            (∀ y, (gasFlow V ts f).absU t y ≤ B) → ∀ (k : Fin 9), k ≤ 4 → ∀ x,
              |mg (Dg a T g 0 t x) k| ≤ Km * (B + d + σ + Real.exp (-(γ * (t - 1 - a)))))
    (hb : ∀ {k : ℕ} {h : Vec3 → ℝ} {M e : ℝ}, Pg k h → 0 ≤ M → 0 ≤ e → (∀ j : Fin 9, j ≤ 4 → |mg h j| ≤ M) →
      nn 0 (fun v => h v - Proj h v) ≤ ENNReal.ofReal (e ^ 2) → ∫ w in bll R, |h w| ≤ Kb * (M + e)) :
    ∀ κ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ (V : FluidPar) (ts B : ℝ), 0 ≤ B → B ≤ 1 / 2 →
        (∀ r ∈ Icc (t - ε⁻¹) t, ∀ y, (gasFlow V ts f).absU r y ≤ B) → ∀ r ∈ Icc (t - ε⁻¹) t, ∀ x, ∫ w in bll R, |g r x w| ≤ Kb * (Km * (B + κ * ε) + κ * ε) := by
  intro κ hκ
  have hC0 : 0 < C₀ := by linarith
  set Cs := C₀ * (1 + C₀) ^ 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  filter_upwards [hd, ho κ hκ, late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < (κ / 3) ^ 2 / G by positivity), Ioo_mem_nhdsGT (show (0 : ℝ) < κ / 3 / Cs by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ / 3 by positivity)] with ε hdε hoε hs hε c1 c2 c3 a b t f f₀ d₁ g s h V ts B hB0 hB hU r hr
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, w3, -⟩ := h.wid hε
  have ht := h.tb
  have r1 : a + 8 * ((t - a) / 16) ≤ r := by linarith [hr.1]
  have rT : r ∈ Icc a t := ⟨by linarith, hr.2⟩
  have rb : r ∈ Ico a b := ⟨rT.1, hr.2.trans_lt ht.2⟩
  have b1 : G * ε ≤ (κ / 3) ^ 2 := by have := c1.2.le; rw [le_div_iff₀ hG] at this; linarith
  have b2 : Cs * ε ≤ κ / 3 := by have := c2.2.le; rw [le_div_iff₀ hCs0] at this; linarith
  have e4 : ε ^ 4 ≤ ε * ε := by
    calc ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      _ = _ := pow_two _
  have b3 : ε ^ 4 ≤ κ / 3 * ε := e4.trans (mul_le_mul_of_nonneg_right c3.2.le hε0.le)
  have b4 : Cs * ε ^ 4 ≤ κ / 3 * ε := by
    calc _ ≤ Cs * (ε * ε) := by gcongr
      _ = Cs * ε * ε := by ring
      _ ≤ _ := by gcongr
  have hroot := root_small (show 0 < κ / 3 by positivity) hε0 b1
  have hGe : 0 ≤ G * ε ^ 3 := by positivity
  have e0 : Dg a t g 0 r = g r := funext fun x => Dg_mem rT 0 x
  have mom : ∀ (k : Fin 9), k ≤ 4 → ∀ x, |mg (g r x) k| ≤ Km * (B + κ * ε) := fun k hk x => by
    have h1 := hm h.gs h.sp hγ he₀ V (T := t) (ts := ts) ht (t := r) (d := Real.sqrt (G * ε ^ 3)) (σ := Cs * ε ^ 4) (B := B) ⟨by linarith, hr.2⟩ (Real.sqrt_nonneg _)
      (by positivity) hB
      (fun z hz q => by rw [Real.sq_sqrt hGe]; exact hdε a b t f f₀ d₁ g s h z ⟨by linarith [hz.1], hz.2.trans hr.2⟩ q)
      (fun z hz q => by
        rw [Dg_mem ⟨by linarith [hz.1], hz.2.trans hr.2⟩]
        exact (hs a b t f f₀ d₁ g s h z ⟨by linarith [hz.1], hz.2.trans hr.2⟩).2 q)
      (hU r hr) k hk x
    rw [e0] at h1
    have h2 := (hs a b t f f₀ d₁ g s h (r - 1) ⟨by linarith, by linarith [hr.2]⟩).1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    linarith
  refine ae_all (l1_cont h.sp rb R) ?_
  filter_upwards [hoε a b t f f₀ d₁ g s h r ⟨by linarith, hr.2⟩] with x hx
  rw [e0] at hx
  obtain ⟨B₀, hB₀⟩ := Dg_dc h.sp ht 0
  have h3 := hB₀ r x
  rw [e0] at h3
  exact hb h3.pg (by positivity) (by positivity) (fun j hj => mom j hj x) hx

/-- **The norm of the gas at the end of the interval.** -/
theorem late_norm (H : CitedInputs) {p γ C₀ CE c₂ : ℝ} (hp : 6 < p) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) :
    ∃ E₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ e₀ ∈ Ioc (0 : ℝ) E₀, ∀ η > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
      (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ), Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ (V : FluidPar) (ts B : ℝ), 0 ≤ B → B ≤ 1 / 2 →
        (∀ r ∈ Icc (t - ε⁻¹) t, ∀ y, (gasFlow V ts f).absU r y ≤ B) →
          phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (K * B + η * ε) := by
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨A₀, hA₀, A₁, hA₁, hg⟩ := late_g H hp hC₀ hγ
  obtain ⟨R, hR, Kd, hKd, Ld, hLd, A₂, hA₂, hda⟩ := damp H
  obtain ⟨Km, hKm, hm⟩ := mom_fluid hp C₀ hC0.le
  obtain ⟨Kb, hKb, hb⟩ := ball_split R
  obtain ⟨Kn, hKn, hn⟩ := norm_le p
  have hcq := cq_nonneg p
  have hA0 : 0 < A₁ := by linarith
  have hKd0 : 0 < Kd := by linarith
  have hKb0 : 0 < Kb := by linarith
  have hKm0 : 0 < Km := by linarith
  set Cs := C₀ * (1 + C₀) ^ 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  refine ⟨min A₀ (min (1 / (50 * (cq p + 1))) (1 / C₀)), by positivity, Kn * (Kd * (Kb * Km)) + 1, by have : 0 < Kn * (Kd * (Kb * Km)) := by positivity
                                                                                                      linarith, fun e₀ he₀ η hη => ?_⟩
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
  have G4 := late_ball hp hC₀ hγ hG h2 R G2 G3 hKm hKb hm hb
  -- the size of the errors
  set Q := Kn * (1 + Kd * (Kb * (Km + 1) + 1)) + 1 with hQ
  have hQ0 : 0 < Q := by positivity
  set κ := η / Q with hκ
  have hκ0 : 0 < κ := by positivity
  have eκ : Q * κ = η := by rw [hκ]; field_simp
  filter_upwards [G1, G4 κ hκ0, late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, steps hLd hκ0 one_pos, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < A₂ / A₁ by positivity), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / A₁ by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ / Cs by positivity), Ioo_mem_nhdsGT hκ0] with ε g1 g4 hs hst hε c1 c2 c3 c4 a b t f f₀ d₁ g s h V ts B hB0 hB hU
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, w3, -⟩ := h.wid hε
  have ht := h.tb
  have hi : 0 < ε⁻¹ := by positivity
  have b1 : A₁ * ε ≤ A₂ := by have := c1.2.le; rw [le_div_iff₀ hA0] at this; linarith
  have b2 : A₁ * ε ≤ 1 := by have := c2.2.le; rw [le_div_iff₀ hA0] at this; linarith
  have b3 : Cs * ε ≤ κ := by have := c3.2.le; rw [le_div_iff₀ hCs0] at this; linarith
  have e4 : ε ^ 4 ≤ ε * ε := by
    calc ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      _ = _ := pow_two _
  have b4 : ε ^ 4 ≤ κ * ε := e4.trans (mul_le_mul_of_nonneg_right c4.2.le hε0.le)
  have b5 : Cs * ε ^ 4 ≤ κ * ε := by
    calc _ ≤ Cs * (ε * ε) := by gcongr
      _ = Cs * ε * ε := by ring
      _ ≤ _ := by gcongr
  obtain ⟨n, n1, n2⟩ := hst ε⁻¹ (by rw [one_mul])
  have m0 : 0 ≤ Kb * (Km * (B + κ * ε) + κ * ε) := by positivity
  have key := hda h.sp (t - ε⁻¹) t (A₁ * ε) (Kb * (Km * (B + κ * ε) + κ * ε)) (Cs * ε ^ 4) (by linarith) ht.2 m0 (by positivity) b1 (by positivity)
    (fun r hr x => dc_wt (g1 a b t f f₀ d₁ g s h r ⟨by linarith [hr.1], hr.2⟩ x)) (g4 a b t f f₀ d₁ g s h V ts B hB0 hB hU)
    (fun r hr x => dc_wt ((hs a b t f f₀ d₁ g s h r ⟨by linarith [hr.1], hr.2⟩).2 x)) n t ⟨by linarith, le_rfl⟩
  have fin := hn h.sp hC0.le he₀.1.le (h.gs.near a ⟨le_rfl, ht.1.trans_lt ht.2⟩) t ht _ key
  refine fin.trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 : A₁ * ε * (1 / 2) ^ n ≤ κ * ε := (mul_le_mul b2 n2 (by positivity) zero_le_one).trans (one_mul _).le
  have k2 : C₀ * Real.exp (-(γ * (t - a))) * e₀ ≤ κ * ε := by
    have h4 := (hs a b t f f₀ d₁ g s h t ⟨by linarith, le_rfl⟩).1.trans b4
    calc _ = C₀ * e₀ * Real.exp (-(γ * (t - a))) := by ring
      _ ≤ 1 * (κ * ε) := mul_le_mul h3 h4 (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  have k3 : A₁ * ε * (1 / 2) ^ n + Kd * (Kb * (Km * (B + κ * ε) + κ * ε) + Cs * ε ^ 4) ≤ κ * ε + Kd * (Kb * (Km * (B + κ * ε) + κ * ε) + κ * ε) := by gcongr
  calc _ ≤ Kn * (κ * ε + Kd * (Kb * (Km * (B + κ * ε) + κ * ε) + κ * ε)) + κ * ε := add_le_add (mul_le_mul_of_nonneg_left k3 hKn.le) k2
    _ = Kn * (Kd * (Kb * Km)) * B + Q * κ * ε := by rw [hQ]; ring
    _ ≤ _ := by rw [eκ]; linarith

end DiffusionWaves.GF
