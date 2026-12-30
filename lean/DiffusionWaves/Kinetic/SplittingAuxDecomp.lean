-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxIdent

public import DiffusionWaves.Kinetic.SplittingAuxDeriv

import Mathlib.Tactic

@[expose] public section

/-! # The decomposition as long as the smooth part is small -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `Q(c, c) - Q(d, 2c - d) - Q(g, g) = Q(c - d - g, c - d + g)`. -/
lemma Q_three {p A B C : ℝ} (hp : 6 < p) {c d g : Vec3 → ℝ} (hc : VB p A c) (hd : VB p B d) (hg : VB p C g) (v : Vec3) :
    Qbilin c c v - Qbilin d (fun w => 2 * c w - d w) v - Qbilin g g v =
      Qbilin (fun w => (c w - d w) - g w) (fun w => (c w - d w) + g w) v := by
  have he := hc.sub hd
  have h2 : ∀ {f : Vec3 → ℝ} {F : ℝ}, VB p F f → Qbilin (fun w => 2 * c w - d w) f v = 2 * Qbilin c f v - Qbilin d f v := fun {f F} hf => by
    have h := Qbilin_sub hp (hc.smul 2) hd hf v
    rw [Qbilin_smul] at h
    exact h
  have h3 : ∀ {f : Vec3 → ℝ} {F : ℝ}, VB p F f → Qbilin (fun w => c w - d w) f v = Qbilin c f v - Qbilin d f v := fun hf => Qbilin_sub hp hc hd hf v
  rw [Qbilin_symm d, h2 hd, Qbilin_sub hp he hg (he.add hg), h3 (he.add hg), Qbilin_symm c (fun w => (c w - d w) + g w),
    Qbilin_symm d (fun w => (c w - d w) + g w), Qbilin_symm g (fun w => (c w - d w) + g w), Qbilin_add hp he hg hc, Qbilin_add hp he hg hd,
    Qbilin_add hp he hg hg, h3 hc, h3 hd, h3 hg, Qbilin_symm d c, Qbilin_symm g c, Qbilin_symm g d]
  ring

lemma duh_ms (a : ℝ) (q : STV → ℝ) (z : STV) : sM z.2.2 * duh a q z = duh a (ms q) z := by
  unfold duh
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  unfold ms
  dsimp only
  ring

lemma opR_slice {k : Vec3 → Vec3 → ℝ} {u u' : STV → ℝ} {z : STV} (h : ∀ w, u (z.1, z.2.1, w) = u' (z.1, z.2.1, w)) : opR k u z = opR k u' z := by
  unfold opR
  exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [h])

/-- As long as the smooth part is small, the perturbation is the sum of the rough and the smooth part. -/
theorem decomp_step (H : CitedInputs) {p : ℝ} (hp : 6 < p) : ∃ K δ₁ : ℝ, 0 < K ∧ 0 < δ₁ ∧ ∀ {a b T B δ ε A₁ ε' : ℝ} {φ : ℝ → ℝ}
    {c d₁ u S : STV → ℝ} {d₀ : Phase → ℝ}, 0 < B → 0 < δ → Mol ε' φ → PB p ε c → PB p A₁ d₁ → Measurable u → Measurable S → T ≤ b → ε + A₁ + K * δ ≤ δ₁ →
      (∀ t ∈ Ico a b, ∀ᵐ z : Phase, c (t, z) = fre a d₀ (t, z) + duh a (fun y => opR kap c y + Qb c c y) (t, z)) →
      (∀ z : STV, z.1 ∈ Ico a b → d₁ z = fre a d₀ z + duh a (linR B φ d₁ (Qb d₁ fun y => 2 * c y - d₁ y)) z) →
      (∀ z : STV, z.1 ∈ Ico a b → u z = duh a (fun y => Kt u y + Gm (tr δ 4 u) (tr δ 4 u) y + S y) z) →
      (∀ z, sM z.2.2 * S z = cvR φ (opR (kS B) d₁) z) → (∀ z : STV, z.1 ∈ Ico a T → |u z| ≤ δ * wt 4 z.2.2) →
        ∀ t ∈ Ico a T, ∀ᵐ z : Phase, c (t, z) = d₁ (t, z) + sM z.2 * u (t, z) := by
  obtain ⟨K, hK, hms⟩ := ms_PB p
  obtain ⟨δ₁, hδ₁, hzero⟩ := homog_zero H hp
  have hp0 : 0 ≤ p := by linarith
  refine ⟨K, δ₁, hK, hδ₁, fun {a b T B δ ε A₁ ε' φ c d₁ u S d₀} hB hδ hφ hc hd₁ hum hSm hTb hsmall hceq hdeq hueq hS hub => ?_⟩
  obtain ⟨Cb, hCb, hk⟩ := kS_nk hB
  set gh : STV → ℝ := tr δ 4 u with hgh
  have hghP : PB 4 δ gh := tr_PB hδ.le 4 hum
  have hgu : ∀ z : STV, z.1 ∈ Ico a T → gh z = u z := fun z hz => tr_eq (hub z hz)
  set G : STV → ℝ := ms gh with hG
  have hGP : PB p (K * δ) G := hms hghP
  set K₁ : STV → ℝ := opR (kS B) d₁ with hK₁
  have hcK : Bd (cvR φ K₁) := Bd.cvR hφ (Bd.opR hk (hd₁.bd hp0))
  have h2cd : PB p (2 * ε + A₁) (fun y => 2 * c y - d₁ y) := (two_PB hc).sub hd₁
  -- the equation of `M^{1/2} g`
  have hGeq : ∀ z : STV, z.1 ∈ Ico a T → G z = duh a (fun y => (opR kap G y + Qb G G y) + cvR φ K₁ y) z := fun z hz => by
    have h1 : G z = sM z.2.2 * u z := by rw [hG]; unfold ms; rw [hgu z hz]
    rw [h1, hueq z ⟨hz.1, hz.2.trans_le hTb⟩, duh_ms]
    refine duh_congr fun r hr => ?_
    set y : STV := (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2) with hy
    have hyT : y.1 ∈ Ico a T := ⟨hr.1.le, hr.2.trans_lt hz.2⟩
    have e1 : Kt u y = Kt gh y := opR_slice fun w => (hgu (y.1, y.2.1, w) hyT).symm
    have hs := sM_pos y.2.2
    change sM y.2.2 * (Kt u y + Gm gh gh y + S y) = _
    rw [mul_add, mul_add, e1, ← kap_ms, hS, Gm_eq, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  -- the difference
  set w : STV → ℝ := fun z => (c z - d₁ z) - G z with hw
  set Y : STV → ℝ := fun z => (c z - d₁ z) + G z with hY
  have hwP : PB p (ε + A₁ + K * δ) w := (hc.sub hd₁).sub hGP
  have hYP : PB p (ε + A₁ + K * δ) Y := (hc.sub hd₁).add hGP
  have hbc : Bd fun y => opR kap c y + Qb c c y := (kap_bd H hp hc).add (Qb_bd H hp hc hc)
  have hbd : Bd (linR B φ d₁ (Qb d₁ fun y => 2 * c y - d₁ y)) := linR_bd H hp hB hφ hd₁ (Qb_bd H hp hd₁ h2cd)
  have hbG : Bd fun y => (opR kap G y + Qb G G y) + cvR φ K₁ y := ((kap_bd H hp hGP).add (Qb_bd H hp hGP hGP)).add hcK
  have hweq : ∀ t ∈ Ico a T, ∀ᵐ z : Phase, w (t, z) = duh a (fun y => opR kap w y + Qb w Y y) (t, z) := fun t ht => by
    have htb : t ∈ Ico a b := ⟨ht.1, ht.2.trans_le hTb⟩
    filter_upwards [hceq t htb] with z hz
    have e : (fun y => opR kap w y + Qb w Y y) = fun y => ((opR kap c y + Qb c c y) - linR B φ d₁ (Qb d₁ fun y => 2 * c y - d₁ y) y) -
        ((opR kap G y + Qb G G y) + cvR φ K₁ y) := by
      funext y
      have e1 : opR kap w y = opR kap c y - opR kap d₁ y - opR kap G y := by
        rw [hw, kap_sub H hp (hc.sub hd₁) hGP, kap_sub H hp hc hd₁]
      have e2 : Qb w Y y = Qb c c y - Qb d₁ (fun y => 2 * c y - d₁ y) y - Qb G G y :=
        (Q_three hp (hc.slice y.1 y.2.1) (hd₁.slice y.1 y.2.1) (hGP.slice y.1 y.2.1) y.2.2).symm
      rw [e1, e2]
      unfold linR
      ring
    rw [e, duh_sub (hbc.sub hbd) hbG, duh_sub hbc hbd]
    simp only [hw]
    rw [hz, hdeq (t, z) htb, hGeq (t, z) ht]
    ring
  intro t ht
  filter_upwards [hzero hwP hYP hsmall hweq t ht] with z hz
  have h1 : G (t, z) = sM z.2 * u (t, z) := by rw [hG]; unfold ms; rw [hgu (t, z) ht]
  simp only [hw] at hz
  rw [h1] at hz
  linarith

end DiffusionWaves.SplitAux
