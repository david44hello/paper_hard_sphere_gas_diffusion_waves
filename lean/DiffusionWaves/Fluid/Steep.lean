-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepInteraction

public import DiffusionWaves.Fluid.Meetings

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.MeasureTheory.Integral.Prod

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.FieldSimp

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

/-- The two oriented exponential interactions, with length scale `L²`. -/
lemma steep_localized_interaction (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {ρ C : ℝ} {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (hent : IsPlusEntropy P 2 ρ C η ξ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ K > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (t₀ b N₀ : ℝ)
      (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ T ∈ Ico t₀ b, ∀ B : ℝ, 0 < B → B ≤ κ → N T ≤ B →
      ∀ L : ℝ, 1 ≤ L →
        SteepRegular P F η ξ t₀ T ∧
        ∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume t₀ T ∧
          (∀ t ∈ Icc t₀ T, HasDerivAt ψ (v t) t) ∧
          (∀ t ∈ Icc t₀ T, |ψ t| ≤ K * L) ∧
          ∀ t ∈ Icc t₀ T,
            (∫ y, steepDensity P F η ξ t y) ≤ v t +
              K * (L * steepLoss P F t +
                Real.sqrt (steepQ P F t) * Real.sqrt (steepLoss P F t) +
                (B / L + 1 / L ^ 2)) := by
  obtain ⟨a, ha, hreg⟩ := steep_regular P hρ hent he
  obtain ⟨K, hK, κ, hκ, hi⟩ :=
    steep_interaction_on_regular P hC₀ hρ hent he
  have hC : 0 < C₀ := by linarith
  refine ⟨K, hK, min κ (a / C₀), lt_min hκ (div_pos ha hC), ?_⟩
  intro t₀ b N₀ N Δ F h T hT B hB hBκ hN L hL
  have hCB : C₀ * B ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (hBκ.trans (min_le_right _ _))
  have hu : ∀ t ∈ Icc t₀ T, ∀ y, F.absU t y ≤ a := by
    intro t ht y
    have ht' : t ∈ Ico t₀ b := ⟨ht.1, lt_of_le_of_lt ht.2 hT.2⟩
    have hNt := (h.N_mono ht' hT ht.2).trans hN
    exact (h.U_le t ht' y).1.trans
      ((mul_le_mul_of_nonneg_left hNt hC.le).trans hCB)
  have hregular := hreg t₀ T b F h.solves hT hu
  exact ⟨hregular, hi t₀ b N₀ N Δ F h T hT B hB
    (hBκ.trans (min_le_left _ _)) hN hregular L hL⟩

lemma steep_young {d K q g : ℝ} (hd : 0 < d)
    (hq : 0 ≤ q) (hg : 0 ≤ g) :
    K * (Real.sqrt q * Real.sqrt g) ≤ d / 4 * q + K ^ 2 / d * g := by
  have hsq := sq_nonneg (d * Real.sqrt q - 2 * K * Real.sqrt g)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hg] at hsq
  have heq : d * (K ^ 2 / d) = K ^ 2 := by
    field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [hsq, congrArg (fun x : ℝ => x * g) heq]

lemma steep_absorb {d H K L q g v E X : ℝ}
    (hd : 0 < d) (hH : 0 < H) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (hg : 0 ≤ g)
    (hlower : d / 2 * q ≤ X + H * g)
    (hupper : X ≤ v + K * (L * g + Real.sqrt q * Real.sqrt g + E)) :
    d / 4 * q ≤ v + (K + H + K ^ 2 / d) * L * g + K * E := by
  have hy := steep_young (K := K) hd hq hg
  have hm := mul_le_mul_of_nonneg_right hL
    (show 0 ≤ (H + K ^ 2 / d) * g by positivity)
  linarith only [hlower, hupper, hy, hm]

lemma steep_scale {Θ B : ℝ} (hΘ : 1 ≤ Θ)
    (hB : Θ ^ (-(1 / 3) : ℝ) ≤ B) (hB₁ : B ≤ 1) :
    0 < B ∧ 1 ≤ Real.sqrt (Θ * B) ∧
      Θ * (B / Real.sqrt (Θ * B) + 1 / Real.sqrt (Θ * B) ^ 2) ≤
        2 * Real.sqrt (Θ * B) := by
  have hΘ' : 0 < Θ := by linarith
  have hB' : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hΘ' _) hB
  have hc : (Θ ^ (-(1 / 3) : ℝ)) ^ 3 = Θ⁻¹ := by
    rw [← Real.rpow_mul_natCast hΘ'.le,
      show (-(1 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hcube : Θ⁻¹ ≤ B ^ 3 := by
    rw [← hc]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hΘ' _).le hB 3
  have hbig : 1 ≤ Θ * B ^ 3 := by
    rw [mul_comm]
    exact (div_le_iff₀ hΘ').mp (by simpa only [one_div] using hcube)
  let L := Real.sqrt (Θ * B)
  have hL : 0 < L := Real.sqrt_pos.2 (mul_pos hΘ' hB')
  have hL₂ : L ^ 2 = Θ * B := Real.sq_sqrt (mul_pos hΘ' hB').le
  have hBL₂ : (B * L) ^ 2 = Θ * B ^ 3 := by
    rw [mul_pow, hL₂]
    ring
  have hBL : 1 ≤ B * L := by
    have hsq : 1 ≤ (B * L) ^ 2 := hBL₂.symm ▸ hbig
    nlinarith [mul_pos hB' hL]
  have hL₁ : 1 ≤ L := by
    have hl := mul_le_mul_of_nonneg_right hB₁ hL.le
    linarith
  have hsmall : 1 / L ^ 2 ≤ B / L := by
    apply (div_le_div_iff₀ (by positivity) hL).2
    nlinarith only [mul_le_mul_of_nonneg_right hBL hL.le]
  have hmain : Θ * (B / L) = L := by
    rw [← mul_div_assoc, div_eq_iff hL.ne']
    linarith only [hL₂, show L ^ 2 = L * L by ring]
  refine ⟨hB', hL₁, ?_⟩
  change Θ * (B / L + 1 / L ^ 2) ≤ 2 * L
  linarith only [mul_le_mul_of_nonneg_left hsmall hΘ'.le, hmain]

lemma steep_integrate {a Θ d K R L E G : ℝ}
    {q g ψ v : ℝ → ℝ} (hΘ : 0 ≤ Θ)
    (hd : 0 < d) (hK : 0 < K) (hR : 0 ≤ R) (hL : 0 < L)
    (hq : IntervalIntegrable q volume a (a + Θ))
    (hg : IntervalIntegrable g volume a (a + Θ))
    (hv : IntervalIntegrable v volume a (a + Θ))
    (hder : ∀ t ∈ Icc a (a + Θ), HasDerivAt ψ (v t) t)
    (hψ : ∀ t ∈ Icc a (a + Θ), |ψ t| ≤ K * L)
    (hstep : ∀ t ∈ Icc a (a + Θ),
      d / 4 * q t ≤ v t + R * L * g t + K * E)
    (hG : ∫ t in a..(a + Θ), g t ≤ G)
    (hE : Θ * E ≤ 2 * L) :
    ∫ t in a..(a + Θ), q t ≤ (4 * K + R * G) / (d / 4) * L := by
  have hab : a ≤ a + Θ := by linarith
  have hconst : IntervalIntegrable (fun _ : ℝ => K * E) volume a (a + Θ) :=
    intervalIntegrable_const
  have hrg := hg.const_mul (R * L)
  have hright := (hv.add hrg).add hconst
  have hi : (∫ t in a..(a + Θ), d / 4 * q t) ≤
      ∫ t in a..(a + Θ), (v t + R * L * g t + K * E) :=
    intervalIntegral.integral_mono_on hab (hq.const_mul _) hright hstep
  have hftc : (∫ t in a..(a + Θ), v t) = ψ (a + Θ) - ψ a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hv
    rw [uIcc_of_le hab]
    exact hder
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hv.add hrg) hconst,
    intervalIntegral.integral_add hv hrg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hftc] at hi
  have hleft := (abs_le.mp (hψ a ⟨le_rfl, hab⟩)).1
  have hright' := (abs_le.mp (hψ (a + Θ) ⟨hab, le_rfl⟩)).2
  have hG' := mul_le_mul_of_nonneg_left hG (mul_nonneg hR hL.le)
  have hE' := mul_le_mul_of_nonneg_left hE hK.le
  calc
    (∫ t in a..(a + Θ), q t) ≤ (4 * K + R * G) * L / (d / 4) := by
      apply (le_div_iff₀ (by positivity : 0 < d / 4)).2
      linarith only [hi, hleft, hright', hG', hE']
    _ = (4 * K + R * G) / (d / 4) * L := by ring

end SteepWork

open SteepWork

/-- **Lemma 5.12:** sound waves become steep. The dissipation in the window need not be small. -/
theorem sound_becomes_steep (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ Θ ≥ (1 : ℝ), t₀ + Θ < b → ∀ B : ℝ, Θ ^ (-(1 / 3) : ℝ) ≤ B → B ≤ κ → N (t₀ + Θ) ≤ B →
        ∫ s in t₀..(t₀ + Θ), ∫ y, (F.rp P s y ^ 4 + F.rm P s y ^ 4) ≤ C * (Θ * B) ^ (1 / 2 : ℝ) := by
  obtain ⟨ρ, hρ, Cη, η, ξ, hent, he⟩ := exists_quadraticEntropy P
  obtain ⟨Cm, hCm, κm, hκm, hm⟩ := meetings P hC₀
  obtain ⟨a, ha, H, hH, hlower⟩ :=
    steep_density_lower P (C := Cη) (η := η) (ξ := ξ) hρ he
  obtain ⟨K, hK, κi, hκi, hi⟩ :=
    steep_localized_interaction P hC₀ hρ hent he
  have hd := steepGap_pos P
  have hC : 0 < C₀ := by linarith
  let R := K + H + K ^ 2 / steepGap P
  let G := steepLossConst C₀ Cm
  let κ := min κm (min κi (a / C₀))
  have hR : 0 < R := by
    unfold R
    positivity
  have hG : 0 < G := by
    unfold G steepLossConst
    positivity
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_min hκm.1 (lt_min hκi (div_pos ha hC))
    · exact lt_of_le_of_lt (min_le_left _ _) hκm.2
  refine ⟨(4 * K + R * G) / (steepGap P / 4), by positivity, κ, hκ, ?_⟩
  intro t₀ b N₀ N Δ F h Θ hΘ hb B hB hBκ hN
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have ht : t₀ + Θ ∈ Ico t₀ b := ⟨by linarith, hb⟩
  have hB₁ : B ≤ 1 := hBκ.trans hκ.2.le
  have hBm : B ≤ κm := hBκ.trans (min_le_left _ _)
  have hBi : B ≤ κi :=
    (hBκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hBa : B ≤ a / C₀ :=
    (hBκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hCB : C₀ * B ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hBa
  obtain ⟨hBpos, hL₁, hscale⟩ := steep_scale hΘ hB hB₁
  let L := Real.sqrt (Θ * B)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  obtain ⟨hS, hMix, _⟩ :=
    hm t₀ b N₀ N Δ F h t₀ ht₀ (t₀ + Θ) ht (hN.trans hBm)
  obtain ⟨hreg, ψ, v, hv, hder, hψ, hupper⟩ :=
    hi t₀ b N₀ N Δ F h (t₀ + Θ) ht B hBpos hBi hN L hL₁
  have hLoss : ∫ s in t₀..(t₀ + Θ), steepLoss P F s ≤ G :=
    steep_loss_upper P (C := Cm) hC₀ h ht (hN.trans hB₁) hreg hS hMix
  have hstep : ∀ t ∈ Icc t₀ (t₀ + Θ),
      steepGap P / 4 * steepQ P F t ≤
        v t + R * L * steepLoss P F t + K * (B / L + 1 / L ^ 2) := by
    intro t htt
    have ht' : t ∈ Ico t₀ b := ⟨htt.1, lt_of_le_of_lt htt.2 hb⟩
    have hNt : N t ≤ B := (h.N_mono ht' ht htt.2).trans hN
    have hu : ∀ y, F.absU t y ≤ a := by
      intro y
      exact (h.U_le t ht' y).1.trans
        ((mul_le_mul_of_nonneg_left hNt hC.le).trans hCB)
    have hlow := steep_slice_lower P F η ξ hH hreg htt
      (fun y => hlower F t y (hu y))
    exact steep_absorb hd hH hL₁ (steep_q_nonneg P F t)
      (steep_loss_bounds P F t).1 hlow (hupper t htt)
  rw [← Real.sqrt_eq_rpow]
  exact steep_integrate (a := t₀) (Θ := Θ) (d := steepGap P) (K := K)
    (R := R) (L := L) (E := B / L + 1 / L ^ 2) (G := G)
    (q := steepQ P F) (g := steepLoss P F) (ψ := ψ) (v := v)
    (by linarith) hd hK hR.le hL hreg.timeQ
    (steep_loss_integrable P F hreg) hv hder hψ hstep hLoss hscale

end DiffusionWaves
