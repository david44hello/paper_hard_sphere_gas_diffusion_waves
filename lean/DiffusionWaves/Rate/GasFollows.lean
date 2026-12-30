-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.WavesShape

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasQuiet

public import DiffusionWaves.Kinetic.GasLeFluid

public import DiffusionWaves.Rate.LocalNormalized
public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Rate.GasFollowsAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **From the fluid to the gas (the norm in the proof of Theorem 7.1).** If the distance to `M` is of the order `t^{-1/2}` and the fluid of the gas follows five smooth functions
`a i` of `(t, x)` up to `o(t^{-1/2})` in the time before `t`, then the gas follows the disturbance `waveSum a` in the norm. -/
theorem gas_follows_fluid (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p ts A : ℝ} (hp : 6 < p) (hts : 1 ≤ ts) (hA : 1 ≤ A) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (eqGas 1 0 1) < ⊤)
    (hrate : ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A * t ^ (-(1 / 2) : ℝ))) {a : Fin 5 → ℝ → ℝ → ℝ}
    (ha : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (a i)) (Ioi 0 ×ˢ univ) ∧ ∀ t ≥ (1 : ℝ), ∀ x, |a i t x| ≤ A * t ^ (-(1 / 2) : ℝ) ∧
      |deriv (fun s => a i s x) t| + |deriv (a i t) x| ≤ A * t⁻¹)
    (hflow : ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ s ∈ Icc (t - t ^ (1 / 2 : ℝ) / A) t, ∀ x,
      |(gasFlow V ts f).rp V s (massY ts f s x) - a 0 s x| + |(gasFlow V ts f).rm V s (massY ts f s x) - a 1 s x| +
        |(gasFlow V ts f).S s (massY ts f s x) - a 2 s x| + |(gasFlow V ts f).w₁ s (massY ts f s x) - a 3 s x| +
          |(gasFlow V ts f).w₂ s (massY ts f s x) - a 4 s x| ≤ η * t ^ (-(1 / 2) : ℝ)) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * phaseNorm p (fun z => f t z - eqGas 1 0 1 z - waveSum a t z)) atTop (𝓝 0) := by
  -- the splitting for this gas
  have hP : 0 < (phaseNorm p f₀).toReal + 1 := by have := ENNReal.toReal_nonneg (a := phaseNorm p f₀); linarith
  have hh : 0 ≤ (relEnt f₀ (eqGas 1 0 1)).toReal := ENNReal.toReal_nonneg
  have hf₀ : phaseNorm p f₀ ≤ ENNReal.ofReal ((phaseNorm p f₀).toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hn.ne]
    exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.ofReal_toReal hn.ne]; linarith)
  have hent : relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal (relEnt f₀ (eqGas 1 0 1)).toReal := (ENNReal.ofReal_toReal he.ne).ge
  obtain ⟨γ, hγ, C₀, hC₀, ε₁, hε₁, hsplit⟩ := split_exists H hp hP hh
  obtain ⟨ce, hce, hen⟩ := energy_bounds H hp hP hh hγ hC₀
  obtain ⟨CE, hCE, ε₂, hε₂, hen'⟩ := hen ce ⟨hce.1, le_rfl⟩
  obtain ⟨E₀, hE₀, hfin⟩ := GW.late_wave H (c₂ := ce) hp hC₀ hγ.1 hCE hce.1
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = min E₀ (min ε₁ ε₂) := ⟨_, rfl⟩
  have e0 : 0 < e₀ := he₀ ▸ lt_min hE₀ (lt_min hε₁.1 hε₂.1)
  have e1 : e₀ ≤ E₀ := he₀ ▸ min_le_left _ _
  have e2 : e₀ ≤ ε₁ := he₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e₀ ≤ ε₂ := he₀ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hA0 : 0 < A := by linarith
  -- the small number that belongs to the time
  have lim : Tendsto (fun t : ℝ => 2 * A * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (2 * A)
  have lim' : Tendsto (fun t : ℝ => 2 * A * t ^ (-(1 / 2) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, (eventually_gt_atTop 0).mono fun t ht => by have := Real.rpow_pos_of_pos ht (-(1 / 2)); exact mem_Ioi.mpr (by positivity)⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', hδ', hδδ⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    by_cases ht : δ = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' ht, ENNReal.ofReal_toReal_le⟩
  obtain ⟨ζ, hζ, hev⟩ := hfin e₀ ⟨e0, e1⟩ (δ' / (2 * A)) (by positivity)
  filter_upwards [lim'.eventually hev, hflow ζ hζ, eventually_ge_atTop 4, lim.eventually (ge_mem_nhds e0)] with t h1 h2 h3 h4
  have t0 : 0 < t := by linarith
  set x := t ^ (-(1 / 2) : ℝ) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos t0 _
  have hy : t ^ (1 / 2 : ℝ) = x⁻¹ := by rw [hx, Real.rpow_neg t0.le, inv_inv]
  have hxx : x ^ 2 = t⁻¹ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul t0.le, ← Real.rpow_neg_one]; norm_num
  have ht' : x⁻¹ ^ 2 = t := by rw [inv_pow, hxx, inv_inv]
  have xi : 2 ≤ x⁻¹ := by
    have : 0 < x⁻¹ := by positivity
    nlinarith
  have ei : (2 * A * x)⁻¹ = x⁻¹ / (2 * A) := by rw [mul_inv]; field_simp
  have i1 : (2 * A * x)⁻¹ ≤ t ^ (1 / 2 : ℝ) / A := by
    rw [ei, hy]
    exact div_le_div_of_nonneg_left (by positivity) hA0 (by linarith)
  have i2 : (2 * A * x)⁻¹ ≤ t / 2 := by
    rw [ei]
    have : x⁻¹ / (2 * A) ≤ x⁻¹ / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    nlinarith
  have i3 : (2 * A * x)⁻¹ ^ 2 ≤ t - t / 2 := by
    rw [ei, div_pow, ht', div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ A ^ 2 := one_le_pow₀ hA
    have h6 : t * 1 ≤ t * A ^ 2 := mul_le_mul_of_nonneg_left h5 t0.le
    calc t ≤ 2 * (t * A ^ 2) := by linarith
      _ = _ := by ring
  have pw : ∀ r, t / 2 ≤ r → A * r ^ (-(1 / 2) : ℝ) ≤ 2 * A * x := fun r hr => by
    have h5 : r ^ (-(1 / 2) : ℝ) ≤ (t / 4) ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have h6 : (t / 4) ^ (-(1 / 2) : ℝ) = 2 * x := by
      rw [Real.div_rpow t0.le (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
      ring
    calc _ ≤ A * (2 * x) := by rw [← h6]; gcongr
      _ = _ := by ring
  have near : ∀ r, t / 2 ≤ r → phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (2 * A * x) := fun r hr =>
    (hrate r (by linarith)).trans (ENNReal.ofReal_le_ofReal (pw r hr))
  have near' : ∀ r ∈ Ico (t / 2) (t + 1), phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal e₀ := fun r hr =>
    (near r hr.1).trans (ENNReal.ofReal_le_ofReal h4)
  obtain ⟨d₁, g, s, hS⟩ := hsplit e₀ ⟨e0, e2⟩ (t / 2) (t + 1) f f₀ (by linarith) (by linarith) hf hf₀ hent near'
  have hE := hen' e₀ ⟨e0, e3⟩ (t / 2) (t + 1) f f₀ d₁ g s (by linarith) (by linarith) hf hf₀ hent near' hS
  have hD : GF.Dt p γ C₀ CE ce e₀ (2 * A * x) (t / 2) (t + 1) t f f₀ d₁ g s :=
    ⟨⟨hp, by linarith, by linarith, e0.le, hf, near'⟩, hS, ⟨hE.1, hE.2.1, hE.2.2⟩, ⟨by linarith, by linarith⟩, i3,
      fun r hr => (near r hr.1).trans (ENNReal.ofReal_le_ofReal (by have : 0 < 2 * A * x := by positivity
                                                                    linarith))⟩
  have rm : ∀ r ∈ Icc (t - (2 * A * x)⁻¹) t, t / 2 ≤ r := fun r hr => by linarith [hr.1]
  have hW : GW.Wv a (2 * A * x) (t - (2 * A * x)⁻¹) t := by
    refine ⟨fun i => (ha i).1, fun i r hr y => ?_, fun i r hr y => ?_⟩
    · exact ((ha i).2 r (by linarith [rm r hr]) y).1.trans (pw r (rm r hr))
    · refine ((ha i).2 r (by linarith [rm r hr]) y).2.trans ?_
      have h5 : r⁻¹ ≤ 2 * t⁻¹ := by
        have := inv_anti₀ (by linarith) (rm r hr)
        rwa [inv_div, div_eq_mul_inv] at this
      calc A * r⁻¹ ≤ A * (2 * t⁻¹) := by gcongr
        _ ≤ 4 * A ^ 2 * t⁻¹ := by
          have : 0 < t⁻¹ := by positivity
          have h6 : 2 * A ≤ 4 * A ^ 2 := by nlinarith
          nlinarith
        _ = _ := by rw [← hxx]; ring
  have hU : ∀ r ∈ Icc (t - (2 * A * x)⁻¹) t, ∀ y, GW.fd V ts f a r y ≤ ζ * (2 * A * x) := fun r hr y => by
    have h5 := h2 r ⟨by linarith [hr.1], hr.2⟩ y
    refine le_trans h5 ?_
    have : 0 ≤ ζ * x := by positivity
    nlinarith
  have key := h1 (t / 2) (t + 1) t f f₀ d₁ g s hD V hV.γ_eq ts a hW hU
  refine le_trans ?_ hδδ
  calc _ ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal (δ' / (2 * A) * (2 * A * x)) := mul_le_mul_right key _
    _ = ENNReal.ofReal δ' := by
      rw [← ENNReal.ofReal_mul (by positivity), hy]
      congr 1
      field_simp

end DiffusionWaves
