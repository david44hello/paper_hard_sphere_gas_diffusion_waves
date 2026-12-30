-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.Excess

public import DiffusionWaves.Rate.Theorem12

public import DiffusionWaves.Kinetic.GasLate

public import DiffusionWaves.Kinetic.GasQuiet

public import DiffusionWaves.Kinetic.GasLeFluid

public import DiffusionWaves.Kinetic.GasParExists

public import DiffusionWaves.Fluid.LateMono

public import DiffusionWaves.Fluid.Quiet

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Lemma 6.8 (doubling):** near each time there is one from which the function `d` was at most twice as large for a long time. -/
theorem doubling {d : ℝ → ℝ} {Λ B t' : ℝ} (hΛ : 0 < Λ) (h0 : 0 < d t') (hB : ∀ s ∈ Icc (t' - 2 * (Λ * (d t' ^ 2)⁻¹)) t', d s ≤ B) :
    ∃ t ∈ Icc (t' - 2 * (Λ * (d t' ^ 2)⁻¹)) t', d t' ≤ d t ∧ ∀ s ∈ Icc (t - Λ * (d t ^ 2)⁻¹) t, d s ≤ 2 * d t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he⟩ : ∃ e, e = Λ * (d t' ^ 2)⁻¹ := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  rw [← he] at hcon hB
  have hstep : ∀ n : ℕ, ∃ t, t' - 2 * e * (1 - (1 / 4) ^ n) ≤ t ∧ t ≤ t' ∧ 2 ^ n * d t' ≤ d t := by
    intro n
    induction n with
    | zero => exact ⟨t', by simp, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih
      have hq : (0 : ℝ) < (1 / 4) ^ n := by positivity
      have hmem : t ∈ Icc (t' - 2 * e) t' := ⟨by nlinarith, h2⟩
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      have hge : d t' ≤ d t := (le_mul_of_one_le_left h0.le hpow).trans h3
      obtain ⟨s, hs, hds⟩ := hcon t hmem hge
      have hlen : Λ * (d t ^ 2)⁻¹ ≤ e * (1 / 4) ^ n := by
        have h4 : (2 ^ n * d t') ^ 2 ≤ d t ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        have h5 : (d t ^ 2)⁻¹ ≤ ((2 ^ n * d t') ^ 2)⁻¹ := inv_anti₀ (by positivity) h4
        have h6 : ((2 ^ n * d t') ^ 2)⁻¹ = (d t' ^ 2)⁻¹ * (1 / 4) ^ n := by
          rw [mul_pow, mul_inv, mul_comm, one_div, inv_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
        calc Λ * (d t ^ 2)⁻¹ ≤ Λ * ((d t' ^ 2)⁻¹ * (1 / 4) ^ n) := mul_le_mul_of_nonneg_left (h5.trans_eq h6) hΛ.le
          _ = _ := by rw [he]; ring
      refine ⟨s, ?_, hs.2.trans h2, ?_⟩
      · have h7 : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4) ^ n / 4 := by rw [pow_succ]; ring
        rw [h7]
        have := mul_pos he0 hq
        linarith [hs.1]
      · rw [pow_succ]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / d t') (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨t, h1, h2, h3⟩ := hstep n
  have hq : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have := hB t ⟨by nlinarith, h2⟩
  rw [div_lt_iff₀ h0] at hn
  linarith

/-- A long time interval in which the distance to `M` is at most `2 ε`, and `ε` at its end, does not exist for small `ε` and late times. -/
theorem no_long_quiet (H : CitedInputs) {p P h K₀ : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hK : 0 < K₀) :
    ∃ Λ ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ T ≥ (1 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ →
      phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h → ExcessBound K₀ f₀ (eqGas 1 0 1) →
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t : ℝ, T ≤ t - Λ * ε ^ (-2 : ℝ) → Λ * ε ^ (-2 : ℝ) ≤ t / 4 →
          (∀ s ∈ Icc (t - Λ * ε ^ (-2 : ℝ)) t, phaseNorm p (fun z => f s z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (2 * ε)) →
            phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (ε / 2) := by
  obtain ⟨V, hV⟩ := exists_gasPar H
  obtain ⟨ts, hts, C₁, hC₁, T₁, hT₁, hlate⟩ := gas_late H hp hP hh hV
  obtain ⟨C₂, hC₂, T₂, hT₂, hquiet⟩ := gas_quiet H hp hP hh hts hV
  obtain ⟨C₃, hC₃, T₃, hT₃, hgas⟩ := gas_le_fluid H hp hP hh hts hV
  obtain ⟨C, hCe⟩ : ∃ C, C = max C₁ C₂ := ⟨_, rfl⟩
  have hC1 : C₁ ≤ C := hCe ▸ le_max_left _ _
  have hC2 : C₂ ≤ C := hCe ▸ le_max_right _ _
  have hC : 1 ≤ C := hC₁.trans hC1
  obtain ⟨T₄, hT₄, hprim⟩ := primitives_bounded V hC
  obtain ⟨Ta, hTa⟩ : ∃ Ta, Ta = max (max T₁ T₄) (ts + 1) := ⟨_, rfl⟩
  have ha1 : T₁ ≤ Ta := hTa ▸ (le_max_left _ _).trans (le_max_left _ _)
  have ha2 : T₄ ≤ Ta := hTa ▸ (le_max_right _ _).trans (le_max_left _ _)
  have ha3 : ts + 1 ≤ Ta := hTa ▸ le_max_right _ _
  obtain ⟨K₁, hK₁, hstart⟩ := gas_primitives H hp hP hh hts ha3 hK hV hC
  obtain ⟨K, hKK, hprim'⟩ := hprim K₁ hK₁
  obtain ⟨C', hC', T₅, hT₅, hsmall⟩ := quiet_is_smaller V hC hKK
  have hC30 : 0 < C₃ := zero_lt_one.trans_le hC₃
  have hC'0 : 0 < C' := zero_lt_one.trans_le hC'
  obtain ⟨Λ, hΛe⟩ : ∃ Λ, Λ = (8 * C₃ * C') ^ 2 := ⟨_, rfl⟩
  have hbase : 1 ≤ 8 * C₃ * C' := by nlinarith
  have hΛ : 1 ≤ Λ := hΛe ▸ one_le_pow₀ hbase
  have hΛp : C' * Λ ^ (-(1 / 2) : ℝ) = 1 / (8 * C₃) := by
    have h1 : Λ ^ (-(1 / 2) : ℝ) = (8 * C₃ * C')⁻¹ := by
      rw [hΛe, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [h1]; field_simp
  obtain ⟨e₁, he₁, hq⟩ := hquiet Λ hΛ
  obtain ⟨e₂, he₂, hs⟩ := hsmall Λ hΛ (1 / (8 * C₃)) (by positivity)
  obtain ⟨e₃, he₃, hg⟩ := hgas Λ hΛ (1 / 4) (by norm_num)
  obtain ⟨Tb, hTb⟩ : ∃ Tb, Tb = max (max Ta T₂) (max T₃ T₅) := ⟨_, rfl⟩
  have hb1 : Ta ≤ Tb := hTb ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : T₂ ≤ Tb := hTb ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : T₃ ≤ Tb := hTb ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hb4 : T₅ ≤ Tb := hTb ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Λ, hΛ, min e₁ (min e₂ e₃), ⟨lt_min he₁.1 (lt_min he₂.1 he₃.1), (min_le_left _ _).trans_lt he₁.2⟩, Tb, by linarith,
    fun f f₀ hf hf₀ he hE ε hε t ht1 ht2 hnear => ?_⟩
  have hε0 := hε.1
  have hε1 : ε ∈ Ioo (0 : ℝ) e₁ := ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩
  have hε2 : ε ∈ Ioo (0 : ℝ) e₂ := ⟨hε0, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε3 : ε ∈ Ioo (0 : ℝ) e₃ := ⟨hε0, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨Ja, hJa⟩ := hlate f f₀ hf hf₀ he Ta ha1
  obtain ⟨Jb, hJb⟩ := hlate f f₀ hf hf₀ he Tb (ha1.trans hb1)
  have hJa' := hJa.mono hC1
  have hK' := hprim' Ta _ Ja ha2 hJa' (hstart f f₀ hf hf₀ he hE Ja hJa')
  have hQ := (hq f f₀ hf hf₀ he ε hε1 Tb hb2 t ht1 ht2 hnear).mono hC2 hε0 (zero_le_one.trans hΛ)
  have hfl := hs ε hε2 Tb t _ Jb hb4 (hJb.mono hC1) hQ fun s hs => hK' s (hb1.trans hs)
  have hfin := hg f f₀ hf hf₀ he ε hε3 t (hb3.trans ht1) ht2 hnear _ (by positivity) hfl
  refine hfin.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hΛp]; field_simp; ring

/-- Theorem 6.1 for the Maxwellian with density one, mean velocity zero and temperature one. -/
theorem local_normalized (H : CitedInputs) {p P h K₀ : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) (hK : 0 < K₀) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h → ExcessBound K₀ f₀ (eqGas 1 0 1) →
        ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (C * t ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨Λ, hΛ, ε₀, hε₀, T, hT, hno⟩ := no_long_quiet H hp hP hh hK
  obtain ⟨C₀, hC₀, hrate⟩ := rate_normalized H hp hP hh
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨X, hX⟩ : ∃ X, X = max (2 * T) (2 * (C₀ / ε₀) ^ 4) := ⟨_, rfl⟩
  have hX1 : 2 * T ≤ X := hX ▸ le_max_left _ _
  have hX2 : 2 * (C₀ / ε₀) ^ 4 ≤ X := hX ▸ le_max_right _ _
  have hX0 : 1 ≤ X := by linarith
  refine ⟨Real.sqrt (8 * Λ) + C₀ * X, by positivity, fun f f₀ hf hf₀ he hE t' ht' => ?_⟩
  have hr := (hrate f f₀ hf hf₀ he).1
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, d = fun t => (phaseNorm p (fun z => f t z - eqGas 1 0 1 z)).toReal := ⟨_, rfl⟩
  have hdn : ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) = ENNReal.ofReal (d t) := fun t ht => by
    rw [hd]; exact (ENNReal.ofReal_toReal ((hr t ht).trans_lt ENNReal.ofReal_lt_top).ne).symm
  have hdle : ∀ t ≥ (1 : ℝ), d t ≤ C₀ * t ^ (-(1 / 4) : ℝ) := fun t ht => by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have := hr t ht
    rw [hdn t ht] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  rw [hdn t' ht']
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_)
  have ht0 : 0 < t' := zero_lt_one.trans_le ht'
  have hsq0 : 0 < Real.sqrt (8 * Λ) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨r, hr'⟩ : ∃ r, r = t' ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr' ▸ Real.rpow_pos_of_pos ht0 _
  have hr4 : r ^ 4 = t' := by rw [hr', ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hm2 : t' ^ (-(1 / 2) : ℝ) = (r ^ 2)⁻¹ := by
    rw [hr', Real.rpow_neg ht0.le, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hm4 : t' ^ (-(1 / 4) : ℝ) = r⁻¹ := by rw [hr', Real.rpow_neg ht0.le]
  rw [hm2] at hlt
  have hd0 : 0 < d t' := lt_trans (by positivity) hlt
  have hdr : Real.sqrt (8 * Λ) + C₀ * X < d t' * r ^ 2 := by
    rwa [← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at hlt
  have hdr' : d t' * r ≤ C₀ := by
    have := hdle t' ht'
    rwa [hm4, ← div_eq_mul_inv, le_div_iff₀ hr0] at this
  have hXr : X < r := by
    have h1 : C₀ * X < C₀ * r := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hC₀.le
  have hr1 : 1 ≤ r := hX0.trans hXr.le
  have hXt : X < t' := by
    rw [← hr4]
    calc X < r := hXr
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
  have hlen : Λ * (d t' ^ 2)⁻¹ ≤ t' / 8 := by
    have h1 : Real.sqrt (8 * Λ) ≤ d t' * r ^ 2 := by nlinarith
    have h2 := pow_le_pow_left₀ hsq0.le h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hr4] at h2
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hrange : ∀ s ∈ Icc (t' - 2 * (Λ * (d t' ^ 2)⁻¹)) t', 3 / 4 * t' ≤ s := fun s hs => by linarith [hs.1]
  have hlate1 : ∀ s, 3 / 4 * t' ≤ s → 1 ≤ s := fun s hs => by linarith
  obtain ⟨t, ht, hge, hback⟩ := doubling (d := d) (B := C₀) hΛ0 hd0 fun s hs => by
    have h1 := hlate1 s (hrange s hs)
    exact (hdle s h1).trans (mul_le_of_le_one_right hC₀.le (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)))
  have ht34 := hrange t ht
  have ht1 := hlate1 t ht34
  have htpos : 0 < t := zero_lt_one.trans_le ht1
  have hdt0 : 0 < d t := hd0.trans_le hge
  have hpow : d t ^ (-2 : ℝ) = (d t ^ 2)⁻¹ := by
    rw [Real.rpow_neg hdt0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlen' : Λ * (d t ^ 2)⁻¹ ≤ t' / 8 :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hd0.le hge 2)) hΛ0.le).trans hlen
  have hsmall : d t < ε₀ := by
    refine (hdle t ht1).trans_lt ?_
    have h1 : C₀ / ε₀ < t ^ (1 / 4 : ℝ) := by
      calc C₀ / ε₀ = ((C₀ / ε₀) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hC₀ hε₀.1).le]; norm_num
        _ < t ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by have := hε₀.1; positivity) (by linarith) (by norm_num)
    rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos htpos _)]
    rw [div_lt_iff₀ hε₀.1] at h1
    linarith
  have hend := hno f f₀ hf hf₀ he hE (d t) ⟨hdt0, hsmall⟩ t (by rw [hpow]; linarith) (by rw [hpow]; linarith) fun s hs => by
    rw [hpow] at hs
    rw [hdn s (by linarith [hs.1])]
    exact ENNReal.ofReal_le_ofReal (hback s hs)
  rw [hdn t ht1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hend
  linarith

end DiffusionWaves
