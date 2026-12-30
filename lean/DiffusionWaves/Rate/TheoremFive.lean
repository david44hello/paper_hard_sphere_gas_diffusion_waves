-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.FiveWavesDefs

public import DiffusionWaves.Rate.LocalNormalized
public import DiffusionWaves.Rate.LocalTheorem

public import DiffusionWaves.Fluid.WavesDefs
public import DiffusionWaves.Fluid.WaveMass
public import DiffusionWaves.Fluid.WaveEquation
public import DiffusionWaves.Fluid.BecomesWaves

public import DiffusionWaves.Line.Theorem11

public import DiffusionWaves.Rate.IntegrableEntropy

public import DiffusionWaves.Rate.WaveBounds

public import DiffusionWaves.Rate.GasMasses

public import DiffusionWaves.Rate.MassNear

public import DiffusionWaves.Rate.GasFollows

public import DiffusionWaves.Kinetic.GasLateSize

public import DiffusionWaves.Fluid.LateMono

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma strip_le {G : Phase → ℝ} (hG : Integrable G volume) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    |∫ x in x₁..x₂, ∫ v : Vec3, G (x, v)| ≤ ∫ z : Phase, |G z| := by
  have hG' : Integrable G ((volume : Measure ℝ).prod (volume : Measure Vec3)) := hG
  have h1 : Integrable (fun x : ℝ => ∫ v : Vec3, |G (x, v)|) volume := hG'.norm.integral_prod_left
  have h2 : ∫ z : Phase, |G z| = ∫ x : ℝ, ∫ v : Vec3, |G (x, v)| := integral_prod (fun z : Phase => |G z|) hG'.norm
  rw [intervalIntegral.integral_of_le hx, ← Real.norm_eq_abs, h2]
  calc ‖∫ x in Ioc x₁ x₂, ∫ v : Vec3, G (x, v)‖ ≤ ∫ x in Ioc x₁ x₂, ∫ v : Vec3, |G (x, v)| :=
        norm_integral_le_of_norm_le h1.integrableOn (Eventually.of_forall fun x => norm_integral_le_integral_norm _)
    _ ≤ ∫ x : ℝ, ∫ v : Vec3, |G (x, v)| := setIntegral_le_integral h1 (Eventually.of_forall fun x => integral_nonneg fun v => abs_nonneg _)

private lemma weight_integrable {D : Phase → ℝ} (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * D z) volume) {P : Vec3 → ℝ} (hP : Continuous P)
    (hPb : ∀ v, |P v| ≤ 1 + ‖v‖ ^ 2) : Integrable (fun z : Phase => D z * P z.2) volume ∧
      ∫ z : Phase, |D z * P z.2| ≤ ∫ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * D z‖ := by
  have hpos : ∀ v : Vec3, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hle : ∀ z : Phase, ‖D z * P z.2‖ ≤ ‖(1 + ‖z.2‖ ^ 2) * D z‖ := fun z => by
    rw [norm_mul, norm_mul, mul_comm, Real.norm_eq_abs (1 + ‖z.2‖ ^ 2), abs_of_pos (hpos z.2)]
    exact mul_le_mul_of_nonneg_right (hPb z.2) (norm_nonneg _)
  have hq : Continuous fun v : Vec3 => P v / (1 + ‖v‖ ^ 2) := hP.div (by fun_prop) fun v => (hpos v).ne'
  have hq' : Continuous fun z : Phase => P z.2 / (1 + ‖z.2‖ ^ 2) := hq.comp continuous_snd
  have he : ∀ z : Phase, (1 + ‖z.2‖ ^ 2) * D z * (P z.2 / (1 + ‖z.2‖ ^ 2)) = D z * P z.2 := fun z => by
    have := (hpos z.2).ne'
    field_simp
  have hm : AEStronglyMeasurable (fun z : Phase => D z * P z.2) volume := by
    simp only [← he]
    exact hi.aestronglyMeasurable.mul hq'.aestronglyMeasurable
  have hG : Integrable (fun z : Phase => D z * P z.2) volume := hi.norm.mono' hm (Eventually.of_forall hle)
  exact ⟨hG, integral_mono hG.norm hi.norm hle⟩

private lemma excess_general {D : Phase → ℝ} (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * D z) volume) :
    ∃ K₀ > (0 : ℝ), ∀ x₁ x₂ : ℝ, x₁ < x₂ → |∫ x in x₁..x₂, ∫ v : Vec3, D (x, v)| ≤ K₀ ∧
      (∀ i : Fin 3, |∫ x in x₁..x₂, ∫ v : Vec3, D (x, v) * v i| ≤ K₀) ∧ |∫ x in x₁..x₂, ∫ v : Vec3, D (x, v) * ‖v‖ ^ 2| ≤ K₀ := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z : Phase, ‖(1 + ‖z.2‖ ^ 2) * D z‖ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun z => norm_nonneg _
  have key : ∀ P : Vec3 → ℝ, Continuous P → (∀ v, |P v| ≤ 1 + ‖v‖ ^ 2) → ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      |∫ x in x₁..x₂, ∫ v : Vec3, D (x, v) * P v| ≤ I + 1 := fun P hP hPb x₁ x₂ hx => by
    obtain ⟨h1, h2⟩ := weight_integrable hi hP hPb
    have h3 := strip_le h1 hx.le
    rw [← hI] at h2
    exact (h3.trans h2).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨I + 1, by linarith, fun x₁ x₂ hx => ⟨?_, fun i => ?_, ?_⟩⟩
  · have := key (fun _ => 1) continuous_const (fun v => by rw [abs_one]; linarith [sq_nonneg ‖v‖]) x₁ x₂ hx
    simpa only [mul_one] using this
  · refine key (fun v => v i) (by fun_prop) (fun v => ?_) x₁ x₂ hx
    have h1 : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
    nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  · exact key (fun v => ‖v‖ ^ 2) (by fun_prop) (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; linarith) x₁ x₂ hx

/-- For integrable data the excess in every interval is bounded. -/
theorem excess_of_integrable {f₀ : Phase → ℝ} (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) :
    ∃ K₀ > (0 : ℝ), ExcessBound K₀ f₀ (eqGas 1 0 1) :=
  excess_general (D := fun z => f₀ z - eqGas 1 0 1 z) hi

/-- The waves at two points that are not far from each other. -/
theorem waveAt_shift {V : FluidPar} {m : Fin 5 → ℝ} {A : ℝ} (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (waveAt V m i)) (Ioi 0 ×ˢ univ) ∧
    ∀ t ≥ (1 : ℝ), ∀ x, |waveAt V m i t x| ≤ A * t ^ (-(1 / 2) : ℝ) ∧ |deriv (fun s => waveAt V m i s x) t| + |deriv (waveAt V m i t) x| ≤ A * t⁻¹)
    (i : Fin 5) {t : ℝ} (ht : 1 ≤ t) (x y : ℝ) : |waveAt V m i t y - waveAt V m i t x| ≤ A * t⁻¹ * |y - x| := by
  obtain ⟨hs, hb⟩ := hA i
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hd : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ (waveAt V m i t) x := fun x _ => by
    have h1 : DifferentiableAt ℝ (Function.uncurry (waveAt V m i)) (t, x) :=
      (hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.2 ht0, mem_univ x⟩)).differentiableAt (by simp)
    exact h1.comp x (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => (t, x)) x)
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le hd (fun x _ => by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb t ht x).2) (mem_univ x) (mem_univ y)
  simpa only [Real.norm_eq_abs] using this

/-- **Theorem 1.3 (Theorem 7.1).** A localized disturbance of any size becomes a sum of five explicit diffusion waves, up to an error of `o(t^{-1/2})` in the norm `‖·‖_p`. The
waves depend only on five numbers, which are linear in the total excess of mass, momentum and energy. `V` holds the viscosity and the heat conduction of the gas. -/
theorem theorem_1_3 (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (hi : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * (f₀ z - eqGas 1 0 1 z)) volume) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) f f₀ ∧ (∀ g : ℝ → Phase → ℝ, IsSolution 1 p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
      Tendsto (fun t => ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        phaseNorm p (fun z => f t z - eqGas 1 0 1 z - fiveWaves V (fiveMasses f₀) t z)) atTop (𝓝 0) := by
  have he := entropy_of_integrable hp hm h0 hn hi
  have hreal : ∀ {x : ℝ≥0∞}, x < ⊤ → ∃ r > (0 : ℝ), x ≤ ENNReal.ofReal r := fun {x} hx =>
    ⟨x.toReal + 1, by positivity, (ENNReal.ofReal_toReal hx.ne).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  obtain ⟨P, hP, hnP⟩ := hreal hn
  obtain ⟨h, hh, heh⟩ := hreal he
  obtain ⟨K₀, hK₀, hE⟩ := excess_of_integrable hi
  obtain ⟨W, hW⟩ := theorem_1_1 H (U := 0) hp one_pos one_pos hP hh
  obtain ⟨f, hf, huniq, -, -⟩ := hW f₀ hm h0 hnP heh
  refine ⟨f, hf, huniq, ?_⟩
  obtain ⟨A₀', hA₀', hrate'⟩ := theorem_6_1 H (U := 0) hp one_pos one_pos hP hh hK₀
  obtain ⟨A₀, hA₀e⟩ : ∃ A₀, A₀ = max 1 A₀' := ⟨_, rfl⟩
  have hA₀ : 1 ≤ A₀ := hA₀e ▸ le_max_left _ _
  have hrate : ∀ t ≥ (1 : ℝ), phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (A₀ * t ^ (-(1 / 2) : ℝ)) := fun t ht => by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    exact (hrate' f f₀ hf hnP heh hE t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hA₀e ▸ le_max_right _ _) (Real.rpow_nonneg ht0 _)))
  obtain ⟨ts, hts, C₁, hC₁, T₁, hT₁, hlate⟩ := gas_late_size H hp hP hh hV
  obtain ⟨C₂, hC₂, T₂, hT₂, hquiet⟩ := gas_quiet H hp hP hh hts hV
  obtain ⟨e₀, he₀, hq⟩ := hquiet 1 le_rfl
  obtain ⟨hint, hmass⟩ := gas_masses H hV hp hts hf hm h0 hn hi
  obtain ⟨B, hB⟩ := mass_near H hV hp hts hf hm h0 hn hi
  obtain ⟨Aw, hAw, hwave⟩ := wave_bounds V (fiveMasses f₀)
  -- one constant for the fluid
  obtain ⟨C, hCe⟩ : ∃ C, C = max (max (C₁ * A₀) C₂) (max A₀ 2) := ⟨_, rfl⟩
  have hCa : C₁ * A₀ ≤ C := hCe ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hC₂' : C₂ ≤ C := hCe ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCA : A₀ ≤ C := hCe ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 2 ≤ C := hCe ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hC₁' : C₁ ≤ C := (le_mul_of_one_le_right (zero_le_one.trans hC₁) hA₀).trans hCa
  have hC : 1 ≤ C := one_le_two.trans hC2
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨T₄, hT₄, hprim⟩ := primitives_bounded V hC
  obtain ⟨Ti, hTi⟩ := eventually_atTop.1 hint
  obtain ⟨T, hTe⟩ : ∃ T, T = max (max (max T₁ T₂) (max T₄ (ts + 1))) Ti := ⟨_, rfl⟩
  have hT1 : T₁ ≤ T := hTe ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hT2 : T₂ ≤ T := hTe ▸ ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hT4 : T₄ ≤ T := hTe ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT5 : ts + 1 ≤ T := hTe ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT6 : Ti ≤ T := hTe ▸ le_max_right _ _
  have hT0 : 1 ≤ T := by linarith
  obtain ⟨Jst, hF₁, hsize⟩ := hlate f f₀ hf hnP heh T hT1
  have hF := hF₁.mono hC₁'
  obtain ⟨K₁, hK₁, hstart⟩ := gas_primitives H hp hP hh hts hT5 hK₀ hV hC
  obtain ⟨K, -, hK⟩ := hprim K₁ hK₁
  have hprims := hK T _ Jst hT4 hF (hstart f f₀ hf hnP heh hE Jst hF)
  have hs : ∀ t ≥ T, ∀ y, (gasFlow V ts f).absU t y + Jst t y ≤ C * t ^ (-(1 / 2) : ℝ) := fun t ht y =>
    (hsize A₀ hA₀ hrate t ht y).trans (mul_le_mul_of_nonneg_right hCa (Real.rpow_nonneg (by linarith) _))
  have hhalf : Tendsto (fun t : ℝ => C * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  have hQ : ∀ᶠ t in atTop, QuietFlow V C T 1 (C * t ^ (-(1 / 2) : ℝ)) t (gasFlow V ts f) := by
    filter_upwards [hhalf.eventually_lt_const he₀.1, eventually_ge_atTop (2 * T)] with t ht1 ht2
    have ht0 : 0 < t := by linarith
    have hr0 : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
    have hε : 0 < C * t ^ (-(1 / 2) : ℝ) := mul_pos hC0 hr0
    have hinv : 1 * (C * t ^ (-(1 / 2) : ℝ)) ^ (-2 : ℝ) = t / C ^ 2 := by
      rw [one_mul, Real.mul_rpow hC0.le hr0.le, ← Real.rpow_mul ht0.le, Real.rpow_neg hC0.le, Real.rpow_two]
      norm_num
      rw [mul_comm, div_eq_mul_inv]
    have hquarter : t / C ^ 2 ≤ t / 4 := div_le_div_of_nonneg_left ht0.le (by norm_num) (by nlinarith)
    refine (hq f f₀ hf hnP heh _ ⟨hε, ht1⟩ T hT2 t (by rw [hinv]; linarith) (by rw [hinv]; exact hquarter) fun s hs => ?_).mono hC₂' hε zero_le_one
    rw [hinv] at hs
    have hs1 : t / 4 ≤ s := by linarith [hs.1]
    have hsT : 1 ≤ s := by linarith [hs.1]
    refine (hrate s hsT).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : s ^ (-(1 / 2) : ℝ) ≤ 2 * t ^ (-(1 / 2) : ℝ) := by
      have h5 : s ^ (-(1 / 2) : ℝ) ≤ (t / 4) ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hs1 (by norm_num)
      have h6 : (t / 4) ^ (-(1 / 2) : ℝ) = 2 * t ^ (-(1 / 2) : ℝ) := by
        rw [Real.div_rpow ht0.le (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
        ring
      exact h5.trans_eq h6
    calc A₀ * s ^ (-(1 / 2) : ℝ) ≤ C * (2 * t ^ (-(1 / 2) : ℝ)) := mul_le_mul hCA h4 (Real.rpow_nonneg (by linarith) _) hC0.le
      _ = 2 * (C * t ^ (-(1 / 2) : ℝ)) := by ring
  have hbec := fluid_becomes_waves V hF hprims hs hQ (fun t ht => hTi t (hT6.trans ht)) hmass
  -- one constant for the gas
  obtain ⟨A, hAe⟩ : ∃ A, A = max C Aw := ⟨_, rfl⟩
  have hAC : C ≤ A := hAe ▸ le_max_left _ _
  have hAA : Aw ≤ A := hAe ▸ le_max_right _ _
  have hA0 : 0 < A := hC0.trans_le hAC
  have hγ := hV.γ_eq
  rw [show fiveWaves V (fiveMasses f₀) = waveSum (waveAt V (fiveMasses f₀)) from fiveWaves_eq V _]
  refine gas_follows_fluid H hV hp hts (hC.trans hAC) hf hn he (fun t ht => (hrate t ht).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hCA.trans hAC) (Real.rpow_nonneg (by linarith) _)))) (fun i => ⟨(hwave i).1, fun t ht x => ⟨?_, ?_⟩⟩) fun η hη => ?_
  · exact ((hwave i).2 t ht x).1.trans (mul_le_mul_of_nonneg_right hAA (Real.rpow_nonneg (by linarith) _))
  · exact ((hwave i).2 t ht x).2.trans (mul_le_mul_of_nonneg_right hAA (inv_nonneg.2 (by linarith)))
  obtain ⟨S, hS⟩ := eventually_atTop.1 hB
  have hsmall : Tendsto (fun t : ℝ => 10 * (Aw * |B|) * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (10 * (Aw * |B|))
  filter_upwards [hbec (η / 2) (half_pos hη), hsmall.eventually_lt_const (half_pos hη), eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 * S)]
    with t h1 h2 h3 h4 s hs x
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hsC : s ∈ Icc (t - t ^ (1 / 2 : ℝ) / C) t := ⟨(sub_le_sub_left (div_le_div_of_nonneg_left hr0.le hC0 hAC) t).trans hs.1, hs.2⟩
  have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht0]; norm_num
  have hs2 : t / 2 ≤ s := by
    have h5 : t ^ (1 / 2 : ℝ) / C ≤ t ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left hr0.le one_pos hC
    have h6 : 2 ≤ t ^ (1 / 2 : ℝ) := by nlinarith
    rw [div_one] at h5
    nlinarith [hsC.1]
  have hs1 : 1 ≤ s := by linarith
  have hy := hS s (by linarith) x
  have hBabs : |massY ts f s x - x| ≤ |B| := hy.trans (le_abs_self B)
  have hsinv : s⁻¹ ≤ 2 * t⁻¹ := by
    calc s⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ (by positivity) hs2
      _ = 2 * t⁻¹ := by rw [inv_div]; ring
  have hshift : ∀ i, |waveAt V (fiveMasses f₀) i s (massY ts f s x) - waveAt V (fiveMasses f₀) i s x| ≤ 2 * (Aw * |B|) * t⁻¹ := fun i => by
    refine (waveAt_shift hwave i hs1 x _).trans ?_
    calc Aw * s⁻¹ * |massY ts f s x - x| ≤ Aw * (2 * t⁻¹) * |B| := by gcongr
      _ = 2 * (Aw * |B|) * t⁻¹ := by ring
  have hmain := h1 s hsC (massY ts f s x)
  rw [hγ] at hmain
  have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c => abs_sub_le a b c
  have g0 := htri ((gasFlow V ts f).rp V s (massY ts f s x)) (waveAt V (fiveMasses f₀) 0 s (massY ts f s x)) (waveAt V (fiveMasses f₀) 0 s x)
  have g1 := htri ((gasFlow V ts f).rm V s (massY ts f s x)) (waveAt V (fiveMasses f₀) 1 s (massY ts f s x)) (waveAt V (fiveMasses f₀) 1 s x)
  have g2 := htri ((gasFlow V ts f).S s (massY ts f s x)) (waveAt V (fiveMasses f₀) 2 s (massY ts f s x)) (waveAt V (fiveMasses f₀) 2 s x)
  have g3 := htri ((gasFlow V ts f).w₁ s (massY ts f s x)) (waveAt V (fiveMasses f₀) 3 s (massY ts f s x)) (waveAt V (fiveMasses f₀) 3 s x)
  have g4 := htri ((gasFlow V ts f).w₂ s (massY ts f s x)) (waveAt V (fiveMasses f₀) 4 s (massY ts f s x)) (waveAt V (fiveMasses f₀) 4 s x)
  have hmain' : |(gasFlow V ts f).rp V s (massY ts f s x) - waveAt V (fiveMasses f₀) 0 s (massY ts f s x)| +
      |(gasFlow V ts f).rm V s (massY ts f s x) - waveAt V (fiveMasses f₀) 1 s (massY ts f s x)| +
        |(gasFlow V ts f).S s (massY ts f s x) - waveAt V (fiveMasses f₀) 2 s (massY ts f s x)| +
          |(gasFlow V ts f).w₁ s (massY ts f s x) - waveAt V (fiveMasses f₀) 3 s (massY ts f s x)| +
            |(gasFlow V ts f).w₂ s (massY ts f s x) - waveAt V (fiveMasses f₀) 4 s (massY ts f s x)| ≤ η / 2 * t ^ (-(1 / 2) : ℝ) := hmain
  have htinv : 10 * (Aw * |B|) * t⁻¹ ≤ η / 2 * t ^ (-(1 / 2) : ℝ) := by
    have h7 : t⁻¹ = t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add ht0]; norm_num; rw [Real.rpow_neg_one]
    rw [h7, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg ht0.le _)
  linarith [hshift 0, hshift 1, hshift 2, hshift 3, hshift 4]

end DiffusionWaves
