-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.ShearStress

public import DiffusionWaves.Line.Shift

public import DiffusionWaves.Line.Bound

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.GasInterval

import Mathlib

@[expose] public section

/-!
# The balance of the momentum in the mass coordinate
-/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

lemma sb_restrict {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    IsSolution 1 p 0 (Icc 0 T) f f₀ := by
  refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1, fun t ht => hf.bounded t ht.1,
    hf.init, ?_⟩
  filter_upwards [hf.mild] with z hz
  exact fun t ht => hz t ht.1

lemma sb_entropy_init {p ρ θ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    relEnt (f 0) (eqGas ρ 0 θ) = relEnt f₀ (eqGas ρ 0 θ) := by
  unfold relEnt
  apply lintegral_congr_ae
  filter_upwards [hf.init] with z hz
  rw [hz]

lemma sb_uniform (H : CitedInputs) {p ρ θ : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas ρ 0 θ) < ⊤) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  let h := (relEnt f₀ (eqGas ρ 0 θ)).toReal
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have he' : relEnt (f 0) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
    rw [sb_entropy_init hf, ENNReal.ofReal_toReal he.ne]
  have hf' : IsSolution 1 p 0 (Ici 0) f (f 0) :=
    { hf with init := Filter.EventuallyEq.rfl }
  obtain ⟨C, hC, _, _, hbound⟩ := theorem_2_2 H hp hρ hθ hh
  obtain ⟨M, hM⟩ := hf.bounded 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hM₀ := hM 0 ⟨le_rfl, le_rfl⟩
  have hC₀ : 0 ≤ C := by linarith
  refine ⟨C * max 1 M, mul_nonneg hC₀ (le_trans zero_le_one (le_max_left _ _)), ?_⟩
  intro t ht
  refine ((hbound f (f 0) hf' he').1 t ht).trans ?_
  rw [ENNReal.ofReal_mul hC₀]
  exact mul_le_mul_right (max_le
    (by simpa using ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) M))
    (hM₀.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 M)))) _

noncomputable def sbEntropy (ρ θ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  (relEnt (f t) (eqGas ρ 0 θ)).toReal

lemma sb_entropy_finite {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas ρ 0 θ) < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    relEnt (f t) (eqGas ρ 0 θ) < ⊤ := by
  have h := entropy_line hp hρ hθ (sb_restrict (T := t) hf)
    (a := 0) le_rfl ht le_rfl
  rw [sb_entropy_init hf] at h
  exact lt_of_le_of_lt ((le_add_right le_rfl).trans h) he

lemma sb_entropy_drop {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas ρ 0 θ) < ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sbEntropy ρ θ f t ≤ sbEntropy ρ θ f s ∧
      totalProd f s t ≤ ENNReal.ofReal (sbEntropy ρ θ f s - sbEntropy ρ θ f t) := by
  have h := entropy_line hp hρ hθ (sb_restrict (T := t) hf) hs hst le_rfl
  have hsf := sb_entropy_finite hp hρ hθ hf he hs
  have htf := sb_entropy_finite hp hρ hθ hf he (hs.trans hst)
  have hdf : totalProd f s t < ⊤ :=
    lt_of_le_of_lt ((le_add_left le_rfl).trans h) hsf
  have hr := ENNReal.toReal_mono hsf.ne h
  rw [ENNReal.toReal_add htf.ne hdf.ne] at hr
  unfold sbEntropy
  have hd := ENNReal.toReal_nonneg (a := totalProd f s t)
  refine ⟨by linarith, ?_⟩
  calc
    totalProd f s t = ENNReal.ofReal (totalProd f s t).toReal :=
      (ENNReal.ofReal_toReal hdf.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

structure ShearCut (χ : ℝ → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  smooth : ContDiff ℝ 1 χ
  bound : ∀ x, |χ x| ≤ 1
  one : ∀ x, |x| ≤ 1 → χ x = 1
  zero : ∀ x, 2 < |x| → χ x = 0
  deriv_bound : ∀ x, |deriv χ x| ≤ B
  deriv_zero : ∀ x, 2 < |x| → deriv χ x = 0

lemma sb_cut_exists : ∃ χ : ℝ → ℝ, ∃ B : ℝ, ShearCut χ B := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : ℝ → ℝ := fun x => b x
  have hc : ContDiff ℝ 1 χ := b.contDiff
  have hz : ∀ x, 2 < |x| → χ x = 0 := by
    intro x hx
    apply b.zero_of_le_dist
    simpa [b, Real.dist_eq] using hx.le
  have hd : ∀ x, 2 < |x| → deriv χ x = 0 := by
    intro x hx
    have ha : ∀ᶠ y in 𝓝 x, 2 < |y| :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds hx))
    have heq : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      ha.mono fun y hy => hz y hy
    rw [heq.deriv_eq]
    simp
  have hcont : Continuous (fun x => |deriv χ x|) :=
    (hc.continuous_deriv le_rfl).abs
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-2 : ℝ) 2).Nonempty from ⟨0, by norm_num, by norm_num⟩)
    hcont.continuousOn
  refine ⟨χ, |deriv χ x| + 1, ⟨by positivity, hc, ?_, ?_, hz, ?_, hd⟩⟩
  · intro y
    change |b y| ≤ 1
    rw [abs_of_nonneg (b.nonneg)]
    exact b.le_one
  · intro y hy
    apply b.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, b] using hy
  · intro y
    by_cases hy : 2 < |y|
    · rw [hd y hy, abs_zero]
      positivity
    · have hmem : y ∈ Icc (-2 : ℝ) 2 := abs_le.mp (le_of_not_gt hy)
      exact (hx hmem).trans (le_add_of_nonneg_right zero_le_one)

lemma sb_coord_cont (i : Fin 3) : Continuous (fun v : Vec3 => v i) := by
  have h : Continuous (fun v : Vec3 => inner ℝ (stdBasis i) v) :=
    continuous_const.inner continuous_id
  simpa only [inner_stdBasis_left] using h

lemma sb_coord_le (i : Fin 3) (v : Vec3) : |v i| ≤ ang v := by
  have h : |v i| ≤ ‖v‖ := by
    simpa only [inner_stdBasis_left, stdBasis_norm, one_mul] using
      abs_real_inner_le_norm (stdBasis i) v
  apply h.trans
  nlinarith [ang_sq v, ang_pos v, norm_nonneg v]

lemma sb_coord_sq (i : Fin 3) (v : Vec3) : |v i| ≤ ang v ^ 2 := by
  apply (sb_coord_le i v).trans
  nlinarith [ang_sq v, ang_pos v, sq_nonneg ‖v‖]

noncomputable def sbMom (χ : ℝ → ℝ) (i : Fin 3) (R : ℝ)
    (Y : ℝ → ℝ) (g : Phase → ℝ) : ℝ :=
  ∫ z : Phase, χ (Y z.1 / R) * (z.2 i * g z)

lemma sb_initial_limit {χ : ℝ → ℝ} {B : ℝ} (hχ : ShearCut χ B)
    {Y : ℝ → ℝ} (hY : Continuous Y) (i : Fin 3) {g : Phase → ℝ}
    (hi : Integrable (fun z : Phase => z.2 i * g z) volume) :
    Tendsto (fun R => sbMom χ i R Y g) atTop
      (𝓝 (∫ z : Phase, z.2 i * g z)) := by
  unfold sbMom
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : Phase => ‖z.2 i * g z‖) ?_ ?_ hi.norm ?_
  · apply Eventually.of_forall
    intro R
    have hc : Continuous (fun z : Phase => χ (Y z.1 / R)) :=
      hχ.smooth.continuous.comp ((hY.comp continuous_fst).div_const R)
    exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · apply Eventually.of_forall
    intro R
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ.bound _)
  · apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) |Y z.1|)] with R hR
    have hR₁ := (le_max_left (1 : ℝ) |Y z.1|).trans hR
    have hR₀ : 0 < R := by linarith
    have hle : |Y z.1 / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR₀, div_le_iff₀ hR₀, one_mul]
      exact (le_max_right _ _).trans hR
    rw [hχ.one _ hle, one_mul]

lemma sb_weight_finite {p : ℝ} (hp : 6 < p) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) ≠ ⊤ := by
  have h := MassCoordAux.collC_lt_top (p := p + 2) (W := 1) (by linarith)
  unfold MassCoordAux.collC at h
  rw [show p + 2 - 3 = p - 1 by ring] at h
  intro he
  rw [he] at h
  have htwo : ENNReal.ofReal (2 * 1 * 1 * 1) = 2 := by norm_num
  rw [htwo] at h
  simp [ENNReal.mul_top] at h

lemma sb_weight_point {p : ℝ} (i : Fin 3) (v : Vec3) (a : ℝ) :
    ENNReal.ofReal |v i * a| ≤
      ENNReal.ofReal (ang v ^ (-(p - 1))) * ENNReal.ofReal (ang v ^ p * |a|) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ang_pos v).le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_mul, ← mul_assoc, ← Real.rpow_add (ang_pos v),
    show -(p - 1) + p = 1 by ring, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (sb_coord_le i v) (abs_nonneg _)

lemma sb_mom_norm {p B L : ℝ} (hp : 6 < p) (hL : 0 < L)
    {χ : ℝ → ℝ} (hχ : ShearCut χ B) (i : Fin 3) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ), 1 ≤ R → ∀ (Y : ℝ → ℝ) (g : Phase → ℝ),
      (∃ a : ℝ, ∀ x, |Y x| ≤ 2 * R → x ∈ Icc a (a + L * R)) →
      ENNReal.ofReal |sbMom χ i R Y g| ≤ ENNReal.ofReal (C * R) * phaseNorm p g := by
  let w : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (ang v ^ (-(p - 1)))
  let I := ∫⁻ v, w v
  have hI : I ≠ ⊤ := sb_weight_finite hp
  have hw : Measurable w := by
    unfold w
    exact (measurable_ang.pow_const _).ennreal_ofReal
  refine ⟨L * (I.toReal + 1), mul_pos hL (by positivity), ?_⟩
  intro R hR Y g hcover
  obtain ⟨a, ha⟩ := hcover
  have hR₀ : 0 < R := by linarith
  let J := Icc a (a + L * R)
  let u : ℝ → ℝ≥0∞ := J.indicator (fun _ => 1)
  have hu : Measurable u := measurable_const.indicator measurableSet_Icc
  have huI : (∫⁻ x, u x) = ENNReal.ofReal (L * R) := by
    unfold u J
    rw [lintegral_indicator measurableSet_Icc, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc, one_mul]
    congr 1
    ring
  let N := phaseNorm p g
  have hN : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ N :=
    ENNReal.ae_le_essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))
  let F : Phase → ℝ≥0∞ := fun z => u z.1 * (w z.2 * N)
  have hF : Measurable F :=
    (hu.comp measurable_fst).mul ((hw.comp measurable_snd).mul measurable_const)
  have hFI : (∫⁻ z : Phase, F z) = ENNReal.ofReal (L * R) * (I * N) := by
    change (∫⁻ z : ℝ × Vec3, u z.1 * (w z.2 * N) ∂(volume : Measure ℝ).prod (volume : Measure Vec3)) = _
    have hwN : Measurable (fun v : Vec3 => w v * N) := hw.mul measurable_const
    rw [lintegral_prod_mul (f := u) (g := fun v : Vec3 => w v * N) hu.aemeasurable hwN.aemeasurable, huI, lintegral_mul_const _ hw]
  calc
    ENNReal.ofReal |sbMom χ i R Y g|
        ≤ ∫⁻ z : Phase, ‖χ (Y z.1 / R) * (z.2 i * g z)‖ₑ := by
          rw [← Real.enorm_eq_ofReal_abs]
          exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z : Phase, F z := by
      apply lintegral_mono_ae
      filter_upwards [hN] with z hz
      by_cases h : |Y z.1| ≤ 2 * R
      · have hmem : z.1 ∈ J := ha z.1 h
        change _ ≤ u z.1 * (w z.2 * N)
        rw [show u z.1 = 1 from indicator_of_mem hmem _, one_mul,
          Real.enorm_eq_ofReal_abs]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((sb_weight_point
          (p := p) i z.2 (g z)).trans (mul_le_mul_right hz _))
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ.bound _)
      · have hx : 2 < |Y z.1 / R| := by
          rw [abs_div, abs_of_pos hR₀, lt_div_iff₀ hR₀]
          exact lt_of_not_ge h
        rw [hχ.zero _ hx, zero_mul, enorm_zero]
        exact bot_le
    _ = ENNReal.ofReal (L * R) * (I * N) := hFI
    _ ≤ ENNReal.ofReal (L * (I.toReal + 1) * R) * phaseNorm p g := by
      rw [← mul_assoc]
      have hle : I ≤ ENNReal.ofReal (I.toReal + 1) := by
        calc
          I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      have hmul : ENNReal.ofReal (L * R) * I ≤
          ENNReal.ofReal (L * (I.toReal + 1) * R) := by
        refine (mul_le_mul_right hle _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        exact le_of_eq (by ring)
      exact mul_le_mul_left hmul _

/-! ### The length of an interval with little gas -/

theorem gas_length {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (h : ℝ) :
    ∃ D > (0 : ℝ), ∀ (p W : ℝ) (g : Phase → ℝ), 6 < p → 0 ≤ W → Measurable g → (∀ z, 0 ≤ g z) →
      phaseNorm p g ≤ ENNReal.ofReal W → relEnt g (eqGas ρ 0 θ) ≤ ENNReal.ofReal h →
        ∀ a b : ℝ, |b - a| ≤ D * (1 + |∫ x in a..b, dens (fun v => g (x, v))|) := by
  have hB : (1 : ℝ) ≤ max 1 (max ρ θ) := le_max_left _ _
  obtain ⟨ℓ, hℓ, C, hC, hc⟩ := gas_in_interval (lt_min hρ hθ) hB (le_max_left 1 h)
  refine ⟨2 * ℓ * C, by positivity, fun p W g hp hW hg hg0 hb hent => ?_⟩
  obtain ⟨S, hSd⟩ : ∃ S : State, S = ⟨ρ, 0, θ⟩ := ⟨_, rfl⟩
  have hS : S.InBox (min ρ θ) (max 1 (max ρ θ)) := by
    rw [hSd]
    refine ⟨min_le_left _ _, (le_max_left ρ θ).trans (le_max_right _ _), ?_, min_le_right _ _, (le_max_right ρ θ).trans (le_max_right _ _)⟩
    simp only [abs_zero]
    linarith
  have hMe : (fun z : Phase => S.gas z.2) = eqGas ρ 0 θ := by
    funext z; simp [hSd, State.gas, eqGas]
  have hMm : Measurable (eqGas ρ 0 θ) := by unfold eqGas maxwellian; fun_prop
  obtain ⟨-, h2, -⟩ := hc g (fun _ => S) hg hg0 (hMe.symm ▸ hMm) (fun _ => hS)
    ((le_of_eq (by rw [hMe])).trans (hent.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))))
  have hsl := MassCoordAux.velAdm_slice hg hb hg0
  set d : ℝ → ℝ := fun x => dens (fun v => g (x, v)) with hd
  have hdm : Measurable d := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hd0 : ∀ x, 0 ≤ d x := fun x => integral_nonneg fun v => hg0 _
  have hdb : ∀ᵐ x : ℝ ∂volume, ‖d x‖ ≤ (MassCoordAux.momC p W : ℝ) := by
    filter_upwards [hsl] with x hx
    exact (norm_integral_le_integral_norm _).trans (MassCoordAux.velAdm_moments hp hW hx).2.2.1
  have hii : ∀ a b, IntervalIntegrable d volume a b := fun a b =>
    (intervalIntegrable_const (c := (MassCoordAux.momC p W : ℝ))).mono_fun' hdm.aestronglyMeasurable (ae_restrict_of_ae hdb)
  have hcell : ∀ a, C⁻¹ ≤ ∫ x in a..a + 2 * ℓ, d x := fun a => by
    have h3 := h2 a
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hg.ennreal_ofReal.aemeasurable] at h3
    have h4 : (∫⁻ x in Icc a (a + 2 * ℓ), ∫⁻ v : Vec3, ENNReal.ofReal (g (x, v))) = ∫⁻ x in Icc a (a + 2 * ℓ), ENNReal.ofReal (d x) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hsl] with x hx
      exact (ofReal_integral_eq_lintegral_ofReal (MassCoordAux.velAdm_moments hp hW hx).1 (Eventually.of_forall fun v => hg0 _)).symm
    have hle : a ≤ a + 2 * ℓ := by linarith
    have h5 : IntegrableOn d (Icc a (a + 2 * ℓ)) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (hii _ _)
    rw [h4, ← ofReal_integral_eq_lintegral_ofReal h5 (Eventually.of_forall hd0)] at h3
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hd0)).mp h3
  have hn : ∀ n : ℕ, ∀ a, n * C⁻¹ ≤ ∫ x in a..a + 2 * ℓ * n, d x := fun n => by
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      have h3 := hcell (a + 2 * ℓ * n)
      have h4 := ih a
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hii a (a + 2 * ℓ * n)) (hii (a + 2 * ℓ * n) (a + 2 * ℓ * n + 2 * ℓ))
      have h6 : a + 2 * ℓ * ((n + 1 : ℕ) : ℝ) = a + 2 * ℓ * n + 2 * ℓ := by push_cast; ring
      rw [h6, ← h5]
      push_cast
      linarith
  have hmain : ∀ a b, a ≤ b → |b - a| ≤ 2 * ℓ * C * (1 + |∫ x in a..b, d x|) := fun a b hab => by
    have hl : (0 : ℝ) < 2 * ℓ := by linarith
    have hC0 : 0 < C := by linarith
    have hq : 0 ≤ (b - a) / (2 * ℓ) := div_nonneg (by linarith) hl.le
    have h3 := Nat.floor_le hq
    have h4 := Nat.lt_floor_add_one ((b - a) / (2 * ℓ))
    set n := ⌊(b - a) / (2 * ℓ)⌋₊
    rw [le_div_iff₀ hl] at h3
    rw [div_lt_iff₀ hl] at h4
    have h5 := hn n a
    have h6 : (∫ x in a..a + 2 * ℓ * n, d x) ≤ ∫ x in a..b, d x := by
      have h7 := intervalIntegral.integral_add_adjacent_intervals (hii a (a + 2 * ℓ * n)) (hii (a + 2 * ℓ * n) b)
      have h8 : 0 ≤ ∫ x in (a + 2 * ℓ * n)..b, d x := intervalIntegral.integral_nonneg (by linarith) fun x _ => hd0 x
      linarith
    have h7 : 0 ≤ ∫ x in a..b, d x := intervalIntegral.integral_nonneg hab fun x _ => hd0 x
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_of_nonneg h7]
    have h8 : (n : ℝ) ≤ C * ∫ x in a..b, d x := by
      have h9 := mul_le_mul_of_nonneg_left (h5.trans h6) hC0.le
      rwa [mul_comm (n : ℝ), mul_inv_cancel_left₀ hC0.ne'] at h9
    calc b - a ≤ (n + 1) * (2 * ℓ) := h4.le
      _ ≤ (C * (∫ x in a..b, d x) + C) * (2 * ℓ) := mul_le_mul_of_nonneg_right (by linarith) hl.le
      _ = _ := by ring
  intro a b
  rcases le_total a b with hab | hab
  · exact hmain a b hab
  · rw [abs_sub_comm, intervalIntegral.integral_symm, abs_neg]
    exact hmain b a hab

/-! ### Integrals over a bounded set of layers -/

theorem slab_fubini {c : ℝ → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) {G : Phase → ℝ} (hG : Measurable G) {A : ℝ}
    (hA : ∀ᵐ x : ℝ ∂volume, Integrable (fun v : Vec3 => G (x, v)) volume ∧ (∫ v : Vec3, ‖G (x, v)‖) ≤ A) :
    Integrable (fun z : Phase => c z.1 * G z) volume ∧ (∫ z : Phase, c z.1 * G z) = ∫ x : ℝ, c x * ∫ v : Vec3, G (x, v) := by
  have hm : Measurable (fun z : ℝ × Vec3 => c z.1 * G z) := (hc.measurable.comp measurable_fst).mul hG
  have hi : Integrable (fun z : ℝ × Vec3 => c z.1 * G z) ((volume : Measure ℝ).prod (volume : Measure Vec3)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hA.mono fun x hx => (show Integrable (fun v : Vec3 => c x * G (x, v)) volume from hx.1.const_mul (c x)), ?_⟩
    refine Integrable.mono' ((hc.integrable_of_hasCompactSupport hcs).norm.mul_const A)
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hA] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
    simp only [norm_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun x => (integral_const_mul (c x) (fun v : Vec3 => G (x, v))))

theorem velAdm_int_le {p W : ℝ} {g : Vec3 → ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hg : VelAdm p W g) {k : Vec3 → ℝ} (hk : Measurable k)
    {a : ℝ} (ha : 0 ≤ a) (hkb : ∀ v, |k v| ≤ a * ang v ^ 2) :
    Integrable (fun v => k v * g v) volume ∧ (∫ v, ‖k v * g v‖) ≤ a * (W * ∫ v : Vec3, ang v ^ (-(p - 2))) := by
  have hB : Integrable (fun v : Vec3 => a * (W * ang v ^ (-(p - 2)))) volume :=
    ((integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul W).const_mul a
  have hdom : ∀ᵐ v : Vec3 ∂volume, ‖k v * g v‖ ≤ a * (W * ang v ^ (-(p - 2))) := by
    filter_upwards [StripTools.ae_decay hg.nonneg hW hg.bound] with v hv
    have h1 := ang_pos v
    have h2 : ang v ^ (-(p - 2)) = ang v ^ 2 * ang v ^ (-p) := by
      rw [show -(p - 2) = (2 : ℕ) + -p by push_cast; ring, Real.rpow_add h1, Real.rpow_natCast]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v), h2]
    calc |k v| * g v ≤ (a * ang v ^ 2) * (W * ang v ^ (-p)) := mul_le_mul (hkb v) hv (hg.nonneg v) (by positivity)
      _ = _ := by ring
  have hi : Integrable (fun v => k v * g v) volume := hB.mono' (hk.mul hg.meas).aestronglyMeasurable hdom
  refine ⟨hi, (integral_mono_ae hi.norm hB hdom).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_const_mul]

theorem gas_adm {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) : ∃ K ≥ (0 : ℝ), VelAdm p K (maxwellian ρ 0 θ) := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound p ρ θ 0 (by linarith) hρ hθ
  refine ⟨K, hK.le, by unfold maxwellian; fun_prop, fun v => (maxwellian_pos hρ hθ 0 v).le, ?_⟩
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_pos (maxwellian_pos hρ hθ 0 v)]
  exact hb v

theorem gas_coord_zero (ρ θ : ℝ) (i : Fin 3) : ∫ v : Vec3, v i * maxwellian ρ 0 θ v = 0 := by
  have h := integral_neg_eq_self (fun v : Vec3 => v i * maxwellian ρ 0 θ v) volume
  have h1 : ∀ v : Vec3, (-v) i * maxwellian ρ 0 θ (-v) = -(v i * maxwellian ρ 0 θ v) := fun v => by
    simp [maxwellian]
  simp only [h1, integral_neg] at h
  linarith

theorem Q_coord {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (i : Fin 3) :
    Integrable (fun v => v i * Q g v) volume ∧ (∫ v, v i * Q g v) = 0 ∧
      (∫ v, ‖v i * Q g v‖) ≤ (MassCoordAux.collC p W).toReal := by
  have hψ : ∀ v : Vec3, |v i| ≤ 1 * ang v ^ 2 := fun v => by rw [one_mul]; exact coord_ang_sq i v
  obtain ⟨hi, _, he⟩ := integral_mul_Q_eq_quarter hp hW (show (0 : ℝ) ≤ 1 by norm_num) hg.meas
    (show Measurable (fun v : Vec3 => v i) by fun_prop) hg.nonneg hg.bound hψ
  refine ⟨hi, ?_, ?_⟩
  · rw [he]
    have h0 : ∀ q : (Vec3 × Vec3) × Sphere2, q.1.1 i + q.1.2 i - vPost q.1.1 q.1.2 q.2.1 i - wPost q.1.1 q.1.2 q.2.1 i = 0 := fun q => by
      simp only [vPost, wPost, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [h0, mul_zero, zero_mul, integral_zero]
  · have h1 : (∫⁻ v : Vec3, ‖v i * Q g v‖ₑ) ≤ MassCoordAux.collC p W := by
      refine le_trans (lintegral_mono fun v => ?_)
        (lintegral_ang_sq_Q_majorant_le hp hW hg.meas hg.meas hg.nonneg hg.nonneg hg.bound hg.bound)
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ Qplus g g v := integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
      have h2 : 0 ≤ g v * nu g v :=
        mul_nonneg (hg.nonneg _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg.nonneg _))
      have h3 : |Q g v| ≤ Qplus g g v + g v * nu g v := by
        unfold Q; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul]
      exact mul_le_mul (coord_ang_sq i v) (h3.trans (by linarith)) (abs_nonneg _) (by positivity)
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at h1
    have h2 := ENNReal.toReal_mono (MassCoordAux.collC_lt_top hp).ne h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun v => norm_nonneg _)] at h2

theorem y_cont {T : ℝ} {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 0 (Icc 0 T) f y) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Continuous (y r) := by
  have hm : MapsTo (fun x : ℝ => (r, x)) univ (Icc 0 T ×ˢ univ) := fun x _ => ⟨hr, mem_univ _⟩
  exact continuousOn_univ.mp (hy.cont.comp (continuous_const.prodMk continuous_id).continuousOn hm)

lemma sb_cover {D R : ℝ} (hD : 0 < D) (hR : 1 ≤ R) {Y : ℝ → ℝ}
    (hY : ∀ a b, |b - a| ≤ D * (1 + |Y b - Y a|)) :
    ∃ a : ℝ, ∀ x, |Y x| ≤ 2 * R → x ∈ Icc a (a + 10 * D * R) := by
  by_cases h : ∃ x, |Y x| ≤ 2 * R
  · obtain ⟨x, hx⟩ := h
    refine ⟨x - 5 * D * R, ?_⟩
    intro z hz
    have hsub : |Y z - Y x| ≤ 4 * R := by
      have ht := abs_sub (Y z) (Y x)
      linarith
    have hb : |z - x| ≤ 5 * D * R := by
      calc
        |z - x| ≤ D * (1 + |Y z - Y x|) := hY x z
        _ ≤ D * (5 * R) := mul_le_mul_of_nonneg_left (by linarith) hD.le
        _ = 5 * D * R := by ring
    obtain ⟨h₁, h₂⟩ := abs_le.mp hb
    constructor <;> linarith
  · exact ⟨0, fun x hx => False.elim (h ⟨x, hx⟩)⟩

lemma sb_spatial_cut {D R T : ℝ} (hD : 0 < D) (hR : 1 ≤ R) (hT : 0 ≤ T)
    {y : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ univ))
    (hY : ∀ r ∈ Icc 0 T, ∀ a b, |b - a| ≤ D * (1 + |y r b - y r a|)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      ∀ r ∈ Icc 0 T, ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0 := by
  have hc₀ : ContinuousOn (fun r => |y r 0|) (Icc 0 T) := by
    have hm : MapsTo (fun r : ℝ => (r, (0 : ℝ))) (Icc 0 T) (Icc 0 T ×ˢ univ) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact (hc.comp (continuous_id.prodMk continuous_const).continuousOn hm).abs
  obtain ⟨r₀, _, hr₀⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 T).Nonempty from ⟨0, le_rfl, hT⟩) hc₀
  let X := D * (1 + (2 * R + |y r₀ 0|))
  have hR₀ : 0 < R := by linarith
  have hX : 0 < X := by unfold X; positivity
  let b : ContDiffBump (0 : ℝ) := ⟨X + 1, X + 2, by linarith, by linarith⟩
  refine ⟨fun x => b x, b.contDiff, b.hasCompactSupport, ?_⟩
  intro r hr x hx
  have hy : |y r x - y r 0| ≤ 2 * R + |y r₀ 0| :=
    (abs_sub _ _).trans (add_le_add hx (hr₀ hr))
  have hxx : |x| ≤ X := by
    have hh := hY r hr 0 x
    rw [sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hy 1) hD.le)
  have hone : ∀ z : ℝ, |z| < X + 1 → b z = 1 := by
    intro z hz
    apply b.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, b] using hz.le
  have heq : (fun z => b z) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have hh : |x| < X + 1 := by linarith
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hh)] with z hz
    exact hone z hz
  exact ⟨hone x (by linarith), by rw [heq.deriv_eq]; simp⟩

noncomputable def sbK (χ : ℝ → ℝ) (i : Fin 3) (R : ℝ)
    (_t y : ℝ) (v : Vec3) : ℝ :=
  χ (y / R) * v i

noncomputable def sbD (χ : ℝ → ℝ) (R y : ℝ) : ℝ :=
  deriv χ (y / R) / R

lemma sbK_deriv {χ : ℝ → ℝ} {B : ℝ} (hχ : ShearCut χ B)
    (i : Fin 3) (R t y : ℝ) (v : Vec3) :
    deriv (fun y' => sbK χ i R t y' v) y = sbD χ R y * v i := by
  have hd := ((hχ.smooth.differentiable one_ne_zero) (y / R)).hasDerivAt
  have hq := (hasDerivAt_id' y).div_const R
  have h := (hd.comp y hq).mul_const (v i)
  unfold sbK sbD
  simpa only [Function.comp_def, mul_one_div] using h.deriv

lemma sbK_meas {χ : ℝ → ℝ} {B : ℝ} (hχ : ShearCut χ B)
    (i : Fin 3) (R : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × Vec3 => sbK χ i R q.1.1 q.1.2 q.2) := by
  unfold sbK
  exact (hχ.smooth.continuous.measurable.comp
    ((measurable_snd.comp measurable_fst).div_const R)).mul
    ((sb_coord_cont i).measurable.comp measurable_snd)

lemma sbK_smooth {χ : ℝ → ℝ} {B : ℝ} (hχ : ShearCut χ B)
    (i : Fin 3) (R t y : ℝ) (v : Vec3) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => sbK χ i R q.1 q.2 v) (t, y) := by
  unfold sbK
  exact ((hχ.smooth.comp (contDiff_snd.div_const R)).mul contDiff_const).contDiffAt

lemma sbK_bound {χ : ℝ → ℝ} {B R : ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (i : Fin 3) (t y : ℝ) (v : Vec3) :
    |sbK χ i R t y v| ≤ (B + 1) * ang v ^ 2 ∧
      |deriv (fun s => sbK χ i R s y v) t| ≤ (B + 1) * ang v ^ 2 ∧
      |deriv (fun y' => sbK χ i R t y' v) y| ≤ (B + 1) * ang v ^ 2 := by
  have hB := hχ.pos
  have hR₀ : 0 < R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold sbK
    rw [abs_mul]
    exact mul_le_mul ((hχ.bound _).trans (by linarith)) (sb_coord_sq i v)
      (abs_nonneg _) (by linarith)
  · simp only [sbK, deriv_const, abs_zero]
    positivity
  · rw [sbK_deriv hχ, abs_mul]
    have hd : |sbD χ R y| ≤ B + 1 := by
      unfold sbD
      rw [abs_div, abs_of_pos hR₀]
      exact (div_le_self (abs_nonneg _) hR).trans
        ((hχ.deriv_bound _).trans (by linarith))
    exact mul_le_mul hd (sb_coord_sq i v) (abs_nonneg _) (by linarith)

noncomputable def sbSource (χ φ : ℝ → ℝ) (i : Fin 3) (R : ℝ)
    (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  φ z.1 * (Q (fun w => f r (z.1, w)) z.2 * sbK χ i R r (y r z.1) z.2 +
    f r z * (deriv (fun s' => sbK χ i R s' (y r z.1) z.2) r +
      (z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) *
        deriv (fun y' => sbK χ i R r y' z.2) (y r z.1))) +
    z.2 0 * deriv φ z.1 * (f r z * sbK χ i R r (y r z.1) z.2)

lemma sb_endpoint {p W ρ θ T R B : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hb : MassCoordAux.Bdd p W 0 T f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 0 (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (i : Fin 3) {r : ℝ} (hr : r ∈ Icc 0 T)
    (hφy : ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0) :
    (∫ z : Phase, φ z.1 * (f r z * sbK χ i R r (y r z.1) z.2)) =
      sbMom χ i R (y r) (fun z => f r z - eqGas ρ 0 θ z) := by
  have hR0 : 0 < R := by linarith
  have hcx : ∀ x, χ (y r x / R) ≠ 0 → φ x = 1 := fun x hx => by
    refine (hφy x ?_).1
    by_contra hn
    refine hx (hχ.zero _ ?_)
    rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0]
    exact lt_of_not_ge hn
  have hc : Continuous (fun x => χ (y r x / R)) := hχ.smooth.continuous.comp ((y_cont hy hr).div_const R)
  have hcs : HasCompactSupport (fun x => χ (y r x / R)) := hφs.mono fun x hx => by
    rw [Function.mem_support, hcx x hx]; exact one_ne_zero
  have hfm : Measurable (f r) := MassCoordAux.measurable_time hb.sol.meas r
  obtain ⟨K, hK, hKa⟩ := gas_adm hb.hp hρ hθ
  obtain ⟨i1, e1⟩ := slab_fubini hc hcs (G := fun z => z.2 i * f r z) (by fun_prop) (A := 1 * (W * ∫ v : Vec3, ang v ^ (-(p - 2)))) (by
    filter_upwards [hb.slice hr] with x hx
    exact velAdm_int_le hb.hp hb.hW hx (k := fun v => v i) (by fun_prop) zero_le_one (fun v => by rw [one_mul]; exact coord_ang_sq i v))
  have hMm : Measurable (eqGas ρ 0 θ) := by unfold eqGas maxwellian; fun_prop
  obtain ⟨i2, e2⟩ := slab_fubini hc hcs (G := fun z => z.2 i * eqGas ρ 0 θ z) (by fun_prop) (A := 1 * (K * ∫ v : Vec3, ang v ^ (-(p - 2)))) (by
    refine Eventually.of_forall fun x => ?_
    exact velAdm_int_le hb.hp hK hKa (k := fun v => v i) (by fun_prop) zero_le_one (fun v => by rw [one_mul]; exact coord_ang_sq i v))
  have e3 : (∫ z : Phase, χ (y r z.1 / R) * (z.2 i * eqGas ρ 0 θ z)) = 0 := by
    rw [e2]
    simp only [eqGas, gas_coord_zero, mul_zero, integral_zero]
  unfold sbMom
  have h1 : ∀ z : Phase, χ (y r z.1 / R) * (z.2 i * (f r z - eqGas ρ 0 θ z)) =
      χ (y r z.1 / R) * (z.2 i * f r z) - χ (y r z.1 / R) * (z.2 i * eqGas ρ 0 θ z) := fun z => by ring
  simp only [h1]
  rw [integral_sub i1 i2, e3, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [sbK]
  by_cases hz : χ (y r z.1 / R) = 0
  · rw [hz]; ring
  · rw [hcx _ hz]; ring

lemma source_collisions {p W T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hb : MassCoordAux.Bdd p W 0 T f f₀) (i : Fin 3)
    {r : ℝ} (hr : r ∈ Icc 0 T) {c : ℝ → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun z : Phase => c z.1 * (z.2 i * Q (fun w => f r (z.1, w)) z.2)) volume ∧
      (∫ z : Phase, c z.1 * (z.2 i * Q (fun w => f r (z.1, w)) z.2)) = 0 := by
  have hQm : Measurable (fun z : Phase => Q (fun w => f r (z.1, w)) z.2) :=
    MassCoordAux.measurable_time (f := fun s z => Q (fun w => f s (z.1, w)) z.2) (MassCoordAux.measurable_Qf hb.sol.meas) r
  have hvm : Measurable (fun z : Phase => z.2 i) := by fun_prop
  obtain ⟨i1, e1⟩ := slab_fubini hc hcs (G := fun z => z.2 i * Q (fun w => f r (z.1, w)) z.2) (hvm.mul hQm)
    (A := (MassCoordAux.collC p W).toReal) (by
    filter_upwards [hb.slice hr] with x hx
    obtain ⟨j1, _, j3⟩ := Q_coord hb.hp hb.hW hx i
    exact ⟨j1, j3⟩)
  refine ⟨i1, ?_⟩
  rw [e1]
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  filter_upwards [hb.slice hr] with x hx
  rw [(Q_coord hb.hp hb.hW hx i).2.1, mul_zero]

theorem flux_weight {a b N : ℝ} (hN : 0 ≤ N) (ha : |a| ≤ N) (hb : |b| ≤ N) (i : Fin 3) (v : Vec3) :
    |(v 0 * a - b) * v i| ≤ 2 * N * ang v ^ 2 := by
  have h3 := coord_ang 0 v
  have h4 := coord_ang i v
  have h5 := one_le_ang v
  have h7 : |v 0| * |a| ≤ ang v * N := mul_le_mul h3 ha (abs_nonneg _) (by linarith)
  have h6 : |v 0 * a - b| ≤ 2 * N * ang v := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith
  rw [abs_mul]
  calc _ ≤ (2 * N * ang v) * ang v := mul_le_mul h6 h4 (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma source_stress {p W T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hb : MassCoordAux.Bdd p W 0 T f f₀) (i : Fin 3)
    {r : ℝ} (hr : r ∈ Icc 0 T) {c : ℝ → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun z : Phase => c z.1 *
        ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)) volume ∧
      (∫ z : Phase, c z.1 * ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)) =
        ∫ x : ℝ, c x * shearFlux i (fun v => f r (x, v)) := by
  have hfm : Measurable (f r) := MassCoordAux.measurable_time hb.sol.meas r
  have hρm : Measurable (fun x : ℝ => dens (fun v => f r (x, v))) :=
    (MassCoordAux.measurable_rho hb.sol.meas).comp (measurable_const.prodMk measurable_id)
  have hjm : Measurable (fun x : ℝ => massFlux (fun v => f r (x, v))) :=
    (MassCoordAux.measurable_flux hb.sol.meas).comp (measurable_const.prodMk measurable_id)
  have h1 : Measurable (fun z : ℝ × Vec3 => dens (fun v => f r (z.1, v))) := hρm.comp measurable_fst
  have h2 : Measurable (fun z : ℝ × Vec3 => massFlux (fun v => f r (z.1, v))) := hjm.comp measurable_fst
  have h3 : Measurable (fun z : ℝ × Vec3 => z.2 0) := by fun_prop
  have h4 : Measurable (fun z : ℝ × Vec3 => z.2 i) := by fun_prop
  exact slab_fubini hc hcs
    (G := fun z => (z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)
    ((((h3.mul h1).sub h2).mul h4).mul hfm)
    (A := 2 * (MassCoordAux.momC p W : ℝ) * (W * ∫ v : Vec3, ang v ^ (-(p - 2)))) (by
    filter_upwards [hb.slice hr, hb.bounds hr] with x hx hbx
    exact velAdm_int_le hb.hp hb.hW hx (k := fun v => (v 0 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v))) * v i)
      (by fun_prop) (by positivity) (flux_weight (NNReal.coe_nonneg _) hbx.1 hbx.2 i))

lemma sbSource_eq {χ φ : ℝ → ℝ} {B R : ℝ} (hχ : ShearCut χ B) (i : Fin 3) (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) (r : ℝ) (z : Phase)
    (hin : ¬ 2 < |y r z.1 / R| → φ z.1 = 1 ∧ deriv φ z.1 = 0) :
    sbSource χ φ i R f y r z = χ (y r z.1 / R) * (z.2 i * Q (fun w => f r (z.1, w)) z.2) +
      sbD χ R (y r z.1) * ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z) := by
  unfold sbSource
  rw [sbK_deriv hχ]
  generalize Q (fun w => f r (z.1, w)) z.2 = q
  generalize dens (fun v => f r (z.1, v)) = d
  generalize massFlux (fun v => f r (z.1, v)) = j
  simp only [sbK, deriv_const, zero_add]
  by_cases h : 2 < |y r z.1 / R|
  · rw [hχ.zero _ h, show sbD χ R (y r z.1) = 0 by simp [sbD, hχ.deriv_zero _ h]]; ring
  · rw [(hin h).1, (hin h).2]; ring

lemma sb_source_integral {p W T R B : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hb : MassCoordAux.Bdd p W 0 T f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 0 (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφs : HasCompactSupport φ)
    (i : Fin 3) {r : ℝ} (hr : r ∈ Icc 0 T)
    (hφy : ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0) :
    (∫ z : Phase, sbSource χ φ i R f y r z) =
      ∫ x : ℝ, sbD χ R (y r x) * shearFlux i (fun v => f r (x, v)) := by
  have hR0 : 0 < R := by linarith
  have hin : ∀ x, ¬ 2 < |y r x / R| → φ x = 1 ∧ deriv φ x = 0 := fun x hx => by
    refine hφy x ?_
    rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0] at hx
    exact not_lt.mp hx
  have hc : Continuous (fun x => χ (y r x / R)) := hχ.smooth.continuous.comp ((y_cont hy hr).div_const R)
  have hcs : HasCompactSupport (fun x => χ (y r x / R)) := hφs.mono fun x hx => by
    rw [Function.mem_support, (hin x fun h => hx (hχ.zero _ h)).1]; exact one_ne_zero
  have hd : Continuous (fun x => sbD χ R (y r x)) :=
    ((hχ.smooth.continuous_deriv le_rfl).comp ((y_cont hy hr).div_const R)).div_const R
  have hds : HasCompactSupport (fun x => sbD χ R (y r x)) := hφs.mono fun x hx => by
    rw [Function.mem_support, (hin x fun h => hx (by simp [sbD, hχ.deriv_zero _ h])).1]; exact one_ne_zero
  obtain ⟨i1, e1⟩ := source_collisions hb i hr hc hcs
  obtain ⟨i2, e2⟩ := source_stress hb i hr hd hds
  calc (∫ z : Phase, sbSource χ φ i R f y r z) = ∫ z : Phase, (χ (y r z.1 / R) * (z.2 i * Q (fun w => f r (z.1, w)) z.2) +
      sbD χ R (y r z.1) * ((z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) * z.2 i * f r z)) :=
        integral_congr_ae (Eventually.of_forall fun z => sbSource_eq hχ i f y r z (hin z.1))
    _ = _ := by rw [integral_add i1 i2, e1, zero_add, e2]

lemma sb_balance {p W ρ θ T R B : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hb : MassCoordAux.Bdd p W 0 T f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 0 (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφy : ∀ r ∈ Icc 0 T, ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0)
    (i : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    sbMom χ i R (y t) (fun z => f t z - eqGas ρ 0 θ z) -
      sbMom χ i R (y s) (fun z => f s z - eqGas ρ 0 θ z) =
      ∫ r in s..t, ∫ x : ℝ, sbD χ R (y r x) * shearFlux i (fun v => f r (x, v)) := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  rw [← sb_endpoint hρ hθ hb hy hχ hR hφ hφs i ht' (hφy t ht'),
    ← sb_endpoint hρ hθ hb hy hχ hR hφ hφs i hs' (hφy s hs')]
  calc
    _ = ∫ r in s..t, ∫ z : Phase, sbSource χ φ i R f y r z :=
      test_balance hb.hp hb.hab hb.sol hy hφ hφs
        (k := sbK χ i R) (sbK_meas hχ i R)
        (fun r _ a v => sbK_smooth hχ i R r a v)
        (Ck := B + 1) (fun r _ a v => sbK_bound hχ hR i r a v)
        hs hst ht
    _ = _ := by
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
      exact sb_source_integral hb hy hχ hR hφs i hr' (hφy r hr')

lemma sb_integral_estimate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} {G D : α → ℝ≥0∞} {b : ℝ≥0∞}
    (hG : Measurable G) (hb : b ≠ ⊤)
    (h : ∀ᵐ x ∂μ, ‖F x‖ₑ ≤ G x + b * D x) :
    ENNReal.ofReal |∫ x, F x ∂μ| ≤ (∫⁻ x, G x ∂μ) + b * ∫⁻ x, D x ∂μ := by
  rw [← Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ∫⁻ x, ‖F x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, G x + b * D x ∂μ := lintegral_mono_ae h
    _ = _ := by rw [lintegral_add_left hG, lintegral_const_mul' _ _ hb]

lemma sb_rate_bound {p W T R B A L : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hb : MassCoordAux.Bdd p W 0 T f f₀)
    {χ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hA : 0 < A) (hL : 0 < L) (i : Fin 3)
    (hS : ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ k > (0 : ℝ),
      ENNReal.ofReal |shearFlux i g| ≤
        ENNReal.ofReal (A / k) + ENNReal.ofReal k * entProd g)
    {r : ℝ} (hr : r ∈ Icc 0 T) {Y : ℝ → ℝ}
    (hcover : ∃ a : ℝ, ∀ x, |Y x| ≤ 2 * R → x ∈ Icc a (a + L * R))
    {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal |∫ x : ℝ, sbD χ R (Y x) * shearFlux i (fun v => f r (x, v))| ≤
      ENNReal.ofReal (B ^ 2 * A * L / (u * R)) +
        ENNReal.ofReal u * ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) := by
  obtain ⟨a, ha⟩ := hcover
  have hB := hχ.pos
  have hR₀ : 0 < R := by linarith
  let k := u * R / B
  have hk : 0 < k := by unfold k; positivity
  let J := Icc a (a + L * R)
  let G : ℝ → ℝ≥0∞ := J.indicator (fun _ => ENNReal.ofReal (B / R * (A / k)))
  have hG : Measurable G := measurable_const.indicator measurableSet_Icc
  have hGI : (∫⁻ x, G x) = ENNReal.ofReal (B ^ 2 * A * L / (u * R)) := by
    unfold G J
    rw [lintegral_indicator measurableSet_Icc, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc,
      show a + L * R - a = L * R by ring, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold k
    field_simp
    <;> ring
  rw [← hGI]
  apply sb_integral_estimate hG ENNReal.ofReal_ne_top
  filter_upwards [hb.slice hr] with x hx
  by_cases hy : |Y x| ≤ 2 * R
  · have hmem : x ∈ J := ha x hy
    have hd : |sbD χ R (Y x)| ≤ B / R := by
      unfold sbD
      rw [abs_div, abs_of_pos hR₀]
      exact div_le_div_of_nonneg_right (hχ.deriv_bound _) hR₀.le
    have hku : B / R * k = u := by
      unfold k
      field_simp
    rw [show G x = ENNReal.ofReal (B / R * (A / k)) from indicator_of_mem hmem _,
      Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hd) (hS _ hx k hk)).trans ?_
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hku]
  · have hbig : 2 < |Y x / R| := by
      rw [abs_div, abs_of_pos hR₀, lt_div_iff₀ hR₀]
      exact lt_of_not_ge hy
    simp only [sbD, hχ.deriv_zero _ hbig, zero_div, zero_mul, enorm_zero]
    exact bot_le

lemma sb_time_bound {f : ℝ → Phase → ℝ} {s t A u R : ℝ}
    (hst : s ≤ t) (hA : 0 < A) (hu : 0 < u) (hR : 0 < R)
    {F : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hprod : totalProd f s t ≤ ENNReal.ofReal e)
    (hF : ∀ r ∈ Ioc s t, ENNReal.ofReal |F r| ≤
      ENNReal.ofReal (A / (u * R)) +
        ENNReal.ofReal u * ∫⁻ x : ℝ, entProd (fun v => f r (x, v))) :
    |∫ r in s..t, F r| ≤ A * (t - s) / (u * R) + u * e := by
  rw [intervalIntegral.integral_of_le hst]
  have haux : ENNReal.ofReal |∫ r in Ioc s t, F r| ≤
      (∫⁻ _r in Ioc s t, ENNReal.ofReal (A / (u * R))) +
        ENNReal.ofReal u * ∫⁻ r in Ioc s t, ∫⁻ x : ℝ, entProd (fun v => f r (x, v)) := by
    apply sb_integral_estimate measurable_const ENNReal.ofReal_ne_top
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.enorm_eq_ofReal_abs]
    exact hF r hr
  have hd : (∫⁻ r in Ioc s t, ∫⁻ x : ℝ, entProd (fun v => f r (x, v))) ≤
      ENNReal.ofReal e := by
    refine le_trans ?_ hprod
    unfold totalProd
    exact lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
  have hts := sub_nonneg.mpr hst
  have haux' : ENNReal.ofReal |∫ r in Ioc s t, F r| ≤
      ENNReal.ofReal (A * (t - s) / (u * R) + u * e) := by
    refine haux.trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hu.le]
    apply add_le_add
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by ring)
    · exact mul_le_mul_right hd _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp haux'

lemma sb_change {p W ρ θ T R B A L : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀)
    (he : relEnt f₀ (eqGas ρ 0 θ) < ⊤)
    (hb : MassCoordAux.Bdd p W 0 T f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 0 (Icc 0 T) f y)
    {χ φ : ℝ → ℝ} (hχ : ShearCut χ B) (hR : 1 ≤ R)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφy : ∀ r ∈ Icc 0 T, ∀ x, |y r x| ≤ 2 * R → φ x = 1 ∧ deriv φ x = 0)
    (hA : 0 < A) (hL : 0 < L) (i : Fin 3)
    (hS : ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ k > (0 : ℝ),
      ENNReal.ofReal |shearFlux i g| ≤
        ENNReal.ofReal (A / k) + ENNReal.ofReal k * entProd g)
    (hcover : ∀ r ∈ Icc 0 T, ∃ a : ℝ, ∀ x, |y r x| ≤ 2 * R → x ∈ Icc a (a + L * R))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {u : ℝ} (hu : 0 < u) :
    |sbMom χ i R (y t) (fun z => f t z - eqGas ρ 0 θ z) -
      sbMom χ i R (y s) (fun z => f s z - eqGas ρ 0 θ z)| ≤
      B ^ 2 * A * L * (t - s) / (u * R) +
        u * (sbEntropy ρ θ f s - sbEntropy ρ θ f t) := by
  rw [sb_balance hρ hθ hb hy hχ hR hφ hφs hφy i hs hst ht]
  have hB := hχ.pos
  obtain ⟨he₁, he₂⟩ := sb_entropy_drop hp hρ hθ hf he hs hst
  refine sb_time_bound hst (by positivity) hu (by linarith) (sub_nonneg.mpr he₁) he₂ ?_
  intro r hr
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
  exact sb_rate_bound hb hχ hR hA hL i hS hr' (hcover r hr') hu

lemma sb_mom_init {p ρ θ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) (χ : ℝ → ℝ) (i : Fin 3)
    (R : ℝ) (Y : ℝ → ℝ) :
    sbMom χ i R Y (fun z => f 0 z - eqGas ρ 0 θ z) =
      sbMom χ i R Y (fun z => f₀ z - eqGas ρ 0 θ z) := by
  unfold sbMom
  apply integral_congr_ae
  filter_upwards [hf.init] with z hz
  rw [hz]

end DiffusionWaves
