-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLeFluidAuxF

public import DiffusionWaves.Kinetic.GasLeFluidAuxI

public import DiffusionWaves.Kinetic.GasLeFluidAuxJ

import Mathlib.Tactic

@[expose] public section

/-!
# The end of a long quiet interval

The bounds hold for all small `ε`, for the times in the later parts of an interval of the length `ε⁻²`.
-/

namespace DiffusionWaves.GF

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB

open scoped ENNReal Topology

/-- The number of steps that halve a quantity. -/
lemma steps {L q c : ℝ} (hL : 0 < L) (hq : 0 < q) (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ≥ c * ε⁻¹, ∃ n : ℕ, n * L ≤ w ∧ (1 / 2 : ℝ) ^ n ≤ q * ε := by
  have hκ : 0 < q * c / (2 * L) := by positivity
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (show |(1 / 2 : ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (ge_mem_nhds hκ))
  have he : 0 < c / (L * (N + 2)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT he] with ε hε w hw
  have hε0 : 0 < ε := hε.1
  have h2 : L * (N + 2) ≤ c * ε⁻¹ := by
    have := hε.2.le
    rw [le_div_iff₀ (by positivity)] at this
    rw [← div_eq_mul_inv, le_div_iff₀ hε0]
    linarith
  have h3 : (N : ℝ) + 2 ≤ w / L := by rw [le_div_iff₀ hL]; linarith
  have hw0 : 0 ≤ w / L := le_trans (by positivity) h3
  have h4 := Nat.lt_floor_add_one (w / L)
  have h5 := Nat.floor_le hw0
  set n := ⌊w / L⌋₊ with hn
  have h6 : (N : ℝ) ≤ n := by linarith
  have h7 : (0 : ℝ) < n := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                              linarith
  have h8 := hN n (by exact_mod_cast h6)
  rw [pow_one] at h8
  refine ⟨n, by rwa [← le_div_iff₀ hL], ?_⟩
  have h9 : q * c / (2 * L) ≤ n * (q * ε) := by
    have a1 : w / L ≤ 2 * n := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                  linarith
    have a2 : c * ε⁻¹ / L ≤ 2 * n := (div_le_div_of_nonneg_right hw hL.le).trans a1
    calc q * c / (2 * L) = c * ε⁻¹ / L * (q * ε / 2) := by field_simp
      _ ≤ 2 * n * (q * ε / 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left (h8.trans h9) h7

/-- An exponential is smaller than a power. -/
lemma exp_fast {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ≥ c * ε⁻¹, Real.exp (-(γ * w)) ≤ ε ^ 4 := by
  have hκ : 0 < (γ * c) ^ 4 := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually (ge_mem_nhds hκ))
  have he : 0 < γ * c / (|X| + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT he] with ε hε w hw
  have hε0 : 0 < ε := hε.1
  have h1 : γ * (c * ε⁻¹) ≤ γ * w := by gcongr
  have h2 : |X| + 1 ≤ γ * (c * ε⁻¹) := by
    have := hε.2.le
    rw [le_div_iff₀ (by positivity)] at this
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hε0]
    linarith
  have h3 := hX (γ * w) (by linarith [le_abs_self X])
  have h4 : (γ * (c * ε⁻¹)) ^ 4 ≤ (γ * w) ^ 4 := by gcongr
  have h5 := Real.exp_pos (-(γ * w))
  have h6 : (γ * (c * ε⁻¹)) ^ 4 * Real.exp (-(γ * w)) ≤ (γ * c) ^ 4 := (mul_le_mul_of_nonneg_right h4 h5.le).trans h3
  have h7 : (γ * (c * ε⁻¹)) ^ 4 = (γ * c) ^ 4 * (ε ^ 4)⁻¹ := by field_simp
  rw [h7, mul_assoc] at h6
  have h8 := le_of_mul_le_mul_left (h6.trans (mul_one _).ge) hκ
  rwa [inv_mul_le_iff₀ (by positivity), mul_one] at h8

/-- A gas with a splitting on a long interval in which it is close to `M`. -/
structure Dt (p γ C₀ CE c₂ e₀ ε a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) : Prop where
  gs : Gs p e₀ a b f f₀
  sp : Split p γ C₀ e₀ a b f d₁ g s
  eb : EB CE c₂ γ a b g s
  tb : t ∈ Ico a b
  long : ε⁻¹ ^ 2 ≤ t - a
  near : ∀ r ∈ Icc a t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal (2 * ε)

lemma Dt.wid {p γ C₀ CE c₂ e₀ ε a b t : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
    (h : Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s) (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) : 1 / 16 * ε⁻¹ ≤ (t - a) / 16 ∧ 1 ≤ (t - a) / 16 ∧ ε⁻¹ ≤ 8 * ((t - a) / 16) ∧
      ((t - a) / 16)⁻¹ ≤ 16 * ε ^ 2 := by
  have h1 := h.long
  have h2 : 4 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε.1]; linarith [hε.2]
  have h3 : ε⁻¹ ^ 2 = ε⁻¹ * ε⁻¹ := pow_two _
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have h4 : 0 < ε⁻¹ ^ 2 := by positivity
  rw [inv_div, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (t - a)⁻¹ ≤ (ε⁻¹ ^ 2)⁻¹ := inv_anti₀ h4 h1
    _ = _ := by rw [inv_pow, inv_inv]

lemma dc_wt {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) (v : Vec3) : |h v| ≤ A * SplitAux.wt 4 v := by rw [wt4_eq]; exact H.bd v

/-- The source is small. -/
lemma late_src {p γ C₀ CE c₂ e₀ : ℝ} (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ)
    (g s : ℝ → ℝ → Vec3 → ℝ), Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + (t - a) / 16) t,
      Real.exp (-(γ * (r - a))) ≤ ε ^ 4 ∧ ∀ x, Dc (C₀ * (1 + C₀) ^ 4 * ε ^ 4) (s r x) := by
  filter_upwards [exp_fast hγ (show (0 : ℝ) < 1 / 16 by norm_num), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε he hε a b t f f₀ d₁ g s h r hr
  obtain ⟨w1, w2, -, -⟩ := h.wid hε
  have h1 := he (r - a) (w1.trans (by linarith [hr.1]))
  have hrb : r ∈ Ico a b := ⟨by linarith [hr.1], hr.2.trans_lt h.tb.2⟩
  refine ⟨h1, fun x => ⟨s_meas h.sp r x, fun v => ?_⟩⟩
  have h2 := s_wt h.sp (by linarith) hγ (le_refl r) hrb x v
  rw [wt4_eq] at h2
  have := ang_pos v
  exact h2.trans (by gcongr)

/-- **The smooth part has the size of the gas.** -/
lemma late_g (H : CitedInputs) {p γ C₀ : ℝ} (hp : 6 < p) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) : ∃ A₀ > (0 : ℝ), ∃ A₁ ≥ (1 : ℝ), ∀ (CE c₂ : ℝ), ∀ e₀ ∈ Ioc (0 : ℝ) A₀,
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 2 * ((t - a) / 16)) t, ∀ x, Dc (A₁ * ε) (g r x) := by
  obtain ⟨R, hR, Kd, hKd, Ld, hLd, A₀, hA₀, hd⟩ := damp H
  obtain ⟨Kl, hKl, hl⟩ := l1_norm R
  have hC0 : 0 < C₀ := by linarith
  set Cs := C₀ * (1 + C₀) ^ 4 with hCs
  have hCs0 : 0 < Cs := by positivity
  have hq0 : 0 ≤ Kd * (Kl * (2 + 1) + Cs) := by positivity
  refine ⟨min (A₀ / C₀) (1 / C₀), by positivity, 1 + Kd * (Kl * (2 + 1) + Cs), by linarith, fun CE c₂ e₀ he₀ => ?_⟩
  have b1 : C₀ * e₀ ≤ A₀ := by
    have := he₀.2.trans (min_le_left _ _)
    rw [le_div_iff₀ hC0] at this; linarith
  have b2 : C₀ * e₀ ≤ 1 := by
    have := he₀.2.trans (min_le_right _ _)
    rw [le_div_iff₀ hC0] at this; linarith
  have b3 : 0 ≤ C₀ * e₀ := mul_nonneg hC0.le he₀.1.le
  filter_upwards [late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, steps hLd one_pos (show (0 : ℝ) < 1 / 16 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hs hn hε a b t f f₀ d₁ g s h r hr x
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, -, -⟩ := h.wid hε
  obtain ⟨n, n1, n2⟩ := hn _ w1
  have e4 : ε ^ 4 ≤ ε := by
    calc ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      _ = ε := pow_one _
  have hw : a + (t - a) / 16 ≤ t := by linarith [h.tb.1]
  have inb : ∀ r ∈ Icc (a + (t - a) / 16) t, r ∈ Ico a b := fun r hr => ⟨by linarith [hr.1], hr.2.trans_lt h.tb.2⟩
  have key := hd h.sp (a + (t - a) / 16) t (C₀ * e₀) (Kl * ((2 + 1) * ε)) (Cs * ε) (by linarith) h.tb.2 (by positivity) (by positivity) b1 b3
    (fun r hr x v => (g_vb h.sp (inb r hr) x).2 v)
    (fun r hr x => by
      refine (hl h.sp (by linarith) hC0.le he₀.1.le (h.gs.near a ⟨le_rfl, h.tb.1.trans_lt h.tb.2⟩) r (inb r hr) (2 * ε) (by positivity)
        (h.near r ⟨(inb r hr).1, hr.2⟩) x).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hKl.le
      have h1 := (hs a b t f f₀ d₁ g s h r hr).1.trans e4
      have h2 : C₀ * Real.exp (-(γ * (r - a))) * e₀ = C₀ * e₀ * Real.exp (-(γ * (r - a))) := by ring
      have h3 := mul_le_mul b2 h1 (Real.exp_pos _).le zero_le_one
      rw [h2]; linarith)
    (fun r hr x v => (dc_wt ((hs a b t f f₀ d₁ g s h r hr).2 x) v).trans (by
      have := SplitAux.wt_pos 4 v
      gcongr))
    n r ⟨by linarith [hr.1], hr.2⟩ x
  refine ⟨g_meas h.sp r x, fun v => ?_⟩
  have h1 := key v
  rw [wt4_eq] at h1
  have := ang_pos v
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h3 := mul_le_mul b2 n2 (by positivity) zero_le_one
  calc _ ≤ 1 * (1 * ε) + Kd * (Kl * ((2 + 1) * ε) + Cs * ε) := by linarith
    _ = _ := by ring

/-- The weighted square of a function of the class. -/
lemma vsq_dcA {A : ℝ} {h : Vec3 → ℝ} (H : Dc A h) : vsq 1 h ≤ SplitAux.nu1 * (∫ v : Vec3, (ang v ^ 4)⁻¹) * A ^ 2 := by
  have hI := int_ang_inv (k := 4) le_rfl
  have h1 := SplitAux.nu1_pos
  unfold vsq
  have e : SplitAux.nu1 * (∫ v : Vec3, (ang v ^ 4)⁻¹) * A ^ 2 = ∫ v : Vec3, SplitAux.nu1 * A ^ 2 * (ang v ^ 4)⁻¹ := by
    rw [integral_const_mul]; ring
  rw [e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => by have := SplitAux.nuM_pos v; positivity) (hI.const_mul _)
    (Eventually.of_forall fun v => ?_)
  beta_reduce
  have h2 := SplitAux.nuM_le v
  have h0 := ang_pos v
  have h3 := one_le_ang v
  have h4 : h v ^ 2 ≤ (A * (ang v ^ 4)⁻¹) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (H.bd v) 2
  rw [pow_one]
  calc nuM v * h v ^ 2 ≤ (SplitAux.nu1 * ang v) * (A * (ang v ^ 4)⁻¹) ^ 2 := mul_le_mul h2 h4 (sq_nonneg _) (by positivity)
    _ = SplitAux.nu1 * A ^ 2 * (ang v ^ 4)⁻¹ * (ang v ^ 3)⁻¹ := by field_simp
    _ ≤ SplitAux.nu1 * A ^ 2 * (ang v ^ 4)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ h3)) (by positivity)
    _ = _ := mul_one _

lemma vsq_dc' : ∃ I > (0 : ℝ), ∀ (A : ℝ) (h : Vec3 → ℝ), Dc A h → vsq 1 h ≤ I * A ^ 2 := by
  have hn := SplitAux.nu1_pos
  have hJ : 0 ≤ ∫ v : Vec3, (ang v ^ 4)⁻¹ := integral_nonneg fun v => by have := ang_pos v; positivity
  refine ⟨SplitAux.nu1 * (∫ v : Vec3, (ang v ^ 4)⁻¹) + 1, by positivity, fun A h hh => (vsq_dcA hh).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **The derivative in `x`.** -/
lemma late_grad {p γ C₀ CE c₂ e₀ A₁ : ℝ} (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (hCE : 1 ≤ CE) (hc₂ : 0 < c₂) (hA₁ : 1 ≤ A₁)
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 2 * ((t - a) / 16)) t, ∀ x, Dc (A₁ * ε) (g r x)) :
    ∃ G > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b t : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ),
      Dt p γ C₀ CE c₂ e₀ ε a b t f f₀ d₁ g s → ∀ r ∈ Icc (a + 4 * ((t - a) / 16)) t, ∀ q, nn 0 (Dg a t g 1 r q) ≤ ENNReal.ofReal (G * ε ^ 3) := by
  obtain ⟨Ke, hKe, he⟩ := energy_late hCE hc₂
  obtain ⟨I, hI, hv⟩ := vsq_dc'
  set X₁ := 16 + ((I + 1) * A₁) ^ 2 with hX₁
  have hX1 : 1 ≤ X₁ := by have : 0 ≤ ((I + 1) * A₁) ^ 2 := by positivity
                          linarith
  have hX0 : 0 < X₁ := by linarith
  refine ⟨Ke * (2 * X₁ + (X₁ ^ 2 + 1)), by positivity, ?_⟩
  filter_upwards [hg, late_src (p := p) (CE := CE) (c₂ := c₂) (e₀ := e₀) hC₀ hγ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / X₁ by positivity)] with ε hgε hs hε hεX a b t f f₀ d₁ g s h r hr q
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨w1, w2, w3, w4⟩ := h.wid hε
  have ht := h.tb
  have hw : 0 < (t - a) / 16 := by linarith
  have e2 : ε ^ 2 ≤ ε := by nlinarith
  have hXe : X₁ * ε ^ 2 ≤ 1 := by
    have := hεX.2.le
    rw [le_div_iff₀ hX0] at this
    nlinarith
  have h1 := he h.sp h.eb hγ (by linarith) t ht (a + 2 * ((t - a) / 16)) (a + 3 * ((t - a) / 16)) (a + 3 * ((t - a) / 16)) (a + 4 * ((t - a) / 16)) ((t - a) / 16)
    (X₁ * ε ^ 2) (ε ^ 4) ((I + 1) * A₁ * ε) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) hw
    (w4.trans (mul_le_mul_of_nonneg_right (by have : 0 ≤ ((I + 1) * A₁) ^ 2 := by positivity
                                              linarith) (sq_nonneg _)))
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    ((hs a b t f f₀ d₁ g s h (a + 2 * ((t - a) / 16)) ⟨by linarith, by linarith⟩).1)
    (by have : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
        nlinarith [sq_nonneg ε]) hXe
    (fun r hr x => (hv _ _ (hgε a b t f f₀ d₁ g s h r hr x)).trans (by
      have : I ≤ (I + 1) ^ 2 := by nlinarith
      calc I * (A₁ * ε) ^ 2 ≤ (I + 1) ^ 2 * (A₁ * ε) ^ 2 := by gcongr
        _ = _ := by ring)) r hr
  have h2 := grad_sup h.sp ht (r := r) ⟨by linarith [hr.1], hr.2⟩ hε0 h1.1 h1.2 q
  refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

end DiffusionWaves.GF
