-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Growth

import Mathlib.Tactic

@[expose] public section

/-! # The flux of the particles that hit the wall, after a long time -/

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- If the loss is large, then the value at the start hardly matters. -/
theorem ub_decay {a t c m : ℝ} (hat : a ≤ t) (hc : 0 ≤ c) {y q n : ℝ → ℝ} {G : ℝ → ℝ≥0∞}
    (hq : IntervalIntegrable q volume a t) (hy : ∀ r ∈ Icc a t, y r = y a + ∫ u in a..r, q u)
    (hn : IntervalIntegrable n volume a t) (hn0 : ∀ r ∈ Icc a t, 0 ≤ n r)
    (hG : ∀ᵐ r ∂volume.restrict (Ioc a t), ENNReal.ofReal (q r + y r * n r) ≤ G r)
    (hya : y a ≤ m) (hm : m ≤ c * ∫ r in a..t, n r) :
    ENNReal.ofReal (y t) ≤ ENNReal.ofReal c + ∫⁻ r in Ioc a t, G r := by
  have hcont : ContinuousOn y (Icc a t) := FluxTools.ac_continuousOn hat hq hy
  have hsub : ∀ u ∈ Icc a t, (∀ r ∈ Ioc u t, c ≤ y r) →
      ENNReal.ofReal (y t - y u + c * ∫ r in u..t, n r) ≤ ∫⁻ r in Ioc a t, G r := by
    intro u hu hhigh
    have hsu : uIcc u t ⊆ uIcc a t := by
      rw [uIcc_of_le hu.2, uIcc_of_le hat]; exact Icc_subset_Icc_left hu.1
    have hqu := hq.mono_set hsu
    have hnu := hn.mono_set hsu
    have hau : IntervalIntegrable q volume a u := hq.mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le hat]; exact Icc_subset_Icc_right hu.2)
    have h1 : y t - y u + c * ∫ r in u..t, n r = ∫ r in u..t, (q r + c * n r) := by
      rw [intervalIntegral.integral_add hqu (hnu.const_mul c), intervalIntegral.integral_const_mul,
        hy t ⟨hat, le_rfl⟩, hy u hu, ← intervalIntegral.integral_add_adjacent_intervals hau hqu]
      ring
    rw [h1, intervalIntegral.integral_of_le hu.2]
    have hi : IntegrableOn (fun r => q r + c * n r) (Ioc u t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2).1 (hqu.add (hnu.const_mul c))
    have h2 : ENNReal.ofReal (∫ r in Ioc u t, (q r + c * n r)) ≤ ∫⁻ r in Ioc u t, ENNReal.ofReal (q r + c * n r) := by
      refine (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun r => le_max_left _ 0)).trans ?_
      refine (ofReal_integral_le fun r => le_max_right _ _).trans (le_of_eq (lintegral_congr fun r => ?_))
      rcases le_total 0 (q r + c * n r) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    refine h2.trans (le_trans (lintegral_mono_ae ?_) (lintegral_mono_set (Ioc_subset_Ioc_left hu.1)))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hu.1) hG, ae_restrict_mem measurableSet_Ioc] with r hr hrI
    refine (ENNReal.ofReal_le_ofReal ?_).trans hr
    have := mul_le_mul_of_nonneg_right (hhigh r hrI) (hn0 r ⟨hu.1.trans hrI.1.le, hrI.2⟩)
    linarith
  by_cases hlast : y t ≤ c
  · exact le_add_right (ENNReal.ofReal_le_ofReal hlast)
  by_cases hall : ∀ r ∈ Ioc a t, c ≤ y r
  · have h1 := hsub a ⟨le_rfl, hat⟩ hall
    calc ENNReal.ofReal (y t) ≤ ENNReal.ofReal (c + (y t - y a + c * ∫ r in a..t, n r)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add le_rfl h1)
  · push Not at hall
    obtain ⟨r₀, hr₀, hyr₀⟩ := hall
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = Icc a t ∩ y ⁻¹' Iic c := ⟨_, rfl⟩
    have hZc : IsCompact Z := by
      rw [hZ]
      exact isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨u, hu, hmax⟩ := hZc.exists_isMaxOn ⟨r₀, by rw [hZ]; exact ⟨⟨hr₀.1.le, hr₀.2⟩, hyr₀.le⟩⟩ continuousOn_id
    have hu2 := hu
    rw [hZ] at hu2
    have hyu : y u ≤ c := hu2.2
    have hhigh : ∀ r ∈ Ioc u t, c ≤ y r := by
      intro r hr
      by_contra h
      have hrZ : r ∈ Z := by rw [hZ]; exact ⟨⟨hu2.1.1.trans hr.1.le, hr.2⟩, (lt_of_not_ge h).le⟩
      exact (not_le_of_gt hr.1) (hmax hrZ)
    have h1 := hsub u hu2.1 hhigh
    have h2 : 0 ≤ ∫ r in u..t, n r := intervalIntegral.integral_nonneg hu2.1.2 fun r hr => hn0 r ⟨hu2.1.1.trans hr.1, hr.2⟩
    have h3 := mul_nonneg hc h2
    calc ENNReal.ofReal (y t) ≤ ENNReal.ofReal (c + (y t - y u + c * ∫ r in u..t, n r)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add le_rfl h1)

/-- The solution along a path above the wall with a large loss. -/
theorem ub_path_loss {p α ρ θ S A ε₁ m T a b : ℝ} (hA : 0 ≤ A) (hε₁ : 0 < ε₁) (hm : 1 / ε₁ ≤ m) (hT : 0 < T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A)
    (hloss : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (a + T) b, (∀ r ∈ Icc a t, 0 ≤ z.1 + r * z.2 0) →
      IntervalIntegrable (fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) volume a t ∧
        m ≤ ∫ q in a..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (a + T) b, (∀ r ∈ Ico a t, 0 < z.1 + r * z.2 0) → 0 ≤ z.1 + t * z.2 0 →
      ang z.2 ^ p * f t (z.1 + t * z.2 0, z.2) ≤ A ∧
      ENNReal.ofReal (f t (z.1 + t * z.2 0, z.2)) ≤ ENNReal.ofReal (ε₁ * A * ang z.2 ^ (-p)) +
        ∫⁻ r in Ioc a t, QplusENN (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2 := by
  rcases lt_or_ge b (a + T) with hab | hab
  · exact Eventually.of_forall fun z t ht => absurd (ht.1.trans ht.2) (not_le.2 hab)
  filter_upwards [path_bounds hA hA hf ha hb hbd (hbd a ⟨le_rfl, by linarith⟩), hloss, hf.mild] with z h1 h2 hz t ht hpos ht0
  have hat : a < t := by linarith [ht.1]
  obtain ⟨h3, h4, -⟩ := h1 t ⟨hat, ht.2⟩ hpos ht0
  refine ⟨h3, ?_⟩
  have hpr : ∀ r ∈ Icc a t, 0 ≤ z.1 + r * z.2 0 := fun r hr => by
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h]; exact ht0
    · exact (hpos r ⟨hr.1, h⟩).le
  obtain ⟨h5, h6⟩ := h2 t ht hpr
  have hI : ∀ {r : ℝ}, r ∈ Icc a t → r ∈ Icc 0 S := fun hr => ⟨ha.trans hr.1, hr.2.trans (ht.2.trans hb)⟩
  have hmild := fun (r : ℝ) (hr : r ∈ Icc a t) =>
    hz a (hI ⟨le_rfl, hat.le⟩) r (hI hr) hr.1 (fun u hu => hpos u ⟨hu.1.le, hu.2.trans_le hr.2⟩) (hpr a ⟨le_rfl, hat.le⟩) (hpr r hr)
  have hw0 : 0 ≤ A * ang z.2 ^ (-p) := mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _)
  have hm' : 1 ≤ ε₁ * m := by rw [div_le_iff₀ hε₁] at hm; linarith
  refine ub_decay (m := A * ang z.2 ^ (-p)) (n := fun q => nu (fun w => f q (z.1 + q * z.2 0, w)) z.2)
    (y := fun r => f r (z.1 + r * z.2 0, z.2)) (q := fun r => Q (fun w => f r (z.1 + r * z.2 0, w)) z.2) hat.le
    (by rw [mul_assoc]; exact mul_nonneg hε₁.le hw0) (hmild t ⟨hat.le, le_rfl⟩).1 (fun r hr => (hmild r hr).2) h5
    (fun r hr => integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg r (hI hr) _)) ?_
    (le_of_weight (g := fun w => f a (z.1 + a * z.2 0, w)) h4) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (ofReal_Qplus_le _ (fun w => hf.nonneg r (hI ⟨hr.1.le, hr.2⟩) _) z.2)
    simp only [Q]
    ring
  · calc A * ang z.2 ^ (-p) = 1 * (A * ang z.2 ^ (-p)) := (one_mul _).symm
      _ ≤ (ε₁ * ∫ q in a..t, nu (fun w => f q (z.1 + q * z.2 0, w)) z.2) * (A * ang z.2 ^ (-p)) :=
        mul_le_mul_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_left h6 hε₁.le)) hw0
      _ = _ := by ring

/-- The flux of the particles that hit the wall, if the part without a collision is small. -/
theorem ub_hit_split {p α ρ θ S A M R T a b : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) (hT : 0 < T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Icc 0 S) f f₀) (ha : 0 ≤ a) (hb : b ≤ S)
    (hbd : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (a + T) b, (∀ r ∈ Ico a t, 0 < z.1 + r * z.2 0) → 0 ≤ z.1 + t * z.2 0 →
      ang z.2 ^ p * f t (z.1 + t * z.2 0, z.2) ≤ A ∧
      ENNReal.ofReal (f t (z.1 + t * z.2 0, z.2)) ≤ ENNReal.ofReal (M * ang z.2 ^ (-p)) +
        ∫⁻ r in Ioc a t, QplusENN (fun w => f r (z.1 + r * z.2 0, w)) (fun w => f r (z.1 + r * z.2 0, w)) z.2) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Icc (a + T) b → ENNReal.ofReal (hitFlux (fun w => f t (0, w))) ≤
      ENNReal.ofReal ((A / R + M) * angMass (p - 2)) + ∫⁻ v in {v : Vec3 | v 0 ∈ Ico (-R) 0}, ∫⁻ r in Ioc a t,
        ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v := by
  have hY : MeasurableSet {v : Vec3 | v 0 ∈ Ico (-R) 0} := (show Measurable fun v : Vec3 => v 0 by fun_prop) measurableSet_Ico
  have hi : Integrable (fun v : Vec3 => ang v ^ (-(p - 2))) := integrable_ang_rpow_neg (by linarith)
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_time_of_path hbd)] with t ht htI'
  have htI : t ∈ Ioc a b := ⟨by linarith [htI'.1], htI'.2⟩
  have htS : t ∈ Icc 0 S := ⟨ha.trans htI.1.le, htI.2.trans hb⟩
  obtain ⟨G, hG⟩ : ∃ G : Vec3 → ℝ≥0∞, G = fun v => ∫⁻ r in Ioc a t,
    ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v := ⟨_, rfl⟩
  have hK : 0 ≤ A / R + M := add_nonneg (div_nonneg hA hR.le) hM
  have hpoint : ∀ᵐ v : Vec3 ∂volume, v ∈ {v : Vec3 | v 0 < 0} → ENNReal.ofReal (|v 0| * f t (0, v)) ≤
      ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) + ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator G v := by
    filter_upwards [ht] with v hv hv0
    have hv0' : v 0 < 0 := hv0
    have hx : ∀ r : ℝ, -(t * v 0) + r * v 0 = -v 0 * (t - r) := fun r => by ring
    simp only [hx] at hv
    have hvt := hv t htI' (fun r hr => mul_pos (neg_pos.2 hv0') (sub_pos.2 hr.2)) (by simp)
    simp only [sub_self, mul_zero] at hvt
    obtain ⟨h1, h3⟩ := hvt
    have hang := one_le_ang v
    have hang0 := ang_pos v
    have habs : |v 0| ≤ ang v := PacketAux.coord_le_ang v
    have hpow : ang v ^ (-(p - 2)) = ang v ^ 2 * ang v ^ (-p) := by
      rw [show -(p - 2) = ((2 : ℕ) : ℝ) + -p by push_cast; ring, Real.rpow_add hang0, Real.rpow_natCast]
    have hw : 0 < ang v ^ (-p) := Real.rpow_pos_of_pos hang0 _
    by_cases hlarge : R ≤ ang v
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have h4 : f t (0, v) ≤ A * ang v ^ (-p) := le_of_weight (g := fun w => f t (0, w)) h1
      have h5 : A ≤ A / R * ang v := by rw [div_mul_eq_mul_div, le_div_iff₀ hR]; exact mul_le_mul_of_nonneg_left hlarge hA
      calc |v 0| * f t (0, v) ≤ ang v * (A * ang v ^ (-p)) := mul_le_mul habs h4 (hf.nonneg t htS _) hang0.le
        _ = A * (ang v * ang v ^ (-p)) := by ring
        _ ≤ (A / R * ang v) * (ang v * ang v ^ (-p)) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = A / R * ang v ^ (-(p - 2)) := by rw [hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by rw [hpow]; positivity)
    · have hmem : v ∈ {v : Vec3 | v 0 ∈ Ico (-R) 0} := ⟨by linarith [neg_abs_le (v 0), not_le.1 hlarge], hv0'⟩
      rw [indicator_of_mem hmem, hG, abs_of_neg hv0', ENNReal.ofReal_mul (neg_pos.2 hv0').le]
      refine (mul_le_mul_right h3 _).trans ?_
      rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (neg_pos.2 hv0').le]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [abs_of_neg hv0'] at habs
      calc -v 0 * (M * ang v ^ (-p)) ≤ ang v * (M * ang v ^ (-p)) := mul_le_mul_of_nonneg_right habs (by positivity)
        _ = M * (ang v * ang v ^ (-p)) := by ring
        _ ≤ M * (ang v ^ 2 * ang v ^ (-p)) := by gcongr; nlinarith
        _ = M * ang v ^ (-(p - 2)) := by rw [hpow]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [div_nonneg hA hR.le]) (by rw [hpow]; positivity)
  have hexp : Measurable fun v : Vec3 => ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) := by
    have h1 : Measurable ang := by unfold ang angR; fun_prop
    exact (measurable_const.mul (h1.pow_const _)).ennreal_ofReal
  unfold hitFlux
  calc _ ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, ENNReal.ofReal (|v 0| * f t (0, v)) := ofReal_integral_le fun v => mul_nonneg (abs_nonneg _) (hf.nonneg t htS _)
    _ ≤ ∫⁻ v in {v : Vec3 | v 0 < 0}, (ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) + ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator G v) :=
        setLIntegral_mono_ae' hitting_meas hpoint
    _ ≤ ∫⁻ v : Vec3, (ENNReal.ofReal ((A / R + M) * ang v ^ (-(p - 2))) + ({v : Vec3 | v 0 ∈ Ico (-R) 0}).indicator G v) := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_add_left hexp, lintegral_indicator hY, hG, ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (Eventually.of_forall fun v => mul_nonneg hK (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul]
        rfl

theorem ub_scaled_integral {R X s : ℝ} (hs : 0 < s) (hs1 : R * s ≤ X) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ u in Ico (-R) 0, k (-u * s)) ≤ ENNReal.ofReal s⁻¹ * ∫⁻ x in Icc 0 X, k x := by
  have h1 := FluxTools.lintegral_affine (neg_ne_zero.2 hs.ne') 0 (hk.indicator (measurableSet_Icc (a := (0 : ℝ)) (b := X)))
  rw [lintegral_indicator measurableSet_Icc, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hs)] at h1
  rw [← h1, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Ico (-R) 0
  · have h2 : -s * u + 0 ∈ Icc 0 X := by
      constructor
      · nlinarith [hu.2]
      · nlinarith [hu.1, hu.2]
    rw [indicator_of_mem hu, indicator_of_mem h2, show -s * u + 0 = -u * s by ring]
  · rw [indicator_of_notMem hu]; exact bot_le

/-- The collisions at least `s₁` before the contact. -/
theorem ub_far_sum {R X κ₀ s₁ c Cs Cm D t : ℝ} (hR : 0 ≤ R) (hκ₀ : 0 < κ₀) (hs₁ : 0 < s₁) (hc : 0 ≤ c) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hX : R * D ≤ X) {N N₁ ρ₁ : ℝ → ℝ → ℝ≥0∞} (hN : Measurable fun k : ℝ × ℝ => N k.1 k.2) (hN₁ : Measurable fun k : ℝ × ℝ => N₁ k.1 k.2)
    (hρ₁ : Measurable fun k : ℝ × ℝ => ρ₁ k.1 k.2) (h0 : ∀ s x, s < s₁ → N (t - s) x = 0) (h1 : ∀ s x, D < s → N (t - s) x = 0)
    (h2 : ∀ τ x, N τ x ≤ ENNReal.ofReal κ₀⁻¹ * N₁ τ x + ENNReal.ofReal (c * κ₀ ^ 3) * ρ₁ τ x)
    (h3 : (∫⁻ τ, ∫⁻ x in Icc 0 X, N₁ τ x) ≤ ENNReal.ofReal Cs) (h4 : (∫⁻ τ, ∫⁻ x in Icc 0 X, ρ₁ τ x) ≤ ENNReal.ofReal Cm) :
    (∫⁻ u in Ico (-R) 0, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-u) * N (t - s) (-u * s)) ≤
      ENNReal.ofReal (R * s₁⁻¹ * (κ₀⁻¹ * Cs + c * κ₀ ^ 3 * Cm)) := by
  have hm : Measurable fun k : ℝ × ℝ => ENNReal.ofReal (-k.1) * N (t - k.2) (-k.1 * k.2) :=
    measurable_fst.neg.ennreal_ofReal.mul (hN.comp (show Measurable fun k : ℝ × ℝ => (t - k.2, -k.1 * k.2) by fun_prop))
  have hu : ∀ u ∈ Ico (-R) 0, ENNReal.ofReal (-u) ≤ ENNReal.ofReal R := fun u hu => ENNReal.ofReal_le_ofReal (by linarith [hu.1])
  have hNx : ∀ τ, Measurable fun x => N τ x := fun τ => hN.comp (measurable_prodMk_left (x := τ))
  have hfar : ∀ s ∈ Ioi (0 : ℝ), (∫⁻ u in Ico (-R) 0, ENNReal.ofReal (-u) * N (t - s) (-u * s)) ≤
      ENNReal.ofReal (R * s₁⁻¹) * ∫⁻ x in Icc 0 X, N (t - s) x := by
    intro s hs
    by_cases hs1 : s < s₁
    · simp only [h0 _ _ hs1, mul_zero, lintegral_const, zero_mul]; exact bot_le
    by_cases hs2 : D < s
    · simp only [h1 _ _ hs2, mul_zero, lintegral_const, zero_mul]; exact bot_le
    have hsD : R * s ≤ X := (mul_le_mul_of_nonneg_left (not_lt.1 hs2) hR).trans hX
    calc _ ≤ ∫⁻ u in Ico (-R) 0, ENNReal.ofReal R * N (t - s) (-u * s) :=
          setLIntegral_mono' measurableSet_Ico fun u hu' => mul_le_mul_left (hu u hu') _
      _ = ENNReal.ofReal R * ∫⁻ u in Ico (-R) 0, N (t - s) (-u * s) :=
          lintegral_const_mul _ ((hNx _).comp (show Measurable fun u : ℝ => -u * s by fun_prop))
      _ ≤ ENNReal.ofReal R * (ENNReal.ofReal s₁⁻¹ * ∫⁻ x in Icc 0 X, N (t - s) x) := by
          gcongr
          refine (ub_scaled_integral hs hsD (hNx _)).trans ?_
          gcongr
          exact not_lt.1 hs1
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hR]
  have hNi : Measurable fun s => ∫⁻ x in Icc 0 X, N (t - s) x :=
    (hN.comp (show Measurable fun k : ℝ × ℝ => (t - k.1, k.2) by fun_prop)).lintegral_prod_right'
  have hN₁i : Measurable fun s => ∫⁻ x in Icc 0 X, N₁ s x := hN₁.lintegral_prod_right'
  have hρ₁i : Measurable fun s => ∫⁻ x in Icc 0 X, ρ₁ s x := hρ₁.lintegral_prod_right'
  have htotal : (∫⁻ τ, ∫⁻ x in Icc 0 X, N τ x) ≤ ENNReal.ofReal (κ₀⁻¹ * Cs + c * κ₀ ^ 3 * Cm) := by
    calc _ ≤ ∫⁻ τ, (ENNReal.ofReal κ₀⁻¹ * (∫⁻ x in Icc 0 X, N₁ τ x) + ENNReal.ofReal (c * κ₀ ^ 3) * ∫⁻ x in Icc 0 X, ρ₁ τ x) := by
          refine lintegral_mono fun τ => (lintegral_mono fun x => h2 τ x).trans (le_of_eq ?_)
          have a1 : Measurable fun x => N₁ τ x := hN₁.comp (measurable_prodMk_left (x := τ))
          have a2 : Measurable fun x => ρ₁ τ x := hρ₁.comp (measurable_prodMk_left (x := τ))
          rw [lintegral_add_left (a1.const_mul _), lintegral_const_mul _ a1, lintegral_const_mul _ a2]
      _ = ENNReal.ofReal κ₀⁻¹ * (∫⁻ τ, ∫⁻ x in Icc 0 X, N₁ τ x) + ENNReal.ofReal (c * κ₀ ^ 3) * ∫⁻ τ, ∫⁻ x in Icc 0 X, ρ₁ τ x := by
          rw [lintegral_add_left (hN₁i.const_mul _), lintegral_const_mul _ hN₁i, lintegral_const_mul _ hρ₁i]
      _ ≤ ENNReal.ofReal κ₀⁻¹ * ENNReal.ofReal Cs + ENNReal.ofReal (c * κ₀ ^ 3) * ENNReal.ofReal Cm := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ico (-R) 0, ENNReal.ofReal (-u) * N (t - s) (-u * s) := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (R * s₁⁻¹) * ∫⁻ x in Icc 0 X, N (t - s) x := setLIntegral_mono' measurableSet_Ioi hfar
    _ ≤ ∫⁻ s, ENNReal.ofReal (R * s₁⁻¹) * ∫⁻ x in Icc 0 X, N (t - s) x := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (R * s₁⁻¹) * ∫⁻ τ, ∫⁻ x in Icc 0 X, N τ x := by
        rw [lintegral_const_mul _ hNi, lintegral_sub_left_eq_self (fun τ => ∫⁻ x in Icc 0 X, N τ x) t]
    _ ≤ ENNReal.ofReal (R * s₁⁻¹) * ENNReal.ofReal (κ₀⁻¹ * Cs + c * κ₀ ^ 3 * Cm) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- The early gain on the paths that end at the wall. -/
theorem ub_early_bound {p A R X κ₀ s₁ ℓ Cr Cs D a c b : ℝ} (hp : 6 < p) (hA : 1 ≤ A) (hR : 0 ≤ R) (hκ₀ : 0 < κ₀) (hs₁ : 0 < s₁) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs)
    (hD : 0 ≤ D) (hX : R * D ≤ X) (hXℓ : X ≤ 2 * ℓ) (hba : b ≤ a + D) (hcb : c + s₁ ≤ b) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ t ∈ Icc a b, ∀ z, 0 ≤ f t z)
    (hbd : ∀ t ∈ Icc a b, mirrorNorm p (f t) ≤ ENNReal.ofReal A) (hcoll : stripColl ℓ 0 f a b 0 0 ≤ ENNReal.ofReal Cs)
    (hmass : ∀ t ∈ Icc a b, (∫⁻ z in Ioc 0 X ×ˢ (univ : Set Vec3), ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal Cr) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Icc (c + s₁) b → (∫⁻ v in {v : Vec3 | v 0 ∈ Ico (-R) 0}, ∫⁻ r in Ioc a c,
      ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v) ≤
        ENNReal.ofReal (R * s₁⁻¹ * (κ₀⁻¹ * Cs + 5 * A * κ₀ ^ 3 * (Cr * D))) := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨Gd, hGd⟩ : ∃ Gd, Gd = goodAt p A a b f ∩ {k | k.1 ≤ c} := ⟨_, rfl⟩
  have hGm : MeasurableSet Gd := by rw [hGd]; exact (goodAt_meas hf).inter (measurableSet_le measurable_fst measurable_const)
  have hGb : ∀ k ∈ Gd, ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f k.1 (k.2, v) ≤ A := fun k hk => goodAt_bound (by rw [hGd] at hk; exact hk.1)
  have hGI : ∀ k ∈ Gd, k.1 ∈ Icc a b ∧ 0 < k.2 := fun k hk => by rw [hGd] at hk; exact hk.1.2
  have hGc : ∀ k ∈ Gd, k.1 ≤ c := fun k hk => by rw [hGd] at hk; exact hk.2
  have hG : Measurable fun k : ℝ × ℝ × Vec3 => (fun τ x v => Gd.indicator (fun k => QplusENN (fun w => f k.1 (k.2, w)) (fun w => f k.1 (k.2, w)) v) (τ, x)) k.1 k.2.1 k.2.2 := by
    have h1 : Measurable (((Prod.fst : (ℝ × ℝ) × Vec3 → ℝ × ℝ) ⁻¹' Gd).indicator
        fun k : (ℝ × ℝ) × Vec3 => QplusENN (fun w => f k.1.1 (k.1.2, w)) (fun w => f k.1.1 (k.1.2, w)) k.2) :=
      (gainAt_meas hf).indicator (measurable_fst hGm)
    exact h1.comp (show Measurable fun k : ℝ × ℝ × Vec3 => ((k.1, k.2.1), k.2.2) by fun_prop)
  have hN := (pairsAt_meas hf).indicator hGm
  have hN₁ := (collsAt_meas hf).indicator hGm
  have hρ₁ := (massAt_meas hf).indicator hGm
  have hgain := gain_at_wall (R := R) (G := fun τ x v => Gd.indicator (fun k => QplusENN (fun w => f k.1 (k.2, w)) (fun w => f k.1 (k.2, w)) v) (τ, x)) hG (N := fun τ x => Gd.indicator (pairsAt f) (τ, x)) hN (Eventually.of_forall fun τ => Eventually.of_forall fun x _ φ hφ => by
    by_cases hk : (τ, x) ∈ Gd
    · simp only [indicator_of_mem hk]
      exact gain_marginal (slice_meas hf τ x) hφ
    · simp only [indicator_of_notMem hk, mul_zero]
      simp)
  filter_upwards [hgain, goodAt_paths hA0.le hf hf0 hbd] with t ht hpaths htI
  have hsum := ub_far_sum (R := R) (X := X) (κ₀ := κ₀) (s₁ := s₁) (c := 5 * A) (Cs := Cs) (Cm := Cr * D) (D := D) (t := t)
    hR hκ₀ hs₁ (by positivity) hCs (by positivity) hX
    (N := fun τ x => Gd.indicator (pairsAt f) (τ, x)) (N₁ := fun τ x => Gd.indicator (collsAt f) (τ, x)) (ρ₁ := fun τ x => Gd.indicator (massAt f) (τ, x))
    hN hN₁ hρ₁
    (fun s x h => indicator_of_notMem (fun hk => absurd (hGc _ hk) (not_le.2 (by simp only; linarith [htI.1]))) _)
    (fun s x h => indicator_of_notMem (fun hk => absurd (hGI _ hk).1.1 (not_le.2 (by simp only; linarith [htI.2]))) _)
    (fun τ x => by
      by_cases hk : (τ, x) ∈ Gd
      · simp only [indicator_of_mem hk]
        exact slice_pairs_split hp hA0.le hκ₀ (slice_meas hf τ x) (fun v => hf0 τ (hGI _ hk).1 _) (hGb _ hk)
      · simp only [indicator_of_notMem hk]; exact bot_le)
    (by
      refine le_trans ?_ hcoll
      unfold stripColl
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun τ => ?_
      by_cases hτ : τ ∈ Icc a b
      · rw [indicator_of_mem hτ]
        simp only [zero_mul, add_zero, zero_add]
        refine (lintegral_mono fun x => indicator_le_self Gd (collsAt f) (τ, x)).trans ?_
        exact lintegral_mono_set (Icc_subset_Icc_right hXℓ)
      · have hz : ∀ x, Gd.indicator (collsAt f) (τ, x) = 0 := fun x => indicator_of_notMem (fun hk => hτ (hGI _ hk).1) _
        simp only [hz, lintegral_zero]; exact bot_le)
    (by
      have hslice : ∀ τ, (∫⁻ x in Icc 0 X, Gd.indicator (massAt f) (τ, x)) ≤ (Icc a b).indicator (fun _ => ENNReal.ofReal Cr) τ := fun τ => by
        by_cases hτ : τ ∈ Icc a b
        · rw [indicator_of_mem hτ]
          refine le_trans ?_ (hmass τ hτ)
          have hm : Measurable fun z : Phase => ENNReal.ofReal (f τ z) := (hf.comp (measurable_prodMk_left (x := τ))).ennreal_ofReal
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, MeasureTheory.lintegral_prod _ hm.aemeasurable,
            ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Ioc 0 X
          · rw [indicator_of_mem hx, indicator_of_mem (Ioc_subset_Icc_self hx)]
            exact indicator_le_self Gd (massAt f) (τ, x)
          · by_cases hx' : x ∈ Icc 0 X
            · rw [indicator_of_mem hx', indicator_of_notMem (fun hk => hx ⟨(hGI _ hk).2, hx'.2⟩)]; exact bot_le
            · rw [indicator_of_notMem hx']; exact bot_le
        · have hz : ∀ x, Gd.indicator (massAt f) (τ, x) = 0 := fun x => indicator_of_notMem (fun hk => hτ (hGI _ hk).1) _
          simp only [hz, lintegral_zero]; exact bot_le
      refine (lintegral_mono hslice).trans ?_
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hCr]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hCr))
  refine le_trans ?_ (ht.trans hsum)
  have hY : MeasurableSet {v : Vec3 | v 0 ∈ Ico (-R) 0} := (show Measurable fun v : Vec3 => v 0 by fun_prop) measurableSet_Ico
  refine setLIntegral_mono_ae' hY ?_
  filter_upwards [hpaths] with v hv hvR
  have hv0 : 0 < -v 0 := neg_pos.2 hvR.2
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ≥0∞, H = fun r => (Iio t).indicator (fun r => ENNReal.ofReal (-v 0) *
    Gd.indicator (fun k => QplusENN (fun w => f k.1 (k.2, w)) (fun w => f k.1 (k.2, w)) v) (r, -v 0 * (t - r))) r := ⟨_, rfl⟩
  have h1 : (∫⁻ r in Ioc a c, ENNReal.ofReal (-v 0) * QplusENN (fun w => f r (-v 0 * (t - r), w)) (fun w => f r (-v 0 * (t - r), w)) v) ≤ ∫⁻ r, H r := by
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioc a c) H)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (show c ≤ b by linarith)) hv, ae_restrict_mem measurableSet_Ioc] with r hr hrI
    have hrt' : r < t := by linarith [htI.1, hrI.2]
    have hk1 := hr (mul_pos hv0 (sub_pos.2 hrt'))
    have hk : (r, -v 0 * (t - r)) ∈ Gd := by rw [hGd]; exact ⟨hk1, hrI.2⟩
    rw [hH]
    simp only [indicator_of_mem (mem_Iio.2 hrt'), indicator_of_mem hk]
    exact le_rfl
  refine h1.trans (le_of_eq ?_)
  rw [← lintegral_sub_left_eq_self H t, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  rw [hH]
  by_cases hs : 0 < s
  · simp only [indicator_of_mem (mem_Ioi.2 hs), indicator_of_mem (show t - s ∈ Iio t from by simpa using hs), sub_sub_cancel]
  · rw [indicator_of_notMem (show s ∉ Ioi 0 from hs)]
    exact indicator_of_notMem (show t - s ∉ Iio t from by simpa using hs) _

end DiffusionWaves
