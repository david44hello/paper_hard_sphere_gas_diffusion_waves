-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SupCoupled

public import DiffusionWaves.Fluid.Smooth

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SupWork

lemma shear_control (P : FluidPar) {F : Flow} {J : Set ℝ}
    {w R : ℝ → ℝ → ℝ} (hJ : IsOpen J) (hw : Tame J w) (hR : Tame J R)
    {r s M K : ℝ} (hI : Icc r s ⊆ J) (hK : 1 ≤ K)
    (hd : ∀ t y, |dy w t y| ≤ F.absDU 1 t y)
    (he : ∀ t y, |R t y| ≤ F.absDR 0 t y) :
    FluxControl (shearMode P w R) F r s M K := by
  have hK₀ : 0 ≤ K := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht y
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry w) (t, y) :=
      hw.1.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hI ht, mem_univ y⟩)
    exact hc.of_le (by norm_num)
  · intro t ht y
    exact contDiffAt_const
  · exact hR.1.continuousOn.mono (fun p hp => ⟨hI hp.1, hp.2⟩)
  · exact continuousOn_const
  · exact continuousOn_const
  · intro t ht y
    have hn := (abs_nonneg _).trans (hd t y)
    have hle : F.absDU 1 t y + F.absU t y ^ 2 ≤
        K * (F.absDU 1 t y + F.absU t y ^ 2) :=
      le_mul_of_one_le_left (by positivity) hK
    have hz : dy (fun _ _ => (0 : ℝ)) t y = 0 := by simp [dy]
    simp only [shearMode, sub_self, abs_zero, zero_add, hz, add_zero]
    exact (hd t y).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hle)
  · intro t ht y
    simp only [shearMode, abs_zero]
    positivity
  · intro t ht y
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (he t y) 2
    rw [sq_abs] at hsq
    change R t y ^ 2 ≤ _
    refine hsq.trans ?_
    calc
      F.absDR 0 t y ^ 2 ≤ fluidRate F (M ^ 2) t y := by
        unfold fluidRate
        linarith [sq_nonneg (F.absDU 2 t y), sq_nonneg (F.absDR 1 t y),
          mul_nonneg (sq_nonneg M) (sq_nonneg (F.absDU 1 t y))]
      _ ≤ K * fluidRate F (M ^ 2) t y :=
        le_mul_of_one_le_left (by unfold fluidRate; positivity) hK
  · intro t ht y
    simp only [shearMode, abs_zero]
    positivity

set_option maxHeartbeats 1000000 in
lemma size_of_control {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    (hC₀ : 1 ≤ C₀) {r s δ L K R A : ℝ}
    (hr : r ∈ Ico t₀ b) (hs : s ∈ Ico r b) (hm₁ : N s ≤ 1)
    (hδ : δ = ∫ v in r..s, Δ v) (hd : 0 ≤ δ) (hd₁ : δ ≤ 1)
    (hL : L = supScale (N r) (N s) δ)
    (hX : XI t₀ N₀ N δ r s ≤ L ^ 2) (hLm : L ≤ 3 * N s)
    (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hA : K * (5 * (C₀ + 1) + C₀ ^ 2 + 7 * C₀) ≤ A)
    (hAR : (1 + R) * C₀ ≤ A)
    {W : ScalarMode} (hw : FluxControl W F r s (N s) K)
    (hv : ∀ t ∈ Icc r s, ∀ y, |W.v t y| ≤ (1 + R) * F.absU t y) :
    ScalarSize W r s (N s) L A := by
  have hC : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hA₀ : 0 < A := lt_of_lt_of_le (by positivity) hAR
  have hs₀ : s ∈ Ico t₀ b := ⟨hr.1.trans hs.1, hs.2⟩
  have hx := h.N₀_pos.trans_le (h.N₀_le r hr)
  have hm := h.N₀_pos.trans_le (h.N₀_le s hs₀)
  have hI : Icc r s ⊆ Ioo (t₀ - 1) b :=
    fun t ht => ⟨by linarith [hr.1, ht.1], ht.2.trans_lt hs.2⟩
  have ht₀ : ∀ t ∈ Icc r s, t ∈ Ico t₀ b :=
    fun t ht => ⟨hr.1.trans ht.1, ht.2.trans_lt hs.2⟩
  have hscale : L = N r + (Real.sqrt δ + N s) * N s := by
    rw [hL, supScale, Real.sqrt_eq_rpow]
  have hxL : N r ≤ L := by rw [hscale]; exact le_add_of_nonneg_right (by positivity)
  have hL₀ := hx.trans_le hxL
  have hmL : N s ^ 2 ≤ L := by
    rw [hscale]
    nlinarith [mul_nonneg (Real.sqrt_nonneg δ) hm.le]
  have hsL : Real.sqrt δ * N s ≤ L := by
    rw [hscale]
    nlinarith
  have hδm : δ * N s ≤ L := by
    have hle : δ ≤ Real.sqrt δ := by
      nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg δ]
    exact (mul_le_mul_of_nonneg_right hle hm.le).trans hsL
  have hδm₂ : N s ^ 2 * δ ≤ L ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hsL 2
    rw [mul_pow, Real.sq_sqrt hd] at hp
    rwa [mul_comm]
  have hsup (t : ℝ) (ht : t ∈ Icc r s) :
      sq (F.absDU 1) t + sq (F.absDU 2) t + sq (F.absDR 0) t ≤ C₀ * L ^ 2 := by
    have he := h.R2_sup r hr s hs t ht
    rw [← hδ] at he
    exact he.trans (mul_le_mul_of_nonneg_left hX hC.le)
  have hU (t : ℝ) (ht : t ∈ Icc r s) (y : ℝ) : F.absU t y ≤ C₀ * N s :=
    (h.U_le t (ht₀ t ht) y).1.trans
      (mul_le_mul_of_nonneg_left (h.N_mono (ht₀ t ht) hs₀ ht.2) hC.le)
  have hU₂ (t : ℝ) (ht : t ∈ Icc r s) (y : ℝ) :
      F.absU t y ^ 2 ≤ C₀ ^ 2 * N s ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by unfold Flow.absU; positivity) (hU t ht y) 2
  have hAK : K * (7 * C₀) ≤ A := by
    refine le_trans ?_ hA
    apply mul_le_mul_of_nonneg_left _ hK₀.le
    nlinarith
  have htrace (t : ℝ) (ht : t ∈ Icc r s) (y : ℝ) :
      |W.z t y - W.v t y| + |dy W.z t y| + |dy W.k t y| ≤ A * L := by
    have hg := gradient_bound h.solves (hI ht) hC.le hL₀.le (hsup t ht) y
    have hu := (hU₂ t ht y).trans
      (mul_le_mul_of_nonneg_left hmL (sq_nonneg C₀))
    refine (hw.trace t ht y).trans ?_
    calc
      _ ≤ K * ((5 * (C₀ + 1) + C₀ ^ 2 + 7 * C₀) * L) := by
        apply mul_le_mul_of_nonneg_left _ hK₀.le
        linarith [mul_pos hC hL₀]
      _ ≤ A * L := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hA hL₀.le
  have h₁ := h.R1 r hr s hs
  have h₂ := h.R2_int r hr s hs
  rw [← hδ] at h₁ h₂
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hX) hC.le)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hX hC.le)
  have hrate (a : ℝ) (ha : 0 ≤ a) (g : ℝ → ℝ → ℝ)
      (hg : ∀ t ∈ Icc r s, ∀ y, g t y ≤ K * fluidRate F a t y) :
      (∫⁻ p in Icc r s ×ˢ (univ : Set ℝ), ENNReal.ofReal (g p.1 p.2)) ≤
        ENNReal.ofReal (K * (a * (C₀ * (δ + L ^ 2)) + C₀ * L ^ 2)) := by
    refine le_trans ?_ ((rate_integral h.solves hs.1 hI ha hK₀.le).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
        with p hp
      exact ENNReal.ofReal_le_ofReal (hg p.1 hp.1 p.2)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₁' ha) h₂') hK₀.le)
  refine ⟨hw.smooth_z, hw.smooth_k, hw.cont_E, hw.cont_Q, hw.cont_f,
    ?_, htrace, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨A * L + (1 + R) * (C₀ * N s), ?_⟩
    intro t ht y
    have ht' := htrace t ht y
    have hv' := (hv t ht y).trans
      (mul_le_mul_of_nonneg_left (hU t ht y) (by positivity))
    have hz := abs_add_le (W.z t y - W.v t y) (W.v t y)
    rw [sub_add_cancel] at hz
    linarith [abs_nonneg (dy W.z t y), abs_nonneg (dy W.k t y)]
  · intro y
    refine (hv r ⟨le_rfl, hs.1⟩ y).trans ?_
    calc
      _ ≤ (1 + R) * (C₀ * N r) :=
        mul_le_mul_of_nonneg_left (h.U_le r hr y).1 (by positivity)
      _ ≤ A * L := by
        rw [← mul_assoc]
        exact mul_le_mul hAR hxL hx.le hA₀.le
  · intro t ht y
    refine (hw.quadratic t ht y).trans ?_
    have hc : K * C₀ ^ 2 ≤ A := by
      refine le_trans ?_ hA
      apply mul_le_mul_of_nonneg_left _ hK₀.le
      linarith
    calc
      _ ≤ K * (C₀ ^ 2 * N s ^ 2) :=
        mul_le_mul_of_nonneg_left (hU₂ t ht y) hK₀.le
      _ ≤ A * N s ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · refine (hrate (N s ^ 2) (sq_nonneg _) (fun t y => W.E t y ^ 2) hw.flux).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hml : N s ^ 2 * L ^ 2 ≤ L ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    calc
      _ ≤ K * (7 * C₀) * L ^ 2 := by
        rw [mul_assoc K]
        apply mul_le_mul_of_nonneg_left _ hK₀.le
        linarith only [mul_le_mul_of_nonneg_left hδm₂ hC.le,
          mul_le_mul_of_nonneg_left hml hC.le, mul_nonneg hC.le (sq_nonneg L)]
      _ ≤ A * L ^ 2 := mul_le_mul_of_nonneg_right hAK (sq_nonneg _)
  · intro t ht
    have hu := (fluid_squares h.solves (hI ht) 1).1
    have he := (fluid_squares h.solves (hI ht) 0).2
    have hi : Integrable
        (fun y => K * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2)) volume :=
      (hu.add he).const_mul K
    have hn : ∀ᵐ y : ℝ, 0 ≤ K * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2) :=
      ae_of_all _ (fun _ => by positivity)
    have hslice : sq (F.absDU 1) t + sq (F.absDR 0) t ≤ C₀ * L ^ 2 := by
      have hn₂ : 0 ≤ sq (F.absDU 2) t := integral_nonneg (fun _ => sq_nonneg _)
      linarith [hsup t ht]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (K * (F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2)) :=
        lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hw.source t ht y))
      _ = ENNReal.ofReal (K * (sq (F.absDU 1) t + sq (F.absDR 0) t)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
          integral_add hu he]
        rfl
      _ ≤ ENNReal.ofReal (A * N s * L) := by
        apply ENNReal.ofReal_le_ofReal
        have hL₂ : L ^ 2 ≤ 7 * N s * L := by
          nlinarith [mul_le_mul_of_nonneg_right hLm hL₀.le, mul_pos hm hL₀]
        calc
          _ ≤ K * (C₀ * L ^ 2) := mul_le_mul_of_nonneg_left hslice hK₀.le
          _ ≤ K * (C₀ * (7 * N s * L)) := by gcongr
          _ = K * (7 * C₀) * N s * L := by ring
          _ ≤ A * N s * L := by gcongr
  · have hsource : ∀ t ∈ Icc r s, ∀ y, |W.f t y| ≤ K * fluidRate F 1 t y := by
      intro t ht y
      refine (hw.source t ht y).trans (mul_le_mul_of_nonneg_left ?_ hK₀.le)
      unfold fluidRate
      linarith [sq_nonneg (F.absDU 2 t y), sq_nonneg (F.absDR 1 t y)]
    refine (hrate 1 zero_le_one (fun t y => |W.f t y|) hsource).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hm).2
    have hL₃ : L ≤ 3 := by linarith
    have hml : L ^ 2 * N s ≤ 3 * L := by
      nlinarith [mul_le_mul_of_nonneg_left hm₁ (sq_nonneg L)]
    calc
      _ = K * C₀ * (δ * N s + 2 * (L ^ 2 * N s)) := by ring
      _ ≤ K * C₀ * (7 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = K * (7 * C₀) * L := by ring
      _ ≤ A * L := mul_le_mul_of_nonneg_right hAK hL₀.le

set_option maxHeartbeats 1000000 in
/-- Pointwise Taylor estimates and the space-time costs of the corrected
fluxes. -/
lemma fluid_sizes (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ A > (0 : ℝ), ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ r ∈ Ico t₀ b, ∀ s ∈ Ico r b, N s ≤ η →
      ∀ δ : ℝ, δ = (∫ v in r..s, Δ v) → 0 ≤ δ → δ ≤ 1 →
      ∀ L : ℝ, L = supScale (N r) (N s) δ →
      XI t₀ N₀ N δ r s ≤ L ^ 2 → L ≤ 3 * N s →
      ∀ B : ℝ, (∀ t ∈ Icc r s, F.Y P t ≤ B) →
      ScalarSize (soundMode P F (Real.sqrt P.γ)) r s (N s) L A ∧
      ScalarSize (soundMode P F (-Real.sqrt P.γ)) r s (N s) L A ∧
      ScalarSize (entropyMode P F) r s (N s) L A ∧
      ScalarSize (shearMode P F.w₁ F.R₁) r s (N s) L A ∧
      ScalarSize (shearMode P F.w₂ F.R₂) r s (N s) L A ∧
      ScalarStart (soundMode P F (Real.sqrt P.γ)) r s B ∧
      ScalarStart (soundMode P F (-Real.sqrt P.γ)) r s B ∧
      (∀ t ∈ Icc r s, ∀ y, |F.p' t y| ≤ A *
        (|(soundMode P F (Real.sqrt P.γ)).v t y| +
         |(soundMode P F (-Real.sqrt P.γ)).v t y|)) := by
  obtain ⟨K, hK, η, hη, hctrl⟩ := coupled_controls P hC₀
  obtain ⟨R, hR, ε, hε, hj⟩ := soundJump_bounds P
  have hC : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let A := K * (5 * (C₀ + 1) + C₀ ^ 2 + 7 * C₀) + (1 + R) * C₀ + R
  have hA : 0 < A := by dsimp [A]; positivity
  have hAK : K * (5 * (C₀ + 1) + C₀ ^ 2 + 7 * C₀) ≤ A := by
    dsimp [A]
    linarith [show 0 < (1 + R) * C₀ by positivity]
  have hAR : (1 + R) * C₀ ≤ A := by
    dsimp [A]
    linarith [show 0 < K * (5 * (C₀ + 1) + C₀ ^ 2 + 7 * C₀) by positivity]
  have hRA : R ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨A, hA, min η (ε / C₀),
    ⟨lt_min hη.1 (by positivity), (min_le_left _ _).trans_lt hη.2⟩, ?_⟩
  intro t₀ b N₀ N Δ F h r hr s hs hsmall δ hδ hd hd₁ L hL hX hLm B hY
  have hs₀ : s ∈ Ico t₀ b := ⟨hr.1.trans hs.1, hs.2⟩
  have hm := h.N₀_pos.trans_le (h.N₀_le s hs₀)
  have hmη : N s ≤ η := hsmall.trans (min_le_left _ _)
  have hm₁ := hmη.trans hη.2.le
  have hmε : C₀ * N s ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 (hsmall.trans (min_le_right _ _))
  have hI : Icc r s ⊆ Ioo (t₀ - 1) b :=
    fun t ht => ⟨by linarith [hr.1, ht.1], ht.2.trans_lt hs.2⟩
  have ht₀ : ∀ t ∈ Icc r s, t ∈ Ico t₀ b :=
    fun t ht => ⟨hr.1.trans ht.1, ht.2.trans_lt hs.2⟩
  have hU : ∀ t ∈ Icc r s, ∀ y,
      F.absU t y ≤ C₀ * N s ∧ F.absDU 1 t y ≤ C₀ * N s := by
    intro t ht y
    have hle := mul_le_mul_of_nonneg_left (h.N_mono (ht₀ t ht) hs₀ ht.2) hC.le
    exact ⟨(h.U_le t (ht₀ t ht) y).1.trans hle,
      (h.U_le t (ht₀ t ht) y).2.trans hle⟩
  obtain ⟨hc, he⟩ := hctrl F _ h.solves r s (N s) hI hm hmη hU
    (fun t ht => h.src_le t (ht₀ t ht))
  have hγ : 0 ≤ P.γ := (zero_lt_one.trans P.one_lt_γ).le
  have hc₁ := hc (Real.sqrt P.γ) (Real.sq_sqrt hγ)
  have hc₂ := hc (-Real.sqrt P.γ) (by rw [neg_sq, Real.sq_sqrt hγ])
  have hjump (t : ℝ) (ht : t ∈ Icc r s) (y : ℝ) :
      |soundJump P (F.p t y)| ≤ R * |F.p' t y| ∧
      |F.p' t y| ≤ R * |soundJump P (F.p t y)| := by
    have hp : |F.p' t y| ≤ F.absU t y := by
      unfold Flow.absU
      linarith [abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y),
        abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
    exact hj (F.p t y) (hp.trans ((hU t ht y).1.trans hmε))
  have hdata (t : ℝ) (ht : t ∈ Icc r s) :=
    sound_slice h.solves (hI ht) hR (hjump t ht)
      (fun y => (hU t ht y).1) (hY t ht)
  have hdu (t y : ℝ) :
      |dy F.w₁ t y| ≤ F.absDU 1 t y ∧ |dy F.w₂ t y| ≤ F.absDU 1 t y := by
    change |dy F.w₁ t y| ≤ |dy F.p' t y| + |dy F.u t y| + |dy F.w₁ t y| +
        |dy F.w₂ t y| + |dy F.S t y| ∧
      |dy F.w₂ t y| ≤ |dy F.p' t y| + |dy F.u t y| + |dy F.w₁ t y| +
        |dy F.w₂ t y| + |dy F.S t y|
    constructor <;> linarith [abs_nonneg (dy F.p' t y), abs_nonneg (dy F.u t y),
      abs_nonneg (dy F.w₁ t y), abs_nonneg (dy F.w₂ t y), abs_nonneg (dy F.S t y)]
  have hdr (t y : ℝ) :
      |F.R₁ t y| ≤ F.absDR 0 t y ∧ |F.R₂ t y| ≤ F.absDR 0 t y := by
    change |F.R₁ t y| ≤ |F.Ru t y| + |F.R₁ t y| + |F.R₂ t y| + |F.RS t y| ∧
      |F.R₂ t y| ≤ |F.Ru t y| + |F.R₁ t y| + |F.R₂ t y| + |F.RS t y|
    constructor <;> linarith [abs_nonneg (F.Ru t y), abs_nonneg (F.R₁ t y),
      abs_nonneg (F.R₂ t y), abs_nonneg (F.RS t y)]
  have hw₁ := shear_control P h.solves.isOpen h.solves.tame_w₁ h.solves.tame_R₁
    (F := F) (M := N s) hI hK (fun t y => (hdu t y).1) (fun t y => (hdr t y).1)
  have hw₂ := shear_control P h.solves.isOpen h.solves.tame_w₂ h.solves.tame_R₂
    (F := F) (M := N s) hI hK (fun t y => (hdu t y).2) (fun t y => (hdr t y).2)
  have hmake : ∀ W : ScalarMode, FluxControl W F r s (N s) K →
      (∀ t ∈ Icc r s, ∀ y, |W.v t y| ≤ (1 + R) * F.absU t y) →
      ScalarSize W r s (N s) L A := by
    intro W hw hv
    exact size_of_control h hC₀ hr hs hm₁ hδ hd hd₁ hL hX hLm hK hR hAK hAR hw hv
  have hv (t y : ℝ) :
      |F.S t y| ≤ (1 + R) * F.absU t y ∧
      |F.w₁ t y| ≤ (1 + R) * F.absU t y ∧
      |F.w₂ t y| ≤ (1 + R) * F.absU t y := by
    have hn : 0 ≤ F.absU t y := by unfold Flow.absU; positivity
    have hle : F.absU t y ≤ (1 + R) * F.absU t y :=
      le_mul_of_one_le_left hn (by linarith)
    unfold Flow.absU at hle
    have hp := abs_nonneg (F.p' t y)
    have hu := abs_nonneg (F.u t y)
    have hw₁' := abs_nonneg (F.w₁ t y)
    have hw₂' := abs_nonneg (F.w₂ t y)
    have hS := abs_nonneg (F.S t y)
    unfold Flow.absU
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hmake _ hc₁ (fun t ht y => ((hdata t ht).1 y).1),
    hmake _ hc₂ (fun t ht y => ((hdata t ht).1 y).2.1),
    hmake _ he (fun t _ y => (hv t y).1),
    hmake _ hw₁ (fun t _ y => (hv t y).2.1),
    hmake _ hw₂ (fun t _ y => (hv t y).2.2),
    Or.inr (fun t ht => (hdata t ht).2.1),
    Or.inr (fun t ht => (hdata t ht).2.2), ?_⟩
  intro t ht y
  exact ((hdata t ht).1 y).2.2.trans
    (mul_le_mul_of_nonneg_right hRA (by positivity))

lemma recover_absU (P : FluidPar) (F : Flow) (t y : ℝ)
    {A H : ℝ} (hA : 0 ≤ A)
    (hp : |F.p' t y| ≤ A *
      (|(soundMode P F (Real.sqrt P.γ)).v t y| +
       |(soundMode P F (-Real.sqrt P.γ)).v t y|))
    (h₁ : |(soundMode P F (Real.sqrt P.γ)).v t y| ≤ H)
    (h₂ : |(soundMode P F (-Real.sqrt P.γ)).v t y| ≤ H)
    (h₃ : |F.S t y| ≤ H) (h₄ : |F.w₁ t y| ≤ H) (h₅ : |F.w₂ t y| ≤ H) :
    F.absU t y ≤ (2 * A + 4) * H := by
  have hsum : (soundMode P F (Real.sqrt P.γ)).v t y +
      (soundMode P F (-Real.sqrt P.γ)).v t y = 2 * F.u t y := by
    dsimp only [soundMode]
    ring
  have hu : |F.u t y| ≤ H := by
    have h := abs_add_le (soundMode P F (Real.sqrt P.γ) |>.v t y)
      (soundMode P F (-Real.sqrt P.γ) |>.v t y)
    rw [hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have hp' := hp.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA)
  unfold Flow.absU
  linarith

lemma fluid_supremum (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ D > (0 : ℝ), ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ r ∈ Ico t₀ b, ∀ s ∈ Ico r b, N s ≤ η →
      ∀ δ : ℝ, δ = (∫ v in r..s, Δ v) → 0 ≤ δ → δ ≤ 1 →
      ∀ B : ℝ, 0 ≤ B → (∀ t ∈ Icc r s, F.Y P t ≤ B) →
      ∀ a : ℝ, 0 < a → ∀ t ∈ Icc r s, ∀ y,
      F.absU t y ≤ D * supError (supScale (N r) (N s) δ) a (N s) B := by
  obtain ⟨A, hA, η, hη, hsize⟩ := fluid_sizes P hC₀
  let d₀ := min (soundDiff P) (min P.α P.μ₂)
  have hd₀ : 0 < d₀ :=
    lt_min (soundDiff_pos P) (lt_min P.α_pos P.μ₂_pos)
  obtain ⟨C, hC, htest⟩ := scalar_estimate hA hd₀
  refine ⟨(2 * A + 4) * C, by positivity, η, hη, ?_⟩
  intro t₀ b N₀ N Δ F h r hr s hs hsmall δ hδ hd hd₁ B hB hY a ha t ht y
  have hs₀ : s ∈ Ico t₀ b := ⟨hr.1.trans hs.1, hs.2⟩
  have hx : 0 < N r := h.N₀_pos.trans_le (h.N₀_le r hr)
  have hm : 0 < N s := h.N₀_pos.trans_le (h.N₀_le s hs₀)
  have hm₁ : N s ≤ 1 := hsmall.trans hη.2.le
  have hxm : N r ≤ N s := h.N_mono hr hs₀ hs.1
  let L := supScale (N r) (N s) δ
  have hL : 0 ≤ L := by
    dsimp [L, supScale]
    positivity
  have hX : XI t₀ N₀ N δ r s ≤ L ^ 2 :=
    XI_le_scale h.N₀_pos h.N₀_lt (h.N₀_le r hr) hm.le hd
  have hLm : L ≤ 3 * N s := scale_le hxm hm.le hm₁ hd hd₁
  obtain ⟨h₁, h₂, h₃, h₄, h₅, hi₁, hi₂, hp⟩ :=
    hsize t₀ b N₀ N Δ F h r hr s hs hsmall δ hδ hd hd₁ L rfl hX hLm B hY
  have hI : Icc r s ⊆ Ioo (t₀ - 1) b := by
    intro v hv
    exact ⟨by linarith [hr.1, hv.1], hv.2.trans_lt hs.2⟩
  have hγ : 0 ≤ P.γ := (zero_lt_one.trans P.one_lt_γ).le
  have hc₁ : Real.sqrt P.γ ^ 2 = P.γ := Real.sq_sqrt hγ
  have hc₂ : (-Real.sqrt P.γ) ^ 2 = P.γ := by rw [neg_sq, hc₁]
  have hdw : d₀ ≤ soundDiff P := min_le_left _ _
  have hds : d₀ ≤ P.α := (min_le_right _ _).trans (min_le_left _ _)
  have hdh : d₀ ≤ P.μ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hv₁ := htest (soundMode P F (Real.sqrt P.γ)) r s (N s) L B a
    hdw hm hm₁ hL hB ha (sound_balance h.solves hI hc₁) h₁ hi₁ t ht y
  have hv₂ := htest (soundMode P F (-Real.sqrt P.γ)) r s (N s) L B a
    hdw hm hm₁ hL hB ha (sound_balance h.solves hI hc₂) h₂ hi₂ t ht y
  have hv₃ := htest (entropyMode P F) r s (N s) L B a
    hds hm hm₁ hL hB ha (entropy_balance h.solves hI) h₃
    (Or.inl (fun _ _ _ => rfl)) t ht y
  have hv₄ := htest (shearMode P F.w₁ F.R₁) r s (N s) L B a
    hdh hm hm₁ hL hB ha
    (shear_balance P h.solves.isOpen h.solves.tame_w₁ h.solves.tame_R₁
      h.solves.eq_w₁ hI) h₄ (Or.inl (fun _ _ _ => rfl)) t ht y
  have hv₅ := htest (shearMode P F.w₂ F.R₂) r s (N s) L B a
    hdh hm hm₁ hL hB ha
    (shear_balance P h.solves.isOpen h.solves.tame_w₂ h.solves.tame_R₂
      h.solves.eq_w₂ hI) h₅ (Or.inl (fun _ _ _ => rfl)) t ht y
  rw [mul_assoc]
  exact recover_absU P F t y hA.le (hp t ht y) hv₁ hv₂ hv₃ hv₄ hv₅

lemma power_conclusion {K a x m B : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hx : 0 ≤ x) (hm : 0 < m) (hB : 0 ≤ B)
    (h : m ≤ 2 * K * (x + B / (a ^ 20 * m ^ 18))) :
    m ^ 19 ≤ ((4 * K) ^ 19 + 4 * K / a ^ 20) * (x ^ 19 + B) := by
  have hc₁ : 0 ≤ (4 * K) ^ 19 := by positivity
  have hc₂ : 0 ≤ 4 * K / a ^ 20 := by positivity
  by_cases hsmall : m ≤ 4 * K * x
  · calc
      m ^ 19 ≤ (4 * K * x) ^ 19 := by gcongr
      _ = (4 * K) ^ 19 * x ^ 19 := mul_pow _ _ _
      _ ≤ ((4 * K) ^ 19 + 4 * K / a ^ 20) * (x ^ 19 + B) :=
        mul_le_mul (le_add_of_nonneg_right hc₂) (le_add_of_nonneg_right hB)
          (by positivity) (by positivity)
  · have hbig : m ≤ 4 * K * (B / (a ^ 20 * m ^ 18)) := by
      linarith
    rw [← mul_div_assoc] at hbig
    have hmul := (le_div_iff₀ (by positivity : 0 < a ^ 20 * m ^ 18)).1 hbig
    have hpow : m ^ 19 ≤ 4 * K / a ^ 20 * B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a ^ 20)]
      calc
        m ^ 19 * a ^ 20 = m * (a ^ 20 * m ^ 18) := by ring
        _ ≤ 4 * K * B := hmul
    exact hpow.trans
      (mul_le_mul (le_add_of_nonneg_left hc₁)
        (le_add_of_nonneg_left (by positivity : 0 ≤ x ^ 19)) hB (by positivity))

lemma absorption {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ),
      ∀ x m δ B : ℝ, 0 ≤ x → 0 < m → m ≤ κ → 0 ≤ δ → δ ≤ κ → 0 ≤ B →
      m ≤ K * supError (supScale x m δ) a m B →
      m ^ 19 ≤ C * (x ^ 19 + B) := by
  let a := 1 / (4 * (K + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by
    dsimp [a]
    apply (div_lt_one (by positivity : 0 < 4 * (K + 1))).2
    linarith
  have hKa : 4 * (K + 1) * a = 1 := by
    dsimp [a]
    field_simp
  let κ := (a / 2) ^ 2
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [κ]
      positivity
    · dsimp [κ]
      nlinarith
  refine ⟨(4 * K) ^ 19 + 4 * K / a ^ 20, by positivity, κ, hκ, a, ha, ?_⟩
  intro x m δ B hx hm hmκ hδ hδκ hB h
  have hs : δ ^ (1 / 2 : ℝ) ≤ a / 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hδκ⟩
  have hm' : m ≤ a / 2 := by
    refine hmκ.trans ?_
    dsimp [κ]
    nlinarith
  have hcoeff : K * (δ ^ (1 / 2 : ℝ) + m + a) ≤ 1 / 2 := by
    calc
      K * (δ ^ (1 / 2 : ℝ) + m + a) ≤ K * (2 * a) :=
        mul_le_mul_of_nonneg_left (by linarith) hK.le
      _ ≤ 1 / 2 := by nlinarith
  have herr := mul_le_mul_of_nonneg_right hcoeff hm.le
  have hlinear : m ≤ 2 * K * (x + B / (a ^ 20 * m ^ 18)) := by
    unfold supError supScale at h
    linarith only [h, herr]
  exact power_conclusion hK ha hx hm hB hlinear

lemma Y_nonneg (P : FluidPar) (F : Flow) (t : ℝ) : 0 ≤ F.Y P t := by
  unfold Flow.Y
  apply integral_nonneg
  intro y
  positivity

end SupWork

open SupWork

/-- **Lemma 5.9:** the supremum is controlled by its value at the beginning and by `Y`. -/
theorem sup_by_Y (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, N t₂ ≤ κ →
        ∫ s in t₁..t₂, Δ s ≤ κ → ∀ B : ℝ, (∀ t ∈ Icc t₁ t₂, F.Y P t ≤ B) → N t₂ ^ 19 ≤ C * (N t₁ ^ 19 + B) := by
  obtain ⟨D, hD, η, hη, hsup⟩ := fluid_supremum P hC₀
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hK : 0 < C₀ * (1 + D) := by positivity
  obtain ⟨C, hC, κ, hκ, a, ha, habs⟩ := absorption hK
  refine ⟨C, hC, min η κ, ⟨lt_min hη.1 hκ.1,
    (min_le_left _ _).trans_lt hη.2⟩, ?_⟩
  intro t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ hN hd B hY
  let δ := ∫ s in t₁..t₂, Δ s
  have hδ : 0 ≤ δ :=
    intervalIntegral.integral_nonneg ht₂.1 (fun s _ => h.Δ_nonneg s)
  have hδκ : δ ≤ κ := hd.trans (min_le_right _ _)
  have hδ₁ : δ ≤ 1 := hδκ.trans hκ.2.le
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have hx : 0 < N t₁ := h.N₀_pos.trans_le (h.N₀_le t₁ ht₁)
  have hm : 0 < N t₂ := h.N₀_pos.trans_le (h.N₀_le t₂ ht₂')
  have hB : 0 ≤ B := (Y_nonneg P F t₁).trans (hY t₁ ⟨le_rfl, ht₂.1⟩)
  have hNη : N t₂ ≤ η := hN.trans (min_le_left _ _)
  have hNκ : N t₂ ≤ κ := hN.trans (min_le_right _ _)
  let L := supScale (N t₁) (N t₂) δ
  let E := supError L a (N t₂) B
  have hpoint : ∀ t ∈ Icc t₁ t₂, ∀ y, F.absU t y ≤ D * E :=
    hsup t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ hNη δ rfl hδ hδ₁ B hB hY a ha
  have hr : N t₂ ≤ C₀ * (N t₁ + D * E) +
      C₀ * (δ ^ (1 / 2 : ℝ) + N t₂) * N t₂ :=
    h.R4 t₁ ht₁ t₂ ht₂ (D * E) hpoint
  have hLE : L ≤ E := by
    dsimp [E, supError]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ a * N t₂)).trans
      (le_add_of_nonneg_right (by positivity))
  have hfinal : N t₂ ≤ C₀ * (1 + D) * E := by
    calc
      N t₂ ≤ C₀ * (N t₁ + D * E) +
          C₀ * (δ ^ (1 / 2 : ℝ) + N t₂) * N t₂ := hr
      _ = C₀ * (L + D * E) := by dsimp [L, supScale]; ring
      _ ≤ C₀ * (E + D * E) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hLE _) hC₀'.le
      _ = C₀ * (1 + D) * E := by ring
  exact habs (N t₁) (N t₂) δ B hx.le hm hNκ hδ hδκ hB hfinal

end DiffusionWaves
