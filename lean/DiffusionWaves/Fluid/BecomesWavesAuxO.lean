-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxN

public import DiffusionWaves.Fluid.BackExists

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- The bounds of `|∂_y ψ|` for one diffusion. -/
def bwWt (D κ N A : ℝ) : Prop :=
  ∀ ε ∈ Ioo (0 : ℝ) (1 / 8), ∀ (t b bs y₀ : ℝ)
      (β ψ : ℝ → ℝ → ℝ), b ∈ Icc (t - ε⁻¹) t →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β)
        (Icc (t - 1 * ε ^ (-2 : ℝ) / 4) b ×ˢ (univ : Set ℝ)) →
      (∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) b, ∀ y, |β s y| ≤ κ) →
      BackDensity D bs (t - 1 * ε ^ (-2 : ℝ) / 4) b y₀ β ψ →
      ∫ s in (t - 1 * ε ^ (-2 : ℝ) / 4)..b, ∫ y, ψ s y * β s y ^ 2 ≤ A →
      (∃ u ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8),
        (∫⁻ y, ENNReal.ofReal |dy ψ u y|) ≤ ENNReal.ofReal (N * ε)) ∧
      (∫⁻ s in Icc (t - 1 * ε ^ (-2 : ℝ) / 4) b, ∫⁻ y, ENNReal.ofReal |dy ψ s y|) ≤
        ENNReal.ofReal (N * ε⁻¹)

lemma bwWt_mono {D κ κ' N A : ℝ} (h : bwWt D κ N A) (hκ : κ' ≤ κ) : bwWt D κ' N A :=
  fun ε hε t b bs y₀ β ψ hb hβ hβκ => h ε hε t b bs y₀ β ψ hb hβ
    (fun s hs y => (hβκ s hs y).trans hκ)

lemma bwSm_mono {D κ κ' r ε A : ℝ} (h : bwSm D κ A r ε) (hκ : κ' ≤ κ) : bwSm D κ' A r ε :=
  fun t a ha b hb bs y₀ β ψ q hβ hβκ => h t a ha b hb bs y₀ β ψ q hβ
    (fun s hs y => (hβκ s hs y).trans hκ)

/-- The times of a window. -/
lemma bwTimes {ε t b : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 8)) (hb : b ∈ Icc (t - ε⁻¹) t) :
    0 < 1 * ε ^ (-2 : ℝ) ∧ t - 1 * ε ^ (-2 : ℝ) / 8 < b ∧
      ∀ u ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8), (b - u) * ε ^ 2 ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := qsTime le_rfl hε.1 hε.2 hb
  refine ⟨h₁, h₂, ?_⟩
  intro u hu
  have hε₀ := hε.1
  have hp : ε ^ (-2 : ℝ) * ε ^ 2 = 1 := by
    rw [Real.rpow_neg hε₀.le, Real.rpow_two]
    exact inv_mul_cancel₀ (by positivity)
  have h₃ : b - u ≤ ε ^ (-2 : ℝ) := by
    have : 0 < ε ^ (-2 : ℝ) := by positivity
    linarith [hu.1, hb.2]
  exact (mul_le_mul_of_nonneg_right h₃ (sq_nonneg ε)).trans hp.le

lemma bwZero_back {D a b : ℝ} (hD : 0 < D) (hab : a < b) (y₀ : ℝ) :
    ∃ ψ, BackDensity D 0 a b y₀ (fun _ _ => 0) ψ := by
  have h₁ : dy (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
    funext s y
    simp [dy]
  have h₂ : dt (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
    funext s y
    simp [dt]
  refine exists_backDensity hD hab isOpen_univ (subset_univ _) contDiffOn_const ?_
  intro m j
  refine ⟨0, fun s _ y => ?_⟩
  rw [Function.iterate_fixed h₁ j, Function.iterate_fixed h₂ m]
  simp

/-- The bound for a slow wave `v` at the last time. -/
lemma bwSlowRun {P : FluidPar} {F : Flow} {Jst v z g φ : ℝ → ℝ → ℝ}
    {C T Tq ε t b y₀ D A κ N δ L G E x₀ : ℝ} (hC : 1 ≤ C) (hε : ε ∈ Ioo (0 : ℝ) (1 / 8))
    (hF : LateFlow P C T F Jst) (hQ : QuietFlow P C Tq 1 ε t F)
    (hTl : T ≤ t - 1 * ε ^ (-2 : ℝ) / 2) (hb : b ∈ Icc (t - ε⁻¹) t) (hA : 6 * C ≤ A)
    (hδ : 0 < δ) (hεδ : ε ≤ δ) (hD : 0 < D) (hκ : 0 < κ) (hN : 1 ≤ N) (hL : 1 ≤ L) (hG : 1 ≤ G)
    (hE : 1 ≤ E) (hw : bwWt D κ N A) (hsm : bwSm D κ A δ ε)
    (hcross : ∀ a ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8), ∀ ψ,
      BackDensity D 0 a b y₀ (fun _ _ => 0) ψ →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤ ENNReal.ofReal (δ * ε))
    (ev : ∀ a b, T ≤ a → qsExpr T a b v) (eg : ∀ a b, T ≤ a → qsExpr T a b g)
    (eφ : ∀ a b, T ≤ a → qsExpr T a b φ)
    (heq : ∀ s ≥ T, ∀ y, dt v s y - D * dy (dy v) s y = g s y + dy φ s y)
    (hgB : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, |g s y| ≤ |F.src s y|)
    (hφB : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y,
      |φ s y| ≤ L * (|qsQ F ε s y| + |F.absDR 1 s y|))
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry z)
      (Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t ×ˢ (univ : Set ℝ)))
    (hz₀ : ∃ Mz, ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, |z s y| ≤ Mz)
    (hz₁ : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, |dy z s y| ≤ G * ε ^ 2)
    (hzeq : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, dt z s y = D * dy (dy z) s y)
    (hprim : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ x y,
      |∫ r in x..y, (v s r - z s r)| ≤ 2 * δ)
    (hfin : ∀ y, |v b y - x₀| ≤ E * (δ * ε) * (1 + |y - y₀|)) :
    |x₀ - z b y₀| ≤ (4 * (E + G) + (1 + 2 * L) + 2 * N) * (δ * ε) := by
  have hε₀ := hε.1
  have hε₁ : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨hH, hdb, _⟩ := bwTimes hε hb
  have ha₀ : t - 1 * ε ^ (-2 : ℝ) / 4 < b := by linarith
  have hβ₀ (a : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun _ _ : ℝ => (0 : ℝ)))
      (Icc a b ×ˢ (univ : Set ℝ)) := contDiffOn_const
  have hen (a : ℝ) (ψ : ℝ → ℝ → ℝ) :
      (∫ s in a..b, ∫ y, ψ s y * (fun _ _ : ℝ => (0 : ℝ)) s y ^ 2) ≤ A := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, integral_zero,
      intervalIntegral.integral_zero]
    linarith
  obtain ⟨ψ, hψ⟩ := bwZero_back hD ha₀ y₀
  obtain ⟨⟨u, hu, hψN⟩, _⟩ := hw ε hε t b 0 y₀ _ ψ hb (hβ₀ _)
    (fun s _ y => by simpa using hκ.le) hψ (hen _ ψ)
  have hub : u < b := lt_of_le_of_lt hu.2 hdb
  have hψ' := qsRestrict hψ hu.1
  have hlu : t - 1 * ε ^ (-2 : ℝ) / 2 ≤ u := by linarith [hu.1]
  have hTu := hTl.trans hlu
  have hsub : Icc u b ⊆ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t := Icc_subset_Icc hlu hb.2
  have hsub' : Icc u b ×ˢ (univ : Set ℝ) ⊆
      Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t ×ˢ (univ : Set ℝ) := Set.prod_mono hsub (Subset.refl _)
  have hsubT : Icc u b ×ˢ (univ : Set ℝ) ⊆ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    Set.prod_mono (qsTimeSub hTu) (Subset.refl _)
  obtain ⟨_, p₇⟩ := bwPaidN hC hε₀ hε₁ hF hQ hTl hu hb hub hA hδ.le (hβ₀ u)
    (fun s _ y => by simpa using hκ.le) hψ' (hen _ ψ) hsm
  have cv := (ev u b hTu).smooth.mono hsubT
  have cg := ((eg u b hTu).smooth.mono hsubT).continuousOn
  have cφ := ((eφ u b hTu).smooth.mono hsubT).continuousOn
  have cφ' := ((eφ u b hTu).step.2.smooth.mono hsubT).continuousOn
  have cz := hz.mono hsub'
  have csrc : qsCont u b F.src := (qsTameSmooth hTu hF.solves.tame_src).continuousOn
  have hδε : 0 < δ * ε := mul_pos hδ hε₀
  have hε₂ : ε ^ 2 ≤ δ * ε := by nlinarith
  have hsrc : qsPaid u b (fun s y => ψ s y * |F.src s y|) (δ * ε) :=
    qsPaid.of_bound hub.le hδε.le (hψ'.smooth.continuousOn.mul csrc.abs) (hcross u hu ψ hψ')
  have hpaid : qsPaid u b (fun s y => ψ s y * |g s y| + |dy ψ s y| * |φ s y|)
      ((1 + 2 * L) * (δ * ε)) := by
    refine (hsrc.add (p₇.scale (by linarith : 0 ≤ L))).mono ?_ (le_of_eq (by ring))
    intro s hs y
    have h₁ := mul_le_mul_of_nonneg_left (hgB s (hsub hs) y) (hψ'.pos s hs y).le
    have h₂ := mul_le_mul_of_nonneg_left (hφB s (hsub hs) y) (abs_nonneg (dy ψ s y))
    refine (add_le_add h₁ h₂).trans (le_of_eq (by ring))
  let Z := fun s y => v s y - z s y
  have cZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (Icc u b ×ˢ (univ : Set ℝ)) := cv.sub cz
  have hyZ (s : ℝ) (hs : s ∈ Icc u b) : dy Z s = fun y => dy v s y - dy z s y := by
    funext y
    exact ((qsClosedDy hub cv hs y).sub (qsClosedDy hub cz hs y)).deriv
  have heq' (s : ℝ) (hs : s ∈ Ioo u b) (y : ℝ) :
      dt Z s y + (0 + (fun _ _ : ℝ => (0 : ℝ)) s y) * dy Z s y - D * dy (dy Z) s y =
        g s y + dy φ s y := by
    have hs' : s ∈ Icc u b := ⟨hs.1.le, hs.2.le⟩
    have h₁ : dt Z s y = dt v s y - dt z s y :=
      ((qsInteriorDt hub cv hs y).sub (qsInteriorDt hub cz hs y)).deriv
    have h₂ : dy (dy Z) s y = dy (dy v) s y - dy (dy z) s y := by
      change deriv (dy Z s) y = _
      rw [hyZ s hs']
      exact ((qsClosedDy hub (qsDySmooth hub cv) hs' y).sub
        (qsClosedDy hub (qsDySmooth hub cz) hs' y)).deriv
    have h₃ := heq s (hTu.trans hs'.1) y
    have h₄ := hzeq s (hsub hs') y
    rw [h₁, h₂]
    simp only [add_zero, zero_mul]
    linear_combination h₃ - h₄
  obtain ⟨mv, hmv⟩ := (ev u b hTu).bound hTu hub
  obtain ⟨mv', hmv'⟩ := (ev u b hTu).step.2.bound hTu hub
  obtain ⟨mφ, hmφ⟩ := (eφ u b hTu).bound hTu hub
  obtain ⟨mz, hmz⟩ := hz₀
  have hbd : ∃ M, ∀ s ∈ Icc u b, ∀ y, |(fun _ _ : ℝ => (0 : ℝ)) s y| ≤ M ∧ |Z s y| ≤ M ∧
      |dy Z s y| ≤ M ∧ |φ s y| ≤ M := by
    refine ⟨max 0 (max (mv + mz) (max (mv' + G * ε ^ 2) mφ)), ?_⟩
    intro s hs y
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact (qsAbsSub (hmv s hs y) (hmz s (hsub hs) y)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hyZ s hs]
      exact (qsAbsSub (hmv' s hs y) (hz₁ s (hsub hs) y)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hmφ s hs y).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hui : u ∈ Icc u b := ⟨le_rfl, hub.le⟩
  have hbi : b ∈ Icc u b := ⟨hub.le, le_rfl⟩
  have hG₀ : 0 < G := by linarith
  have he₂ (y : ℝ) : |Z b y - (x₀ - z b y₀)| ≤ ((E + G) * (δ * ε)) * (1 + |y - y₀|) := by
    have h₁ : Z b y - (x₀ - z b y₀) = (v b y - x₀) - (z b y - z b y₀) := by
      unfold Z
      ring
    rw [h₁]
    have h₂ : |z b y - z b y₀| ≤ G * ε ^ 2 * |y - y₀| := by
      have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (qsClosedDy hub cz hbi x).hasDerivWithinAt)
        (fun x _ => by rw [Real.norm_eq_abs]; exact hz₁ b (hsub hbi) x)
        (mem_univ y₀) (mem_univ y)
      simpa only [Real.norm_eq_abs] using h
    refine (qsAbsSub (hfin y) h₂).trans ?_
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₂ hG₀.le)
      (abs_nonneg (y - y₀))
    have h₆ : 0 ≤ G * (δ * ε) := by positivity
    linarith
  have h := bwCore hub hψ' (hβ₀ u) cZ cg cφ cφ'
    (fun s hs y => (qsOpenDeriv (eφ u b hTu).smooth (qsTimeSub hTu hs) y).2) hbd heq' hpaid
    (by positivity : 0 ≤ 2 * δ) (by positivity : 0 ≤ N * ε) (qsSlice cZ.continuousOn hui)
    (hprim u (hsub hui)) hψN (e₁ := 0) (fun y => by simp) (by positivity) he₂
  refine h.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 800000 in
/-- The bound for the sound wave at the last time. -/
lemma bwSoundRun (P : FluidPar) {F : Flow} {Jst z : ℝ → ℝ → ℝ}
    {C T Tq ε t b y₀ A S K B κ N δ L G T₀ : ℝ} (hC : 1 ≤ C) (hε : ε ∈ Ioo (0 : ℝ) (1 / 8))
    (hF : LateFlow P C T F Jst) (hQ : QuietFlow P C Tq 1 ε t F)
    (hTl : T ≤ t - 1 * ε ^ (-2 : ℝ) / 2) (hb : b ∈ Icc (t - ε⁻¹) t) (hA : 6 * C ≤ A)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hεδ : ε ≤ δ ^ 2) (hB : 1 ≤ B)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hG : 1 ≤ G) (hw : bwWt P.D κ N A) (hsm : bwSm P.D κ A δ ε)
    (hK : 1 ≤ K) (hS : 1 ≤ S) (hSK : S * K ≤ A) (hT₀ : T₀ ≤ T)
    (hKz : ∀ s ≥ T, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K)
    (hsq : ∀ K ≥ (1 : ℝ), ∀ (T t y₀ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ),
      T₀ ≤ T → LateFlow P C T F Jst → T < t →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      (β = fun _ _ => 0) ∨ β = F.betaW P →
      BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ →
      (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
        (ψ s y * (F.absU s y ^ 2 + β s y ^ 2))) ≤ ENNReal.ofReal (S * K))
    (hcross : ∀ a ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8), ∀ ψ,
      BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ →
      ∫ s in a..b, ∫ y, ψ s y * F.betaW P s y ^ 2 ≤ A →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * dy (F.St P) s y ^ 2)) ≤
        ENNReal.ofReal ((B + δ) * ε ^ 2) ∧
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤
        ENNReal.ofReal (δ * ε) ∧
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤ ENNReal.ofReal (δ * ε))
    (hzero : ∀ a ≥ T, b > a → ∀ ψ : ℝ → ℝ → ℝ,
      (∀ s ∈ Icc a b, ∀ y, |F.betaW P s y| ≤ κ) →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.betaW P)) (Icc a b ×ˢ univ) →
      BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal
        (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤
          ENNReal.ofReal (δ ^ 2))
    (hpt : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, bwPoint P F L κ ε s)
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry z)
      (Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t ×ˢ (univ : Set ℝ)))
    (hz₀ : ∃ Mz, ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, |z s y| ≤ Mz)
    (hz₁ : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, |dy z s y| ≤ G * ε ^ 2)
    (hz₂ : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, |dy (dy z) s y| ≤ G * ε ^ 3)
    (hzeq : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ y, dt z s y + Real.sqrt P.γ * dy z s y +
      (P.γ + 1) / 4 * (z s y * dy z s y) = P.D * dy (dy z) s y)
    (hprim : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ x y,
      |∫ v in x..y, (F.z P 0 s v - z s v)| ≤ 2 * δ) :
    |F.rp P b y₀ - z b y₀| ≤ (4 * (L + G) +
      ((4 * L + G * (L * (2 + (P.γ + 1) / 4) + 3 * ((P.γ + 1) / 4))) * (A + 2 * B + 11) +
        (2 * L + 2 * ((P.γ + 1) / 4) * G * N)) + (2 * N + L * (1 + C ^ 2))) * (δ * ε) := by
  have hε₀ := hε.1
  have hε₁ : ε ≤ 1 := by linarith [hε.2]
  obtain ⟨hH, hdb, hlen⟩ := bwTimes hε hb
  have ha₀ : t - 1 * ε ^ (-2 : ℝ) / 4 < b := by linarith
  have hTa : T ≤ t - 1 * ε ^ (-2 : ℝ) / 4 := by linarith
  have cβ (a : ℝ) (ha : T ≤ a) (hab : a < b) : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (F.betaW P)) (Icc a b ×ˢ (univ : Set ℝ)) :=
    (qsSpeed P hF ha hab).1.mono (Set.prod_mono (qsTimeSub ha) (Subset.refl _))
  obtain ⟨ψ, hψ⟩ := qsDensity P hF hTa ha₀ y₀
  have hen₀ := (qsSquare hK hS hT₀ hTa hF ha₀ hKz hψ hsq).2.trans hSK
  obtain ⟨⟨u, hu, hψN⟩, hψT⟩ := hw ε hε t b _ y₀ _ ψ hb (cβ _ hTa ha₀)
    (fun s hs y => (hpt s ⟨by linarith [hs.1], hs.2.trans hb.2⟩).beta y) hψ hen₀
  have hub : u < b := lt_of_le_of_lt hu.2 hdb
  have hψ' := qsRestrict hψ hu.1
  have hlu : t - 1 * ε ^ (-2 : ℝ) / 2 ≤ u := by linarith [hu.1]
  have hTu := hTl.trans hlu
  have hsub : Icc u b ⊆ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t := Icc_subset_Icc hlu hb.2
  have hsub' : Icc u b ×ˢ (univ : Set ℝ) ⊆
      Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t ×ˢ (univ : Set ℝ) := Set.prod_mono hsub (Subset.refl _)
  obtain ⟨hU₂, hen'⟩ := qsSquare hK hS hT₀ hTu hF hub hKz hψ' hsq
  have hen := hen'.trans hSK
  have hκβ : ∀ s ∈ Icc u b, ∀ y, |F.betaW P s y| ≤ κ := fun s hs y => (hpt s (hsub hs)).beta y
  obtain ⟨p₆, p₇⟩ := bwPaidN hC hε₀ hε₁ hF hQ hTl hu hb hub hA hδ.le (cβ u hTu hub) hκβ hψ' hen hsm
  obtain ⟨c₃, c₄, c₅⟩ := hcross u hu ψ hψ' hen
  have c₂ := hzero u hTu hub ψ hκβ (cβ u hTu hub) hψ'
  have hreg : qsRegular P F ε u b ψ := qsRegularity P hF hTu hub hψ'
  have cψ : qsCont u b ψ := hψ'.smooth.continuousOn
  have cS : qsCont u b F.S := (qsTameSmooth hTu hF.solves.tame_S).continuousOn
  have hsubT : Icc u b ×ˢ (univ : Set ℝ) ⊆ Ioi (T - 1) ×ˢ (univ : Set ℝ) :=
    Set.prod_mono (qsTimeSub hTu) (Subset.refl _)
  have crm : qsCont u b (F.rm P) := by
    have hu' : qsExpr T u b F.u := .jet hF.solves.tame_u 0 0
    have hp := (qsPressureExpr (b := b) hF hTu).2 ((P.γ - 1) / (2 * P.γ))
    have h := hu'.sub ((qsExpr.const (2 * Real.sqrt P.γ / (P.γ - 1))).mul (hp.sub (.const 1)))
    exact (h.smooth.mono hsubT).continuousOn
  have hδε : 0 < δ * ε := mul_pos hδ hε₀
  have hA₀ : 0 ≤ A := by linarith
  have p₁ : qsPaid u b (fun s y => ψ s y * F.absU s y ^ 2) A :=
    qsPaid.of_bound hub.le hA₀ (cψ.mul (hreg.u.pow 2))
      (hU₂.trans (ENNReal.ofReal_le_ofReal hSK))
  have p₂ : qsPaid u b (fun s y => ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2)) (δ ^ 2) := by
    refine qsPaid.of_bound hub.le (sq_nonneg δ) (cψ.mul ((crm.pow 2).add (cS.pow 2))) ?_
    refine le_trans ?_ c₂
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    apply mul_le_mul_of_nonneg_left _ (hψ'.pos s hs y).le
    linarith [sq_nonneg (F.w₁ s y), sq_nonneg (F.w₂ s y)]
  have p₃ : qsPaid u b (fun s y => ψ s y * dy (F.St P) s y ^ 2) ((B + δ) * ε ^ 2) :=
    qsPaid.of_bound hub.le (by positivity) (cψ.mul (hreg.st.pow 2)) c₃
  have p₄ : qsPaid u b (fun s y => ψ s y * F.absDU 1 s y ^ 2) (δ * ε) :=
    qsPaid.of_bound hub.le hδε.le (cψ.mul (hreg.du.pow 2)) c₄
  have p₅ : qsPaid u b (fun s y => ψ s y * |F.src s y|) (δ * ε) :=
    qsPaid.of_bound hub.le hδε.le (cψ.mul hreg.src.abs) c₅
  have hψT' : qsPaid u b (fun s y => |dy ψ s y|) (N * ε⁻¹) := by
    refine qsPaid.of_bound hub.le (by positivity) hreg.dψ.abs ?_
    exact (lintegral_mono_set (Icc_subset_Icc_left hu.1)).trans hψT
  obtain ⟨mz, hmz⟩ := hz₀
  exact bwSoundCore P hF hTu hub hε₀ hδ hδ₁ hεδ hL hC (by linarith) hB hN hG
    (fun s hs => hpt s (hsub hs)) (fun s hs y => (hQ.size s (hsub hs) y).1) hψ' hψN hψT'
    (hlen u hu) p₁ p₂ p₃ p₄ p₅ p₆ p₇ (hz.mono hsub')
    ⟨mz, fun s hs y => hmz s (hsub hs) y⟩ (fun s hs y => hz₁ s (hsub hs) y)
    (fun s hs y => hz₂ s (hsub hs) y) (fun s hs y => hzeq s (hsub hs) y)
    (fun s hs x y => hprim s (hsub hs) x y)

end

end BecomesWavesAux

end DiffusionWaves
