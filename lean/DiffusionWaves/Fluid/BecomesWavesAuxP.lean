-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.BecomesWavesAuxO

public import DiffusionWaves.Fluid.BecomesWavesAuxW

public import DiffusionWaves.Fluid.PrimitivesConverge

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology ENNReal

namespace BecomesWavesAux

noncomputable section

/-- The times of the window are of the order `t`, so the scale of the waves is at most `2 ε`. -/
lemma bwScaleBound {C t s ε : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (hε : ε = C * t ^ (-(1 / 2) : ℝ))
    (hs : t - 1 * ε ^ (-2 : ℝ) / 2 ≤ s) : 0 < s ∧ waveScale s ≤ 2 * ε := by
  have hC₀ : 0 < C := by linarith
  have hr := waveScale_pos ht
  have he : ε = C * waveScale t := by rw [hε, waveScale_eq ht]
  have he₀ : 0 < ε := by rw [he]; positivity
  have h₁ : ε ^ (-2 : ℝ) ≤ t := by
    rw [Real.rpow_neg he₀.le, Real.rpow_two, he, mul_pow, waveScale_sq ht, mul_inv, inv_inv]
    have h : (C ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC)
    exact mul_le_of_le_one_left ht.le h
  have hs₂ : t / 2 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  refine ⟨hs₀, ?_⟩
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs₀
  have hq' : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h₂ : Real.sqrt t ≤ 2 * Real.sqrt s := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hs₀.le]
    linarith
  have h₃ : waveScale s ≤ 2 * waveScale t := by
    unfold waveScale
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hq hq']
    linarith
  refine h₃.trans ?_
  rw [he]
  nlinarith

/-- The bounds of a wave in the window. -/
lemma bwStarWindow {z : ℝ → ℝ → ℝ} {G₀ G l t ε : ℝ} (hG₀ : 1 ≤ G₀) (hG : 8 * G₀ ≤ G) (hε : 0 < ε)
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry z) (Ioi 0 ×ˢ (univ : Set ℝ)))
    (hz : ∀ s > (0 : ℝ), ∀ x, |z s x| ≤ G₀ * waveScale s ∧ |dy z s x| ≤ G₀ * waveScale s ^ 2 ∧
      |dy (dy z) s x| ≤ G₀ * waveScale s ^ 3)
    (hs : ∀ s ∈ Icc l t, 0 < s ∧ waveScale s ≤ 2 * ε) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry z) (Icc l t ×ˢ (univ : Set ℝ)) ∧
    (∃ Mz, ∀ s ∈ Icc l t, ∀ y, |z s y| ≤ Mz) ∧
    (∀ s ∈ Icc l t, ∀ y, |dy z s y| ≤ G * ε ^ 2) ∧
    (∀ s ∈ Icc l t, ∀ y, |dy (dy z) s y| ≤ G * ε ^ 3) := by
  have hG₀' : 0 ≤ G₀ := by linarith
  refine ⟨hc.mono (Set.prod_mono (fun s hs' => (hs s hs').1) (Subset.refl _)),
    ⟨G₀ * (2 * ε), ?_⟩, ?_, ?_⟩
  · intro s hs' y
    exact ((hz s (hs s hs').1 y).1).trans (mul_le_mul_of_nonneg_left (hs s hs').2 hG₀')
  · intro s hs' y
    have h := pow_le_pow_left₀ (waveScale_pos (hs s hs').1).le (hs s hs').2 2
    refine ((hz s (hs s hs').1 y).2.1).trans ((mul_le_mul_of_nonneg_left h hG₀').trans ?_)
    have h₂ : 0 < ε ^ 2 := by positivity
    nlinarith
  · intro s hs' y
    have h := pow_le_pow_left₀ (waveScale_pos (hs s hs').1).le (hs s hs').2 3
    refine ((hz s (hs s hs').1 y).2.2).trans ((mul_le_mul_of_nonneg_left h hG₀').trans ?_)
    have h₂ : 0 < ε ^ 3 := by positivity
    nlinarith

lemma bwSoundInt {γ D m t : ℝ} (hγ : 1 < γ) (hD : 0 < D) (ht : 0 < t) :
    Integrable (soundWave γ D m t) volume := by
  by_cases hm : m = 0
  · have h : soundWave γ D m t = fun _ => 0 := by
      funext x
      rw [soundWave_formula hD ht, hm]
      simp [hopfQ]
    rw [h]
    exact integrable_zero _ _ _
  · by_contra h
    exact hm ((soundWave_mass hγ hD ht).symm.trans (integral_undef h))

lemma bwStarInt (P : FluidPar) (m : Fin 5 → ℝ) (i : Fin 5) {t : ℝ} (ht : 0 < t) :
    Integrable (starWave P m i t) volume := by
  have hD := qsDpos P
  fin_cases i
  · exact (bwSoundInt P.one_lt_γ hD ht).comp_sub_right _
  · exact (bwSoundInt P.one_lt_γ hD ht).comp_add_right _
  · exact heatWave_integrable P.α_pos ht
  · exact heatWave_integrable P.μ₂_pos ht
  · exact heatWave_integrable P.μ₂_pos ht

lemma bwPrim {f : ℝ → ℝ} {δ : ℝ} (hi : Integrable f volume) (h : ∀ y, |∫ x in Iic y, f x| ≤ δ)
    (x y : ℝ) : |∫ r in x..y, f r| ≤ 2 * δ := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (qsAbsSub (h y) (h x)).trans (le_of_eq (by ring))

lemma bwLip {f f' : ℝ → ℝ} {c : ℝ} (hd : ∀ y, HasDerivAt f (f' y) y) (hb : ∀ y, |f' y| ≤ c)
    (x y : ℝ) : |f y - f x| ≤ c * |y - x| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
    (mem_univ x) (mem_univ y)
  simpa only [Real.norm_eq_abs] using h

lemma bwShear (P : FluidPar) {C T s : ℝ} {F : Flow} {Jst : ℝ → ℝ → ℝ}
    (hF : LateFlow P C T F Jst) (hs : T ≤ s) (y : ℝ) :
    dt F.w₁ s y - P.μ₂ * dy (dy F.w₁) s y = (fun _ _ : ℝ => (0 : ℝ)) s y + dy F.R₁ s y ∧
    dt F.w₂ s y - P.μ₂ * dy (dy F.w₂) s y = (fun _ _ : ℝ => (0 : ℝ)) s y + dy F.R₂ s y := by
  have hs' : s ∈ Ioi (T - 1) := by show T - 1 < s; linarith
  have h₁ : dy (fun s x => P.μ₂ * dy F.w₁ s x + F.R₁ s x) s y =
      P.μ₂ * dy (dy F.w₁) s y + dy F.R₁ s y :=
    (((qsOpenDeriv (qsOpenAxes hF.solves.tame_w₁.1).2 hs' y).2.const_mul P.μ₂).add
      (qsOpenDeriv hF.solves.tame_R₁.1 hs' y).2).deriv
  have h₂ : dy (fun s x => P.μ₂ * dy F.w₂ s x + F.R₂ s x) s y =
      P.μ₂ * dy (dy F.w₂) s y + dy F.R₂ s y :=
    (((qsOpenDeriv (qsOpenAxes hF.solves.tame_w₂.1).2 hs' y).2.const_mul P.μ₂).add
      (qsOpenDeriv hF.solves.tame_R₂.1 hs' y).2).deriv
  rw [hF.solves.eq_w₁ s hs' y, hF.solves.eq_w₂ s hs' y, h₁, h₂]
  constructor <;> ring

/-- All data of one late window. -/
structure bwWindow (P : FluidPar) (F : Flow) (Jst : ℝ → ℝ → ℝ) (m : Fin 5 → ℝ)
    (C U A S K B κ N₁ N₂ N₃ δ L T₀ t ε : ℝ) : Prop where
  small : ε ∈ Ioo (0 : ℝ) (1 / 8)
  eps : ε = C * t ^ (-(1 / 2) : ℝ)
  sq : ε ≤ δ ^ 2
  one : 0 < t
  late : LateFlow P C U F Jst
  quiet : QuietFlow P C U 1 ε t F
  start : U ≤ t - 1 * ε ^ (-2 : ℝ) / 2
  first : T₀ ≤ U
  bound : ∀ s ≥ U, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K
  w₁ : bwWt P.D κ N₁ A
  w₂ : bwWt P.α κ N₂ A
  w₃ : bwWt P.μ₂ κ N₃ A
  s₁ : bwSm P.D κ A δ ε
  s₂ : bwSm P.α κ A δ ε
  s₃ : bwSm P.μ₂ κ A δ ε
  cross : ∀ a ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8),
    ∀ b ∈ Icc (t - ε⁻¹) t, ∀ y₀ ψ,
      BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ →
      ∫ s in a..b, ∫ y, ψ s y * F.betaW P s y ^ 2 ≤ A →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * dy (F.St P) s y ^ 2)) ≤
        ENNReal.ofReal ((B + δ) * ε ^ 2) ∧
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * F.absDU 1 s y ^ 2)) ≤
        ENNReal.ofReal (δ * ε) ∧
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤ ENNReal.ofReal (δ * ε)
  cross' : ∀ a ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 4) (t - 1 * ε ^ (-2 : ℝ) / 8),
    ∀ b ∈ Icc (t - ε⁻¹) t, ∀ y₀ ψ, ∀ D, D = P.α ∨ D = P.μ₂ →
      BackDensity D 0 a b y₀ (fun _ _ => 0) ψ →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal (ψ s y * |F.src s y|)) ≤ ENNReal.ofReal (δ * ε)
  zero : ∀ a ≥ U, ∀ b > a, ∀ (y₀ : ℝ) (ψ : ℝ → ℝ → ℝ),
      (∀ s ∈ Icc a b, ∀ y, |F.betaW P s y| ≤ κ) →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F.betaW P)) (Icc a b ×ˢ univ) →
      BackDensity P.D (Real.sqrt P.γ) a b y₀ (F.betaW P) ψ →
      (∫⁻ s in Icc a b, ∫⁻ y, ENNReal.ofReal
        (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2))) ≤
          ENNReal.ofReal (δ ^ 2)
  point : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, bwPoint P F L κ ε s
  prim : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, ∀ i x y,
    |∫ r in x..y, (F.z P i s r - starWave P m i s r)| ≤ 2 * δ

def bwSoundConst (P : FluidPar) (C A B L G N : ℝ) : ℝ :=
  4 * (L + G) +
      ((4 * L + G * (L * (2 + (P.γ + 1) / 4) + 3 * ((P.γ + 1) / 4))) * (A + 2 * B + 11) +
        (2 * L + 2 * ((P.γ + 1) / 4) * G * N)) + (2 * N + L * (1 + C ^ 2))

def bwSlowConst (P : FluidPar) (C L G N : ℝ) : ℝ :=
  4 * ((1 + P.α) * C + G) + (1 + 2 * L) + 2 * N

/-- The four waves in a late window. The constant `G` depends only on the masses. -/
lemma bwWindow_estimate (P : FluidPar) (m : Fin 5 → ℝ) :
    ∃ G ≥ (1 : ℝ), ∀ {F : Flow} {Jst : ℝ → ℝ → ℝ} {C U A S K B κ N₁ N₂ N₃ δ L T₀ t ε : ℝ},
      1 ≤ C → 6 * C ≤ A → S * K ≤ A → 1 ≤ S → 1 ≤ K → 1 ≤ B → 0 < κ → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ N₃ →
      1 ≤ L → 0 < δ → δ ≤ 1 →
      (∀ K ≥ (1 : ℝ), ∀ (T t y₀ : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ),
        T₀ ≤ T → LateFlow P C T F Jst → T < t →
        (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
        (β = fun _ _ => 0) ∨ β = F.betaW P →
        BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ →
        (∫⁻ s in Icc T t, ∫⁻ y, ENNReal.ofReal
          (ψ s y * (F.absU s y ^ 2 + β s y ^ 2))) ≤ ENNReal.ofReal (S * K)) →
      bwWindow P F Jst m C U A S K B κ N₁ N₂ N₃ δ L T₀ t ε →
      ∀ b ∈ Icc (t - ε⁻¹) t, ∀ y,
        |F.rp P b y - starWave P m 0 b y| ≤ bwSoundConst P C A B L G N₁ * (δ * ε) ∧
        |F.S b y - starWave P m 2 b y| ≤ bwSlowConst P C L G N₂ * (δ * ε) ∧
        |F.w₁ b y - starWave P m 3 b y| ≤ bwSlowConst P C L G N₃ * (δ * ε) ∧
        |F.w₂ b y - starWave P m 4 b y| ≤ bwSlowConst P C L G N₃ * (δ * ε) := by
  have e₀ : starWave P m 0 = fun t x => soundWave P.γ P.D (m 0) t (x + -Real.sqrt P.γ * t) := by
    funext t x
    change soundWave P.γ P.D (m 0) t (x - Real.sqrt P.γ * t) = _
    rw [neg_mul, ← sub_eq_add_neg]
  have hform : BwForm P.D (-Real.sqrt P.γ) ((P.γ + 1) / 4) (starWave P m 0) := by
    rw [e₀]
    exact bwSound_form (qsDpos P) P.one_lt_γ (m 0) (-Real.sqrt P.γ)
  obtain ⟨c₀, G₀, hG₀, h₀⟩ := bwForm_bounds hform
  obtain ⟨c₂, G₂, hG₂, h₂⟩ := bwForm_bounds (bwHeat_form P.α_pos (m 2))
  obtain ⟨c₃, G₃, hG₃, h₃⟩ := bwForm_bounds (bwHeat_form P.μ₂_pos (m 3))
  obtain ⟨c₄, G₄, hG₄, h₄⟩ := bwForm_bounds (bwHeat_form P.μ₂_pos (m 4))
  refine ⟨8 * (G₀ + G₂ + G₃ + G₄), by linarith, ?_⟩
  intro F Jst C U A S K B κ N₁ N₂ N₃ δ L T₀ t ε hC hA hSK hS hK hB hκ hN₁ hN₂ hN₃ hL hδ hδ₁ hsq W b hb y₀
  let G := 8 * (G₀ + G₂ + G₃ + G₄)
  have hG : 1 ≤ G := by unfold G; linarith
  have hε := W.small
  have hε₀ := hε.1
  have hα := P.α_pos
  have hεδ : ε ≤ δ := W.sq.trans (by nlinarith)
  obtain ⟨hH, hdb, _⟩ := bwTimes hε hb
  have hbl : b ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t := ⟨by linarith, hb.2⟩
  have hsc : ∀ s ∈ Icc (t - 1 * ε ^ (-2 : ℝ) / 2) t, 0 < s ∧ waveScale s ≤ 2 * ε :=
    fun s hs => bwScaleBound hC W.one W.eps hs.1
  obtain ⟨a₀, b₀, d₀, f₀⟩ := bwStarWindow (G := G) hG₀ (by unfold G; linarith) hε₀ c₀
    (fun s hs x => ⟨(h₀ s hs x).1, (h₀ s hs x).2.1, (h₀ s hs x).2.2.1⟩) hsc
  obtain ⟨a₂, b₂, d₂, _⟩ := bwStarWindow (G := G) hG₂ (by unfold G; linarith) hε₀ c₂
    (fun s hs x => ⟨(h₂ s hs x).1, (h₂ s hs x).2.1, (h₂ s hs x).2.2.1⟩) hsc
  obtain ⟨a₃, b₃, d₃, _⟩ := bwStarWindow (G := G) hG₃ (by unfold G; linarith) hε₀ c₃
    (fun s hs x => ⟨(h₃ s hs x).1, (h₃ s hs x).2.1, (h₃ s hs x).2.2.1⟩) hsc
  obtain ⟨a₄, b₄, d₄, _⟩ := bwStarWindow (G := G) hG₄ (by unfold G; linarith) hε₀ c₄
    (fun s hs x => ⟨(h₄ s hs x).1, (h₄ s hs x).2.1, (h₄ s hs x).2.2.1⟩) hsc
  have hF := W.late
  have hTb : U ≤ b := W.start.trans hbl.1
  have hTb' : b ∈ Ioi (U - 1) := by show U - 1 < b; linarith
  have hroot : ε ^ (3 / 2 : ℝ) ≤ δ * ε := by
    have h : Real.sqrt ε ≤ δ := Real.sqrt_le_iff.2 ⟨hδ.le, W.sq⟩
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε₀,
      Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm δ]
    exact mul_le_mul_of_nonneg_left h hε₀.le
  have hC₀ : 0 < C := by linarith
  have hδε : 0 < δ * ε := mul_pos hδ hε₀
  have hDb (y : ℝ) : F.absDU 1 b y ≤ C * (δ * ε) :=
    (W.quiet.size b hbl y).2.trans (mul_le_mul_of_nonneg_left hroot hC₀.le)
  have hE : 1 ≤ (1 + P.α) * C := by nlinarith
  have hCE : C ≤ (1 + P.α) * C := by nlinarith
  have hR₀ : ∀ s y, |F.R₁ s y| ≤ F.absDR 0 s y ∧ |F.R₂ s y| ≤ F.absDR 0 s y := by
    intro s y
    unfold Flow.absDR
    change |F.R₁ s y| ≤ |F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y| ∧
      |F.R₂ s y| ≤ |F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y|
    constructor <;> linarith [abs_nonneg (F.Ru s y), abs_nonneg (F.R₁ s y),
      abs_nonneg (F.R₂ s y), abs_nonneg (F.RS s y)]
  have hRN : ∀ s y, F.absDR 0 s y ≤ L * (|qsQ F ε s y| + |F.absDR 1 s y|) := by
    intro s y
    have h₁ : F.absDR 0 s y ≤ qsQ F ε s y := by
      unfold qsQ
      have h₁ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
      have h₂ : 0 ≤ F.absDU 1 s y := by unfold Flow.absDU; positivity
      linarith [mul_nonneg hε₀.le h₂]
    have h₂ : F.absDR 0 s y ≤ |qsQ F ε s y| + |F.absDR 1 s y| :=
      h₁.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    exact h₂.trans (le_mul_of_one_le_left (by positivity) hL)
  have hwb (y : ℝ) : |dy F.w₁ b y| ≤ C * (δ * ε) ∧ |dy F.w₂ b y| ≤ C * (δ * ε) := by
    have h := hDb y
    unfold Flow.absDU at h
    change |dy F.p' b y| + |dy F.u b y| + |dy F.w₁ b y| + |dy F.w₂ b y| + |dy F.S b y| ≤ _ at h
    constructor <;> linarith [abs_nonneg (dy F.p' b y), abs_nonneg (dy F.u b y),
      abs_nonneg (dy F.w₁ b y), abs_nonneg (dy F.w₂ b y), abs_nonneg (dy F.S b y)]
  have hfinw (w : ℝ → ℝ → ℝ) (hw : ∀ y, HasDerivAt (w b) (dy w b y) y)
      (hw' : ∀ y, |dy w b y| ≤ C * (δ * ε)) (y : ℝ) :
      |w b y - w b y₀| ≤ (1 + P.α) * C * (δ * ε) * (1 + |y - y₀|) := by
    refine (bwLip hw hw' y₀ y).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE hδε.le)
      (abs_nonneg (y - y₀))
    have h₂ : 0 ≤ (1 + P.α) * C * (δ * ε) := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine bwSoundRun P hC hε hF W.quiet W.start hb hA hδ hδ₁ W.sq hB hN₁ hL hG W.w₁ W.s₁
      hK hS hSK W.first W.bound hsq (fun a ha ψ => W.cross a ha b hb y₀ ψ)
      (fun a ha hab ψ => W.zero a ha b hab y₀ ψ) W.point a₀ b₀ d₀ f₀ ?_
      (fun s hs x y => W.prim s hs 0 x y)
    intro s hs y
    have h := (h₀ s (hsc s hs).1 y).2.2.2
    linarith
  · refine bwSlowRun (v := F.St P) (g := F.src) (φ := F.Ft P) hC hε hF W.quiet W.start hb hA hδ hεδ
      hα hκ hN₂ hL hG hE W.w₂ W.s₂
      (fun a ha ψ => W.cross' a ha b hb y₀ ψ P.α (Or.inl rfl))
      (fun a b _ => bwStExpr P hF) (fun a b _ => .jet hF.solves.tame_src 0 0)
      (fun a b ha => bwFtExpr P hF ha) ?_ (fun _ _ _ => le_rfl)
      (fun s hs y => (W.point s hs).ft y) a₂ b₂ d₂ ?_ (fun s hs x y => W.prim s hs 2 x y) ?_
    · intro s hs y
      have h : dy (F.Ft P) s y = bwFt' P F s y := (bwFtDeriv P hF hs y).deriv
      rw [h]
      exact bwEntropy P hF hs y
    · intro s hs y
      have h := (h₂ s (hsc s hs).1 y).2.2.2
      change dt (heatWave P.α (m 2)) s y = P.α * dy (dy (heatWave P.α (m 2))) s y
      linarith
    · intro y
      have h₁ : F.St P b y - F.S b y₀ = (F.S b y - F.S b y₀) + P.α * dy F.u b y := by
        unfold Flow.St
        ring
      rw [h₁]
      have g₁ := bwLip (fun z => (qsOpenDeriv hF.solves.tame_S.1 hTb' z).2)
        (fun z => ((qsDUbounds P hF hTb z).2.2.1).trans (hDb z)) y₀ y
      have g₂ := qsAbsMul (le_of_eq (abs_of_pos hα))
        (((qsDUbounds P hF hTb y).2.1).trans (hDb y))
      refine (qsAbsAdd g₁ g₂).trans ?_
      have g₃ : 0 ≤ C * (δ * ε) := by positivity
      have g₄ : 0 ≤ P.α * (C * (δ * ε)) * |y - y₀| := by positivity
      linarith
  · refine bwSlowRun (v := F.w₁) (g := fun _ _ => 0) (φ := F.R₁) hC hε hF W.quiet W.start hb hA hδ
      hεδ P.μ₂_pos hκ hN₃ hL hG hE W.w₃ W.s₃
      (fun a ha ψ => W.cross' a ha b hb y₀ ψ P.μ₂ (Or.inr rfl))
      (fun a b _ => .jet hF.solves.tame_w₁ 0 0) (fun a b _ => .const 0)
      (fun a b _ => .jet hF.solves.tame_R₁ 0 0) (fun s hs y => (bwShear P hF hs y).1)
      (fun _ _ _ => by simp) (fun s _ y => (hR₀ s y).1.trans (hRN s y)) a₃ b₃ d₃ ?_
      (fun s hs x y => W.prim s hs 3 x y)
      (hfinw F.w₁ (fun z => (qsOpenDeriv hF.solves.tame_w₁.1 hTb' z).2) (fun z => (hwb z).1))
    intro s hs y
    have h := (h₃ s (hsc s hs).1 y).2.2.2
    change dt (heatWave P.μ₂ (m 3)) s y = P.μ₂ * dy (dy (heatWave P.μ₂ (m 3))) s y
    linarith
  · refine bwSlowRun (v := F.w₂) (g := fun _ _ => 0) (φ := F.R₂) hC hε hF W.quiet W.start hb hA hδ
      hεδ P.μ₂_pos hκ hN₃ hL hG hE W.w₃ W.s₃
      (fun a ha ψ => W.cross' a ha b hb y₀ ψ P.μ₂ (Or.inr rfl))
      (fun a b _ => .jet hF.solves.tame_w₂ 0 0) (fun a b _ => .const 0)
      (fun a b _ => .jet hF.solves.tame_R₂ 0 0) (fun s hs y => (bwShear P hF hs y).2)
      (fun _ _ _ => by simp) (fun s _ y => (hR₀ s y).2.trans (hRN s y)) a₄ b₄ d₄ ?_
      (fun s hs x y => W.prim s hs 4 x y)
      (hfinw F.w₂ (fun z => (qsOpenDeriv hF.solves.tame_w₂.1 hTb' z).2) (fun z => (hwb z).2))
    intro s hs y
    have h := (h₄ s (hsc s hs).1 y).2.2.2
    change dt (heatWave P.μ₂ (m 4)) s y = P.μ₂ * dy (dy (heatWave P.μ₂ (m 4))) s y
    linarith

end

end BecomesWavesAux

end DiffusionWaves
