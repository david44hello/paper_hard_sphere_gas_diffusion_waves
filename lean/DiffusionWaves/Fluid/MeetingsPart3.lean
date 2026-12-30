-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetRegularity

public import DiffusionWaves.Fluid.Smooth

public import DiffusionWaves.Fluid.Goursat

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace MeetWork

lemma meet_entropy_mass {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow}
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b)
    (hr : MeetStationaryRegular P F t₀ t) :
    ∀ s ∈ Icc t₀ t, sq F.S s ≤ C₀ := by
  intro s hs
  have hs' : s ∈ Ico t₀ b := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  refine le_trans ?_ (h.U_sq s hs')
  unfold sq
  refine integral_mono (hr.entropy.reg.int_d s hs) (hr.int_U s hs) ?_
  intro y
  have hv : |F.S s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith only [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  change F.S s y ^ 2 ≤ F.absU s y ^ 2
  nlinarith only [mul_self_le_mul_self (abs_nonneg (F.S s y)) hv,
    sq_abs (F.S s y)]

lemma meet_entropy_current {P : FluidPar} {C₀ t₀ b N₀ A : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (hC₀ : 1 ≤ C₀)
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b) (hn : N t ≤ 1 / (2 * C₀))
    (hd : MeetDissipation C₀ t₀ t F)
    (hr : MeetStationaryRegular P F t₀ t)
    (hA : C₀ ≤ A)
    (hA' : (1 + 16 * (2 * P.α + 1) ^ 2 + 4 * C₀) *
      meetDissConstant C₀ ≤ A) :
    MeetIdle t₀ t F.S (meetEntropyFlux P F) (meetWaveWeight P F) A := by
  have hc : 0 ≤ C₀ := by linarith
  have ha := P.α_pos
  have hG := meet_diss_budget hd hr.int_U₁ hr.int_U₂ hr.int_R hr.int_R₁
  have hB := meetBudget_scale (1 + 16 * (2 * P.α + 1) ^ 2 + 4 * C₀)
    (by positivity) hG
  refine meet_idle_of_budget hr.entropy
    (fun s hs => (meet_entropy_mass h ht hr s hs).trans hA)
    (meetBudget_enlarge hB hA') ?_
  intro s hs y
  have hs' : s ∈ Ico t₀ b := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hs'' : s ∈ Ioo (t₀ - 1) b :=
    ⟨by linarith only [hs.1], hs'.2⟩
  obtain ⟨_, hp, hv⟩ := meet_small_U hC₀ h ht hn hs y
  obtain ⟨hz, hj⟩ := meet_entropy_flux_bound P F s y hp (hr.pressure s hs y)
  obtain ⟨hu, hr₀, hG₀⟩ := meet_diss_point F s y
  have he : dt F.S s y - dy (meetEntropyFlux P F) s y = F.src s y := by
    have heq : dt F.S s y =
        dy (meetEntropyFlux P F) s y + F.src s y :=
      h.solves.eq_S s hs'' y
    linarith only [heq]
  rw [he]
  exact meet_entropy_scalar hu hr₀ hG₀ hc
    (show 0 ≤ 2 * P.α + 1 by positivity) hj hv hz (h.src_le s hs' y)

lemma meet_tilde_current {P : FluidPar} {F : Flow} {a b C₁ A L : ℝ}
    (hr : MeetStationaryRegular P F a b)
    (hL : 0 ≤ L) (hA : C₁ ≤ A)
    (hA' : (1 + 8 * (P.α ^ 2 + 2)) * C₁ ≤ A)
    (hsup : ∀ s ∈ Icc a b, sq (dy (F.St P)) s ≤ C₁ * L)
    (hint : (∫ s in a..b, (sq (dy^[2] (F.St P)) s + sq (dy (F.Ft P)) s +
      sq F.src s)) ≤ C₁ * L) :
    MeetIdle a b (dy (F.St P)) (dt (F.St P)) (meetWaveWeight P F) (A * L) := by
  have hG : MeetBudget a b (meetTildeField P F) (C₁ * L) :=
    meet_budget_three hr.int_St hr.int_Ft hr.int_src hint
  have hB := meetBudget_scale (1 + 8 * (P.α ^ 2 + 2)) (by positivity) hG
  have hB' : (1 + 8 * (P.α ^ 2 + 2)) * (C₁ * L) ≤ A * L := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA' hL
  refine meet_idle_of_budget hr.tilde
    (fun s hs => (hsup s hs).trans (mul_le_mul_of_nonneg_right hA hL))
    (meetBudget_enlarge hB hB') ?_
  intro s hs y
  rw [hr.commute s hs y, sub_self, abs_zero, mul_zero, add_zero,
    hr.eq_St s hs y]
  exact meet_tilde_scalar P.α ((dy^[2] (F.St P)) s y) (dy (F.Ft P) s y)
    (F.src s y)

/-- The stationary currents are the squares of `S` and `∂y S̃`. -/
lemma meet_stationary_currents (P : FluidPar) {C₀ C₁ : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 < C₁) :
    ∃ A > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t ∈ Ico t₀ b, N t ≤ κ → MeetDissipation C₀ t₀ t F →
      ∀ L : ℝ, 0 ≤ L →
      (∀ s ∈ Icc t₀ t, sq (dy (F.St P)) s ≤ C₁ * L) →
      (∫ s in t₀..t, (sq (dy^[2] (F.St P)) s + sq (dy (F.Ft P)) s +
        sq F.src s)) ≤ C₁ * L →
      MeetIdle t₀ t F.S (meetEntropyFlux P F)
        (meetSq (F.rp P) + meetSq (F.rm P)) A ∧
      MeetIdle t₀ t (dy (F.St P)) (dt (F.St P))
        (meetSq (F.rp P) + meetSq (F.rm P)) (A * L) := by
  let B := (1 + 16 * (2 * P.α + 1) ^ 2 + 4 * C₀) * meetDissConstant C₀
  let D := (1 + 8 * (P.α ^ 2 + 2)) * C₁
  let A := max (max C₀ B) (max C₁ D)
  have h₀ : C₀ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : C₁ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hB : B ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hD : D ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hc : 0 < C₀ := by linarith
  have hk : 1 / (2 * C₀) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    apply (div_lt_iff₀ (show 0 < 2 * C₀ by positivity)).mpr
    linarith
  refine ⟨A, lt_of_lt_of_le hC₁ h₁, 1 / (2 * C₀), hk, ?_⟩
  intro t₀ b N₀ N Δ F h t ht hn hd L hL hsup hint
  have hp : ∀ s ∈ Icc t₀ t, ∀ y, 1 / 2 ≤ F.p s y :=
    fun s hs y => (meet_small_U hC₀ h ht hn hs y).2.1
  have hr := meet_stationary_regular h ht hp
  exact ⟨meet_entropy_current hC₀ h ht hn hd hr h₀ hB,
    meet_tilde_current hr hL h₁ hD hsup hint⟩

noncomputable def meetJu (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => P.μ₁ * dy F.u t y + F.Ru t y

noncomputable def meetJp (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => meetJu P F t y +
    (P.γ - 1) * F.p t y / P.sound (F.p t y) * meetEntropyFlux P F t y

noncomputable def meetJm (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => meetJu P F t y -
    (P.γ - 1) * F.p t y / P.sound (F.p t y) * meetEntropyFlux P F t y

noncomputable def meetCorrection (η : MeetField) (x y j k : ℝ) : ℝ :=
  deriv (fun r => η r y) x * j + deriv (η x) y * k

noncomputable def meetAcoustic (P : FluidPar) (F : Flow)
    (η ξ : MeetField) (err : ℝ → ℝ) : MeetWaves where
  dp := fun t y => η (F.rp P t y) (F.rm P t y)
  dm := fun t y => η (-(F.rm P t y)) (-(F.rp P t y))
  fp := fun t y => ξ (F.rp P t y) (F.rm P t y) -
    meetCorrection η (F.rp P t y) (F.rm P t y)
      (meetJp P F t y) (meetJm P F t y)
  fm := fun t y => -ξ (-(F.rm P t y)) (-(F.rp P t y)) +
    meetCorrection η (-(F.rm P t y)) (-(F.rp P t y))
      (meetJm P F t y) (meetJp P F t y)
  err := err

lemma meet_correction_bound {P : FluidPar} {ρ C : ℝ} {η ξ : MeetField}
    (hq : MeetQuadratic P ρ C η ξ) {x y j k g : ℝ}
    (hx : x ∈ Ioo (-ρ) ρ) (hy : y ∈ Ioo (-ρ) ρ)
    (hx' : |x| ≤ 1) (hJ : |C| * (|j| + |k|) ≤ Real.sqrt g) :
    |meetCorrection η x y j k| ≤ |x| * Real.sqrt g := by
  obtain ⟨_, _, hm, hp⟩ := hq x hx y hy
  have hx₂ : x ^ 2 ≤ |x| := by
    nlinarith only [mul_le_mul_of_nonneg_left hx' (abs_nonneg x), sq_abs x]
  have hp' : |deriv (fun r => η r y) x| ≤ |C| * |x| :=
    hp.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg x))
  have hm' : |deriv (η x) y| ≤ |C| * |x| := by
    exact hm.trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (sq_nonneg x)).trans (mul_le_mul_of_nonneg_left hx₂ (abs_nonneg C)))
  unfold meetCorrection
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |C| * |x| * |j| + |C| * |x| * |k| :=
      add_le_add (mul_le_mul_of_nonneg_right hp' (abs_nonneg j))
        (mul_le_mul_of_nonneg_right hm' (abs_nonneg k))
    _ = |x| * (|C| * (|j| + |k|)) := by ring
    _ ≤ |x| * Real.sqrt g := mul_le_mul_of_nonneg_left hJ (abs_nonneg x)

lemma meet_acoustic_tracks {P : FluidPar} {ρ C : ℝ} {η ξ : MeetField}
    (hq : MeetQuadratic P ρ C η ξ) {x y j k g : ℝ}
    (hx : x ∈ Ioo (-ρ) ρ) (hy : y ∈ Ioo (-ρ) ρ)
    (hs : |x| + |y| ≤ 1) (hc : C * (|x| + |y|) ≤ 1 / 4)
    (hJ : |C| * (|j| + |k|) ≤ Real.sqrt g) :
    MeetTracks ρ C η ξ x y (η x y)
      (ξ x y - meetCorrection η x y j k) g ∧
    MeetTracks ρ C η ξ (-y) (-x) (η (-y) (-x))
      (-(-ξ (-y) (-x) + meetCorrection η (-y) (-x) k j)) g := by
  have hx' : -x ∈ Ioo (-ρ) ρ := ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have hy' : -y ∈ Ioo (-ρ) ρ := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hx₁ : |x| ≤ 1 := by linarith only [hs, abs_nonneg y]
  have hy₁ : |-y| ≤ 1 := by
    rw [abs_neg]
    linarith only [hs, abs_nonneg x]
  have hc' : C * (|-y| + |-x|) ≤ 1 / 4 := by
    rw [abs_neg, abs_neg, add_comm]
    exact hc
  have hJ' : |C| * (|k| + |j|) ≤ Real.sqrt g := by
    rw [add_comm]
    exact hJ
  constructor
  · refine ⟨hx, hy, hc, rfl, ?_⟩
    rw [show ξ x y - meetCorrection η x y j k - ξ x y =
      -meetCorrection η x y j k by ring, abs_neg]
    exact meet_correction_bound hq hx hy hx₁ hJ
  · refine ⟨hy', hx', hc', rfl, ?_⟩
    rw [show -(-ξ (-y) (-x) + meetCorrection η (-y) (-x) k j) -
      ξ (-y) (-x) = -meetCorrection η (-y) (-x) k j by ring, abs_neg]
    exact meet_correction_bound hq hy' hx' hy₁ hJ'

noncomputable def meetMixed (P : FluidPar) (F : Flow) : MeetField :=
  meetSq F.S * meetWaveWeight P F

noncomputable def meetWaveSource (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => |F.S t y| * (|F.rp P t y| + |F.rm P t y|) * F.absDU 1 t y

lemma meet_mixed_young {r : ℝ} (hr : 0 < r)
    (P : FluidPar) (F : Flow) (t y : ℝ) :
    meetWaveSource P F t y ≤
      r⁻¹ * meetMixed P F t y + r * meetDissField F t y := by
  let q := |F.S t y| * (|F.rp P t y| + |F.rm P t y|)
  let u := F.absDU 1 t y
  have hq : q ^ 2 ≤ 2 * meetMixed P F t y := by
    have h₁ : (|F.rp P t y| + |F.rm P t y|) ^ 2 ≤
        2 * (F.rp P t y ^ 2 + F.rm P t y ^ 2) := by
      nlinarith only [sq_nonneg (|F.rp P t y| - |F.rm P t y|),
        sq_abs (F.rp P t y), sq_abs (F.rm P t y)]
    change (|F.S t y| * (|F.rp P t y| + |F.rm P t y|)) ^ 2 ≤
      2 * (F.S t y ^ 2 * (F.rp P t y ^ 2 + F.rm P t y ^ 2))
    rw [mul_pow, sq_abs]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (F.S t y))]
  have hu : u ^ 2 ≤ meetDissField F t y := by
    have h := (meet_diss_point F t y).2.2
    exact le_trans (le_add_of_nonneg_right (sq_nonneg (F.absDR 0 t y))) h
  have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  have hg : 0 ≤ meetDissField F t y := (sq_nonneg u).trans hu
  have hg' := mul_nonneg (sq_nonneg r) hg
  change q * u ≤ r⁻¹ * meetMixed P F t y + r * meetDissField F t y
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ meetMixed P F t y + r ^ 2 * meetDissField F t y := by
      nlinarith only [hq, hu', hg', sq_nonneg (q - r * u)]
    _ = r * (r⁻¹ * meetMixed P F t y + r * meetDissField F t y) := by
      rw [mul_add, ← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne']
      ring

lemma meet_sqrt_ratio (X : ℝ) :
    (1 + Real.sqrt X)⁻¹ * X ≤ 1 + Real.sqrt X := by
  have hr : 0 < 1 + Real.sqrt X := by positivity
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rcases le_total 0 X with h | h
  · nlinarith only [Real.sq_sqrt h, Real.sqrt_nonneg X]
  · exact h.trans (mul_nonneg hr.le hr.le)

lemma meet_source_budget {P : FluidPar} {F : Flow} {a b D T : ℝ}
    {d f : MeetField} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hr : MeetRegular a b d f)
    (hG : MeetBudget a b (meetDissField F) T)
    (hX : MeetFinite a b (meetMixed P F))
    (hs : ∀ t ∈ Icc a b, ∀ y, |dt d t y + dy f t y| ≤
      D * (meetDissField F t y + meetWaveSource P F t y)) :
    MeetBudget a b (fun t y => |dt d t y + dy f t y|)
      (D * (2 * T + 1) * (1 + Real.sqrt (meetIntegral a b (meetMixed P F)))) := by
  let X := meetIntegral a b (meetMixed P F)
  let r := 1 + Real.sqrt X
  have hr₀ : 0 < r := by
    dsimp only [r]
    positivity
  have hr₁ : 1 ≤ r := by
    dsimp only [r]
    linarith only [Real.sqrt_nonneg X]
  have h₁ := meetBudget_scale (1 + r) (by positivity) hG
  have h₂ := meetBudget_scale r⁻¹ (by positivity) (meetBudget_of_finite hX)
  have h₃ := meetBudget_scale D hD (meetBudget_add h₁ h₂)
  have hb : D * ((1 + r) * T + r⁻¹ * X) ≤ D * (2 * T + 1) * r := by
    have hx : r⁻¹ * X ≤ r := meet_sqrt_ratio X
    have ht := mul_le_mul_of_nonneg_right hr₁ hT
    rw [mul_assoc D]
    apply mul_le_mul_of_nonneg_left _ hD
    linarith only [hx, ht]
  refine meetBudget_enlarge (meetBudget_mono h₃ hr.source_int ?_) hb
  intro t ht y
  refine (hs t ht y).trans (mul_le_mul_of_nonneg_left ?_ hD)
  change meetDissField F t y + meetWaveSource P F t y ≤
    (1 + r) * meetDissField F t y + r⁻¹ * meetMixed P F t y
  linarith only [meet_mixed_young hr₀ P F t y]

structure MeetAcousticData (P : FluidPar) (F : Flow) (a b ρ C D : ℝ)
    (η ξ : MeetField) (err : ℝ → ℝ) : Prop where
  plus : MeetRegular a b (meetAcoustic P F η ξ err).dp
    (meetAcoustic P F η ξ err).fp
  minus : MeetRegular a b (meetAcoustic P F η ξ err).dm
    (meetAcoustic P F η ξ err).fm
  source_p : ∀ t ∈ Icc a b, ∀ y,
    |dt (meetAcoustic P F η ξ err).dp t y +
      dy (meetAcoustic P F η ξ err).fp t y| ≤
      D * (meetDissField F t y + meetWaveSource P F t y)
  source_m : ∀ t ∈ Icc a b, ∀ y,
    |dt (meetAcoustic P F η ξ err).dm t y +
      dy (meetAcoustic P F η ξ err).fm t y| ≤
      D * (meetDissField F t y + meetWaveSource P F t y)
  mass : MeetMass a b (meetWaveWeight P F) D
  sup : ∀ t ∈ Icc a b, ∀ y, meetWaveWeight P F t y ≤ D
  err_int : IntervalIntegrable err volume a b
  err_nonneg : ∀ t ∈ Icc a b, 0 ≤ err t
  err_le : (∫ t in a..b, err t) ≤ D
  finite : MeetFinite a b (meetSq (F.rp P) * meetSq (F.rm P))
  small : ∀ t ∈ Icc a b, ∀ y,
    F.rp P t y ∈ Ioo (-ρ) ρ ∧ F.rm P t y ∈ Ioo (-ρ) ρ ∧
    |F.rp P t y| + |F.rm P t y| ≤ 1 ∧
    C * (|F.rp P t y| + |F.rm P t y|) ≤ 1 / 4 ∧
    |C| * (|meetJp P F t y| + |meetJm P F t y|) ≤ Real.sqrt (err t)

end MeetWork

end DiffusionWaves
