-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.MeetBalance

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

lemma meet_balance_point {u v x y M N : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ M) (hv : 0 ≤ v) (hv' : v ≤ N) :
    0 ≤ u * x + v * y + (M * |x| + N * |y|) := by
  have hx := mul_le_mul_of_nonneg_left (neg_le_abs x) hu
  have hy := mul_le_mul_of_nonneg_left (neg_le_abs y) hv
  have hx' := mul_le_mul_of_nonneg_right hu' (abs_nonneg x)
  have hy' := mul_le_mul_of_nonneg_right hv' (abs_nonneg y)
  linarith only [hx, hy, hx', hy']

/-- Integrate the two conservation laws against one-sided spatial primitives. -/
lemma meet_interaction {a b M N R S : ℝ} {d f e g : MeetField}
    (hab : a ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hd : MeetCurrent a b d f M R) (he : MeetCurrent a b e g N S) :
    MeetBudget a b (meetCross d f e g) (2 * M * N + M * S + N * R) := by
  obtain ⟨hip, hic, hfin, hid⟩ := meet_balance_identity hab hM hN hd he
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hpa := meet_pair_bounds hM hd he ha (hip a ha)
  have hpb := meet_pair_bounds hM hd he hb (hip b hb)
  have hbnd : meetIntegral a b (meetBalance d f e g) ≤ 2 * M * N := by
    rw [hid]
    linarith only [hpa.1, hpb.2, mul_nonneg hM hN]
  have h₁ := meetBudget_enlarge (meetBudget_of_finite hfin) hbnd
  have h₂ := meetBudget_scale M hM he.source
  have h₃ := meetBudget_scale N hN hd.source
  refine meetBudget_mono (meetBudget_add (meetBudget_add h₁ h₂) h₃) hic ?_
  intro t ht y
  obtain ⟨hu, hu'⟩ := (meet_primitive_bounds hd ht y).1
  obtain ⟨hv, hv'⟩ := (meet_primitive_bounds he ht y).2
  have h := meet_balance_point
    (x := dt e t y + dy g t y) (y := dt d t y + dy f t y)
    hu hu' hv hv'
  change meetCross d f e g t y ≤
    meetBalance d f e g t y + M * |dt e t y + dy g t y| +
      N * |dt d t y + dy f t y|
  unfold meetBalance
  linarith only [h]

noncomputable def meetIdleFlux (v j : MeetField) : MeetField :=
  fun t y => -(2 * v t y * j t y)

noncomputable def meetIdleError (j : MeetField) : MeetField :=
  fun t y => 8 * j t y ^ 2

structure MeetIdle (a b : ℝ) (v j w : MeetField) (M : ℝ) : Prop where
  law : MeetCurrent a b (meetSq v) (meetIdleFlux v j) M M
  error : MeetBudget a b (meetIdleError j) M
  finite : MeetFinite a b (meetSq v * w)

structure MeetWaves where
  dp : MeetField
  dm : MeetField
  fp : MeetField
  fm : MeetField
  err : ℝ → ℝ

structure MeetWaveControl (a b : ℝ) (p m : MeetField) (W : MeetWaves)
    (K X : ℝ) : Prop where
  plus : MeetCurrent a b W.dp W.fp K (K * (1 + Real.sqrt X))
  minus : MeetCurrent a b W.dm W.fm K (K * (1 + Real.sqrt X))
  mass : MeetMass a b (p + m) K
  sup : ∀ t ∈ Icc a b, ∀ y, (p + m) t y ≤ K
  err_int : IntervalIntegrable W.err volume a b
  err_nonneg : ∀ t ∈ Icc a b, 0 ≤ W.err t
  err_le : (∫ t in a..b, W.err t) ≤ K
  finite : MeetFinite a b (p * m)

def MeetSeparatedAt (p m dp dm fp fm g : ℝ) : Prop :=
  p / 2 ≤ dp ∧ dp ≤ 2 * p ∧
  m / 2 ≤ dm ∧ dm ≤ 2 * m ∧
  p / 2 - g ≤ fp ∧ m / 2 - g ≤ -fm

def MeetSeparated (a b : ℝ) (p m : MeetField) (W : MeetWaves) : Prop :=
  ∀ t ∈ Icc a b, ∀ y,
    MeetSeparatedAt (p t y) (m t y) (W.dp t y) (W.dm t y)
      (W.fp t y) (W.fm t y) (W.err t)

lemma meet_idle_point (v j : ℝ) {p m dp dm fp fm g : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hs : MeetSeparatedAt p m dp dm fp fm g) :
    v ^ 2 * (p + m) ≤
      4 * ((v ^ 2 * fp - dp * (-(2 * v * j))) +
        (dm * (-(2 * v * j)) - v ^ 2 * fm)) +
      8 * (g * v ^ 2 + (p + m) * (8 * j ^ 2)) := by
  obtain ⟨hdp, hdp', hdm, hdm', hfp, hfm⟩ := hs
  have hdp₀ : 0 ≤ dp := by linarith
  have hdm₀ : 0 ≤ dm := by linarith
  have h₀ : 0 ≤ v ^ 2 / 8 + 8 * j ^ 2 := by positivity
  have h₁ : -(2 * v * j) ≤ v ^ 2 / 8 + 8 * j ^ 2 := by
    nlinarith [sq_nonneg (v + 8 * j)]
  have h₂ : -(-(2 * v * j)) ≤ v ^ 2 / 8 + 8 * j ^ 2 := by
    nlinarith [sq_nonneg (v - 8 * j)]
  have h₃ := mul_le_mul h₁ hdp' hdp₀ h₀
  have h₄ := mul_le_mul h₂ hdm' hdm₀ h₀
  have h₅ := mul_le_mul_of_nonneg_left hfp (sq_nonneg v)
  have h₆ := mul_le_mul_of_nonneg_left hfm (sq_nonneg v)
  linarith only [h₃, h₄, h₅, h₆]

lemma meet_wave_point {p m dp dm fp fm g : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hg : 0 ≤ g)
    (hs : MeetSeparatedAt p m dp dm fp fm g) :
    p * m ≤ 4 * (dm * fp - dp * fm) + 8 * (g * (p + m)) := by
  obtain ⟨hdp, hdp', hdm, hdm', hfp, hfm⟩ := hs
  have hdp₀ : 0 ≤ dp := by linarith
  have hdm₀ : 0 ≤ dm := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hfp hdm₀
  have h₂ := mul_le_mul_of_nonneg_left hfm hdp₀
  have h₃ := mul_le_mul_of_nonneg_right hdm hp
  have h₄ := mul_le_mul_of_nonneg_right hdp hm
  have h₅ := mul_le_mul_of_nonneg_right hdm' hg
  have h₆ := mul_le_mul_of_nonneg_right hdp' hg
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, mul_nonneg hp hm]

lemma meet_idle_bound {a b M K X : ℝ} {v j p m : MeetField}
    {W : MeetWaves} (hab : a ≤ b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hp : ∀ t y, 0 ≤ p t y) (hm : ∀ t y, 0 ≤ m t y)
    (hi : MeetIdle a b v j (p + m) M)
    (hw : MeetWaveControl a b p m W K X)
    (hs : MeetSeparated a b p m W) :
    meetIntegral a b (meetSq v * (p + m)) ≤
      (48 + 8 * Real.sqrt X) * M * K := by
  have h₁ := meet_interaction hab hM hK hi.law hw.plus
  have h₂ := meet_interaction hab hK hM hw.minus hi.law
  have h₃ := meetBudget_time hM hi.law.mass hw.err_int hw.err_nonneg hw.err_le
  have h₄ := meetBudget_weight hK hw.mass
    (fun t _ y => add_nonneg (hp t y) (hm t y)) hw.sup
    (fun t _ y => show 0 ≤ 8 * j t y ^ 2 by positivity) hi.error
  have h₅ := meetBudget_add
    (meetBudget_scale 4 (by norm_num) (meetBudget_add h₁ h₂))
    (meetBudget_scale 8 (by norm_num) (meetBudget_add h₃ h₄))
  refine (meetBudget_finish hab hi.finite h₅ ?_).trans (le_of_eq (by ring))
  intro t ht y
  exact meet_idle_point (v t y) (j t y) (hp t y) (hm t y) (hs t ht y)

lemma meet_wave_bound {a b K X : ℝ} {p m : MeetField}
    {W : MeetWaves} (hab : a ≤ b) (hK : 0 ≤ K)
    (hp : ∀ t y, 0 ≤ p t y) (hm : ∀ t y, 0 ≤ m t y)
    (hw : MeetWaveControl a b p m W K X)
    (hs : MeetSeparated a b p m W) :
    meetIntegral a b (p * m) ≤ (48 + 8 * Real.sqrt X) * K * K := by
  have h₁ := meet_interaction hab hK hK hw.minus hw.plus
  have h₂ := meetBudget_time hK hw.mass hw.err_int hw.err_nonneg hw.err_le
  have h₃ := meetBudget_add
    (meetBudget_scale 4 (by norm_num) h₁)
    (meetBudget_scale 8 (by norm_num) h₂)
  refine (meetBudget_finish hab hw.finite h₃ ?_).trans ?_
  · intro t ht y
    exact meet_wave_point (hp t y) (hm t y) (hw.err_nonneg t ht) (hs t ht y)
  · nlinarith only [sq_nonneg K]

lemma meet_close {X H : ℝ} (hH : 0 ≤ H)
    (hx : X ≤ (48 + 8 * Real.sqrt X) * H) :
    (48 + 8 * Real.sqrt X) * H ≤ 96 * H + (8 * H) ^ 2 := by
  have hs : Real.sqrt X ^ 2 ≤ (48 + 8 * Real.sqrt X) * H := by
    rcases le_total 0 X with h | h
    · rw [Real.sq_sqrt h]
      exact hx
    · rw [Real.sqrt_eq_zero_of_nonpos h]
      nlinarith
  linarith only [hs, sq_nonneg (Real.sqrt X - 8 * H)]

lemma meet_combine {a b A K L : ℝ} {v z j k p m : MeetField}
    {W : MeetWaves} (hab : a ≤ b) (hA : 0 < A) (hK : 0 < K) (hL : 0 ≤ L)
    (hp : ∀ t y, 0 ≤ p t y) (hm : ∀ t y, 0 ≤ m t y)
    (hv : MeetIdle a b v j (p + m) A)
    (hz : MeetIdle a b z k (p + m) (A * L))
    (hw : MeetWaveControl a b p m W K
      (meetIntegral a b (meetSq v * (p + m))))
    (hs : MeetSeparated a b p m W) :
    let H := max (A * K) (K * K)
    let C := 96 * H + (8 * H) ^ 2
    meetIntegral a b (meetSq v * (p + m)) ≤ C ∧
    meetIntegral a b (p * m) ≤ C ∧
    meetIntegral a b (meetSq z * (p + m)) ≤ C * L := by
  let H := max (A * K) (K * K)
  let X := meetIntegral a b (meetSq v * (p + m))
  let D := 48 + 8 * Real.sqrt X
  have hH : 0 ≤ H :=
    le_trans (mul_nonneg hA.le hK.le) (le_max_left _ _)
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hx : X ≤ D * H := by
    calc
      X ≤ D * A * K := meet_idle_bound hab hA.le hK.le hp hm hv hw hs
      _ = D * (A * K) := mul_assoc _ _ _
      _ ≤ D * H := mul_le_mul_of_nonneg_left (le_max_left _ _) hD
  have hc : D * H ≤ 96 * H + (8 * H) ^ 2 := meet_close hH hx
  refine ⟨hx.trans hc, ?_, ?_⟩
  · calc
      meetIntegral a b (p * m) ≤ D * K * K :=
        meet_wave_bound hab hK.le hp hm hw hs
      _ = D * (K * K) := mul_assoc _ _ _
      _ ≤ D * H := mul_le_mul_of_nonneg_left (le_max_right _ _) hD
      _ ≤ 96 * H + (8 * H) ^ 2 := hc
  · calc
      meetIntegral a b (meetSq z * (p + m)) ≤ D * (A * L) * K :=
        meet_idle_bound hab (mul_nonneg hA.le hL) hK.le hp hm hz hw hs
      _ = D * (A * K) * L := by ring
      _ ≤ D * H * L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hD) hL
      _ ≤ (96 * H + (8 * H) ^ 2) * L := mul_le_mul_of_nonneg_right hc hL

def MeetQuadratic (P : FluidPar) (ρ C : ℝ) (η ξ : MeetField) : Prop :=
  ∀ r ∈ Ioo (-ρ) ρ, ∀ s ∈ Ioo (-ρ) ρ,
    |η r s - r ^ 2| ≤ C * (|r| + |s|) * r ^ 2 ∧
    |ξ r s - Real.sqrt P.γ * r ^ 2| ≤ C * (|r| + |s|) * r ^ 2 ∧
    |deriv (η r) s| ≤ C * r ^ 2 ∧
    |deriv (fun x => η x s) r| ≤ C * |r|

def MeetTracks (ρ C : ℝ) (η ξ : MeetField)
    (x y d f g : ℝ) : Prop :=
  x ∈ Ioo (-ρ) ρ ∧ y ∈ Ioo (-ρ) ρ ∧
    C * (|x| + |y|) ≤ 1 / 4 ∧
    d = η x y ∧ |f - ξ x y| ≤ |x| * Real.sqrt g

lemma meet_sqrt_gamma (P : FluidPar) : 1 ≤ Real.sqrt P.γ := by
  have hγ := P.one_lt_γ
  have hγ₀ : 0 ≤ P.γ := by linarith
  apply le_of_not_gt
  intro h
  have h' := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg P.γ))
  nlinarith [Real.sq_sqrt hγ₀]

lemma meet_tracks_bounds {P : FluidPar} {ρ C : ℝ} {η ξ : MeetField}
    (hq : MeetQuadratic P ρ C η ξ) {x y d f g : ℝ}
    (hg : 0 ≤ g) (ht : MeetTracks ρ C η ξ x y d f g) :
    x ^ 2 / 2 ≤ d ∧ d ≤ 2 * x ^ 2 ∧ x ^ 2 / 2 - g ≤ f := by
  obtain ⟨hx, hy, hc, hd, hf⟩ := ht
  obtain ⟨hη, hξ, _, _⟩ := hq x hx y hy
  have he := mul_le_mul_of_nonneg_right hc (sq_nonneg x)
  have hη' := abs_le.mp (hη.trans he)
  have hξ' := abs_le.mp (hξ.trans he)
  have hγ := mul_le_mul_of_nonneg_right (meet_sqrt_gamma P) (sq_nonneg x)
  have hj : |x| * Real.sqrt g ≤ x ^ 2 / 4 + g := by
    nlinarith only [sq_nonneg (|x| - 2 * Real.sqrt g),
      sq_abs x, Real.sq_sqrt hg]
  have hf' := abs_le.mp (hf.trans hj)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hd, hη'.1, sq_nonneg x]
  · linarith only [hd, hη'.2, sq_nonneg x]
  · linarith only [hξ'.1, hf'.1, hγ]

/-- The left-moving entropy is obtained by reflection and exchange of the invariants. -/
lemma meet_reflection {P : FluidPar} {ρ C : ℝ} {η ξ : MeetField}
    (hq : MeetQuadratic P ρ C η ξ) {x y dp dm fp fm g : ℝ}
    (hg : 0 ≤ g)
    (hp : MeetTracks ρ C η ξ x y dp fp g)
    (hm : MeetTracks ρ C η ξ (-y) (-x) dm (-fm) g) :
    MeetSeparatedAt (x ^ 2) (y ^ 2) dp dm fp fm g := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := meet_tracks_bounds hq hg hp
  have h := meet_tracks_bounds hq hg hm
  rw [neg_sq] at h
  exact ⟨hp₁, hp₂, h.1, h.2.1, hp₃, h.2.2⟩

def MeetDissipation (C₀ a b : ℝ) (F : Flow) : Prop :=
  (∫ t in a..b, sq (F.absDU 1) t) ≤ C₀ * (C₀ + (1 + C₀)) ∧
  (∫ t in a..b, (sq (F.absDU 2) t + sq (F.absDR 0) t +
    sq (F.absDR 1) t)) ≤ C₀ * (1 + C₀)

lemma meet_dissipation {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (hC₀ : 1 ≤ C₀)
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b) (hn : N t ≤ 1) :
    MeetDissipation C₀ t₀ t F := by
  have h₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have hc : 0 ≤ C₀ := by linarith
  have hN : 0 ≤ N t := h.N₀_pos.le.trans (h.N₀_le t ht)
  have hd : 0 ≤ ∫ s in t₀..t, Δ s :=
    intervalIntegral.integral_nonneg ht.1 (fun s _ => h.Δ_nonneg s)
  have hxi : XI t₀ N₀ N (∫ s in t₀..t, Δ s) t₀ t ≤ 1 + C₀ := by
    rw [XI, if_pos rfl]
    refine add_le_add (pow_le_one₀ h.N₀_pos.le h.N₀_lt.le) ?_
    calc
      _ ≤ 1 * (∫ s in t₀..t, Δ s) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hN hn) hd
      _ ≤ C₀ := by rw [one_mul]; exact h.Δ_le t ht
  constructor
  · exact (h.R1 t₀ h₀ t ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add (h.Δ_le t ht) hxi) hc)
  · exact (h.R2_int t₀ h₀ t ht).trans (mul_le_mul_of_nonneg_left hxi hc)

lemma meet_lam_nonneg {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) :
    0 ≤ Lam2 (N t₁) (N t₂) (∫ s in t₁..t₂, Δ s) := by
  have h₁ : 0 ≤ N t₁ := h.N₀_pos.le.trans (h.N₀_le t₁ ht₁)
  have h₂ : 0 ≤ N t₂ :=
    h.N₀_pos.le.trans (h.N₀_le t₂ ⟨ht₁.1.trans ht₂.1, ht₂.2⟩)
  have hd : 0 ≤ ∫ s in t₁..t₂, Δ s :=
    intervalIntegral.integral_nonneg ht₂.1 (fun s _ => h.Δ_nonneg s)
  unfold Lam2
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg (add_nonneg h₁ (mul_nonneg (Real.rpow_nonneg hd _) h₂))
      (sq_nonneg _))

noncomputable def meetEntropyFlux (P : FluidPar) (F : Flow) : MeetField :=
  fun t y => P.α * (dy F.S t y + dy F.p t y / F.p t y) + F.RS t y

noncomputable def meetDissField (F : Flow) : MeetField :=
  meetSq (F.absDU 1) +
    (meetSq (F.absDU 2) + meetSq (F.absDR 0) + meetSq (F.absDR 1))

noncomputable def meetDissConstant (C₀ : ℝ) : ℝ :=
  C₀ * (C₀ + (1 + C₀)) + C₀ * (1 + C₀)

lemma meet_budget_three {a b A : ℝ} {v w z : MeetField}
    (hv : MeetFinite a b (meetSq v))
    (hw : MeetFinite a b (meetSq w))
    (hz : MeetFinite a b (meetSq z))
    (h : (∫ t in a..b, (sq v t + sq w t + sq z t)) ≤ A) :
    MeetBudget a b (meetSq v + meetSq w + meetSq z) A := by
  refine ⟨fun t => sq v t + sq w t + sq z t, (hv.2.add hw.2).add hz.2, h, ?_⟩
  intro t ht
  have hi := hv.1 t ht
  have hj := hw.1 t ht
  have hk := hz.1 t ht
  refine ⟨(hi.add hj).add hk, ?_⟩
  change (∫ y, (meetSq v t y + meetSq w t y + meetSq z t y)) ≤
    (∫ y, meetSq v t y) + (∫ y, meetSq w t y) + (∫ y, meetSq z t y)
  have h₁ := integral_add (hi.add hj) hk
  have h₂ := integral_add hi hj
  simp only [Pi.add_apply] at h₁ h₂
  exact (h₁.trans (by rw [h₂])).le

lemma meet_diss_budget {C₀ a b : ℝ} {F : Flow}
    (hd : MeetDissipation C₀ a b F)
    (hu : MeetFinite a b (meetSq (F.absDU 1)))
    (hu₂ : MeetFinite a b (meetSq (F.absDU 2)))
    (hr : MeetFinite a b (meetSq (F.absDR 0)))
    (hr₁ : MeetFinite a b (meetSq (F.absDR 1))) :
    MeetBudget a b (meetDissField F) (meetDissConstant C₀) := by
  exact meetBudget_add
    (meetBudget_enlarge (meetBudget_of_finite hu) hd.1)
    (meet_budget_three hu₂ hr hr₁ hd.2)

lemma meet_diss_point (F : Flow) (t y : ℝ) :
    0 ≤ F.absDU 1 t y ∧
    0 ≤ F.absDR 0 t y ∧
    F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2 ≤ meetDissField F t y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Flow.absDU
    positivity
  · unfold Flow.absDR
    positivity
  · change F.absDU 1 t y ^ 2 + F.absDR 0 t y ^ 2 ≤
      F.absDU 1 t y ^ 2 +
        (F.absDU 2 t y ^ 2 + F.absDR 0 t y ^ 2 + F.absDR 1 t y ^ 2)
    linarith only [sq_nonneg (F.absDU 2 t y), sq_nonneg (F.absDR 1 t y)]

lemma meet_small_U {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (hC₀ : 1 ≤ C₀)
    (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t : ℝ} (ht : t ∈ Ico t₀ b) (hn : N t ≤ 1 / (2 * C₀))
    {s : ℝ} (hs : s ∈ Icc t₀ t) (y : ℝ) :
    F.absU s y ≤ 1 / 2 ∧ 1 / 2 ≤ F.p s y ∧ |F.S s y| ≤ 1 := by
  have hc : 0 < C₀ := by linarith
  have hs' : s ∈ Ico t₀ b := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hm := h.N_mono hs' ht hs.2
  have hn' := (le_div_iff₀ (show 0 < 2 * C₀ by positivity)).mp (hm.trans hn)
  have hu : F.absU s y ≤ 1 / 2 := by
    linarith only [(h.U_le s hs' y).1, hn']
  have hp : |F.p s y - 1| ≤ F.absU s y := by
    unfold Flow.absU Flow.p'
    linarith only [abs_nonneg (F.u s y), abs_nonneg (F.w₁ s y),
      abs_nonneg (F.w₂ s y), abs_nonneg (F.S s y)]
  have hS : |F.S s y| ≤ F.absU s y := by
    unfold Flow.absU
    linarith only [abs_nonneg (F.p' s y), abs_nonneg (F.u s y),
      abs_nonneg (F.w₁ s y), abs_nonneg (F.w₂ s y)]
  exact ⟨hu, by linarith only [(abs_le.mp (hp.trans hu)).1],
    by linarith only [hS, hu]⟩

structure MeetRegular (a b : ℝ) (d f : MeetField) : Prop where
  smooth_d : ∀ t ∈ Icc a b, ∀ y,
    ContDiffAt ℝ 1 (Function.uncurry d) (t, y)
  smooth_f : ∀ t ∈ Icc a b, ∀ y,
    ContDiffAt ℝ 1 (Function.uncurry f) (t, y)
  int_d : ∀ t ∈ Icc a b, Integrable (d t) volume
  bounded : ∃ D : ℝ, ∀ t ∈ Icc a b, ∀ y, d t y ≤ D
  flux_int : ∃ D : ℝ, MeetBudget a b (fun t y => |f t y|) D
  source_int : ∀ t ∈ Icc a b,
    Integrable (fun y => |dt d t y + dy f t y|) volume

structure MeetIdleRegular (a b : ℝ) (v j w : MeetField) : Prop where
  reg : MeetRegular a b (meetSq v) (meetIdleFlux v j)
  diff_t : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun s => v s y) t
  diff_v : ∀ t ∈ Icc a b, Differentiable ℝ (v t)
  diff_j : ∀ t ∈ Icc a b, Differentiable ℝ (j t)
  error_int : ∀ t ∈ Icc a b, Integrable (meetIdleError j t) volume
  finite : MeetFinite a b (meetSq v * w)

lemma meet_idle_source {a b : ℝ} {v j w : MeetField}
    (hr : MeetIdleRegular a b v j w) {t : ℝ} (ht : t ∈ Icc a b) (y : ℝ) :
    |dt (meetSq v) t y + dy (meetIdleFlux v j) t y| ≤
      dy v t y ^ 2 + j t y ^ 2 + 2 * |v t y| * |dt v t y - dy j t y| := by
  have hv := (hr.diff_t t ht y).hasDerivAt
  have hx := (hr.diff_v t ht y).hasDerivAt
  have hj := (hr.diff_j t ht y).hasDerivAt
  have hd : dt (meetSq v) t y =
      dt v t y * v t y + v t y * dt v t y := by
    have h := (hv.mul hv).deriv
    simp only [dt, meetSq, pow_two]
    exact h
  have hf : dy (meetIdleFlux v j) t y =
      -(2 * dy v t y * j t y + 2 * v t y * dy j t y) := by
    exact (((hx.const_mul 2).mul hj).neg).deriv
  rw [hd, hf]
  have he :
      dt v t y * v t y + v t y * dt v t y +
        -(2 * dy v t y * j t y + 2 * v t y * dy j t y) =
      2 * v t y * (dt v t y - dy j t y) + -(2 * dy v t y * j t y) := by
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith only [sq_nonneg (|dy v t y| - |j t y|),
    sq_abs (dy v t y), sq_abs (j t y)]

lemma meet_idle_of_budget {a b M : ℝ} {v j w G : MeetField}
    (hr : MeetIdleRegular a b v j w)
    (hm : ∀ t ∈ Icc a b, sq v t ≤ M)
    (hG : MeetBudget a b G M)
    (hpoint : ∀ t ∈ Icc a b, ∀ y,
      dy v t y ^ 2 + j t y ^ 2 + 2 * |v t y| * |dt v t y - dy j t y| ≤
        G t y ∧ 8 * j t y ^ 2 ≤ G t y) :
    MeetIdle a b v j w M := by
  refine ⟨?_, meetBudget_mono hG hr.error_int
    (fun t ht y => (hpoint t ht y).2), hr.finite⟩
  refine ⟨hr.reg.smooth_d, hr.reg.smooth_f, fun t _ y => sq_nonneg (v t y),
    fun t ht => ⟨hr.reg.int_d t ht, hm t ht⟩,
    hr.reg.bounded, hr.reg.flux_int, ?_⟩
  exact meetBudget_mono hG hr.reg.source_int fun t ht y =>
    (meet_idle_source hr ht y).trans (hpoint t ht y).1

lemma meet_entropy_flux_bound (P : FluidPar) (F : Flow) (t y : ℝ)
    (hp : 1 / 2 ≤ F.p t y) (hdy : dy F.p t y = dy F.p' t y) :
    |dy F.S t y| ≤ F.absDU 1 t y ∧
    |meetEntropyFlux P F t y| ≤ (2 * P.α + 1) * F.J t y := by
  have ha := P.α_pos
  have hu : |dy F.S t y| + |dy F.p t y| ≤ F.absDU 1 t y := by
    rw [hdy]
    change |dy F.S t y| + |dy F.p' t y| ≤
      |dy F.p' t y| + |dy F.u t y| + |dy F.w₁ t y| +
        |dy F.w₂ t y| + |dy F.S t y|
    linarith only [abs_nonneg (dy F.u t y), abs_nonneg (dy F.w₁ t y),
      abs_nonneg (dy F.w₂ t y)]
  have hr : |F.RS t y| ≤ F.absDR 0 t y := by
    change |F.RS t y| ≤ |F.Ru t y| + |F.R₁ t y| + |F.R₂ t y| + |F.RS t y|
    linarith only [abs_nonneg (F.Ru t y), abs_nonneg (F.R₁ t y),
      abs_nonneg (F.R₂ t y)]
  have hp' : 0 < F.p t y := by linarith
  have hdiv : |dy F.p t y / F.p t y| ≤ 2 * |dy F.p t y| := by
    rw [abs_div, abs_of_pos hp']
    apply (div_le_iff₀ hp').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (dy F.p t y))]
  have hd : |dy F.S t y + dy F.p t y / F.p t y| ≤ 2 * F.absDU 1 t y := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hu, hdiv, abs_nonneg (dy F.S t y)]
  obtain ⟨hu₀, hr₀, _⟩ := meet_diss_point F t y
  refine ⟨by linarith only [hu, abs_nonneg (dy F.p t y)], ?_⟩
  unfold meetEntropyFlux Flow.J
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos ha]
  have h₁ := mul_le_mul_of_nonneg_left hd ha.le
  linarith only [h₁, hr, hu₀, mul_nonneg ha.le hr₀]

lemma meet_entropy_scalar {u r G j v z s C D : ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hG : u ^ 2 + r ^ 2 ≤ G)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hj : |j| ≤ D * (u + r)) (hv : |v| ≤ 1)
    (hz : |z| ≤ u) (hs : |s| ≤ C * (u * (u + r))) :
    z ^ 2 + j ^ 2 + 2 * |v| * |s| ≤ (1 + 16 * D ^ 2 + 4 * C) * G ∧
      8 * j ^ 2 ≤ (1 + 16 * D ^ 2 + 4 * C) * G := by
  have hG₀ : 0 ≤ G := by nlinarith only [hG, sq_nonneg u, sq_nonneg r]
  have hJ : (u + r) ^ 2 ≤ 2 * G := by
    nlinarith only [hG, sq_nonneg (u - r)]
  have hj₂ : j ^ 2 ≤ 2 * D ^ 2 * G := by
    have h₁ := mul_self_le_mul_self (abs_nonneg j) hj
    have h₂ := mul_le_mul_of_nonneg_left hJ (sq_nonneg D)
    nlinarith only [h₁, h₂, sq_abs j]
  have hz₂ : z ^ 2 ≤ G := by
    have h₁ := mul_self_le_mul_self (abs_nonneg z) hz
    nlinarith only [h₁, sq_abs z, hG, sq_nonneg r]
  have hsrc : |s| ≤ 2 * C * G := by
    have h₁ : u * (u + r) ≤ 2 * G := by
      nlinarith only [hJ, mul_nonneg hr (add_nonneg hu hr)]
    linarith only [hs, mul_le_mul_of_nonneg_left h₁ hC]
  have hvs := mul_le_mul_of_nonneg_right hv (abs_nonneg s)
  have hD' := mul_nonneg (sq_nonneg D) hG₀
  have hC' := mul_nonneg hC hG₀
  constructor
  · linarith only [hz₂, hj₂, hsrc, hvs, hD']
  · linarith only [hj₂, hG₀, hC']

lemma meet_tilde_scalar (α x y z : ℝ) :
    x ^ 2 + (α * x + y + z) ^ 2 ≤
      (1 + 8 * (α ^ 2 + 2)) * (x ^ 2 + y ^ 2 + z ^ 2) ∧
    8 * (α * x + y + z) ^ 2 ≤
      (1 + 8 * (α ^ 2 + 2)) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have h : (α * x + y + z) ^ 2 ≤ (α ^ 2 + 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith only [sq_nonneg (α * y - x), sq_nonneg (α * z - x),
      sq_nonneg (y - z)]
  have h₀ : 0 ≤ (α ^ 2 + 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by positivity
  constructor
  · linarith only [h, h₀, sq_nonneg y, sq_nonneg z]
  · linarith only [h, sq_nonneg x, sq_nonneg y, sq_nonneg z]

noncomputable def meetWaveWeight (P : FluidPar) (F : Flow) : MeetField :=
  meetSq (F.rp P) + meetSq (F.rm P)

noncomputable def meetTildeField (P : FluidPar) (F : Flow) : MeetField :=
  meetSq (dy^[2] (F.St P)) + meetSq (dy (F.Ft P)) + meetSq F.src

structure MeetStationaryRegular (P : FluidPar) (F : Flow)
    (a b : ℝ) : Prop where
  entropy : MeetIdleRegular a b F.S (meetEntropyFlux P F) (meetWaveWeight P F)
  tilde : MeetIdleRegular a b (dy (F.St P)) (dt (F.St P)) (meetWaveWeight P F)
  int_U : ∀ t ∈ Icc a b, Integrable (meetSq F.absU t) volume
  int_U₁ : MeetFinite a b (meetSq (F.absDU 1))
  int_U₂ : MeetFinite a b (meetSq (F.absDU 2))
  int_R : MeetFinite a b (meetSq (F.absDR 0))
  int_R₁ : MeetFinite a b (meetSq (F.absDR 1))
  int_St : MeetFinite a b (meetSq (dy^[2] (F.St P)))
  int_Ft : MeetFinite a b (meetSq (dy (F.Ft P)))
  int_src : MeetFinite a b (meetSq F.src)
  pressure : ∀ t ∈ Icc a b, ∀ y, dy F.p t y = dy F.p' t y
  commute : ∀ t ∈ Icc a b, ∀ y,
    dt (dy (F.St P)) t y = dy (dt (F.St P)) t y
  eq_St : ∀ t ∈ Icc a b, ∀ y,
    dt (F.St P) t y =
      P.α * (dy^[2] (F.St P)) t y + dy (F.Ft P) t y + F.src t y

end MeetWork

end DiffusionWaves
