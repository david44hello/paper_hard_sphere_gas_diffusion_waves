-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxI

public import DiffusionWaves.Fluid.MeetAcousticAuxD

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork MeetWork.AcousticAux

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ} {f f' g W W' : ℝ → ℝ → ℝ}

/- Functions with an integrable majorant for all times. -/

structure Maj (K : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ s ∈ K, Measurable (f s)
  maj : ∃ A : ℝ → ℝ, Integrable A volume ∧ ∀ s ∈ K, ∀ y, |f s y| ≤ A y

lemma Maj.integrable (hf : Maj K f) {s : ℝ} (hs : s ∈ K) : Integrable (f s) volume := by
  obtain ⟨A, hA, ha⟩ := hf.maj
  exact hA.mono' (hf.meas s hs).aestronglyMeasurable (Eventually.of_forall (ha s hs))

lemma Maj.add (hf : Maj K f) (hg : Maj K g) : Maj K (fun s y => f s y + g s y) := by
  obtain ⟨A, hA, ha⟩ := hf.maj
  obtain ⟨B, hB, hb⟩ := hg.maj
  exact ⟨fun s hs => (hf.meas s hs).add (hg.meas s hs), fun y => A y + B y, hA.add hB,
    fun s hs y => (abs_add_le _ _).trans (add_le_add (ha s hs y) (hb s hs y))⟩

lemma Maj.mulb (hf : Maj K f) (hg : Bd K g) : Maj K (fun s y => f s y * g s y) := by
  obtain ⟨A, hA, ha⟩ := hf.maj
  obtain ⟨M, hM, hm⟩ := hg.bdd
  refine ⟨fun s hs => (hf.meas s hs).mul (hg.meas s hs), fun y => A y * M, hA.mul_const M, ?_⟩
  intro s hs y
  rw [abs_mul]
  exact mul_le_mul (ha s hs y) (hm s hs y) (abs_nonneg _) ((abs_nonneg _).trans (ha s hs y))

lemma Env.maj_mul (hf : Env K f) (hg : Env K g) : Maj K (fun s y => f s y * g s y) :=
  ⟨fun s hs => (hf.meas s hs).mul (hg.meas s hs), hf.pair hg⟩

lemma Maj.of_le (hg : Maj K g) (hm : ∀ s ∈ K, Measurable (f s)) {c : ℝ}
    (hle : ∀ s ∈ K, ∀ y, |f s y| ≤ c * g s y) : Maj K f := by
  obtain ⟨A, hA, ha⟩ := hg.maj
  refine ⟨hm, fun y => |c| * A y, hA.const_mul _, fun s hs y => (hle s hs y).trans ?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha s hs y) (abs_nonneg _)

/-- The derivative in the time of an integral of two factors. -/
lemma deriv_double (hK : IsOpen K) {t : ℝ} (ht : t ∈ K) (hf : Maj K f) (hf' : Maj K f')
    (hd : ∀ s ∈ K, ∀ y, HasDerivAt (fun r => f r y) (f' s y) s) (hW : Bd K W) (hW' : Bd K W')
    (hw : ∀ s ∈ K, ∀ y, HasDerivAt (fun r => W r y) (W' s y) s) :
    Integrable (fun y => f' t y * W t y + f t y * W' t y) volume ∧
    HasDerivAt (fun s => ∫ y, f s y * W s y) (∫ y, (f' t y * W t y + f t y * W' t y)) t := by
  have h₁ := hf.mulb hW
  have h₂ := (hf'.mulb hW).add (hf.mulb hW')
  obtain ⟨A, hA, ha⟩ := h₂.maj
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => f s y * W s y) (F' := fun s y => f' s y * W s y + f s y * W' s y)
    (bound := A) (hK.mem_nhds ht) ?_ (h₁.integrable ht) ?_ ?_ hA ?_
  · filter_upwards [hK.mem_nhds ht] with s hs
    exact (h₁.integrable hs).aestronglyMeasurable
  · exact (h₂.integrable ht).aestronglyMeasurable
  · filter_upwards with y s hs
    exact ha s hs y
  · filter_upwards with y s hs
    exact (hd s hs y).mul (hw s hs y)

lemma integrable_mul_bd {a w : ℝ → ℝ} (hi : Integrable a volume)
    (hw : Bd (univ : Set ℝ) (fun _ => w)) : Integrable (fun y => a y * w y) volume := by
  obtain ⟨M, hM, hm⟩ := hw.bdd
  refine (hi.abs.mul_const M).mono'
    (hi.aestronglyMeasurable.mul (hw.meas 0 (mem_univ _)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hm 0 (mem_univ _) y) (abs_nonneg _)

/-- The integral of the derivative of a product with an integrable factor is zero. -/
lemma flux_one {a a' w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt a (a' y) y) (hi : Integrable a volume)
    (hi' : Integrable a' volume) (hw : SpB w w') : Zer (fun y => a' y * w y + a y * w' y) := by
  have h : Integrable (fun y => a' y * w y + a y * w' y) volume :=
    (integrable_mul_bd hi' hw.bd).add (integrable_mul_bd hi hw.bdd)
  exact ⟨h, integral_eq_zero_of_hasDerivAt_of_integrable
    (fun y => (hd y).mul (hw.der y)) h (integrable_mul_bd hi hw.bd)⟩

/-- The function moves little in a short time. -/
lemma near_small (hK : IsOpen K) {t : ℝ} (ht : t ∈ K) (hf : Nice K f f') {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, Ioo (t - r) (t + r) ⊆ K ∧ ∀ s ∈ Ioo (t - r) (t + r), ∀ y, |f s y - f t y| ≤ c := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK t ht
  obtain ⟨M, hM, hm⟩ := hf.envt.bdd
  let r := min ε (c / (M + 1))
  have hr : 0 < r := lt_min hε (by positivity)
  have hr₂ : M * r ≤ c := by
    have h : r ≤ c / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hr, hM]
  have hsub : Ioo (t - r) (t + r) ⊆ K := by
    intro s hs
    apply hball
    have h : r ≤ ε := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨r, hr, hsub, fun s hs y => ?_⟩
  have h : ‖f s y - f t y‖ ≤ M * ‖s - t‖ :=
    (convex_Ioo (t - r) (t + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => f s y) (f' := fun s => f' s y)
      (fun q hq => (hf.der q (hsub hq) y).hasDerivWithinAt)
      (fun q hq => hm q (hsub hq) y) ⟨by linarith, by linarith⟩ hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h₁ : |s - t| ≤ r := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact (h.trans (mul_le_mul_of_nonneg_left h₁ hM)).trans hr₂

namespace StageSlab

lemma Good.mono {I : StageSlab P C₀} (hK : I.Good K) {K' : Set ℝ} (ho : IsOpen K') (h : K' ⊆ K) :
    I.Good K' :=
  ⟨ho, h.trans hK.2.1, fun s hs => hK.2.2.1 s (h hs), fun f hf j => (hK.2.2.2 f hf j).mono h⟩

/-- A short interval of times on which the waves stay small. -/
lemma exists_near (I : StageSlab P C₀) (hC : 0 ≤ C₀) (hn : C₀ * I.n ≤ 1 / 2) {D c : ℝ}
    (hw : I.Waves D) (hc : 0 < c) (hD : D * I.n ≤ c) {t : ℝ} (ht : t ∈ I.times) :
    ∃ K, t ∈ K ∧ I.Good K ∧ ∀ s ∈ K, ∀ w y, |I.wave w s y| ≤ 2 * c := by
  obtain ⟨K, htK, hK⟩ := I.exists_good hC hn ht
  obtain ⟨r₁, h₁, s₁, b₁⟩ := near_small hK.1 htK (I.wave_nice hK true) hc
  obtain ⟨r₂, h₂, s₂, b₂⟩ := near_small hK.1 htK (I.wave_nice hK false) hc
  have m₁ : min r₁ r₂ ≤ r₁ := min_le_left _ _
  have m₂ : min r₁ r₂ ≤ r₂ := min_le_right _ _
  have m₀ : 0 < min r₁ r₂ := lt_min h₁ h₂
  have i₁ : Ioo (t - min r₁ r₂) (t + min r₁ r₂) ⊆ Ioo (t - r₁) (t + r₁) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have i₂ : Ioo (t - min r₁ r₂) (t + min r₁ r₂) ⊆ Ioo (t - r₂) (t + r₂) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨Ioo (t - min r₁ r₂) (t + min r₁ r₂), ⟨by linarith, by linarith⟩,
    hK.mono isOpen_Ioo (i₁.trans s₁), fun s hs w y => ?_⟩
  have h₀ := (((hw t ht w).2 y).2.1).trans hD
  have h : |I.wave w s y - I.wave w t y| ≤ c := by
    cases w
    · exact b₂ s (i₂ hs) y
    · exact b₁ s (i₁ hs) y
  have h' := abs_add_le (I.wave w s y - I.wave w t y) (I.wave w t y)
  rw [sub_add_cancel] at h'
  linarith only [h, h', h₀]

end StageSlab

namespace StageSetup

/-- The square on which the entropy is defined. -/
def box (B : StageSetup P C₀) : Set (ℝ × ℝ) := Ioo (-B.ρ) B.ρ ×ˢ Ioo (-B.ρ) B.ρ

lemma box_open (B : StageSetup P C₀) : IsOpen B.box := isOpen_Ioo.prod isOpen_Ioo

lemma η_smooth (B : StageSetup P C₀) : PlaneSmooth B.box B.η :=
  fun z hz => (B.entropy.smooth_η z hz).contDiffAt (B.box_open.mem_nhds hz)

lemma ξ_smooth (B : StageSetup P C₀) : PlaneSmooth B.box B.ξ :=
  fun z hz => (B.entropy.smooth_ξ z hz).contDiffAt (B.box_open.mem_nhds hz)

lemma mem_box (B : StageSetup P C₀) {a b : ℝ} (ha : |a| ≤ B.ρ / 2) (hb : |b| ≤ B.ρ / 2) :
    (a, b) ∈ B.box := by
  have h := B.ρ_pos
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩

/-- The sizes of the entropy, of its flux and of its derivatives. -/
lemma sizes (B : StageSetup P C₀) {a b : ℝ} (h : (a, b) ∈ B.box) :
    (|B.η a b - a ^ 20| ≤ |B.G| * (|a| + |b|) ^ 21 ∧
      |B.ξ a b - Real.sqrt P.γ * a ^ 20| ≤ |B.G| * (|a| + |b|) ^ 21) ∧
    (|dt B.η a b - 20 * a ^ 19| ≤ |B.G| * (|a| + |b|) ^ 20 ∧
      |dy B.η a b| ≤ |B.G| * (|a| + |b|) ^ 20) ∧
    |dt (dt B.η) a b - 380 * a ^ 18| ≤ |B.G| * (|a| + |b|) ^ 19 ∧
      |dt (dy B.η) a b| ≤ |B.G| * (|a| + |b|) ^ 19 ∧
      |dy (dy B.η) a b| ≤ |B.G| * (|a| + |b|) ^ 19 := by
  have ha : a ∈ Ioo (-B.ρ) B.ρ := h.1
  have hb : b ∈ Ioo (-B.ρ) B.ρ := h.2
  have up : ∀ {x : ℝ} {j : ℕ}, x ≤ B.G * (|a| + |b|) ^ j → x ≤ |B.G| * (|a| + |b|) ^ j :=
    fun h => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  obtain ⟨m₁, m₂⟩ := B.entropy.main a ha b hb
  have m₃ := B.entropy.deriv_p a ha b hb
  have m₄ := B.entropy.deriv_m a ha b hb
  obtain ⟨m₅, m₆, m₇⟩ := B.entropy.second a ha b hb
  norm_num at m₃ m₅
  exact ⟨⟨up m₁, up m₂⟩, ⟨up m₃, up m₄⟩, up m₅, up m₆, up m₇⟩

/-- One constant for all functions of the waves. -/
lemma exists_bound (B : StageSetup P C₀) : ∃ N : ℝ, 0 ≤ N ∧ ∀ a b : ℝ,
    |a| ≤ B.ρ / 2 → |b| ≤ B.ρ / 2 →
    (|B.η a b| ≤ N * ((|a| + |b|) * (|a| + |b|)) ∧ |B.ξ a b| ≤ N * ((|a| + |b|) * (|a| + |b|))) ∧
    (|dt B.η a b| ≤ N * (|a| + |b|) ∧ |dy B.η a b| ≤ N * (|a| + |b|)) ∧
    |dt (dt B.η) a b| ≤ N ∧ |dt (dy B.η) a b| ≤ N ∧ |dy (dy B.η) a b| ≤ N := by
  have hρ := B.ρ_pos
  have hs := Real.sqrt_nonneg P.γ
  refine ⟨(400 + Real.sqrt P.γ) * B.ρ ^ 18 + |B.G| * B.ρ ^ 19, by positivity, ?_⟩
  intro a b ha hb
  obtain ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩, m₅, m₆, m₇⟩ := B.sizes (B.mem_box ha hb)
  let T := |a| + |b|
  have hT : 0 ≤ T := by unfold T; positivity
  have hT' : T ≤ B.ρ := by unfold T; linarith only [ha, hb]
  have aT : |a| ≤ T := by unfold T; linarith only [abs_nonneg b]
  have p₁ : T ^ 18 ≤ B.ρ ^ 18 := pow_le_pow_left₀ hT hT' 18
  have p₂ : T ^ 19 ≤ B.ρ ^ 19 := pow_le_pow_left₀ hT hT' 19
  have q : ∀ (c x : ℝ) (j : ℕ), 0 ≤ c → c ≤ 400 + Real.sqrt P.γ →
      |x - c * a ^ (18 + j)| ≤ |B.G| * T ^ (19 + j) →
      |x| ≤ ((400 + Real.sqrt P.γ) * B.ρ ^ 18 + |B.G| * B.ρ ^ 19) * T ^ j := by
    intro c x j hc hc' hx
    have h₁ := abs_add_le (x - c * a ^ (18 + j)) (c * a ^ (18 + j))
    rw [sub_add_cancel, abs_mul c, abs_of_nonneg hc, abs_pow] at h₁
    have h₂ : |a| ^ (18 + j) ≤ B.ρ ^ 18 * T ^ j := by
      refine (pow_le_pow_left₀ (abs_nonneg _) aT _).trans ?_
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right p₁ (pow_nonneg hT j)
    have h₃ : T ^ (19 + j) ≤ B.ρ ^ 19 * T ^ j := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right p₂ (pow_nonneg hT j)
    have h₄ := mul_le_mul hc' h₂ (by positivity) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg B.G)
    linarith only [h₁, h₄, h₅, hx]
  have o₁ := q 1 (B.η a b) 2 zero_le_one (by linarith) (by rw [one_mul]; exact m₁)
  have o₂ := q (Real.sqrt P.γ) (B.ξ a b) 2 hs (by linarith) m₂
  have o₃ := q 20 (dt B.η a b) 1 (by norm_num) (by linarith) m₃
  have o₄ := q 0 (dy B.η a b) 1 le_rfl (by linarith) (by rw [zero_mul, sub_zero]; exact m₄)
  have o₅ := q 380 (dt (dt B.η) a b) 0 (by norm_num) (by linarith) m₅
  have o₆ := q 0 (dt (dy B.η) a b) 0 le_rfl (by linarith) (by rw [zero_mul, sub_zero]; exact m₆)
  have o₇ := q 0 (dy (dy B.η) a b) 0 le_rfl (by linarith) (by rw [zero_mul, sub_zero]; exact m₇)
  rw [pow_two] at o₁ o₂
  rw [pow_one] at o₃ o₄
  rw [pow_zero, mul_one] at o₅ o₆ o₇
  exact ⟨⟨o₁, o₂⟩, ⟨o₃, o₄⟩, o₅, o₆, o₇⟩

end StageSetup

namespace StageSlab

/-- The two arguments of the entropy. -/
noncomputable def first (I : StageSlab P C₀) (w : Bool) (s y : ℝ) : ℝ := stageSign w * I.wave w s y

noncomputable def second (I : StageSlab P C₀) (w : Bool) (s y : ℝ) : ℝ :=
  stageSign w * I.wave (!w) s y

/-- A function of the two waves. -/
noncomputable def at₂ (I : StageSlab P C₀) (w : Bool) (φ : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  φ (I.first w s y) (I.second w s y)

lemma abs_sign (w : Bool) : |stageSign w| = 1 := by cases w <;> norm_num [stageSign]

lemma abs_first (I : StageSlab P C₀) (w : Bool) (s y : ℝ) : |I.first w s y| = |I.wave w s y| := by
  unfold first
  rw [abs_mul, abs_sign, one_mul]

lemma abs_second (I : StageSlab P C₀) (w : Bool) (s y : ℝ) :
    |I.second w s y| = |I.wave (!w) s y| := by
  unfold second
  rw [abs_mul, abs_sign, one_mul]

/-- The waves stay in the smaller square. -/
def Inside (I : StageSlab P C₀) (B : StageSetup P C₀) (K : Set ℝ) : Prop :=
  ∀ s ∈ K, ∀ w y, |I.wave w s y| ≤ B.ρ / 2

variable {I : StageSlab P C₀} {B : StageSetup P C₀}

lemma Inside.mem (hi : I.Inside B K) {s : ℝ} (hs : s ∈ K) (w : Bool) (y : ℝ) :
    (I.first w s y, I.second w s y) ∈ B.box :=
  B.mem_box (by rw [abs_first]; exact hi s hs w y) (by rw [abs_second]; exact hi s hs (!w) y)

lemma first_nice (hK : I.Good K) (w : Bool) :
    Nice K (I.first w) (fun s y => stageSign w * dt (I.wave w) s y) :=
  (I.wave_nice hK w).smul _

lemma second_nice (hK : I.Good K) (w : Bool) :
    Nice K (I.second w) (fun s y => stageSign w * dt (I.wave (!w)) s y) :=
  (I.wave_nice hK (!w)).smul _

lemma first_sp (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (I.first w t) (fun y => stageSign w * dy (I.wave w) t y) :=
  (I.sp_wave hK ht w).smul _

lemma second_sp (hK : I.Good K) {t : ℝ} (ht : t ∈ K) (w : Bool) :
    Sp (I.second w t) (fun y => stageSign w * dy (I.wave (!w)) t y) :=
  (I.sp_wave hK ht (!w)).smul _

lemma at₂_time (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {φ : ℝ → ℝ → ℝ}
    (hφ : PlaneSmooth B.box φ) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    HasDerivAt (fun r => I.at₂ w φ r y)
      (I.at₂ w (dt φ) s y * (stageSign w * dt (I.wave w) s y) +
        I.at₂ w (dy φ) s y * (stageSign w * dt (I.wave (!w)) s y)) s :=
  chain_curve (X := fun r => I.first w r y) (Z := fun r => I.second w r y)
    ((hφ _ (hi.mem hs w y)).differentiableAt (by simp))
    ((first_nice hK w).der s hs y) ((second_nice hK w).der s hs y)

lemma at₂_space (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {φ : ℝ → ℝ → ℝ}
    (hφ : PlaneSmooth B.box φ) {s : ℝ} (hs : s ∈ K) (y : ℝ) :
    HasDerivAt (I.at₂ w φ s)
      (I.at₂ w (dt φ) s y * (stageSign w * dy (I.wave w) s y) +
        I.at₂ w (dy φ) s y * (stageSign w * dy (I.wave (!w)) s y)) y :=
  chain_curve (X := I.first w s) (Z := I.second w s)
    ((hφ _ (hi.mem hs w y)).differentiableAt (by simp))
    ((first_sp hK hs w).der y) ((second_sp hK hs w).der y)

lemma at₂_meas (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {φ : ℝ → ℝ → ℝ}
    (hφ : PlaneSmooth B.box φ) : ∀ s ∈ K, Measurable (I.at₂ w φ s) :=
  fun _ hs => (continuous_iff_continuousAt.mpr
    fun y => (at₂_space hK hi w hφ hs y).continuousAt).measurable

/-- The sum of the two sizes. -/
lemma total_env (hK : I.Good K) (w : Bool) :
    Env K (fun s y => |I.first w s y| + |I.second w s y|) :=
  (first_nice hK w).env.abs.add (second_nice hK w).env.abs

lemma at₂_bd (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {φ : ℝ → ℝ → ℝ}
    (hφ : PlaneSmooth B.box φ) {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ a b, |a| ≤ B.ρ / 2 → |b| ≤ B.ρ / 2 → |φ a b| ≤ N) : Bd K (I.at₂ w φ) :=
  ⟨at₂_meas hK hi w hφ, N, hN, fun s hs y =>
    hb _ _ (by rw [abs_first]; exact hi s hs w y) (by rw [abs_second]; exact hi s hs (!w) y)⟩

lemma at₂_env (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {φ : ℝ → ℝ → ℝ}
    (hφ : PlaneSmooth B.box φ) {N : ℝ}
    (hb : ∀ a b, |a| ≤ B.ρ / 2 → |b| ≤ B.ρ / 2 → |φ a b| ≤ N * (|a| + |b|)) :
    Env K (I.at₂ w φ) := by
  refine ((total_env hK w).smul N).of_le (at₂_meas hK hi w hφ) (fun s hs y => ?_)
  exact (hb _ _ (by rw [abs_first]; exact hi s hs w y)
    (by rw [abs_second]; exact hi s hs (!w) y)).trans (le_abs_self _)

lemma at₂_maj (hK : I.Good K) (hi : I.Inside B K) (w : Bool) {φ : ℝ → ℝ → ℝ}
    (hφ : PlaneSmooth B.box φ) {N : ℝ}
    (hb : ∀ a b, |a| ≤ B.ρ / 2 → |b| ≤ B.ρ / 2 → |φ a b| ≤ N * ((|a| + |b|) * (|a| + |b|))) :
    Maj K (I.at₂ w φ) :=
  ((total_env hK w).maj_mul (total_env hK w)).of_le (at₂_meas hK hi w hφ) (c := N)
    (fun s hs y => hb _ _ (by rw [abs_first]; exact hi s hs w y)
      (by rw [abs_second]; exact hi s hs (!w) y))

end StageSlab

end StageWork

end DiffusionWaves
