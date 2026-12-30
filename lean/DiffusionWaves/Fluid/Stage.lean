-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageEntropy

public import DiffusionWaves.Fluid.Meetings

public import DiffusionWaves.Fluid.Supremum

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

variable {P : FluidPar} {C₀ : ℝ}

namespace StageWork

lemma stage_entropy_balance (B : StageSetup P C₀) :
    B.Uniform B.EnergyEstimate := by
  obtain ⟨D, hD, hw⟩ := stage_waves B
  have hr := B.energyRadius_pos
  unfold StageSetup.Uniform
  filter_upwards [hw, stage_entropy_rate B,
    eventually_ge_atTop (B.A + 2),
    eventually_ge_atTop (2 * D / B.energyRadius),
    eventually_gt_atTop (0 : ℝ)] with L hW hR hL hD' hL₀
  intro I hn hs t ht
  have h₁ := (div_le_iff₀ hr).mp hD'
  have h₂ := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
  have h₃ := mul_le_mul_of_nonneg_right h₁ I.n_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₅ : 2 * D * I.n ≤ B.energyRadius := by
    nlinarith only [h₃, h₄, hr]
  have hw' := hW I hn hs
  have hsmall : ∀ y, |I.F.rp P t y| + |I.F.rm P t y| ≤ B.energyRadius := by
    intro y
    have hp : |I.F.rp P t y| ≤ D * I.n := ((hw' t ht true).2 y).2.1
    have hm : |I.F.rm P t y| ≤ D * I.n := ((hw' t ht false).2 y).2.1
    linarith only [hp, hm, h₅]
  obtain ⟨hl, hu⟩ := B.energy_comparison I hD hw' (B.smooth I hn) ht hsmall
  obtain ⟨hd, he⟩ := hR I hn hs t ht
  exact ⟨hd, hl, hu.trans (mul_le_mul_of_nonneg_right hL (I.Y_nonneg t)), he⟩

def StageBalance (L : ℝ) (I : StageSlab P C₀) (H : ℝ → ℝ) : Prop :=
  ∀ t ∈ I.times,
    DifferentiableAt ℝ H t ∧
    I.Y t ≤ H t + 7 * L * I.X ∧
    H t ≤ 7 * L * (I.Y t + I.X) ∧
    deriv H t + I.d t ≤ 7 * L * I.cost t

lemma stage_balance (B : StageSetup P C₀) :
    B.Uniform (fun L I => StageBalance L I (B.functional I)) := by
  unfold StageSetup.Uniform
  filter_upwards [stage_products B, stage_entropy_balance B,
    eventually_ge_atTop (1 : ℝ)] with L hK hE hL
  intro I hn hs t ht
  obtain ⟨hdK, hbK, heK⟩ := hK I hn hs t ht
  obtain ⟨hdE, hlE, huE, heE⟩ := hE I hn hs t ht
  have hL₀ : 0 < L := by linarith
  have hn' : 7 * L * I.n ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 7 * L)).mp hs
    linarith only [h]
  have hn'' : 6 * L * I.n ≤ 1 := by
    have h := mul_nonneg hL₀.le I.n_pos.le
    nlinarith only [hn', h]
  have hy := I.Y_nonneg t
  have hx := I.X_nonneg
  have hb : |stageSix (B.correction I) t| ≤ 6 * L * I.X + I.Y t := by
    have h := mul_le_mul_of_nonneg_right hn'' hy
    apply hbK.trans
    nlinarith only [h]
  have hl := (abs_le.mp hb).1
  have hu := (abs_le.mp hb).2
  have hx' := mul_nonneg hL₀.le hx
  have hy' := mul_le_mul_of_nonneg_right hL hy
  unfold StageSetup.functional
  refine ⟨hdE.add hdK, ?_, ?_, ?_⟩
  · rw [Pi.add_apply]
    nlinarith only [hlE, hl, hx']
  · rw [Pi.add_apply]
    nlinarith only [huE, hu, hx', hy', hy]
  · rw [deriv_add hdE hdK]
    have hc := B.cancellation I t
    nlinarith only [heE, heK, hc]

lemma stage_absorb_dissipation (R e d m : ℝ) (hR : 0 < R)
    (he : (1 / R) * e ≤ (1 / R) ^ 2 * d + m) :
    R * e ≤ d + R ^ 2 * m := by
  have h := mul_le_mul_of_nonneg_left he (sq_nonneg R)
  calc
    R * e = R ^ 2 * (1 / R * e) := by field_simp
    _ ≤ R ^ 2 * ((1 / R) ^ 2 * d + m) := h
    _ = d + R ^ 2 * m := by
      field_simp
      <;> ring

lemma stage_antitone {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, ∃ v : ℝ, HasDerivAt f v t ∧ v ≤ 0) :
    AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · intro t ht
    obtain ⟨v, hv, _⟩ := h t ht
    exact hv.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨v, hv, _⟩ := h t (interior_subset ht)
    exact hv.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨v, hv, hv'⟩ := h t (interior_subset ht)
    rw [hv.deriv]
    exact hv'

lemma stage_gronwall (I : StageSlab P C₀) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (H : ℝ → ℝ)
    (hk : StagePrimitive I I.k M)
    (hm : StagePrimitive I I.m (M * I.X))
    (hH : ∀ t ∈ I.times,
      DifferentiableAt ℝ H t ∧
      I.Y t ≤ H t + R * I.X ∧
      H t ≤ R * (I.Y t + I.X) ∧
      deriv H t ≤ R ^ 2 * I.m t + R * I.k t * (I.Y t + I.X)) :
    ∀ t ∈ I.times, I.Y t ≤
      Real.exp (R * M) * (2 * R + 1 + R ^ 2 * M) * (I.Y I.t₁ + I.X) := by
  obtain ⟨p, hp₀, hp⟩ := hk
  obtain ⟨q, hq₀, hq⟩ := hm
  let G : ℝ → ℝ := fun s => H s + (R + 1) * I.X
  let W : ℝ → ℝ := fun s => Real.exp (-R * p s)
  let Z : ℝ → ℝ := fun s => W s * G s - R ^ 2 * q s
  have hZ : AntitoneOn Z (Icc I.t₁ I.t₂) := by
    apply stage_antitone
    intro s hs
    obtain ⟨hpd, hp₁, _⟩ := hp s hs
    obtain ⟨hqd, _, _⟩ := hq s hs
    obtain ⟨hHd, hHl, _, hHe⟩ := hH s hs
    have hGd : HasDerivAt G (deriv H s) s := by
      exact hHd.hasDerivAt.add_const _
    have hWd : HasDerivAt W (W s * (-R * I.k s)) s := by
      exact (hpd.const_mul (-R)).exp
    have hd : HasDerivAt Z
        ((W s * (-R * I.k s)) * G s + W s * deriv H s - R ^ 2 * I.m s) s := by
      exact (hWd.mul hGd).sub (hqd.const_mul (R ^ 2))
    refine ⟨_, hd, ?_⟩
    have hw : 0 ≤ W s := (Real.exp_pos _).le
    have hw' : W s ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) hp₁
    have hg : I.Y s + I.X ≤ G s := by
      unfold G
      linarith only [hHl]
    have hk' := mul_nonneg hR.le (I.k_nonneg s)
    have hh : deriv H s - R * I.k s * G s ≤ R ^ 2 * I.m s := by
      have h := mul_le_mul_of_nonneg_left hg hk'
      linarith only [hHe, h]
    have h₁ := mul_le_mul_of_nonneg_left hh hw
    have h₂ := mul_le_mul_of_nonneg_right hw'
      (mul_nonneg (sq_nonneg R) (I.m_nonneg s))
    nlinarith only [h₁, h₂]
  intro t ht
  have ht₁ : I.t₁ ∈ I.times := ⟨le_rfl, I.ht₂.1⟩
  have hz := hZ ht₁ ht ht.1
  have hz₀ : Z I.t₁ = G I.t₁ := by
    simp [Z, W, hp₀, hq₀]
  rw [hz₀] at hz
  obtain ⟨_, _, hp₂⟩ := hp t ht
  obtain ⟨_, _, hq₂⟩ := hq t ht
  have hG₀ : G I.t₁ ≤ (2 * R + 1) * (I.Y I.t₁ + I.X) := by
    have h := (hH I.t₁ ht₁).2.2.1
    have hy := I.Y_nonneg I.t₁
    have hy' := mul_nonneg hR.le hy
    unfold G
    nlinarith only [h, hy, hy']
  have hGt : I.Y t ≤ G t := by
    have h := (hH t ht).2.1
    have hx := I.X_nonneg
    unfold G
    linarith only [h, hx]
  have hw : 0 ≤ W t := (Real.exp_pos _).le
  have hW : W t * I.Y t ≤
      (2 * R + 1 + R ^ 2 * M) * (I.Y I.t₁ + I.X) := by
    have h₁ := mul_le_mul_of_nonneg_left hGt hw
    have h₂ := mul_le_mul_of_nonneg_left hq₂ (sq_nonneg R)
    have h₃ := mul_nonneg (mul_nonneg (sq_nonneg R) hM) (I.Y_nonneg I.t₁)
    unfold Z at hz
    nlinarith only [h₁, h₂, h₃, hz, hG₀]
  have he : Real.exp (R * p t) ≤ Real.exp (R * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp₂ hR.le)
  calc
    I.Y t = Real.exp (R * p t) * (W t * I.Y t) := by
      unfold W
      rw [← mul_assoc, ← Real.exp_add]
      rw [show R * p t + -R * p t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (R * M) *
        ((2 * R + 1 + R ^ 2 * M) * (I.Y I.t₁ + I.X)) :=
      mul_le_mul he hW (mul_nonneg hw (I.Y_nonneg t)) (Real.exp_pos _).le
    _ = _ := by ring

lemma stage_Y_estimate (B : StageSetup P C₀) :
    ∃ K > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ I : StageSlab P C₀, I.n ≤ κ →
        ∀ t ∈ I.times, I.Y t ≤ K * (I.Y I.t₁ + I.X) := by
  have hall :
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
        (∀ I : StageSlab P C₀, I.n ≤ B.κ → I.n ≤ 1 / (7 * L) →
          StageBudget L I) ∧
        (∀ I : StageSlab P C₀, I.n ≤ B.κ → I.n ≤ 1 / (7 * L) →
          StageBalance L I (B.functional I)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), stage_budget B,
      stage_balance B] with L hL hb hf
    exact ⟨hL, hb, hf⟩
  obtain ⟨L, hL, hb, hf⟩ := hall.exists
  let R := 7 * L
  have hL₀ : 0 < L := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hR₁ : 1 ≤ R := by unfold R; linarith
  have hθ : 1 / R ≤ 1 := by
    rw [div_le_iff₀ hR]
    simpa using hR₁
  refine ⟨Real.exp (R * L) * (2 * R + 1 + R ^ 2 * L), by positivity,
    min B.κ (1 / R), ⟨lt_min B.κ_mem.1 (by positivity),
      (min_le_left _ _).trans_lt B.κ_mem.2⟩, ?_⟩
  intro I hn
  have hn₁ := hn.trans (min_le_left _ _)
  have hn₂ := hn.trans (min_le_right _ _)
  obtain ⟨hi, hk, hm⟩ := hb I hn₁ hn₂
  have hbal := hf I hn₁ hn₂
  apply stage_gronwall I hR hL₀.le (B.functional I) hk hm
  intro t ht
  obtain ⟨hd, hl, hu, he⟩ := hbal t ht
  refine ⟨hd, hl, hu, ?_⟩
  have hs := I.small_integral hi (by positivity : 0 ≤ 1 / R) hθ hn₂ t ht
  have ha := stage_absorb_dissipation R (I.e t) (I.d t) (I.m t) hR hs
  change deriv (B.functional I) t + I.d t ≤ R * I.cost t at he
  unfold StageSlab.cost at he
  nlinarith only [ha, he]

lemma stage_mixed_power {a n r : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hr : 0 < r) :
    n ^ 18 * a ≤ r * n ^ 19 + (1 / r) ^ 18 * a ^ 19 := by
  rcases le_total a (r * n) with h | h
  · have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg hn 18)
    have h₂ : 0 ≤ (1 / r) ^ 18 * a ^ 19 := by positivity
    nlinarith only [h₁, h₂]
  · have h' : n ≤ 1 / r * a := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr]
      linarith only [h]
    have h₁ := pow_le_pow_left₀ hn h' 18
    have h₂ := mul_le_mul_of_nonneg_right h₁ ha
    have h₃ : 0 ≤ r * n ^ 19 := by positivity
    rw [mul_pow] at h₂
    nlinarith only [h₂, h₃]

lemma stage_remainder {a n d r : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hd : 0 ≤ d) (hr : 0 < r) (hnr : n ≤ r) (hdr : d ≤ r ^ 2) :
    n ^ 18 * (a + Real.sqrt d * n + n ^ 2) ≤
      3 * r * n ^ 19 + (1 / r) ^ 18 * a ^ 19 := by
  have hs : Real.sqrt d ≤ r := by
    have h := Real.sq_sqrt hd
    nlinarith [Real.sqrt_nonneg d]
  have h₁ := stage_mixed_power ha hn hr
  have h₂ := mul_le_mul_of_nonneg_right hs (pow_nonneg hn 19)
  have h₃ := mul_le_mul_of_nonneg_right hnr (pow_nonneg hn 19)
  nlinarith only [h₁, h₂, h₃]

lemma stage_close {S K : ℝ} (hS : 0 < S) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ a n d y : ℝ, 0 ≤ a → 0 ≤ n → 0 ≤ d → 0 ≤ y →
        n ≤ r → d ≤ r ^ 2 →
        let X := n ^ 18 * (a + Real.sqrt d * n + n ^ 2)
        n ^ 19 ≤ S * (a ^ 19 + K * (y + X)) →
        n ^ 19 ≤ C * (a ^ 19 + y) ∧ K * (y + X) ≤ C * (a ^ 19 + y) := by
  let A := S + (S + 1) * K
  have hA : 0 < A := by unfold A; positivity
  let r := 1 / (6 * A)
  have hr : 0 < r := by unfold r; positivity
  let T := (1 / r) ^ 18
  have hT : 0 ≤ T := by unfold T; positivity
  have hAr : 6 * A * r = 1 := by
    unfold r
    field_simp
  refine ⟨2 * A * (1 + T), by positivity, r, hr, ?_⟩
  intro a n d y ha hn hd hy hnr hdr
  dsimp only
  let X := n ^ 18 * (a + Real.sqrt d * n + n ^ 2)
  have hx : 0 ≤ X := by unfold X; positivity
  have hx' : X ≤ 3 * r * n ^ 19 + T * a ^ 19 :=
    stage_remainder ha hn hd hr hnr hdr
  intro h
  change n ^ 19 ≤ S * (a ^ 19 + K * (y + X)) at h
  have ha' := pow_nonneg ha 19
  have hn' := pow_nonneg hn 19
  have htotal : n ^ 19 + K * (y + X) ≤ A * (a ^ 19 + y + X) := by
    have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ S + 1 by positivity) hK.le) ha'
    have h₂ := mul_nonneg hS.le hy
    have h₃ := mul_nonneg hS.le hx
    unfold A
    nlinarith only [h, h₁, h₂, h₃]
  have h₁ := mul_le_mul_of_nonneg_left hx' hA.le
  have h₂ := congrArg (fun z : ℝ => z * n ^ 19) hAr
  have h₃ := mul_nonneg (mul_nonneg hA.le hT) hy
  have h₄ := mul_nonneg hK.le (add_nonneg hy hx)
  have h₅ := mul_nonneg hA.le (add_nonneg ha' hy)
  have h₆ := mul_nonneg (mul_nonneg hA.le hT) ha'
  constructor
  · nlinarith only [htotal, h₁, h₂, h₃, h₄]
  · change K * (y + X) ≤ 2 * A * (1 + T) * (a ^ 19 + y)
    nlinarith only [htotal, h₁, h₂, h₃, hn', h₅, h₆]

end StageWork

end

open StageWork

/-- **Proposition 5.10, one stage.** -/
theorem one_stage (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, N t₂ ≤ κ →
        ∫ s in t₁..t₂, Δ s ≤ κ → N t₂ ^ 19 ≤ C * (N t₁ ^ 19 + F.Y P t₁) ∧
          ∀ t ∈ Icc t₁ t₂, F.Y P t ≤ C * (N t₁ ^ 19 + F.Y P t₁) := by
  obtain ⟨B⟩ := stageSetup_nonempty P hC₀
  obtain ⟨K, hK, κY, hκY, hY⟩ := stage_Y_estimate B
  obtain ⟨S, hS, κS, hκS, hsup⟩ := sup_by_Y P hC₀
  obtain ⟨C, hC, r, hr, hclose⟩ := stage_close hS hK
  let κ := min κY (min κS (min r (r ^ 2)))
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := by
    unfold κ
    exact ⟨lt_min hκY.1 (lt_min hκS.1 (lt_min hr (by positivity))),
      (min_le_left _ _).trans_lt hκY.2⟩
  refine ⟨C, hC, κ, hκ, ?_⟩
  intro t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ hn hd
  let I : StageSlab P C₀ := {
    t₀ := t₀
    b := b
    N₀ := N₀
    N := N
    Δ := Δ
    F := F
    h := h
    t₁ := t₁
    t₂ := t₂
    ht₁ := ht₁
    ht₂ := ht₂
  }
  have hκY' : κ ≤ κY := min_le_left _ _
  have hκS' : κ ≤ κS := (min_le_right _ _).trans (min_le_left _ _)
  have hκr : κ ≤ min r (r ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hy := hY I (hn.trans hκY')
  have hs : I.n ^ 19 ≤ S * (I.a ^ 19 + K * (I.Y I.t₁ + I.X)) :=
    hsup t₀ b N₀ N Δ F h t₁ ht₁ t₂ ht₂ (hn.trans hκS') (hd.trans hκS')
      (K * (I.Y I.t₁ + I.X)) hy
  have hn' : I.n ≤ r := hn.trans (hκr.trans (min_le_left _ _))
  have hd' : I.δ ≤ r ^ 2 := hd.trans (hκr.trans (min_le_right _ _))
  obtain ⟨hn'', hy'⟩ := hclose I.a I.n I.δ (I.Y I.t₁)
    I.a_pos.le I.n_pos.le I.δ_nonneg (I.Y_nonneg I.t₁) hn' hd' hs
  refine ⟨hn'', ?_⟩
  intro t ht
  exact (hy t ht).trans hy'

end DiffusionWaves
