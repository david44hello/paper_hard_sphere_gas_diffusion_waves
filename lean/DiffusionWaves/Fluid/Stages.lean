-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.Stage

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

/-- `N` does not jump: if it is at most `ε` before the time `T`, then it is at most `κ` a little longer. -/
def NoJump (ε κ t₀ b : ℝ) (N : ℝ → ℝ) : Prop :=
  N t₀ ≤ ε → ∀ T ∈ Ico t₀ b, (∀ s ∈ Ico t₀ T, N s ≤ ε) → ∃ T' > T, ∀ s ∈ Ico t₀ (min T' b), N s ≤ κ

private lemma Y_nonneg (P : FluidPar) (F : Flow) (t : ℝ) :
    0 ≤ F.Y P t := by
  unfold Flow.Y
  exact integral_nonneg fun y => by positivity

private lemma absU_sq_integrable {P : FluidPar} {F : Flow} {I : Set ℝ}
    (h : F.Solves P I) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun y => F.absU t y ^ 2) volume := by
  have aux (k : ℝ → ℝ → ℝ) (hk : Tame I k) :
      MemLp (fun y => |k t y|) 2 volume := by
    obtain ⟨_, hC⟩ := hk.2 0 0 {t} (singleton_subset_iff.mpr ht) isCompact_singleton
    have hs : Integrable (fun y => k t y ^ 2) volume :=
      (hC t (by simp)).1
    have hc : Continuous (k t) := by
      change Continuous ((Function.uncurry k) ∘ fun y : ℝ => (t, y))
      exact hk.1.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) (fun y => ⟨ht, mem_univ y⟩)
    have ha : Continuous (fun y => |k t y|) := hc.abs
    apply (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2
    simpa only [sq_abs] using hs
  have hp := aux F.p' h.tame_p
  have hu := aux F.u h.tame_u
  have hw₁ := aux F.w₁ h.tame_w₁
  have hw₂ := aux F.w₂ h.tame_w₂
  have hS := aux F.S h.tame_S
  have hm : MemLp (F.absU t) 2 volume :=
    (((hp.add hu).add hw₁).add hw₂).add hS
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm

private lemma pressure_power_bound {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |x ^ a - 1| ≤ |x - 1| := by
  rcases le_total x 1 with h | h
  · have h₁ : x ^ a ≤ 1 := Real.rpow_le_one hx.le h ha
    have h₂ : x ≤ x ^ a := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hx h ha')
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₂]
  · have h₁ : 1 ≤ x ^ a := Real.one_le_rpow h ha
    have h₂ : x ^ a ≤ x := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le h ha')
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₂]

private noncomputable def waveFactor (P : FluidPar) : ℝ :=
  1 + |2 * Real.sqrt P.γ / (P.γ - 1)|

private lemma waves_bound (P : FluidPar) (F : Flow) (t y : ℝ)
    (hp : 0 < F.p t y) :
    |F.rp P t y| ≤ waveFactor P * F.absU t y ∧
    |F.rm P t y| ≤ waveFactor P * F.absU t y := by
  let c := 2 * Real.sqrt P.γ / (P.γ - 1)
  let a := (P.γ - 1) / (2 * P.γ)
  let d := F.p t y ^ a - 1
  have hγ := P.one_lt_γ
  have hγ₀ : 0 < P.γ := by linarith
  have ha : 0 ≤ a :=
    div_nonneg (sub_nonneg.mpr hγ.le) (by positivity)
  have ha' : a ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 2 * P.γ by positivity)).2
    linarith
  have hd : |d| ≤ |F.p' t y| := pressure_power_bound hp ha ha'
  have hsum : |F.p' t y| + |F.u t y| ≤ F.absU t y := by
    unfold Flow.absU
    linarith only [abs_nonneg (F.w₁ t y), abs_nonneg (F.w₂ t y),
      abs_nonneg (F.S t y)]
  have hu : |F.u t y| ≤ F.absU t y :=
    (le_add_of_nonneg_left (abs_nonneg (F.p' t y))).trans hsum
  have hpu : |F.p' t y| ≤ F.absU t y :=
    (le_add_of_nonneg_right (abs_nonneg (F.u t y))).trans hsum
  have hbound : |F.u t y| + |c * d| ≤ (1 + |c|) * F.absU t y := by
    rw [abs_mul, add_mul, one_mul]
    exact add_le_add hu (mul_le_mul_of_nonneg_left (hd.trans hpu) (abs_nonneg c))
  constructor
  · exact (abs_add_le (F.u t y) (c * d)).trans hbound
  · change |F.u t y - c * d| ≤ (1 + |c|) * F.absU t y
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact hbound

private lemma twentieth_power_bound {r K U B : ℝ}
    (hK : 0 ≤ K) (hr : |r| ≤ K * U) (hU : U ≤ B) :
    r ^ 20 ≤ (K * B) ^ 18 * K ^ 2 * U ^ 2 := by
  calc
    r ^ 20 = |r| ^ 20 := by
      rw [show (20 : ℕ) = 2 * 10 by decide, pow_mul, pow_mul, sq_abs]
    _ ≤ (K * U) ^ 20 := pow_le_pow_left₀ (abs_nonneg r) hr 20
    _ = (K * U) ^ 18 * (K * U) ^ 2 := by ring
    _ ≤ (K * B) ^ 18 * (K * U) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ((abs_nonneg r).trans hr)
          (mul_le_mul_of_nonneg_left hU hK) 18)
        (sq_nonneg _)
    _ = (K * B) ^ 18 * K ^ 2 * U ^ 2 := by ring

private lemma initial_Y_bound (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ A : ℝ, ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow),
      NearBounds P C₀ t₀ b N₀ N Δ F → N t₀ ≤ C₀ * N₀ →
        F.Y P t₀ ≤ A * N₀ ^ 18 := by
  let K := waveFactor P
  have hK : 0 ≤ K := by
    unfold K waveFactor
    positivity
  have hC : 0 ≤ C₀ := zero_le_one.trans hC₀
  refine ⟨2 * (K * (C₀ * C₀)) ^ 18 * K ^ 2 * C₀, ?_⟩
  intro t₀ b N₀ N Δ F h hstart
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have ht : t₀ ∈ Ioo (t₀ - 1) b := ⟨sub_lt_self _ zero_lt_one, h.lt⟩
  let B := C₀ * (C₀ * N₀)
  let L := (K * B) ^ 18 * K ^ 2
  have hL : 0 ≤ L := by
    unfold L
    positivity
  have hi := absU_sq_integrable h.solves ht
  calc
    F.Y P t₀ ≤ ∫ y, 2 * L * F.absU t₀ y ^ 2 := by
      unfold Flow.Y
      apply integral_mono_of_nonneg
      · filter_upwards with y
        change 0 ≤ F.rp P t₀ y ^ 20 + F.rm P t₀ y ^ 20
        positivity
      · exact hi.const_mul (2 * L)
      · filter_upwards with y
        have hU : F.absU t₀ y ≤ B :=
          (h.U_le t₀ ht₀ y).1.trans (mul_le_mul_of_nonneg_left hstart hC)
        obtain ⟨hp, hm⟩ := waves_bound P F t₀ y (h.solves.p_pos t₀ ht y)
        have hp' : F.rp P t₀ y ^ 20 ≤ L * F.absU t₀ y ^ 2 :=
          twentieth_power_bound hK hp hU
        have hm' : F.rm P t₀ y ^ 20 ≤ L * F.absU t₀ y ^ 2 :=
          twentieth_power_bound hK hm hU
        change F.rp P t₀ y ^ 20 + F.rm P t₀ y ^ 20 ≤ 2 * L * F.absU t₀ y ^ 2
        rw [two_mul, add_mul]
        exact add_le_add hp' hm'
    _ = 2 * L * sq F.absU t₀ := by
      rw [sq, integral_const_mul]
    _ ≤ 2 * L * C₀ :=
      mul_le_mul_of_nonneg_left (h.U_sq t₀ ht₀) (by positivity)
    _ = 2 * (K * (C₀ * C₀)) ^ 18 * K ^ 2 * C₀ * N₀ ^ 18 := by
      dsimp only [L, B]
      ring

open intervalIntegral in
private lemma primitive_on_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ s in a..x, f s) (Icc a b) := by
  have hu : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi
  simpa only [uIcc_of_le hab] using continuousOn_primitive_interval hu

private lemma cut_stage {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {t d κ : ℝ} (ht : t ∈ Ico t₀ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hδ : (∫ s in t₀..t, Δ s) ≤ d + κ) :
    ∃ x ∈ Icc t₀ t, (∫ s in t₀..x, Δ s) ≤ d ∧ (∫ s in x..t, Δ s) ≤ κ := by
  by_cases hlo : (∫ s in t₀..t, Δ s) ≤ d
  · exact ⟨t, ⟨ht.1, le_rfl⟩, hlo, by simpa using hκ⟩
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have hc := primitive_on_Icc ht.1 (h.Δ_int t₀ ht₀ t ht)
  have hm : d ∈ Icc (∫ s in t₀..t₀, Δ s) (∫ s in t₀..t, Δ s) :=
    ⟨by simpa using hd, (lt_of_not_ge hlo).le⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.1 hc hm
  change (∫ s in t₀..x, Δ s) = d at he
  have hx' : x ∈ Ico t₀ b := ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (h.Δ_int t₀ ht₀ x hx') (h.Δ_int x hx' t ht)
  exact ⟨x, hx, he.le, by linarith only [hadd, he, hδ]⟩

private lemma iterate_stages {P : FluidPar} {C₀ t₀ b N₀ : ℝ}
    {N Δ : ℝ → ℝ} {F : Flow} (h : NearBounds P C₀ t₀ b N₀ N Δ F)
    {E : ℝ → ℝ} {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 < κ)
    (step : ∀ x ∈ Ico t₀ b, ∀ y ∈ Ico x b, N y ≤ κ →
      (∫ s in x..y, Δ s) ≤ κ → E y ≤ D * E x)
    (n : ℕ) :
    ∀ t ∈ Ico t₀ b, N t ≤ κ → (∫ s in t₀..t, Δ s) ≤ (n : ℝ) * κ →
      E t ≤ D ^ (n + 1) * E t₀ := by
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  induction n with
  | zero =>
    intro t ht hN hδ
    have hd : (∫ s in t₀..t, Δ s) ≤ 0 := by simpa using hδ
    simpa using step t₀ ht₀ t ht hN (hd.trans hκ.le)
  | succ n ih =>
    intro t ht hN hδ
    rw [Nat.cast_succ, add_mul, one_mul] at hδ
    obtain ⟨x, hx, hxδ, hxtδ⟩ :=
      cut_stage h ht (show 0 ≤ (n : ℝ) * κ by positivity) hκ.le hδ
    have hx' : x ∈ Ico t₀ b := ⟨hx.1, hx.2.trans_lt ht.2⟩
    have hNx := (h.N_mono hx' ht hx.2).trans hN
    calc
      E t ≤ D * E x := step x hx' t ⟨hx.2, ht.2⟩ hN hxtδ
      _ ≤ D * (D ^ (n + 1) * E t₀) :=
        mul_le_mul_of_nonneg_left (ih x hx' hNx hxδ) hD
      _ = D ^ (n.succ + 1) * E t₀ := by
        rw [pow_succ' D n.succ, mul_assoc]

private lemma no_jump_bound {ε κ t₀ b : ℝ} {N : ℝ → ℝ}
    (hj : NoJump ε κ t₀ b N) (hinit : N t₀ ≤ ε)
    (himprove : ∀ t ∈ Ico t₀ b, N t ≤ κ → N t ≤ ε) :
    ∀ t ∈ Ico t₀ b, N t ≤ κ := by
  intro t ht
  by_contra hbad
  let S := {s : ℝ | s ∈ Ico t₀ b ∧ κ < N s}
  have htS : t ∈ S := ⟨ht, lt_of_not_ge hbad⟩
  have hS : S.Nonempty := ⟨t, htS⟩
  have hbdd : BddBelow S := by
    refine ⟨t₀, ?_⟩
    intro s hs
    exact hs.1.1
  have hT : sInf S ∈ Ico t₀ b := by
    constructor
    · exact le_csInf hS (fun _ hs => hs.1.1)
    · exact (csInf_le hbdd htS).trans_lt ht.2
  have hbefore : ∀ s ∈ Ico t₀ (sInf S), N s ≤ ε := by
    intro s hs
    have hsb : s ∈ Ico t₀ b := ⟨hs.1, hs.2.trans hT.2⟩
    apply himprove s hsb
    apply le_of_not_gt
    intro hgt
    have hsS : s ∈ S := ⟨hsb, hgt⟩
    exact (not_le_of_gt hs.2) (csInf_le hbdd hsS)
  obtain ⟨T, hT', hsafe⟩ := hj hinit (sInf S) hT hbefore
  apply not_le_of_gt hT'
  apply le_csInf hS
  intro s hs
  apply le_of_not_gt
  intro hst
  exact (not_le_of_gt hs.2) (hsafe s ⟨hs.1.1, lt_min hst hs.1.2⟩)

/-- **Corollary 5.11, all stages.** -/
theorem all_stages (P : FluidPar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) κ, ∃ ε₃ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (t₀ b N₀ : ℝ) (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F → N t₀ ≤ C₀ * N₀ → NoJump ε κ t₀ b N →
        N₀ ^ 19 + F.Y P t₀ ≤ ε₃ → (∀ t ∈ Ico t₀ b, N t ^ 19 ≤ C * (N₀ ^ 19 + F.Y P t₀)) ∧ F.Y P t₀ ≤ C * N₀ ^ 18 := by
  obtain ⟨A, hA, κ, hκ, hstage⟩ := one_stage P hC₀
  obtain ⟨B, hY⟩ := initial_Y_bound P hC₀
  obtain ⟨n, hn⟩ := exists_nat_gt (C₀ / κ)
  have hnk : C₀ ≤ (n : ℝ) * κ := ((div_lt_iff₀ hκ.1).mp hn).le
  let D := max 1 (2 * A)
  let M := C₀ ^ 19
  let C := max (D ^ (n + 1) * M) B
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hM₁ : 1 ≤ M := one_le_pow₀ hC₀
  have hM : 0 ≤ M := zero_le_one.trans hM₁
  have hCM : D ^ (n + 1) * M ≤ C := le_max_left _ _
  have hMC : M ≤ C :=
    (le_mul_of_one_le_left hM (one_le_pow₀ hD₁)).trans hCM
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (hM₁.trans hMC)
  refine ⟨κ, hκ, ?_⟩
  intro ε hε
  have hε₀ := hε.1
  refine ⟨ε ^ 19 / C, by positivity, C, hC, ?_⟩
  intro t₀ b N₀ N Δ F h hstart hj hsmall
  have ht₀ : t₀ ∈ Ico t₀ b := ⟨le_rfl, h.lt⟩
  have hN₀ := h.N₀_pos
  have hN (t : ℝ) (ht : t ∈ Ico t₀ b) : 0 ≤ N t :=
    hN₀.le.trans (h.N₀_le t ht)
  let E : ℝ → ℝ := fun t => N t ^ 19 + F.Y P t
  let E₀ := N₀ ^ 19 + F.Y P t₀
  have hE₀ : 0 ≤ E₀ :=
    add_nonneg (pow_nonneg hN₀.le 19) (Y_nonneg P F t₀)
  have hle (t : ℝ) : N t ^ 19 ≤ E t :=
    le_add_of_nonneg_right (Y_nonneg P F t)
  have hinit : E t₀ ≤ M * E₀ := by
    have hp := pow_le_pow_left₀ (hN t₀ ht₀) hstart 19
    rw [mul_pow] at hp
    change N t₀ ^ 19 + F.Y P t₀ ≤ M * (N₀ ^ 19 + F.Y P t₀)
    rw [mul_add]
    exact add_le_add hp (le_mul_of_one_le_left (Y_nonneg P F t₀) hM₁)
  have step : ∀ x ∈ Ico t₀ b, ∀ y ∈ Ico x b, N y ≤ κ →
      (∫ s in x..y, Δ s) ≤ κ → E y ≤ D * E x := by
    intro x hx y hy hNy hδ
    obtain ⟨hr, hy'⟩ := hstage t₀ b N₀ N Δ F h x hx y hy hNy hδ
    have hEx : 0 ≤ E x := (pow_nonneg (hN x hx) 19).trans (hle x)
    calc
      E y ≤ A * E x + A * E x :=
        add_le_add hr (hy' y ⟨hy.1, le_rfl⟩)
      _ = 2 * A * E x := by rw [two_mul, add_mul]
      _ ≤ D * E x := mul_le_mul_of_nonneg_right (le_max_right _ _) hEx
  have bound : ∀ t ∈ Ico t₀ b, N t ≤ κ → N t ^ 19 ≤ C * E₀ := by
    intro t ht hNt
    calc
      N t ^ 19 ≤ E t := hle t
      _ ≤ D ^ (n + 1) * E t₀ :=
        iterate_stages h hD hκ.1 step n t ht hNt ((h.Δ_le t ht).trans hnk)
      _ ≤ D ^ (n + 1) * (M * E₀) :=
        mul_le_mul_of_nonneg_left hinit (pow_nonneg hD _)
      _ = D ^ (n + 1) * M * E₀ := (mul_assoc _ _ _).symm
      _ ≤ C * E₀ := mul_le_mul_of_nonneg_right hCM hE₀
  have hsm : C * E₀ ≤ ε ^ 19 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hsmall
  have improve (t : ℝ) (hp : N t ^ 19 ≤ C * E₀) : N t ≤ ε := by
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge (hp.trans hsm))
      (pow_lt_pow_left₀ hgt hε₀.le (by decide : (19 : ℕ) ≠ 0))
  have hfirst : N t₀ ≤ ε := by
    apply improve t₀
    exact (hle t₀).trans (hinit.trans (mul_le_mul_of_nonneg_right hMC hE₀))
  have hglobal := no_jump_bound hj hfirst
    (fun t ht hNt => improve t (bound t ht hNt))
  constructor
  · exact fun t ht => bound t ht (hglobal t ht)
  · exact (hY t₀ b N₀ N Δ F h hstart).trans
      (mul_le_mul_of_nonneg_right (show B ≤ C from le_max_right _ _)
        (pow_nonneg hN₀.le 18))

end DiffusionWaves
