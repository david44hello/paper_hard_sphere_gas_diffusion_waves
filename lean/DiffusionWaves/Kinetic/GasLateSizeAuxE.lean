-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasLateAuxS

public import DiffusionWaves.Kinetic.GasLateSizeAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# The fluid of a gas for late times, with its size
-/

namespace DiffusionWaves.FB.GL

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler DiffusionWaves.GF

open scoped ENNReal Topology

/-- The size of the fluid and of `J_*` at a point. -/
lemma js_size {K K' A T₁ t y e : ℝ} {F : Flow} {Jb : ℝ → ℝ → ℝ} {n n' : Fin 4 → ℝ → ℝ → ℝ} (hK : 1 ≤ K) (hKK : K ≤ K') (hT₁ : 1 ≤ T₁) (ht : T₁ ≤ t)
    (hJb : 0 ≤ Jb t y) (hA : 1 ≤ A) (w : Pw K A t F Jb n n' y e) :
    F.absU t y + Js K' T₁ F Jb n n' t y ≤ 200 * K' ^ 4 * A * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨he0, he1, hU, hJ, err⟩ := w
  have ht0 : 0 < t := by linarith
  have ht1 : T₁ - 1 < t := by linarith
  have hK'1 : 1 ≤ K' := hK.trans hKK
  have hq := Real.rpow_pos_of_pos ht0 (-(1 / 2) : ℝ)
  have hU0 := absU_nonneg F t y
  have hJ0 : 0 ≤ J0 F Jb t y :=
    add_nonneg hJb (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _))
  have hz : 0 ≤ F.absU t y * e + e ^ 2 + e / t := by positivity
  have h1 : ∀ i, c1 (A1 K' T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t ≤ 3 * K' * e := fun i => by
    have h2 : A1 K' T₁ F Jb n n' i t y ≤ K' * (F.absU t y * e + e ^ 2 + e / t) := by
      unfold A1
      rw [ctt_on ht1, ctt_on ht1, ctt_on ht1, ctt_on ht1, ctt_on ht1]
      refine max_le (by positivity) ?_
      have h3 := err i
      have h4 := mul_le_mul_of_nonneg_right hKK (mul_nonneg hU0 hJ0)
      have h5 := mul_le_mul_of_nonneg_right hKK hz
      linarith
    have hA0 : 0 ≤ A1 K' T₁ F Jb n n' i t y := le_max_left _ _
    rw [ctt_on ht1]
    have h3 := c_cost hA0 hU0 ht0 hK'1 he0 h2
    obtain ⟨-, n2, n3⟩ := c_nonneg (t := t) hA0 hU0
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 : 0 ≤ t ^ 2 * c3 (A1 K' T₁ F Jb n n' i t y) (F.absU t y) t ^ 2 := by positivity
    calc _ ≤ 9 * K' ^ 2 * e ^ 2 := by linarith
      _ = _ := by ring
  have h2 : ∑ i, c1 (A1 K' T₁ F Jb n n' i t y) (ctt T₁ F.absU t y) t ≤ 12 * K' * e := by
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    simp; ring
  unfold Js
  rw [ctt_on ht1]
  set z := A * t ^ (-(1 / 2) : ℝ) with hzd
  have hz0 : 0 < z := by positivity
  have e1 : e ≤ K' * z := by
    rw [mul_assoc] at he1; exact he1.trans (mul_le_mul_of_nonneg_right hKK hz0.le)
  have e2 : F.absU t y ≤ K' * z := by
    rw [mul_assoc] at hU; exact hU.trans (mul_le_mul_of_nonneg_right hKK hz0.le)
  have e3 : J0 F Jb t y ≤ K' * e := hJ.trans (mul_le_mul_of_nonneg_right hKK he0)
  have e4 : K' * e ≤ K' * (K' * z) := mul_le_mul_of_nonneg_left e1 (by linarith)
  have e5 : K' ≤ K' ^ 4 := le_self_pow₀ hK'1 (by norm_num)
  have e6 : K' ^ 2 ≤ K' ^ 4 := pow_le_pow_right₀ hK'1 (by norm_num)
  have e7 := mul_le_mul_of_nonneg_right e5 hz0.le
  have e8 := mul_le_mul_of_nonneg_right e6 hz0.le
  have e9 : 0 ≤ K' ^ 4 * z := by positivity
  calc _ ≤ K' * z + 13 * (K' ^ 2 * z) := by linarith
    _ ≤ 200 * (K' ^ 4 * z) := by linarith
    _ = _ := by rw [hzd]; ring

set_option maxHeartbeats 1000000 in
/-- **The fluid of a gas for late times**, with the size of all functions for a gas whose distance to `M` is at most `A t^{-1/2}`. -/
theorem gas_late_size_main (H : CitedInputs) {p P h : ℝ} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h) {V : FluidPar} (hV : IsGasPar V) :
    ∃ ts ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ T₁ ≥ ts, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h →
        ∀ T ≥ T₁, ∃ Jst : ℝ → ℝ → ℝ, LateFlow V C T (gasFlow V ts f) Jst ∧
          ∀ A ≥ (1 : ℝ), Hs p A f → ∀ t ≥ T, ∀ y, (gasFlow V ts f).absU t y + Jst t y ≤ C * A * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨γ, hγ, C₀, hC₀, ε₀, hε₀, hsplit⟩ := split_exists H hp hP hh.le
  obtain ⟨ce, hce, hen⟩ := energy_bounds H hp hP hh.le hγ hC₀
  obtain ⟨cs, hcs, hsu⟩ := sup_bounds H hp hP hh.le hγ hC₀
  obtain ⟨cf, hcf, hfl⟩ := fluid_bounds H hp hP hh.le hγ hC₀ hV
  obtain ⟨Cr, hCr, hrate⟩ := rate_normalized H hp hP hh
  obtain ⟨cd, hcd, Cd, hCd, εd, hεd, hsd⟩ := sup_decay H hp hγ.1 hC₀
  set c₂ := min ce (min cs cf) with hc₂d
  have hc₂ : 0 < c₂ := lt_min hce.1 (lt_min hcs.1 hcf.1)
  obtain ⟨CE, hCE, εe, hεe, hen'⟩ := hen c₂ ⟨hc₂, min_le_left _ _⟩
  obtain ⟨Cs, hCs, εs, hεs, hsu'⟩ := hsu c₂ ⟨hc₂, (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨Cf, hCf, c₄, hc₄, εf, hεf, hfl'⟩ := hfl c₂ ⟨hc₂, (min_le_right _ _).trans (min_le_right _ _)⟩
  have hC₀0 : 0 < C₀ := by linarith
  have hcq := cq_nonneg p
  have hn1 := SplitAux.nu1_pos
  set I := ∫ v : Vec3, (ang v ^ 4)⁻¹ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => by have := ang_pos v; positivity
  -- the size of the deviation
  set ε₁ := min (min ε₀ (min εe (min εs εf))) (min (1 / (50 * (cq p + 1))) (1 / (C₀ * (SplitAux.nu1 * I + 1)))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hε₀.1 (lt_min hεe.1 (lt_min hεs.1 hεf.1))) (lt_min (by positivity) (by positivity))
  set ε := min ε₁ εd with hε
  have hε0 : 0 < ε := lt_min hε₁0 hεd.1
  have e0 : ε ≤ ε₁ := min_le_left _ _
  have e7 : ε ≤ εd := min_le_right _ _
  have e1 : ε ≤ ε₀ := e0.trans <| (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ εe := e0.trans <| (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ εs := e0.trans <| (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 : ε ≤ εf := e0.trans <| (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e5 : cq p * ε ≤ 1 / 50 := by
    have h1 : ε ≤ 1 / (50 * (cq p + 1)) := e0.trans <| (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have e6 : SplitAux.nu1 * I * (C₀ * ε) ^ 2 ≤ 1 := by
    have h1 : ε ≤ 1 / (C₀ * (SplitAux.nu1 * I + 1)) := e0.trans <| (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    set z := SplitAux.nu1 * I with hz
    have hz0 : 0 ≤ z := by positivity
    have h2 : C₀ * ε * (z + 1) ≤ 1 := by linarith
    have h3 : 0 ≤ C₀ * ε := by positivity
    have h4 : C₀ * ε ≤ 1 := by nlinarith
    have h5 : z * (C₀ * ε) ≤ 1 := by nlinarith
    calc z * (C₀ * ε) ^ 2 = z * (C₀ * ε) * (C₀ * ε) := by ring
      _ ≤ 1 * 1 := mul_le_mul h5 h4 h3 zero_le_one
      _ = 1 := one_mul _
  -- the first time
  obtain ⟨a, ha, hsm⟩ := small_pow (K := Cr) hε0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have ha0 : 0 ≤ a := by linarith
  -- the data of a gas in an interval
  have near : ∀ {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h → ∀ (b : ℝ), ∀ t ∈ Ico a b, phaseNorm p (fun z => f t z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε :=
    fun hf h0 he b t ht => ((hrate _ _ hf h0 he).1 t (by linarith [ht.1])).trans (ENNReal.ofReal_le_ofReal (hsm t ht.1))
  have mk : ∀ {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, IsSolution 1 p 0 (Ici 0) f f₀ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (eqGas 1 0 1) ≤ ENNReal.ofReal h → ∀ b > a + 2, ∃ d₁ g s, Kn p γ C₀ ε a b CE c₂ Cs Cr f f₀ d₁ g s ∧ Sd p γ cd Cd a b f g := by
    intro f f₀ hf h0 he b hb
    have hab : a < b := by linarith
    have hn := near hf h0 he b
    obtain ⟨d₁, g, s, hS⟩ := hsplit ε ⟨hε0, e1⟩ a b f f₀ ha0 hab hf h0 he hn
    have hE := hen' ε ⟨hε0, e2⟩ a b f f₀ d₁ g s ha0 hab hf h0 he hn hS
    have hU := hsu' ε ⟨hε0, e3⟩ a b f f₀ d₁ g s ha0 hab hf h0 he hn hS
    refine ⟨d₁, g, s, ⟨⟨hp, ha0, hb, hε0.le, hf, hn⟩, hS, ⟨hE.1, hE.2.1, hE.2.2⟩, hU.1, hU.2, (hrate _ _ hf h0 he).1, fun t ht x => ?_⟩,
      hsd ε ⟨hε0, e7⟩ a b f d₁ g s hab hn hS⟩
    have hT : t ∈ Icc a t := ⟨ht.1, le_rfl⟩
    have h1 := Dg_meas hS ht 0 t x
    rw [Dg_mem hT] at h1
    refine (vsq_dc (A := C₀ * ε) ⟨h1, fun v => ?_⟩).trans e6
    have h4 := ang_pos v
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hS.g_sup t ht x v
  obtain ⟨χ, β, β', hχ, K, hK, T₀, hT₀, hwin⟩ := win_size H hV hp hγ.1 hC₀0.le hCE hc₂ hCs hCr ha hcd hCd
  obtain ⟨Cm, hCm, κ, hκ, hmt⟩ := meet_total V hCf
  -- a good time for the fluid
  set N₀ := min κ (1 / 2) with hN₀
  have hN₀0 : 0 < N₀ := lt_min hκ.1 (by norm_num)
  have hN₀1 : N₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨T₂, hT₂, hsm₂⟩ := small_pow (K := Cr) hN₀0 (show (0 : ℝ) < 1 / 4 by norm_num)
  set α := max (a + 2) T₂ with hα
  set L := (1 + 2 * CE) / c₂ / (c₄ * N₀ ^ 4) with hL
  have hL0 : 0 < L := by positivity
  set T₁ := max T₀ (α + L + 1) with hT₁
  have t1 : T₀ ≤ T₁ := le_max_left _ _
  have t2 : α + L + 1 ≤ T₁ := le_max_right _ _
  have t3 : a + 2 ≤ α := le_max_left _ _
  have t4 : T₂ ≤ α := le_max_right _ _
  have hT₁1 : 1 ≤ T₁ := by linarith
  set K' := K + 2 + Cf + Cm with hK'
  have hK'1 : 1 ≤ K' := by rw [hK']; linarith
  refine ⟨a + 1, by linarith, 200 * K' ^ 4, ?_, T₁, by linarith, fun f f₀ hf h0 he T hT => ?_⟩
  · have := one_le_pow₀ (n := 4) hK'1
    linarith
  -- the regularity
  have rg : ∀ b > a + 2, Rg V χ β β' a b f := fun b hb => by
    obtain ⟨d₁, g, s, kn, -⟩ := mk hf h0 he (b + 1) (by linarith)
    exact rg_mk kn.gs kn.sp e5 hγ.1 hχ hb (by linarith)
  have sub : Ioi (T₁ - 1) ⊆ Ioi (a + 1) := fun t ht => by
    have : T₁ - 1 < t := ht
    change a + 1 < t
    linarith
  -- the fluid in an interval
  have fl : ∀ b > T₁, (∀ t ∈ Ico T₁ b, sq (gasFlow V (a + 1) f).absU t ≤ Cf) ∧
      (∀ t ∈ Ico T₁ b, ∀ y, |(gasFlow V (a + 1) f).src t y| ≤ Cf * ((gasFlow V (a + 1) f).absDU 1 t y * (gasFlow V (a + 1) f).J t y)) ∧
      ∀ t ∈ Ico T₁ b, (∫⁻ s in Icc T₁ t, ∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).S s y ^ 2 *
        ((gasFlow V (a + 1) f).rp V s y ^ 2 + (gasFlow V (a + 1) f).rm V s y ^ 2) +
          (gasFlow V (a + 1) f).rp V s y ^ 2 * (gasFlow V (a + 1) f).rm V s y ^ 2)) ≤ ENNReal.ofReal Cm := by
    intro b hb
    obtain ⟨d₁, g, s, kn, -⟩ := mk hf h0 he b (by linarith)
    obtain ⟨t₀, ht₀, hgood⟩ := good_time hCE hc₂ kn.eb (α := α) (β := α + L) (by linarith) (by linarith) (by linarith)
    have hm : mBar c₂ a g t₀ ≤ c₄ * N₀ ^ 4 := by
      refine hgood.trans (le_of_eq ?_)
      rw [add_sub_cancel_left, hL]
      field_simp
    have ht₀b : t₀ ∈ Ico (a + 2) b := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    obtain ⟨N, -, nb, -, hleast⟩ := hfl' ε ⟨hε0, e4⟩ a b f f₀ d₁ g s ha0 (by linarith) hf h0 he (near hf h0 he b) kn.sp t₀ ht₀b N₀ ⟨hN₀0, hN₀1⟩ hm
    have inb : ∀ t ∈ Ico T₁ b, t ∈ Ico t₀ b := fun t ht => ⟨by linarith [ht₀.2, ht.1], ht.2⟩
    refine ⟨fun t ht => nb.U_sq t (inb t ht), fun t ht y => nb.src_le t (inb t ht) y, fun t ht => ?_⟩
    have hNt : N t ≤ κ := by
      refine (hleast t (inb t ht) N₀ le_rfl fun r hr => ?_).trans (min_le_left _ _)
      have hr1 : T₂ ≤ r := by linarith [ht₀.1, hr.1]
      exact ((hrate _ _ hf h0 he).1 r (by linarith)).trans (ENNReal.ofReal_le_ofReal (hsm₂ r hr1))
    refine (lintegral_mono_set (Icc_subset_Icc (by linarith [ht₀.2]) le_rfl)).trans (hmt t₀ b N₀ N _ _ nb t (inb t ht) hNt)
  -- the estimates in an interval
  have wn : ∀ T ≥ T₁, (∃ G, Wn K T₁ T (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) G) ∧
      (∀ t ∈ Icc T₁ T, ∀ y, (gasFlow V (a + 1) f).absU t y ≤ K * t ^ (-(1 / 4) : ℝ)) ∧
      ∀ A ≥ (1 : ℝ), Hs p A f → ∀ t ∈ Icc T₁ T, ∀ y, ∃ e, Pw K A t (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) y e := fun T hT => by
    have hT' : T₁ ≤ T := hT
    obtain ⟨d₁, g, s, kn, hd⟩ := mk hf h0 he (T + 1) (by linarith)
    exact hwin kn hd (rg _ (by linarith)) T₁ t1 T ⟨hT', by linarith⟩
  have kk : K ≤ K' := by rw [hK']; linarith
  have kf : Cf ≤ K' := by rw [hK']; linarith
  have km' : Cm ≤ K' := by rw [hK']; linarith
  have up : ∀ {T : ℝ} {G : ℝ → ℝ → ℝ≥0∞}, Wn K T₁ T (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) G →
      Wn K' T₁ T (gasFlow V (a + 1) f) (Jby V χ β β' a f) (Ny χ β a f) (Ny' V χ β' a f) G := fun {T G} w => by
    have pos : ∀ t ∈ Icc T₁ T, 0 < t := fun t ht => by linarith [ht.1]
    refine ⟨fun t ht => (w.l1 t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right kk (Real.rpow_nonneg (pos t ht).le _))),
      fun t ht y => (w.sup t ht y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right kk (Real.rpow_nonneg (pos t ht).le _))),
      w.tot.trans (ENNReal.ofReal_le_ofReal kk), fun t ht y => (w.base t ht y).trans (mul_le_mul_of_nonneg_right kk ENNReal.toReal_nonneg),
      fun i t ht y => (w.err i t ht y).trans ?_⟩
    have ht0 := pos t ht
    have hU0 := absU_nonneg (gasFlow V (a + 1) f) t y
    have hJ0 : 0 ≤ J0 (gasFlow V (a + 1) f) (Jby V χ β β' a f) t y :=
      add_nonneg (jby_nonneg t y) (add_nonneg (add_nonneg (absDU_nonneg _ _ _ _) (absDU_nonneg _ _ _ _)) (absDR_nonneg _ _ _ _))
    exact add_le_add (mul_le_mul_of_nonneg_right kk (mul_nonneg hU0 hJ0)) (mul_le_mul_of_nonneg_right kk (by positivity))
  have sol : (gasFlow V (a + 1) f).Solves V (Ioi (a + 1)) :=
    solves_glue (B := a + 2) fun b hb => (rg b hb).rep.solves (rg b hb).fs (rg b hb).mc hV.γ_eq
  have res := late_assembly (V := V) (K := K') (T₁ := T₁) hK'1 hT₁1 (F := gasFlow V (a + 1) f) (Jb := Jby V χ β β' a f) (n := Ny χ β a f)
    (n' := Ny' V χ β' a f) (solves_sub sol sub isOpen_Ioi) (fun i => tame_sub (tame_glue (B := a + 2) fun b hb => (rg b hb).tn i) sub)
    (fun i => tame_sub (tame_glue (B := a + 2) fun b hb => (rg b hb).tn' i) sub)
    ((cont_glue (B := a + 2) fun b hb => (rg b hb).cJ).mono (prod_mono_left sub)) jby_nonneg
    (fun i t ht y => by
      have ht' : T₁ ≤ t := ht
      have h1 := ny_le (rg (t + 1) (by linarith)) (t := t) ⟨by linarith, by linarith⟩ i y
      exact h1.trans (mul_le_mul_of_nonneg_right (by rw [hK']; linarith) (jby_nonneg t y)))
    (fun t ht y => by
      have ht' : T₁ ≤ t := ht
      have ht0 : 0 < t := by linarith
      exact ((wn t ht).2.1 t ⟨ht', le_rfl⟩ y).trans (mul_le_mul_of_nonneg_right kk (Real.rpow_nonneg ht0.le _)))
    (fun t ht => by
      have ht' : T₁ ≤ t := ht
      exact ((fl (t + 1) (by linarith)).1 t ⟨ht', by linarith⟩).trans kf)
    (fun t ht y => by
      have ht' : T₁ ≤ t := ht
      refine ((fl (t + 1) (by linarith)).2.1 t ⟨ht', by linarith⟩ y).trans (mul_le_mul_of_nonneg_right kf ?_)
      exact mul_nonneg (absDU_nonneg _ _ _ _) (add_nonneg (absDU_nonneg _ _ _ _) (absDR_nonneg _ _ _ _)))
    ((lint_Ici fun T hT => by
      have hT' : T₁ ≤ T := hT
      exact (fl (T + 1) (by linarith)).2.2 T ⟨hT', by linarith⟩).trans (ENNReal.ofReal_le_ofReal km'))
    (fun T hT => by
      obtain ⟨G, w⟩ := (wn T hT).1
      exact ⟨G, up w⟩)
  refine ⟨_, res.later hT, fun A hA hs t ht y => ?_⟩
  have ht' : T₁ ≤ t := le_trans hT ht
  obtain ⟨e, w⟩ := (wn t ht').2.2 A hA hs t ⟨ht', le_rfl⟩ y
  exact js_size hK kk hT₁1 ht' (jby_nonneg t y) hA w

end DiffusionWaves.FB.GL
