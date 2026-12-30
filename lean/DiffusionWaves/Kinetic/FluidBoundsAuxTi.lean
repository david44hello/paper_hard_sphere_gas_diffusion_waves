-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTh

import Mathlib.Tactic

@[expose] public section

/-!
# The bounds (R0) to (R3)
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The norms of the flow at the times in `[t₀, t₂]`. -/
structure Fl (V : FluidPar) (KF K₁ p ε a b t₀ : ℝ) (f : ℝ → Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (N : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ KF
  all : ∀ t₂ ∈ Ico t₀ b, ∀ t ∈ Icc t₀ t₂,
    (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absU t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (P0 p a t₂ d₁ g) t ∧
    (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDU 1 t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (PB p a t₂ d₁ g) t ∧
    (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDU 2 t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) t ∧
    (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDR 0 t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) t ∧
    (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDR 1 t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) t ∧
    (∫⁻ y, ENNReal.ofReal ((dy^[3] (gasFlow V (a + 1) f).u) t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (PC p a t₂ d₁ g (K₁ * min (N t₂) ε)) t ∧
    (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDR 2 t y ^ 2)) ≤ ENNReal.ofReal KF * Jt (PC p a t₂ d₁ g (K₁ * min (N t₂) ε)) t

/-- What is needed of the constant `K₁`. -/
def Kap (p K₁ : ℝ) : Prop := ∃ κ ≤ K₁, ∀ {ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Gs p ε a b f f₀ → ∀ t ν : ℝ, 0 ≤ ν →
  (∀ r ∈ Icc (t - 1) t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ν) → ∀ k x,
    |mm a b f k t x| ≤ κ * ν ∧ |(dy^[1] (mm a b f k)) t x| ≤ κ * ν

/-- The data of the flow and the norms of the flow, for small `ε`. -/
lemma cx_fl (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) {K₁ : ℝ} (hK₁ : 1 ≤ K₁) (hκ : Kap p K₁) :
    ∃ KF : ℝ, ∃ ε₁ > (0 : ℝ), ∀ {CE c₂ Cs γ C₀ ε a b t₀ N₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
      {g s : ℝ → ℝ → Vec3 → ℝ} {N : ℝ → ℝ}, Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N → ε ≤ ε₁ →
        cq p * ε ≤ 1 / 50 ∧ Fl V KF K₁ p ε a b t₀ f d₁ g s N ∧ ∀ t₂ ∈ Ico t₀ b, ∀ t ∈ Icc t₀ t₂,
          ∃ o : MomT, FD (Ioo (t₀ - 1) b) V (massY (a + 1) f) (mm a b f) (gasFlow V (a + 1) f) t o ∧ o.η = K₁ * min (N t₂) ε ∧ ∀ x, o.s 1 x ≤ 9 * o.η := by
  obtain ⟨κ, hκK, hκ⟩ := hκ
  obtain ⟨K, hK, ε₁, hε₁, hfl⟩ := flow_int H hV hp (κ := 9) (by norm_num)
  have hc := cq_nonneg p
  have hK0 : 0 < K₁ := by linarith
  refine ⟨K.toReal, min (ε₁ / K₁) (1 / 50 / (K₁ + cq p)), lt_min (by positivity) (by positivity), ?_⟩
  intro CE c₂ Cs γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N h hε
  have ε0 := h.hG.hε
  have hε2 : ε * (K₁ + cq p) ≤ 1 / 50 := by
    rw [← le_div_iff₀ (by positivity)]; exact hε.trans (min_le_right _ _)
  have hε1 : K₁ * ε ≤ ε₁ := by
    rw [mul_comm, ← le_div_iff₀ hK0]; exact hε.trans (min_le_left _ _)
  have w1 : 0 ≤ ε * K₁ := by positivity
  have w2 : 0 ≤ ε * cq p := by positivity
  have hq : cq p * ε ≤ 1 / 50 := by linarith
  have hKε : K₁ * ε ≤ 1 / 50 := by linarith
  have hfd := fun (t₂ : ℝ) (ht₂ : t₂ ∈ Ico t₀ b) (t : ℝ) (ht : t ∈ Icc t₀ t₂) => h.fd V hκ hκK hq hKε ht₂ ht
  refine ⟨hq, ⟨ENNReal.toReal_nonneg, fun t₂ ht₂ t ht => ?_⟩, hfd⟩
  obtain ⟨o, ho, hoη, hs⟩ := hfd t₂ ht₂ t ht
  have hd := h.dcD ht₂ ht
  rw [ENNReal.ofReal_toReal hK, ← hoη]
  rw [← hoη] at hd
  refine hfl h.hG h.hS (h.mem ht₂) h.hγ h.C0 (fun k => mm_LC h.hG h.hS h.hγ k 2) ho ⟨by linarith [h.ht₀.1, ht.1], ht.2⟩ ?_ hd hs
  rw [hoη]; exact (h.eta ht₂).2.2.trans hε1

lemma sq_nonneg' (k : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ sq k t := integral_nonneg fun _ => sq_nonneg _

lemma sq_le_of {k : ℝ → ℝ → ℝ} {t B : ℝ} (hB : 0 ≤ B) (h : (∫⁻ y, ENNReal.ofReal (k t y ^ 2)) ≤ ENNReal.ofReal B) : sq k t ≤ B :=
  int_le_of_lint (fun _ => sq_nonneg _) hB h

lemma kf_mul {K Z : ℝ} (hK : 0 ≤ K) {A B : ℝ≥0∞} (h : A ≤ ENNReal.ofReal K * B) (hB : B ≤ ENNReal.ofReal Z) : A ≤ ENNReal.ofReal (K * Z) := by
  rw [ENNReal.ofReal_mul hK]; exact h.trans (mul_le_mul' le_rfl hB)

section Fields

variable {V : FluidPar} {KF CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ KE : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}
  {N : ℝ → ℝ} (h : Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N) (e : En KE K₁ c₂ γ a b t₀ N₀ g s N) (l : Fl V KF K₁ p ε a b t₀ f d₁ g s N)

include h e l

lemma f_Usq {t : ℝ} (ht : t ∈ Ico t₀ b) : sq (gasFlow V (a + 1) f).absU t ≤ KF * (C₀ + C₀) := by
  have c0 := h.C0
  have k0 := l.nonneg
  refine sq_le_of (by positivity) (kf_mul k0 (l.all t ht t ⟨ht.1, le_rfl⟩).1 ?_)
  exact wP0 h.hS (h.mem ht) h.hγ h.C0 (by linarith [ht.1, h.ht₀.1]) (by linarith) le_rfl (by linarith)

/-- The bounds at a time in (R2). -/
lemma f_R2s {t₁ t₂ t : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) (ht : t ∈ Icc t₁ t₂) :
    sq ((gasFlow V (a + 1) f).absDU 1) t + sq ((gasFlow V (a + 1) f).absDU 2) t + sq ((gasFlow V (a + 1) f).absDR 0) t ≤
      KF * ((C₀ + 1) * KE + 2 * ((C₀ + C₀ * C₀ + 4 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE))) * XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have c0 := h.C0
  have k0 := l.nonneg
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have X0 : 0 ≤ XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := XI_nonneg (intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y)
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  obtain ⟨-, l1, l2, l3, -⟩ := l.all t₂ ht₂' t ⟨ht₁.1.trans ht.1, ht.2⟩
  have hA := (Wd_sub (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) (show t₁ - 2 ≤ t - 1 by linarith [ht.1]) ht.2).trans (h.pA e ht₁ ht₂)
  have s1 := sq_le_of (by positivity) (kf_mul k0 l1 (h.pB' e ht₁ ht₂ ht))
  have s2 := sq_le_of (by positivity) (kf_mul k0 l2 hA)
  have s3 := sq_le_of (by positivity) (kf_mul k0 l3 hA)
  linarith

/-- The time integrals in (R2). -/
lemma f_R2i {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) :
    ∫ s in t₁..t₂, (sq ((gasFlow V (a + 1) f).absDU 2) s + sq ((gasFlow V (a + 1) f).absDR 0) s + sq ((gasFlow V (a + 1) f).absDR 1) s) ≤
      3 * (KF * ((C₀ + C₀ * C₀ + 4 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE))) * XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have c0 := h.C0
  have k0 := l.nonneg
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have X0 : 0 ≤ XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := XI_nonneg (intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y)
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have mP := m_PA h.hS (h.mem ht₂') (K₁ * min (N t₂) ε)
  refine ivl_le (P := fun t => 3 * ENNReal.ofReal KF * Jt (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) t)
    (fun s => add_nonneg (add_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)) (sq_nonneg' _ _)) ht₂.1 (by positivity) (fun r hr => ?_) ?_
  · obtain ⟨-, -, l2, l3, l4, -⟩ := l.all t₂ ht₂' r ⟨ht₁.1.trans hr.1, hr.2⟩
    refine (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)).trans ?_
    refine (add_le_add (add_le_add ((ofReal_sq_le _ _).trans l2) ((ofReal_sq_le _ _).trans l3)) ((ofReal_sq_le _ _).trans l4)).trans (le_of_eq ?_)
    ring
  · have hc : 3 * ENNReal.ofReal KF ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hc]
    refine (mul_le_mul' le_rfl ((Jt_time mP t₁ t₂).trans ((Wd_sub _ (by linarith) le_rfl).trans (h.pA e ht₁ ht₂)))).trans (le_of_eq ?_)
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

/-- (R1). -/
lemma f_R1 {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) :
    ∫ s in t₁..t₂, sq ((gasFlow V (a + 1) f).absDU 1) s ≤
      KF * (C₀ * KE + SplitAux.nu0⁻¹ * (KE + 1)) * ((∫ s in t₁..t₂, Del g s) + XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂) := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have c0 := h.C0
  have k0 := l.nonneg
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have d0 : 0 ≤ ∫ s in t₁..t₂, Del g s := intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y
  have X0 : 0 ≤ XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := XI_nonneg d0
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have mP := m_PB h.hS (h.mem ht₂')
  refine ivl_le (P := fun t => ENNReal.ofReal KF * Jt (PB p a t₂ d₁ g) t) (fun s => sq_nonneg' _ _) ht₂.1 (by positivity) (fun r hr => ?_) ?_
  · exact (ofReal_sq_le _ _).trans (l.all t₂ ht₂' r ⟨ht₁.1.trans hr.1, hr.2⟩).2.1
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl ((Jt_time mP t₁ t₂).trans ((Wd_sub _ (by linarith) le_rfl).trans (h.pB e ht₁ ht₂)))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul k0]
    congr 1; ring

/-- (R3). -/
lemma f_R3 {t : ℝ} (ht : t ∈ Ico t₀ b) : ∫ s in t₀..t, (sq (dy^[3] (gasFlow V (a + 1) f).u) s + sq ((gasFlow V (a + 1) f).absDR 2) s) ≤
    2 * (KF * ((C₀ + 3 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE))) * N t ^ 4 := by
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have c0 := h.C0
  have k0 := l.nonneg
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have mP := m_PC h.hS (h.mem ht) (K₁ * min (N t) ε)
  refine ivl_le (P := fun r => 2 * ENNReal.ofReal KF * Jt (PC p a t d₁ g (K₁ * min (N t) ε)) r)
    (fun s => add_nonneg (sq_nonneg' _ _) (sq_nonneg' _ _)) ht.1 (by positivity) (fun r hr => ?_) ?_
  · obtain ⟨-, -, -, -, -, l5, l6⟩ := l.all t ht r hr
    refine ENNReal.ofReal_add_le.trans ((add_le_add ((ofReal_sq_le _ _).trans l5) ((ofReal_sq_le _ _).trans l6)).trans (le_of_eq ?_))
    ring
  · have hc : 2 * ENNReal.ofReal KF ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hc]
    refine (mul_le_mul' le_rfl ((Jt_time mP t₀ t).trans ((Wd_sub _ (by linarith) le_rfl).trans (h.pC e ht)))).trans (le_of_eq ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

end Fields

/-! ### The bounds at a point -/

/-- The bounds (R0) at a point. -/
lemma point_R0 (V : FluidPar) : ∃ A ≥ (0 : ℝ), ∀ {J : Set ℝ} {Y : ℝ → ℝ → ℝ} {m : Fin 9 → ℝ → ℝ → ℝ} {F : Flow} {t : ℝ} {o : MomT},
    FD J V Y m F t o → (∀ x, o.s 1 x ≤ 9 * o.η) → ∀ y, F.absU t y ≤ A * o.η ∧ F.absDU 1 t y ≤ A * o.η ∧ F.absDR 0 t y ≤ A * o.η := by
  obtain ⟨A1, hA1, ders⟩ := flow_ders V
  obtain ⟨A2, hA2, hR0⟩ := flow_R0 V
  obtain ⟨Kv, hKv, hv⟩ := vc_bd V
  have hPh : ∀ i : Fin 4, ∃ A ≥ (0 : ℝ), ∀ (o : MomT) x, |Phx (mt o) i 0 x| ≤ A * o.η := fun i => (f_Ph i).base.2
  choose Ap hAp hPx using hPh
  obtain ⟨S, hS0, hS⟩ : ∃ S ≥ (0 : ℝ), ∀ i, Ap i ≤ S := ⟨∑ i, Ap i, Finset.sum_nonneg fun i _ => hAp i, fun i =>
    Finset.single_le_sum (f := Ap) (fun i _ => hAp i) (Finset.mem_univ i)⟩
  refine ⟨540 + A1 * 9 + A2 * (4 * (S + 18 * Kv) + 9), by positivity, ?_⟩
  intro J Y m F t o h hs y
  have η0 := o.η0
  have η1 : o.η ≤ 1 := o.η1.trans (by norm_num)
  set x := Xi Y t y with hx
  have s0 : o.s 0 x ≤ 9 * o.η := by
    unfold MomT.s
    refine (Finset.sum_le_card_nsmul _ _ o.η fun k _ => o.le k x).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have s1 := hs x
  have n1 := o.s_nonneg 1 x
  have z1 : 0 ≤ A1 * 9 * o.η := by positivity
  have z2 : 0 ≤ A2 * (4 * (S + 18 * Kv) + 9) * o.η := by positivity
  have z0 : 0 ≤ 540 * o.η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (flow_U h y).1.trans ?_
    linarith
  · refine (ders h y).1.trans ?_
    have h1 : A1 * wM 1 o x ≤ A1 * (9 * o.η) := mul_le_mul_of_nonneg_left s1 hA1
    linarith
  · refine (hR0 h y).trans ?_
    have hterm : ∀ i, |Phx m i t x - tgm V m i t x| ≤ (S + 18 * Kv) * o.η := fun i => by
      refine (abs_sub _ _).trans ?_
      have h1 : |Phx m i t x| ≤ S * o.η := by
        rw [(h.x x).2.2.2.2 i]
        exact (hPx i o x).trans (mul_le_mul_of_nonneg_right (hS i) η0)
      have hdy : ∀ k, |dy (m k) t x| ≤ 9 * o.η := fun k => (abs_iter_dy_le o h.ho 1 k x).trans s1
      have h2 : |tgm V m i t x| ≤ 18 * Kv * o.η := by
        rw [tgm_vc]
        refine (abs_add_le _ _).trans ?_
        have a1 := abs_mul_le' (hv i).1 (hdy (vc V i).1)
        have a2 := abs_mul_le' (hv i).2 (hdy (vc V i).2.1)
        linarith
      linarith
    have hsum : (∑ i, |Phx m i t x - tgm V m i t x|) ≤ 4 * ((S + 18 * Kv) * o.η) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hterm i).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have h3 : o.η * o.s 1 x ≤ 9 * o.η := by
      calc o.η * o.s 1 x ≤ 1 * (9 * o.η) := mul_le_mul η1 s1 n1 zero_le_one
        _ = _ := one_mul _
    have h4 : A2 * ((∑ i, |Phx m i t x - tgm V m i t x|) + o.η * o.s 1 x) ≤ A2 * (4 * ((S + 18 * Kv) * o.η) + 9 * o.η) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum h3) hA2
    linarith

end DiffusionWaves.FT
