-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxTe

public import DiffusionWaves.Kinetic.FluidBoundsAuxTg

public import DiffusionWaves.Kinetic.FluidBoundsAuxJ

public import DiffusionWaves.Kinetic.Sup

import Mathlib.Tactic

@[expose] public section

/-!
# The bounds for the flow of a gas

All facts about one solution are collected in `Cx`. From them follow the bounds in time and space.
-/

namespace DiffusionWaves.FT

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB GF

open scoped ENNReal Topology

/-- The distance to `M`. -/
noncomputable def dist (p : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) : ℝ≥0∞ := phaseNorm p fun z => f r z - eqGas 1 0 1 z

/-- What is known for one solution. The number `K₁` bounds the size of the smooth part and of the moments. -/
structure Cx (CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ)
    (N : ℝ → ℝ) : Prop where
  hG : Gs p ε a b f f₀
  hS : Split p γ C₀ ε a b f d₁ g s
  hE : EB CE c₂ γ a b g s
  hc₂ : 0 < c₂
  hcγ : c₂ ≤ γ
  hγ1 : γ < 1
  hC₀ : 1 ≤ C₀
  hK₁ : 1 ≤ K₁
  ht₀ : t₀ ∈ Ico (a + 2) b
  hN₀ : N₀ ∈ Ioo (0 : ℝ) 1
  hm : mBar c₂ a g t₀ ≤ N₀ ^ 4
  mono : MonotoneOn N (Ico t₀ b)
  start : N t₀ = N₀
  le1 : ∀ t ∈ Ico t₀ b, N t ≤ 1
  ge : ∀ t ∈ Ico t₀ b, N₀ ≤ N t
  norm : ∀ t ∈ Ico t₀ b, ∀ r ∈ Icc (t₀ - 2) t, dist p f r ≤ ENNReal.ofReal (min (N t) ε)
  dc : ∀ t ∈ Ico t₀ b, ∀ r ∈ Icc (t₀ - 2) t, ∀ x, Dc (K₁ * min (N t) ε) (g r x)
  minN : ∀ t ∈ Ico t₀ b, ∀ B ≥ N₀, (∀ r ∈ Icc t₀ t, dist p f r ≤ ENNReal.ofReal B) → N t ≤ B
  sup2 : ∀ t₁ ∈ Ico a b, ∀ t ∈ Ico t₁ b, ∀ B₁ B : ℝ, 0 ≤ B₁ → 0 ≤ B → (∀ x v, ang v ^ 4 * |g t₁ x v| ≤ B₁) →
    (∀ r ∈ Icc t₁ t, dist p f r ≤ ENNReal.ofReal B ∨ ∀ x, vsq 0 (g r x) ≤ B ^ 2) →
      ∀ x v, ang v ^ 4 * |g t x v| ≤ Cs * (B₁ + B + Real.exp (-(γ * (t₁ - a))))

section Basic

variable {CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {N : ℝ → ℝ}
  (h : Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N)

include h

lemma Cx.hγ : 0 < γ := h.hc₂.trans_le h.hcγ

lemma Cx.C0 : 0 ≤ C₀ := zero_le_one.trans h.hC₀

lemma Cx.K0 : 0 ≤ K₁ := zero_le_one.trans h.hK₁

lemma Cx.mem {t : ℝ} (ht : t ∈ Ico t₀ b) : t ∈ Ico a b := ⟨by linarith [h.ht₀.1, ht.1], ht.2⟩

lemma Cx.N0 {t : ℝ} (ht : t ∈ Ico t₀ b) : 0 < N t := h.hN₀.1.trans_le (h.ge t ht)

/-- The size of the flow at the time `t`. -/
lemma Cx.eta {t : ℝ} (ht : t ∈ Ico t₀ b) : 0 ≤ K₁ * min (N t) ε ∧ K₁ * min (N t) ε ≤ K₁ * N t ∧ K₁ * min (N t) ε ≤ K₁ * ε := by
  have h1 := h.K0
  have h2 := h.N0 ht
  have h3 := h.hG.hε
  exact ⟨mul_nonneg h1 (le_min h2.le h3), mul_le_mul_of_nonneg_left (min_le_left _ _) h1, mul_le_mul_of_nonneg_left (min_le_right _ _) h1⟩

lemma Cx.J_sub : Ioo (t₀ - 1) b ⊆ Ico (a + 1) b := fun t ht => ⟨by linarith [h.ht₀.1, ht.1], ht.2⟩

lemma Cx.solves {V : FluidPar} (hV : V.γ = 5 / 3) (hq : cq p * ε ≤ 1 / 50) : (gasFlow V (a + 1) f).Solves V (Ioo (t₀ - 1) b) :=
  h.hG.solves hq (fun k => qm_l2 h.hG h.hS h.hγ k) isOpen_Ioo h.J_sub hV

/-- The data of the flow at the time `t`, with the size that belongs to the later time `t₂`. -/
lemma Cx.fd (V : FluidPar) {κ : ℝ} (hκ : ∀ {ε a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}, Gs p ε a b f f₀ → ∀ t ν : ℝ, 0 ≤ ν →
      (∀ r ∈ Icc (t - 1) t, phaseNorm p (fun z => f r z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ν) → ∀ k x,
        |mm a b f k t x| ≤ κ * ν ∧ |(dy^[1] (mm a b f k)) t x| ≤ κ * ν) (hκK : κ ≤ K₁) (hq : cq p * ε ≤ 1 / 50) (hK : K₁ * ε ≤ 1 / 50)
    {t₂ t : ℝ} (ht₂ : t₂ ∈ Ico t₀ b) (ht : t ∈ Icc t₀ t₂) :
    ∃ o : MomT, FD (Ioo (t₀ - 1) b) V (massY (a + 1) f) (mm a b f) (gasFlow V (a + 1) f) t o ∧ o.η = K₁ * min (N t₂) ε ∧ ∀ x, o.s 1 x ≤ 9 * o.η := by
  obtain ⟨e0, e1, e2⟩ := h.eta ht₂
  have h2 := fun k => qm_l2 h.hG h.hS h.hγ k
  have hν : 0 ≤ min (N t₂) ε := le_min (h.N0 ht₂).le h.hG.hε
  have sz := hκ h.hG t (min (N t₂) ε) hν fun r hr => h.norm t₂ ht₂ r ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩
  have up : κ * min (N t₂) ε ≤ K₁ * min (N t₂) ε := mul_le_mul_of_nonneg_right hκK hν
  refine ⟨⟨fun k => mm a b f k t, K₁ * min (N t₂) ε, e0, e2.trans hK, fun k => mm_smooth h.hG k t, fun k x => (sz k x).1.trans up⟩, ?_, rfl, fun x => ?_⟩
  · exact ⟨h.hG.fs hq h2 isOpen_Ioo h.J_sub, h.hG.mc hq h2 isOpen_Ioo h.J_sub, h.hG.rep hq h2 isOpen_Ioo h.J_sub V,
      ⟨by linarith [ht.1], ht.2.trans_lt ht₂.2⟩, fun _ _ => rfl⟩
  · unfold MomT.s
    refine (Finset.sum_le_card_nsmul _ _ (K₁ * min (N t₂) ε) fun k _ => ?_).trans (le_of_eq ?_)
    · change |deriv^[1] (mm a b f k t) x| ≤ _
      rw [iter_dy]
      exact (sz k x).2.trans up
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- The smooth part on a unit interval of the time. -/
lemma Cx.dcD {t₂ t : ℝ} (ht₂ : t₂ ∈ Ico t₀ b) (ht : t ∈ Icc t₀ t₂) : ∀ r ∈ Icc (t - 1) t, ∀ y, Dc (K₁ * min (N t₂) ε) (Dg a t₂ g 0 r y) := fun r hr y => by
  rw [Dg_mem ⟨by linarith [hr.1, ht.1, h.ht₀.1], hr.2.trans ht.2⟩]
  exact h.dc t₂ ht₂ r ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩ y

end Basic

/-- The bounds of the energy, as they are used below. -/
structure En (KE K₁ c₂ γ a b t₀ N₀ : ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (N : ℝ → ℝ) : Prop where
  one : 1 ≤ KE
  first : ∀ t₁ ∈ Ico t₀ b, ∀ t₂ ∈ Ico t₁ b, ∀ X, X = XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ →
    (∀ r ∈ Icc (t₁ - 2) t₂, E1 g s r ≤ KE * X) ∧ (∫ r in (t₁ - 2)..t₂, D1 g s r) ≤ KE * X ∧ (∫ r in (t₁ - 2)..t₁, Del g r) ≤ KE * X ∧
      Real.exp (-(γ * (t₁ - 2 - a))) ≤ KE * X ∧ N t₂ ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) ≤ KE * X
  second : ∀ t ∈ Ico t₀ b, (∫ r in (t₀ - 2)..t, D2 g r) ≤ KE * N t ^ 4 ∧ N t ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) ≤ KE * N t ^ 4 ∧
    Real.exp (-(γ * (t₀ - 2 - a))) ≤ KE * N t ^ 4

/-- The energy of the solution. -/
lemma Cx.en {CE c₂ K₁ : ℝ} (hCE : 1 ≤ CE) (hK₁ : 1 ≤ K₁) (hc₂ : 0 < c₂) : ∃ KE : ℝ, ∀ {Cs p γ C₀ ε a b t₀ N₀ : ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {N : ℝ → ℝ}, Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N →
      En KE K₁ c₂ γ a b t₀ N₀ g s N := by
  obtain ⟨I, hI, hv⟩ := vsq_dc
  have hKN : 1 ≤ I * K₁ := one_le_mul_of_one_le_of_one_le hI hK₁
  obtain ⟨KE, hKE, hen⟩ := energy_I hCE hKN hc₂
  refine ⟨KE, ?_⟩
  intro Cs p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N h
  obtain ⟨r1, r2⟩ := hen h.hS h.hE h.hcγ h.hγ1 h.C0 t₀ h.ht₀ N₀ h.hN₀ h.hm N h.mono h.start h.le1 fun t ht r hr x => by
    refine (hv _ _ (h.dc t ht r hr x)).trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (h.eta ht).1) ?_ 2)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.eta ht).2.1 (by linarith)
  exact ⟨hKE, r1, r2⟩

lemma XI_nonneg {t₀ N₀ : ℝ} {N : ℝ → ℝ} {d t₁ t₂ : ℝ} (hd : 0 ≤ d) : 0 ≤ XI t₀ N₀ N d t₁ t₂ := by
  unfold XI
  refine add_nonneg ?_ (by positivity)
  split_ifs <;> positivity

section Dens

variable {CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ KE : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {N : ℝ → ℝ}
  (h : Cx CE c₂ Cs K₁ p γ C₀ ε a b t₀ N₀ f f₀ d₁ g s N) (e : En KE K₁ c₂ γ a b t₀ N₀ g s N)

include h e

/-- The constant for the density `PA`. -/
lemma Cx.pA {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) :
    Wd (PA p a t₂ d₁ g s (K₁ * min (N t₂) ε)) (t₁ - 2) t₂ ≤
      ENNReal.ofReal ((C₀ + C₀ * C₀ + 4 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE) * XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂) := by
  obtain ⟨X, hX⟩ : ∃ X, X = XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := ⟨_, rfl⟩
  obtain ⟨-, a2, -, a4, a5⟩ := e.first t₁ ht₁ t₂ ht₂ X hX
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have X0 : 0 ≤ X := by rw [hX]; exact XI_nonneg (intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y)
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have hK2 : 1 ≤ K₁ ^ 2 := one_le_pow₀ h.hK₁
  have up : KE * X ≤ K₁ ^ 2 * (KE * X) := le_mul_of_one_le_left (by positivity) hK2
  rw [← hX, mul_assoc, mul_assoc]
  refine wPA h.hS (h.mem ht₂') h.hγ h.C0 (by linarith [ht₁.1, h.ht₀.1]) (by linarith [ht₂.1]) le_rfl (a4.trans up) (a2.trans up) ?_
  have hD0 : 0 ≤ ∫ r in (t₁ - 2)..t₂, Del g r := intervalIntegral.integral_nonneg (by linarith [ht₂.1]) fun y _ => del_nonneg g y
  calc (K₁ * min (N t₂) ε) ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) ≤ (K₁ * N t₂) ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.eta ht₂').1 (h.eta ht₂').2.1 2) hD0
    _ = K₁ ^ 2 * (N t₂ ^ 2 * (∫ r in (t₁ - 2)..t₂, Del g r)) := by ring
    _ ≤ _ := by gcongr

lemma Cx.pC {t : ℝ} (ht : t ∈ Ico t₀ b) : Wd (PC p a t d₁ g (K₁ * min (N t) ε)) (t₀ - 2) t ≤
    ENNReal.ofReal ((C₀ + 3 * SplitAux.nu0⁻¹) * (K₁ ^ 2 * KE) * N t ^ 4) := by
  obtain ⟨a1, a2, a3⟩ := e.second t ht
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have hN := (h.N0 ht).le
  have hK2 : 1 ≤ K₁ ^ 2 := one_le_pow₀ h.hK₁
  have up : KE * N t ^ 4 ≤ K₁ ^ 2 * (KE * N t ^ 4) := le_mul_of_one_le_left (by positivity) hK2
  rw [mul_assoc, mul_assoc]
  refine wPC h.hS (h.mem ht) h.hγ h.C0 (by linarith [h.ht₀.1]) (by linarith [ht.1]) le_rfl (a3.trans up) (a1.trans up) ?_
  have hD0 : 0 ≤ ∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r)) := intervalIntegral.integral_nonneg (by linarith [ht.1]) fun y _ => psq_nonneg _ _
  calc (K₁ * min (N t) ε) ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) ≤ (K₁ * N t) ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.eta ht).1 (h.eta ht).2.1 2) hD0
    _ = K₁ ^ 2 * (N t ^ 2 * (∫ r in (t₀ - 2)..t, psq 1 (dX^[2] (g r)))) := by ring
    _ ≤ _ := by gcongr

/-- The density `PB` for a whole interval. -/
lemma Cx.pB {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) :
    Wd (PB p a t₂ d₁ g) (t₁ - 2) t₂ ≤ ENNReal.ofReal ((C₀ * KE + SplitAux.nu0⁻¹ * (KE + 1)) *
      ((∫ s in t₁..t₂, Del g s) + XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := ⟨_, rfl⟩
  obtain ⟨-, -, a3, a4, -⟩ := e.first t₁ ht₁ t₂ ht₂ X hX
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have d0 : 0 ≤ ∫ s in t₁..t₂, Del g s := intervalIntegral.integral_nonneg ht₂.1 fun y _ => del_nonneg g y
  have X0 : 0 ≤ X := by rw [hX]; exact XI_nonneg d0
  have KE0 : 0 ≤ KE := zero_le_one.trans e.one
  have hn : 0 < SplitAux.nu0⁻¹ := inv_pos.mpr SplitAux.nu0_pos
  have ha1 : a ≤ t₁ - 2 := by linarith [ht₁.1, h.ht₀.1]
  have i1 := (D_int h.hS (h.mem ht₂') h.hγ h.C0 ha1 (by linarith : t₁ - 2 ≤ t₁) ht₂.1).2.2.1
  have i2 := (D_int h.hS (h.mem ht₂') h.hγ h.C0 (by linarith : a ≤ t₁) ht₂.1 le_rfl).2.2.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hD : ∫ r in (t₁ - 2)..t₂, Del g r ≤ KE * X + ∫ s in t₁..t₂, Del g s := by rw [← hadd]; linarith
  rw [← hX]
  refine (wPB h.hS (h.mem ht₂') h.hγ h.C0 ha1 (by linarith [ht₂.1]) le_rfl a4 hD).trans (ENNReal.ofReal_le_ofReal ?_)
  have c0 := h.C0
  have z1 : 0 ≤ C₀ * KE * ∫ s in t₁..t₂, Del g s := by positivity
  have z2 : 0 ≤ SplitAux.nu0⁻¹ * KE * ∫ s in t₁..t₂, Del g s := by positivity
  have z3 : 0 ≤ SplitAux.nu0⁻¹ * X := by positivity
  linarith

/-- The density `PB` for a unit interval. -/
lemma Cx.pB' {t₁ t₂ t : ℝ} (ht₁ : t₁ ∈ Ico t₀ b) (ht₂ : t₂ ∈ Ico t₁ b) (ht : t ∈ Icc t₁ t₂) :
    Jt (PB p a t₂ d₁ g) t ≤ ENNReal.ofReal ((C₀ + 1) * KE * XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂) := by
  obtain ⟨X, hX⟩ : ∃ X, X = XI t₀ N₀ N (∫ s in t₁..t₂, Del g s) t₁ t₂ := ⟨_, rfl⟩
  obtain ⟨a1, -, -, a4, -⟩ := e.first t₁ ht₁ t₂ ht₂ X hX
  have ht₂' : t₂ ∈ Ico t₀ b := ⟨ht₁.1.trans ht₂.1, ht₂.2⟩
  have X0 : 0 ≤ KE * X := (Real.exp_pos _).le.trans a4
  have hexp : Real.exp (-(γ * (t - 1 - a))) ≤ KE * X := (Real.exp_le_exp.mpr (by nlinarith [h.hγ, ht.1])).trans a4
  rw [← hX, Jt_Wd]
  refine (wPB' h.hS (h.mem ht₂') h.hγ h.C0 (by linarith [ht₁.1, h.ht₀.1, ht.1]) (by linarith) ht.2 hexp X0 (by linarith) fun r hr => ?_).trans
    (le_of_eq (by congr 1; ring))
  refine le_trans ?_ (a1 r ⟨by linarith [hr.1, ht.1], hr.2.trans ht.2⟩)
  unfold E1
  linarith [psq_nonneg 0 (dX^[2] (g r)), psq_nonneg 0 (gT g s r)]

end Dens

end DiffusionWaves.FT
