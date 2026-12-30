-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.FluidBoundsAuxU

import Mathlib.Tactic

@[expose] public section

/-!
# The fluxes of the mean of a gas, and the size of the smooth part
-/

namespace DiffusionWaves.FB

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

attribute [local irreducible] Tc Dg

/-- The quantity that bounds the errors in the fluxes. -/
noncomputable def RR (p a T : ℝ) (d₁ : ℝ → Phase → ℝ) (g s : ℝ → ℝ → Vec3 → ℝ) (η t x : ℝ) : ℝ≥0∞ :=
  bx (pT a T g s) t x + bx (pW a T g 1) t x + bx (pS a T s) t x + bx (pR p a T d₁) t x + ENNReal.ofReal (η ^ 2) * bx (pG a T g 1) t x

/-- The estimate at a point of the smooth part, for the fluxes that belong to its moments. -/
lemma point_est (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ ε₁ > (0 : ℝ), ∀ {p γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C →
      ∀ η : ℝ, η ≤ ε₁ → ∀ r y, Dc η (Dg a T g 0 r y) →
        (∀ i, ENNReal.ofReal ((Phx (fun k t x => mg (Dg a T g 0 t x) k) i r y - tgt V (Dg a T g 1 r y) i) ^ 2) ≤
          K * (pT a T g s r y + pW a T g 1 r y + pS a T s r y + ENNReal.ofReal (η ^ 2) * pG a T g 1 r y)) ∧
        nn 0 (Dg a T g 0 r y) ≤ K * (pT a T g s r y + pG a T g 1 r y + pS a T s r y + ENNReal.ofReal (m5 (Dg a T g 0 r y))) ∧
        1 / 2 ≤ 1 + mg (Dg a T g 0 r y) 0 := by
  obtain ⟨K, hK, ε, hε, hv⟩ := vel_main H hV
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  refine ⟨K, hK, min ε (1 / (50 * Cg)), by positivity, fun {p γ C ε' a b T f d₁ g s} hS hT hγ hC η hη r y hD => ?_⟩
  obtain ⟨B₁, h1⟩ := Dg_dc hS hT 1
  have hη1 : Cg * η ≤ 1 / 50 := by
    have := hη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨v1, v2⟩ := hv η _ (Dg a T g 1 r y) (Dg a T s 0 r y) (hη.trans (min_le_left _ _)) hD (h1 r y).pg (Ds_pg hS hT hγ hC r y)
  obtain ⟨Kp, hKp⟩ := gg_pbd 7 hD.pg
  have st := state_mom hKp (by norm_num) hη1 (fun k t x => mg (Dg a T g 0 t x) k) r y (fun j => gg_mom hD.pg j) (fun j => hmg η _ hD j)
  obtain ⟨-, -, -, s0, s1, s2, s3, s4, -⟩ := st
  obtain ⟨f0, f1, f2, f3⟩ := Fl_eq (gg (Dg a T g 0 r y))
  have eT : Tc a T g s r y = TT (Dg a T g 0 r y) (Dg a T g 1 r y) (Dg a T s 0 r y) := by unfold Tc; rfl
  refine ⟨fun i => ?_, ?_, s4⟩
  · have := v1 i
    have e : Phx (fun k t x => mg (Dg a T g 0 t x) k) i r y = Fl (gg (Dg a T g 0 r y)) i := by
      fin_cases i
      · exact (f0.trans s0).symm
      · exact (f1.trans s1).symm
      · exact (f2.trans s2).symm
      · exact (f3.trans s3).symm
    rw [e]
    unfold pT pW pS pG
    rw [eT]
    exact this
  · unfold pT pS pG
    rw [eT]
    exact v2

/-- The square of a sum of three products. -/
lemma sq3 {x y z X Y Z U : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ U) (hz : |z| ≤ U) : ENNReal.ofReal ((x * X + (y * Y + z * Z)) ^ 2) ≤
    ENNReal.ofReal (3 * U ^ 2) * (ENNReal.ofReal (X ^ 2) + ENNReal.ofReal (Y ^ 2) + ENNReal.ofReal (Z ^ 2)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : x ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 : y ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h3 : z ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg X)
  have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg Y)
  have k3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg Z)
  nlinarith [sq_nonneg (x * X - y * Y), sq_nonneg (x * X - z * Z), sq_nonneg (y * Y - z * Z)]

lemma ux_le {m : Fin 9 → ℝ → ℝ → ℝ} {t x η : ℝ} (h : 1 / 2 ≤ 1 + m 0 t x) (hm : ∀ k, |m k t x| ≤ η) (i : Fin 3) : |ux m i t x| ≤ 2 * η := by
  have h0 : 0 < 1 + m 0 t x := by linarith
  have hi : |(1 + m 0 t x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr h0)]
    simpa using inv_anti₀ (by norm_num) h
  fin_cases i
  · exact abs_mul_le' hi (hm 1)
  · exact abs_mul_le' hi (hm 2)
  · exact abs_mul_le' hi (hm 3)

lemma tgt_sq (V : FluidPar) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (D : Vec3 → ℝ), Measurable D → ∀ i, ENNReal.ofReal (tgt V D i ^ 2) ≤ K * nn 0 D := by
  obtain ⟨W, hW, hvc⟩ := vc_bd V
  obtain ⟨M, hM, hmg⟩ := mg_sq
  refine ⟨4 * (ENNReal.ofReal (W ^ 2) * M), ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM), fun D hD i => ?_⟩
  rw [tgt_vc]
  refine (ofReal_add_sq _ _).trans ?_
  have h1 : ∀ (c : ℝ) (k : Fin 9), |c| ≤ W → ENNReal.ofReal ((c * mg D k) ^ 2) ≤ ENNReal.ofReal (W ^ 2) * (M * nn 0 D) := by
    intro c k hc
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hmg D hD k)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  calc _ ≤ 2 * (ENNReal.ofReal (W ^ 2) * (M * nn 0 D)) + 2 * (ENNReal.ofReal (W ^ 2) * (M * nn 0 D)) := by
        gcongr
        · exact h1 _ _ (hvc i).1
        · exact h1 _ _ (hvc i).2
    _ = _ := by ring

/-- `a ≤ b + c` in the form in which it is used for squares. -/
lemma sq_sub_add (y z : ℝ) : ENNReal.ofReal (y ^ 2) ≤ 2 * ENNReal.ofReal ((y - z) ^ 2) + 2 * ENNReal.ofReal (z ^ 2) := by
  have := ofReal_add_sq (y - z) z
  rwa [sub_add_cancel] at this

/-- **The fluxes of the mean of a gas are the viscous ones, up to small errors.** -/
theorem flux_est (H : CitedInputs) {V : FluidPar} (hV : IsGasPar V) {p : ℝ} (hp : 6 < p) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ ε₁ > (0 : ℝ),
    ∀ {γ C ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C ε a b f d₁ g s → T ∈ Ico a b → 0 < γ → 0 ≤ C →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε₁ → ∀ t ∈ Icc (a + 1) T, (∀ r ∈ Icc (t - 1) t, ∀ y, Dc η (Dg a T g 0 r y)) → ∀ x,
        (∀ k, |mm a b f k t x| ≤ η) → ∀ i : Fin 4, ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2) ≤ K * RR p a T d₁ g s η t x := by
  obtain ⟨K₁, hK₁, ε₁, hε₁, pt⟩ := point_est H hV
  obtain ⟨K₂, hK₂, c₀, hc₀, co⟩ := core hp V
  obtain ⟨K₃, hK₃, tg⟩ := tgt_sq V
  obtain ⟨Cg, hCg, hmg⟩ := mg_le
  obtain ⟨K₄, hK₄, m1⟩ := mm_sq hp 1
  obtain ⟨W, hW, hvc⟩ := vc_bd V
  set KA : ℝ≥0∞ := K₂ * (K₁ + 1) with hKA
  have hKAt : KA ≠ ⊤ := ENNReal.mul_ne_top hK₂ (ENNReal.add_ne_top.mpr ⟨hK₁, ENNReal.one_ne_top⟩)
  set c₂ : ℝ≥0∞ := ENNReal.ofReal (3 * (2 * Cg) ^ 2) with hc₂
  set KB : ℝ≥0∞ := 2 * K₁ + 2 * (c₂ * (3 * (2 * K₁ + 2 * K₃))) with hKB
  have hKBt : KB ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hK₁, ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) hK₁, ENNReal.mul_ne_top (by norm_num) hK₃⟩)))⟩
  set KC : ℝ≥0∞ := K₂ * (KB + 1) with hKC
  have hKCt : KC ≠ ⊤ := ENNReal.mul_ne_top hK₂ (ENNReal.add_ne_top.mpr ⟨hKBt, ENNReal.one_ne_top⟩)
  set c₃ : ℝ≥0∞ := ENNReal.ofReal (3 * 2 ^ 2) with hc₃
  set KT : ℝ≥0∞ := 4 * (ENNReal.ofReal (W ^ 2) * K₄) with hKT
  have hKTt : KT ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₄)
  set K : ℝ≥0∞ := KA + (2 * KC + 2 * (c₃ * (3 * (2 * KA + 2 * KT)))) with hK
  have hKt : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hKAt, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hKCt, ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) hKAt, ENNReal.mul_ne_top (by norm_num) hKTt⟩)))⟩⟩
  refine ⟨K, hKt, min ε₁ (min (1 / (50 * c₀)) (1 / 50)), by positivity, fun {γ C ε a b T f f₀ d₁ g s} hG hS hT hγ hC η hη hη' t ht hDc x hmm => ?_⟩
  have e1 : η ≤ ε₁ := hη'.trans (min_le_left _ _)
  have e2 : c₀ * η ≤ 1 / 50 := by
    have := hη'.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have e3 : η ≤ 1 / 50 := hη'.trans ((min_le_right _ _).trans (min_le_right _ _))
  set gm : Fin 9 → ℝ → ℝ → ℝ := fun k r y => mg (Dg a T g 0 r y) k with hgm
  set Q : ℝ → ℝ → ℝ≥0∞ := fun r y => pT a T g s r y + pW a T g 1 r y + pS a T s r y + ENNReal.ofReal (η ^ 2) * pG a T g 1 r y with hQ
  set α := ENNReal.ofReal (η ^ 2) with hα
  have α1 : α ≤ 1 := by rw [hα, ENNReal.ofReal_le_one]; exact pow_le_one₀ hη (by linarith)
  have mT : Measurable (Function.uncurry (pT a T g s)) := by
    have : Jm fun t x v => Tc a T g s t x v - Proj (Tc a T g s t x) v := (Tc_jm hS hT).sub (jm_Proj (Tc_jm hS hT))
    exact jm_nn this 0
  have mW : Measurable (Function.uncurry (pW a T g 1)) := by
    have : Jm fun t x v => Dg a T g 1 t x v - Proj (Dg a T g 1 t x) v := (Dg_jm hS hT 1).sub (jm_Proj (Dg_jm hS hT 1))
    exact jm_nn this 0
  have mS : Measurable (Function.uncurry (pS a T s)) := jm_nn (Ds_jm hS hT) 0
  set bT := bx (pT a T g s) t x with hbT
  set bW := bx (pW a T g 1) t x with hbW
  set bS := bx (pS a T s) t x with hbS
  set bRr := bx (pR p a T d₁) t x with hbR
  set bG := bx (pG a T g 1) t x with hbG
  have bQ : bx Q t x = bT + bW + bS + α * bG := by
    have m2 : Measurable (Function.uncurry fun r y => pT a T g s r y + pW a T g 1 r y) := mT.add mW
    have m3 : Measurable (Function.uncurry fun r y => pT a T g s r y + pW a T g 1 r y + pS a T s r y) := m2.add mS
    simp only [hQ]
    rw [bx_add m3, bx_add m2, bx_add mT, bx_const_mul ENNReal.ofReal_ne_top]
  have hR : RR p a T d₁ g s η t x = bT + bW + bS + bRr + α * bG := rfl
  set R := RR p a T d₁ g s η t x with hRd
  have bQR : bx Q t x ≤ R := by
    rw [bQ, hR]
    calc _ ≤ bT + bW + bS + α * bG + bRr := le_self_add
      _ = _ := by ring
  have bD : bx (fun t x => nn 0 (Dg a T g 1 t x)) t x ≤ bG := bx_mono fun r _ y => nn_mono (by norm_num) _
  have rest : bRr + α * (bx (fun t x => nn 0 (Dg a T g 1 t x)) t x + bS) ≤ R := by
    rw [hR]
    calc _ ≤ bRr + α * (bG + bS) := by gcongr
      _ = bRr + α * bG + α * bS := by ring
      _ ≤ bRr + α * bG + 1 * bS := by gcongr
      _ ≤ bT + bW + (bRr + α * bG + 1 * bS) := le_add_self
      _ = _ := by ring
  have ne0 : ∀ r ∈ Icc (t - 1) t, ∀ y, 1 / 2 ≤ 1 + gm 0 r y := fun r hr y => (pt hS hT hγ hC η e1 r y (hDc r hr y)).2.2
  have nem : 1 / 2 ≤ 1 + mm a b f 0 t x := by have := abs_le.mp (hmm 0); linarith
  have pq : ∀ r ∈ Icc (t - 1) t, ∀ y i, ENNReal.ofReal ((Phx gm i r y - tgt V (Dg a T g 1 r y) i) ^ 2) ≤ K₁ * Q r y := fun r hr y i =>
    (pt hS hT hγ hC η e1 r y (hDc r hr y)).1 i
  obtain ⟨n0, n1, n2, n3⟩ := Phx_Nq (mm a b f) (t := t) (x := x) (by linarith)
  -- the first three fluxes
  have three : ∀ i : Fin 4, i ≠ 3 → ENNReal.ofReal ((Phx (mm a b f) i t x - tgm V (mm a b f) i t x) ^ 2) ≤ KA * R := by
    intro i hi
    have hq : ∀ r ∈ Icc (t - 1) t, ∀ y, ENNReal.ofReal ((Nq (fun k => mg (Dg a T g 0 r y) k) i - mg (Dg a T g 0 r y) (fl i) -
        tgt V (Dg a T g 1 r y) i) ^ 2) ≤ K₁ * Q r y := by
      intro r hr y
      have h1 := pq r hr y i
      obtain ⟨k0, k1, k2, -⟩ := Phx_Nq gm (t := r) (x := y) (by linarith [ne0 r hr y])
      have e : Phx gm i r y = Nq (fun k => gm k r y) i - gm (fl i) r y := by
        fin_cases i
        · exact k0
        · exact k1
        · exact k2
        · exact absurd rfl hi
      rw [e] at h1
      exact h1
    have h2 := co hG hS hT hγ hC η hη e2 t ht hDc x hmm i _ hq
    have e : Phx (mm a b f) i t x = Nq (fun k => mm a b f k t x) i - mm a b f (fl i) t x := by
      fin_cases i
      · exact n0
      · exact n1
      · exact n2
      · exact absurd rfl hi
    rw [e]
    refine h2.trans ?_
    rw [bx_const_mul hK₁, add_assoc]
    calc _ ≤ K₂ * (K₁ * R + R) := by gcongr
      _ = _ := by rw [hKA]; ring
  intro i
  by_cases hi : i ≠ 3
  · exact (three i hi).trans (mul_le_mul_left le_self_add _)
  · push Not at hi
    subst hi
    -- the flux of the heat
    have gz : ∀ r ∈ Icc (t - 1) t, ∀ y k, |gm k r y| ≤ Cg * η := fun r hr y k => hmg η _ (hDc r hr y) k
    have hq : ∀ r ∈ Icc (t - 1) t, ∀ y, ENNReal.ofReal ((Nq (fun k => mg (Dg a T g 0 r y) k) 3 - mg (Dg a T g 0 r y) (fl 3) -
        tgt V (Dg a T g 1 r y) 3) ^ 2) ≤ KB * Q r y := by
      intro r hr y
      obtain ⟨k0, k1, k2, k3⟩ := Phx_Nq gm (t := r) (x := y) (by linarith [ne0 r hr y])
      set Sg := ux gm 0 r y * Phx gm 0 r y + (ux gm 1 r y * Phx gm 1 r y + ux gm 2 r y * Phx gm 2 r y) with hSg
      have e : Nq (fun k => mg (Dg a T g 0 r y) k) 3 - mg (Dg a T g 0 r y) (fl 3) - tgt V (Dg a T g 1 r y) 3 =
          (Phx gm 3 r y - tgt V (Dg a T g 1 r y) 3) + Sg := by
        have : mg (Dg a T g 0 r y) (fl 3) = gm 8 r y := rfl
        rw [k3, this]; ring
      have ph : ∀ i, ENNReal.ofReal (Phx gm i r y ^ 2) ≤ 2 * (K₁ * Q r y) + 2 * (K₃ * pG a T g 1 r y) := fun i => by
        refine (sq_sub_add _ (tgt V (Dg a T g 1 r y) i)).trans (add_le_add (mul_le_mul_right (pq r hr y i) _) (mul_le_mul_right ?_ _))
        exact (tg _ (Dg_meas hS hT 1 r y) i).trans (mul_le_mul_right (nn_mono (by norm_num) _) _)
      have u := ux_le (m := gm) (ne0 r hr y) (gz r hr y)
      have sS : ENNReal.ofReal (Sg ^ 2) ≤ c₂ * (3 * (2 * K₁ + 2 * K₃)) * Q r y := by
        refine (sq3 (u 0) (u 1) (u 2)).trans ?_
        have ec : ENNReal.ofReal (3 * (2 * (Cg * η)) ^ 2) = c₂ * α := by
          rw [hc₂, hα, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        rw [ec]
        have aQ : α * (2 * (K₁ * Q r y) + 2 * (K₃ * pG a T g 1 r y)) ≤ (2 * K₁ + 2 * K₃) * Q r y := by
          have h1 : α * pG a T g 1 r y ≤ Q r y := le_add_self
          calc _ = 2 * K₁ * (α * Q r y) + 2 * K₃ * (α * pG a T g 1 r y) := by ring
            _ ≤ 2 * K₁ * (1 * Q r y) + 2 * K₃ * Q r y := by gcongr
            _ = _ := by ring
        calc _ ≤ c₂ * α * ((2 * (K₁ * Q r y) + 2 * (K₃ * pG a T g 1 r y)) + (2 * (K₁ * Q r y) + 2 * (K₃ * pG a T g 1 r y)) +
              (2 * (K₁ * Q r y) + 2 * (K₃ * pG a T g 1 r y))) := by gcongr <;> exact ph _
          _ = c₂ * (3 * (α * (2 * (K₁ * Q r y) + 2 * (K₃ * pG a T g 1 r y)))) := by ring
          _ ≤ c₂ * (3 * ((2 * K₁ + 2 * K₃) * Q r y)) := by gcongr
          _ = _ := by ring
      rw [e]
      refine (ofReal_add_sq _ _).trans ?_
      calc _ ≤ 2 * (K₁ * Q r y) + 2 * (c₂ * (3 * (2 * K₁ + 2 * K₃)) * Q r y) := by gcongr; exact pq r hr y 3
        _ = _ := by rw [hKB]; ring
    have h2 := co hG hS hT hγ hC η hη e2 t ht hDc x hmm 3 _ hq
    set Sm := ux (mm a b f) 0 t x * Phx (mm a b f) 0 t x + (ux (mm a b f) 1 t x * Phx (mm a b f) 1 t x + ux (mm a b f) 2 t x * Phx (mm a b f) 2 t x) with hSm
    have e : Phx (mm a b f) 3 t x - tgm V (mm a b f) 3 t x =
        (Nq (fun k => mm a b f k t x) 3 - mm a b f (fl 3) t x - tgm V (mm a b f) 3 t x) + -Sm := by
      have : mm a b f (fl 3) t x = mm a b f 8 t x := rfl
      rw [n3, this]; ring
    have dt1 : ∀ k, ENNReal.ofReal (dy (mm a b f k) t x ^ 2) ≤ K₄ * (bRr + bG) := fun k =>
      (m1 hG hS hT t ht k x).trans (mul_le_mul_right (add_le_add le_rfl bD) _)
    have tm : ∀ i, ENNReal.ofReal (tgm V (mm a b f) i t x ^ 2) ≤ KT * (bRr + bG) := fun i => by
      rw [tgm_vc]
      refine (ofReal_add_sq _ _).trans ?_
      have h1 : ∀ (c : ℝ) (k : Fin 9), |c| ≤ W → ENNReal.ofReal ((c * dy (mm a b f k) t x) ^ 2) ≤ ENNReal.ofReal (W ^ 2) * (K₄ * (bRr + bG)) := by
        intro c k hc
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (dt1 k)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      calc _ ≤ 2 * (ENNReal.ofReal (W ^ 2) * (K₄ * (bRr + bG))) + 2 * (ENNReal.ofReal (W ^ 2) * (K₄ * (bRr + bG))) := by
            gcongr
            · exact h1 _ _ (hvc i).1
            · exact h1 _ _ (hvc i).2
        _ = _ := by rw [hKT]; ring
    have pm : ∀ i : Fin 4, i ≠ 3 → ENNReal.ofReal (Phx (mm a b f) i t x ^ 2) ≤ 2 * (KA * R) + 2 * (KT * (bRr + bG)) := fun i hi =>
      (sq_sub_add _ (tgm V (mm a b f) i t x)).trans (add_le_add (mul_le_mul_right (three i hi) _) (mul_le_mul_right (tm i) _))
    have u := ux_le (m := mm a b f) nem hmm
    have aR : α * (bRr + bG) ≤ R := by
      rw [hR]
      calc _ = α * bRr + α * bG := by ring
        _ ≤ 1 * bRr + α * bG := by gcongr
        _ ≤ bT + bW + bS + (1 * bRr + α * bG) := le_add_self
        _ = _ := by ring
    have sS : ENNReal.ofReal ((-Sm) ^ 2) ≤ c₃ * (3 * (2 * KA + 2 * KT)) * R := by
      rw [neg_sq]
      refine (sq3 (u 0) (u 1) (u 2)).trans ?_
      have ec : ENNReal.ofReal (3 * (2 * η) ^ 2) = c₃ * α := by
        rw [hc₃, hα, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [ec]
      have aQ : α * (2 * (KA * R) + 2 * (KT * (bRr + bG))) ≤ (2 * KA + 2 * KT) * R := by
        calc _ = 2 * KA * (α * R) + 2 * KT * (α * (bRr + bG)) := by ring
          _ ≤ 2 * KA * (1 * R) + 2 * KT * R := by gcongr
          _ = _ := by ring
      calc _ ≤ c₃ * α * ((2 * (KA * R) + 2 * (KT * (bRr + bG))) + (2 * (KA * R) + 2 * (KT * (bRr + bG))) + (2 * (KA * R) + 2 * (KT * (bRr + bG)))) := by
            gcongr
            · exact pm 0 (by decide)
            · exact pm 1 (by decide)
            · exact pm 2 (by decide)
        _ = c₃ * (3 * (α * (2 * (KA * R) + 2 * (KT * (bRr + bG))))) := by ring
        _ ≤ c₃ * (3 * ((2 * KA + 2 * KT) * R)) := by gcongr
        _ = _ := by ring
    rw [e]
    refine (ofReal_add_sq _ _).trans ?_
    have h3 : K₂ * (bx (fun r y => KB * Q r y) t x + bRr + α * (bx (fun t x => nn 0 (Dg a T g 1 t x)) t x + bS)) ≤ KC * R := by
      rw [bx_const_mul hKBt, add_assoc]
      calc _ ≤ K₂ * (KB * R + R) := by gcongr
        _ = _ := by rw [hKC]; ring
    calc _ ≤ 2 * (KC * R) + 2 * (c₃ * (3 * (2 * KA + 2 * KT)) * R) := by gcongr; exact h2.trans h3
      _ = (2 * KC + 2 * (c₃ * (3 * (2 * KA + 2 * KT)))) * R := by ring
      _ ≤ _ := mul_le_mul_left le_add_self _

end DiffusionWaves.FB
