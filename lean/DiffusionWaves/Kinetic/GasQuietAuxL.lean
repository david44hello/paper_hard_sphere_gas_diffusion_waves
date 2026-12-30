-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.GasQuietAuxF

public import DiffusionWaves.Kinetic.GasQuietAuxG

public import DiffusionWaves.Kinetic.GasQuietAuxK

public import DiffusionWaves.Kinetic.FluidBoundsAuxTf

public import DiffusionWaves.Kinetic.FluidBoundsAuxJ

import Mathlib.Tactic

@[expose] public section

/-!
# The flow at the end of a long time interval with a small amplitude
-/

namespace DiffusionWaves.GQ

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler FB FT FB.GL GF

open scoped ENNReal Topology

/-- An exponential in a long time is smaller than a power of the amplitude. -/
lemma exp_sm {c : ℝ} (hc : 0 < c) : ∃ δ > (0 : ℝ), ∀ e : ℝ, 0 < e → e < 1 → e ≤ δ → ∀ L : ℝ, 1 ≤ L * e ^ 2 → Real.exp (-(c * L)) ≤ e ^ 4 := by
  refine ⟨c ^ 3 / 6, by positivity, fun e he he1 hd L hL => ?_⟩
  have e2 : 0 < e ^ 2 := by positivity
  have hL0 : 0 < L := by
    by_contra h
    push_neg at h
    nlinarith
  have h1 := Real.pow_div_factorial_le_exp (c * L) (by positivity) 3
  have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h1
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ (by positivity) (le_trans ?_ h1)
  have h4 : 1 ≤ (L * e ^ 2) ^ 3 := one_le_pow₀ hL
  have h5 : 6 * e ^ 2 ≤ c ^ 3 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have h6 : 6 * e ^ 2 * 1 ≤ c ^ 3 * (L * e ^ 2) ^ 3 := by gcongr
  have h7 : c ^ 3 * (L * e ^ 2) ^ 3 = e ^ 2 * ((c * L) ^ 3 * e ^ 4) := by ring
  rw [h7] at h6
  have h8 : 6 ≤ (c * L) ^ 3 * e ^ 4 := by
    have : e ^ 2 * 6 ≤ e ^ 2 * ((c * L) ^ 3 * e ^ 4) := by linarith
    exact le_of_mul_le_mul_left this e2
  linarith

lemma split_c {k z : ℝ} (hk : 0 ≤ k) : ENNReal.ofReal (k * z) = ENNReal.ofReal k * ENNReal.ofReal z := ENNReal.ofReal_mul hk

set_option maxHeartbeats 1600000 in
/-- **The flow after the good times.** -/
theorem quiet_main (H : CitedInputs) {p : ℝ} (hp : 6 < p) {V : FluidPar} (hV : IsGasPar V) {γ C₀ CE c₂ κ : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C₀) (hCE : 1 ≤ CE)
    (hc₂ : 0 < c₂) (hκ : 0 ≤ κ) : ∃ Q : ℝ≥0∞, Q ≠ ⊤ ∧ ∃ δ > (0 : ℝ), ∀ {ε a b T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {d₁ : ℝ → Phase → ℝ}
    {g s : ℝ → ℝ → Vec3 → ℝ}, Gs p ε a b f f₀ → Split p γ C₀ ε a b f d₁ g s → EB CE c₂ γ a b g s → cq p * ε ≤ 1 / 50 → T ∈ Ico a b →
      ∀ e ∈ Ioo (0 : ℝ) 1, e ≤ δ → ∀ L : ℝ, L = T - a → 1 ≤ L * e ^ 2 → (∀ t ∈ Icc a T, ∀ x, vsq 1 (g t x) ≤ (κ * e) ^ 2) →
        (∀ r ∈ Icc a T, ∀ y, Dc (κ * e) (Dg a T g 0 r y)) →
        (∀ r ∈ Icc (a + 1) T, ∀ k x, |mm a b f k r x| ≤ κ * e ∧ |(dy^[1] (mm a b f k)) r x| ≤ κ * e) →
          (gasFlow V (a + 1) f).Solves V (Ioo (a + 1) b) ∧
          (∀ r ∈ Icc (a + L / 2) T, r ∈ Ioo (a + 1) b ∧ (∀ y, (gasFlow V (a + 1) f).absU r y ≤ 540 * (κ * e)) ∧
            (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDU 1 r y ^ 2)) ≤ Q * ENNReal.ofReal (e ^ 2) ∧
            (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDU 2 r y ^ 2)) ≤ Q * ENNReal.ofReal (e ^ 4) ∧
            (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDU 3 r y ^ 2)) ≤ Q * ENNReal.ofReal (e ^ 4) ∧
            (∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDR 0 r y ^ 2)) ≤ Q * ENNReal.ofReal (e ^ 4)) ∧
          (∫⁻ r in Icc (a + L / 2) T, ((∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDU 3 r y ^ 2)) +
            ∫⁻ y, ENNReal.ofReal ((gasFlow V (a + 1) f).absDR 2 r y ^ 2))) ≤ Q * ENNReal.ofReal (e ^ 4) := by
  obtain ⟨Ku, hKu, hun⟩ := un_data (κ := κ) hCE hc₂ hC
  have hKu0 : 0 ≤ Ku := by linarith
  obtain ⟨cp, hcp, Mp, hMp, hperp⟩ := perp_two (κ := κ) H hC hKu0
  obtain ⟨Kf, hKf, ε₁, hε₁, hflow⟩ := flow_int H hV hp (κ := 9) (by norm_num)
  obtain ⟨K2, hK2, h2⟩ := flow_two (V := V) hp (κ := 9) (by norm_num)
  obtain ⟨K3, hK3, η₀, hη₀, hflux⟩ := flux_err_int H hV hp
  obtain ⟨δ₁, hδ₁, hexp1⟩ := exp_sm (c := γ / 16) (by positivity)
  obtain ⟨δ₂, hδ₂, hexp2⟩ := exp_sm (c := cp / 8) (by positivity)
  -- the constants
  obtain ⟨u, hu⟩ : ∃ u, u = ENNReal.ofReal Ku := ⟨_, rfl⟩
  have tu : u ≠ ⊤ := by rw [hu]; exact ENNReal.ofReal_ne_top
  obtain ⟨w, hw⟩ : ∃ w, w = ENNReal.ofReal (κ ^ 2) := ⟨_, rfl⟩
  have tw : w ≠ ⊤ := by rw [hw]; exact ENNReal.ofReal_ne_top
  have ad : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x + y ≠ ⊤ := fun h h' => ENNReal.add_ne_top.mpr ⟨h, h'⟩
  have ml : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x * y ≠ ⊤ := fun h h' => ENNReal.mul_ne_top h h'
  obtain ⟨W, hW⟩ : ∃ W, W = 4 * (K3 * (9 * u ^ 2 + w * (3 * u) + u + u + Mp + Mp)) + w * u := ⟨_, rfl⟩
  have tW : W ≠ ⊤ := by
    rw [hW]
    exact ad (ml (by norm_num) (ml hK3 (ad (ad (ad (ad (ad (ml (by norm_num) (ENNReal.pow_ne_top tu)) (ml tw (ml (by norm_num) tu))) tu) tu) hMp) hMp))) (ml tw tu)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Kf * u + K2 * (2 * u) + K2 * u + K2 * W + (K2 + Kf) * u := ⟨_, rfl⟩
  have tQ : Q ≠ ⊤ := by rw [hQ]; exact ad (ad (ad (ad (ml hKf tu) (ml hK2 (ml (by norm_num) tu))) (ml hK2 tu)) (ml hK2 tW)) (ml (ad hK2 hKf) tu)
  refine ⟨Q, tQ, min (min δ₁ δ₂) (min (1 / 3) (min (1 / (50 * (κ + 1))) (min (ε₁ / (κ + 1)) (η₀ / (κ + 1))))), by positivity,
    fun {ε a b T f f₀ d₁ g s} hG hS hE hq hT e he heδ L hL hLe hv hD hm => ?_⟩
  have he0 := he.1
  have d1 : e ≤ δ₁ := heδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : e ≤ δ₂ := heδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : e ≤ 1 / 3 := heδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : κ * e ≤ 1 / 50 := by
    have h1 : e ≤ 1 / (50 * (κ + 1)) := heδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have d5 : κ * e ≤ ε₁ := by
    have h1 : e ≤ ε₁ / (κ + 1) := heδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have d6 : κ * e ≤ η₀ := by
    have h1 : e ≤ η₀ / (κ + 1) := heδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have e2 : 0 < e ^ 2 := by positivity
  have e4 : 0 < e ^ 4 := by positivity
  have hL8 : 8 ≤ L := by
    have h1 : e ^ 2 ≤ 1 / 9 := by nlinarith
    by_contra h
    push_neg at h
    have h2 : L * e ^ 2 ≤ 8 * e ^ 2 := by gcongr
    linarith
  have hη0 : 0 ≤ κ * e := by positivity
  have hex : Real.exp (-(γ * (L / 16))) ≤ e ^ 4 := by
    have := hexp1 e he0 he.2 d1 L hLe
    rwa [show γ / 16 * L = γ * (L / 16) by ring] at this
  obtain ⟨s₂, hs₂, hU⟩ := hun hS hE hγ T hT e he L hL hLe hex hv hD
  have hb2 := hG.hab
  have hJa : Ioo (a + 1) b ⊆ Ico (a + 1) b := fun t ht => ⟨ht.1.le, ht.2⟩
  have hql := FT.qm_l2 hG hS hγ
  have hLC := fun k => FT.mm_LC hG hS hγ k 2
  have hsol : (gasFlow V (a + 1) f).Solves V (Ioo (a + 1) b) := hG.solves hq hql isOpen_Ioo hJa hV.γ_eq
  set F := gasFlow V (a + 1) f with hF
  have mR := m_R hS hT
  have mS := m_S hS hT
  have mG := m_G hS hT 1
  have mT := jm_nn (Tc_jm hS hT) 0
  have mC := m_PC hS hT (κ * e)
  -- the data at one time
  have at_r : ∀ r ∈ Icc (a + L / 2) T, r ∈ Ioo (a + 1) b ∧ r ∈ Icc (a + 1) T ∧ r ∈ Icc (s₂ + 1) T ∧ ∃ o : MomT, o.η = κ * e ∧ (∀ x, o.s 1 x ≤ 9 * o.η) ∧
      FD (Ioo (a + 1) b) V (massY (a + 1) f) (mm a b f) F r o := fun r hr => by
    have r1 : r ∈ Ioo (a + 1) b := ⟨by linarith [hr.1], hr.2.trans_lt hT.2⟩
    have r2 : r ∈ Icc (a + 1) T := ⟨r1.1.le, hr.2⟩
    refine ⟨r1, r2, ⟨by linarith [hs₂.2, hr.1], hr.2⟩, ⟨fun k x => mm a b f k r x, κ * e, hη0, d4, fun k => FT.mm_smooth hG k r, fun k x => (hm r r2 k x).1⟩, rfl,
      fun x => ?_, ⟨hG.fs hq hql isOpen_Ioo hJa, hG.mc hq hql isOpen_Ioo hJa, hG.rep hq hql isOpen_Ioo hJa V, r1, fun _ _ => rfl⟩⟩
    unfold MomT.s
    calc _ ≤ ∑ _k : Fin 9, κ * e := Finset.sum_le_sum fun k _ => (hm r r2 k x).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have dcr : ∀ r ∈ Icc (a + 1) T, ∀ q ∈ Icc (r - 1) r, ∀ y, Dc (κ * e) (Dg a T g 0 q y) := fun r hr q hq' y =>
    hD q ⟨by linarith [hr.1, hq'.1], hq'.2.trans hr.2⟩ y
  have jC : ∀ r ∈ Icc (s₂ + 1) T, Jt (PC p a T d₁ g (κ * e)) r ≤ u * ENNReal.ofReal (e ^ 4) := fun r hr => by
    rw [hu, ← split_c hKu0]
    exact (Wd_sub _ (by linarith [hr.1]) hr.2).trans hU.C3
  refine ⟨hsol, fun r hr => ?_, ?_⟩
  · obtain ⟨r1, r2, r3, o, hoη, ho1, hFD⟩ := at_r r hr
    obtain ⟨f0, f1, -, -, -, -, -⟩ := hflow hG hS hT hγ hC hLC hFD r2 (hoη.le.trans d5) (by rw [hoη]; exact dcr r r2) ho1
    obtain ⟨g2, g3, g0⟩ := h2 hG hS hT hLC hFD r2 ho1
    rw [hoη] at g3 g0
    have jB : Jt (PB p a T d₁ g) r ≤ u * ENNReal.ofReal (e ^ 2) := by rw [hu, ← split_c hKu0]; exact hU.B r r3
    have jR : Jt (pR p a T d₁) r ≤ u * ENNReal.ofReal (e ^ 4) := by rw [hu, ← split_c hKu0]; exact hU.R r r3
    have jS : Jt (pS a T s) r ≤ u * ENNReal.ofReal (e ^ 4) := by rw [hu, ← split_c hKu0]; exact hU.S r r3
    have j2 : Jt (fun r x => nn 0 (Dg a T g 2 r x)) r ≤ u * ENNReal.ofReal (e ^ 4) := by rw [hu, ← split_c hKu0]; exact hU.G2 r r3
    have jG : Jt (pG a T g 1) r ≤ u * ENNReal.ofReal (e ^ 2) := by rw [hu, ← split_c hKu0]; exact hU.G1 r r3
    have jT : Jt (fun r x => nn 0 (Tc a T g s r x)) r ≤ u * ENNReal.ofReal (e ^ 2) := by rw [hu, ← split_c hKu0]; exact hU.T0 r r3
    have o42 : ENNReal.ofReal (e ^ 4) ≤ ENNReal.ofReal (e ^ 2) := ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one he0.le he.2.le (by norm_num))
    have o22 : ENNReal.ofReal (e ^ 2) * ENNReal.ofReal (e ^ 2) = ENNReal.ofReal (e ^ 4) := by rw [← ENNReal.ofReal_mul e2.le]; congr 1; ring
    have jQ : Jt (PQ p a T d₁ g) r ≤ 2 * u * ENNReal.ofReal (e ^ 4) := by
      have h1 : Jt (PQ p a T d₁ g) r = Jt (pR p a T d₁) r + Jt (fun r x => nn 0 (Dg a T g 2 r x)) r :=
        Wd_add (P := pR p a T d₁) (Q := fun r x => nn 0 (Dg a T g 2 r x)) mR (r - 1) r
      rw [h1]
      calc _ ≤ u * ENNReal.ofReal (e ^ 4) + u * ENNReal.ofReal (e ^ 4) := add_le_add jR j2
        _ = _ := by ring
    have jP : Jt (PP a T g s) r ≤ 3 * u * ENNReal.ofReal (e ^ 2) := by
      have h1 : Jt (PP a T g s) r = Jt (fun r x => nn 0 (Tc a T g s r x)) r + Jt (pG a T g 1) r + Jt (pS a T s) r := by
        have e1 := Wd_add (P := fun r x => nn 0 (Tc a T g s r x) + pG a T g 1 r x) (Q := pS a T s) (mT.add mG) (r - 1) r
        have e2 := Wd_add (P := fun r x => nn 0 (Tc a T g s r x)) (Q := pG a T g 1) mT (r - 1) r
        rw [e2] at e1
        exact e1
      rw [h1]
      calc _ ≤ u * ENNReal.ofReal (e ^ 2) + u * ENNReal.ofReal (e ^ 2) + u * ENNReal.ofReal (e ^ 2) := by
            gcongr
            exact jS.trans (by gcongr)
        _ = _ := by ring
    have hη2 : ENNReal.ofReal ((κ * e) ^ 2) = w * ENNReal.ofReal (e ^ 2) := by rw [hw, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    obtain ⟨pt, px⟩ := hperp hS hT hγ e s₂ (by linarith [hs₂.1]) hU r r3 (by
      refine le_trans (Real.exp_le_exp.mpr ?_) (hexp2 e he0 he.2 d2 L hLe)
      have h1 : L / 8 ≤ r - (s₂ + 1) := by linarith [hr.1, hs₂.2]
      have h2 : cp * (L / 8) ≤ cp * (r - (s₂ + 1)) := by gcongr
      linarith)
    have hR0 : (∑ i, ∫⁻ x, ENNReal.ofReal ((Phx (mm a b f) i r x - tgm V (mm a b f) i r x) ^ 2)) + ENNReal.ofReal ((κ * e) ^ 2) * Jt (PB p a T d₁ g) r ≤
        W * ENNReal.ofReal (e ^ 4) := by
      have h1 : ∀ i, (∫⁻ x, ENNReal.ofReal ((Phx (mm a b f) i r x - tgm V (mm a b f) i r x) ^ 2)) ≤
          K3 * (9 * u ^ 2 + w * (3 * u) + u + u + Mp + Mp) * ENNReal.ofReal (e ^ 4) := fun i => by
        refine (hflux hG hS hT hγ hC (κ * e) d6 r r2 (dcr r r2) (fun k x => (hm r r2 k x).1) i).trans ?_
        calc _ ≤ K3 * ((3 * u * ENNReal.ofReal (e ^ 2)) ^ 2 + (w * ENNReal.ofReal (e ^ 2)) * (3 * u * ENNReal.ofReal (e ^ 2)) + u * ENNReal.ofReal (e ^ 4) +
              u * ENNReal.ofReal (e ^ 4) + Mp * ENNReal.ofReal (e ^ 4) + Mp * ENNReal.ofReal (e ^ 4)) := by
              rw [hη2]
              gcongr
          _ = _ := by rw [← o22]; ring
      calc _ ≤ (∑ _i : Fin 4, K3 * (9 * u ^ 2 + w * (3 * u) + u + u + Mp + Mp) * ENNReal.ofReal (e ^ 4)) +
            (w * ENNReal.ofReal (e ^ 2)) * (u * ENNReal.ofReal (e ^ 2)) := by
            rw [hη2]
            gcongr with i
            exact h1 i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hW, ← o22]; push_cast; ring
    have up : ∀ {X : ℝ≥0∞} {q z : ℝ≥0∞}, X ≤ q * z → q ≤ Q → X ≤ Q * z := fun h hq => h.trans (mul_le_mul_left hq _)
    refine ⟨r1, fun y => ?_, ?_, ?_, ?_, ?_⟩
    · refine (flow_U hFD y).1.trans ?_
      have h1 : o.s 0 (Xi (massY (a + 1) f) r y) ≤ 9 * (κ * e) := by
        unfold MomT.s
        calc _ ≤ ∑ _k : Fin 9, κ * e := Finset.sum_le_sum fun k _ => (o.le k _).trans hoη.le
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      linarith
    · refine up (q := Kf * u) (f1.trans ?_) (by rw [hQ]; exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
      rw [mul_assoc]; gcongr
    · refine up (q := K2 * (2 * u)) (g2.trans ?_) (by rw [hQ]; exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add)))
      rw [mul_assoc]; gcongr
    · refine up (q := K2 * u) (g3.trans ?_) (by rw [hQ]; exact le_add_self.trans (le_self_add.trans le_self_add))
      rw [mul_assoc]; gcongr; exact jC r r3
    · refine up (q := K2 * W) (g0.trans ?_) (by rw [hQ]; exact le_add_self.trans le_self_add)
      rw [mul_assoc]; gcongr
  · have h1 : ∀ r ∈ Icc (a + L / 2) T, (∫⁻ y, ENNReal.ofReal (F.absDU 3 r y ^ 2)) + (∫⁻ y, ENNReal.ofReal (F.absDR 2 r y ^ 2)) ≤
        (K2 + Kf) * Jt (PC p a T d₁ g (κ * e)) r := fun r hr => by
      obtain ⟨r1, r2, r3, o, hoη, ho1, hFD⟩ := at_r r hr
      obtain ⟨-, -, -, -, -, -, f2⟩ := hflow hG hS hT hγ hC hLC hFD r2 (hoη.le.trans d5) (by rw [hoη]; exact dcr r r2) ho1
      obtain ⟨-, g3, -⟩ := h2 hG hS hT hLC hFD r2 ho1
      rw [hoη] at g3 f2
      rw [add_mul]
      exact add_le_add g3 f2
    refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
    rw [lintegral_const_mul' _ _ (ad hK2 hKf)]
    calc _ ≤ (K2 + Kf) * Wd (PC p a T d₁ g (κ * e)) s₂ T := by
          gcongr
          exact (Jt_time mC _ _).trans (Wd_sub _ (by linarith [hs₂.2]) le_rfl)
      _ ≤ (K2 + Kf) * (u * ENNReal.ofReal (e ^ 4)) := by
          gcongr
          rw [hu, ← split_c hKu0]
          exact hU.C3
      _ = (K2 + Kf) * u * ENNReal.ofReal (e ^ 4) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_left (by rw [hQ]; exact le_add_self) _

end DiffusionWaves.GQ
