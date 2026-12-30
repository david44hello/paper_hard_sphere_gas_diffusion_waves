-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.SteepInteractionAuxF

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace SteepWork

open SteepAcoustic

lemma steep_l1_bound {f g : ℝ → ℝ} {M : ℝ} (hc : Continuous f)
    (hg : Integrable g volume) (h : ∀ y, |f y| ≤ g y) (hM : (∫ y, g y) ≤ M) :
    Integrable (fun y => |f y|) volume ∧ (∫ y, |f y|) ≤ M := by
  have hi : Integrable (fun y => |f y|) volume :=
    steep_dom hc.abs hg (fun y => by rw [abs_abs]; exact h y)
  exact ⟨hi, (integral_mono hi hg h).trans hM⟩

lemma steep_l2_bound {f g : ℝ → ℝ} {M : ℝ} (hc : Continuous f)
    (hg : Integrable g volume) (h : ∀ y, f y ^ 2 ≤ g y) (hM : (∫ y, g y) ≤ M) :
    Integrable (fun y => f y ^ 2) volume ∧ (∫ y, f y ^ 2) ≤ M := by
  have hi : Integrable (fun y => f y ^ 2) volume :=
    steep_dom (hc.pow 2) hg (fun y => by rw [abs_of_nonneg (sq_nonneg _)]; exact h y)
  exact ⟨hi, (integral_mono hi hg h).trans hM⟩

lemma steep_meas_dom {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g volume)
    (h : ∀ y, |f y| ≤ g y) : Integrable f volume :=
  hg.mono' hf.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact h y)

section

variable {σ L : ℝ}

set_option maxHeartbeats 1600000 in
/-- All properties of the profiles at one time. -/
lemma steep_profile_at {P : FluidPar} {F : Flow} {J : Set ℝ} {η ξ : ℝ → ℝ → ℝ}
    {K C₀ B t : ℝ} {G : ℝ → ℝ} (h : F.Solves P J) (ht : t ∈ J)
    (hσ : σ = 1 ∨ σ = -1) (k : SteepKernel σ L) (hL : 0 < L) (hK : 1 ≤ K)
    (hC₀ : 1 ≤ C₀) (hB : 0 < B)
    (hp : ∀ y, SteepPoint P F η ξ σ K t y)
    (hU : ∀ y, F.absU t y ≤ C₀ * B)
    (hUi : Integrable (fun y => F.absU t y ^ 2) volume)
    (hU₂ : (∫ y, F.absU t y ^ 2) ≤ C₀)
    (hdi : Integrable (steepDrag P F t) volume)
    (hdG : (∫ y, steepDrag P F t y) ≤ steepLoss P F t)
    (hG : Integrable G volume)
    (heG : ∀ y, |dt (steepProfiles P F η ξ σ).e t y| ≤ G y)
    (hraw : Integrable ((steepProfiles P F η ξ σ).raw k t) volume) :
    SteepProfileAt P F η ξ (steepProfiles P F η ξ σ) k (K * C₀) B t := by
  let p := steepProfiles P F η ξ σ
  let D := K * C₀
  have hK₀ : 0 < K := by linarith
  have hC : 0 < C₀ := by linarith
  have hD : 0 < D := mul_pos hK₀ hC
  have hKD : K ≤ D := le_mul_of_one_le_right hK₀.le hC₀
  have hc : 0 ≤ Real.sqrt P.γ := Real.sqrt_nonneg _
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hU₀ : ∀ y, 0 ≤ F.absU t y := fun y => by unfold Flow.absU; positivity
  have hm₀ := steep_mass_nonneg P F t
  have hd₀ := steep_drag_nonneg P F t
  have hloss := (steep_loss_bounds P F t).1
  have hreg : ∀ y, Regular p.z t y ∧ Regular p.A t y ∧ Regular p.J t y ∧
      Regular p.src t y ∧ Regular (p.zFlux P) t y :=
    fun y => steep_fields_regular h η ξ σ ht y
  have hslice : ∀ g : ℝ → ℝ → ℝ, (∀ y, Regular g t y) →
      Continuous (g t) ∧ Continuous (dy g t) := by
    intro g hg
    have hg' : ∀ s ∈ ({t} : Set ℝ), ∀ y, Regular g s y := by
      intro s hs y
      rw [mem_singleton_iff.mp hs]
      exact hg y
    obtain ⟨h₁, _, h₃⟩ := steep_regular_cont hg'
    have hx : ∀ y : ℝ, (t, y) ∈ ({t} : Set ℝ) ×ˢ (univ : Set ℝ) :=
      fun y => ⟨mem_singleton t, mem_univ y⟩
    exact ⟨h₁.comp_continuous (continuous_const.prodMk continuous_id) hx,
      h₃.comp_continuous (continuous_const.prodMk continuous_id) hx⟩
  obtain ⟨cz, cdz⟩ := hslice p.z fun y => (hreg y).1
  have cA := (hslice p.A fun y => (hreg y).2.1).1
  have cJ := (hslice p.J fun y => (hreg y).2.2.1).1
  have cs := (hslice p.src fun y => (hreg y).2.2.2.1).1
  have cdq := (hslice (p.zFlux P) fun y => (hreg y).2.2.2.2).2
  have dz : ∀ y, HasDerivAt (p.z t) (dy p.z t y) y :=
    fun y => regular_space (hreg y).1
  have hee : ∀ y, HasDerivAt (p.eFlux P t) (dy (p.eFlux P) t y) y ∧
      dt p.e t y = -σ * dy (p.eFlux P) t y + p.R t y := by
    intro y
    obtain ⟨K', hK'⟩ := (hp y).ac
    exact steep_e_equation h hσ ht y hK'
  have ce : Continuous (p.e t) := (hslice p.e fun y => by
    obtain ⟨K', hK'⟩ := (hp y).ac
    exact hK'.q).1
  have cx : Continuous (fun y => σ * acousticV P F ξ σ t y) :=
    continuous_const.mul (hslice (acousticV P F ξ σ) fun y => by
      obtain ⟨K', hK'⟩ := (hp y).ac
      exact hK'.v).1
  have cf : Continuous (p.f t) := by
    have he : p.f t = fun y => σ * acousticV P F ξ σ t y - Real.sqrt P.γ * p.e t y := by
      funext y
      change acousticQ P F ξ σ t y - Real.sqrt P.γ * acousticQ P F η σ t y =
        σ * (σ * acousticQ P F ξ σ t y) - Real.sqrt P.γ * acousticQ P F η σ t y
      linear_combination (-(acousticQ P F ξ σ t y)) * hs
    rw [he]
    exact cx.sub (continuous_const.mul ce)
  have ceF : Continuous (p.eFlux P t) :=
    continuous_iff_continuousAt.mpr fun y => (hee y).1.continuousAt
  have hz₂ : Integrable (fun y => p.z t y ^ 2) volume ∧
      (∫ y, p.z t y ^ 2) ≤ D ^ 2 := by
    apply steep_l2_bound cz (hUi.const_mul (K ^ 2))
    · intro y
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp y).z₀ 2
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hU₂ (sq_nonneg K)).trans ?_
      unfold D
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
      nlinarith only [hC₀]
  have hA₁ : Integrable (fun y => |p.A t y|) volume ∧ (∫ y, |p.A t y|) ≤ D := by
    apply steep_l1_bound cA (hUi.const_mul K) (fun y => (hp y).A)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hU₂ hK₀.le
  have hJ₂ : Integrable (fun y => p.J t y ^ 2) volume ∧
      (∫ y, p.J t y ^ 2) ≤ (D * Real.sqrt (steepLoss P F t)) ^ 2 := by
    apply steep_l2_bound cJ (hdi.const_mul (K ^ 2))
    · intro y
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hp y).J 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (hd₀ y)] at hh
    · rw [integral_const_mul, mul_pow, Real.sq_sqrt hloss]
      exact mul_le_mul (pow_le_pow_left₀ hK₀.le hKD 2) hdG
        (integral_nonneg hd₀) (sq_nonneg _)
  have hs₁ : Integrable (fun y => |p.src t y|) volume ∧
      (∫ y, |p.src t y|) ≤ D * steepLoss P F t := by
    apply steep_l1_bound cs (hdi.const_mul K) (fun y => (hp y).src)
    rw [integral_const_mul]
    exact mul_le_mul hKD hdG (integral_nonneg hd₀) hD.le
  have be : ∀ y, |p.e t y| ≤ D * steepMass P F t y :=
    fun y => steep_enlarge (hp y).e hKD (hm₀ y)
  have bf : ∀ y, |p.f t y| ≤ D * B * steepMass P F t y := by
    intro y
    refine (hp y).f.trans ?_
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hU y) (hm₀ y)) hK₀.le
    refine this.trans (le_of_eq ?_)
    unfold D
    ring
  have bH : ∀ y, |p.H t y| ≤ D * Real.sqrt (steepMass P F t y) *
      Real.sqrt (steepDrag P F t y) := by
    intro y
    rw [mul_assoc]
    exact steep_enlarge (hp y).H hKD (by positivity)
  have bR : ∀ y, |p.R t y| ≤ D * steepDrag P F t y :=
    fun y => steep_enlarge (hp y).R hKD (hd₀ y)
  have hW : ∀ y, |k.prim (p.z t) y| ≤ D * L ∧ |k.mean (p.z t) y| ≤ D * L⁻¹ :=
    fun y => k.L2 hL hD.le cz hz₂.1 hz₂.2 y
  have dW : ∀ y, HasDerivAt (k.prim (p.z t)) (k.prim (dy p.z t) y) y :=
    fun y => k.prim_space cdz dz y
  have cW : Continuous (k.prim (p.z t)) :=
    continuous_iff_continuousAt.mpr fun y => (dW y).continuousAt
  let Λ : ℝ → ℝ := fun y => K * F.absU t y ^ 2 + steepDrag P F t y
  have hΛ : Integrable Λ volume := (hUi.const_mul K).add hdi
  have hmΛ : ∀ y, steepMass P F t y ≤ Λ y := fun y =>
    (hp y).mass.trans (le_add_of_nonneg_right (hd₀ y))
  have hqΛ : ∀ y, Real.sqrt (steepMass P F t y) * Real.sqrt (steepDrag P F t y) ≤ Λ y := by
    intro y
    have h₁ := sq_nonneg (Real.sqrt (steepMass P F t y) - Real.sqrt (steepDrag P F t y))
    rw [sub_sq, Real.sq_sqrt (hm₀ y), Real.sq_sqrt (hd₀ y)] at h₁
    have h₂ := (hp y).mass
    change _ ≤ K * F.absU t y ^ 2 + steepDrag P F t y
    linarith only [h₁, h₂, hm₀ y, hd₀ y]
  have hΛ₀ : ∀ y, 0 ≤ Λ y := fun y => (hm₀ y).trans (hmΛ y)
  let X := Real.sqrt P.γ * D + D * B + D
  have hX : 0 ≤ X := by unfold X; positivity
  have bF : ∀ y, |p.eFlux P t y| ≤ X * Λ y := by
    intro y
    have h₁ : |Real.sqrt P.γ * p.e t y| ≤ Real.sqrt P.γ * D * Λ y := by
      rw [abs_mul, abs_of_nonneg hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((be y).trans
        (mul_le_mul_of_nonneg_left (hmΛ y) hD.le)) hc
    have h₂ : |p.f t y| ≤ D * B * Λ y :=
      (bf y).trans (mul_le_mul_of_nonneg_left (hmΛ y) (by positivity))
    have h₃ : |p.H t y| ≤ D * Λ y := by
      refine (bH y).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hqΛ y) hD.le
    change |Real.sqrt P.γ * p.e t y + p.f t y - p.H t y| ≤ _
    refine (steep_abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h₁ h₂)) h₃).trans (le_of_eq ?_))
    unfold X
    ring
  have bdF : ∀ y, |dy (p.eFlux P) t y| ≤ D * steepDrag P F t y + G y := by
    intro y
    have he : dy (p.eFlux P) t y = σ * (p.R t y - dt p.e t y) := by
      linear_combination σ * (hee y).2 - dy (p.eFlux P) t y * hs
    rw [he, abs_mul, hσ', one_mul]
    exact (steep_abs_sub _ _).trans (add_le_add (bR y) (heG y))
  have mdF : Measurable (dy (p.eFlux P) t) := measurable_deriv (p.eFlux P t)
  have mdW : Measurable (k.prim (dy p.z t)) := by
    have he : k.prim (dy p.z t) = deriv (k.prim (p.z t)) :=
      funext fun y => (dW y).deriv.symm
    rw [he]
    exact measurable_deriv _
  have bz : ∀ y, |p.z t y| ≤ K * (C₀ * B) := fun y =>
    (hp y).z₀.trans (mul_le_mul_of_nonneg_left (hU y) hK₀.le)
  have bdW : ∀ y, |k.prim (dy p.z t) y| ≤ K * (C₀ * B) + D * L⁻¹ := by
    intro y
    rw [k.gradient dz cdz y, abs_mul, hσ', one_mul]
    exact (steep_abs_sub _ _).trans (add_le_add (bz y) (hW y).2)
  have hside : Integrable (steepSide P F η ξ σ t) volume := by
    have he : steepSide P F η ξ σ t = fun y =>
        p.z t y * p.f t y - p.A t y * p.e t y := funext fun y => (hp y).side
    rw [he]
    apply steep_dom ((cz.mul cf).sub (cA.mul ce))
      (hΛ.const_mul (K * (C₀ * B) * (D * B) + K * (C₀ * B) ^ 2 * D))
    intro y
    have h₁ := steep_mul_abs (bz y)
      ((bf y).trans (mul_le_mul_of_nonneg_left (hmΛ y) (by positivity)))
    have h₂ : |p.A t y| ≤ K * (C₀ * B) ^ 2 := (hp y).A.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hU₀ y) (hU y) 2) hK₀.le)
    have h₃ := steep_mul_abs h₂ ((be y).trans (mul_le_mul_of_nonneg_left (hmΛ y) hD.le))
    refine (steep_abs_sub _ _).trans ((add_le_add h₁ h₃).trans (le_of_eq ?_))
    ring
  exact
    { cz := cz
      cA := cA
      cJ := cJ
      cs := cs
      dz := dz
      cdz := cdz
      dq := fun y => regular_space (hreg y).2.2.2.2
      cdq := cdq
      de := fun y => (hee y).1
      eqz := fun y => steep_z_equation h η ξ hσ ht y
      eqe := fun y => (hee y).2
      side := fun y => (hp y).side
      z₂ := hz₂
      A₁ := hA₁
      J₂ := hJ₂
      src₁ := hs₁
      z := fun y => steep_enlarge (hp y).z₁ hKD
        (add_nonneg (hm₀ y) (Real.sqrt_nonneg _))
      e := be
      f := bf
      J := fun y => steep_enlarge (hp y).J hKD (Real.sqrt_nonneg _)
      H := bH
      R := bR
      dW := dW
      side_int := hside
      potential_int := steep_dom (cW.mul ce) ((hΛ.const_mul D).const_mul (D * L))
        fun y => steep_mul_abs (hW y).1
          ((be y).trans (mul_le_mul_of_nonneg_left (hmΛ y) hD.le))
      raw_int := hraw
      flux_int := steep_dom (cW.mul ceF) ((hΛ.const_mul X).const_mul (D * L))
        fun y => steep_mul_abs (hW y).1 (bF y)
      flux_deriv_int := steep_meas_dom (cW.measurable.mul mdF)
        (((hdi.const_mul D).add hG).const_mul (D * L))
        fun y => steep_mul_abs (hW y).1 (bdF y)
      prim_deriv_int := steep_meas_dom (mdW.mul ceF.measurable)
        ((hΛ.const_mul X).const_mul (K * (C₀ * B) + D * L⁻¹))
        fun y => steep_mul_abs (bdW y) (bF y) }

end

/-- The profiles of the fluid, with their evolution. -/
lemma steep_fluid_profiles (P : FluidPar) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) {ρ C : ℝ} {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (hent : IsPlusEntropy P 2 ρ C η ξ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ D > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (t₀ b N₀ : ℝ)
      (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ T ∈ Ico t₀ b, ∀ B : ℝ, 0 < B → B ≤ κ → N T ≤ B →
      SteepRegular P F η ξ t₀ T →
      ∀ L : ℝ, 1 ≤ L → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ k : SteepKernel σ L, ∃ p : SteepProfiles,
        (∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume t₀ T ∧
          (∀ t ∈ Icc t₀ T, HasDerivAt ψ (v t) t) ∧
          ∀ t ∈ Icc t₀ T, ψ t = p.value k t ∧ v t = p.velocity k t) ∧
        ∀ t ∈ Icc t₀ T, SteepProfileAt P F η ξ p k D B t := by
  obtain ⟨a, ha, K, hK, hpoint⟩ := steep_point P hC₀ hρ hent he
  obtain ⟨R, hR, hw⟩ := steep_wave_square P
  have hC : 0 < C₀ := by linarith
  have hK₀ : 0 < K := by linarith
  refine ⟨K * C₀, mul_pos hK₀ hC, a / C₀, div_pos ha hC, ?_⟩
  intro t₀ b N₀ N Δ F h T hT B hB hBκ hN hreg L hL σ hσ k
  have hl : 0 < L := by linarith
  have hsub : Icc t₀ T ⊆ Ioo (t₀ - 1) b := by
    intro s hs
    exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hT.2⟩
  have hmem : ∀ t ∈ Icc t₀ T, t ∈ Ico t₀ b :=
    fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT.2⟩
  have hU : ∀ t ∈ Icc t₀ T, ∀ y, F.absU t y ≤ C₀ * B := by
    intro t ht y
    have hNt := (h.N_mono (hmem t ht) hT ht.2).trans hN
    exact (h.U_le t (hmem t ht) y).1.trans (mul_le_mul_of_nonneg_left hNt hC.le)
  have hCB : C₀ * B ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hBκ
  have hp : ∀ t ∈ Icc t₀ T, ∀ y, SteepPoint P F η ξ σ K t y := fun t ht y =>
    hpoint F _ σ t y h.solves (hsub ht) hσ ((hU t ht y).trans hCB)
      (h.src_le t (hmem t ht) y)
  have hU₂ : SteepL2 t₀ T F.absU := (steep_components h.solves hsub).1 0
  obtain ⟨_, hUb⟩ := hU₂.bound
  have hz₂ : ∀ t ∈ Icc t₀ T,
      Integrable (fun y => (steepProfiles P F η ξ σ).z t y ^ 2) volume ∧
      (∫ y, (steepProfiles P F η ξ σ).z t y ^ 2) ≤ (K * C₀) ^ 2 := by
    intro t ht
    have cz : Continuous ((steepProfiles P F η ξ σ).z t) :=
      steep_slice_cont (steep_regular_cont fun s hs y =>
        (steep_fields_regular h.solves η ξ σ (hsub hs) y).1).1 ht
    apply steep_l2_bound cz ((hUb t ht).1.const_mul (K ^ 2))
    · intro y
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp t ht y).z₀ 2
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (h.U_sq t (hmem t ht)) (sq_nonneg K)).trans ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
      nlinarith only [hC₀]
  obtain ⟨G, hG, heG, hraw, hev⟩ :=
    steep_profile_evolution hT.1 h.solves hsub hσ k hl hK₀.le
      (mul_pos hK₀ hC).le hp hz₂
  refine ⟨steepProfiles P F η ξ σ, hev, ?_⟩
  intro t ht
  obtain ⟨hdi, hdG, _⟩ := steep_slice_budget P hR hw h hT hreg ht
  exact steep_profile_at h.solves (hsub ht) hσ k hl hK hC₀ hB (hp t ht) (hU t ht)
    (hUb t ht).1 (h.U_sq t (hmem t ht)) hdi hdG hG (fun y => (heG t ht y).2) (hraw t ht)

/-- The balance of one oriented primitive against the quadratic entropy. -/
lemma steep_one_balance (P : FluidPar) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) {ρ C : ℝ} {η ξ : ℝ → ℝ → ℝ} (hρ : 0 < ρ)
    (hent : IsPlusEntropy P 2 ρ C η ξ)
    (he : SteepEntropyBounds P ρ C η ξ) :
    ∃ D > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (t₀ b N₀ : ℝ)
      (N Δ : ℝ → ℝ) (F : Flow), NearBounds P C₀ t₀ b N₀ N Δ F →
      ∀ T ∈ Ico t₀ b, ∀ B : ℝ, 0 < B → B ≤ κ → N T ≤ B →
      SteepRegular P F η ξ t₀ T →
      ∀ L : ℝ, 1 ≤ L → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        ∃ ψ v : ℝ → ℝ, IntervalIntegrable v volume t₀ T ∧
          (∀ t ∈ Icc t₀ T, HasDerivAt ψ (v t) t) ∧
          ∀ t ∈ Icc t₀ T, SteepTrace P F η ξ σ D B L t (ψ t) (v t) := by
  obtain ⟨D, hD, κ, hκ, hp⟩ := steep_fluid_profiles P hC₀ hρ hent he
  refine ⟨D, hD, κ, hκ, ?_⟩
  intro t₀ b N₀ N Δ F h T hT B hB hBκ hN hreg L hL σ hσ
  have hl : 0 < L := by linarith
  obtain ⟨k⟩ := steep_kernel hσ hl
  obtain ⟨p, ⟨ψ, v, hv, hd, heq⟩, hs⟩ :=
    hp t₀ b N₀ N Δ F h T hT B hB hBκ hN hreg L hL σ hσ k
  refine ⟨ψ, v, hv, hd, fun t ht => ?_⟩
  rw [(heq t ht).1, (heq t ht).2]
  exact steep_profile_trace hD hl hσ (hs t ht)

end SteepWork

end DiffusionWaves
