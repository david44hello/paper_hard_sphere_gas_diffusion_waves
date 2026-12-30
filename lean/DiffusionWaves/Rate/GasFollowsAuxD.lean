-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Rate.GasFollowsAuxA

public import DiffusionWaves.Rate.GasFollowsAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# The equation for the difference between the smooth part and the waves
-/

namespace DiffusionWaves.GW

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler SplitAux GF

open scoped ENNReal Topology

/-- Five smooth amplitudes of the size `ε` with derivatives of the size `ε²`, for the times in `[s₁, t₂]`. -/
structure Wv (a : Fin 5 → ℝ → ℝ → ℝ) (ε s₁ t₂ : ℝ) : Prop where
  sm : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (a i)) (Ioi 0 ×ˢ univ)
  bd : ∀ i, ∀ r ∈ Icc s₁ t₂, ∀ x, |a i r x| ≤ ε
  dbd : ∀ i, ∀ r ∈ Icc s₁ t₂, ∀ x, |deriv (fun s => a i s x) r| + |deriv (a i r) x| ≤ ε ^ 2

/-- The derivative of the amplitudes along a free path. -/
noncomputable def wd (a : Fin 5 → ℝ → ℝ → ℝ) (r x w : ℝ) (i : Fin 5) : ℝ := deriv (fun s => a i s x) r + w * deriv (a i r) x

lemma path_deriv {k : ℝ → ℝ → ℝ} (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Ioi 0 ×ˢ univ)) (y w : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => k r (y + r * w)) (deriv (fun s => k s (y + r * w)) r + w * deriv (k r) (y + r * w)) r := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hd : DifferentiableAt ℝ (Function.uncurry k) (r, y + r * w) :=
    ((hk.contDiffAt (hU.mem_nhds (show (r, y + r * w) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨mem_Ioi.mpr hr, mem_univ _⟩))).differentiableAt (by simp))
  set L := fderiv ℝ (Function.uncurry k) (r, y + r * w) with hL
  have hF : HasFDerivAt (Function.uncurry k) L (r, y + r * w) := hd.hasFDerivAt
  have h1 : HasDerivAt (fun s => k s (y + r * w)) (L (1, 0)) r := by
    have := hF.comp_hasDerivAt r (f := fun s : ℝ => (s, y + r * w)) ((hasDerivAt_id r).prodMk (hasDerivAt_const r (y + r * w)))
    exact this
  have h2 : HasDerivAt (k r) (L (0, 1)) (y + r * w) := by
    have := hF.comp_hasDerivAt (y + r * w) (f := fun x : ℝ => (r, x)) ((hasDerivAt_const (y + r * w) r).prodMk (hasDerivAt_id (y + r * w)))
    exact this
  have h3 : HasDerivAt (fun r => y + r * w) w r := by simpa using ((hasDerivAt_id r).mul_const w).const_add y
  have h4 : HasDerivAt (fun r => k r (y + r * w)) (L (1, w)) r := by
    have := hF.comp_hasDerivAt r (f := fun s : ℝ => (s, y + s * w)) ((hasDerivAt_id r).prodMk h3)
    exact this
  rw [h1.deriv, h2.deriv]
  refine h4.congr_deriv ?_
  have e : ((1 : ℝ), w) = (1, 0) + w • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]

lemma path_cont {k : ℝ → ℝ → ℝ} (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Ioi 0 ×ˢ univ)) (y w : ℝ) :
    ContinuousOn (fun r => deriv (fun s => k s (y + r * w)) r + w * deriv (k r) (y + r * w)) (Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 (fun r => k r (y + r * w)) (Ioi 0) := by
    have h2 : ContDiffOn ℝ 1 (fun r : ℝ => (r, y + r * w)) (Ioi 0) := by fun_prop
    exact (hk.of_le (by simp)).comp h2 fun r hr => ⟨hr, mem_univ _⟩
  have h3 := h1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  exact h3.congr fun r hr => ((path_deriv hk y w hr).deriv).symm

/-- The disturbance along a free path. -/
lemma hw_path {a : Fin 5 → ℝ → ℝ → ℝ} (ha : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (a i)) (Ioi 0 ×ˢ univ)) (y w : ℝ) (v : Vec3) {s₁ t : ℝ}
    (h0 : 0 < s₁) (hst : s₁ ≤ t) : IntervalIntegrable (fun r => hw (wd a r (y + r * w) w) v) volume s₁ t ∧
      ∫ r in s₁..t, hw (wd a r (y + r * w) w) v = hw (fun i => a i t (y + t * w)) v - hw (fun i => a i s₁ (y + s₁ * w)) v := by
  have hsub : uIcc s₁ t ⊆ Ioi 0 := by rw [uIcc_of_le hst]; exact fun r hr => h0.trans_le hr.1
  have c : ∀ i, ContinuousOn (fun r => wd a r (y + r * w) w i) (uIcc s₁ t) := fun i => (path_cont (ha i) y w).mono hsub
  have d : ∀ i, ∀ r ∈ uIcc s₁ t, HasDerivAt (fun r => a i r (y + r * w)) (wd a r (y + r * w) w i) r := fun i r hr => path_deriv (ha i) y w (hsub hr)
  have cc : ContinuousOn (fun r => hw (wd a r (y + r * w) w) v) (uIcc s₁ t) := by
    unfold hw
    have := c 0; have := c 1; have := c 2; have := c 3; have := c 4
    fun_prop
  refine ⟨cc.intervalIntegrable, ?_⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => hw (fun i => a i r (y + r * w)) v) (fun r hr => ?_) cc.intervalIntegrable
  unfold hw
  exact (((((((d 0 r hr).const_mul _).add ((d 1 r hr).const_mul _)).add ((d 2 r hr).const_mul _)).add ((d 3 r hr).const_mul _)).add
    ((d 4 r hr).const_mul _)).const_mul _)

section Sp

variable {p γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ}

/-- The difference and its source. -/
noncomputable def dif (g : ℝ → ℝ → Vec3 → ℝ) (α : Fin 5 → ℝ → ℝ → ℝ) (r x : ℝ) (v : Vec3) : ℝ := g r x v - hw (fun i => α i r x) v

noncomputable def sour (g s : ℝ → ℝ → Vec3 → ℝ) (α : Fin 5 → ℝ → ℝ → ℝ) (r x : ℝ) (v : Vec3) : ℝ :=
  Gam (g r x) (g r x) v + s r x v - hw (wd α r x (v 0)) v

/-- **The equation for the difference.** -/
lemma dif_sol (hS : Split p γ C ε a b f d₁ g s) {α : Fin 5 → ℝ → ℝ → ℝ} (hα : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (α i)) (Ioi 0 ×ˢ univ))
    {s₁ t₂ : ℝ} (h0 : 0 < s₁) (h1 : a ≤ s₁) (h2 : t₂ < b) : LinSol (dif g α) (sour g s α) s₁ t₂ := by
  intro y v t ht
  have ep : ∀ r : ℝ, y + a * v 0 + (r - a) * v 0 = y + r * v 0 := fun r => by ring
  have tb : t ∈ Ico a b := ⟨h1.trans ht.1, ht.2.trans_lt h2⟩
  have sb : s₁ ∈ Ico a b := ⟨h1, ht.1.trans_lt tb.2⟩
  obtain ⟨i1, e1⟩ := hS.eq (y + a * v 0) v t tb
  obtain ⟨i2, e2⟩ := hS.eq (y + a * v 0) v s₁ sb
  simp only [ep] at i1 e1 i2 e2
  obtain ⟨i3, e3⟩ := hw_path hα y (v 0) v h0 ht.1
  have i4 : IntervalIntegrable (fun r => Lop (g r (y + r * v 0)) v + Gam (g r (y + r * v 0)) (g r (y + r * v 0)) v + s r (y + r * v 0) v) volume s₁ t :=
    i2.symm.trans i1
  have e4 : ∀ r ∈ uIcc s₁ t, (Lop (g r (y + r * v 0)) v + Gam (g r (y + r * v 0)) (g r (y + r * v 0)) v + s r (y + r * v 0) v) - hw (wd α r (y + r * v 0) (v 0)) v =
      Lop (dif g α r (y + r * v 0)) v + sour g s α r (y + r * v 0) v := by
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    have h3 := Lop_sub_hw (g_vb hS ⟨h1.trans hr.1, hr.2.trans_lt tb.2⟩ (y + r * v 0)) (fun i => α i r (y + r * v 0)) v
    have h4 : Lop (dif g α r (y + r * v 0)) v = Lop (g r (y + r * v 0)) v := h3
    rw [h4]; unfold sour; ring
  refine ⟨(i4.sub i3).congr fun r hr => e4 r (uIoc_subset_uIcc hr), ?_⟩
  rw [← intervalIntegral.integral_congr e4, intervalIntegral.integral_sub i4 i3, e3, ← intervalIntegral.integral_interval_sub_left i1 i2, ← e1, ← e2]
  unfold dif
  ring

/-- The size of the source. -/
lemma sour_le : ∃ K > (0 : ℝ), ∀ {g s : ℝ → ℝ → Vec3 → ℝ} {α : Fin 5 → ℝ → ℝ → ℝ} {A σ e s₁ t₂ : ℝ}, Wv α e s₁ t₂ → ∀ r ∈ Icc s₁ t₂, ∀ x, VB 4 A (g r x) →
    (∀ v, |s r x v| ≤ σ * wt 4 v) → ∀ v, |sour g s α r x v| ≤ K * (A ^ 2 + σ + e ^ 2) * (nuM v * wt 4 v) := by
  obtain ⟨CG, hCG, hGam⟩ := Gam_sup
  obtain ⟨Kw, hKw, hd⟩ := hw_dec
  have hn0 := nu0_pos
  refine ⟨CG + (1 + 2 * Kw) / nu0, by positivity, fun {g s α A σ e s₁ t₂} hα r hr x hg hs v => ?_⟩
  have hw0 := wt_pos 4 v
  have hν := nuM_pos v
  have hν0 := nu0_le v
  have ha := one_le_ang v
  have ha0 := ang_pos v
  have hA := hg.nonneg
  have hσ : 0 ≤ σ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hs v)) hw0
  have b1 := hGam A A _ _ hg hg v
  have b2 := hs v
  have b3 : |hw (wd α r x (v 0)) v| ≤ 2 * Kw * e ^ 2 * wt 4 v := by
    have h1 : ∀ i, |wd α r x (v 0) i| ≤ 2 * ang v * e ^ 2 := fun i => by
      have h2 := hα.dbd i r hr x
      have h3 := FB.co_le v 0
      have h4 := abs_nonneg (deriv (fun s => α i s x) r)
      have h5 := abs_nonneg (deriv (α i r) x)
      unfold wd
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h6 : |v 0| * |deriv (α i r) x| ≤ ang v * e ^ 2 := mul_le_mul h3 (by linarith) h5 ha0.le
      have h7 : |deriv (fun s => α i s x) r| ≤ ang v * e ^ 2 := by nlinarith [sq_nonneg e]
      linarith
    have h2 := hd _ _ h1 v
    refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) ha0
    ring
  have up : ∀ {X : ℝ}, 0 ≤ X → X * wt 4 v ≤ X / nu0 * (nuM v * wt 4 v) := fun {X} hX => by
    have h1 : X / nu0 * (nuM v * wt 4 v) = X * wt 4 v * (nuM v / nu0) := by field_simp
    rw [h1]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hn0).mpr hν0)
  have hP : 0 < nuM v * wt 4 v := by positivity
  unfold sour
  calc _ ≤ |Gam (g r x) (g r x) v| + |s r x v| + |hw (wd α r x (v 0)) v| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ CG * A * A * (nuM v * wt 4 v) + σ / nu0 * (nuM v * wt 4 v) + (2 * Kw * e ^ 2) / nu0 * (nuM v * wt 4 v) :=
        add_le_add (add_le_add b1 (b2.trans (up hσ))) (b3.trans (up (by positivity)))
    _ = (CG * A ^ 2 + σ / nu0 + 2 * Kw * e ^ 2 / nu0) * (nuM v * wt 4 v) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hP.le
      have e1 : (CG + (1 + 2 * Kw) / nu0) * (A ^ 2 + σ + e ^ 2) = CG * A ^ 2 + σ / nu0 + 2 * Kw * e ^ 2 / nu0 +
          (CG * (σ + e ^ 2) + (1 + 2 * Kw) / nu0 * A ^ 2 + 2 * Kw / nu0 * σ + e ^ 2 / nu0) := by ring
      rw [e1]
      have : 0 ≤ CG * (σ + e ^ 2) + (1 + 2 * Kw) / nu0 * A ^ 2 + 2 * Kw / nu0 * σ + e ^ 2 / nu0 := by positivity
      linarith

/-- The difference is measurable and bounded. -/
lemma dif_vb : ∃ K > (0 : ℝ), ∀ {g : ℝ → ℝ → Vec3 → ℝ} {α : Fin 5 → ℝ → ℝ → ℝ} {A e s₁ t₂ : ℝ}, Wv α e s₁ t₂ → ∀ r ∈ Icc s₁ t₂, ∀ x, VB 4 A (g r x) →
    VB 4 (A + K * e) (dif g α r x) := by
  obtain ⟨Kw, hKw, hd⟩ := hw_dec'
  refine ⟨Kw, hKw, fun {g α A e s₁ t₂} hα r hr x hg => ?_⟩
  exact hg.sub ⟨hw_meas _, hd _ _ fun i => hα.bd i r hr x⟩

/-- The integral of the difference over a ball is continuous in `x`. -/
lemma dif_cont (hS : Split p γ C ε a b f d₁ g s) {α : Fin 5 → ℝ → ℝ → ℝ} {e s₁ t₂ : ℝ} (hα : Wv α e s₁ t₂) {r : ℝ} (hr : r ∈ Icc s₁ t₂) (hr0 : 0 < r)
    (hrb : r ∈ Ico a b) (R : ℝ) : Continuous fun x => ∫ w in bll R, |dif g α r x w| := by
  obtain ⟨K, hK, hv⟩ := dif_vb
  have vb := fun x => hv hα r hr x (g_vb hS hrb x)
  have hA := (vb 0).nonneg
  refine continuous_of_dominated (bound := fun _ => C * ε + K * e) (fun x => (continuous_abs.measurable.comp (vb x).1).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun w => ?_) (integrableOn_const (bll_fin R).ne) (Eventually.of_forall fun w => ?_)
  · rw [Real.norm_eq_abs, abs_abs]
    exact ((vb x).2 w).trans (mul_le_of_le_one_right hA (SplitAux.wt_le_one (by norm_num) w))
  · have c : ∀ i, Continuous fun x => α i r x := fun i => by
      have h1 : ContinuousOn (fun x : ℝ => (r, x)) univ := by fun_prop
      have h2 := (hα.sm i).continuousOn.comp h1 fun x _ => ⟨hr0, mem_univ _⟩
      exact continuousOn_univ.mp h2
    have h3 : Continuous fun x => g r x w := (hS.g_smooth r hrb w).continuous
    refine Continuous.abs ?_
    unfold dif hw
    have := c 0; have := c 1; have := c 2; have := c 3; have := c 4
    fun_prop

/-- The norm of the difference between the gas and the waves. -/
lemma dif_norm (p : ℝ) : ∃ K > (0 : ℝ), ∀ {γ C ε a b : ℝ} {f : ℝ → Phase → ℝ} {d₁ : ℝ → Phase → ℝ} {g s : ℝ → ℝ → Vec3 → ℝ} {α : Fin 5 → ℝ → ℝ → ℝ},
    Split p γ C ε a b f d₁ g s → 0 ≤ C → 0 ≤ ε → phaseNorm p (fun z => f a z - eqGas 1 0 1 z) ≤ ENNReal.ofReal ε → ∀ t ∈ Ico a b, ∀ A ≥ (0 : ℝ),
      (∀ x v, |dif g α t x v| ≤ A * SplitAux.wt 4 v) → phaseNorm p (fun z => f t z - eqGas 1 0 1 z - waveSum α t z) ≤
        ENNReal.ofReal (K * A + C * Real.exp (-(γ * (t - a))) * ε) := by
  obtain ⟨K, hK, hKs⟩ := SplitAux.sM_wt p
  refine ⟨K, hK, fun {γ C ε a b f d₁ g s α} hS hC hε ha t ht A hA0 hA => ?_⟩
  have h1 := hS.rough_sup t ht
  have h2 : phaseNorm p (d₁ t) ≤ ENNReal.ofReal (C * Real.exp (-(γ * (t - a))) * ε) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right ha _)
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [PacketAux.phase_bound_ae (by positivity) h2, hS.decomp t ht] with z a2 a3
  refine ENNReal.ofReal_le_ofReal ?_
  have hs := SplitAux.sM_pos z.2
  have hq : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos _) _
  have h5 : ang z.2 ^ p * sM z.2 ≤ K := by
    have := (SplitAux.vb_near hKs).2 z.2
    rwa [abs_of_pos hs] at this
  have h6 : |dif g α t z.1 z.2| ≤ A := (hA z.1 z.2).trans (mul_le_of_le_one_right hA0 (SplitAux.wt_le_one (by norm_num) _))
  have e : f t z - eqGas 1 0 1 z - waveSum α t z = d₁ t z + sM z.2 * dif g α t z.1 z.2 := by
    rw [a3, waveSum_eq]; unfold dif; ring
  rw [e]
  calc _ ≤ ang z.2 ^ p * (|d₁ t z| + |sM z.2 * dif g α t z.1 z.2|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hq.le
    _ = ang z.2 ^ p * |d₁ t z| + (ang z.2 ^ p * sM z.2) * |dif g α t z.1 z.2| := by rw [abs_mul, abs_of_pos hs]; ring
    _ ≤ C * Real.exp (-(γ * (t - a))) * ε + K * A := by gcongr
    _ = _ := add_comm _ _

end Sp

end DiffusionWaves.GW
