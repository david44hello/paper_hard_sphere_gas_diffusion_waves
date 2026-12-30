-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxG

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

/-- **The sound wave that moves to the right,** in the transformation of Hopf and Cole. -/
theorem sound_late {P : FluidPar} {C T : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ} (hF : LateFlow P C T F J)
    (hs : ∀ t ≥ T, ∀ y, F.absU t y + J t y ≤ C * t ^ (-(1 / 2) : ℝ)) {K A₀ r : ℝ} {Z : ℝ → ℝ → ℝ}
    (hr : 0 < r) (hrD : P.D * r = (P.γ + 1) / 8)
    (hl : ∀ s ≥ T, Tendsto (Z s) atBot (𝓝 0))
    (hd : ∀ s ≥ T, ∀ a b, Z s b - Z s a = ∫ y in a..b, F.z P 0 s y)
    (hZ : ∀ s ≥ T, ∀ y, |Z s y| ≤ K) (hA₀ : 1 ≤ A₀)
    (hsq : ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
        lsqMass a t (fun s y => ψ s y * F.absU s y ^ 2) ≤ ENNReal.ofReal A₀)
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x ψ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
        lsqMass a t (fun s y => ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2)) ≤
          ENNReal.ofReal ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ a in atTop, ∀ t > a, ∀ x : ℝ, ∀ ψ : ℝ → ℝ → ℝ,
      BackDensity P.D (Real.sqrt P.γ) a t x (fun _ _ => 0) ψ →
        Integrable (fun y => ψ a y * Real.exp (-(r * Z a y))) ∧
          |Real.exp (-(r * Z t x)) - ∫ y, ψ a y * Real.exp (-(r * Z a y))| ≤ ε := by
  obtain ⟨κ, hκ, hheat⟩ := psd_heat_mean
  have hD : 0 < P.D := lsq_D_pos P
  obtain ⟨n, n', ζ₁, ζ₂, hn, hn', mζ₁, mζ₂, hnb, hlin⟩ := lin_late hF hs hF.err_u hD (Real.sqrt P.γ)
  obtain ⟨m, m', ξ₁, ξ₂, hm, hm', mξ₁, mξ₂, hmb, hlin'⟩ := lin_late hF hs hF.err_S hD (Real.sqrt P.γ)
  intro ε hε
  obtain ⟨g₀, hg₀d⟩ : ∃ g, g = Real.exp (r * (K + 1)) := ⟨_, rfl⟩
  have hg₀ : 0 < g₀ := hg₀d ▸ Real.exp_pos _
  obtain ⟨η, hηd⟩ : ∃ η, η = ε / (4 * (r * g₀) * A₀) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  have hηA : r * g₀ * (η * A₀) = ε / 4 := by rw [hηd]; field_simp
  obtain ⟨δ, hδ, M, hM, hquad⟩ := sound_quad P hη
  obtain ⟨hk₁, hk₂⟩ := k_nonneg P C
  have hkW := hk₁.trans hk₂
  have hL : 0 ≤ sL P C M r := by
    have := P.one_lt_γ
    have hh : 0 ≤ (P.γ + 1) / 8 := by linarith
    unfold sL
    positivity
  obtain ⟨l, hld⟩ : ∃ l, l = |lsqRatio P| := ⟨_, rfl⟩
  have hl₀ : 0 ≤ l := hld ▸ abs_nonneg _
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = r * g₀ * (M + l + 2 * sL P C M r) + r * g₀ * (M * κ + 2 * (l + k₁ P C)) +
    (l + k₁ P C) + 1 := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by rw [hΛd]; positivity
  obtain ⟨e₀, he₀d⟩ : ∃ e, e = min (ε / 4) 1 := ⟨_, rfl⟩
  have he₀ : 0 < e₀ := he₀d ▸ lt_min (by positivity) one_pos
  have he₁ : e₀ ≤ ε / 4 := he₀d ▸ min_le_left _ _
  have he₂ : e₀ ≤ 1 := he₀d ▸ min_le_right _ _
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = e₀ / Λ := ⟨_, rfl⟩
  have hθ : 0 < θ := hθd ▸ div_pos he₀ hΛ
  have hΛθ : Λ * θ = e₀ := hθd ▸ mul_div_cancel₀ e₀ hΛ.ne'
  filter_upwards [hlin θ hθ, hlin' θ hθ, hsq, hc θ hθ, small_late hs θ hθ,
    small_late hs (1 / 2) (by norm_num), small_late hs δ hδ, eventually_ge_atTop T]
    with a h₁ h₁' hsq' hc' h₂ h₃ h₄ haT
  intro t ht x ψ hψ
  obtain ⟨m₁, m₂⟩ := h₁ t ht x ψ hψ
  obtain ⟨m₃, _⟩ := h₁' t ht x ψ hψ
  have hFa := hF.later haT
  have hS := hFa.solves
  have ge {s : ℝ} (hs' : s ∈ Icc a t) : T ≤ s := haT.trans hs'.1
  have hu : ∀ s ∈ Icc a t, ∀ y, F.absU s y ≤ 1 / 2 := by
    intro s hs' y
    linarith [h₃ s hs'.1 y, (parts hF (ge hs') y).1]
  have hu' : ∀ s ∈ Icc a t, ∀ y, F.absU s y ≤ δ := by
    intro s hs' y
    linarith [h₄ s hs'.1 y, (parts hF (ge hs') y).1]
  have hna : lsqAlg P a F n := .jet _ (tame_later haT hn) 0 0
  have hna' : lsqAlg P a F n' := .jet _ (tame_later haT hn') 0 0
  have hma : lsqAlg P a F m := .jet _ (tame_later haT hm) 0 0
  have hma' : lsqAlg P a F m' := .jet _ (tame_later haT hm') 0 0
  obtain ⟨au, aS, ap, aτ, az, aJu, aJS, af⟩ := psd_algs hS
  have asrc : lsqAlg P a F F.src := .jet _ hS.tame_src 0 0
  have hV : lsqAlg P a F (sV P F n m) :=
    .add (.add (.add (.mul (.const _) au) (.mul (.const _) aS)) (.mul (.const _) hna)) (.mul (.const _) hma)
  have hVy := (lsq_alg_closed hS hV).2
  have hW : lsqAlg P a F (sW P F n n' m m') :=
    .add (.add (.add (.add (.add (.add (.mul (.const _) aJu) (.mul (.const _) aJS))
      (.mul (.const _) hVy)) hna') (.mul (.const _) hna)) (.mul (.const _) hma')) (.mul (.const _) hma)
  obtain ⟨q, hqd⟩ : ∃ q : ℝ → ℝ → ℝ, q = fun s y => lsqRatio P * F.src s y := ⟨_, rfl⟩
  have hq : lsqAlg P a F q := hqd ▸ .mul (.const _) asrc
  have hpq : ∀ s y, psdPrim q s y = lsqRatio P * psdPrim F.src s y := fun s y => by
    rw [hqd]
    exact intervalIntegral.integral_const_mul _ _
  have hqm : (∫⁻ s in Icc a t, ∫⁻ y, ENNReal.ofReal |q s y|) ≤ ENNReal.ofReal (l * θ) := by
    refine le_trans (le_of_eq ?_) (mass_smul hl₀ m₂)
    unfold lsqMass
    simp only [hqd, hld, abs_mul]
  have hEm := mass_smul (show 0 ≤ r * g₀ by positivity) (sound_mass (r := r) hFa ht hψ mζ₁ mζ₂ hη.le hM hL
    (zero_le_one.trans hA₀) hθ.le m₁ m₂ m₃ (hsq' t ht x ψ hψ) (hc' t ht x ψ hψ))
  rw [← hld] at hEm
  have gle : ∀ w : ℝ, |w| ≤ K + 1 → Real.exp (-(r * w)) ≤ g₀ := by
    intro w hw
    rw [hg₀d]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hw) hr.le
    linarith
  have hclose := wave_close (κ := κ) hκ hheat (K := K) (δ := l * θ) (ν := k₁ P C * θ) (ζ := M * θ)
    (g₁ := r * g₀) hS ht hu hψ az af hq hV hW
    (fun s hs' y => by rw [hqd]; exact (psd_z_time hS hs' y).deriv)
    (fun s hs' => hl s (ge hs')) (fun s hs' => hd s (ge hs')) (fun s hs' => flux_bot hS (mem_open hs'))
    (by positivity) hqm (fun s hs' => hZ s (ge hs'))
    (fun s hs' y => by
      obtain ⟨hJ, _, hJ₁, _⟩ := parts hF (ge hs') y
      exact ((sV_bound hS hna hna' hma hma' (mem_open hs') hJ (hnb s (ge hs') y).2.2.1
        (hmb s (ge hs') y).2.2.1 hJ₁).1).trans (mul_le_mul_of_nonneg_left (h₂ s hs'.1 y) hk₁))
    (by positivity)
    (by
      have : l * θ + k₁ P C * θ ≤ Λ * θ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hθ.le
        have : 0 ≤ r * g₀ * (M + l + 2 * sL P C M r) + r * g₀ * (M * κ + 2 * (l + k₁ P C)) := by positivity
        rw [hΛd]
        linarith
      rw [hΛθ] at this
      exact this.trans he₂)
    (fun y => by
      have htt : t ∈ Icc a t := ⟨ht.le, le_rfl⟩
      refine ((hquad _ F hS t (mem_open htt) y (hu' t htt y)).2).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [h₂ t ht.le y, (parts hF (ge htt) y).1]) hM)
    (G := fun w => Real.exp (-(r * w))) (G₁ := fun w => -(r * Real.exp (-(r * w))))
    (G₂ := fun w => r * (r * Real.exp (-(r * w))))
    (fun w => by
      have h := (((hasDerivAt_id' w).const_mul r).neg).exp
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring)
    (fun w => by
      have h := ((((((hasDerivAt_id' w).const_mul r).neg).exp).const_mul r).neg)
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring) (by fun_prop)
    (fun w hw => by
      rw [abs_neg, abs_of_pos (mul_pos hr (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left (gle w hw) hr.le)
    (by positivity)
    (fun w hw s hs' y => by
      obtain ⟨hJ, _, hJ₁, _, hJ₃, hsr⟩ := parts hF (ge hs') y
      exact sound_point hS hna hna' hma hma' hr hrD hM (mem_open hs') (hψ.pos s hs' y).le
        (gle _ (hw s hs' y)) hJ (hu s hs' y) hJ₁ hJ₃ hsr (hpq s y) (hnb s (ge hs') y)
        (hmb s (ge hs') y) (hquad _ F hS s (mem_open hs') y (hu' s hs' y))) hEm
  refine ⟨hclose.1, hclose.2.trans ?_⟩
  have h₅ : r * g₀ * (η * A₀ + (M * θ + (l * θ + sL P C M r * (2 * θ)))) +
      r * g₀ * (M * θ * κ + 2 * (l * θ + k₁ P C * θ)) ≤ ε / 4 + Λ * θ := by
    rw [← hηA, hΛd]
    have : 0 ≤ (l + k₁ P C + 1) * θ := by positivity
    linarith
  rw [hΛθ] at h₅
  linarith

end PConv

end DiffusionWaves
