-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.LocalExistenceAuxB

public import DiffusionWaves.Wall.LocalExistenceAuxD

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

lemma wl_mild_congr {τ : ℝ} {f F G : WLField} (hf : WLMild τ f F)
    (h : ∀ᵐ z : Phase ∂volume, ∀ᵐ r : ℝ ∂volume, r ∈ Icc (0 : ℝ) τ →
      0 ≤ z.1 + r * z.2 0 →
      F r (z.1 + r * z.2 0, z.2) = G r (z.1 + r * z.2 0, z.2)) :
    WLMild τ f G := by
  filter_upwards [hf, h] with z hz he
  intro s hs t ht hst hx hxs hxt
  obtain ⟨hi, hi'⟩ := hz s hs t ht hst hx hxs hxt
  have heq : (fun r => F r (z.1 + r * z.2 0, z.2)) =ᵐ[volume.restrict (Ioc s t)]
      (fun r => G r (z.1 + r * z.2 0, z.2)) := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioc] with r hr hr'
    have hrτ : r ∈ Icc (0 : ℝ) τ := ⟨hs.1.trans hr'.1.le, hr'.2.trans ht.2⟩
    apply hr hrτ
    rcases hr'.2.eq_or_lt with hrt | hrt
    · rw [hrt]
      exact hxt
    · exact (hx r ⟨hr'.1, hrt⟩).le
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hi ⊢
    unfold IntegrableOn at hi ⊢
    exact hi.congr heq
  · rw [intervalIntegral.integral_of_le hst] at hi' ⊢
    rw [hi', integral_congr_ae heq]

lemma wl_solve {p b C α ρ θ τ : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1) (hτ : 0 < τ)
    (hb : 1 ≤ b) (hC : 1 ≤ C) (hsmall : wlK b C * τ ≤ b)
    (e : WLEst p C) {f₀ : Phase → ℝ} {R : WLField → WLField}
    (r : WLLinear p b C α ρ θ τ f₀ R) :
    ∃ f : WLField, IsWallSolution p α ρ θ (Icc 0 τ) f f₀ ∧
      ∀ t ∈ Icc 0 τ, mirrorNorm p (f t) ≤ ENNReal.ofReal (2 * b) := by
  have ha := wl_height_mem hb hC hτ hsmall
  let T : WLField → WLField → WLField := fun f g => R (wlSrc p b C τ f g)
  have hmap : ∀ f g, WLBox p b C τ f → WLBox p b C τ g →
      WLBox p b C τ (T f g) := by
    intro f g hf hg
    exact r.box _ (wl_src_box hb hC ha e hf hg)
  have hord : ∀ f g f' g', WLBox p b C τ f → WLBox p b C τ g →
      WLBox p b C τ f' → WLBox p b C τ g' → f ≤ f' → g' ≤ g → T f g ≤ T f' g' := by
    intro f g f' g' hf hg hf' hg' h₁ h₂
    exact r.order _ _ (wl_src_box hb hC ha e hf hg)
      (wl_src_box hb hC ha e hf' hg') (wl_src_order hb ha e hf hg hf' hg' h₁ h₂)
  have hlim : ∀ (f g : ℕ → WLField) (u v : WLField),
      (∀ n, WLBox p b C τ (f n)) → (∀ n, WLBox p b C τ (g n)) →
      WLBox p b C τ u → WLBox p b C τ v → WLSeq f u → WLSeq g v →
      WLSeq (fun n => T (f n) (g n)) (T u v) := by
    intro f g u v hf hg hu hv hfu hgv
    exact r.limits (fun n => wlSrc p b C τ (f n) (g n)) (wlSrc p b C τ u v)
      (fun n => wl_src_box hb hC ha e (hf n) (hg n))
      (wl_src_box hb hC ha e hu hv) (wl_src_limit hb ha e hf hg hu hv hfu hgv)
  obtain ⟨l, u, hl, hu, hlu, hle, hue⟩ := wl_bracket ha T hmap hord hlim
  change l = R (wlSrc p b C τ l u) at hle
  change u = R (wlSrc p b C τ u l) at hue
  have hsl := wl_src_box hb hC ha e hl hu
  have hsu := wl_src_box hb hC ha e hu hl
  have hil := r.init _ hsl
  have hiu := r.init _ hsu
  have hml := r.mild _ hsl
  have hmu := r.mild _ hsu
  have hwl := r.wall _ hsl
  have hwu := r.wall _ hsu
  rw [← hle] at hil hml hwl
  rw [← hue] at hiu hmu hwu
  have hF := wl_lower_force hb ha e hl hu hlu
  have hG := wl_upper_force p b C τ l u
  have hν := wl_compare hp hρ hθ hα hτ hb hC ha e hl hu hlu (hil.trans hiu.symm)
    hsl hsu (wl_src_order hb ha e hl hu hu hl hlu hlu) hml hmu hwl hwu hF hG
  have hmq : WLMild τ l (wlQ l) := by
    apply wl_mild_congr hml
    filter_upwards [hν] with z hz
    filter_upwards [hz] with t ht
    intro htτ hx
    rw [hF, ht htτ hx, sub_self, zero_mul, sub_zero]
  have hn := wl_box_norm hl ha
  refine ⟨l, ?_, fun t _ => hn t⟩
  exact {
    meas := hl.meas
    nonneg := fun t _ z => (hl.bound t z).1
    bounded := fun T _ => ⟨2 * b, fun t _ => hn t⟩
    init := hil
    mild := hmq
    wall := hwl
  }

end DiffusionWaves
