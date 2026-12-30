-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.LateSquareAuxE

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

lemma lsq_collect {D V U S R Q Z G l b N W H C L K : ℝ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (he : |D - V - U - l * S - b * R - l * Q + Z + G| ≤ 2 * (K + N))
    (hu : |U| ≤ C * W + H) (hs : |S| ≤ C * W + H)
    (hr : |R| ≤ C * H) (hq : |Q| ≤ C * C)
    (hz : |Z| ≤ (C + |l| * C) * W) (hg : |G| ≤ (1 + L) * H) :
    |D - V| ≤
      (2 + 2 * N + 1 + |l| + |b| * C + |l| * (C * C) + (1 + L)) * (K + H) +
        (2 * (C + |l| * C)) * W := by
  have hc : 0 ≤ C := by linarith
  have h₁ : |l * S| ≤ |l| * (C * W + H) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have h₂ : |b * R| ≤ |b| * (C * H) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have h₃ : |l * Q| ≤ |l| * (C * C) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h₄ : |D - V| ≤ 2 * (K + N) + (C * W + H) +
      |l| * (C * W + H) + |b| * (C * H) + |l| * (C * C) +
      (C + |l| * C) * W + (1 + L) * H := by
    rw [abs_le] at he hu h₁ h₂ h₃ hz hg ⊢
    constructor <;> linarith
  have hk₀ : 0 ≤ K := by linarith
  have hh₀ : 0 ≤ H := by linarith
  have ha : 0 ≤ 1 + |l| + |b| * C + (1 + L) := by positivity
  have hb : 0 ≤ 2 * N + |l| * (C * C) := by positivity
  have h₅ := mul_nonneg ha hk₀
  have h₆ := mul_le_mul_of_nonneg_left (show 1 ≤ K + H by linarith) hb
  linarith

/-- Test with the primitive corrected by `a u + b S - n_u - c_* n_S / c_p`. -/
lemma lsq_dual (P : FluidPar) {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ M ≥ (1 : ℝ), ∀ (K H T t y₀ d : ℝ) (F : Flow) (Jst β ψ : ℝ → ℝ → ℝ),
      1 ≤ K → 1 ≤ H → |d| ≤ 1 → LateFlow P C T F Jst → T < t →
      (∀ s ∈ Icc T t, ∀ i y₁ y₂, |∫ y in y₁..y₂, F.z P i s y| ≤ K) →
      (∀ s ∈ Icc T t, ∀ y, F.absU s y ≤ 1 / 2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry β) (Icc T t ×ˢ univ) →
      (∀ s ∈ Icc T t, ∀ y, |β s y| ≤ 1) →
      (∃ B : ℝ, ∀ s ∈ Icc T t, ∀ y, |dy β s y| ≤ B) →
      BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ →
      lsqLinear C T t H Jst ψ →
        lsqInt T t (lsqSigned P F Jst β ψ A d M) ∧
        d * (A * lsqDrift P F T t) ≤
          lsqVal T t (lsqSigned P F Jst β ψ A d M) + M * (K + H) := by
  have hc : 0 < C := by linarith
  have ha : 0 < A := by linarith
  let N := lsqEndCost P C
  let L := lsqFluxCost P C
  let l := lsqRatio P
  let E := 2 + 2 * N + 1 + |l| + |lsqB P| * C + |l| * (C * C) + (1 + L)
  let R := 2 * (C + |l| * C)
  let M := A * (E + R)
  have hN : 0 ≤ N := by unfold N lsqEndCost; positivity
  have hL : 0 ≤ L := lsq_flux_cost_nonneg P hc.le
  have hR : 0 ≤ R := by unfold R; positivity
  have hE : 1 ≤ E := by
    unfold E
    linarith [abs_nonneg l, mul_nonneg (abs_nonneg (lsqB P)) hc.le,
      mul_nonneg (abs_nonneg l) (mul_nonneg hc.le hc.le)]
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA (by linarith)
  refine ⟨M, hM, ?_⟩
  intro K H T t y₀ d F Jst β ψ hK hH hd hF htt hprim hu hβ hb hby hψ hlin
  have hw := lsq_work_int hC hF htt hu hβ hb hψ
  have hi := lsq_core_int hF htt hu hβ hb hψ
  let W := lsqVal T t (lsqWork F Jst β ψ)
  let V := lsqVal T t (fun s y => ψ s y * lsqCore P F β s y)
  have hW : 0 ≤ W := lsq_val_nonneg (lsq_work_nonneg hF hψ)
  have heq : lsqSigned P F Jst β ψ A d M =
      fun s y => (A * d) * (ψ s y * lsqCore P F β s y) +
        M * lsqWork F Jst β ψ s y := by
    funext s y
    unfold lsqSigned lsqWork
    ring
  obtain ⟨hi', hv⟩ := lsq_int_pair hi hw (A * d) M
  rw [heq, hv]
  refine ⟨hi', ?_⟩
  obtain ⟨n, n', hn, hn', hn₀, hn₁⟩ :=
    lsq_err_pick hC hH hF htt hu hψ hlin hw hF.solves.tame_Ru hF.err_u
  obtain ⟨m, m', hm, hm', hm₀, hm₁⟩ :=
    lsq_err_pick hC hH hF htt hu hψ hlin hw hF.solves.tame_RS hF.err_S
  have hend := lsq_test_bound hC hF hprim hn₀ hm₀
  have hibp := lsq_test_ibp hF htt hu hβ hb hby hψ hn hn' hm hm' hend
  have hs : |lsqVal T t (fun s y => ψ s y * F.src s y)| ≤ C * H := by
    refine lsq_val_abs_bound hc (by linarith) ?_ hlin.2.1
    intro s hs y
    rw [abs_mul, abs_of_pos (hψ.pos s hs y)]
    calc
      _ ≤ ψ s y * (C * Jst s y ^ 2) :=
        mul_le_mul_of_nonneg_left (lsq_src_point hC hF s hs.1 y) (hψ.pos s hs y).le
      _ = _ := by ring
  have hgrad : |lsqVal T t (fun s y =>
      dy ψ s y * lsqTestFlux P F n n' m m' s y)| ≤ (1 + L) * H := by
    refine lsq_val_abs_bound (by linarith) (by linarith) ?_ hlin.1
    intro s hs y
    have hj := lsq_J_nonneg hF hs.1 y
    have hf : |lsqTestFlux P F n n' m m' s y| ≤ (1 + L) * Jst s y := by
      have hf' := lsq_test_flux_bound hF hn₀ hm₀ s hs.1 y (hu s hs y)
      change _ ≤ L * Jst s y at hf'
      linarith
    rw [abs_mul]
    calc
      _ ≤ |dy ψ s y| * ((1 + L) * Jst s y) :=
        mul_le_mul_of_nonneg_left hf (abs_nonneg _)
      _ = _ := by ring
  have hq := lsq_src_prim_bound hC hF hψ
  have hz := lsq_beta_err_bound hC hF hψ hw hn₀ hm₀
  have htot : |lsqDrift P F T t - V| ≤ E * (K + H) + R * W :=
    lsq_collect hK hH hC hN hL hW hibp hn₁ hm₁ hs hq hz hgrad
  have hsign : d * (lsqDrift P F T t - V) ≤ E * (K + H) + R * W := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans htot
  have hmul := mul_le_mul_of_nonneg_left hsign ha.le
  have h₁ := mul_nonneg (mul_nonneg ha.le hR) (show 0 ≤ K + H by linarith)
  have h₂ := mul_nonneg (mul_nonneg ha.le (show 0 ≤ E by linarith)) hW
  change d * (A * lsqDrift P F T t) ≤ A * d * V + M * W + M * (K + H)
  unfold M
  linarith

lemma lsq_young (u v j M : ℝ) :
    M * ((u + |v|) * j) ≤ u ^ 2 + v ^ 2 + M ^ 2 * j ^ 2 := by
  have h₁ := sq_nonneg (u - M * j)
  have h₂ := sq_nonneg (|v| - M * j)
  have h₃ := sq_abs v
  nlinarith [sq_nonneg u, sq_nonneg v]

lemma lsq_pointwise {P : FluidPar} {C T t y₀ A B M d : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hB : 1 ≤ B) (hF : LateFlow P C T F Jst)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hloc : ∀ s ∈ Icc T t, ∀ y,
      2 * (F.absU s y ^ 2 + β s y ^ 2) + A * d * lsqCore P F β s y ≤
        B * (min 1 (lsqCross P F s y) + F.absDU 1 s y ^ 2)) :
    ∀ s ∈ Icc T t, ∀ y,
      lsqEnergy F β ψ s y + lsqSigned P F Jst β ψ A d M s y ≤
        (B + M ^ 2) * (ψ s y * min 1 (lsqCross P F s y) + ψ s y * Jst s y ^ 2) := by
  intro s hs y
  have hdu : 0 ≤ F.absDU 1 s y := by
    unfold Flow.absDU
    positivity
  have hdu' : F.absDU 1 s y ≤ Jst s y := by
    refine le_trans ?_ (hF.J_le s hs.1 y)
    have h₂ : 0 ≤ F.absDU 2 s y := by unfold Flow.absDU; positivity
    have hr : 0 ≤ F.absDR 0 s y := by unfold Flow.absDR; positivity
    linarith
  have hd := pow_le_pow_left₀ hdu hdu' 2
  have hc : 0 ≤ min 1 (lsqCross P F s y) := by
    apply le_min zero_le_one
    unfold lsqCross
    positivity
  have hb0 : 0 ≤ B := by linarith
  have hd' := mul_le_mul_of_nonneg_left hd hb0
  have hc' := mul_nonneg (sq_nonneg M) hc
  have h :
      (F.absU s y ^ 2 + β s y ^ 2) +
        (A * d * lsqCore P F β s y + M * ((F.absU s y + |β s y|) * Jst s y)) ≤
      (B + M ^ 2) * (min 1 (lsqCross P F s y) + Jst s y ^ 2) := by
    linarith [hloc s hs y, lsq_young (F.absU s y) (β s y) (Jst s y) M]
  unfold lsqEnergy lsqSigned
  calc
    _ = ψ s y * ((F.absU s y ^ 2 + β s y ^ 2) +
        (A * d * lsqCore P F β s y + M * ((F.absU s y + |β s y|) * Jst s y))) := by ring
    _ ≤ ψ s y * ((B + M ^ 2) * (min 1 (lsqCross P F s y) + Jst s y ^ 2)) :=
      mul_le_mul_of_nonneg_left h (hψ.pos s hs y).le
    _ = _ := by ring

lemma lsq_one_side {P : FluidPar} {C T t y₀ A B M d K R H : ℝ}
    {F : Flow} {Jst β ψ : ℝ → ℝ → ℝ}
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hF : LateFlow P C T F Jst) (htt : T < t)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t y₀ β ψ)
    (hi : lsqInt T t (lsqEnergy F β ψ))
    (hloc : ∀ s ∈ Icc T t, ∀ y,
      2 * (F.absU s y ^ 2 + β s y ^ 2) + A * d * lsqCore P F β s y ≤
        B * (min 1 (lsqCross P F s y) + F.absDU 1 s y ^ 2))
    (hcross : lsqMass T t (fun s y => ψ s y * lsqCross P F s y) ≤ ENNReal.ofReal R)
    (hlin : lsqLinear C T t H Jst ψ)
    (hdual : lsqInt T t (lsqSigned P F Jst β ψ A d M) ∧
      d * (A * lsqDrift P F T t) ≤
        lsqVal T t (lsqSigned P F Jst β ψ A d M) + M * (K + H)) :
    lsqVal T t (lsqEnergy F β ψ) + d * (A * lsqDrift P F T t) ≤
      (B + M ^ 2) * (R + H) + M * (K + H) := by
  have hcr : lsqMass T t (fun s y => ψ s y * min 1 (lsqCross P F s y)) ≤
      ENNReal.ofReal R := by
    refine le_trans ?_ hcross
    unfold lsqMass
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hψ.pos s hs y).le
  have h := lsq_comparison (B := B + M ^ 2) (by nlinarith [sq_nonneg M])
    (by linarith : 0 ≤ R) (by linarith : 0 ≤ H)
    hi hdual.1 (lsq_cross_int hF htt hψ)
    (lsq_pointwise hB hF hψ hloc) hcr hlin.2.1
  linarith [hdual.2]

lemma lsq_close_side {x d m K B M R L D : ℝ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (h : x + d * m ≤
      (B + M ^ 2) * (R + L * (1 + x) ^ (3 / 4 : ℝ)) +
        M * (K + L * (1 + x) ^ (3 / 4 : ℝ)))
    (ha : ((B + M ^ 2 + M) * L) * (1 + x) ^ (3 / 4 : ℝ) ≤ x / 2 + D) :
    x / 2 + d * m ≤ ((B + M ^ 2) * R + M + D) * K := by
  have hp : 0 ≤ (B + M ^ 2) * R + D := by
    have hb : 0 ≤ B + M ^ 2 := by nlinarith [sq_nonneg M]
    have hr : 0 ≤ R := by linarith
    linarith [mul_nonneg hb hr]
  have hh := mul_le_mul_of_nonneg_left hK hp
  linarith

end DiffusionWaves
