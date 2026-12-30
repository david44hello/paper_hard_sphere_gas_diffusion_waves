-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.NineAuxE

public import DiffusionWaves.Wall.NineAuxStream

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 1200000 in
lemma nineTransport {p ρ θ R α s x r : ℝ}
    (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) (hR : 1 ≤ R)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsWallSolution p α ρ θ (Ici 0) f f₀)
    (hs : 0 ≤ s - r) (hx : 0 ≤ x) (hr : 1 ≤ r)
    (hn : ∀ τ ∈ Ioo (s - r) s, ∀ᵐ y ∂(volume.restrict (Ioo x (x + r))),
      NineNear p ρ θ R (nineSlice f (τ, y)))
    (ψ : NineVel) (hψ : Continuous ψ) :
    ∀ ζ : NinePoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ nineSquare s x r →
      (∫ q in nineSquare s x r, nineSource R ψ (nineSlice f q) * ζ q) =
        -(∫ q in nineSquare s x r, nineMoment ρ θ R ψ (nineSlice f q) * pd 0 ζ q) -
          ∫ q in nineSquare s x r,
            nineMoment ρ θ R (nineFluxTest ψ) (nineSlice f q) * pd 1 ζ q := by
  intro ζ hζ hc hz
  let F := fun a : NinePoint × Vec3 => nineSlice f a.1 a.2
  let M := fun a : NinePoint × Vec3 => maxwellian ρ 0 θ a.2
  let L := fun a : NinePoint × Vec3 => ninePhi ρ θ (nineSlice f a.1) a.2
  let D := fun a : NinePoint × Vec3 => Q (nineSlice f a.1) a.2 / F a
  have hF : Measurable F := nineSliceMeas hf.meas measurable_fst measurable_snd
  have hM : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hL : Measurable L := (hF.div hM).log
  have hD : Measurable D := (nineJointQMeas hf.meas).div hF
  have hb : ∀ᵐ a ∂nineJoint s x r R,
      M a / 2 ≤ F a ∧ F a ≤ 2 * M a ∧ |L a| ≤ 1 := by
    apply nineJointAe
    · exact (measurableSet_le (hM.div measurable_const) hF).inter
        ((measurableSet_le hF (hM.const_mul 2)).inter
          (measurableSet_le hL.abs measurable_const))
    · intro t ht
      filter_upwards [hn t ht] with y hy
      filter_upwards [ae_restrict_of_ae hy,
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hvR
      have hnorm : ‖v‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hvR
      exact hv.2 hnorm
  obtain ⟨C, _, hC⟩ := nineQuotientBound hp hρ hθ hR
  have hbd : ∀ᵐ a ∂nineJoint s x r R, |D a| ≤ C := by
    apply nineJointAe (measurableSet_le hD.abs measurable_const)
    intro t ht
    filter_upwards [hn t ht] with y hy
    have hm : Measurable (nineSlice f (t, y)) :=
      nineSliceMeas hf.meas measurable_const measurable_id
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    exact hC _ hm (fun v => hf.nonneg t ht₀ (y, v)) hy
  have hbl : ∀ᵐ a ∂nineJoint s x r R, |L a| ≤ 1 :=
    hb.mono fun _ ha => ha.2.2
  have hnear : ∀ᵐ a ∂nineJoint s x r R,
      M a / 2 ≤ F a ∧ F a ≤ 2 * M a :=
    hb.mono fun _ ha => ⟨ha.1, ha.2.1⟩
  have hpd (k : Fin 2) : Continuous (pd k ζ) := by
    change Continuous (fun q => fderiv ℝ ζ q
      (if k = 0 then ((1, 0) : NinePoint) else (0, 1)))
    exact (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hflux : Continuous (nineFluxTest ψ) := by
    change Continuous (fun v : Vec3 => v 0 * ψ v)
    exact (show Continuous (fun v : Vec3 => v 0) by fun_prop).mul hψ
  obtain ⟨hi₀, he₀⟩ := nineTestIntegral hD hbd hψ hζ.continuous
  obtain ⟨hi₁, he₁⟩ := nineTestIntegral hL hbl hψ (hpd 0)
  obtain ⟨hi₂, he₂⟩ := nineTestIntegral hL hbl hflux (hpd 1)
  have hi₀₁ : Integrable (fun a : NinePoint × Vec3 =>
      ψ a.2 * D a * ζ a.1 + ψ a.2 * L a * pd 0 ζ a.1)
      (nineJoint s x r R) := hi₀.add hi₁
  have he := nineStreamZero hρ hθ hf.meas hnear
    (ninePathPrimitive hρ hθ hf hs hx) hψ hζ hc hz (hi₀₁.add hi₂)
  change (∫ a, ψ a.2 * D a * ζ a.1 + ψ a.2 * L a * pd 0 ζ a.1 +
    nineFluxTest ψ a.2 * L a * pd 1 ζ a.1 ∂nineJoint s x r R) = 0 at he
  rw [integral_add hi₀₁ hi₂, integral_add hi₀ hi₁, he₀, he₁, he₂] at he
  change (∫ q in nineSquare s x r, nineSource R ψ (nineSlice f q) * ζ q) +
    (∫ q in nineSquare s x r, nineMoment ρ θ R ψ (nineSlice f q) * pd 0 ζ q) +
    (∫ q in nineSquare s x r,
      nineMoment ρ θ R (nineFluxTest ψ) (nineSlice f q) * pd 1 ζ q) = 0 at he
  linarith only [he]

lemma nineRhsMeas (ρ θ R : ℝ) {ψ : Fin 9 → NineVel}
    (hψ : ∀ j, Continuous (ψ j))
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (j : Fin 9)
    (i : Fin 3) :
    Measurable (fun q => nineRhs ρ θ R ψ (nineSlice f q) j i) := by
  let u := fun q => nineModes ρ θ R ψ (nineSlice f q)
  have hu (k : Fin 5) : Measurable (fun q => u q k) :=
    nineMomentMeas ρ θ R (hψ (nineIndex k)) hf
  have ht : Measurable (fun q => nineTime (u q) j) := by
    fin_cases j
    · exact hu 0
    · exact measurable_const
    · exact hu 1
    · exact hu 2
    · exact measurable_const
    · exact hu 3
    · exact measurable_const
    · exact hu 4
    · exact measurable_const
  have hx : Measurable (fun q => nineSpace (u q) j) := by
    fin_cases j
    · exact measurable_const
    · exact hu 1
    · exact hu 0
    · exact measurable_const
    · exact hu 2
    · exact measurable_const
    · exact hu 3
    · exact measurable_const
    · exact hu 4
  have hflux : Continuous (nineFluxTest (ψ j)) := by
    change Continuous (fun v : Vec3 => v 0 * ψ j v)
    exact (show Continuous (fun v : Vec3 => v 0) by fun_prop).mul (hψ j)
  fin_cases i
  · exact nineSourceMeas R (hψ j) hf
  · exact ht.sub (nineMomentMeas ρ θ R (hψ j) hf)
  · exact hx.sub (nineMomentMeas ρ θ R hflux hf)

lemma nineContinuousLp {v : NinePoint → ℝ} (hv : Continuous v)
    (s x r : ℝ) :
    MemLp v 2 (volume.restrict (nineSquare s x r)) := by
  exact (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
    (nineSquare_integrable (hv.pow 2) s x r)

lemma nineWeakOfTest {s x r : ℝ} {a b : NinePoint → ℝ}
    {g : Fin 3 → NinePoint → ℝ}
    (ha : MemLp a 2 (volume.restrict (nineSquare s x r)))
    (hb : MemLp b 2 (volume.restrict (nineSquare s x r)))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict (nineSquare s x r)))
    (htest : ∀ ζ : NinePoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ nineSquare s x r →
      (∫ q in nineSquare s x r, g 0 q * ζ q) =
        -(∫ q in nineSquare s x r, (a q - g 1 q) * pd 0 ζ q) -
          ∫ q in nineSquare s x r, (b q - g 2 q) * pd 1 ζ q) :
    WeakSum (nineSquare s x r) a b 0 1 g := by
  intro ζ hζ hc hs
  have hp (k : Fin 2) : MemLp (pd k ζ) 2 (volume.restrict (nineSquare s x r)) := by
    apply nineContinuousLp
    change Continuous (fun q => fderiv ℝ ζ q
      (if k = 0 then ((1, 0) : NinePoint) else (0, 1)))
    exact (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := htest ζ hζ hc hs
  have he (v : NinePoint → ℝ) (i : Fin 3) (k : Fin 2)
      (hv : MemLp v 2 (volume.restrict (nineSquare s x r))) :
      (∫ q in nineSquare s x r, (v q - g i q) * pd k ζ q) =
        (∫ q in nineSquare s x r, v q * pd k ζ q) -
          ∫ q in nineSquare s x r, g i q * pd k ζ q := by
    simp only [sub_mul]
    exact integral_sub (hv.integrable_mul (hp k)) ((hg i).integrable_mul (hp k))
  rw [he a 1 0 ha, he b 2 1 hb] at h
  linarith

lemma nineControlOfTests {s x r D : ℝ}
    {u : Fin 5 → NinePoint → ℝ} {g : Fin 9 → Fin 3 → NinePoint → ℝ}
    (hu : ∀ i, MemLp (u i) 2 (volume.restrict (nineSquare s x r)))
    (hg : ∀ j i, MemLp (g j i) 2 (volume.restrict (nineSquare s x r)) ∧
      nineMass (nineSquare s x r) (g j i) ≤ D)
    (ht : ∀ j ζ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ nineSquare s x r →
      (∫ q in nineSquare s x r, g j 0 q * ζ q) =
        -(∫ q in nineSquare s x r,
          (nineTime (fun i => u i q) j - g j 1 q) * pd 0 ζ q) -
        ∫ q in nineSquare s x r,
          (nineSpace (fun i => u i q) j - g j 2 q) * pd 1 ζ q) :
    NineControl (nineSquare s x r) u D := by
  let S := nineSquare s x r
  have hz : MemLp (fun _ : NinePoint => (0 : ℝ)) 2 (volume.restrict S) :=
    nineContinuousLp continuous_const s x r
  have hw (j : Fin 9)
      (ha : MemLp (fun q => nineTime (fun i => u i q) j) 2 (volume.restrict S))
      (hb : MemLp (fun q => nineSpace (fun i => u i q) j) 2 (volume.restrict S)) :
      WeakSum S (fun q => nineTime (fun i => u i q) j)
        (fun q => nineSpace (fun i => u i q) j) 0 1 (g j) :=
    nineWeakOfTest ha hb (fun i => (hg j i).1) (ht j)
  have time (a : NinePoint → ℝ) (G : Fin 3 → NinePoint → ℝ)
      (h : WeakSum S a (fun _ => 0) 0 1 G) :
      WeakSum S a (fun _ => 0) 0 0 G := by
    simpa [WeakSum] using h
  have space (b : NinePoint → ℝ) (G : Fin 3 → NinePoint → ℝ)
      (h : WeakSum S (fun _ => 0) b 0 1 G) :
      WeakSum S b (fun _ => 0) 1 0 G := by
    simpa [WeakSum] using h
  exact ⟨g, fun j i => (hg j i).1, fun j i => (hg j i).2,
    time (u 0) (g 0) (hw 0 (hu 0) hz),
    space (u 1) (g 1) (hw 1 hz (hu 1)),
    hw 2 (hu 1) (hu 0),
    time (u 2) (g 3) (hw 3 (hu 2) hz),
    space (u 2) (g 4) (hw 4 hz (hu 2)),
    time (u 3) (g 5) (hw 5 (hu 3) hz),
    space (u 3) (g 6) (hw 6 hz (hu 3)),
    time (u 4) (g 7) (hw 7 (hu 4) hz),
    space (u 4) (g 8) (hw 8 hz (hu 4))⟩

lemma nineReconstruct {s x r A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    {u : Fin 5 → NinePoint → ℝ}
    (hm : ∀ i, Measurable (u i))
    (hu : ∀ i, MemLp (u i) 2 (volume.restrict (nineSquare s x r)))
    (E W : ℝ → ℝ → ℝ≥0∞)
    (he : ∀ τ ∈ Ioo (s - r) s, ∀ᵐ y ∂(volume.restrict (Ioo x (x + r))),
      E τ y ≤ ENNReal.ofReal A *
        (ENNReal.ofReal (∑ i, u i (τ, y) ^ 2) + W τ y))
    (hw : (∫⁻ τ in Ioo (s - r) s, ∫⁻ y in Ioo x (x + r), W τ y) ≤
      ENNReal.ofReal D) :
    (∫⁻ τ in Ioo (s - r) s, ∫⁻ y in Ioo x (x + r), E τ y) ≤
      ENNReal.ofReal (A * (D + ∑ i, nineMass (nineSquare s x r) (u i))) := by
  let S := nineSquare s x r
  let I := Ioo (s - r) s
  let J := Ioo x (x + r)
  let Z : NinePoint → ℝ≥0∞ := fun q => ENNReal.ofReal (∑ i, u i q ^ 2)
  have hz : Measurable Z := by
    unfold Z
    fun_prop
  have hzi (τ : ℝ) : Measurable (fun y => Z (τ, y)) :=
    hz.comp (measurable_const.prodMk measurable_id)
  have hzt : Measurable (fun τ => ∫⁻ y in J, Z (τ, y)) :=
    hz.lintegral_prod_right'
  have hi (i : Fin 5) : Integrable (fun q => u i q ^ 2) (volume.restrict S) :=
    (hu i).integrable_sq
  have hsum : Integrable (fun q => ∑ i, u i q ^ 2) (volume.restrict S) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have heq : (∫⁻ τ in I, ∫⁻ y in J, Z (τ, y)) =
      ENNReal.ofReal (∑ i, nineMass S (u i)) := by
    rw [← nineRect I J hz]
    change (∫⁻ q in S, ENNReal.ofReal (∑ i, u i q ^ 2)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hsum
      (Eventually.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg (u i q))]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    rfl
  have hn : 0 ≤ ∑ i, nineMass S (u i) :=
    Finset.sum_nonneg fun i _ => nineMass_nonneg S (u i)
  calc
    _ ≤ ∫⁻ τ in I, ENNReal.ofReal A *
        ((∫⁻ y in J, Z (τ, y)) + ∫⁻ y in J, W τ y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [← lintegral_add_left (hzi τ),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (he τ hτ)
    _ = ENNReal.ofReal A *
        (ENNReal.ofReal (∑ i, nineMass S (u i)) +
          ∫⁻ τ in I, ∫⁻ y in J, W τ y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hzt, heq]
    _ ≤ ENNReal.ofReal A *
        (ENNReal.ofReal (∑ i, nineMass S (u i)) + ENNReal.ofReal D) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hw)
        (show 0 ≤ ENNReal.ofReal A from bot_le)
    _ = _ := by
      rw [add_comm (ENNReal.ofReal (∑ i, nineMass S (u i))),
        ← ENNReal.ofReal_add hD hn, ← ENNReal.ofReal_mul hA]

lemma nineBallMoments {p ρ θ R : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ A ≥ (1 : ℝ), ∃ U : (ℝ → Phase → ℝ) → Fin 5 → NinePoint → ℝ,
      ∀ (α : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        IsWallSolution p α ρ θ (Ici 0) f f₀ →
        ∀ (s x r H D : ℝ), 0 ≤ s - r → 0 ≤ x → 1 ≤ r → 0 ≤ H → 0 ≤ D →
          (∀ τ ∈ Ioo (s - r) s, mirrorEnt (f τ) (eqGas ρ 0 θ) ≤ ENNReal.ofReal H) →
          (∀ τ ∈ Ioo (s - r) s, ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
            ang z.2 ^ p * |f τ z - eqGas ρ 0 θ z| ≤ 1 ∧
            (‖z.2‖ < R → eqGas ρ 0 θ z / 2 ≤ f τ z ∧ f τ z ≤ 2 * eqGas ρ 0 θ z ∧
              |Real.log (f τ z / eqGas ρ 0 θ z)| ≤ 1)) →
          wallProd f (s - r) s ≤ ENNReal.ofReal D →
          (∀ i, MemLp (U f i) 2 (volume.restrict (nineSquare s x r)) ∧
            nineMass (nineSquare s x r) (U f i) ≤ A * (H + 1) * r) ∧
          NineControl (nineSquare s x r) (U f) (A * D) ∧
          (∫⁻ τ in Ioo (s - r) s,
            ∫⁻ z in Ioo x (x + r) ×ˢ Metric.ball (0 : Vec3) R,
              ENNReal.ofReal ((f τ z - eqGas ρ 0 θ z) ^ 2)) ≤
            ENNReal.ofReal (A * (D + ∑ i, nineMass (nineSquare s x r) (U f i))) := by
  obtain ⟨A, hA, ψ, hψ, hvel⟩ := nineVelocity hp hρ hθ hR
  let U := fun (f : ℝ → Phase → ℝ) (i : Fin 5) (q : NinePoint) =>
    nineModes ρ θ R ψ (nineSlice f q) i
  refine ⟨A, hA, U, ?_⟩
  intro α f f₀ hf s x r H D hs hx hr hH hD hent hnear hprod
  let I := Ioo (s - r) s
  let J := Ioo x (x + r)
  let S := nineSquare s x r
  let W := fun τ y => entProd (nineSlice f (τ, y))
  let V := fun τ y => ∫⁻ v, ENNReal.ofReal
    (relDensity (nineSlice f (τ, y) v) (maxwellian ρ 0 θ v))
  let E := fun τ y => ∫⁻ v in Metric.ball (0 : Vec3) R,
    ENNReal.ofReal ((nineSlice f (τ, y) v - maxwellian ρ 0 θ v) ^ 2)
  let g := fun (j : Fin 9) (i : Fin 3) (q : NinePoint) =>
    nineRhs ρ θ R ψ (nineSlice f q) j i
  have hA₀ : 0 ≤ A := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hsub : J ⊆ Ioi (0 : ℝ) := fun _ hy => lt_of_le_of_lt hx hy.1
  have hm (τ : ℝ) : Measurable (f τ) :=
    hf.meas.comp (measurable_const.prodMk measurable_id)
  have hslice (τ y : ℝ) : Measurable (nineSlice f (τ, y)) := by
    exact (hm τ).comp (measurable_const.prodMk measurable_id)
  have hn : ∀ τ ∈ I, ∀ᵐ y ∂(volume.restrict J),
      NineNear p ρ θ R (nineSlice f (τ, y)) := by
    intro τ hτ
    have ht := hnear τ hτ
    rw [nineAbove] at ht
    have hy : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
        NineNear p ρ θ R (nineSlice f (τ, y)) :=
      Measure.ae_ae_of_ae_prod ht
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hy
  have hv (τ : ℝ) (hτ : τ ∈ I) :
      ∀ᵐ y ∂(volume.restrict J),
        (∀ i, ENNReal.ofReal (U f i (τ, y) ^ 2) ≤ ENNReal.ofReal A * V τ y) ∧
        (∀ j i, ENNReal.ofReal (g j i (τ, y) ^ 2) ≤ ENNReal.ofReal A * W τ y) ∧
        E τ y ≤ ENNReal.ofReal A *
          (ENNReal.ofReal (∑ i, U f i (τ, y) ^ 2) + W τ y) := by
    filter_upwards [hn τ hτ] with y hy
    exact hvel (nineSlice f (τ, y)) (hslice τ y)
      (fun v => hf.nonneg τ (show 0 ≤ τ by linarith [hτ.1]) (y, v)) hy
  have hW : (∫⁻ τ in I, ∫⁻ y in J, W τ y) ≤ ENNReal.ofReal D := by
    refine le_trans ?_ hprod
    unfold wallProd
    calc
      _ ≤ ∫⁻ τ in I, ∫⁻ y in Ioi (0 : ℝ), W τ y :=
        lintegral_mono fun _ => lintegral_mono_set hsub
      _ ≤ _ := lintegral_mono_set Ioo_subset_Icc_self
  have hV : (∫⁻ τ in I, ∫⁻ y in J, V τ y) ≤ ENNReal.ofReal ((H + 1) * r) := by
    calc
      _ ≤ ∫⁻ _τ in I, ENNReal.ofReal H := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have he := hent τ hτ
        unfold mirrorEnt at he
        rw [nineAbove] at he
        have hme : Measurable (fun z : Phase =>
            ENNReal.ofReal (relDensity (f τ z) (eqGas ρ 0 θ z))) := by
          have ht := hm τ
          unfold relDensity eqGas maxwellian
          fun_prop
        rw [lintegral_prod _ hme.aemeasurable] at he
        exact (lintegral_mono_set hsub).trans he
      _ = ENNReal.ofReal (H * r) := by
        unfold I
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          sub_sub_cancel, ENNReal.ofReal_mul hH]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hUm (i : Fin 5) : Measurable (U f i) :=
    nineMomentMeas ρ θ R (hψ (nineIndex i)) hf.meas
  have hu (i : Fin 5) :
      MemLp (U f i) 2 (volume.restrict S) ∧ nineMass S (U f i) ≤ A * (H + 1) * r := by
    rw [mul_assoc A]
    apply nineLift hA₀ (by positivity) (hUm i) V _ hV
    intro τ hτ
    filter_upwards [hv τ hτ] with y hy
    exact hy.1 i
  have hg (j : Fin 9) (i : Fin 3) :
      MemLp (g j i) 2 (volume.restrict S) ∧ nineMass S (g j i) ≤ A * D := by
    apply nineLift hA₀ hD (nineRhsMeas ρ θ R hψ hf.meas j i) W _ hW
    intro τ hτ
    filter_upwards [hv τ hτ] with y hy
    exact hy.2.1 j i
  refine ⟨hu, ?_, ?_⟩
  · apply nineControlOfTests (fun i => (hu i).1) hg
    intro j ζ hζ hc hz
    have ht := nineTransport hp hρ hθ hR hf hs hx hr hn (ψ j) (hψ j) ζ hζ hc hz
    change (∫ q in S, nineSource R (ψ j) (nineSlice f q) * ζ q) =
      -(∫ q in S, (nineTime (nineModes ρ θ R ψ (nineSlice f q)) j -
        (nineTime (nineModes ρ θ R ψ (nineSlice f q)) j -
          nineMoment ρ θ R (ψ j) (nineSlice f q))) * pd 0 ζ q) -
        ∫ q in S, (nineSpace (nineModes ρ θ R ψ (nineSlice f q)) j -
          (nineSpace (nineModes ρ θ R ψ (nineSlice f q)) j -
            nineMoment ρ θ R (nineFluxTest (ψ j)) (nineSlice f q))) * pd 1 ζ q
    simp only [sub_sub_cancel]
    exact ht
  · have he : (∫⁻ τ in I, ∫⁻ y in J, E τ y) ≤
        ENNReal.ofReal (A * (D + ∑ i, nineMass S (U f i))) := by
      apply nineReconstruct hA₀ hD hUm (fun i => (hu i).1) E W _ hW
      intro τ hτ
      filter_upwards [hv τ hτ] with y hy
      exact hy.2.2
    refine le_trans (le_of_eq ?_) he
    apply lintegral_congr
    intro τ
    have hme : Measurable (fun z : Phase =>
        ENNReal.ofReal ((f τ z - eqGas ρ 0 θ z) ^ 2)) := by
      have ht := hm τ
      unfold eqGas maxwellian
      fun_prop
    exact nineRect J (Metric.ball (0 : Vec3) R) hme

end DiffusionWaves
