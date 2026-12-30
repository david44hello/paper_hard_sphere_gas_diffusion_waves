-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Line.Shift

public import DiffusionWaves.Line.Bound

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.TestBalance

public import DiffusionWaves.Line.ShearBalance

public import DiffusionWaves.Line.LowerClass

public import DiffusionWaves.Line.LowerMass

import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma sb_small_tail {E : ℝ → ℝ} (hE : ∀ t ≥ 0, 0 ≤ E t)
    {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    ∃ s ≥ (0 : ℝ), ∀ t ≥ 0, u * (E s - E t) ≤ d := by
  let S := E '' Ici 0
  have hne : S.Nonempty := ⟨E 0, 0, le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hE t ht
  have hex : ∃ s ≥ (0 : ℝ), E s < sInf S + d / u := by
    by_contra! h
    have hh : sInf S + d / u ≤ sInf S := by
      apply le_csInf hne
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    exact (not_lt_of_ge hh) (lt_add_of_pos_right _ (div_pos hd hu))
  obtain ⟨s, hs, hs'⟩ := hex
  refine ⟨s, hs, ?_⟩
  intro t ht
  have ht' : sInf S ≤ E t := csInf_le hb ⟨t, ht, rfl⟩
  rw [mul_comm, ← le_div_iff₀ hu]
  linarith

private lemma sb_persist {E I : ℝ → ℝ} {N : ℝ → ℝ≥0∞} {A C m : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hm : m ≠ 0)
    (hE : ∀ t ≥ 0, 0 ≤ E t)
    (hI : Tendsto I atTop (𝓝 m))
    (hP : ∀ t ≥ 0, ∀ R ≥ (1 : ℝ), ∃ P : ℝ → ℝ,
      P 0 = I R ∧
      ENNReal.ofReal |P t| ≤ ENNReal.ofReal (C * R) * N t ∧
      ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ t → ∀ u > (0 : ℝ),
        |P r - P s| ≤ A * (r - s) / (u * R) + u * (E s - E r)) :
    Tendsto (fun t => ENNReal.ofReal t * N t) atTop (𝓝 ⊤) := by
  let d := |m| / 8
  have hd : 0 < d := div_pos (abs_pos.mpr hm) (by norm_num)
  have hmd : |m| = 8 * d := by unfold d; ring
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    let K := b.toReal + 1
    have hK : 0 < K := by unfold K; positivity
    let L := K * C / d
    have hL : 0 < L := by unfold L; positivity
    let u := A * L / d
    have hu : 0 < u := by unfold u; positivity
    obtain ⟨s, hs, htail⟩ := sb_small_tail hE hd hu
    let v := d / (E 0 + 1)
    have hE₀ := hE 0 le_rfl
    have hv : 0 < v := by unfold v; positivity
    have hvE : v * (E 0 - E s) ≤ d := by
      calc
        v * (E 0 - E s) ≤ v * (E 0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hE s hs]) hv.le
        _ = d := by unfold v; field_simp
    have hlim : Tendsto (fun t : ℝ => t / L) atTop atTop := by
      apply tendsto_atTop.2
      intro a
      filter_upwards [eventually_ge_atTop (a * L)] with t ht
      exact (le_div_iff₀ hL).mpr ht
    have hclose := (Metric.tendsto_nhds.mp (hI.comp hlim)) d hd
    filter_upwards [eventually_ge_atTop s, hlim.eventually (eventually_ge_atTop 1),
      hlim.eventually (eventually_ge_atTop (A * s / (d * v))), hclose] with t ht hR hlarge hc
    let R := t / L
    change 1 ≤ R at hR
    change A * s / (d * v) ≤ R at hlarge
    change dist (I R) m < d at hc
    rw [Real.dist_eq] at hc
    have hR₀ : 0 < R := by linarith
    have ht₀ := hs.trans ht
    have hLR : L * R = t := by unfold R; field_simp
    obtain ⟨P, hP₀, hPN, hchange⟩ := hP t ht₀ R hR
    have hearly : A * (s - 0) / (v * R) ≤ d := by
      rw [div_le_iff₀ (by positivity)]
      have hh := (div_le_iff₀ (mul_pos hd hv)).mp hlarge
      linarith
    have hlate : A * (t - s) / (u * R) ≤ d := by
      rw [div_le_iff₀ (by positivity)]
      calc
        A * (t - s) ≤ A * t := mul_le_mul_of_nonneg_left (by linarith) hA.le
        _ = d * (u * R) := by
          rw [← hLR]
          unfold u
          field_simp
          <;> ring
    have h₁ : |P s - P 0| ≤ 2 * d := by
      have hh := hchange 0 s le_rfl hs ht v hv
      linarith
    have h₂ : |P t - P s| ≤ 2 * d := by
      have hh := hchange s t hs ht le_rfl u hu
      linarith [htail t ht₀]
    have h₀ : |P 0 - m| < d := by rwa [hP₀]
    have hpt : d ≤ |P t| := by
      have ha := abs_sub_le (P t) (P s) (P 0)
      have hb' := abs_sub_le (P t) (P 0) m
      have hc' := abs_sub_le m (P t) 0
      rw [sub_zero, sub_zero, abs_sub_comm m (P t)] at hc'
      linarith
    have hbk : b < ENNReal.ofReal K := by
      calc
        b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
        _ < ENNReal.ofReal K :=
          (ENNReal.ofReal_lt_ofReal_iff hK).mpr (by unfold K; linarith)
    refine hbk.trans_le ?_
    calc
      ENNReal.ofReal K = ENNReal.ofReal (K / d) * ENNReal.ofReal d := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ K hd.ne']
      _ ≤ ENNReal.ofReal (K / d) * (ENNReal.ofReal (C * R) * N t) :=
        mul_le_mul_right ((ENNReal.ofReal_le_ofReal hpt).trans hPN) _
      _ = ENNReal.ofReal t * N t := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hident : K / d * (C * R) = t := by
          calc
            K / d * (C * R) = L * R := by unfold L; ring
            _ = t := hLR
        rw [hident]
  · intro b hb
    exact False.elim ((not_lt_of_ge le_top) hb)

private lemma sb_y_initial {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → Phase → ℝ} {y Y : ℝ → ℝ → ℝ}
    (hy : IsMassCoord 0 0 (Icc 0 T) f y)
    (hY : IsMassCoord 0 0 (Icc 0 0) f Y) :
    y 0 = Y 0 := by
  funext x
  have h₁ := hy.space 0 ⟨le_rfl, hT⟩ 0 x
  have h₂ := hY.space 0 ⟨le_rfl, le_rfl⟩ 0 x
  rw [hy.base, sub_zero] at h₁
  rw [hY.base, sub_zero] at h₂
  exact h₁.trans h₂.symm

/-- **Proposition 4.1, (iii):** if the disturbance has a momentum parallel to the layers, then `t ‖f(t) - M‖_p → ∞`. -/
theorem lower_rate_momentum (H : CitedInputs) {p ρ θ : ℝ} (hp : 6 < p) (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Ici 0) f f₀) (he : relEnt f₀ (eqGas ρ 0 θ) < ⊤) {i : Fin 3} (hi0 : i ≠ 0)
    (hi : Integrable (fun z : Phase => z.2 i * (f₀ z - eqGas ρ 0 θ z)) volume)
    (hm : ∫ z : Phase, z.2 i * (f₀ z - eqGas ρ 0 θ z) ≠ 0) :
    Tendsto (fun t => ENNReal.ofReal t * phaseNorm p (fun z => f t z - eqGas ρ 0 θ z)) atTop (𝓝 ⊤) := by
  obtain ⟨W, hW, hw⟩ := sb_uniform H hp hρ hθ hf he
  obtain ⟨D, hD, hlength⟩ := gas_length hρ hθ (sbEntropy ρ θ f 0)
  obtain ⟨χ, B, hχ⟩ := sb_cut_exists
  obtain ⟨A, hA, hS⟩ := shearFlux_young hp hW hi0
  let L := 10 * D
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨C, hC, hnorm⟩ := sb_mom_norm hp hL hχ i
  obtain ⟨Y, hY⟩ := exists_massCoord (x₀ := 0) hp (T := 0) le_rfl
    (sb_restrict (T := 0) hf)
  have hYc := y_cont hY (r := 0) ⟨le_rfl, le_rfl⟩
  have hlim := sb_initial_limit hχ hYc i
    (g := fun z => f₀ z - eqGas ρ 0 θ z) hi
  have hB := hχ.pos
  refine sb_persist (E := sbEntropy ρ θ f) (A := B ^ 2 * A * L)
    (C := C) (by positivity) hC hm (fun _ _ => ENNReal.toReal_nonneg) hlim ?_
  intro T hT R hR
  have hsol := sb_restrict (T := T) hf
  have hb : MassCoordAux.Bdd p W 0 T f f₀ :=
    ⟨hp, hW, hT, hsol, fun r hr => hw r hr.1⟩
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hT hsol
  have hdiam : ∀ r ∈ Icc 0 T, ∀ a b,
      |b - a| ≤ D * (1 + |y r b - y r a|) := by
    intro r hr a b
    rw [hy.space r hr a b]
    refine hlength p W (f r) hp hW (MassCoordAux.measurable_time hf.meas r) (hf.nonneg r hr.1) (hw r hr.1) ?_ a b
    have hfin := sb_entropy_finite hp hρ hθ hf he hr.1
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (sb_entropy_drop hp hρ hθ hf he le_rfl hr.1).1
  have hcover : ∀ r ∈ Icc 0 T, ∃ a : ℝ, ∀ x, |y r x| ≤ 2 * R → x ∈ Icc a (a + L * R) :=
    fun r hr => sb_cover hD hR (hdiam r hr)
  obtain ⟨φ, hφ, hφs, hφy⟩ := sb_spatial_cut hD hR hT hy.cont hdiam
  refine ⟨fun r => sbMom χ i R (y r) (fun z => f r z - eqGas ρ 0 θ z), ?_, ?_, ?_⟩
  · have h0 := sb_y_initial hT hy hY
    show sbMom χ i R (y 0) (fun z => f 0 z - eqGas ρ 0 θ z) = _
    rw [h0]
    exact sb_mom_init hf χ i R (Y 0)
  · exact hnorm R hR (y T) _ (hcover T ⟨hT, le_rfl⟩)
  · intro s t hs hst ht u hu
    exact sb_change hp hρ hθ hf he hb hy hχ hR hφ hφs hφy hA hL i hS hcover
      hs hst ht hu

end DiffusionWaves
