-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.CloseMean
public import DiffusionWaves.Wall.CloseNorm

public import DiffusionWaves.Wall.Korn

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

abbrev NinePoint := ℝ × ℝ

def nineSquare (s x r : ℝ) : Set NinePoint :=
  Ioo (s - r) s ×ˢ Ioo x (x + r)

noncomputable def nineMass (S : Set NinePoint) (u : NinePoint → ℝ) : ℝ :=
  ∫ q in S, u q ^ 2

def nineAxis (k : Fin 2) (q : NinePoint) : ℝ :=
  if k = 0 then q.1 else q.2

noncomputable def nineLine (k : Fin 2) (a b : ℝ) (q : NinePoint) : ℝ :=
  a + b * nineAxis k q

def nineDirection (i : Fin 5) : Fin 2 :=
  if i = 0 then 1 else 0

lemma nineSquare_meas (s x r : ℝ) :
    MeasurableSet (nineSquare s x r) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma nineSquare_mono {s x r R : ℝ} (hr : r ≤ R) :
    nineSquare s x r ⊆ nineSquare s x R := by
  rintro q ⟨⟨ht, ht'⟩, ⟨hy, hy'⟩⟩
  exact ⟨⟨by linarith, ht'⟩, ⟨hy, by linarith⟩⟩

lemma nineSquare_const (s x r c : ℝ) (hr : 0 ≤ r) :
    (∫ _q in nineSquare s x r, c) = c * r ^ 2 := by
  rw [setIntegral_const, smul_eq_mul, Measure.real]
  change (((volume : Measure ℝ).prod volume)
    (Ioo (s - r) s ×ˢ Ioo x (x + r))).toReal * c = _
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    show s - (s - r) = r by ring, show x + r - x = r by ring,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  ring

lemma nineSquare_integrable {u : NinePoint → ℝ} (hu : Continuous u)
    (s x r : ℝ) : IntegrableOn u (nineSquare s x r) := by
  have h : IntegrableOn u (Icc (s - r) s ×ˢ Icc x (x + r)) :=
    hu.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply h.mono_set
  rintro q ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  exact ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩

lemma nineLine_cont (k : Fin 2) (a b : ℝ) :
    Continuous (nineLine k a b) := by
  change Continuous (fun q : NinePoint => a + b * (if k = 0 then q.1 else q.2))
  by_cases hk : k = 0
  · simp only [if_pos hk]
    fun_prop
  · simp only [if_neg hk]
    fun_prop

lemma nineMass_nonneg (S : Set NinePoint) (u : NinePoint → ℝ) :
    0 ≤ nineMass S u := by
  exact integral_nonneg fun q => sq_nonneg (u q)

lemma nineMass_mono {S T : Set NinePoint} {u : NinePoint → ℝ}
    (hST : S ⊆ T) (hu : IntegrableOn (fun q => u q ^ 2) T) :
    nineMass S u ≤ nineMass T u := by
  unfold nineMass
  exact setIntegral_mono_set hu
    (Eventually.of_forall fun q => sq_nonneg (u q))
    (Eventually.of_forall fun _ hq => hST hq)

lemma nineError_int {s x r : ℝ} {u v : NinePoint → ℝ}
    (hu : MemLp u 2 (volume.restrict (nineSquare s x r))) (hv : Continuous v) :
    IntegrableOn (fun q => (u q - v q) ^ 2) (nineSquare s x r) := by
  have hv' : Integrable (fun q => v q ^ 2)
      (volume.restrict (nineSquare s x r)) :=
    nineSquare_integrable (hv.pow 2) s x r
  have hv₂ : MemLp v 2 (volume.restrict (nineSquare s x r)) :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hv'
  exact (hu.sub hv₂).integrable_sq

lemma nineMass_combine {S : Set NinePoint} {u v w : NinePoint → ℝ}
    (hu : IntegrableOn (fun q => u q ^ 2) S)
    (hv : IntegrableOn (fun q => v q ^ 2) S)
    (hw : IntegrableOn (fun q => w q ^ 2) S)
    (he : ∀ q, w q = u q - v q ∨ w q = u q + v q) :
    nineMass S w ≤ 2 * (nineMass S u + nineMass S v) := by
  have hu' : Integrable (fun q => u q ^ 2) (volume.restrict S) := hu
  have hv' : Integrable (fun q => v q ^ 2) (volume.restrict S) := hv
  unfold nineMass
  rw [← integral_add hu' hv', ← integral_const_mul]
  apply integral_mono hw ((hu'.add hv').const_mul (2 : ℝ))
  intro q
  simp only [Pi.add_apply]
  rcases he q with h | h
  · rw [h]
    nlinarith only [sq_nonneg (u q + v q)]
  · rw [h]
    nlinarith only [sq_nonneg (u q - v q)]

lemma nineMass_upper {s x r M : ℝ} {u : NinePoint → ℝ}
    (hr : 0 ≤ r) (hu : IntegrableOn (fun q => u q ^ 2) (nineSquare s x r))
    (h : ∀ q ∈ nineSquare s x r, u q ^ 2 ≤ M) :
    nineMass (nineSquare s x r) u ≤ M * r ^ 2 := by
  rw [← nineSquare_const s x r M hr]
  apply integral_mono_ae hu (nineSquare_integrable continuous_const s x r)
  filter_upwards [ae_restrict_mem (nineSquare_meas s x r)] with q hq
  exact h q hq

lemma nineMass_lower {s x r M : ℝ} {u : NinePoint → ℝ}
    (hr : 0 ≤ r) (hu : IntegrableOn (fun q => u q ^ 2) (nineSquare s x r))
    (h : ∀ q ∈ nineSquare s x r, M ≤ u q ^ 2) :
    M * r ^ 2 ≤ nineMass (nineSquare s x r) u := by
  rw [← nineSquare_const s x r M hr]
  apply integral_mono_ae (nineSquare_integrable continuous_const s x r) hu
  filter_upwards [ae_restrict_mem (nineSquare_meas s x r)] with q hq
  exact h q hq

/- Two opposite subsquares control an affine function on the whole square. -/

lemma nineLine_small_point {s x r s' x' M : ℝ} {k : Fin 2} {a b : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hsub : nineSquare s' x' (r / 4) ⊆ nineSquare s x r)
    (h : nineMass (nineSquare s x r) (nineLine k a b) ≤ M ^ 2 * r ^ 2)
    {N : ℝ} (hN : 4 * M < N) :
    ∃ q ∈ nineSquare s' x' (r / 4), |nineLine k a b q| < N := by
  have hi := nineSquare_integrable ((nineLine_cont k a b).pow 2) s x r
  by_contra! hn
  have hl : N ^ 2 * (r / 4) ^ 2 ≤
      nineMass (nineSquare s' x' (r / 4)) (nineLine k a b) := by
    apply nineMass_lower (by positivity) (hi.mono_set hsub)
    intro q hq
    have hq' := hn q hq
    have hN' : 0 ≤ N := by linarith
    nlinarith only [sq_abs (nineLine k a b q),
      mul_nonneg (sub_nonneg.mpr hq') (add_nonneg (abs_nonneg (nineLine k a b q)) hN')]
  have hu := hl.trans ((nineMass_mono hsub hi).trans h)
  have hpos : 0 < (N - 4 * M) * (N + 4 * M) := by
    apply mul_pos <;> linarith
  have hp := mul_pos hpos (sq_pos_of_pos hr)
  nlinarith only [hu, hp]

lemma nineLine_bound {s x r M : ℝ} {k : Fin 2} {a b : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (h : nineMass (nineSquare s x r) (nineLine k a b) ≤ M ^ 2 * r ^ 2) :
    ∀ q ∈ nineSquare s x r, |nineLine k a b q| ≤ 20 * M := by
  intro q hq
  by_contra! hbad
  have hN : 4 * M < |nineLine k a b q| / 5 := by linarith
  have hsub₁ : nineSquare (s - 3 * r / 4) x (r / 4) ⊆ nineSquare s x r := by
    rintro y ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨hc, by linarith⟩⟩
  have hsub₂ : nineSquare s (x + 3 * r / 4) (r / 4) ⊆ nineSquare s x r := by
    rintro y ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact ⟨⟨by linarith, hb⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨y, hy, hy'⟩ := nineLine_small_point hr hM hsub₁ h hN
  obtain ⟨z, hz, hz'⟩ := nineLine_small_point hr hM hsub₂ h hN
  rcases hq with ⟨⟨hqt, hqt'⟩, ⟨hqx, hqx'⟩⟩
  rcases hy with ⟨⟨hyt, hyt'⟩, ⟨hyx, hyx'⟩⟩
  rcases hz with ⟨⟨hzt, hzt'⟩, ⟨hzx, hzx'⟩⟩
  have hdist : |nineAxis k q - nineAxis k y| ≤
      2 * |nineAxis k z - nineAxis k y| := by
    by_cases hk : k = 0
    · simp only [nineAxis, if_pos hk]
      rw [abs_le]
      constructor <;> linarith [le_abs_self (z.1 - y.1)]
    · simp only [nineAxis, if_neg hk]
      rw [abs_le]
      constructor <;> linarith [le_abs_self (z.2 - y.2)]
  have hdiff (w : NinePoint) :
      |nineLine k a b w - nineLine k a b y| =
        |b| * |nineAxis k w - nineAxis k y| := by
    rw [← abs_mul]
    congr 1
    unfold nineLine
    ring
  have hcomp : |nineLine k a b q - nineLine k a b y| ≤
      2 * |nineLine k a b z - nineLine k a b y| := by
    rw [hdiff, hdiff]
    nlinarith only [mul_le_mul_of_nonneg_left hdist (abs_nonneg b)]
  have ht₁ : |nineLine k a b q| ≤
      |nineLine k a b q - nineLine k a b y| + |nineLine k a b y| := by
    simpa using abs_sub_le (nineLine k a b q) (nineLine k a b y) 0
  have ht₂ : |nineLine k a b z - nineLine k a b y| ≤
      |nineLine k a b z| + |nineLine k a b y| := by
    simpa using abs_sub_le (nineLine k a b z) 0 (nineLine k a b y)
  linarith

/- The nine distributional derivatives. -/

def NineControl (S : Set NinePoint) (u : Fin 5 → NinePoint → ℝ) (D : ℝ) : Prop :=
  ∃ g : Fin 9 → Fin 3 → NinePoint → ℝ,
    (∀ j i, MemLp (g j i) 2 (volume.restrict S)) ∧
    (∀ j i, nineMass S (g j i) ≤ D) ∧
    WeakSum S (u 0) (fun _ => 0) 0 0 (g 0) ∧
    WeakSum S (u 1) (fun _ => 0) 1 0 (g 1) ∧
    WeakSum S (u 1) (u 0) 0 1 (g 2) ∧
    WeakSum S (u 2) (fun _ => 0) 0 0 (g 3) ∧
    WeakSum S (u 2) (fun _ => 0) 1 0 (g 4) ∧
    WeakSum S (u 3) (fun _ => 0) 0 0 (g 5) ∧
    WeakSum S (u 3) (fun _ => 0) 1 0 (g 6) ∧
    WeakSum S (u 4) (fun _ => 0) 0 0 (g 7) ∧
    WeakSum S (u 4) (fun _ => 0) 1 0 (g 8)

lemma nineKorn :
    ∃ K > (0 : ℝ), ∀ (s x r D : ℝ), 1 ≤ r → 0 ≤ D →
      ∀ u : Fin 5 → NinePoint → ℝ,
        (∀ i, MemLp (u i) 2 (volume.restrict (nineSquare s x r))) →
        NineControl (nineSquare s x r) u D →
        ∀ i, ∃ a b : ℝ,
          nineMass (nineSquare s x r)
            (fun q => u i q - nineLine (nineDirection i) a b q) ≤ K * r ^ 2 * D := by
  obtain ⟨C, hC, hK⟩ := korn_square
  refine ⟨9 * C, by positivity, ?_⟩
  intro s x r D hr hD u hu hcontrol
  let S := nineSquare s x r
  obtain ⟨g, hg, hgD, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hcontrol
  have hk := hK (s - r) x r hr
  rw [sub_add_cancel] at hk
  obtain ⟨hscalar, hpair⟩ := hk
  have sum₂ (j l : Fin 9) :
      (∑ n : Fin 3, (nineMass S (g j n) + nineMass S (g l n))) ≤ 9 * D := by
    calc
      _ ≤ ∑ _n : Fin 3, (3 * D) := by
        apply Finset.sum_le_sum
        intro n _
        have hj : nineMass S (g j n) ≤ D := hgD j n
        have hl : nineMass S (g l n) ≤ D := hgD l n
        linarith
      _ = _ := by simp; ring
  have sum₃ (j l m : Fin 9) :
      (∑ n : Fin 3, (nineMass S (g j n) + nineMass S (g l n) +
        nineMass S (g m n))) ≤ 9 * D := by
    calc
      _ ≤ ∑ _n : Fin 3, (3 * D) := by
        apply Finset.sum_le_sum
        intro n _
        have hj : nineMass S (g j n) ≤ D := hgD j n
        have hl : nineMass S (g l n) ≤ D := hgD l n
        have hm : nineMass S (g m n) ≤ D := hgD m n
        linarith
      _ = _ := by simp; ring
  have scalar (i : Fin 5) (j l : Fin 9)
      (hj : WeakSum S (u i) (fun _ => 0) 0 0 (g j))
      (hl : WeakSum S (u i) (fun _ => 0) 1 0 (g l)) :
      ∃ a b : ℝ, nineMass S (fun q => u i q - nineLine (nineDirection i) a b q) ≤
        9 * C * r ^ 2 * D := by
    obtain ⟨a, ha⟩ := hscalar (u i) (g j) (g l) (hu i) (hg j) (hg l) hj hl
    have ht : nineMass S (fun q => u i q - a) ≤
        C * r ^ 2 * (∑ n : Fin 3, (nineMass S (g j n) + nineMass S (g l n))) := ha
    refine ⟨a, 0, ?_⟩
    simp only [nineLine, zero_mul, add_zero]
    calc
      _ ≤ _ := ht
      _ ≤ C * r ^ 2 * (9 * D) :=
        mul_le_mul_of_nonneg_left (sum₂ j l) (by positivity)
      _ = _ := by ring
  obtain ⟨a, b, k, hab⟩ := hpair (u 0) (u 1) (g 0) (g 1) (g 2)
    (hu 0) (hu 1) (hg 0) (hg 1) (hg 2) h₀ h₁ h₂
  let F : NinePoint → ℝ := fun q => u 0 q - (a + k * q.2)
  let G : NinePoint → ℝ := fun q => u 1 q - (b - k * q.1)
  have hFi : Integrable (fun q => F q ^ 2) (volume.restrict S) := by
    exact nineError_int (hu 0) (v := fun q => a + k * q.2) (by fun_prop)
  have hGi : Integrable (fun q => G q ^ 2) (volume.restrict S) := by
    exact nineError_int (hu 1) (v := fun q => b - k * q.1) (by fun_prop)
  have hpair' : nineMass S F + nineMass S G ≤ 9 * C * r ^ 2 * D := by
    calc
      _ = ∫ q in S, (F q ^ 2 + G q ^ 2) := (integral_add hFi hGi).symm
      _ ≤ C * r ^ 2 * (∑ n : Fin 3, (nineMass S (g 0 n) +
          nineMass S (g 1 n) + nineMass S (g 2 n))) := hab
      _ ≤ C * r ^ 2 * (9 * D) :=
        mul_le_mul_of_nonneg_left (sum₃ 0 1 2) (by positivity)
      _ = _ := by ring
  intro i
  fin_cases i
  · refine ⟨a, k, ?_⟩
    have hF : nineMass S F ≤ 9 * C * r ^ 2 * D := by
      linarith only [hpair', nineMass_nonneg S G]
    simpa [F, S, nineLine, nineDirection, nineAxis] using hF
  · refine ⟨b, -k, ?_⟩
    have hG : nineMass S G ≤ 9 * C * r ^ 2 * D := by
      linarith only [hpair', nineMass_nonneg S F]
    simpa [G, S, nineLine, nineDirection, nineAxis, sub_eq_add_neg] using hG
  · exact scalar 2 3 4 h₃ h₄
  · exact scalar 3 5 6 h₅ h₆
  · exact scalar 4 7 8 h₇ h₈

/- Comparison of the approximating affine functions on successive scales. -/

lemma nineTopLine {s x r L E T : ℝ} {u : NinePoint → ℝ}
    {k : Fin 2} {a b : ℝ}
    (hr : 1 ≤ r) (hrL : r ≤ L) (hLr : L < 4 * r)
    (hT : 0 ≤ T) (hE : E ^ 2 * L ≤ T ^ 2)
    (hu : MemLp u 2 (volume.restrict (nineSquare s x r)))
    (hu' : nineMass (nineSquare s x r) u ≤ T ^ 2 * L * r)
    (ha : nineMass (nineSquare s x r) (fun q => u q - nineLine k a b q) ≤
      E ^ 2 * r ^ 3) :
    ∀ q ∈ nineSquare s x r, |nineLine k a b q| ≤ 80 * T := by
  have hr' : 0 < r := by linarith
  have hi := nineError_int hu (nineLine_cont k a b)
  have hl := nineSquare_integrable ((nineLine_cont k a b).pow 2) s x r
  have hmass := nineMass_combine (u := u)
    (v := fun q => u q - nineLine k a b q) (w := nineLine k a b)
    hu.integrable_sq hi hl (fun q => Or.inl (by ring))
  have h₁ : T ^ 2 * L * r ≤ 4 * T ^ 2 * r ^ 2 := by
    calc
      _ ≤ T ^ 2 * (4 * r) * r := by gcongr
      _ = _ := by ring
  have h₂ : E ^ 2 * r ^ 3 ≤ T ^ 2 * r ^ 2 := by
    have hEr : E ^ 2 * r ≤ T ^ 2 :=
      (mul_le_mul_of_nonneg_left hrL (sq_nonneg E)).trans hE
    calc
      _ = (E ^ 2 * r) * r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hEr (sq_nonneg r)
  have hline : nineMass (nineSquare s x r) (nineLine k a b) ≤
      (4 * T) ^ 2 * r ^ 2 := by
    nlinarith only [hmass, hu', ha, h₁, h₂, mul_nonneg (sq_nonneg T) (sq_nonneg r)]
  intro q hq
  have ht := nineLine_bound hr' (show 0 ≤ 4 * T by positivity) hline q hq
  linarith

lemma nineSuccessiveLines {s x r E : ℝ} {u : NinePoint → ℝ}
    {k : Fin 2} {a b a' b' : ℝ}
    (hr : 1 ≤ r) (hE : 0 ≤ E)
    (hu : MemLp u 2 (volume.restrict (nineSquare s x r)))
    (hu' : MemLp u 2 (volume.restrict (nineSquare s x (4 * r))))
    (ha : nineMass (nineSquare s x r) (fun q => u q - nineLine k a b q) ≤
      E ^ 2 * r ^ 3)
    (ha' : nineMass (nineSquare s x (4 * r)) (fun q => u q - nineLine k a' b' q) ≤
      E ^ 2 * (4 * r) ^ 3) :
    ∀ q ∈ nineSquare s x r,
      |nineLine k a' b' q - nineLine k a b q| ≤ 240 * E * Real.sqrt r := by
  have hr' : 0 < r := by linarith
  have hsub : nineSquare s x r ⊆ nineSquare s x (4 * r) :=
    nineSquare_mono (by linarith)
  have hi := nineError_int hu (nineLine_cont k a b)
  have hi' := nineError_int hu' (nineLine_cont k a' b')
  have hsmall := (nineMass_mono hsub hi').trans ha'
  have hl := nineSquare_integrable ((nineLine_cont k (a' - a) (b' - b)).pow 2) s x r
  have hmass := nineMass_combine
    (u := fun q => u q - nineLine k a b q)
    (v := fun q => u q - nineLine k a' b' q)
    (w := nineLine k (a' - a) (b' - b))
    hi (hi'.mono_set hsub) hl (by
      intro q
      left
      unfold nineLine
      ring)
  have hline : nineMass (nineSquare s x r) (nineLine k (a' - a) (b' - b)) ≤
      (12 * (E * Real.sqrt r)) ^ 2 * r ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr'.le]
    have hnn : 0 ≤ E ^ 2 * r ^ 3 := by positivity
    nlinarith only [hmass, ha, hsmall, hnn]
  intro q hq
  have ht := nineLine_bound hr' (show 0 ≤ 12 * (E * Real.sqrt r) by positivity)
    hline q hq
  have he : nineLine k a' b' q - nineLine k a b q =
      nineLine k (a' - a) (b' - b) q := by
    unfold nineLine
    ring
  rw [he]
  linarith

lemma nineScaleComparison {s x L E T : ℝ} {u : NinePoint → ℝ} {k : Fin 2}
    (hL : 1 ≤ L) (hE : 0 ≤ E) (hT : 0 ≤ T) (hET : E ^ 2 * L ≤ T ^ 2)
    (hu : ∀ r ∈ Icc 1 L, MemLp u 2 (volume.restrict (nineSquare s x r)))
    (hu' : ∀ r ∈ Icc 1 L, nineMass (nineSquare s x r) u ≤ T ^ 2 * L * r)
    (herr : ∀ r ∈ Icc 1 L, ∃ a b : ℝ,
      nineMass (nineSquare s x r) (fun q => u q - nineLine k a b q) ≤ E ^ 2 * r ^ 3) :
    nineMass (nineSquare s x 1) u ≤ 210000 * T ^ 2 := by
  have hscale (n : ℕ) : ∀ r ∈ Icc 1 L, L < 4 ^ n * r →
      ∃ a b : ℝ,
        nineMass (nineSquare s x r) (fun q => u q - nineLine k a b q) ≤ E ^ 2 * r ^ 3 ∧
        ∀ q ∈ nineSquare s x 1,
          |nineLine k a b q| + 240 * E * Real.sqrt r ≤ 320 * T := by
    induction n with
    | zero =>
      intro r hr hn
      rw [pow_zero, one_mul] at hn
      exact (not_lt_of_ge hr.2 hn).elim
    | succ n ih =>
      intro r hr hn
      obtain ⟨a, b, hab⟩ := herr r hr
      refine ⟨a, b, hab, ?_⟩
      have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
      have hs : E * Real.sqrt r ≤ T := by
        have hs' : (E * Real.sqrt r) ^ 2 ≤ T ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr'.le]
          exact (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg E)).trans hET
        exact le_of_sq_le_sq hs' hT
      by_cases htop : L < 4 * r
      · intro q hq
        have ht := nineTopLine hr.1 hr.2 htop hT hET (hu r hr) (hu' r hr) hab q
          (nineSquare_mono hr.1 hq)
        linarith
      · have hr₄ : 4 * r ∈ Icc 1 L := ⟨by linarith [hr.1], le_of_not_gt htop⟩
        have hn' : L < 4 ^ n * (4 * r) := by
          rw [pow_succ, mul_assoc] at hn
          exact hn
        obtain ⟨a', b', hab', hsup⟩ := ih (4 * r) hr₄ hn'
        intro q hq
        have hd := nineSuccessiveLines hr.1 hE (hu r hr) (hu (4 * r) hr₄)
          hab hab' q (nineSquare_mono hr.1 hq)
        have hs' := hsup q hq
        have hsqrt : Real.sqrt (4 * r) = 2 * Real.sqrt r := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
        rw [hsqrt] at hs'
        have ht : |nineLine k a b q| ≤
            |nineLine k a' b' q - nineLine k a b q| + |nineLine k a' b' q| := by
          simpa [abs_sub_comm] using abs_sub_le (nineLine k a b q) (nineLine k a' b' q) 0
        linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (show (1 : ℝ) < 4 by norm_num)
  obtain ⟨a, b, hab, hsup⟩ :=
    hscale n 1 ⟨le_rfl, hL⟩ (by simpa using hn)
  have hu₁ := hu 1 ⟨le_rfl, hL⟩
  have hi := nineError_int hu₁ (nineLine_cont k a b)
  have hl := nineSquare_integrable ((nineLine_cont k a b).pow 2) s x 1
  have hmass := nineMass_combine
    (u := fun q => u q - nineLine k a b q) (v := nineLine k a b) (w := u)
    hi hl hu₁.integrable_sq (fun q => Or.inr (by ring))
  have hline : nineMass (nineSquare s x 1) (nineLine k a b) ≤ (320 * T) ^ 2 := by
    have hbound : ∀ q ∈ nineSquare s x 1, nineLine k a b q ^ 2 ≤ (320 * T) ^ 2 := by
      intro q hq
      have hs := hsup q hq
      rw [Real.sqrt_one] at hs
      have hs' : |nineLine k a b q| ≤ 320 * T := by linarith
      have hsq := mul_le_mul hs' hs' (abs_nonneg _) (by positivity)
      simpa only [← sq, sq_abs] using hsq
    simpa using nineMass_upper (by norm_num : (0 : ℝ) ≤ 1) hl hbound
  have hE' : E ^ 2 ≤ T ^ 2 := by
    calc
      _ = E ^ 2 * 1 := (mul_one _).symm
      _ ≤ E ^ 2 * L := mul_le_mul_of_nonneg_left hL (sq_nonneg E)
      _ ≤ _ := hET
  rw [one_pow, mul_one] at hab
  nlinarith only [hmass, hline, hab, hE', sq_nonneg T]

/- The entropy and the bounds on the velocity ball. -/

lemma nineEntropy {p ρ θ α P h : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hα : α ∈ Icc (0 : ℝ) 1)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : InClass p α ρ θ P h (Ici 0) f f₀) (t : ℝ) (ht : 0 ≤ t) :
    mirrorEnt (f t) (eqGas ρ 0 θ) ≤ ENNReal.ofReal h := by
  have hs : IsWallSolution p α ρ θ (Icc 0 t) f f₀ := by
    refine ⟨hf.sol.meas, ?_, ?_, hf.sol.init, ?_, ?_⟩
    · intro r hr z
      exact hf.sol.nonneg r hr.1 z
    · intro T hT
      exact hf.sol.bounded T hT.1
    · filter_upwards [hf.sol.mild] with z hz
      intro a ha b hb
      exact hz a ha.1 b hb.1
    · filter_upwards [hf.sol.wall] with r hr
      intro hrt
      exact hr hrt.1
  have he := wall_entropy hp hρ hθ hα hs (a := 0) (t := t) le_rfl ht le_rfl
  have hi : mirrorEnt (f 0) (eqGas ρ 0 θ) = mirrorEnt f₀ (eqGas ρ 0 θ) := by
    unfold mirrorEnt
    apply lintegral_congr_ae
    filter_upwards [hf.sol.init] with z hz
    rw [hz]
  rw [hi] at he
  calc
    _ ≤ mirrorEnt (f t) (eqGas ρ 0 θ) + wallProd f 0 t := by
      simpa only [add_zero] using
        add_le_add (le_refl (mirrorEnt (f t) (eqGas ρ 0 θ)))
          (show (0 : ℝ≥0∞) ≤ wallProd f 0 t from bot_le)
    _ ≤ _ := he.trans hf.ent

lemma nineMaxwellianLower {ρ θ R : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hR : 1 ≤ R) :
    ∃ m > (0 : ℝ), ∀ v : Vec3, ‖v‖ < R → m ≤ maxwellian ρ 0 θ v := by
  let m := ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) *
    Real.exp (-R ^ 2 / (2 * θ))
  have hm : 0 < m := by
    unfold m
    positivity
  refine ⟨m, hm, ?_⟩
  intro v hv
  unfold m maxwellian
  rw [sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn := norm_nonneg v
  nlinarith

lemma nineLogBound {a m : ℝ} (hm : 0 < m) (ha : |a - m| ≤ m / 2) :
    m / 2 ≤ a ∧ a ≤ 2 * m ∧ |Real.log (a / m)| ≤ 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have ha₀ : 0 < a := by linarith
  have hratio : 0 < a / m := div_pos ha₀ hm
  have hratio' : a / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
  have hinv : (a / m)⁻¹ ≤ 2 := by
    rw [inv_div]
    exact (div_le_iff₀ ha₀).mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr hratio)
  rw [Real.log_inv] at hlog'
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma nineSmallNorm {p ρ θ R : ℝ} (hp : 6 < p) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ F : Phase → ℝ,
      mirrorNorm p (fun z => F z - eqGas ρ 0 θ z) ≤ ENNReal.ofReal ε →
      ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
        ang z.2 ^ p * |F z - eqGas ρ 0 θ z| ≤ 1 ∧
        (‖z.2‖ < R → eqGas ρ 0 θ z / 2 ≤ F z ∧ F z ≤ 2 * eqGas ρ 0 θ z ∧
          |Real.log (F z / eqGas ρ 0 θ z)| ≤ 1) := by
  obtain ⟨m, hm, hmin⟩ := nineMaxwellianLower hρ hθ hR
  let ε := min (1 / 2 : ℝ) (m / 2)
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε, ⟨hε, hε₁⟩, ?_⟩
  intro F hF
  have hae : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror),
      ENNReal.ofReal (ang z.2 ^ p * |F z - eqGas ρ 0 θ z|) ≤
        mirrorNorm p (fun z => F z - eqGas ρ 0 θ z) := by
    unfold mirrorNorm
    exact ae_le_essSup ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [hae] with z hz
  have hle : ENNReal.ofReal (ang z.2 ^ p * |F z - eqGas ρ 0 θ z|) ≤
      ENNReal.ofReal ε := hz.trans hF
  have hang : 1 ≤ ang z.2 ^ p :=
    Real.one_le_rpow (one_le_ang z.2) (by linarith)
  have hnn : 0 ≤ ang z.2 ^ p * |F z - eqGas ρ 0 θ z| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal hε.le] at hreal
  refine ⟨hreal.trans hε₁.le, ?_⟩
  intro hv
  apply nineLogBound (maxwellian_pos hρ hθ 0 z.2)
  calc
    |F z - eqGas ρ 0 θ z| ≤ ang z.2 ^ p * |F z - eqGas ρ 0 θ z| :=
      le_mul_of_one_le_left (abs_nonneg _) hang
    _ ≤ ε := hreal
    _ ≤ m / 2 := min_le_right _ _
    _ ≤ eqGas ρ 0 θ z / 2 := by
      exact div_le_div_of_nonneg_right (hmin z.2 hv) (by norm_num)

end DiffusionWaves
