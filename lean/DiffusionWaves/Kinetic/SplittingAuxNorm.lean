-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Kinetic.SplittingAuxTail

public import DiffusionWaves.Kinetic.SplittingAuxDuh

import Mathlib.Tactic

@[expose] public section

/-! # Two norms with a weight in time -/

namespace DiffusionWaves.SplitAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- An operator in the velocity, applied at every `(t, x)`. -/
noncomputable def lft (T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞) (G : STV → ℝ≥0∞) (z : STV) : ℝ≥0∞ := T (fun w => G (z.1, z.2.1, w)) z.2.2

/-- The convolution in `x`. -/
noncomputable def cnv (ψ : ℝ → ℝ≥0∞) (G : STV → ℝ≥0∞) (z : STV) : ℝ≥0∞ := ∫⁻ y, ψ y * G (z.1, z.2.1 - y, z.2.2)

lemma slice_G {G : STV → ℝ≥0∞} (hG : Measurable G) (t x : ℝ) : Measurable fun w : Vec3 => G (t, x, w) :=
  hG.comp (by fun_prop)

lemma lft_kop_meas {k : Vec3 → Vec3 → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {G : STV → ℝ≥0∞} (hG : Measurable G) :
    Measurable (lft (kop k) G) := by
  have h1 : Measurable fun q : STV × Vec3 => k q.1.2.2 q.2 := hk.comp (by fun_prop : Measurable fun q : STV × Vec3 => (q.1.2.2, q.2))
  have h2 : Measurable fun q : STV × Vec3 => G (q.1.1, q.1.2.1, q.2) := hG.comp (by fun_prop)
  exact Measurable.lintegral_prod_right' (h1.mul h2)

lemma cnv_meas {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {G : STV → ℝ≥0∞} (hG : Measurable G) : Measurable (cnv ψ G) := by
  have h2 : Measurable fun q : STV × ℝ => G (q.1.1, q.1.2.1 - q.2, q.1.2.2) := hG.comp (by fun_prop)
  exact Measurable.lintegral_prod_right' ((hψ.comp measurable_snd).mul h2)

lemma lft_QE_meas {F G : STV → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    Measurable fun z : STV => QE (fun w => F (z.1, z.2.1, w)) (fun w => G (z.1, z.2.1, w)) z.2.2 := by
  have hv : Measurable fun q : (STV × Vec3) × Sphere2 => vPost q.1.1.2.2 q.1.2 q.2.1 := by unfold vPost; fun_prop
  have hw : Measurable fun q : (STV × Vec3) × Sphere2 => wPost q.1.1.2.2 q.1.2 q.2.1 := by unfold wPost; fun_prop
  have h1 : Measurable fun q : (STV × Vec3) × Sphere2 => F (q.1.1.1, q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) :=
    hF.comp (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ((q.1.1.1, q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : STV))
  have h2 : Measurable fun q : (STV × Vec3) × Sphere2 => G (q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) :=
    hG.comp (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ((q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : STV))
  have h3 : Measurable fun q : (STV × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1.2.2 - q.1.2‖ *
      (F (q.1.1.1, q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) * G (q.1.1.1, q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1)) :=
    (by fun_prop : Measurable fun q : (STV × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1.2.2 - q.1.2‖).mul (h1.mul h2)
  have h4 : Measurable fun q : STV × Vec3 => ∫⁻ σ : Sphere2, ENNReal.ofReal ‖q.1.2.2 - q.2‖ *
      (F (q.1.1, q.1.2.1, vPost q.1.2.2 q.2 σ.1) * G (q.1.1, q.1.2.1, wPost q.1.2.2 q.2 σ.1)) ∂sphereProb := Measurable.lintegral_prod_right' h3
  exact Measurable.lintegral_prod_right' h4

lemma lft_nE_meas {G : STV → ℝ≥0∞} (hG : Measurable G) : Measurable (lft nE G) := by
  have h2 : Measurable fun q : STV × Vec3 => G (q.1.1, q.1.2.1, q.2) := hG.comp (by fun_prop)
  have h3 : Measurable fun q : STV × Vec3 => ENNReal.ofReal ‖q.1.2.2 - q.2‖ * G (q.1.1, q.1.2.1, q.2) :=
    (by fun_prop : Measurable fun q : STV × Vec3 => ENNReal.ofReal ‖q.1.2.2 - q.2‖).mul h2
  exact Measurable.lintegral_prod_right' h3

lemma lft_QT_meas (p : ℝ) {G : STV → ℝ≥0∞} (hG : Measurable G) : Measurable (lft (QT p) G) := by
  have hw := wE_meas p
  have h1 := lft_QE_meas (F := fun z => wE p z.2.2) (hw.comp (by fun_prop)) hG
  have h2 : Measurable fun z : STV => nE (wE p) z.2.2 := (nE_meas hw).comp (by fun_prop)
  have h3 : Measurable fun z : STV => wE p z.2.2 := hw.comp (by fun_prop)
  exact (h1.const_mul 2).add ((hG.mul h2).add (h3.mul (lft_nE_meas hG)))

/-- What the proofs use of the two pairs of norms. -/
structure NP (p a b γ : ℝ) (N N' : (STV → ℝ≥0∞) → ℝ≥0∞) : Prop where
  mono : ∀ {F G : STV → ℝ≥0∞}, (∀ z : STV, z.1 ∈ Ico a b → F z ≤ G z) → N F ≤ N G
  mono' : ∀ {F G : STV → ℝ≥0∞}, (∀ z : STV, z.1 ∈ Ico a b → F z ≤ G z) → N' F ≤ N' G
  add : ∀ {F G : STV → ℝ≥0∞}, Measurable F → Measurable G → N (fun z => F z + G z) ≤ N F + N G
  add' : ∀ {F G : STV → ℝ≥0∞}, Measurable F → Measurable G → N' (fun z => F z + G z) ≤ N' F + N' G
  smul : ∀ {c : ℝ≥0∞} {F : STV → ℝ≥0∞}, c ≠ ⊤ → N (fun z => c * F z) ≤ c * N F
  smul' : ∀ {c : ℝ≥0∞} {F : STV → ℝ≥0∞}, c ≠ ⊤ → N' (fun z => c * F z) ≤ c * N' F
  duh : ∀ {θ : Vec3 → ℝ → ℝ≥0∞}, Measurable (Function.uncurry θ) → ∀ {c : ℝ≥0∞}, c ≠ ⊤ →
    (∀ v, (∫⁻ s in Ici (0 : ℝ), θ v s * ENNReal.ofReal (Real.exp (γ * s))) ≤ c * ENNReal.ofReal (nuM v)⁻¹) →
    ∀ {q : STV → ℝ≥0∞}, Measurable q → N (duK θ a q) ≤ c * N' q
  schur : ∀ {k : Vec3 → Vec3 → ℝ≥0∞}, Measurable (Function.uncurry k) → ∀ {r c s : ℝ}, 0 ≤ r → 0 ≤ c → 0 < s → r ≤ s → r * c ≤ s ^ 2 →
    (∀ v, kop k (wE p) v ≤ ENNReal.ofReal (r * (nuM v * wt p v))) →
    (∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, ENNReal.ofReal (ang v ^ 2) * kop k G v) ≤
      ENNReal.ofReal c * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ 2) * G w) →
    ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (kop k) G) ≤ ENNReal.ofReal s * N G
  conv : ∀ {ψ : ℝ → ℝ≥0∞}, Measurable ψ → (∫⁻ y, ψ y) ≠ ⊤ → ∀ {G : STV → ℝ≥0∞}, Measurable G → N (cnv ψ G) ≤ (∫⁻ y, ψ y) * N G
  conv' : ∀ {ψ : ℝ → ℝ≥0∞}, Measurable ψ → (∫⁻ y, ψ y) ≠ ⊤ → ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (cnv ψ G) ≤ (∫⁻ y, ψ y) * N' G
  tail : ∀ {C : ℝ}, 0 < C → (∀ v, QT p (wE p) v ≤ ENNReal.ofReal (C * (nuM v * wt p v))) →
    (∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2)) * QT p G v ^ 2) ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ w, ENNReal.ofReal (nuM w * ang w ^ (p + 2)) * G w ^ 2) →
    ∀ {G : STV → ℝ≥0∞}, Measurable G → N' (lft (QT p) G) ≤ ENNReal.ofReal C * N G

/-! ### The norm of the supremum -/

/-- `sup e^{γ (t - a)} σ(v) H(t, x, v)`. -/
noncomputable def Ninf (a b γ : ℝ) (σ : Vec3 → ℝ≥0∞) (H : STV → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ z : STV, ⨆ _ : z.1 ∈ Ico a b, ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (σ z.2.2 * H z)

lemma Ninf_le {a b γ : ℝ} {σ : Vec3 → ℝ≥0∞} {H : STV → ℝ≥0∞} {A : ℝ≥0∞}
    (h : ∀ z : STV, z.1 ∈ Ico a b → ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (σ z.2.2 * H z) ≤ A) : Ninf a b γ σ H ≤ A :=
  iSup_le fun z => iSup_le fun hz => h z hz

lemma le_Ninf {a b γ : ℝ} {σ : Vec3 → ℝ≥0∞} {H : STV → ℝ≥0∞} {z : STV} (hz : z.1 ∈ Ico a b) :
    ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (σ z.2.2 * H z) ≤ Ninf a b γ σ H :=
  le_iSup_of_le z (le_iSup_of_le hz le_rfl)

/-- The weights of the supremum. -/
noncomputable def sg (p : ℝ) (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal (ang v ^ p)

noncomputable def sg' (p : ℝ) (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ p)

lemma sg_ne_top (p : ℝ) (v : Vec3) : sg p v ≠ ⊤ := ENNReal.ofReal_ne_top

lemma sg'_ne_top (p : ℝ) (v : Vec3) : sg' p v ≠ ⊤ := ENNReal.ofReal_ne_top

lemma sg_eq (p : ℝ) (v : Vec3) : sg p v = ENNReal.ofReal (nuM v) * sg' p v := by
  unfold sg sg'
  have := nuM_pos v
  rw [← ENNReal.ofReal_mul this.le, ← mul_assoc, mul_inv_cancel₀ this.ne', one_mul]

lemma sg_wE (p : ℝ) (v : Vec3) : wE p v * sg p v = 1 := by
  unfold sg wE
  rw [← ENNReal.ofReal_mul (wt_pos p v).le, mul_comm, wt_cancel, ENNReal.ofReal_one]

lemma exp_split (γ a r t : ℝ) : ENNReal.ofReal (Real.exp (γ * (t - a))) =
    ENNReal.ofReal (Real.exp (γ * (t - r))) * ENNReal.ofReal (Real.exp (γ * (r - a))) := by
  rw [ofReal_exp_mul]; congr 2; ring

lemma Ninf_kop {p a b γ r : ℝ} (hr : 0 < r) {T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞} (hmono : ∀ {F G : Vec3 → ℝ≥0∞}, (∀ w, F w ≤ G w) → ∀ v, T F v ≤ T G v)
    (hc : ∀ {c : ℝ≥0∞}, c ≠ ⊤ → ∀ (G : Vec3 → ℝ≥0∞) (v : Vec3), T (fun w => c * G w) v = c * T G v)
    (hrow : ∀ v, T (wE p) v ≤ ENNReal.ofReal (r * (nuM v * wt p v))) (G : STV → ℝ≥0∞) :
    Ninf a b γ (sg' p) (lft T G) ≤ ENNReal.ofReal r * Ninf a b γ (sg p) G := by
  by_cases htop : Ninf a b γ (sg p) G = ⊤
  · rw [htop, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hr)]; exact le_top
  set A := Ninf a b γ (sg p) G with hA
  refine Ninf_le fun z hz => ?_
  set e := ENNReal.ofReal (Real.exp (γ * (z.1 - a))) with he
  have hG : ∀ w, e * G (z.1, z.2.1, w) ≤ A * wE p w := fun w => by
    have h := le_Ninf (γ := γ) (σ := sg p) (H := G) (z := (z.1, z.2.1, w)) hz
    calc e * G (z.1, z.2.1, w) = (e * (sg p w * G (z.1, z.2.1, w))) * wE p w := by
          rw [show (e * (sg p w * G (z.1, z.2.1, w))) * wE p w = e * G (z.1, z.2.1, w) * (wE p w * sg p w) by ring, sg_wE, mul_one]
      _ ≤ _ := mul_le_mul_left h _
  have h1 : e * lft T G z ≤ A * T (wE p) z.2.2 := by
    unfold lft
    rw [← hc ENNReal.ofReal_ne_top, ← hc htop]
    exact hmono hG _
  have hn := nuM_pos z.2.2
  calc e * (sg' p z.2.2 * lft T G z) = sg' p z.2.2 * (e * lft T G z) := by ring
    _ ≤ sg' p z.2.2 * (A * ENNReal.ofReal (r * (nuM z.2.2 * wt p z.2.2))) := by
        exact mul_le_mul_right (h1.trans (mul_le_mul_right (hrow _) _)) _
    _ = (sg' p z.2.2 * ENNReal.ofReal (r * (nuM z.2.2 * wt p z.2.2))) * A := by ring
    _ = _ := by
        congr 1
        unfold sg'
        have ha := ang_pos z.2.2
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc (nuM z.2.2)⁻¹ * ang z.2.2 ^ p * (r * (nuM z.2.2 * wt p z.2.2)) =
              ((nuM z.2.2)⁻¹ * nuM z.2.2) * (ang z.2.2 ^ p * wt p z.2.2) * r := by ring
          _ = r := by rw [inv_mul_cancel₀ hn.ne', wt_cancel, one_mul, one_mul]

lemma kop_const {k : Vec3 → Vec3 → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (G : Vec3 → ℝ≥0∞) (v : Vec3) :
    kop k (fun w => c * G w) v = c * kop k G v := by
  unfold kop
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun w => by ring

/-- The first pair of norms: weighted suprema. -/
theorem np_sup (p a b γ : ℝ) : NP p a b γ (Ninf a b γ (sg p)) (Ninf a b γ (sg' p)) where
  mono h := Ninf_le fun z hz => (mul_le_mul_right (mul_le_mul_right (h z hz) _) _).trans (le_Ninf hz)
  mono' h := Ninf_le fun z hz => (mul_le_mul_right (mul_le_mul_right (h z hz) _) _).trans (le_Ninf hz)
  add _ _ := Ninf_le fun z hz => by rw [mul_add, mul_add]; exact add_le_add (le_Ninf hz) (le_Ninf hz)
  add' _ _ := Ninf_le fun z hz => by rw [mul_add, mul_add]; exact add_le_add (le_Ninf hz) (le_Ninf hz)
  smul {c F} _ := Ninf_le fun z hz => by
    calc _ = c * (ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (sg p z.2.2 * F z)) := by ring
      _ ≤ _ := mul_le_mul_right (le_Ninf hz) _
  smul' {c F} _ := Ninf_le fun z hz => by
    calc _ = c * (ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (sg' p z.2.2 * F z)) := by ring
      _ ≤ _ := mul_le_mul_right (le_Ninf hz) _
  duh {θ} hθ {c} hc hm {q} hq := by
    refine Ninf_le fun z hz => ?_
    set A := Ninf a b γ (sg' p) q with hA
    have hθ1 : Measurable fun r : ℝ => θ z.2.2 (z.1 - r) := hθ.comp (by fun_prop : Measurable fun r : ℝ => (z.2.2, z.1 - r))
    have hn := nuM_pos z.2.2
    unfold duK
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sg_ne_top p _))]
    calc _ ≤ ∫⁻ r in Ioc a z.1, (θ z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (γ * (z.1 - r)))) * (ENNReal.ofReal (nuM z.2.2) * A) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          have h := le_Ninf (γ := γ) (σ := sg' p) (H := q) (z := (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)) ⟨hr.1.le, hr.2.trans_lt hz.2⟩
          rw [exp_split γ a r z.1, sg_eq]
          calc _ = (θ z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (γ * (z.1 - r)))) * (ENNReal.ofReal (nuM z.2.2) *
                (ENNReal.ofReal (Real.exp (γ * (r - a))) * (sg' p z.2.2 * q (r, z.2.1 - (z.1 - r) * z.2.2 0, z.2.2)))) := by ring
            _ ≤ _ := mul_le_mul_right (mul_le_mul_right h _) _
      _ = (∫⁻ r in Ioc a z.1, θ z.2.2 (z.1 - r) * ENNReal.ofReal (Real.exp (γ * (z.1 - r)))) * (ENNReal.ofReal (nuM z.2.2) * A) :=
          lintegral_mul_const _ (by fun_prop)
      _ ≤ (c * ENNReal.ofReal (nuM z.2.2)⁻¹) * (ENNReal.ofReal (nuM z.2.2) * A) :=
          mul_le_mul_left ((time_A (g := fun s => θ z.2.2 s * ENNReal.ofReal (Real.exp (γ * s))) a z.1).trans (hm z.2.2)) _
      _ = c * (ENNReal.ofReal (nuM z.2.2)⁻¹ * ENNReal.ofReal (nuM z.2.2)) * A := by ring
      _ = _ := by rw [← ENNReal.ofReal_mul (inv_pos.mpr hn).le, inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one, mul_one]
  schur {k} hk {r c s} hr hc hs hrs hrc hrow hcol {G} hG :=
    Ninf_kop hs (fun h v => kop_mono h v) (fun hc G v => kop_const hc G v)
      (fun v => (hrow v).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrs (mul_pos (nuM_pos v) (wt_pos p v)).le))) G
  conv {ψ} hψ _ {G} hG := by
    refine Ninf_le fun z hz => ?_
    unfold cnv
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sg_ne_top p _)), ← lintegral_mul_const _ hψ]
    refine lintegral_mono fun y => ?_
    calc _ = ψ y * (ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (sg p z.2.2 * G (z.1, z.2.1 - y, z.2.2))) := by ring
      _ ≤ _ := mul_le_mul_right (le_Ninf (z := (z.1, z.2.1 - y, z.2.2)) hz) _
  conv' {ψ} hψ _ {G} hG := by
    refine Ninf_le fun z hz => ?_
    unfold cnv
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sg'_ne_top p _)), ← lintegral_mul_const _ hψ]
    refine lintegral_mono fun y => ?_
    calc _ = ψ y * (ENNReal.ofReal (Real.exp (γ * (z.1 - a))) * (sg' p z.2.2 * G (z.1, z.2.1 - y, z.2.2))) := by ring
      _ ≤ _ := mul_le_mul_right (le_Ninf (z := (z.1, z.2.1 - y, z.2.2)) hz) _
  tail {C} hC hrow _ {G} hG := Ninf_kop hC (fun h v => QT_mono p h v) (fun hc G v => QT_const p hc G v) hrow G

/-! ### The norm in square mean -/

/-- `(∫∫∫ e^{2γ (t - a)} ρ(v) H²)^{1/2}`. -/
noncomputable def N2 (a b γ : ℝ) (ρ : Vec3 → ℝ≥0∞) (H : STV → ℝ≥0∞) : ℝ≥0∞ :=
  (I2 a b fun z => ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * (ρ z.2.2 * H z ^ 2)) ^ (1 / 2 : ℝ)

lemma half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma half_mono {x y : ℝ≥0∞} (h : x ≤ y) : x ^ (1 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)

lemma half_le {x y c : ℝ≥0∞} (h : x ≤ c ^ 2 * y) : x ^ (1 / 2 : ℝ) ≤ c * y ^ (1 / 2 : ℝ) := by
  refine (half_mono h).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half]

lemma I2_const {a b : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) (W : STV → ℝ≥0∞) : I2 a b (fun z => c * W z) = c * I2 a b W := by
  unfold I2
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun t => lintegral_const_mul' _ _ hc

lemma I2_prod {a b : ℝ} {W : STV → ℝ≥0∞} (hW : Measurable W) :
    I2 a b W = ∫⁻ z, W z ∂((volume.restrict (Ico a b)).prod (volume : Measure Phase)) := (lintegral_prod _ hW.aemeasurable).symm

lemma N2_add {a b γ : ℝ} {ρ : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) {F G : STV → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    N2 a b γ ρ (fun z => F z + G z) ≤ N2 a b γ ρ F + N2 a b γ ρ G := by
  let e : STV → ℝ≥0∞ := fun z => (ENNReal.ofReal (Real.exp (2 * γ * (z.1 - a))) * ρ z.2.2) ^ (1 / 2 : ℝ)
  have he : Measurable e := by unfold e; fun_prop
  have h1 : ∀ {H : STV → ℝ≥0∞}, Measurable H → N2 a b γ ρ H =
      (∫⁻ z, (e z * H z) ^ (2 : ℝ) ∂((volume.restrict (Ico a b)).prod (volume : Measure Phase))) ^ (1 / 2 : ℝ) := fun {H} hH => by
    unfold N2
    rw [I2_prod (by fun_prop)]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow, half_sq]
    push_cast
    ring
  rw [h1 hF, h1 hG, h1 (H := fun z => F z + G z) (hF.add hG)]
  have h2 := ENNReal.lintegral_Lp_add_le (μ := (volume.restrict (Ico a b)).prod (volume : Measure Phase)) (p := 2)
    (he.mul hF).aemeasurable (he.mul hG).aemeasurable (by norm_num)
  simp only [Pi.add_apply, Pi.mul_apply] at h2
  simp only [mul_add]
  exact h2

lemma N2_le {a b γ : ℝ} {ρ ρ' : Vec3 → ℝ≥0∞} {F G : STV → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ t ∈ Ico a b, (∫⁻ z : Phase, ρ z.2 * F (t, z) ^ 2) ≤ c ^ 2 * ∫⁻ z : Phase, ρ' z.2 * G (t, z) ^ 2) :
    N2 a b γ ρ F ≤ c * N2 a b γ ρ' G := by
  refine half_le ?_
  rw [← I2_const (ENNReal.pow_ne_top hc)]
  refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
  have hE : ENNReal.ofReal (Real.exp (2 * γ * (t - a))) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc _ = ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * ∫⁻ z : Phase, ρ z.2 * F (t, z) ^ 2 := lintegral_const_mul' _ _ hE
    _ ≤ ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * (c ^ 2 * ∫⁻ z : Phase, ρ' z.2 * G (t, z) ^ 2) := mul_le_mul_right (h t ht) _
    _ = c ^ 2 * (ENNReal.ofReal (Real.exp (2 * γ * (t - a))) * ∫⁻ z : Phase, ρ' z.2 * G (t, z) ^ 2) := by ring
    _ = _ := by rw [← lintegral_const_mul' _ _ hE, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]

/-- Young's inequality for the convolution in `x`. -/
lemma cnv_sq {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {G : STV → ℝ≥0∞} (hG : Measurable G) {ρ : Vec3 → ℝ≥0∞} (hρ : Measurable ρ) (t : ℝ) :
    (∫⁻ z : Phase, ρ z.2 * cnv ψ G (t, z) ^ 2) ≤ (∫⁻ y, ψ y) ^ 2 * ∫⁻ z : Phase, ρ z.2 * G (t, z) ^ 2 := by
  have hGm : Measurable fun q : Phase × ℝ => G (t, q.1.1 - q.2, q.1.2) := hG.comp (by fun_prop)
  have hcs : ∀ z : Phase, cnv ψ G (t, z) ^ 2 ≤ (∫⁻ y, ψ y) * ∫⁻ y, ψ y * G (t, z.1 - y, z.2) ^ 2 := fun z => by
    have hm : Measurable fun y : ℝ => G (t, z.1 - y, z.2) := hGm.comp measurable_prodMk_left
    have h := cs_weight (μ := volume) hψ (W := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const hm (fun _ => one_ne_zero)
      (fun _ => ENNReal.one_ne_top)
    simp only [mul_one, inv_one, one_mul] at h
    exact h
  have hGt : Measurable fun z : Phase => ρ z.2 * G (t, z) ^ 2 := by
    have : Measurable fun z : Phase => G (t, z) := hG.comp measurable_prodMk_left
    fun_prop
  calc _ ≤ ∫⁻ z : Phase, (∫⁻ y, ψ y) * ∫⁻ y, ψ y * (ρ z.2 * G (t, z.1 - y, z.2) ^ 2) := by
        refine lintegral_mono fun z => ?_
        have hm : Measurable fun y : ℝ => ψ y * G (t, z.1 - y, z.2) ^ 2 := by
          have : Measurable fun y : ℝ => G (t, z.1 - y, z.2) := hGm.comp measurable_prodMk_left
          fun_prop
        calc _ ≤ ρ z.2 * ((∫⁻ y, ψ y) * ∫⁻ y, ψ y * G (t, z.1 - y, z.2) ^ 2) := mul_le_mul_right (hcs z) _
          _ = (∫⁻ y, ψ y) * (ρ z.2 * ∫⁻ y, ψ y * G (t, z.1 - y, z.2) ^ 2) := by ring
          _ = _ := by
              rw [← lintegral_const_mul _ hm]
              congr 1
              exact lintegral_congr fun y => by ring
    _ = (∫⁻ y, ψ y) * ∫⁻ z : Phase, ∫⁻ y, ψ y * (ρ z.2 * G (t, z.1 - y, z.2) ^ 2) := by
        refine lintegral_const_mul _ ?_
        have : Measurable fun q : Phase × ℝ => ψ q.2 * (ρ q.1.2 * G (t, q.1.1 - q.2, q.1.2) ^ 2) := by fun_prop
        exact Measurable.lintegral_prod_right' this
    _ = (∫⁻ y, ψ y) * ∫⁻ y, ∫⁻ z : Phase, ψ y * (ρ z.2 * G (t, z.1 - y, z.2) ^ 2) := by
        congr 1
        have : Measurable fun q : Phase × ℝ => ψ q.2 * (ρ q.1.2 * G (t, q.1.1 - q.2, q.1.2) ^ 2) := by fun_prop
        exact lintegral_lintegral_swap this.aemeasurable
    _ = (∫⁻ y, ψ y) * ∫⁻ y, ψ y * ∫⁻ z : Phase, ρ z.2 * G (t, z) ^ 2 := by
        congr 1
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun z : Phase => ρ z.2 * G (t, z.1 - y, z.2) ^ 2 := by
          have : Measurable fun z : Phase => G (t, z.1 - y, z.2) := hG.comp (by fun_prop)
          fun_prop
        rw [lintegral_const_mul _ hm, trans_lint (F := fun z : Phase => ρ z.2 * G (t, z) ^ 2) hGt y]
    _ = _ := by rw [lintegral_mul_const _ hψ]; ring

/-- The weights of the square mean. -/
noncomputable def rh (p : ℝ) (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal (nuM v * ang v ^ (p + 2))

noncomputable def rh' (p : ℝ) (v : Vec3) : ℝ≥0∞ := ENNReal.ofReal ((nuM v)⁻¹ * ang v ^ (p + 2))

lemma rh_meas (p : ℝ) : Measurable (rh p) := by
  have := nuM_meas; have := measurable_ang; unfold rh; fun_prop

lemma rh'_meas (p : ℝ) : Measurable (rh' p) := by
  have := nuM_meas; have := measurable_ang; unfold rh'; fun_prop

lemma phase_iter {F : Phase → ℝ≥0∞} (hF : Measurable F) : (∫⁻ z : Phase, F z) = ∫⁻ x : ℝ, ∫⁻ v : Vec3, F (x, v) :=
  lintegral_prod _ hF.aemeasurable

lemma sq_lift {T : (Vec3 → ℝ≥0∞) → Vec3 → ℝ≥0∞} (hT : ∀ {G : STV → ℝ≥0∞}, Measurable G → Measurable (lft T G)) {p C : ℝ}
    (h : ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, rh' p v * T G v ^ 2) ≤ ENNReal.ofReal C * ∫⁻ w, rh p w * G w ^ 2)
    {G : STV → ℝ≥0∞} (hG : Measurable G) (t : ℝ) :
    (∫⁻ z : Phase, rh' p z.2 * lft T G (t, z) ^ 2) ≤ ENNReal.ofReal C * ∫⁻ z : Phase, rh p z.2 * G (t, z) ^ 2 := by
  have hr := rh_meas p
  have hr' := rh'_meas p
  have h1 : Measurable fun z : Phase => rh' p z.2 * lft T G (t, z) ^ 2 := by
    have : Measurable fun z : Phase => lft T G (t, z) := (hT hG).comp measurable_prodMk_left
    fun_prop
  have h2 : Measurable fun z : Phase => rh p z.2 * G (t, z) ^ 2 := by
    have : Measurable fun z : Phase => G (t, z) := hG.comp measurable_prodMk_left
    fun_prop
  rw [phase_iter h1, phase_iter h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => h (fun w => G (t, x, w)) (slice_G hG t x)

/-- The second pair of norms: square means. -/
theorem np_sq (p a b γ : ℝ) : NP p a b γ (N2 a b γ (rh p)) (N2 a b γ (rh' p)) where
  mono h := half_mono (I2_mono fun z hz => by gcongr; exact h z hz)
  mono' h := half_mono (I2_mono fun z hz => by gcongr; exact h z hz)
  add hF hG := N2_add (rh_meas p) hF hG
  add' hF hG := N2_add (rh'_meas p) hF hG
  smul {c F} hc := N2_le hc fun t _ => by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
    exact lintegral_mono fun z => le_of_eq (by ring)
  smul' {c F} hc := N2_le hc fun t _ => by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
    exact lintegral_mono fun z => le_of_eq (by ring)
  duh {θ} hθ {c} hc hm {q} hq := by
    have hn := nuM_meas
    refine half_le ?_
    rw [← I2_const (ENNReal.pow_ne_top hc)]
    refine (duK_L2 hθ a b γ hq (rh_meas p) (by fun_prop) hm).trans (I2_mono fun z _ => le_of_eq ?_)
    have hv := nuM_pos z.2.2
    have ha := ang_pos z.2.2
    have h1 : rh p z.2.2 * ENNReal.ofReal (nuM z.2.2)⁻¹ ^ 2 = rh' p z.2.2 := by
      unfold rh rh'
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [← h1]; ring
  schur {k} hk {r c s} hr hc hs hrs hrc hrow hcol {G} hG := by
    refine N2_le ENNReal.ofReal_ne_top fun t _ => ?_
    have h : ∀ G : Vec3 → ℝ≥0∞, Measurable G → (∫⁻ v, rh' p v * kop k G v ^ 2) ≤ ENNReal.ofReal (r * c) * ∫⁻ w, rh p w * G w ^ 2 := fun G hG => by
      have h1 := schur hr hc hk MeasurableSet.univ (fun v _ => hrow v)
        (fun G hG => by rw [Measure.restrict_univ]; exact hcol G hG) hG
      rw [Measure.restrict_univ] at h1
      exact h1
    refine (sq_lift (fun hG => lft_kop_meas hk hG) h hG t).trans ?_
    rw [← ENNReal.ofReal_pow hs.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hrc) _
  conv {ψ} hψ h0 {G} hG := N2_le h0 fun t _ => cnv_sq hψ hG (rh_meas p) t
  conv' {ψ} hψ h0 {G} hG := N2_le h0 fun t _ => cnv_sq hψ hG (rh'_meas p) t
  tail {C} hC _ hsq {G} hG := by
    refine N2_le ENNReal.ofReal_ne_top fun t _ => ?_
    rw [← ENNReal.ofReal_pow hC.le]
    exact sq_lift (fun hG => lft_QT_meas p hG) hsq hG t

end DiffusionWaves.SplitAux
