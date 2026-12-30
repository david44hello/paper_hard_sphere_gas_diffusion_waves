-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxB

public import Mathlib

@[expose] public section

namespace DiffusionWaves

namespace StageWork

/-- The values at one point together with the entropy `e`, its derivatives and its flux `xi`, at `(σ r, σ m)`. -/
structure DatE (M N : ℝ) extends Dat M where
  (e ea eb eaa eab ebb xi κ mu gm Ru RS pp uu : ℝ)
  he : |e| ≤ N * (|r| + |m|) ^ 20
  hea : |ea - 20 * (σ * r) ^ 19| ≤ N * (|r| + |m|) ^ 20
  heb : |eb| ≤ N * (|r| + |m|) ^ 20
  heaa : |eaa - 380 * (σ * r) ^ 18| ≤ N * (|r| + |m|) ^ 19
  heab : |eab| ≤ N * (|r| + |m|) ^ 19
  hebb : |ebb| ≤ N * (|r| + |m|) ^ 19
  hxi : |xi - cs * (σ * r) ^ 20| ≤ N * (|r| + |m|) ^ 21
  hκ : |q - cs * κ * S| ≤ N * (n * |S|)
  hRu : |Ru| ≤ R
  hRS : |RS| ≤ R
  euy : uy = (ry + my) / 2
  eJu : Ju = mu * uy + Ru
  eJS : JS = al * (Sy + pp) + RS
  egp : gp * pp = gm * (σ * (ry - my) / 2)
  esu : Sy = Sty - uu

variable {M N : ℝ}

def OE (f g : DatE M N → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |f v| ≤ C * g v

namespace OE

variable {f g f' g' h : DatE M N → ℝ}

lemma mul (hf : OE f g) (hf' : OE f' g') : OE (fun v => f v * f' v) (fun v => g v * g' v) := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hf'
  refine ⟨C * D, mul_nonneg hC hD, fun v => ?_⟩
  rw [abs_mul]
  calc
    _ ≤ (C * g v) * (D * g' v) :=
      mul_le_mul (hc v) (hd v) (abs_nonneg _) ((abs_nonneg _).trans (hc v))
    _ = _ := by ring

lemma add (hf : OE f g) (hf' : OE f' g) : OE (fun v => f v + f' v) g := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hf'
  refine ⟨C + D, add_nonneg hC hD, fun v => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc v) (hd v))

lemma neg (hf : OE f g) : OE (fun v => -f v) g := by
  obtain ⟨C, hC, hc⟩ := hf
  exact ⟨C, hC, fun v => by rw [abs_neg]; exact hc v⟩

lemma sub (hf : OE f g) (hf' : OE f' g) : OE (fun v => f v - f' v) g := by
  have h := hf.add hf'.neg
  simpa only [← sub_eq_add_neg] using h

lemma pow (hf : OE f g) (j : ℕ) : OE (fun v => f v ^ j) (fun v => g v ^ j) := by
  obtain ⟨C, hC, hc⟩ := hf
  refine ⟨C ^ j, pow_nonneg hC j, fun v => ?_⟩
  rw [abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc v) j

lemma const (c : ℝ) : OE (fun _ : DatE M N => c) (fun _ => 1) :=
  ⟨|c|, abs_nonneg _, fun _ => by rw [mul_one]⟩

lemma fin (hf : OE f g) (he : ∀ v, g v ≤ h v) : OE f h := by
  obtain ⟨C, hC, hc⟩ := hf
  exact ⟨C, hC, fun v => (hc v).trans (mul_le_mul_of_nonneg_left (he v) hC)⟩

lemma trans (hf : OE f g) (hg : OE g h) : OE f h := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun v => (hc v).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd v)) hC

lemma lift {f g : Dat M → ℝ} (hf : OO f g) :
    OE (fun v : DatE M N => f v.toDat) (fun v => g v.toDat) := by
  obtain ⟨C, hC, hc⟩ := hf
  exact ⟨C, hC, fun v => hc v.toDat⟩

lemma refl {g : DatE M N → ℝ} (hg : ∀ v, 0 ≤ g v) : OE g g :=
  ⟨1, zero_le_one, fun v => by rw [one_mul, abs_of_nonneg (hg v)]⟩

lemma ofle {f g : DatE M N → ℝ} (C : ℝ) (h : ∀ v, |f v| ≤ C * g v) (hg : ∀ v, 0 ≤ g v) :
    OE f g :=
  ⟨|C|, abs_nonneg _, fun v => (h v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hg v))⟩

end OE

namespace DatE

open Dat

/-- The bounds of the small terms with the two kinds that the products of waves do not have. -/
def E2 (v : DatE M N) : ℝ :=
  v.toDat.E + v.n ^ 18 * v.U * v.R + |v.r| ^ 18 * |v.ry| * (v.z * v.Λ) + |v.r| ^ 18 * |v.ry| * |v.uu|

lemma E_nonneg (v : Dat M) : 0 ≤ v.E := by
  have h := v.tA
  have h₁ := v.n0
  have h₂ := v.U0
  have h₃ := v.J0
  exact le_trans (by positivity) h

lemma extra (v : DatE M N) : 0 ≤ v.n ^ 18 * v.U * v.R ∧
    0 ≤ |v.r| ^ 18 * |v.ry| * (v.z * v.Λ) ∧ 0 ≤ |v.r| ^ 18 * |v.ry| * |v.uu| := by
  have h₁ := v.n0
  have h₂ := v.U0
  have h₃ := v.R0
  have h₄ := v.z0
  have h₅ := v.Λ0
  refine ⟨?_, ?_, ?_⟩ <;> positivity

lemma E_le (v : DatE M N) : v.toDat.E ≤ v.E2 := by
  obtain ⟨h₁, h₂, h₃⟩ := v.extra
  unfold E2
  linarith only [h₁, h₂, h₃]

lemma x₁ (v : DatE M N) : v.n ^ 18 * v.U * v.R ≤ v.E2 := by
  obtain ⟨h₁, h₂, h₃⟩ := v.extra
  have h := E_nonneg v.toDat
  unfold E2
  linarith only [h, h₂, h₃]

lemma x₂ (v : DatE M N) : |v.r| ^ 18 * |v.ry| * (v.z * v.Λ) ≤ v.E2 := by
  obtain ⟨h₁, h₂, h₃⟩ := v.extra
  have h := E_nonneg v.toDat
  unfold E2
  linarith only [h, h₁, h₃]

lemma x₃ (v : DatE M N) : |v.r| ^ 18 * |v.ry| * |v.uu| ≤ v.E2 := by
  obtain ⟨h₁, h₂, h₃⟩ := v.extra
  have h := E_nonneg v.toDat
  unfold E2
  linarith only [h, h₁, h₂]

lemma ρ_n : OE (fun v : DatE M N => v.ρ) (fun v => v.n) :=
  OE.ofle (2 * M) (fun v => by
    rw [abs_of_nonneg v.ρ0]
    have h₁ := v.hr
    have h₂ := v.hm
    unfold Dat.ρ
    linarith only [h₁, h₂]) (fun v => v.n0)

lemma up {f : DatE M N → ℝ} {j : ℕ} (hf : OE f (fun v => v.ρ ^ (j + 1))) :
    OE f (fun v => v.n * v.ρ ^ j) := by
  have h : OE (fun v : DatE M N => v.ρ * v.ρ ^ j) (fun v => v.n * v.ρ ^ j) :=
    ρ_n.mul (OE.refl (fun v => pow_nonneg v.ρ0 j))
  refine hf.trans ?_
  simpa only [pow_succ'] using h

lemma low {f : DatE M N → ℝ} {j : ℕ} (hf : OE f (fun v => v.n * v.ρ ^ j)) :
    OE f (fun v => v.ρ ^ j) :=
  hf.fin (fun v => mul_le_of_le_one_left (pow_nonneg v.ρ0 j) v.n1)

lemma to_n19 {f : DatE M N → ℝ} (hf : OE f (fun v => v.ρ ^ 19)) : OE f (fun v => v.n ^ 19) :=
  hf.trans (ρ_n.pow 19)

lemma e_ρ : OE (fun v : DatE M N => v.e) (fun v => v.ρ ^ 20) :=
  OE.ofle N (fun v => v.he) (fun v => pow_nonneg v.ρ0 20)

lemma ea_ρ : OE (fun v : DatE M N => v.ea - 20 * (v.σ * v.r) ^ 19) (fun v => v.n * v.ρ ^ 19) :=
  up (OE.ofle N (fun v => v.hea) (fun v => pow_nonneg v.ρ0 20))

lemma eb_ρ : OE (fun v : DatE M N => v.eb) (fun v => v.n * v.ρ ^ 19) :=
  up (OE.ofle N (fun v => v.heb) (fun v => pow_nonneg v.ρ0 20))

lemma eaa_ρ : OE (fun v : DatE M N => v.eaa - 380 * (v.σ * v.r) ^ 18) (fun v => v.ρ ^ 19) :=
  OE.ofle N (fun v => v.heaa) (fun v => pow_nonneg v.ρ0 19)

lemma eab_ρ : OE (fun v : DatE M N => v.eab) (fun v => v.ρ ^ 19) :=
  OE.ofle N (fun v => v.heab) (fun v => pow_nonneg v.ρ0 19)

lemma ebb_ρ : OE (fun v : DatE M N => v.ebb) (fun v => v.ρ ^ 19) :=
  OE.ofle N (fun v => v.hebb) (fun v => pow_nonneg v.ρ0 19)

lemma xi_ρ : OE (fun v : DatE M N => v.xi - v.cs * (v.σ * v.r) ^ 20) (fun v => v.n * v.ρ ^ 20) :=
  up (OE.ofle N (fun v => v.hxi) (fun v => pow_nonneg v.ρ0 21))

lemma q_κ : OE (fun v : DatE M N => v.q - v.cs * v.κ * v.S) (fun v => v.n * |v.S|) :=
  OE.ofle N (fun v => v.hκ) (fun v => mul_nonneg v.n0 (abs_nonneg _))

lemma Ru_R : OE (fun v : DatE M N => v.Ru) (fun v => v.R) :=
  OE.ofle 1 (fun v => by rw [one_mul]; exact v.hRu) (fun v => v.R0)

lemma RS_R : OE (fun v : DatE M N => v.RS) (fun v => v.R) :=
  OE.ofle 1 (fun v => by rw [one_mul]; exact v.hRS) (fun v => v.R0)

lemma q_S : OE (fun v : DatE M N => v.q) (fun v => |v.S|) :=
  OE.ofle M (fun v => v.hq) (fun v => abs_nonneg _)

lemma uu_a : OE (fun v : DatE M N => v.uu) (fun v => |v.uu|) :=
  OE.ofle 1 (fun v => by rw [one_mul]) (fun v => abs_nonneg _)

lemma σr_19 : OE (fun v : DatE M N => 20 * (v.σ * v.r) ^ 19) (fun v => v.ρ ^ 19) := by
  have h : OE (fun v : DatE M N => 20 * (v.σ * v.r) ^ 19) (fun v => 1 * (1 * v.ρ) ^ 19) :=
    (OE.const 20).mul (((OE.lift σ_1).mul (OE.lift r_ρ)).pow 19)
  simpa only [one_mul] using h

/-- The two sums of the first derivatives. -/
lemma firsts : OE (fun v : DatE M N => v.ea + v.eb) (fun v => v.ρ ^ 19) ∧
    OE (fun v : DatE M N => v.ea - v.eb) (fun v => v.ρ ^ 19) := by
  have h : OE (fun v : DatE M N => v.ea) (fun v => v.ρ ^ 19) := by
    have h' := (low ea_ρ).add (σr_19 (M := M) (N := N))
    simpa only [sub_add_cancel] using h'
  exact ⟨h.add (low eb_ρ), h.sub (low eb_ρ)⟩

/-- The derivatives in the space of the first derivatives, without the main part. -/
lemma seconds : OE (fun v : DatE M N => (v.eaa - 380 * (v.σ * v.r) ^ 18) * (v.σ * v.ry) +
      v.eab * (v.σ * v.my)) (fun v => v.n ^ 19 * v.U) ∧
    OE (fun v : DatE M N => v.eab * (v.σ * v.ry) + v.ebb * (v.σ * v.my))
      (fun v => v.n ^ 19 * v.U) := by
  have hr : OE (fun v : DatE M N => v.σ * v.ry) (fun v => v.U) :=
    ((OE.lift σ_1).mul (OE.lift ry_U)).fin (fun v => (one_mul _).le)
  have hm : OE (fun v : DatE M N => v.σ * v.my) (fun v => v.U) :=
    ((OE.lift σ_1).mul (OE.lift my_U)).fin (fun v => (one_mul _).le)
  exact ⟨((to_n19 eaa_ρ).mul hr).add ((to_n19 eab_ρ).mul hm),
    ((to_n19 eab_ρ).mul hr).add ((to_n19 ebb_ρ).mul hm)⟩

def D₁ (v : DatE M N) : ℝ :=
  (v.eaa - 380 * (v.σ * v.r) ^ 18) * (v.σ * v.ry) + v.eab * (v.σ * v.my)

def D₂ (v : DatE M N) : ℝ := v.eab * (v.σ * v.ry) + v.ebb * (v.σ * v.my)

def energyRem (v : DatE M N) : ℝ :=
  -((v.xi - v.cs * (v.σ * v.r) ^ 20) * v.z ^ 2 * v.W) + v.e * v.Wt
  + v.q * v.uy * (v.ea - 20 * (v.σ * v.r) ^ 19 - v.eb) * v.W
  + (v.q - v.cs * v.κ * v.S) * v.uy * (20 * (v.σ * v.r) ^ 19) * v.W
  + v.gp * v.src * (v.ea - v.eb) * v.W
  - v.σ * v.Ju * (v.D₁ + v.D₂) * v.W
  - 380 * v.r ^ 18 * v.ry * v.Ru * v.W
  + v.Ju * (v.ea + v.eb) * v.z ^ 2 * v.W
  - v.JS * (v.D₁ - v.D₂) * v.gp * v.W
  - 380 * v.σ * (v.r ^ 18 * v.ry * v.Sty) * v.gp * v.al * v.W
  + 380 * v.σ * (v.r ^ 18 * v.ry * v.uu) * v.gp * v.al * v.W
  - 380 * v.σ * (v.r ^ 18 * v.ry * v.RS) * v.gp * v.W
  - v.JS * (v.ea - v.eb) * (v.gpy * v.W)
  - v.JS * (v.ea - v.eb) * (v.gp * (-(v.σ * v.z ^ 2 * v.W)))

lemma energyRem_small : OE (energyRem (M := M) (N := N)) E2 := by
  have hW := OE.lift (N := N) (W_1 (M := M))
  have hz := OE.lift (N := N) (z_z (M := M))
  have hu := OE.lift (N := N) (uy_U (M := M))
  have hσ := OE.lift (N := N) (σ_1 (M := M))
  have hg := OE.lift (N := N) (gp_1 (M := M))
  have hal := OE.lift (N := N) (al_1 (M := M))
  have hJu := OE.lift (N := N) (Ju_J (M := M))
  have hJS := OE.lift (N := N) (JS_J (M := M))
  have hrn := OE.lift (N := N) (r_n (M := M))
  have hra := OE.lift (N := N) (r_a (M := M))
  have hrU := OE.lift (N := N) (ry_U (M := M))
  have hrya := OE.lift (N := N) (ry_a (M := M))
  have hD₁ : OE (fun v : DatE M N => v.D₁) (fun v => v.n ^ 19 * v.U) := seconds.1
  have hD₂ : OE (fun v : DatE M N => v.D₂) (fun v => v.n ^ 19 * v.U) := seconds.2
  obtain ⟨hs, hd⟩ := firsts (M := M) (N := N)
  have b₁ : OE (fun v : DatE M N => (v.xi - v.cs * (v.σ * v.r) ^ 20) * v.z ^ 2 * v.W) E2 :=
    ((xi_ρ.mul (hz.pow 2)).mul hW).fin (fun v => by linarith only [v.tE3, v.E_le])
  have b₂ : OE (fun v : DatE M N => v.e * v.Wt) E2 :=
    (e_ρ.mul (OE.lift Wt_k)).fin (fun v => by linarith only [v.tG2, v.E_le])
  have b₃ : OE (fun v : DatE M N => v.q * v.uy * (v.ea - 20 * (v.σ * v.r) ^ 19 - v.eb) * v.W) E2 :=
    (((q_S.mul hu).mul (ea_ρ.sub eb_ρ)).mul hW).fin (fun v => by linarith only [v.tB, v.E_le])
  have b₄ : OE (fun v : DatE M N => (v.q - v.cs * v.κ * v.S) * v.uy *
      (20 * (v.σ * v.r) ^ 19) * v.W) E2 :=
    (((q_κ.mul hu).mul σr_19).mul hW).fin (fun v => by linarith only [v.tB, v.E_le])
  have b₅ : OE (fun v : DatE M N => v.gp * v.src * (v.ea - v.eb) * v.W) E2 :=
    (((hg.mul (OE.lift src_a)).mul (to_n19 hd)).mul hW).fin
      (fun v => by linarith only [v.tA3, v.E_le])
  have b₆ : OE (fun v : DatE M N => v.σ * v.Ju * (v.D₁ + v.D₂) * v.W) E2 :=
    (((hσ.mul hJu).mul (hD₁.add hD₂)).mul hW).fin (fun v => by linarith only [v.tA, v.E_le])
  have b₇ : OE (fun v : DatE M N => 380 * v.r ^ 18 * v.ry * v.Ru * v.W) E2 :=
    (((((OE.const 380).mul (hrn.pow 18)).mul hrU).mul Ru_R).mul hW).fin
      (fun v => by linarith only [v.x₁])
  have b₈ : OE (fun v : DatE M N => v.Ju * (v.ea + v.eb) * v.z ^ 2 * v.W) E2 :=
    (((hJu.mul hs).mul (hz.pow 2)).mul hW).fin (fun v => by linarith only [v.tE1, v.E_le])
  have b₉ : OE (fun v : DatE M N => v.JS * (v.D₁ - v.D₂) * v.gp * v.W) E2 :=
    (((hJS.mul (hD₁.sub hD₂)).mul hg).mul hW).fin (fun v => by linarith only [v.tA, v.E_le])
  have b₁₀ : OE (fun v : DatE M N => 380 * v.σ * (v.r ^ 18 * v.ry * v.Sty) * v.gp * v.al * v.W) E2 :=
    (((((OE.const 380).mul hσ).mul (((hra.pow 18).mul hrya).mul (OE.lift Sty_z))).mul hg).mul
      hal |>.mul hW).fin (fun v => by linarith only [v.x₂])
  have b₁₁ : OE (fun v : DatE M N => 380 * v.σ * (v.r ^ 18 * v.ry * v.uu) * v.gp * v.al * v.W) E2 :=
    (((((OE.const 380).mul hσ).mul (((hra.pow 18).mul hrya).mul uu_a)).mul hg).mul
      hal |>.mul hW).fin (fun v => by linarith only [v.x₃])
  have b₁₂ : OE (fun v : DatE M N => 380 * v.σ * (v.r ^ 18 * v.ry * v.RS) * v.gp * v.W) E2 :=
    ((((OE.const 380).mul hσ).mul (((hrn.pow 18).mul hrU).mul RS_R)).mul hg |>.mul hW).fin
      (fun v => by linarith only [v.x₁])
  have b₁₃ : OE (fun v : DatE M N => v.JS * (v.ea - v.eb) * (v.gpy * v.W)) E2 :=
    ((hJS.mul (to_n19 hd)).mul ((OE.lift gpy_U).mul hW)).fin
      (fun v => by linarith only [v.tA, v.E_le])
  have b₁₄ : OE (fun v : DatE M N => v.JS * (v.ea - v.eb) *
      (v.gp * (-(v.σ * v.z ^ 2 * v.W)))) E2 :=
    ((hJS.mul hd).mul (hg.mul ((hσ.mul (hz.pow 2)).mul hW).neg)).fin
      (fun v => by linarith only [v.tE1, v.E_le])
  exact ((((((((((((b₁.neg.add b₂).add b₃).add b₄).add b₅).sub b₆).sub b₇).add b₈).sub b₉).sub
    b₁₀).add b₁₁).sub b₁₂).sub b₁₃).sub b₁₄

/-- The main terms: the dissipation, the reaction and the parts of the source. -/
noncomputable def energyMain (v : DatE M N) : ℝ :=
  -(380 * (v.mu / 2 + v.gm * v.al / 2) * (v.r ^ 18 * v.ry ^ 2 * v.W))
  - v.cs * (v.r ^ 20 * v.z ^ 2 * v.W)
  - 380 * (v.mu / 2 - v.gm * v.al / 2) * (v.r ^ 18 * v.ry * v.my * v.W)
  + v.σ * (20 * v.cs * v.κ / 2) * (v.r ^ 19 * (v.ry + v.my) * v.S * v.W)

/-- The derivative of the energy density is a sum of derivatives in the space, of the main terms and of small terms. -/
lemma energy_identity (v : DatE M N) (Du DS : ℝ) :
    (v.ea * (v.σ * (-(v.σ * v.c * v.ry) + (v.σ * v.q * v.uy + Du + v.σ * v.gp * (DS + v.src)))) +
      v.eb * (v.σ * (-(-v.σ * v.c * v.my) +
        (-v.σ * v.q * v.uy + Du + -v.σ * v.gp * (DS + v.src))))) * v.W + v.e * v.Wt =
    -v.σ * ((v.c * v.ea * (v.σ * v.ry) + -(v.c * v.eb) * (v.σ * v.my)) * v.W +
        v.xi * (-(v.σ * v.z ^ 2 * v.W)))
    + v.σ * (Du * (v.ea + v.eb) * v.W
        + v.Ju * ((v.eaa * (v.σ * v.ry) + v.eab * (v.σ * v.my)) +
            (v.eab * (v.σ * v.ry) + v.ebb * (v.σ * v.my))) * v.W
        + v.Ju * (v.ea + v.eb) * (-(v.σ * v.z ^ 2 * v.W)))
    + (DS * (v.ea - v.eb) * (v.gp * v.W)
        + v.JS * ((v.eaa * (v.σ * v.ry) + v.eab * (v.σ * v.my)) -
            (v.eab * (v.σ * v.ry) + v.ebb * (v.σ * v.my))) * (v.gp * v.W)
        + v.JS * (v.ea - v.eb) * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))
    + v.energyMain + v.energyRem := by
  have h₁ := v.eJu
  have h₂ := v.euy
  have h₃ := v.eJS
  have h₄ := v.esu
  have h₅ := v.egp
  unfold energyMain energyRem D₁ D₂
  rcases v.hσ with h | h <;> rw [h] at h₅ ⊢
  · linear_combination (-380 * v.r ^ 18 * v.ry * v.W) * h₁ +
      (-380 * v.r ^ 18 * v.ry * v.W * v.mu + 20 * v.cs * v.κ * v.S * v.r ^ 19 * v.W) * h₂ +
      (-380 * v.r ^ 18 * v.ry * v.W * v.gp) * h₃ +
      (-380 * v.r ^ 18 * v.ry * v.W * v.gp * v.al) * h₄ +
      (-380 * v.r ^ 18 * v.ry * v.W * v.al) * h₅
  · linear_combination (-380 * v.r ^ 18 * v.ry * v.W) * h₁ +
      (-380 * v.r ^ 18 * v.ry * v.W * v.mu - 20 * v.cs * v.κ * v.S * v.r ^ 19 * v.W) * h₂ +
      (380 * v.r ^ 18 * v.ry * v.W * v.gp) * h₃ +
      (380 * v.r ^ 18 * v.ry * v.W * v.gp * v.al) * h₄ +
      (380 * v.r ^ 18 * v.ry * v.W * v.al) * h₅

end DatE

end StageWork

end DiffusionWaves
