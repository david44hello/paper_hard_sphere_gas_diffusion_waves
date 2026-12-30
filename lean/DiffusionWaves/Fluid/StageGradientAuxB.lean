-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib

@[expose] public section

namespace DiffusionWaves

namespace StageWork

/-- The values of all functions at one point, with their sizes. Here `r` is the wave with the weight `W`, `m` is the other wave, and
`q = c (1 - exp (-S / c_p))`, `gp = (γ - 1) p / c`. -/
structure Dat (M : ℝ) where
  (σ n Λ r m ry my ryy myy S Sy Sty uy u2 U U2 R src z gg W Wt k c cs al q gp gpy Ju JS z2y : ℝ)
  hM : 1 ≤ M
  hσ : σ = 1 ∨ σ = -1
  n0 : 0 ≤ n
  n1 : n ≤ 1
  Λ0 : 0 ≤ Λ
  U0 : 0 ≤ U
  U20 : 0 ≤ U2
  R0 : 0 ≤ R
  z0 : 0 ≤ z
  g0 : 0 ≤ gg
  k0 : 0 ≤ k
  hU : U ≤ M * n
  hr : |r| ≤ M * n
  hm : |m| ≤ M * n
  hry : |ry| ≤ M * U
  hmy : |my| ≤ M * U
  hryy : |ryy| ≤ M * (U2 + n * U)
  hmyy : |myy| ≤ M * (U2 + n * U)
  hS : |S| ≤ M * n
  hSy : |Sy| ≤ M * U
  hSty : |Sty| ≤ z * Λ
  huy : |uy| ≤ M * U
  hu2 : u2 = Sty - Sy
  hsrc : |src| ≤ M * (U * (U + R))
  hW : |W| ≤ 1
  hWt : |Wt| ≤ M * (z * gg + k)
  hc : |c| ≤ M
  hcs : |cs| ≤ M
  hd : |c - cs| ≤ M * n
  hal : |al| ≤ M
  hq : |q| ≤ M * |S|
  hgp : |gp| ≤ M
  hgpy : |gpy| ≤ M * U
  hJu : |Ju| ≤ M * (U + R)
  hJS : |JS| ≤ M * (U + R)
  hz2y : |z2y| ≤ 2 * (z * gg)

variable {M : ℝ}

def OO (f g : Dat M → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |f v| ≤ C * g v

namespace OO

variable {f g f' g' h : Dat M → ℝ}

lemma mul (hf : OO f g) (hf' : OO f' g') : OO (fun v => f v * f' v) (fun v => g v * g' v) := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hf'
  refine ⟨C * D, mul_nonneg hC hD, fun v => ?_⟩
  rw [abs_mul]
  calc
    _ ≤ (C * g v) * (D * g' v) :=
      mul_le_mul (hc v) (hd v) (abs_nonneg _) ((abs_nonneg _).trans (hc v))
    _ = _ := by ring

lemma add (hf : OO f g) (hf' : OO f' g) : OO (fun v => f v + f' v) g := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hf'
  refine ⟨C + D, add_nonneg hC hD, fun v => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc v) (hd v))

lemma neg (hf : OO f g) : OO (fun v => -f v) g := by
  obtain ⟨C, hC, hc⟩ := hf
  exact ⟨C, hC, fun v => by rw [abs_neg]; exact hc v⟩

lemma sub (hf : OO f g) (hf' : OO f' g) : OO (fun v => f v - f' v) g := by
  have h := hf.add hf'.neg
  simpa only [← sub_eq_add_neg] using h

lemma pow (hf : OO f g) (j : ℕ) : OO (fun v => f v ^ j) (fun v => g v ^ j) := by
  obtain ⟨C, hC, hc⟩ := hf
  refine ⟨C ^ j, pow_nonneg hC j, fun v => ?_⟩
  rw [abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc v) j

lemma const (c : ℝ) : OO (fun _ : Dat M => c) (fun _ => 1) :=
  ⟨|c|, abs_nonneg _, fun _ => by rw [mul_one]⟩

lemma fin (hf : OO f g) (he : ∀ v, g v ≤ h v) : OO f h := by
  obtain ⟨C, hC, hc⟩ := hf
  exact ⟨C, hC, fun v => (hc v).trans (mul_le_mul_of_nonneg_left (he v) hC)⟩

end OO

namespace Dat

def ρ (v : Dat M) : ℝ := |v.r| + |v.m|

def J (v : Dat M) : ℝ := v.U + v.R

lemma ρ0 (v : Dat M) : 0 ≤ v.ρ := by unfold ρ; positivity

lemma J0 (v : Dat M) : 0 ≤ v.J := add_nonneg v.U0 v.R0

lemma M0 (v : Dat M) : 0 ≤ M := by linarith [v.hM]

/-- The sum of the bounds of all small terms. -/
def E (v : Dat M) : ℝ :=
  v.n ^ 19 * v.U * v.J + v.n ^ 18 * v.U2 * v.J + v.n ^ 19 * |v.src| +
  v.n * v.ρ ^ 19 * |v.S| * v.U + |v.r| ^ 17 * |v.ry| * v.U * v.J +
  v.z ^ 2 * v.ρ ^ 19 * v.J + v.z ^ 2 * v.ρ ^ 18 * v.U * v.J + v.n * v.z ^ 2 * v.ρ ^ 20 +
  v.z * v.Λ * |v.r| ^ 19 * |v.m| + v.z * v.gg * v.ρ ^ 19 * (v.ρ + v.J) +
  v.z ^ 4 * v.ρ ^ 19 * v.J + v.k * (v.ρ ^ 19 * v.U + v.ρ ^ 20)

lemma parts (v : Dat M) :
    0 ≤ v.n ^ 19 * v.U * v.J ∧ 0 ≤ v.n ^ 18 * v.U2 * v.J ∧ 0 ≤ v.n ^ 19 * |v.src| ∧
    0 ≤ v.n * v.ρ ^ 19 * |v.S| * v.U ∧ 0 ≤ |v.r| ^ 17 * |v.ry| * v.U * v.J ∧
    0 ≤ v.z ^ 2 * v.ρ ^ 19 * v.J ∧ 0 ≤ v.z ^ 2 * v.ρ ^ 18 * v.U * v.J ∧
    0 ≤ v.n * v.z ^ 2 * v.ρ ^ 20 ∧ 0 ≤ v.z * v.Λ * |v.r| ^ 19 * |v.m| ∧
    0 ≤ v.z * v.gg * v.ρ ^ 19 * v.ρ ∧ 0 ≤ v.z * v.gg * v.ρ ^ 19 * v.J ∧
    0 ≤ v.z ^ 4 * v.ρ ^ 19 * v.J ∧ 0 ≤ v.k * (v.ρ ^ 19 * v.U) ∧ 0 ≤ v.k * v.ρ ^ 20 := by
  have h₁ := v.n0
  have h₂ := v.U0
  have h₃ := v.U20
  have h₄ := v.J0
  have h₅ := v.ρ0
  have h₆ := v.z0
  have h₇ := v.g0
  have h₈ := v.k0
  have h₉ := v.Λ0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

lemma tA (v : Dat M) : v.n ^ 19 * v.U * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tA2 (v : Dat M) : v.n ^ 18 * (v.U2 + v.n * v.U) * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tA3 (v : Dat M) : v.n ^ 19 * |v.src| ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tB (v : Dat M) : v.n * v.ρ ^ 19 * |v.S| * v.U ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tD (v : Dat M) : |v.r| ^ 17 * |v.ry| * v.U * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tE1 (v : Dat M) : v.z ^ 2 * v.ρ ^ 19 * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tE2 (v : Dat M) : v.z ^ 2 * v.ρ ^ 18 * v.U * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tE3 (v : Dat M) : v.n * v.z ^ 2 * v.ρ ^ 20 ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tF (v : Dat M) : v.z * v.Λ * |v.r| ^ 19 * |v.m| ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tG (v : Dat M) : v.z * v.gg * v.ρ ^ 19 * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tG2 (v : Dat M) : v.ρ ^ 20 * (v.z * v.gg + v.k) ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tG3 (v : Dat M) : v.ρ ^ 19 * v.U * (v.z * v.gg + v.k) ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  have h : v.ρ ^ 19 * v.U * (v.z * v.gg) ≤ v.z * v.gg * v.ρ ^ 19 * v.J := by
    have h0 : 0 ≤ v.z * v.gg * v.ρ ^ 19 :=
      mul_nonneg (mul_nonneg v.z0 v.g0) (pow_nonneg v.ρ0 19)
    have h1 : v.U ≤ v.J := le_add_of_nonneg_right v.R0
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith only [this]
  unfold E; linarith only [h, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

lemma tH (v : Dat M) : v.z ^ 4 * v.ρ ^ 19 * v.J ≤ v.E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := v.parts
  unfold E; linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

/- The sizes of the single factors. The number `|M|` serves as the constant. -/

lemma ofle {f g : Dat M → ℝ} (C : ℝ) (h : ∀ v : Dat M, |f v| ≤ C * g v) (hg : ∀ v : Dat M, 0 ≤ g v) :
    OO f g :=
  ⟨|C|, abs_nonneg _, fun v => (h v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hg v))⟩

lemma U_le_J (v : Dat M) : v.U ≤ v.J := le_add_of_nonneg_right v.R0

lemma r_n : OO (fun v : Dat M => v.r) (fun v => v.n) := ofle M (fun v => v.hr) (fun v => v.n0)

lemma m_n : OO (fun v : Dat M => v.m) (fun v => v.n) := ofle M (fun v => v.hm) (fun v => v.n0)

lemma S_n : OO (fun v : Dat M => v.S) (fun v => v.n) := ofle M (fun v => v.hS) (fun v => v.n0)

lemma d_n : OO (fun v : Dat M => v.c - v.cs) (fun v => v.n) := ofle M (fun v => v.hd) (fun v => v.n0)

lemma r_ρ : OO (fun v : Dat M => v.r) (fun v => v.ρ) :=
  ofle 1 (fun v => by unfold ρ; linarith [abs_nonneg v.m]) (fun v => v.ρ0)

lemma m_ρ : OO (fun v : Dat M => v.m) (fun v => v.ρ) :=
  ofle 1 (fun v => by unfold ρ; linarith [abs_nonneg v.r]) (fun v => v.ρ0)

lemma r_a : OO (fun v : Dat M => v.r) (fun v => |v.r|) := ofle 1 (fun v => by simp) (fun v => abs_nonneg _)

lemma m_a : OO (fun v : Dat M => v.m) (fun v => |v.m|) := ofle 1 (fun v => by simp) (fun v => abs_nonneg _)

lemma ry_a : OO (fun v : Dat M => v.ry) (fun v => |v.ry|) := ofle 1 (fun v => by simp) (fun v => abs_nonneg _)

lemma S_a : OO (fun v : Dat M => v.S) (fun v => |v.S|) := ofle 1 (fun v => by simp) (fun v => abs_nonneg _)

lemma src_a : OO (fun v : Dat M => v.src) (fun v => |v.src|) :=
  ofle 1 (fun v => by simp) (fun v => abs_nonneg _)

lemma to_one {f : Dat M → ℝ} (h : OO f (fun v => v.n)) : OO f (fun _ => 1) := h.fin (fun v => v.n1)

lemma ry_U : OO (fun v : Dat M => v.ry) (fun v => v.U) := ofle M (fun v => v.hry) (fun v => v.U0)

lemma my_U : OO (fun v : Dat M => v.my) (fun v => v.U) := ofle M (fun v => v.hmy) (fun v => v.U0)

lemma uy_U : OO (fun v : Dat M => v.uy) (fun v => v.U) := ofle M (fun v => v.huy) (fun v => v.U0)

lemma Sy_U : OO (fun v : Dat M => v.Sy) (fun v => v.U) := ofle M (fun v => v.hSy) (fun v => v.U0)

lemma gpy_U : OO (fun v : Dat M => v.gpy) (fun v => v.U) := ofle M (fun v => v.hgpy) (fun v => v.U0)

lemma to_J {f : Dat M → ℝ} (h : OO f (fun v => v.U)) : OO f (fun v => v.J) := h.fin (fun v => v.U_le_J)

lemma to_n {f : Dat M → ℝ} (h : OO f (fun v => v.U)) : OO f (fun v => v.n) := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C * |M|, by positivity, fun v => (hc v).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (v.hU.trans (mul_le_mul_of_nonneg_right (le_abs_self _) v.n0)) hC

lemma ryy_2 : OO (fun v : Dat M => v.ryy) (fun v => v.U2 + v.n * v.U) :=
  ofle M (fun v => v.hryy) (fun v => add_nonneg v.U20 (mul_nonneg v.n0 v.U0))

lemma myy_2 : OO (fun v : Dat M => v.myy) (fun v => v.U2 + v.n * v.U) :=
  ofle M (fun v => v.hmyy) (fun v => add_nonneg v.U20 (mul_nonneg v.n0 v.U0))

lemma Sty_z : OO (fun v : Dat M => v.Sty) (fun v => v.z * v.Λ) :=
  ofle 1 (fun v => by rw [one_mul]; exact v.hSty) (fun v => mul_nonneg v.z0 v.Λ0)

lemma src_J : OO (fun v : Dat M => v.src) (fun v => v.U * v.J) :=
  ofle M (fun v => v.hsrc) (fun v => mul_nonneg v.U0 v.J0)

lemma W_1 : OO (fun v : Dat M => v.W) (fun _ => 1) :=
  ofle 1 (fun v => by rw [one_mul]; exact v.hW) (fun _ => zero_le_one)

lemma Wt_k : OO (fun v : Dat M => v.Wt) (fun v => v.z * v.gg + v.k) :=
  ofle M (fun v => v.hWt) (fun v => add_nonneg (mul_nonneg v.z0 v.g0) v.k0)

lemma c_1 : OO (fun v : Dat M => v.c) (fun _ => 1) :=
  ofle M (fun v => by rw [mul_one]; exact v.hc) (fun _ => zero_le_one)

lemma cs_1 : OO (fun v : Dat M => v.cs) (fun _ => 1) :=
  ofle M (fun v => by rw [mul_one]; exact v.hcs) (fun _ => zero_le_one)

lemma al_1 : OO (fun v : Dat M => v.al) (fun _ => 1) :=
  ofle M (fun v => by rw [mul_one]; exact v.hal) (fun _ => zero_le_one)

lemma gp_1 : OO (fun v : Dat M => v.gp) (fun _ => 1) :=
  ofle M (fun v => by rw [mul_one]; exact v.hgp) (fun _ => zero_le_one)

lemma σ_1 : OO (fun v : Dat M => v.σ) (fun _ => 1) :=
  ofle 1 (fun v => by rcases v.hσ with h | h <;> simp [h]) (fun _ => zero_le_one)

lemma q_n : OO (fun v : Dat M => v.q) (fun v => v.n) :=
  ofle (M ^ 2) (fun v => by
    have := mul_le_mul_of_nonneg_left v.hS v.M0
    nlinarith only [this, v.hq]) (fun v => v.n0)

lemma Ju_J : OO (fun v : Dat M => v.Ju) (fun v => v.J) := ofle M (fun v => v.hJu) (fun v => v.J0)

lemma JS_J : OO (fun v : Dat M => v.JS) (fun v => v.J) := ofle M (fun v => v.hJS) (fun v => v.J0)

lemma z2y_g : OO (fun v : Dat M => v.z2y) (fun v => v.z * v.gg) :=
  ofle 2 (fun v => v.hz2y) (fun v => mul_nonneg v.z0 v.g0)

lemma z_z : OO (fun v : Dat M => v.z) (fun v => v.z) :=
  ofle 1 (fun v => by rw [one_mul, abs_of_nonneg v.z0]) (fun v => v.z0)

end Dat

end StageWork

end DiffusionWaves
