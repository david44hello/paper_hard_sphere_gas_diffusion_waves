-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxB

public import Mathlib

@[expose] public section

namespace DiffusionWaves

namespace StageWork

variable {M : ℝ}

namespace Dat

/- The products of the waves with the entropy. -/

lemma W2_z : OO (fun v : Dat M => -(v.σ * v.z ^ 2 * v.W)) (fun v => v.z ^ 2) :=
  (((σ_1.mul (z_z.pow 2)).mul W_1).neg).fin (fun v => by apply le_of_eq; ring)

lemma flux_small (j a a' : Dat M → ℝ) (hj : OO j (fun v => v.J))
    (ha : OO a (fun v => v.n ^ 19)) (hρ : OO a (fun v => v.ρ ^ 19))
    (ha' : OO a' (fun v => v.n ^ 19 * v.U)) :
    OO (fun v => j v * a' v * v.W) E ∧
    OO (fun v => j v * a v * (-(v.σ * v.z ^ 2 * v.W))) E ∧
    OO (fun v => j v * a' v * (v.gp * v.W)) E ∧
    OO (fun v => j v * a v * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W)))) E := by
  have h₂ : OO (fun v => j v * a v * (-(v.σ * v.z ^ 2 * v.W))) E :=
    ((hj.mul hρ).mul W2_z).fin (fun v => by linarith only [v.tE1])
  have h₃ : OO (fun v => j v * a v * (v.gp * (-(v.σ * v.z ^ 2 * v.W)))) E :=
    ((hj.mul hρ).mul (gp_1.mul W2_z)).fin (fun v => by linarith only [v.tE1])
  have h₄ : OO (fun v => j v * a v * (v.gpy * v.W)) E :=
    ((hj.mul ha).mul (gpy_U.mul W_1)).fin (fun v => by linarith only [v.tA])
  refine ⟨((hj.mul ha').mul W_1).fin (fun v => by linarith only [v.tA]), h₂,
    ((hj.mul ha').mul (gp_1.mul W_1)).fin (fun v => by linarith only [v.tA]), ?_⟩
  refine (congrArg (fun F => OO F E) (funext fun v => ?_)).mp (h₄.add h₃)
  ring

def mixA (s : ℝ) (v : Dat M) : ℝ := (19 * v.r ^ 18 * v.m + s * v.r ^ 19) * v.S

def mixA' (s : ℝ) (v : Dat M) : ℝ :=
  (342 * v.r ^ 17 * v.ry * v.m + 19 * v.r ^ 18 * v.my + s * (19 * v.r ^ 18 * v.ry)) * v.S +
    (19 * v.r ^ 18 * v.m + s * v.r ^ 19) * v.Sy

lemma mixA_size (s : ℝ) : OO (mixA (M := M) s) (fun v => v.n ^ 19) ∧
    OO (mixA (M := M) s) (fun v => v.ρ ^ 19) ∧
    OO (mixA' (M := M) s) (fun v => v.n ^ 19 * v.U) := by
  have a₁ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.m) (fun v => v.n ^ 19) :=
    (((OO.const 19).mul (r_n.pow 18)).mul m_n).fin (fun v => by apply le_of_eq; ring)
  have a₂ : OO (fun v : Dat M => s * v.r ^ 19) (fun v => v.n ^ 19) :=
    ((OO.const s).mul (r_n.pow 19)).fin (fun v => by apply le_of_eq; ring)
  have b₁ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.m) (fun v => v.ρ ^ 19) :=
    (((OO.const 19).mul (r_ρ.pow 18)).mul m_ρ).fin (fun v => by apply le_of_eq; ring)
  have b₂ : OO (fun v : Dat M => s * v.r ^ 19) (fun v => v.ρ ^ 19) :=
    ((OO.const s).mul (r_ρ.pow 19)).fin (fun v => by apply le_of_eq; ring)
  have c₁ : OO (fun v : Dat M => 342 * v.r ^ 17 * v.ry * v.m) (fun v => v.n ^ 18 * v.U) :=
    ((((OO.const 342).mul (r_n.pow 17)).mul ry_U).mul m_n).fin (fun v => by apply le_of_eq; ring)
  have c₂ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.my) (fun v => v.n ^ 18 * v.U) :=
    (((OO.const 19).mul (r_n.pow 18)).mul my_U).fin (fun v => by apply le_of_eq; ring)
  have c₃ : OO (fun v : Dat M => s * (19 * v.r ^ 18 * v.ry)) (fun v => v.n ^ 18 * v.U) :=
    ((OO.const s).mul (((OO.const 19).mul (r_n.pow 18)).mul ry_U)).fin
      (fun v => by apply le_of_eq; ring)
  have hS := to_one (M := M) S_n
  refine ⟨((a₁.add a₂).mul hS).fin (fun v => by apply le_of_eq; ring),
    ((b₁.add b₂).mul hS).fin (fun v => by apply le_of_eq; ring), ?_⟩
  have d₁ : OO (fun v : Dat M => (342 * v.r ^ 17 * v.ry * v.m + 19 * v.r ^ 18 * v.my +
      s * (19 * v.r ^ 18 * v.ry)) * v.S) (fun v => v.n ^ 19 * v.U) :=
    (((c₁.add c₂).add c₃).mul S_n).fin (fun v => by apply le_of_eq; ring)
  exact d₁.add ((a₁.add a₂).mul Sy_U)

lemma rm_size : OO (fun v : Dat M => v.r ^ 19 * v.m) (fun v => v.n ^ 19) ∧
    OO (fun v : Dat M => v.r ^ 19 * v.m) (fun v => v.ρ ^ 19) ∧
    OO (fun v : Dat M => 19 * v.r ^ 18 * v.ry * v.m + v.r ^ 19 * v.my) (fun v => v.n ^ 19 * v.U) := by
  have hm := to_one (M := M) m_n
  refine ⟨((r_n.pow 19).mul hm).fin (fun v => by apply le_of_eq; ring),
    ((r_ρ.pow 19).mul hm).fin (fun v => by apply le_of_eq; ring), ?_⟩
  have h₁ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.ry * v.m) (fun v => v.n ^ 19 * v.U) :=
    ((((OO.const 19).mul (r_n.pow 18)).mul ry_U).mul m_n).fin (fun v => by apply le_of_eq; ring)
  exact h₁.add ((r_n.pow 19).mul my_U)

lemma rS_size : OO (fun v : Dat M => 20 * v.r ^ 19 * v.S) (fun v => v.n ^ 19) ∧
    OO (fun v : Dat M => 20 * v.r ^ 19 * v.S) (fun v => v.ρ ^ 19) ∧
    OO (fun v : Dat M => 380 * v.r ^ 18 * v.ry * v.S + 20 * v.r ^ 19 * v.Sy)
      (fun v => v.n ^ 19 * v.U) := by
  have hS := to_one (M := M) S_n
  refine ⟨(((OO.const 20).mul (r_n.pow 19)).mul hS).fin (fun v => by apply le_of_eq; ring),
    (((OO.const 20).mul (r_ρ.pow 19)).mul hS).fin (fun v => by apply le_of_eq; ring), ?_⟩
  have h₁ : OO (fun v : Dat M => 380 * v.r ^ 18 * v.ry * v.S) (fun v => v.n ^ 19 * v.U) :=
    ((((OO.const 380).mul (r_n.pow 18)).mul ry_U).mul S_n).fin (fun v => by apply le_of_eq; ring)
  have h₂ : OO (fun v : Dat M => 20 * v.r ^ 19 * v.Sy) (fun v => v.n ^ 19 * v.U) :=
    (((OO.const 20).mul (r_n.pow 19)).mul Sy_U).fin (fun v => by apply le_of_eq; ring)
  exact h₁.add h₂

lemma rr_size : OO (fun v : Dat M => v.r ^ 20) (fun v => v.n ^ 19) ∧
    OO (fun v : Dat M => v.r ^ 20) (fun v => v.ρ ^ 19) ∧
    OO (fun v : Dat M => 20 * v.r ^ 19 * v.ry) (fun v => v.n ^ 19 * v.U) := by
  have hr := to_one (M := M) r_n
  have h₁ : OO (fun v : Dat M => v.r ^ 19 * v.r) (fun v => v.n ^ 19) :=
    ((r_n.pow 19).mul hr).fin (fun v => by apply le_of_eq; ring)
  have h₂ : OO (fun v : Dat M => v.r ^ 19 * v.r) (fun v => v.ρ ^ 19) :=
    ((r_ρ.pow 19).mul hr).fin (fun v => by apply le_of_eq; ring)
  refine ⟨by simpa only [← pow_succ] using h₁, by simpa only [← pow_succ] using h₂,
    (((OO.const 20).mul (r_n.pow 19)).mul ry_U).fin (fun v => by apply le_of_eq; ring)⟩

def mixRem (v : Dat M) : ℝ :=
  v.σ * (v.c - v.cs) * (v.r ^ 19 * v.my - 19 * v.r ^ 18 * v.ry * v.m) * v.S * v.W
  + v.σ * v.cs * v.r ^ 19 * v.m * v.Sty * v.W
  - v.cs * v.r ^ 19 * v.m * v.S * v.z ^ 2 * v.W
  + v.σ * v.cs * v.al * (19 * v.r ^ 18 * v.ry * v.m + v.r ^ 19 * v.my) * v.uy * v.W
  - v.cs * v.al * (v.r ^ 19 * v.m) * v.uy * v.z ^ 2 * v.W
  + v.σ * v.q * v.uy * (19 * v.r ^ 18 * v.m - v.r ^ 19) * v.S * v.W
  + v.gp * v.src * v.σ * v.mixA (-1) * v.W + (v.r ^ 19 * v.m) * v.src * v.W
  + v.r ^ 19 * v.m * v.S * v.Wt
  - v.Ju * v.mixA' 1 * v.W - v.Ju * v.mixA 1 * (-(v.σ * v.z ^ 2 * v.W))
  - v.σ * (v.JS * v.mixA' (-1) * (v.gp * v.W))
  - v.σ * (v.JS * v.mixA (-1) * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))
  - v.JS * (19 * v.r ^ 18 * v.ry * v.m + v.r ^ 19 * v.my) * v.W
  - v.JS * (v.r ^ 19 * v.m) * (-(v.σ * v.z ^ 2 * v.W))

lemma mixRem_small : OO (mixRem (M := M)) E := by
  have r₁ : OO (fun v : Dat M => v.r ^ 19 * v.my - 19 * v.r ^ 18 * v.ry * v.m)
      (fun v => v.ρ ^ 19 * v.U) := by
    have h₁ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.ry * v.m) (fun v => v.ρ ^ 19 * v.U) :=
      ((((OO.const 19).mul (r_ρ.pow 18)).mul ry_U).mul m_ρ).fin (fun v => by apply le_of_eq; ring)
    exact ((r_ρ.pow 19).mul my_U).sub h₁
  have r₂ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.m - v.r ^ 19) (fun v => v.ρ ^ 19) := by
    have h₁ : OO (fun v : Dat M => 19 * v.r ^ 18 * v.m) (fun v => v.ρ ^ 19) :=
      (((OO.const 19).mul (r_ρ.pow 18)).mul m_ρ).fin (fun v => by apply le_of_eq; ring)
    exact h₁.sub (r_ρ.pow 19)
  have b₁ : OO (fun v : Dat M => v.σ * (v.c - v.cs) *
      (v.r ^ 19 * v.my - 19 * v.r ^ 18 * v.ry * v.m) * v.S * v.W) E :=
    ((((σ_1.mul d_n).mul r₁).mul S_a).mul W_1).fin (fun v => by linarith only [v.tB])
  have b₂ : OO (fun v : Dat M => v.σ * v.cs * v.r ^ 19 * v.m * v.Sty * v.W) E :=
    (((((σ_1.mul cs_1).mul (r_a.pow 19)).mul m_a).mul Sty_z).mul W_1).fin
      (fun v => by linarith only [v.tF])
  have b₃ : OO (fun v : Dat M => v.cs * v.r ^ 19 * v.m * v.S * v.z ^ 2 * v.W) E :=
    (((((cs_1.mul (r_ρ.pow 19)).mul m_ρ).mul S_n).mul (z_z.pow 2)).mul W_1).fin
      (fun v => by linarith only [v.tE3])
  have b₄ : OO (fun v : Dat M => v.σ * v.cs * v.al *
      (19 * v.r ^ 18 * v.ry * v.m + v.r ^ 19 * v.my) * v.uy * v.W) E :=
    ((((σ_1.mul cs_1).mul al_1).mul rm_size.2.2).mul (to_J uy_U) |>.mul W_1).fin
      (fun v => by linarith only [v.tA])
  have b₅ : OO (fun v : Dat M => v.cs * v.al * (v.r ^ 19 * v.m) * v.uy * v.z ^ 2 * v.W) E :=
    ((((cs_1.mul al_1).mul rm_size.2.1).mul (to_J uy_U)).mul (z_z.pow 2) |>.mul W_1).fin
      (fun v => by linarith only [v.tE1])
  have b₆ : OO (fun v : Dat M => v.σ * v.q * v.uy * (19 * v.r ^ 18 * v.m - v.r ^ 19) * v.S * v.W) E :=
    (((((σ_1.mul q_n).mul uy_U).mul r₂).mul S_a).mul W_1).fin (fun v => by linarith only [v.tB])
  have b₇ : OO (fun v : Dat M => v.gp * v.src * v.σ * v.mixA (-1) * v.W) E :=
    ((((gp_1.mul src_a).mul σ_1).mul (mixA_size (-1)).1).mul W_1).fin
      (fun v => by linarith only [v.tA3])
  have b₈ : OO (fun v : Dat M => (v.r ^ 19 * v.m) * v.src * v.W) E :=
    ((rm_size.1.mul src_a).mul W_1).fin (fun v => by linarith only [v.tA3])
  have b₉ : OO (fun v : Dat M => v.r ^ 19 * v.m * v.S * v.Wt) E :=
    ((((r_ρ.pow 19).mul m_ρ).mul (to_one S_n)).mul Wt_k).fin (fun v => by linarith only [v.tG2])
  obtain ⟨p₁, p₂, -, -⟩ := flux_small (M := M) _ _ _ Ju_J (mixA_size 1).1 (mixA_size 1).2.1
    (mixA_size 1).2.2
  obtain ⟨-, -, p₃, p₄⟩ := flux_small (M := M) _ _ _ JS_J (mixA_size (-1)).1 (mixA_size (-1)).2.1
    (mixA_size (-1)).2.2
  obtain ⟨p₅, p₆, -, -⟩ := flux_small (M := M) _ _ _ JS_J rm_size.1 rm_size.2.1 rm_size.2.2
  have p₃' : OO (fun v : Dat M => v.σ * (v.JS * v.mixA' (-1) * (v.gp * v.W))) E :=
    (σ_1.mul p₃).fin (fun v => (one_mul _).le)
  have p₄' : OO (fun v : Dat M => v.σ * (v.JS * v.mixA (-1) *
      (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))) E :=
    (σ_1.mul p₄).fin (fun v => (one_mul _).le)
  exact (((((((((((((b₁.add b₂).sub b₃).add b₄).sub b₅).add b₆).add b₇).add b₈).add b₉).sub
    p₁).sub p₂).sub p₃').sub p₄').sub p₅).sub p₆

lemma mix_identity (v : Dat M) (Du DS uyy : ℝ) (h₂ : v.al * uyy = v.Sty - v.Sy) :
    ((19 * v.r ^ 18 * (-(v.σ * v.c * v.ry) + (v.σ * v.q * v.uy + Du + v.σ * v.gp * (DS + v.src)))) * v.W
        + v.r ^ 19 * v.Wt) * (v.m * v.S)
      + v.r ^ 19 * v.W * ((v.σ * v.c * v.my + (-(v.σ * v.q * v.uy) + Du - v.σ * v.gp * (DS + v.src))) * v.S
        + v.m * (DS + v.src))
      - 2 * v.σ * v.cs * (v.r ^ 19 * v.my * v.S * v.W) =
    -(v.σ * v.cs) * ((19 * v.r ^ 18 * v.ry) * (v.m * v.S) * v.W
        + v.r ^ 19 * (v.my * v.S + v.m * v.Sy) * v.W
        + v.r ^ 19 * (v.m * v.S) * (-(v.σ * v.z ^ 2 * v.W)))
    + -(v.σ * v.cs * v.al) * ((19 * v.r ^ 18 * v.ry) * (v.m * v.uy) * v.W
        + v.r ^ 19 * (v.my * v.uy + v.m * uyy) * v.W
        + v.r ^ 19 * (v.m * v.uy) * (-(v.σ * v.z ^ 2 * v.W)))
    + (Du * v.mixA 1 * v.W + v.Ju * v.mixA' 1 * v.W + v.Ju * v.mixA 1 * (-(v.σ * v.z ^ 2 * v.W)))
    + v.σ * (DS * v.mixA (-1) * (v.gp * v.W) + v.JS * v.mixA' (-1) * (v.gp * v.W)
        + v.JS * v.mixA (-1) * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))
    + (DS * (v.r ^ 19 * v.m) * v.W + v.JS * (19 * v.r ^ 18 * v.ry * v.m + v.r ^ 19 * v.my) * v.W
        + v.JS * (v.r ^ 19 * v.m) * (-(v.σ * v.z ^ 2 * v.W)))
    + v.mixRem := by
  have e : v.Sty = v.al * uyy + v.Sy := by linarith only [h₂]
  unfold mixRem mixA mixA'
  rw [e]
  rcases v.hσ with h | h <;> rw [h] <;> ring

def pureRem (v : Dat M) : ℝ :=
  (-20) * v.σ * (v.c - v.cs) * v.r ^ 19 * v.ry * v.S * v.W
  + 20 * v.σ * v.q * v.uy * v.r ^ 19 * v.S * v.W
  + v.σ * v.gp * v.src * (20 * v.r ^ 19 * v.S) * v.W + v.src * v.r ^ 20 * v.W
  + v.r ^ 20 * v.S * v.Wt
  - v.Ju * (380 * v.r ^ 18 * v.ry * v.S + 20 * v.r ^ 19 * v.Sy) * v.W
  - v.Ju * (20 * v.r ^ 19 * v.S) * (-(v.σ * v.z ^ 2 * v.W))
  - v.σ * (v.JS * (380 * v.r ^ 18 * v.ry * v.S + 20 * v.r ^ 19 * v.Sy) * (v.gp * v.W))
  - v.σ * (v.JS * (20 * v.r ^ 19 * v.S) * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))
  - v.JS * (20 * v.r ^ 19 * v.ry) * v.W
  - v.JS * v.r ^ 20 * (-(v.σ * v.z ^ 2 * v.W))

lemma pureRem_small : OO (pureRem (M := M)) E := by
  have b₁ : OO (fun v : Dat M => (-20) * v.σ * (v.c - v.cs) * v.r ^ 19 * v.ry * v.S * v.W) E :=
    (((((((OO.const (-20)).mul σ_1).mul d_n).mul (r_ρ.pow 19)).mul ry_U).mul S_a).mul W_1).fin
      (fun v => by linarith only [v.tB])
  have b₂ : OO (fun v : Dat M => 20 * v.σ * v.q * v.uy * v.r ^ 19 * v.S * v.W) E :=
    (((((((OO.const 20).mul σ_1).mul q_n).mul uy_U).mul (r_ρ.pow 19)).mul S_a).mul W_1).fin
      (fun v => by linarith only [v.tB])
  have b₃ : OO (fun v : Dat M => v.σ * v.gp * v.src * (20 * v.r ^ 19 * v.S) * v.W) E :=
    ((((σ_1.mul gp_1).mul src_a).mul rS_size.1).mul W_1).fin (fun v => by linarith only [v.tA3])
  have b₄ : OO (fun v : Dat M => v.src * v.r ^ 20 * v.W) E :=
    ((src_a.mul rr_size.1).mul W_1).fin (fun v => by linarith only [v.tA3])
  have b₅ : OO (fun v : Dat M => v.r ^ 20 * v.S * v.Wt) E :=
    (((r_ρ.pow 20).mul (to_one S_n)).mul Wt_k).fin (fun v => by linarith only [v.tG2])
  obtain ⟨p₁, p₂, -, -⟩ := flux_small (M := M) _ _ _ Ju_J rS_size.1 rS_size.2.1 rS_size.2.2
  obtain ⟨-, -, p₃, p₄⟩ := flux_small (M := M) _ _ _ JS_J rS_size.1 rS_size.2.1 rS_size.2.2
  obtain ⟨p₅, p₆, -, -⟩ := flux_small (M := M) _ _ _ JS_J rr_size.1 rr_size.2.1 rr_size.2.2
  have p₃' : OO (fun v : Dat M => v.σ * (v.JS * (380 * v.r ^ 18 * v.ry * v.S +
      20 * v.r ^ 19 * v.Sy) * (v.gp * v.W))) E :=
    (σ_1.mul p₃).fin (fun v => (one_mul _).le)
  have p₄' : OO (fun v : Dat M => v.σ * (v.JS * (20 * v.r ^ 19 * v.S) *
      (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))) E :=
    (σ_1.mul p₄).fin (fun v => (one_mul _).le)
  exact (((((((((b₁.add b₂).add b₃).add b₄).add b₅).sub p₁).sub p₂).sub p₃').sub p₄').sub
    p₅).sub p₆

lemma pure_identity (v : Dat M) (Du DS : ℝ) :
    ((19 * v.r ^ 18 * (-(v.σ * v.c * v.ry) + (v.σ * v.q * v.uy + Du + v.σ * v.gp * (DS + v.src)))) * v.W
        + v.r ^ 19 * v.Wt) * (v.r * v.S)
      + v.r ^ 19 * v.W * ((-(v.σ * v.c * v.ry) + (v.σ * v.q * v.uy + Du + v.σ * v.gp * (DS + v.src))) * v.S
        + v.r * (DS + v.src))
      + 20 * v.σ * v.cs * (v.r ^ 19 * v.ry * v.S * v.W) =
    (Du * (20 * v.r ^ 19 * v.S) * v.W
        + v.Ju * (380 * v.r ^ 18 * v.ry * v.S + 20 * v.r ^ 19 * v.Sy) * v.W
        + v.Ju * (20 * v.r ^ 19 * v.S) * (-(v.σ * v.z ^ 2 * v.W)))
    + v.σ * (DS * (20 * v.r ^ 19 * v.S) * (v.gp * v.W)
        + v.JS * (380 * v.r ^ 18 * v.ry * v.S + 20 * v.r ^ 19 * v.Sy) * (v.gp * v.W)
        + v.JS * (20 * v.r ^ 19 * v.S) * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))
    + (DS * v.r ^ 20 * v.W + v.JS * (20 * v.r ^ 19 * v.ry) * v.W
        + v.JS * v.r ^ 20 * (-(v.σ * v.z ^ 2 * v.W)))
    + v.pureRem := by
  unfold pureRem
  rcases v.hσ with h | h <;> rw [h] <;> ring

end Dat

end StageWork

end DiffusionWaves
