-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxB

public import Mathlib

@[expose] public section

namespace DiffusionWaves

namespace StageWork

variable {M : ℝ}

namespace Dat

/- The product with the derivative of the other wave. -/

def gradRem (v : Dat M) : ℝ :=
  (-38) * v.σ * (v.c - v.cs) * v.r ^ 18 * v.ry * v.my * v.W
  + 19 * v.σ * v.r ^ 18 * v.q * v.uy * (v.my + v.ry) * v.W
  + 19 * v.σ * v.r ^ 18 * v.gp * v.src * (v.my + v.ry) * v.W
  + v.r ^ 19 * v.z ^ 2 * v.W * v.c * v.my
  - v.r ^ 19 * v.z ^ 2 * v.W * v.q * v.uy
  - v.r ^ 18 * v.r * v.z ^ 2 * v.W * v.gp * v.src
  + v.r ^ 19 * v.my * v.Wt
  - v.Ju * v.W * (342 * v.r ^ 17 * v.ry * (v.my - v.ry) + 19 * v.r ^ 18 * (v.myy - v.ryy)
      - 19 * v.σ * v.r ^ 18 * (v.my - v.ry) * v.z ^ 2 + 19 * v.σ * v.r ^ 18 * v.ry * v.z ^ 2
      + v.σ * v.r ^ 19 * v.z2y - v.r ^ 19 * v.z ^ 4)
  - v.JS * v.W * v.gp * (342 * v.σ * v.r ^ 17 * v.ry * (v.my + v.ry)
      + 19 * v.σ * v.r ^ 18 * (v.myy + v.ryy)
      - 19 * v.r ^ 18 * (v.my + v.ry) * v.z ^ 2 - 19 * v.r ^ 18 * v.ry * v.z ^ 2
      - v.r ^ 19 * v.z2y + v.σ * v.r ^ 19 * v.z ^ 4)
  - v.JS * v.W * (19 * v.σ * v.r ^ 18 * v.gpy * (v.my + v.ry) - v.r ^ 18 * v.r * v.gpy * v.z ^ 2)

lemma grad_flux (τ : Dat M → ℝ) (hτ : OO τ (fun _ => 1)) (j : Dat M → ℝ) (hj : OO j (fun v => v.J)) :
    OO (fun v => j v * v.W * (342 * v.r ^ 17 * v.ry * (v.my - v.ry) + 19 * v.r ^ 18 * (v.myy - v.ryy)
      - 19 * v.σ * v.r ^ 18 * (v.my - v.ry) * v.z ^ 2 + 19 * v.σ * v.r ^ 18 * v.ry * v.z ^ 2
      + v.σ * v.r ^ 19 * v.z2y - v.r ^ 19 * v.z ^ 4)) E ∧
    OO (fun v => j v * v.W * τ v * (342 * v.σ * v.r ^ 17 * v.ry * (v.my + v.ry)
      + 19 * v.σ * v.r ^ 18 * (v.myy + v.ryy)
      - 19 * v.r ^ 18 * (v.my + v.ry) * v.z ^ 2 - 19 * v.r ^ 18 * v.ry * v.z ^ 2
      - v.r ^ 19 * v.z2y + v.σ * v.r ^ 19 * v.z ^ 4)) E := by
  have hJW := hj.mul W_1
  have hJT := hJW.mul hτ
  have a₁ : ∀ s : Dat M → ℝ, OO s (fun v => v.U) →
      OO (fun v => v.r ^ 17 * v.ry * s v) (fun v => |v.r| ^ 17 * |v.ry| * v.U) :=
    fun s hs => ((r_a.pow 17).mul ry_a).mul hs
  have a₂ : ∀ s : Dat M → ℝ, OO s (fun v => v.U2 + v.n * v.U) →
      OO (fun v => v.r ^ 18 * s v) (fun v => v.n ^ 18 * (v.U2 + v.n * v.U)) :=
    fun s hs => (r_n.pow 18).mul hs
  have a₃ : ∀ s : Dat M → ℝ, OO s (fun v => v.U) →
      OO (fun v => v.r ^ 18 * s v * v.z ^ 2) (fun v => v.ρ ^ 18 * v.U * v.z ^ 2) :=
    fun s hs => ((r_ρ.pow 18).mul hs).mul (z_z.pow 2)
  have a₄ : OO (fun v : Dat M => v.r ^ 19 * v.z2y) (fun v => v.ρ ^ 19 * (v.z * v.gg)) :=
    (r_ρ.pow 19).mul z2y_g
  have a₅ : OO (fun v : Dat M => v.r ^ 19 * v.z ^ 4) (fun v => v.ρ ^ 19 * v.z ^ 4) :=
    (r_ρ.pow 19).mul (z_z.pow 4)
  have hp : ∀ c : ℝ, ∀ τ' : Dat M → ℝ, OO τ' (fun _ => 1) →
      ∀ s g : Dat M → ℝ, OO s g → (∀ v, g v * v.J ≤ v.E) →
      OO (fun v => c * τ' v * s v * (j v * v.W)) E := by
    intro c τ' hτ' s g hs hg
    refine ((((OO.const c).mul hτ').mul hs).mul hJW).fin (fun v => ?_)
    have := hg v
    linarith only [this]
  have hs₁ := my_U.sub (M := M) ry_U
  have hs₂ := my_U.add (M := M) ry_U
  have hs₃ := myy_2.sub (M := M) ryy_2
  have hs₄ := myy_2.add (M := M) ryy_2
  have g₁ : ∀ v : Dat M, |v.r| ^ 17 * |v.ry| * v.U * v.J ≤ v.E := tD
  have g₂ : ∀ v : Dat M, v.n ^ 18 * (v.U2 + v.n * v.U) * v.J ≤ v.E := tA2
  have g₃ : ∀ v : Dat M, v.ρ ^ 18 * v.U * v.z ^ 2 * v.J ≤ v.E := fun v => by linarith only [v.tE2]
  have g₄ : ∀ v : Dat M, v.ρ ^ 19 * (v.z * v.gg) * v.J ≤ v.E := fun v => by linarith only [v.tG]
  have g₅ : ∀ v : Dat M, v.ρ ^ 19 * v.z ^ 4 * v.J ≤ v.E := fun v => by linarith only [v.tH]
  have o₁ : OO (fun _ : Dat M => (1 : ℝ)) (fun _ => 1) := OO.const 1
  constructor
  · have H := ((((hp 342 _ o₁ _ _ (a₁ _ hs₁) g₁).add (hp 19 _ o₁ _ _ (a₂ _ hs₃) g₂)).sub
      (hp 19 _ σ_1 _ _ (a₃ _ hs₁) g₃)).add (hp 19 _ σ_1 _ _ (a₃ _ ry_U) g₃)).add
      (hp 1 _ σ_1 _ _ a₄ g₄) |>.sub (hp 1 _ o₁ _ _ a₅ g₅)
    refine (congrArg (fun F => OO F E) (funext fun v => ?_)).mp H
    ring
  · have hτσ : OO (fun v : Dat M => τ v * v.σ) (fun _ => 1) := by
      simpa only [mul_one] using hτ.mul σ_1
    have H := ((((hp 342 _ hτσ _ _ (a₁ _ hs₂) g₁).add (hp 19 _ hτσ _ _ (a₂ _ hs₄) g₂)).sub
      (hp 19 _ hτ _ _ (a₃ _ hs₂) g₃)).sub (hp 19 _ hτ _ _ (a₃ _ ry_U) g₃)).sub
      (hp 1 _ hτ _ _ a₄ g₄) |>.add (hp 1 _ hτσ _ _ a₅ g₅)
    refine (congrArg (fun F => OO F E) (funext fun v => ?_)).mp H
    ring

lemma gradRem_small : OO (gradRem (M := M)) E := by
  have s₂ := my_U.add (M := M) ry_U
  have b₁ : OO (fun v : Dat M => (-38) * v.σ * (v.c - v.cs) * v.r ^ 18 * v.ry * v.my * v.W) E :=
    (((((((OO.const (-38)).mul σ_1).mul d_n).mul (r_n.pow 18)).mul ry_U).mul (to_J my_U)).mul
      W_1).fin (fun v => by linarith only [v.tA])
  have b₂ : OO (fun v : Dat M => 19 * v.σ * v.r ^ 18 * v.q * v.uy * (v.my + v.ry) * v.W) E :=
    (((((((OO.const 19).mul σ_1).mul (r_n.pow 18)).mul q_n).mul uy_U).mul (to_J s₂)).mul
      W_1).fin (fun v => by linarith only [v.tA])
  have b₃ : OO (fun v : Dat M => 19 * v.σ * v.r ^ 18 * v.gp * v.src * (v.my + v.ry) * v.W) E :=
    (((((((OO.const 19).mul σ_1).mul (r_n.pow 18)).mul gp_1).mul src_a).mul (to_n s₂)).mul
      W_1).fin (fun v => by linarith only [v.tA3])
  have b₄ : OO (fun v : Dat M => v.r ^ 19 * v.z ^ 2 * v.W * v.c * v.my) E :=
    (((((r_ρ.pow 19).mul (z_z.pow 2)).mul W_1).mul c_1).mul (to_J my_U)).fin
      (fun v => by linarith only [v.tE1])
  have b₅ : OO (fun v : Dat M => v.r ^ 19 * v.z ^ 2 * v.W * v.q * v.uy) E :=
    (((((r_ρ.pow 19).mul (z_z.pow 2)).mul W_1).mul (to_one q_n)).mul (to_J uy_U)).fin
      (fun v => by linarith only [v.tE1])
  have b₆ : OO (fun v : Dat M => v.r ^ 18 * v.r * v.z ^ 2 * v.W * v.gp * v.src) E :=
    ((((((r_ρ.pow 18).mul (to_one r_n)).mul (z_z.pow 2)).mul W_1).mul gp_1).mul src_J).fin
      (fun v => by linarith only [v.tE2])
  have b₇ : OO (fun v : Dat M => v.r ^ 19 * v.my * v.Wt) E :=
    (((r_ρ.pow 19).mul my_U).mul Wt_k).fin (fun v => v.tG3)
  have b₈ := (grad_flux (M := M) _ gp_1 _ Ju_J).1
  have b₉ := (grad_flux (M := M) _ gp_1 _ JS_J).2
  have b₁₀ : OO (fun v : Dat M => 19 * v.σ * v.r ^ 18 * v.gpy * (v.my + v.ry) * (v.JS * v.W)) E :=
    ((((((OO.const 19).mul σ_1).mul (r_n.pow 18)).mul gpy_U).mul (to_n s₂)).mul
      (JS_J.mul W_1)).fin (fun v => by linarith only [v.tA])
  have b₁₁ : OO (fun v : Dat M => v.r ^ 18 * v.r * v.gpy * v.z ^ 2 * (v.JS * v.W)) E :=
    ((((((r_ρ.pow 18).mul (to_one r_n)).mul gpy_U).mul (z_z.pow 2))).mul
      (JS_J.mul W_1)).fin (fun v => by linarith only [v.tE2])
  have H := (((((((((b₁.add b₂).add b₃).add b₄).sub b₅).sub b₆).add b₇).sub b₈).sub b₉).sub b₁₀).add b₁₁
  refine (congrArg (fun F => OO F E) (funext fun v => ?_)).mp H
  unfold gradRem
  ring

/-- The whole derivative is a sum of a derivative in the space and of small terms. -/
lemma grad_identity (v : Dat M) (Du DS mty : ℝ) :
    ((19 * v.r ^ 18 * (-(v.σ * v.c * v.ry) + (v.σ * v.q * v.uy + Du + v.σ * v.gp * (DS + v.src)))) * v.W
        + v.r ^ 19 * v.Wt) * v.my + v.r ^ 19 * v.W * mty
      + 38 * v.σ * v.cs * (v.r ^ 18 * v.ry * v.my * v.W) =
    ((19 * v.r ^ 18 * v.ry) * (v.σ * v.c * v.my + (-(v.σ * v.q * v.uy) + Du - v.σ * v.gp * (DS + v.src))) * v.W
        + v.r ^ 19 * mty * v.W
        + v.r ^ 19 * (v.σ * v.c * v.my + (-(v.σ * v.q * v.uy) + Du - v.σ * v.gp * (DS + v.src)))
          * (-(v.σ * v.z ^ 2 * v.W)))
    + (Du * (19 * v.r ^ 18 * (v.my - v.ry)) * v.W
        + v.Ju * (342 * v.r ^ 17 * v.ry * (v.my - v.ry) + 19 * v.r ^ 18 * (v.myy - v.ryy)) * v.W
        + v.Ju * (19 * v.r ^ 18 * (v.my - v.ry)) * (-(v.σ * v.z ^ 2 * v.W)))
    + v.σ * (Du * v.r ^ 19 * (v.z ^ 2 * v.W) + v.Ju * (19 * v.r ^ 18 * v.ry) * (v.z ^ 2 * v.W)
        + v.Ju * v.r ^ 19 * (v.z2y * v.W + v.z ^ 2 * (-(v.σ * v.z ^ 2 * v.W))))
    + v.σ * (DS * (19 * v.r ^ 18 * (v.my + v.ry)) * (v.gp * v.W)
        + v.JS * (342 * v.r ^ 17 * v.ry * (v.my + v.ry) + 19 * v.r ^ 18 * (v.myy + v.ryy)) * (v.gp * v.W)
        + v.JS * (19 * v.r ^ 18 * (v.my + v.ry)) * (v.gpy * v.W + v.gp * (-(v.σ * v.z ^ 2 * v.W))))
    - (DS * v.r ^ 19 * (v.gp * (v.z ^ 2 * v.W)) + v.JS * (19 * v.r ^ 18 * v.ry) * (v.gp * (v.z ^ 2 * v.W))
        + v.JS * v.r ^ 19 * (v.gpy * (v.z ^ 2 * v.W)
          + v.gp * (v.z2y * v.W + v.z ^ 2 * (-(v.σ * v.z ^ 2 * v.W)))))
    + v.gradRem := by
  unfold gradRem
  rcases v.hσ with h | h <;> rw [h] <;> ring

end Dat

end StageWork

end DiffusionWaves
