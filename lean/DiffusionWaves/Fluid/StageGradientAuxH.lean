-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageGradientAuxG

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

lemma Dat.E_le {M : ℝ} (v : Dat M) (q : StagePoint) (x : ℝ)
    (e₁ : v.n = q.n) (e₂ : v.U = q.U) (e₃ : v.U2 = q.U₂) (e₄ : v.R = q.R) (e₅ : q.J = q.U + q.R)
    (e₆ : v.z = q.z) (e₇ : v.gg = q.g) (e₈ : v.Λ = q.Λ) (e₉ : v.src = q.src) (e₁₀ : v.S = q.S)
    (e₁₁ : v.k = x)
    (h : (v.r = q.p ∧ v.m = q.m ∧ v.ry = q.dp) ∨ (v.r = q.m ∧ v.m = q.p ∧ v.ry = q.dm)) :
    v.E ≤ q.total.err + x * (q.r ^ 19 * q.U + q.r ^ 20) := by
  have h₁ := v.n0
  have h₂ := v.U0
  have h₃ := v.U20
  have h₄ := v.R0
  have h₆ := v.z0
  have h₇ := v.g0
  have h₈ := v.Λ0
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  rw [e₄] at h₄
  rw [e₆] at h₆
  rw [e₇] at h₇
  rw [e₈] at h₈
  have h₅ : 0 ≤ q.J := by rw [e₅]; exact add_nonneg h₂ h₄
  have H := stage_err_ge q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have p₁ : 0 ≤ |q.p| ^ 17 * |q.dp| * q.U * q.J := by positivity
  have p₂ : 0 ≤ |q.m| ^ 17 * |q.dm| * q.U * q.J := by positivity
  have p₃ : 0 ≤ q.z * q.Λ * |q.p| ^ 19 * |q.m| := by positivity
  have p₄ : 0 ≤ q.z * q.Λ * |q.m| ^ 19 * |q.p| := by positivity
  have hJ : v.J = q.J := by
    unfold Dat.J
    rw [e₂, e₄, e₅]
  unfold Dat.E
  rcases h with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩
  · have hρ : v.ρ = q.r := by
      unfold Dat.ρ StagePoint.r
      rw [a₁, a₂]
    rw [hρ, hJ, e₁, e₂, e₃, e₆, e₇, e₈, e₉, e₁₀, e₁₁, a₁, a₂, a₃]
    linarith only [H, p₂, p₄]
  · have hρ : v.ρ = q.r := by
      unfold Dat.ρ StagePoint.r
      rw [a₁, a₂, add_comm]
    rw [hρ, hJ, e₁, e₂, e₃, e₆, e₇, e₈, e₉, e₁₀, e₁₁, a₁, a₂, a₃]
    linarith only [H, p₁, p₃]

lemma soundf_zero (P : FluidPar) : soundf P 0 = Real.sqrt P.γ := by
  unfold soundf FluidPar.sound
  rw [zero_add, Real.one_rpow, mul_one]

namespace StageSlab

lemma field_parts (F : Flow) (t y : ℝ) :
    (|F.p' t y| ≤ F.absU t y ∧ |F.S t y| ≤ F.absU t y) ∧
    (|dy F.p' t y| ≤ F.absDU 1 t y ∧ |dy F.u t y| ≤ F.absDU 1 t y ∧ |dy F.S t y| ≤ F.absDU 1 t y) ∧
    (|(dy^[2] F.p') t y| + |(dy^[2] F.u) t y| ≤ F.absDU 2 t y) ∧
    |F.Ru t y| ≤ F.absDR 0 t y ∧
    0 ≤ F.absDU 1 t y ∧ 0 ≤ F.absDU 2 t y ∧ 0 ≤ F.absDR 0 t y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Flow.absU
    constructor <;> linarith [abs_nonneg (F.p' t y), abs_nonneg (F.u t y), abs_nonneg (F.w₁ t y),
      abs_nonneg (F.w₂ t y), abs_nonneg (F.S t y)]
  · simp only [Flow.absDU, Function.iterate_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (dy F.p' t y), abs_nonneg (dy F.u t y),
      abs_nonneg (dy F.w₁ t y), abs_nonneg (dy F.w₂ t y), abs_nonneg (dy F.S t y)]
  · unfold Flow.absDU
    linarith [abs_nonneg ((dy^[2] F.w₁) t y), abs_nonneg ((dy^[2] F.w₂) t y),
      abs_nonneg ((dy^[2] F.S) t y)]
  · change |F.Ru t y| ≤ |F.Ru t y| + |F.R₁ t y| + |F.R₂ t y| + |F.RS t y|
    linarith only [abs_nonneg (F.R₁ t y), abs_nonneg (F.R₂ t y), abs_nonneg (F.RS t y)]
  · unfold Flow.absDU; positivity
  · unfold Flow.absDU; positivity
  · unfold Flow.absDR; positivity

/-- All functions at one point have the sizes that the pointwise estimates use. -/
lemma exists_dat (P : FluidPar) {C₀ D : ℝ} (hC : 1 ≤ C₀) (hD : 0 < D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (I : StageSlab P C₀), C₀ * I.n ≤ 1 / 2 → I.Waves D →
      ∀ K, I.Good K → ∀ t ∈ K, t ∈ I.times → ∀ (w : Bool) (y : ℝ), ∃ v : Dat M,
        (v.σ = stageSign w ∧ v.r = I.wave w t y ∧ v.m = I.wave (!w) t y ∧
          v.ry = dy (I.wave w) t y ∧ v.my = dy (I.wave (!w)) t y ∧
          v.ryy = I.waveYY w t y ∧ v.myy = I.waveYY (!w) t y) ∧
        (v.S = I.F.S t y ∧ v.Sy = dy I.F.S t y ∧ v.Sty = dy (I.F.St P) t y ∧
          v.uy = dy I.F.u t y ∧ v.src = I.F.src t y ∧ v.z = I.z t y ∧
          v.W = I.weight w t y ∧ v.Wt = I.weightT w t y) ∧
        (v.c = soundf P (I.F.p' t y) ∧ v.cs = Real.sqrt P.γ ∧ v.al = P.α ∧ v.q = I.coolf t y ∧
          v.gp = heatf P (I.F.p' t y) ∧
          v.gpy = deriv (heatf P) (I.F.p' t y) * dy I.F.p' t y ∧
          v.Ju = meetJu P I.F t y ∧ v.JS = meetEntropyFlux P I.F t y ∧ v.z2y = I.zzY t y) ∧
        v.E ≤ (I.point t y).total.err +
          I.k t * ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20) := by
  have hC₀ : 0 ≤ C₀ := by linarith
  obtain ⟨B, hB, hb⟩ := (reg_amp P).deriv.bound
  obtain ⟨Q, hQ, hq⟩ := (reg_sound P).bound
  obtain ⟨H, hH, hh⟩ := (reg_heat P).bound
  have hα := P.α_pos
  have hμ := P.μ₁_pos
  have k₁ : 0 ≤ B * C₀ := mul_nonneg hB hC₀
  have k₂ : 0 ≤ Q * C₀ := mul_nonneg hQ hC₀
  let M := 1 + C₀ + D + B + B * C₀ + (2 * P.α + 4) + 2 * Q + Q * C₀ + H + P.μ₁
  have m₁ : 1 ≤ M := by unfold M; linarith
  have m₂ : C₀ ≤ M := by unfold M; linarith
  have m₃ : D ≤ M := by unfold M; linarith
  have m₄ : 1 + B ≤ M := by unfold M; linarith
  have m₅ : B * C₀ ≤ M := by unfold M; linarith
  have m₆ : 2 * P.α + 4 ≤ M := by unfold M; linarith
  have m₇ : 2 * Q ≤ M := by unfold M; linarith
  have m₈ : Q * C₀ ≤ M := by unfold M; linarith
  have m₉ : H ≤ M := by unfold M; linarith
  have m₁₀ : P.μ₁ + 1 ≤ M := by unfold M; linarith
  have m₁₁ : P.α ≤ M := by linarith
  have m₁₂ : 2 * P.α + 1 ≤ M := by linarith
  have m₁₃ : Q ≤ M := by linarith
  clear_value M
  refine ⟨M, m₁, ?_⟩
  intro I hn hw K hK t htK ht w y
  have hs := hK.2.1 htK
  have hn₀ := I.n_pos
  have hn₁ : I.n ≤ 1 := by nlinarith only [hn, hC, hn₀]
  obtain ⟨⟨f₁, f₂⟩, ⟨f₃, f₄, f₅⟩, f₆, f₇, f₈, f₉, f₁₀⟩ := field_parts I.F t y
  obtain ⟨hU₀, hU₁⟩ := I.U_bound hC₀ ht y
  have hp := hK.2.2.1 t htK y
  obtain ⟨b₁, b₂, -⟩ := hb _ hp
  obtain ⟨q₁, -, q₃⟩ := hq _ hp
  obtain ⟨q₀, -, -⟩ := hq 0 (by norm_num)
  obtain ⟨h₁, h₂, -⟩ := hh _ hp
  have hlow : 1 / 2 ≤ I.F.p t y := by
    have h := (abs_le.mp (f₁.trans (hU₀.trans hn))).1
    unfold Flow.p' at h
    linarith only [h]
  obtain ⟨g₀, g₁, g₂, g₃⟩ := I.g_parts t y
  have hΛ := I.Λ_pos
  have hz₀ : 0 ≤ I.z t y := div_nonneg (abs_nonneg _) hΛ.le
  have hzΛ : |dy (I.F.St P) t y| = I.z t y * I.Λ := by
    unfold z
    exact (div_mul_cancel₀ _ hΛ.ne').symm
  have hflux := meet_entropy_flux_bound P I.F t y hlow ((meet_pressure_smooth I.h.solves).2 t hs y)
  have hyy : ∀ v : Bool, |I.waveYY v t y| ≤ M * (I.F.absDU 2 t y + I.n * I.F.absDU 1 t y) := by
    intro v
    have hσ : |stageSign v| = 1 := by cases v <;> norm_num [stageSign]
    unfold waveYY
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul]
    have i₁ := abs_add_le (deriv (deriv (stageAmp P)) (I.F.p' t y) * dy I.F.p' t y * dy I.F.p' t y)
      (deriv (stageAmp P) (I.F.p' t y) * (dy^[2] I.F.p') t y)
    rw [abs_mul, abs_mul, abs_mul] at i₁
    have i₂ : |deriv (deriv (stageAmp P)) (I.F.p' t y)| * |dy I.F.p' t y| * |dy I.F.p' t y| ≤
        B * (C₀ * I.n) * I.F.absDU 1 t y :=
      mul_le_mul (mul_le_mul b₂ (f₃.trans hU₁) (abs_nonneg _) hB) f₃ (abs_nonneg _) (by positivity)
    have i₃ : |deriv (stageAmp P) (I.F.p' t y)| * |(dy^[2] I.F.p') t y| ≤
        B * |(dy^[2] I.F.p') t y| := mul_le_mul_of_nonneg_right b₁ (abs_nonneg _)
    have i₄ : (1 + B) * I.F.absDU 2 t y ≤ M * I.F.absDU 2 t y := mul_le_mul_of_nonneg_right m₄ f₉
    have i₅ : B * C₀ * (I.n * I.F.absDU 1 t y) ≤ M * (I.n * I.F.absDU 1 t y) :=
      mul_le_mul_of_nonneg_right m₅ (mul_nonneg hn₀.le f₈)
    have i₆ := mul_le_mul_of_nonneg_left f₆ hB
    have i₇ : 0 ≤ B * |(dy^[2] I.F.u) t y| := mul_nonneg hB (abs_nonneg _)
    have i₈ := abs_nonneg ((dy^[2] I.F.p') t y)
    linarith only [i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, f₆]
  have hcool : |I.coolf t y| ≤ M * |I.F.S t y| := by
    have hcp : 1 < P.cp := by
      unfold FluidPar.cp
      rw [one_lt_div (by linarith [P.one_lt_γ])]
      linarith
    have j₁ : |-(I.F.S t y / P.cp)| ≤ |I.F.S t y| := by
      rw [abs_neg, abs_div, abs_of_pos (by linarith : 0 < P.cp)]
      exact div_le_self (abs_nonneg _) hcp.le
    have j₂ := Real.abs_exp_sub_one_le (x := -(I.F.S t y / P.cp))
      (by linarith [f₂.trans (hU₀.trans hn)])
    unfold coolf
    rw [abs_mul, abs_sub_comm 1]
    calc
      _ ≤ Q * (2 * |I.F.S t y|) :=
        mul_le_mul q₁ (by linarith) (abs_nonneg _) hQ
      _ = 2 * Q * |I.F.S t y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right m₇ (abs_nonneg _)
  have hzz : |I.zzY t y| ≤ 2 * (I.z t y * I.g t y) := by
    unfold zzY
    have hinv : 0 < (I.Λ ^ 2)⁻¹ := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hinv, hzΛ]
    calc
      _ ≤ (I.Λ ^ 2)⁻¹ * (2 * (I.z t y * I.Λ) * (I.Λ * I.g t y)) := by gcongr
      _ = ((I.Λ ^ 2)⁻¹ * I.Λ ^ 2) * (2 * (I.z t y * I.g t y)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity), one_mul]
  have hJu : |meetJu P I.F t y| ≤ M * (I.F.absDU 1 t y + I.F.absDR 0 t y) := by
    unfold meetJu
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hμ]
    have l₁ := mul_le_mul_of_nonneg_left f₄ hμ.le
    have l₂ := mul_le_mul_of_nonneg_right m₁₀ (add_nonneg f₈ f₁₀)
    have l₃ := mul_nonneg hμ.le f₁₀
    linarith only [l₁, l₂, l₃, f₇, f₈]
  have hup : ∀ {x c y : ℝ}, x ≤ c * y → c ≤ M → 0 ≤ y → x ≤ M * y :=
    fun h h' h'' => h.trans (mul_le_mul_of_nonneg_right h' h'')
  have hw₀ := I.weight_pos w t y
  refine ⟨{
    σ := stageSign w, n := I.n, Λ := I.Λ, r := I.wave w t y, m := I.wave (!w) t y
    ry := dy (I.wave w) t y, my := dy (I.wave (!w)) t y
    ryy := I.waveYY w t y, myy := I.waveYY (!w) t y
    S := I.F.S t y, Sy := dy I.F.S t y, Sty := dy (I.F.St P) t y
    uy := dy I.F.u t y, u2 := dy (I.F.St P) t y - dy I.F.S t y
    U := I.F.absDU 1 t y, U2 := I.F.absDU 2 t y, R := I.F.absDR 0 t y
    src := I.F.src t y, z := I.z t y, gg := I.g t y
    W := I.weight w t y, Wt := I.weightT w t y, k := I.k t
    c := soundf P (I.F.p' t y), cs := Real.sqrt P.γ, al := P.α, q := I.coolf t y
    gp := heatf P (I.F.p' t y), gpy := deriv (heatf P) (I.F.p' t y) * dy I.F.p' t y
    Ju := meetJu P I.F t y, JS := meetEntropyFlux P I.F t y, z2y := I.zzY t y
    hM := m₁, hσ := sign_sq w, n0 := hn₀.le, n1 := hn₁, Λ0 := hΛ.le
    U0 := f₈, U20 := f₉, R0 := f₁₀, z0 := hz₀, g0 := g₀, k0 := I.k_nonneg t
    hU := hup hU₁ m₂ hn₀.le
    hr := hup ((hw t ht w).2 y).2.1 m₃ hn₀.le
    hm := hup ((hw t ht (!w)).2 y).2.1 m₃ hn₀.le
    hry := hup ((hw t ht w).2 y).2.2 m₃ f₈
    hmy := hup ((hw t ht (!w)).2 y).2.2 m₃ f₈
    hryy := hyy w
    hmyy := hyy (!w)
    hS := hup (f₂.trans hU₀) m₂ hn₀.le
    hSy := hup (by rw [one_mul]; exact f₅) m₁ f₈
    hSty := hzΛ.le
    huy := hup (by rw [one_mul]; exact f₄) m₁ f₈
    hu2 := rfl
    hsrc := hup (I.h.src_le t (I.mem_near ht) y) m₂ (mul_nonneg f₈ (add_nonneg f₈ f₁₀))
    hW := by rw [abs_of_pos hw₀]; exact I.weight_le_one w t y
    hWt := hup (I.weightT_le hK w htK y) m₆ (add_nonneg (mul_nonneg hz₀ g₀) (I.k_nonneg t))
    hc := q₁.trans m₁₃
    hcs := by rw [← soundf_zero P]; exact q₀.trans m₁₃
    hd := by
      rw [← soundf_zero P]
      refine hup (c := Q * C₀) ?_ m₈ hn₀.le
      rw [mul_assoc]
      exact q₃.trans (mul_le_mul_of_nonneg_left (f₁.trans hU₀) hQ)
    hal := by rw [abs_of_pos hα]; exact m₁₁
    hq := hcool
    hgp := h₁.trans m₉
    hgpy := by
      rw [abs_mul]
      exact mul_le_mul (h₂.trans m₉) f₃ (abs_nonneg _) (by linarith)
    hJu := hJu
    hJS := hup hflux.2 m₁₂ (add_nonneg f₈ f₁₀)
    hz2y := hzz }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine Dat.E_le _ (I.point t y) (I.k t) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  cases w
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- The terms with `k` in the space integral. -/
lemma extra_bound (I : StageSlab P C₀) (hC : 0 ≤ C₀) {D : ℝ} (hD : 0 < D) (hw : I.Waves D)
    {t : ℝ} (ht : t ∈ I.times) :
    Integrable (fun y => (I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20) volume ∧
    (∫ y, ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20)) ≤
      ((2 * D) ^ 19 * (2 * C₀) + 2 ^ 19) * (I.Y t + I.X) := by
  have hn := I.n_pos
  have hH := I.size_pos
  let ρ : ℝ → ℝ := fun y => (I.point t y).r
  have hρ₀ : ∀ y, 0 ≤ ρ y := fun y => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hρU : ∀ y, ρ y ≤ 2 * D * I.F.absU t y := by
    intro y
    have h₁ : |I.F.rp P t y| ≤ D * I.F.absU t y := ((hw t ht true).2 y).1
    have h₂ : |I.F.rm P t y| ≤ D * I.F.absU t y := ((hw t ht false).2 y).1
    change |I.F.rp P t y| + |I.F.rm P t y| ≤ _
    linarith only [h₁, h₂]
  have hρn : ∀ y, ρ y ≤ 2 * D * I.n := by
    intro y
    have h₁ : |I.F.rp P t y| ≤ D * I.n := ((hw t ht true).2 y).2.1
    have h₂ : |I.F.rm P t y| ≤ D * I.n := ((hw t ht false).2 y).2.1
    change |I.F.rp P t y| + |I.F.rm P t y| ≤ _
    linarith only [h₁, h₂]
  have hρc : Continuous ρ :=
    ((hw t ht true).1.abs).add ((hw t ht false).1.abs)
  have i₂ : Integrable (fun y => ρ y ^ 20) volume := by
    have h := (I.Y_integrable hD hw ht).const_mul (2 ^ 19)
    refine h.mono' (hρc.pow 20).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hρ₀ y) 20)]
    have h' := add_pow_le (abs_nonneg (I.F.rp P t y)) (abs_nonneg (I.F.rm P t y)) 20
    rw [stage_even_pow, stage_even_pow] at h'
    exact h'
  have b₂ : (∫ y, ρ y ^ 20) ≤ 2 ^ 19 * I.Y t := by
    have h := (I.Y_integrable hD hw ht).const_mul (2 ^ 19)
    unfold Y Flow.Y
    rw [← integral_const_mul]
    refine integral_mono i₂ h fun y => ?_
    have h' := add_pow_le (abs_nonneg (I.F.rp P t y)) (abs_nonneg (I.F.rm P t y)) 20
    rw [stage_even_pow, stage_even_pow] at h'
    exact h'
  let T := (2 * D) ^ 19 * I.n ^ 18
  have hT : 0 ≤ T := by unfold T; positivity
  have j₁ := (I.absU_L2 ht).2.const_mul (I.size ^ 2)
  have j₂ := (I.U_L2 ht 1).2
  have hg : Integrable (fun y => T * (I.size ^ 2 * I.F.absU t y ^ 2 + I.F.absDU 1 t y ^ 2)) volume :=
    (j₁.add j₂).const_mul T
  have hpt : ∀ y, I.size * (ρ y ^ 19 * I.F.absDU 1 t y) ≤
      T * (I.size ^ 2 * I.F.absU t y ^ 2 + I.F.absDU 1 t y ^ 2) := by
    intro y
    have hd₀ : 0 ≤ I.F.absDU 1 t y := (field_parts I.F t y).2.2.2.2.1
    have hu₀ : 0 ≤ I.F.absU t y := by unfold Flow.absU; positivity
    have h₁ : ρ y ^ 19 ≤ (2 * D * I.n) ^ 18 * (2 * D * I.F.absU t y) := by
      rw [show (19 : ℕ) = 18 + 1 by decide, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (hρ₀ y) (hρn y) 18) (hρU y) (hρ₀ y) (by positivity)
    have h₂ : I.size * I.F.absU t y * I.F.absDU 1 t y ≤
        I.size ^ 2 * I.F.absU t y ^ 2 + I.F.absDU 1 t y ^ 2 := by
      nlinarith only [sq_nonneg (I.size * I.F.absU t y - I.F.absDU 1 t y),
        sq_nonneg (I.size * I.F.absU t y), sq_nonneg (I.F.absDU 1 t y)]
    calc
      _ ≤ I.size * (((2 * D * I.n) ^ 18 * (2 * D * I.F.absU t y)) * I.F.absDU 1 t y) := by gcongr
      _ = T * (I.size * I.F.absU t y * I.F.absDU 1 t y) := by unfold T; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hT
  have hUm : Measurable (I.F.absDU 1 t) := (I.U_L2 ht 1).1
  have i₁' : Integrable (fun y => I.size * (ρ y ^ 19 * I.F.absDU 1 t y)) volume := by
    refine hg.mono' ((hρc.measurable.pow_const 19).mul hUm |>.const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hd₀ : 0 ≤ I.F.absDU 1 t y := (field_parts I.F t y).2.2.2.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hH.le (mul_nonneg (pow_nonneg (hρ₀ y) 19) hd₀))]
    exact hpt y
  have i₁ : Integrable (fun y => ρ y ^ 19 * I.F.absDU 1 t y) volume := by
    have h := i₁'.const_mul I.size⁻¹
    refine h.congr (Eventually.of_forall fun y => ?_)
    change I.size⁻¹ * (I.size * (ρ y ^ 19 * I.F.absDU 1 t y)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
  have b₁ : (∫ y, ρ y ^ 19 * I.F.absDU 1 t y) ≤ (2 * D) ^ 19 * (2 * C₀) * I.X := by
    have h := integral_mono i₁' hg hpt
    rw [integral_const_mul, integral_const_mul, integral_add j₁ j₂, integral_const_mul] at h
    have h₁ := mul_le_mul_of_nonneg_left (I.h.U_sq t (I.mem_near ht)) (sq_nonneg I.size)
    have h₂ := I.DU_sq_bound hC ht
    unfold sq at h₁ h₂
    have h₃ : T * (I.size ^ 2 * (∫ y, I.F.absU t y ^ 2) + ∫ y, I.F.absDU 1 t y ^ 2) ≤
        T * (2 * C₀ * I.size ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) hT
    apply le_of_mul_le_mul_left _ hH
    refine (h.trans h₃).trans (le_of_eq ?_)
    change T * (2 * C₀ * I.size ^ 2) = I.size * ((2 * D) ^ 19 * (2 * C₀) * (I.n ^ 18 * I.size))
    unfold T
    ring
  refine ⟨i₁.add i₂, ?_⟩
  have e : (∫ y, (ρ y ^ 19 * I.F.absDU 1 t y + ρ y ^ 20)) = _ := integral_add i₁ i₂
  change (∫ y, (ρ y ^ 19 * I.F.absDU 1 t y + ρ y ^ 20)) ≤ _
  rw [e]
  have hX := I.X_nonneg
  have hY := I.Y_nonneg t
  have p₁ : 0 ≤ (2 * D) ^ 19 * (2 * C₀) * I.Y t := by positivity
  have p₂ : 0 ≤ (2 : ℝ) ^ 19 * I.X := by positivity
  linarith only [b₁, b₂, p₁, p₂]

end StageSlab

end StageWork

end DiffusionWaves
