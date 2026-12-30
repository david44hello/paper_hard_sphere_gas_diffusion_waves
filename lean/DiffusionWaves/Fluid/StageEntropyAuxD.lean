-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.StageEntropyAuxB

public import DiffusionWaves.Fluid.StageEntropyAuxC

public import Mathlib

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter

open scoped Topology

namespace StageWork

open MeetWork SupWork MeetWork.AcousticAux

variable {P : FluidPar} {C₀ : ℝ} {K : Set ℝ}

/-- The parts of the bound for the small terms that the products of waves do not use. -/
lemma stage_err_extra (v : StagePoint) (h₁ : 0 ≤ v.n) (h₂ : 0 ≤ v.U) (h₃ : 0 ≤ v.U₂) (h₄ : 0 ≤ v.R)
    (h₅ : 0 ≤ v.J) (h₆ : 0 ≤ v.z) (h₈ : 0 ≤ v.Λ) :
    v.n ^ 18 * v.U * v.R ≤ v.total.err ∧
    (|v.p| ^ 18 * |v.dp| * (v.z * v.Λ) ≤ v.total.err ∧ |v.p| ^ 18 * |v.dp| * |v.u₂| ≤ v.total.err) ∧
    (|v.m| ^ 18 * |v.dm| * (v.z * v.Λ) ≤ v.total.err ∧ |v.m| ^ 18 * |v.dm| * |v.u₂| ≤ v.total.err) := by
  have eA : v.termA.err = v.n ^ 19 * v.U * v.J + v.n ^ 18 * v.U * v.R +
      v.n ^ 18 * v.U₂ * v.J + v.n ^ 19 * |v.src| := by
    simp only [StagePoint.termA, Charge.direct]
    exact abs_of_nonneg (by positivity)
  have eC : v.termC.err = |v.p| ^ 18 * |v.dp| * (v.z * v.Λ) + |v.p| ^ 18 * |v.dp| * |v.u₂| +
      (|v.m| ^ 18 * |v.dm| * (v.z * v.Λ) + |v.m| ^ 18 * |v.dm| * |v.u₂|) := by
    simp only [StagePoint.termC, StagePoint.termC', Charge.join, Charge.direct, Charge.product,
      abs_mul, abs_pow, abs_of_nonneg h₆, abs_of_nonneg h₈]
    ring
  have eB : 0 ≤ v.termB.err := abs_nonneg _
  have eD : 0 ≤ v.termD.err := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have eE : 0 ≤ v.termE.err := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg h₁ (sq_nonneg _))
  have eF : 0 ≤ v.termF.err := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have eG : 0 ≤ v.termG.err := abs_nonneg _
  have eH : 0 ≤ v.termH.err := abs_nonneg _
  have e : v.total.err = v.termA.err + v.termB.err + v.termC.err + v.termD.err + v.termE.err +
      v.termF.err + v.termG.err + v.termH.err := rfl
  have a₁ : 0 ≤ v.n ^ 19 * v.U * v.J := by positivity
  have a₂ : 0 ≤ v.n ^ 18 * v.U * v.R := by positivity
  have a₃ : 0 ≤ v.n ^ 18 * v.U₂ * v.J := by positivity
  have a₄ : 0 ≤ v.n ^ 19 * |v.src| := by positivity
  have c₁ : 0 ≤ |v.p| ^ 18 * |v.dp| * (v.z * v.Λ) := by positivity
  have c₂ : 0 ≤ |v.p| ^ 18 * |v.dp| * |v.u₂| := by positivity
  have c₃ : 0 ≤ |v.m| ^ 18 * |v.dm| * (v.z * v.Λ) := by positivity
  have c₄ : 0 ≤ |v.m| ^ 18 * |v.dm| * |v.u₂| := by positivity
  rw [e, eA, eC]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith only [eB, eD, eE, eF, eG, eH, a₁, a₂, a₃, a₄, c₁, c₂, c₃, c₄]

namespace StageSlab

/-- All functions at one point have the sizes that the pointwise estimates use. -/
lemma exists_dat_full (P : FluidPar) {C₀ D : ℝ} (hC : 1 ≤ C₀) (hD : 0 < D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (I : StageSlab P C₀), C₀ * I.n ≤ 1 / 2 → I.Waves D →
      ∀ K, I.Good K → ∀ t ∈ K, t ∈ I.times → ∀ (w : Bool) (y : ℝ), ∃ v : Dat M,
        (v.n = I.n ∧ v.U = I.F.absDU 1 t y ∧ v.R = I.F.absDR 0 t y ∧ v.Λ = I.Λ) ∧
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
    hz2y := hzz }, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine Dat.E_le _ (I.point t y) (I.k t) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  cases w
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- The relations between the derivatives of the waves and of the fields. -/
lemma wave_relations (I : StageSlab P C₀) (w : Bool) {s : ℝ} (hs : s ∈ Ioo (I.t₀ - 1) I.b) (y : ℝ) :
    dy I.F.u s y = (dy (I.wave w) s y + dy (I.wave (!w)) s y) / 2 ∧
    heatf P (I.F.p' s y) * (dy I.F.p s y / I.F.p s y) =
      (P.γ - 1) * (stageSign w * (dy (I.wave w) s y - dy (I.wave (!w)) s y) / 2) := by
  have e₁ := I.wave_dy w hs y
  have e₂ := I.wave_dy (!w) hs y
  rw [sign_not] at e₂
  have hp := I.h.solves.p_pos s hs y
  have ha : deriv (stageAmp P) (I.F.p' s y) * P.sound (I.F.p' s y + 1) = 1 :=
    amp_deriv P (I.pressure_gt hs y)
  have hp1 : I.F.p' s y + 1 = I.F.p s y := sub_add_cancel _ _
  refine ⟨by rw [e₁, e₂]; ring, ?_⟩
  rw [e₁, e₂, (meet_pressure_smooth I.h.solves).2 s hs y]
  unfold heatf
  rw [hp1] at ha ⊢
  have hc := sound_pos P hp
  have hd : deriv (stageAmp P) (I.F.p' s y) = (P.sound (I.F.p s y))⁻¹ :=
    eq_inv_of_mul_eq_one_left ha
  rw [hd]
  have hσ : stageSign w * stageSign w = 1 := by
    rcases sign_sq w with h | h <;> rw [h] <;> norm_num
  have h₁ : (P.γ - 1) * I.F.p s y / P.sound (I.F.p s y) * (dy I.F.p' s y / I.F.p s y) =
      (P.γ - 1) * ((P.sound (I.F.p s y))⁻¹ * dy I.F.p' s y) := by
    have h₀ := hp.ne'
    have h₂ := hc.ne'
    field_simp
  rw [h₁]
  linear_combination (-(P.γ - 1) * ((P.sound (I.F.p s y))⁻¹ * dy I.F.p' s y)) * hσ

/-- All functions of the energy at one point have the sizes that the pointwise estimates use. -/
lemma exists_datE (B : StageSetup P C₀) {D : ℝ} (hC : 1 ≤ C₀) (hD : 0 < D) :
    ∃ M N : ℝ, ∀ (I : StageSlab P C₀), C₀ * I.n ≤ 1 / 2 → I.Waves D →
      ∀ K, I.Good K → I.Inside B K → ∀ t ∈ K, t ∈ I.times → ∀ (w : Bool) (y : ℝ), ∃ v : DatE M N,
        (v.σ = stageSign w ∧ v.r = I.wave w t y ∧
          v.ry = dy (I.wave w) t y ∧ v.my = dy (I.wave (!w)) t y) ∧
        (v.S = I.F.S t y ∧ v.uy = dy I.F.u t y ∧ v.src = I.F.src t y ∧ v.z = I.z t y ∧
          v.W = I.weight w t y ∧ v.Wt = I.weightT w t y) ∧
        (v.c = soundf P (I.F.p' t y) ∧ v.cs = Real.sqrt P.γ ∧ v.al = P.α ∧ v.q = I.coolf t y ∧
          v.gp = heatf P (I.F.p' t y) ∧
          v.gpy = deriv (heatf P) (I.F.p' t y) * dy I.F.p' t y ∧
          v.Ju = meetJu P I.F t y ∧ v.JS = meetEntropyFlux P I.F t y) ∧
        (v.e = I.at₂ w B.η t y ∧ v.ea = I.at₂ w (dt B.η) t y ∧ v.eb = I.at₂ w (dy B.η) t y ∧
          v.eaa = I.at₂ w (dt (dt B.η)) t y ∧ v.eab = I.at₂ w (dt (dy B.η)) t y ∧
          v.ebb = I.at₂ w (dy (dy B.η)) t y ∧ v.xi = I.at₂ w B.ξ t y) ∧
        (v.κ = 1 / P.cp ∧ v.mu = P.μ₁ ∧ v.gm = P.γ - 1) ∧
        v.E2 ≤ 4 * ((I.point t y).total.err +
          I.k t * ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20)) := by
  have hC₀ : 0 ≤ C₀ := by linarith
  obtain ⟨M, hM, hdat⟩ := exists_dat_full P hC hD
  have hρ := B.ρ_pos
  have hG := abs_nonneg B.G
  have hGρ : 0 ≤ |B.G| * B.ρ := by positivity
  have hM₀ : 0 ≤ M := by linarith
  let N := 1 + |B.G| + |B.G| * B.ρ + (2 * M + M ^ 2)
  have n₁ : |B.G| ≤ N := by unfold N; nlinarith only [hM₀, hG, hGρ, sq_nonneg M]
  have n₂ : 1 + |B.G| * B.ρ ≤ N := by unfold N; nlinarith only [hM₀, hG, hGρ, sq_nonneg M]
  have n₃ : 2 * M + M ^ 2 ≤ N := by unfold N; nlinarith only [hM₀, hG, hGρ, sq_nonneg M]
  clear_value N
  refine ⟨M, N, ?_⟩
  intro I hn hw K hK hi t htK ht w y
  have hs := hK.2.1 htK
  obtain ⟨v, ⟨d₁, d₂, d₃, d₄⟩, ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩,
    ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩, hE⟩ := hdat I hn hw K hK t htK ht w y
  obtain ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩, m₅, m₆, m₇⟩ := B.sizes (hi.mem htK w y)
  rw [abs_first, abs_second] at m₁ m₂ m₃ m₄ m₅ m₆ m₇
  let T := |I.wave w t y| + |I.wave (!w) t y|
  have hT : 0 ≤ T := by unfold T; positivity
  have hT' : T ≤ B.ρ := by
    unfold T
    linarith only [hi t htK w y, hi t htK (!w) y]
  have up : ∀ {x : ℝ} {j : ℕ}, x ≤ |B.G| * T ^ j → x ≤ N * T ^ j :=
    fun h => h.trans (mul_le_mul_of_nonneg_right n₁ (pow_nonneg hT _))
  have m₀ : |I.at₂ w B.η t y| ≤ N * T ^ 20 := by
    have h₁ := abs_add_le (B.η (I.first w t y) (I.second w t y) - I.first w t y ^ 20)
      (I.first w t y ^ 20)
    rw [sub_add_cancel, abs_pow, abs_first] at h₁
    have h₂ : |I.wave w t y| ^ 20 ≤ T ^ 20 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 20
    have h₃ : T ^ 21 ≤ B.ρ * T ^ 20 := by
      rw [pow_succ' T 20]
      exact mul_le_mul_of_nonneg_right hT' (pow_nonneg hT 20)
    have h₄ := mul_le_mul_of_nonneg_left h₃ hG
    have h₅ := mul_le_mul_of_nonneg_right n₂ (pow_nonneg hT 20)
    change |B.η (I.first w t y) (I.second w t y)| ≤ _
    change _ ≤ |B.G| * T ^ 21 at m₁
    linarith only [h₁, h₂, h₄, h₅, m₁]
  have hcp : 1 < P.cp := by
    unfold FluidPar.cp
    rw [one_lt_div (by linarith [P.one_lt_γ])]
    linarith
  obtain ⟨⟨f₁, f₂⟩, ⟨f₃, f₄, f₅⟩, f₆, f₇, f₈, f₉, f₁₀⟩ := field_parts I.F t y
  obtain ⟨hU₀, hU₁⟩ := I.U_bound hC₀ ht y
  have hS₁ : |I.F.S t y| ≤ 1 / 2 := f₂.trans (hU₀.trans hn)
  have hκ : |v.q - v.cs * (1 / P.cp) * v.S| ≤ N * (v.n * |v.S|) := by
    let x := -(I.F.S t y / P.cp)
    have j₁ : |x| ≤ |I.F.S t y| := by
      unfold x
      rw [abs_neg, abs_div, abs_of_pos (by linarith : 0 < P.cp)]
      exact div_le_self (abs_nonneg _) hcp.le
    have j₂ := Real.abs_exp_sub_one_le (x := x) (by linarith only [j₁, hS₁])
    have j₃ := Real.abs_exp_sub_one_sub_id_le (x := x) (by linarith only [j₁, hS₁])
    have e : v.q - v.cs * (1 / P.cp) * v.S =
        -((v.c - v.cs) * (Real.exp x - 1)) - v.cs * (Real.exp x - 1 - x) := by
      rw [c₄, c₁, b₁]
      unfold coolf x
      ring
    have k₁ : |(v.c - v.cs) * (Real.exp x - 1)| ≤ (M * v.n) * (2 * |v.S|) := by
      rw [abs_mul]
      refine mul_le_mul v.hd ?_ (abs_nonneg _) (mul_nonneg hM₀ v.n0)
      rw [b₁]
      linarith only [j₁, j₂]
    have k₂ : |v.cs * (Real.exp x - 1 - x)| ≤ M * ((M * v.n) * |v.S|) := by
      rw [abs_mul]
      refine mul_le_mul v.hcs (j₃.trans ?_) (abs_nonneg _) hM₀
      rw [← sq_abs, pow_two]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (mul_nonneg hM₀ v.n0)
      · rw [← b₁] at j₁
        exact j₁.trans v.hS
      · rw [b₁]
        exact j₁
    have k₃ := mul_le_mul_of_nonneg_right n₃ (mul_nonneg v.n0 (abs_nonneg v.S))
    have k₄ := abs_sub (-((v.c - v.cs) * (Real.exp x - 1))) (v.cs * (Real.exp x - 1 - x))
    rw [abs_neg] at k₄
    rw [e]
    linarith only [k₁, k₂, k₃, k₄]
  obtain ⟨r₁, r₂⟩ := I.wave_relations w hs y
  have hRS : |I.F.RS t y| ≤ I.F.absDR 0 t y := by
    change |I.F.RS t y| ≤ |I.F.Ru t y| + |I.F.R₁ t y| + |I.F.R₂ t y| + |I.F.RS t y|
    linarith only [abs_nonneg (I.F.R₁ t y), abs_nonneg (I.F.R₂ t y), abs_nonneg (I.F.Ru t y)]
  refine ⟨{
    toDat := v
    e := I.at₂ w B.η t y, ea := I.at₂ w (dt B.η) t y, eb := I.at₂ w (dy B.η) t y
    eaa := I.at₂ w (dt (dt B.η)) t y, eab := I.at₂ w (dt (dy B.η)) t y
    ebb := I.at₂ w (dy (dy B.η)) t y, xi := I.at₂ w B.ξ t y
    κ := 1 / P.cp, mu := P.μ₁, gm := P.γ - 1
    Ru := I.F.Ru t y, RS := I.F.RS t y, pp := dy I.F.p t y / I.F.p t y
    uu := P.α * (dy^[2] I.F.u) t y
    he := by rw [a₂, a₃]; exact m₀
    hea := by rw [a₁, a₂, a₃]; exact up m₃
    heb := by rw [a₂, a₃]; exact up m₄
    heaa := by rw [a₁, a₂, a₃]; exact up m₅
    heab := by rw [a₂, a₃]; exact up m₆
    hebb := by rw [a₂, a₃]; exact up m₇
    hxi := by rw [a₁, a₂, a₃, c₂]; exact up m₂
    hκ := hκ
    hRu := by rw [d₃]; exact f₇
    hRS := by rw [d₃]; exact hRS
    euy := by rw [b₄, a₄, a₅]; exact r₁
    eJu := by rw [c₇, b₄]; rfl
    eJS := by rw [c₈, c₃, b₂]; rfl
    egp := by rw [c₅, a₁, a₄, a₅]; exact r₂
    esu := by
      rw [b₂, b₃, meet_st_space I.h.solves hs y]
      exact (add_sub_cancel_right _ _).symm }, ⟨a₁, a₂, a₄, a₅⟩,
    ⟨b₁, b₄, b₅, b₆, b₇, b₈⟩, ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  have hz₀ : 0 ≤ I.z t y := div_nonneg (abs_nonneg _) I.Λ_pos.le
  have hx := stage_err_extra (I.point t y) I.n_pos.le f₈ f₉ f₁₀ (add_nonneg f₈ f₁₀) hz₀ I.Λ_pos.le
  have hk : 0 ≤ I.k t * ((I.point t y).r ^ 19 * I.F.absDU 1 t y + (I.point t y).r ^ 20) := by
    have h₁ := I.k_nonneg t
    have h₂ : 0 ≤ (I.point t y).r := add_nonneg (abs_nonneg _) (abs_nonneg _)
    positivity
  obtain ⟨x₁, ⟨x₂, x₃⟩, x₄, x₅⟩ := hx
  change v.E + v.n ^ 18 * v.U * v.R + |v.r| ^ 18 * |v.ry| * (v.z * v.Λ) +
    |v.r| ^ 18 * |v.ry| * |P.α * (dy^[2] I.F.u) t y| ≤ _
  rw [d₁, d₂, d₃, d₄, a₂, a₄, b₆]
  have y₁ : I.n ^ 18 * I.F.absDU 1 t y * I.F.absDR 0 t y ≤ (I.point t y).total.err := x₁
  have y₂ : |I.wave w t y| ^ 18 * |dy (I.wave w) t y| * (I.z t y * I.Λ) ≤
      (I.point t y).total.err := by
    cases w
    · exact x₄
    · exact x₂
  have y₃ : |I.wave w t y| ^ 18 * |dy (I.wave w) t y| * |P.α * (dy^[2] I.F.u) t y| ≤
      (I.point t y).total.err := by
    cases w
    · exact x₅
    · exact x₃
  linarith only [hE, y₁, y₂, y₃, hk]

end StageSlab

end StageWork

end DiffusionWaves
