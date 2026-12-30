-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxF

public import DiffusionWaves.Fluid.PrimitivesConvergeAuxQ

@[expose] public section

namespace DiffusionWaves

namespace PConv

open MeasureTheory Set Filter

open scoped Topology

/-- The bound of the bracket in the equation of `exp (-r Z₁)`. -/
lemma sound_num {p d J N ζ ζ' core eu eS sr pr z Vy W₁ cr C k M η h₈ r l B : ℝ}
    (hp : 0 ≤ p) (hJ : 0 ≤ J) (hN : 0 ≤ N) (hζ : 0 ≤ ζ) (hζ' : 0 ≤ ζ') (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hh : 0 ≤ h₈) (hr : 0 ≤ r)
    (hcore : |core + h₈ * z ^ 2| ≤ η * N ^ 2 + M * cr + M * (N * J)) (hz : |z| ≤ M * N)
    (hVy : |Vy| ≤ k * J) (hW : |W₁| ≤ k * J) (heu : |eu| ≤ |C| * (N * J) + ζ)
    (heS : |eS| ≤ |C| * (N * J) + ζ') (hsr : |sr| ≤ |C| * J ^ 2) :
    |p * ((core + eu + l * eS + B * sr + l * pr) + h₈ * (z + Vy) ^ 2 + r * ((z + Vy) * W₁)) - d * W₁| ≤
      η * (p * N ^ 2) + (M * (p * cr) + (|l| * (p * |pr|) +
        (M + 2 * h₈ * M * k + h₈ * k ^ 2 + |C| + |l| * |C| + 1 + |l| + |B| * |C| + r * M * k + r * k ^ 2 + k) *
          ((|d| * J + p * N * J + p * J ^ 2 + p * ζ) + (|d| * J + p * N * J + p * J ^ 2 + p * ζ')))) := by
  have hC := abs_nonneg C
  have hl := abs_nonneg l
  have hB := abs_nonneg B
  have s₁ : |2 * z * Vy + Vy ^ 2| ≤ 2 * M * k * (N * J) + k ^ 2 * J ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg Vy)]
    have i₁ : |z| * |Vy| ≤ (M * N) * (k * J) := mul_le_mul hz hVy (abs_nonneg _) (by positivity)
    have i₂ : Vy ^ 2 ≤ (k * J) ^ 2 := by
      rw [← sq_abs Vy]
      exact pow_le_pow_left₀ (abs_nonneg _) hVy 2
    linarith
  have s₂ : |(z + Vy) * W₁| ≤ M * k * (N * J) + k ^ 2 * J ^ 2 := by
    rw [abs_mul]
    have i₁ := mul_le_mul ((abs_add_le z Vy).trans (add_le_add hz hVy)) hW (abs_nonneg _)
      (by positivity)
    linarith
  have hid : (core + eu + l * eS + B * sr + l * pr) + h₈ * (z + Vy) ^ 2 + r * ((z + Vy) * W₁) =
      (core + h₈ * z ^ 2) + h₈ * (2 * z * Vy + Vy ^ 2) + eu + l * eS + B * sr + l * pr +
        r * ((z + Vy) * W₁) := by ring
  have hX : |(core + eu + l * eS + B * sr + l * pr) + h₈ * (z + Vy) ^ 2 + r * ((z + Vy) * W₁)| ≤
      (η * N ^ 2 + M * cr + M * (N * J)) + h₈ * (2 * M * k * (N * J) + k ^ 2 * J ^ 2) +
        (|C| * (N * J) + ζ) + |l| * (|C| * (N * J) + ζ') + |B| * (|C| * J ^ 2) + |l| * |pr| +
          r * (M * k * (N * J) + k ^ 2 * J ^ 2) := by
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans (add_le_add ?_ heu)
          refine (abs_add_le _ _).trans (add_le_add hcore ?_)
          rw [abs_mul, abs_of_nonneg hh]
          exact mul_le_mul_of_nonneg_left s₁ hh
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left heS hl
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hsr hB
    · rw [abs_mul, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left s₂ hr
  have h₁ := mul_le_mul_of_nonneg_left hX hp
  have h₂ := mul_le_mul_of_nonneg_left hW (abs_nonneg d)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul d, abs_of_nonneg hp]
  refine (add_le_add h₁ h₂).trans ?_
  obtain ⟨L, hL⟩ : ∃ L, L = M + 2 * h₈ * M * k + h₈ * k ^ 2 + |C| + |l| * |C| + 1 + |l| + |B| * |C| +
    r * M * k + r * k ^ 2 + k := ⟨_, rfl⟩
  rw [← hL]
  have t₁ : 0 ≤ h₈ * M * k := by positivity
  have t₂ : 0 ≤ h₈ * k ^ 2 := by positivity
  have t₃ : 0 ≤ |l| * |C| := by positivity
  have t₄ : 0 ≤ |B| * |C| := by positivity
  have t₅ : 0 ≤ r * M * k := by positivity
  have t₆ : 0 ≤ r * k ^ 2 := by positivity
  have a₁ : 0 ≤ p * N * J := by positivity
  have a₂ : 0 ≤ p * J ^ 2 := by positivity
  have a₃ : 0 ≤ p * ζ := by positivity
  have a₄ : 0 ≤ p * ζ' := by positivity
  have a₅ : 0 ≤ |d| * J := by positivity
  have hL₀ : 0 ≤ L := by rw [hL]; positivity
  have c₁ := mul_le_mul_of_nonneg_right
    (show M + 2 * h₈ * M * k + |C| + |l| * |C| + r * M * k ≤ L by rw [hL]; linarith) a₁
  have c₂ := mul_le_mul_of_nonneg_right
    (show h₈ * k ^ 2 + |B| * |C| + r * k ^ 2 ≤ L by rw [hL]; linarith) a₂
  have c₃ := mul_le_mul_of_nonneg_right (show 1 ≤ L by rw [hL]; linarith) a₃
  have c₄ := mul_le_mul_of_nonneg_right (show |l| ≤ L by rw [hL]; linarith) a₄
  have c₅ := mul_le_mul_of_nonneg_right (show k ≤ L by rw [hL]; linarith) a₅
  have d₁ := mul_nonneg hL₀ a₁
  have d₂ := mul_nonneg hL₀ a₂
  have d₅ := mul_nonneg hL₀ a₅
  linarith

/-- The correction of the primitive of the sound wave. -/
noncomputable def sV (P : FluidPar) (F : Flow) (n m : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  lsqA P * F.u s y + lsqB P * F.S s y + (-1) * n s y + (-lsqRatio P) * m s y

/-- The flux that is left after the correction. -/
noncomputable def sW (P : FluidPar) (F : Flow) (n n' m m' : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  lsqA P * psdJu P F s y + lsqB P * psdJS P F s y + (-P.D) * dy (sV P F n m) s y +
    n' s y + (-Real.sqrt P.γ) * n s y + lsqRatio P * m' s y + (-(lsqRatio P * Real.sqrt P.γ)) * m s y

noncomputable def k₁ (P : FluidPar) (C : ℝ) : ℝ := |lsqA P| + |lsqB P| + |C| + |lsqRatio P| * |C|

noncomputable def kW (P : FluidPar) (C : ℝ) : ℝ :=
  |lsqA P| * (P.μ₁ + 1) + |lsqB P| * (3 * P.α + 1) + P.D * k₁ P C + |C| + Real.sqrt P.γ * |C| +
    |lsqRatio P| * |C| + |lsqRatio P| * Real.sqrt P.γ * |C| + k₁ P C

lemma k_nonneg (P : FluidPar) (C : ℝ) : 0 ≤ k₁ P C ∧ k₁ P C ≤ kW P C := by
  have h₁ := P.μ₁_pos
  have h₂ := P.α_pos
  have h₃ := lsq_D_pos P
  have h₄ : 0 ≤ k₁ P C := by unfold k₁; positivity
  refine ⟨h₄, ?_⟩
  unfold kW
  exact le_add_of_nonneg_left (by positivity)

/-- The bracket in the equation of the corrected primitive of the sound wave. -/
lemma sound_bracket {P : FluidPar} {T : ℝ} {F : Flow} (hF : F.Solves P (Ioi (T - 1)))
    {n n' m m' : ℝ → ℝ → ℝ} (hn : lsqAlg P T F n) (hn' : lsqAlg P T F n')
    (hm : lsqAlg P T F m) (hm' : lsqAlg P T F m') {V W : ℝ → ℝ → ℝ}
    (hVd : V = fun s y => lsqA P * F.u s y + lsqB P * F.S s y + (-1) * n s y + (-lsqRatio P) * m s y)
    (hWd : W = fun s y => lsqA P * psdJu P F s y + lsqB P * psdJS P F s y + (-P.D) * dy V s y +
      n' s y + (-Real.sqrt P.γ) * n s y + lsqRatio P * m' s y + (-(lsqRatio P * Real.sqrt P.γ)) * m s y)
    (s : ℝ) (hs : s ∈ Ioi (T - 1)) (y : ℝ) (pr : ℝ) :
    lsqFlux P F s y + lsqRatio P * pr + dt V s y + Real.sqrt P.γ * (F.z P 0 s y + dy V s y) -
        P.D * (dy (F.z P 0) s y + dy (dy V) s y) - dy W s y =
      lsqCore P F (fun _ _ => 0) s y + (F.Ru s y - dt n s y - dy n' s y) +
        lsqRatio P * (F.RS s y - dt m s y - dy m' s y) + lsqB P * F.src s y + lsqRatio P * pr ∧
    dy V s y = lsqA P * dy F.u s y + lsqB P * dy F.S s y + (-1) * dy n s y + (-lsqRatio P) * dy m s y := by
  obtain ⟨hu, hS, hp, hτ, hz, h₁, h₂, h₃⟩ := psd_algs hF
  have hV : lsqAlg P T F V := by
    rw [hVd]
    exact .add (.add (.add (.mul (.const _) hu) (.mul (.const _) hS)) (.mul (.const _) hn))
      (.mul (.const _) hm)
  have hVy := (lsq_alg_closed hF hV).2
  have ut := psd_alg_d hF hu hs y
  have St := psd_alg_d hF hS hs y
  have nt := psd_alg_d hF hn hs y
  have mt := psd_alg_d hF hm hs y
  have v₁ : dt V s y = lsqA P * dt F.u s y + lsqB P * dt F.S s y + (-1) * dt n s y +
      (-lsqRatio P) * dt m s y := by
    rw [hVd]
    exact (((ut.1.const_mul _).add (St.1.const_mul _)).add (nt.1.const_mul _)).add (mt.1.const_mul _) |>.deriv
  have v₂ : dy V s y = lsqA P * dy F.u s y + lsqB P * dy F.S s y + (-1) * dy n s y +
      (-lsqRatio P) * dy m s y := by
    rw [hVd]
    exact (((ut.2.const_mul _).add (St.2.const_mul _)).add (nt.2.const_mul _)).add (mt.2.const_mul _) |>.deriv
  have v₃ : dy W s y = lsqA P * dy (psdJu P F) s y + lsqB P * dy (psdJS P F) s y +
      (-P.D) * dy (dy V) s y + dy n' s y + (-Real.sqrt P.γ) * dy n s y + lsqRatio P * dy m' s y +
        (-(lsqRatio P * Real.sqrt P.γ)) * dy m s y := by
    rw [hWd]
    exact ((((((((psd_alg_d hF h₁ hs y).2.const_mul _).add ((psd_alg_d hF h₂ hs y).2.const_mul _)).add
      ((psd_alg_d hF hVy hs y).2.const_mul _)).add (psd_alg_d hF hn' hs y).2).add
        (nt.2.const_mul _)).add ((psd_alg_d hF hm' hs y).2.const_mul _)).add (mt.2.const_mul _)).deriv
  refine ⟨?_, v₂⟩
  have e₁ : dt F.u s y + dy F.p s y = dy (psdJu P F) s y := hF.eq_u s hs y
  have e₂ : dt F.S s y = dy (psdJS P F) s y + F.src s y := hF.eq_S s hs y
  rw [v₁, v₃, v₂, ← e₁, e₂]
  unfold lsqFlux lsqCore lsqRatio
  ring

section Late

variable {P : FluidPar} {C T : ℝ} {F : Flow} {J : ℝ → ℝ → ℝ}

/-- The flux of the sound wave tends to zero at the left end. -/
lemma flux_bot (hF : F.Solves P (Ioi (T - 1))) {s : ℝ} (hs : s ∈ Ioi (T - 1)) :
    Tendsto (lsqFlux P F s) atBot (𝓝 0) := by
  have h₁ := tame_bot hF.tame_u 1 hs
  have h₂ := tame_bot hF.tame_Ru 0 hs
  have h₃ := tame_bot hF.tame_p 0 hs
  have h₄ := tame_bot hF.tame_S 1 hs
  have h₅ := tame_bot hF.tame_p 1 hs
  have h₆ := tame_bot hF.tame_RS 0 hs
  have h₇ := tame_bot hF.tame_u 0 hs
  have h₈ : Tendsto (F.p s) atBot (𝓝 1) := by
    have h := h₃.add_const 1
    rw [zero_add] at h
    refine h.congr fun y => ?_
    simp [Flow.p']
  have h₉ : Tendsto (dy F.p s) atBot (𝓝 0) :=
    h₅.congr fun y => (lsq_z_deriv hF s hs y).1
  have h := (((h₁.const_mul P.μ₁).add h₂).sub h₃).add
    ((((h₄.add (h₉.div h₈ one_ne_zero)).const_mul P.α).add h₆).const_mul (Real.sqrt P.γ / P.cp)) |>.sub
      (h₇.const_mul (Real.sqrt P.γ))
  simp only [mul_zero, add_zero, sub_zero, zero_div] at h
  exact h

lemma four {P : FluidPar} {C u S n m b₁ b₂ : ℝ} (e₁ : |u| ≤ b₁) (e₂ : |S| ≤ b₁) (e₃ : |n| ≤ |C| * b₂)
    (e₄ : |m| ≤ |C| * b₂) (e₅ : b₁ ≤ b₂) :
    |lsqA P * u + lsqB P * S + (-1) * n + (-lsqRatio P) * m| ≤ k₁ P C * b₂ := by
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_one, one_mul]
  have f₁ := mul_le_mul_of_nonneg_left (e₁.trans e₅) (abs_nonneg (lsqA P))
  have f₂ := mul_le_mul_of_nonneg_left (e₂.trans e₅) (abs_nonneg (lsqB P))
  have f₄ := mul_le_mul_of_nonneg_left e₄ (abs_nonneg (lsqRatio P))
  unfold k₁
  linarith

lemma four_parts {a b c d B : ℝ} (h : |a| + |b| + |c| + |d| ≤ B) :
    |a| ≤ B ∧ |b| ≤ B ∧ |c| ≤ B ∧ |d| ≤ B := by
  have h₁ := abs_nonneg a
  have h₂ := abs_nonneg b
  have h₃ := abs_nonneg c
  have h₄ := abs_nonneg d
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma five_parts {a b c d e B : ℝ} (h : |a| + |b| + |c| + |d| + |e| ≤ B) :
    |a| ≤ B ∧ |b| ≤ B ∧ |c| ≤ B ∧ |d| ≤ B ∧ |e| ≤ B := by
  have h₁ := abs_nonneg a
  have h₂ := abs_nonneg b
  have h₃ := abs_nonneg c
  have h₄ := abs_nonneg d
  have h₅ := abs_nonneg e
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma sV_bound (hF : F.Solves P (Ioi (T - 1)))
    {n n' m m' : ℝ → ℝ → ℝ} (hn : lsqAlg P T F n) (hn' : lsqAlg P T F n')
    (hm : lsqAlg P T F m) (hm' : lsqAlg P T F m') {s : ℝ} (hs : s ∈ Ioi (T - 1)) {y j : ℝ} (hj : 0 ≤ j)
    (b₁ : |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ |C| * j)
    (b₂ : |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ |C| * j) (hd : F.absDU 1 s y ≤ j) :
    |sV P F n m s y| ≤ k₁ P C * (F.absU s y + j) ∧ |dy (sV P F n m) s y| ≤ k₁ P C * j := by
  obtain ⟨i₁, _, i₂, _⟩ := four_parts b₁
  obtain ⟨i₃, _, i₄, _⟩ := four_parts b₂
  have hN := lsq_U_nonneg F s y
  have hC : |C| * j ≤ |C| * (F.absU s y + j) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  constructor
  · obtain ⟨_, g₁, _, _, g₂⟩ := five_parts (show |F.p' s y| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| +
      |F.S s y| ≤ F.absU s y from le_rfl)
    exact four g₁ g₂ (i₁.trans hC) (i₃.trans hC) (by linarith)
  · rw [(sound_bracket hF hn hn' hm hm' (V := sV P F n m) (W := sW P F n n' m m') rfl rfl s hs y 0).2]
    obtain ⟨_, g₁, _, _, g₂⟩ := five_parts (show |dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| +
      |dy F.w₂ s y| + |dy F.S s y| ≤ j from hd)
    exact four g₁ g₂ i₂ i₄ le_rfl

lemma seven (a b c d e f g : ℝ) : |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact abs_add_le _ _

lemma flux_sizes (hF : F.Solves P (Ioi (T - 1))) {s : ℝ} (hs : s ∈ Ioi (T - 1)) {y j : ℝ} (hj : 0 ≤ j)
    (hu : F.absU s y ≤ 1 / 2) (hd : F.absDU 1 s y ≤ j) (hr : F.absDR 0 s y ≤ j) :
    |psdJu P F s y| ≤ (P.μ₁ + 1) * j ∧ |psdJS P F s y| ≤ (3 * P.α + 1) * j := by
  have hμ := P.μ₁_pos
  have hα := P.α_pos
  obtain ⟨g₀, g₁, _, _, g₂⟩ := five_parts (show |dy F.p' s y| + |dy F.u s y| + |dy F.w₁ s y| +
    |dy F.w₂ s y| + |dy F.S s y| ≤ j from hd)
  rw [(lsq_z_deriv hF s hs y).1] at g₀
  obtain ⟨g₃, _, _, g₄⟩ := four_parts (show |F.Ru s y| + |F.R₁ s y| + |F.R₂ s y| + |F.RS s y| ≤ j from hr)
  obtain ⟨g₅, _⟩ := five_parts (show |F.p s y - 1| + |F.u s y| + |F.w₁ s y| + |F.w₂ s y| +
    |F.S s y| ≤ 1 / 2 from hu)
  have hp₁ : 1 / 2 ≤ F.p s y := by linarith [(abs_le.mp g₅).1]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hμ]
    have := mul_le_mul_of_nonneg_left g₁ hμ.le
    linarith
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hα]
    have i₁ : |dy F.p s y / F.p s y| ≤ 2 * j := by
      rw [abs_div, abs_of_pos (by linarith : 0 < F.p s y), div_le_iff₀ (by linarith)]
      nlinarith
    have i₂ : |dy F.S s y + dy F.p s y / F.p s y| ≤ 3 * j := (abs_add_le _ _).trans (by linarith)
    have := mul_le_mul_of_nonneg_left i₂ hα.le
    linarith

lemma sW_bound (hF : F.Solves P (Ioi (T - 1)))
    {n n' m m' : ℝ → ℝ → ℝ} (hn : lsqAlg P T F n) (hn' : lsqAlg P T F n')
    (hm : lsqAlg P T F m) (hm' : lsqAlg P T F m') {s : ℝ} (hs : s ∈ Ioi (T - 1)) {y j : ℝ} (hj : 0 ≤ j)
    (b₁ : |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ |C| * j)
    (b₂ : |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ |C| * j) (hu : F.absU s y ≤ 1 / 2)
    (hd : F.absDU 1 s y ≤ j) (hr : F.absDR 0 s y ≤ j) :
    |sW P F n n' m m' s y| ≤ kW P C * j := by
  obtain ⟨i₁, i₂, _, _⟩ := four_parts b₁
  obtain ⟨i₃, i₄, _, _⟩ := four_parts b₂
  obtain ⟨w₁, w₂⟩ := flux_sizes hF hs hj hu hd hr
  have w₃ := (sV_bound hF hn hn' hm hm' hs hj b₁ b₂ hd).2
  have hD := lsq_D_pos P
  have hc := Real.sqrt_nonneg P.γ
  refine (seven _ _ _ _ _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_neg, abs_mul (lsqRatio P),
    abs_of_nonneg hc, abs_of_pos hD]
  have f₁ := mul_le_mul_of_nonneg_left w₁ (abs_nonneg (lsqA P))
  have f₂ := mul_le_mul_of_nonneg_left w₂ (abs_nonneg (lsqB P))
  have f₃ := mul_le_mul_of_nonneg_left w₃ hD.le
  have f₅ := mul_le_mul_of_nonneg_left i₁ hc
  have f₆ := mul_le_mul_of_nonneg_left i₄ (abs_nonneg (lsqRatio P))
  have f₇ := mul_le_mul_of_nonneg_left i₃ (mul_nonneg (abs_nonneg (lsqRatio P)) hc)
  have f₈ : 0 ≤ k₁ P C * j := mul_nonneg (k_nonneg P C).1 hj
  unfold kW
  linarith

/-- The constant in front of the linear errors. -/
noncomputable def sL (P : FluidPar) (C M r : ℝ) : ℝ :=
  M + 2 * ((P.γ + 1) / 8) * M * kW P C + (P.γ + 1) / 8 * kW P C ^ 2 + |C| + |lsqRatio P| * |C| + 1 +
    |lsqRatio P| + |lsqB P| * |C| + r * M * kW P C + r * kW P C ^ 2 + kW P C

/-- All errors of the sound wave. -/
noncomputable def sE (P : FluidPar) (F : Flow) (J ζ₁ ζ₂ ξ₁ ξ₂ ψ : ℝ → ℝ → ℝ) (C M η r : ℝ) (s y : ℝ) : ℝ :=
  η * (ψ s y * F.absU s y ^ 2) +
    (M * (ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2)) +
      (|lsqRatio P| * (ψ s y * |psdPrim F.src s y|) +
        sL P C M r * (linE F J ζ₁ ζ₂ ψ s y + linE F J ξ₁ ξ₂ ψ s y)))

lemma sound_point {n n' m m' ζ₁ ζ₂ ξ₁ ξ₂ ψ q : ℝ → ℝ → ℝ} {r g₀ M η w : ℝ} (hF : F.Solves P (Ioi (T - 1)))
    (hn : lsqAlg P T F n) (hn' : lsqAlg P T F n') (hm : lsqAlg P T F m) (hm' : lsqAlg P T F m')
    (hr : 0 < r) (hrD : P.D * r = (P.γ + 1) / 8) (hM : 0 ≤ M) {s : ℝ} (hs : s ∈ Ioi (T - 1)) {y : ℝ}
    (hψ : 0 ≤ ψ s y) (hg : Real.exp (-(r * w)) ≤ g₀) (hJ : 0 ≤ J s y) (hu : F.absU s y ≤ 1 / 2)
    (hd : F.absDU 1 s y ≤ J s y) (hR : F.absDR 0 s y ≤ J s y) (hsr : |F.src s y| ≤ |C| * J s y ^ 2)
    (hq : psdPrim q s y = lsqRatio P * psdPrim F.src s y)
    (hnb : 0 ≤ ζ₁ s y ∧ 0 ≤ ζ₂ s y ∧ |n s y| + |n' s y| + |dy n s y| + |dy n' s y| ≤ |C| * J s y ∧
      |F.Ru s y - dt n s y - dy n' s y| ≤ |C| * (F.absU s y * J s y) + (ζ₁ s y + ζ₂ s y))
    (hmb : 0 ≤ ξ₁ s y ∧ 0 ≤ ξ₂ s y ∧ |m s y| + |m' s y| + |dy m s y| + |dy m' s y| ≤ |C| * J s y ∧
      |F.RS s y - dt m s y - dy m' s y| ≤ |C| * (F.absU s y * J s y) + (ξ₁ s y + ξ₂ s y))
    (hquad : |lsqCore P F (fun _ _ => 0) s y + (P.γ + 1) / 8 * F.z P 0 s y ^ 2| ≤
        η * F.absU s y ^ 2 + M * (F.rm P s y ^ 2 + F.S s y ^ 2) +
          M * (F.absU s y * F.absDU 1 s y) ∧ |F.z P 0 s y| ≤ M * F.absU s y) :
    |ψ s y * (-(r * Real.exp (-(r * w))) *
          (lsqFlux P F s y + psdPrim q s y + dt (sV P F n m) s y +
            Real.sqrt P.γ * (F.z P 0 s y + dy (sV P F n m) s y) -
            P.D * (dy (F.z P 0) s y + dy (dy (sV P F n m)) s y) - dy (sW P F n n' m m') s y) -
          P.D * (r * (r * Real.exp (-(r * w))) * (F.z P 0 s y + dy (sV P F n m) s y) ^ 2) -
          r * (r * Real.exp (-(r * w))) * (F.z P 0 s y + dy (sV P F n m) s y) * sW P F n n' m m' s y) -
        dy ψ s y * (-(r * Real.exp (-(r * w))) * sW P F n n' m m' s y)| ≤
      (r * g₀) * sE P F J ζ₁ ζ₂ ξ₁ ξ₂ ψ C M η r s y := by
  obtain ⟨z₁, z₂, b₁, b₂⟩ := hnb
  obtain ⟨z₃, z₄, b₃, b₄⟩ := hmb
  obtain ⟨hq₁, hq₂⟩ := hquad
  have hN := lsq_U_nonneg F s y
  have hh : 0 ≤ (P.γ + 1) / 8 := by linarith [P.one_lt_γ]
  obtain ⟨hk₁, hk₂⟩ := k_nonneg P C
  have hcr : |lsqCore P F (fun _ _ => 0) s y + (P.γ + 1) / 8 * F.z P 0 s y ^ 2| ≤ η * F.absU s y ^ 2 +
      M * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2) +
        M * (F.absU s y * J s y) := by
    refine hq₁.trans ?_
    have i₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hN) hM
    have i₂ : 0 ≤ M * (F.w₁ s y ^ 2 + F.w₂ s y ^ 2) := by positivity
    linarith
  have hnum := sound_num (p := ψ s y) (d := dy ψ s y) (pr := psdPrim F.src s y) (l := lsqRatio P)
    (B := lsqB P) hψ hJ hN (add_nonneg z₁ z₂) (add_nonneg z₃ z₄) (hk₁.trans hk₂) hM hh hr.le hcr hq₂
    (((sV_bound hF hn hn' hm hm' hs hJ b₁ b₃ hd).2).trans (mul_le_mul_of_nonneg_right hk₂ hJ))
    (sW_bound hF hn hn' hm hm' hs hJ b₁ b₃ hu hd hR) b₂ b₄ hsr
  have hbr := (sound_bracket hF hn hn' hm hm' (V := sV P F n m) (W := sW P F n n' m m') rfl rfl
    s hs y (psdPrim F.src s y)).1
  have hge := Real.exp_pos (-(r * w))
  have hfac : |r * Real.exp (-(r * w))| ≤ r * g₀ := by
    rw [abs_of_pos (mul_pos hr hge)]
    exact mul_le_mul_of_nonneg_left hg hr.le
  have htot := mul_le_mul hfac hnum (abs_nonneg _) ((abs_nonneg _).trans hfac)
  rw [← abs_mul] at htot
  refine le_trans (le_of_eq ?_) htot
  rw [← abs_neg, hq, hbr]
  congr 1
  generalize Real.exp (-(r * w)) = g
  generalize sW P F n n' m m' s y = W₀
  generalize F.z P 0 s y + dy (sV P F n m) s y = v
  linear_combination ψ s y * g * r * v ^ 2 * hrD

/-- The total mass of the errors. -/
lemma sound_mass {ζ₁ ζ₂ ξ₁ ξ₂ ψ : ℝ → ℝ → ℝ} {t x r M η A₀ θ : ℝ} (hF : LateFlow P C T F J) (ht : T < t)
    (hψ : BackDensity P.D (Real.sqrt P.γ) T t x (fun _ _ => 0) ψ)
    (mζ₁ : Measurable (Function.uncurry ζ₁)) (mζ₂ : Measurable (Function.uncurry ζ₂))
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hL : 0 ≤ sL P C M r) (hA₀ : 0 ≤ A₀) (hθ : 0 ≤ θ)
    (m₁ : lsqMass T t (linE F J ζ₁ ζ₂ ψ) ≤ ENNReal.ofReal θ)
    (m₂ : lsqMass T t (fun s y => |F.src s y|) ≤ ENNReal.ofReal θ)
    (m₃ : lsqMass T t (linE F J ξ₁ ξ₂ ψ) ≤ ENNReal.ofReal θ)
    (m₄ : lsqMass T t (fun s y => ψ s y * F.absU s y ^ 2) ≤ ENNReal.ofReal A₀)
    (m₅ : lsqMass T t (fun s y => ψ s y * (F.rm P s y ^ 2 + F.S s y ^ 2 + F.w₁ s y ^ 2 + F.w₂ s y ^ 2)) ≤
      ENNReal.ofReal θ) :
    lsqMass T t (sE P F J ζ₁ ζ₂ ξ₁ ξ₂ ψ C M η r) ≤
      ENNReal.ofReal (η * A₀ + (M * θ + (|lsqRatio P| * θ + sL P C M r * (2 * θ)))) := by
  have hS := hF.solves
  obtain ⟨au, aS, ap, _⟩ := psd_algs hS
  have asrc : lsqAlg P T F F.src := .jet _ hS.tame_src 0 0
  have cψ := hψ.smooth.continuousOn
  have cp : ContinuousOn (Function.uncurry F.p) (Icc T t ×ˢ univ) := by
    refine (alg_slab hS (.add ap (.const 1))).congr ?_
    rintro ⟨s, y⟩ _
    simp [Function.uncurry, Flow.p']
  have crm : ContinuousOn (Function.uncurry (F.rm P)) (Icc T t ×ˢ univ) :=
    (alg_slab hS au).sub (continuousOn_const.mul ((cp.rpow_const fun z hz =>
      Or.inl (hS.p_pos z.1 (mem_open hz.1) z.2).ne').sub continuousOn_const))
  have cw₁ := (hS.tame_w₁.1.continuousOn.mono (lsq_slab (T := T) (t := t)))
  have cw₂ := (hS.tame_w₂.1.continuousOn.mono (lsq_slab (T := T) (t := t)))
  have cU : ContinuousOn (Function.uncurry F.absU) (Icc T t ×ˢ univ) :=
    ((((alg_slab hS ap).abs.add (alg_slab hS au).abs).add cw₁.abs).add cw₂.abs).add (alg_slab hS aS).abs
  have mJ : SlabM T t J := .of_meas hF.meas_J
  have mψ : SlabM T t ψ := .of_cont ht.le cψ
  have mU : SlabM T t F.absU := .of_cont ht.le cU
  have mE₁ : SlabM T t (linE F J ζ₁ ζ₂ ψ) := by
    have i₁ : SlabM T t (fun s y => |dy ψ s y| * J s y) :=
      .mul (.of_cont ht.le (psd_dy_slab ht hψ.smooth).abs) mJ
    have i₂ : SlabM T t (fun s y => ψ s y * J s y ^ 2) := by
      have h := mψ.mul (mJ.mul mJ)
      have he : (fun s y => ψ s y * J s y ^ 2) = fun s y => ψ s y * (J s y * J s y) := by
        funext s y
        ring
      rw [he]
      exact h
    exact ((i₁.add ((mψ.mul mU).mul mJ)).add i₂).add (mψ.mul ((SlabM.of_meas mζ₁).add (.of_meas mζ₂)))
  have e₁₂ : lsqMass T t (fun s y => linE F J ζ₁ ζ₂ ψ s y + linE F J ξ₁ ξ₂ ψ s y) ≤
      ENNReal.ofReal (2 * θ) := by
    have h := mass_step (c := 1) zero_le_one hθ hθ mE₁ m₁ m₃
    simp only [one_mul] at h
    rwa [← two_mul] at h
  refine mass_step hη hA₀ (by positivity) (.of_cont ht.le (cψ.mul (cU.pow 2))) m₄ ?_
  refine mass_step hM hθ (by positivity) (.of_cont ht.le (cψ.mul
    (((crm.pow 2).add ((alg_slab hS aS).pow 2)).add (cw₁.pow 2) |>.add (cw₂.pow 2)))) m₅ ?_
  exact mass_step (abs_nonneg _) hθ (by positivity) (.of_cont ht.le
    (cψ.mul (psd_prim_cont ht (alg_slab hS asrc)).abs)) (src_mass hF hθ hψ m₂) (mass_smul hL e₁₂)

end Late

end PConv

end DiffusionWaves
