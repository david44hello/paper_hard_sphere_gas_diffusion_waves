-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import DiffusionWaves.Wall.Defs

public import GasFollowsEuler.Steps.CitedCarleman

public import GasFollowsEuler.Steps.CitedGainLoss

import Mathlib.Tactic

@[expose] public section

namespace DiffusionWaves

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 800000

abbrev WLField := ℝ → Phase → ℝ

lemma wl_ang_meas : Measurable ang := by
  have h : ang = fun v : Vec3 => Real.sqrt (1 + ‖v‖ ^ 2) := by
    funext v
    rw [← ang_sq, Real.sqrt_sq (ang_pos v).le]
  rw [h]
  fun_prop

lemma wl_pow_meas (p : ℝ) : Measurable (fun v : Vec3 => ang v ^ p) := by
  have h := wl_ang_meas
  fun_prop

lemma wl_pow_pos (p : ℝ) (v : Vec3) : 0 < ang v ^ p :=
  Real.rpow_pos_of_pos (ang_pos v) p

lemma wl_data {p P : ℝ} (hP : 0 < P) {f₀ : Phase → ℝ}
    (hm : Measurable f₀) (hn : ∀ z, 0 ≤ f₀ z)
    (hb : mirrorNorm p f₀ ≤ ENNReal.ofReal P) :
    ∃ g : Phase → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z ∧ ang z.2 ^ p * g z ≤ P) ∧
      g =ᵐ[volume.restrict aboveMirror] f₀ := by
  let g : Phase → ℝ := fun z => min (f₀ z) (P / ang z.2 ^ p)
  have hw : Measurable (fun z : Phase => ang z.2 ^ p) :=
    (wl_pow_meas p).comp measurable_snd
  have hg : Measurable g := hm.min (measurable_const.div hw)
  refine ⟨g, hg, ?_, ?_⟩
  · intro z
    have hv := wl_pow_pos p z.2
    refine ⟨le_min (hn z) (div_nonneg hP.le hv.le), ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hv).mp (min_le_right _ _)
  · have he : ∀ᵐ z : Phase ∂volume.restrict aboveMirror,
        ENNReal.ofReal (ang z.2 ^ p * |f₀ z|) ≤ mirrorNorm p f₀ := by
      unfold mirrorNorm
      apply ae_le_essSup
      exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    filter_upwards [he] with z hz
    have h := (ENNReal.ofReal_le_ofReal_iff hP.le).mp (hz.trans hb)
    rw [abs_of_nonneg (hn z), mul_comm] at h
    exact min_eq_left ((le_div_iff₀ (wl_pow_pos p z.2)).mpr h)

noncomputable def wlK (b C : ℝ) : ℝ := C * (2 * b) ^ 2

noncomputable def wlRate (b C : ℝ) (v : Vec3) : ℝ :=
  C * (2 * b) * ang v

noncomputable def wlHeight (b C τ t : ℝ) : ℝ :=
  b + wlK b C * min (max 0 t) τ

lemma wl_height_mem {b C τ : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hsmall : wlK b C * τ ≤ b) (t : ℝ) :
    wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b) := by
  have hb0 : 0 ≤ b := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hk : 0 ≤ wlK b C := mul_nonneg hC0 (sq_nonneg _)
  have hm : 0 ≤ min (max 0 t) τ := le_min (le_max_left _ _) hτ.le
  unfold wlHeight
  constructor
  · exact add_nonneg hb0 (mul_nonneg hk hm)
  · have h := mul_le_mul_of_nonneg_left (min_le_right (max 0 t) τ) hk
    linarith

lemma wl_height_meas (b C τ : ℝ) : Measurable (wlHeight b C τ) := by
  unfold wlHeight
  fun_prop

lemma wl_height_eq {b C τ t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    wlHeight b C τ t = b + wlK b C * t := by
  unfold wlHeight
  rw [max_eq_right ht.1, min_eq_left ht.2]

lemma wl_K_nonneg {b C : ℝ} (hC : 1 ≤ C) : 0 ≤ wlK b C :=
  mul_nonneg (by linarith) (sq_nonneg _)

lemma wl_rate_nonneg {b C : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C) (v : Vec3) :
    0 ≤ wlRate b C v := by
  have hb0 : 0 ≤ b := by linarith
  have hC0 : 0 ≤ C := by linarith
  exact mul_nonneg (mul_nonneg hC0 (by positivity)) (ang_pos v).le

def WLVel (p a : ℝ) (g : Vec3 → ℝ) : Prop :=
  Measurable g ∧ ∀ v, 0 ≤ g v ∧ ang v ^ p * g v ≤ a

structure WLBox (p b C τ : ℝ) (f : WLField) : Prop where
  meas : Measurable (Function.uncurry f)
  bound : ∀ t z, 0 ≤ f t z ∧ ang z.2 ^ p * f t z ≤ wlHeight b C τ t

def WLSeq (f : ℕ → WLField) (g : WLField) : Prop :=
  ∀ t z, Tendsto (fun n => f n t z) atTop (𝓝 (g t z))

lemma wl_slice {p b C τ : ℝ} {f : WLField} (hf : WLBox p b C τ f)
    (t x : ℝ) : WLVel p (wlHeight b C τ t) (fun v => f t (x, v)) := by
  let i : Vec3 → ℝ × Phase := fun v => (t, x, v)
  have hi : Measurable i := by
    unfold i
    fun_prop
  exact ⟨hf.meas.comp hi, fun v => hf.bound t (x, v)⟩

lemma wl_box_limit {p b C τ : ℝ} {f : ℕ → WLField} {g : WLField}
    (hf : ∀ n, WLBox p b C τ (f n)) (h : WLSeq f g) :
    WLBox p b C τ g := by
  constructor
  · have hm : ∀ n, Measurable (Function.uncurry (f n)) := fun n => (hf n).meas
    have ht : Tendsto (fun n => Function.uncurry (f n)) atTop
        (𝓝 (Function.uncurry g)) := by
      apply tendsto_pi_nhds.mpr
      intro q
      exact h q.1 q.2
    exact measurable_of_tendsto_metrizable hm ht
  · intro t z
    constructor
    · exact ge_of_tendsto (h t z) (Eventually.of_forall fun n => ((hf n).bound t z).1)
    · have ht : Tendsto (fun n => ang z.2 ^ p * f n t z) atTop
          (𝓝 (ang z.2 ^ p * g t z)) :=
        tendsto_const_nhds.mul (h t z)
      exact le_of_tendsto ht (Eventually.of_forall fun n => ((hf n).bound t z).2)

noncomputable def wlTop (p b C τ : ℝ) : WLField :=
  fun t z => wlHeight b C τ t / ang z.2 ^ p

lemma wl_top_box {p b C τ : ℝ}
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b)) :
    WLBox p b C τ (wlTop p b C τ) := by
  constructor
  · have h₁ : Measurable (fun q : ℝ × Phase => wlHeight b C τ q.1) :=
      (wl_height_meas b C τ).comp measurable_fst
    have h₂ : Measurable (fun q : ℝ × Phase => ang q.2.2 ^ p) :=
      (wl_pow_meas p).comp measurable_snd.snd
    exact h₁.div h₂
  · intro t z
    have hv := wl_pow_pos p z.2
    unfold wlTop
    refine ⟨div_nonneg (ha t).1 hv.le, ?_⟩
    rw [mul_comm, div_mul_cancel₀ _ hv.ne']

lemma wl_zero_box {p b C τ : ℝ}
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b)) :
    WLBox p b C τ (0 : WLField) := by
  constructor
  · exact measurable_const
  · intro t z
    change 0 ≤ (0 : ℝ) ∧ ang z.2 ^ p * 0 ≤ wlHeight b C τ t
    rw [mul_zero]
    exact ⟨le_rfl, (ha t).1⟩

lemma wl_box_le {p b C τ : ℝ} {f : WLField} (hf : WLBox p b C τ f) :
    f ≤ wlTop p b C τ := by
  intro t z
  apply (le_div_iff₀ (wl_pow_pos p z.2)).mpr
  rw [mul_comm]
  exact (hf.bound t z).2

lemma wl_box_nonneg {p b C τ : ℝ} {f : WLField} (hf : WLBox p b C τ f) :
    (0 : WLField) ≤ f :=
  fun t z => (hf.bound t z).1

lemma wl_box_norm {p b C τ : ℝ} {f : WLField} (hf : WLBox p b C τ f)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b)) (t : ℝ) :
    mirrorNorm p (f t) ≤ ENNReal.ofReal (2 * b) := by
  unfold mirrorNorm
  apply essSup_le_of_ae_le
  · apply Eventually.of_forall
    intro z
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (hf.bound t z).1]
    exact (hf.bound t z).2.trans (ha t).2
  · exact ⟨⊥, fun _ _ => bot_le⟩

/-- Increasing lower iterates and decreasing upper iterates. -/
lemma wl_bracket {p b C τ : ℝ}
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    (T : WLField → WLField → WLField)
    (hmap : ∀ f g, WLBox p b C τ f → WLBox p b C τ g → WLBox p b C τ (T f g))
    (hord : ∀ f g f' g', WLBox p b C τ f → WLBox p b C τ g →
      WLBox p b C τ f' → WLBox p b C τ g' → f ≤ f' → g' ≤ g → T f g ≤ T f' g')
    (hlim : ∀ (f g : ℕ → WLField) (u v : WLField),
      (∀ n, WLBox p b C τ (f n)) → (∀ n, WLBox p b C τ (g n)) →
      WLBox p b C τ u → WLBox p b C τ v → WLSeq f u → WLSeq g v →
      WLSeq (fun n => T (f n) (g n)) (T u v)) :
    ∃ l u : WLField, WLBox p b C τ l ∧ WLBox p b C τ u ∧ l ≤ u ∧
      l = T l u ∧ u = T u l := by
  let a : ℕ → WLField × WLField :=
    Nat.rec (motive := fun _ => WLField × WLField)
      ((0 : WLField), wlTop p b C τ)
      (fun _ q => (T q.1 q.2, T q.2 q.1))
  have hbox : ∀ n, WLBox p b C τ (a n).1 ∧ WLBox p b C τ (a n).2 := by
    intro n
    induction n with
    | zero => exact ⟨wl_zero_box ha, wl_top_box ha⟩
    | succ n ih =>
      exact ⟨hmap _ _ ih.1 ih.2, hmap _ _ ih.2 ih.1⟩
  have hcross : ∀ n, (a n).1 ≤ (a n).2 := by
    intro n
    induction n with
    | zero => exact wl_box_nonneg (wl_top_box ha)
    | succ n ih =>
      exact hord _ _ _ _ (hbox n).1 (hbox n).2 (hbox n).2 (hbox n).1 ih ih
  have hstep : ∀ n, (a n).1 ≤ (a (n + 1)).1 ∧ (a (n + 1)).2 ≤ (a n).2 := by
    intro n
    induction n with
    | zero => exact ⟨wl_box_nonneg (hbox 1).1, wl_box_le (hbox 1).2⟩
    | succ n ih =>
      constructor
      · exact hord _ _ _ _ (hbox n).1 (hbox n).2 (hbox (n + 1)).1
          (hbox (n + 1)).2 ih.1 ih.2
      · exact hord _ _ _ _ (hbox (n + 1)).2 (hbox (n + 1)).1
          (hbox n).2 (hbox n).1 ih.2 ih.1
  let l : WLField := fun t z => ⨆ n : ℕ, (a n).1 t z
  let u : WLField := fun t z => ⨅ n : ℕ, (a n).2 t z
  have hl : WLSeq (fun n => (a n).1) l := by
    intro t z
    have hm : Monotone (fun n => (a n).1 t z) :=
      monotone_nat_of_le_succ (fun n => (hstep n).1 t z)
    have hb : BddAbove (range (fun n => (a n).1 t z)) := by
      refine ⟨wlTop p b C τ t z, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact wl_box_le (hbox n).1 t z
    exact tendsto_atTop_ciSup hm hb
  have hu : WLSeq (fun n => (a n).2) u := by
    intro t z
    have hm : Antitone (fun n => (a n).2 t z) :=
      antitone_nat_of_succ_le (fun n => (hstep n).2 t z)
    have hb : BddBelow (range (fun n => (a n).2 t z)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact ((hbox n).2.bound t z).1
    exact tendsto_atTop_ciInf hm hb
  have hbl : WLBox p b C τ l := wl_box_limit (fun n => (hbox n).1) hl
  have hbu : WLBox p b C τ u := wl_box_limit (fun n => (hbox n).2) hu
  have hlu : l ≤ u := by
    intro t z
    exact le_of_tendsto_of_tendsto (hl t z) (hu t z)
      (Eventually.of_forall fun n => hcross n t z)
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact Nat.le.step hn
  have htl := hlim _ _ _ _ (fun n => (hbox n).1) (fun n => (hbox n).2)
    hbl hbu hl hu
  have htu := hlim _ _ _ _ (fun n => (hbox n).2) (fun n => (hbox n).1)
    hbu hbl hu hl
  refine ⟨l, u, hbl, hbu, hlu, ?_, ?_⟩
  · funext t z
    exact tendsto_nhds_unique ((hl t z).comp hs) (htl t z)
  · funext t z
    exact tendsto_nhds_unique ((hu t z).comp hs) (htu t z)

noncomputable def wlNu (f : WLField) : WLField :=
  fun t z => nu (fun w => f t (z.1, w)) z.2

noncomputable def wlQ (f : WLField) : WLField :=
  fun t z => Q (fun w => f t (z.1, w)) z.2

/-- Gain with a fixed damping rate on the left of the transport equation. -/
noncomputable def wlRaw (b C : ℝ) (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Q g v + (wlRate b C v + nu g v - nu h v) * g v

structure WLEst (p C : ℝ) : Prop where
  measNu : ∀ f : WLField, Measurable (Function.uncurry f) →
    Measurable (Function.uncurry (wlNu f))
  nonneg : ∀ b ≥ (1 : ℝ), ∀ a ∈ Icc (0 : ℝ) (2 * b),
    ∀ g h, WLVel p a g → WLVel p a h → ∀ v, 0 ≤ wlRaw b C g h v
  order : ∀ b ≥ (1 : ℝ), ∀ a ∈ Icc (0 : ℝ) (2 * b),
    ∀ g h g' h', WLVel p a g → WLVel p a h → WLVel p a g' → WLVel p a h' →
    g ≤ g' → h' ≤ h → ∀ v, wlRaw b C g h v ≤ wlRaw b C g' h' v
  diag : ∀ b ≥ (1 : ℝ), ∀ a ∈ Icc (0 : ℝ) (2 * b),
    ∀ g, WLVel p a g → ∀ v,
      ang v ^ p * wlRaw b C g g v ≤ wlRate b C v * a + wlK b C
  limits : ∀ b ≥ (1 : ℝ), ∀ a ∈ Icc (0 : ℝ) (2 * b),
    ∀ (g h : ℕ → Vec3 → ℝ) (g' h' : Vec3 → ℝ),
    (∀ n, WLVel p a (g n)) → (∀ n, WLVel p a (h n)) →
    WLVel p a g' → WLVel p a h' →
    (∀ v, Tendsto (fun n => g n v) atTop (𝓝 (g' v))) →
    (∀ v, Tendsto (fun n => h n v) atTop (𝓝 (h' v))) →
    ∀ v, Tendsto (fun n => wlRaw b C (g n) (h n) v) atTop
      (𝓝 (wlRaw b C g' h' v))

noncomputable def wlCap (p b C τ : ℝ) : WLField :=
  fun t z => (wlRate b C z.2 * wlHeight b C τ t + wlK b C) / ang z.2 ^ p

noncomputable def wlSrc (p b C τ : ℝ) (f g : WLField) : WLField :=
  fun t z => min (wlCap p b C τ t z)
    (wlRaw b C (fun w => f t (z.1, w)) (fun w => g t (z.1, w)) z.2)

structure WLSrcBox (p b C τ : ℝ) (S : WLField) : Prop where
  meas : Measurable (Function.uncurry S)
  bound : ∀ t z, 0 ≤ S t z ∧ S t z ≤ wlCap p b C τ t z

lemma wl_rate_meas (b C : ℝ) : Measurable (wlRate b C) :=
  measurable_const.mul wl_ang_meas

lemma wl_cap_meas (p b C τ : ℝ) :
    Measurable (Function.uncurry (wlCap p b C τ)) := by
  have hr : Measurable (fun q : ℝ × Phase => wlRate b C q.2.2) :=
    (wl_rate_meas b C).comp measurable_snd.snd
  have hh : Measurable (fun q : ℝ × Phase => wlHeight b C τ q.1) :=
    (wl_height_meas b C τ).comp measurable_fst
  have hw : Measurable (fun q : ℝ × Phase => ang q.2.2 ^ p) :=
    (wl_pow_meas p).comp measurable_snd.snd
  exact ((hr.mul hh).add measurable_const).div hw

lemma wl_src_box {p b C τ : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    (e : WLEst p C) {f g : WLField} (hf : WLBox p b C τ f) (hg : WLBox p b C τ g) :
    WLSrcBox p b C τ (wlSrc p b C τ f g) := by
  constructor
  · have hr : Measurable (fun q : ℝ × Phase => wlRate b C q.2.2) :=
      (wl_rate_meas b C).comp measurable_snd.snd
    have hq : Measurable (Function.uncurry (wlQ f)) := StripTools.meas_Q hf.meas
    have hν := (hr.add (e.measNu f hf.meas)).sub (e.measNu g hg.meas)
    exact (wl_cap_meas p b C τ).min (hq.add (hν.mul hf.meas))
  · intro t z
    have hr := wl_rate_nonneg hb hC z.2
    have hk : 0 ≤ wlK b C := wl_K_nonneg hC
    have hc : 0 ≤ wlCap p b C τ t z :=
      div_nonneg (add_nonneg (mul_nonneg hr (ha t).1) hk) (wl_pow_pos p z.2).le
    have hn := e.nonneg b hb _ (ha t) _ _ (wl_slice hf t z.1) (wl_slice hg t z.1) z.2
    exact ⟨le_min hc hn, min_le_left _ _⟩

lemma wl_src_order {p b C τ : ℝ} (hb : 1 ≤ b)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    (e : WLEst p C) {f g f' g' : WLField}
    (hf : WLBox p b C τ f) (hg : WLBox p b C τ g)
    (hf' : WLBox p b C τ f') (hg' : WLBox p b C τ g')
    (h₁ : f ≤ f') (h₂ : g' ≤ g) :
    wlSrc p b C τ f g ≤ wlSrc p b C τ f' g' := by
  intro t z
  apply min_le_min le_rfl
  exact e.order b hb _ (ha t) _ _ _ _ (wl_slice hf t z.1) (wl_slice hg t z.1)
    (wl_slice hf' t z.1) (wl_slice hg' t z.1)
    (fun w => h₁ t (z.1, w)) (fun w => h₂ t (z.1, w)) z.2

lemma wl_src_limit {p b C τ : ℝ} (hb : 1 ≤ b)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    (e : WLEst p C) {f g : ℕ → WLField} {u v : WLField}
    (hf : ∀ n, WLBox p b C τ (f n)) (hg : ∀ n, WLBox p b C τ (g n))
    (hu : WLBox p b C τ u) (hv : WLBox p b C τ v)
    (hfu : WLSeq f u) (hgv : WLSeq g v) :
    WLSeq (fun n => wlSrc p b C τ (f n) (g n)) (wlSrc p b C τ u v) := by
  intro t z
  have h := e.limits b hb _ (ha t)
    (fun n w => f n t (z.1, w)) (fun n w => g n t (z.1, w))
    (fun w => u t (z.1, w)) (fun w => v t (z.1, w))
    (fun n => wl_slice (hf n) t z.1) (fun n => wl_slice (hg n) t z.1)
    (wl_slice hu t z.1) (wl_slice hv t z.1)
    (fun w => hfu t (z.1, w)) (fun w => hgv t (z.1, w)) z.2
  exact tendsto_const_nhds.min h

noncomputable def wlForce (b C : ℝ) (S f : WLField) : WLField :=
  fun t z => S t z - wlRate b C z.2 * f t z

/-- The lower equation never reaches the cut-off. -/
lemma wl_lower_force {p b C τ : ℝ} (hb : 1 ≤ b)
    (ha : ∀ t, wlHeight b C τ t ∈ Icc (0 : ℝ) (2 * b))
    (e : WLEst p C) {l u : WLField}
    (hl : WLBox p b C τ l) (hu : WLBox p b C τ u) (hlu : l ≤ u)
    (t : ℝ) (z : Phase) :
    wlForce b C (wlSrc p b C τ l u) l t z =
      wlQ l t z - (wlNu u t z - wlNu l t z) * l t z := by
  let g : Vec3 → ℝ := fun w => l t (z.1, w)
  let h : Vec3 → ℝ := fun w => u t (z.1, w)
  have hg : WLVel p (wlHeight b C τ t) g := wl_slice hl t z.1
  have hh : WLVel p (wlHeight b C τ t) h := wl_slice hu t z.1
  have hgh : g ≤ h := fun w => hlu t (z.1, w)
  have hm := e.order b hb _ (ha t) g h g g hg hh hg hg le_rfl hgh z.2
  have hd := e.diag b hb _ (ha t) g hg z.2
  have hc : wlRaw b C g h z.2 ≤ wlCap p b C τ t z := by
    apply hm.trans
    apply (le_div_iff₀ (wl_pow_pos p z.2)).mpr
    rw [mul_comm]
    exact hd
  change min (wlCap p b C τ t z) (wlRaw b C g h z.2) -
    wlRate b C z.2 * l t z = _
  rw [min_eq_right hc]
  unfold wlRaw wlQ wlNu
  dsimp [g, h]
  ring

lemma wl_upper_force (p b C τ : ℝ) (l u : WLField) (t : ℝ) (z : Phase) :
    wlForce b C (wlSrc p b C τ u l) u t z ≤
      wlQ u t z + (wlNu u t z - wlNu l t z) * u t z := by
  unfold wlForce wlSrc
  calc
    _ ≤ wlRaw b C (fun w => u t (z.1, w)) (fun w => l t (z.1, w)) z.2 -
        wlRate b C z.2 * u t z :=
      sub_le_sub (min_le_right _ _) le_rfl
    _ = _ := by
      unfold wlRaw wlQ wlNu
      ring

def WLMild (τ : ℝ) (f F : WLField) : Prop :=
  ∀ᵐ z : Phase ∂volume, ∀ s ∈ Icc (0 : ℝ) τ, ∀ t ∈ Icc (0 : ℝ) τ, s ≤ t →
    (∀ r ∈ Ioo s t, 0 < z.1 + r * z.2 0) →
    0 ≤ z.1 + s * z.2 0 → 0 ≤ z.1 + t * z.2 0 →
      IntervalIntegrable (fun r => F r (z.1 + r * z.2 0, z.2)) volume s t ∧
      f t (z.1 + t * z.2 0, z.2) = f s (z.1 + s * z.2 0, z.2) +
        ∫ r in s..t, F r (z.1 + r * z.2 0, z.2)

def WLWall (α ρ θ τ : ℝ) (f : WLField) : Prop :=
  ∀ᵐ t : ℝ ∂volume, t ∈ Icc (0 : ℝ) τ → 0 < t →
    ∀ᵐ v : Vec3 ∂volume, 0 < v 0 →
      f t (0, v) = (1 - α) * f t (0, mirrorV v) +
        α * (maxwellian ρ 0 θ v / wallFlux ρ θ) * hitFlux (fun w => f t (0, w))

structure WLLinear (p b C α ρ θ τ : ℝ) (f₀ : Phase → ℝ)
    (R : WLField → WLField) : Prop where
  box : ∀ S, WLSrcBox p b C τ S → WLBox p b C τ (R S)
  init : ∀ S, WLSrcBox p b C τ S → R S 0 =ᵐ[volume.restrict aboveMirror] f₀
  mild : ∀ S, WLSrcBox p b C τ S → WLMild τ (R S) (wlForce b C S (R S))
  wall : ∀ S, WLSrcBox p b C τ S → WLWall α ρ θ τ (R S)
  order : ∀ S S', WLSrcBox p b C τ S → WLSrcBox p b C τ S' → S ≤ S' → R S ≤ R S'
  limits : ∀ (S : ℕ → WLField) (S' : WLField),
    (∀ n, WLSrcBox p b C τ (S n)) → WLSrcBox p b C τ S' → WLSeq S S' →
    WLSeq (fun n => R (S n)) (R S')

end DiffusionWaves
