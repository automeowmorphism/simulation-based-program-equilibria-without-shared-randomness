module

public import SimProgramEq.Punish

@[expose] public section

noncomputable section

namespace SimProgramEq

open Finset

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
  [DecidableEq A₁] [DecidableEq A₂]

/-- The hypotheses on a two-player game in normalized form: `U₁` and `U₂` are the payoffs
minus the target payoffs, each with the player's own action first, and `(c₁, c₂)` is
strictly individually rational, strictly Pareto optimal, and strictly Pareto optimal in the
limit of small deviations. -/
structure Normalized (U₁ : A₁ → A₂ → ℝ) (U₂ : A₂ → A₁ → ℝ) (c₁ : A₁ → ℝ) (c₂ : A₂ → ℝ) :
    Prop where
  mem₁ : c₁ ∈ stdSimplex ℝ A₁
  mem₂ : c₂ ∈ stdSimplex ℝ A₂
  zero₁ : pay U₁ c₁ c₂ = 0
  zero₂ : pay U₂ c₂ c₁ = 0
  ir₁ : ∃ s ∈ stdSimplex ℝ A₂, ∀ a, ∑ b, s b * U₁ a b < 0
  ir₂ : ∃ s ∈ stdSimplex ℝ A₁, ∀ a, ∑ b, s b * U₂ a b < 0
  po : ∀ x ∈ stdSimplex ℝ A₁, ∀ y ∈ stdSimplex ℝ A₂, (x, y) ≠ (c₁, c₂) →
    pay U₁ x y < 0 ∨ pay U₂ y x < 0
  spo : ∀ x ∈ stdSimplex ℝ A₁, ∀ y ∈ stdSimplex ℝ A₂, (x, y) ≠ (c₁, c₂) →
    pay U₁ x c₂ + pay U₁ c₁ y < 0 ∨ pay U₂ y c₁ + pay U₂ c₂ x < 0

variable {U₁ : A₁ → A₂ → ℝ} {U₂ : A₂ → A₁ → ℝ} {c₁ : A₁ → ℝ} {c₂ : A₂ → ℝ}

lemma mix_ne {ι : Type*} {p : ℝ} (hp : p ≠ 0) {c d : ι → ℝ} (hcd : d ≠ c) : mix p c d ≠ c := by
  intro h
  apply hcd
  ext i
  have := congrFun h i
  simp only [mix] at this
  have : p * (d i - c i) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hp
  · linarith

/-- Small deviations: the first-order gains are smaller than the first-order losses. -/
lemma gain_mul_gain_lt (h : Normalized U₁ U₂ c₁ c₂) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hL₁ : m₁ ≤ ell U₁ c₁) (hL₂ : m₂ ≤ ell U₂ c₂) :
    gain U₁ c₂ * gain U₂ c₁ < ell U₁ c₁ * ell U₂ c₂ := by
  by_contra hle
  push Not at hle
  set G₁ := gain U₁ c₂
  set G₂ := gain U₂ c₁
  set L₁ := ell U₁ c₁
  set L₂ := ell U₂ c₂
  have hG₁0 : 0 ≤ G₁ := gain_nonneg U₁ c₁ c₂ h.mem₁ h.zero₁
  have hG₂0 : 0 ≤ G₂ := gain_nonneg U₂ c₂ c₁ h.mem₂ h.zero₂
  have hLL : 0 < L₁ * L₂ := mul_pos (hm₁.trans_le hL₁) (hm₂.trans_le hL₂)
  have hG₁ : 0 < G₁ := by
    rcases hG₁0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hle; linarith
  have hG₂ : 0 < G₂ := by
    rcases hG₂0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hle; linarith
  obtain ⟨a₁, -, ha₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ pay U₁ (Pi.single a 1) c₂)
  obtain ⟨a₂, -, ha₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ pay U₂ (Pi.single a 1) c₁)
  have hG₁e : pay U₁ (Pi.single a₁ 1) c₂ = G₁ := ha₁.symm
  have hG₂e : pay U₂ (Pi.single a₂ 1) c₁ = G₂ := ha₂.symm
  set a := L₁ / (L₁ + G₁)
  set b := G₁ / (L₁ + G₁)
  have hL₁0 : 0 < L₁ := hm₁.trans_le hL₁
  have hden : 0 < L₁ + G₁ := by linarith
  have ha0 : 0 < a := div_pos hL₁0 hden
  have ha1 : a ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hb0 : 0 < b := div_pos hG₁ hden
  have hb1 : b ≤ 1 := (div_le_one hden).mpr (by linarith)
  set x := mix a c₁ (Pi.single a₁ 1)
  set y := mix b c₂ (Pi.single a₂ 1)
  have hx : x ∈ stdSimplex ℝ A₁ := mix_mem ha0.le ha1 h.mem₁ (single_mem_stdSimplex ℝ a₁)
  have hy : y ∈ stdSimplex ℝ A₂ := mix_mem hb0.le hb1 h.mem₂ (single_mem_stdSimplex ℝ a₂)
  have hne : (x, y) ≠ (c₁, c₂) := by
    intro hxy
    have hxc : x = c₁ := congrArg Prod.fst hxy
    refine mix_ne ha0.ne' (fun hs ↦ ?_) hxc
    rw [hs, h.zero₁] at hG₁e
    linarith
  have e₁ : pay U₁ x c₂ + pay U₁ c₁ y ≥ 0 := by
    simp only [x, y, pay_mix_left, pay_mix_right, h.zero₁, hG₁e]
    have := neg_ell_le_pay U₁ (x := c₁) (single_mem_stdSimplex ℝ a₂)
    have hab : a * G₁ = b * L₁ := by simp only [a, b]; field_simp
    nlinarith
  have e₂ : pay U₂ y c₁ + pay U₂ c₂ x ≥ 0 := by
    simp only [x, y, pay_mix_left, pay_mix_right, h.zero₂, hG₂e]
    have := neg_ell_le_pay U₂ (x := c₂) (single_mem_stdSimplex ℝ a₁)
    have hab : b * G₂ - a * L₂ = (G₁ * G₂ - L₁ * L₂) / (L₁ + G₁) := by
      simp only [a, b]; field_simp
    have : 0 ≤ (G₁ * G₂ - L₁ * L₂) / (L₁ + G₁) := div_nonneg (by linarith) hden.le
    nlinarith
  rcases h.spo x hx y hy hne with h' | h' <;> linarith

/-- A strictly individually rational punishment gives a uniform margin. -/
lemma exists_margin {A B : Type*} [Fintype A] [Nonempty A] {U : A → B → ℝ} [Fintype B]
    {s : B → ℝ} (hs : ∀ a, ∑ b, s b * U a b < 0) :
    ∃ m, 0 < m ∧ ∀ a, ∑ b, s b * U a b ≤ -m := by
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ ∑ b, s b * U a b)
  refine ⟨-∑ b, s b * U a₀ b, by linarith [hs a₀], fun a ↦ ?_⟩
  have := Finset.le_sup' (fun a ↦ ∑ b, s b * U a b) (Finset.mem_univ a)
  rw [ha₀] at this
  linarith

/-- Strict Pareto optimality: the composed thresholds contract. -/
lemma Q_comp_lt (h : Normalized U₁ U₂ c₁ c₂) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {s₁ : A₂ → ℝ} (hs₁ : s₁ ∈ stdSimplex ℝ A₂) (hsm₁ : ∀ a, ∑ b, s₁ b * U₁ a b ≤ -m₁)
    {s₂ : A₁ → ℝ} (hs₂ : s₂ ∈ stdSimplex ℝ A₁) (hsm₂ : ∀ a, ∑ b, s₂ b * U₂ a b ≤ -m₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Q U₂ c₂ c₁ m₂ (Q U₁ c₁ c₂ m₁ p) < p := by
  set q := Q U₁ c₁ c₂ m₁ p
  by_contra hle
  push Not at hle
  obtain ⟨d₁, hd₁, hx⟩ := Q_attained U₁ c₁ c₂ hm₁ p
  obtain ⟨d₂, hd₂, hy⟩ := Q_attained U₂ c₂ c₁ hm₂ q
  have hq0 : 0 ≤ q := Q_nonneg U₁ c₁ c₂ hm₁ p
  have hq1 : q ≤ 1 := (Q_lt_one U₁ c₁ c₂ hm₁ p).le
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', Q_zero U₂ c₂ c₁ hm₂ h.zero₂] at hle
      linarith
  set x := mix p c₁ d₁
  set y := mix q c₂ d₂
  have hxm : x ∈ stdSimplex ℝ A₁ := mix_mem hp0.le hp1 h.mem₁ hd₁
  have hym : y ∈ stdSimplex ℝ A₂ := mix_mem hq0 hq1 h.mem₂ hd₂
  have h₁ : 0 ≤ pay U₁ x y :=
    pay_mix_nonneg U₁ c₂ hm₁ (le_ell hs₁ hsm₁ hxm) (by rw [hx]; exact hqpos) hq0 hx.ge hd₂
  have h₂ : 0 ≤ pay U₂ y x :=
    pay_mix_nonneg U₂ c₁ hm₂ (le_ell hs₂ hsm₂ hym) (by rw [hy]; linarith) hp0.le
      (by rw [hy]; exact hle) hd₁
  have hne : (x, y) ≠ (c₁, c₂) := by
    intro hxy
    have hxc : x = c₁ := congrArg Prod.fst hxy
    rw [hxc, threshold_eq_zero U₁ c₂ h.zero₁.le] at hx
    linarith
  rcases h.po x hxm y hym hne with h' | h' <;> linarith

/-- `1`, then the values of `f`. -/
def startAtOne (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => f t

lemma exists_pos_le_of_lt (S : ℕ) (f : ℕ → ℝ) (hf : ∀ s < S, 0 < f s) :
    ∃ γ > 0, ∀ s < S, γ ≤ f s := by
  induction S with
  | zero => exact ⟨1, one_pos, fun s hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨γ, hγ, hle⟩ := ih fun s hs ↦ hf s (by omega)
    refine ⟨min γ (f n), lt_min hγ (hf n (by omega)), fun s hs ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · exact (min_le_left _ _).trans (hle s hs)
    · exact min_le_right _ _

section Small

variable (h : Normalized U₁ U₂ c₁ c₂) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
  {s₁ : A₂ → ℝ} (hs₁ : s₁ ∈ stdSimplex ℝ A₂) (hsm₁ : ∀ a, ∑ b, s₁ b * U₁ a b ≤ -m₁)
  {s₂ : A₁ → ℝ} (hs₂ : s₂ ∈ stdSimplex ℝ A₁) (hsm₂ : ∀ a, ∑ b, s₂ b * U₂ a b ≤ -m₂)
include h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂

/-- Near zero, the second threshold of the first threshold (plus a little) is at most `κ p`
for some `κ < 1`, and the first threshold (plus a little) is at most a multiple of `p`. -/
lemma small_region : ∃ P₁ > 0, P₁ ≤ 1 ∧ ∃ ε₀ > 0, ∃ κ < 1, ∃ A₀ : ℝ,
    ∀ P ε, 0 ≤ P → P ≤ P₁ → 0 ≤ ε → ε ≤ ε₀ →
      Q U₁ c₁ c₂ m₁ P + ε * P ≤ A₀ * P ∧
      Q U₂ c₂ c₁ m₂ (Q U₁ c₁ c₂ m₁ P + ε * P) ≤ κ * P := by
  set G₁ := gain U₁ c₂
  set G₂ := gain U₂ c₁
  set L₁ := ell U₁ c₁
  set L₂ := ell U₂ c₂
  set R₁ := ell U₁ c₁ + top U₁
  set R₂ := ell U₂ c₂ + top U₂
  have hL₁ : m₁ ≤ L₁ := le_ell hs₁ hsm₁ h.mem₁
  have hL₂ : m₂ ≤ L₂ := le_ell hs₂ hsm₂ h.mem₂
  have hL₁0 : 0 < L₁ := hm₁.trans_le hL₁
  have hL₂0 : 0 < L₂ := hm₂.trans_le hL₂
  have hG₁ : 0 ≤ G₁ := gain_nonneg U₁ c₁ c₂ h.mem₁ h.zero₁
  have hG₂ : 0 ≤ G₂ := gain_nonneg U₂ c₂ c₁ h.mem₂ h.zero₂
  have hGL := gain_mul_gain_lt h hm₁ hm₂ hL₁ hL₂
  set κ := (1 + G₁ * G₂ / (L₁ * L₂)) / 2
  have hκ1 : κ < 1 := by
    have : G₁ * G₂ / (L₁ * L₂) < 1 := (div_lt_one (by positivity)).mpr hGL
    simp only [κ]; linarith
  have hκ : G₁ * G₂ < κ * (L₁ * L₂) := by
    simp only [κ]; field_simp; nlinarith
  set A₀ := G₁ / L₁ + 1
  let a : ℝ × ℝ → ℝ := fun z ↦ G₁ / (L₁ - z.1 * R₁) + z.2
  have ha : ContinuousAt a (0, 0) := by
    refine ContinuousAt.add (ContinuousAt.div continuousAt_const (by fun_prop) ?_)
      (by fun_prop)
    simp [hL₁0.ne']
  have h0a : a (0, 0) = G₁ / L₁ := by simp [a]
  have hc1 : ContinuousAt (fun z : ℝ × ℝ ↦ L₁ - z.1 * R₁) (0, 0) := by fun_prop
  have hc2 : ContinuousAt (fun z : ℝ × ℝ ↦ L₂ - z.1 * a z * R₂) (0, 0) :=
    continuousAt_const.sub ((continuousAt_fst.mul ha).mul continuousAt_const)
  have hc3 : ContinuousAt (fun z : ℝ × ℝ ↦ a z * G₂) (0, 0) := ha.mul continuousAt_const
  have e1 := continuousAt_const.eventually_lt hc1 (show (0 : ℝ) < L₁ - (0, (0 : ℝ)).1 * R₁ by
    simpa using hL₁0)
  have e2 := continuousAt_const.eventually_lt hc2 (show (0 : ℝ) < L₂ - (0, (0 : ℝ)).1 *
    a (0, 0) * R₂ by simpa using hL₂0)
  have e3 := ha.eventually_lt continuousAt_const (show a (0, 0) < A₀ by
    rw [h0a]; simp only [A₀]; linarith)
  have e4 := hc3.eventually_lt (continuousAt_const.mul hc2) (show a (0, 0) * G₂ <
      κ * (L₂ - (0, (0 : ℝ)).1 * a (0, 0) * R₂) by
    rw [h0a]; simp only [zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL₁0]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (((e1.and e2).and e3).and e4)
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, δ / 2,
    by linarith, κ, hκ1, A₀, fun P ε hP0 hP1 hε0 hε1 ↦ ?_⟩
  have hPδ : P ≤ δ / 2 := hP1.trans (min_le_left _ _)
  have hz : dist (P, ε) ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hP0,
      abs_of_nonneg hε0]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hball hz
  simp only at h1 h2 h3 h4
  set α := a (P, ε)
  have hQ1 : Q U₁ c₁ c₂ m₁ P * (L₁ - P * R₁) ≤ P * G₁ :=
    Q_mul_le U₁ c₁ c₂ hm₁ h.mem₁ h.zero₁ hP0
  have hQ1' : Q U₁ c₁ c₂ m₁ P ≤ P * (G₁ / (L₁ - P * R₁)) := by
    rw [mul_div_assoc', le_div_iff₀ h1]; exact hQ1
  have hz1 : Q U₁ c₁ c₂ m₁ P + ε * P ≤ P * α := by
    simp only [α, a]; nlinarith
  have hzA : P * α ≤ A₀ * P := by nlinarith
  refine ⟨hz1.trans hzA, ?_⟩
  have hz0 : 0 ≤ Q U₁ c₁ c₂ m₁ P + ε * P :=
    add_nonneg (Q_nonneg U₁ c₁ c₂ hm₁ P) (mul_nonneg hε0 hP0)
  have hmono := Q_mono U₂ c₂ c₁ hm₂ h.mem₂ hz0 hz1
  have hα0 : 0 ≤ α := by
    simp only [α, a]; exact add_nonneg (div_nonneg hG₁ h1.le) hε0
  have hQ2 : Q U₂ c₂ c₁ m₂ (P * α) * (L₂ - P * α * R₂) ≤ P * α * G₂ :=
    Q_mul_le U₂ c₂ c₁ hm₂ h.mem₂ h.zero₂ (mul_nonneg hP0 hα0)
  have hQ2' : Q U₂ c₂ c₁ m₂ (P * α) ≤ κ * P := by
    have hpos : 0 < L₂ - P * α * R₂ := h2
    have : Q U₂ c₂ c₁ m₂ (P * α) ≤ P * α * G₂ / (L₂ - P * α * R₂) := by
      rw [le_div_iff₀ hpos]; exact hQ2
    refine this.trans ?_
    rw [div_le_iff₀ hpos]
    have h4' : α * G₂ < κ * (L₂ - P * α * R₂) := h4
    have := mul_le_mul_of_nonneg_left h4'.le hP0
    linarith
  exact hmono.trans hQ2'

/-- Away from zero, the composed thresholds contract by a uniform factor. -/
lemma compact_region {P₁ : ℝ} (hP₁ : 0 < P₁) (hP₁1 : P₁ ≤ 1) : ∃ β < 1,
    ∀ P, P₁ ≤ P → P ≤ 1 → Q U₂ c₂ c₁ m₂ (Q U₁ c₁ c₂ m₁ P) ≤ β * P := by
  set g : ℝ → ℝ := fun P ↦ Q U₂ c₂ c₁ m₂ (Q U₁ c₁ c₂ m₁ P) / P
  have hcont : ContinuousOn g (Set.Icc P₁ 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun P hP ↦ (hP₁.trans_le hP.1).ne'
    exact ((continuous_Q U₂ c₂ c₁ hm₂).comp (continuous_Q U₁ c₁ c₂ hm₁)).continuousOn
  obtain ⟨P₀, hP₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hP₁1) hcont
  have hP₀pos : 0 < P₀ := hP₁.trans_le hP₀.1
  refine ⟨g P₀, ?_, fun P hP hP1 ↦ ?_⟩
  · rw [div_lt_one hP₀pos]
    exact Q_comp_lt h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂ hP₀pos hP₀.2
  · have hPpos : 0 < P := hP₁.trans_le hP
    have : g P ≤ g P₀ := hmax ⟨hP, hP1⟩
    simp only [g] at this
    rw [div_le_iff₀ hPpos] at this
    exact this

/-- The tails, punishments and margins of the construction, for given margins `m₁`, `m₂`. -/
lemma exists_tails_aux : ∃ (Λ₁ Λ₂ : ℕ → ℝ) (B₁ : ℕ → A₁ → ℝ) (B₂ : ℕ → A₂ → ℝ) (γ₁ γ₂ : ℝ),
    0 < γ₁ ∧ 0 < γ₂ ∧ Λ₁ 0 = 1 ∧ Λ₂ 0 = 1 ∧ StrictAnti Λ₁ ∧ StrictAnti Λ₂ ∧
    (∀ t, 0 < Λ₁ t) ∧ (∀ t, 0 < Λ₂ t) ∧
    Filter.Tendsto Λ₁ Filter.atTop (nhds 0) ∧ Filter.Tendsto Λ₂ Filter.atTop (nhds 0) ∧
    (∀ t, B₁ t ∈ stdSimplex ℝ A₁) ∧ (∀ t, B₂ t ∈ stdSimplex ℝ A₂) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₁,
      pay U₁ (mix (Λ₁ t) c₁ d) (mix (Λ₂ (t + 1)) c₂ (B₂ t)) ≤ -γ₁ * Λ₁ t) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ t) c₂ d) (mix (Λ₁ (t + 1)) c₁ (B₁ t)) ≤ -γ₂ * Λ₂ t) := by
  set Q₁ := Q U₁ c₁ c₂ m₁
  set Q₂ := Q U₂ c₂ c₁ m₂
  obtain ⟨P₁, hP₁, hP₁1, ε₀, hε₀, κ, hκ, A₀, hsmall⟩ :=
    small_region h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂
  obtain ⟨β, hβ, hcomp⟩ := compact_region h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂ hP₁ hP₁1
  set θ := max (max κ β) (Q₂ 1)
  have hθ1 : θ < 1 := max_lt (max_lt hκ hβ) (Q_lt_one U₂ c₂ c₁ hm₂ 1)
  have hθ0 : 0 ≤ θ := (Q_nonneg U₂ c₂ c₁ hm₂ 1).trans (le_max_right _ _)
  set ρ := (1 + θ) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρθ : θ < ρ ^ 2 := by simp only [ρ]; nlinarith
  have hκρ : κ < ρ ^ 2 := (le_max_left _ _ |>.trans (le_max_left _ _)).trans_lt hρθ
  have hβρ : β < ρ ^ 2 := (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hρθ
  have hQ₂ρ : Q₂ 1 < ρ := by
    have : Q₂ 1 ≤ θ := le_max_right _ _
    simp only [ρ]; linarith
  have hpow0 : ∀ t, 0 < ρ ^ t := fun t ↦ pow_pos hρ0 t
  have hpow1 : ∀ t, ρ ^ t ≤ 1 := fun t ↦ pow_le_one₀ hρ0.le hρ1.le
  obtain ⟨S, hS⟩ := exists_pow_lt_of_lt_one hP₁ hρ1
  -- the composed thresholds at `ε = 0`, at every step
  have hat0 : ∀ s, Q₂ (Q₁ (ρ ^ s)) < ρ ^ (s + 2) := by
    intro s
    rcases le_or_gt P₁ (ρ ^ s) with hs | hs
    · calc Q₂ (Q₁ (ρ ^ s)) ≤ β * ρ ^ s := hcomp _ hs (hpow1 s)
        _ < ρ ^ 2 * ρ ^ s := mul_lt_mul_of_pos_right hβρ (hpow0 s)
        _ = ρ ^ (s + 2) := by ring
    · have := (hsmall (ρ ^ s) 0 (hpow0 s).le hs.le le_rfl hε₀.le).2
      simp only [zero_mul, add_zero] at this
      calc Q₂ (Q₁ (ρ ^ s)) ≤ κ * ρ ^ s := this
        _ < ρ ^ 2 * ρ ^ s := mul_lt_mul_of_pos_right hκρ (hpow0 s)
        _ = ρ ^ (s + 2) := by ring
  -- choose `ε`
  have ev : ∀ᶠ ε in nhds (0 : ℝ), ε < ε₀ ∧ Q₁ 1 + ε < 1 ∧
      ∀ s ∈ Finset.range S, Q₂ (Q₁ (ρ ^ s) + ε * ρ ^ s) < ρ ^ (s + 2) := by
    have e1 : ∀ᶠ ε in nhds (0 : ℝ), ε < ε₀ := gt_mem_nhds hε₀
    have e2 : ∀ᶠ ε in nhds (0 : ℝ), Q₁ 1 + ε < 1 :=
      (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const
        (by simpa using Q_lt_one U₁ c₁ c₂ hm₁ 1)
    have e3 : ∀ᶠ ε in nhds (0 : ℝ),
        ∀ s ∈ Finset.range S, Q₂ (Q₁ (ρ ^ s) + ε * ρ ^ s) < ρ ^ (s + 2) := by
      rw [Filter.eventually_all_finset]
      intro s _
      refine ContinuousAt.eventually_lt (f := fun ε ↦ Q₂ (Q₁ (ρ ^ s) + ε * ρ ^ s))
        ?_ continuousAt_const (by simpa using hat0 s)
      exact (continuous_Q U₂ c₂ c₁ hm₂).continuousAt.comp (by fun_prop)
    exact e1.and (e2.and e3)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ev
  set ε := δ / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨hεε₀, hε1, hεS⟩ := hball (show dist ε 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; simp only [ε]; linarith)
  set Λ₂ := startAtOne fun s ↦ Q₁ (ρ ^ s) + ε * ρ ^ s
  have hΛ₂0 : Λ₂ 0 = 1 := rfl
  have hΛ₂s : ∀ t, Λ₂ (t + 1) = Q₁ (ρ ^ t) + ε * ρ ^ t := fun t ↦ rfl
  have hQ₁mono : ∀ {p p'}, 0 ≤ p → p ≤ p' → Q₁ p ≤ Q₁ p' := fun hp hpp ↦
    Q_mono U₁ c₁ c₂ hm₁ h.mem₁ hp hpp
  have hlt1 : ∀ t, Λ₂ (t + 1) < 1 := by
    intro t
    rw [hΛ₂s]
    have := hQ₁mono (hpow0 t).le (hpow1 t)
    have : ε * ρ ^ t ≤ ε := mul_le_of_le_one_right hε.le (hpow1 t)
    linarith
  have hanti : StrictAnti Λ₂ := by
    refine strictAnti_nat_of_succ_lt fun t ↦ ?_
    rcases t with _ | t
    · exact hlt1 0
    · rw [hΛ₂s, hΛ₂s]
      have hle : ρ ^ (t + 1) ≤ ρ ^ t := pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ t)
      have hlt : ρ ^ (t + 1) < ρ ^ t := pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (Nat.lt_succ_self t)
      have := hQ₁mono (hpow0 _).le hle
      nlinarith
  have hpos : ∀ t, 0 < Λ₂ t := by
    intro t
    rcases t with _ | t
    · rw [hΛ₂0]; exact one_pos
    · rw [hΛ₂s]
      exact add_pos_of_nonneg_of_pos (Q_nonneg U₁ c₁ c₂ hm₁ _) (mul_pos hε (hpow0 t))
  have hle1 : ∀ t, Λ₂ t ≤ 1 := fun t ↦ hΛ₂0 ▸ hanti.antitone (Nat.zero_le t)
  have hρlim : Filter.Tendsto (fun t : ℕ ↦ ρ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have hlim : Filter.Tendsto Λ₂ Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hQ0 : Q₁ 0 = 0 := Q_zero U₁ c₁ c₂ hm₁ h.zero₁
    have := (((continuous_Q U₁ c₁ c₂ hm₁).tendsto 0).comp hρlim).add (hρlim.const_mul ε)
    convert this using 2
    · exact hΛ₂s _
    · simp only [Q₁] at hQ0
      simp [hQ0]
  -- margins for player 2
  set A' := max A₀ 1
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨γS, hγS, hγSle⟩ := exists_pos_le_of_lt S
    (fun s ↦ m₂ * (ρ ^ (s + 2) - Q₂ (Λ₂ (s + 1)))) fun s hs ↦
      mul_pos hm₂ (by have := hεS s (Finset.mem_range.mpr hs); rw [hΛ₂s]; linarith)
  set γ₂ := min (m₂ * (ρ - Q₂ 1)) (min γS (m₂ * (ρ ^ 2 - κ) / A'))
  have hγ₂ : 0 < γ₂ := lt_min (mul_pos hm₂ (by linarith))
    (lt_min hγS (div_pos (mul_pos hm₂ (by linarith)) hA'))
  have h2 : ∀ t, Q₂ (Λ₂ t) ≤ ρ ^ (t + 1) ∧ γ₂ * Λ₂ t ≤ m₂ * (ρ ^ (t + 1) - Q₂ (Λ₂ t)) := by
    intro t
    rcases t with _ | s
    · rw [hΛ₂0, mul_one, pow_one]
      exact ⟨hQ₂ρ.le, min_le_left _ _⟩
    rcases lt_or_ge s S with hs | hs
    · have h' := hεS s (Finset.mem_range.mpr hs)
      rw [← hΛ₂s] at h'
      refine ⟨h'.le, ?_⟩
      calc γ₂ * Λ₂ (s + 1) ≤ γ₂ * 1 := mul_le_mul_of_nonneg_left (hle1 _) hγ₂.le
        _ ≤ γS := by rw [mul_one]; exact (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ _ := hγSle s hs
    · have hsP : ρ ^ s ≤ P₁ :=
        (pow_le_pow_of_le_one hρ0.le hρ1.le hs).trans hS.le
      obtain ⟨hA, hk⟩ := hsmall (ρ ^ s) ε (hpow0 s).le hsP hε.le hεε₀.le
      rw [← hΛ₂s] at hA hk
      have hρs : ρ ^ (s + 1 + 1) = ρ ^ 2 * ρ ^ s := by ring
      rw [hρs]
      have hgap : 0 ≤ (ρ ^ 2 - κ) * ρ ^ s := mul_nonneg (by linarith) (hpow0 s).le
      refine ⟨by nlinarith, ?_⟩
      have hγ₂le : γ₂ ≤ m₂ * (ρ ^ 2 - κ) / A' := (min_le_right _ _).trans (min_le_right _ _)
      have hΛA : Λ₂ (s + 1) ≤ A' * ρ ^ s :=
        hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpow0 s).le)
      calc γ₂ * Λ₂ (s + 1) ≤ γ₂ * (A' * ρ ^ s) := mul_le_mul_of_nonneg_left hΛA hγ₂.le
        _ ≤ m₂ * (ρ ^ 2 - κ) / A' * (A' * ρ ^ s) :=
            mul_le_mul_of_nonneg_right hγ₂le (by positivity)
        _ = m₂ * ((ρ ^ 2 - κ) * ρ ^ s) := by field_simp
        _ ≤ _ := by nlinarith
  -- punishments
  have hB₂ : ∀ t, ∃ y ∈ stdSimplex ℝ A₂, ∀ d ∈ stdSimplex ℝ A₁,
      pay U₁ (mix (ρ ^ t) c₁ d) (mix (Λ₂ (t + 1)) c₂ y) ≤ -(m₁ * ε) * ρ ^ t := by
    intro t
    obtain ⟨y, hy, hle⟩ := exists_common_punishment U₁ c₁ c₂ hm₁ hs₁ hsm₁ h.mem₁
      (hpow0 t).le (hpow1 t) (p := ρ ^ t) (q := Λ₂ (t + 1))
      (by rw [hΛ₂s]; nlinarith [hpow0 t]) (hlt1 t).le
    refine ⟨y, hy, fun d hd ↦ (hle d hd).trans_eq ?_⟩
    rw [hΛ₂s]; ring
  have hB₁ : ∀ t, ∃ y ∈ stdSimplex ℝ A₁, ∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ t) c₂ d) (mix (ρ ^ (t + 1)) c₁ y) ≤ -γ₂ * Λ₂ t := by
    intro t
    obtain ⟨hQ, hγ⟩ := h2 t
    obtain ⟨y, hy, hle⟩ := exists_common_punishment U₂ c₂ c₁ hm₂ hs₂ hsm₂ h.mem₂
      (hpos t).le (hle1 t) hQ (hpow1 _)
    exact ⟨y, hy, fun d hd ↦ (hle d hd).trans (by linarith)⟩
  choose B₂ hB₂m hB₂le using hB₂
  choose B₁ hB₁m hB₁le using hB₁
  refine ⟨fun t ↦ ρ ^ t, Λ₂, B₁, B₂, m₁ * ε, γ₂, mul_pos hm₁ hε, hγ₂, pow_zero ρ, hΛ₂0,
    fun a b hab ↦ pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hab, hanti, hpow0, hpos, hρlim, hlim,
    hB₁m, hB₂m, hB₂le, hB₁le⟩

end Small

/-- **Section 5.** Time-step tails, punishments and margins: every deviation by player 1
spread over steps `≥ t` (mass `Λ₁ t`) is met by player 2's punishment `B₂ t` with
probability `Λ₂ (t + 1)` and loses at least `γ₁ Λ₁ t`, and symmetrically. -/
theorem exists_tails (h : Normalized U₁ U₂ c₁ c₂) :
    ∃ (Λ₁ Λ₂ : ℕ → ℝ) (B₁ : ℕ → A₁ → ℝ) (B₂ : ℕ → A₂ → ℝ) (γ₁ γ₂ : ℝ),
    0 < γ₁ ∧ 0 < γ₂ ∧ Λ₁ 0 = 1 ∧ Λ₂ 0 = 1 ∧ StrictAnti Λ₁ ∧ StrictAnti Λ₂ ∧
    (∀ t, 0 < Λ₁ t) ∧ (∀ t, 0 < Λ₂ t) ∧
    Filter.Tendsto Λ₁ Filter.atTop (nhds 0) ∧ Filter.Tendsto Λ₂ Filter.atTop (nhds 0) ∧
    (∀ t, B₁ t ∈ stdSimplex ℝ A₁) ∧ (∀ t, B₂ t ∈ stdSimplex ℝ A₂) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₁,
      pay U₁ (mix (Λ₁ t) c₁ d) (mix (Λ₂ (t + 1)) c₂ (B₂ t)) ≤ -γ₁ * Λ₁ t) ∧
    (∀ t, ∀ d ∈ stdSimplex ℝ A₂,
      pay U₂ (mix (Λ₂ t) c₂ d) (mix (Λ₁ (t + 1)) c₁ (B₁ t)) ≤ -γ₂ * Λ₂ t) := by
  obtain ⟨s₁, hs₁, hneg₁⟩ := h.ir₁
  obtain ⟨s₂, hs₂, hneg₂⟩ := h.ir₂
  obtain ⟨m₁, hm₁, hsm₁⟩ := exists_margin hneg₁
  obtain ⟨m₂, hm₂, hsm₂⟩ := exists_margin hneg₂
  exact exists_tails_aux h hm₁ hm₂ hs₁ hsm₁ hs₂ hsm₂

end SimProgramEq
