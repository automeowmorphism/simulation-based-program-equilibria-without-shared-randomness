module

public import SimProgramEq.Margin.Schedule

@[expose] public section

/-!
# From a margin to the hypotheses of the construction

Two schedules that satisfy Theorem 12 with a margin, up to any `ε`, are perturbed to schedules
with strictly decreasing tails, for which one punishment per step works with a smaller margin.
-/

open Finset SimProgramEq
open scoped Classical

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B]

/-- The deviator with payoffs `U` and schedule `M, c` changes from step `t` on, the opponent from
step `t + 1` on. The opponent can hold the payoff below `-g M t`, up to any `ε`. -/
def Margin (U : A → B → ℝ) (M : ℕ → ℝ) (c : ℕ → A → ℝ) (M' : ℕ → ℝ) (c' : ℕ → B → ℝ)
    (g : ℝ) : Prop :=
  ∀ t, ∀ d ∈ stdSimplex ℝ A, ∀ ε > 0, ∃ y ∈ stdSimplex ℝ B,
    pay U (cut M c t d) (cut M' c' (t + 1) y) ≤ -g * M t + ε

section

variable [Nonempty A] [Nonempty B] {U : A → B → ℝ} {M : ℕ → ℝ} {c : ℕ → A → ℝ}
  {M' : ℕ → ℝ} {c' : ℕ → B → ℝ} {g : ℝ} (h : Sched M c) (h' : Sched M' c')
  (hz : pay U (avg M c) (avg M' c') = 0) (hg : 0 < g) (hm : Margin U M c M' c' g)
include h h' hz hg hm

/-- If the opponent has no mass left after step `t`, the deviator had none at `t`. -/
lemma Margin.eq_zero {t : ℕ} (h0 : M' (t + 1) = 0) : M t = 0 := by
  by_contra hne
  have hpos : 0 < M t := lt_of_le_of_ne (h.nonneg t) (Ne.symm hne)
  obtain ⟨z, hz1, hz2⟩ := h.exists_cut_eq_avg t
  obtain ⟨y, -, hle⟩ := hm t z hz1 (g * M t / 2) (by positivity)
  rw [hz2, h'.cut_eq_avg_of_eq_zero h0, hz] at hle
  nlinarith [mul_pos hg hpos]

/-- One punishment per step for the perturbed schedules. -/
lemma Margin.exists_pun (hpos : ∀ t, 0 < M t) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2)
    (heg : 16 * (∑ a, ∑ b, |U a b|) * e ≤ g) (t : ℕ) :
    ∃ y ∈ stdSimplex ℝ B, ∀ d ∈ stdSimplex ℝ A,
      pay U (mix (factor e t) (avg M c) (cut M c t d))
        (mix (factor e (t + 1)) (avg M' c') (cut M' c' (t + 1) y)) ≤
          -(g / 8) * (factor e t * M t) := by
  have hgM : 0 < g * M t := mul_pos hg (hpos t)
  obtain ⟨y, hy, hle⟩ := exists_common U M M' c c' t (t + 1) (-(g / 2) * M t) fun d hd ↦ by
    obtain ⟨y, hy, hle⟩ := hm t d hd (g * M t / 2) (by positivity)
    exact ⟨y, hy, by linarith⟩
  refine ⟨y, hy, fun d hd ↦ ?_⟩
  obtain ⟨z, hz1, hz2⟩ := h.exists_cut_eq_avg t
  set S := ∑ a, ∑ b, |U a b|
  set f := factor e t
  set f' := factor e (t + 1)
  have hf : 1 - e ≤ f := factor_ge he0 t
  have hf1 : f ≤ 1 := factor_le_one he0 t
  have hf' : 1 - e ≤ f' := factor_ge he0 _
  have hf1' : f' ≤ 1 := factor_le_one he0 _
  -- against the average, the deviation costs or gains in proportion to the remaining mass
  have h1 : pay U (cut M c t d) (avg M' c') ≤ 2 * S * M t := by
    have hlin : pay U (cut M c t d) (avg M' c') - pay U (cut M c t z) (avg M' c') =
        M t * (pay U d (avg M' c') - pay U z (avg M' c')) := by
      simp only [pay_eq_sum_left, cut, mul_sub, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [hz2, hz, sub_zero] at hlin
    rw [hlin]
    have e1 := (abs_le.mp (abs_pay_le U hd h'.avg_mem)).2
    have e2 := (abs_le.mp (abs_pay_le U hz1 h'.avg_mem)).1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (hpos t).le
  have h2 : pay U (avg M c) (cut M' c' (t + 1) y) ≤ 0 := by
    rw [← hz2]; exact (hle z hz1).trans (by nlinarith)
  have h3 := hle d hd
  rw [pay_mix_left, pay_mix_right, pay_mix_right, hz]
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hfp : 0 < f := by linarith
  have hfp' : 0 < f' := by linarith
  have k1 : (1 - f) * ((1 - f') * 0 + f' * pay U (avg M c) (cut M' c' (t + 1) y)) ≤ 0 := by
    rw [mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos hfp'.le h2)
  have k2 : (1 - f') * pay U (cut M c t d) (avg M' c') ≤ g / 8 * M t := by
    calc (1 - f') * pay U (cut M c t d) (avg M' c') ≤ (1 - f') * (2 * S * M t) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ e * (2 * S * M t) :=
          mul_le_mul_of_nonneg_right (by linarith) (by have := (hpos t).le; positivity)
      _ = (16 * S * e) / 8 * M t := by ring
      _ ≤ g / 8 * M t := mul_le_mul_of_nonneg_right (by linarith) (hpos t).le
  have k3 : f' * pay U (cut M c t d) (cut M' c' (t + 1) y) ≤ -(g / 4) * M t := by
    calc f' * pay U (cut M c t d) (cut M' c' (t + 1) y) ≤ f' * (-(g / 2) * M t) :=
          mul_le_mul_of_nonneg_left h3 hfp'.le
      _ ≤ -(g / 4) * M t := by nlinarith
  have k4 : f * ((1 - f') * pay U (cut M c t d) (avg M' c') +
      f' * pay U (cut M c t d) (cut M' c' (t + 1) y)) ≤ f * (-(g / 8) * M t) :=
    mul_le_mul_of_nonneg_left (by linarith) hfp.le
  calc _ ≤ 0 + f * (-(g / 8) * M t) := add_le_add k1 k4
    _ = _ := by ring

end

/-- **The perturbation.** Two schedules with a margin give the tails, strategies and punishments
that `equilibrium_of_plans` needs. -/
theorem exists_strict_schedules [Nonempty A] [Nonempty B] {U : A → B → ℝ} {V : B → A → ℝ}
    {M : ℕ → ℝ} {c : ℕ → A → ℝ} {M' : ℕ → ℝ} {c' : ℕ → B → ℝ} {g : ℝ}
    (h : Sched M c) (h' : Sched M' c')
    (hU : pay U (avg M c) (avg M' c') = 0) (hV : pay V (avg M' c') (avg M c) = 0)
    (hg : 0 < g) (hm : Margin U M c M' c' g) (hm' : Margin V M' c' M c g) :
    ∃ (Λ : ℕ → ℝ) (Λ' : ℕ → ℝ) (x : ℕ → A → ℝ) (x' : ℕ → B → ℝ) (p : ℕ → A → ℝ) (p' : ℕ → B → ℝ),
      Tail Λ ∧ Tail Λ' ∧ (∀ t, x t ∈ stdSimplex ℝ A) ∧ (∀ t, x' t ∈ stdSimplex ℝ B) ∧
      avg Λ x = avg M c ∧ avg Λ' x' = avg M' c' ∧
      (∀ t, p t ∈ stdSimplex ℝ A) ∧ (∀ t, p' t ∈ stdSimplex ℝ B) ∧
      (∀ t, ∀ d ∈ stdSimplex ℝ A,
        pay U (cut Λ x t d) (cut Λ' x' (t + 1) (p' t)) ≤ -(g / 8) * Λ t) ∧
      (∀ t, ∀ d ∈ stdSimplex ℝ B,
        pay V (cut Λ' x' t d) (cut Λ x (t + 1) (p t)) ≤ -(g / 8) * Λ' t) := by
  have hne : ∀ t, M t ≠ 0 ∧ M' t ≠ 0 := by
    intro t
    induction t with
    | zero => simp [h.zero, h'.zero]
    | succ t ih =>
      exact ⟨fun h0 ↦ ih.2 (hm'.eq_zero h' h hV hg h0), fun h0 ↦ ih.1 (hm.eq_zero h h' hU hg h0)⟩
  have hpos : ∀ t, 0 < M t := fun t ↦ lt_of_le_of_ne (h.nonneg t) (hne t).1.symm
  have hpos' : ∀ t, 0 < M' t := fun t ↦ lt_of_le_of_ne (h'.nonneg t) (hne t).2.symm
  set S := ∑ a, ∑ b, |U a b|
  set S' := ∑ b, ∑ a, |V b a|
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS' : 0 ≤ S' := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  set e := min (1 / 2) (g / (16 * (S + S' + 1)))
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he : 16 * (S + S' + 1) * e ≤ g := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2) (g / (16 * (S + S' + 1))))
    linarith
  have heU : 16 * S * e ≤ g := by nlinarith [mul_nonneg hS' he0.le]
  have heV : 16 * S' * e ≤ g := by nlinarith [mul_nonneg hS he0.le]
  obtain ⟨x, hT, hx, ha, hcut⟩ := h.exists_strict hpos he0 (by linarith)
  obtain ⟨x', hT', hx', ha', hcut'⟩ := h'.exists_strict hpos' he0 (by linarith)
  choose p' hp' hle' using hm.exists_pun h h' hU hg hpos he0 he1 heU
  choose p hp hle using hm'.exists_pun h' h hV hg hpos' he0 he1 heV
  refine ⟨_, _, x, x', p, p', hT, hT', hx, hx', ha, ha', hp, hp', fun t d hd ↦ ?_,
    fun t d hd ↦ ?_⟩
  · rw [hcut, hcut']; exact hle' t d hd
  · rw [hcut, hcut']; exact hle t d hd

end Simulationist
