module

public import SimProgramEq.Margin.Perturb
public import SimProgramEq.Defs
public import SimProgramEq.Assembly

@[expose] public section

/-!
# Two players: a margin in Theorem 12 is sufficient

The schedule of `Test12`, read from step 1 on, satisfies the hypotheses of
`exists_strict_schedules`, whose output is used to build the two programs.
-/

open Finset SimProgramEq
open scoped Classical

noncomputable section
namespace Simulationist

open Uncorrelated (Player Game Profile Test12 Schedule tailMass cutRow cutRows productPay)

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A : Player 1 → Type} [∀ i, Fintype (A i)]

lemma productPay_two (G : Game A) (p : Uncorrelated.Rows A) (i : Player 1) :
    productPay G p i = pay (twoPlayerUtility G i) (p 0) (p 1) := by
  rw [productPay, ← (piFinTwoEquiv A).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm]
  exact congrArg (· * twoPlayerUtility G i a b) (Fin.prod_univ_two _)

section Schedule

variable {c : Profile A} (D : Schedule c) (i : Player 1)

lemma tailMass_succ (t : ℕ) : tailMass D i t = D.weight i t + tailMass D i (t + 1) := by
  have h : Summable fun k ↦ D.weight i (t + k) :=
    (D.total i).summable.comp_injective (add_right_injective t)
  rw [tailMass, h.tsum_eq_zero_add, tailMass]
  exact congrArg₂ _ rfl (tsum_congr fun k ↦ by rw [add_assoc, add_comm 1 k])

/-- The schedule from step 1 on. -/
def shiftTail (t : ℕ) : ℝ := tailMass D i (t + 1)

/-- The strategies from step 1 on. -/
def shiftStage (t : ℕ) : A i → ℝ := vec (D.stage i (t + 1))

lemma shiftTail_sub (t : ℕ) : shiftTail D i t - shiftTail D i (t + 1) = D.weight i (t + 1) := by
  rw [shiftTail, shiftTail, tailMass_succ D i (t + 1), add_sub_cancel_right]

lemma sched : Sched (shiftTail D i) (shiftStage D i) where
  zero := by
    have h : tailMass D i 0 = 1 := by simpa [tailMass] using (D.total i).tsum_eq
    rw [tailMass_succ, D.zero, zero_add] at h
    exact h
  anti := antitone_nat_of_succ_le fun t ↦ by
    have := shiftTail_sub D i t
    linarith [(D.bounds i (t + 1)).1]
  nonneg t := tsum_nonneg fun k ↦ (D.bounds i _).1
  lim := by
    have h := tendsto_sum_nat_add (D.weight i)
    refine ((Filter.tendsto_add_atTop_iff_nat 1).mpr h).congr fun t ↦ ?_
    exact tsum_congr fun k ↦ by rw [add_comm]
  mem t := vec_mem _

lemma cutRow_eq (t : ℕ) (d : PMF (A i)) :
    cutRow D i (t + 1) d = cut (shiftTail D i) (shiftStage D i) t (vec d) := by
  funext a
  rw [cutRow, cut, sum_range_succ', D.zero, zero_mul, add_zero]
  exact congrArg₂ _ (sum_congr rfl fun k _ ↦ by rw [shiftTail_sub]; rfl) rfl

lemma avg_eq : avg (shiftTail D i) (shiftStage D i) = vec (c i) := by
  funext a
  have h := (hasSum_nat_add_iff' 1).mpr (D.average i a)
  simp only [range_one, sum_singleton, D.zero, zero_mul, sub_zero] at h
  refine HasSum.tsum_eq ?_
  simp only [shiftTail_sub]
  exact h

end Schedule

variable {c : Profile A}

lemma test_zero {G : Game A} {D : Schedule c} {g : ℝ} (h : ∀ (i : Player 1) (t : ℕ), 1 ≤ t →
    ∀ d : PMF (A i), (⨅ s : Profile A, productPay G (cutRows D i t d s) i) ≤
      Uncorrelated.payoff G c i - g * tailMass D i t) :
    Margin (fun a b ↦ twoPlayerUtility G 0 a b - Uncorrelated.payoff G c 0)
      (shiftTail D 0) (shiftStage D 0) (shiftTail D 1) (shiftStage D 1) g := by
  intro t d hd ε hε
  have : Nonempty (Profile A) := ⟨c⟩
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt
    ((h 0 (t + 1) (by omega) (toPMF hd)).trans_lt (lt_add_of_pos_right _ hε))
  refine ⟨vec (s 1), vec_mem _, ?_⟩
  rw [productPay_two] at hs
  have e0 : cutRows D 0 (t + 1) (toPMF hd) s 0 = cut (shiftTail D 0) (shiftStage D 0) t d := by
    rw [cutRows, Function.update_self, cutRow_eq, vec_toPMF]
  have e1 : cutRows D 0 (t + 1) (toPMF hd) s 1 =
      cut (shiftTail D 1) (shiftStage D 1) (t + 1) (vec (s 1)) := by
    rw [cutRows, Function.update_of_ne (by decide), cutRow_eq]
  rw [e0, e1] at hs
  have h0 := sched D 0
  have h1 := sched D 1
  rw [pay_sub_const _ _ (cut_mem h0.zero h0.anti h0.nonneg h0.mem _ hd)
    (cut_mem h1.zero h1.anti h1.nonneg h1.mem _ (vec_mem _))]
  simp only [shiftTail] at hs ⊢
  linarith

lemma test_one {G : Game A} {D : Schedule c} {g : ℝ} (h : ∀ (i : Player 1) (t : ℕ), 1 ≤ t →
    ∀ d : PMF (A i), (⨅ s : Profile A, productPay G (cutRows D i t d s) i) ≤
      Uncorrelated.payoff G c i - g * tailMass D i t) :
    Margin (fun b a ↦ twoPlayerUtility G 1 a b - Uncorrelated.payoff G c 1)
      (shiftTail D 1) (shiftStage D 1) (shiftTail D 0) (shiftStage D 0) g := by
  intro t d hd ε hε
  have : Nonempty (Profile A) := ⟨c⟩
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt
    ((h 1 (t + 1) (by omega) (toPMF hd)).trans_lt (lt_add_of_pos_right _ hε))
  refine ⟨vec (s 0), vec_mem _, ?_⟩
  rw [productPay_two] at hs
  have e0 : cutRows D 1 (t + 1) (toPMF hd) s 1 = cut (shiftTail D 1) (shiftStage D 1) t d := by
    rw [cutRows, Function.update_self, cutRow_eq, vec_toPMF]
  have e1 : cutRows D 1 (t + 1) (toPMF hd) s 0 =
      cut (shiftTail D 0) (shiftStage D 0) (t + 1) (vec (s 0)) := by
    rw [cutRows, Function.update_of_ne (by decide), cutRow_eq]
  rw [e0, e1] at hs
  have h0 := sched D 0
  have h1 := sched D 1
  rw [pay_sub_const (fun b a ↦ twoPlayerUtility G 1 a b) _
    (cut_mem h1.zero h1.anti h1.nonneg h1.mem _ hd)
    (cut_mem h0.zero h0.anti h0.nonneg h0.mem _ (vec_mem _)), pay_flip (twoPlayerUtility G 1)]
  simp only [shiftTail] at hs ⊢
  linarith

theorem exists_programEquilibrium (G : Game A) (c : Profile A) (g : ℝ)
    (hg : 0 < g) (h : Test12 G c g) :
    ∃ (P : Program (A 0) (A 1)) (Q : Program (A 1) (A 0)),
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium (twoPlayerUtility G) P Q ∧
      HasLaw (play P Q) (c 0) ∧ HasLaw (play Q P) (c 1) ∧
      ∀ i, programPayoff (twoPlayerUtility G i) (play P Q) (play Q P) =
        Uncorrelated.payoff G c i := by
  have : ∀ i, Nonempty (A i) := fun i ↦ ⟨(c i).support_nonempty.some⟩
  obtain ⟨D, hD⟩ := h
  have hv : ∀ i, pay (twoPlayerUtility G i) (vec (c 0)) (vec (c 1)) = Uncorrelated.payoff G c i :=
    fun i ↦ (productPay_two G (fun j a ↦ (c j a).toReal) i).symm
  obtain ⟨Λ, Λ', x, x', p, p', hT, hT', hx, hx', ha, ha', hp, hp', hpun, hpun'⟩ :=
    exists_strict_schedules (sched D 0) (sched D 1)
      (by rw [avg_eq, avg_eq, pay_sub_const _ _ (vec_mem _) (vec_mem _), hv, sub_self])
      (by rw [avg_eq, avg_eq, pay_sub_const (fun b a ↦ twoPlayerUtility G 1 a b) _ (vec_mem _)
            (vec_mem _), pay_flip (twoPlayerUtility G 1), hv, sub_self])
      hg (test_zero hD) (test_one hD)
  rw [avg_eq] at ha ha'
  let π₁ : Plan (A 0) (A 1) := ⟨Λ, Λ', x, x', p,
    ⌈2 * (∑ b, ∑ a, |twoPlayerUtility G 1 a b - Uncorrelated.payoff G c 1|) / (g / 8)⌉₊⟩
  let π₂ : Plan (A 1) (A 0) := ⟨Λ', Λ, x', x, p',
    ⌈2 * (∑ a, ∑ b, |twoPlayerUtility G 0 a b - Uncorrelated.payoff G c 0|) / (g / 8)⌉₊⟩
  have hm : Matched π₁ π₂ := ⟨rfl, rfl, rfl, rfl⟩
  have h₁ : π₁.Good := ⟨hT, hT', hx, hx', hp⟩
  have h₂ : π₂.Good := ⟨hT', hT, hx', hx, hp'⟩
  have hg8 : 0 < g / 8 := by positivity
  obtain ⟨hh, he⟩ := equilibrium_of_plans hm h₁ h₂ (twoPlayerUtility G)
    (v₁ := Uncorrelated.payoff G c 0) (v₂ := Uncorrelated.payoff G c 1)
    (by rw [show avg π₁.tail π₁.base = _ from ha, show avg π₂.tail π₂.base = _ from ha', hv])
    (by rw [show avg π₁.tail π₁.base = _ from ha, show avg π₂.tail π₂.base = _ from ha', hv])
    hg8 hg8 hpun hpun' (le_ceil_mul hg8) (le_ceil_mul hg8)
  have l₁ := (law_play₁ hm h₁ h₂).trans ha
  have l₂ := (law_play₂ hm h₁ h₂).trans ha'
  exact ⟨π₁.program h₁, π₂.program h₂, hh, he, hasLaw_of_law l₁, hasLaw_of_law l₂,
    fun i ↦ by rw [programPayoff_eq, l₁, l₂, hv]⟩

end Simulationist
