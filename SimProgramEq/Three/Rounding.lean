module

public import SimProgramEq.Three.Normal

@[expose] public section

/-!
# Rounding a mixed strategy to an assignment of small cells
-/

open Finset
open scoped Classical

noncomputable section
namespace Uncorrelated

/-- Cells of mass at most ε can be assigned so that no action gets more than its share plus ε. -/
lemma exists_assignment_le {X : Type} [Fintype X] [Nonempty X] {ε : ℝ} (n : ℕ) (p : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ ε) (q : X → ℝ) (hq : ∑ k ∈ range n, p k ≤ ∑ a, q a) :
    ∃ f : ℕ → X, ∀ a, ∑ k ∈ range n with f k = a, p k ≤ if 0 < q a then q a + ε else 0 := by
  have hε : 0 ≤ ε := (hp 0).1.trans (hp 0).2
  induction n generalizing q with
  | zero =>
    refine ⟨fun _ ↦ Classical.arbitrary X, fun a ↦ ?_⟩
    simp only [range_zero, filter_empty, sum_empty]
    split_ifs <;> linarith
  | succ n ih =>
    rw [sum_range_succ] at hq
    have hs : 0 ≤ ∑ k ∈ range n, p k := sum_nonneg fun k _ ↦ (hp k).1
    by_cases hex : ∃ a, 0 < q a
    · obtain ⟨a₀, ha₀⟩ := hex
      obtain ⟨f, hf⟩ := ih (Function.update q a₀ (q a₀ - p n)) (by
        rw [sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase]
        have := add_sum_erase univ q (mem_univ a₀)
        linarith)
      refine ⟨Function.update f n a₀, fun a ↦ ?_⟩
      have e1 : ∑ k ∈ range n with Function.update f n a₀ k = a, p k =
          ∑ k ∈ range n with f k = a, p k := by
        congr 1
        refine filter_congr fun k hk ↦ ?_
        rw [Function.update_of_ne (mem_range.mp hk).ne]
      rw [range_add_one, filter_insert, Function.update_self]
      have hfa := hf a
      by_cases h : a₀ = a
      · subst h
        rw [ite_eq_left rfl, sum_insert (by simp), e1, ite_eq_left ha₀]
        rw [Function.update_self] at hfa
        split_ifs at hfa <;> linarith [(hp n).2]
      · rw [ite_eq_right h, e1]
        rwa [Function.update_of_ne (Ne.symm h)] at hfa
    · push Not at hex
      have hz : ∑ a, q a ≤ 0 := sum_nonpos fun a _ ↦ hex a
      refine ⟨fun _ ↦ Classical.arbitrary X, fun a ↦ ?_⟩
      rw [ite_eq_right (hex a).not_gt]
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ (hp k).1).trans ?_
      rw [sum_range_succ]
      linarith

/-- Cells of mass at most ε realize every mixed strategy up to card * ε. -/
lemma exists_assignment {X : Type} [Fintype X] [Nonempty X] {ε : ℝ} (n : ℕ) (p : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ ε) (q : X → ℝ) (hq0 : ∀ a, 0 ≤ q a)
    (hq : ∑ k ∈ range n, p k = ∑ a, q a) :
    ∃ f : ℕ → X, ∀ a, |∑ k ∈ range n with f k = a, p k - q a| ≤ Fintype.card X * ε := by
  have hε : 0 ≤ ε := (hp 0).1.trans (hp 0).2
  obtain ⟨f, hf⟩ := exists_assignment_le n p hp q hq.le
  have hf' : ∀ a, ∑ k ∈ range n with f k = a, p k ≤ q a + ε := fun a ↦ by
    refine (hf a).trans ?_
    split_ifs
    · exact le_rfl
    · linarith [hq0 a]
  have hsum : ∑ a, ∑ k ∈ range n with f k = a, p k = ∑ a, q a := by
    rw [← hq]; exact sum_fiberwise _ _ _
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine ⟨f, fun a ↦ abs_le.mpr ⟨?_, by nlinarith [hf' a]⟩⟩
  have h1 := add_sum_erase univ (fun a ↦ ∑ k ∈ range n with f k = a, p k) (mem_univ a)
  have h2 := add_sum_erase univ q (mem_univ a)
  have h3 : ∑ x ∈ univ.erase a, ∑ k ∈ range n with f k = x, p k ≤
      ∑ x ∈ univ.erase a, (q x + ε) := sum_le_sum fun x _ ↦ hf' x
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ a), nsmul_eq_mul, card_univ,
    Nat.cast_sub Fintype.card_pos] at h3
  push_cast at h3
  linarith

/-- Changing one row by at most δ changes the payoff by at most a multiple of δ. -/
lemma productPay_update_le {m : ℕ} {A : Player m → Type} [∀ i, Fintype (A i)] (G : Game A)
    (p : Rows A) (i : Player m) (q : A i → ℝ) {δ : ℝ} (hp : ∀ j a, p j a ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ a, |p i a - q a| ≤ δ) :
    productPay G (Function.update p i q) i ≤
      productPay G p i + (∑ a : Actions A, |G.u a i|) * δ := by
  unfold productPay
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  set R := ∏ j ∈ univ.erase i, p j (a j)
  have hR0 : 0 ≤ R := prod_nonneg fun j _ ↦ (hp j _).1
  have hR1 : R ≤ 1 := prod_le_one₀ (fun j _ ↦ (hp j _).1) fun j _ ↦ (hp j _).2
  have e1 : ∏ j, Function.update p i q j (a j) = q (a i) * R := by
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have e2 : ∏ j, p j (a j) = p i (a i) * R := (mul_prod_erase univ _ (mem_univ i)).symm
  rw [e1, e2]
  have h1 : |G.u a i * ((q (a i) - p i (a i)) * R)| ≤ |G.u a i| * δ := by
    rw [abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg hR0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (mul_le_of_le_one_right (abs_nonneg _) hR1).trans (h _)
  have h2 := (abs_le.mp h1).2
  have h3 : G.u a i * (q (a i) * R) =
      G.u a i * (p i (a i) * R) + G.u a i * ((q (a i) - p i (a i)) * R) := by ring
  linarith

end Uncorrelated

end
