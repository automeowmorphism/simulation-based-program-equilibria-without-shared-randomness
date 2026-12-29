module

public import SimProgramEq.Sampler
public import SimProgramEq.Play

@[expose] public section

/-!
# The programs

Each program draws its time `T` from the first entry of its tape. At each step `t < T` it
runs the opponent `N` times on itself and fresh blocks of its tape, conditioned on the
opponent's time being `t`, and compares the answers with the opponent's baseline action.
Without a mismatch it plays its own baseline action; otherwise it plays the punishment for
the first step with a mismatch.
-/

open MeasureTheory Set
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {A B : Type}

/-- Call the opponent on each tape of `qs` in turn, then output `out` of the answers. -/
def seqTree : List Tape → (List B → A) → Tree A B
  | [], out => .output (out [])
  | x :: xs, out => .call x fun b ↦ seqTree xs fun bs ↦ out (b :: bs)

lemma seqTree_node : ∀ (qs : List Tape) (out : List B → A) (h : List B),
    (seqTree qs out).node h =
      if h' : h.length < qs.length then .inr qs[h.length] else .inl (out (h.take qs.length))
  | [], out, h => by simp [seqTree, Tree.node]
  | x :: xs, out, [] => by simp [seqTree, Tree.node]
  | x :: xs, out, b :: bs => by
    simp only [seqTree, Tree.node, seqTree_node xs, List.length_cons, Nat.add_lt_add_iff_right,
      List.getElem_cons_succ, List.take_succ_cons]

lemma seqTree_run (f : Tape → Option B) : ∀ (qs : List Tape) (out : List B → A),
    (seqTree qs out).run f = (qs.mapM f).map out
  | [], out => by simp [seqTree, Tree.run]
  | x :: xs, out => by
    simp only [seqTree, Tree.run, seqTree_run f xs, List.mapM_cons]
    cases f x <;> simp
    cases List.mapM f xs <;> rfl

lemma mapM_eq_some {f : Tape → Option B} {g : Tape → B} :
    ∀ {qs : List Tape}, (∀ x ∈ qs, f x = some (g x)) → qs.mapM f = some (qs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x (by simp), mapM_eq_some fun y hy ↦ h y (by simp [hy])]
    rfl

lemma mapM_ne_none {f : Tape → Option B} :
    ∀ {qs : List Tape}, (∀ x ∈ qs, f x ≠ none) → qs.mapM f ≠ none
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (h x (by simp))
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp
      (mapM_ne_none (qs := xs) fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    rw [List.mapM_cons, hb, hl]
    simp

/-- The data of one player's program. -/
structure Plan (A B : Type) where
  /-- The tail of the player's own time. -/
  tail : ℕ → ℝ
  /-- The tail of the opponent's time. -/
  otail : ℕ → ℝ
  /-- The player's baseline mixed strategy at each time. -/
  base : ℕ → A → ℝ
  /-- The opponent's baseline mixed strategy at each time. -/
  obase : ℕ → B → ℝ
  /-- The punishment after a first mismatch at each step. -/
  pun : ℕ → A → ℝ
  /-- Samples per step. -/
  N : ℕ

namespace Plan

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (π : Plan A B)

/-- The player's time. -/
def time (r : Tape) : ℕ := timeOf π.tail (r 0)

/-- The tape for sample `k` at step `t`. -/
def query (r : Tape) (t k : ℕ) : Tape := condAt π.otail t (block r (t, k))

/-- The opponent's baseline action on that tape. -/
def expected (r : Tape) (t k : ℕ) : B := samp (π.obase t) (block r (t, k) 1)

/-- All the queries, step by step. -/
def queries (r : Tape) : List Tape :=
  (List.range (π.time r * π.N)).map fun i ↦ π.query r (i / π.N) (i % π.N)

/-- Some answer at step `t` differs from the opponent's baseline action. -/
def mism (r : Tape) (l : List B) (t : ℕ) : Prop :=
  ∃ k < π.N, l[t * π.N + k]? ≠ some (π.expected r t k)

/-- The output after the answers `l`. -/
def out (r : Tape) (l : List B) : A :=
  if h : ∃ t, t < π.time r ∧ π.mism r l t then samp (π.pun (Nat.find h)) (r 2)
  else samp (π.base (π.time r)) (r 1)

/-- The decision tree on tape `r`. -/
def tree (r : Tape) : Tree A B := seqTree (π.queries r) (π.out r)

lemma length_queries (r : Tape) : (π.queries r).length = π.time r * π.N := by simp [queries]

lemma getElem_queries (r : Tape) {t k : ℕ} (hk : k < π.N) (ht : t * π.N + k < π.time r * π.N) :
    (π.queries r)[t * π.N + k]'(by rw [length_queries]; exact ht) = π.query r t k := by
  have hN : 0 < π.N := by omega
  simp only [queries, List.getElem_map, List.getElem_range]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hk, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

lemma mem_queries {r : Tape} {x : Tape} (hx : x ∈ π.queries r) :
    ∃ t < π.time r, ∃ k < π.N, x = π.query r t k := by
  simp only [queries, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hN : 0 < π.N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  refine ⟨i / π.N, ?_, i % π.N, Nat.mod_lt _ hN, rfl⟩
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)

/-- The conditions on the data used below. -/
structure Good : Prop where
  tail : Tail π.tail
  otail : Tail π.otail
  base : ∀ t, π.base t ∈ stdSimplex ℝ A
  obase : ∀ t, π.obase t ∈ stdSimplex ℝ B
  pun : ∀ t, π.pun t ∈ stdSimplex ℝ A

variable {π}

lemma out_eq_iff (r : Tape) (l : List B) (a : A) :
    π.out r l = a ↔
      (∃ t₀, t₀ < π.time r ∧ π.mism r l t₀ ∧ (∀ s, s < t₀ → ¬ π.mism r l s) ∧
        samp (π.pun t₀) (r 2) = a) ∨
      ((∀ s, s < π.time r → ¬ π.mism r l s) ∧ samp (π.base (π.time r)) (r 1) = a) := by
  unfold out
  split_ifs with h
  · constructor
    · intro ha
      exact .inl ⟨_, (Nat.find_spec h).1, (Nat.find_spec h).2,
        fun s hs hm ↦ Nat.find_min h hs ⟨hs.trans (Nat.find_spec h).1, hm⟩, ha⟩
    · rintro (⟨t₀, ht₀, hm, hmin, ha⟩ | ⟨hno, -⟩)
      · have : Nat.find h = t₀ := by
          rw [Nat.find_eq_iff]
          exact ⟨⟨ht₀, hm⟩, fun s hs ⟨_, hms⟩ ↦ hmin s hs hms⟩
        rw [this]; exact ha
      · exact absurd (Nat.find_spec h).2 (hno _ (Nat.find_spec h).1)
  · constructor
    · intro ha
      exact .inr ⟨fun s hs hm ↦ h ⟨s, hs, hm⟩, ha⟩
    · rintro (⟨t₀, ht₀, hm, -, -⟩ | ⟨-, ha⟩)
      · exact absurd ⟨t₀, ht₀, hm⟩ h
      · exact ha

variable (hπ : π.Good)
include hπ

lemma measurable_time : Measurable π.time :=
  (measurable_timeOf hπ.tail).comp (measurable_pi_apply 0)

omit hπ in
lemma measurable_query (t k : ℕ) : Measurable fun r ↦ π.query r t k :=
  (measurable_condAt _ _).comp (measurable_block (t, k))

lemma measurable_mism (l : List B) (t : ℕ) : Measurable fun r ↦ π.mism r l t := by
  refine Measurable.exists fun k ↦ Measurable.and measurable_const ?_
  rcases hl : l[t * π.N + k]? with _ | b
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    exact measurable_const
  · simp only [ne_eq, Option.some.injEq]
    refine Measurable.not ?_
    have := (measurableSet_samp_eq (hπ.obase t) b).preimage
      (measurable_pi_apply _ : Measurable fun r : Tape ↦ r (3 + Nat.pair (Nat.pair t k) 1))
    exact measurableSet_setOfPred.mp (by simpa [expected, block, split, eq_comm] using this)

lemma measurableSet_time_out (n : ℕ) (l : List B) (a : A) :
    MeasurableSet {r | π.time r = n ∧ π.out r l = a} := by
  have hset : {r | π.time r = n ∧ π.out r l = a} = {r | π.time r = n ∧
      ((∃ t₀, t₀ < n ∧ π.mism r l t₀ ∧ (∀ s, s < t₀ → ¬ π.mism r l s) ∧
        samp (π.pun t₀) (r 2) = a) ∨
      ((∀ s, s < n → ¬ π.mism r l s) ∧ samp (π.base n) (r 1) = a))} := by
    ext r
    simp only [mem_ofPred_eq, out_eq_iff]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, h ▸ h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, h ▸ h'⟩
  rw [hset, measurableSet_setOfPred]
  have hsamp : ∀ (w : A → ℝ), w ∈ stdSimplex ℝ A → ∀ i,
      Measurable fun r : Tape ↦ samp w (r i) = a :=
    fun w hw i ↦ measurableSet_setOfPred.mp
      ((measurableSet_samp_eq hw a).preimage (measurable_pi_apply i))
  refine Measurable.and (measurableSet_setOfPred.mp
    ((measurable_time hπ) (measurableSet_singleton n))) (Measurable.or ?_ ?_)
  · refine Measurable.exists fun t₀ ↦ Measurable.and measurable_const
      (Measurable.and (measurable_mism hπ l t₀) (Measurable.and ?_ (hsamp _ (hπ.pun t₀) 2)))
    exact Measurable.forall fun s ↦ Measurable.imp measurable_const
      (measurable_mism hπ l s).not
  · exact Measurable.and (Measurable.forall fun s ↦ Measurable.imp measurable_const
      (measurable_mism hπ l s).not) (hsamp _ (hπ.base n) 1)

lemma tree_node (r : Tape) (h : List B) :
    (π.tree r).node h = if h.length < π.time r * π.N then
      .inr (π.query r (h.length / π.N) (h.length % π.N))
      else .inl (π.out r (h.take (π.time r * π.N))) := by
  rw [tree, seqTree_node]
  have hl := length_queries π r
  by_cases h' : h.length < π.time r * π.N
  · rw [if_pos h', dif_pos (hl ▸ h')]
    simp [queries]
  · rw [if_neg h', dif_neg (by rw [hl]; exact h'), hl]

/-- The program of a plan. -/
def program : Program A B where
  tree := π.tree
  outputs h a := by
    have : {r | (π.tree r).node h = .inl a} = ⋃ n, {r | π.time r = n ∧
        ¬ h.length < n * π.N ∧ π.out r (h.take (n * π.N)) = a} := by
      ext r
      simp only [mem_ofPred_eq, mem_iUnion, tree_node hπ]
      constructor
      · intro hr
        by_cases h' : h.length < π.time r * π.N
        · rw [if_pos h'] at hr; cases hr
        · rw [if_neg h'] at hr; exact ⟨_, rfl, h', Sum.inl.inj hr⟩
      · rintro ⟨n, rfl, h', ho⟩
        rw [if_neg h', ho]
    rw [this]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : h.length < n * π.N
    · simp [hn]
    · simp only [hn, not_false_eq_true, true_and]
      exact measurableSet_time_out hπ n _ a
  queries h S hS := by
    have : {r | ∃ x ∈ S, (π.tree r).node h = .inr x} = ⋃ n, {r | π.time r = n ∧
        h.length < n * π.N ∧ π.query r (h.length / π.N) (h.length % π.N) ∈ S} := by
      ext r
      simp only [mem_ofPred_eq, mem_iUnion, tree_node hπ]
      constructor
      · rintro ⟨x, hx, hr⟩
        by_cases h' : h.length < π.time r * π.N
        · rw [if_pos h'] at hr; exact ⟨_, rfl, h', (Sum.inr.inj hr) ▸ hx⟩
        · rw [if_neg h'] at hr; cases hr
      · rintro ⟨n, rfl, h', hq⟩
        exact ⟨_, hq, by rw [if_pos h']⟩
    rw [this]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : h.length < n * π.N
    · simp only [hn, true_and]
      exact ((measurable_time hπ) (measurableSet_singleton n)).inter
        ((measurable_query _ _) hS)
    · simp [hn]

lemma program_run (f : Tape → Option B) (r : Tape) :
    (π.program hπ).run f r = ((π.queries r).mapM f).map (π.out r) := by
  simp only [Program.run, program, tree, seqTree_run]

omit hπ in
lemma query_one (r : Tape) (t k : ℕ) : π.query r t k 1 = block r (t, k) 1 := by
  simp only [query, condAt]; exact cond_succ _ _ _ 0

/-- Against answers that match the opponent's baseline, the program plays its baseline. -/
lemma run_of_answers (g : Tape → Option B) (r : Tape)
    (hg : ∀ t < π.time r, ∀ k < π.N, g (π.query r t k) = some (π.expected r t k)) :
    (π.program hπ).run g r = some (samp (π.base (π.time r)) (r 1)) := by
  have hall : ∀ x ∈ π.queries r,
      g x = some (samp (π.obase (timeOf π.otail (x 0))) (x 1)) := by
    intro x hx
    obtain ⟨t, ht, k, hk, rfl⟩ := π.mem_queries hx
    rw [hg t ht k hk, expected, query_one, query, timeOf_condAt hπ.otail]
  rw [program_run, mapM_eq_some hall, Option.map_some]
  congr 1
  rw [out, dif_neg]
  rintro ⟨t, ht, k, hk, hne⟩
  apply hne
  have hi : t * π.N + k < (π.queries r).length := by
    rw [length_queries]; nlinarith
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    getElem_queries π r hk (by rwa [length_queries] at hi), query_one, expected, query,
    timeOf_condAt hπ.otail]

/-- The program halts once every query is answered. -/
lemma run_ne_none (f : Tape → Option B) (r : Tape)
    (hf : ∀ t < π.time r, ∀ k < π.N, f (π.query r t k) ≠ none) :
    (π.program hπ).run f r ≠ none := by
  rw [program_run]
  have : (π.queries r).mapM f ≠ none := mapM_ne_none fun x hx ↦ by
    obtain ⟨t, ht, k, hk, rfl⟩ := π.mem_queries hx
    exact hf t ht k hk
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp this
  rw [hl]; simp

/-- The program halts against every opponent that halts almost surely on it. -/
lemma robust : Robust (π.program hπ) := by
  intro D hD
  set f := D.run (π.program hπ)
  have hE : MeasurableSet {x | f x = none} := D.measurable _ none
  have h0 : μ {x | f x = none} = 0 := by
    rw [Halts, ae_iff] at hD; simpa using hD
  have hq : ∀ t k, ∀ᵐ r ∂μ, f (π.query r t k) ≠ none := by
    intro t k
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hpre : {r | f (π.query r t k) = none} =
        (fun r ↦ block r (t, k)) ⁻¹' (condAt π.otail t ⁻¹' {x | f x = none}) := rfl
    rw [hpre, (measurePreserving_block (t, k)).measure_preimage
      ((measurable_condAt _ _) hE).nullMeasurableSet]
    exact condAt_null hπ.otail t hE h0
  have hall : ∀ᵐ r ∂μ, ∀ t k, f (π.query r t k) ≠ none := by
    rw [ae_all_iff]; intro t; rw [ae_all_iff]; exact hq t
  filter_upwards [hall] with r hr
  exact run_ne_none hπ f r fun t _ k _ ↦ hr t k

end Plan

/-- Two plans that agree about each other's data. -/
structure Matched (π₁ : Plan A B) (π₂ : Plan B A) : Prop where
  tail₁ : π₁.otail = π₂.tail
  tail₂ : π₂.otail = π₁.tail
  base₁ : π₁.obase = π₂.base
  base₂ : π₂.obase = π₁.base

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {π₁ : Plan A B} {π₂ : Plan B A} (hm : Matched π₁ π₂) (h₁ : π₁.Good) (h₂ : π₂.Good)
include hm

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
lemma Matched.symm : Matched π₂ π₁ := ⟨hm.tail₂, hm.tail₁, hm.base₂, hm.base₁⟩

/-- The time of a query is the step it belongs to. -/
lemma time_query (h₂ : π₂.Good) (r : Tape) (t k : ℕ) : π₂.time (π₁.query r t k) = t := by
  rw [Plan.time, Plan.query, ← hm.tail₁]
  exact timeOf_condAt (hm.tail₁ ▸ h₂.tail) t _

include h₁ h₂

/-- On the path of play both programs play the baseline of their time, everywhere. -/
theorem play_baseline (n : ℕ) :
    (∀ r, π₁.time r = n → play (π₁.program h₁) (π₂.program h₂) r =
      some (samp (π₁.base (π₁.time r)) (r 1))) ∧
    (∀ r, π₂.time r = n → play (π₂.program h₂) (π₁.program h₁) r =
      some (samp (π₂.base (π₂.time r)) (r 1))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    constructor
    · intro r hr
      rw [play_unfold]
      refine Plan.run_of_answers h₁ _ r fun t ht k _ ↦ ?_
      rw [(ih t (hr ▸ ht)).2 _ (time_query hm h₂ r t k), time_query hm h₂, Plan.expected,
        Plan.query_one, hm.base₁]
    · intro r hr
      rw [play_unfold]
      refine Plan.run_of_answers h₂ _ r fun t ht k _ ↦ ?_
      rw [(ih t (hr ▸ ht)).1 _ (time_query hm.symm h₁ r t k), time_query hm.symm h₁,
        Plan.expected, Plan.query_one, hm.base₂]

lemma play_eq₁ (r : Tape) :
    play (π₁.program h₁) (π₂.program h₂) r =
      some (samp (π₁.base (π₁.time r)) (r 1)) :=
  (play_baseline hm h₁ h₂ _).1 r rfl

lemma play_eq₂ (r : Tape) :
    play (π₂.program h₂) (π₁.program h₁) r =
      some (samp (π₂.base (π₂.time r)) (r 1)) :=
  (play_baseline hm h₁ h₂ _).2 r rfl

end Simulationist
