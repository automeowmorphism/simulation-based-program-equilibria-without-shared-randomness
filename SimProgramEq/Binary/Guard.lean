module

public import SimProgramEq.Binary.Cells

@[expose] public section

/-!
# The programs for 2x2 games

The first tape entry selects a cell `n`, which stands for the action `n.bodd` at time `n.div2`.
Before playing, a player runs the opponent on tapes from earlier cells on which it should play the
action `W`. After a first mismatch at the cell `m` the player moves from the action `!H` to `H`
with probability `ρ m`.
-/

open MeasureTheory Set SimProgramEq
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

/-- The data of one player's program. -/
structure Guard where
  /-- The weights of the player's own cells. -/
  own : ℕ → ℝ
  /-- The weights of the opponent's cells. -/
  opp : ℕ → ℝ
  /-- The action of the opponent that is tested. -/
  W : Bool
  /-- The action that hurts the opponent. -/
  H : Bool
  /-- The probability of moving to `H` after a first mismatch at each cell. -/
  ρ : ℕ → I
  /-- Samples per cell. -/
  N : ℕ

namespace Guard

variable (G : Guard)

/-- The cells at which the opponent is tested. -/
def Tested (m : ℕ) : Prop := m.bodd = G.W ∧ 0 < G.opp m

/-- The samples that are run from the cell `n`. -/
def idx (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * n.div2) ×ˢ List.range G.N).filter fun p ↦ G.Tested p.1

lemma mem_idx {n : ℕ} {p : ℕ × ℕ} :
    p ∈ G.idx n ↔ (p.1 < 2 * n.div2 ∧ p.2 < G.N) ∧ G.Tested p.1 := by
  obtain ⟨a, b⟩ := p
  simp only [idx, List.mem_filter, decide_eq_true_eq]
  exact and_congr_left fun _ ↦ List.pair_mem_product.trans (by simp only [List.mem_range])

/-- The tape of the sample `p`. -/
def query (r : Tape) (p : ℕ × ℕ) : Tape := condAt (above G.opp) p.1 (block r p)

/-- Some sample at the cell `m` is not answered by `W`. -/
def Bad (n : ℕ) (l : List Bool) (m : ℕ) : Prop := ∃ k, ((m, k), !G.W) ∈ (G.idx n).zip l

/-- The output from the cell `n` after the answers `l`, where `u` is a random number. -/
def out (n : ℕ) (u : I) (l : List Bool) : Bool :=
  if h : ∃ m, G.Bad n l m then if u < G.ρ (Nat.find h) then G.H else n.bodd else n.bodd

/-- The player's cell. -/
def at' (r : Tape) : ℕ := cell G.own (r 0)

/-- The decision tree on the tape `r`. -/
def tree (r : Tape) : Tree Bool Bool :=
  seqTree ((G.idx (G.at' r)).map (G.query r)) (G.out (G.at' r) (r 2))

lemma measurable_at : Measurable G.at' := (measurable_cell _).comp (measurable_pi_apply 0)

lemma measurable_query (p : ℕ × ℕ) : Measurable fun r ↦ G.query r p :=
  (measurable_condAt _ _).comp (measurable_block p)

lemma measurableSet_out (n : ℕ) (l : List Bool) (a : Bool) :
    MeasurableSet {r : Tape | G.out n (r 2) l = a} := by
  have h : Measurable fun u : I ↦ G.out n u l := by
    unfold out
    split_ifs with h
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · exact measurable_const
  exact (h.comp (measurable_pi_apply 2)) (measurableSet_singleton a)

lemma tree_node (r : Tape) (h : List Bool) :
    (G.tree r).node h = if h' : h.length < (G.idx (G.at' r)).length then
      .inr (G.query r (G.idx (G.at' r))[h.length])
      else .inl (G.out (G.at' r) (r 2) (h.take (G.idx (G.at' r)).length)) := by
  rw [tree, seqTree_node]
  simp only [List.length_map, List.getElem_map]

/-- The program. -/
def program : Program Bool Bool where
  tree := G.tree
  outputs h a := by
    have : {r | (G.tree r).node h = .inl a} = ⋃ n, {r | G.at' r = n ∧
        ¬ h.length < (G.idx n).length ∧ G.out n (r 2) (h.take (G.idx n).length) = a} := by
      ext r
      simp only [mem_ofPred_eq, mem_iUnion, tree_node]
      constructor
      · intro hr
        by_cases h' : h.length < (G.idx (G.at' r)).length
        · rw [dite_eq_left h'] at hr; cases hr
        · rw [dite_eq_right h'] at hr; exact ⟨_, rfl, h', Sum.inl.inj hr⟩
      · rintro ⟨n, rfl, h', ho⟩
        rw [dite_eq_right h', ho]
    rw [this]
    exact MeasurableSet.iUnion fun n ↦ (G.measurable_at (measurableSet_singleton n)).inter
      ((MeasurableSet.const _).inter (G.measurableSet_out n _ a))
  queries h S hS := by
    have : {r | ∃ x ∈ S, (G.tree r).node h = .inr x} = ⋃ n, {r | G.at' r = n ∧
        ∃ h' : h.length < (G.idx n).length, G.query r (G.idx n)[h.length] ∈ S} := by
      ext r
      simp only [mem_ofPred_eq, mem_iUnion, tree_node]
      constructor
      · rintro ⟨x, hx, hr⟩
        by_cases h' : h.length < (G.idx (G.at' r)).length
        · rw [dite_eq_left h'] at hr; exact ⟨_, rfl, h', (Sum.inr.inj hr) ▸ hx⟩
        · rw [dite_eq_right h'] at hr; cases hr
      · rintro ⟨n, rfl, h', hq⟩
        exact ⟨_, hq, by rw [dite_eq_left h']⟩
    rw [this]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : h.length < (G.idx n).length
    · simp only [hn, exists_true_left]
      exact (G.measurable_at (measurableSet_singleton n)).inter ((G.measurable_query _) hS)
    · simp [hn]

lemma program_run (f : Tape → Option Bool) (r : Tape) : G.program.run f r =
    (((G.idx (G.at' r)).map (G.query r)).mapM f).map (G.out (G.at' r) (r 2)) := by
  simp only [Program.run, program, tree, seqTree_run]

lemma bad_map (n : ℕ) (g : ℕ × ℕ → Bool) (m : ℕ) :
    G.Bad n ((G.idx n).map g) m ↔ ∃ k, (m, k) ∈ G.idx n ∧ g (m, k) = !G.W := by
  have h : ∀ l : List (ℕ × ℕ), l.zip (l.map g) = l.map fun p ↦ (p, g p) := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simp [ih]
  simp only [Bad, h, List.mem_map, Prod.mk.injEq]
  exact exists_congr fun k ↦ ⟨by rintro ⟨p, hp, rfl, hg⟩; exact ⟨hp, hg⟩,
    fun ⟨h1, h2⟩ ↦ ⟨_, h1, rfl, h2⟩⟩

/-- The output when every sample is answered. -/
lemma run_eq (f : Tape → Option Bool) (r : Tape) (g : ℕ × ℕ → Bool)
    (hg : ∀ p ∈ G.idx (G.at' r), f (G.query r p) = some (g p)) :
    G.program.run f r = some (G.out (G.at' r) (r 2) ((G.idx (G.at' r)).map g)) := by
  have h : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, f (G.query r p) = some (g p)) →
      (l.map (G.query r)).mapM f = some (l.map g) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      rw [List.map_cons, List.mapM_cons, hl p (by simp),
        ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]
      rfl
  rw [program_run, h _ hg, Option.map_some]

/-- If every tested sample is answered by `W`, the program plays the action of its cell. -/
lemma run_of_answers (f : Tape → Option Bool) (r : Tape)
    (hf : ∀ p ∈ G.idx (G.at' r), f (G.query r p) = some G.W) :
    G.program.run f r = some (G.at' r).bodd := by
  rw [G.run_eq f r (fun _ ↦ G.W) hf, out, dite_eq_right]
  rintro ⟨m, hm⟩
  obtain ⟨k, -, h⟩ := (G.bad_map _ _ _).mp hm
  exact Bool.eq_not.mp h rfl

/-! ## Play against a guard with the matching data -/

section Match

variable {G} {G' : Guard} (h₁ : G.opp = G'.own) (h₂ : G'.opp = G.own)
  (hw : Weights G.own) (hw' : Weights G'.own)
include h₁ h₂ hw hw'

theorem play_honest (n : ℕ) :
    (∀ r, (G.at' r).div2 = n → play G.program G'.program r = some (G.at' r).bodd) ∧
    (∀ r, (G'.at' r).div2 = n → play G'.program G.program r = some (G'.at' r).bodd) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    constructor
    · intro r hr
      rw [play_unfold]
      refine G.run_of_answers _ r fun p hp ↦ ?_
      obtain ⟨⟨hp1, -⟩, hpW, hpos⟩ := G.mem_idx.mp hp
      have e : G'.at' (G.query r p) = p.1 := by
        rw [at', query, h₁]; exact cell_condAt hw' (h₁ ▸ hpos) _
      have hlt : p.1.div2 < n := by
        rw [Nat.div2_val] at hr hp1 ⊢; omega
      rw [(ih _ hlt).2 _ (by rw [e]), e, hpW]
    · intro r hr
      rw [play_unfold]
      refine G'.run_of_answers _ r fun p hp ↦ ?_
      obtain ⟨⟨hp1, -⟩, hpW, hpos⟩ := G'.mem_idx.mp hp
      have e : G.at' (G'.query r p) = p.1 := by
        rw [at', query, h₂]; exact cell_condAt hw (h₂ ▸ hpos) _
      have hlt : p.1.div2 < n := by
        rw [Nat.div2_val] at hr hp1 ⊢; omega
      rw [(ih _ hlt).1 _ (by rw [e]), e, hpW]

lemma play_eq (r : Tape) : play G.program G'.program r = some (G.at' r).bodd :=
  (play_honest h₁ h₂ hw hw' _).1 r rfl

end Match

/-! ## Play against any program that halts -/

variable {G} (hown : Weights G.own) (hopp : Weights G.opp) {f : Tape → Option Bool}
  (hf : ∀ o, MeasurableSet {r | f r = o}) (h0 : μ {x | f x = none} = 0)

include hopp hf h0 in
lemma ae_answered : ∀ᵐ r ∂μ, ∀ p : ℕ × ℕ, G.Tested p.1 → f (G.query r p) ≠ none := by
  rw [ae_all_iff]
  intro p
  by_cases hp : G.Tested p.1
  · simp only [hp, true_imp_iff]
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hpre : {r | f (G.query r p) = none} =
        (fun r ↦ block r p) ⁻¹' (condAt (above G.opp) p.1 ⁻¹' {x | f x = none}) := rfl
    rw [hpre, (measurePreserving_block p).measure_preimage
      ((measurable_condAt _ _) (hf none)).nullMeasurableSet]
    exact condAt_cell_null hopp hp.2 (hf none) h0
  · simp [hp]

include hopp in
/-- The program halts against every opponent that halts almost surely on it. -/
lemma robust : Robust G.program := by
  intro D hD
  have h0 : μ {x | D.run G.program x = none} = 0 := by
    rw [Halts, ae_iff] at hD; simpa using hD
  filter_upwards [ae_answered hopp (D.measurable _) h0] with r hr
  rw [G.run_eq _ r (fun p ↦ (D.run G.program (G.query r p)).getD false) fun p hp ↦ ?_]
  · simp
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hr p (G.mem_idx.mp hp).2)
    simp [hb]

variable (G f) in
/-- One sample at the cell `m` on the block `z` is not answered by `W`. -/
def Mis (m : ℕ) (z : Tape) : Prop := G.Tested m ∧ f (condAt (above G.opp) m z) ≠ some G.W

variable (G) in
/-- The player's own action is `!H`, its time is later than that of the cell `m`, and it moves. -/
def Moves (m : ℕ) : Set (Fin 3 → I) :=
  {h | h 0 ∈ {u | cell G.own u ∈ {n | n.bodd = !G.H ∧ m < 2 * n.div2}} ∧ h 2 ∈ Iio (G.ρ m)}

include hf in
lemma measurableSet_mis (m : ℕ) : MeasurableSet {z | Mis G f m z} :=
  (MeasurableSet.const _).inter ((hf _).preimage (measurable_condAt _ _)).compl

variable (G) in
lemma measurableSet_moves (m : ℕ) : MeasurableSet (G.Moves m) :=
  ((measurableSet_cell G.own {n | n.bodd = !G.H ∧ m < 2 * n.div2}).preimage
    (measurable_pi_apply _ : Measurable fun h : Fin 3 → I ↦ h 0)).inter
    ((measurableSet_Iio (a := G.ρ m)).preimage
      (measurable_pi_apply _ : Measurable fun h : Fin 3 → I ↦ h 2))

/-- When the program plays `H`. -/
lemma run_eq_H (r : Tape) (hr : ∀ p : ℕ × ℕ, G.Tested p.1 → f (G.query r p) ≠ none) :
    G.program.run f r = some G.H ↔ r ∈ {r : Tape | r 0 ∈ {u | cell G.own u ∈ {n | n.bodd = G.H}}} ∪
      ⋃ m, split ⁻¹' (G.Moves m ×ˢ firstSet (Mis G f) G.N m) := by
  set g : ℕ × ℕ → Bool := fun p ↦ (f (G.query r p)).getD false
  have hg : ∀ p : ℕ × ℕ, G.Tested p.1 → f (G.query r p) = some (g p) := fun p hp ↦ by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hr p hp)
    simp [g, hb]
  have hbad : ∀ m, G.Bad (G.at' r) ((G.idx (G.at' r)).map g) m ↔
      m < 2 * (G.at' r).div2 ∧ ∃ k < G.N, Mis G f m ((split r).2 (m, k)) := by
    intro m
    rw [bad_map]
    simp only [mem_idx, Mis]
    constructor
    · rintro ⟨k, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, k, h2, h3, fun h5 ↦ ?_⟩
      have h6 := hg (m, k) h3
      rw [h4] at h6
      have h7 : f (G.query r (m, k)) = some G.W := h5
      rw [h6] at h7
      simp at h7
    · rintro ⟨h1, k, h2, h3, h4⟩
      refine ⟨k, ⟨⟨h1, h2⟩, h3⟩, ?_⟩
      have h6 : f (G.query r (m, k)) ≠ some G.W := h4
      rw [hg (m, k) h3] at h6
      exact Bool.eq_not.mpr fun h7 ↦ h6 (congrArg some h7)
  rw [G.run_eq f r g fun p hp ↦ hg p (G.mem_idx.mp hp).2, Option.some_inj]
  simp only [mem_union, mem_iUnion, mem_preimage, mem_prod, mem_firstSet, Moves, mem_ofPred_eq,
    mem_Iio, out]
  change _ ↔ (G.at' r).bodd = G.H ∨ ∃ m, (((G.at' r).bodd = !G.H ∧ m < 2 * (G.at' r).div2) ∧
    r 2 < G.ρ m) ∧ _
  by_cases hH : (G.at' r).bodd = G.H
  · simp [hH]
  · have hH' : (G.at' r).bodd = !G.H := Bool.eq_not.mpr hH
    have hne : (!G.H) ≠ G.H := fun h ↦ Bool.eq_not.mp h.symm rfl
    simp only [hH', true_and, hne, false_or]
    split_ifs with h h'
    · simp only [true_iff]
      obtain ⟨h1, h2⟩ := (hbad _).mp (Nat.find_spec h)
      refine ⟨_, ⟨h1, h'⟩, h2, fun s hs k hk hm ↦ Nat.find_min h hs ((hbad s).mpr ?_)⟩
      exact ⟨hs.trans h1, k, hk, hm⟩
    · simp only [hne, false_iff]
      rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
      refine h' ?_
      have : Nat.find h = m := by
        rw [Nat.find_eq_iff]
        refine ⟨(hbad m).mpr ⟨h1, h3⟩, fun s hs hb ↦ ?_⟩
        obtain ⟨-, k, hk, hm⟩ := (hbad s).mp hb
        exact h4 s hs k hk hm
      rwa [this]
    · simp only [hne, false_iff]
      rintro ⟨m, ⟨h1, -⟩, h3, -⟩
      exact h ⟨m, (hbad m).mpr ⟨h1, h3⟩⟩

variable (G) in
/-- The weight of the action `!H` at the times after that of the cell `m`. -/
def late (m : ℕ) : ℝ :=
  (volume {u : I | cell G.own u ∈ {n | n.bodd = !G.H ∧ m < 2 * n.div2}}).toReal

variable (G f) in
/-- The probability that a sample at the cell `m` is not answered by `W`. -/
def rate : ℕ → ℝ := mprob (Mis G f)

include hopp hf h0 in
/-- The probability that the program plays `H`. -/
theorem law_H : HasSum (fun m ↦ firstAt G.N (rate G f) m * (G.ρ m * G.late m))
    (law (G.program.run f) G.H -
      (volume {u : I | cell G.own u ∈ {n | n.bodd = G.H}}).toReal) := by
  have hM := measurableSet_mis (G := G) hf
  have hS := measurableSet_cell G.own {n | n.bodd = G.H}
  set S := {r : Tape | r 0 ∈ {u | cell G.own u ∈ {n | n.bodd = G.H}}}
  set Q := fun m ↦ split ⁻¹' (G.Moves m ×ˢ firstSet (Mis G f) G.N m)
  have hQm : ∀ m, MeasurableSet (Q m) := fun m ↦
    measurable_split ((G.measurableSet_moves m).prod (measurableSet_firstSet hM m))
  have hQd : Pairwise (Function.onFun Disjoint Q) := fun m m' hne ↦
    Set.disjoint_left.mpr fun r h h' ↦ hne (eq_of_mem_firstSet h.2 h'.2)
  have hSQ : Disjoint S (⋃ m, Q m) := by
    rw [Set.disjoint_iUnion_right]
    refine fun m ↦ Set.disjoint_left.mpr fun r h1 h2 ↦ ?_
    have e1 : (G.at' r).bodd = G.H := h1
    have e2 : (G.at' r).bodd = !G.H := h2.1.1.1
    rw [e1] at e2
    simp at e2
  have hlaw : law (G.program.run f) G.H = (μ (S ∪ ⋃ m, Q m)).toReal := by
    rw [law]
    refine congrArg _ (measure_congr ?_)
    filter_upwards [ae_answered hopp hf h0] with r hr
    exact run_eq_H r hr
  rw [hlaw, measure_union hSQ (.iUnion hQm), ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), μ_preimage_zero hS, add_sub_cancel_left, measure_iUnion hQd hQm]
  have hne : ∑' m, μ (Q m) ≠ ⊤ := by
    rw [← measure_iUnion hQd hQm]; exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _] at h
  convert h using 2 with m
  rw [measurePreserving_split.measure_preimage ((G.measurableSet_moves m).prod
    (measurableSet_firstSet hM m)).nullMeasurableSet, Measure.prod_prod, ν_firstSet hM, Moves,
    νh_pair (by decide) (measurableSet_cell _ _) measurableSet_Iio, unitInterval.volume_Iio,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (G.ρ m).2.1,
    ENNReal.toReal_ofReal (firstAt_nonneg (mprob_mem hM) m), late, rate]
  ring

end Guard

end Simulationist
