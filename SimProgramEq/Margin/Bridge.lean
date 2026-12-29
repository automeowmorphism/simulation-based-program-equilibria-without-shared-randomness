module

public import SimProgramEq.Margin.Main
public import SimProgramEq.Three.Necessity

@[expose] public section

/-!
# Decision trees as simulationist programs

A decision tree that calls its opponent on itself is a `Bot` of the three-player development, so
the positive theorem can be stated with the same notion of program as the impossibility theorems.
-/

open MeasureTheory
open scoped Classical unitInterval

noncomputable section
namespace Simulationist

open Uncorrelated (Player Game Profile Test12 Bot Bots Command Reply Runs Inputs Programs Edit
  IsPlay HaltTogether Supported expectedUtility lawOf productPay submit deviate opponents)

set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-! ## Measurability of runs -/

section Measurability

variable {X Y : Type}

lemma Tree.run_eq_some_iff (f : Tape → Option Y) (a : X) : ∀ τ : Tree X Y, τ.run f = some a ↔
    ∃ h : List Y, τ.node h = .inl a ∧
      ∀ k : Fin h.length, ∃ t ∈ {t | f t = some h[k]}, τ.node (h.take k) = .inr t
  | .output b => by
    constructor
    · intro h
      exact ⟨[], congrArg Sum.inl (Option.some_injective _ h), fun k ↦ k.elim0⟩
    · rintro ⟨h, h1, -⟩
      exact congrArg some (Sum.inl_injective h1)
  | .call t k => by
    constructor
    · intro h
      obtain ⟨y, hy, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l, h1, h2⟩ := (Tree.run_eq_some_iff f a (k y)).mp hr
      refine ⟨y :: l, h1, fun ⟨n, hn⟩ ↦ ?_⟩
      cases n with
      | zero => exact ⟨t, hy, rfl⟩
      | succ n => exact h2 ⟨n, Nat.lt_of_succ_lt_succ hn⟩
    · rintro ⟨h, h1, h2⟩
      cases h with
      | nil => cases h1
      | cons y l =>
        obtain ⟨t', ht', e⟩ := h2 ⟨0, Nat.succ_pos _⟩
        cases e
        refine Option.bind_eq_some_iff.mpr ⟨y, ht', (Tree.run_eq_some_iff f a (k y)).mpr
          ⟨l, h1, fun ⟨n, hn⟩ ↦ h2 ⟨n + 1, Nat.succ_lt_succ hn⟩⟩⟩

lemma Program.measurableSet_run [Finite Y] (P : Program X Y) {f : Tape → Option Y}
    (hf : ∀ y, MeasurableSet {t | f t = some y}) (a : X) :
    MeasurableSet {r | P.run f r = some a} := by
  simp only [Program.run, Tree.run_eq_some_iff]
  refine measurableSet_setOfPred.mpr (.exists fun h ↦ .and
    (measurableSet_setOfPred.mp (P.outputs h a)) (.forall fun k ↦ ?_))
  exact measurableSet_setOfPred.mp (P.queries _ _ (hf _))

lemma measurableSet_approx [Finite X] [Finite Y] (P : Program X Y) (Q : Program Y X) (n : ℕ) :
    (∀ a, MeasurableSet {r | (approx P Q n).1 r = some a}) ∧
      ∀ b, MeasurableSet {r | (approx P Q n).2 r = some b} := by
  induction n with
  | zero => simp [approx]
  | succ n ih => exact ⟨P.measurableSet_run ih.2, Q.measurableSet_run ih.1⟩

lemma measurableSet_play [Finite X] [Finite Y] (P : Program X Y) (Q : Program Y X) (a : X) :
    MeasurableSet {r | play P Q r = some a} := by
  simp only [play_eq_some_iff]
  exact measurableSet_setOfPred.mpr (.exists fun n ↦
    measurableSet_setOfPred.mp ((measurableSet_approx P Q n).1 a))

lemma measurableSet_none [Finite X] {f : Tape → Option X}
    (h : ∀ a, MeasurableSet {r | f r = some a}) (o : Option X) : MeasurableSet {r | f r = o} := by
  cases o with
  | some a => exact h a
  | none =>
    have : {r | f r = none} = (⋃ a, {r | f r = some a})ᶜ := by
      ext r; simp [Option.eq_none_iff_forall_ne_some]
    rw [this]
    exact (MeasurableSet.iUnion h).compl

end Measurability

variable {A : Player 1 → Type} {i j : Player 1}

/-! ## The translation -/

/-- The answers of player `j` in a list of answers. -/
def answers (j : Player 1) (l : List (Reply A)) : List (A j) :=
  l.filterMap fun b ↦ if h : b.1 = j then some (h ▸ b.2) else none

/-- A decision tree as a simulationist program: every call runs the opponent on the program
itself. -/
def Program.toBot (P : Program (A i) (A j)) : Bot A i :=
  .node Empty Empty.elim (fun r l ↦ match (P.tree r).node (answers j l.reverse) with
    | .inl a => .done a
    | .inr t => .ask (.input 0) (fun _ ↦ .here) t) (fun l ↦ l.elim)

lemma answers_append (l : List (Reply A)) (b : A j) :
    answers j (l ++ [⟨j, b⟩]) = answers j l ++ [b] := by
  simp [answers, List.filterMap_append]

/-- If the opponent answers as `f` says, then so does the translated program. If `f` is given by
runs of depth at most `N`, then a run of depth `n` only uses answers of depth less than `n`. -/
lemma Program.runs_toBot (P : Program (A i) (A j)) {opp : Uncorrelated.Program A}
    {f : ℕ → Tape → Option (A j)} {N : ℕ}
    (hf : ∀ t y, f N t = some y → ∃ n ≤ N, (∀ M, n ≤ M → f M t = some y) ∧
      Runs A opp (fun _ ↦ .plain P.toBot) t [] n ⟨j, y⟩) {r : Tape}
    {a : A i} (h : P.run (f N) r = some a) :
    ∃ n ≤ N + 1, (∀ M, n ≤ M + 1 → P.run (f M) r = some a) ∧
      Runs A (.plain P.toBot) (fun _ ↦ opp) r [] n ⟨i, a⟩ := by
  have key : ∀ (τ : Tree (A i) (A j)) (l : List (Reply A)),
      (∀ h', (P.tree r).node (answers j l.reverse ++ h') = τ.node h') → τ.run (f N) = some a →
      ∃ n ≤ N + 1, (∀ M, n ≤ M + 1 → τ.run (f M) = some a) ∧
        Runs A (.plain P.toBot) (fun _ ↦ opp) r l n ⟨i, a⟩ := by
    intro τ
    induction τ with
    | output b =>
      intro l hl hr
      have hb : b = a := Option.some_injective _ hr
      have h0 := hl []
      rw [List.append_nil] at h0
      refine ⟨1, by omega, fun _ _ ↦ congrArg some hb, .done (.plain _) ?_⟩
      rw [h0, hb]
      rfl
    | call t k ih =>
      intro l hl hr
      obtain ⟨y, hy, hr⟩ := Option.bind_eq_some_iff.mp hr
      have h0 := hl []
      rw [List.append_nil] at h0
      obtain ⟨n₁, hn₁, hM₁, h₁⟩ := hf t y hy
      obtain ⟨n₂, hn₂, hM₂, h₂⟩ := ih y (⟨j, y⟩ :: l) (fun h' ↦ by
        rw [List.reverse_cons, answers_append, List.append_assoc, hl]
        rfl) hr
      refine ⟨max (n₁ + 1) n₂, by omega, fun M hM ↦ Option.bind_eq_some_iff.mpr
        ⟨y, hM₁ M (by omega), hM₂ M (by omega)⟩, ?_⟩
      refine .ask (b := ⟨j, y⟩) (s := t) (dst := .input 0) (args := fun _ ↦ .here)
        (.plain _) ?_ h₁ h₂
      rw [h0]
      rfl
  exact key _ [] (fun h' ↦ rfl) h

/-- The case in which the answers of the opponent are not counted. -/
lemma Program.runs_toBot' (P : Program (A i) (A j)) {opp : Uncorrelated.Program A}
    {f : Tape → Option (A j)}
    (hf : ∀ t y, f t = some y → ∃ n, Runs A opp (fun _ ↦ .plain P.toBot) t [] n ⟨j, y⟩)
    {r : Tape} {a : A i} (h : P.run f r = some a) :
    ∃ n, Runs A (.plain P.toBot) (fun _ ↦ opp) r [] n ⟨i, a⟩ := by
  have key : ∀ (τ : Tree (A i) (A j)) (l : List (Reply A)),
      (∀ h', (P.tree r).node (answers j l.reverse ++ h') = τ.node h') → τ.run f = some a →
      ∃ n, Runs A (.plain P.toBot) (fun _ ↦ opp) r l n ⟨i, a⟩ := by
    intro τ
    induction τ with
    | output b =>
      intro l hl hr
      have hb : b = a := Option.some_injective _ hr
      have h0 := hl []
      rw [List.append_nil] at h0
      refine ⟨1, .done (.plain _) ?_⟩
      rw [h0, hb]
      rfl
    | call t k ih =>
      intro l hl hr
      obtain ⟨y, hy, hr⟩ := Option.bind_eq_some_iff.mp hr
      have h0 := hl []
      rw [List.append_nil] at h0
      obtain ⟨n₁, h₁⟩ := hf t y hy
      obtain ⟨n₂, h₂⟩ := ih y (⟨j, y⟩ :: l) (fun h' ↦ by
        rw [List.reverse_cons, answers_append, List.append_assoc, hl]
        rfl) hr
      refine ⟨_, .ask (b := ⟨j, y⟩) (s := t) (dst := .input 0) (args := fun _ ↦ .here)
        (.plain _) ?_ h₁ h₂⟩
      rw [h0]
      rfl
  exact key _ [] (fun h' ↦ rfl) h

lemma runs_approx (P : Program (A i) (A j)) (Q : Program (A j) (A i)) (N : ℕ) :
    (∀ r a, (approx P Q N).1 r = some a → ∃ n ≤ N,
      (∀ M, n ≤ M → (approx P Q M).1 r = some a) ∧
      Runs A (.plain P.toBot) (fun _ ↦ .plain Q.toBot) r [] n ⟨i, a⟩) ∧
    ∀ r b, (approx P Q N).2 r = some b → ∃ n ≤ N,
      (∀ M, n ≤ M → (approx P Q M).2 r = some b) ∧
      Runs A (.plain Q.toBot) (fun _ ↦ .plain P.toBot) r [] n ⟨j, b⟩ := by
  induction N with
  | zero => exact ⟨fun _ _ h ↦ absurd h (by simp [approx]), fun _ _ h ↦ absurd h (by simp [approx])⟩
  | succ N ih =>
    constructor
    · intro r a h
      obtain ⟨n, hn, hM, hr⟩ := P.runs_toBot (f := fun M ↦ (approx P Q M).2) ih.2 h
      refine ⟨n, hn, fun M hnM ↦ ?_, hr⟩
      have := hr.depth_pos
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (this.trans hnM)
      exact hM M hnM
    · intro r a h
      obtain ⟨n, hn, hM, hr⟩ := Q.runs_toBot (f := fun M ↦ (approx P Q M).1) ih.1 h
      refine ⟨n, hn, fun M hnM ↦ ?_, hr⟩
      have := hr.depth_pos
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (this.trans hnM)
      exact hM M hnM

/-- The first stage at which `P` answers, and `0` if it never does. -/
def depth (P : Program (A i) (A j)) (Q : Program (A j) (A i)) (r : Tape) : ℕ :=
  sInf {n | (approx P Q n).1 r ≠ none}

lemma runs_play (P : Program (A i) (A j)) (Q : Program (A j) (A i)) {r : Tape} {a : A i}
    (h : play P Q r = some a) :
    Runs A (.plain P.toBot) (fun _ ↦ .plain Q.toBot) r [] (depth P Q r) ⟨i, a⟩ := by
  obtain ⟨N, hN⟩ := (play_eq_some_iff P Q r a).mp h
  have hne : {n | (approx P Q n).1 r ≠ none}.Nonempty := ⟨N, by simp [hN]⟩
  obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp (Nat.sInf_mem hne)
  have he : a' = a :=
    Option.some_injective _ (((play_eq_some_iff P Q r a').mpr ⟨_, ha'⟩).symm.trans h)
  subst he
  obtain ⟨n, hn, hM, hr⟩ := (runs_approx P Q _).1 r a' ha'
  have h2 : depth P Q r ≤ n := Nat.sInf_le (by simp [hM n le_rfl])
  rwa [le_antisymm h2 hn]

lemma measurableSet_le_depth [Finite (A i)] [Finite (A j)] (P : Program (A i) (A j))
    (Q : Program (A j) (A i)) (n : ℕ) :
    MeasurableSet {r | n ≤ depth P Q r} := by
  have hm := fun k ↦ measurableSet_none (measurableSet_approx P Q k).1 none
  have : {r | n ≤ depth P Q r} = {r | n = 0} ∪ ((⋃ k, {r | (approx P Q k).1 r = none}ᶜ) ∩
      ⋂ k ∈ Set.Iio n, {r | (approx P Q k).1 r = none}) := by
    ext r
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_Iio,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact .inl h0
      · have hne : {k | (approx P Q k).1 r ≠ none}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [depth, hemp, Nat.sInf_empty] at h
          omega
        exact .inr ⟨hne, fun k hk ↦ not_not.mp (Nat.notMem_of_lt_sInf (hk.trans_le h))⟩
    · rintro (h | ⟨hne, h⟩)
      · omega
      · by_contra hlt
        exact Nat.sInf_mem (s := {k | (approx P Q k).1 r ≠ none}) hne (h _ (not_le.mp hlt))
  rw [this]
  exact (MeasurableSet.const _).union ((MeasurableSet.iUnion fun k ↦ (hm k).compl).inter
    (.biInter (Set.to_countable _) fun k _ ↦ hm k))

/-! ## Edits -/

/-- The run of an edited program, where `d` is the depth of the original run. -/
def edited {X : Type} (e : Edit X) (d : Tape → ℕ) (f : Tape → Option X) (r : Tape) : Option X :=
  (f r).map (e.run r (d r))

lemma measurableSet_edited {X : Type} [Finite X] (e : Edit X) {d : Tape → ℕ}
    (hd : ∀ n, MeasurableSet {r | n ≤ d r}) {f : Tape → Option X}
    (hf : ∀ a, MeasurableSet {r | f r = some a}) (a : X) :
    MeasurableSet {r | edited e d f r = some a} := by
  simp only [edited, Option.map_eq_some_iff, Edit.run, ite_eq_iff]
  have hm : Measurable fun r : Tape ↦ ⌊(r 0 : ℝ) * 2 ^ e.level⌋₊ :=
    Nat.measurable_floor.comp
      ((measurable_subtypeVal.comp (measurable_pi_apply 0)).mul_const _)
  have h1 : Measurable fun r : Tape ↦ e.start ≤ d r := measurableSet_setOfPred.mp (hd _)
  refine measurableSet_setOfPred.mpr (.exists fun x ↦
    (measurableSet_setOfPred.mp (hf x)).and (.or (h1.and ?_) (h1.not.and measurable_const)))
  exact measurableSet_setOfPred.mp (hm (MeasurableSet.of_discrete (s := {k | e.change k x = a})))

lemma halts_edited {X : Type} (e : Edit X) (d : Tape → ℕ) {f : Tape → Option X} (h : Halts f) :
    Halts (edited e d f) := by
  filter_upwards [h] with r hr
  simpa [edited] using hr

/-! ## The equilibrium -/

section Play

variable [∀ i, Fintype (A i)]

lemma opponents_two (p : Programs A) :
    opponents p 0 = (fun _ ↦ p 1) ∧ opponents p 1 = fun _ ↦ p 0 := by
  constructor <;> funext k <;> obtain rfl : k = 0 := Subsingleton.elim _ _ <;> rfl

/-- Two runs that the programs follow give the play and the expected utilities. -/
lemma isPlay_of_runs (G : Game A) (p : Programs A) {f : Tape → Option (A 0)}
    {f' : Tape → Option (A 1)} (hf : ∀ a, MeasurableSet {r | f r = some a})
    (hf' : ∀ a, MeasurableSet {r | f' r = some a}) (h : Halts f) (h' : Halts f')
    (hr : ∀ r a, f r = some a → ∃ n, Runs A (p 0) (fun _ ↦ p 1) r [] n ⟨0, a⟩)
    (hr' : ∀ r a, f' r = some a → ∃ n, Runs A (p 1) (fun _ ↦ p 0) r [] n ⟨1, a⟩) :
    HaltTogether p ∧ ∃ X, IsPlay p X ∧
      ∀ i, expectedUtility G X i = programPayoff (twoPlayerUtility G i) f f' := by
  obtain ⟨r₀, hr₀⟩ := h.exists
  obtain ⟨r₀', hr₀'⟩ := h'.exists
  obtain ⟨a₀, -⟩ := Option.ne_none_iff_exists'.mp hr₀
  obtain ⟨b₀, -⟩ := Option.ne_none_iff_exists'.mp hr₀'
  let X : (i : Player 1) → Tape → A i :=
    Fin.cons (fun r ↦ (f r).getD a₀) (Fin.cons (fun r ↦ (f' r).getD b₀) finZeroElim)
  have e0 : ∀ᵐ r ∂μ, f r = some (X 0 r) := by
    filter_upwards [h] with r hr
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hr
    show f r = some ((f r).getD a₀)
    rw [ha]; rfl
  have e1 : ∀ᵐ r ∂μ, f' r = some (X 1 r) := by
    filter_upwards [h'] with r hr
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hr
    show f' r = some ((f' r).getD b₀)
    rw [ha]; rfl
  have m : ∀ {Z : Type} [Finite Z] {g : Tape → Option Z} (z₀ : Z),
      (∀ a, MeasurableSet {r | g r = some a}) → ∀ a, MeasurableSet {r | (g r).getD z₀ = a} := by
    intro Z _ g z₀ hg a
    have : {r | (g r).getD z₀ = a} = {r | g r = some a} ∪ ({r | g r = none} ∩ {_r | z₀ = a}) := by
      ext r; cases hgr : g r <;> simp [hgr]
    rw [this]
    exact (hg a).union ((measurableSet_none hg none).inter (.const _))
  have hX : IsPlay p X := by
    refine Fin.forall_fin_two.mpr ⟨⟨m a₀ hf, ?_⟩, m b₀ hf', ?_⟩
    · rw [(opponents_two p).1]
      filter_upwards [e0] with r h0 using hr r _ h0
    · rw [(opponents_two p).2]
      filter_upwards [e1] with r h1 using hr' r _ h1
  refine ⟨fun i ↦ (hX i).2.mono fun r ⟨n, hr⟩ ↦ ⟨n, _, hr⟩, X, hX, fun i ↦ ?_⟩
  rw [Uncorrelated.expectedUtility_eq G X (fun i ↦ (hX i).1), productPay_two, programPayoff_eq]
  congr 1
  · funext a
    exact congrArg ENNReal.toReal (measure_congr (e0.mono fun r hr ↦
      ⟨fun (ha : X 0 r = a) ↦ hr.trans (congrArg some ha),
        fun ha ↦ Option.some_injective _ (hr.symm.trans ha)⟩))
  · funext a
    exact congrArg ENNReal.toReal (measure_congr (e1.mono fun r hr ↦
      ⟨fun (ha : X 1 r = a) ↦ hr.trans (congrArg some ha),
        fun ha ↦ Option.some_injective _ (hr.symm.trans ha)⟩))

/-- An equilibrium of decision trees is one of simulationist programs. -/
theorem supported_of_programs (G : Game A) {v : Player 1 → ℝ} (P : Program (A 0) (A 1))
    (Q : Program (A 1) (A 0)) (hH : HaltsOutputIndependently P Q)
    (hE : ProgramEquilibrium (twoPlayerUtility G) P Q)
    (hv : ∀ i, programPayoff (twoPlayerUtility G i) (play P Q) (play Q P) = v i) :
    Supported G v := by
  obtain ⟨hP, hQ, rP, rQ⟩ := hH
  let b : Bots A := Fin.cons P.toBot (Fin.cons Q.toBot finZeroElim)
  have mP := measurableSet_play P Q
  have mQ := measurableSet_play Q P
  obtain ⟨h0, X, hX, hu⟩ := isPlay_of_runs G (submit b) mP mQ hP hQ
    (fun r a h ↦ ⟨_, runs_play P Q h⟩) (fun r a h ↦ ⟨_, runs_play Q P h⟩)
  -- player 0 edits
  have dev0 : ∀ e : Edit (A 0), HaltTogether (deviate b 0 e) ∧
      ∃ X, IsPlay (deviate b 0 e) X ∧ expectedUtility G X 0 ≤ v 0 := by
    intro e
    set f := edited e (depth P Q) (play P Q)
    have mf : ∀ a, MeasurableSet {r | f r = some a} :=
      measurableSet_edited e (measurableSet_le_depth P Q) mP
    let D : Deviation (A 0) (A 1) := ⟨fun _ ↦ f, fun _ ↦ measurableSet_none mf⟩
    have hf : Halts f := halts_edited e _ hP
    have hw : ∀ r a, f r = some a →
        ∃ n, Runs A (.wrap P.toBot e) (fun _ ↦ .plain Q.toBot) r [] n ⟨0, a⟩ := by
      intro r a h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, .wrap (runs_play P Q hx)⟩
    obtain ⟨h1, X, hX, hu⟩ := isPlay_of_runs G (deviate b 0 e) mf (Q.measurableSet_run mf) hf
      (rQ D hf) hw (fun r a h ↦ Q.runs_toBot' hw h)
    refine ⟨h1, X, hX, ?_⟩
    rw [hu, ← hv]
    exact hE.1 D hf (rQ D hf)
  have dev1 : ∀ e : Edit (A 1), HaltTogether (deviate b 1 e) ∧
      ∃ X, IsPlay (deviate b 1 e) X ∧ expectedUtility G X 1 ≤ v 1 := by
    intro e
    set f := edited e (depth Q P) (play Q P)
    have mf : ∀ a, MeasurableSet {r | f r = some a} :=
      measurableSet_edited e (measurableSet_le_depth Q P) mQ
    let D : Deviation (A 1) (A 0) := ⟨fun _ ↦ f, fun _ ↦ measurableSet_none mf⟩
    have hf : Halts f := halts_edited e _ hQ
    have hw : ∀ r a, f r = some a →
        ∃ n, Runs A (.wrap Q.toBot e) (fun _ ↦ .plain P.toBot) r [] n ⟨1, a⟩ := by
      intro r a h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, .wrap (runs_play Q P hx)⟩
    obtain ⟨h1, X, hX, hu⟩ := isPlay_of_runs G (deviate b 1 e) (P.measurableSet_run mf) mf
      (rP D hf) hf (fun r a h ↦ P.runs_toBot' hw h) hw
    refine ⟨h1, X, hX, ?_⟩
    have h2 := hE.2 D hf (rP D hf)
    rw [programPayoff_eq, programPayoff_eq, pay_flip (twoPlayerUtility G 1),
      pay_flip (twoPlayerUtility G 1), ← programPayoff_eq, ← programPayoff_eq, hv] at h2
    rw [hu]
    exact h2
  refine ⟨b, ⟨h0, fun i ↦ ?_⟩, ⟨X, hX, funext fun i ↦ (hu i).trans (hv i)⟩, fun i ↦ ?_⟩
  · fin_cases i
    · exact fun e ↦ (dev0 e).1
    · exact fun e ↦ (dev1 e).1
  · fin_cases i
    · exact fun e _ ↦ (dev0 e).2
    · exact fun e _ ↦ (dev1 e).2

/-- For two players, the condition of Theorem 12 with a positive margin is sufficient, in the same
words as in the impossibility theorems. -/
theorem supported_of_margin (G : Game A) (c : Profile A) (g : ℝ) (hg : 0 < g)
    (h : Test12 G c g) : Supported G (Uncorrelated.payoff G c) := by
  obtain ⟨P, Q, hH, hE, -, -, hv⟩ := exists_programEquilibrium G c g hg h
  exact supported_of_programs G P Q hH hE hv

end Play

end Simulationist
