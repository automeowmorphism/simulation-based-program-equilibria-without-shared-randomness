module

public import SimProgramEq.Defs

@[expose] public section

open MeasureTheory
open scoped Classical unitInterval

noncomputable section
namespace Uncorrelated

variable {m : ℕ} {A : Player m → Type}

lemma IsBot.unique {i j : Player m} {q : Program A} {p : Bot A i} {p' : Bot A j}
    {env env' : ℕ → Program A} (h : IsBot q p env) (h' : IsBot q p' env') :
    (⟨i, p⟩ : Σ i, Bot A i) = ⟨j, p'⟩ ∧ env = env' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- A run has one depth and one answer. -/
lemma Runs.unique {q : Program A} {xs : Inputs A} {r : Tape} {l : List (Reply A)}
    {b b' : Reply A} {n n' : ℕ} (H : Runs A q xs r l n b) (H' : Runs A q xs r l n' b') :
    n = n' ∧ b = b' := by
  induction H generalizing b' n' with
  | done hb cmd =>
    cases H' with
    | done hb' cmd' =>
      obtain ⟨h1, rfl⟩ := hb.unique hb'
      cases h1; rw [cmd] at cmd'; cases cmd'; exact ⟨rfl, rfl⟩
    | ask hb' cmd' _ _ =>
      obtain ⟨h1, rfl⟩ := hb.unique hb'
      cases h1; rw [cmd] at cmd'; cases cmd'
    | wrap => cases hb
  | ask hb cmd _ _ ih1 ih2 =>
    cases H' with
    | done hb' cmd' =>
      obtain ⟨h1, rfl⟩ := hb.unique hb'
      cases h1; rw [cmd] at cmd'; cases cmd'
    | ask hb' cmd' s' t' =>
      obtain ⟨h1, rfl⟩ := hb.unique hb'
      cases h1; rw [cmd] at cmd'; cases cmd'
      obtain ⟨rfl, rfl⟩ := ih1 s'
      obtain ⟨rfl, rfl⟩ := ih2 t'
      exact ⟨rfl, rfl⟩
    | wrap => cases hb
  | wrap _ ih =>
    cases H' with
    | done hb' => cases hb'
    | ask hb' => cases hb'
    | wrap body' => obtain ⟨rfl, h⟩ := ih body'; cases h; exact ⟨rfl, rfl⟩

/-- The edit changes some action at tapes whose first entry is y. -/
def Edit.Hits {X : Type} (e : Edit X) (y : ℝ) : Prop := ∃ a, e.change ⌊y * 2 ^ e.level⌋₊ a ≠ a

lemma Edit.run_of_not_hits {X : Type} {e : Edit X} {r : Tape} (h : ¬ e.Hits (r 0)) (n : ℕ)
    (a : X) : e.run r n a = a := by
  unfold Edit.run
  split_ifs
  · exact not_not.mp fun h' ↦ h ⟨a, h'⟩
  · rfl

/-- A run of a plain program answers with an action of its player. -/
lemma Runs.role {q : Program A} {xs : Inputs A} {r : Tape} {l : List (Reply A)} {n : ℕ}
    {b : Reply A} (H : Runs A q xs r l n b) {i : Player m} (p : Bot A i) (hq : q = .plain p) :
    b.1 = i := by
  induction H with
  | done hb _ => subst hq; cases hb; rfl
  | ask _ _ _ _ _ ih => exact ih hq
  | wrap => cases hq

/-- q' is q, except that the edit e may have been put around some of the programs that q
stands for or has captured. -/
inductive Rel {i : Player m} (e : Edit (A i)) : Program A → Program A → Prop where
  | same (q : Program A) : Rel e q q
  | edit (p : Bot A i) : Rel e (.plain p) (.wrap p e)
  | closure {j : Player m} (p : Bot A j) {env env' : ℕ → Program A}
      (h : ∀ k, Rel e (env k) (env' k)) : Rel e (.closure p env) (.closure p env')

lemma Rel.isBot {i j : Player m} {e : Edit (A i)} {q q' : Program A} (h : Rel e q q')
    (hq : q' = q ∨ ∃ (j : Player m) (p : Bot A j) (env : _), q' = .closure p env)
    {p : Bot A j} {env : ℕ → Program A} (hb : IsBot q p env) :
    ∃ env', IsBot q' p env' ∧ ∀ k, Rel e (env k) (env' k) := by
  cases h with
  | same => exact ⟨env, hb, fun k ↦ .same _⟩
  | edit => rcases hq with hq | ⟨_, _, _, hq⟩ <;> cases hq
  | closure p h => cases hb; exact ⟨_, .closure _ _, h⟩

lemma Rel.resolve {i : Player m} {e : Edit (A i)} {L : Type} {role : L → Player m}
    {q q' : Program A} {env env' : ℕ → Program A} {child : (l : L) → Bot A (role l)}
    {xs xs' : Inputs A} (hq : Rel e q q') (henv : ∀ k, Rel e (env k) (env' k))
    (hxs : ∀ k, Rel e (xs k) (xs' k)) (n : Ref m L) :
    Rel e (Uncorrelated.resolve q env child xs n)
      (Uncorrelated.resolve q' env' child xs' n) := by
  induction n with
  | here => exact hq
  | input k => exact hxs k
  | captured k => exact henv k
  | embed l captures ih => exact .closure _ ih

/-- A halting run looks at finitely many tapes. Edits that miss them do not change it. -/
lemma Runs.finite {q : Program A} {xs : Inputs A} {r : Tape} {l : List (Reply A)}
    {n : ℕ} {b : Reply A} (H : Runs A q xs r l n b) (i : Player m) :
    ∃ F : Finset unitInterval, ∀ e : Edit (A i), (∀ y ∈ F, ¬ e.Hits y) →
      ∀ (q' : Program A) (xs' : Inputs A), Rel e q q' → (∀ k, Rel e (xs k) (xs' k)) →
        (q' = q ∨ ∃ (j : Player m) (p : Bot A j) (env : _), q' = .closure p env) →
        Runs A q' xs' r l n b := by
  induction H with
  | done hb cmd =>
    refine ⟨∅, fun _ _ _ _ h _ hq ↦ ?_⟩
    obtain ⟨env', hb', -⟩ := h.isBot hq hb
    exact .done hb' cmd
  | wrap _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F, fun e he q' xs' h hx hq ↦ ?_⟩
    cases h
    exact .wrap (hF e he _ xs' (.same _) hx (.inl rfl))
  | @ask j L role step child q env xs r s h dst args n k b c hb cmd sub rest ih1 ih2 =>
    obtain ⟨F1, h1⟩ := ih1
    obtain ⟨F2, h2⟩ := ih2
    refine ⟨insert (s 0) (F1 ∪ F2), fun e he q' xs' hr hx hq ↦ ?_⟩
    obtain ⟨env', hb', henv⟩ := hr.isBot hq hb
    have hres := fun n ↦ Rel.resolve (child := child) hr henv hx n
    have he1 : ∀ y ∈ F1, ¬ e.Hits y := fun y hy ↦ he y (by simp [hy])
    refine .ask hb' cmd ?_ (h2 e (fun y hy ↦ he y (by simp [hy])) q' xs' hr hx hq)
    have hd := hres dst
    generalize Uncorrelated.resolve q env child xs dst = d at hd h1 sub
    generalize Uncorrelated.resolve q' env' child xs' dst = d' at hd
    cases hd with
    | same => exact h1 e he1 _ _ (.same _) (fun k ↦ hres (args k)) (.inl rfl)
    | closure p h =>
      exact h1 e he1 _ _ (.closure p h) (fun k ↦ hres (args k)) (.inr ⟨_, _, _, rfl⟩)
    | edit p =>
      have r1 := h1 e he1 _ _ (.same _) (fun k ↦ hres (args k)) (.inl rfl)
      have hrole : b.1 = i := r1.role p rfl
      obtain ⟨j', c'⟩ := b
      dsimp at hrole
      subst hrole
      have := Runs.wrap (e := e) r1
      rwa [Edit.run_of_not_hits (he _ (by simp))] at this

/-- A run of depth at most the start of an edit does not see the edit. -/
lemma Runs.of_depth_le {q : Program A} {xs : Inputs A} {r : Tape} {l : List (Reply A)} {n : ℕ}
    {b : Reply A} (H : Runs A q xs r l n b) {i : Player m} {e : Edit (A i)} (hn : n ≤ e.start)
    {q' : Program A} {xs' : Inputs A} (h : Rel e q q') (hx : ∀ k, Rel e (xs k) (xs' k))
    (hq : q' = q ∨ ∃ (j : Player m) (p : Bot A j) (env : _), q' = .closure p env) :
    Runs A q' xs' r l n b := by
  induction H generalizing q' xs' with
  | done hb cmd =>
    obtain ⟨env', hb', -⟩ := h.isBot hq hb
    exact .done hb' cmd
  | wrap _ ih =>
    cases h
    exact .wrap (ih hn (.same _) hx (.inl rfl))
  | @ask j L role step child q env xs r s h' dst args n k b c hb cmd sub rest ih1 ih2 =>
    obtain ⟨env', hb', henv⟩ := h.isBot hq hb
    have hres := fun n ↦ Rel.resolve (child := child) h henv hx n
    have h1 : n < e.start := (le_max_left _ _).trans hn
    refine .ask hb' cmd ?_ (ih2 ((le_max_right _ _).trans hn) h hx hq)
    have hd := hres dst
    generalize Uncorrelated.resolve q env child xs dst = d at hd ih1 sub
    generalize Uncorrelated.resolve q' env' child xs' dst = d' at hd
    cases hd with
    | same => exact ih1 h1.le (.same _) (fun k ↦ hres (args k)) (.inl rfl)
    | closure p h =>
      exact ih1 h1.le (.closure p h) (fun k ↦ hres (args k)) (.inr ⟨_, _, _, rfl⟩)
    | edit p =>
      have r1 := ih1 h1.le (.same _) (fun k ↦ hres (args k)) (.inl rfl)
      have hrole : b.1 = i := r1.role p rfl
      obtain ⟨j', c'⟩ := b
      dsimp at hrole
      subst hrole
      have := Runs.wrap (e := e) r1
      rwa [Edit.run, ite_eq_right (not_le.mpr h1)] at this

end Uncorrelated

end
