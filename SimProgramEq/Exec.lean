module

public import SimProgramEq.Defs

@[expose] public section

/-!
# Running codes

Local runs of codes without calls, and how they build decision trees.
-/

open scoped Classical

noncomputable section
namespace Simulationist

variable {A B : Type} [Fintype A] [Fintype B]

/-- Local steps from one configuration to another. -/
def Reaches (r : Tape) : Config A B → Config A B → Prop :=
  Relation.ReflTransGen fun c c' ↦ step r c = .more c'

lemma Yields.of_reaches {r : Tape} {c c' : Config A B} {t : Tree A B} (h : Reaches r c c')
    (ht : Yields r c' t) : Yields r c t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ht
  | head hs _ ih => exact .more hs ih

/-- Running `x` from store `s` ends, without calls or output, in store `s'`. -/
def Runs (r : Tape) (x : Code A B) (s s' : Store) : Prop := ∀ k, Reaches r (s, x :: k) (s', k)

variable {r : Tape} {s s' s'' : Store}

lemma Yields.of_runs {x : Code A B} {k : List (Code A B)} {t : Tree A B} (h : Runs r x s s')
    (ht : Yields r (s', k) t) : Yields r (s, x :: k) t :=
  ht.of_reaches (h k)

lemma runs_skip : Runs r (.skip : Code A B) s s := fun _ ↦ .single rfl

lemma runs_setNat (i : ℕ) (e : NExpr) :
    Runs r (.setNat i e : Code A B) s (s.putNat i (e.eval s)) := fun _ ↦ .single rfl

lemma runs_setReal (i : ℕ) (e : RExpr) :
    Runs r (.setReal i e : Code A B) s (s.putReal i (e.eval s r)) := fun _ ↦ .single rfl

lemma Runs.seq {x y : Code A B} (hx : Runs r x s s') (hy : Runs r y s' s'') :
    Runs r (.seq x y) s s'' := fun k ↦ .head rfl ((hx (y :: k)).trans (hy k))

lemma Runs.ite {p : Test} {x y : Code A B} (h : Runs r (if p.holds s r then x else y) s s') :
    Runs r (.ite p x y) s s' := fun k ↦ .head rfl (h k)

lemma Runs.ite_pos {p : Test} {x y : Code A B} (hp : p.holds s r) (h : Runs r x s s') :
    Runs r (.ite p x y) s s' := Runs.ite (by rw [ite_eq_left hp]; exact h)

lemma Runs.ite_neg {p : Test} {x y : Code A B} (hp : ¬ p.holds s r) (h : Runs r y s s') :
    Runs r (.ite p x y) s s' := Runs.ite (by rw [ite_eq_right hp]; exact h)

lemma runs_while_neg {p : Test} {b : Code A B} (hp : ¬ p.holds s r) :
    Runs r (.whileDo p b) s s := fun _ ↦ .single (by simp [step, hp])

lemma Runs.while_pos {p : Test} {b : Code A B} (hp : p.holds s r) (hb : Runs r b s s')
    (hw : Runs r (.whileDo p b) s' s'') : Runs r (.whileDo p b) s s'' :=
  fun k ↦ .head (by simp [step, hp]) ((hb _).trans (hw k))

lemma Yields.seq {x y : Code A B} {k : List (Code A B)} {t : Tree A B}
    (h : Yields r (s, x :: y :: k) t) : Yields r (s, .seq x y :: k) t := .more rfl h

lemma Yields.while_pos {p : Test} {b : Code A B} {k : List (Code A B)} {t : Tree A B}
    (hp : p.holds s r) (h : Yields r (s, b :: .whileDo p b :: k) t) :
    Yields r (s, .whileDo p b :: k) t := .more (by simp [step, hp]) h

lemma Yields.while_neg {p : Test} {b : Code A B} {k : List (Code A B)} {t : Tree A B}
    (hp : ¬ p.holds s r) (h : Yields r (s, k) t) :
    Yields r (s, .whileDo p b :: k) t := .more (by simp [step, hp]) h

lemma Yields.ite {p : Test} {x y : Code A B} {k : List (Code A B)} {t : Tree A B}
    (h : Yields r (s, (if p.holds s r then x else y) :: k) t) :
    Yields r (s, .ite p x y :: k) t := .more rfl h

lemma yields_output {e : NExpr} {k : List (Code A B)} {a : A}
    (h : e.eval s = Fintype.equivFin A a) : Yields r (s, .output e :: k) (.output a) := by
  refine .output ?_
  have hlt : e.eval s < Fintype.card A := h ▸ (Fintype.equivFin A a).2
  simp only [step, dite_eq_left hlt]
  congr 1
  rw [Equiv.symm_apply_eq]
  exact Fin.ext h

lemma yields_call {dst i : ℕ} {e : RExpr} {k : List (Code A B)} {f : B → Tree A B}
    (h : ∀ b, Yields r (s.putNat dst (Fintype.equivFin B b), k) (f b)) :
    Yields r (s, .call dst i e :: k)
      (.call (fun n ↦ Set.projIcc 0 1 zero_le_one (e.eval (s.putNat i n) r)) f) :=
  .call rfl h

end Simulationist
