module

public import Mathlib

@[expose] public section

open MeasureTheory
open scoped Classical unitInterval

/-!
# Definitions

Two-player programs as decision trees and as codes, and programs for any number of players.
-/

noncomputable section

/-! # Definitions: two players -/

namespace Simulationist

/-- One player's private random tape. -/
abbrev Tape := ℕ → unitInterval

/-- Independent uniform coordinates on one tape. Players draw separate, independent tapes. -/
abbrev μ : Measure Tape :=
  Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))

variable {A B : Type}

/-- A decision tree of outputs and calls to the opponent. It is finite for finite B. -/
inductive Tree (A B : Type) where
  | output (a : A)
  | call (r : Tape) (next : B → Tree A B)

/-- The next output or query after a history of answers, retaining any earlier output. -/
def Tree.node : Tree A B → List B → A ⊕ Tape
  | .output a, _ => .inl a
  | .call r _, [] => .inr r
  | .call _ k, b :: bs => Tree.node (k b) bs

/-- Simulationist programs whose only access to the opponent is `apply(opponent, (self, t))`
for tapes `t` they choose: a subclass of the paper's. Each node is measurable in the private
tape; local computations are arbitrary measurable functions, with arbitrary real data. -/
structure Program (A B : Type) where
  tree : Tape → Tree A B
  outputs : ∀ h a, MeasurableSet {r | (tree r).node h = .inl a}
  queries : ∀ h (s : Set Tape), MeasurableSet s →
    MeasurableSet {r | ∃ t ∈ s, (tree r).node h = .inr t}

/-- Follow the answers given by f. A nonterminating call blocks its caller. -/
def Tree.run (f : Tape → Option B) : Tree A B → Option A
  | .output a => some a
  | .call r k => (f r).bind fun b ↦ Tree.run f (k b)

/-- Run P when the opponent's behavior on input P is f. -/
def Program.run (P : Program A B) (f : Tape → Option B) (r : Tape) : Option A :=
  (P.tree r).run f

/-- Both runs with bounded nesting depth. At depth zero no answer is available. -/
def approx (P : Program A B) (Q : Program B A) :
    ℕ → (Tape → Option A) × (Tape → Option B)
  | 0 => (fun _ ↦ none, fun _ ↦ none)
  | n + 1 => (P.run (approx P Q n).2, Q.run (approx P Q n).1)

/-- P's first finite-depth answer against Q, or none if the mutual calls never resolve. -/
def play (P : Program A B) (Q : Program B A) (r : Tape) : Option A :=
  if h : ∃ n, (approx P Q n).1 r ≠ none then
    (approx P Q (Nat.find h)).1 r
  else none

/-- An unrestricted deviator can inspect the whole opposing program. Only its tape behavior
must be measurable, with none representing nontermination. -/
structure Deviation (A B : Type) where
  run : Program B A → Tape → Option A
  measurable : ∀ Q (o : Option A), MeasurableSet {r | run Q r = o}

/-- Almost sure termination on a fresh tape. -/
def Halts (f : Tape → Option A) : Prop := ∀ᵐ r ∂μ, f r ≠ none

/-- `P` halts almost surely against every program that halts almost surely on input `P`.
With `Halts (play P Q)`, `Halts (play Q P)` and the same for `Q`, this gives the paper's
"halt against each other output independently": a replacement for `Q` that halts wherever
`Q` does halts on `P`, so `P` halts against it. -/
def Robust (P : Program A B) : Prop :=
  ∀ D : Deviation B A, Halts (D.run P) → Halts (P.run (D.run P))

variable [Fintype A] [Fintype B]

/-- Expected utility under two independent mixed strategies. -/
def payoff (u : A → B → ℝ) (x : PMF A) (y : PMF B) : ℝ :=
  ∑ a, ∑ b, (x a * y b).toReal * u a b

/-- For each player some opposing mixture keeps every pure response below the target. By the
minimax theorem this says that each target payoff exceeds the player's minimax value. -/
def StrictIR (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B) : Prop :=
  (∃ y : PMF B, ∀ a : A, payoff (u 0) (PMF.pure a) y < payoff (u 0) c d) ∧
  (∃ x : PMF A, ∀ b : B, payoff (u 1) x (PMF.pure b) < payoff (u 1) c d)

/-- Strictly Pareto optimal in the limit of small deviations (Definition 3), with the target
payoff subtracted from each unilateral payoff before the changes are added. -/
def StrictParetoLimit (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B) : Prop :=
  ∀ (x : PMF A) (y : PMF B), (x, y) ≠ (c, d) →
    (∃ i, payoff (u i) x y < payoff (u i) c d) ∧
    (∃ i, (payoff (u i) x d - payoff (u i) c d) +
          (payoff (u i) c y - payoff (u i) c d) < 0)

/-- Expected utility of two almost surely halting runs on independent private tapes. -/
def programPayoff (u : A → B → ℝ) (f : Tape → Option A) (g : Tape → Option B) : ℝ :=
  ∑ a, ∑ b, ((μ.prod μ) {r : Tape × Tape | f r.1 = some a ∧ g r.2 = some b}).toReal * u a b

/-- No deviation against `Q` beats `v`. If either side fails to halt almost surely, the
outcome is undefined and the deviation is not among the alternatives. -/
def NoGain (Q : Program B A) (u : A → B → ℝ) (v : ℝ) : Prop :=
  ∀ D : Deviation A B, Halts (D.run Q) → Halts (Q.run (D.run Q)) →
    programPayoff u (D.run Q) (Q.run (D.run Q)) ≤ v

/-- The programs halt against each other almost surely, and each still halts against any
replacement of the other that halts on it. -/
def HaltsOutputIndependently (P : Program A B) (Q : Program B A) : Prop :=
  Halts (play P Q) ∧ Halts (play Q P) ∧ Robust P ∧ Robust Q

/-- Neither player gains by deviating from `P`, `Q` to any program. This is used together with
`HaltsOutputIndependently`, which says that the programs halt. -/
def ProgramEquilibrium (u : Fin 2 → A → B → ℝ) (P : Program A B) (Q : Program B A) :
    Prop :=
  NoGain Q (u 0) (programPayoff (u 0) (play P Q) (play Q P)) ∧
  NoGain P (fun b a ↦ u 1 a b) (programPayoff (fun b a ↦ u 1 a b) (play Q P) (play P Q))

/-- The output of a run has law `p`. -/
def HasLaw (f : Tape → Option A) (p : PMF A) : Prop := ∀ a, μ {r | f r = some a} = p a

/-! ## Codes -/

/-- Natural and real variables have separate numberings. -/
structure Store where
  nats : ℕ → ℕ
  reals : ℕ → ℝ

/-- Change one natural variable. -/
def Store.putNat (s : Store) (i n : ℕ) : Store :=
  { s with nats := Function.update s.nats i n }

/-- Change one real variable. -/
def Store.putReal (s : Store) (i : ℕ) (x : ℝ) : Store :=
  { s with reals := Function.update s.reals i x }

/-- Natural expressions, with truncated subtraction and pairing. -/
inductive NExpr where
  | lit (n : ℕ)
  | var (i : ℕ)
  | add (x y : NExpr)
  | mul (x y : NExpr)
  | sub (x y : NExpr)
  | pair (x y : NExpr)

mutual
  /-- Real expressions can read the private tape and branch on tests. -/
  inductive RExpr where
    | lit (x : ℝ)
    | var (i : ℕ)
    | add (x y : RExpr)
    | sub (x y : RExpr)
    | mul (x y : RExpr)
    | read (i : NExpr)
    | ite (p : Test) (x y : RExpr)

  /-- Exact comparisons, negation and conjunction. -/
  inductive Test where
    | natEq (x y : NExpr)
    | natLt (x y : NExpr)
    | realEq (x y : RExpr)
    | realLt (x y : RExpr)
    | neg (p : Test)
    | conj (p q : Test)
end

/-- Evaluate a natural expression in the current store. -/
def NExpr.eval (s : Store) : NExpr → ℕ
  | .lit n => n
  | .var i => s.nats i
  | .add x y => NExpr.eval s x + NExpr.eval s y
  | .mul x y => NExpr.eval s x * NExpr.eval s y
  | .sub x y => NExpr.eval s x - NExpr.eval s y
  | .pair x y => Nat.pair (NExpr.eval s x) (NExpr.eval s y)

mutual
  /-- Evaluate a real expression on the private tape. -/
  def RExpr.eval (s : Store) (r : Tape) : RExpr → ℝ
    | .lit x => x
    | .var i => s.reals i
    | .add x y => RExpr.eval s r x + RExpr.eval s r y
    | .sub x y => RExpr.eval s r x - RExpr.eval s r y
    | .mul x y => RExpr.eval s r x * RExpr.eval s r y
    | .read i => (r (i.eval s)).val
    | .ite p x y => if Test.holds s r p then RExpr.eval s r x else RExpr.eval s r y

  /-- When a test is true in the current store on this tape. -/
  def Test.holds (s : Store) (r : Tape) : Test → Prop
    | .natEq x y => x.eval s = y.eval s
    | .natLt x y => x.eval s < y.eval s
    | .realEq x y => RExpr.eval s r x = RExpr.eval s r y
    | .realLt x y => RExpr.eval s r x < RExpr.eval s r y
    | .neg p => ¬ Test.holds s r p
    | .conj p q => Test.holds s r p ∧ Test.holds s r q
end

/-- Statements for actions `A` and replies `B`, numbered by `Fintype.equivFin`.
`call dst i e` evaluates `e` with `i` bound to each tape index, clamps each
entry to `[0, 1]`, and stores the reply number in `dst`. -/
inductive Code (A B : Type) where
  | skip
  | setNat (i : ℕ) (e : NExpr)
  | setReal (i : ℕ) (e : RExpr)
  | seq (x y : Code A B)
  | ite (p : Test) (x y : Code A B)
  | whileDo (p : Test) (body : Code A B)
  | output (e : NExpr)
  | call (dst i : ℕ) (e : RExpr)

/-- The store and the pending statements, next statement first. -/
abbrev Config (A B : Type) := Store × List (Code A B)

/-- A local step can continue, output, ask for a reply, or stop without output. -/
inductive Step (A B : Type) where
  | more (c : Config A B)
  | output (a : A)
  | call (q : Tape) (resume : B → Config A B)
  | stuck

variable {A B : Type} [Fintype A] [Fintype B]

/-- Execute one step. Falling off the end or giving an invalid action number gets stuck. -/
def step (r : Tape) : Config A B → Step A B
  | (_, []) => .stuck
  | (s, .skip :: k) => .more (s, k)
  | (s, .setNat i e :: k) => .more (s.putNat i (e.eval s), k)
  | (s, .setReal i e :: k) => .more (s.putReal i (e.eval s r), k)
  | (s, .seq x y :: k) => .more (s, x :: y :: k)
  | (s, .ite p x y :: k) => .more (s, (if p.holds s r then x else y) :: k)
  | (s, .whileDo p body :: k) =>
      .more (s, if p.holds s r then body :: .whileDo p body :: k else k)
  | (s, .output e :: _) =>
      if h : e.eval s < Fintype.card A then
        .output ((Fintype.equivFin A).symm ⟨e.eval s, h⟩)
      else .stuck
  | (s, .call dst i e :: k) =>
      let q : Tape := fun n ↦ Set.projIcc 0 1 zero_le_one (e.eval (s.putNat i n) r)
      .call q (fun b ↦ (s.putNat dst (Fintype.equivFin B b).val, k))

/-- A tree needs a finite derivation, including a continuation for every reply. -/
inductive Yields (r : Tape) : Config A B → Tree A B → Prop where
  | more {c c' : Config A B} {t : Tree A B} :
      step r c = .more c' → Yields r c' t → Yields r c t
  | output {c : Config A B} {a : A} :
      step r c = .output a → Yields r c (.output a)
  | call {c : Config A B} {q : Tape} {k : B → Config A B} {f : B → Tree A B} :
      step r c = .call q k → (∀ b, Yields r (k b) (f b)) → Yields r c (.call q f)

/-- Run the code on the private tape with all variables initially zero. -/
def Code.Computes (c : Code A B) (r : Tape) (t : Tree A B) : Prop :=
  Yields r (⟨fun _ ↦ 0, fun _ ↦ 0⟩, [c]) t

end Simulationist

/-! # Definitions: any number of players -/

namespace Uncorrelated

/-! ## Normal-form games -/

/-- There are m + 1 players. Each program receives exactly m input programs. -/
abbrev Player (m : ℕ) := Fin (m + 1)

/-- A pure action profile. -/
abbrev Actions {m : ℕ} (A : Player m → Type) :=
  (i : Player m) → A i

/-- A profile of independently sampled mixed strategies. -/
abbrev Profile {m : ℕ} (A : Player m → Type) :=
  (i : Player m) → PMF (A i)

/-- Real-valued action masses, used to write mixtures without constructing new PMFs. -/
abbrev Rows {m : ℕ} (A : Player m → Type) :=
  (i : Player m) → A i → ℝ

/-- A finite normal-form game with player-specific action sets. -/
structure Game {m : ℕ} (A : Player m → Type) [∀ i, Fintype (A i)] where
  u : Actions A → Player m → ℝ

variable {m : ℕ} {A : Player m → Type}

section NormalForm

variable [∀ i, Fintype (A i)]

/-- The multilinear expected utility under independent action masses. -/
def productPay (G : Game A) (p : Rows A) (i : Player m) : ℝ :=
  ∑ a : Actions A, G.u a i * ∏ j : Player m, p j (a j)

/-- Expected utilities of an independent strategy profile. -/
def payoff (G : Game A) (s : Profile A) : Player m → ℝ :=
  productPay G (fun j a ↦ (s j a).toReal)

/-- Opponents minimize independently. The player's own coordinate of s is overwritten. -/
def minimax [∀ i, Nonempty (A i)] (G : Game A) (i : Player m) : ℝ :=
  ⨅ s : Profile A, ⨆ a : A i, payoff G (Function.update s i (PMF.pure a)) i

/-- Strict individual rationality without coordination. -/
def StrictIR [∀ i, Nonempty (A i)] (G : Game A) (v : Player m → ℝ) : Prop :=
  ∀ i : Player m, minimax G i < v i

/-- Every distinct independent profile makes at least one player strictly worse off. -/
def StrictPareto (G : Game A) (c : Profile A) : Prop :=
  ∀ s : Profile A, s ≠ c →
    ∃ j : Player m, payoff G s j < payoff G c j

/-- Strictly Pareto optimal in the limit of small deviations: if the payoff changes from each
player's own deviation are added up, some player loses. For two players and target payoffs 0 this
is what the paper's Definition 3 adds to strict Pareto optimality. -/
def StrictInLimit (G : Game A) (c : Profile A) : Prop :=
  ∀ s : Profile A, s ≠ c →
    ∃ j : Player m,
      (∑ i : Player m,
        (payoff G (Function.update c i (s i)) j - payoff G c j)) < 0

/-! ## The condition of Theorem 12 -/

/-- A common schedule for all players. Time zero is unused and has zero weight. -/
structure Schedule (c : Profile A) where
  weight : Player m → ℕ → ℝ
  stage : (i : Player m) → ℕ → PMF (A i)
  zero : ∀ i, weight i 0 = 0
  bounds : ∀ i t, weight i t ∈ Set.Icc (0 : ℝ) 1
  total : ∀ i, HasSum (weight i) 1
  average : ∀ (i : Player m) (a : A i),
    HasSum (fun t ↦ weight i t * (stage i t a).toReal) (c i a).toReal

variable {c : Profile A}

/-- The probability mass at times greater than or equal to t. -/
def tailMass (D : Schedule c) (i : Player m) (t : ℕ) : ℝ :=
  ∑' k : ℕ, D.weight i (t + k)

/-- Keep stages strictly before t and replace the whole remaining mass by d. -/
def cutRow (D : Schedule c) (i : Player m) (t : ℕ)
    (d : PMF (A i)) (a : A i) : ℝ :=
  (∑ k ∈ Finset.range t, D.weight i k * (D.stage i k a).toReal) +
    tailMass D i t * (d a).toReal

/-- Player i changes at t. Every other player changes strictly after t. -/
def cutRows (D : Schedule c) (i : Player m) (t : ℕ)
    (d : PMF (A i)) (s : Profile A) : Rows A :=
  Function.update
    (fun j ↦ cutRow D j (t + 1) (s j))
    i (cutRow D i t d)

/-- Theorem 12 with margin g. The bound is lowered by g for each unit of mass
that the deviator has left. Taking g = 0 gives the original condition.
The infimum is over product punishments and is inside both universal quantifiers. The maximum
over t in the paper is read as a supremum. -/
def Test12 (G : Game A) (c : Profile A) (g : ℝ) : Prop :=
  ∃ D : Schedule c,
    ∀ (i : Player m) (t : ℕ), 1 ≤ t →
      ∀ d : PMF (A i),
        (⨅ s : Profile A, productPay G (cutRows D i t d s) i) ≤
          payoff G c i - g * tailMass D i t

end NormalForm

/-! ## Randomness -/

/-- A private infinite tape with coordinates numbered from zero. -/
abbrev Tape := ℕ → unitInterval

/-- Independent uniform coordinates on one tape. -/
abbrev tapeLaw : Measure Tape :=
  Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))

/-- The players' top-level tapes are independent. -/
abbrev jointLaw (m : ℕ) : Measure (Player m → Tape) :=
  Measure.pi (fun _ : Player m ↦ tapeLaw)

/-! ## Simulationist programs -/

/-- The answer of a call: the player whose program was called, and its action. -/
abbrev Reply {m : ℕ} (A : Player m → Type) :=
  Σ i : Player m, A i

/-- What a program can name in a call, as the program to run or as one of its inputs: itself, one
of its input programs, a program that was captured when it was made, or a simulationist program
that it contains, which may capture programs that can be named here. This is how we read the
paper's "only references the input programs via calls": input programs can be called and passed
on, but their code cannot be read. -/
inductive Ref (m : ℕ) (L : Type) where
  | here
  | input (k : Fin m)
  | captured (k : ℕ)
  | embed (label : L) (captures : ℕ → Ref m L)

/-- What a program does next: play an action, run forever, or run the program dst on the inputs
args and the tape r and wait for the answer. The whole tape r is chosen when the call is made. -/
inductive Command {m : ℕ} (A : Player m → Type) (i : Player m) (L : Type) where
  | done (a : A i)
  | diverge
  | ask (dst : Ref m L) (args : Fin m → Ref m L) (r : Tape)

/-- Simulationist programs. The next step depends on the private tape and on the answers so far,
newest first, by any function at all, computable or not. A program may contain further
simulationist programs, one for each label in L. -/
inductive Bot {m : ℕ} (A : Player m → Type) : Player m → Type 1 where
  | node {i : Player m} (L : Type) (role : L → Player m)
      (step : Tape → List (Reply A) → Command A i L)
      (child : (l : L) → Bot A (role l)) : Bot A i

/-! ## The tested deviations -/

/-- A deviation: run the agreed program and, if that run has at least the depth start, change the
action a to change k a, where k is the number of the interval [k, k + 1) / 2 ^ level that contains
the first tape entry. Only finitely many k occur. A deviator knows all the programs, so it can run
the agreed one step by step and find the depth, as in the authors' proof of Theorem 12. -/
structure Edit (X : Type) where
  start : ℕ
  level : ℕ
  change : ℕ → X → X

/-- The action after the edit, for a run of depth n on the tape r that answered a. -/
def Edit.run {X : Type} (e : Edit X) (r : Tape) (n : ℕ) (a : X) : X :=
  if e.start ≤ n then e.change ⌊(r 0 : ℝ) * 2 ^ e.level⌋₊ a else a

/-- The programs that can be run: simulationist programs, those with an edit put around them, and
simulationist programs with captured programs. Edited programs are the only deviations that we
test. An edited program halts on every input on which the original does, so it is a legal
deviation, and testing no others makes the impossibility theorems stronger. -/
inductive Program {m : ℕ} (A : Player m → Type) : Type 1 where
  | plain {i : Player m} (p : Bot A i)
  | wrap {i : Player m} (p : Bot A i) (e : Edit (A i))
  | closure {i : Player m} (p : Bot A i) (env : ℕ → Program A)

/-- The input programs, in order. In the game itself they are those of the other players. -/
abbrev Inputs {m : ℕ} (A : Player m → Type) :=
  Fin m → Program A

/-- The program that a name stands for, in a program self with captured programs env, contained
programs child and inputs xs. -/
def resolve {L : Type} {role : L → Player m} (self : Program A) (env : ℕ → Program A)
    (child : (l : L) → Bot A (role l)) (xs : Inputs A) : Ref m L → Program A
  | .here => self
  | .input k => xs k
  | .captured k => env k
  | .embed l captures => .closure (child l) fun k ↦ resolve self env child xs (captures k)

/-! ## Least evaluation semantics -/

/-- IsBot q p env: q runs the simulationist program p with the captured programs env. In a plain
program `captured` names the program itself. -/
inductive IsBot {m : ℕ} {A : Player m → Type} {i : Player m} :
    Program A → Bot A i → (ℕ → Program A) → Prop where
  | plain (p : Bot A i) : IsBot (.plain p) p fun _ ↦ .plain p
  | closure (p : Bot A i) (env : ℕ → Program A) : IsBot (.closure p env) p env

/-- Runs A q xs r l n b: the program q, run on the inputs xs and the tape r, with the answers l so
far, halts with depth n and answers b. The depth is 1 if the run makes no further call, and
otherwise at least one more than the depth of each run that it calls. An edit adds no depth. This
is the least such relation, so a run that halts has a finite tree of nested calls. An edited program
runs the original one on the same inputs and tape, and then edits its action. -/
inductive Runs {m : ℕ} (A : Player m → Type) :
    Program A → Inputs A → Tape → List (Reply A) → ℕ → Reply A → Prop where
  | done {i : Player m} {L : Type} {role : L → Player m}
      {step : Tape → List (Reply A) → Command A i L}
      {child : (l : L) → Bot A (role l)} {q : Program A} {env : ℕ → Program A}
      {xs : Inputs A} {r : Tape} {h : List (Reply A)} {a : A i}
      (isBot : IsBot q (.node L role step child) env)
      (cmd : step r h = .done a) :
      Runs A q xs r h 1 ⟨i, a⟩
  | ask {i : Player m} {L : Type} {role : L → Player m}
      {step : Tape → List (Reply A) → Command A i L}
      {child : (l : L) → Bot A (role l)} {q : Program A} {env : ℕ → Program A}
      {xs : Inputs A} {r s : Tape} {h : List (Reply A)}
      {dst : Ref m L} {args : Fin m → Ref m L} {n k : ℕ} {b c : Reply A}
      (isBot : IsBot q (.node L role step child) env)
      (cmd : step r h = .ask dst args s)
      (subrun : Runs A (resolve q env child xs dst)
        (fun k ↦ resolve q env child xs (args k)) s [] n b)
      (rest : Runs A q xs r (b :: h) k c) :
      Runs A q xs r h (max (n + 1) k) c
  | wrap {i : Player m} {p : Bot A i} {e : Edit (A i)}
      {xs : Inputs A} {r : Tape} {n : ℕ} {a : A i}
      (body : Runs A (.plain p) xs r [] n ⟨i, a⟩) :
      Runs A (.wrap p e) xs r [] n ⟨i, e.run r n a⟩

/-! ## Program profiles and halting -/

/-- One program for each player. -/
abbrev Programs {m : ℕ} (A : Player m → Type) :=
  Player m → Program A

/-- One simulationist program for each player. -/
abbrev Bots {m : ℕ} (A : Player m → Type) :=
  (i : Player m) → Bot A i

/-- The programs of the players other than i, in increasing order. -/
def opponents (p : Programs A) (i : Player m) : Inputs A :=
  fun k ↦ p (Fin.succAbove i k)

/-- All programs almost surely halt against one another. -/
def HaltTogether (p : Programs A) : Prop :=
  ∀ i : Player m, ∀ᵐ r ∂tapeLaw, ∃ (n : ℕ) (a : A i), Runs A (p i) (opponents p i) r [] n ⟨i, a⟩

/-- Every player submits its simulationist program. -/
def submit (b : Bots A) : Programs A :=
  fun i ↦ .plain (b i)

/-- The same, except that player i puts the edit e around its program. -/
def deviate (b : Bots A) (i : Player m) (e : Edit (A i)) : Programs A :=
  Function.update (submit b) i (.wrap (b i) e)

/-- The programs almost surely halt against each other, and still do when one of them is
edited. An edited program halts on every input on which the original does, so this follows from
the paper's "halt against each other output independently". -/
def HaltOutputIndependently (b : Bots A) : Prop :=
  HaltTogether (submit b) ∧ ∀ (i : Player m) (e : Edit (A i)), HaltTogether (deviate b i e)

/-! ## Expected utility and program equilibrium -/

section ProgramGames

variable [∀ i, Fintype (A i)]

/-- The players' actions as random variables: X i r is what the program of player i answers, for
almost every tape r. -/
def IsPlay (p : Programs A) (X : (i : Player m) → Tape → A i) : Prop :=
  ∀ i : Player m, (∀ a : A i, MeasurableSet {r | X i r = a}) ∧
    ∀ᵐ r ∂tapeLaw, ∃ n, Runs A (p i) (opponents p i) r [] n ⟨i, X i r⟩

/-- Expected utility when the private tapes are independent. -/
def expectedUtility (G : Game A) (X : (i : Player m) → Tape → A i) (i : Player m) : ℝ :=
  ∫ r, G.u (fun j ↦ X j (r j)) i ∂(jointLaw m)

/-- The programs have expected utilities v, and no edit for which all programs still halt gives
its player more. As in the paper, the expected utilities after an edit are taken to exist, that
is, the actions are measurable functions of the tapes. -/
def ProgramEquilibrium (G : Game A) (b : Bots A) (v : Player m → ℝ) : Prop :=
  (∃ X, IsPlay (submit b) X ∧ expectedUtility G X = v) ∧
    ∀ (i : Player m) (e : Edit (A i)), HaltTogether (deviate b i e) →
      ∃ X, IsPlay (deviate b i e) X ∧ expectedUtility G X i ≤ v i

/-- Against each other, the program of player i plays the mixed strategy c i. -/
def HasStrategies (b : Bots A) (c : Profile A) : Prop :=
  ∃ X, IsPlay (submit b) X ∧ ∀ (i : Player m) (a : A i), tapeLaw {r | X i r = a} = c i a

/-- Some simulationist programs, one for each player, halt against each other output
independently and form a program equilibrium with payoffs v, where only edits are tested as
deviations. Every equilibrium of such programs in the paper's sense passes these tests. -/
def Supported (G : Game A) (v : Player m → ℝ) : Prop :=
  ∃ b : Bots A, HaltOutputIndependently b ∧ ProgramEquilibrium G b v

end ProgramGames

/-! ## The two explicit games -/

/-- Every player has exactly two actions. -/
abbrev Binary (n : ℕ) : Fin n → Type :=
  fun _ ↦ Bool

/-- In game B, true means A for player zero and bit one for the other players. -/
def gameB : Game (Binary 3) where
  u a :=
    let h : ℝ := if a 0 then 1 else -1
    let b : ℝ := if a 1 then 1 else 0
    let c : ℝ := if a 2 then 1 else 0
    let w : ℝ :=
      match a 1, a 2 with
      | false, false => h
      | true, true => -2
      | _, _ => 3
    ![w, -h - b - c, -b - c]

/-- In game C, true means A for player zero and L for player one. -/
def gameC : Game (Binary 2) where
  u a :=
    let h : ℝ := if a 0 then 1 else -1
    if a 1 then ![h, -h] else ![0, -2]

end Uncorrelated

/-! # Two-player games in both notations -/

namespace Simulationist

open Uncorrelated (Player Game)

variable {A : Player 1 → Type} [∀ i, Fintype (A i)]

/-- The utilities of a two-player game, as functions of the two actions. -/
def twoPlayerUtility (G : Game A) : Fin 2 → A 0 → A 1 → ℝ :=
  fun i a b ↦ G.u (Fin.cons a (Fin.cons b finZeroElim)) i

end Simulationist

/-! # Statements -/

/-! ## Two players: a margin in Theorem 12 is sufficient -/

namespace Simulationist

open Uncorrelated (Player Game Profile Test12 Supported)

variable {A : Player 1 → Type} [∀ i, Fintype (A i)]

/-- For two players, the condition of Theorem 12 with a positive margin is sufficient: the
profile `c` is played by simulationist programs that halt against each other output
independently and form a program equilibrium. Programs may be any measurable decision trees with
real data, and any program may deviate. -/
theorem exists_programEquilibrium_of_test12 (G : Game A) (c : Profile A) (g : ℝ)
    (hg : 0 < g) (h : Test12 G c g) :
    ∃ (P : Program (A 0) (A 1)) (Q : Program (A 1) (A 0)),
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium (twoPlayerUtility G) P Q ∧
      HasLaw (play P Q) (c 0) ∧ HasLaw (play Q P) (c 1) ∧
      ∀ i, programPayoff (twoPlayerUtility G i) (play P Q) (play Q P) =
        Uncorrelated.payoff G c i := by
  sorry

/-- The same condition in the terms of `three_players` and `two_players`: the payoffs of c are
supported. `Supported` tests fewer deviations than the theorem above. -/
theorem supported_of_test12 (G : Game A) (c : Profile A) (g : ℝ) (hg : 0 < g)
    (h : Test12 G c g) : Supported G (Uncorrelated.payoff G c) := by
  sorry

end Simulationist

/-! ## Two players: strictly Pareto optimal profiles -/

namespace Simulationist

variable {A B : Type} [Fintype A] [Fintype B]

/-- Every strictly individually rational profile that is strictly Pareto optimal in the limit
of small deviations is attained by simulationist programs that halt against each other
output independently and form a program equilibrium. -/
theorem exists_equilibrium (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B)
    (hir : StrictIR u c d) (hp : StrictParetoLimit u c d) :
    ∃ (P : Program A B) (Q : Program B A),
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium u P Q ∧
      HasLaw (play P Q) c ∧ HasLaw (play Q P) d := by
  sorry

/-- Every profile as in `exists_equilibrium` is attained by programs that finite codes compute
on every tape. The deviations in `ProgramEquilibrium` remain arbitrary measurable functions. -/
theorem exists_equilibrium_coded (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B)
    (hir : StrictIR u c d) (hp : StrictParetoLimit u c d) :
    ∃ (cP : Code A B) (cQ : Code B A) (P : Program A B) (Q : Program B A),
      (∀ r, cP.Computes r (P.tree r)) ∧ (∀ r, cQ.Computes r (Q.tree r)) ∧
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium u P Q ∧
      HasLaw (play P Q) c ∧ HasLaw (play Q P) d := by
  sorry

end Simulationist

/-! ## Necessary conditions -/

namespace Uncorrelated

variable {m : ℕ} {A : Player m → Type} [∀ i, Fintype (A i)]

/-- **Theorem 12 of Cooper, Oesterheld and Conitzer**, for any number of players. Suppose that
simulationist programs halt against each other output independently and form a program equilibrium
with payoffs v, and let c be their strategies against each other. Then c has payoffs v and meets
the condition `Test12`. -/
theorem test12_of_programEquilibrium (G : Game A) (b : Bots A) (v : Player m → ℝ) (c : Profile A)
    (hb : HaltOutputIndependently b) (h : ProgramEquilibrium G b v) (hc : HasStrategies b c) :
    payoff G c = v ∧ Test12 G c 0 := by
  sorry

/-- A second necessary condition. In the setting of Theorem 12, for each player i with a better
reply to c, the other players have a play against which c i gives player i less than v i. -/
theorem hurt_of_programEquilibrium (G : Game A) (b : Bots A) (v : Player m → ℝ) (c : Profile A)
    (hb : HaltOutputIndependently b) (h : ProgramEquilibrium G b v) (hc : HasStrategies b c)
    (i : Player m) (hi : ∃ x, v i < payoff G (Function.update c i x) i) :
    ∃ s : Profile A, payoff G (Function.update s i (c i)) i < v i := by
  sorry

end Uncorrelated

/-! ## Two players with two actions each: the exact rule -/

namespace Simulationist

open Uncorrelated (Game Profile Binary Test12)

/-- In a 2x2 game, let c be a profile that meets the condition of Theorem 12, and suppose that the
opponent of each player i with a better reply to c has a play against which c i gives player i
less than c does. Then c is played by simulationist programs that halt against each other output
independently and form a program equilibrium, where any program may deviate. -/
theorem exists_programEquilibrium_two_by_two (G : Game (Binary 2)) (c : Profile (Binary 2))
    (h : Test12 G c 0)
    (hurt : ∀ i, (∃ x, Uncorrelated.payoff G c i <
        Uncorrelated.payoff G (Function.update c i x) i) →
      ∃ s : Profile (Binary 2), Uncorrelated.payoff G (Function.update s i (c i)) i <
        Uncorrelated.payoff G c i) :
    ∃ P Q : Program Bool Bool,
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium (twoPlayerUtility G) P Q ∧
      HasLaw (play P Q) (c 0) ∧ HasLaw (play Q P) (c 1) ∧
      ∀ i, programPayoff (twoPlayerUtility G i) (play P Q) (play Q P) =
        Uncorrelated.payoff G c i := by
  sorry

end Simulationist

namespace Uncorrelated

/-- **The exact rule for 2x2 games.** Payoffs v are supported exactly when some profile c with
payoffs v meets the condition of Theorem 12 and, for each player i with a better reply to c, the
opponent has a play against which c i gives player i less than v i. -/
theorem supported_iff_two_by_two (G : Game (Binary 2)) (v : Player 1 → ℝ) :
    Supported G v ↔ ∃ c : Profile (Binary 2), payoff G c = v ∧ Test12 G c 0 ∧
      ∀ i, (∃ x, payoff G c i < payoff G (Function.update c i x) i) →
        ∃ s : Profile (Binary 2), payoff G (Function.update s i (c i)) i < payoff G c i := by
  sorry

end Uncorrelated

/-! ## Where the condition of Theorem 12 is not sufficient -/

namespace Uncorrelated

/-- In game B the payoffs 0 are feasible without correlation, strictly individually rational,
strictly Pareto optimal, also in the limit of small deviations, and satisfy the condition of
Theorem 12 with margin 1/2. But no simulationist programs that halt against each other output
independently form a program equilibrium with these payoffs. The proof only uses deviations that
move a small probability from one action to another. -/
theorem three_players :
    (∃ c : Profile (Binary 3), payoff gameB c = 0 ∧
      StrictPareto gameB c ∧ StrictInLimit gameB c ∧ Test12 gameB c (1 / 2)) ∧
    StrictIR gameB 0 ∧ ¬ Supported gameB 0 := by
  sorry

/-- In game C the payoffs 0 satisfy the condition of Theorem 12, but no simulationist programs
that halt against each other output independently form a program equilibrium with them. The proof
only uses deviations that move a small probability from one action to another. -/
theorem two_players :
    (∃ c : Profile (Binary 2), payoff gameC c = 0 ∧ Test12 gameC c 0) ∧
    ¬ Supported gameC 0 := by
  sorry

end Uncorrelated
