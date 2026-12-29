module

public import SimProgramEq.CodedMain
public import SimProgramEq.Margin.Bridge
public import SimProgramEq.Binary.Main
public import SimProgramEq.Three.Main
public import SimProgramEq.Three.Normal
public import SimProgramEq.Three.Necessity

@[expose] public section

/-!
# Simulation-based program equilibria without shared randomness

The solution to `SimProgramEqChallenge`.
-/

noncomputable section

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
        Uncorrelated.payoff G c i :=
  exists_programEquilibrium G c g hg h

/-- The same condition in the terms of `three_players` and `two_players`: the payoffs of c are
supported. `Supported` tests fewer deviations than the theorem above. -/
theorem supported_of_test12 (G : Game A) (c : Profile A) (g : ℝ) (hg : 0 < g)
    (h : Test12 G c g) : Supported G (Uncorrelated.payoff G c) :=
  supported_of_margin G c g hg h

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
      HasLaw (play P Q) c ∧ HasLaw (play Q P) d :=
  exists_equilibrium_measurable u c d hir hp

/-- Every profile as in `exists_equilibrium` is attained by programs that finite codes compute
on every tape. The deviations in `ProgramEquilibrium` remain arbitrary measurable functions. -/
theorem exists_equilibrium_coded (u : Fin 2 → A → B → ℝ) (c : PMF A) (d : PMF B)
    (hir : StrictIR u c d) (hp : StrictParetoLimit u c d) :
    ∃ (cP : Code A B) (cQ : Code B A) (P : Program A B) (Q : Program B A),
      (∀ r, cP.Computes r (P.tree r)) ∧ (∀ r, cQ.Computes r (Q.tree r)) ∧
      HaltsOutputIndependently P Q ∧ ProgramEquilibrium u P Q ∧
      HasLaw (play P Q) c ∧ HasLaw (play Q P) d :=
  exists_equilibrium_coded' u c d hir hp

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
    payoff G c = v ∧ Test12 G c 0 :=
  let h' := necessary_of_equilibrium hb h hc
  ⟨h'.1, h'.2.1⟩

/-- A second necessary condition. In the setting of Theorem 12, for each player i with a better
reply to c, the other players have a play against which c i gives player i less than v i. -/
theorem hurt_of_programEquilibrium (G : Game A) (b : Bots A) (v : Player m → ℝ) (c : Profile A)
    (hb : HaltOutputIndependently b) (h : ProgramEquilibrium G b v) (hc : HasStrategies b c)
    (i : Player m) (hi : ∃ x, v i < payoff G (Function.update c i x) i) :
    ∃ s : Profile A, payoff G (Function.update s i (c i)) i < v i := by
  obtain ⟨rfl, -, h'⟩ := necessary_of_equilibrium hb h hc
  exact h' i hi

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
        Uncorrelated.payoff G c i :=
  exists_programEquilibrium_binary G c h hurt

end Simulationist

namespace Uncorrelated

/-- **The exact rule for 2x2 games.** Payoffs v are supported exactly when some profile c with
payoffs v meets the condition of Theorem 12 and, for each player i with a better reply to c, the
opponent has a play against which c i gives player i less than v i. -/
theorem supported_iff_two_by_two (G : Game (Binary 2)) (v : Player 1 → ℝ) :
    Supported G v ↔ ∃ c : Profile (Binary 2), payoff G c = v ∧ Test12 G c 0 ∧
      ∀ i, (∃ x, payoff G c i < payoff G (Function.update c i x) i) →
        ∃ s : Profile (Binary 2), payoff G (Function.update s i (c i)) i < payoff G c i := by
  refine ⟨necessary_of_supported, ?_⟩
  rintro ⟨c, rfl, h, hurt⟩
  obtain ⟨P, Q, h1, h2, -, -, h3⟩ :=
    Simulationist.exists_programEquilibrium_two_by_two G c h hurt
  exact Simulationist.supported_of_programs G P Q h1 h2 h3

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
  exact ⟨⟨cB, payoff_cB, paretoB, limitB, test12B⟩, irB, not_supportedB⟩

/-- In game C the payoffs 0 satisfy the condition of Theorem 12, but no simulationist programs
that halt against each other output independently form a program equilibrium with them. The proof
only uses deviations that move a small probability from one action to another. -/
theorem two_players :
    (∃ c : Profile (Binary 2), payoff gameC c = 0 ∧ Test12 gameC c 0) ∧
    ¬ Supported gameC 0 := by
  exact ⟨⟨cC, payoff_cC, test12C⟩, not_supportedC⟩

end Uncorrelated
