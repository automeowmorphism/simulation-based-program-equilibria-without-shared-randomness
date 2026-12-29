# Simulation-based program equilibria without shared randomness

[Paper](paper.pdf) · [Lean statements](SimProgramEqChallenge.lean) · [Lean proof](SimProgramEq)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Emery Cooper, Caspar Oesterheld and Vincent Conitzer, 2025](https://arxiv.org/abs/2412.14570), Appendix H): in a program game, each player submits a program that receives the other players' programs. Simulationist programs use the others only by running them. Here each program has its own random sequence, and nothing random is shared. The authors give a condition that equilibria of such programs must meet if the programs halt against each other output independently, for any number of players (Theorem 12). For two players they show that it holds for every profile that is strictly individually rational and strictly Pareto optimal in the limit of small deviations, and write: "It remains an open question whether there always exist simulationist programs ... attaining such strategy profiles at equilibrium."

**Answer:** Yes. In every finite two-player game, every such profile is played in a program equilibrium by two simulationist programs that halt against each other output independently. So two programs that can only run each other, with no shared coin, can hold each other to every such profile.

How far is their condition from being sufficient?
- **Two players:** it is sufficient whenever it holds with a margin.
- **Three players:** in general it is not sufficient, even with a margin and the same optimality properties. The opponents of a deviator may react to a small deviation only separately, and then they cannot coordinate their answers.
- **Two players with two actions each:** without a margin it can fail, and we give the exact rule for which payoffs and profiles can be attained.

**Still open,** as far as we know: the authors' wider question, "exactly which equilibria can be attained", for two-player games with more than two actions and for three or more players. The rule above settles only the smallest case.

The answer rests on these conventions:
- We measure payoffs from the target in their Definition 3, as their proof of Theorem 13 does.
- Programs compute with real numbers exactly. The programs in the answer use finitely many real constants, which depend on the game and the profile. Those for the margin and for two actions each may use infinitely many.
- A deviating program may do anything, as long as its output depends measurably on its random sequence and both programs still halt almost surely.
- Input programs can be called and passed on, but not read. A call fixes its whole random sequence when it is made.
- Each player submits one program. Drawing programs at random could create shared randomness, as the authors note.

## Details

- **The programs**, for the answer and for two players with a margin: each draws a random time step. For every earlier step it runs the other program many times, on inputs on which the other program's time is that step, and compares each answer with what the other program should do there. If all answers agree it plays its part, and otherwise it punishes according to the first step with a difference. For two actions each, the programs are similar but test only one action.
- **Known before:** the condition and its necessity (Theorem 12), the class of profiles (Theorem 13), and the ideas of several samples, different time distributions and consistency checks (Section 5 and Appendix I) are the authors'. We give a Lean proof of Theorem 12. We found no earlier answer to the question on arXiv, the web or among the papers that cite it, but could not search everywhere.
- **In Lean:** all the results above, where the rule for profiles follows by combining two of the formal statements, with nothing assumed beyond Lean's standard axioms. The conventions are choices of definitions.
- **Written by:** GPT-6.3 Astra, Claude Opus 5.6 and Claude Opus 5.5. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`SimProgramEqChallenge.lean`](SimProgramEqChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
