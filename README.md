# Simulation-based program equilibria without shared randomness

[Paper](paper.pdf) · [Lean statements](SimProgramEqChallenge.lean) · [Lean proof](SimProgramEq)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Emery Cooper, Caspar Oesterheld and Vincent Conitzer, 2025](https://arxiv.org/abs/2412.14570), Appendix H): each of two players submits a program that can use the other one only by running it, and the programs share no randomness. Can such programs attain, in equilibrium, every profile of strategies that is strictly individually rational and strictly Pareto optimal in the limit of small deviations?

**Answer:** Yes. In every finite two-player game, every such profile is played in a program equilibrium by two such programs that halt against each other output independently.

## Details

- **Conventions:** programs compute with real numbers exactly, and small deviations are measured from the target payoffs, as in the authors' proof of their Theorem 13. The paper states all conventions.
- **Beyond the question:** the authors give a condition that such equilibria must meet, for any number of players. For two players it is sufficient if it holds with a margin. For three players it is not, even with a margin. For two players with two actions each, we give the exact rule for what can be attained.
- **Still open,** as far as we know: which equilibria can be attained in two-player games with more actions, and with three or more players.
- **Known before:** the necessary condition, the class of profiles, and the ideas of several samples, different time distributions and consistency checks are the authors'. We found no earlier answer to the question, but could not search everywhere.
- **In Lean:** all the results above, with nothing assumed beyond Lean's standard axioms. The paper says what is outside the formalization.
- **Written by:** GPT-6.3 Astra, Claude Opus 5.6 and Claude Opus 5.5. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`SimProgramEqChallenge.lean`](SimProgramEqChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
