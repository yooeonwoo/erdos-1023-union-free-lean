# Erdős Problem 1023 · Union-free set families

On an $n$-element ground set, let $F(n)$ be the largest size of a family in which no member is the union of a nonempty collection of other members. The empty set is allowed. The three Lean theorems establish

$$
F(n) \sim \binom{n}{\lfloor n/2\rfloor}
\sim \sqrt{\frac{2}{\pi}}\,\frac{2^n}{\sqrt n}.
$$

The middle-layer equivalence is Hunter’s variant. The positive constant gives the main theorem and the Erdős–Kleitman order-of-growth variant.

## Proof

The finite estimate proved in `Erdos1023UnionFree/Extremal.lean` is

$$
\binom{n}{\lfloor n/2\rfloor} \le F(n) \le
\binom{n}{\lfloor n/2\rfloor} + \frac{2^{n+1}}{n+1}.
$$

The entire middle layer gives the lower bound. For the upper bound, every nonempty family member contains a point missed by each of its proper subsets in the family. For any union-free family supported on ranks at least $r>0$, deletion of a ground point gives the inequality

$$
\sum_{A\in\mathcal F} \frac{1}{|A|\binom n{|A|}} \le \frac1r.
$$

If the full set is absent, average over all single-point deletions. If it is present, delete its private point. Every other member survives this deletion, and the rank bound leaves enough weight for the full set. The module `Weights.lean` proves these two induction steps.

The module `Counting.lean` sums the rank inequalities with nonnegative coefficients. Their main terms telescope to the middle-layer size. The residual terms are bounded by $\sum_i \binom ni/(i+1) \le 2^{n+1}/(n+1)$. The module `Middle.lean` uses Wallis’s product to evaluate the middle-layer asymptotic for both parities. The finite error, multiplied by $\sqrt n/2^n$, tends to zero.

## Verification

Run `lake build` from the repository root. The public theorems are in `Solution.lean`. The two definitions and three theorem headers are copied from the pinned FormalConjectures revision. Proofs in the solution modules were written independently for this project. The task admits placeholders in `Challenge.lean` for comparison.

The complete local verification transcript is in [verification.txt](.lake/verification.txt). The alignment checker accepts a local FormalConjectures checkout as its optional argument.

## Sources

- P. Erdős, *Some unsolved problems in graph theory and combinatorial analysis*, Combinatorial Mathematics and its Applications (Oxford, 1969), 1971, pp. 97–109, especially p. 105.
- D. J. Kleitman, *Extremal properties of collections of subsets containing no two sets and their union*, J. Combin. Theory Ser. A **20** (1976), 390–392. [Publisher](https://doi.org/10.1016/0097-3165(76)90037-6)
- The Formal Conjectures Authors, definitions and statements, Apache-2.0, revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. [Problem statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/1023.lean)

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
