# Lean proofs

Machine-checked Lean 4 proofs and formalizations submitted by [@raidwaleed](https://github.com/raidwaleed)
to two public problem sites:

- **Unsolved Science** ([unsolvedscience.org](https://unsolvedscience.org), repository
  `Okidoki9903/unsolved-science`),
- **Left to Solve** ([lefttosolve.com](https://lefttosolve.com), repository
  `lefttosolve2/open-math-agents`).

The files were written with AI assistance (Anthropic's Claude models, working in Claude Code) and
are checked by the Lean kernel. Nothing here has been peer reviewed.

**Status on 2 December 2026.** Six pull requests listed below have been merged (Unsolved Science
`#1034`, `#1110`, `#1478`, `#1489`, `#1557`, and Left to Solve `#111422`); the remaining pull
requests are open. The pull request links show the current state.

## Side results on Erdős Problem 677: least common multiples of blocks of unequal length

Folder: [erdos-677-unequal-lengths](erdos-677-unequal-lengths). First published here on 2 December 2026.

Write `M(n,k) = lcm(n+1, …, n+k)`. Erdős asked (Problem 677) whether two disjoint blocks of the
same length can have the same least common multiple, and also how often `M(n,k) = M(m,l)` can
happen for blocks of different lengths. **The equal-length conjecture is not touched here.** For
different lengths:

- **Classification for a later pair.** With `m ≥ n+k`, `M(n,3) = M(m,2)` only for
  `(n,m) = (4,13), (153,1363)`, and `M(n,4) = M(m,2)` only for `(3,19), (8,43)`. The proof reduces to
  the integral points of four elliptic curves, found with PARI and Sage (certified computation; one
  of the four cases is a 1963 theorem of Mordell).
- **No coincidence when the later block is longer.** For `2 ≤ k < l ≤ 12` by an elementary size
  bound and an exhaustive exact check; for `1 ≤ k < l ≤ 6` machine-checked in Lean
  (`Erdos677Unequal.lean`, standard axioms only), together with the known coincidences.
- Search data, the `n < k` regime, and what is not proved.

Not refereed. The note in the folder states the exact status of each claim, the prior work, and
that one possibly overlapping paper could not be read, so no novelty is claimed.

## New result: the gcd of sums of consecutive Fibonacci and Lucas powers (cubes to seventh powers)

Folder: [fibonacci-power-gcd](fibonacci-power-gcd). First published here on 2 December 2026.

For `k ≥ 1`, take all sums of `k` consecutive cubes `F_n³ + ⋯ + F_{n+k-1}³` of Fibonacci numbers
and ask for their greatest common divisor; likewise for Lucas numbers and for fourth, fifth, sixth and seventh powers.
Mbirika and Spilker asked for these values in Question 6.1 of *GCD of sums of k consecutive
squares of generalized Fibonacci numbers* (Fibonacci Quart. 60 (2022)).

| Power | Sequence | gcd of all sums of `k` consecutive powers |
|---|---|---|
| 3 | Fibonacci | `𝓕(k) · 3^[8 ∣ k] / 2^[6 ∣ k]` |
| 3 | Lucas | `𝓛(k) · 3^[8 ∣ k] / 2^[6 ∣ k]` |
| 4 | Lucas | `gcd(6k, F_k)` |
| 4 | Fibonacci | `gcd(6k, F_k) / gcd(5, k)` |
| 5 | Fibonacci | `𝓕(k) · 5^[20 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k])` |
| 5 | Lucas | `𝓛(k) · 5^[4 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k])` |
| 6 | Fibonacci | `F_k / 2^[6 ∣ k]` for even `k`; `gcd(2, F_k)` for odd `k` |
| 6 | Lucas | `5·F_k / 2^[6 ∣ k]` for even `k`; `gcd(2, F_k)` for odd `k` |
| 7 | Fibonacci | `𝓕(k) · 7^[16 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k] · 29^[14 ∣ k])` |
| 7 | Lucas | `𝓛(k) · 7^[16 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k] · 29^[14 ∣ k])` |

Here `𝓕(k) = gcd(F_{k+1} − 1, F_{k+2} − 1)` and `𝓛(k) = gcd(L_{k+1} − 1, L_{k+2} − 3)` are the
values for first powers found by Guyer and Mbirika (2021), and `[P]` is 1 if `P` holds and 0
otherwise.

- **Machine-checked.** All ten formulas are proved for every `k` in Lean 4 with Mathlib:
  [FibCubesGcd.lean](fibonacci-power-gcd/FibCubesGcd.lean) (`fib_cubes_gcd`, `luc_cubes_gcd`) and
  [FourthPowersGcd.lean](fibonacci-power-gcd/FourthPowersGcd.lean) (`fib_fourth_gcd`,
  `luc_fourth_gcd`) and [FifthPowersGcd.lean](fibonacci-power-gcd/FifthPowersGcd.lean)
  (`fib_fifth_gcd`, `luc_fifth_gcd`; added 2 December 2026), and
  [SixthPowersGcd.lean](fibonacci-power-gcd/SixthPowersGcd.lean) (`fib_sixth_gcd`, `luc_sixth_gcd`, with a
  Lean proof of the squares closed form it builds on) and
  [SeventhPowersGcd.lean](fibonacci-power-gcd/SeventhPowersGcd.lean) (`fib_seventh_gcd`,
  `luc_seventh_gcd`), both added 2 December 2026. Each file imports only Mathlib, has no `sorry`, and `#print axioms` lists
  only `propext`, `Classical.choice` and `Quot.sound` (Lean 4.33.1).
- **Paper.** [paper.md](fibonacci-power-gcd/paper.md) / [paper.tex](fibonacci-power-gcd/paper.tex)
  cover the cubes; [PROOF.md](fibonacci-power-gcd/PROOF.md) and
  [PROOF4.md](fibonacci-power-gcd/PROOF4.md) and [PROOF5.md](fibonacci-power-gcd/PROOF5.md) give
  the full paper proofs for cubes, fourth and fifth powers; [PROOF6.md](fibonacci-power-gcd/PROOF6.md)
  and [PROOF7.md](fibonacci-power-gcd/PROOF7.md) cover sixth and seventh powers. The paper's Corollaries 2 and 3 are proved on paper only.
- **Novelty.** To our knowledge these formulas have not appeared before; see
  [LITERATURE.md](fibonacci-power-gcd/LITERATURE.md) for what was searched and what could not be
  (MathSciNet). For Fibonacci cubes and even `k`, the formula is the conjecture printed by Mbirika
  and Spilker with its two cases interchanged; for Lucas cubes the printed conjecture is replaced.
  Z. He's preprint of 30 November 2026 (doi:10.5281/zenodo.24669514) showed that the printed
  formulas fail and is credited in the paper. For higher powers see the next item.
- **Odd powers in general (added 2 December 2026).** For every odd `p ≥ 3` and `X = F` or `L` we
  conjecture

      𝒢ᵖ_X(k) = 𝒢¹_X(k) · Gain / Loss,

  where `𝒢¹_F = 𝓕`, `𝒢¹_L = 𝓛`, `α(q)` is the rank of apparition of the prime `q` in the Fibonacci
  numbers, `π_X(q)` is the period of `X` modulo `q`, and
  - `Loss` is the product of the odd primes `q` with `α(q) ≡ 2 (mod 4)`, `α(q) ∣ k` and
    `(p mod (q − 1)) ≥ α(q)/2`, times `2` when `6 ∣ k`;
  - `Gain` is the product, over the primes `q ∣ p` with `α(q) ≢ 2 (mod 4)` and `π_X(q) ∣ k`, of
    `q^(v_q(p))`.

  For `p = 3`, `p = 5` and `p = 7` this is the machine-checked theorem above. Status of the rest, kept
  separate on purpose:
  - **Proved on paper with exact computation, not machine-checked and not reviewed:** every odd
    `p ≤ 101`, all `k`, both sequences; see [PROOF_ODD.md](fibonacci-power-gcd/PROOF_ODD.md)
    (Theorems A–F reduce each `p` to finitely many primes; Theorem G, in its §9, settles the cases
    they leave open for `53 < p ≤ 101`; §10 says what was computed).
  - **Conjecture:** all odd `p ≥ 103`.
  - **Numerical evidence:** 47,082,092 prime-by-prime valuation tests for odd `p ≤ 101` with no
    mismatch ([checks/odd/oddcheck_101.out](fibonacci-power-gcd/checks/odd/oddcheck_101.out)),
    besides brute-force comparison for small `k`.
  Even powers: the sixth-power formula above is machine-checked (it equals the squares value
  divided by `2^[6 ∣ k]`); even powers `n ≥ 8` are open.
- **Not peer reviewed.** The work was done with substantial AI assistance (Claude, by Anthropic).
  If you know of earlier work, or find an error, please open an issue.
- **Checks.** [checks/](fibonacci-power-gcd/checks) holds the Python scripts that test the formulas
  and each lemma numerically.

## What is in here, and what it is not

Most of this repository is **formalization of results that are already published**. Those files
contain no new mathematics; the credit for each result belongs to the authors cited in its
`SOLUTION.md`. A smaller part is our own work. The two kinds are kept apart below.

### Our own results

| Item | What the Lean file proves | Pull request |
|---|---|---|
| [Price of Asynchrony](unsolved-science/ARXP-30015-price-of-asynchrony) (ARXP-30015) | One of the seven problems in Aksoy et al., *Seven open problems in applied combinatorics* (arXiv:2303.11464). Both questions are answered no: 2 × 2 examples whose delayed iteration matrix has spectral radius above 1. Not the first: an earlier machine-checked refutation of both questions exists (the-omega-institute/trureturing, merged 25 October 2026), which we learned of afterwards. Ours is a separately written proof, and we know of no published paper answering the question. The other six problems are not addressed. | [#1034](https://github.com/Okidoki9903/unsolved-science/pull/1034) |
| [Ellipsoid reduction](unsolved-science/ARXM-30156-problem-2.5-ellipsoid) (ARXM-30156, Problem 2.5) | A reduction, not a solution: Smarandache's Problem 2.5 (polyhedra circumscribed to an ellipsoid) is equivalent to Problem 2.4 (a sphere), by an affine map. Problem 2.4 itself stays open. | [#1489](https://github.com/Okidoki9903/unsolved-science/pull/1489) |
| [Otto conjugacy, finite semigroups](unsolved-science/ARXM-30104-finite-otto-conjugacy) (ARXM-30104) | A replication. Another contributor's proof of the same answer was merged first; this is a second, separately written Lean proof that no finite semigroup has `∼o` a congruence with a non-cancellative quotient. | [#1110](https://github.com/Okidoki9903/unsolved-science/pull/1110) |
| [mo-394655](left-to-solve/mo-394655.lean) | For squarefree `d ≡ 1 (mod 4)`, the continued fraction of `⌊√d⌋ + √d` gives a fundamental unit of `ℤ[√d]` (a MathOverflow question, as formalized on the site by another contributor). The mathematics is classical; the Lean proof is ours. | [#139932](https://github.com/lefttosolve2/open-math-agents/pull/139932) |
| [mo-326838](left-to-solve/mo-326838.lean) | A disproof of a variant of Sion's minimax theorem without compactness, as formalized on the site by another contributor: a counterexample in `c₀` and its dual. | [#136569](https://github.com/lefttosolve2/open-math-agents/pull/136569) |
| [mo-284804](left-to-solve/mo-284804.lean) | A nine-line proof that adding a residue coprime to `n` reaches every residue within `n` steps. | [#134685](https://github.com/lefttosolve2/open-math-agents/pull/134685) |
| [21 shorter proofs](left-to-solve/shorter-proofs) | Shorter replacements (5 to 17 lines) for statements that already had an accepted proof by someone else. They solve nothing new. | 21 pull requests, #133217 to #136588 |
| [A110312 statement](left-to-solve/statement-oeis-a110312.lean) | A statement, not a proof: the conjectured values of OEIS A110312 (dissecting a regular polygon into a square), written as a Lean theorem to be proved. | [#111422](https://github.com/lefttosolve2/open-math-agents/pull/111422) |

### Formalizations of published results

Each folder holds the Lean file and a `SOLUTION.md` that quotes the problem, cites the paper, lists
what is proved theorem by theorem, and says what is **not** formalized. Rows marked "Partial" cover only
part of the paper's answer.

| Entry | Published result that is formalized | Pull request |
|---|---|---|
| [FORM-20302](unsolved-science/FORM-20302-fuzzy-filters) | Liu, Liu and Xu's negative answer to the Jun–Shim–Lele problem on fuzzy filters of BCI-algebras. | [#1478](https://github.com/Okidoki9903/unsolved-science/pull/1478) |
| [FORM-20663](unsolved-science/FORM-20663-feng-qi-inequality) | H.-N. Shi's solution of Feng Qi's open problem on `exp` of a sum and power sums. | [#1557](https://github.com/Okidoki9903/unsolved-science/pull/1557) |
| [FORM-20388](unsolved-science/FORM-20388-vertex-magic-labelings) | The answer stated by Marimuthu and Kumar (constructions by Holden, McQuillan and McQuillan): graphs `(2t−1)C₃ ∪ C₄` and `(2t)C₃ ∪ C₅` can have E-super vertex magic labelings. Only one graph from each family is checked, not the whole families. | [#1672](https://github.com/Okidoki9903/unsolved-science/pull/1672) |
| [FORM-20119](unsolved-science/FORM-20119-riordan-involutions) | Cheon and Kim's answers to Shapiro's questions on involutions in the Riordan group. | [#1725](https://github.com/Okidoki9903/unsolved-science/pull/1725) |
| [FORM-20265](unsolved-science/FORM-20265-g-drazin-partial-order) | Ferreyra, Lattanzi, Levis and Thome: `B{GD} ⊆ A{GD}` does not imply `A ≤GD B` (G-Drazin partial order), with their counterexamples for every size `n ≥ 3`. | [#1767](https://github.com/Okidoki9903/unsolved-science/pull/1767) |
| [FORM-20738](unsolved-science/FORM-20738-t-norms-strong-negations) | Ghiselli Ricci's answer to Jayaram's two problems: an Archimedean t-subnorm with involutive associated negation is left-continuous and conditionally cancellative. | [#1779](https://github.com/Okidoki9903/unsolved-science/pull/1779) |
| [FORM-20213](unsolved-science/FORM-20213-type-2-t-norms) | Wu and Chen's negative answer on convolution t-norms for type-2 fuzzy sets (their Theorems 21 and 22). | [#1781](https://github.com/Okidoki9903/unsolved-science/pull/1781) |
| [FORM-20547](unsolved-science/FORM-20547-pseudo-bck-filters) | Wang Wei: in pseudo BCK algebras, implicative pseudo-filters and Boolean filters coincide (Theorems 4.3 to 4.5). | [#1782](https://github.com/Okidoki9903/unsolved-science/pull/1782) |
| [ARXP-30056](unsolved-science/ARXP-30056-hyper-zagreb-index) | Partial: Das and Bera's maximum of the hyper-Zagreb index for a given vertex connectivity (Theorem 2.5) and independence number (Theorem 2.2). Their edge-connectivity theorem (2.6) is not formalized. | [#1794](https://github.com/Okidoki9903/unsolved-science/pull/1794) |
| [FORM-20555](unsolved-science/FORM-20555-pseudo-bck-filters-2015) | Wang, Wan, Du and Xu's partial answers (2015) on implicative pseudo-filters, Boolean filters and implicative BCK-algebras (their Theorems 4.6, 4.10 and 4.12). | [#1833](https://github.com/Okidoki9903/unsolved-science/pull/1833) |
| [FORM-20295](unsolved-science/FORM-20295-quorum-colorings) | Partial: Sahbi and Chellali's bound `ψq(G) + ψq(Ḡ) ≤ n + 2` for the quorum coloring number (Theorem 10), with sharpness. Their NP-completeness result and their Section 5 are not formalized. | [#1834](https://github.com/Okidoki9903/unsolved-science/pull/1834) |
| [FORM-20960](unsolved-science/FORM-20960-graceful-labelings) | D'Souza and Pereira's six-vertex example that answers four problems on graceful labelings (their Section 3). | [#1835](https://github.com/Okidoki9903/unsolved-science/pull/1835) |
| [FORM-21051](unsolved-science/FORM-21051-feedback-arc-sets) | Partial: Vargas Koch and Vogl's outerplanar counterexample (Theorem 17) to a published identity between feedback arc sets and acyclic disconnection. Their characterization theorem (Theorem 7) is not formalized. | [#1836](https://github.com/Okidoki9903/unsolved-science/pull/1836) |
| [FORM-21003](unsolved-science/FORM-21003-cusa-huygens-inequality) | Partial: Chen's Theorem 15 and the necessity half of the answer on the generalized Cusa–Huygens inequality. The sufficiency half (Theorem 18) is not formalized. | [#1837](https://github.com/Okidoki9903/unsolved-science/pull/1837) |

## Checking the files

**`unsolved-science/`.** Every Lean file starts with `import Mathlib` and imports nothing else.
Inside any Lean project that depends on Mathlib:

```bash
lake env lean unsolved-science/FORM-20265-g-drazin-partial-order/GDrazinConverse.lean
```

They were developed with Lean 4.33.1 and Mathlib v4.33.1. The site's own check compiles them with
Lean 4.36.0 and Mathlib v4.36.0 and audits the axioms; all seventeen pass it. No file uses `sorry`, and
the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

**`left-to-solve/`.** Each file imports a statement module `OMAStatements.S_<id>` from the Left to
Solve repository and proves `OMA.solution` (or `OMA.disproof`) against it, so it does not compile on
its own. Check it with that repository's `tools/check.sh proofs/<id>.lean`. The statement for
mo-394655 was still an open pull request there when this was written.

## What a machine check does and does not show

Lean guarantees that each theorem follows from its stated hypotheses. It does not guarantee that a
Lean statement says what a paper's sentence means. For that, each `SOLUTION.md` has a section on
reading choices and limits, and the definitions were compared with the source by hand. If you find
a statement that does not match its source, please open an issue.

## License

No license has been chosen yet.
