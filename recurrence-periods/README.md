# Reproducing the recurrence period computations

Companion to Raidh Shaaz Waleed, [Recovering relative prime sizes from the periods of recurrence sums](https://doi.org/10.5281/zenodo.25228205).

Given f(0)=x, f(1)=y and f(n+2)=a f(n+1)+f(n), the program computes the ratio R of the window gcd for exponent t to the ordinary window gcd. Here P is the least period of R in the length k and H is the lcm of all reduced numerators.

## Quick example

Use Python 3.10 or later with assertions enabled. Tests here used Python 3.12.16. From the unpacked folder run

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 periods.py 1 1 3 5 20
```

The arguments are a, x, y, t and one or more lengths. Expect P = 60, H = 5 and R(20) = 5/11. This is the first exceptional example in Section 3. The domain is a positive integer a, an integer seed other than (0,0), and an odd exponent at least three. Large inputs can be expensive because the solver factors norm and recurrence values.

## Checks and reference results

Run each command from this directory. Results of the recorded run are under `results/`.

| Command | What it checks |
| --- | --- |
| `python3 periods.py --test` | 5,400 comparisons with direct integer window sums and 39 full double cycles including minimality and H |
| `python3 SeedCorrectionChecks.py --full` | 900 parameter sets, 133,200 modular comparisons and 10,800 direct checks |
| `python3 recover.py --test` | 1,000 seeded lists against factorization and reverse insertion order, then three worked examples |
| `python3 collision.py 30000` | Seeded stick-breaking simulation of the limiting model in Section 7 |

In the direct check, the powers satisfy the monic characteristic recurrence of a symmetric power of dimension t+1. The first t+1 windows therefore suffice for their gcd. The modular check also computes extra windows, repeats at two precisions, and tests reduction with the multiple p²−1 of the prime-to-p order. `periods.py` uses the actual prime-to-p order and doubles the precision if a valuation saturates the modulus. Run without -O because these checks use Python assertions.

Given integer periods, `python3 recover.py 1000000 3=24 5=60 7=336` illustrates reconstruction from a scale Y and a list of exponent=period pairs. This example only illustrates the interface. `bins` uses exact gcd and division. `estimate` uses floating-point logarithms. Neither needs a factorization. The reference comparison and generation of periods use SymPy. The estimates concern relative logarithmic sizes, with no guarantee on individual finite examples. The simulated samples test the limiting model only.

## Lean 4

The project contains the 38 source modules needed for `PowerLaw.lean` and `CubeFormula.lean`. With elan, git and network access for dependencies, use

```sh
lake update
lake exe cache get
lake build
lake env lean PowerLaw.lean
lake env lean CubeFormula.lean
```

Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The recorded check used the Lean executable directly in dependency order with a fresh output directory and the same local Mathlib build. See `results/lean.txt` for the axiom output. The network installation procedure was not tested in a fresh installation.

* `OddWindow.power_extra` formalizes the regular-prime valuation identity under determinant and gcd hypotheses.
* `OddWindow.power_exact` proves the period criterion with the corresponding order tower.
* `OddWindow.cube_formula` and `OddWindow.cube_gcd_six` concern the canonical cubic case.

The explicit determinant evaluation, the general exceptional-prime proof, the distribution theorems and the recovery bounds are mathematical arguments in the preprint. The Lean checks cover the named results. The numerical runs provide finite tests. Generative AI assisted in developing and testing the software and formal proofs as disclosed in the preprint.

Run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS to verify the unpacked files.

## License

MIT, copyright 2026 Raidh Shaaz Waleed. External dependencies retain their own licenses and are installed separately.
