<!-- Copyright 2026 Rustam Salavatov. SPDX-License-Identifier: Apache-2.0 -->

# Finite profile theorems for general-base Romanoff obstructions

For integers of the form **p + bᵏ**, a small prime can rule out a possible
exponent k by a congruence. Group the primes into a base and several units.
Each unit rules out a periodic set of exponents. How much of each unit's
shift do we need to remember to count the surviving exponents exactly?

This Lean development covers the finite results in
[Rustam Salavatov, *Upper and lower bounds for the density of the integers
p+bᵏ for b=3,5,6,7,10*, version 2](https://doi.org/10.5281/zenodo.25206022).

## What Lean proves

* **Theorem 1, finite part.** Count the base survivors in each residue class
  and multiply by the conditional survival factors of the units. Summing
  gives the exact conditional mean. For a concave function, forgetting more
  of the shifts can only increase the averaged bound. Forgetting everything
  gives the usual scalar Jensen bound. Multiplication by powers of b preserves
  the independent uniform residue law.
* **Theorem 2.** For a unit of period D, retain the shift modulo the gcd of D
  and the lcm of all other periods, including the base. Every multiple of
  this gcd dividing D works. Every universally lossless choice must be such
  a multiple, even for hits from disjoint groups of prime indices with
  exact order-lcm periods. The least common profile modulus is the lcm of
  the pairwise gcds.
* **Lemma 3.** For the cap min(c, kY), the finer bound is strictly smaller
  exactly when two fine means in one coarse class give kY on opposite sides
  of c, both inequalities strict.
* **Conditional Corollary 4.** For each of the five bases the kernel checks
  a short list of prime hits, an order-eight prime, the survivor list and
  two rational comparisons. The proof lifts the survivors to the full
  period and identifies the active exclusion as zero modulo eight. Under
  the inputs below, retaining the shift modulo four strictly improves the
  scalar bound.

## Inputs and scope

The five rows come from the version 2 tables. The solution proves the
soundness of trial division through the integer square root. The conditional
application assumes the released partition realizes the listed base hits,
one active prime coordinate and no other active units, with the required
period divisibilities. It also assumes the actual logarithm and prime
product give a threshold inside the specified eight-decimal interval.
These inputs are trusted, unchecked here. No numerical density bound follows
from the rows alone.

The finite law starts with independent residues. A reduction from a single
CRT residue, the general-base asymptotic prime-counting argument and the
production calculations lie outside this development. Periodic use of
the base representatives requires bᵀ = 1 modulo the base product.
The [earlier C45 project](https://github.com/fortunto2/romanoff-profile-lean/tree/6e2dc14d5293a89937a07edcdb4d43b9bf9073e2)
handles the base-two asymptotic step and supplies the Apache-2.0 code
adapted in Profile, Means and Strict.

## Check the proofs

Use Lean 4.36.0 with the committed Lake manifest (Mathlib fc4f59e).

```sh
lake build
lake env lean Audit.lean
lake comparator  # Linux with bubblewrap (bwrap)
```

[Challenge.lean](Challenge.lean) contains the definitions and 16 statements
with intentional proof placeholders. [Solution.lean](Solution.lean)
imports the proofs independently. Comparator checks that the 16 solution
theorems have exactly the statement types of the challenge, so the
definitions those statements use are the challenge's. The empty
`definition_names` array in [comparator.json](comparator.json) means the
challenge leaves no definition for the solution to supply. The mechanical
report lists the 16 theorems; it does not list the 28 definitions one by one.
[Audit.lean](Audit.lean) lists the axioms used by each solution theorem.

## Authorship and AI use

Rustam Salavatov directed the formalization. Coding agents wrote the Lean
statements and proofs. Claude Opus and GPT-6.3 Astra reviewed the first
version against the paper. The revisions connect the arithmetic rows to
the proof and clarify its assumptions. See [formalization.yaml](formalization.yaml)
for source credits, including the averaging arguments of David Niedbala
Giraudin and Alexander LaVerdi. The code is licensed under
[Apache-2.0](LICENSE).

<!-- related-works:start -->
## Related works

- Formally verified in Lean 4: [romanoff-profile-lean v1.1.1](https://github.com/fortunto2/romanoff-profile-lean/tree/v1.1.1), [doi:10.5281/zenodo.25238124](https://doi.org/10.5281/zenodo.25238124), Palomar submission pending — the single-prime reduction and the 0.4925 example. The 0.48926165 evaluation is outside the proof. [v1.1.0 archive](https://doi.org/10.5281/zenodo.25238125)
- Formally verified in Lean 4: [pbk-profile-lean v1.0.1](https://github.com/fortunto2/pbk-profile-lean/tree/v1.0.1), [doi:10.5281/zenodo.25238122](https://doi.org/10.5281/zenodo.25238122), Palomar submission pending — the finite part of Theorem 1, Theorem 2 and Lemma 3 for general bases. Numerical density bounds are outside the proof. [v1.0.0 archive](https://doi.org/10.5281/zenodo.25238123)
- Two-sided density certificates for five bases (v1.4.0) (release) — [DOI 10.5281/zenodo.25184684](https://doi.org/10.5281/zenodo.25184684) · [GitHub](https://github.com/fortunto2/romanoff-c45/releases/tag/v1.4.0)
- Profile replay for the five general-base upper bounds (v1.5.0) (release) — [GitHub](https://github.com/fortunto2/romanoff-c45/releases/tag/v1.5.0)
- 45a: Density bounds for p + bᵏ with b = 3, 5, 6, 7, 10 (verification) — [GitHub](https://github.com/fortunto2/discovery-lab-results/tree/main/results/45a-pbk-bounds)
- Romanoff's constant: new upper and lower bounds and a rigorous enclosure of R_0 (paper) — [DOI 10.5281/zenodo.25206004](https://doi.org/10.5281/zenodo.25206004) · [Hexagon 2612.02030](https://hexagonmath.org/abs/2612.02030)
- Romanoff’s constant and general-base density certificates (software) — [DOI 10.5281/zenodo.24796676](https://doi.org/10.5281/zenodo.24796676) · [GitHub](https://github.com/fortunto2/romanoff-c45)
- Densities of primes plus sparse sequences: a survey of bounds and their computational evidence (paper) — [DOI 10.5281/zenodo.25238236](https://doi.org/10.5281/zenodo.25238236)
- 45a · Romanoff survey arithmetic (verification) — [GitHub](https://github.com/fortunto2/discovery-lab-results/tree/45a-romanoff-survey-v1/results/45a-romanoff-survey)
- SuperDuperComputer: a job pool for exact search on the computers a family already owns (tool) — [DOI 10.5281/zenodo.25141248](https://doi.org/10.5281/zenodo.25141248) · [GitHub](https://github.com/fortunto2/superdupercomputer)
- Discovery Lab: verified results (tool) — [GitHub](https://github.com/fortunto2/discovery-lab-results)
- Upper and lower bounds for the density of the integers p+b^k for b=3,5,6,7,10 (note) — [DOI 10.5281/zenodo.25206022](https://doi.org/10.5281/zenodo.25206022)
<!-- related-works:end -->

## Citation

Archived on Zenodo: [doi:10.5281/zenodo.25238122](https://doi.org/10.5281/zenodo.25238122) (all versions).
