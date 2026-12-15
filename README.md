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
imports the proofs independently. Comparator checks all 16 statements and
compares all 28 definitions by value. The empty `definition_names` array in
[comparator.json](comparator.json) leaves no definition holes.
[Audit.lean](Audit.lean) lists the axioms used by each solution theorem.

## Authorship and AI use

Rustam Salavatov directed the formalization. Coding agents wrote the Lean
statements and proofs. Claude Opus and GPT-6.3 Astra reviewed the first
version against the paper. The revisions connect the arithmetic rows to
the proof and clarify its assumptions. See [formalization.yaml](formalization.yaml)
for source credits, including the averaging arguments of David Niedbala
Giraudin and Alexander LaVerdi. The code is licensed under
[Apache-2.0](LICENSE).

## Citation

Archived on Zenodo: [doi:10.5281/zenodo.25238122](https://doi.org/10.5281/zenodo.25238122) (all versions).
