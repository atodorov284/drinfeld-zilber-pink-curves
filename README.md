# The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

This repository contains the preprint *The Zilber-Pink Conjecture for Curves in Products of
Drinfeld Modules* by A. Todorov, included as
[`manuscript/zilber-pink-curves-drinfeld-modules.pdf`](manuscript/zilber-pink-curves-drinfeld-modules.pdf).

## Abstract

We prove the Zilber-Pink conjecture for curves in products of Drinfeld $`\mathbb{F}_q[T]`$-modules
of generic characteristic defined over the algebraic closure of $`\mathbb{F}_q(\theta)`$. Every
irreducible curve in such a product, over an arbitrary algebraically closed field containing it,
has only finitely many maximal atypical subvarieties. For curves in powers of the Carlitz module
this contains the conjecture of Brownawell and Masser, who proved it for three factors.
The proof shows first that the optimal points of the curve have bounded degree, using the Galois
representation at infinity, and then that optimal points of bounded degree are finite. We also show
that every subvariety of such a product has only finitely many optimal points outside its anomalous
locus.

## Main results

Let $`k=\mathbb{F}_q(\theta)`$ with algebraic closure $`\bar k`$, let $`G`$ be a product of
Drinfeld $`\mathbb{F}_q[T]`$-modules of generic characteristic with coefficients in $`\bar k`$, and
let $`\Omega\supseteq\bar k`$ be an algebraically closed field. Special subvarieties of $`G_\Omega`$
are the torsion translates of the special subgroups of Todorov,
[hexagon:2612.07175](https://hexagonmath.org/2612.07175).

- **Theorem 1.1.** Let $`C\subseteq G_\Omega`$ be an irreducible curve. Then for every special
  subvariety $`Q\supseteq C`$, the curve $`C`$ has only finitely many maximal atypical
  subvarieties in $`Q`$.
- **Corollary 1.2.** Let $`C\subseteq\mathbb{G}_a^n`$ be an irreducible curve over an algebraically
  closed field containing $`k`$ on which no nonzero linear form for the Carlitz module vanishes
  identically. Then only finitely many points of $`C`$ are zeros of two linear forms that are
  linearly independent over $`\mathbb{F}_q[T]`$. For $`q=p`$ this is the conjecture of Brownawell
  and Masser.

The proof builds on the Zilber-Pink conjecture for products of dimension at most four, Todorov,
[hexagon:2612.07890](https://hexagonmath.org/2612.07890), and on the weak Zilber-Pink theorem,
[hexagon:2612.07175](https://hexagonmath.org/2612.07175).

## Citation and license

The contents of this repository are released under the Apache License 2.0 (see
[`LICENSE`](LICENSE)). Citation metadata is in [`CITATION.cff`](CITATION.cff).
