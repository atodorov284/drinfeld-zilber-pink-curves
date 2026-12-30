# The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25788783.svg)](https://doi.org/10.5281/zenodo.25788783)

This repository contains the preprint *The Zilber-Pink Conjecture for Curves in Products of
Drinfeld Modules* by A. Todorov, Hexagon preprint
[hexagon:2612.12180](https://hexagonmath.org/2612.12180) (2026), included as
[`manuscript/zilber-pink-curves-drinfeld-modules.pdf`](manuscript/zilber-pink-curves-drinfeld-modules.pdf),
and a formalization of its results in the Lean 4 proof assistant with the Mathlib library.
Theorem 1.1, Corollary 1.2 and Corollaries 4.3 and 4.4 are formalized, with no `sorry` and only
the standard axioms. The results used in the proofs that are not available in Lean enter the Lean
statements as hypotheses (see [Hypotheses](#hypotheses)). The formalization builds on the
formalization of the companion paper on products of dimension at most four,
[drinfeld-zilber-pink-low-dimension](https://github.com/atodorov284/drinfeld-zilber-pink-low-dimension),
which it uses as a dependency at a fixed commit.

## Abstract

We prove the Zilber-Pink conjecture for curves in products of Drinfeld $`\mathbb{F}_q[T]`$-modules
of generic characteristic defined over the algebraic closure of $`\mathbb{F}_q(\theta)`$. Every
irreducible curve in such a product, over an arbitrary algebraically closed field containing it,
has only finitely many maximal atypical subvarieties. For curves in powers of the Carlitz module
this contains the conjecture of Brownawell and Masser, who proved it for three factors.
The proof shows first that the optimal points of the curve have bounded degree, using the Galois
representation at infinity, and then that optimal points of bounded degree are finite. We also show
that every subvariety of such a product has only finitely many optimal points outside its anomalous
locus. The results of this paper are formally verified in the Lean 4 proof assistant.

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
- **Corollaries 4.3 and 4.4.** Let $`G'`$ be a normalized product with maximal orders. Every
  irreducible $`X\subseteq G'`$ over $`\bar k`$ of positive dimension satisfies the positivity
  property $`\mathrm{Pos}(X,s)`$ for every $`s`$, and only finitely many optimal points $`x`$ of
  an irreducible $`X\subseteq G'`$ lie outside its anomalous locus $`X^{\mathrm{an},\mathrm{codim}\langle x\rangle}`$.

The proof builds on the Zilber-Pink conjecture for products of dimension at most four, Todorov,
[hexagon:2612.07890](https://hexagonmath.org/2612.07890), and on the weak Zilber-Pink theorem,
[hexagon:2612.07175](https://hexagonmath.org/2612.07175).

## Lean statements

Theorem 1.1 and Corollary 1.2 are in
[`DrinfeldZilberPinkCurves/Main.lean`](DrinfeldZilberPinkCurves/Main.lean), and Corollaries 4.3 and
4.4 in [`DrinfeldZilberPinkCurves/OffAnomalous.lean`](DrinfeldZilberPinkCurves/OffAnomalous.lean),
all in namespace `ZilberPinkCurves`. The two main results are checked by Comparator against
[`CurvesChallenge.lean`](CurvesChallenge.lean).

| Result | Lean |
|---|---|
| Theorem 1.1 | `ZilberPinkCurves.main` |
| Corollary 1.2 | `ZilberPinkCurves.cor_bm` |
| Corollary 4.3 | `ZilberPinkCurves.posall` |
| Corollary 4.4 | `ZilberPinkCurves.offan_a`, `ZilberPinkCurves.offan_b` |

`CurvesChallenge.lean` imports Mathlib and four modules of Tau Ceti v4.36.0 (on function fields,
algebraic closures and natural numbers) that the definition of the height uses. It restates every definition that the two statements use, those of
the formalization of the companion paper followed by those of
[`DrinfeldZilberPinkCurves/Spec.lean`](DrinfeldZilberPinkCurves/Spec.lean), and states the two
results with `sorry`. The 40 auxiliary lemmas that these definitions need are stated there with `sorry`
as well and are listed in [`comparator.json`](comparator.json) next to the two theorems, so
Comparator checks that the development proves them. The field $`\bar k`$ is any algebraically closed
algebraic extension of $`k`$, and $`\Omega`$ ranges over the algebraically closed $`\bar k`$-algebras
in one universe. In Corollary 1.2 the linear forms are `carlitzForm a` for $`a\in\mathbb{F}_q[T]^n`$.
Varieties are sets of points cut out by ideals of polynomials, as in the formalizations of the
companion papers.

### Hypotheses

Theorem 1.1 assumes the following results as hypotheses. Each one was checked against its source,
in the exact form used, by AI agent sessions, which also confirmed that each is applied only within
the hypotheses of its source. No human review independent of the author has been performed.

| Lean | Source |
|---|---|
| `H_Pink` | Pink's open image theorem, Pink 1997, Theorem 0.2 |
| `H_Tate` | The Tate conjecture for Drinfeld modules (Taguchi, Tamagawa), in the form of Pink and Rütsche 2009a, Theorem 1.1 |
| `H_PinkRutsche` | Adelic openness, Pink and Rütsche 2009b, Theorem 0.2, stated at finite level |
| `H_BosserGalateau` | Lower bound for the canonical height, Bosser and Galateau 2019, Theorem 1.8 |
| `H_BinyaminiKato` | Rigid analytic counting, Binyamini and Kato 2025, Theorem 5.1.3, in the structural form of Theorem 7.1 of the companion paper |
| `H_ZywinaOpen` | Open image at infinity, Zywina 2016, Theorems 1.1 and 1.2 with Lemma 2.2 |
| `H_ZywinaStruct` | The centre of the algebra at infinity, Zywina 2016, Lemma 2.2(ii) |
| `H_Siu2` | Siu's inequality, Cutkosky 2015, Proposition 5.4, with Lazarsfeld and Mustață 2009, Theorem A, for the surfaces $`C'\times C'`$ and functions of $`v'-v`$ |
| `CrossHyp G` | Nothing if $`G`$ has one isogeny class; otherwise `H_ZywinaNorm` (Frobenius norms, Zywina 2016, Lemma 2.3) and `H_ZywinaTateInfKt` (the consequence of Zywina 2016, Corollary 4.9, used in Lemma 6.3 of the paper) |

Corollary 1.2 assumes the same results without `CrossHyp`, since powers of the Carlitz module have
one isogeny class. Corollary 4.3 assumes `H_Pink` and `H_Tate`, and Corollary 4.4 assumes in
addition `SiuHyp.H_Siu` (Siu's inequality for the graph models of the companion paper) and, for
part (b), `H_PinkRutsche`, `H_BosserGalateau` and `H_BinyaminiKato`. `H_Pink`, `H_Tate`,
`H_PinkRutsche`, `H_BosserGalateau`, `H_BinyaminiKato`, `H_ZywinaOpen`, `H_ZywinaNorm` and
`SiuHyp.H_Siu` are the hypotheses of the formalization of the companion paper. `H_ZywinaStruct` and
`H_Siu2` are special cases of `H_ZywinaNorm` and `SiuHyp.H_Siu`, respectively.

## Repository layout

| Path | Contents |
|---|---|
| [`DrinfeldZilberPinkCurves/Main.lean`](DrinfeldZilberPinkCurves/Main.lean) | Theorem 1.1 and Corollary 1.2 |
| [`DrinfeldZilberPinkCurves/OffAnomalous.lean`](DrinfeldZilberPinkCurves/OffAnomalous.lean) | Corollaries 4.3 and 4.4 |
| [`DrinfeldZilberPinkCurves/Spec.lean`](DrinfeldZilberPinkCurves/Spec.lean) | The definitions in the two statements beyond those of the companion paper, including the new hypotheses, with the same text as in `CurvesChallenge.lean` |
| [`DrinfeldZilberPinkCurves/Defs.lean`](DrinfeldZilberPinkCurves/Defs.lean) | The further definitions of the paper |
| [`DrinfeldZilberPinkCurves/Proofs/`](DrinfeldZilberPinkCurves/Proofs), [`Infra/`](DrinfeldZilberPinkCurves/Infra) | The proofs: reduction to normal form, positivity, bounded height, independence at infinity, bounded degree and finiteness |
| [`CurvesChallenge.lean`](CurvesChallenge.lean), [`CurvesSolution.lean`](CurvesSolution.lean), [`comparator.json`](comparator.json) | The statements checked by Comparator |
| [`formalization.yaml`](formalization.yaml) | Metadata for the Palomar registry |

## Verification

The toolchain (Lean v4.36.0) and dependencies (Mathlib,
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[drinfeld-zilber-pink-low-dimension](https://github.com/atodorov284/drinfeld-zilber-pink-low-dimension))
are pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).
Run from the repository root:

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command prints the axioms of every theorem in `comparator.json` and of Corollaries 4.3
and 4.4. Each of them gives

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

or a subset of these three axioms.

To check that the development proves exactly the statements in `CurvesChallenge.lean`:

```bash
lake build CurvesChallenge CurvesSolution
scripts/check-challenge.sh
```

This script is a quick local stand-in for Comparator. The authoritative sandboxed
Comparator run is in the [Palomar workflow](.github/workflows/palomar.yml).

## References

- Anderson, G. W. (1986). t-motives. *Duke Math. J.* 53, 457-502. [doi:10.1215/S0012-7094-86-05328-7](https://doi.org/10.1215/S0012-7094-86-05328-7)
- Binyamini, G., Kato, F. (2025). Rational points of rigid-analytic sets: a Pila-Wilkie-type theorem. *Algebra Number Theory* 19, 1581-1619. [doi:10.2140/ant.2025.19.1581](https://doi.org/10.2140/ant.2025.19.1581)
- Bosser, V., Galateau, A. (2019). Lower bounds for the canonical height on Drinfeld modules. *Int. Math. Res. Not. IMRN* 2019, 165-200. [doi:10.1093/imrn/rnx112](https://doi.org/10.1093/imrn/rnx112)
- Brownawell, W. D., Masser, D. (2022). Unlikely intersections for curves in products of Carlitz modules. *Math. Z.* 302, 1-45. [doi:10.1007/s00209-022-03039-y](https://doi.org/10.1007/s00209-022-03039-y)
- Cutkosky, S. D. (2015). Teissier's problem on inequalities of nef divisors. *J. Algebra Appl.* 14, 1540002. [doi:10.1142/S0219498815400022](https://doi.org/10.1142/S0219498815400022)
- Lazarsfeld, R., Mustață, M. (2009). Convex bodies associated to linear series. *Ann. Sci. Éc. Norm. Supér.* 42, 783-835. [doi:10.24033/asens.2109](https://doi.org/10.24033/asens.2109)
- Pink, R. (1997). The Mumford-Tate conjecture for Drinfeld-modules. *Publ. Res. Inst. Math. Sci.* 33, 393-425.
- Pink, R., Rütsche, E. (2009a). Image of the group ring of the Galois representation associated to Drinfeld modules. *J. Number Theory* 129, 866-881.
- Pink, R., Rütsche, E. (2009b). Adelic openness for Drinfeld modules in generic characteristic. *J. Number Theory* 129, 882-907.
- Stalder, N. (2010). The semisimplicity conjecture for A-motives. *Compositio Math.* 146, 561-598. [doi:10.1112/S0010437X09004448](https://doi.org/10.1112/S0010437X09004448)
- Tamagawa, A. (1995). The Tate conjecture and the semisimplicity conjecture for t-modules. *RIMS Kôkyûroku* 925, 89-94.
- Todorov, A. (2026a). *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules* [Preprint]. [Hexagon 2612.07175](https://hexagonmath.org/2612.07175). Lean formalization: [doi:10.5281/zenodo.25611998](https://doi.org/10.5281/zenodo.25611998)
- Todorov, A. (2026b). *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension* [Preprint]. [Hexagon 2612.07890](https://hexagonmath.org/2612.07890). Lean formalization: [doi:10.5281/zenodo.25637589](https://doi.org/10.5281/zenodo.25637589)
- Zywina, D. (2016). The Sato-Tate law for Drinfeld modules. *Trans. Amer. Math. Soc.* 368, 2185-2222. [doi:10.1090/tran/6577](https://doi.org/10.1090/tran/6577)

## Citation and license

The contents of this repository are released under the Apache License 2.0 (see
[`LICENSE`](LICENSE)). Citation metadata is in [`CITATION.cff`](CITATION.cff).
