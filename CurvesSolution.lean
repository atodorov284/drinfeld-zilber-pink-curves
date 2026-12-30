module

public import DrinfeldZilberPinkCurves

@[expose] public section

/-!
# Solution

Imports the full development, which proves the theorems listed in `comparator.json`: Theorem 1.1
(`ZilberPinkCurves.main`) and Corollary 1.2 (`ZilberPinkCurves.cor_bm`). Comparator checks that
these are exactly the statements in `CurvesChallenge.lean` and that they use only the permitted
axioms.
-/
