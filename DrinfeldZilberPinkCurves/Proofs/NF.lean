module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `thm:nf` (leaf W-NF of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Theorem 3.5 (`thm:nf`), first proof in Section 9. Target:
`nf_finite_of_deps (hrel : NfrelStmt Fq Kb) (hbd : BdStmt Fq Kb) (hfin : BdfinStmt Fq Kb) :
NfFiniteStmt Fq Kb`.

## Route

If `j ≤ 1` there are no optimal points (`nfrel`). If `j ≥ 2`, choose a good field `K` over which
`Cv` and `γ` are defined (`ZilberPinkLowDim.Sec9Wiring.exists_goodField_defined`), let `D` be the
degree bound of `thm:bd`, and apply `thm:bdfin` with `D₀ = D`. `CrossHyp G` supplies the
hypothesis `ℓ ≤ 1 ∨ H_ZywinaNorm` of `bdfin`.
-/

universe v w z

namespace ZilberPinkCurves.NF

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `CrossHyp G` gives the Zywina-norm alternative of `thm:bdfin`. -/
theorem zywinaNorm_of_crossHyp {G : ProdModule Fq Kb} (h : CrossHyp Fq Kb G) :
    G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb :=
  h.imp id And.left

/-- **`thm:nf`** from `nfrel`, `bd` and `bdfin`. -/
theorem nf_finite_of_deps (hrel : NfrelStmt Fq Kb) (hbd : BdStmt.{v, w, z} Fq Kb)
    (hfin : BdfinStmt Fq Kb) : NfFiniteStmt.{v, w, z} Fq Kb := by
  classical
  intro G Ki _ _ _ _ _ _ hP hT hSiu hPR hBG hBK hZO hZS hcross qQ γ Cv hnf
  by_cases hj : jDim G qQ ≤ 1
  · rw [(hrel G hP hT qQ γ Cv hnf).2.1 hj]; exact Set.finite_empty
  replace hj : 2 ≤ jDim G qQ := by omega
  obtain ⟨hG, hmax, hC, hd, -⟩ := id hnf
  obtain ⟨K, hK, hCK, hγK⟩ :=
    ZilberPinkLowDim.Sec9Wiring.exists_goodField_defined G Cv hC.1 {γ}
  obtain ⟨D, hD⟩ := hbd G (Ki := Ki) hP hT hSiu hPR hBG hBK hZO hZS hcross qQ γ Cv
    hnf hj K hK hCK (hγK γ (Finset.mem_singleton_self _))
  refine (hfin G hP hT hZO hZS (zywinaNorm_of_crossHyp hcross) hG hmax K hK Cv hC hd hCK D).subset ?_
  intro x hx
  exact ⟨hx, hD x hx⟩

end ZilberPinkCurves.NF
