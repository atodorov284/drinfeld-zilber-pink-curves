module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Proofs.HomKt
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Intertwiner

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `lem:crossblock` (release manuscript, Lemma 6.3)

`crossblock_proof : CrossblockStmt Fq Kb`: if `i, j` lie in different blocks and
`R ∈ K^perf((τ_0^{-1}))` intertwines `ρ_j(σ)` and `ρ_i(σ)` for every `σ ∈ W''` of Weil degree `0`,
then `R = 0`.

Route.
* `ℓ ≤ 1`: `Fin ℓ` is a subsingleton, so `cls i = cls j`, contradiction.
* Otherwise `CrossHyp` gives `H_ZywinaNorm ∧ H_ZywinaTateInfKt`. If `R ≠ 0`, [LD, Lemma 9.3]
  (`Sec9Intertwiner.intertwiner_proof`, with `F = k̄`) gives `r_i = r_j` and `R Φ_j = Φ_i R`.
  `H_ZywinaTateInfKt` with `ψ = ψ_i`, `ψ' = ψ_j` then gives `R = 0`, its `K(t)` premise being
  `lem:homkt` (`HomKt.homkt_proof`, proved over all of `k̄[t]`).

Author: `bessel-opus` (2026-12-30).
-/

namespace ZilberPinkCurves.CrossBlock

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open ZilberPinkLowDim.Sec9Draft

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (Kb : Type*) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem crossblock_proof : CrossblockStmt Fq Kb := by
  intro p _ _ _ w G hZO hcross hq hG hmax K hK Zc hZc K'' hKK hK'' i j hij R hRK hcomm
  rcases hcross with hl | ⟨hZN, hTI⟩
  · exfalso
    have : Subsingleton (Fin G.cd.ℓ) := by
      rw [Fin.subsingleton_iff_le_one]; exact hl
    exact hij (Subsingleton.elim _ _)
  by_contra hR
  obtain ⟨hr, hRΦ⟩ := Sec9Intertwiner.intertwiner_proof (p := p) (w := w) ⟨hZO, hZN⟩ hq G hG hmax K hK
    Zc hZc K'' hKK hK'' Kb i j R hR hcomm
  refine hR (hTI p w hq (G.cd.ψ (G.cd.cls i)) (G.cd.ψ (G.cd.cls j)) (G.cd.ψ_s _) (G.cd.ψ_s _) hr K
    hK.1 (fun k => hK.2.1 _ k) (fun k => hK.2.1 _ k) ?_ R hRK ?_)
  · intro F₀ g hg _ _ heq
    exact HomKt.homkt_proof Fq Kb p w G hq hG i j hij hr _ rfl F₀ g hg heq
  · exact hRΦ.symm

end ZilberPinkCurves.CrossBlock
