module

public import DrinfeldZilberPinkCurves.Proofs.Pos
public import DrinfeldZilberPinkCurves.Proofs.PosAll

@[expose] public section

/-!
# Positivity and optimal points outside the anomalous locus

Corollary 4.3 (positivity for every irreducible subvariety of positive dimension) and Corollary 4.4
(bounded height off the anomalous locus, and finiteness of the optimal points outside the anomalous
locus) of the paper. These results are proved here but are not part of the Comparator check, which
covers Theorem 1.1 and Corollary 1.2 (`DrinfeldZilberPinkCurves/Main.lean`).
-/

set_option autoImplicit false

universe v w z

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- **Corollary 4.3.** Let `G'` be a normalized product with maximal orders. Then `Pos(X, s)` holds
for every irreducible `X ⊆ G'` over `k̄` of positive dimension and every `s ≥ 0`. -/
theorem posall (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ varDim X)
    (s : ℕ) : Pos G X s :=
  posall_of_deps ZilberPinkCurves.Pos.pos_proof G hP hT hG hmax X hX hd s

/-- **Corollary 4.4(a).** For every `s`, the points `x ∈ X(k̄) ∖ X^{an,s}` with `codim ⟨x⟩ ≥ s`
have bounded canonical height. -/
theorem offan_a (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (s : ℕ) : ∃ B : ℝ, ∀ x ∈ X \ anLocus G Kb s X, specialDim G Kb {x} + s ≤ G.n →
      hhat G x ≤ B :=
  offan_a_of_deps (posall_of_deps ZilberPinkCurves.Pos.pos_proof) G hP hT hSiu hG hmax X hX s

/-- **Corollary 4.4(b).** Only finitely many optimal points `x` of `X` lie outside
`X^{an, codim ⟨x⟩}`. -/
theorem offan_b {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) :
    {x | x ∈ optimalPoints G Kb X ∧ x ∉ anLocus G Kb (G.n - specialDim G Kb {x}) X}.Finite :=
  offan_b_of_deps (posall_of_deps ZilberPinkCurves.Pos.pos_proof) G hP hT hSiu hPR hBG hBK hG hmax X hX

end

end ZilberPinkCurves
