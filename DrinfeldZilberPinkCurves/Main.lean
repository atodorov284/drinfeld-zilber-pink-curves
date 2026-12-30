module

public import DrinfeldZilberPinkCurves.Spec
public import DrinfeldZilberPinkCurves.Proofs.HeadlineFinal

@[expose] public section

/-!
# Main theorems

Theorem 1.1 and Corollary 1.2 of the paper, proved from the development. `CurvesChallenge.lean`
states them with `sorry`, and Comparator checks that this file proves exactly those statements.
-/

set_option autoImplicit false

universe u v w

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Main

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **Theorem 1.1.** "Let `G` be a product of Drinfeld `A`-modules of generic characteristic with
coefficients in `k̄`, let `Ω ⊇ k̄` be an algebraically closed field, and let `C ⊆ G_Ω` be an
irreducible curve. Then for every special subvariety `Q ⊇ C`, the curve `C` has only finitely many
maximal atypical subvarieties in `Q`." For products with one isogeny class `CrossHyp` holds
trivially. -/
theorem main (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (G : ProdModule Fq Kb) (hcross : CrossHyp Fq Kb G)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (Cv : Set (Fin G.n → C))
    (hC : IsIrred Cv) (hd : varDim Cv = 1) (Q : Set (Fin G.n → C)) (hQ : IsSpecialVar G C Q)
    (hCQ : Cv ⊆ Q) : {W | IsMaxAtypical G C Q Cv W}.Finite :=
  HeadlineFinal.main_proof hP hT hPv hTv hSiu hPR hBG hBK hZO hZS G hcross C Cv hC hd Q hQ hCQ

/-- **Corollary 1.2.** "Let `Ω ⊇ k` be algebraically closed and `C ⊆ 𝔾_a^n` an irreducible curve
over `Ω` on which no nonzero linear form vanishes identically. Then only finitely many points of `C`
are zeros of two linear forms that are linearly independent over `A`." The linear forms are
`carlitzForm a` for `a ∈ A^n`, and `Ω` is a `k̄`-algebra. -/
theorem cor_bm (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (n : ℕ)
    (Cv : Set (Fin n → C)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hnv : ∀ a : Fin n → Polynomial Fq, a ≠ 0 → ¬ ∀ x ∈ Cv, carlitzForm (Kb := Kb) a x = 0) :
    {x | x ∈ Cv ∧ ∃ a b : Fin n → Polynomial Fq, LinearIndependent (Polynomial Fq) ![a, b] ∧
      carlitzForm (Kb := Kb) a x = 0 ∧ carlitzForm (Kb := Kb) b x = 0}.Finite :=
  HeadlineFinal.cor_bm_proof hP hT hPv hTv hSiu hPR hBG hBK hZO hZS C n Cv hC hd hnv

end Main

end

end ZilberPinkCurves
