module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.GaloisBase
public import DrinfeldZilberPinkLowDim.Proofs.ZL16

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Shared data of `thm:bdfin`, case "all generators small"

`SmallData` (output of `BdFin.exists_small_subseq`, input of `BdFinEndgame.small_endgame_proof`) and
`northcott_hhat`, moved here from `Proofs/BdFin.lean` (authors `kepler-bdfin`) by `galois-endgame`
so that `Proofs/BdFinEndgame.lean` can use them without an import cycle. Names and namespace are
unchanged.
-/

universe v w

namespace ZilberPinkCurves.BdFin

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  Filter
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Small reduced bases along a sequence** (output of the dichotomy of the proof of `thm:bdfin`,
case "all generators small"). For each block `λ`: elements `w_{λ,l,n} ∈ K(x_n)`, `l < t_λ`,
`B_λ`-independent modulo torsion, such that `ψ_{λ,a₀}(x_{i,n}) ≡ ∑_l ψ_{λ,b_l}(w_{λ,l,n})` modulo
torsion with `|b_l|^{r_λ} ĥ(w_{λ,l,n}) ≤ C' ĥ(x_n)`, and `ĥ(w_{λ,l,n}) = o(ĥ(x_n))`. -/
structure SmallData (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (x : ℕ → Fin G.n → Kb) where
  a₀ : Fin G.cd.ℓ → Polynomial Fq
  ha₀ : ∀ lam, a₀ lam ≠ 0
  C' : Fin G.cd.ℓ → ℝ
  t : Fin G.cd.ℓ → ℕ
  w : ∀ lam, Fin (t lam) → ℕ → Kb
  mem : ∀ lam l n, w lam l n ∈ IntermediateField.adjoin K (Set.range (x n))
  repr : ∀ lam (i : G.Idx lam) n, ∃ b : Fin (t lam) → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) ∧
    IsTorsionPt (C := Kb) (G.cd.ψ lam)
      (psiAct (G.cd.ψ lam) (a₀ lam) (x n i.1) - ∑ l, psiEnd G lam (b l) (w lam l n)) ∧
    ∀ l, absE (G.E lam) (b l) ^ (G.cd.ψ lam).r * hhatBlock G lam (w lam l n) ≤
      C' lam * hhat G (x n)
  indep : ∀ lam n (b : Fin (t lam) → Kb), (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
    IsTorsionPt (C := Kb) (G.cd.ψ lam) (∑ l, psiEnd G lam (b l) (w lam l n)) → b = 0
  small : ∀ lam l, Tendsto (fun n => hhatBlock G lam (w lam l n) / hhat G (x n)) atTop (𝓝 0)

/-- **Northcott** for the canonical height: along an injective sequence of points of bounded degree
over a finite extension `K` of `k`, `ĥ(x_n) → ∞`. Route: `ĥ ≥ h - c_G` and Northcott for the Weil
height (`ZilberPink.Infra` Northcott, `finite_absLogHeight_finrank_le`). -/
theorem northcott_hhat (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (D₀ : ℕ)
    (x : ℕ → Fin G.n → Kb) (hinj : Function.Injective x) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀) :
    Tendsto (fun n => hhat G (x n)) atTop atTop := by
  classical
  haveI := hK.1
  obtain ⟨C, hC⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G.φ
  rw [Filter.tendsto_atTop]
  intro B
  set F := {z : Kb | IsAlgebraic (RatFunc Fq) z ∧
    (minpoly (RatFunc Fq) z).natDegree ≤ Module.finrank (RatFunc Fq) K * D₀ ∧
    ZilberPink.Infra.FFHeight.stdHeight Fq Kb z ≤ B + C}
  have hF : F.Finite := ZL16.finite_stdHeight_le _ _
  have hT : (Set.pi Set.univ fun _ : Fin G.n => F).Finite := Set.Finite.pi fun _ => hF
  have hbad : {n | ¬ B ≤ hhat G (x n)}.Finite := by
    refine (hT.preimage hinj.injOn).subset ?_
    intro n hn
    simp only [Set.mem_setOf_eq, not_le] at hn
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    have hz : x n i ∈ IntermediateField.adjoin K (Set.range (x n)) :=
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have halg : IsAlgebraic (RatFunc Fq) (x n i) := Algebra.IsAlgebraic.isAlgebraic _
    refine ⟨halg, ?_, ?_⟩
    · have h1 := degK_le_of_mem_adjoin K (x n) (x n i) hz
      rw [degK, IntermediateField.adjoin.finrank halg.isIntegral] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (hdeg n))
    · have h1 := hC (x n)
      have hsum : ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n i) ≤
          ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n j) :=
        Finset.single_le_sum (f := fun j => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n j))
          (fun j _ => ZilberPink.Infra.FFHeight.stdHeight_nonneg (x n j)) (Finset.mem_univ i)
      have : hhat G (x n) = ZilberPink.Infra.FFHeight.canHeightProd G.φ (x n) := rfl
      rw [abs_le] at h1
      linarith [h1.1]
  rw [← Nat.cofinite_eq_atTop]
  exact hbad.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

end

end ZilberPinkCurves.BdFin
