module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Integrality over a valuation subring (for `lem:hassevar`)
-/

namespace ZilberPinkCurves.HasseVar

open Module Matrix

noncomputable section

section Int

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- `O`-algebra structure on `L` through `K`. -/
def algOL (O : ValuationSubring K) : Algebra O L :=
  ((algebraMap K L).comp (algebraMap O K)).toAlgebra

theorem isIntegral_of_minpoly_coeff (O : ValuationSubring K) (x : L) (hx : IsIntegral K x)
    (h : ∀ k, (minpoly K x).coeff k ∈ O) :
    @IsIntegral O L _ _ (algOL O) x := by
  letI := algOL (L := L) O
  haveI : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hlift : (minpoly K x) ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hx)
  refine ⟨q, hqm, ?_⟩
  have := minpoly.aeval K x
  rw [← hq, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  exact this

theorem trace_mem_of_integral (O : ValuationSubring K) [FiniteDimensional K L] (y : L)
    (hy : @IsIntegral O L _ _ (algOL O) y) : Algebra.trace K L y ∈ O := by
  letI := algOL (L := L) O
  haveI : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 := Algebra.isIntegral_trace (R := O) (L := K) (F := L) hy
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  rw [← ha]; exact a.2

theorem det_mem_subring {S : Subring K} {n : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, N i j ∈ S) : N.det ∈ S := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  refine zsmul_mem ?_ _
  exact Subring.prod_mem _ fun i _ => h _ _

theorem adj_mem_subring {S : Subring K} {n : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, N i j ∈ S) (i j : Fin n) : N.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine det_mem_subring _ fun r c => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h r c

theorem cramer_trace {n : ℕ} [FiniteDimensional K L] (B : Module.Basis (Fin n) K L) (z : L) (i : Fin n) :
    (Algebra.traceMatrix K B).det * B.repr z i =
      ∑ j, (Algebra.traceMatrix K B).adjugate i j * Algebra.trace K L (z * B j) := by
  set G := Algebra.traceMatrix K B with hG
  have hsym : ∀ i j, G i j = G j i := fun i j => by
    simp only [hG, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
  have hτ : ∀ j, Algebra.trace K L (z * B j) = ∑ i, G j i * B.repr z i := by
    intro j
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, hsym j i]
    simp only [hG, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    ring
  have h1 : (G.adjugate * G) *ᵥ (fun i => B.repr z i) = G.det • (fun i => B.repr z i) := by
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  rw [← Matrix.mulVec_mulVec] at h2
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hτ j]

end Int

end

end ZilberPinkCurves.HasseVar
