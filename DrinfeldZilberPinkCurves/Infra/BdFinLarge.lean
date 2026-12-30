module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.BdFinQuot
public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Helpers for the large-generator case of `thm:bdfin`

* `image_special`, `preimage_special`: for the quotient map `f_N : G → G_J` of a normalized
  product by `H_R` (`BdFinQuot.quotient_map_cls`), images of special subvarieties `t + H_{R'}` with
  `H_R ⊆ H_{R'}` lie in special subvarieties of dimension `≤ dim H_{R'} - dim H_R`, and irreducible
  subsets of preimages of `t₁ + H_{R₁}` lie in special subvarieties of dimension
  `≤ dim H_{R₁} + dim H_R` (adapted from `ZilberPinkLowDim.Proofs.Projection.quotient_map`, without
  the normalization `π`).
* `finite_of_closed_of_ssubset_curve`: a closed proper subset of an irreducible curve is finite.
* `varDim_closure_image_le`: `dim closure f(Y) ≤ dim Y`.
* `exists_goodField_coeffs`: adjoining finitely many coefficients keeps a field good.
-/

universe v w

namespace ZilberPinkCurves.BdFinLarge

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  MvPolynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- Images of special subvarieties under the quotient map. -/
theorem image_special (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) {G GJ : ProdModule Fq Kb}
    (hG : IsNormalized G) (hGJ : IsNormalized GJ) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb)
    (hlin : IsALinear G GJ Kb f) (hsurj : Function.Surjective (polyMap f Kb)) (R : G.RelSys)
    (hd1 : ∀ R' : G.RelSys, R.specialSet Kb ⊆ R'.specialSet Kb →
        varDim (polyMap f Kb '' R'.specialSet Kb) + (R.dim : WithBot ℕ∞) ≤
          varDim (R'.specialSet Kb))
    (t : Fin G.n → Kb) (R' : G.RelSys) (ht : IsTorsion G Kb t)
    (hRR' : R.specialSet Kb ⊆ R'.specialSet Kb) :
    ∃ (t₁ : Fin GJ.n → Kb) (R₁ : GJ.RelSys), IsTorsion GJ Kb t₁ ∧ R₁.dim + R.dim ≤ R'.dim ∧
      polyMap f Kb '' transl t (R'.specialSet Kb) ⊆ transl t₁ (R₁.specialSet Kb) := by
  have hNmap := ZilberPinkLowDim.normalized_map_proof hP hT G GJ hG hGJ f hlin hsurj
  obtain ⟨t₁, R₁, ht₁, hR₁⟩ := hNmap.1 _ ⟨t, R', ht, rfl⟩
  refine ⟨t₁, R₁, ht₁, ?_, hR₁.le⟩
  have h1 := hd1 R' hRR'
  have himg : polyMap f Kb '' transl t (R'.specialSet Kb) =
      transl (polyMap f Kb t) (polyMap f Kb '' R'.specialSet Kb) := by
    unfold transl
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => hlin.1 _ x
  have hdim : varDim (polyMap f Kb '' R'.specialSet Kb) = (R₁.dim : WithBot ℕ∞) := by
    rw [← WeakZilberPink.varDim_transl (polyMap f Kb t), ← himg, hR₁,
      OptimalProofs.varDim_transl_specialSet GJ t₁ R₁]
  rw [hdim, AdmissibleProof.varDim_specialSet'] at h1
  exact_mod_cast h1

/-- Irreducible subsets of preimages of special subvarieties under the quotient map. -/
theorem preimage_special (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) {G GJ : ProdModule Fq Kb}
    (hG : IsNormalized G) (hGJ : IsNormalized GJ) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb)
    (hlin : IsALinear G GJ Kb f) (hsurj : Function.Surjective (polyMap f Kb)) (R : G.RelSys)
    (hd2 : ∀ (M : Set (Fin GJ.n → Kb)) (P : Set (Fin G.n → Kb)), IsIrred P →
        P ⊆ polyMap f Kb ⁻¹' M → varDim P ≤ varDim M + (R.dim : WithBot ℕ∞))
    (t₁ : Fin GJ.n → Kb) (R₁ : GJ.RelSys) (ht₁ : IsTorsion GJ Kb t₁)
    (B : Set (Fin G.n → Kb)) (hB : IsIrred B)
    (hBsub : B ⊆ polyMap f Kb ⁻¹' transl t₁ (R₁.specialSet Kb)) :
    ∃ (t : Fin G.n → Kb) (R' : G.RelSys), IsTorsion G Kb t ∧ R'.dim ≤ R₁.dim + R.dim ∧
      B ⊆ transl t (R'.specialSet Kb) := by
  have hNmap := ZilberPinkLowDim.normalized_map_proof hP hT G GJ hG hGJ f hlin hsurj
  set M := transl t₁ (R₁.specialSet Kb) with hM
  have hMcl : IsZarClosed M := Infra.isZarClosed_transl t₁ ⟨R₁.specialIdeal Kb, rfl⟩
  have hYcl : IsZarClosed (polyMap f Kb ⁻¹' M) := Proofs.Projection.isZarClosed_preimage f hMcl
  obtain ⟨Zc, hZc, hBZc⟩ := WeakZilberPink.Optimal.exists_component_superset hYcl hB hBsub
  obtain ⟨t, R', ht, hZcEq⟩ := hNmap.2 M Zc ⟨t₁, R₁, ht₁, rfl⟩ hZc
  have h2 := hd2 M Zc hZc.1 hZc.2.1
  rw [hZcEq, OptimalProofs.varDim_transl_specialSet G t R',
    OptimalProofs.varDim_transl_specialSet GJ t₁ R₁] at h2
  exact ⟨t, R', ht, by exact_mod_cast h2, hZcEq ▸ hBZc⟩

/-- `dim k[ρ]/ψ⁻¹(Q) ≤ dim k[ι]/Q` (copied from `ZilberPinkLowDim.Sec7Proofs`,
`Proofs/Sec7Branch.lean`). -/
theorem ringKrullDim_quotient_comap_le' {k : Type*} [Field k] {ι ρ : Type} [Finite ι] [Finite ρ]
    (ψ : MvPolynomial ρ k →ₐ[k] MvPolynomial ι k) (Q : Ideal (MvPolynomial ι k)) [Q.IsPrime] :
    ringKrullDim (MvPolynomial ρ k ⧸ Q.comap ψ) ≤ ringKrullDim (MvPolynomial ι k ⧸ Q) := by
  haveI : (Q.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  let φ : (MvPolynomial ρ k ⧸ Q.comap ψ) →ₐ[k] (MvPolynomial ι k ⧸ Q) :=
    Ideal.quotientMapₐ Q ψ le_rfl
  have hφ : Function.Injective φ := Ideal.quotientMap_injective
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k, TauCeti.ringKrullDim_eq_toNat_trdeg k]
  have h1 := trdeg_le_of_injective φ hφ
  have h2 := trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial ι k ⧸ Q)
  exact_mod_cast Cardinal.toNat_le_toNat h1 h2

/-- `dim closure f(Y) ≤ dim Y` for irreducible `Y`. -/
theorem varDim_closure_image_le {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb)
    {Y : Set (Fin n → Kb)} (hY : IsIrred Y) :
    varDim (zarCl (polyMap f Kb '' Y)) ≤ varDim Y := by
  haveI := hY.2
  unfold zarCl
  rw [WeakZilberPink.varDim_closure]
  unfold varDim
  rw [Proofs.Projection.polyMap_eq, WeakZilberPink.vanishingIdeal_image_polyMap]
  exact ringKrullDim_quotient_comap_le' _ _

/-- A closed subset of an irreducible curve other than the curve is finite. -/
theorem finite_of_closed_of_ssubset_curve {n : ℕ} {Cv Z : Set (Fin n → Kb)} (hC : IsIrred Cv)
    (hd : varDim Cv = 1) (hZ : IsZarClosed Z) (hZC : Z ⊆ Cv) (hne : Z ≠ Cv) : Z.Finite := by
  classical
  have hcomp := ZilberPink.Infra.setOf_isComponentOf_finite hZ
  have hpt : ∀ W ∈ {W | IsComponentOf W Z}, W.Finite := by
    intro W hW
    have hWC : W ⊂ Cv := ssubset_of_subset_of_ne (hW.2.1.trans hZC) (fun h => hne
      (Set.Subset.antisymm hZC (h ▸ hW.2.1)))
    have hlt := Infra.varDim_lt_of_ssubset hW.1 hC hWC
    obtain ⟨x, hx⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hW.1
      (by rw [hd] at hlt; exact not_le.2 hlt)
    rw [hx]; exact Set.finite_singleton x
  refine (hcomp.biUnion hpt).subset ?_
  intro z hz
  obtain ⟨W, hW, hzW⟩ := WeakZilberPink.Optimal.exists_component_superset hZ
    (WeakZilberPink.Anomalous.isIrred_singleton z) (Set.singleton_subset_iff.2 hz)
  exact Set.mem_biUnion hW (hzW rfl)

/-- Adjoining finitely many coefficients keeps a field good. -/
theorem exists_goodField_coeffs (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) {σ : Type*} (s : Finset (MvPolynomial σ Kb)) :
    ∃ K' : IntermediateField (RatFunc Fq) Kb, K ≤ K' ∧ IsGoodField G K' ∧
      ∀ p ∈ s, ∀ m, p.coeff m ∈ K' := by
  classical
  set Cf : Set Kb := ⋃ p ∈ s, (p.coeffs : Set Kb)
  have hCf : Cf.Finite := s.finite_toSet.biUnion fun p _ => p.coeffs.finite_toSet
  haveI : Finite Cf := hCf.to_subtype
  haveI : FiniteDimensional (RatFunc Fq) K := hK.1
  haveI : FiniteDimensional (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) Cf) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨K ⊔ IntermediateField.adjoin (RatFunc Fq) Cf, le_sup_left,
    ⟨inferInstance, fun lam j => le_sup_left (a := K) (hK.2.1 lam j),
      fun lam b hb j => le_sup_left (a := K) (hK.2.2 lam b hb j)⟩, fun p hp m => ?_⟩
  by_cases hm : p.coeff m = 0
  · rw [hm]; exact zero_mem _
  · apply le_sup_right (b := IntermediateField.adjoin (RatFunc Fq) Cf)
    apply IntermediateField.subset_adjoin
    exact Set.mem_biUnion hp (MvPolynomial.coeff_mem_coeffs m hm)

/-- Evaluations of polynomials over `K` at points of `K(x)` lie in `K(x)`. -/
theorem eval_mem_adjoin (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} (x : σ → Kb)
    (p : MvPolynomial σ Kb) (hp : ∀ m, p.coeff m ∈ K) :
    MvPolynomial.eval x p ∈ IntermediateField.adjoin K (Set.range x) := by
  rw [MvPolynomial.eval_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem ?_ _)
  · have : (⟨p.coeff d, hp d⟩ : K) = ⟨p.coeff d, hp d⟩ := rfl
    exact (IntermediateField.adjoin K (Set.range x)).algebraMap_mem ⟨p.coeff d, hp d⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

end

end ZilberPinkCurves.BdFinLarge
