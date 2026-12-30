module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneqB
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosN1

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Positivity of the generic degree of a map onto a variety of the same dimension

Helper of leaf D-RIGID (`prop:rigid`, case `B = C' × C'`): for irreducible `X` and polynomials `f`
with `dim closure f(X) = dim X`, the extension `k̄(X) / k̄(f)` is finite, so `deg(f|_X) > 0`.
Route: transcendence degrees (`trdeg_add_eq`), as in `Sec5PosN1.genDeg_projP_pos`.
-/

universe v

namespace ZilberPinkCurves.RigidGenDeg

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5
  ZilberPinkLowDim.Sec5.TwoIneqB MvPolynomial

noncomputable section

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

/-- `trdeg k̄(X) = dim X` (from the proof of `Sec5PosN1.genDeg_projP_pos`). -/
theorem trdeg_funField {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (vanishingIdeal Kb X).IsPrime] :
    Algebra.trdeg Kb (funField X) = (vdim X : Cardinal) := by
  have hfin : Algebra.trdeg Kb (coordRing X) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing X)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing X) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing X) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing X) e).2 hcard
  have hv : vdim X = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  have h := trdeg_add_eq (R := Kb) (S := coordRing X) (A := funField X)
  have : Algebra.IsAlgebraic (coordRing X) (funField X) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (coordRing X))
  rw [trdeg_eq_zero (R := coordRing X) (A := funField X), add_zero] at h
  rw [← h, hcard, hv]

/-- **`deg(f|_X) > 0` when `dim closure f(X) = dim X`.** -/
theorem genDeg_pos_of_vdim {N N' : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (f : Fin N' → MvPolynomial (Fin N) Kb) (hdim : vdim (imgVar X f) = vdim X) :
    0 < genDeg X f := by
  classical
  have : Fact (vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  have : Fact (vanishingIdeal Kb (imgVar X f)).IsPrime := ⟨isPrime_imgVar X f⟩
  unfold genDeg
  rw [dif_pos hX.2]
  set L := IntermediateField.adjoin Kb (Set.range fun i => toFun X (f i)) with hLdef
  -- `trdeg L = dim X`
  let e1 : funField (imgVar X f) ≃ₐ[Kb] (funFieldMap X f).fieldRange :=
    AlgEquiv.ofInjectiveField (funFieldMap X f)
  let e2 : (funFieldMap X f).fieldRange ≃ₐ[Kb] L :=
    IntermediateField.equivOfEq (fieldRange_funFieldMap X f)
  have htrL : Algebra.trdeg Kb L = (vdim X : Cardinal) := by
    rw [← (e1.trans e2).trdeg_eq, trdeg_funField, hdim]
  have htrX := trdeg_funField X
  have : FaithfulSMul Kb L := (faithfulSMul_iff_algebraMap_injective Kb L).2
    (algebraMap Kb L).injective
  have : FaithfulSMul L (funField X) := (faithfulSMul_iff_algebraMap_injective L _).2
    (algebraMap L (funField X)).injective
  have hadd := trdeg_add_eq (R := Kb) (S := L) (A := funField X)
  rw [htrL, htrX] at hadd
  have ht0 : Algebra.trdeg L (funField X) = 0 := by
    have hle : Algebra.trdeg L (funField X) ≤ (vdim X : Cardinal) := by
      rw [← hadd]; exact le_add_self
    obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)
    rw [ht] at hadd ⊢
    norm_cast at hadd ⊢
    omega
  have halg : Algebra.IsAlgebraic L (funField X) := (trdeg_eq_zero_iff).1 ht0
  set c : Fin N → funField X := fun i => toFun X (MvPolynomial.X i) with hcdef
  have hmk : ∀ q : MvPolynomial (Fin N) Kb, toFun X q = aeval c q := by
    intro q
    have hφ : aeval c = (IsScalarTower.toAlgHom Kb (coordRing X) (funField X)).comp
        (Ideal.Quotient.mkₐ Kb (vanishingIdeal Kb X)) := MvPolynomial.algHom_ext fun i => by
      rw [aeval_X]; rfl
    rw [hφ]
    rfl
  have htop : IntermediateField.adjoin L (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := coordRing X) z
    have hmem : ∀ q : MvPolynomial (Fin N) Kb,
        toFun X q ∈ IntermediateField.adjoin L (Set.range c) := by
      intro q
      rw [hmk]
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C, IsScalarTower.algebraMap_apply Kb L (funField X)]
        exact IntermediateField.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, aeval_X]
        exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem qa) (hmem qb)
  have : FiniteDimensional L (IntermediateField.adjoin L (Set.range c)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => (halg.isAlgebraic z).isIntegral
  have : FiniteDimensional L (funField X) := by
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := L) (E := funField X)).toLinearEquiv.finiteDimensional
  exact Module.finrank_pos

end

end ZilberPinkCurves.RigidGenDeg
