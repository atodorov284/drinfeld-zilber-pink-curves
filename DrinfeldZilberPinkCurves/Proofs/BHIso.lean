module

public import DrinfeldZilberPinkLowDim.Infra.Sec5AbsE
public import DrinfeldZilberPinkLowDim.Unified.Consequences.CarlitzPeriodEmbed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The norm of `C_∞` on `E_λ` is `absE`

`norm_algebraMap_eq_absE_proof`: for `x ∈ E_λ`, `‖x‖_{C_∞} = absE(x)`. Both equal
`|a_0|^{1/d}`, where `X^d + ⋯ + a_0` is the minimal polynomial `P` of `x` over `k`: `P` stays
irreducible over `k_∞` (unique place above `∞`, `Sec5.minpoly_map_kinf_irreducible`), so it is the
minimal polynomial of `x` over `k_∞` both in `C_∞` (through the isometric embedding
`k_∞ → C_∞`, `DenisAxSchanuel.exists_kinfEmb`) and in an algebraic closure of `k_∞`, and the
spectral norm is `|a_0|^{1/d}` (Mathlib `spectralNorm_eq_norm_coeff_zero_rpow`,
`NormedAlgebra.norm_eq_spectralNorm`); `absE` is this spectral norm (`Sec5.absE_eq_spectralNorm`).
-/

universe u v w

namespace ZilberPinkCurves.BHIso

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5
open scoped IntermediateField

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- An irreducible monic polynomial is the minimal polynomial of each of its roots. -/
theorem minpoly_eq_of_root {K L : Type*} [Field K] [Field L] [Algebra K L] (P : Polynomial K)
    (hP : Irreducible P) (hm : P.Monic) (y : L) (hy : Polynomial.aeval y P = 0) :
    minpoly K y = P :=
  (minpoly.eq_of_irreducible_of_monic hP hy hm).symm

variable {Ki : Type u} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki]
  [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **`‖x‖_{C_∞} = absE(x)` on the endomorphism field.** -/
theorem norm_algebraMap_eq_absE_proof (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)
    [FiniteDimensional (RatFunc Fq) (endField ψ)] (x : Kb) (hx : x ∈ endField ψ) :
    ‖algebraMap Kb Ki x‖ = absE (endField ψ) x := by
  classical
  set E := endField ψ
  set xE : E := ⟨x, hx⟩
  set P := minpoly (RatFunc Fq) xE with hPdef
  have hint : IsIntegral (RatFunc Fq) xE := Algebra.IsIntegral.isIntegral xE
  have hPm : P.Monic := minpoly.monic hint
  set PK := P.map (algebraMap (RatFunc Fq) (KInfN Fq)) with hPK
  have hirr : Irreducible PK := minpoly_map_kinf_irreducible ψ hs xE
  have hPKm : PK.Monic := hPm.map _
  have hdeg : PK.natDegree = P.natDegree := hPm.natDegree_map _
  -- the `absE` side
  have habs : absE E x = ‖PK.coeff 0‖ ^ (1 / (PK.natDegree : ℝ)) := by
    have h1 := absE_eq_spectralNorm E xE hirr
    have hmin : minpoly (KInfN Fq) (sigmaInf E xE) = PK := by
      refine minpoly_eq_of_root PK hirr hPKm _ ?_
      rw [hPK, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval,
        map_zero]
    rw [show x = (xE : Kb) from rfl, h1,
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (KInfN Fq) _, hmin]
  -- the `C_∞` side
  obtain ⟨j, -, hjk, hjn, -⟩ := exists_kinfEmb Fq Ki
  letI : Algebra (KInfN Fq) Ki := j.toAlgebra
  have hj : ∀ a : KInfN Fq, algebraMap (KInfN Fq) Ki a = j a := fun _ => rfl
  haveI : NormedAlgebra (KInfN Fq) Ki :=
    { norm_smul_le := fun a y => by
        rw [Algebra.smul_def, norm_mul, hj, hjn] }
  set xK := algebraMap Kb Ki x
  have hcomp : ∀ c : RatFunc Fq, algebraMap (KInfN Fq) Ki (algebraMap (RatFunc Fq) (KInfN Fq) c) =
      algebraMap Kb Ki (algebraMap (RatFunc Fq) Kb c) := fun c => by
    rw [hj, ← IsScalarTower.algebraMap_apply]
    exact hjk c
  have hroot : Polynomial.aeval xK PK = 0 := by
    have : Polynomial.aeval xK PK = Polynomial.eval₂ (algebraMap Kb Ki) (algebraMap Kb Ki x)
        (P.map (algebraMap (RatFunc Fq) Kb)) := by
      rw [hPK, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map]
      congr 1
      ext c
      exact hcomp c
    rw [this, Polynomial.eval₂_hom, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h0 : Polynomial.aeval x P = 0 := by
      rw [show x = algebraMap E Kb xE from rfl, Polynomial.aeval_algebraMap_apply, minpoly.aeval,
        map_zero]
    rw [h0, map_zero]
  have hxint : IsIntegral (KInfN Fq) xK := ⟨PK, hPKm, hroot⟩
  set L := (KInfN Fq)⟮xK⟯
  haveI : FiniteDimensional (KInfN Fq) L := IntermediateField.adjoin.finiteDimensional hxint
  haveI : Algebra.IsAlgebraic (KInfN Fq) L := Algebra.IsAlgebraic.of_finite (KInfN Fq) L
  set xL : L := IntermediateField.AdjoinSimple.gen (KInfN Fq) xK
  have hnorm : ‖xK‖ = ‖xL‖ := rfl
  have hminL : minpoly (KInfN Fq) xL = PK := by
    refine minpoly_eq_of_root PK hirr hPKm _ ?_
    have key : (IntermediateField.val L) (Polynomial.aeval xL PK) =
        Polynomial.aeval ((IntermediateField.val L) xL) PK :=
      (Polynomial.aeval_algHom_apply (IntermediateField.val L) xL PK).symm
    have hval : (IntermediateField.val L) xL = xK := IntermediateField.AdjoinSimple.coe_gen (KInfN Fq) xK
    rw [hval, hroot] at key
    exact Subtype.ext key
  let f : AbsoluteValue L ℝ :=
    { toFun := fun y => ‖(y : Ki)‖
      map_mul' := fun a b => by simp [norm_mul]
      nonneg' := fun _ => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : Ki) (b : Ki) }
  have hf : ∀ a : KInfN Fq, f (algebraMap (KInfN Fq) L a) = ‖a‖ := fun a => by
    show ‖algebraMap (KInfN Fq) Ki a‖ = ‖a‖
    rw [hj, hjn]
  have hfx : ‖xL‖ = f xL := rfl
  rw [hnorm, hfx, spectralNorm_unique_field_norm_ext hf xL,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (KInfN Fq) _, hminL, habs]

end

end ZilberPinkCurves.BHIso
