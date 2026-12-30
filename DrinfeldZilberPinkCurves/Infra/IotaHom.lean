module

public import DrinfeldZilberPinkCurves.Proofs.PosOpenmap
public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneq
public import DrinfeldZilberPinkCurves.Infra.Hnorm

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

/-!
# `ι : E_{λ,∞} → C_∞` is an isometric ring embedding (leaf D-QUOT)

From `PosOpenmap.norm_iotaE_sub_le` (`ι` extends the isometry `E_λ → C_∞`) and the density of
`E_λ` in `E_{λ,∞}`.
-/

universe v w z

namespace ZilberPinkCurves.IotaHom

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

theorem iotaE_coeE (lam : Fin G.cd.ℓ) (x : G.E lam) :
    iotaE G Ki lam (coeE G x) = algebraMap Kb Ki (x : Kb) := by
  have h := PosOpenmap.norm_iotaE_sub_le G (Ki := Ki) lam (coeE G x) x
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

theorem continuous_iotaE (lam : Fin G.cd.ℓ) : Continuous (iotaE G Ki lam) := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hiso : Isometry (fun y : Einf G lam => AbsoluteValue.Completion.toCompletion y) :=
    Isometry.of_dist_eq fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, AbsoluteValue.Completion.norm_toCompletion]
  exact UniformSpace.Completion.continuous_extension.comp hiso.continuous

theorem iotaE_add (lam : Fin G.cd.ℓ) (a b : Einf G lam) :
    iotaE G Ki lam (a + b) = iotaE G Ki lam a + iotaE G Ki lam b := by
  refine (denseRange_coeE G lam).induction_on₂
    (p := fun a b => iotaE G Ki lam (a + b) = iotaE G Ki lam a + iotaE G Ki lam b)
    (isClosed_eq ((continuous_iotaE G lam).comp (continuous_fst.add continuous_snd))
      (((continuous_iotaE G lam).comp continuous_fst).add ((continuous_iotaE G lam).comp
        continuous_snd))) (fun x y => ?_) a b
  rw [← Hnorm.coeE_add' G x y, iotaE_coeE, iotaE_coeE, iotaE_coeE, IntermediateField.coe_add, map_add]

theorem iotaE_mul (lam : Fin G.cd.ℓ) (a b : Einf G lam) :
    iotaE G Ki lam (a * b) = iotaE G Ki lam a * iotaE G Ki lam b := by
  refine (denseRange_coeE G lam).induction_on₂
    (p := fun a b => iotaE G Ki lam (a * b) = iotaE G Ki lam a * iotaE G Ki lam b)
    (isClosed_eq ((continuous_iotaE G lam).comp (continuous_fst.mul continuous_snd))
      (((continuous_iotaE G lam).comp continuous_fst).mul ((continuous_iotaE G lam).comp
        continuous_snd))) (fun x y => ?_) a b
  rw [← Hnorm.coeE_mul' G x y, iotaE_coeE, iotaE_coeE, iotaE_coeE, IntermediateField.coe_mul, map_mul]

theorem iotaE_one (lam : Fin G.cd.ℓ) : iotaE G Ki lam 1 = 1 := by
  rw [← map_one (coeEHom G lam)]
  show iotaE G Ki lam (coeE G 1) = 1
  rw [iotaE_coeE, IntermediateField.coe_one, map_one]

theorem iotaE_zero (lam : Fin G.cd.ℓ) : iotaE G Ki lam 0 = 0 := by
  have h := iotaE_add G (Ki := Ki) lam 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- `ι` as a ring homomorphism. -/
def iotaHom (lam : Fin G.cd.ℓ) : Einf G lam →+* Ki where
  toFun := iotaE G Ki lam
  map_one' := iotaE_one G lam
  map_mul' := iotaE_mul G lam
  map_zero' := iotaE_zero G lam
  map_add' := iotaE_add G lam

theorem iotaE_injective (lam : Fin G.cd.ℓ) : Function.Injective (iotaE G Ki lam) :=
  (iotaHom G (Ki := Ki) lam).injective

end

end ZilberPinkCurves.IotaHom
