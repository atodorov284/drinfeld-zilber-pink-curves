module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Infra.EndFieldDvd
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.UltraASReps
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Supporting
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `carlitz_power` (leaf C-CARLITZ)

The `n`-th power of the Carlitz module is a normalized product with maximal orders. Route:
`[E : k]` divides the rank `1`, so `E_𝒞 = k` (`finrank_endField_dvd`); `A` is integrally closed
in `k`; `a(θ)` is an endomorphism differential (`endDiffs_aeval`). The normalization data is
`trivNormData` (`m = 1`), the class data has one class (none for `n = 0`) with `iso = id`.
-/

universe u v w

namespace ZilberPinkCurves.Carlitz

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The two `carlitz` definitions agree. -/
theorem carlitz_eq : (ZilberPinkCurves.carlitz Fq Kb) = WeakZilberPink.Supporting.carlitz Fq Kb := rfl

theorem endField_carlitz_bot : endField (ZilberPinkCurves.carlitz Fq Kb) = ⊥ := by
  have h := ZilberPinkLowDim.Infra.EndFieldDvd.finrank_endField_dvd
    (ZilberPinkCurves.carlitz Fq Kb) rfl
  have h1 : Module.finrank (RatFunc Fq) (endField (ZilberPinkCurves.carlitz Fq Kb)) = 1 :=
    Nat.dvd_one.mp h
  exact IntermediateField.finrank_eq_one_iff.mp h1

theorem isMaxOrder_carlitz : IsMaxOrder (ZilberPinkCurves.carlitz Fq Kb) := by
  intro x hx hint
  rw [endField_carlitz_bot, IntermediateField.mem_bot] at hx
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨p, hpm, hp⟩ := hint
  have hf : IsIntegral (Polynomial Fq) f := by
    refine ⟨p, hpm, ?_⟩
    apply (algebraMap (RatFunc Fq) Kb).injective
    rw [map_zero, ← hp, Polynomial.hom_eval₂]
    rfl
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hf
  rw [← ha]
  exact endDiffs_aeval (φ := ZilberPinkCurves.carlitz Fq Kb) rfl a

variable (Fq Kb) in
/-- The product `𝒞^n` with `ℓ` classes, `ℓ ≤ 1`, given the class map. -/
def carlitzProd (n ℓ : ℕ) (cls : Fin n → Fin ℓ) (hcls : Function.Surjective cls)
    (hℓ : ∀ l l' : Fin ℓ, l = l') : ProdModule Fq Kb where
  n := n
  φ := fun _ => ZilberPinkCurves.carlitz Fq Kb
  s_eq := fun _ => rfl
  N := fun _ => trivNormData (ZilberPinkCurves.carlitz Fq Kb) rfl
    WeakZilberPink.Supporting.one_eq_finInsepDegree_carlitz
  cd :=
    { ℓ := ℓ
      cls := cls
      cls_surj := hcls
      ψ := fun _ => ZilberPinkCurves.carlitz Fq Kb
      ψ_s := fun _ => rfl
      iso := fun _ => addIdG
      iso_morph := fun _ => (isMorphG_id (ZilberPinkCurves.carlitz Fq Kb) rfl).1
      iso_ne := fun _ => (isMorphG_id (ZilberPinkCurves.carlitz Fq Kb) rfl).2
      sep := fun l l' h => absurd (hℓ l l') h }

/-- **`carlitz_power`.** -/
theorem carlitz_power_proof : CarlitzPowerStmt Fq Kb := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨carlitzProd Fq Kb 0 0 (fun i => i.elim0) (fun l => l.elim0) (fun l => l.elim0),
      rfl, fun _ => rfl, Nat.zero_le _, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun lam => lam.elim0⟩
  · refine ⟨carlitzProd Fq Kb n 1 (fun _ => 0) (fun l => ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩)
      (fun l l' => Subsingleton.elim _ _), rfl, fun _ => rfl, le_refl _,
      ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => isMaxOrder_carlitz⟩

end

end ZilberPinkCurves.Carlitz
