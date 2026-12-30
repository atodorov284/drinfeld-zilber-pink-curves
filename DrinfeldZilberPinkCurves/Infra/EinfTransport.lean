module

public import DrinfeldZilberPinkCurves.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Transport of `E_{λ,∞}` between products with the same representative (leaf D-QUOT)

`Einf G l`, `coeE`, `thetaCoeff` and `iotaE` depend on `(G, l)` only through the representative
`G.cd.ψ l` (and a proof). For two products `G, G'` with `G'.cd.ψ l' = G.cd.ψ l` (for instance a
quotient module `quotModule G s`, whose classes are re-enumerated), this file gives a ring
isomorphism `Einf G' l' ≃+* Einf G l` compatible with all of them (`einf_transport`).
-/

universe v w

namespace ZilberPinkCurves.EinfTransport

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- The ultrametric inequality for `absE` on `E_ψ`. -/
def AddLe (ψ : DrinfeldData Fq Kb) : Prop :=
  ∀ x y : endField ψ, absE (endField ψ) ((x + y : endField ψ) : Kb) ≤
    max (absE (endField ψ) (x : Kb)) (absE (endField ψ) (y : Kb))

/-- `|·|` on `E_ψ`, as a function of `ψ` only. -/
def absAbvOf (ψ : DrinfeldData Fq Kb) (h : AddLe ψ) : AbsoluteValue (endField ψ) ℝ where
  toFun x := absE (endField ψ) (x : Kb)
  map_mul' x y := absE_mul (endField ψ) x y
  nonneg' x := absE_nonneg _ _
  eq_zero' x := absE_eq_zero_iff _ x
  add_le' x y := (h x y).trans (max_le_add_of_nonneg (absE_nonneg _ _) (absE_nonneg _ _))

/-- `E_{ψ,∞}`. -/
abbrev EinfOf (ψ : DrinfeldData Fq Kb) (h : AddLe ψ) : Type v := (absAbvOf ψ h).Completion

/-- `E_ψ → E_{ψ,∞}`. -/
def coeOf (ψ : DrinfeldData Fq Kb) (h : AddLe ψ) (x : endField ψ) : EinfOf ψ h :=
  ((WithAbs.toAbs (absAbvOf ψ h) x : WithAbs (absAbvOf ψ h)) : (absAbvOf ψ h).Completion)

/-- The endomorphism of `ψ` with differential `x`. -/
def endoOfψ (ψ : DrinfeldData Fq Kb) (x : Kb) : ℕ → Kb :=
  Classical.epsilon fun b => IsMorphG ψ ψ b ∧ b 0 = x

/-- `Θ(c)` for `c ∈ E_ψ`. -/
def thetaEOf (ψ : DrinfeldData Fq Kb) (c : endField ψ) : ℤ → Kb :=
  let a := Classical.epsilon fun a : Polynomial Fq =>
    a ≠ 0 ∧ polyToK a * (c : Kb) ∈ endDiffs ψ
  twMul Fq (twInv Fq (twOfAdd (phiAG ψ a))) (twOfAdd (endoOfψ ψ (polyToK a * (c : Kb))))

/-- The coefficients of `Θ(x)`, `x ∈ E_{ψ,∞}`. -/
def thetaCoeffOf (ψ : DrinfeldData Fq Kb) (h : AddLe ψ) (x : EinfOf ψ h) (k : ℤ) : Kb :=
  letI : TopologicalSpace Kb := ⊥
  Filter.limUnder (Filter.comap (coeOf ψ h) (nhds x)) fun c => thetaEOf ψ c k

/-- `ι : E_{ψ,∞} → C_∞`. -/
def iotaOf (ψ : DrinfeldData Fq Kb) (h : AddLe ψ) (Ki : Type*) [NormedField Ki] [Algebra Kb Ki]
    (x : EinfOf ψ h) : Ki :=
  UniformSpace.Completion.extension
    (fun y : WithAbs (absAbvOf ψ h) => algebraMap Kb Ki ((WithAbs.ofAbs y : endField ψ) : Kb))
    (AbsoluteValue.Completion.toCompletion x)

/-! ## The `G`-objects are the `ψ`-objects -/

section Eq

variable (G : ProdModule Fq Kb) (l : Fin G.cd.ℓ)

theorem addLe (G : ProdModule Fq Kb) (l : Fin G.cd.ℓ) : AddLe (G.cd.ψ l) := absE_add_le G l

theorem absEAbv_eq : absEAbv G l = absAbvOf (G.cd.ψ l) (addLe G l) := rfl

theorem coeE_eq (x : G.E l) : coeE G x = coeOf (G.cd.ψ l) (addLe G l) x := rfl

theorem thetaCoeff_eq (x : Einf G l) (k : ℤ) :
    thetaCoeff G x k = thetaCoeffOf (G.cd.ψ l) (addLe G l) x k := rfl

theorem iotaE_eq (Ki : Type*) [NormedField Ki] [Algebra Kb Ki] (x : Einf G l) :
    iotaE G Ki l x = iotaOf (G.cd.ψ l) (addLe G l) Ki x := rfl

end Eq

/-! ## Transport -/

/-- Transport in the `ψ`-world: equal representatives give isomorphic completions. -/
theorem exists_transportOf (ψ ψ' : DrinfeldData Fq Kb) (hψ : ψ' = ψ) (h : AddLe ψ)
    (h' : AddLe ψ') :
    ∃ e : EinfOf ψ' h' ≃+* EinfOf ψ h,
      (∀ c : endField ψ', e (coeOf ψ' h' c) = coeOf ψ h ⟨c, hψ ▸ c.2⟩) ∧
      (∀ x k, thetaCoeffOf ψ h (e x) k = thetaCoeffOf ψ' h' x k) ∧
      (∀ (Ki : Type*) [NormedField Ki] [Algebra Kb Ki] (x : EinfOf ψ' h'),
        iotaOf ψ h Ki (e x) = iotaOf ψ' h' Ki x) ∧
      (∀ x, ‖e x‖ = ‖x‖) := by
  subst hψ
  exact ⟨RingEquiv.refl _, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

/-- **Transport of `E_{λ,∞}`** along `G'.cd.ψ l' = G.cd.ψ l`: a ring isomorphism compatible with
the embedding of `E`, with `Θ`, with `ι` and with the norm. -/
theorem einf_transport (G G' : ProdModule Fq Kb) (l : Fin G.cd.ℓ) (l' : Fin G'.cd.ℓ)
    (hψ : G'.cd.ψ l' = G.cd.ψ l) :
    ∃ e : Einf G' l' ≃+* Einf G l,
      (∀ c : G'.E l', e (coeE G' c) =
        coeE G ⟨c, show (c : Kb) ∈ endField (G.cd.ψ l) from hψ ▸ c.2⟩) ∧
      (∀ x k, thetaCoeff G (e x) k = thetaCoeff G' x k) ∧
      (∀ (Ki : Type*) [NormedField Ki] [Algebra Kb Ki] (x : Einf G' l'),
        iotaE G Ki l (e x) = iotaE G' Ki l' x) ∧
      (∀ x, ‖e x‖ = ‖x‖) :=
  exists_transportOf (G.cd.ψ l) (G'.cd.ψ l') hψ (addLe G l) (addLe G' l')

end

end ZilberPinkCurves.EinfTransport
