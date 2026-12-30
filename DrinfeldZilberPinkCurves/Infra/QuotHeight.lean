module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Infra.Sec7LocalGlobal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Heights of Galois conjugates in the ultrapower (leaf D-QUOT)

`𝔥` of the coordinates of `[σ x]` is finite in the setting of Section 7: the Weil height is
Galois invariant and bounded by `ĥ + C`, and `ĥ(x_i) = M_i`.
-/

universe v w

namespace ZilberPinkCurves.QuotHeight

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The Weil height is invariant under `k`-automorphisms of `k̄`. -/
theorem stdHeight_algEquiv (σ : Kb ≃ₐ[RatFunc Fq] Kb) (x : Kb) :
    ZilberPink.Infra.FFHeight.stdHeight Fq Kb (σ x) = ZilberPink.Infra.FFHeight.stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ZilberPink.Infra.FFHeight.absLogHeight_algEquiv (TauCeti.IsFunctionField.ratFunc Fq)
    (Fintype.card Fq) (ZilberPink.Infra.FFHeight.one_lt_card Fq) σ x

/-- **`𝔥` of the coordinates of `[σ x]` is finite** (`hgt_uPt_conj_lt_top` of `Proofs/Quotient`). -/
theorem hgt_uPt_conj_lt_top (G : ProdModule Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb)
    (Cv : Set (Fin G.n → Kb)) (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ)
    (M : ℕ → ℝ) (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (σ : ℕ → (Kb ≃ₐ[K] Kb)) (j : Fin G.n) :
    hgt (Fq := Fq) U M (uPt U G (fun i => fun k => σ i (x i k)) j) < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := Rigid.stdHeight_le_of_hhat_le G
  obtain ⟨hUc, hMpos, hMtop⟩ := hbd.ultra
  have hev : ∀ᶠ i in (U : Filter ℕ), 1 ≤ M i :=
    hUc (hMtop.eventually_ge_atTop 1 |>.filter_mono Nat.cofinite_eq_atTop.le)
  have hbound : ∀ i, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (σ i (x i j)) ≤ M i + C := by
    intro i
    have h1 := stdHeight_algEquiv ((σ i).restrictScalars (RatFunc Fq)) (x i j)
    rw [AlgEquiv.restrictScalars_apply] at h1
    rw [h1]
    exact hC (x i) (M i) (le_of_eq (hbd.height i).symm) j
  unfold hgt uPt
  rw [frakH_mk]
  refine lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
    (hev.mono fun i hi => ?_)) (ENNReal.ofReal_lt_top (r := 1 + C))
  apply ENNReal.ofReal_le_ofReal
  have hM := hMpos i
  rw [div_le_iff₀ hM]
  nlinarith [hbound i]

end

end ZilberPinkCurves.QuotHeight
