module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Northcott
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Northcott for the canonical height and a lower bound for non-torsion families

`finite_canHeight_le`: in a finite extension `K'' / k` only finitely many `z` have `ĥ_ψ(z) ≤ B`.
`exists_lower_bound`: a set `T ⊆ K''` of non-torsion points closed under `ψ_a` (`a ≠ 0`) has
`ĥ ≥ λ_1 > 0` on `T`.
-/

universe u v w

namespace ZilberPinkCurves.GammaHt

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem finite_canHeight_le (ψ : DrinfeldData Fq Kb) (K' : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K'] (B : ℝ) :
    {z : Kb | z ∈ K' ∧ ZilberPink.Infra.FFHeight.canHeight ψ z ≤ B}.Finite := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨C, hC⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le ψ
  refine (ZilberPink.Infra.FFHeight.finite_ratFuncAbsLogHeight_le Fq Kb
    (Module.finrank (RatFunc Fq) K') (B + C)).subset ?_
  rintro z ⟨hz, hB⟩
  refine ⟨Algebra.IsAlgebraic.isAlgebraic z, ?_, ?_⟩
  · have := minpoly.natDegree_le (A := RatFunc Fq) (⟨z, hz⟩ : K')
    rwa [IntermediateField.minpoly_eq] at this
  · rw [← ZilberPink.Infra.FFHeight.stdHeight_eq]
    have := (abs_le.mp (hC z)).1
    linarith

/-- **Lower bound.** `T ⊆ K'` a set of non-torsion points of `ψ`, closed under `ψ_a`, `a ≠ 0`,
has `ĥ_ψ ≥ λ_1 > 0` on `T`. -/
theorem exists_lower_bound (ψ : DrinfeldData Fq Kb) (K' : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K'] (T : Set Kb) (hK : T ⊆ K')
    (hcl : ∀ z ∈ T, ∀ a : Polynomial Fq, a ≠ 0 →
      ZilberPink.Infra.FFHeight.phiEval ψ a z ∈ T)
    (hnt : ∀ z ∈ T, ¬ IsTorsionPt (C := Kb) ψ z) :
    ∃ l : ℝ, 0 < l ∧ ∀ z ∈ T, l ≤ ZilberPink.Infra.FFHeight.canHeight ψ z := by
  classical
  set W := {z : Kb | z ∈ K' ∧ ZilberPink.Infra.FFHeight.canHeight ψ z ≤ 1} with hW
  have hWf : W.Finite := finite_canHeight_le ψ K' 1
  set P : Set ℝ := {t | ∃ w ∈ W, 0 < ZilberPink.Infra.FFHeight.canHeight ψ w ∧
    t = ZilberPink.Infra.FFHeight.canHeight ψ w} with hP
  have hPf : P.Finite := (hWf.image (ZilberPink.Infra.FFHeight.canHeight ψ)).subset
    (fun t ⟨w, hw, _, ht⟩ => ⟨w, hw, ht.symm⟩)
  have hfin : ∀ S : Finset ℝ, (∀ t ∈ S, 0 < t) → ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ t ∈ S, l ≤ t := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, le_rfl, by simp⟩
    | insert a S ha ih =>
      intro h
      obtain ⟨l, hl0, hl1, hl⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
      have ha0 := h a (Finset.mem_insert_self _ _)
      refine ⟨min l a, lt_min hl0 ha0, (min_le_left _ _).trans hl1, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hl t ht)
  obtain ⟨l, hl0, hl1, hl⟩ := hfin hPf.toFinset (fun t ht => by
    obtain ⟨w, -, hw, rfl⟩ := hPf.mem_toFinset.mp ht
    exact hw)
  refine ⟨l, hl0, fun z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have hz1 : z ∈ W := ⟨hK hz, by linarith⟩
  have hpos : 0 < ZilberPink.Infra.FFHeight.canHeight ψ z := by
    rcases (ZilberPink.Infra.FFHeight.canHeight_nonneg ψ z).eq_or_lt with h | h
    · exfalso
      -- height zero: all `ψ_a z` lie in the finite set `W`
      have hzero : ∀ a : Polynomial Fq, a ≠ 0 →
          ZilberPink.Infra.FFHeight.canHeight ψ (ZilberPink.Infra.FFHeight.phiEval ψ a z) = 0 := by
        intro a ha
        rw [ZilberPink.Infra.FFHeight.canHeight_phi ψ ha, ← h, mul_zero]
      have hmaps : Set.MapsTo (fun a : Polynomial Fq => ZilberPink.Infra.FFHeight.phiEval ψ a z)
          {a | a ≠ 0} W := fun a ha =>
        ⟨hK (hcl z hz a ha), by rw [hzero a ha]; exact zero_le_one⟩
      obtain ⟨a, ha, a', ha', hne, heq⟩ :=
        Set.Infinite.exists_ne_map_eq_of_mapsTo (f := fun a : Polynomial Fq =>
          ZilberPink.Infra.FFHeight.phiEval ψ a z) (Set.infinite_of_injective_forall_mem
            (f := fun n : ℕ => (Polynomial.X ^ (n + 1) : Polynomial Fq)) (fun m n hmn => by
              simpa using congrArg Polynomial.natDegree hmn) (fun n => pow_ne_zero _
                Polynomial.X_ne_zero)) hmaps hWf
      refine hnt z hz ⟨a - a', sub_ne_zero.mpr hne, ?_⟩
      have h1 := ZilberPink.Infra.evalAdd_phiAG_add_left ψ Kb (a - a') a' z
      rw [sub_add_cancel] at h1
      simp only [ZilberPink.Infra.FFHeight.phiEval] at heq
      linear_combination heq - h1
    · exact h
  have := hl _ (hPf.mem_toFinset.mpr ⟨z, hz1, hpos, rfl⟩)
  linarith

end

end ZilberPinkCurves.GammaHt
