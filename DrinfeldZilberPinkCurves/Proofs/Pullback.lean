module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.ZL6
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Anomalous

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:pullback` and `maximal_admissible_ncls` (leaf S3-PB of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Lemma 3.1 (`lem:pullback`, l. 155-161), and [LD, Lemma 3.7] with the class count.
Targets: `pullback_proof : PullbackStmt Fq Kb`,
`maximal_admissible_ncls_proof : MaximalAdmissibleNclsStmt Fq Kb`.

## Route

* `pullback`: the components of `g⁻¹(Y)` are finitely many and their images are closed
  (`g` is integral, `AdmissibleProof.isZarClosed_image`) and cover `Y` (`IsAdmissible.surj`); `Y`
  is irreducible, so it lies in one image (`AdmissibleProof.irred_subset_biUnion`). For
  `x ∈ Opt₀(Y)` pick `x' ∈ Y'` over `x`. If `x' ∈ W' ⊆ Y'`, `W' ≠ {x'}` irreducible, then `g(W')`
  is irreducible, contains `x`, lies in `Y`, has the dimension and `dim ⟨·⟩` of `W'`
  (`admissible_invariants_proof`), and is not `{x}` (dimension), so optimality of `x` gives the
  inequality for `W'`. This is the manuscript's argument.
* `maximal_admissible_ncls`: `ZL6.maximal_admissible_proof` composes the normalization
  `G → G^♮` with a separable isogeny `G^♮ → G'` onto maximal orders. Both steps are rebuilt here
  from the same public pieces (`pi_normalization_proof`, `exists_maxOrder_module`,
  `isog_admissible`, `admissible_comp`), keeping the factor data, and the class count follows from
  `classCount_le`: if `H` is normalized and every factor of `H` receives a nonzero morphism from a
  class representative of `K`, then `H.cd.ℓ ≤ K.cd.ℓ` (distinct classes of `H` are non-isogenous,
  `ClassData.sep`, so they come from distinct classes of `K`).
-/

universe u v w

namespace ZilberPinkCurves.Pullback

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## `lem:pullback` -/

section Pullback

variable {G G₁ : ProdModule Fq Kb} {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
  {P : Fin G.n → MvPolynomial (Fin G₁.n) Kb}

/-- The image of an irreducible set under an admissible map is irreducible (adapted from
`ZilberPinkLowDim.isIrred_image`, `ZilberPinkLowDim/Proofs/Headline.lean`). -/
theorem isIrred_image (hf : IsAdmissible G₁ G C P) {Y : Set (Fin G₁.n → C)} (hY : IsIrred Y) :
    IsIrred (polyMap P C '' Y) := by
  refine ⟨AdmissibleProof.isZarClosed_image hf hY.1, ?_⟩
  rw [AdmissibleProof.polyMap_eq]
  exact DimCoset.isPrime_image_polyMap _ hY.2

/-- Some component of `g⁻¹(Y)` maps onto the irreducible `Y` (first part of the proof of
`ZilberPinkLowDim.AdmissibleProof.lift`, `ZilberPinkLowDim/Proofs/Admissible.lean`). -/
theorem exists_component_onto (hf : IsAdmissible G₁ G C P) {Y : Set (Fin G.n → C)}
    (hY : IsIrred Y) :
    ∃ Y' : Set (Fin G₁.n → C), IsComponentOf Y' (polyMap P C ⁻¹' Y) ∧ polyMap P C '' Y' = Y := by
  classical
  have hYc : IsZarClosed (polyMap P C ⁻¹' Y) := AdmissibleProof.isZarClosed_preimage hY.1
  have hfin : {Z | IsComponentOf Z (polyMap P C ⁻¹' Y)}.Finite :=
    Infra.setOf_isComponentOf_finite hYc
  have hcov : Y ⊆ ⋃ Z ∈ hfin.toFinset, polyMap P C '' Z := by
    intro z' hz'
    obtain ⟨y, rfl⟩ := hf.surj z'
    obtain ⟨Z, hZ, hyZ⟩ := Optimal.exists_component_superset hYc (Anomalous.isIrred_singleton y)
      (Set.singleton_subset_iff.2 hz')
    exact Set.mem_iUnion₂.2 ⟨Z, hfin.mem_toFinset.2 hZ, y, hyZ rfl, rfl⟩
  obtain ⟨Z₀, hZ₀mem, hYZ₀⟩ := AdmissibleProof.irred_subset_biUnion hY _ _
    (fun Z hZ => AdmissibleProof.isZarClosed_image hf (hfin.mem_toFinset.1 hZ).1.1) hcov
  have hZ₀ := hfin.mem_toFinset.1 hZ₀mem
  exact ⟨Z₀, hZ₀, le_antisymm (Set.image_subset_iff.2 hZ₀.2.1) hYZ₀⟩

/-- Optimal points lift: if `g(Y') = Y` and `x' ∈ Y'` lies over `x ∈ Opt₀(Y)`, then
`x' ∈ Opt₀(Y')` (proof of `lem:pullback`, l. 160). -/
theorem optimal_lift (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hf : IsAdmissible G₁ G C P)
    {Y : Set (Fin G.n → C)} {Y' : Set (Fin G₁.n → C)} (hY' : polyMap P C '' Y' = Y)
    {x' : Fin G₁.n → C} (hx'Y' : x' ∈ Y') (hx : polyMap P C x' ∈ optimalPoints G C Y) :
    x' ∈ optimalPoints G₁ C Y' := by
  obtain ⟨-, -, hopt⟩ := hx
  refine ⟨Anomalous.isIrred_singleton x', Set.singleton_subset_iff.2 hx'Y', ?_⟩
  intro W' hW' hxW' hW'Y' hne
  have inv := admissible_invariants_proof G₁ hP hT G P hf W' hW'
  have inv₀ := admissible_invariants_proof G₁ hP hT G P hf {x'} (Anomalous.isIrred_singleton x')
  rw [Set.image_singleton] at inv₀
  have hlt := Anomalous.varDim_lt_of_ssubset (Anomalous.isIrred_singleton x') hW' hxW'
    (Ne.symm hne)
  have hWne : polyMap P C '' W' ≠ {polyMap P C x'} := by
    intro h
    have h1 := inv.1
    rw [h, OptimalProofs.varDim_singleton] at h1
    rw [OptimalProofs.varDim_singleton, ← h1] at hlt
    exact lt_irrefl _ hlt
  have key := hopt (polyMap P C '' W') (isIrred_image hf hW')
    (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (hxW' rfl)))
    (hY' ▸ Set.image_mono hW'Y') hWne
  rw [inv.1, inv.2.2.2, inv₀.2.2.2, OptimalProofs.varDim_singleton] at key
  rw [OptimalProofs.varDim_singleton]
  exact key

/-- **`lem:pullback`** (frozen `pullback`). -/
theorem pullback_proof : PullbackStmt.{u} Fq Kb := by
  intro G hP hT G₁ C _ _ _ P hg Y hY
  obtain ⟨Y', hY'c, hY'⟩ := exists_component_onto hg hY
  refine ⟨Y', hY'c, hY', fun x hx => ?_⟩
  have hxY : x ∈ polyMap P C '' Y' := hY' ▸ hx.2.1 rfl
  obtain ⟨x', hx'Y', rfl⟩ := hxY
  exact ⟨x', optimal_lift hP hT hg hY' hx'Y' hx, rfl⟩

end Pullback

/-! ## `maximal_admissible_ncls` -/

section MaximalNcls

/-- If `H` is normalized and every factor `H.φ i` receives a nonzero morphism from the class
representative `K.cd.ψ (c i)` of `K`, then `H` has at most as many classes as `K`. -/
theorem classCount_le (H K : ProdModule Fq Kb) (hH : IsNormalized H) (c : Fin H.n → Fin K.cd.ℓ)
    (B : Fin H.n → ℕ → Kb) (hB : ∀ i, IsMorphG (K.cd.ψ (c i)) (H.φ i) (B i) ∧ B i ≠ 0) :
    H.cd.ℓ ≤ K.cd.ℓ := by
  choose j hj using H.cd.cls_surj
  have hφ : ∀ l, H.φ (j l) = H.cd.ψ l := fun l => by rw [hH.2, hj]
  have hinj : Function.Injective fun l => c (j l) := by
    intro l l' hll'
    simp only at hll'
    by_contra hne
    have h1 := hB (j l)
    have h2 := hB (j l')
    rw [hφ] at h1 h2
    rw [← hll'] at h2
    obtain ⟨Q, hQ, hQne⟩ := exists_reverse_isogeny h1.1 h1.2
    have h3 := isMorphG_comp hQ h2.1 hQne h2.2
    exact h3.2 (H.cd.sep l l' hne _ h3.1)
  simpa using Fintype.card_le_of_injective _ hinj

/-- **`maximal_admissible_ncls`** (frozen): [LD, Lemma 3.7] with the class count
`G'.cd.ℓ ≤ G.cd.ℓ` (adapted from `ZilberPinkLowDim.ZL6.maximal_admissible_proof`,
`ZilberPinkLowDim/Proofs/ZL6.lean`). -/
theorem maximal_admissible_ncls_proof : MaximalAdmissibleNclsStmt Fq Kb := by
  intro G hP hT
  obtain ⟨Gn, hn₁, π, hGn, hφn, -, hπ⟩ := ZL6.pi_normalization_proof G hP hT
  obtain ⟨G', hn, P, hG', hmax, hPm⟩ := ZL6.exists_maxOrder_module Gn hGn
  refine ⟨G', fun i => MvPolynomial.bind₁ π (ZL6.coordPoly (Fq := Fq) P (Fin.cast hn i)), hG',
    hmax, ?_, ?_⟩
  · exact ZL6.admissible_comp hP hT G Gn G' Kb π _ (hπ Kb).2.1
      (ZL6.isog_admissible hP hT Gn G' hGn hG' hn P (fun i => (hPm i).1) (fun i => (hPm i).2) Kb)
  · have h1 : Gn.cd.ℓ ≤ G.cd.ℓ := by
      refine classCount_le Gn G hGn (fun i => G.cd.cls (Fin.cast hn₁ i)) (fun _ => addIdG)
        fun i => ?_
      have := hφn (Fin.cast hn₁ i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      rw [this]
      exact isMorphG_id _ (G.cd.ψ_s _)
    have h2 : G'.cd.ℓ ≤ Gn.cd.ℓ := by
      refine classCount_le G' Gn hG' (fun i => Gn.cd.cls (Fin.cast hn i))
        (fun i => P (Fin.cast hn i)) fun i => ?_
      have := hPm (Fin.cast hn i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      rw [← hGn.2]
      exact this
    exact h2.trans h1

end MaximalNcls

end

end ZilberPinkCurves.Pullback
