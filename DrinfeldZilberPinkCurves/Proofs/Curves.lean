module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.BdFinLarge
public import DrinfeldZilberPinkCurves.Proofs.Pullback
public import DrinfeldZilberPinkLowDim.Proofs.Headline
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.ZL6

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `thm:curves` (leaf W-CURVES of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Theorem 3.6 (`thm:curves`), "Proof, assuming Theorem 3.5". Target:
`curves_finite_of_deps (hnf : NfFiniteStmt Fq Kb) (hmax : MaximalAdmissibleNclsStmt Fq Kb)
(hpb : PullbackStmt Fq Kb) (hnorm : NormalFormExistsStmt Fq Kb) : CurvesFiniteStmt Fq Kb`.

## Route

* `optimalSet_subset_curve`: `Opt(C) ⊆ {C} ∪ Opt₀(C)` for an irreducible curve `C`.
* `points_low`: in a normalized product with maximal orders and `CrossHyp`, an irreducible `Y` with
  `dim Y ≤ 1` has finite `Opt₀(Y)`. A point is trivial. For a curve, `lem:param` (applied to the
  special closure `t + H_R` of `Y`) gives `Y' ⊆ G_H` with `⟨Y'⟩ = G_H`, `normal_form_exists` gives a
  curve `C''` in normal form with `g(C'') = Y'`, optimal points lift along `g`
  (`Pullback.optimal_lift`), and `thm:nf` applies to `C''`.
* `curves_finite_of_deps`: `maximal_admissible_ncls` gives `h : G → G'`, `thm:witness` covers
  `Opt₀(C)` by preimages of `Opt₀(h(Y))` for finitely many irreducible `Y ⊆ C`, and `points_low`
  applies to each `h(Y)`.

`CrossHyp` passes along each step through `G'.cd.ℓ ≤ G.cd.ℓ` (`crossHyp_of_le`); for `lem:param`
this is `Pullback.classCount_le`.

Deviation (row in `MANUSCRIPT_ISSUES.md`): the lifting of optimal points is done with
`Pullback.optimal_lift` on the component `C''` produced by `normal_form_exists`, so the hypothesis
`hpb : PullbackStmt` is not used (it would only give some component of `g⁻¹(Y')`, possibly not in
normal form).
-/

universe v w z

namespace ZilberPinkCurves.Curves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `CrossHyp` passes to a product with at most as many isogeny classes. -/
theorem crossHyp_of_le {G G' : ProdModule Fq Kb} (hle : G'.cd.ℓ ≤ G.cd.ℓ)
    (h : CrossHyp Fq Kb G) : CrossHyp Fq Kb G' :=
  h.imp (fun h1 => hle.trans h1) id

/-- An irreducible subvariety of an irreducible curve is the curve or a point. -/
theorem eq_or_singleton {n : ℕ} {Cv W : Set (Fin n → Kb)} (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hW : IsIrred W) (hWC : W ⊆ Cv) : W = Cv ∨ ∃ x, W = {x} := by
  by_cases hne : W = Cv
  · exact Or.inl hne
  right
  have hfin := BdFinLarge.finite_of_closed_of_ssubset_curve hC hd hW.1 hWC hne
  obtain ⟨x, hx⟩ := WeakZilberPink.Optimal.irred_nonempty hW
  exact ⟨x, ZL6.finite_irred_eq_singleton hW hfin hx⟩

/-- `Opt(C) ⊆ {C} ∪ Opt₀(C)` for an irreducible curve `C`. -/
theorem optimalSet_subset_curve (G : ProdModule Fq Kb) {Cv : Set (Fin G.n → Kb)} (hC : IsIrred Cv)
    (hd : varDim Cv = 1) :
    optimalSet G Kb Cv ⊆ {Cv} ∪ (fun x => ({x} : Set (Fin G.n → Kb))) '' optimalPoints G Kb Cv := by
  intro W hW
  rcases eq_or_singleton hC hd hW.1 hW.2.1 with h | ⟨x, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hW, rfl⟩

/-- `varDim Y ≤ 1` for an irreducible subvariety of an irreducible curve. -/
theorem varDim_le_one_of_subset {n : ℕ} {Cv W : Set (Fin n → Kb)} (hC : IsIrred Cv)
    (hd : varDim Cv = 1) (hW : IsIrred W) (hWC : W ⊆ Cv) : varDim W ≤ 1 := by
  rcases eq_or_singleton hC hd hW hWC with rfl | ⟨x, rfl⟩
  · exact hd.le
  · rw [OptimalProofs.varDim_singleton]; exact zero_le_one

/-- **Optimal points of low-dimensional `Y` in a normalized product** (proof of `thm:curves`,
the `lem:param` and normal form steps). -/
theorem points_low (hnf : NfFiniteStmt.{v, w, z} Fq Kb) (hnorm : NormalFormExistsStmt Fq Kb)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (hcross : CrossHyp Fq Kb G) (Y : Set (Fin G.n → Kb))
    (hY : IsIrred Y) (hd : varDim Y ≤ 1) : (optimalPoints G Kb Y).Finite := by
  by_cases h1 : (1 : WithBot ℕ∞) ≤ varDim Y
  swap
  · obtain ⟨y, rfl⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hY h1
    exact (Set.finite_singleton y).subset fun x hx => hx.2.1 rfl
  have hd1 : varDim Y = 1 := le_antisymm hd h1
  obtain ⟨S, hS⟩ := special_closure_exists_proof G hP hT Y hY
  obtain ⟨t, R, ht, rfl, -⟩ := OptimalProofs.specialClosure_spec G hS
  obtain ⟨GH, g, hGH, hmaxH, -, hφ, -, -, -, -, -, hW, hlast⟩ :=
    param_proof G hP hT hG hmax t ht R
  obtain ⟨Y', hY'c, himg, huniv, -, hpts⟩ := hlast Y hY hS
  have hY' : IsIrred Y' := hY'c.1
  have hdY' : varDim Y' = 1 := by
    rw [← (hW Y' hY').1, himg, varDim_transl, hd1]
  have hℓH : GH.cd.ℓ ≤ G.cd.ℓ := by
    choose c hc using hφ
    refine Pullback.classCount_le GH G hGH c (fun _ => addIdG) fun i => ?_
    rw [hc i]
    exact isMorphG_id _ (G.cd.ψ_s _)
  obtain ⟨G'', g2, qQ, γ, Cv'', hnfC, -, hadm2, -, himg2, hℓ2⟩ :=
    hnorm GH hP hT hGH hmaxH Y' hY' hdY' huniv
  have hcross'' : CrossHyp Fq Kb G'' := crossHyp_of_le (hℓ2.trans hℓH) hcross
  have hfin'' := hnf G'' (Ki := Ki) hP hT hSiu hPR hBG hBK hZO hZS hcross'' qQ γ Cv'' hnfC
  have hfinH : (optimalPoints GH Kb Y').Finite := by
    refine (hfin''.image (polyMap g2 Kb)).subset fun x hx => ?_
    have hxY : x ∈ polyMap g2 Kb '' Cv'' := himg2 ▸ hx.2.1 rfl
    obtain ⟨x', hx', rfl⟩ := hxY
    exact ⟨x', Pullback.optimal_lift hP hT hadm2 himg2 hx' hx, rfl⟩
  exact (hfinH.image _).subset hpts

/-- **`thm:curves`** from `thm:nf`, `maximal_admissible_ncls`, `lem:pullback` and
`normal_form_exists`. (`hpb` is not used: see the module docstring.) -/
theorem curves_finite_of_deps (hnf : NfFiniteStmt.{v, w, z} Fq Kb)
    (hmax : MaximalAdmissibleNclsStmt Fq Kb) (hpb : PullbackStmt.{v} Fq Kb)
    (hnorm : NormalFormExistsStmt Fq Kb) : CurvesFiniteStmt.{v, w, z} Fq Kb := by
  classical
  intro G Ki _ _ _ _ _ _ hP hT hSiu hPR hBG hBK hZO hZS hcross Cv hC hd
  obtain ⟨G', h, hG', hmax', hadm, hℓ⟩ := hmax G hP hT
  have hcross' : CrossHyp Fq Kb G' := crossHyp_of_le hℓ hcross
  obtain ⟨hwfin, hwirr, hcov⟩ := witness_proof G hP hT G' h hadm Cv hC
  have hpts : (optimalPoints G Kb Cv).Finite := by
    refine (hwfin.biUnion fun Y hY => ?_).subset hcov
    obtain ⟨hirr, hsub⟩ := hwirr Y hY
    have hdim : varDim (polyMap h Kb '' Y) ≤ 1 := by
      rw [(admissible_invariants_proof G hP hT G' h hadm Y hirr).1]
      exact varDim_le_one_of_subset hC hd hirr hsub
    have hfin := points_low hnf hnorm (Ki := Ki) hP hT hSiu hPR hBG hBK hZO hZS G' hG' hmax'
      hcross' _ (Headline.isIrred_image G hadm hirr) hdim
    exact (Headline.finite_preimage_of_add G hadm hfin).subset Set.inter_subset_right
  refine ((Set.finite_singleton Cv).union (hpts.image fun x => ({x} : Set (Fin G.n → Kb)))).subset ?_
  exact optimalSet_subset_curve G hC hd

end ZilberPinkCurves.Curves
