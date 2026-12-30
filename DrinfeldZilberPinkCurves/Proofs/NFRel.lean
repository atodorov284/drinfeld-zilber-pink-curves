module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.BdFinLarge
public import DrinfeldZilberPinkCurves.Proofs.Limit
public import DrinfeldZilberPinkLowDim.Proofs.Headline
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.ZL6
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialClosure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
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
# `lem:nfrel` (leaf S3-NFREL of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Lemma 3.4 (`lem:nfrel`, l. 175-181). Target: `nfrel_proof : NfrelStmt Fq Kb`.

## Route

* `dim ⟨C⟩ = n` (`specialDim_curve`): if `C ⊆ t + H_R`, then `C ⊆ x₀ + H_R` for `x₀ ∈ C`, so
  `G_J × {0} = J_C ⊆ H_R` (the normal-form conjunct on `J_C` with `cor:closure`); then
  `(0, γ) ∈ t + H_R`, so `{0} × G_Q = ⟨(0, γ)⟩ ⊆ t + H_R` and hence `{0} × G_Q ⊆ H_R`; so `H_R = G`.
* The only irreducible closed `W'` with `x ∈ W' ⊆ C`, `W' ≠ {x}`, is `C` (a proper closed subset
  of the curve is finite, and a finite irreducible set is a point). So `x` is optimal iff
  `dim ⟨x⟩ + 1 < n`.
* Injectivity on `R_{x,λ}`: `Limit.nfrel_inj` (dimension count, MANUSCRIPT_ISSUES M56).
* `s ≤ j`: `Limit.normalized_rows` gives `s_λ` pivots among the `G_J`-coordinates of block `λ`.
* No optimal points if `j ≤ 1`: `dim ⟨x⟩ + s(x) = n` [LD, Lemma 3.1(e)] gives `s ≥ 2`.
-/

universe v w

namespace ZilberPinkCurves.NFRel

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-- **`⟨C⟩ = G''`** for a curve in normal form (proof of `lem:nfrel`, l. 179). -/
theorem specialSet_eq_univ (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (t : Fin G.n → Kb) (R : G.RelSys)
    (ht : IsTorsion G Kb t) (hC : Cv ⊆ transl t (R.specialSet Kb)) :
    R.specialSet Kb = Set.univ := by
  obtain ⟨-, -, hirr, hd, hγQ, hCvQ, hJ, hγcl⟩ := hnf
  have hadd : ∀ {z w : Fin G.n → Kb}, z ∈ R.specialSet Kb → w ∈ R.specialSet Kb →
      z + w ∈ R.specialSet Kb := fun hz hw => SpecialGeneric.specialSet_add_mem Kb R hz hw
  have hneg : ∀ {z : Fin G.n → Kb}, z ∈ R.specialSet Kb → -z ∈ R.specialSet Kb :=
    fun hz => SpecialGeneric.specialSet_neg_mem Kb R hz
  have hsub : ∀ {z w : Fin G.n → Kb}, z ∈ R.specialSet Kb → w ∈ R.specialSet Kb →
      z - w ∈ R.specialSet Kb := fun hz hw => by rw [sub_eq_add_neg]; exact hadd hz (hneg hw)
  -- a point of the curve
  obtain ⟨x₀, hx₀⟩ : Cv.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hirr.2.ne_top
    apply this
    rw [h]
    exact MvPolynomial.vanishingIdeal_empty
  have hmemT : ∀ z ∈ Cv, z - t ∈ R.specialSet Kb := by
    intro z hz
    obtain ⟨a, ha, he⟩ := hC hz
    rw [← he]; simpa using ha
  -- `J_C ⊆ H_R`
  obtain ⟨R0, hR0, -⟩ := special_closure_proof G Cv hirr
  have hJsub : coordJ G qQ ⊆ R.specialSet Kb := by
    rw [← hJ R0 hR0]
    refine hR0.2 R ⟨x₀, hx₀, fun z hz => ⟨z - x₀, ?_, by abel⟩⟩
    have := hsub (hmemT z hz) (hmemT x₀ hx₀)
    simpa using this
  -- `γ ∈ t + H_R`
  have hγ : γ - t ∈ R.specialSet Kb := by
    have h1 : x₀ - γ ∈ coordJ G qQ := fun i hi => by
      simp [hCvQ x₀ hx₀ i hi]
    have := hsub (hmemT x₀ hx₀) (hJsub h1)
    simpa using this
  -- `G_Q ⊆ H_R`
  have hQT : coordQ G qQ ⊆ transl t (R.specialSet Kb) :=
    hγcl.2.2 _ ⟨t, R, ht, rfl⟩ (Set.singleton_subset_iff.2 ⟨γ - t, hγ, by abel⟩)
  have hQmem : ∀ q ∈ coordQ G qQ, q - t ∈ R.specialSet Kb := by
    intro q hq
    obtain ⟨a, ha, he⟩ := hQT hq
    rw [← he]; simpa using ha
  have h0Q : (0 : Fin G.n → Kb) ∈ coordQ G qQ := fun i _ => rfl
  have hQsub : coordQ G qQ ⊆ R.specialSet Kb := by
    intro q hq
    have := hsub (hQmem q hq) (hQmem 0 h0Q)
    simpa using this
  -- every point is a sum
  refine Set.eq_univ_of_forall fun z => ?_
  classical
  set zJ : Fin G.n → Kb := fun i => if qQ i = true then 0 else z i
  set zQ : Fin G.n → Kb := fun i => if qQ i = true then z i else 0
  have hz : z = zJ + zQ := by
    funext i; by_cases h : qQ i = true <;> simp [zJ, zQ, h]
  rw [hz]
  refine hadd (hJsub fun i hi => by simp [zJ, hi]) (hQsub fun i hi => by simp [zQ, hi])

/-- **`dim ⟨C⟩ = n`** for a curve in normal form. -/
theorem specialDim_curve (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) : specialDim G Kb Cv = G.n := by
  obtain ⟨t, R, ht, hd, hC⟩ := OptimalProofs.specialDim_spec G Cv
  have hU := specialSet_eq_univ G qQ γ Cv hnf t R ht hC
  have h1 := OptimalProofs.varDim_transl_specialSet G t R
  rw [hU, varDim_transl] at h1
  rw [ParamConstr.varDim_univ] at h1
  rw [← hd]
  exact_mod_cast h1.symm

/-- The only irreducible closed subset of the curve strictly containing a point is the curve. -/
theorem eq_curve_of_irred (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) {x : Fin G.n → Kb} {W : Set (Fin G.n → Kb)}
    (hW : IsIrred W) (hxW : x ∈ W) (hWC : W ⊆ Cv) (hne : W ≠ {x}) : W = Cv := by
  by_contra h
  have hfin := BdFinLarge.finite_of_closed_of_ssubset_curve hnf.2.2.1 hnf.2.2.2.1 hW.1 hWC h
  exact hne (ZL6.finite_irred_eq_singleton hW hfin hxW)

/-- **Optimal points of a curve in normal form** (proof of `lem:nfrel`, l. 179): `x ∈ C` is
optimal iff `dim ⟨x⟩ + 2 ≤ n`. -/
theorem mem_optimalPoints_iff (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (x : Fin G.n → Kb) :
    x ∈ optimalPoints G Kb Cv ↔ x ∈ Cv ∧ specialDim G Kb {x} + 2 ≤ G.n := by
  have hdimC := specialDim_curve G qQ γ Cv hnf
  have hd1 : varDim Cv = 1 := hnf.2.2.2.1
  constructor
  · intro hx
    have hxC : x ∈ Cv := hx.2.1 rfl
    have hne : Cv ≠ {x} := by
      intro h
      have := hd1
      rw [h, OptimalProofs.varDim_singleton] at this
      exact absurd this (by decide)
    have := hx.2.2 Cv hnf.2.2.1 (Set.singleton_subset_iff.2 hxC) le_rfl hne
    rw [hd1, OptimalProofs.varDim_singleton, hdimC] at this
    refine ⟨hxC, ?_⟩
    have h2 : ((specialDim G Kb {x} + 1 : ℕ) : WithBot ℕ∞) < ((G.n : ℕ) : WithBot ℕ∞) := by
      push_cast; simpa using this
    have h3 : specialDim G Kb {x} + 1 < G.n := by exact_mod_cast h2
    omega
  · rintro ⟨hxC, hdim⟩
    refine ⟨Anomalous.isIrred_singleton x, Set.singleton_subset_iff.2 hxC,
      fun W' hW' hxW' hW'C hne => ?_⟩
    have hW := eq_curve_of_irred G qQ γ Cv hnf hW' (Set.singleton_subset_iff.1 hxW') hW'C hne
    subst hW
    rw [hd1, OptimalProofs.varDim_singleton, hdimC]
    have : specialDim G Kb {x} + 1 < G.n := by omega
    have h2 : ((specialDim G Kb {x} + 1 : ℕ) : WithBot ℕ∞) < ((G.n : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast this
    push_cast at h2; simpa using h2

/-- `s_λ(x) ≤ #(G_J-coordinates of block λ)` for an optimal point (pivots of `normalized_rows`). -/
theorem sDeg_le_card (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (x : Fin G.n → Kb) (hx : x ∈ optimalPoints G Kb Cv) (lam : Fin G.cd.ℓ) :
    sDeg G Kb lam x ≤ Fintype.card {j : G.Idx lam // qQ j.1 = false} := by
  obtain ⟨e, -, he, -⟩ := Limit.normalized_rows G hP hT qQ γ Cv hnf x hx lam _ rfl
  have := Fintype.card_le_of_embedding
    (⟨fun b => (⟨e b, he b⟩ : {j : G.Idx lam // qQ j.1 = false}), fun a b h => by
      simpa using congrArg Subtype.val h⟩ : Fin (sDeg G Kb lam x) ↪ _)
  simpa using this

/-- `s(x) ≤ j` for an optimal point. -/
theorem sTot_le_jDim (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (x : Fin G.n → Kb) (hx : x ∈ optimalPoints G Kb Cv) : sTot G Kb x ≤ jDim G qQ := by
  classical
  have e : (Σ μ, {j : G.Idx μ // qQ j.1 = false}) ≃ {i : Fin G.n // qQ i = false} :=
    { toFun := fun t => ⟨t.2.1.1, t.2.2⟩
      invFun := fun i => ⟨G.cd.cls i.1, ⟨⟨i.1, rfl⟩, i.2⟩⟩
      left_inv := by
        rintro ⟨μ, ⟨⟨i, hi⟩, hq⟩⟩
        subst hi; rfl
      right_inv := fun i => rfl }
  have hj : jDim G qQ = ∑ μ, Fintype.card {j : G.Idx μ // qQ j.1 = false} := by
    rw [← Fintype.card_sigma, Fintype.card_congr e, jDim, Fintype.card_subtype]
  rw [hj, sTot]
  exact Finset.sum_le_sum fun μ _ => sDeg_le_card G hP hT qQ γ Cv hnf x hx μ

/-- Injectivity of `(b_J, b_Q) ↦ b_J` on `R_{x,λ}` (from `Limit.nfrel_inj`). -/
theorem torsRel_inj (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (x : Fin G.n → Kb) (hx : x ∈ Cv) (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb)
    (hc : c ∈ torsRel G Kb lam x) (hJ : ∀ j : G.Idx lam, qQ j.1 = false → c j = 0) : c = 0 := by
  obtain ⟨b, hb, hbc, -⟩ := id hc
  set w : G.Idx lam → G.E lam :=
    fun j => ⟨b j 0, IntermediateField.subset_adjoin _ _ ⟨b j, hb j, rfl⟩⟩ with hw
  have hwc : (fun j => (w j : Kb)) = c := hbc
  have hmem : (fun j => (w j : Kb)) ∈ Hnorm.relSpan G lam x := by
    rw [hwc]; exact Submodule.subset_span hc
  have hxQ : ∀ i, qQ i = true → x i = γ i := hnf.2.2.2.2.2.1 x hx
  have h0 := Limit.nfrel_inj G hP hT qQ γ Cv hnf x hxQ lam w hmem fun j hj =>
    Subtype.ext (by simpa [← hwc] using hJ j hj)
  rw [← hwc, h0]; rfl

/-- **`lem:nfrel`** (manuscript Lemma 3.4, l. 175-181). -/
theorem nfrel_proof : NfrelStmt.{v, w} Fq Kb := by
  intro G hP hT qQ γ Cv hnf
  have hopt := mem_optimalPoints_iff G qQ γ Cv hnf
  refine ⟨fun x hx => ⟨((hopt x).1 hx).2,
    fun lam c hc hJ => torsRel_inj G hP hT qQ γ Cv hnf x ((hopt x).1 hx).1 lam c hc hJ,
    sTot_le_jDim G hP hT qQ γ Cv hnf x hx⟩, fun hj => ?_,
    fun x hx hd => (hopt x).2 ⟨hx, hd⟩⟩
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h1 := ((hopt x).1 hx).2
  have h2 := (PointClosureProof.normalized_point_closure_proof G hP hT hnf.1 hnf.2.1 x).2.1
  have h3 := sTot_le_jDim G hP hT qQ γ Cv hnf x hx
  omega

end

end ZilberPinkCurves.NFRel
