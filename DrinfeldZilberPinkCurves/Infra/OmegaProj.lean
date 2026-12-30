module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.BdFinQuot
public import DrinfeldZilberPinkCurves.Proofs.Pullback
public import DrinfeldZilberPinkLowDim.Proofs.Projection

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:projection` with class control (helper for `prop:omega`, leaf O-OMEGA)

The proof of `prop:omega` applies `thm:curves` to the curve `Y_1 = closure f_J(X)` in the quotient
product `G_J` of [LD, Lemma 4.6]. `thm:curves` (`CurvesFiniteStmt`) needs `CrossHyp G_J`, so in the
one-isogeny-class case we need `G_J.cd.ℓ ≤ G.cd.ℓ`, which the frozen
`ZilberPinkLowDim.Proofs.Projection.projection_proof` does not record.

* `quotient_map_ncls`: adapted from `ZilberPinkLowDim.Proofs.Projection.quotient_map`
  (`ZilberPinkLowDim/Proofs/Projection.lean`), using `ZilberPinkCurves.BdFinQuot.quotient_map_cls`
  in place of `Infra.QuotientMap.normalized_quotient_map` and `Pullback.classCount_le` for the
  normalization, with the extra conclusion `GJ.cd.ℓ ≤ G.cd.ℓ`.
* `projection_ncls`: adapted from `ZilberPinkLowDim.Proofs.Projection.projection_strong`, with the
  extra conclusions `GJ.cd.ℓ ≤ G.cd.ℓ`, `z ∈ U` in the second alternative, and the generic fibre
  bound `dim Y_1 + dim F ≤ dim Y` for components `F` of fibres over `U`
  (`Projection.generic_fibre` with `A = Y_1`). The last conjunct of `projection_strong` is dropped.
-/

universe v w

namespace ZilberPinkCurves.OmegaProj

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial
  ZilberPinkLowDim
open ZilberPinkLowDim.Proofs.Projection (isZarClosed_preimage isIrred_closure_image generic_fibre
  closure_subset transl_zero' irred_subset_of_subset_biUnion')

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-- **The quotient map `f = f_N ∘ π` with class control.** Adapted from
`ZilberPinkLowDim.Proofs.Projection.quotient_map` (`ZilberPinkLowDim/Proofs/Projection.lean`), with
the extra conclusion `GJ.cd.ℓ ≤ G.cd.ℓ` (normalization: `Pullback.classCount_le`; quotient:
`BdFinQuot.quotient_map_cls`). -/
theorem quotient_map_ncls (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized GJ ∧ GJ.n + R.dim = G.n ∧
      (∀ x y : Fin G.n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb)) ∧
      (∀ (t : Fin G.n → Kb) (R' : G.RelSys), IsTorsion G Kb t →
        R.specialSet Kb ⊆ R'.specialSet Kb →
        ∃ (t₁ : Fin GJ.n → Kb) (R₁ : GJ.RelSys), IsTorsion GJ Kb t₁ ∧ R₁.dim + R.dim ≤ R'.dim ∧
          polyMap f Kb '' transl t (R'.specialSet Kb) ⊆ transl t₁ (R₁.specialSet Kb)) ∧
      (∀ (t₁ : Fin GJ.n → Kb) (R₁ : GJ.RelSys), IsTorsion GJ Kb t₁ →
        ∀ B : Set (Fin G.n → Kb), IsIrred B →
          B ⊆ polyMap f Kb ⁻¹' transl t₁ (R₁.specialSet Kb) →
          ∃ (t : Fin G.n → Kb) (R' : G.RelSys), IsTorsion G Kb t ∧ R'.dim ≤ R₁.dim + R.dim ∧
            B ⊆ transl t (R'.specialSet Kb)) ∧
      GJ.cd.ℓ ≤ G.cd.ℓ := by
  classical
  obtain ⟨Gn, _hn, π, hnorm, hφn, _hπp, hC⟩ := ZL6.pi_normalization_proof G hP hT
  obtain ⟨-, hadm, -⟩ := hC Kb
  have hHcl : ∀ {G' : ProdModule Fq Kb} (R' : G'.RelSys) (x : Fin G'.n → Kb),
      IsZarClosed (transl x (R'.specialSet Kb)) :=
    fun R' x => ZilberPink.Infra.isZarClosed_transl x ⟨R'.specialIdeal Kb, rfl⟩
  -- images of special subgroups under `π`
  have hspec : ∀ R' : G.RelSys, ∃ S : Gn.RelSys,
      polyMap π Kb '' R'.specialSet Kb = S.specialSet Kb ∧ S.dim = R'.dim := by
    intro R'
    obtain ⟨t, S, -, hS⟩ := hadm.image_special (R'.specialSet Kb)
      ⟨0, R', ZilberPink.Infra.isTorsion_zero, (AdmissibleProof.transl_zero _).symm⟩
    have h0 : (0 : Fin Gn.n → Kb) ∈ transl t (S.specialSet Kb) := by
      rw [← hS]
      exact ⟨0, (WeakZilberPink.special_isConnAlgSubgroup_proof G R').1.1.zero_mem,
        AdmissibleProof.map_zero' hadm⟩
    rw [AdmissibleProof.transl_eq_of_zero_mem S t h0] at hS
    refine ⟨S, hS, ?_⟩
    have := AdmissibleProof.varDim_image hadm (R'.specialSet Kb)
    rw [hS, AdmissibleProof.varDim_specialSet', AdmissibleProof.varDim_specialSet'] at this
    exact_mod_cast this
  obtain ⟨Rn, hRn, hRnd⟩ := hspec R
  obtain ⟨GJ, fN, hJnorm, hJdim, hlin, hsurj, ⟨Tn, hTnfin, hker⟩, hd1, hd2, -, hℓJ, -⟩ :=
    BdFinQuot.quotient_map_cls Gn hnorm Rn
  have hℓn : Gn.cd.ℓ ≤ G.cd.ℓ := by
    refine Pullback.classCount_le Gn G hnorm (fun i => G.cd.cls (Fin.cast _hn i)) (fun _ => addIdG)
      fun i => ?_
    have := hφn (Fin.cast _hn i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [this]
    exact isMorphG_id _ (G.cd.ψ_s _)
  have hNmap := ZilberPinkLowDim.normalized_map_proof hP hT Gn GJ hnorm hJnorm fN hlin hsurj
  let f : Fin GJ.n → MvPolynomial (Fin G.n) Kb := fun i => aeval π (fN i)
  have hf : ∀ x, polyMap f Kb x = polyMap fN Kb (polyMap π Kb x) := by
    intro x
    funext i
    exact aeval_bind₁ x π (fN i)
  have himgf : ∀ X, polyMap f Kb '' X = polyMap fN Kb '' (polyMap π Kb '' X) := by
    intro X
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hf x
  have hadd : ∀ x y : Fin G.n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y := by
    intro x y
    rw [hf, hf, hf, hadm.add, hlin.1]
  have hNsub : ∀ x y, polyMap fN Kb (x - y) = polyMap fN Kb x - polyMap fN Kb y := by
    intro x y
    have := hlin.1 (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hHn := (WeakZilberPink.special_isConnAlgSubgroup_proof Gn (C := Kb) Rn).1.1
  have hH := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R).1.1
  refine ⟨GJ, f, hJnorm, by rw [← hRnd, hJdim, _hn], hadd, ?_, ?_, ?_, hℓJ.trans hℓn⟩
  · -- the kernel
    set K := {x : Fin G.n → Kb | polyMap π Kb x = 0} with hK
    let σ := Function.surjInv hadm.surj
    refine ⟨(fun p => σ p.1 + p.2) '' (Tn ×ˢ K), (hTnfin.prod hadm.finite_ker).image _, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      rw [hf] at hx
      have hx' : polyMap π Kb x ∈ {y | polyMap fN Kb y = 0} := hx
      rw [hker] at hx'
      obtain ⟨tn, htn, hn, hhn, hxn⟩ := Set.mem_iUnion₂.1 hx'
      rw [← hRn] at hhn
      obtain ⟨h, hh, rfl⟩ := hhn
      refine ⟨σ tn + (x - σ tn - h), ⟨⟨tn, x - σ tn - h⟩, ⟨htn, ?_⟩, rfl⟩, h, hh, ?_⟩
      · show polyMap π Kb (x - σ tn - h) = 0
        rw [AdmissibleProof.map_sub hadm, AdmissibleProof.map_sub hadm,
          Function.surjInv_eq hadm.surj, ← hxn, add_sub_cancel_left, sub_self]
      · show σ tn + (x - σ tn - h) + h = x
        abel
    · rintro ⟨_, ⟨⟨tn, k⟩, ⟨htn, hk⟩, rfl⟩, h, hh, rfl⟩
      show polyMap f Kb (σ tn + k + h) = 0
      rw [hf, hadm.add, hadm.add, Function.surjInv_eq hadm.surj, show polyMap π Kb k = 0 from hk,
        add_zero]
      have : tn + polyMap π Kb h ∈ {y | polyMap fN Kb y = 0} := by
        rw [hker]
        refine Set.mem_iUnion₂.2 ⟨tn, htn, polyMap π Kb h, ?_, rfl⟩
        rw [← hRn]
        exact ⟨h, hh, rfl⟩
      exact this
  · -- images of special subvarieties
    intro t R' ht hRR'
    obtain ⟨S, hS, hSd⟩ := hspec R'
    have hRS : Rn.specialSet Kb ⊆ S.specialSet Kb := by
      rw [← hRn, ← hS]
      exact Set.image_mono hRR'
    have h1 := hd1 S hRS
    have hπS : IsSpecialVar Gn Kb (polyMap π Kb '' transl t (R'.specialSet Kb)) :=
      hadm.image_special _ ⟨t, R', ht, rfl⟩
    obtain ⟨t₁, R₁, ht₁, hR₁⟩ := hNmap.1 _ hπS
    refine ⟨t₁, R₁, ht₁, ?_, by rw [himgf, hR₁]⟩
    have hdimeq : varDim (polyMap fN Kb '' (polyMap π Kb '' transl t (R'.specialSet Kb))) =
        varDim (polyMap fN Kb '' S.specialSet Kb) := by
      rw [AdmissibleProof.image_transl hadm, hS]
      have : polyMap fN Kb '' transl (polyMap π Kb t) (S.specialSet Kb) =
          transl (polyMap fN Kb (polyMap π Kb t)) (polyMap fN Kb '' S.specialSet Kb) := by
        unfold transl
        rw [Set.image_image, Set.image_image]
        exact Set.image_congr fun x _ => hlin.1 _ x
      rw [this, WeakZilberPink.varDim_transl]
    rw [hR₁, OptimalProofs.varDim_transl_specialSet GJ t₁ R₁] at hdimeq
    rw [← hdimeq, AdmissibleProof.varDim_specialSet', hSd, hRnd] at h1
    exact_mod_cast h1
  · -- preimages of special subvarieties
    intro t₁ R₁ ht₁ B hB hBsub
    set M := transl t₁ (R₁.specialSet Kb) with hM
    have hYcl : IsZarClosed (polyMap fN Kb ⁻¹' M) := isZarClosed_preimage fN (hHcl R₁ t₁)
    have hZ' := isIrred_closure_image π hB
    have hπB : polyMap π Kb '' B ⊆ polyMap fN Kb ⁻¹' M := by
      rintro _ ⟨x, hx, rfl⟩
      have := hBsub hx
      rw [Set.mem_preimage, hf] at this
      exact this
    obtain ⟨Zc, hZc, hZ'Zc⟩ := WeakZilberPink.Optimal.exists_component_superset hYcl hZ'
      (WeakZilberPink.DimCoset.closure_subset hYcl hπB)
    obtain ⟨t', R'', ht', hZcEq⟩ := hNmap.2 M Zc ⟨t₁, R₁, ht₁, rfl⟩ hZc
    have h2 := hd2 M Zc hZc.1 hZc.2.1
    rw [hZcEq, OptimalProofs.varDim_transl_specialSet Gn t' R'',
      OptimalProofs.varDim_transl_specialSet GJ t₁ R₁, hRnd] at h2
    have hBcl : IsZarClosed (polyMap π Kb ⁻¹' Zc) := isZarClosed_preimage π hZc.1.1
    have hBY : B ⊆ polyMap π Kb ⁻¹' Zc := fun x hx =>
      hZ'Zc (zeroLocus_vanishingIdeal_le _ ⟨x, hx, rfl⟩)
    obtain ⟨Bc, hBc, hBBc⟩ := WeakZilberPink.Optimal.exists_component_superset hBcl hB hBY
    obtain ⟨t, R', ht, hBcEq⟩ := hadm.preimage_special Zc Bc ⟨t', R'', ht', hZcEq⟩ hBc
    refine ⟨t, R', ht, ?_, hBcEq ▸ hBBc⟩
    have h3 : varDim Bc ≤ varDim Zc := by
      rw [← AdmissibleProof.varDim_image hadm Bc]
      exact WeakZilberPink.varDim_mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact hBc.2.1 hx)
    rw [hBcEq, hZcEq, OptimalProofs.varDim_transl_specialSet G t R',
      OptimalProofs.varDim_transl_specialSet Gn t' R''] at h3
    have h3' : R'.dim ≤ R''.dim := by exact_mod_cast h3
    have h2' : R''.dim ≤ R₁.dim + R.dim := by exact_mod_cast h2
    omega

/-- **`lem:projection` with class control.** Adapted from
`ZilberPinkLowDim.Proofs.Projection.projection_strong` (`ZilberPinkLowDim/Proofs/Projection.lean`):
the quotient map comes from `quotient_map_ncls`, so `GJ.cd.ℓ ≤ G.cd.ℓ`; the second alternative
records `z ∈ U`; and `U` carries the generic fibre bound of `Projection.generic_fibre` for `A = Y_1`. -/
theorem projection_ncls (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (Y : Set (Fin G.n → Kb))
    (hY : IsIrred Y) (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb)
      (U : Set (Fin GJ.n → Kb)),
      GJ.cd.ℓ ≤ G.cd.ℓ ∧
      U ⊆ zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) ∧ U.Nonempty ∧
      IsZarClosed (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) \ U) ∧
      (∀ z ∈ U, ∀ F : Set (Fin G.n → Kb), IsComponentOf F (Y ∩ polyMap f Kb ⁻¹' {z}) →
        varDim (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y))) + varDim F ≤ varDim Y) ∧
      (∀ W ∈ optimalSet G Kb Y, R.IsClosureOf Kb W →
        W ⊆ Y \ (Y ∩ polyMap f Kb ⁻¹' U) ∨
          ∃ z : Fin GJ.n → Kb, z ∈ U ∧
            z ∈ optimalPoints GJ Kb (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y))) ∧
            IsComponentOf W (Y ∩ polyMap f Kb ⁻¹' {z})) := by
  classical
  obtain ⟨GJ, f, hnorm, hdim, hadd, ⟨T, hTfin, hker⟩, himg, hpre, hℓ⟩ :=
    quotient_map_ncls G hP hT R
  obtain ⟨U, hUY1, hUne, hUcl, hfib⟩ := generic_fibre f Y hY
  set Y1 := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) with hY1
  set H := R.specialSet Kb with hH
  have hHgrp : WeakZilberPink.IsAlgSubgroup H :=
    (WeakZilberPink.special_isConnAlgSubgroup_proof G R).1.1
  have hHcl : ∀ (R' : G.RelSys) (x : Fin G.n → Kb), IsZarClosed (transl x (R'.specialSet Kb)) :=
    fun R' x => ZilberPink.Infra.isZarClosed_transl x ⟨R'.specialIdeal Kb, rfl⟩
  -- `f(0) = 0`, `H ⊆ ker f`, `f` is constant on cosets of `H`
  have hf0 : polyMap f Kb 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    simpa using this
  have hsub : ∀ x y, polyMap f Kb (x - y) = polyMap f Kb x - polyMap f Kb y := by
    intro x y
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hHker : ∀ h ∈ H, polyMap f Kb h = 0 := by
    have h0 : (0 : Fin G.n → Kb) ∈ {x | polyMap f Kb x = 0} := hf0
    rw [hker] at h0
    obtain ⟨t0, ht0, h0t⟩ := Set.mem_iUnion₂.1 h0
    have heq := WeakZilberPink.WeakCIT.transl_eq_of_mem hHgrp h0t
    rw [transl_zero'] at heq
    intro h hh
    have : h ∈ {x | polyMap f Kb x = 0} := by
      rw [hker]
      exact Set.mem_iUnion₂.2 ⟨t0, ht0, heq ▸ hh⟩
    exact this
  have hconst : ∀ w x, x ∈ transl w H → polyMap f Kb x = polyMap f Kb w := by
    intro w x hx
    rw [WeakZilberPink.WeakCIT.mem_transl_iff] at hx
    have := hsub x w
    rw [hHker _ hx] at this
    exact (sub_eq_zero.1 this.symm)
  -- an irreducible subset of a fibre through `w` lies in `w + H`
  have hfibre : ∀ (w : Fin G.n → Kb) (F : Set (Fin G.n → Kb)), IsIrred F → w ∈ F →
      F ⊆ polyMap f Kb ⁻¹' {polyMap f Kb w} → F ⊆ transl w H := by
    intro w F hF hwF hFf
    have hcov : F ⊆ ⋃ t ∈ hTfin.toFinset, transl (w + t) H := by
      intro x hx
      have hx0 : x - w ∈ {x | polyMap f Kb x = 0} := by
        show polyMap f Kb (x - w) = 0
        rw [hsub, hFf hx, sub_self]
      rw [hker] at hx0
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx0
      refine Set.mem_iUnion₂.2 ⟨t, hTfin.mem_toFinset.2 ht, ?_⟩
      rw [WeakZilberPink.WeakCIT.mem_transl_iff] at hxt ⊢
      rwa [sub_add_eq_sub_sub]
    obtain ⟨t, -, hFt⟩ := irred_subset_of_subset_biUnion' hF hTfin.toFinset _
      (fun t _ => hHcl R (w + t)) hcov
    rw [← WeakZilberPink.WeakCIT.transl_eq_of_mem hHgrp (hFt hwF)] at hFt
    exact hFt
  have hdimS := fun (S : Set (Fin G.n → Kb)) => OptimalProofs.specialDim_spec G S
  refine ⟨GJ, f, U, hℓ, hUY1, hUne, hUcl, ?_, ?_⟩
  · intro z hzU F hF
    obtain ⟨B, hB, hFB, hBsub, hBdim⟩ := hfib z hzU F hF Y1 (isIrred_closure_image f hY)
      (hUY1 hzU) subset_rfl
    exact hBdim.trans (WeakZilberPink.varDim_mono (hBsub.trans Set.inter_subset_left))
  · intro W hWopt hWR
    obtain ⟨w, hwW, hWw⟩ := hWR.1
    set z := polyMap f Kb w with hz
    have hfW : polyMap f Kb '' W = {z} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hconst w x (hWw hx)
      · rintro rfl
        exact ⟨w, hwW, rfl⟩
    by_cases hmeet : W ⊆ Y \ (Y ∩ polyMap f Kb ⁻¹' U)
    · exact Or.inl hmeet
    right
    obtain ⟨x, hxW, hx⟩ := Set.not_subset.1 hmeet
    have hxY : x ∈ Y := hWopt.2.1 hxW
    have hzU : z ∈ U := by
      by_contra hzU
      refine hx ⟨hxY, fun hx' => hzU ?_⟩
      have : polyMap f Kb x = z := hconst w x (hWw hxW)
      exact this ▸ hx'.2
    -- `⟨W⟩ = t' + H_{R'}`, and `w + H ⊆ ⟨W⟩`
    obtain ⟨t', R', ht', hR', hWS⟩ := hdimS W
    have hHR' : H ⊆ R'.specialSet Kb := closure_subset G hWR hWS
    have hwS : transl w H ⊆ transl t' (R'.specialSet Kb) := by
      rw [← WeakZilberPink.WeakCIT.transl_eq_of_mem
        (WeakZilberPink.special_isConnAlgSubgroup_proof G R').1.1 (hWS hwW)]
      exact Set.image_mono hHR'
    obtain ⟨dW, hdW⟩ := ZilberPink.Infra.varDim_irred_nat hWopt.1
    have hcomp : IsComponentOf W (Y ∩ polyMap f Kb ⁻¹' {z}) := by
      refine ⟨hWopt.1, fun y hy => ⟨hWopt.2.1 hy, hconst w y (hWw hy)⟩, fun F hF hWF hFsub => ?_⟩
      have hFw : F ⊆ transl w H := hfibre w F hF (hWF hwW) fun y hy => (hFsub hy).2
      have hsF : specialDim G Kb F ≤ specialDim G Kb W := by
        rw [← hR']
        exact OptimalProofs.specialDim_le G ht' (hFw.trans hwS)
      by_contra hne
      have hopt := hWopt.2.2 F hF hWF (hFsub.trans Set.inter_subset_left) hne
      obtain ⟨dF, hdF⟩ := ZilberPink.Infra.varDim_irred_nat hF
      have hmono := WeakZilberPink.varDim_mono hWF
      rw [hdW, hdF] at hopt hmono
      have h1 : specialDim G Kb W + dF < specialDim G Kb F + dW := by exact_mod_cast hopt
      have h2 : dW ≤ dF := by exact_mod_cast hmono
      omega
    refine ⟨z, hzU, ⟨WeakZilberPink.Anomalous.isIrred_singleton z,
      Set.singleton_subset_iff.2 (hUY1 hzU), fun A hA hzA hAY1 hne => ?_⟩, hcomp⟩
    have hzA' : z ∈ A := hzA rfl
    rw [OptimalProofs.varDim_singleton]
    by_contra hcon
    obtain ⟨dA, hdA⟩ := ZilberPink.Infra.varDim_irred_nat hA
    have hlt := ZilberPink.Infra.varDim_lt_of_ssubset (WeakZilberPink.Anomalous.isIrred_singleton z) hA
      (ssubset_of_subset_of_ne hzA (Ne.symm hne))
    rw [OptimalProofs.varDim_singleton, hdA] at hlt
    have hdA1 : 0 < dA := by exact_mod_cast hlt
    rw [hdA, add_zero] at hcon
    have hcon' : specialDim GJ Kb A ≤ specialDim GJ Kb {z} + dA := by
      have := not_lt.1 hcon
      exact_mod_cast this
    obtain ⟨B, hB, hWB, hBsub, hBdim⟩ := hfib z hzU W hcomp A hA hzA' hAY1
    obtain ⟨dB, hdB⟩ := ZilberPink.Infra.varDim_irred_nat hB
    rw [hdA, hdW, hdB] at hBdim
    have hBdim' : dA + dW ≤ dB := by exact_mod_cast hBdim
    -- `dim ⟨B⟩ ≤ dim ⟨A⟩ + dim J`
    obtain ⟨t₁, R₁, ht₁, hR₁, hAS⟩ := OptimalProofs.specialDim_spec GJ A
    obtain ⟨t'', R'', ht'', hR'', hBS⟩ := hpre t₁ R₁ ht₁ B hB
      fun y hy => hAS (hBsub hy).2
    have hsB : specialDim G Kb B ≤ specialDim GJ Kb A + R.dim := by
      rw [← hR₁]
      exact (OptimalProofs.specialDim_le G ht'' hBS).trans hR''
    -- `dim ⟨z⟩ + dim J ≤ dim ⟨W⟩`
    obtain ⟨t₂, R₂, ht₂, hR₂, himgS⟩ := himg t' R' ht' hHR'
    have hsz : specialDim GJ Kb {z} ≤ R₂.dim :=
      OptimalProofs.specialDim_le GJ ht₂
        (Set.singleton_subset_iff.2 (himgS ⟨w, hWS hwW, rfl⟩))
    have hBW : B ≠ W := by
      rintro rfl
      rw [hdW] at hdB
      have : dW = dB := by exact_mod_cast hdB
      omega
    have hopt := hWopt.2.2 B hB hWB (hBsub.trans Set.inter_subset_left) hBW
    rw [hdW, hdB] at hopt
    have hopt' : specialDim G Kb W + dB < specialDim G Kb B + dW := by exact_mod_cast hopt
    omega

end

end ZilberPinkCurves.OmegaProj
