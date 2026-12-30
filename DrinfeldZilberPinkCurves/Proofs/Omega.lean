module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.OmegaProj
public import DrinfeldZilberPinkLowDim.Proofs.Descent

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `prop:omega` (leaf O-OMEGA of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Proposition 9.1 (`prop:omega`) and its proof (Section 9). Target:
`omega_finite_of_deps (hcur : CurvesFiniteStmt Fq Kb) : OmegaFiniteStmt Fq Kb`.

## Route

Let `C ⊆ Ω^n` be an irreducible curve and `X = 𝒱` its `k̄`-closure
(`ZilberPinkLowDim.Proofs.Descent.kbClosure`).

* `optimal_divisors_finite` (the "`J_M ∈ Σ(X)`, Lemma 4.6, `thm:curves`" part of the proof): for an
  irreducible `X` over `k̄`, the optimal `M ∈ Opt(X)` with `M ≠ X` and `dim X ≤ dim M + 1` are
  finitely many.
  `J_M` ranges over the finite `Σ(X)` (`Projection.optimal_closure_finite`). For each `J = H_R`
  `OmegaProj.projection_ncls` gives `f_J`, `Y_1 = closure f_J(X)` and an open `U ⊆ Y_1`. Either `M`
  lies in the proper closed `X ∩ f_J⁻¹(Y_1 ∖ U)`, so `M` is one of its components (dimension), or `M`
  is a component of `X ∩ f_J⁻¹(z)` with `z ∈ U ∩ Opt₀(Y_1)`; then the generic fibre bound gives
  `dim Y_1 ≤ 1`, and `Opt₀(Y_1)` is finite (`thm:curves` for `Y_1 ⊆ G_J`, with
  `CrossHyp G_J` from `G_J.cd.ℓ ≤ G.cd.ℓ`, or `Y_1` is a point).
* `descent_step_dim`: adapted from `ZilberPinkLowDim.Proofs.Descent.descent_step`, which needs
  finiteness of all of `Opt(𝒱)`; the same argument only uses the members `W^* ≠ 𝒱` with
  `dim 𝒱 ≤ dim W^* + dim V` (the manuscript's "`dim Z ≥ e`", from `exceptional_family`).
* `omega_finite_of_deps`: for a curve, the proper irreducible subsets are points, so `Opt(C)` lies
  in `{C}` and finitely many points.
-/

universe u v w z

namespace ZilberPinkCurves.Omega

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial
  ZilberPinkLowDim
open ZilberPinkLowDim.Proofs.Descent (kbClosure isIrred_kbClosure)

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- An irreducible `M ⊆ X ∩ D` with `dim X ≤ dim M + 1`, `D` closed and `X ⊄ D`, is a component
of `X ∩ D`. -/
theorem isComponentOf_of_divisor {n : ℕ} {X D M : Set (Fin n → Kb)} (hX : IsIrred X)
    (hD : IsZarClosed D) (hXD : ¬ X ⊆ D) (hM : IsIrred M) (hMX : M ⊆ X) (hMD : M ⊆ D)
    (hdim : varDim X ≤ varDim M + 1) : IsComponentOf M (X ∩ D) := by
  refine ⟨hM, Set.subset_inter hMX hMD, fun E hE hME hEsub => ?_⟩
  by_contra hne
  have hEX : E ≠ X := fun h => hXD (h ▸ hEsub.trans Set.inter_subset_right)
  have h1 := ZilberPink.Infra.varDim_lt_of_ssubset hE hX
    (ssubset_of_subset_of_ne (hEsub.trans Set.inter_subset_left) hEX)
  have h2 := ZilberPink.Infra.varDim_lt_of_ssubset hM hE
    (ssubset_of_subset_of_ne hME (Ne.symm hne))
  obtain ⟨a, ha⟩ := ZilberPink.Infra.varDim_irred_nat hX
  obtain ⟨b, hb⟩ := ZilberPink.Infra.varDim_irred_nat hE
  obtain ⟨c, hc⟩ := ZilberPink.Infra.varDim_irred_nat hM
  rw [ha, hb] at h1
  rw [hb, hc] at h2
  rw [ha, hc] at hdim
  have : b < a := by exact_mod_cast h1
  have : c < b := by exact_mod_cast h2
  have : a ≤ c + 1 := by exact_mod_cast hdim
  omega

/-- `X ⊄ f⁻¹(Y_1 ∖ U)` for `Y_1 = closure f(X)` and nonempty `U ⊆ Y_1` with `Y_1 ∖ U` closed. -/
theorem not_subset_preimage_diff {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb)
    {X : Set (Fin n → Kb)} {U : Set (Fin m → Kb)}
    (hU : U ⊆ zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' X))) (hUne : U.Nonempty)
    (hUcl : IsZarClosed (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' X)) \ U)) :
    ¬ X ⊆ polyMap f Kb ⁻¹' (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' X)) \ U) := by
  intro h
  obtain ⟨u, hu⟩ := hUne
  have := WeakZilberPink.DimCoset.closure_subset hUcl (Set.image_subset_iff.2 h) (hU hu)
  exact this.2 hu

/-- **Optimal divisors are finite** (proof of `prop:omega`, case `e ≥ 1`: "`J_M ∈ Σ(X)`", [LD,
Lemma 4.6] and `thm:curves` for `Y_1`). For irreducible `X` over `k̄`, finitely many
`M ∈ Opt(X)` have `M ≠ X` and `dim X ≤ dim M + 1`. -/
theorem optimal_divisors_finite (hcur : CurvesFiniteStmt.{v, w, z} Fq Kb)
    (G : ProdModule Fq Kb) {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : H_Siu2 Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hZO : H_ZywinaOpen Fq Kb)
    (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) :
    {M | M ∈ optimalSet G Kb X ∧ M ≠ X ∧ varDim X ≤ varDim M + 1}.Finite := by
  classical
  obtain ⟨dX, hdX⟩ := ZilberPink.Infra.varDim_irred_nat hX
  -- `thm:curves` for an irreducible `Y` of dimension `≤ 1` in any product with `CrossHyp`
  have hlow : ∀ (G' : ProdModule Fq Kb), CrossHyp Fq Kb G' → ∀ Y : Set (Fin G'.n → Kb), IsIrred Y →
      varDim Y ≤ 1 → (optimalSet G' Kb Y).Finite := by
    intro G' hcr Y hY hY1
    by_cases h1 : (1 : WithBot ℕ∞) ≤ varDim Y
    · exact hcur G' (Ki := Ki) hP hT hSiu hPR hBG hBK hZO hZS hcr Y hY (le_antisymm hY1 h1)
    · obtain ⟨y, rfl⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hY h1
      refine (Set.finite_singleton ({y} : Set (Fin G'.n → Kb))).subset fun W hW => ?_
      rcases Set.subset_singleton_iff_eq.1 hW.2.1 with h | h
      · exact absurd h (WeakZilberPink.Optimal.irred_nonempty hW.1).ne_empty
      · exact h
  obtain ⟨Sig, hSigfin, hSig⟩ := Proofs.Projection.optimal_closure_finite G hP hT X hX
  choose GJ f U hℓ hUY1 hUne hUcl hfibd halt using
    fun R : G.RelSys => OmegaProj.projection_ncls G hP hT X hX R
  -- the candidates for a fixed `J_M = H_R`
  let S : G.RelSys → Set (Set (Fin G.n → Kb)) := fun R =>
    {M | IsComponentOf M (X ∩ polyMap (f R) Kb ⁻¹'
      (zeroLocus Kb (vanishingIdeal Kb (polyMap (f R) Kb '' X)) \ U R))} ∪
      ⋃ z ∈ {z | z ∈ optimalPoints (GJ R) Kb
          (zeroLocus Kb (vanishingIdeal Kb (polyMap (f R) Kb '' X))) ∧
          varDim (zeroLocus Kb (vanishingIdeal Kb (polyMap (f R) Kb '' X))) ≤ 1},
        {M | IsComponentOf M (X ∩ polyMap (f R) Kb ⁻¹' {z})}
  refine (hSigfin.biUnion (t := S) fun R _ => ?_).subset ?_
  · refine (ZilberPink.Infra.setOf_isComponentOf_finite (ZilberPink.Infra.isZarClosed_inter hX.1
      (Proofs.Projection.isZarClosed_preimage (f R) (hUcl R)))).union ?_
    have hZ : {z | z ∈ optimalPoints (GJ R) Kb
          (zeroLocus Kb (vanishingIdeal Kb (polyMap (f R) Kb '' X))) ∧
          varDim (zeroLocus Kb (vanishingIdeal Kb (polyMap (f R) Kb '' X))) ≤ 1}.Finite := by
      by_cases h : varDim (zeroLocus Kb (vanishingIdeal Kb (polyMap (f R) Kb '' X))) ≤ 1
      · have hcr : CrossHyp Fq Kb (GJ R) := by
          rcases hcross with hc | hc
          · exact Or.inl ((hℓ R).trans hc)
          · exact Or.inr hc
        exact (Proofs.Projection.optimalPoints_finite (GJ R) (hlow (GJ R) hcr _
          (Proofs.Projection.isIrred_closure_image (f R) hX) h)).subset fun z hz => hz.1
      · exact Set.finite_empty.subset fun z hz => h hz.2
    exact hZ.biUnion fun z _ => ZilberPink.Infra.setOf_isComponentOf_finite
      (ZilberPink.Infra.isZarClosed_inter hX.1 (Proofs.Projection.isZarClosed_preimage (f R)
        (WeakZilberPink.Anomalous.isIrred_singleton z).1))
  · rintro M ⟨hMopt, hMX, hMdim⟩
    obtain ⟨R, hR, hMR⟩ := hSig M hMopt
    refine Set.mem_biUnion hR ?_
    rcases halt R M hMopt hMR with h | ⟨z, hzU, hzopt, hcomp⟩
    · left
      refine isComponentOf_of_divisor hX (Proofs.Projection.isZarClosed_preimage (f R) (hUcl R))
        (not_subset_preimage_diff (f R) (hUY1 R) (hUne R) (hUcl R)) hMopt.1 hMopt.2.1 ?_ hMdim
      intro x hx
      exact ⟨MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨x, hMopt.2.1 hx, rfl⟩,
        fun hu => (h hx).2 ⟨hMopt.2.1 hx, hu⟩⟩
    · right
      refine Set.mem_biUnion (x := z) ⟨hzopt, ?_⟩ hcomp
      have hb := hfibd R z hzU M hcomp
      obtain ⟨a, ha⟩ := ZilberPink.Infra.varDim_irred_nat
        (Proofs.Projection.isIrred_closure_image (f R) hX)
      obtain ⟨c, hc⟩ := ZilberPink.Infra.varDim_irred_nat hMopt.1
      rw [ha, hc, hdX] at hb
      rw [hdX, hc] at hMdim
      rw [ha]
      have : a + c ≤ dX := by exact_mod_cast hb
      have : dX ≤ c + 1 := by exact_mod_cast hMdim
      exact_mod_cast (show a ≤ 1 by omega)

/-- **Main step of `prop:omega`**, adapted from `ZilberPinkLowDim.Proofs.Descent.descent_step`
(`ZilberPinkLowDim/Proofs/Descent.lean`): the hypothesis "`Opt(𝒱)` finite" is weakened to the
finiteness of the `W^* ∈ Opt(𝒱)`, `W^* ≠ 𝒱`, with `dim 𝒱 ≤ dim W^* + dim V`; these are the only
members the argument produces (`dim W^* ≥ dim Z_W ≥ dim W + dim 𝒱 - dim V` by
`exceptional_family`). -/
theorem descent_step_dim (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hPv : H_Pink.{v} Fq) (hTv : H_Tate.{v} Fq)
    (V : Set (Fin G.n → C)) (hV : IsIrred V)
    (hfin : {B | B ∈ optimalSet G Kb (kbClosure (Kb := Kb) V) ∧ B ≠ kbClosure (Kb := Kb) V ∧
      varDim (kbClosure (Kb := Kb) V) ≤ varDim B + varDim V}.Finite) :
    ∃ 𝒱 : Set (Set (Fin G.n → C)), 𝒱.Finite ∧ (∀ V' ∈ 𝒱, IsIrred V' ∧ V' ⊆ V ∧ V' ≠ V) ∧
      ∀ W ∈ optimalSet G C V, W ≠ V → ∃ V' ∈ 𝒱, W ⊆ V' := by
  classical
  obtain ⟨𝓔, h𝓔fin, h𝓔, hdim⟩ := Proofs.Descent.exceptional_family (Kb := Kb) V hV
  set KV := kbClosure (Kb := Kb) V with hKV
  have hKVirr : IsIrred KV := isIrred_kbClosure hV
  -- the components of `V ∩ W^*_Ω` for the divisors `W^*` of `hfin`
  let comps : Set (Fin G.n → Kb) → Set (Set (Fin G.n → C)) := fun B =>
    {V' | IsComponentOf V' (V ∩ Proofs.Descent.bc C B)}
  refine ⟨𝓔 ∪ ⋃ B ∈ {B | B ∈ optimalSet G Kb KV ∧ B ≠ KV ∧ varDim KV ≤ varDim B + varDim V},
    comps B, ?_, ?_, ?_⟩
  · refine h𝓔fin.union (hfin.biUnion fun B _ => ?_)
    exact ZilberPink.Infra.setOf_isComponentOf_finite (ZilberPink.Infra.isZarClosed_inter hV.1
      (ZilberPinkLowDim.Infra.GeomIrred.isZarClosed_zeroLocus_vanishingIdeal_ext B))
  · rintro V' (hV' | hV')
    · exact h𝓔 V' hV'
    · obtain ⟨B, ⟨hBopt, hBne, -⟩, hV'B⟩ := Set.mem_iUnion₂.1 hV'
      refine ⟨hV'B.1, hV'B.2.1.trans Set.inter_subset_left, fun h => ?_⟩
      have hsub : V ⊆ Proofs.Descent.bc C B := fun z hz => (hV'B.2.1 (h ▸ hz)).2
      exact Proofs.Descent.not_subset_bc G hBopt.1.1 hBopt.2.1 hBne hsub
  intro W hWopt hWV
  by_cases hE : ∃ E ∈ 𝓔, W ⊆ E
  · obtain ⟨E, hE, hWE⟩ := hE
    exact ⟨E, Or.inl hE, hWE⟩
  push Not at hE
  have hWirr : IsIrred W := hWopt.1
  have hWsub : W ⊆ V := hWopt.2.1
  have hd := hdim W hWirr hWsub hE
  set ZW := kbClosure (Kb := Kb) W with hZW
  have hZWirr : IsIrred ZW := isIrred_kbClosure hWirr
  have hZWKV : ZW ⊆ KV := Proofs.Descent.kbClosure_subset hKVirr.1
    (hWsub.trans (Proofs.Descent.subset_bc_kbClosure hV))
  have hne : {d | ∃ (t : Fin G.n → Kb) (R : G.RelSys), IsTorsion G Kb t ∧ R.dim = d ∧
      ZW ⊆ transl t (R.specialSet Kb)}.Nonempty := by
    refine ⟨_, 0, ProdModule.RelSys.lieAll, ZilberPink.Infra.isTorsion_zero, rfl, ?_⟩
    rw [WeakZilberPink.WeakCIT.specialSet_lieAll G]
    intro x _
    exact ⟨x, Set.mem_univ _, zero_add x⟩
  obtain ⟨t, R, ht, hR, hZWS⟩ := Nat.sInf_mem hne
  obtain ⟨X, hXc, hZWX⟩ := WeakZilberPink.Optimal.exists_component_superset
    (ZilberPink.Infra.isZarClosed_inter_transl_specialSet G Kb hKVirr.1 t R) hZWirr
    (Set.subset_inter hZWKV hZWS)
  have hXirr : IsIrred X := hXc.1
  have hXKV : X ⊆ KV := hXc.2.1.trans Set.inter_subset_left
  have hsX : specialDim G Kb X ≤ specialDim G Kb ZW :=
    Nat.sInf_le ⟨t, R, ht, hR, hXc.2.1.trans Set.inter_subset_right⟩
  obtain ⟨dV, hdV⟩ := ZilberPink.Infra.varDim_irred_nat hV
  obtain ⟨dW, hdW⟩ := ZilberPink.Infra.varDim_irred_nat hWirr
  obtain ⟨dKV, hdKV⟩ := ZilberPink.Infra.varDim_irred_nat hKVirr
  obtain ⟨dZ, hdZ⟩ := ZilberPink.Infra.varDim_irred_nat hZWirr
  obtain ⟨dX, hdX⟩ := ZilberPink.Infra.varDim_irred_nat hXirr
  have hsW : specialDim G Kb ZW = specialDim G C W :=
    Proofs.Descent.specialDim_kbClosure_eq G hP hT hPv hTv W hWirr
  have hsV : specialDim G Kb KV = specialDim G C V :=
    Proofs.Descent.specialDim_kbClosure_eq G hP hT hPv hTv V hV
  rw [hdW, hdKV, hdZ, hdV] at hd
  have hd' : dW + dKV ≤ dZ + dV := by exact_mod_cast hd
  have hZX : dZ ≤ dX := by
    have := WeakZilberPink.varDim_mono hZWX
    rw [hdZ, hdX] at this
    exact_mod_cast this
  have hopt := hWopt.2.2 V hV hWsub subset_rfl (Ne.symm hWV)
  rw [hdW, hdV] at hopt
  have hopt' : specialDim G C W + dV < specialDim G C V + dW := by exact_mod_cast hopt
  have hXlt : specialDim G Kb X + dKV < specialDim G Kb KV + dX := by omega
  let P : Set (Fin G.n → Kb) → Prop := fun W' => IsIrred W' ∧ X ⊆ W' ∧ W' ⊆ KV ∧
    (specialDim G Kb W' : WithBot ℕ∞) + dX ≤ (specialDim G Kb X : WithBot ℕ∞) + varDim W'
  obtain ⟨Ws, hXWs, hPWs, hmax⟩ := ZilberPink.Infra.exists_maximal_superset P (fun _ h => h.1)
    (show P X from ⟨hXirr, subset_rfl, hXKV, by rw [hdX]⟩)
  obtain ⟨hWsirr, -, hWsKV, hWsδ⟩ := hPWs
  obtain ⟨dWs, hdWs⟩ := ZilberPink.Infra.varDim_irred_nat hWsirr
  rw [hdWs] at hWsδ
  have hWsδ' : specialDim G Kb Ws + dX ≤ specialDim G Kb X + dWs := by exact_mod_cast hWsδ
  have hWsopt : Ws ∈ optimalSet G Kb KV := by
    refine ⟨hWsirr, hWsKV, fun W'' hW''irr hWsW'' hW''KV hne'' => ?_⟩
    by_contra hcon
    obtain ⟨d'', hd''⟩ := ZilberPink.Infra.varDim_irred_nat hW''irr
    rw [hd'', hdWs] at hcon
    have hcon' : specialDim G Kb W'' + dWs ≤ specialDim G Kb Ws + d'' := by
      have := not_lt.1 hcon
      exact_mod_cast this
    have hP'' : P W'' := ⟨hW''irr, hXWs.trans hWsW'', hW''KV, by
      rw [hd'']; exact_mod_cast (show specialDim G Kb W'' + dX ≤ specialDim G Kb X + d'' by omega)⟩
    exact hne'' (hmax W'' hP'' hWsW'')
  have hWsne : Ws ≠ KV := by
    rintro rfl
    rw [hdKV] at hdWs
    have : dWs = dKV := by exact_mod_cast hdWs.symm
    omega
  -- `dim 𝒱 ≤ dim W^* + dim V`
  have hXWsd : dX ≤ dWs := by
    have := WeakZilberPink.varDim_mono hXWs
    rw [hdX, hdWs] at this
    exact_mod_cast this
  have hWsdim : varDim KV ≤ varDim Ws + varDim V := by
    rw [hdKV, hdWs, hdV]
    exact_mod_cast (show dKV ≤ dWs + dV by omega)
  have hWWs : W ⊆ V ∩ Proofs.Descent.bc C Ws :=
    Set.subset_inter hWsub ((Proofs.Descent.subset_bc_kbClosure hWirr).trans
      (Proofs.Descent.bc_mono C (hZWX.trans hXWs)))
  obtain ⟨V', hV'c, hWV'⟩ := WeakZilberPink.Optimal.exists_component_superset
    (ZilberPink.Infra.isZarClosed_inter hV.1
      (ZilberPinkLowDim.Infra.GeomIrred.isZarClosed_zeroLocus_vanishingIdeal_ext Ws))
    hWirr hWWs
  exact ⟨V', Or.inr (Set.mem_biUnion (x := Ws) ⟨hWsopt, hWsne, hWsdim⟩ hV'c), hWV'⟩

/-- **`prop:omega`** from `thm:curves`. -/
theorem omega_finite_of_deps (hcur : CurvesFiniteStmt.{v, w, z} Fq Kb) :
    OmegaFiniteStmt.{u, v, w, z} Fq Kb := by
  intro Ki _ _ _ _ _ _ hP hT hPv hTv hSiu hPR hBG hBK hZO hZS G hcross C _ _ _ Cv hC hd
  have hfin := optimal_divisors_finite hcur G hPv hTv hSiu hPR hBG hBK hZO hZS hcross
    (kbClosure (Kb := Kb) Cv) (isIrred_kbClosure hC)
  obtain ⟨𝒱, h𝒱fin, h𝒱, hcov⟩ := descent_step_dim G hP hT hPv hTv Cv hC (by rw [hd]; exact hfin)
  refine ((Set.finite_singleton Cv).union h𝒱fin).subset ?_
  intro W hW
  by_cases hWC : W = Cv
  · exact Or.inl hWC
  obtain ⟨V', hV', hWV'⟩ := hcov W hW hWC
  obtain ⟨hV'irr, hV'C, hV'ne⟩ := h𝒱 V' hV'
  right
  by_cases hne : W = V'
  · exact hne ▸ hV'
  exfalso
  -- `V' ⊊ C` is a point, and `W ⊊ V'` would have negative dimension
  have h1 := ZilberPink.Infra.varDim_lt_of_ssubset hV'irr hC (ssubset_of_subset_of_ne hV'C hV'ne)
  have h2 := ZilberPink.Infra.varDim_lt_of_ssubset hW.1 hV'irr (ssubset_of_subset_of_ne hWV' hne)
  obtain ⟨a, ha⟩ := ZilberPink.Infra.varDim_irred_nat hW.1
  obtain ⟨b, hb⟩ := ZilberPink.Infra.varDim_irred_nat hV'irr
  rw [hd, hb] at h1
  rw [ha, hb] at h2
  have : b < 1 := by exact_mod_cast h1
  have : a < b := by exact_mod_cast h2
  omega

end

end ZilberPinkCurves.Omega
