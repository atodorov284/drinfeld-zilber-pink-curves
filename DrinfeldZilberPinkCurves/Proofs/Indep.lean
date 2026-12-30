module

public import DrinfeldZilberPinkCurves.Infra.IndepRho

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `prop:indep`: independence over the skew field (leaf I-INDEP)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Proposition 6.5 (`prop:indep`, `main.tex` l. 345-360). Target: `indep_of_deps`, the frozen type
`IndepStmt` from `CommutantStmt` (`lem:commutant`) and `CrossblockStmt` (`lem:crossblock`).

## Route (deviation P-INDEP, recorded in `MANUSCRIPT_ISSUES.md`)

Relations are rows `R' : ι → k̄((τ_0^{-1}))` (`LF p Kb`) with `R'[x] = 0`, i.e. `IsZeroInCompl` of the
diagonal image `dgL R'` in `𝕃`. Instead of the reduced echelon basis of `ℛ` we take a nonzero relation
`R` of **minimal support**, normalized at one index `i` of its support (`exists_min_rel`). Every
relation supported in `supp R` with `i`-entry `0` vanishes. Hence
1. (`rel_galois`, `perf_of_fixed`) `σR = R` for every `σ ∈ Aut(k̄/K)`, so `R` has coefficients in
   `K^perf`;
2. (`rel_rho`, the analytic heart = the Hasse-derivative/truncation paragraph of the paper) `R D_σ`
   is a relation for every `σ` of Weil degree `0`, so `R D_σ = ρ_i(σ) R`;
3. `CommutantStmt` and `CrossblockStmt` (with `K'' = K`) make `R` a relation over `E_{λ,∞}` in the
   block of `i`, against the hypothesis `hind`.
-/

universe v w

namespace ZilberPinkCurves.Indep

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

/-! ## 3. The proposition -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`prop:indep`** from `lem:commutant` and `lem:crossblock`. -/
theorem indep_of_deps (hcomm : CommutantStmt Fq Kb) (hcross : CrossblockStmt Fq Kb) :
    IndepStmt Fq Kb := by
  intro p _ _ _ w G hZO hZS hcr hq U M hU hG hmax K hK ι _ blk Λ hΛ x hx hxh hind R hRD hR
  classical
  by_contra hR0
  choose R' hR' using fun l => exists_dgL_preimage p U (R l) (hRD l)
  have hRel : Rel Fq p U M x R' := by
    unfold Rel
    have : (fun l => dgL p U (R' l)) = R := funext hR'
    rw [this]; exact hR
  have hR'0 : R' ≠ 0 := by
    rintro rfl
    apply hR0
    funext l
    rw [← hR' l]
    simp
  have hxK : ∀ l, x l ∈ upowOf U (K : Set Kb) := by
    intro l
    obtain ⟨a, ha, hae⟩ := hx l
    exact ⟨a, ha, hae.mono fun n hn => (hΛ l).1 hn⟩
  obtain ⟨Rm, i, hRm, hRi, hmin⟩ := exists_min_rel (Rel Fq p U M x)
    (rel_sub p U M hU x) (rel_smul p U M hU x hxh) R' hRel hR'0
  -- Galois invariance: coefficients in `K^perf`
  have hfix : ∀ σ : Kb ≃ₐ[K] Kb, ∀ l, galC p σ (Rm l) = Rm l := by
    intro σ
    have h := hmin (fun l => galC p σ (Rm l) - Rm l)
      (rel_sub p U M hU x _ _ (rel_galois p U M K x hxK σ Rm hRm) hRm)
      (by intro l hl; simp [hl]) (by simp [hRi])
    intro l
    exact sub_eq_zero.1 (congrFun h l)
  have hperf : ∀ l k, (Rm l).coeff k ∈ perfSet Fq Kb p K := by
    intro l k
    refine perf_of_fixed p K _ fun σ => ?_
    have := congrArg (fun f : LF p Kb => f.coeff k) (hfix σ l)
    simpa using this
  -- admissible series and the intertwining relation
  choose Zc hZc using fun lam => Sec9UniformizerFrozen.uniformizer_proof G hG K hK lam
  have hint : ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 → ∀ l,
      Rm l * embedL p w Kb (rho p w (Zc (blk l)) σ 0) =
        embedL p w Kb (rho p w (Zc (blk i)) σ 0) * Rm l := by
    intro σ hσ
    have h1 := rel_rho p U w hq M hU G hG hmax K hK Zc hZc blk Λ hΛ x hx hxh Rm hperf hRm σ hσ
    have h2 := rel_smul p U M hU x hxh (embedL p w Kb (rho p w (Zc (blk i)) σ 0)) Rm hRm
    have h := hmin _ (rel_sub p U M hU x _ _ h1 h2) (by intro l hl; simp [hl])
      (by simp [hRi])
    intro l
    exact sub_eq_zero.1 (congrFun h l)
  -- `lem:commutant` in the block of `i`, `lem:crossblock` in the others
  have hsame : ∀ l, blk l = blk i →
      ∃ c : Einf G (blk i), Rm l = embedL p w Kb (skewOf (thetaCoeff G c)) := by
    intro l hl
    exact hcomm p w G hZO hZS hq hG hmax K hK (blk i) (Zc (blk i)) (hZc (blk i)) K le_rfl hK.1
      (Rm l) (fun σ hσ => by have := hint σ hσ l; rw [hl] at this; exact this)
  have hother : ∀ l, blk l ≠ blk i → Rm l = 0 := by
    intro l hl
    obtain ⟨i', hi'⟩ := G.cd.cls_surj (blk i)
    obtain ⟨j', hj'⟩ := G.cd.cls_surj (blk l)
    exact hcross p w G hZO hcr hq hG hmax K hK Zc hZc K le_rfl hK.1 i' j'
      (by rw [hi', hj']; exact Ne.symm hl) (Rm l) (hperf l)
      (fun σ hσ => by rw [hi', hj']; exact hint σ hσ l)
  choose c hc using fun l : {l // blk l = blk i} => hsame l.1 l.2
  have hrel : IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun l => if h : blk l = blk i then thetaL p w U G (c ⟨l, h⟩) else 0) x := by
    have : (fun l => if h : blk l = blk i then thetaL p w U G (c ⟨l, h⟩) else 0) =
        fun l => dgL p U (Rm l) := by
      funext l
      by_cases h : blk l = blk i
      · rw [dif_pos h, hc ⟨l, h⟩, dgL_embedL]; rfl
      · rw [dif_neg h, hother l h, map_zero]
    rw [this]; exact hRm
  have hc0 := hind (blk i) c hrel
  have : Rm i = 0 := by
    rw [hc ⟨i, rfl⟩, hc0, Pi.zero_apply, Sec5.ThetaFacts.thetaCoeff_zero G hG hmax, skewOf_zero',
      embedL_zero]
  rw [this] at hRi
  exact zero_ne_one hRi

end

end ZilberPinkCurves.Indep
