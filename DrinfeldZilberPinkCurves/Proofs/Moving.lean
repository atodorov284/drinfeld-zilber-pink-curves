module

public import DrinfeldZilberPinkCurves.Proofs.MovingTrunc
public import DrinfeldZilberPinkCurves.Proofs.MovingEntry
public import DrinfeldZilberPinkCurves.Proofs.MovingStab
public import DrinfeldZilberPinkCurves.Proofs.MovingRows
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Row
public import DrinfeldZilberPinkLowDim.Proofs.Sec9SigmaExt
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UniformizerFrozen

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:moving` (leaf F-MOVING)

Manuscript: release v0.1.0, Proposition 8.4 (`prop:moving`, l. 453-460) and its proof: "The proof
of [LD, Proposition 9.10] with Lemmas 9.6 to 9.9 of [LD] applies with two changes."

`moving_of_deps (hh : HassevarStmt Fq Kb) : MovingStmt Fq Kb` follows
`ZilberPinkLowDim.Sec9Algind.algind_of_drafts` step by step:

* the relation data (`Sec9Algind.exists_relation`), with coefficients in `∏_n ℛ_n / 𝒰`;
* [LD, Lemma 9.6] with moving representatives: `MovingTrunc.truncML_moving` (gives `κ`);
* the entry bound of [LD, Lemma 9.7] from `lem:hassevar`: `MovingEntry.entry_height_moving`;
* [LD, Lemmas 9.7, 9.8]: `MovingStab.stabilizer_core` (copies of the LD proofs, parametrized by
  the entry bound);
* `σ ⊗ 1` (`Sec9Proofs.sigma_ext_exists_proof`), the fixing field and the additive `Q`
  (`Sec9Algind.exists_fixing_field`, `exists_additive_vanishing`);
* the rows `Q(D_σ - 1)` span a `𝐓`-stable space: `MovingRows.rows_stable_moving`, under
  `H_ZywinaOpen` and `ℓ ≤ 1 ∨ H_ZywinaNorm` only (same block: `MovingRows.intertwiner_same`);
* [LD, Lemma 9.9] (`Sec9Row.row_proof`) and the contradiction (`Sec9Algind.row_contra`).

`H_ZywinaStruct` is not used.

Author: `arago-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.Moving

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`prop:moving` from `lem:hassevar`.** -/
theorem moving_of_deps (hh : HassevarStmt Fq Kb) : MovingStmt Fq Kb := by
  classical
  intro G p _ _ w hZO _hZS hZN hq U M hU hG hmax K hK t₀ ht₀ D hD S hS D₀ t wv hw hdeg hwh Bc
  choose Zc hZc using fun lam => Sec9UniformizerFrozen.uniformizer_proof G hG K hK lam
  obtain ⟨κ, hκ, hmain⟩ := MovingTrunc.truncML_moving p w U M hq hU G hG hmax K hK t₀ ht₀ D hD S
    hS wv hw Bc Zc hZc
  refine ⟨κ, hκ, fun k hk hkκ yv rv hyr hrh hyh => ?_⟩
  obtain ⟨hxh, S', hSS, Y, c, hTr, hmov⟩ := hmain k hk hkκ yv rv hyr hrh hyh
  intro xv hind P hPc hPh hP0 hPx
  -- "Suppose that a nontrivial relation exists."
  obtain ⟨ta, d₀, α, hα, hαinj, a, ha, ha0, hrel⟩ := Sec9Algind.exists_relation
    {c | c ∈ MovingDefs.seqIn U (fun n => okSAdj K S (fun l => wv l n)) ∧ hgt (Fq := Fq) U M c = 0}
    P (fun m => by
      obtain ⟨f, hf, hf'⟩ := hPc m
      exact ⟨⟨f, hf, Eventually.of_forall hf'⟩, hPh m⟩) hP0 xv hPx
  have hKf : FiniteDimensional (RatFunc Fq) K := hK.1
  have hE := MovingEntry.entry_height_moving p w U M hh hq hU G K hKf t₀ ht₀ D hD S hS D₀ t wv hw
    hdeg hwh Zc xv Y c hTr S' hSS hmov d₀ a ha
  have haK : ∀ k, a k ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0 := by
    intro k
    obtain ⟨⟨f, hf, hf'⟩, h0⟩ := ha k
    exact ⟨⟨f, hf, hf'.mono fun n hn => MovingTrunc.okSAdj_subset_ksep K S _ (fun l => hw l n) hn⟩, h0⟩
  obtain ⟨K'', hKK, hK'', hfix⟩ := Sec9Algind.exists_fixing_field U G K hKf D xv ta d₀ a
  obtain ⟨hSI, hSQ⟩ := MovingStab.stabilizer_core p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc
    xv hxh Y c hTr ta d₀ α hα hαinj a haK ha0 hrel hE
  obtain ⟨Q, hQp, hQ0, hQ, hQS⟩ := Sec9Algind.exists_additive_vanishing p w U M G hq hU _ hSI
  -- "Lemma `lem:stabilizer` gives `Q(D_σ - 1)[x] = 0` for all `σ ∈ W''`."
  have hQσ : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) xv := by
    intro σ hσ
    have hσK : IsWeilDeg Fq (Sec9Algind.restrictGal hKK σ) 0 := hσ
    obtain ⟨σL, hσL⟩ := Sec9Proofs.sigma_ext_exists_proof p w U M hq hU K hKf t₀ ht₀ D hD
      (Sec9Algind.restrictGal hKK σ) hσK
    exact hSQ Q hQp hQ0 hQ hQS (Sec9Algind.restrictGal hKK σ) hσK σL hσL
      (hfix _ (fun c hc => σ.commutes ⟨c, hc⟩) σL hσL)
  have hcross : ∀ i j : Fin G.n, G.cd.cls i = G.cd.cls j ∨ H_ZywinaNorm Fq Kb := by
    intro i j
    rcases hZN with h | h
    · left
      have : Subsingleton (Fin G.cd.ℓ) := Fin.subsingleton_iff_le_one.2 h
      exact Subsingleton.elim _ _
    · exact Or.inr h
  have hQT := MovingRows.rows_stable_moving p w U M hZO G hcross hq hU hG hmax K hK Zc hZc K''
    hKK hK'' xv hxh Q hQp hQ0 hQ hQσ
  obtain ⟨h, Pr, b, hPr, hb, hPh', hPx', hblk⟩ :=
    Sec9Row.row_proof p w U M G hq hU hG hmax xv hxh Q hQp hQ0 hQ hQT
  exact Sec9Algind.row_contra p w U M G hq hU hG xv hxh hind h Pr b hPr hb hPh' hPx' hblk

end

end ZilberPinkCurves.Moving
