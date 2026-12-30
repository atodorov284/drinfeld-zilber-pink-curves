module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.Hnorm
public import DrinfeldZilberPinkLowDim.Proofs.Sec9RowsStable
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnA
public import DrinfeldZilberPinkLowDim.Infra.IntClosureFinite
public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneq
public import DrinfeldZilberPinkLowDim.Proofs.Sec7AL
public import DrinfeldZilberPinkLowDim.Proofs.Optimal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `lem:limit` (leaf D-LIMIT of the zp-curves formalization)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Lemma 7.2 (`lem:limit`, l. 369-377). Target: `limit_of_deps : GammanormStmt → CurveheightStmt →
IndepStmt → LimitStmt`.

## Route (statement-first split)

For every index `i` the relation rows of `x_i` are normalized (`normalized_rows`, pivot minor of
largest absolute value among the `G_J`-columns, Cramer) to rows `[A_i | P_i]` over `E_λ` with an
identity minor at an embedding `e_i` and `|A_i| ≤ 1`. The embedding is constant along `U`, the rows
`A_i` converge along `U` in the compact unit ball (`einf_properSpace`), and `qpart_bound` with
`gammanorm` gives `|P_i|^r ≤ c M_i`. Integral rows `B_i` with `|P_i - B_i| ≤ ρ` (`approx_proof`)
give `u = -[f_{B_i}(γ)]`. The finite set `T` of rows generating `B_λ^{n_λ}` over `A`
(`gen_rows`) gives the module `Λ` of the statement.

The manuscript's `eq:hnorm` (`𝔥(b[y]) = lim_U ‖b‖_{y_i}^r / M_i`) is replaced by its two halves,
in the forms used:

* `rowEqU_criterion`: `b[y] = [z]` as soon as, for every `m`, some integral row `c` with
  `|T^m b - c| ≤ ρ` has `ĥ(f_c(y_i) - ψ_{T^m}(z_i)) ≤ K M_i` along `U`, with `K` independent of `m`
  (multiply by `ψ_{T^m}`, write `T^m b = c + δ`, use the Lipschitz bound `p^{-wrm}` of `ψ_{T^m}^{-1}`);
* `rowHt_tendsto_zero_of_isZero`: `b[y] = 0` implies `‖b‖_{y_i}^r = o(M_i)` along `U`.

The relation rows bound the heights through `relation_height_bound` (`ĥ(f_Z(x)) ≤
∑_j |Z_j - R_j|^r ĥ(x_j)` for `R` in the span of the relations), Galois invariance of heights and of
relations (`canHeight_algEquiv`, `rowEvalB_algEquiv`) gives the same `A_∞`, `u` for `σ y`, and the
independence over `𝒟` follows from `IndepStmt` after `isZero_comb`, `rowHt_tendsto_zero_of_isZero`,
`CurveheightStmt` and `jrow_eq_zero_of_dist` (`J_{C_0} = G_J`).
-/

universe v w

namespace ZilberPinkCurves.Limit

open ZilberPinkCurves.Hnorm

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

/-! ## Notation -/

section Notation

variable (G : ProdModule Fq Kb)

end Notation

/-! ## Sub-lemmas (statement-first split) -/

section Subs

variable (G : ProdModule Fq Kb)

def subQ {K : Type*} [Field K] {n : ℕ} (P : Fin n → Bool) : Submodule K (Fin n → K) where
  carrier := {x | ∀ i, P i = false → x i = 0}
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

theorem finrank_subQ {K : Type*} [Field K] {n : ℕ} (P : Fin n → Bool) :
    Module.finrank K (subQ (K := K) P) = (Finset.univ.filter fun i => P i = true).card := by
  classical
  let e : subQ (K := K) P ≃ₗ[K] ({i // P i = true} → K) :=
    { toFun := fun x i => x.1 i
      invFun := fun v => ⟨fun i => if h : P i = true then v ⟨i, h⟩ else 0, by
        intro i hi; simp [hi]⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl
      left_inv := by
        intro x; ext i
        by_cases h : P i = true
        · simp [h]
        · simp [h]; exact (x.2 i (by simpa using h)).symm
      right_inv := by intro v; ext i; simp [i.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- `span_E R_{y,λ}` is finite dimensional over `E_λ`. -/
theorem relSpan_fd (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) :
    FiniteDimensional (G.E lam) (relSpan G lam y) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  let ι0 : (G.Idx lam → G.E lam) →ₗ[G.E lam] (G.Idx lam → Kb) :=
    { toFun := fun v i => (v i : Kb)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun r v => by ext i; simp [Algebra.smul_def] }
  have hle : relSpan G lam y ≤ LinearMap.range ι0 := by
    rw [relSpan, Submodule.span_le]
    rintro c ⟨b, hb, rfl, -⟩
    exact ⟨fun j => ⟨b j 0, IntermediateField.subset_adjoin _ _ ⟨b j, hb j, rfl⟩⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

theorem card_le_sDeg (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) {ι : Type*} [Fintype ι]
    (f : ι → G.Idx lam → Kb) (hf : LinearIndependent (G.E lam) f)
    (hmem : ∀ i, f i ∈ torsRel G Kb lam y) : Fintype.card ι ≤ sDeg G Kb lam y := by
  haveI := relSpan_fd G lam y
  let f' : ι → relSpan G lam y := fun i => ⟨f i, Submodule.subset_span (hmem i)⟩
  have hf' : LinearIndependent (G.E lam) f' :=
    LinearIndependent.of_comp (relSpan G lam y).subtype hf
  exact hf'.fintype_card_le_finrank

theorem rowEvalB_at_zero (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb)
    (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) : rowEvalB G G.cd.cls c 0 = 0 := by
  rw [rowEvalB_eq_sum G lam c hc]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Pi.zero_apply, evalAdd]
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

theorem mem_torsRel_of (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb)
    (c : G.Idx lam → Kb) (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) (b : Polynomial Fq) (hb : b ≠ 0)
    (ht : ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) b (rowEvalB G G.cd.cls c y) = 0) :
    c ∈ torsRel G Kb lam y := by
  refine ⟨fun j => endoOf G lam (c j), fun j => (Sec5PolarProof.endoOf_spec G lam (hc j)).1,
    funext fun j => (Sec5PolarProof.endoOf_spec G lam (hc j)).2, b, hb, ?_⟩
  have h := rowEvalB_rowDiff G lam (fun j => endoOf G lam (c j))
    (fun j => (Sec5PolarProof.endoOf_spec G lam (hc j)).1) y
  have hd : rowDiff G (fun j => endoOf G lam (c j)) = c :=
    funext fun j => (Sec5PolarProof.endoOf_spec G lam (hc j)).2
  rw [hd] at h
  rw [← h]; exact ht

/-- **`lem:nfrel`**: the projection to the `G_J`-columns is injective on `R_{x,λ} ⊗ E_λ` for a point
`x` with `G_Q`-coordinates `γ`, `⟨γ⟩ = G_Q`. Route: a relation with zero `G_J`-part gives a torsion
relation of `γ`; together with the `G_J`-unit rows (relations of `γ`, whose `G_J`-coordinates
vanish) it would give `s(γ) > dim G_J`, against `dim ⟨γ⟩ + s(γ) = n` and `dim ⟨γ⟩ = dim G_Q`. -/
theorem nfrel_inj (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (x : Fin G.n → Kb) (hxQ : ∀ i, qQ i = true → x i = γ i) (lam : Fin G.cd.ℓ)
    (w : G.Idx lam → G.E lam) (hw : (fun j => (w j : Kb)) ∈ relSpan G lam x)
    (hwJ : ∀ j, qQ j.1 = false → w j = 0) : w = 0 := by
  classical
  obtain ⟨hG, hmax, -, -, hγQ, -, -, hγcl⟩ := hnf
  by_contra hne
  obtain ⟨j0, hj0⟩ : ∃ j0, w j0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hj0Q : qQ j0.1 = true := by
    by_contra h; exact hj0 (hwJ j0 (by simpa using h))
  obtain ⟨a, ha0, ha⟩ := exists_row_clear G hmax w
  set u : G.Idx lam → Kb := fun j => polyToK a * (w j : Kb) with hu
  have huspan : u ∈ relSpan G lam x := by
    set α : G.E lam := algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)
    have e1 : u = fun j => ((α * w j : G.E lam) : Kb) := rfl
    have : (fun j => ((α * w j : G.E lam) : Kb)) = α • fun j => (w j : Kb) := by
      ext j; simp [Algebra.smul_def]
    rw [e1, this]; exact Submodule.smul_mem _ _ hw
  obtain ⟨b, hb0, hbt⟩ := torsion_of_mem_span G hmax lam x u ha huspan
  have hux : rowEvalB G G.cd.cls u x = rowEvalB G G.cd.cls u γ :=
    rowEvalB_congr G lam u ha x γ fun j hj => hxQ j.1 (by
      by_contra h
      apply hj
      simp [hu, hwJ j (by simpa using h)])
  rw [hux] at hbt
  have hutors : u ∈ torsRel G Kb lam γ := mem_torsRel_of G hG lam γ u ha b hb0 hbt
  -- the unit rows of `G_J` are relations of `γ`
  have hunit : ∀ (μ : Fin G.cd.ℓ) (j : G.Idx μ), qQ j.1 = false →
      (Pi.single j (1 : Kb) : G.Idx μ → Kb) ∈ torsRel G Kb μ γ := by
    intro μ j hj
    have hc : ∀ i, (Pi.single j (1 : Kb) : G.Idx μ → Kb) i ∈ endDiffs (G.cd.ψ μ) := fun i => by
      by_cases h : i = j
      · subst h; rw [Pi.single_eq_same]; exact PointClosureProof.one_mem_endDiffs μ
      · rw [Pi.single_eq_of_ne h]; exact Sec5PosN1.zero_mem_endDiffs' G μ
    refine mem_torsRel_of G hG μ γ _ hc 1 one_ne_zero ?_
    have h0 : rowEvalB G G.cd.cls (Pi.single j (1 : Kb) : G.Idx μ → Kb) γ = 0 := by
      rw [rowEvalB_congr G μ _ hc γ 0 fun i hi => ?_, rowEvalB_at_zero G μ _ hc]
      have : i = j := by by_contra h; exact hi (Pi.single_eq_of_ne h _)
      subst this
      exact hγQ i.1 hj
    rw [h0]; simp [evalAdd]
  have hsingle_li : ∀ μ, LinearIndependent (G.E μ)
      (fun j : {j : G.Idx μ // qQ j.1 = false} => (Pi.single j.1 (1 : Kb) : G.Idx μ → Kb)) := by
    intro μ
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrFun hg j.1
    simp only [Finset.sum_apply, Pi.smul_apply] at this
    rw [Finset.sum_eq_single j] at this
    · simpa [Algebra.smul_def] using this
    · intro j' _ hne
      rw [Pi.single_eq_of_ne (fun h => hne (Subtype.ext h).symm), smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hJμ : ∀ μ, Fintype.card {j : G.Idx μ // qQ j.1 = false} ≤ sDeg G Kb μ γ := fun μ =>
    card_le_sDeg G μ γ _ (hsingle_li μ) fun j => hunit μ j.1 j.2
  have hJl : Fintype.card {j : G.Idx lam // qQ j.1 = false} + 1 ≤ sDeg G Kb lam γ := by
    have hli : LinearIndependent (G.E lam) (fun o : Option {j : G.Idx lam // qQ j.1 = false} =>
        match o with
        | none => u
        | some j => (Pi.single j.1 (1 : Kb) : G.Idx lam → Kb)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hnone : g none = 0 := by
        have := congrFun hg j0
        simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_option] at this
        rw [Finset.sum_eq_zero fun j _ => by
          rw [Pi.single_eq_of_ne (fun h : j0 = j.1 => by
            have hj2 := j.2; rw [← h, hj0Q] at hj2; exact absurd hj2 (by decide)), smul_zero],
          add_zero] at this
        have hu0 : u j0 ≠ 0 := mul_ne_zero (ThetaAlg.polyToK_ne_zero ha0)
          (fun h => hj0 (Subtype.ext h))
        rw [Algebra.smul_def] at this
        exact Subtype.ext (by simpa using (mul_eq_zero.1 this).resolve_right hu0)
      intro o
      cases o with
      | none => exact hnone
      | some j =>
        have := congrFun hg j.1
        simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_option, hnone, zero_smul,
          zero_add] at this
        rw [Finset.sum_eq_single j] at this
        · simpa [Algebra.smul_def] using this
        · intro j' _ hne
          rw [Pi.single_eq_of_ne (fun h => hne (Subtype.ext h).symm), smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    have := card_le_sDeg G lam γ _ hli (fun o => match o with
      | none => hutors
      | some j => hunit lam j.1 j.2)
    simpa [Fintype.card_option] using this
  -- counting
  have hsTot : Fintype.card {i : Fin G.n // qQ i = false} + 1 ≤ sTot G Kb γ := by
    have e : (Σ μ, {j : G.Idx μ // qQ j.1 = false}) ≃ {i : Fin G.n // qQ i = false} :=
      { toFun := fun t => ⟨t.2.1.1, t.2.2⟩
        invFun := fun i => ⟨G.cd.cls i.1, ⟨⟨i.1, rfl⟩, i.2⟩⟩
        left_inv := by
          rintro ⟨μ, ⟨⟨i, hi⟩, hq⟩⟩
          subst hi; rfl
        right_inv := fun i => rfl }
    rw [← Fintype.card_congr e, Fintype.card_sigma, sTot,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ lam),
      ← Finset.sum_erase_add (f := fun μ => sDeg G Kb μ γ) _ (Finset.mem_univ lam), add_assoc]
    exact add_le_add (Finset.sum_le_sum fun μ _ => hJμ μ) hJl
  have hcl := (PointClosureProof.normalized_point_closure_proof G hP hT hG hmax γ).2.1
  have hvd := OptimalProofs.varDim_specialClosure G hγcl
  have hv2 : varDim (coordQ G qQ) =
      ((Finset.univ.filter fun i => qQ i = true).card : WithBot ℕ∞) := by
    have h1 := Sec7ALProof.varDim_submodule (C := Kb) (subQ (K := Kb) qQ)
    rw [finrank_subQ] at h1
    exact h1
  have hsd : specialDim G Kb {γ} = (Finset.univ.filter fun i => qQ i = true).card := by
    rw [hv2] at hvd
    exact_mod_cast hvd.symm
  have hcard : (Finset.univ.filter fun i : Fin G.n => qQ i = true).card +
      (Finset.univ.filter fun i : Fin G.n => ¬ qQ i = true).card = G.n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hJc : Fintype.card {i : Fin G.n // qQ i = false} =
      (Finset.univ.filter fun i : Fin G.n => ¬ qQ i = true).card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by simp)
  omega

/-- **Normalized relation rows** (proof of `prop:bh`, "Charts", l. 271, and `lem:nfrel`). For an
optimal point `x` of a curve in normal form and `s = s_λ(x)` there are an embedding
`e : Fin s ↪ I_λ` into the `G_J`-coordinates and rows `R_a` over `E_λ` in `R_{x,λ} ⊗ E_λ` with
`R_a(e_b) = δ_{ab}` and `|R_a(j)| ≤ 1` at the `G_J`-coordinates. Route: by `lem:nfrel` (`⟨γ⟩ = G_Q`,
[LD, Lemma 3.1(e)]) the projection to the `G_J`-columns is injective on `R_{x,λ} ⊗ E_λ`, so a basis
has an invertible `s × s` minor among the `G_J`-columns; take one of largest `|det|` and multiply by
its inverse; Cramer's rule bounds the other `G_J`-entries by `1`. -/
theorem normalized_rows (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (x : Fin G.n → Kb) (hx : x ∈ optimalPoints G Kb Cv) (lam : Fin G.cd.ℓ) (s : ℕ)
    (hs : sDeg G Kb lam x = s) :
    ∃ (e : Fin s ↪ G.Idx lam) (R : Fin s → G.Idx lam → G.E lam),
      (∀ b, qQ (e b).1 = false) ∧ (∀ a, (fun j => (R a j : Kb)) ∈ relSpan G lam x) ∧
      (∀ a b, R a (e b) = if a = b then 1 else 0) ∧
      ∀ a j, qQ j.1 = false → absE (G.E lam) (R a j : Kb) ≤ 1 := by
  classical
  have hnf' := hnf
  obtain ⟨hG, hmax, -, -, -, hCvQ, -, -⟩ := hnf'
  have hxQ : ∀ i, qQ i = true → x i = γ i := hCvQ x (hx.2.1 rfl)
  obtain ⟨ψ0, hli0, hspan0⟩ := exists_relRows G lam x (le_of_eq hs.symm)
  set ψJ : Fin s → {j : G.Idx lam // qQ j.1 = false} → G.E lam := fun a j => ψ0 a j.1 with hψJ
  have hcoe : ∀ g : Fin s → G.E lam, (fun j => (((∑ a, g a • ψ0 a) j : G.E lam) : Kb)) ∈
      relSpan G lam x := by
    intro g
    have : (fun j => (((∑ a, g a • ψ0 a) j : G.E lam) : Kb)) =
        ∑ a, g a • fun j => ((ψ0 a j : G.E lam) : Kb) := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def]
      push_cast; rfl
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hspan0 a)
  have hliJ : LinearIndependent (G.E lam) ψJ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv := nfrel_inj G hP hT qQ γ Cv hnf x hxQ lam (∑ a, g a • ψ0 a) (hcoe g) (fun j hj => by
      have := congrFun hg ⟨j, hj⟩
      simpa [hψJ, Finset.sum_apply] using this)
    exact (Fintype.linearIndependent_iff.1 hli0) g hv
  obtain ⟨Mm, hMspan, hMabs, e, he⟩ := exists_normalized_rows G ψJ hliJ
  choose cc hcc using fun a => (Submodule.mem_span_range_iff_exists_fun (G.E lam)).1 (hMspan a)
  set R : Fin s → G.Idx lam → G.E lam := fun a => ∑ b, cc a b • ψ0 b with hR
  have hRJ : ∀ a (j : G.Idx lam) (hj : qQ j.1 = false), R a j = Mm a ⟨j, hj⟩ := by
    intro a j hj
    rw [← hcc a]
    simp [hR, hψJ, Finset.sum_apply]
  refine ⟨e.trans (Function.Embedding.subtype _), R, fun b => (e b).2, fun a => hcoe (cc a),
    fun a b => ?_, fun a j hj => ?_⟩
  · show R a (e b).1 = _
    rw [hRJ a (e b).1 (e b).2, he]
  · rw [hRJ a j hj]; exact hMabs a _

/-- `‖R‖_x^r = 0` on relation rows. -/
theorem rowHtE_rel (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (R : G.Idx lam → G.E lam) (x : Fin G.n → Kb) (hR : (fun j => (R j : Kb)) ∈ relSpan G lam x) :
    rowHtE G lam R x = 0 := by
  obtain ⟨a, ha0, ha⟩ := exists_row_clear G hmax R
  rw [rowHtE_eq G hG hmax R a ha0 ha]
  obtain ⟨b, hb0, hbt⟩ := torsion_of_mem_span G hmax lam x (fun j => polyToK a * (R j : Kb)) ha (by
    set α : G.E lam := algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)
    have e1 : (fun j => polyToK a * (R j : Kb)) = fun j => ((α * R j : G.E lam) : Kb) := rfl
    have : (fun j => ((α * R j : G.E lam) : Kb)) = α • fun j => (R j : Kb) := by
      ext j; simp [Algebra.smul_def]
    rw [e1, this]; exact Submodule.smul_mem _ _ hR)
  rw [canHeight_eq_zero_of_torsion G lam hb0 hbt, zero_div]

/-- **The `G_Q`-part of a normalized relation row** (proof of `prop:bh`, "Charts", and of
`lem:limit`): if `‖b‖_γ ≥ c_γ |b|` on `G_Q`-rows (`lem:gammanorm`), `x` has `G_Q`-coordinates `γ` and
`R ∈ R_{x,λ} ⊗ E_λ` has `|R_j| ≤ 1` at the `G_J`-coordinates, then `(c_γ |R_j|)^r ≤ ĥ(x)` at the
`G_Q`-coordinates. Route: `‖R_Q‖_γ^r = ‖R_Q‖_x^r ≤ ‖R‖_x^r + ‖R_J‖_x^r = 0 + ‖R_J‖_x^r ≤ ĥ(x)`
(`r`-subadditivity, vanishing on relations, `‖b‖^r ≤ ∑ |b_j|^r ĥ(x_j)`), and
`rowHtInf (coeRow c) = rowHtE c` on rows over `E_λ` (continuity, [LD, Section 5.3]). -/
theorem qpart_bound (hG : IsNormalized G) (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (hγ : γ ∈ coordQ G qQ) (cγ : ℝ) (hcγ0 : 0 < cγ)
    (hcγ : ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam), IsQRow G qQ b →
      (cγ * rowNorm G b) ^ (G.cd.ψ lam).r ≤ rowHtInf G lam b γ)
    (x : Fin G.n → Kb) (hxQ : ∀ i, qQ i = true → x i = γ i) (lam : Fin G.cd.ℓ)
    (R : G.Idx lam → G.E lam) (hR : (fun j => (R j : Kb)) ∈ relSpan G lam x)
    (hRJ : ∀ j, qQ j.1 = false → absE (G.E lam) (R j : Kb) ≤ 1) :
    ∀ j, qQ j.1 = true → (cγ * absE (G.E lam) (R j : Kb)) ^ (G.cd.ψ lam).r ≤ hhat G x := by
  classical
  set r := (G.cd.ψ lam).r
  set P : G.Idx lam → G.E lam := fun j => if qQ j.1 = true then R j else 0 with hP
  set Jp : G.Idx lam → G.E lam := fun j => if qQ j.1 = true then 0 else R j with hJp
  have hQrow : IsQRow G qQ (coeRow G P) := fun j hj => by
    simp [coeRow, hP, hj, coeE]
  have h1 := hcγ lam (coeRow G P) hQrow
  have h2 := rowHtInf_le G hG hmax (coeRow G P) P γ
  rw [sub_self, norm_zero, zero_pow (G.cd.ψ lam).r_pos.ne', zero_mul, add_zero] at h2
  have h3 : rowHtE G lam P γ = rowHtE G lam P x := by
    obtain ⟨a, ha0, ha⟩ := exists_row_clear G hmax P
    rw [rowHtE_eq G hG hmax P a ha0 ha, rowHtE_eq G hG hmax P a ha0 ha]
    congr 2
    refine rowEvalB_congr G lam _ ha _ _ fun j hj => ?_
    have hq : qQ j.1 = true := by
      by_contra hc
      apply hj
      simp [hP, hc]
    rw [hxQ j.1 hq]
  have h4 := rowHtE_le_add G hG hmax P R x
  rw [rowHtE_rel G hG hmax R x hR, zero_add] at h4
  have hPR : coeRow G P - coeRow G R = -coeRow G Jp := by
    funext j
    simp only [coeRow, hP, hJp, Pi.sub_apply, Pi.neg_apply]
    split_ifs <;> simp [coeE]
  have h5 : rowNorm G (coeRow G P - coeRow G R) ≤ 1 := by
    rw [hPR, Sec5PosCurves.rowNorm_eq_norm, norm_neg]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    simp only [coeRow, hJp]
    split_ifs with hj
    · simp [coeE]
    · rw [norm_coeE]; exact hRJ j (by simpa using hj)
  have hh : 0 ≤ hhat G x := ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
  have h6 : rowNorm G (coeRow G P - coeRow G R) ^ r * hhat G x ≤ hhat G x := by
    have h7 : rowNorm G (coeRow G P - coeRow G R) ^ r ≤ 1 :=
      pow_le_one₀ (Real.iSup_nonneg fun _ => norm_nonneg _) h5
    calc _ ≤ 1 * hhat G x := mul_le_mul_of_nonneg_right h7 hh
      _ = hhat G x := one_mul _
  intro j hj
  have hRj : absE (G.E lam) (R j : Kb) ≤ rowNorm G (coeRow G P) := by
    rw [← norm_coeE]
    have : coeE G (R j) = coeRow G P j := by simp [coeRow, hP, hj]
    rw [this]
    exact le_ciSup (f := fun j => ‖coeRow G P j‖) (Set.finite_range _).bddAbove j
  calc (cγ * absE (G.E lam) (R j : Kb)) ^ r ≤ (cγ * rowNorm G (coeRow G P)) ^ r :=
        pow_le_pow_left₀ (mul_nonneg hcγ0.le (absE_nonneg _ _))
          (mul_le_mul_of_nonneg_left hRj hcγ0.le) r
    _ ≤ rowHtInf G lam (coeRow G P) γ := h1
    _ ≤ hhat G x := by linarith

/-- An endomorphism with coefficients in `K` maps `K` to `K`. -/
theorem evalAdd_mem_K (K : IntermediateField (RatFunc Fq) Kb) (ψ : DrinfeldData Fq Kb)
    {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) (hbK : ∀ i, b i ∈ K) {z : Kb} (hz : z ∈ K) :
    evalAdd (Fintype.card Fq) b z ∈ K := by
  obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hb
  unfold evalAdd
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1)) _ (fun e he => by
    simp only [Function.mem_support] at he
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact he (by rw [hN e (by omega)]; simp))]
  exact K.sum_mem fun i _ => K.mul_mem (by simpa using hbK i) (pow_mem hz _)

theorem isPsiModule_psiSpan (ψ : DrinfeldData Fq Kb) (S : Set Kb) : IsPsiModule ψ (psiSpan ψ S) := by
  refine ⟨Set.mem_sInter.2 fun M hM => hM.1.1, fun x hx y hy => Set.mem_sInter.2 fun M hM =>
    hM.1.2.1 x (Set.mem_sInter.1 hx M hM) y (Set.mem_sInter.1 hy M hM), fun a x hx =>
    Set.mem_sInter.2 fun M hM => hM.1.2.2 a x (Set.mem_sInter.1 hx M hM)⟩

theorem psiSpan_subset (ψ : DrinfeldData Fq Kb) (S : Set Kb) : S ⊆ psiSpan ψ S :=
  fun _ hx => Set.mem_sInter.2 fun _ hM => hM.2 hx

theorem psiSpan_sum (ψ : DrinfeldData Fq Kb) (S : Set Kb) {ι : Type*} (t : Finset ι)
    (f : ι → Kb) (hf : ∀ i ∈ t, f i ∈ psiSpan ψ S) : ∑ i ∈ t, f i ∈ psiSpan ψ S := by
  classical
  have hm := isPsiModule_psiSpan ψ S
  induction t using Finset.induction_on with
  | empty => simpa using hm.1
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hm.2.1 _ (hf a (Finset.mem_insert_self a t)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem rowEvalB_zero' (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (0 : G.Idx lam → Kb) y = 0 := by
  show rowEvalB G G.cd.cls (fun _ => (0 : Kb)) y = 0
  rw [rowEvalB_eq_sum G lam _ (fun _ => Sec5PosN1.zero_mem_endDiffs' G lam)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Sec5PosN1.endoOf_zero]; simp [evalAdd]

theorem rowEvalB_finsum (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    {ι : Type*} (t : Finset ι) (c : ι → G.Idx lam → Kb)
    (hc : ∀ i j, c i j ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (∑ i ∈ t, c i) y = ∑ i ∈ t, rowEvalB G G.cd.cls (c i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using rowEvalB_zero' G lam y
  | insert a t ha ih =>
    have hs : ∀ j, (∑ i ∈ t, c i) j ∈ endDiffs (G.cd.ψ lam) := fun j => by
      rw [Finset.sum_apply]; exact sum_mem_endDiffsT G lam _ _ (fun i => hc i j)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rowEvalB_add G hG hmax lam _ _ (hc a) hs, ih]

/-- **A finite generating set of rows** (`B_λ` is a finitely generated `A`-module): every
`f_c(y)` with `c` integral lies in the `A`-module generated by the `f_b(y)`, `b ∈ T`. -/
theorem intE_neg {lam : Fin G.cd.ℓ} (c : G.E lam) (hc : c ∈ intE G lam) : -c ∈ intE G lam := by
  have := intE_sub G lam (show (0 : G.E lam) ∈ intE G lam from
    ⟨Polynomial.X, Polynomial.monic_X, by simp⟩) hc
  rwa [zero_sub] at this

theorem gen_rows (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) :
    ∃ T : Finset (G.Idx lam → Kb), (∀ c ∈ T, ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) ∧
      ∀ c : G.Idx lam → G.E lam, (∀ j, c j ∈ intE G lam) → ∀ y : Fin G.n → Kb,
        rowEvalB G G.cd.cls (fun j => (c j : Kb)) y ∈
          psiSpan (G.cd.ψ lam) ((fun c => rowEvalB G G.cd.cls c y) '' (T : Set (G.Idx lam → Kb))) := by
  classical
  set ψ := G.cd.ψ lam
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel ψ (G.cd.ψ_s lam)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  set Cl := integralClosure (Polynomial Fq) (G.E lam)
  haveI : Module.Finite (Polynomial Fq) Cl :=
    Infra.IntClosureFinite.finite Fq (G.E lam) Cl
  obtain ⟨sg, hsg⟩ := Module.Finite.fg_top (R := Polynomial Fq) (M := Cl)
  have hint : ∀ k : Cl, (((k : G.E lam) : G.E lam) : Kb) ∈ endDiffs ψ := fun k =>
    mem_endDiffs_of_intE G hG hmax _ ((isIntegral_iff_elem _ _).mp k.2)
  set T : Finset (G.Idx lam → Kb) :=
    (Finset.univ ×ˢ sg).image fun jk => Pi.single jk.1 (((jk.2 : Cl) : G.E lam) : Kb) with hT
  have hTe : ∀ c ∈ T, ∀ j, c j ∈ endDiffs ψ := by
    intro c hc j
    obtain ⟨⟨j', k⟩, -, rfl⟩ := Finset.mem_image.1 hc
    by_cases h : j = j'
    · subst h; rw [Pi.single_eq_same]; exact hint k
    · rw [Pi.single_eq_of_ne h]; exact Sec5PosN1.zero_mem_endDiffs' G lam
  refine ⟨T, hTe, fun c hc y => ?_⟩
  have hcoef : ∀ j, ∃ f : Cl → Polynomial Fq, ((c j : G.E lam) : Kb) =
      ∑ k ∈ sg, polyToK (f k) * (((k : Cl) : G.E lam) : Kb) := by
    intro j
    have hmem : (⟨c j, (isIntegral_iff_elem _ _).mpr (hc j)⟩ : Cl) ∈ Submodule.span (Polynomial Fq)
        (sg : Set Cl) := by rw [hsg]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨f, ?_⟩
    have := congrArg (fun z : Cl => (((z : G.E lam) : G.E lam) : Kb)) hf
    simp only at this
    rw [← this]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    show ((f k • (k : G.E lam) : G.E lam) : Kb) = _
    rw [Algebra.smul_def]; rfl
  choose f hf using hcoef
  have hrow : (fun j => ((c j : G.E lam) : Kb)) =
      ∑ j, ∑ k ∈ sg, fun j' => polyToK (f j k) * (Pi.single j (((k : Cl) : G.E lam) : Kb) : G.Idx lam → Kb) j' := by
    funext j'
    rw [Finset.sum_apply, Finset.sum_eq_single j']
    · rw [Finset.sum_apply, hf j']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.single_eq_same]
    · intro j _ hne
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j') h
  have hmemT : ∀ j k, k ∈ sg → (Pi.single j (((k : Cl) : G.E lam) : Kb) : G.Idx lam → Kb) ∈ T := fun j k hk =>
    Finset.mem_image.2 ⟨(j, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hsingle : ∀ j (k : Cl) j', (Pi.single j (((k : Cl) : G.E lam) : Kb) : G.Idx lam → Kb) j' ∈ endDiffs ψ := by
    intro j k j'
    by_cases h : j' = j
    · subst h; rw [Pi.single_eq_same]; exact hint k
    · rw [Pi.single_eq_of_ne h]; exact Sec5PosN1.zero_mem_endDiffs' G lam
  rw [hrow, rowEvalB_finsum G hG hmax lam Finset.univ
    (fun j => ∑ k ∈ sg, fun j' => polyToK (f j k) *
      (Pi.single j (((k : Cl) : G.E lam) : Kb) : G.Idx lam → Kb) j')
    (fun j j' => by
      rw [Finset.sum_apply]
      exact sum_mem_endDiffsT G lam _ _ fun k => (endoOf_polySmul G lam _ (hsingle j k j')).1) y]
  refine psiSpan_sum ψ _ _ _ fun j _ => ?_
  rw [rowEvalB_finsum G hG hmax lam _ _ (fun k j' => (endoOf_polySmul G lam _ (hsingle j k j')).1) y]
  refine psiSpan_sum ψ _ _ _ fun k hk => ?_
  rw [rowEvalB_poly G hG hmax lam _ _ (hsingle j k)]
  exact (isPsiModule_psiSpan ψ _).2.2 _ _ (psiSpan_subset ψ _ ⟨_, hmemT j k hk, rfl⟩)

/-- The module generated by the `f_b(γ)`, `b ∈ T`, is a finitely generated `A`-module in `K`. -/
theorem fg_span (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (γ : Fin G.n → Kb)
    (hγK : ∀ i, γ i ∈ K) (lam : Fin G.cd.ℓ) (T : Finset (G.Idx lam → Kb))
    (hT : ∀ c ∈ T, ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) :
    IsFGPsiModuleIn (G.cd.ψ lam) K
      (psiSpan (G.cd.ψ lam) ((fun c => rowEvalB G G.cd.cls c γ) '' (T : Set (G.Idx lam → Kb)))) := by
  classical
  set ψ := G.cd.ψ lam
  refine ⟨?_, isPsiModule_psiSpan ψ _, ⟨T.image fun c => rowEvalB G G.cd.cls c γ, by
    rw [Finset.coe_image]⟩⟩
  have hKmod : IsPsiModule ψ (K : Set Kb) := by
    refine ⟨K.zero_mem, fun x hx y hy => K.add_mem hx hy, fun a x hx => ?_⟩
    have hm := WeakZilberPink.SubmoduleLinear.isMorphG_phiAG ψ (G.cd.ψ_s lam) a
    exact evalAdd_mem_K K ψ hm (fun i => hK.2.2 lam _ hm i) hx
  refine Set.sInter_subset_of_mem ⟨hKmod, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  show rowEvalB G G.cd.cls c γ ∈ K
  rw [rowEvalB_eq_sum G lam c (hT c hc)]
  refine K.sum_mem fun j _ => ?_
  have hs := Sec5PolarProof.endoOf_spec G lam (hT c hc j)
  exact evalAdd_mem_K K ψ hs.1 (fun i => hK.2.2 lam _ hs.1 i) (hγK _)

/-- **Galois invariance of the canonical height** for automorphisms over a field of definition
of the modules. Route: `σ` commutes with `ψ_T` and preserves the absolute height. -/
theorem canHeight_algEquiv (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (lam : Fin G.cd.ℓ) (σ : Kb ≃ₐ[K] Kb) (z : Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (σ z) =
      ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) z := by
  set ψ := G.cd.ψ lam
  have hstd : ∀ y, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (σ y) =
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb y := by
    intro y
    letI : Algebra Fq Kb :=
      ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
    haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [ZilberPink.Infra.FFHeight.stdHeight_eq, ZilberPink.Infra.FFHeight.stdHeight_eq]
    exact ZilberPink.Infra.FFHeight.absLogHeight_algEquiv _ _ _
      (σ.restrictScalars (RatFunc Fq)) y
  have hmor := WeakZilberPink.SubmoduleLinear.isMorphG_phiAG ψ (G.cd.ψ_s lam) Polynomial.X
  obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hmor
  have hcomm : ∀ y, ZilberPink.Infra.FFHeight.phiEval ψ Polynomial.X (σ y) =
      σ (ZilberPink.Infra.FFHeight.phiEval ψ Polynomial.X y) := by
    intro y
    have hfin : (Function.support fun i => algebraMap Kb Kb (phiAG ψ Polynomial.X i) *
        y ^ (Fintype.card Fq ^ i)).Finite :=
      (Set.finite_Iic N).subset fun e he => by
        simp only [Function.mem_support] at he
        by_contra h
        exact he (by rw [hN e (by simpa using h)]; simp)
    show evalAdd _ _ _ = σ (evalAdd _ _ _)
    unfold evalAdd
    rw [map_finsum σ hfin]
    refine finsum_congr fun i => ?_
    have hK' : phiAG ψ Polynomial.X i ∈ K := hK.2.2 lam _
      (WeakZilberPink.SubmoduleLinear.isMorphG_phiAG ψ (G.cd.ψ_s lam) Polynomial.X) i
    rw [map_mul, map_pow]
    congr 1
    exact (σ.commutes ⟨_, hK'⟩).symm
  have hit : ∀ n y, (ZilberPink.Infra.FFHeight.phiEval ψ Polynomial.X)^[n] (σ y) =
      σ ((ZilberPink.Infra.FFHeight.phiEval ψ Polynomial.X)^[n] y) := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm]
  unfold ZilberPink.Infra.FFHeight.canHeight ZilberPink.Infra.TateLimit.tateLimit
  congr 1; funext n; rw [hit, hstd]

/-- **Relations are defined over `K`**: `f_c(σ x) = σ(f_c(x))` for integral `c`. -/
theorem rowEvalB_algEquiv (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (lam : Fin G.cd.ℓ) (σ : Kb ≃ₐ[K] Kb) (c : G.Idx lam → Kb)
    (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) (x : Fin G.n → Kb) :
    rowEvalB G G.cd.cls c (fun j => σ (x j)) = σ (rowEvalB G G.cd.cls c x) := by
  rw [rowEvalB_eq_sum G lam c hc, rowEvalB_eq_sum G lam c hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hmor, -⟩ := Sec5PolarProof.endoOf_spec G lam (hc j)
  obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hmor
  have hfin : ∀ z : Kb, (Function.support fun i => algebraMap Kb Kb (endoOf G lam (c j) i) *
      z ^ (Fintype.card Fq ^ i)).Finite := fun z =>
    (Set.finite_Iic N).subset fun e he => by
      simp only [Function.mem_support] at he
      by_contra h
      exact he (by rw [hN e (by simpa using h)]; simp)
  unfold evalAdd
  rw [map_finsum σ (hfin (x j.1))]
  refine finsum_congr fun i => ?_
  have hK' : endoOf G lam (c j) i ∈ K := hK.2.2 lam _ (Sec5PolarProof.endoOf_spec G lam (hc j)).1 i
  rw [map_mul, map_pow]
  congr 1
  exact ((σ.commutes ⟨_, hK'⟩).symm)

theorem hhat_algEquiv (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (σ : Kb ≃ₐ[K] Kb) (x : Fin G.n → Kb) :
    hhat G (fun j => σ (x j)) = hhat G x := by
  unfold hhat ZilberPink.Infra.FFHeight.canHeightProd
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG.2 j]
  exact canHeight_algEquiv G K hK (G.cd.cls j) σ (x j)


end Subs

/-- **No nonzero `G_J`-row is constant on `C_0`** (`J_{C_0} = G_J`): a `G_J`-row at distance `0`
from `N_{Cv} ⊗ E_{λ,∞}` vanishes. Route: rows constant on `Cv` have zero `G_J`-part (their kernel
coset would contain `Cv`, so the special closure `coordJ` of `Cv` would lie in a proper subgroup),
so `N_{Cv}` consists of `G_Q`-rows and `dist(b, N_{Cv}) ≥ |b|` for a `G_J`-row `b`. -/
theorem jrow_eq_zero_of_dist (G : ProdModule Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb)
    (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv) (lam : Fin G.cd.ℓ)
    (b : G.Idx lam → Einf G lam) (hb : IsJRow G qQ b)
    (h : distInfC G (constSubC G Cv lam) b = 0) : b = 0 := by
  classical
  obtain ⟨hG, hmax, hirr, hdim, hγQ, hCvQ, hJ, hγcl⟩ := hnf
  let R : G.RelSys := ⟨fun mu => (Sec5PosCurves.constSub G Cv mu).comap
    (Sec5PosCurves.betaEquiv G hG mu).toLinearMap⟩
  obtain ⟨s', Nr, pc, hpc, hrow, hrel, -, -, -, -, -, hid⟩ :=
    QuotientProof.exists_pivot_package G (C := Kb) hG R
  obtain ⟨p, hp⟩ : Cv.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    exact hirr.2.ne_top (by
      rw [eq_top_iff]; intro f _; simp [MvPolynomial.vanishingIdeal])
  have hsub : Cv ⊆ transl p (R.specialSet Kb) := by
    intro x hx
    have hY : IsIrred (transl (-p) Cv) := Periodic.isIrred_transl hirr (-p)
    have hmem : -p + x ∈ idComp (kerRows G Kb Nr) := by
      refine Set.mem_sUnion.2 ⟨transl (-p) Cv, ⟨hY, ⟨p, hp, neg_add_cancel p⟩, ?_⟩, ⟨x, hx, rfl⟩⟩
      intro y hy mu k
      obtain ⟨c, hc, hcN⟩ := hrel mu k
      refine Sec5PosCurves.rowMap_eq_zero_of_constSub G Cv hirr (hrow mu k)
        (d := Sec5PosCurves.betaEquiv G hG mu c) hc (fun j => ?_) hp y hy
      rw [hcN j]
      simp [Sec5PosCurves.betaEquiv, Sec5PosCurves.betaE, mul_comm]
    rw [hid] at hmem
    exact ⟨-p + x, hmem, by simp⟩
  obtain ⟨R0, hR0, -⟩ := WeakZilberPink.special_closure_proof G Cv hirr
  have hJR : coordJ G qQ ⊆ R.specialSet Kb := by
    rw [← hJ R0 hR0]
    exact Proofs.Projection.closure_subset G hR0 hsub
  -- rows constant on `Cv` have zero `G_J`-part
  have hgen : ∀ c : G.Idx lam → G.E lam, (∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) →
      (∃ z : Kb, ∀ y ∈ Cv, rowEvalB G G.cd.cls (fun i => (c i : Kb)) y = z) →
      ∀ j : G.Idx lam, qQ j.1 = false → c j = 0 := by
    intro c hc hz j hj
    have hcS : c ∈ Sec5PosCurves.constSub G Cv lam := Submodule.subset_span ⟨hc, hz⟩
    set c' := (Sec5PosCurves.betaEquiv G hG lam).symm c
    have hc' : c' ∈ R.R lam := by
      show (Sec5PosCurves.betaEquiv G hG lam) c' ∈ Sec5PosCurves.constSub G Cv lam
      simpa [c'] using hcS
    set b : G.Idx lam → ℕ → Kb := fun i => endoOf G lam (c i : Kb)
    have hb : IsRow G lam b := fun i => (Sec5PolarProof.endoOf_spec G lam (hc i)).1
    have hbc : ∀ i, b i 0 = (c' i : Kb) * G.β i.1 := by
      intro i
      show endoOf G lam (c i : Kb) 0 = _
      rw [(Sec5PolarProof.endoOf_spec G lam (hc i)).2]
      have : c i = (Sec5PosCurves.betaEquiv G hG lam) c' i := by simp [c']
      rw [this]
      simp [Sec5PosCurves.betaEquiv, Sec5PosCurves.betaE, mul_comm]
    have hzero : ∀ t : Kb, evalAdd (Fintype.card Fq) (b j) t = 0 := by
      intro t
      have hu : (Pi.single j.1 t : Fin G.n → Kb) ∈ R.specialSet Kb := hJR fun i hi => by
        have : i ≠ j.1 := fun h => by rw [h, hj] at hi; exact Bool.false_ne_true hi
        exact Pi.single_eq_of_ne (M := fun _ : Fin G.n => Kb) this t
      have h := QuotientProof.rowMap_eq_zero_of_mem G hG R hb ⟨c', hc', hbc⟩ hu
      unfold rowMap at h
      rw [Finset.sum_eq_single j] at h
      · simpa using h
      · intro i _ hne
        have : i.1 ≠ j.1 := fun h' => hne (Subtype.ext h')
        rw [Pi.single_eq_of_ne this]; simp [evalAdd]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    by_contra hne
    obtain ⟨-, -, ⟨B, hB⟩, -⟩ := hb j
    have hb0 : b j 0 ≠ 0 := by
      show endoOf G lam (c j : Kb) 0 ≠ 0
      rw [(Sec5PolarProof.endoOf_spec G lam (hc j)).2]
      exact fun h => hne (Subtype.ext h)
    have hfin := QuotientProof.finite_evalAdd_eq_zero (Fq := Fq) (C := Kb) hB hb0
    have : {x : Kb | evalAdd (Fintype.card Fq) (b j) x = 0} = Set.univ :=
      Set.eq_univ_of_forall hzero
    rw [this] at hfin
    exact Set.infinite_univ hfin
  have hall : ∀ d ∈ constSubC G Cv lam, ∀ j : G.Idx lam, qQ j.1 = false → d j = 0 := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem x hx => exact hgen x hx.1 hx.2
    | zero => intro j _; rfl
    | add x y _ _ hx hy => intro j hj; simp [hx j hj, hy j hj]
    | smul a x _ hx => intro j hj; simp [hx j hj]
  funext j
  by_cases hj : qQ j.1 = true
  · exact hb j hj
  · have hj' : qQ j.1 = false := by simpa using hj
    have hle : ‖b j‖ ≤ distInfC G (constSubC G Cv lam) b := by
      refine le_csInf ⟨_, 0, (constSubC G Cv lam).zero_mem, rfl⟩ ?_
      rintro t ⟨c, hc, rfl⟩
      have h1 : b j - coeE G (c j) = b j := by rw [hall c hc j hj']; simp [coeE]
      calc ‖b j‖ = ‖b j - coeE G (c j)‖ := by rw [h1]
        _ ≤ rowNorm G (fun i => b i - coeE G (c i)) :=
          le_ciSup (f := fun i => ‖b i - coeE G (c i)‖) (Set.finite_range _).bddAbove j
    rw [h] at hle
    exact norm_le_zero_iff.1 hle

/-! ## Assembly -/

theorem pow_bound_aux {t s ρ c M : ℝ} (r : ℕ) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hc : 0 < c) (hM : 1 ≤ M)
    (hs0 : 0 ≤ s) (hs : s ≤ t + ρ) (htM : (c * t) ^ r ≤ M) :
    s ^ r ≤ 2 ^ r * ((c ^ r)⁻¹ + ρ ^ r) * M := by
  have h1 : s ≤ 2 * max t ρ := by
    have := le_max_left t ρ; have := le_max_right t ρ; linarith
  have h2 : s ^ r ≤ 2 ^ r * max t ρ ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hs0 h1 r
  have h3 : max t ρ ^ r ≤ t ^ r + ρ ^ r := by
    rcases le_total t ρ with h | h
    · rw [max_eq_right h]; have := pow_nonneg ht r; linarith
    · rw [max_eq_left h]; have := pow_nonneg hρ r; linarith
  have hcr : 0 < c ^ r := pow_pos hc r
  have h4 : t ^ r ≤ (c ^ r)⁻¹ * M := by
    rw [mul_pow] at htM
    rw [inv_mul_eq_div, le_div_iff₀ hcr]; linarith
  have h5 : ρ ^ r ≤ ρ ^ r * M := le_mul_of_one_le_right (pow_nonneg hρ r) hM
  have h2r : (0 : ℝ) ≤ 2 ^ r := by positivity
  calc s ^ r ≤ 2 ^ r * max t ρ ^ r := h2
    _ ≤ 2 ^ r * ((c ^ r)⁻¹ * M + ρ ^ r * M) := by
        apply mul_le_mul_of_nonneg_left _ h2r; linarith
    _ = _ := by ring


section Assembly

variable (G : ProdModule Fq Kb)

/-- **The rows of `lem:limit`**: normalized relation rows `R_i = [A_i | P_i]` of `x_i` (identity
minor at `e_0` for `U`-most `i`), their limit `A_∞` along `U` (a `G_J`-row with identity minor),
and integral `G_Q`-rows `B_i` with `|P_i - B_i| ≤ ρ` and `|B_i|^r ≤ C M_i`. -/
theorem limit_rows (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hgam : GammanormStmt Fq Kb)
    (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S) :
    ∃ (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) (e0 : ∀ lam, Fin (S lam) ↪ G.Idx lam)
      (Rr B : ℕ → ∀ lam, Fin (S lam) → G.Idx lam → G.E lam) (ρ : Fin G.cd.ℓ → ℝ) (C : ℝ),
      (∀ lam a, IsJRow G qQ (A lam a)) ∧ (∀ lam b, qQ (e0 lam b).1 = false) ∧
      (∀ lam a b, A lam a (e0 lam b) = if a = b then 1 else 0) ∧
      (∀ i lam a, (fun j => (Rr i lam a j : Kb)) ∈ relSpan G lam (x i)) ∧
      (∀ lam a j, qQ j.1 = false →
        Tendsto (fun i => coeE G (Rr i lam a j)) (U : Filter ℕ) (𝓝 (A lam a j))) ∧
      (∀ i lam a j, qQ j.1 = true →
        absE (G.E lam) ((B i lam a j - Rr i lam a j : G.E lam) : Kb) ≤ ρ lam) ∧
      (∀ i lam a j, qQ j.1 = false → B i lam a j = 0) ∧ (∀ i lam a j, B i lam a j ∈ intE G lam) ∧
      ∀ᶠ i in (U : Filter ℕ), ∀ lam a j,
        absE (G.E lam) (B i lam a j : Kb) ^ (G.cd.ψ lam).r ≤ C * M i := by
  classical
  obtain ⟨hG, hmax, hirr, hdim, hγQ, hCvQ, hJ, hγcl⟩ := hbd.nf
  have hU := hbd.ultra
  have hxC : ∀ i, x i ∈ Cv := fun i => (hbd.opt i).2.1 rfl
  obtain ⟨cγ, hcγ0, hcγ⟩ := hgam G hP hT qQ γ Cv hbd.nf
  choose e R he hRrel hRid hRJ using fun i lam =>
    normalized_rows G hP hT qQ γ Cv hbd.nf (x i) (hbd.opt i) lam (S lam) (hbd.split i lam)
  obtain ⟨e0, he0⟩ : ∃ e0 : ∀ lam, Fin (S lam) ↪ G.Idx lam, ∀ᶠ i in (U : Filter ℕ), e i = e0 :=
    Ultrafilter.eventually_exists_iff.1 (Filter.Eventually.of_forall fun i => ⟨e i, rfl⟩)
  have he0Q : ∀ lam b, qQ (e0 lam b).1 = false := by
    obtain ⟨i, hi⟩ := he0.exists
    intro lam b; rw [← hi]; exact he i lam b
  haveI : ∀ lam, FiniteDimensional (RatFunc Fq) (G.E lam) := fun lam =>
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  haveI : ∀ lam, ProperSpace (Einf G lam) := fun lam => einf_properSpace G lam
  set AJ : ℕ → (∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) :=
    fun i lam a j => if qQ j.1 = true then 0 else coeE G (R i lam a j) with hAJ
  set Kc : Set (∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) :=
    Set.pi Set.univ fun lam => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
      Metric.closedBall (0 : Einf G lam) 1 with hKc
  have hKcc : IsCompact Kc :=
    isCompact_univ_pi fun lam => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  have hmem : ∀ i, AJ i ∈ Kc := by
    intro i lam _ a _ j _
    simp only [hAJ, Metric.mem_closedBall, dist_zero_right]
    split_ifs with hj
    · simp
    · rw [norm_coeE]; exact hRJ i lam a j (by simpa using hj)
  obtain ⟨A, -, hA⟩ := hKcc.ultrafilter_le_nhds (U.map AJ)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact Filter.mem_map.2 (Filter.univ_mem' hmem))
  rw [Ultrafilter.coe_map] at hA
  have hcoord : ∀ lam a j, Tendsto (fun i => AJ i lam a j) (U : Filter ℕ) (𝓝 (A lam a j)) :=
    fun lam a j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA lam) a) j
  choose ρ hρ0 happ using fun lam => approx_proof G lam
  choose cap hcapI hcap using happ
  set B : ℕ → ∀ lam, Fin (S lam) → G.Idx lam → G.E lam :=
    fun i lam a j => if qQ j.1 = true then cap lam (coeE G (R i lam a j)) else 0 with hBdef
  have hBR : ∀ i lam a j, qQ j.1 = true →
      absE (G.E lam) ((B i lam a j - R i lam a j : G.E lam) : Kb) ≤ ρ lam := by
    intro i lam a j hj
    simp only [hBdef, hj, ite_true]
    rw [← norm_coeE, ← coeE_sub, norm_sub_rev]
    exact hcap lam _
  have hBabs : ∀ i lam a j, qQ j.1 = true →
      absE (G.E lam) (B i lam a j : Kb) ≤ absE (G.E lam) (R i lam a j : Kb) + ρ lam := by
    intro i lam a j hj
    have h := (absEAbv G lam).add_le (R i lam a j) (B i lam a j - R i lam a j)
    rw [add_sub_cancel] at h
    change absE (G.E lam) _ ≤ absE (G.E lam) _ + absE (G.E lam) _ at h
    linarith [hBR i lam a j hj]
  set C : ℝ := ∑ lam, 2 ^ (G.cd.ψ lam).r * ((cγ ^ (G.cd.ψ lam).r)⁻¹ + ρ lam ^ (G.cd.ψ lam).r)
    with hCdef
  have hCterm : ∀ lam, 2 ^ (G.cd.ψ lam).r * ((cγ ^ (G.cd.ψ lam).r)⁻¹ + ρ lam ^ (G.cd.ψ lam).r) ≤ C :=
    fun lam => Finset.single_le_sum (f := fun lam => 2 ^ (G.cd.ψ lam).r *
      ((cγ ^ (G.cd.ψ lam).r)⁻¹ + ρ lam ^ (G.cd.ψ lam).r))
      (fun lam _ => by have := (hρ0 lam).le; positivity) (Finset.mem_univ lam)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun lam _ => by have := (hρ0 lam).le; positivity
  refine ⟨A, e0, R, B, ρ, C, ?_, he0Q, ?_, hRrel, ?_, hBR, ?_, ?_, ?_⟩
  · intro lam a j hj
    refine tendsto_nhds_unique (hcoord lam a j) ?_
    simp only [hAJ, hj, ite_true]; exact tendsto_const_nhds
  · intro lam a b
    refine tendsto_nhds_unique (hcoord lam a (e0 lam b)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [he0] with i hi
    simp only [hAJ, he0Q lam b, Bool.false_eq_true, ite_false]
    rw [← hi, hRid i lam a b]
    split_ifs <;> simp [coeE]
  · intro lam a j hj
    refine (hcoord lam a j).congr fun i => ?_
    simp [hAJ, hj]
  · intro i lam a j hj; simp [hBdef, hj]
  · intro i lam a j
    by_cases hj : qQ j.1 = true
    · simp only [hBdef, hj, ite_true]
      exact hcapI lam _
    · simp only [hBdef, hj, Bool.false_eq_true, ite_false]
      exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩
  · have hM1 : ∀ᶠ i in (U : Filter ℕ), 1 ≤ M i :=
      hU.1 (by rw [Nat.cofinite_eq_atTop]; exact hU.2.2.eventually_ge_atTop 1)
    filter_upwards [hM1] with i hi lam a j
    by_cases hj : qQ j.1 = true
    · have hq := qpart_bound G hG hmax qQ γ hγQ cγ hcγ0 hcγ (x i) (hCvQ (x i) (hxC i)) lam
        (R i lam a) (hRrel i lam a) (hRJ i lam a) j hj
      rw [← hbd.height i] at hq
      refine (pow_bound_aux _ (absE_nonneg _ _) (hρ0 lam).le hcγ0 hi (absE_nonneg _ _)
        (hBabs i lam a j hj) hq).trans ?_
      exact mul_le_mul_of_nonneg_right (hCterm lam) (by linarith)
    · simp only [hBdef, hj, Bool.false_eq_true, ite_false]
      rw [ZeroMemClass.coe_zero, show absE (G.E lam) (0 : Kb) = 0 by
        simpa using (absE_eq_zero_iff (G.E lam) (0 : G.E lam)).mpr rfl,
        zero_pow (G.cd.ψ lam).r_pos.ne']
      exact mul_nonneg hC0 (by linarith)

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- **`A_∞[σ y] = u`** for every sequence `σ_i ∈ Gal(k̄/K)`, with `u = -[f_{B_i}(γ)]`, from the data of
`limit_rows`. Route: `rowEqU_criterion` with `c` an integral approximation of `T^m A_∞` and the
relation rows `T^m R_i`: `f_c(σ x_i) - ψ_{T^m}(u_i) = σ f_{c + T^m B_i}(x_i)` and
`relation_height_bound` gives `ĥ ≤ max(ρ, 1)^r ĥ(y_i) + O_m(1)` along `U`. -/
theorem limit_rowEqU (hq : Fintype.card Fq = p ^ w) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb)
    (Cv : Set (Fin G.n → Kb)) (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ)
    (M : ℕ → ℝ) (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam)
    (Rr B : ℕ → ∀ lam, Fin (S lam) → G.Idx lam → G.E lam) (ρ : Fin G.cd.ℓ → ℝ) (C : ℝ)
    (hAJ : ∀ lam a, IsJRow G qQ (A lam a))
    (hRrel : ∀ i lam a, (fun j => (Rr i lam a j : Kb)) ∈ relSpan G lam (x i))
    (hlim : ∀ lam a j, qQ j.1 = false →
        Tendsto (fun i => coeE G (Rr i lam a j)) (U : Filter ℕ) (𝓝 (A lam a j)))
    (hBR : ∀ i lam a j, qQ j.1 = true →
        absE (G.E lam) ((B i lam a j - Rr i lam a j : G.E lam) : Kb) ≤ ρ lam)
    (hBJ : ∀ i lam a j, qQ j.1 = false → B i lam a j = 0) (hBint : ∀ i lam a, IsIntRow G (B i lam a))
    (hBC : ∀ᶠ i in (U : Filter ℕ), ∀ lam a j,
        absE (G.E lam) (B i lam a j : Kb) ^ (G.cd.ψ lam).r ≤ C * M i)
    (σ : ℕ → (Kb ≃ₐ[K] Kb)) (l : Σ lam, Fin (S lam)) :
    RowEqU p w U M G (A l.1 l.2) (fun i => fun j => σ i (x i j))
      (fun i => rowEvalB G G.cd.cls (fun j => -((B i l.1 l.2 j : G.E l.1) : Kb)) γ) := by
  classical
  obtain ⟨hG, hmax, hirr, hdim, hγQ, hCvQ, hJ, hγcl⟩ := hbd.nf
  have hU := hbd.ultra
  have hK := hbd.good
  have hxC : ∀ i, x i ∈ Cv := fun i => (hbd.opt i).2.1 rfl
  obtain ⟨lam, a⟩ := l
  dsimp only
  set ψ := G.cd.ψ lam with hψ
  set r := ψ.r with hr
  set q : ℝ := (Fintype.card Fq : ℝ) with hq'
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  set Hγ : ℝ := ∑ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight ψ (γ j.1) with hHγ
  have hHγ0 : 0 ≤ Hγ := Finset.sum_nonneg fun j _ =>
    ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
  have hσγ : ∀ i j, σ i (γ j) = γ j := fun i j => (σ i).commutes ⟨γ j, hbd.defγ j⟩
  have hxQ : ∀ i (j : Fin G.n), qQ j = true → x i j = γ j := fun i => hCvQ (x i) (hxC i)
  have hBint' : ∀ i j, ((B i lam a j : G.E lam) : Kb) ∈ endDiffs ψ := fun i j => hBint i lam a j
  obtain ⟨ρ0, hρ0, happ⟩ := approx_proof G lam
  set H : ℝ := 1 + |C| * Hγ with hH
  have hH1 : 1 ≤ H := by have := abs_nonneg C; nlinarith
  refine rowEqU_criterion G p w hq hG hmax U M hU lam (A lam a) _ _ H ?_ ?_ ρ0
    ((ρ0 + 1) ^ r + 1) ?_
  · refine Filter.Eventually.of_forall fun i => ?_
    rw [hhat_algEquiv G hG K hK (σ i) (x i), ← hbd.height i]
    have := hU.2.1 i
    nlinarith
  · filter_upwards [hBC] with i hi
    have hZ : IsIntRow G (fun j => -B i lam a j) := fun j => endDiffs_neg G lam _ (hBint' i j)
    refine (canHeight_rowEvalB_le_sum G hG hmax lam _ hZ γ).trans ?_
    have hterm : ∀ j : G.Idx lam, absE (G.E lam) ((-B i lam a j : G.E lam) : Kb) ^ r *
        ZilberPink.Infra.FFHeight.canHeight ψ (γ j.1) ≤
        (|C| * M i) * ZilberPink.Infra.FFHeight.canHeight ψ (γ j.1) := by
      intro j
      have h1 : absE (G.E lam) ((-B i lam a j : G.E lam) : Kb) = absE (G.E lam) (B i lam a j : Kb) :=
        (absEAbv G lam).map_neg _
      rw [h1]
      refine mul_le_mul_of_nonneg_right ((hi lam a j).trans ?_)
        (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (hU.2.1 i).le
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← Finset.mul_sum]
    have := hU.2.1 i
    have := abs_nonneg C
    nlinarith
  · intro m
    choose c hcI hc using fun j => happ (Tpow G lam m * A lam a j)
    have hcint : IsIntRow G c := fun j => mem_endDiffs_of_intE G hG hmax _ (hcI j)
    refine ⟨c, hcint, Real.iSup_le (fun j => hc j) hρ0.le, ?_⟩
    have hqm : 0 < q ^ m := by positivity
    have hlim' : ∀ᶠ i in (U : Filter ℕ), ∀ j : G.Idx lam, qQ j.1 = false →
        ‖A lam a j - coeE G (Rr i lam a j)‖ ≤ (q ^ m)⁻¹ := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : qQ j.1 = false
      · filter_upwards [Metric.tendsto_nhds.1 (hlim lam a j hj) _ (inv_pos.2 hqm)] with i hi _
        rw [dist_comm, dist_eq_norm] at hi; exact hi.le
      · exact Filter.Eventually.of_forall fun i h => absurd h hj
    set D : ℝ := ρ0 + q ^ m * |ρ lam| with hD
    have hM : ∀ᶠ i in (U : Filter ℕ), D ^ r * Hγ ≤ M i :=
      hU.1 (by rw [Nat.cofinite_eq_atTop]; exact hU.2.2.eventually_ge_atTop _)
    filter_upwards [hlim', hM] with i h1 h2
    set W : G.Idx lam → G.E lam := fun j => tE G lam m * B i lam a j with hW
    set Z : G.Idx lam → G.E lam := fun j => c j + W j with hZdef
    have hWint : ∀ j, ((W j : G.E lam) : Kb) ∈ endDiffs ψ := fun j => by
      rw [hW]; dsimp only
      rw [IntermediateField.coe_mul, tE_coe]
      exact (endoOf_polySmul G lam _ (hBint' i j)).1
    have hnW : ∀ j, ((-W j : G.E lam) : Kb) ∈ endDiffs ψ := fun j => endDiffs_neg G lam _ (hWint j)
    have hZint : IsIntRow G Z := fun j => by
      rw [hZdef]; dsimp only
      rw [IntermediateField.coe_add]
      exact TwoIneqB.add_mem_endDiffs G lam (hcint j) (hWint j)
    have eq1 : psiAct ψ (Polynomial.X ^ m)
        (rowEvalB G G.cd.cls (fun j => -((B i lam a j : G.E lam) : Kb)) γ) =
        rowEvalB G G.cd.cls (fun j => ((-W j : G.E lam) : Kb)) γ := by
      rw [← rowEvalB_poly G hG hmax lam _ _ (fun j => endDiffs_neg G lam _ (hBint' i j))]
      congr 1; funext j
      rw [hW]; dsimp only
      rw [IntermediateField.coe_neg, IntermediateField.coe_mul, tE_coe]; ring
    have eq2 : rowEvalB G G.cd.cls (fun j => ((-W j : G.E lam) : Kb)) γ =
        rowEvalB G G.cd.cls (fun j => ((-W j : G.E lam) : Kb)) (fun j => σ i (x i j)) := by
      refine rowEvalB_congr G lam _ hnW _ _ fun j hj => ?_
      have hBj : qQ j.1 = true := by
        by_contra hq0
        apply hj
        rw [hW]; dsimp only
        rw [hBJ i lam a j (by simpa using hq0)]; simp
      rw [hxQ i j.1 hBj, hσγ]
    have eq3 : rowEvalB G G.cd.cls (fun j => (c j : Kb)) (fun j => σ i (x i j)) -
        rowEvalB G G.cd.cls (fun j => ((-W j : G.E lam) : Kb)) (fun j => σ i (x i j)) =
        rowEvalB G G.cd.cls (fun j => (Z j : Kb)) (fun j => σ i (x i j)) := by
      have e : (fun j => (c j : Kb)) =
          (fun j => (Z j : Kb)) + fun j => ((-W j : G.E lam) : Kb) := by
        funext j; simp [hZdef]
      rw [e, rowEvalB_add G hG hmax lam _ _ hZint hnW, add_sub_cancel_right]
    rw [eq1, eq2, eq3, rowEvalB_algEquiv G K hK lam (σ i) _ hZint, canHeight_algEquiv G K hK]
    have hRs : (fun j => ((tE G lam m * Rr i lam a j : G.E lam) : Kb)) ∈ relSpan G lam (x i) := by
      have : (fun j => ((tE G lam m * Rr i lam a j : G.E lam) : Kb)) =
          tE G lam m • fun j => (Rr i lam a j : Kb) := by
        ext j; simp [Algebra.smul_def]
      rw [this]; exact Submodule.smul_mem _ _ (hRrel i lam a)
    refine (relation_height_bound G hG hmax lam Z hZint _ (x i) hRs).trans ?_
    have hterm : ∀ j : G.Idx lam,
        absE (G.E lam) ((Z j - tE G lam m * Rr i lam a j : G.E lam) : Kb) ^ r *
          ZilberPink.Infra.FFHeight.canHeight ψ (x i j.1) ≤
        (ρ0 + 1) ^ r * ZilberPink.Infra.FFHeight.canHeight ψ (x i j.1) +
          D ^ r * ZilberPink.Infra.FFHeight.canHeight ψ (γ j.1) := by
      intro j
      have hx0 := ZilberPink.Infra.FFHeight.canHeight_nonneg ψ (x i j.1)
      have hγ0 := ZilberPink.Infra.FFHeight.canHeight_nonneg ψ (γ j.1)
      have hcj := hc j
      rw [← norm_coeE]
      by_cases hj : qQ j.1 = true
      · have hA0 : A lam a j = 0 := hAJ lam a j hj
        rw [hA0, mul_zero, zero_sub, norm_neg] at hcj
        have hb : ‖coeE G (Z j - tE G lam m * Rr i lam a j)‖ ≤ D := by
          have e : Z j - tE G lam m * Rr i lam a j =
              c j + tE G lam m * (B i lam a j - Rr i lam a j) := by
            rw [hZdef, hW]; ring
          rw [e, coeE_add', coeE_mul']
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, ← Tpow_eq, norm_Tpow]
          simp only [norm_coeE] at hcj ⊢
          have h5 : q ^ m * absE (G.E lam) ((B i lam a j - Rr i lam a j : G.E lam) : Kb) ≤
              q ^ m * |ρ lam| :=
            mul_le_mul_of_nonneg_left ((hBR i lam a j hj).trans (le_abs_self _)) hqm.le
          linarith
        rw [hxQ i j.1 hj]
        have : ‖coeE G (Z j - tE G lam m * Rr i lam a j)‖ ^ r ≤ D ^ r :=
          pow_le_pow_left₀ (norm_nonneg _) hb r
        nlinarith [pow_nonneg (show (0:ℝ) ≤ ρ0 + 1 by linarith) r]
      · have hj' : qQ j.1 = false := by simpa using hj
        have hB0 : B i lam a j = 0 := hBJ i lam a j hj'
        have hb : ‖coeE G (Z j - tE G lam m * Rr i lam a j)‖ ≤ ρ0 + 1 := by
          have e : coeE G (Z j - tE G lam m * Rr i lam a j) =
              (coeE G (c j) - Tpow G lam m * A lam a j) +
                Tpow G lam m * (A lam a j - coeE G (Rr i lam a j)) := by
            simp only [hZdef, hW, hB0, mul_zero, add_zero]
            rw [← coeE_sub, coeE_mul', ← Tpow_eq]; ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_Tpow, norm_sub_rev]
          have h3 := h1 j hj'
          have h4 : q ^ m * ‖A lam a j - coeE G (Rr i lam a j)‖ ≤ 1 := by
            calc _ ≤ q ^ m * (q ^ m)⁻¹ := mul_le_mul_of_nonneg_left h3 hqm.le
              _ = 1 := mul_inv_cancel₀ hqm.ne'
          linarith
        have : ‖coeE G (Z j - tE G lam m * Rr i lam a j)‖ ^ r ≤ (ρ0 + 1) ^ r :=
          pow_le_pow_left₀ (norm_nonneg _) hb r
        nlinarith [pow_nonneg (show (0:ℝ) ≤ D by have := abs_nonneg (ρ lam); positivity) r]
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs := sum_block_le_hhat G hG lam (x i)
    rw [← hbd.height i] at hs
    have := pow_nonneg (show (0:ℝ) ≤ ρ0 + 1 by linarith) r
    nlinarith

/-- **`𝔥(u_l) < ∞`** from `|B_i|^r ≤ C M_i`. -/
theorem limit_hgt (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb)
    (Cv : Set (Fin G.n → Kb)) (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ)
    (M : ℕ → ℝ) (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (B : ℕ → ∀ lam, Fin (S lam) → G.Idx lam → G.E lam) (C : ℝ)
    (hBint : ∀ i lam a, IsIntRow G (B i lam a))
    (hBC : ∀ᶠ i in (U : Filter ℕ), ∀ lam a j,
        absE (G.E lam) (B i lam a j : Kb) ^ (G.cd.ψ lam).r ≤ C * M i)
    (l : Σ lam, Fin (S lam)) :
    hgtSeq (Fq := Fq) U M
      (fun i => rowEvalB G G.cd.cls (fun j => -((B i l.1 l.2 j : G.E l.1) : Kb)) γ) < ⊤ := by
  obtain ⟨hG, hmax, -⟩ := hbd.nf
  obtain ⟨lam, a⟩ := l
  set H : ℝ := ∑ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (γ j.1)
  refine lt_of_le_of_lt (hgtSeq_le_of_canHeight U M hbd.ultra (G.cd.ψ lam) _ (C * H) ?_)
    ENNReal.ofReal_lt_top
  filter_upwards [hBC] with i hi
  have hZ : IsIntRow G (fun j => -B i lam a j) := fun j => endDiffs_neg G lam _ (hBint i lam a j)
  have h := relation_height_bound G hG hmax lam (fun j => -B i lam a j) hZ 0 γ
    (by
      have : (fun j => ((0 : G.Idx lam → G.E lam) j : Kb)) = 0 := by ext; simp
      rw [this]; exact (relSpan G lam γ).zero_mem)
  refine h.trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.zero_apply, sub_zero]
  have h1 : absE (G.E lam) ((-B i lam a j : G.E lam) : Kb) = absE (G.E lam) (B i lam a j : Kb) :=
    (absEAbv G lam).map_neg _
  rw [h1, show C * ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (γ j.1) * M i =
    (C * M i) * ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (γ j.1) by ring]
  have := hi lam a j
  exact mul_le_mul_of_nonneg_right this
    (ZilberPink.Infra.FFHeight.canHeight_nonneg (G.cd.ψ lam) (γ j.1))

/-- **Independence over `𝒟`** (second paragraph of the proof of `lem:limit`): the entries of `u` of
each block are independent over `E_{λ,∞}` (`isZero_comb`, `rowHt_tendsto_zero_of_isZero`,
`CurveheightStmt` and `jrow_eq_zero_of_dist`), and `IndepStmt` applies. -/
theorem limit_indep (hch : CurveheightStmt Fq Kb) (hind : IndepStmt Fq Kb)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb) (hcross : CrossHyp Fq Kb G)
    (hq : Fintype.card Fq = p ^ w) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb)
    (Cv : Set (Fin G.n → Kb)) (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ)
    (M : ℕ → ℝ) (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (hbd : BDSetting G qQ γ Cv K U M x S)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) (e0 : ∀ lam, Fin (S lam) ↪ G.Idx lam)
    (xs : (Σ lam, Fin (S lam)) → ℕ → Kb) (T : ∀ lam, Finset (G.Idx lam → Kb))
    (hAJ : ∀ lam a, IsJRow G qQ (A lam a))
    (hAid : ∀ lam a b, A lam a (e0 lam b) = if a = b then 1 else 0)
    (hT : ∀ lam, ∀ c ∈ T lam, ∀ j, c j ∈ endDiffs (G.cd.ψ lam))
    (hxsT : ∀ l i, xs l i ∈
        psiSpan (G.cd.ψ l.1) ((fun c => rowEvalB G G.cd.cls c γ) '' (T l.1 : Set (G.Idx l.1 → Kb))))
    (hxs : ∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤)
    (hAu : ∀ l : Σ lam, Fin (S lam), RowEqU p w U M G (A l.1 l.2) x (xs l)) :
    ∀ R : (Σ lam, Fin (S lam)) → LL p U (Kb := Kb), (∀ l, IsInDL p U (R l)) →
      IsZeroInCompl hS M U R (fun l => uSeq U (xs l)) → R = 0 := by
  classical
  intro R hR hRz
  obtain ⟨hG, hmax, hirr, hdim, -, -, -, -⟩ := hbd.nf
  have hU := hbd.ultra
  have hK := hbd.good
  have hxC : ∀ i, x i ∈ Cv := fun i => (hbd.opt i).2.1 rfl
  have hy : ∀ᶠ i in (U : Filter ℕ), hhat G (x i) ≤ 1 * M i :=
    Filter.Eventually.of_forall fun i => by rw [hbd.height i, one_mul]
  unfold IndepStmt at hind
  have hΛ : ∀ l : Σ lam, Fin (S lam), IsFGPsiModuleIn (G.cd.ψ l.1) K (psiSpan (G.cd.ψ l.1)
      ((fun c => rowEvalB G G.cd.cls c γ) '' (T l.1 : Set (G.Idx l.1 → Kb)))) :=
    fun l => fg_span G hG hmax K hK γ hbd.defγ l.1 (T l.1) (hT l.1)
  have hxm : ∀ l : Σ lam, Fin (S lam), uSeq U (xs l) ∈ upowOf U (psiSpan (G.cd.ψ l.1)
      ((fun c => rowEvalB G G.cd.cls c γ) '' (T l.1 : Set (G.Idx l.1 → Kb)))) :=
    fun l => ⟨xs l, rfl, Filter.Eventually.of_forall (hxsT l)⟩
  have key := hind p w G hZO hZS hcross hq U M hU hG hmax K hK (ι := Σ lam, Fin (S lam))
    (fun l => l.1) _ hΛ (fun l => uSeq U (xs l)) hxm hxs
  refine key ?_ R hR hRz
  intro lam c hc
  set b : G.Idx lam → Einf G lam := fun j => ∑ a : Fin (S lam), c ⟨⟨lam, a⟩, rfl⟩ * A lam a j
    with hb
  have h0 := isZero_comb G p w hq hG hmax U M hU S A x xs 1 hy hxs hAu lam c hc
  have ht := rowHt_tendsto_zero_of_isZero G p w hq hG hmax U M hU lam b x 1 hy h0
  obtain ⟨cU, hcU, hlim, cc, hcc, hineq⟩ := hch G hG hmax Cv hirr hdim U M hU x hxC
    ⟨1, 1, one_pos, one_pos, fun i => by rw [← hbd.height i]; simp⟩
  have hδ := tendsto_nhds_unique (hlim lam b) ht
  have hd := hineq lam b
  rw [hδ] at hd
  have hd0 : 0 ≤ distInfC G (constSubC G Cv lam) b :=
    Real.sInf_nonneg fun t ⟨_, _, ht⟩ => ht ▸ Real.iSup_nonneg fun _ => norm_nonneg _
  have hdist : distInfC G (constSubC G Cv lam) b = 0 := by
    have h1 : distInfC G (constSubC G Cv lam) b ^ (G.cd.ψ lam).r ≤ 0 := by
      by_contra hcon; push Not at hcon; nlinarith
    exact pow_eq_zero_iff (G.cd.ψ lam).r_pos.ne' |>.1
      (le_antisymm h1 (pow_nonneg hd0 _))
  have hbJ : IsJRow G qQ b := fun j hj => by
    simp only [hb, hAJ lam _ j hj, mul_zero, Finset.sum_const_zero]
  have hb0 := jrow_eq_zero_of_dist G qQ γ Cv hbd.nf lam b hbJ hdist
  funext ⟨⟨lam', a⟩, h⟩
  subst h
  have := congrFun hb0 (e0 lam' a)
  simp only [hb, hAid, Pi.zero_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this
  exact this

end Assembly

/-- **`lem:limit`** from `lem:gammanorm`, `lem:curveheight` and `prop:indep`. -/
theorem limit_of_deps (hgam : GammanormStmt Fq Kb) (hch : CurveheightStmt Fq Kb)
    (hind : IndepStmt Fq Kb) : LimitStmt Fq Kb := by
  classical
  intro G p _ _ _ w hP hT hZO hZS hcross hq qQ γ Cv K U M x S hbd
  obtain ⟨hG, hmax, -, -, -, -, -, -⟩ := hbd.nf
  obtain ⟨A, e0, Rr, B, ρ, C, hAJ, he0, hAid, hRrel, hlim, hBR, hBJ, hBI, hBC⟩ :=
    limit_rows G hP hT hgam qQ γ Cv K U M x S hbd
  have hBint : ∀ i lam a, IsIntRow G (B i lam a) := fun i lam a j =>
    mem_endDiffs_of_intE G hG hmax _ (hBI i lam a j)
  choose T hT hTspan using fun lam => gen_rows G hG hmax lam
  set xs : (Σ lam, Fin (S lam)) → ℕ → Kb :=
    fun l i => rowEvalB G G.cd.cls (fun j => -((B i l.1 l.2 j : G.E l.1) : Kb)) γ with hxsdef
  have hneg : ∀ i lam a j, -((B i lam a j : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    intro i lam a j
    exact endDiffs_neg G lam _ (hBint i lam a j)
  have hxsT : ∀ l i, xs l i ∈
      psiSpan (G.cd.ψ l.1) ((fun c => rowEvalB G G.cd.cls c γ) '' (T l.1 : Set (G.Idx l.1 → Kb))) :=
    fun l i => hTspan l.1 (fun j => -B i l.1 l.2 j) (fun j => intE_neg G _ (hBI i l.1 l.2 j)) γ
  have hxs : ∀ l, hgtSeq (Fq := Fq) U M (xs l) < ⊤ := fun l =>
    limit_hgt G qQ γ Cv K U M x S hbd B C hBint hBC l
  have hAu : ∀ (σ : ℕ → (Kb ≃ₐ[K] Kb)) (l : Σ lam, Fin (S lam)),
      RowEqU p w U M G (A l.1 l.2) (fun i => fun j => σ i (x i j)) (xs l) := fun σ l =>
    limit_rowEqU G p w hq qQ γ Cv K U M x S hbd A Rr B ρ C hAJ hRrel hlim hBR hBJ hBint hBC σ l
  refine ⟨A, xs, T, hAJ, fun lam => ⟨e0 lam, he0 lam, hAid lam⟩, hT, hxsT, hxs, hAu, ?_⟩
  exact limit_indep G p w hch hind hZO hZS hcross hq qQ γ Cv K U M x S hbd A e0 xs T hAJ hAid hT
    hxsT hxs (fun l => hAu (fun _ => AlgEquiv.refl) l)

end

end ZilberPinkCurves.Limit
