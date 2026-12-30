module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Rigid
public import DrinfeldZilberPinkLowDim.Proofs.Galois
public import DrinfeldZilberPinkLowDim.Proofs.Headline
public import DrinfeldZilberPinkCurves.Proofs.BHCount
public import DrinfeldZilberPinkCurves.Proofs.BHFibre
public import DrinfeldZilberPinkCurves.Proofs.BHParams

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `prop:bh`: optimal points of bounded height on a curve in normal form

Manuscript (release v0.1.0), Proposition `prop:bh` and its proof. `C = C_0 × {γ}` is in normal form
in `G'' = G_J × G_Q`. The proof reruns the count of [LD, Theorem 7.11] (`Sec7Proofs.rigid_proof`)
with `𝒜 = ∅`.

## Route (deviation P-BH1, see `MANUSCRIPT_ISSUES.md`)

The manuscript fixes the `G_Q`-coordinate `ζ` of the logarithm and moves `P'` into the parameters,
with the incidence `[I | M'] z_J + P' ζ = Ω_Λ u`. We keep instead the incidence of [LD, Section 7]
(`Rigid.incid`, `[I | M'] z = Ω_Λ u` on all of `G''`, with `V = C`), and only restrict the charts:
the pivots lie in the `G_J`-columns (`IsJChart`), so `M'` contains the `G_J`-part `M'` and the
`G_Q`-part `P'` of the manuscript. Over any parameter point the `G_Q`-part `z_Q` of a point of the
fibre is a logarithm of `γ` of size `≤ R` (finitely many), and for fixed `z_Q` the `G_J`-part lies
in an affine space of dimension `j - m` (`m ≥ 1` rows with pivots in `G_J`): the manuscript's
Ax-Schanuel argument then shows that all fibres are finite (`fibre_finite_J`). With this, the whole
count of [LD, Section 7] (`fibre_card`, `strata`, `bk_ball`, `leaf`) applies verbatim
(`count_incid_of_fin`); [LD, Proposition 7.8] (`AL_proof`) and `prop:leaf` (`leaf_proof`) hold for
every optimal point of every irreducible `V`, so no replacement of [LD, Proposition 7.8] is needed.
`lem:logalg` is not used (the coordinates of `ζ` never enter the equations).

## Sub-lemmas (statement-first split)

* `fibre_finite_J` (sorried): the fibres of the incidence of a chart with pivots in `G_J`
  (`m ≥ 1`) are finite (manuscript, *Incidence*).
* `count_incid_of_fin` (sorried): [LD, Theorem 7.11], *The count*, for any family of charts whose
  incidence fibres are finite (the proof of `Sec7Proofs.count_incid_proof` with `truncation_a`
  replaced by the hypothesis).
* `parameters_J` (sorried): the charts with pivots in `G_J` (manuscript, *Charts*, *Parameters*):
  `lem:nfrel` puts the pivots in `G_J`, `lem:gammanorm` bounds `P'`, and [LD, Lemma 7.2] gives the
  heights and the parameters `u_σ`.
* `bh_count`, `bh_rigid`, `bh_finite_of_deps` (proved from the above): the count of conjugates,
  bounded degree, finitely many closures `⟨x⟩`, isolation.
-/

universe u v w z

namespace ZilberPinkCurves.BH

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPinkLowDim.Sec7Proofs

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- A chart whose pivot columns are `G_J`-columns (`qQ = false`). -/
def IsJChart (qQ : Fin G.n → Bool) (ch : Chart G) : Prop :=
  ∀ lam (i : Fin (ch.s lam)), qQ (ch.piv lam i).1 = false

/-! ## Sorried sub-lemmas -/

/-- **Finite incidence fibres for charts with pivots in `G_J`** (manuscript, proof of `prop:bh`,
*Incidence*). Let `C = C_0 × {γ}` be in normal form and `ch` a chart with `m ≥ 1` whose pivots lie
in the `G_J`-columns. For every parameter point `y` over `C_∞`, the fibre
`{z : |z| ≤ R, e(z) ∈ C, [I | M'(y)] z = Ω_Λ u(y)}` is finite.

Route: `z_Q` is a logarithm of `γ` of size `≤ R`, so it takes finitely many values (the period
lattice is discrete); an infinite fibre gives (`exists_irrAn_of_infinite_fibre`, shrunk below the
injectivity radius of `e`) an irreducible analytic `Y₁` of positive dimension on which `z_Q` is
constant, inside `a + L` with `L = ker [I | M'] ∩ {z_Q = 0}` of dimension `j - m`. `lem:posfibres`
(`Sec7PosFibres.posfibres_proof`, `m' = n - j + m`) puts `e(Y₁)` in `C^{an, m'}`, which is empty:
the only positive-dimensional irreducible subvariety of `C` is `C`, and a special coset containing
`C` contains `G_J × {0} = J_C`, of dimension `j > j - m`. -/
theorem fibre_finite_J (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (P : PeriodData G Ki) (ch : Chart G) (hJ : IsJChart G qQ ch) (hm : 1 ≤ ch.m) (R : ℝ)
    (y : ch.PIdx → Ki) : (incidFibre ch P Cv R y).Finite :=
  BHFibre.fibre_finite_J_proof G hP hT qQ γ Cv hnf P ch hJ hm R y

/-- **The count of [LD, Theorem 7.11] for charts with finite incidence fibres** (sorried, exact
statement). This is `Sec7Proofs.count_incid_proof` (`Proofs/Sec7CountIncid.lean`) with its only
use of `anLocus G Kb s V ⊆ A` (through `lem:truncation`(a), `truncation_a_proof`, inside
`fibre_card_proof` and `strata_local`) replaced by the hypothesis `hfin` that the incidence fibres
of the charts in the family `good` are finite. Route: copy `fibre_card_proof`, `strata_local`,
`strata_assembled`, `count_incid_chart` and `count_incid_proof` with `hfin` in place of
`truncation_a_proof` (the Laurent-piece fibres are subsets of the incidence fibres). -/
theorem count_incid_of_fin (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hBK : H_BinyaminiKato Fq Ki) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (V : Set (Fin G.n → Kb))
    (hV : IsIrred V) (hVK : IsDefinedOver K V) (P : PeriodData G Ki) (good : Chart G → Prop)
    (hfin : ∀ ch : Chart G, good ch → ∀ (R : ℝ) (y : ch.PIdx → Ki),
      (incidFibre ch P V R y).Finite) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ch : Chart G), good ch →
      ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε :=
  BHCount.count_incid_of_fin G hP hT hBK hG hmax K hK V hV hVK P good hfin g hgK R hR δ₀ hδ₀ hδ₀k cM

/-- **Charts with pivots in `G_J`** (manuscript, proof of `prop:bh`, *Charts* and *Parameters*;
adapted from `Sec7Proofs.parameters_proof`, [LD, Lemma 7.2]). For an optimal point `x` of `C` with
`ĥ(x) ≤ h₀` and a pair `(N, a)` for `x`: by `lem:nfrel` the `G_J`-columns of `N` have rank `s_λ`
in each block, so the pivot minor `N_1` of largest absolute value among the `G_J`-columns is
invertible; `ι(N_1)^{-1} ι(N) = [I | M' | P']` has `|M'| ≤ 1` (Cramer) and, since each row lies in
`R_{x,λ} ⊗ E_{λ,∞}`, `‖β_Q‖_γ ≤ ‖β_J‖_y ≤ |β_J| h₀^{1/r_λ}`, so `|P'| ≤ c_γ^{-1} max(1, h₀)^{1/r}`
by `lem:gammanorm`. The coordinates in the bases `ε` are bounded by `c` and have height
`≤ c cx^c`, and the parameters `u_σ` of the conjugates are as in [LD, Lemma 7.2(b),(c)] (with
`|u_σ| ≤ c R`, the constant now depending on the bound for `|[I | M' | P']|`). -/
theorem parameters_J (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hgam : GammanormStmt Fq Kb)
    (hrel : NfrelStmt Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (P : PeriodData G Ki) (h₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin G.n → Kb), x ∈ optimalPoints G Kb Cv → hhat G x ≤ h₀ →
      ∀ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq)
        (t : Fin G.n → Kb), IsTorsRelBasis G Kb x k N → a ≠ 0 → G.Phi Kb a t = 0 →
        x ∈ transl t (idComp (kerRows G Kb N)) →
        ∃ (ch : Chart G) (M : ch.MIdx → RatFunc Fq), IsJChart G qQ ch ∧
          (∀ lam, ch.s lam = k lam) ∧
          (∀ z : Fin G.n → Ki,
            (∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0) ↔
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z = 0) ∧
          (∀ b, ‖algebraMap (RatFunc Fq) Ki (M b)‖ ≤ c) ∧
          ∀ (R : ℝ) (x' : Fin G.n → Kb) (z : Fin G.n → Ki), 0 ≤ R → x' ∈ conjSet K x →
            G.expPt Ki z = embPt x' → (∀ i, ‖z i‖ ≤ R) →
            (∃ uσ : ch.UIdx → RatFunc Fq,
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
                ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b))) ∧
            ∀ uσ : ch.UIdx → RatFunc Fq,
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
                  ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b)) →
                multHeightT Fq (Sum.elim M uσ) ≤ c * (1 + R) ^ c * cxPair' G N a ^ c :=
  BHParams.parameters_J_proof G hP hT hgam hrel qQ γ Cv hnf K hK P h₀

/-! ## The count of conjugates (adapted from `Sec7Proofs.rigid_count`) -/

/-- **The count** (adapted from `ZilberPinkLowDim.Sec7Proofs.rigid_count`, `Proofs/Sec7Rigid.lean`):
for optimal `x` with `ĥ(x) ≤ h₀` and `cx(x) ≤ c D^κ`, the counted conjugates number at most
`C_ε D^{c'' ε}`. The charts of `parameters_J` have pivots in `G_J` and `m = codim ⟨x⟩ ≥ 2`
(`lem:nfrel`), so their incidence fibres are finite (`fibre_finite_J`) and `count_incid_of_fin`
applies. -/
theorem bh_count (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hBK : H_BinyaminiKato Fq Ki) (hgam : GammanormStmt Fq Kb)
    (hrel : NfrelStmt Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (hVK : IsDefinedOver K Cv) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (h₀ c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (R : ℝ) (hR : 0 < R) (δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin G.n → Kb,
      x ∈ optimalPoints G Kb Cv → hhat G x ≤ h₀ →
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ →
      ({x' | x' ∈ conjSet K x ∧
          (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
          ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard : ℝ) ≤
        C * (sepDeg K x : ℝ) ^ (c'' * ε) := by
  classical
  obtain ⟨hG, hmax, hV, -⟩ := id hnf
  obtain ⟨P⟩ := exists_periodData (Ki := Ki) G hG
  obtain ⟨cp, hcp, hpar⟩ := parameters_J (Ki := Ki) G hPv hTv hgam hrel qQ γ Cv hnf K hK P h₀
  set good : Chart G → Prop := fun ch => IsJChart G qQ ch ∧ 1 ≤ ch.m with hgood
  have hfin : ∀ ch : Chart G, good ch → ∀ (R : ℝ) (y : ch.PIdx → Ki),
      (incidFibre ch P Cv R y).Finite := fun ch hch R y =>
    fibre_finite_J G hP hT qQ γ Cv hnf P ch hch.1 hch.2 R y
  set K0 : ℝ := cp * (1 + R) ^ cp * (2 * c) ^ cp with hK0
  refine ⟨κ * cp, by positivity, fun ε hε => ?_⟩
  obtain ⟨C, hC, hcount⟩ := count_incid_of_fin G hP hT hBK hG hmax K hK Cv hV hVK P good hfin g
    hgK R hR δ₀ hδ₀ hδ₀k cp ε hε
  refine ⟨C * (max 1 K0) ^ ε, by positivity, fun x hxo hxh hxc => ?_⟩
  obtain ⟨k, N, a, t, hN, ha, hat, hxt, hle⟩ := exists_cx_pair_le G hPv hTv hG hmax x
  obtain ⟨ch, M, hJ, hsk, hrow, hMb, hlog⟩ := hpar x hxo hxh k N a t hN ha hat hxt
  have hconj := parameters_conj_proof G hG K hK x k N a t hN hat hxt
  -- the chart has `m = codim ⟨x⟩ ≥ 2`
  have hm : 1 ≤ ch.m := by
    obtain ⟨-, hdim, -⟩ := PointClosureProof.normalized_point_closure_proof G (C := Kb) hPv hTv
      hG hmax x
    have hk : ∀ lam, sDeg G Kb lam x = k lam := by
      intro lam
      rw [sDeg, ← (hN lam).2.2.2, finrank_span_eq_card (hN lam).2.2.1, Fintype.card_fin]
    have : sTot G Kb x = ch.m := by
      rw [sTot, Chart.m]
      exact Finset.sum_congr rfl fun lam _ => by rw [hk, hsk]
    have hxs := ((hrel G hPv hTv qQ γ Cv hnf).1 x hxo).1
    omega
  set X : ℝ := cxPair' G N a with hX
  have hX1 : 1 ≤ X := one_le_cxPair' G N a
  set Ht : ℝ := max 1 (cp * (1 + R) ^ cp * X ^ cp) with hHt
  obtain ⟨hTfin, hTcard⟩ := hcount ch ⟨hJ, hm⟩ M hMb Ht (le_max_left _ _)
  set T := countedIncid G K Cv P ch R g δ₀ M Ht with hTdef
  set Cnt := {x' | x' ∈ conjSet K x ∧
    (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
    ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖} with hCnt
  set φ : (ch.UIdx → RatFunc Fq) × (Fin G.n → Ki) → Fin G.n → Kb := fun w =>
    if h : ∃ x' : Fin G.n → Kb, embPt (Ki := Ki) x' = G.expPt Ki w.2 then h.choose else 0
  have hsub : Cnt ⊆ φ '' T := by
    rintro x' ⟨hx', ⟨z, hz, hzR⟩, j, hj⟩
    obtain ⟨⟨uσ, huσ⟩, hall⟩ := hlog R x' z hR.le hx' hz hzR
    have hht := hall uσ huσ
    obtain ⟨t', hN', ht', hx''⟩ := hconj x' hx'
    refine ⟨(uσ, z), ⟨hht.trans (le_max_right _ _), hzR, huσ, ⟨j, by rw [hz]; exact hj⟩, x, hxo,
      x', hx', hz, k, N, a, t', hsk, hN', ha, ht', hx'', hrow⟩, ?_⟩
    have h : ∃ x'' : Fin G.n → Kb, embPt (Ki := Ki) x'' = G.expPt Ki z := ⟨x', hz.symm⟩
    simp only [φ, dif_pos h]
    funext i
    have := congrFun (h.choose_spec.trans hz) i
    exact (algebraMap Kb Ki).injective this
  have hcard : (Cnt.ncard : ℝ) ≤ T.ncard := by
    exact_mod_cast (Set.ncard_le_ncard hsub (hTfin.image φ)).trans (Set.ncard_image_le hTfin)
  set D : ℝ := (sepDeg K x : ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast one_le_sepDeg K x
  have hXc : X ≤ 2 * c * D ^ κ := by
    have : X ≤ 2 * cx G Kb x := hle
    nlinarith
  have hDk : 1 ≤ D ^ κ := Real.one_le_rpow hD1 hκ.le
  have hDkc : 1 ≤ D ^ (κ * cp) := Real.one_le_rpow hD1 (by positivity)
  have hHt : Ht ≤ max 1 K0 * D ^ (κ * cp) := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hDkc
    · have h1 : X ^ cp ≤ (2 * c * D ^ κ) ^ cp :=
        Real.rpow_le_rpow (by linarith) hXc hcp.le
      have h2 : (2 * c * D ^ κ) ^ cp = (2 * c) ^ cp * D ^ (κ * cp) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
      calc cp * (1 + R) ^ cp * X ^ cp ≤ cp * (1 + R) ^ cp * ((2 * c) ^ cp * D ^ (κ * cp)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)
        _ = K0 * D ^ (κ * cp) := by rw [hK0]; ring
        _ ≤ max 1 K0 * D ^ (κ * cp) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hHtε : Ht ^ ε ≤ (max 1 K0) ^ ε * D ^ (κ * cp * ε) := by
    calc Ht ^ ε ≤ (max 1 K0 * D ^ (κ * cp)) ^ ε :=
          Real.rpow_le_rpow (by positivity) hHt hε.le
      _ = (max 1 K0) ^ ε * D ^ (κ * cp * ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
  calc (Cnt.ncard : ℝ) ≤ T.ncard := hcard
    _ ≤ C * Ht ^ ε := hTcard
    _ ≤ C * ((max 1 K0) ^ ε * D ^ (κ * cp * ε)) := mul_le_mul_of_nonneg_left hHtε hC
    _ = C * (max 1 K0) ^ ε * D ^ (κ * cp * ε) := by ring

/-! ## Bounded degree and finiteness (adapted from `Sec7Proofs.rigid_of_drafts`, `𝒜 = ∅`) -/

/-- The constant polynomial `1`, the generator of the ideal of `𝒜 = ∅`. -/
def gOne : Fin 1 → MvPolynomial (Fin G.n) Kb := fun _ => 1

theorem gOne_coeff (K : IntermediateField (RatFunc Fq) Kb) :
    ∀ j e, (gOne G j).coeff e ∈ K := by
  intro j e
  classical
  simp only [gOne, MvPolynomial.coeff_one]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

theorem gOne_zeroLocus : (∅ : Set (Fin G.n → Kb)) =
    MvPolynomial.zeroLocus Kb (Ideal.span (Set.range (gOne G))) := by
  have h1 : (1 : MvPolynomial (Fin G.n) Kb) ∈ Ideal.span (Set.range (gOne G)) :=
    Ideal.subset_span ⟨0, rfl⟩
  refine (Set.eq_empty_of_forall_notMem fun x hx => ?_).symm
  have := (MvPolynomial.mem_zeroLocus_iff.mp hx) 1 h1
  simp at this

/-- **`prop:bh` with the Galois bound as a hypothesis** (adapted from
`ZilberPinkLowDim.Sec7Proofs.rigid_of_drafts` with `𝒜 = ∅`, `s = 2`). -/
theorem bh_rigid (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hBK : H_BinyaminiKato Fq Ki) (hgam : GammanormStmt Fq Kb)
    (hrel : NfrelStmt Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (hVK : IsDefinedOver K Cv) (h₀ c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    {x | x ∈ optimalPoints G Kb Cv ∧ hhat G x ≤ h₀ ∧
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ}.Finite := by
  obtain ⟨hG, hmax, hV, -⟩ := id hnf
  set g := gOne G
  have hgK := gOne_coeff G K
  have hgA := gOne_zeroLocus G
  obtain ⟨R, hR, δ₀, hδ₀, hδ₀k, hq⟩ := counted_quarter (Ki := Ki) G hG K hK ∅ g hgK hgA h₀
  obtain ⟨c'', hc'', hcount⟩ := bh_count (Ki := Ki) G hP hT hPv hTv hBK hgam hrel qQ γ Cv hnf K
    hK hVK g hgK h₀ c κ hc hκ R hR δ₀ hδ₀ hδ₀k
  obtain ⟨C, hC, hcountC⟩ := hcount (1 / (2 * c'')) (by positivity)
  set D₀ : ℕ := ⌊16 * C ^ 2⌋₊ + 1
  refine (finite_of_degree_bound G hPv hTv hG hmax K hK Cv hV ∅ 2 h₀ c κ D₀).subset ?_
  rintro x ⟨hxo, hxh, hxc⟩
  have hxs := ((hrel G hPv hTv qQ γ Cv hnf).1 x hxo).1
  refine ⟨hxo, Set.notMem_empty x, hxs, hxh, hxc, ?_⟩
  have hA' := hcountC x hxo hxh hxc
  have hq' := hq x (Set.notMem_empty x) hxh
  have hexp : c'' * (1 / (2 * c'')) = 1 / 2 := by field_simp
  rw [hexp] at hA'
  have hD : (sepDeg K x : ℝ) ≤ 16 * C ^ 2 := by
    refine degree_bound (Nat.cast_nonneg _) hC ?_
    have : (sepDeg K x : ℝ) ≤ 4 * ({x' | x' ∈ conjSet K x ∧
        (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
        ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard : ℝ) := by exact_mod_cast hq'
    linarith
  have := Nat.lt_floor_add_one (16 * C ^ 2)
  have : (sepDeg K x : ℝ) < ⌊16 * C ^ 2⌋₊ + 1 := lt_of_le_of_lt hD this
  exact_mod_cast this.le

/-! ## `prop:bh` -/

/-- **`prop:bh`** from `lem:gammanorm` and `lem:nfrel` (`lem:logalg` is not needed, deviation
P-BH1). -/
theorem bh_finite_of_deps (hgam : GammanormStmt Fq Kb) (hlog : LogalgStmt.{v, w, z} Fq Kb)
    (hrel : NfrelStmt Fq Kb) : BhFiniteStmt.{v, w, z} Fq Kb := by
  intro G Ki _ _ _ _ _ _ hP hT hPR hBG hBK qQ γ Cv hnf h₀
  obtain ⟨hG, hmax, hC, -⟩ := id hnf
  obtain ⟨K, hK, hCK⟩ := ZilberPinkLowDim.Headline.goodFieldHyp_holds G Cv hG hmax hC
  obtain ⟨c, κ, hc, hκ, hgal⟩ := galois_proof G hP hT hPR hBG hG hmax K hK Cv hC hCK
  set h₁ : ℝ := max h₀ 0
  have hc' : 0 < c * (1 + h₁) ^ κ :=
    mul_pos hc (Real.rpow_pos_of_pos (by linarith [le_max_right h₀ 0]) _)
  refine (bh_rigid (Ki := Ki) G (ZilberPink.Infra.H_Pink_univ hP) (ZilberPink.Infra.H_Tate_univ hT)
    hP hT hBK hgam hrel qQ γ Cv hnf K hK hCK h₀ (c * (1 + h₁) ^ κ) κ hc' hκ).subset ?_
  rintro x ⟨hxo, hxh⟩
  exact ⟨hxo, hxh, hgal h₁ x hxo (le_max_right _ _) (hxh.trans (le_max_left _ _))⟩

end

end ZilberPinkCurves.BH
