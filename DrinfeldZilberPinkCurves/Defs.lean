module

public import DrinfeldZilberPinkCurves.Spec
public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SiuDef
public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Further definitions

The definitions of the paper that the proofs use beyond those in the statements
(`DrinfeldZilberPinkCurves.Spec`) and those of the formalization of the companion paper on
products of dimension at most four: curves in normal form, the embedding `ι : E_{λ,∞} → C_∞`,
heights of rows over `E_λ` and `E_{λ,∞}`, relations in the completed space of normalized heights
through partial sums, analytic charts with a logarithm, and the standing data of the proof of the
bounded degree theorem.
-/

universe u v w

namespace ZilberPinkCurves

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## 1. Curves in normal form (`def:normal`) -/

section Normal

variable (G : ProdModule Fq Kb)

/-- The coordinate subgroup `{0} × G_Q` (the coordinates with `qQ i = true`). -/
def coordQ (qQ : Fin G.n → Bool) : Set (Fin G.n → Kb) := {x | ∀ i, qQ i = false → x i = 0}

/-- `j = dim G_J`. -/
def jDim (qQ : Fin G.n → Bool) : ℕ := (Finset.univ.filter fun i => qQ i = false).card

/-- **`def:normal`.** The curve `Cv ⊆ G'' = G_J × G_Q` is in normal form `C_0 × {γ}`: `G''` is a
normalized product with maximal orders, its coordinates are split by `qQ` (`false` = `G_J`,
`true` = `G_Q`), `Cv` is an irreducible curve whose points have `G_Q`-coordinate `γ`,
`J_{Cv} = G_J × {0}` (equivalently `J_{C_0} = G_J`), and `⟨(0, γ)⟩ = {0} × G_Q` (equivalently
`⟨γ⟩ = G_Q`). The point `γ` is stored with `G_J`-coordinates `0`. (Deviation N1: the manuscript also
asks that `G_J` and `G_Q` have "the same blocks"; this is notational and not used.) -/
def IsNormalFormCurve (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) :
    Prop :=
  IsNormalized G ∧ HasMaxOrders G ∧ IsIrred Cv ∧ varDim Cv = 1 ∧ γ ∈ coordQ G qQ ∧
    (∀ x ∈ Cv, ∀ i, qQ i = true → x i = γ i) ∧
    (∀ R : G.RelSys, R.IsClosureOf Kb Cv → R.specialSet Kb = coordJ G qQ) ∧
    IsSpecialClosure G Kb (coordQ G qQ) {γ}

end Normal

/-! ## 2. The Carlitz module (`cor:bm`) -/

section Carlitz

variable (Fq Kb)

variable {Fq Kb}

end Carlitz

/-! ## 3. Rows over `E_{λ,∞}` and their heights (`ssec:prelim`, [LD, Section 5.3]) -/

section RowHeights

variable (G : ProdModule Fq Kb)

/-- The embedding `ι : E_{λ,∞} → C_∞` extending `E_λ ⊆ k̄ ⊆ C_∞` by continuity (for a `CinfField`
`Ki` whose norm restricts to `|·|` on `E_λ`, this is an isometric ring embedding). -/
def iotaE (Ki : Type*) [NormedField Ki] [Algebra Kb Ki] (lam : Fin G.cd.ℓ) (x : Einf G lam) : Ki :=
  UniformSpace.Completion.extension
    (fun y : WithAbs (absEAbv G lam) => algebraMap Kb Ki ((WithAbs.ofAbs y : G.E lam) : Kb))
    (AbsoluteValue.Completion.toCompletion x)

/-- `ĥ_{ψ_λ}`. -/
abbrev hhatBlock (lam : Fin G.cd.ℓ) (z : Kb) : ℝ :=
  ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) z

/-- A clearing denominator of a row over `E_λ`: `a ∈ A ∖ 0` with `a c ∈ B_λ^{n_λ}`. -/
def clearDen (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) : Polynomial Fq :=
  Classical.epsilon fun a : Polynomial Fq =>
    a ≠ 0 ∧ ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam)

/-- **`‖c‖_y^{r_λ}` for a row `c` over `E_λ`**: `ĥ(f_{a c}(y)) / |a|^{r_λ}` for a clearing `a`
(independent of `a` by homogeneity, [LD, Section 5.3]). -/
def rowHtE (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) : ℝ :=
  hhatBlock G lam (rowEvalB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb)) y) /
    absApow G lam (clearDen G lam c)

/-- **`‖b‖_y^{r_λ}` for a row `b` over `E_{λ,∞}`**: the limit of `rowHtE` along rows over `E_λ`
(it exists, since `|‖b‖_y^r - ‖b'‖_y^r| ≤ |b - b'|^r ĥ(y)`, [LD, Section 5.3]). -/
def rowHtInf (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) : ℝ :=
  Filter.limUnder (Filter.comap (fun c : G.Idx lam → G.E lam => fun i => coeE G (c i)) (𝓝 b))
    fun c => rowHtE G lam c y

/-- `N_Γ ⊗ E_λ`: the `E_λ`-span of the rows over `B_λ` that are constant on `Γ` (same as
`ZilberPinkLowDim.Sec5PosCurves.constSub`). -/
def constSubC (Γ : Set (Fin G.n → Kb)) (lam : Fin G.cd.ℓ) :
    Submodule (G.E lam) (G.Idx lam → G.E lam) :=
  Submodule.span (G.E lam) {c | (∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) ∧
    ∃ z : Kb, ∀ y ∈ Γ, rowEvalB G G.cd.cls (fun i => (c i : Kb)) y = z}

/-- `dist(b, V ⊗ E_{λ,∞})` (same as `ZilberPinkLowDim.Sec5PosCurves.distInf`). -/
def distInfC {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam))
    (b : G.Idx lam → Einf G lam) : ℝ :=
  sInf {t | ∃ c ∈ V, t = rowNorm G (fun i => b i - coeE G (c i))}

/-- The `E_{λ,∞}`-span of an `E_λ`-subspace of rows. -/
def spanInf {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam)) :
    Submodule (Einf G lam) (G.Idx lam → Einf G lam) :=
  Submodule.span (Einf G lam) ((fun c : G.Idx lam → G.E lam => fun i => coeE G (c i)) '' V)

/-- The Zariski closure of a set of `k̄`-points. -/
def zarCl {N : ℕ} (S : Set (Fin N → Kb)) : Set (Fin N → Kb) :=
  MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb S)

end RowHeights

/-! ## 4. The completed space of normalized heights (`ssec:ultra`) -/

section Ultra

variable {X : Type*} [Field X] (h : X → ℝ) (M : ℕ → ℝ) (U : Ultrafilter ℕ)

/-- `R[x] = 0` in `\widehat{𝓜}` for a family indexed by a finite type: `𝔥` of the partial sums
tends to `0` (the `Fintype` version of `ZilberPinkLowDim.IsZeroInCompletion`). -/
def IsZeroInCompl {s : RingAut (UPow X U)} {ι : Type*} [Fintype ι] (R : ι → SkewLaurent s)
    (x : ι → UPow X U) : Prop :=
  Tendsto (fun N => frakH h M U (∑ l, truncApply (R l) N (x l))) atTop (𝓝 0)

end Ultra

section UltraRows

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
variable (G : ProdModule Fq Kb)

/-- `ψ_λ(x) ∈ 𝕃` for `x ∈ E_{λ,∞}`, through `Θ : E_{λ,∞} → k̄((τ^{-1}))` ([LD, Section 5.6],
`ZilberPinkLowDim.Sec5.thetaCoeff`) and `k̄((τ^{-1})) → 𝕃`, `τ ↦ τ_0^w`. -/
def thetaL {lam : Fin G.cd.ℓ} (x : Einf G lam) : LL p U (Kb := Kb) :=
  embedL p w (Kst (Kb := Kb) U) (skewOf (thetaCoeff G x))

/-- `[y] ∈ 𝒦^n` for a sequence of points `y_i ∈ G(k̄)`. -/
def uPt (y : ℕ → Fin G.n → Kb) : Fin G.n → Kst (Kb := Kb) U :=
  fun j => Ultraproduct.mk U _ (fun i => y i j)

/-- The class of a sequence in `k̄`. -/
def uSeq (a : ℕ → Kb) : Kst (Kb := Kb) U := Ultraproduct.mk U _ a

/-- `R ∈ 𝒟`: coefficients diagonal in `k̄` (for `𝕃 = LL p U`). -/
def IsInDL (R : LL p U (Kb := Kb)) : Prop := ∀ k, ∃ c : Kb, R.coeff k = dg U c

/-- The row `ψ(b) ∈ 𝕃^n` of a row `b` of block `λ` over `E_{λ,∞}`, zero outside block `λ`. -/
def rowLL {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) : Fin G.n → LL p U (Kb := Kb) :=
  fun j => if hj : G.cd.cls j = lam then thetaL p w U G (b ⟨j, hj⟩) else 0

/-- `b[y] = [x]` in `\widehat{𝓜}`, for a row `b` of block `λ` over `E_{λ,∞}`, a sequence of points
`y` and a sequence `x` in `k̄`, with `𝔥` built from the Weil height. -/
def RowEqU {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) (y : ℕ → Fin G.n → Kb) (x : ℕ → Kb) :
    Prop :=
  IsZeroInCompl (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
    (Sum.elim (rowLL p w U G b) (fun _ : Unit => -1))
    (Sum.elim (uPt U G y) (fun _ : Unit => uSeq U x))

/-- `𝔥` of the class of a sequence in `k̄`. -/
def hgtSeq (a : ℕ → Kb) : ℝ≥0∞ := hgt (Fq := Fq) U M (uSeq U a)

end UltraRows

/-! ## 5. Analytic charts with a logarithm (`prop:pos`) -/

section Chart

variable (G : ProdModule Fq Kb)
variable (Ki : Type*) [NormedField Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki]

/-- `X(C_∞)`: the zero set over `Ki` of the ideal of `X`. -/
def ptsOver {N : ℕ} (X : Set (Fin N → Kb)) : Set (Fin N → Ki) :=
  MvPolynomial.zeroLocus Ki ((MvPolynomial.vanishingIdeal Kb X).map
    (MvPolynomial.map (algebraMap Kb Ki)))

/-- The closed unit polydisc of `Ki^d`. -/
def unitBall (d : ℕ) : Set (Fin d → Ki) := {z | ∀ i, ‖z i‖ ≤ 1}

/-- **An analytic chart of `X(C_∞)` with a logarithm** (the data `U`, `ℓ` of `prop:pos` near a
point): restricted power series `L_1, …, L_n` in `d` variables (`L = ℓ ∘ x`), such that
`x(z) = e_{G'}(L(z))` lies in `X(C_∞)` for `z` in the unit polydisc, `z ↦ x(z)` is injective there,
and the linear parts of the `L_i` have rank `d` (so `x` is an immersion and `ℓ = L ∘ x^{-1}` is an
analytic inverse of `e_{G'}` on the image). Deviation P1: the manuscript takes an open subset of
the smooth locus; a chart of this kind exists around every smooth point, and the proof of
`prop:pos` only uses the chart. -/
def LogChart (X : Set (Fin G.n → Kb)) (d : ℕ) (L : Fin G.n → MvPowerSeries (Fin d) Ki) : Prop :=
  (∀ i, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (L i)) ∧
    (∀ z ∈ unitBall Ki d, G.expPt Ki (fun i => evalPS (L i) z) ∈ ptsOver Ki X) ∧
    Set.InjOn (fun z => G.expPt Ki (fun i => evalPS (L i) z)) (unitBall Ki d) ∧
    LinearIndependent Ki (fun k : Fin d => fun i : Fin G.n =>
      MvPowerSeries.coeff (Finsupp.single k 1) (L i))

end Chart

/-! ## 6. Hypotheses -/

section TauMat

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (w : ℕ)

end TauMat

section SiuProd

variable {K' : Type*} [Field K']

end SiuProd

section Hyps

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (Fq Kb)

/-- **Zywina's Tate conjecture at infinity, `K[τ_0]` form.** It implies the weaker
`H_ZywinaTateInfKt`, which is the form in the statements.
Source: Zywina, *The Sato-Tate law for Drinfeld modules*, arXiv:1110.4098v1 (Trans. AMS 368 (2016)),
**Corollary 4.9** (Section 4.4, Case 1, with `t = T`), which rests on Tamagawa, RIMS Kokyuroku 925
(1995) 89-94, Theorem (2.1), details by Stalder, Compositio 146 (2010) 561-598; used by the
manuscript only in `lem:crossblock` (products with several isogeny classes).

Form used. Let `ψ, ψ'` be Drinfeld `A`-modules of generic characteristic and equal rank over a
finite extension `K ⊆ k̄` of `k`, written in the `p`-Frobenius `τ_0` (`Φ = ψ_T`, `Φ' = ψ'_T`, restriction
of scalars to `𝔽_p[T]`). If there is no nonzero `u ∈ K[τ_0]` with `Φ u = u Φ'` (no nonzero
`𝔽_p[T]`-homomorphism `ψ' → ψ` over `K`), then every `R ∈ K^perf((τ_0^{-1}))` with `Φ R = R Φ'` is `0`.

Derivation from the source: `R` is a `Gal(K̄/K)`-invariant element of
`Hom(K̄((t^{-1})) ⊗ M_{ψ'}(t), K̄((t^{-1})) ⊗ M_ψ(t))` (Zywina §4.4: the base change of `M(t)` to
`K((t^{-1}))` is `K((τ_0^{-1}))` with `t^{-1}` acting by right multiplication with `Φ^{-1}`), so by
Cor. 4.9 applied to `M_{ψ'}(t) ⊕ M_ψ(t)` (étale, pure of weight `1/(w r)`) it lies in
`Hom_{K(t)}(M_{ψ'}(t), M_ψ(t)) ⊗ 𝔽_p((t^{-1}))`; the lattice argument of `lem:homkt` turns a nonzero
`K(t)`-linear `τ_0`-equivariant map into a nonzero `u ∈ K[τ_0]` with `Φ u = u Φ'`. This form is a
consequence of Cor. 4.9 and weaker than it. -/
def H_ZywinaTateInf : Prop :=
  ∀ (p w : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p], Fintype.card Fq = p ^ w →
  ∀ (ψ ψ' : DrinfeldData Fq Kb), ψ.s = 1 → ψ'.s = 1 → ψ.r = ψ'.r →
  ∀ K : IntermediateField (RatFunc Fq) Kb, FiniteDimensional (RatFunc Fq) K →
    (∀ j, ψ.κ j ∈ K) → (∀ j, ψ'.κ j ∈ K) →
    (∀ u : LF p Kb, u.IsPoly → (∀ k, u.coeff k ∈ K) → PhiL p w ψ * u = u * PhiL p w ψ' → u = 0) →
    ∀ R : LF p Kb, (∀ k, R.coeff k ∈ perfSet Fq Kb p K) → PhiL p w ψ * R = R * PhiL p w ψ' → R = 0

end Hyps

/-! ## 7. The standing data of the proof of `thm:bd` (Section 7) -/

section BD

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- **The setting of Section 7** (after `thm:bd`): `Cv = C_0 × {γ}` in normal form, defined with
`γ`, the modules and their endomorphisms over `K`; a nonprincipal ultrafilter `U` and `M_i → ∞`;
pairwise distinct optimal points `x_i = (y_i, γ)` with `M_i = ĥ(x_i)` and a split `S` of
`s = codim ⟨x_i⟩` independent of `i`. (The manuscript passes to a set in `U` to make the split
constant; here it is assumed for all `i`.) -/
structure BDSetting (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (K : IntermediateField (RatFunc Fq) Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) : Prop where
  nf : IsNormalFormCurve G qQ γ Cv
  good : IsGoodField G K
  defC : IsDefinedOver K Cv
  defγ : ∀ i, γ i ∈ K
  j2 : 2 ≤ jDim G qQ
  ultra : UltraSetting U M
  opt : ∀ i, x i ∈ optimalPoints G Kb Cv
  inj : Function.Injective x
  height : ∀ i, M i = hhat G (x i)
  split : ∀ i lam, sDeg G Kb lam (x i) = S lam

/-- The `J`-part of a row: a row of block `λ` supported on the `G_J`-coordinates. -/
def IsJRow (qQ : Fin G.n → Bool) {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) : Prop :=
  ∀ j : G.Idx lam, qQ j.1 = true → b j = 0

/-- The `Q`-part condition for a row: supported on the `G_Q`-coordinates. -/
def IsQRow (qQ : Fin G.n → Bool) {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) : Prop :=
  ∀ j : G.Idx lam, qQ j.1 = false → b j = 0

/-- The stabilizer `𝔖 = Stab(C')(k̄)` of a set under translations. -/
def stabSet {N : ℕ} (C' : Set (Fin N → Kb)) : Set (Fin N → Kb) := {c | transl c C' = C'}

/-- The difference variety `D_{C'} = closure {c_1 - c_2 : c_1, c_2 ∈ C'}`. -/
def diffVar {N : ℕ} (C' : Set (Fin N → Kb)) : Set (Fin N → Kb) :=
  zarCl {z | ∃ c₁ ∈ C', ∃ c₂ ∈ C', z = c₁ - c₂}


/-- The vector `ι(b) ∈ C_∞^n` of a row `b` of block `λ` over `E_{λ,∞}` (zero outside block `λ`). -/
def iotaRow (Ki : Type*) [NormedField Ki] [Algebra Kb Ki] {lam : Fin G.cd.ℓ}
    (b : G.Idx lam → Einf G lam) : Fin G.n → Ki :=
  fun j => if hj : G.cd.cls j = lam then iotaE G Ki lam (b ⟨j, hj⟩) else 0

/-- **The output of `lem:quotient`.** For the Section 7 setting `bd` and the limit data `xs`
(entries of `u`), a normalized product `G'` with maximal orders (the quotient `J'`), a special
quotient map `π : G_J → J'` (an `A`-linear polynomial map over `K` depending only on the
`G_J`-coordinates, with uniformly bounded fibres on `Cv`), and rows `A'` of `J'` (one for each row of
`A_∞`, indexed by the same set `Σ λ, Fin (S λ)`) such that, with `z_i = π(x_i)` and `C' = closure π(Cv)`:
`ι(A')` has rank `s`, `ker ι(A')` contains no `Lie` of a nonzero special subgroup of `J'`, `C'` is a
curve with `J_{C'} = J'`, `D_{C'}` is a surface, the stabilizer of `C'` is finite, and
`A'[σ z] = u` for every sequence `σ_i ∈ Gal(k̄/K)` (in particular `σ = 1`). -/
def IsQuotData (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (Ki : Type*) [NormedField Ki] [Algebra Kb Ki]
    (qQ : Fin G.n → Bool) (Cv : Set (Fin G.n → Kb)) (K : IntermediateField (RatFunc Fq) Kb)
    (x : ℕ → Fin G.n → Kb) (S : Fin G.cd.ℓ → ℕ) (xs : (Σ lam, Fin (S lam)) → ℕ → Kb)
    (G' : ProdModule Fq Kb) (π : Fin G'.n → MvPolynomial (Fin G.n) Kb)
    (blk' : (Σ lam, Fin (S lam)) → Fin G'.cd.ℓ) (A' : ∀ l, G'.Idx (blk' l) → Einf G' (blk' l)) :
    Prop :=
  IsNormalized G' ∧ HasMaxOrders G' ∧ IsALinear G G' Kb π ∧
    (∀ k m, (π k).coeff m ∈ K) ∧
    (∀ y y' : Fin G.n → Kb, (∀ i, qQ i = false → y i = y' i) → polyMap π Kb y = polyMap π Kb y') ∧
    (∃ b : ℕ, ∀ z, (Cv ∩ polyMap π Kb ⁻¹' {z}).Finite ∧ (Cv ∩ polyMap π Kb ⁻¹' {z}).ncard ≤ b) ∧
    LinearIndependent Ki (fun l => iotaRow G' Ki (A' l)) ∧
    (∀ R : G'.RelSys, (∀ v ∈ R.lieSet (C := Ki), ∀ l, ∑ j, iotaRow G' Ki (A' l) j * v j = 0) →
      R.dim = 0) ∧
    IsIrred (zarCl (polyMap π Kb '' Cv)) ∧ varDim (zarCl (polyMap π Kb '' Cv)) = 1 ∧
    (∀ R : G'.RelSys, R.IsClosureOf Kb (zarCl (polyMap π Kb '' Cv)) → R.specialSet Kb = Set.univ) ∧
    varDim (diffVar (zarCl (polyMap π Kb '' Cv))) = 2 ∧
    (stabSet (zarCl (polyMap π Kb '' Cv))).Finite ∧
    ∀ (σ : ℕ → (Kb ≃ₐ[K] Kb)) (l : Σ lam, Fin (S lam)),
      RowEqU p w U M G' (A' l) (fun i => polyMap π Kb (fun j => σ i (x i j))) (xs l)

end BD


/-! ## 8. Helpers for Sections 6 and 8 (`lem:homkt`, `lem:reduced`, `cor:reduced`, `lem:hassevar`) -/

section Helpers8

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (w : ℕ) (G : ProdModule Fq Kb)

/-- `a ∈ A` as an element of `E_{λ,∞}`. -/
def polyEinf (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : Einf G lam :=
  coeE G (algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a))

/-- `ψ_{λ,c}(z)` for `c ∈ B_λ` given by its differential. -/
def psiEnd (lam : Fin G.cd.ℓ) (c z : Kb) : Kb := evalAdd (Fintype.card Fq) (endoOf G lam c) z

/-- The `B_λ`-submodule of `ψ_λ(k̄)` generated by a finite set. -/
def bSpan (lam : Fin G.cd.ℓ) (S : Finset Kb) : Set Kb :=
  {z | ∃ c : S → Kb, (∀ s, c s ∈ endDiffs (G.cd.ψ lam)) ∧ z = ∑ s, psiEnd G lam (c s) s}

/-- `O_{K,S}`: the elements of `K` with poles only in `S`, as a subset of `k̄`. -/
def okS (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K)) : Set Kb :=
  {y | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩}

/-- `O_{K,S}[w_1, …, w_t]`. -/
def okSAdj (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K)) {t : ℕ}
    (wv : Fin t → Kb) : Set Kb :=
  Subring.closure (okS K S ∪ Set.range wv)

end Helpers8

end

end ZilberPinkCurves
