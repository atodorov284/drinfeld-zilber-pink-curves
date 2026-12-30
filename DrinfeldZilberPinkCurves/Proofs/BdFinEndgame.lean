module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.BdFinSmall
public import DrinfeldZilberPinkCurves.Infra.BdFinLarge
public import DrinfeldZilberPinkCurves.Infra.BdFinPsi
public import DrinfeldZilberPinkCurves.Infra.BdFinSep
public import DrinfeldZilberPinkCurves.Infra.RowHt
public import DrinfeldZilberPinkCurves.Proofs.MovingEntry
public import DrinfeldZilberPinkCurves.Proofs.MovingTrunc
public import DrinfeldZilberPinkLowDim.Infra.QuotientMap
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Taylor
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.ALAux
public import DrinfeldZilberPinkLowDim.Infra.Sec7PeriodData
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BHPos

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `thm:bdfin`, case "all generators small" (`small_endgame`)

Sub-lemma `small_endgame` of leaf F-BDFIN of `goals/zp-curves` (worker `galois-endgame`).
Manuscript (release v0.1.0) the manuscript, proof of
Theorem 8.5 (`thm:bdfin`), l. 482, from "Choose `a ∈ A ∖ {0}`" on.

## Split (statement first)

Fix a nonprincipal ultrafilter `U` and `M_n = ĥ(x_n) + 1`.

* `exists_exact_repr`: one `a ≠ 0` with `ψ_a(x_{i,n}) = ∑_l ψ_{b_{il,n}}(w_{l,n})` exactly (the
  torsion points of the paper are killed by a fixed multiple, since they form a finite set).
* `exists_indep`: a set `I` of coordinates such that the classes `[z_i]`, `i ∈ I`, of
  `z = Φ_a(x)` are blockwise independent modulo `𝔥 = 0`, and every other coordinate `z_j` satisfies a
  relation `𝔥(e_j z_j + ∑_{i ∈ I} e_{ji} z_i) = 0` with `e_j ≠ 0`. This replaces the matrix `U` of
  the paper (deviation: coordinate choice instead of a general invertible `U`).
* `moving_poly`: `prop:moving` applied to the coordinates `I` (the product `∏ ψ_λ^{|I_λ|}`), after
  the division `b = T^k b' + d` that puts `z` in the form `Φ^{k_n}(u) + r` over `O_{K',S}[w_n]`:
  a polynomial in the `z_i`, `i ∈ I`, whose coefficients are polynomials in `z` of height `0`, and
  which vanishes along `U`, has all coefficients vanishing along `U`.
* `exists_curve_relation`: two polynomial functions on an irreducible curve are algebraically
  dependent.
* `hgt_eq_zero_of_endo`, `exists_coord_hgt_ne_zero`, `hgt_eval_eq_zero`: heights in `𝒦`.
* `curve_of_rows`: `[LD, Lemma 3.1(b),(e)]`; if `n - 1` independent rows `e_j ∘ ψ_a` are constant
  on `C`, then `C` is a translate of a special subgroup of dimension `1`.

`small_endgame_proof` assembles these: `|I| ≥ 2` contradicts `moving_poly` with constant
coefficients, and `|I| = 1` makes every `s_j` constant along `U` (Łoś for finitely many roots), hence
constant on `C`, and `curve_of_rows` concludes.
-/

universe v w

namespace ZilberPinkCurves.BdFinEndgame

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft ZilberPinkCurves.BdFin Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The classes of the coordinates `z_i`, `i ∈ I`, are blockwise independent modulo `𝔥 = 0` in
`𝒦` (the hypothesis of `prop:moving`, restricted to the coordinates in `I`). -/
def IndepOn (G : ProdModule Fq Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ) (z : Fin G.n → ℕ → Kb)
    (I : Finset (Fin G.n)) : Prop :=
  ∀ (lam : Fin G.cd.ℓ) (e : G.Idx lam → ℕ → Kb), (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
    (∀ j, j.1 ∉ I → e j = 0) →
    hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (uSeq U (z j.1))) = 0 → ∀ j, e j = 0

/-- The polynomial `∑_e c_e X_i^{q^e}` of the additive polynomial `c` in the variable `i`. -/
def addPoly {σ : Type*} (c : ℕ → Kb) (i : σ) : MvPolynomial σ Kb :=
  ∑ᶠ e : ℕ, MvPolynomial.C (c e) * MvPolynomial.X i ^ (Fintype.card Fq ^ e)

theorem eval_addPoly {σ : Type*} {c : ℕ → Kb} (hc : ∃ N, ∀ e, N < e → c e = 0) (i : σ)
    (y : σ → Kb) :
    MvPolynomial.eval y (addPoly (Fq := Fq) c i) = evalAdd (Fintype.card Fq) c (y i) := by
  obtain ⟨N, hN⟩ := hc
  unfold addPoly
  rw [QuotientProof.finsum_addPoly_eq (Fq := Fq) c hN, DenisAxSchanuel.evalAdd_eq_sum hN, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

theorem phiAG_ne_zero (ψ : DrinfeldData Fq Kb) {a : Polynomial Fq} (ha : a ≠ 0) :
    phiAG ψ a ≠ 0 := by
  intro h
  have h0 : phiAG ψ a 0 = Invariant.alpha a := Invariant.phiAG_zero ψ a
  rw [h, Pi.zero_apply] at h0
  exact Invariant.alpha_ne_zero ha h0.symm

theorem uSeq_evalAdd (U : Ultrafilter ℕ) {f : ℕ → Kb} (hf : ∃ N, ∀ i, N < i → f i = 0)
    (v : ℕ → Kb) :
    evalAdd (Fintype.card Fq) f (uSeq U v) = uSeq U (fun n => evalAdd (Fintype.card Fq) f (v n)) := by
  obtain ⟨N, hN⟩ := hf
  exact Sec9Wiring.evalAdd_mk U hN v

/-- A nonzero polynomial in two variables vanishes identically in the second variable for only
finitely many values of the first (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`). -/
theorem finite_bad {P : MvPolynomial (Fin 2) Kb} (hP : P ≠ 0) :
    {c : Kb | ∀ y : Kb, MvPolynomial.eval (fun k : Fin 2 => if k = 0 then c else y) P = 0}.Finite := by
  classical
  by_contra hinf
  set d := max (P.degreeOf 0) (P.degreeOf 1) + 1
  obtain ⟨S0, hS0, hS0c⟩ := Set.Infinite.exists_subset_card_eq hinf d
  obtain ⟨S1, hS1c⟩ := Infinite.exists_subset_card_eq Kb d
  apply hP
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P ![S0, S1] ?_ ?_
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, hS0c, d]; omega
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hS1c, d]; omega
  · intro v hv
    have h0 : v 0 ∈ S0 := by simpa using hv 0
    have hv' : v = fun k : Fin 2 => if k = 0 then v 0 else v 1 := by
      funext k; fin_cases k <;> simp
    rw [hv']
    exact hS0 h0 (v 1)

/-- Łoś for a finite set of values. -/
theorem ultra_const_of_finite (U : Ultrafilter ℕ) {B : Set Kb} (hB : B.Finite) (f : ℕ → Kb)
    (hf : ∀ᶠ n in (U : Filter ℕ), f n ∈ B) : ∃ c : Kb, ∀ᶠ n in (U : Filter ℕ), f n = c := by
  classical
  have hU : {n | f n ∈ B} ∈ U := hf
  have heq : {n | f n ∈ B} = ⋃ c ∈ (hB.toFinset : Set Kb), {n | f n = c} := by
    ext n; simp
  rw [heq, Ultrafilter.finite_biUnion_mem_iff hB.toFinset.finite_toSet] at hU
  obtain ⟨c, -, hc⟩ := hU
  exact ⟨c, hc⟩

/-- `[∑_k e_k(v_k)] = ∑_k e_k([v_k])` in `𝒦`. -/
theorem uSeq_sum_evalAdd {ι : Type*} [Fintype ι] (U : Ultrafilter ℕ) (e : ι → ℕ → Kb)
    (he : ∀ k, ∃ N, ∀ i, N < i → e k i = 0) (v : ι → ℕ → Kb) :
    ∑ k, evalAdd (Fintype.card Fq) (e k) (uSeq U (v k)) =
      uSeq U (fun n => ∑ k, evalAdd (Fintype.card Fq) (e k) (v k n)) := by
  simp_rw [fun k => uSeq_evalAdd (Fq := Fq) U (he k) (v k)]
  unfold uSeq
  rw [← map_sum]
  congr 1
  funext n
  simp [Finset.sum_apply]

/-- `b` lies in the `A`-span of `β`. -/
def InASpan {m : ℕ} (β : Fin m → Kb) (b : Kb) : Prop :=
  ∃ c : Fin m → Polynomial Fq, b = ∑ j, polyToK (Fq := Fq) (c j) * β j

omit [Fintype Fq] in
/-- Polynomial part of a rational function: the rest has negative degree. -/
theorem frac_decomp (x : RatFunc Fq) : ∃ p : Polynomial Fq,
    x - algebraMap (Polynomial Fq) (RatFunc Fq) p = 0 ∨
      (x - algebraMap (Polynomial Fq) (RatFunc Fq) p).intDegree < 0 := by
  classical
  have hxnd := RatFunc.num_div_denom x
  have hmon := RatFunc.monic_denom x
  have hd := RatFunc.denom_ne_zero x
  set n := x.num
  set d := x.denom
  refine ⟨n /ₘ d, ?_⟩
  have hdA : algebraMap (Polynomial Fq) (RatFunc Fq) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  have hx : x - algebraMap (Polynomial Fq) (RatFunc Fq) (n /ₘ d) =
      algebraMap _ _ (n %ₘ d) / algebraMap _ _ d := by
    rw [← hxnd, eq_div_iff hdA, sub_mul, div_mul_cancel₀ _ hdA, ← map_mul, ← map_sub]
    congr 1
    have := Polynomial.modByMonic_add_div n d
    linear_combination (-1 : Polynomial Fq) * this
  by_cases hr : n %ₘ d = 0
  · left; rw [hx, hr, map_zero, zero_div]
  · right
    have hrA : algebraMap (Polynomial Fq) (RatFunc Fq) (n %ₘ d) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hr
    rw [hx, RatFunc.intDegree_div hrA hdA, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
    have := Polynomial.natDegree_modByMonic_lt n hmon
      (fun h => hr (by rw [h, Polynomial.modByMonic_one]))
    omega

theorem InASpan.add {m : ℕ} {β : Fin m → Kb} {x y : Kb} (hx : InASpan (Fq := Fq) β x)
    (hy : InASpan (Fq := Fq) β y) : InASpan (Fq := Fq) β (x + y) := by
  obtain ⟨c, rfl⟩ := hx; obtain ⟨d, rfl⟩ := hy
  exact ⟨c + d, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩

theorem InASpan.smul {m : ℕ} {β : Fin m → Kb} {x : Kb} (hx : InASpan (Fq := Fq) β x)
    (a : Polynomial Fq) : InASpan (Fq := Fq) β (polyToK (Fq := Fq) a * x) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun j => a * c j, by simp only [Finset.mul_sum, map_mul, mul_assoc]⟩

/-- **A lattice of finite index in `B_λ`.** A `k`-basis `β` of `E_λ` inside `B_λ`
(`BdFinPsi.exists_clear_fin`) and `δ ≠ 0` with `δ B_λ ⊆ ⊕ A β_j`: every class of `B_λ / ⊕ A β_j`
has a representative `∑ frac(x_j) β_j` of absolute value `≤ max |β_j|`, so the quotient is finite
(`finite_endDiffs_absE_le_proof`) and is killed by the product of the annihilators. -/
theorem exists_lattice (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (lam : Fin G.cd.ℓ) :
    ∃ (m : ℕ) (β : Fin m → Kb) (δ : Polynomial Fq), δ ≠ 0 ∧
      (∀ j, β j ∈ endDiffs (G.cd.ψ lam)) ∧
      ∀ b ∈ endDiffs (G.cd.ψ lam), InASpan (Fq := Fq) β (polyToK δ * b) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  let bE := Module.finBasis (RatFunc Fq) (G.E lam)
  obtain ⟨a0, ha0, hclear⟩ := BdFinPsi.exists_clear_fin G lam hmax (fun j => bE j)
  let β : Fin (Module.finrank (RatFunc Fq) (G.E lam)) → Kb := fun j => polyToK a0 * (bE j : Kb)
  set A0 : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) a0 with hA0def
  have hA0 : A0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  have hpK : ∀ e : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) e =
      algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) e) := fun e => rfl
  let coord : G.E lam → Fin (Module.finrank (RatFunc Fq) (G.E lam)) → RatFunc Fq :=
    fun y j => bE.repr y j / A0
  have hcoord : ∀ y : G.E lam, (y : Kb) = ∑ j, algebraMap (RatFunc Fq) Kb (coord y j) * β j := by
    intro y
    conv_lhs => rw [← bE.sum_repr y]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    simp only [coord, β, hpK, ← hA0def, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hA0]
  have hβB : ∀ j, β j ∈ endDiffs (G.cd.ψ lam) := hclear
  -- clearing the denominators of the coordinates
  have hclr : ∀ y : G.E lam, ∃ e : Polynomial Fq, e ≠ 0 ∧ InASpan (Fq := Fq) β (polyToK e * (y : Kb)) := by
    intro y
    let dn : Fin _ → Polynomial Fq := fun j => (coord y j).denom
    refine ⟨∏ j, dn j, Finset.prod_ne_zero_iff.2 fun j _ => RatFunc.denom_ne_zero _,
      fun j => (coord y j).num * ∏ j' ∈ Finset.univ.erase j, dn j', ?_⟩
    rw [hcoord y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
    congr 1
    have hx := RatFunc.num_div_denom (coord y j)
    have hdA : algebraMap (Polynomial Fq) (RatFunc Fq) (coord y j).denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (RatFunc.denom_ne_zero _)
    have h1 : algebraMap (Polynomial Fq) (RatFunc Fq) (coord y j).denom * coord y j =
        algebraMap (Polynomial Fq) (RatFunc Fq) (coord y j).num := by
      rw [mul_comm]; exact (eq_div_iff hdA).1 hx.symm
    simp only [hpK, map_mul, ← h1]
    ring
  -- the remainders lie in a finite set
  set X : ℝ := ∑ j, absE (G.E lam) (β j)
  have hF := Rigid.finite_endDiffs_absE_le_proof G lam X
  let e : Kb → Polynomial Fq := fun d =>
    if h : d ∈ G.E lam then Classical.choose (hclr ⟨d, h⟩) else 1
  have he : ∀ d (h : d ∈ G.E lam), e d ≠ 0 ∧ InASpan (Fq := Fq) β (polyToK (e d) * d) := by
    intro d h
    simp only [e, dif_pos h]
    exact Classical.choose_spec (hclr ⟨d, h⟩)
  have he0 : ∀ d, e d ≠ 0 := fun d => by
    by_cases h : d ∈ G.E lam
    · exact (he d h).1
    · simp only [e, dif_neg h]; exact one_ne_zero
  refine ⟨_, β, ∏ d ∈ hF.toFinset, e d, Finset.prod_ne_zero_iff.2 fun d _ => he0 d, hβB, ?_⟩
  intro b hb
  have hbE : b ∈ G.E lam := ParamConstr.endDiffs_subset_endField _ hb
  choose pp hpp using fun j => frac_decomp (coord ⟨b, hbE⟩ j)
  set r := b - ∑ j, polyToK (Fq := Fq) (pp j) * β j with hr
  have hrB : r ∈ endDiffs (G.cd.ψ lam) :=
    BdFinPsi.sub_mem G lam hb (BdFinPsi.sum_mem_endDiffs G lam _ _ fun j _ =>
      BdFinPsi.mul_mem G lam (BdFinPsi.polyToK_mem G lam _) (hβB j))
  have hrsum : r = ∑ j, algebraMap (RatFunc Fq) Kb
      (coord ⟨b, hbE⟩ j - algebraMap (Polynomial Fq) (RatFunc Fq) (pp j)) * β j := by
    rw [hr]
    conv_lhs => rw [show b = ((⟨b, hbE⟩ : G.E lam) : Kb) from rfl, hcoord ⟨b, hbE⟩]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub, sub_mul, hpK]
  have hβE : ∀ j, β j ∈ G.E lam := fun j => ParamConstr.endDiffs_subset_endField _ (hβB j)
  have hrX : absE (G.E lam) r ≤ X := by
    rw [hrsum]
    refine (absE_sum_le' lam _ _ fun j => mul_mem (IntermediateField.algebraMap_mem _ _)
      (hβE j)).trans (Finset.sum_le_sum fun j _ => ?_)
    set f := coord ⟨b, hbE⟩ j - algebraMap (Polynomial Fq) (RatFunc Fq) (pp j)
    have hm := Sec5.absE_mul (G.E lam) ⟨_, IntermediateField.algebraMap_mem _ f⟩ ⟨_, hβE j⟩
    simp only [IntermediateField.coe_mul] at hm
    rw [hm]
    rcases hpp j with h | h
    · have : f = 0 := h
      rw [this, map_zero]
      simp only [absE, ne_eq, not_true_eq_false, and_false, dite_false, zero_mul]
      exact Sec5.absE_nonneg _ _
    · have h' : f.intDegree < 0 := h
      have hf0 : f ≠ 0 := fun h0 => by rw [h0, RatFunc.intDegree_zero] at h'; exact lt_irrefl _ h'
      rw [Sec5.absE_algebraMap (G.E lam) f hf0]
      have hq1 : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
      have : (Fintype.card Fq : ℝ) ^ f.intDegree ≤ 1 := zpow_le_one_of_nonpos₀ hq1 h'.le
      exact mul_le_of_le_one_left (Sec5.absE_nonneg _ _) this
  have hrF : r ∈ hF.toFinset := by rw [Set.Finite.mem_toFinset]; exact ⟨hrB, hrX⟩
  have hbeq : polyToK (Fq := Fq) (∏ d ∈ hF.toFinset, e d) * b =
      polyToK (Fq := Fq) (∏ d ∈ hF.toFinset, e d) * ∑ j, polyToK (Fq := Fq) (pp j) * β j +
        polyToK (Fq := Fq) (∏ d ∈ hF.toFinset.erase r, e d) * (polyToK (Fq := Fq) (e r) * r) := by
    rw [← Finset.mul_prod_erase _ _ hrF, hr]
    simp only [map_mul]; ring
  rw [hbeq]
  exact (InASpan.smul ⟨pp, rfl⟩ _).add
    (InASpan.smul (he r (ParamConstr.endDiffs_subset_endField _ hrB)).2 _)

/-- A finite set of places outside which all coefficients of all `ψ_{λ,a}` are integral
(`TruncMLParts.exists_poleSet` with `Λ = 0`, as in `MovingTrunc`). -/
theorem exists_phiAG_poles (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) :
    ∃ Sφ : Finset (ValuationSubring K), ∀ lam (a : Polynomial Fq) e,
      phiAG (G.cd.ψ lam) a e ∈ okS K Sφ := by
  obtain ⟨Sφ, -, -, hSφ⟩ := Sec9Proofs.TruncMLParts.exists_poleSet G K hK
    (fun _ => ({0} : Set Kb)) (fun j =>
    ⟨fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact K.zero_mem, by
      refine ⟨rfl, fun a ha b hb => by
        rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb, add_zero]; rfl,
        fun a z hz => by
          rw [Set.mem_singleton_iff.1 hz]
          exact ZilberPinkLowDim.Infra.TorsionExponent.psiAct_zero _ _⟩, ∅, by
      ext y
      refine ⟨fun hy => Set.mem_sInter.2 fun T hT => by
        rw [Set.mem_singleton_iff.1 hy]; exact hT.1.1, fun hy => Set.mem_sInter.1 hy _
          ⟨⟨rfl, fun a ha b hb => by
            rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb, add_zero]; rfl,
            fun a z hz => by
              rw [Set.mem_singleton_iff.1 hz]
              exact ZilberPinkLowDim.Infra.TorsionExponent.psiAct_zero _ _⟩,
          by simp⟩⟩⟩)
  exact ⟨Sφ, fun lam a e => hSφ lam a e⟩

/-- A torsion point has canonical height `0`. -/
theorem canHeight_torsion_eq_zero (ψ : DrinfeldData Fq Kb) {τ : Kb}
    (hτ : IsTorsionPt (C := Kb) ψ τ) : ZilberPink.Infra.FFHeight.canHeight ψ τ = 0 := by
  obtain ⟨a, ha, haτ⟩ := hτ
  have h := ZilberPink.Infra.FFHeight.canHeight_phi ψ ha τ
  have h' : ZilberPink.Infra.FFHeight.phiEval ψ a τ = 0 := haτ
  rw [h', ZilberPink.Infra.FFHeight.canHeight_zero] at h
  have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) :=
    pow_pos (by exact_mod_cast Fintype.card_pos) _
  nlinarith [ZilberPink.Infra.FFHeight.canHeight_nonneg ψ τ]

/-- **Exact representation** (paper l. 482, "Choose `a`"). The torsion points
`ψ_{a₀}(x_i) - ∑_l ψ_{b_l}(w_l)` lie in `K(x_n)`, have degree `≤ [K:k] D₀` over `k` and height `0`,
so they form a finite set (Northcott) and a fixed `c ≠ 0` kills all of them. With
`a = c ∏_λ a₀(λ)` and `b` multiplied accordingly the representation becomes exact. -/
theorem exists_exact_repr (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (D₀ : ℕ)
    (x : ℕ → Fin G.n → Kb) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀) (hS : SmallData G K x) :
    ∃ (a : Polynomial Fq) (C₁ : ℝ) (b : ∀ i : Fin G.n, Fin (hS.t (G.cd.cls i)) → ℕ → Kb),
      a ≠ 0 ∧ (∀ i l n, b i l n ∈ endDiffs (G.cd.ψ (G.cd.cls i))) ∧
      (∀ i n, psiAct (G.cd.ψ (G.cd.cls i)) a (x n i) =
        ∑ l, psiEnd G (G.cd.cls i) (b i l n) (hS.w (G.cd.cls i) l n)) ∧
      (∀ i l n, absE (G.E (G.cd.cls i)) (b i l n) ^ (G.cd.ψ (G.cd.cls i)).r *
        hhatBlock G (G.cd.cls i) (hS.w (G.cd.cls i) l n) ≤ C₁ * hhat G (x n)) ∧
      ∃ (m : Fin G.cd.ℓ → ℕ) (β : ∀ lam, Fin (m lam) → Kb),
        (∀ lam j, β lam j ∈ endDiffs (G.cd.ψ lam)) ∧
        ∀ i l n, InASpan (Fq := Fq) (β (G.cd.cls i)) (b i l n) := by
  classical
  haveI := hK.1
  open ZilberPinkLowDim.Infra.TorsionExponent in
  obtain ⟨Sφ, hSφ⟩ := exists_phiAG_poles G K hK
  choose cst hcst using fun lam =>
    ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le (G.cd.ψ lam)
  choose bb hbbm htor hbbd using hS.repr
  -- evaluations of additive polynomials over `K` stay in `K(x_n)`
  have hevK : ∀ n (f : ℕ → Kb), (∃ N, ∀ e, N < e → f e = 0) → (∀ e, f e ∈ K) →
      ∀ z ∈ IntermediateField.adjoin K (Set.range (x n)),
        evalAdd (Fintype.card Fq) f z ∈ IntermediateField.adjoin K (Set.range (x n)) := by
    rintro n f ⟨N, hN⟩ hfK z hz
    rw [DenisAxSchanuel.evalAdd_eq_sum hN]
    exact sum_mem fun e _ => mul_mem (by
      simpa using (IntermediateField.adjoin K (Set.range (x n))).algebraMap_mem ⟨f e, hfK e⟩)
      (pow_mem hz _)
  set τv : ∀ lam, G.Idx lam → ℕ → Kb := fun lam i n =>
    psiAct (G.cd.ψ lam) (hS.a₀ lam) (x n i.1) - ∑ l, psiEnd G lam (bb lam i n l) (hS.w lam l n)
    with hτv
  have hτK : ∀ lam i n, τv lam i n ∈ IntermediateField.adjoin K (Set.range (x n)) := by
    intro lam i n
    refine sub_mem (hevK n _ ⟨_, (ZilberPink.Infra.FFHeight.phiAG_degree (G.cd.ψ lam)
      (hS.ha₀ lam)).1⟩ (fun e => (hSφ lam _ e).1) _ (IntermediateField.subset_adjoin _ _ ⟨i.1, rfl⟩))
      (sum_mem fun l _ => hevK n _ (Sec5.ThetaAlg.endo_bdd G (hbbm lam i n l))
        (fun e => hK.2.2 lam _ (Sec5PolarProof.endoOf_spec G lam (hbbm lam i n l)).1 e) _
        (hS.mem lam l n))
  -- the torsion values form a finite set
  set Nd := Module.finrank (RatFunc Fq) K * D₀
  have hfin : ∀ lam, {z : Kb | IsAlgebraic (RatFunc Fq) z ∧ (minpoly (RatFunc Fq) z).natDegree ≤ Nd ∧
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb z ≤ cst lam}.Finite := fun lam =>
    ZL16.finite_stdHeight_le _ _
  have hτmem : ∀ lam i n, τv lam i n ∈ (hfin lam).toFinset := by
    intro lam i n
    rw [Set.Finite.mem_toFinset]
    refine ⟨Algebra.IsAlgebraic.isAlgebraic _, ?_, ?_⟩
    · have h1 := degK_le_of_mem_adjoin K (x n) _ (hτK lam i n)
      rw [degK, IntermediateField.adjoin.finrank
        (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) (τv lam i n)).isIntegral] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (hdeg n))
    · have h0 := canHeight_torsion_eq_zero (G.cd.ψ lam) (htor lam i n)
      have := (abs_le.1 (hcst lam (τv lam i n))).1
      linarith
  -- one annihilator per block
  let ann : ∀ lam, Kb → Polynomial Fq := fun lam z =>
    if h : IsTorsionPt (C := Kb) (G.cd.ψ lam) z then Classical.choose h else 1
  have hann : ∀ lam z, IsTorsionPt (C := Kb) (G.cd.ψ lam) z →
      ann lam z ≠ 0 ∧ psiAct (G.cd.ψ lam) (ann lam z) z = 0 := fun lam z h => by
    simp only [ann, dif_pos h]; exact Classical.choose_spec h
  let c : Fin G.cd.ℓ → Polynomial Fq := fun lam => ∏ z ∈ (hfin lam).toFinset, ann lam z
  have hc0 : ∀ lam, c lam ≠ 0 := fun lam => Finset.prod_ne_zero_iff.2 fun z _ => by
    by_cases h : IsTorsionPt (C := Kb) (G.cd.ψ lam) z
    · exact (hann lam z h).1
    · simp only [ann, dif_neg h]; exact one_ne_zero
  have hcτ : ∀ lam i n, psiAct (G.cd.ψ lam) (c lam) (τv lam i n) = 0 := fun lam i n =>
    psiAct_of_dvd (G.cd.ψ lam) (hann lam _ (htor lam i n)).2
      (Finset.dvd_prod_of_mem _ (hτmem lam i n))
  -- the lattice
  choose mβ β δ hδ hβ hlat using fun lam => exists_lattice G hG hmax lam
  let mult : Fin G.cd.ℓ → Polynomial Fq := fun lam => hS.a₀ lam * c lam * δ lam
  let a : Polynomial Fq := ∏ lam, mult lam
  let R : Fin G.cd.ℓ → Polynomial Fq := fun lam => ∏ μ ∈ Finset.univ.erase lam, mult μ
  have hmult0 : ∀ lam, mult lam ≠ 0 := fun lam =>
    mul_ne_zero (mul_ne_zero (hS.ha₀ lam) (hc0 lam)) (hδ lam)
  have hR0 : ∀ lam, R lam ≠ 0 := fun lam => Finset.prod_ne_zero_iff.2 fun μ _ => hmult0 μ
  have haR : ∀ lam, a = (δ lam * R lam) * c lam * hS.a₀ lam := fun lam => by
    rw [show a = mult lam * R lam from (Finset.mul_prod_erase _ _ (Finset.mem_univ lam)).symm]
    simp only [mult]; ring
  let p : Fin G.cd.ℓ → Polynomial Fq := fun lam => δ lam * (c lam * R lam)
  have hp0 : ∀ lam, p lam ≠ 0 := fun lam => mul_ne_zero (hδ lam) (mul_ne_zero (hc0 lam) (hR0 lam))
  have hmemB : ∀ lam (i : G.Idx lam) n l,
      polyToK (Fq := Fq) (c lam * R lam) * bb lam i n l ∈ endDiffs (G.cd.ψ lam) := fun lam i n l =>
    BdFinPsi.mul_mem G lam (BdFinPsi.polyToK_mem G lam _) (hbbm lam i n l)
  have hq0 : (0 : ℝ) ≤ Fintype.card Fq := Nat.cast_nonneg _
  have key : ∀ lam (ii : G.Idx lam) l n, absE (G.E lam) (polyToK (Fq := Fq) (δ lam) *
      (polyToK (Fq := Fq) (c lam * R lam) * bb lam ii n l)) ^ (G.cd.ψ lam).r *
        hhatBlock G lam (hS.w lam l n) ≤
      (∑ lam, ((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^ (G.cd.ψ lam).r *
        max (hS.C' lam) 0) * hhat G (x n) := by
    intro lam ii l n
    have hbE : bb lam ii n l ∈ G.E lam := ParamConstr.endDiffs_subset_endField _ (hbbm lam ii n l)
    have hrw : polyToK (Fq := Fq) (δ lam) * (polyToK (Fq := Fq) (c lam * R lam) * bb lam ii n l) =
        polyToK (Fq := Fq) (p lam) * bb lam ii n l := by simp only [p, map_mul]; ring
    have habs : absE (G.E lam) (polyToK (Fq := Fq) (p lam) * bb lam ii n l) =
        (Fintype.card Fq : ℝ) ^ (p lam).natDegree * absE (G.E lam) (bb lam ii n l) :=
      Sec5.absE_polyToK_mul G lam (hp0 lam) ⟨_, hbE⟩
    rw [hrw, habs]
    rw [mul_pow, mul_assoc]
    have hh0 : 0 ≤ hhat G (x n) := ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
    have hQ0 : 0 ≤ ((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^ (G.cd.ψ lam).r :=
      pow_nonneg (pow_nonneg hq0 _) _
    calc ((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^ (G.cd.ψ lam).r *
          (absE (G.E lam) (bb lam ii n l) ^ (G.cd.ψ lam).r * hhatBlock G lam (hS.w lam l n))
        ≤ ((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^ (G.cd.ψ lam).r *
            (max (hS.C' lam) 0 * hhat G (x n)) :=
          mul_le_mul_of_nonneg_left ((hbbd lam ii n l).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hh0)) hQ0
      _ = (((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^ (G.cd.ψ lam).r * max (hS.C' lam) 0) *
            hhat G (x n) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hh0
          exact Finset.single_le_sum (f := fun lam => ((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^
            (G.cd.ψ lam).r * max (hS.C' lam) 0)
            (fun μ _ => mul_nonneg (pow_nonneg (pow_nonneg hq0 _) _) (le_max_right _ _))
            (Finset.mem_univ lam)
  refine ⟨a, ∑ lam, ((Fintype.card Fq : ℝ) ^ (p lam).natDegree) ^ (G.cd.ψ lam).r *
      max (hS.C' lam) 0,
    fun i l n => polyToK (Fq := Fq) (δ (G.cd.cls i)) *
      (polyToK (Fq := Fq) (c (G.cd.cls i) * R (G.cd.cls i)) * bb (G.cd.cls i) ⟨i, rfl⟩ n l),
    Finset.prod_ne_zero_iff.2 fun lam _ => hmult0 lam,
    fun i l n => BdFinPsi.mul_mem G _ (BdFinPsi.polyToK_mem G _ _) (hmemB _ _ n l), ?_, ?_,
    mβ, β, hβ, fun i l n => hlat _ _ (hmemB _ _ n l)⟩
  · intro i n
    set lam := G.cd.cls i
    set ii : G.Idx lam := ⟨i, rfl⟩
    have hA : psiAct (G.cd.ψ lam) (hS.a₀ lam) (x n i) =
        ∑ l, psiEnd G lam (bb lam ii n l) (hS.w lam l n) + τv lam ii n := by
      simp only [hτv]; ring
    rw [haR lam, psiAct_mul, psiAct_mul, hA, psiAct_add, hcτ, add_zero, ← psiAct_mul,
      BdFinPsi.psiAct_eq, BdFinPsi.sum_pt G lam (BdFinPsi.polyToK_mem G lam _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← BdFinPsi.mul_coef G lam (BdFinPsi.polyToK_mem G lam _) (hbbm lam ii n l)]
    congr 1
    simp only [map_mul]; ring
  · intro i l n
    exact key _ _ l n

/-- **Choice of independent coordinates** (replaces the matrix `U` of the paper, l. 482). A set
`I` of maximal cardinality with `IndepOn I`; for `j ∉ I`, `I ∪ {j}` is dependent, and the
coefficient of `j` in a relation is nonzero. -/
theorem exists_indep (G : ProdModule Fq Kb) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (z : Fin G.n → ℕ → Kb) :
    ∃ I : Finset (Fin G.n), IndepOn G U M z I ∧
      ∀ j ∉ I, ∃ e : G.Idx (G.cd.cls j) → ℕ → Kb,
        (∀ k, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls j)) (e k)) ∧ e ⟨j, rfl⟩ ≠ 0 ∧
        (∀ k, k.1 ∉ I → k.1 ≠ j → e k = 0) ∧
        hgt (Fq := Fq) U M (∑ k, evalAdd (Fintype.card Fq) (e k) (uSeq U (z k.1))) = 0 := by
  classical
  have h0 : IndepOn G U M z ∅ := fun lam e _ hsupp _ k => hsupp k (Finset.notMem_empty _)
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin G.n)).powerset.filter (IndepOn G U M z)) Finset.card
    ⟨∅, by simp [h0]⟩
  have hI : IndepOn G U M z I := (Finset.mem_filter.1 hImem).2
  refine ⟨I, hI, fun j hj => ?_⟩
  have hnot : ¬ IndepOn G U M z (insert j I) := by
    intro h
    have := hImax (insert j I) (by simp [h])
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  simp only [IndepOn, not_forall] at hnot
  obtain ⟨lam, e, hem, hsupp, hh, k, hk⟩ := hnot
  -- the relation lives in the block of `j`
  have hsuppI : (∀ k : G.Idx lam, k.1 ≠ j → k.1 ∉ I → e k = 0) := fun k h1 h2 =>
    hsupp k (by simp [h1, h2])
  by_cases hj' : G.cd.cls j = lam
  · subst hj'
    refine ⟨e, hem, fun h => hk ?_, fun k h1 h2 => hsuppI k h2 h1, hh⟩
    refine hI _ e hem (fun k' hk' => ?_) hh k
    by_cases hkj : k'.1 = j
    · have : k' = ⟨j, rfl⟩ := Subtype.ext hkj
      rw [this]; exact h
    · exact hsuppI k' hkj hk'
  · exfalso
    refine hk (hI lam e hem (fun k' hk' => hsuppI k' ?_ hk') hh k)
    intro hkj
    exact hj' (hkj ▸ k'.2)

/-- **`prop:moving` on a set `I` of coordinates.** `MovingStmt` applied to the product
`∏_λ ψ_λ^{|I ∩ I_λ|}` (`Infra.QuotientMap.quotModule`, normalized, with maximal orders and the
representatives of `G`, so `K` stays good), transported along `Σ_λ Fin |I ∩ I_λ| ≃ I`. -/
theorem moving_on_subset (hmov : MovingStmt Fq Kb) (G : ProdModule Fq Kb) (p : ℕ) [Fact p.Prime]
    [CharP Kb p] (w : ℕ) (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (S : Finset (ValuationSubring K))
    (hS : ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀.1⟩ : K) ∈ O)
    (D₀ t : ℕ) (wv : Fin t → ℕ → Kb) (hw : ∀ l n, wv l n ∈ Ksep K)
    (hdeg : ∀ n, fullDeg K (fun l => wv l n) ≤ D₀)
    (hwh : ∀ l, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) / M n) atTop
      (𝓝 0))
    (Bc : ℝ) (I : Finset (Fin G.n)) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ n, k n ≤ κ n) →
      ∀ yv rv : Fin G.n → ℕ → Kb,
        (∀ j ∈ I, ∀ n, yv j n ∈ okSAdj K S (fun l => wv l n) ∧
          rv j n ∈ okSAdj K S (fun l => wv l n)) →
        (∀ j ∈ I, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rv j n) / M n) atTop
          (𝓝 0)) →
        (∀ j ∈ I, ∀ n, (Fintype.card Fq : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
          ZilberPink.Infra.FFHeight.stdHeight Fq Kb (yv j n) ≤ Bc * M n) →
        IndepOn G U M (fun j n => evalAdd (Fintype.card Fq)
          (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) + rv j n) I →
        ∀ P : MvPolynomial I (Kst (Kb := Kb) U),
          (∀ m, ∃ a : ℕ → Kb, P.coeff m = uSeq U a ∧ ∀ n, a n ∈ okSAdj K S (fun l => wv l n)) →
          (∀ m, hgt (Fq := Fq) U M (P.coeff m) = 0) → P ≠ 0 →
          MvPolynomial.eval (fun i : I => uSeq U fun n => evalAdd (Fintype.card Fq)
            (phiAG (G.cd.ψ (G.cd.cls i.1)) (Polynomial.X ^ k n)) (yv i.1 n) + rv i.1 n) P ≠ 0 := by
  classical
  open ZilberPinkLowDim.Infra.QuotientMap in
  -- the product of the coordinates in `I`
  let s : Fin G.cd.ℓ → ℕ := fun lam => Fintype.card {i : I // G.cd.cls i.1 = lam}
  let G' := quotModule G s
  let τ : Fin G'.n ≃ I := (quotEquiv G s).trans ((Equiv.sigmaCongrRight fun lam =>
    (Fintype.equivFin {i : I // G.cd.cls i.1 = lam}).symm).trans
      (Equiv.sigmaFiberEquiv fun i : I => G.cd.cls i.1))
  have hτcls : ∀ i', G.cd.cls (τ i').1 = (quotEquiv G s i').1 := fun i' =>
    ((Fintype.equivFin {i : I // G.cd.cls i.1 = (quotEquiv G s i').1}).symm
      (quotEquiv G s i').2).2
  have hψ' : ∀ i', G'.cd.ψ (G'.cd.cls i') = G.cd.ψ (G.cd.cls (τ i').1) := fun i' => by
    rw [hτcls, ← (quotModule_normalized G s).2 i', quotModule_φ]
  have hZN' : G'.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb := by
    refine hZN.imp (fun h => le_trans ?_ h) id
    show Fintype.card (PosCls G s) ≤ G.cd.ℓ
    exact (Fintype.card_subtype_le _).trans (by simp)
  have hmax' : HasMaxOrders G' := fun l => hmax _
  have hK' : IsGoodField G' K := ⟨hK.1, fun l j => hK.2.1 _ j, fun l b hb j => hK.2.2 _ b hb j⟩
  obtain ⟨κ, hκ, hmain⟩ := hmov G' p w hZO hZS hZN' hq U M hU (quotModule_normalized G s) hmax' K
    hK' t₀ ht₀ D hD S hS D₀ t wv hw hdeg hwh Bc
  refine ⟨κ, hκ, fun k hk hkκ yv rv hyr hrh hyh hI P hPc hPh hP0 => ?_⟩
  set zU : I → Kst (Kb := Kb) U := fun i => uSeq U fun n => evalAdd (Fintype.card Fq)
    (phiAG (G.cd.ψ (G.cd.cls i.1)) (Polynomial.X ^ k n)) (yv i.1 n) + rv i.1 n with hzU
  have hmain' := hmain k hk hkκ (fun i' => yv (τ i').1) (fun i' => rv (τ i').1)
    (fun i' n => hyr _ (τ i').2 n) (fun i' => hrh _ (τ i').2)
    (fun i' n => by rw [hψ']; exact hyh _ (τ i').2 n)
  have hxv : ∀ i', (uSeq U fun n => evalAdd (Fintype.card Fq)
      (phiAG (G'.cd.ψ (G'.cd.cls i')) (Polynomial.X ^ k n)) (yv (τ i').1 n) + rv (τ i').1 n) =
      zU (τ i') := by
    intro i'; simp only [hzU]; rw [hψ']
  -- independence on `G'`
  have hind' : ∀ (l' : Fin G'.cd.ℓ) (e : G'.Idx l' → ℕ → Kb),
      (∀ j, IsMorphG (G'.cd.ψ l') (G'.cd.ψ l') (e j)) →
      hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (uSeq U fun n =>
        evalAdd (Fintype.card Fq) (phiAG (G'.cd.ψ (G'.cd.cls j.1)) (Polynomial.X ^ k n))
          (yv (τ j.1).1 n) + rv (τ j.1).1 n)) = 0 → ∀ j, e j = 0 := by
    intro l' e he hh
    set lam := (clsEquiv G s l').1 with hlam
    have hcl : ∀ j : G'.Idx l', G.cd.cls (τ j.1).1 = lam := fun j => by
      rw [hτcls, hlam]
      have h1 : ((clsEquiv G s) (quotCls G s j.1)).1 = (quotEquiv G s j.1).1 :=
        clsEquiv_quotCls G s _
      rw [← h1]
      exact congrArg (fun l => ((clsEquiv G s) l).1) j.2
    have hcl' : ∀ x : I, G.cd.cls x.1 = lam → G'.cd.cls (τ.symm x) = l' := by
      intro x hx
      apply (clsEquiv G s).injective
      apply Subtype.ext
      show ((clsEquiv G s) (quotCls G s (τ.symm x))).1 = ((clsEquiv G s) l').1
      have h1 : ((clsEquiv G s) (quotCls G s (τ.symm x))).1 = (quotEquiv G s (τ.symm x)).1 :=
        clsEquiv_quotCls G s _
      rw [h1, ← hτcls, Equiv.apply_symm_apply, hx]
    let ι : G'.Idx l' → G.Idx lam := fun j => ⟨(τ j.1).1, hcl j⟩
    have hι : Function.Injective ι := fun a b hab => by
      have h1 : (τ a.1).1 = (τ b.1).1 := by simpa [ι] using congrArg Subtype.val hab
      exact Subtype.ext (τ.injective (Subtype.ext h1))
    let e' : G.Idx lam → ℕ → Kb := fun x =>
      if h : x.1 ∈ I then e ⟨τ.symm ⟨x.1, h⟩, hcl' ⟨x.1, h⟩ x.2⟩ else 0
    have he'ι : ∀ j, e' (ι j) = e j := by
      intro j
      have h : (ι j).1 ∈ I := (τ j.1).2
      simp only [e', dif_pos h]
      congr 1
      apply Subtype.ext
      show τ.symm ⟨(τ j.1).1, _⟩ = j.1
      simp
    have he'm : ∀ x, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e' x) := by
      intro x
      by_cases h : x.1 ∈ I
      · simp only [e', dif_pos h]; exact he _
      · simp only [e', dif_neg h]; exact QuotientProof.isMorphG_zero' _ (G.cd.ψ_s _)
    have hsum : ∑ x, evalAdd (Fintype.card Fq) (e' x) (uSeq U fun n => evalAdd (Fintype.card Fq)
        (phiAG (G.cd.ψ (G.cd.cls x.1)) (Polynomial.X ^ k n)) (yv x.1 n) + rv x.1 n) =
        ∑ j, evalAdd (Fintype.card Fq) (e j) (uSeq U fun n =>
          evalAdd (Fintype.card Fq) (phiAG (G'.cd.ψ (G'.cd.cls j.1)) (Polynomial.X ^ k n))
            (yv (τ j.1).1 n) + rv (τ j.1).1 n) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨ι, hι⟩)), Finset.sum_map]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.Embedding.coeFn_mk]
        rw [he'ι, hxv]
      · intro x _ hx
        have hxI : x.1 ∉ I := by
          intro h
          apply hx
          refine Finset.mem_map.2 ⟨⟨τ.symm ⟨x.1, h⟩, hcl' ⟨x.1, h⟩ x.2⟩, Finset.mem_univ _, ?_⟩
          apply Subtype.ext
          show (τ (τ.symm ⟨x.1, h⟩)).1 = x.1
          simp
        simp only [e', dif_neg hxI]
        simp [evalAdd]
    have h0 := hI lam e' he'm (fun x hx => by simp only [e', dif_neg hx]) (by rw [hsum]; exact hh)
    intro j
    rw [← he'ι j]; exact h0 _
  have hPc' : ∀ m', (MvPolynomial.rename τ.symm P).coeff m' = P.coeff (Finsupp.mapDomain τ m') := by
    intro m'
    have : m' = Finsupp.mapDomain τ.symm (Finsupp.mapDomain τ m') := by
      rw [← Finsupp.mapDomain_comp]; simp
    conv_lhs => rw [this]
    exact MvPolynomial.coeff_rename_mapDomain _ τ.symm.injective _ _
  have hne := hmain' hind' (MvPolynomial.rename τ.symm P) (fun m' => by rw [hPc']; exact hPc _)
    (fun m' => by rw [hPc']; exact hPh _)
    (fun h => hP0 (MvPolynomial.rename_injective _ τ.symm.injective (by rw [h, map_zero])))
  intro hev
  apply hne
  rw [MvPolynomial.eval_rename]
  have hfun : ((fun i' => uSeq U fun n => evalAdd (Fintype.card Fq)
      (phiAG (G'.cd.ψ (G'.cd.cls i')) (Polynomial.X ^ k n)) (yv (τ i').1 n) + rv (τ i').1 n) ∘
        τ.symm) = zU := by
    funext i
    simp only [Function.comp_apply]
    rw [hxv, Equiv.apply_symm_apply]
  rw [hfun]
  exact hev

/-- **Division by `T^k` in the lattice** `⊕ A β_j`: `b = T^k b' + d` with `b', d` in the lattice,
`|d| ≤ C q^k` and `q^k |b'| ≤ max(|b|, C q^k)` (divide the coordinates in `A`; `absE` is
ultrametric, `Sec5AbsE.absE_add_le`). -/
theorem exists_division (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) {m : ℕ} (β : Fin m → Kb)
    (hβ : ∀ j, β j ∈ endDiffs (G.cd.ψ lam)) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ b, InASpan (Fq := Fq) β b → b ∈ endDiffs (G.cd.ψ lam) → ∀ k : ℕ,
      ∃ b' d : Kb, InASpan (Fq := Fq) β b' ∧ InASpan (Fq := Fq) β d ∧
        b' ∈ endDiffs (G.cd.ψ lam) ∧ d ∈ endDiffs (G.cd.ψ lam) ∧
        b = polyToK (Fq := Fq) (Polynomial.X ^ k) * b' + d ∧
        absE (G.E lam) d ≤ Cd * (Fintype.card Fq : ℝ) ^ k ∧
        (Fintype.card Fq : ℝ) ^ k * absE (G.E lam) b' ≤
          max (absE (G.E lam) b) (Cd * (Fintype.card Fq : ℝ) ^ k) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hβE : ∀ j, β j ∈ G.E lam := fun j => ParamConstr.endDiffs_subset_endField _ (hβ j)
  have hpE : ∀ p : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) p ∈ G.E lam := fun p =>
    ParamConstr.endDiffs_subset_endField _ (BdFinPsi.polyToK_mem G lam p)
  have habs : ∀ (p : Polynomial Fq) (x : Kb) (hx : x ∈ G.E lam),
      absE (G.E lam) (polyToK p * x) ≤ (Fintype.card Fq : ℝ) ^ p.natDegree * absE (G.E lam) x := by
    intro p x hx
    by_cases hp : p = 0
    · subst hp
      simp only [map_zero, zero_mul, absE, ne_eq, not_true_eq_false, and_false, dite_false]
      exact mul_nonneg (by positivity) (Sec5.absE_nonneg _ _)
    · exact (Sec5.absE_polyToK_mul G lam hp ⟨x, hx⟩).le
  have hq1 : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  refine ⟨∑ j, absE (G.E lam) (β j), Finset.sum_nonneg fun _ _ => Sec5.absE_nonneg _ _, ?_⟩
  rintro b ⟨c, rfl⟩ hbm k
  set c' : Fin m → Polynomial Fq := fun j => c j /ₘ Polynomial.X ^ k
  set dd : Fin m → Polynomial Fq := fun j => c j %ₘ Polynomial.X ^ k
  have hmem : ∀ e : Fin m → Polynomial Fq, ∑ j, polyToK (Fq := Fq) (e j) * β j ∈
      endDiffs (G.cd.ψ lam) := fun e =>
    BdFinPsi.sum_mem_endDiffs G lam _ _ fun j _ =>
      BdFinPsi.mul_mem G lam (BdFinPsi.polyToK_mem G lam _) (hβ j)
  have hdeg : ∀ j, (dd j).natDegree < k ∨ dd j = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos k with hk | hk
    · right; simp [dd, hk]
    · left
      by_cases h0 : dd j = 0
      · rw [h0]; simpa using hk
      · have := Polynomial.degree_modByMonic_lt (c j) (Polynomial.monic_X_pow (R := Fq) k)
        rw [Polynomial.degree_X_pow] at this
        exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 this
  have hdE : ∑ j, polyToK (Fq := Fq) (dd j) * β j ∈ G.E lam :=
    sum_mem fun j _ => mul_mem (hpE _) (hβE j)
  have hd : absE (G.E lam) (∑ j, polyToK (Fq := Fq) (dd j) * β j) ≤
      (∑ j, absE (G.E lam) (β j)) * (Fintype.card Fq : ℝ) ^ k := by
    refine (absE_sum_le' lam _ _ fun j => mul_mem (hpE _) (hβE j)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases hdeg j with h | h
    · refine (habs _ _ (hβE j)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 h.le) (Sec5.absE_nonneg _ _)
    · rw [h, map_zero, zero_mul]
      simp only [absE, ne_eq, not_true_eq_false, and_false, dite_false]
      exact mul_nonneg (Sec5.absE_nonneg _ _) (by positivity)
  have heq : ∑ j, polyToK (Fq := Fq) (c j) * β j =
      polyToK (Fq := Fq) (Polynomial.X ^ k) * ∑ j, polyToK (Fq := Fq) (c' j) * β j +
        ∑ j, polyToK (Fq := Fq) (dd j) * β j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := Polynomial.modByMonic_add_div (c j) (Polynomial.X ^ k)
    conv_lhs => rw [← h]
    simp only [map_add, map_mul, c', dd]
    ring
  refine ⟨_, _, ⟨c', rfl⟩, ⟨dd, rfl⟩, hmem c', hmem dd, heq, hd, ?_⟩
  set b' := ∑ j, polyToK (Fq := Fq) (c' j) * β j
  set d := ∑ j, polyToK (Fq := Fq) (dd j) * β j
  have hb'E : b' ∈ G.E lam := sum_mem fun j _ => mul_mem (hpE _) (hβE j)
  have hbE : ∑ j, polyToK (Fq := Fq) (c j) * β j ∈ G.E lam :=
    sum_mem fun j _ => mul_mem (hpE _) (hβE j)
  have h1 : (Fintype.card Fq : ℝ) ^ k * absE (G.E lam) b' =
      absE (G.E lam) (polyToK (Fq := Fq) (Polynomial.X ^ k) * b') := by
    rw [Sec5.absE_polyToK_mul G lam (pow_ne_zero _ Polynomial.X_ne_zero) ⟨b', hb'E⟩,
      Polynomial.natDegree_X_pow]
    rfl
  have h2 : polyToK (Fq := Fq) (Polynomial.X ^ k) * b' = ∑ j, polyToK (Fq := Fq) (c j) * β j - d := by
    rw [heq]; ring
  rw [h1, h2]
  have h3 := Sec5.absE_add_le G lam ⟨_, hbE⟩ ⟨-d, neg_mem hdE⟩
  have h4 : absE (G.E lam) (-d) = absE (G.E lam) d := by
    have := (Sec5.absEAbv G lam).map_neg ⟨d, hdE⟩
    exact this
  simp only [IntermediateField.coe_add, IntermediateField.coe_neg] at h3
  rw [sub_eq_add_neg]
  refine h3.trans (max_le_max le_rfl ?_)
  rw [h4]; exact hd

/-- `O_{K,S}[w]` is stable under `ψ_{λ,c}`, `c ∈ A`, when the coefficients of the `ψ_{λ,c}` have
poles only in `S`. -/
theorem psiAct_mem_okSAdj (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)
    (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K)) {t : ℕ}
    (wv : Fin t → Kb) (hφS : ∀ (c : Polynomial Fq) e, phiAG (G.cd.ψ lam) c e ∈ okS K S)
    (c : Polynomial Fq) {v : Kb}
    (hv : v ∈ okSAdj K S wv) : psiAct (G.cd.ψ lam) c v ∈ okSAdj K S wv := by
  by_cases hc : c = 0
  · subst hc
    have : psiAct (G.cd.ψ lam) 0 v = 0 := by
      unfold psiAct; rw [show phiAG (G.cd.ψ lam) 0 = 0 from funext fun e => by simp [phiAG]]
      simp [evalAdd]
    rw [this]; exact zero_mem _
  have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree (G.cd.ψ lam) hc
  unfold psiAct
  rw [DenisAxSchanuel.evalAdd_eq_sum hdeg.1]
  exact sum_mem fun i _ => mul_mem (Subring.subset_closure (Or.inl (hφS c i))) (pow_mem hv _)

/-- **`S`-integrality.** If the coefficients of `ψ_{λ,T}` and of the endomorphisms `ψ_{λ,β_j}` have
poles only in `S`, then `O_{K,S}[w]` is stable under `ψ_{λ,b}` for `b` in the lattice `⊕ A β_j`. -/
theorem psiEnd_mem_okSAdj (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) {m : ℕ} (β : Fin m → Kb)
    (hβ : ∀ j, β j ∈ endDiffs (G.cd.ψ lam)) (K : IntermediateField (RatFunc Fq) Kb)
    (S : Finset (ValuationSubring K)) {t : ℕ} (wv : Fin t → Kb)
    (hφS : ∀ (c : Polynomial Fq) e, phiAG (G.cd.ψ lam) c e ∈ okS K S)
    (hβS : ∀ j e, Sec5.endoOf G lam (β j) e ∈ okS K S)
    {b : Kb} (hb : InASpan (Fq := Fq) β b) {v : Kb} (hv : v ∈ okSAdj K S wv) :
    psiEnd G lam b v ∈ okSAdj K S wv := by
  obtain ⟨c, rfl⟩ := hb
  have hmem : ∀ j, polyToK (Fq := Fq) (c j) * β j ∈ endDiffs (G.cd.ψ lam) := fun j =>
    BdFinPsi.mul_mem G lam (BdFinPsi.polyToK_mem G lam _) (hβ j)
  rw [BdFinPsi.sum_coef G lam _ _ (fun j _ => hmem j)]
  refine sum_mem fun j _ => ?_
  rw [BdFinPsi.mul_coef G lam (BdFinPsi.polyToK_mem G lam _) (hβ j), ← BdFinPsi.psiAct_eq]
  refine psiAct_mem_okSAdj G lam K S wv hφS _ ?_
  obtain ⟨N, hN⟩ := Sec5.ThetaAlg.endo_bdd G (hβ j)
  unfold psiEnd
  rw [DenisAxSchanuel.evalAdd_eq_sum hN]
  exact sum_mem fun e _ => mul_mem (Subring.subset_closure (Or.inl (hβS j e))) (pow_mem hv _)

/-- `ĥ(ψ_{λ,c}(z)) ≤ |c|^r ĥ(z)` (`Sec5.canHeight_evalAdd_endo_le`). -/
theorem canHeight_psiEnd_le (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) {c : Kb}
    (hc : c ∈ endDiffs (G.cd.ψ lam)) (z : Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (psiEnd G lam c z) ≤
      absE (G.E lam) c ^ (G.cd.ψ lam).r * ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) z := by
  have h := Sec5.canHeight_evalAdd_endo_le G lam (Sec5PolarProof.endoOf_spec G lam hc).1 z
  rw [(Sec5PolarProof.endoOf_spec G lam hc).2] at h
  exact h

/-- A finite set `S` of places of `K` containing the poles of `t₀` and of finitely many elements
of `K` (`MovingEntry.exists_poles`). -/
theorem exists_places (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K]
    (t₀ : Kb) (ht₀ : t₀ ∈ K) (F : Finset Kb) (hF : ∀ c ∈ F, c ∈ K) :
    ∃ S : Finset (ValuationSubring K),
      (∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀⟩ : K) ∈ O) ∧ ∀ c ∈ F, c ∈ okS K S := by
  classical
  let E : Finset K := insert ⟨t₀, ht₀⟩ (F.attach.image fun c => ⟨c.1, hF c.1 c.2⟩)
  obtain ⟨T, hT⟩ := MovingEntry.exists_poles K E
  refine ⟨T, fun O hO hOT => hT _ (Finset.mem_insert_self _ _) O hO hOT, fun c hc =>
    ⟨hF c hc, fun O hO hOT => hT _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)) O hO hOT⟩⟩

theorem zero_mem_okS (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K)) :
    (0 : Kb) ∈ okS K S :=
  ⟨zero_mem K, fun O _ _ => by
    have : (⟨0, zero_mem K⟩ : K) = 0 := rfl
    rw [this]; exact O.zero_mem⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem mem_ksep_mono {K K₁ : IntermediateField (RatFunc Fq) Kb} (h : K ≤ K₁) {x : Kb}
    (hx : x ∈ Ksep K) : x ∈ Ksep K₁ := by
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K K₁ Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [mem_separableClosure_iff] at hx ⊢
  exact hx.tower_top K₁

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem okS_subset_okSAdj (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K))
    {t : ℕ} (wv : Fin t → Kb) {c : Kb} (hc : c ∈ okS K S) : c ∈ okSAdj K S wv :=
  Subring.subset_closure (Or.inl hc)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem eval_mem_okSAdj {σ : Type*} (K : IntermediateField (RatFunc Fq) Kb)
    (S : Finset (ValuationSubring K)) {t : ℕ} (wv : Fin t → Kb) (g : MvPolynomial σ Kb)
    (hg : ∀ d, g.coeff d ∈ okS K S) (v : σ → Kb) (hv : ∀ i, v i ∈ okSAdj K S wv) :
    MvPolynomial.eval v g ∈ okSAdj K S wv := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (okS_subset_okSAdj K S wv (hg d))
    (prod_mem fun i _ => pow_mem (hv i) _)

/-- **A slowly growing `k`.** Given `κ → ∞` and `ε_n → 0` with `ε_n ≥ 0`, some `k_n ≤ κ_n` tends to
`∞` with `q^{R k_n} ε_n → 0`. -/
theorem exists_slow (κ : ℕ → ℕ) (hκ : Tendsto κ atTop atTop) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ n, k n ≤ κ n) ∧
      (∀ n, Q ^ k n * ε n ≤ 1 + ε n) ∧ Tendsto (fun n => Q ^ k n * ε n) atTop (𝓝 0) := by
  classical
  set B : ℕ → ℝ := fun n => max (ε n) (Real.sqrt (ε n)) with hB
  let P : ℕ → ℕ → Prop := fun n j => Q ^ j * ε n ≤ B n
  have hP0 : ∀ n, P n 0 := fun n => by simp [P, hB]
  let jn : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hjP : ∀ n, P n (jn n) := fun n => Nat.findGreatest_spec (Nat.zero_le n) (hP0 n)
  have hQ0 : 0 ≤ Q := by linarith
  have hj : Tendsto jn atTop atTop := by
    rw [tendsto_atTop]
    intro J
    have hlim : Tendsto (fun n => Q ^ (2 * J) * ε n) atTop (𝓝 0) := by
      simpa using hε.const_mul (Q ^ (2 * J))
    have hev := (tendsto_order.1 hlim).2 1 one_pos
    filter_upwards [hev, eventually_ge_atTop J] with n hn hnJ
    refine Nat.le_findGreatest hnJ ?_
    show Q ^ J * ε n ≤ B n
    refine le_trans ?_ (le_max_right _ _)
    have hs := Real.sqrt_nonneg (ε n)
    have hsq : Real.sqrt (ε n) * Real.sqrt (ε n) = ε n := Real.mul_self_sqrt (hε0 n)
    have h1 : (Q ^ J * Real.sqrt (ε n)) ^ 2 ≤ 1 := by
      have : (Q ^ J * Real.sqrt (ε n)) ^ 2 = Q ^ (2 * J) * ε n := by
        rw [mul_pow, ← pow_mul, mul_comm J 2, sq, hsq]
      rw [this]; exact hn.le
    have h2 : Q ^ J * Real.sqrt (ε n) ≤ 1 := by
      nlinarith [mul_nonneg (pow_nonneg hQ0 J) hs]
    calc Q ^ J * ε n = (Q ^ J * Real.sqrt (ε n)) * Real.sqrt (ε n) := by rw [mul_assoc, hsq]
      _ ≤ 1 * Real.sqrt (ε n) := mul_le_mul_of_nonneg_right h2 hs
      _ = _ := one_mul _
  refine ⟨fun n => min (κ n) (jn n), ?_, fun n => min_le_left _ _, fun n => ?_, ?_⟩
  · rw [tendsto_atTop]
    intro J
    filter_upwards [tendsto_atTop.1 hκ J, tendsto_atTop.1 hj J] with n h1 h2
    exact le_min h1 h2
  · have h1 : Q ^ min (κ n) (jn n) * ε n ≤ B n :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (min_le_right _ _)) (hε0 n)).trans (hjP n)
    refine h1.trans (max_le (by linarith) ?_)
    have := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one : ε n ≤ 1 + ε n)
    have h2 : Real.sqrt (ε n) ≤ max 1 (ε n) := by
      rcases le_total (ε n) 1 with h | h
      · rw [max_eq_left h]; exact Real.sqrt_le_one.mpr h |>.trans le_rfl
      · rw [max_eq_right h]
        nlinarith [Real.sqrt_nonneg (ε n), Real.mul_self_sqrt (hε0 n)]
    exact h2.trans (max_le (by linarith [hε0 n]) (by linarith))
  · have hBt : Tendsto B atTop (𝓝 0) := by
      have := hε.max (hε.sqrt)
      simpa using this
    refine squeeze_zero (fun n => mul_nonneg (pow_nonneg hQ0 _) (hε0 n)) (fun n => ?_) hBt
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (min_le_right _ _)) (hε0 n)).trans
      (hjP n)

/-- **`prop:moving` on the independent coordinates** (paper l. 482: the form `Φ^{k_n}(u) + r`,
the field `K'`, the places `S`, and `prop:moving`). Route: adjoin the coefficients of `Q` to `K`
(`exists_goodField_coeffs`); `t₀`, `D` by `Sec9Taylor.exists_separating_taylor_proof`; `S` the poles
of `t₀`, of the coefficients of `ψ_{λ,T}`, of the endomorphism `ψ_{λ,ζ}` of an integral primitive
element `ζ` of `E_λ` and of the coefficients of `Q`; write `δ b = ∑ c_j ζ^j` (`δ` the discriminant
of `ζ`, which multiplies `B_λ` into `A[ζ]`) and divide the `c_j` by `T^{k_n}`; apply `MovingStmt`
to `∏_λ ψ_λ^{|I ∩ I_λ|}` (`quotModule`) with `P = Q` (coefficients `uSeq` of the coefficient
sequences), whose value at `z|_I` vanishes. -/
theorem moving_poly (hmov : MovingStmt Fq Kb) (G : ProdModule Fq Kb)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) (D₁ : ℕ)
    (t : Fin G.cd.ℓ → ℕ) (wf : ∀ lam, Fin (t lam) → ℕ → Kb)
    (hwsep : ∀ lam l n, wf lam l n ∈ Ksep K)
    (hwdeg : ∀ n, fullDeg K (fun q : Σ lam, Fin (t lam) => wf q.1 q.2 n) ≤ D₁)
    (hsmall : ∀ lam l, Tendsto (fun n => hhatBlock G lam (wf lam l n) / M n) atTop (𝓝 0))
    (C₁ : ℝ) (z : Fin G.n → ℕ → Kb) (b : ∀ i : Fin G.n, Fin (t (G.cd.cls i)) → ℕ → Kb)
    (hb : ∀ i l n, b i l n ∈ endDiffs (G.cd.ψ (G.cd.cls i)))
    (hz : ∀ i n, z i n = ∑ l, psiEnd G (G.cd.cls i) (b i l n) (wf (G.cd.cls i) l n))
    (hbd : ∀ i l n, absE (G.E (G.cd.cls i)) (b i l n) ^ (G.cd.ψ (G.cd.cls i)).r *
      hhatBlock G (G.cd.cls i) (wf (G.cd.cls i) l n) ≤ C₁ * M n)
    (m : Fin G.cd.ℓ → ℕ) (β : ∀ lam, Fin (m lam) → Kb)
    (hβ : ∀ lam j, β lam j ∈ endDiffs (G.cd.ψ lam))
    (hbL : ∀ i l n, InASpan (Fq := Fq) (β (G.cd.cls i)) (b i l n))
    (I : Finset (Fin G.n)) (hI : IndepOn G U M z I)
    (Q : MvPolynomial I (MvPolynomial (Fin G.n) Kb))
    (hQh : ∀ m, hgt (Fq := Fq) U M
      (uSeq U fun n => MvPolynomial.eval (fun i => z i n) (Q.coeff m)) = 0)
    (hQ0 : ∀ᶠ n in (U : Filter ℕ), MvPolynomial.eval (fun i : I => z i.1 n)
      (Q.map (MvPolynomial.eval (fun i => z i n))) = 0) :
    ∀ m, ∀ᶠ n in (U : Filter ℕ), MvPolynomial.eval (fun i => z i n) (Q.coeff m) = 0 := by
  classical
  -- the characteristic
  set p := ringChar Fq with hpdef
  haveI : CharP Fq p := ringChar.charP Fq
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have hinjF : Function.Injective ((algebraMap (RatFunc Fq) Kb).comp
      (algebraMap Fq (RatFunc Fq))) := by
    rw [RingHom.coe_comp]
    exact (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  haveI : CharP Kb p := charP_of_injective_ringHom hinjF p
  obtain ⟨wN, -, hq⟩ := FiniteField.card Fq p
  -- the field `K₁`
  obtain ⟨K₁, hKK₁, hK₁, hQK₁⟩ :=
    BdFinLarge.exists_goodField_coeffs G K hK (Q.support.image Q.coeff)
  haveI : FiniteDimensional (RatFunc Fq) K₁ := hK₁.1
  obtain ⟨t₀, ht₀, D, hD⟩ := Sec9Taylor.exists_separating_taylor_proof K₁ hK₁.1
  -- the places
  choose Nβ hNβ using fun lam j => Sec5.ThetaAlg.endo_bdd G (hβ lam j)
  let F : Finset Kb :=
    (Finset.univ.biUnion fun lam : Fin G.cd.ℓ =>
      (Finset.range ((G.cd.ψ lam).r + 1)).image (G.cd.ψ lam).κ) ∪
    (Finset.univ.biUnion fun lam : Fin G.cd.ℓ => Finset.univ.biUnion fun j : Fin (m lam) =>
      (Finset.range (Nβ lam j + 1)).image (Sec5.endoOf G lam (β lam j))) ∪
    (Q.support.biUnion fun m' => (Q.coeff m').coeffs)
  have hF : ∀ c ∈ F, c ∈ K₁ := by
    intro c hc
    simp only [F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_range] at hc
    rcases hc with (⟨lam, j, -, rfl⟩ | ⟨lam, j, e, -, rfl⟩) | ⟨m', hm', hc⟩
    · exact hKK₁ (hK.2.1 lam j)
    · exact hKK₁ (hK.2.2 lam _ (Sec5PolarProof.endoOf_spec G lam (hβ lam j)).1 e)
    · rw [MvPolynomial.mem_coeffs_iff] at hc
      obtain ⟨d, -, rfl⟩ := hc
      exact hQK₁ _ (Finset.mem_image_of_mem _ hm') d
  obtain ⟨S₀, hS₀, hFS₀⟩ := exists_places K₁ t₀ ht₀.1 F hF
  obtain ⟨Sφ, hSφ⟩ := exists_phiAG_poles G K₁ hK₁
  set S := S₀ ∪ Sφ with hSdef
  have hS : ∀ O : ValuationSubring K₁, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀.1⟩ : K₁) ∈ O :=
    fun O hO hOS => hS₀ O hO fun h => hOS (Finset.mem_union_left _ h)
  have hFS : ∀ c ∈ F, c ∈ okS K₁ S := fun c hc => by
    obtain ⟨h1, h2⟩ := hFS₀ c hc
    exact ⟨h1, fun O hO hOS => h2 O hO fun h => hOS (Finset.mem_union_left _ h)⟩
  have hφS : ∀ lam (a : Polynomial Fq) e, phiAG (G.cd.ψ lam) a e ∈ okS K₁ S := fun lam a e => by
    obtain ⟨h1, h2⟩ := hSφ lam a e
    exact ⟨h1, fun O hO hOS => h2 O hO fun h => hOS (Finset.mem_union_right _ h)⟩
  have hκS : ∀ lam j, (G.cd.ψ lam).κ j ∈ okS K₁ S := by
    intro lam j
    by_cases hj : j ≤ (G.cd.ψ lam).r
    · exact hFS _ (by simp only [F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_range]; exact Or.inl (Or.inl ⟨lam, j, by omega, rfl⟩))
    · rw [(G.cd.ψ lam).κ_supp j (Or.inr (by omega))]; exact zero_mem_okS K₁ S
  have hβS : ∀ lam j e, Sec5.endoOf G lam (β lam j) e ∈ okS K₁ S := by
    intro lam j e
    by_cases he : e ≤ Nβ lam j
    · exact hFS _ (by simp only [F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_range]; exact Or.inl (Or.inr ⟨lam, j, e, by omega, rfl⟩))
    · rw [hNβ lam j e (by omega)]; exact zero_mem_okS K₁ S
  have hQS : ∀ m' d, (Q.coeff m').coeff d ∈ okS K₁ S := by
    intro m' d
    by_cases hd : (Q.coeff m').coeff d = 0
    · rw [hd]; exact zero_mem_okS K₁ S
    · have hm' : m' ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff]; intro h; rw [h] at hd; exact hd rfl
      exact hFS _ (by
        simp only [F, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨m', hm', MvPolynomial.coeff_mem_coeffs _ hd⟩)
  -- the generators, flattened
  let eT : Fin (Fintype.card (Σ lam, Fin (t lam))) ≃ (Σ lam, Fin (t lam)) :=
    (Fintype.equivFin _).symm
  let wv : Fin (Fintype.card (Σ lam, Fin (t lam))) → ℕ → Kb := fun l n => wf (eT l).1 (eT l).2 n
  have hw : ∀ l n, wv l n ∈ Ksep K₁ := fun l n => mem_ksep_mono hKK₁ (hwsep _ _ n)
  have hdeg' : ∀ n, fullDeg K₁ (fun l => wv l n) ≤ D₁ := by
    intro n
    refine le_trans ?_ (BdFinSep.fullDeg_mono hKK₁ _ |>.trans (hwdeg n))
    have : Set.range (fun l => wv l n) = Set.range (fun q : Σ lam, Fin (t lam) => wf q.1 q.2 n) := by
      ext y; constructor
      · rintro ⟨l, rfl⟩; exact ⟨eT l, rfl⟩
      · rintro ⟨q, rfl⟩; exact ⟨eT.symm q, by
        show wf (eT (eT.symm q)).1 (eT (eT.symm q)).2 n = _
        rw [Equiv.apply_symm_apply]⟩
    unfold fullDeg; rw [this]
  have hwmem : ∀ lam l n, wf lam l n ∈ okSAdj K₁ S (fun l => wv l n) := by
    intro lam l n
    refine Subring.subset_closure (Or.inr ⟨eT.symm ⟨lam, l⟩, ?_⟩)
    show wf (eT (eT.symm ⟨lam, l⟩)).1 (eT (eT.symm ⟨lam, l⟩)).2 n = _
    rw [Equiv.apply_symm_apply]
  choose cst hcst using fun lam =>
    ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le (G.cd.ψ lam)
  set cmax : ℝ := ∑ lam, |cst lam| with hcmax
  have hcmax0 : 0 ≤ cmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcle : ∀ lam, cst lam ≤ cmax := fun lam =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |cst l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ lam))
  have hwh : ∀ l, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (wv l n) / M n)
      atTop (𝓝 0) := by
    intro l
    have h1 := (hsmall (eT l).1 (eT l).2).add ((tendsto_const_nhds (x := cmax)).div_atTop hU.2.2)
    rw [add_zero] at h1
    refine squeeze_zero (fun n => div_nonneg (ZilberPink.Infra.FFHeight.stdHeight_nonneg _)
      (hU.2.1 n).le) (fun n => ?_) h1
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (hU.2.1 n).le
    have := (abs_le.1 (hcst (eT l).1 (wv l n))).1
    linarith [hcle (eT l).1]
  -- constants
  choose Cd hCd0 hdiv using fun lam => exists_division G lam (β lam) (hβ lam)
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : (1 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  set R : ℕ := ∑ lam, (G.cd.ψ lam).r with hRdef
  have hrR : ∀ lam, (G.cd.ψ lam).r ≤ R := fun lam =>
    Finset.single_le_sum (f := fun l => (G.cd.ψ l).r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ lam)
  set ε : ℕ → ℝ := fun n => (∑ lam, ∑ l, hhatBlock G lam (wf lam l n) + cmax) / M n with hεdef
  have hε0 : ∀ n, 0 ≤ ε n := fun n => div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) hcmax0)
    (hU.2.1 n).le
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ lam, ∑ l, hhatBlock G lam (wf lam l n) / M n + cmax / M n)
        atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun lam _ => tendsto_finsetSum Finset.univ fun l _ => hsmall lam l).add
        ((tendsto_const_nhds (x := cmax)).div_atTop hU.2.2)
      simpa using this
    refine h1.congr fun n => ?_
    simp only [hεdef, add_div, Finset.sum_div]
  obtain ⟨E₀, hE₀⟩ := hε.bddAbove_range
  set E₁ := max E₀ 0
  have hεE : ∀ n, ε n ≤ E₁ := fun n => (hE₀ ⟨n, rfl⟩).trans (le_max_left _ _)
  set Bc : ℝ := ∑ lam, ((t lam : ℝ) * max C₁ 0 + (Cd lam ^ (G.cd.ψ lam).r + 1) * (1 + E₁))
    with hBc
  obtain ⟨κ, hκ, hmain⟩ := moving_on_subset hmov G p wN hZO hZS hZN hq U M hU hG hmax K₁ hK₁ t₀
    ht₀ D hD S hS D₁ _ wv hw hdeg' hwh Bc I
  obtain ⟨k, hk, hkκ, hkb, hkt⟩ := exists_slow κ hκ ε hε0 hε (q ^ R) (one_le_pow₀ hq1)
  -- the division `b = T^k b' + d`
  choose b' d hb'L hdL hb'm hdm hbeq hdbd hb'bd using fun i l n =>
    hdiv (G.cd.cls i) (b i l n) (hbL i l n) (hb i l n) (k n)
  let u : Fin G.n → ℕ → Kb := fun i n => ∑ l, psiEnd G (G.cd.cls i) (b' i l n) (wf _ l n)
  let r : Fin G.n → ℕ → Kb := fun i n => ∑ l, psiEnd G (G.cd.cls i) (d i l n) (wf _ l n)
  have hzur : ∀ i n, z i n = evalAdd (Fintype.card Fq)
      (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ k n)) (u i n) + r i n := by
    intro i n
    rw [hz i n]
    have h1 : evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ k n)) (u i n)
        = psiAct (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ k n) (u i n) := rfl
    rw [h1, BdFinPsi.psiAct_eq, BdFinPsi.sum_pt _ _ (BdFinPsi.polyToK_mem _ _ _), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hbeq i l n, BdFinPsi.add_coef _ _ (BdFinPsi.mul_mem _ _ (BdFinPsi.polyToK_mem _ _ _)
      (hb'm i l n)) (hdm i l n), BdFinPsi.mul_coef _ _ (BdFinPsi.polyToK_mem _ _ _) (hb'm i l n)]
  have hzeq : (fun j n => evalAdd (Fintype.card Fq)
      (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (u j n) + r j n) = z :=
    funext fun j => funext fun n => (hzur j n).symm
  -- memberships
  have hum : ∀ i n, u i n ∈ okSAdj K₁ S (fun l => wv l n) := fun i n =>
    sum_mem fun l _ => psiEnd_mem_okSAdj G _ (β _) (hβ _) K₁ S _ (hφS _) (hβS _) (hb'L i l n)
      (hwmem _ l n)
  have hrm : ∀ i n, r i n ∈ okSAdj K₁ S (fun l => wv l n) := fun i n =>
    sum_mem fun l _ => psiEnd_mem_okSAdj G _ (β _) (hβ _) K₁ S _ (hφS _) (hβS _) (hdL i l n)
      (hwmem _ l n)
  have hzm : ∀ i n, z i n ∈ okSAdj K₁ S (fun l => wv l n) := by
    intro i n
    rw [hzur i n]
    exact add_mem (psiAct_mem_okSAdj G _ K₁ S _ (hφS _) _ (hum i n)) (hrm i n)
  -- heights
  have hεM : ∀ n, ε n * M n = ∑ lam, ∑ l, hhatBlock G lam (wf lam l n) + cmax := fun n =>
    div_mul_cancel₀ _ (hU.2.1 n).ne'
  have hblk : ∀ lam n, ∑ l, hhatBlock G lam (wf lam l n) ≤
      ∑ lam', ∑ l, hhatBlock G lam' (wf lam' l n) := fun lam n =>
    Finset.single_le_sum (f := fun lam' => ∑ l, hhatBlock G lam' (wf lam' l n))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
      (Finset.mem_univ lam)
  have hall0 : ∀ n, 0 ≤ ∑ lam', ∑ l, hhatBlock G lam' (wf lam' l n) := fun n =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
  have hQk : ∀ j n, q ^ ((G.cd.ψ (G.cd.cls j)).r * k n) ≤ (q ^ R) ^ k n := fun j n => by
    rw [← pow_mul]; exact pow_le_pow_right₀ hq1 (Nat.mul_le_mul_right _ (hrR _))
  have hQk1 : ∀ n, 1 ≤ (q ^ R) ^ k n := fun n => one_le_pow₀ (one_le_pow₀ hq1)
  have hstd : ∀ lam v, ZilberPink.Infra.FFHeight.stdHeight Fq Kb v ≤ hhatBlock G lam v + cmax :=
    fun lam v => by have := (abs_le.1 (hcst lam v)).1; linarith [hcle lam]
  have hrbound : ∀ j n, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r j n) ≤
      (Cd (G.cd.cls j) ^ (G.cd.ψ (G.cd.cls j)).r + 1) * ((q ^ R) ^ k n * ε n) * M n := by
    intro j n
    set lam := G.cd.cls j
    set rr := (G.cd.ψ lam).r
    have h1 : hhatBlock G lam (r j n) ≤ ∑ l, absE (G.E lam) (d j l n) ^ rr *
        hhatBlock G lam (wf lam l n) :=
      (ZilberPink.Infra.FFHeight.canHeight_sum_le _ _ _).trans
        (Finset.sum_le_sum fun l _ => canHeight_psiEnd_le G lam (hdm j l n) _)
    have h2 : ∀ l, absE (G.E lam) (d j l n) ^ rr ≤ Cd lam ^ rr * (q ^ R) ^ k n := by
      intro l
      calc absE (G.E lam) (d j l n) ^ rr ≤ (Cd lam * q ^ k n) ^ rr :=
            pow_le_pow_left₀ (Sec5.absE_nonneg _ _) (hdbd j l n) _
        _ = Cd lam ^ rr * q ^ (rr * k n) := by rw [mul_pow, ← pow_mul, mul_comm (k n)]
        _ ≤ Cd lam ^ rr * (q ^ R) ^ k n :=
            mul_le_mul_of_nonneg_left (hQk j n) (pow_nonneg (hCd0 lam) _)
    have h3 : ∑ l, absE (G.E lam) (d j l n) ^ rr * hhatBlock G lam (wf lam l n) ≤
        Cd lam ^ rr * (q ^ R) ^ k n * ∑ l, hhatBlock G lam (wf lam l n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h2 l)
        (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
    have h4 := hstd lam (r j n)
    have h5 := hblk lam n
    have h6 := hεM n
    have hC0 : 0 ≤ Cd lam ^ rr * (q ^ R) ^ k n :=
      mul_nonneg (pow_nonneg (hCd0 lam) _) (le_trans zero_le_one (hQk1 n))
    have h7 : cmax ≤ (q ^ R) ^ k n * cmax := le_mul_of_one_le_left hcmax0 (hQk1 n)
    have h8 : Cd lam ^ rr * (q ^ R) ^ k n * ∑ l, hhatBlock G lam (wf lam l n) ≤
        Cd lam ^ rr * (q ^ R) ^ k n * (ε n * M n) := by
      refine mul_le_mul_of_nonneg_left ?_ hC0
      rw [h6]; linarith
    have h9 : (q ^ R) ^ k n * cmax ≤ (q ^ R) ^ k n * (ε n * M n) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (hQk1 n))
      rw [h6]; linarith [hall0 n]
    nlinarith
  have hrh : ∀ j ∈ I, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (r j n) / M n)
      atTop (𝓝 0) := by
    intro j _
    have hbd' := hrbound j
    refine squeeze_zero (fun n => div_nonneg (ZilberPink.Infra.FFHeight.stdHeight_nonneg _)
      (hU.2.1 n).le) (fun n => ?_) (by simpa using hkt.const_mul (Cd (G.cd.cls j) ^ (G.cd.ψ (G.cd.cls j)).r + 1))
    rw [div_le_iff₀ (hU.2.1 n)]
    exact hbd' n
  have hyh : ∀ j ∈ I, ∀ n, q ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb (u j n) ≤ Bc * M n := by
    intro j _ n
    set lam := G.cd.cls j
    set rr := (G.cd.ψ lam).r
    have hqk0 : 0 ≤ q ^ (rr * k n) := pow_nonneg (by linarith) _
    have hM0 := hU.2.1 n
    have h1 : hhatBlock G lam (u j n) ≤ ∑ l, absE (G.E lam) (b' j l n) ^ rr *
        hhatBlock G lam (wf lam l n) :=
      (ZilberPink.Infra.FFHeight.canHeight_sum_le _ _ _).trans
        (Finset.sum_le_sum fun l _ => canHeight_psiEnd_le G lam (hb'm j l n) _)
    have h2 : ∀ l, q ^ (rr * k n) * absE (G.E lam) (b' j l n) ^ rr ≤
        absE (G.E lam) (b j l n) ^ rr + Cd lam ^ rr * (q ^ R) ^ k n := by
      intro l
      have hmx := hb'bd j l n
      have ha0 := Sec5.absE_nonneg (G.E lam) (b j l n)
      have hc0 : 0 ≤ Cd lam * q ^ k n := mul_nonneg (hCd0 lam) (pow_nonneg (by linarith) _)
      calc q ^ (rr * k n) * absE (G.E lam) (b' j l n) ^ rr
          = (q ^ k n * absE (G.E lam) (b' j l n)) ^ rr := by
            rw [mul_pow, ← pow_mul, mul_comm (k n)]
        _ ≤ (max (absE (G.E lam) (b j l n)) (Cd lam * q ^ k n)) ^ rr :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith) _) (Sec5.absE_nonneg _ _)) hmx _
        _ ≤ absE (G.E lam) (b j l n) ^ rr + (Cd lam * q ^ k n) ^ rr := by
            rcases le_total (absE (G.E lam) (b j l n)) (Cd lam * q ^ k n) with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg ha0 rr]
            · rw [max_eq_left h]; linarith [pow_nonneg hc0 rr]
        _ = absE (G.E lam) (b j l n) ^ rr + Cd lam ^ rr * q ^ (rr * k n) := by
            rw [mul_pow, ← pow_mul, mul_comm (k n)]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left (hQk j n) (pow_nonneg (hCd0 lam) rr)
            linarith
    have h3 : q ^ (rr * k n) * hhatBlock G lam (u j n) ≤
        ∑ l, absE (G.E lam) (b j l n) ^ rr * hhatBlock G lam (wf lam l n) +
          Cd lam ^ rr * (q ^ R) ^ k n * ∑ l, hhatBlock G lam (wf lam l n) := by
      refine (mul_le_mul_of_nonneg_left h1 hqk0).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hw0 := ZilberPink.Infra.FFHeight.canHeight_nonneg (G.cd.ψ lam) (wf lam l n)
      have := mul_le_mul_of_nonneg_right (h2 l) hw0
      nlinarith
    have h4 : ∑ l, absE (G.E lam) (b j l n) ^ rr * hhatBlock G lam (wf lam l n) ≤
        (t lam : ℝ) * (max C₁ 0 * M n) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
        (hbd j l n).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hM0.le)
      simpa using this
    have h5 := hblk lam n
    have h6 := hεM n
    have hQ1 := hQk1 n
    have hC0 : 0 ≤ Cd lam ^ rr * (q ^ R) ^ k n :=
      mul_nonneg (pow_nonneg (hCd0 lam) _) (le_trans zero_le_one hQ1)
    have h8 : Cd lam ^ rr * (q ^ R) ^ k n * ∑ l, hhatBlock G lam (wf lam l n) ≤
        Cd lam ^ rr * ((q ^ R) ^ k n * ε n) * M n := by
      have : ∑ l, hhatBlock G lam (wf lam l n) ≤ ε n * M n := by rw [h6]; linarith
      nlinarith
    have h9 : q ^ (rr * k n) * cmax ≤ ((q ^ R) ^ k n * ε n) * M n := by
      have : cmax ≤ ε n * M n := by rw [h6]; linarith [hall0 n]
      have := mul_le_mul_of_nonneg_left this (le_trans zero_le_one hQ1)
      have := mul_le_mul_of_nonneg_right (hQk j n) hcmax0
      nlinarith
    have hkb' : (q ^ R) ^ k n * ε n ≤ 1 + E₁ := (hkb n).trans (by linarith [hεE n])
    have hE1 : 0 ≤ E₁ := le_max_right _ _
    have hterm : (t lam : ℝ) * max C₁ 0 + (Cd lam ^ rr + 1) * (1 + E₁) ≤ Bc :=
      Finset.single_le_sum (f := fun lam => (t lam : ℝ) * max C₁ 0 +
          (Cd lam ^ (G.cd.ψ lam).r + 1) * (1 + E₁))
        (fun lam _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
          (mul_nonneg (add_nonneg (pow_nonneg (hCd0 lam) _) zero_le_one) (by linarith)))
        (Finset.mem_univ lam)
    have h10 := hstd lam (u j n)
    have h11 : q ^ (rr * k n) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (u j n) ≤
        q ^ (rr * k n) * hhatBlock G lam (u j n) + q ^ (rr * k n) * cmax := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h10 hqk0
    have h12 : (Cd lam ^ rr + 1) * ((q ^ R) ^ k n * ε n) * M n ≤
        (Cd lam ^ rr + 1) * (1 + E₁) * M n := by
      have : 0 ≤ Cd lam ^ rr + 1 := add_nonneg (pow_nonneg (hCd0 lam) _) zero_le_one
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkb' this) hM0.le
    nlinarith
  -- the polynomial over `𝒦`
  let φ : MvPolynomial (Fin G.n) Kb →+* Kst (Kb := Kb) U :=
    (Ultraproduct.mk U fun _ : ℕ => Kb).comp
      (RingHom.pi fun n => MvPolynomial.eval (fun i => z i n))
  have hφ : ∀ g, φ g = uSeq U fun n => MvPolynomial.eval (fun i => z i n) g := fun g => rfl
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨m₀, hm₀⟩ := hcon
  have hP0 : Q.map φ ≠ 0 := by
    intro h
    have := congrArg (fun P : MvPolynomial I (Kst (Kb := Kb) U) => P.coeff m₀) h
    simp only [MvPolynomial.coeff_map, hφ, MvPolynomial.coeff_zero] at this
    exact hm₀ (Ultraproduct.mk_eq_zero_iff.1 this)
  have hev : MvPolynomial.eval (fun i : I => uSeq U (z i.1)) (Q.map φ) =
      uSeq U fun n => MvPolynomial.eval (fun i : I => z i.1 n)
        (Q.map (MvPolynomial.eval (fun i => z i n))) := by
    let ψ₁ : MvPolynomial I (MvPolynomial (Fin G.n) Kb) →+* Kst (Kb := Kb) U :=
      (MvPolynomial.eval (fun i : I => uSeq U (z i.1))).comp (MvPolynomial.map φ)
    let ψ₂ : MvPolynomial I (MvPolynomial (Fin G.n) Kb) →+* Kst (Kb := Kb) U :=
      (Ultraproduct.mk U fun _ : ℕ => Kb).comp (RingHom.pi fun n =>
        (MvPolynomial.eval (fun i : I => z i.1 n)).comp
          (MvPolynomial.map (MvPolynomial.eval (fun i => z i n))))
    have h12 : ψ₁ = ψ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro g
        simp only [ψ₁, ψ₂, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C, hφ, uSeq]
        congr 1
        funext n
        simp
      · intro i
        simp only [ψ₁, ψ₂, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, uSeq]
        congr 1
        funext n
        simp
    exact RingHom.congr_fun h12 Q
  have hne := hmain k hk hkκ u r (fun j _ n => ⟨hum j n, hrm j n⟩) hrh hyh (by rw [hzeq]; exact hI)
    (Q.map φ) (fun m' => ⟨_, (MvPolynomial.coeff_map _ _ _).trans (hφ _), fun n =>
      eval_mem_okSAdj K₁ S _ _ (hQS m') _ fun i => hzm i n⟩) (fun m' => by rw [MvPolynomial.coeff_map, hφ]; exact hQh m') hP0
  apply hne
  have hzI : (fun i : I => uSeq U fun n => evalAdd (Fintype.card Fq)
      (phiAG (G.cd.ψ (G.cd.cls i.1)) (Polynomial.X ^ k n)) (u i.1 n) + r i.1 n) =
      fun i : I => uSeq U (z i.1) := by
    funext i; rw [← hzeq]
  rw [hzI, hev]
  exact Ultraproduct.mk_eq_zero_iff.2 hQ0

/-- **Two functions on a curve are dependent.** The closure of the image of `C` under `(f₀, f₁)`
has dimension `≤ 1 < 2` (`BdFinLarge.varDim_closure_image_le`), so its ideal is nonzero. -/
theorem exists_curve_relation {n : ℕ} (Cv : Set (Fin n → Kb)) (hC : IsIrred Cv)
    (hd : varDim Cv = 1) (f : Fin 2 → MvPolynomial (Fin n) Kb) :
    ∃ P : MvPolynomial (Fin 2) Kb, P ≠ 0 ∧
      ∀ y ∈ Cv, MvPolynomial.eval (fun k => MvPolynomial.eval y (f k)) P = 0 := by
  classical
  have hle := BdFinLarge.varDim_closure_image_le f hC
  rw [hd] at hle
  have hne : MvPolynomial.vanishingIdeal Kb (ZilberPinkLowDim.polyMap f Kb '' Cv) ≠ ⊥ := by
    intro hbot
    have huniv : zarCl (ZilberPinkLowDim.polyMap f Kb '' Cv) = Set.univ := by
      unfold zarCl
      rw [hbot]
      ext y
      simp [MvPolynomial.zeroLocus]
    rw [huniv, Sec9Wiring.varDim_univ'] at hle
    exact absurd hle (by decide)
  obtain ⟨P, hP, hP0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  refine ⟨P, hP0, fun y hy => ?_⟩
  have := (MvPolynomial.mem_vanishingIdeal_iff).1 hP _ ⟨y, hy, rfl⟩
  have hpm : ZilberPinkLowDim.polyMap f Kb y = fun k => MvPolynomial.eval y (f k) := by
    funext k; simp [ZilberPinkLowDim.polyMap, MvPolynomial.coe_aeval_eq_eval]
  rw [hpm] at this
  exact this

/-- `𝔥(e(v)) = 0` for a nonzero endomorphism `e` forces `𝔥(v) = 0`: `ĥ(e(v)) = q^{deg e} ĥ(v)`
(`EndoHeight.canHeight_evalAdd_endo`) and `|h - ĥ|` is bounded. -/
theorem hgt_eq_zero_of_endo (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (ψ : DrinfeldData Fq Kb) (e : ℕ → Kb) (he : IsMorphG ψ ψ e) (he0 : e ≠ 0) (v : ℕ → Kb)
    (h0 : hgt (Fq := Fq) U M (evalAdd (Fintype.card Fq) e (uSeq U v)) = 0) :
    hgt (Fq := Fq) U M (uSeq U v) = 0 := by
  have h := Sec9Wiring.hgt_eq_zero_of_evalAdd U M hU he.2.2.1 he0 h0
  exact h

/-- With `M_n = ĥ(x_n) + 1 → ∞` some coordinate of `x` has positive height in `𝒦`
(`∑_j ĥ(x_{j,n}) = M_n - 1` and `|h - ĥ|` bounded). -/
theorem exists_coord_hgt_ne_zero (G : ProdModule Fq Kb) (hG : IsNormalized G) (U : Ultrafilter ℕ)
    (x : ℕ → Fin G.n → Kb) (hU : UltraSetting U (fun n => hhat G (x n) + 1)) :
    ∃ j, hgt (Fq := Fq) U (fun n => hhat G (x n) + 1) (uSeq U fun n => x n j) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set M : ℕ → ℝ := fun n => hhat G (x n) + 1 with hMdef
  obtain ⟨C, hC⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G.φ
  set ε : ℝ := 1 / (2 * (G.n + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hsmall : ∀ j, ∀ᶠ n in (U : Filter ℕ),
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n j) / M n < ε := by
    intro j
    have h := hall j
    unfold hgt uSeq at h
    rw [frakH_mk, seqHt] at h
    have hlt : limsup (fun n => ENNReal.ofReal
        (ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n j) / M n)) (U : Filter ℕ) <
        ENNReal.ofReal ε := by rw [h]; exact ENNReal.ofReal_pos.2 hεpos
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff hεpos).1 hn
  have hbig : ∀ᶠ n in (U : Filter ℕ), 2 * (C + 1) ≤ M n :=
    hU.1 (by rw [Nat.cofinite_eq_atTop]; exact hU.2.2.eventually_ge_atTop _)
  obtain ⟨n, hn, hMn⟩ := ((Filter.eventually_all.2 hsmall).and hbig).exists
  have hM0 := hU.2.1 n
  have hsum : ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n j) ≤ G.n * (ε * M n) := by
    calc ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (x n j)
        ≤ ∑ _j : Fin G.n, ε * M n :=
          Finset.sum_le_sum fun j _ => ((div_lt_iff₀ hM0).1 (hn j)).le
      _ = G.n * (ε * M n) := by simp
  have hnε : (G.n : ℝ) * ε < 1 / 2 := by
    rw [hε]
    have : (0 : ℝ) < G.n + 1 := by positivity
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hCn := (abs_le.1 (hC (x n))).2
  have hhn : hhat G (x n) = M n - 1 := by simp [hMdef]
  have h1 : hhat G (x n) = ZilberPink.Infra.FFHeight.canHeightProd G.φ (x n) := rfl
  have h2 : (G.n : ℝ) * ε * M n < 1 / 2 * M n := mul_lt_mul_of_pos_right hnε hM0
  have h3 : (G.n : ℝ) * (ε * M n) = G.n * ε * M n := by ring
  linarith

/-- A polynomial over `k̄` in sequences of height `0` has height `0` (`h(∑ c_α v^α) ≤
∑ (h(c_α) + |α| max h(v_i))` and `M_n → ∞`). -/
theorem hgt_eval_eq_zero {ι : Type*} [Fintype ι] (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (hU : UltraSetting U M) (P : MvPolynomial ι Kb) (v : ι → ℕ → Kb)
    (hv : ∀ i, hgt (Fq := Fq) U M (uSeq U (v i)) = 0) :
    hgt (Fq := Fq) U M (uSeq U fun n => MvPolynomial.eval (fun i => v i n) P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : (uSeq U fun n => MvPolynomial.eval (fun i => v i n) (MvPolynomial.C c)) = diag U c := by
      simp only [MvPolynomial.eval_C]; rfl
    rw [this]
    exact Sec9Proofs.frakH_diag U M hU.1 hU.2.2 c
  | add p q hp hq =>
    have : (uSeq U fun n => MvPolynomial.eval (fun i => v i n) (p + q)) =
        (uSeq U fun n => MvPolynomial.eval (fun i => v i n) p) +
          uSeq U fun n => MvPolynomial.eval (fun i => v i n) q := by
      simp only [map_add]; exact map_add (Ultraproduct.mk U fun _ : ℕ => Kb) _ _
    rw [this]
    refine le_antisymm ?_ zero_le
    have h := Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1
      (uSeq U fun n => MvPolynomial.eval (fun i => v i n) p)
      (uSeq U fun n => MvPolynomial.eval (fun i => v i n) q)
    unfold hgt at hp hq ⊢
    rw [hp, hq, add_zero] at h
    exact h
  | mul_X p i hp =>
    have : (uSeq U fun n => MvPolynomial.eval (fun i => v i n) (p * MvPolynomial.X i)) =
        (uSeq U fun n => MvPolynomial.eval (fun i => v i n) p) * uSeq U (v i) := by
      simp only [map_mul, MvPolynomial.eval_X]; exact map_mul (Ultraproduct.mk U fun _ : ℕ => Kb) _ _
    rw [this]
    refine le_antisymm ?_ zero_le
    have h := Sec9Proofs.frakH_mul_le (Fq := Fq) U M hU.2.1
      (uSeq U fun n => MvPolynomial.eval (fun i => v i n) p) (uSeq U (v i))
    have hvi := hv i
    unfold hgt at hp hvi ⊢
    rw [hp, hvi, add_zero] at h
    exact h

/-- **`n - 1` independent rows killing a non-torsion point form a basis of its torsion relations**
([LD, Lemma 3.1(e)]: `dim ⟨y⟩ + s(y) = n`, `dim ⟨y⟩ ≥ 1` for `y` non-torsion, so `s(y) = n - 1`
and each block's rows span `R_{y,λ} ⊗ E_λ`). -/
theorem isTorsRelBasis_of_rows (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (G : ProdModule Fq Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (y : Fin G.n → Kb) (hy : ¬ IsTorsion G Kb y)
    (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (hrow : ∀ lam q, IsRow G lam (N lam q)) (hker : ∀ lam q, rowMap G (N lam q) y = 0)
    (hind : ∀ lam, LinearIndependent (G.E lam) (fun q => rowDiff G (N lam q)))
    (hk : ∑ lam, k lam + 1 = G.n) : IsTorsRelBasis G Kb y k N ∧ specialDim G Kb {y} ≤ 1 := by
  classical
  obtain ⟨-, hdim, -⟩ := PointClosureProof.normalized_point_closure_proof G hP hT hG hmax y
  -- `dim ⟨y⟩ ≥ 1`
  have hsd : 1 ≤ specialDim G Kb {y} := by
    by_contra h0
    have h0' : specialDim G Kb {y} = 0 := by omega
    obtain ⟨t, R, ht, hRd, hyR⟩ := OptimalProofs.specialDim_spec G {y}
    rw [h0'] at hRd
    have hcon := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R)
    have hirr : IsIrred (R.specialSet Kb) := ⟨⟨R.specialIdeal Kb, rfl⟩, hcon.1.2⟩
    have hlt : ¬ (1 : WithBot ℕ∞) ≤ varDim (R.specialSet Kb) := by
      rw [hcon.2, hRd]; decide
    obtain ⟨z, hz⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hirr hlt
    have h0mem : (0 : Fin G.n → Kb) ∈ R.specialSet Kb := hcon.1.1.zero_mem
    rw [hz, Set.mem_singleton_iff] at h0mem
    obtain ⟨u, hu, hyu⟩ := hyR rfl
    rw [hz, Set.mem_singleton_iff, ← h0mem] at hu
    have : y = t := by rw [← hyu, hu]; exact add_zero t
    exact hy (this ▸ ht)
  -- each block
  have hmemT : ∀ lam q, rowDiff G (N lam q) ∈ torsRel G Kb lam y := fun lam q =>
    ⟨N lam q, hrow lam q, rfl, by rw [hker]; exact PointClosureProof.isTorsionPt_zero⟩
  have hle : ∀ lam, Submodule.span (G.E lam) (Set.range fun q => rowDiff G (N lam q)) ≤
      Submodule.span (G.E lam) (torsRel G Kb lam y) := fun lam =>
    Submodule.span_le.2 (by rintro _ ⟨q, rfl⟩; exact Submodule.subset_span (hmemT lam q))
  have hfd : ∀ lam, FiniteDimensional (G.E lam) (Submodule.span (G.E lam) (torsRel G Kb lam y)) :=
    fun lam => by
      rw [PointClosureProof.span_torsRel_eq hG lam y]
      infer_instance
  have hk_le : ∀ lam, k lam ≤ sDeg G Kb lam y := by
    intro lam
    haveI := hfd lam
    have h1 := finrank_span_eq_card (hind lam)
    simp only [Fintype.card_fin] at h1
    rw [sDeg, ← h1, ← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hle lam))]
    exact Submodule.finrank_le _
  have hsum : ∑ lam, sDeg G Kb lam y ≤ ∑ lam, k lam := by
    have : sTot G Kb y = ∑ lam, sDeg G Kb lam y := rfl
    omega
  have heq : ∀ lam, k lam = sDeg G Kb lam y := fun lam =>
    le_antisymm (hk_le lam) ((Finset.sum_eq_sum_iff_of_le fun l _ => hk_le l).1
      (le_antisymm (Finset.sum_le_sum fun l _ => hk_le l) hsum) lam (Finset.mem_univ _)).ge
  have hsT : sTot G Kb y = ∑ lam, sDeg G Kb lam y := rfl
  refine ⟨fun lam => ?_, by
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hk_le l
    omega⟩
  refine ⟨hrow lam, fun q => by rw [hker]; exact PointClosureProof.isTorsionPt_zero, hind lam, ?_⟩
  haveI := hfd lam
  refine Submodule.eq_of_le_of_finrank_eq (hle lam) ?_
  rw [finrank_span_eq_card (hind lam), Fintype.card_fin, heq lam, sDeg]

/-- The row `e_j ∘ ψ_a` written in block `λ = λ(j)` through differentials. -/
theorem row_eval (G : ProdModule Fq Kb) (a : Polynomial Fq)
    (e : ∀ j : Fin G.n, G.Idx (G.cd.cls j) → ℕ → Kb)
    (he : ∀ j k, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls j)) (e j k))
    (j : Fin G.n) (lam : Fin G.cd.ℓ) (h : G.cd.cls j = lam) (u : Fin G.n → Kb) :
    ∑ kk : G.Idx lam, psiEnd G lam (e j ⟨kk.1, kk.2.trans h.symm⟩ 0 * polyToK (Fq := Fq) a)
      (u kk.1) =
    ∑ kk : G.Idx (G.cd.cls j), evalAdd (Fintype.card Fq) (e j kk)
      (psiAct (G.cd.ψ (G.cd.cls j)) a (u kk.1)) := by
  subst h
  refine Finset.sum_congr rfl fun kk _ => ?_
  have hd : e j kk 0 ∈ endDiffs (G.cd.ψ (G.cd.cls j)) := ⟨e j kk, he j kk, rfl⟩
  rw [BdFinPsi.mul_coef G _ hd (BdFinPsi.polyToK_mem G _ a), ← BdFinPsi.psiAct_eq]
  unfold psiEnd
  rw [PointClosureProof.endo_eq_of_diff (Sec5PolarProof.endoOf_spec G _ hd).1 (he j kk)
    (Sec5PolarProof.endoOf_spec G _ hd).2]

/-- `f_b(u - v) = f_b(u) - f_b(v)` for a row. -/
theorem rowMap_sub (G : ProdModule Fq Kb) {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb}
    (hb : IsRow G lam b) (u v : Fin G.n → Kb) :
    rowMap G b (u - v) = rowMap G b u - rowMap G b v := by
  unfold rowMap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun kk _ => ?_
  exact (PointClosureProof.evalAddHom (Fq := Fq) (C := Kb) (hb kk).2.2.1).map_sub _ _

/-- **The line** ([LD, Lemma 3.1(e)], paper l. 482 "So infinitely many points … `C^♯` is this
line … `C` is a translate"). Rows `N_j = e_j ∘ ψ_a`, `j ≠ i₀`, are `E`-independent (diagonal outside
column `i₀`), kill `y₀ - x₀` (they are constant on `C`), and `y₀ - x₀` is not torsion; so
`s(y₀ - x₀) = n - 1`, the rows form a basis of `R_{y₀ - x₀}`, `C - x₀ ⊆ (ker f_N)^0 = H_{R}`
(`PointClosureProof.idComp_kerRows_eq`) with `dim H_R = 1`, and `C = x₀ + H_R`. -/
theorem curve_of_rows (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (G : ProdModule Fq Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (a : Polynomial Fq) (ha : a ≠ 0) (i₀ : Fin G.n)
    (e : ∀ j : Fin G.n, G.Idx (G.cd.cls j) → ℕ → Kb)
    (he : ∀ j k, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls j)) (e j k))
    (hej : ∀ j, j ≠ i₀ → e j ⟨j, rfl⟩ ≠ 0) (hsupp : ∀ j k, k.1 ≠ j → k.1 ≠ i₀ → e j k = 0)
    (hconst : ∀ j, j ≠ i₀ → ∃ c : Kb, ∀ y ∈ Cv,
      ∑ k, evalAdd (Fintype.card Fq) (e j k) (psiAct (G.cd.ψ (G.cd.cls j)) a (y k.1)) = c)
    (x₀ y₀ : Fin G.n → Kb) (hx₀ : x₀ ∈ Cv) (hy₀ : y₀ ∈ Cv) (hnt : ¬ IsTorsion G Kb (y₀ - x₀)) :
    ∃ (y : Fin G.n → Kb) (R : G.RelSys), 1 ≤ R.dim ∧ Cv = transl y (R.specialSet Kb) := by
  classical
  set y := y₀ - x₀ with hydef
  -- the rows, block by block
  let Jl : Fin G.cd.ℓ → Type := fun lam => {jj : G.Idx lam // jj.1 ≠ i₀}
  let k : Fin G.cd.ℓ → ℕ := fun lam => Fintype.card (Jl lam)
  let eJ : ∀ lam, Fin (k lam) ≃ Jl lam := fun lam => (Fintype.equivFin (Jl lam)).symm
  let dd : ∀ lam, Jl lam → G.Idx lam → Kb := fun lam jj kk =>
    e jj.1.1 ⟨kk.1, kk.2.trans jj.1.2.symm⟩ 0 * polyToK (Fq := Fq) a
  have hdd : ∀ lam jj kk, dd lam jj kk ∈ endDiffs (G.cd.ψ lam) := by
    intro lam jj kk
    have h1 : e jj.1.1 ⟨kk.1, kk.2.trans jj.1.2.symm⟩ 0 ∈ endDiffs (G.cd.ψ lam) := by
      have hψ : G.cd.ψ (G.cd.cls jj.1.1) = G.cd.ψ lam := congrArg _ jj.1.2
      exact ⟨_, hψ ▸ he jj.1.1 ⟨kk.1, kk.2.trans jj.1.2.symm⟩, rfl⟩
    exact BdFinPsi.mul_mem G lam h1 (BdFinPsi.polyToK_mem G lam a)
  let N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb := fun lam q kk =>
    Sec5.endoOf G lam (dd lam (eJ lam q) kk)
  have hrow : ∀ lam q, IsRow G lam (N lam q) := fun lam q kk =>
    (Sec5PolarProof.endoOf_spec G lam (hdd lam _ kk)).1
  have hdiff : ∀ lam q, rowDiff G (N lam q) = dd lam (eJ lam q) := fun lam q => funext fun kk =>
    (Sec5PolarProof.endoOf_spec G lam (hdd lam _ kk)).2
  have hval : ∀ lam q u, rowMap G (N lam q) u = ∑ kk : G.Idx (G.cd.cls (eJ lam q).1.1),
      evalAdd (Fintype.card Fq) (e (eJ lam q).1.1 kk)
        (psiAct (G.cd.ψ (G.cd.cls (eJ lam q).1.1)) a (u kk.1)) := by
    intro lam q u
    rw [← row_eval G a e he _ lam (eJ lam q).1.2 u]
    rfl
  have hconst' : ∀ lam q u, u ∈ Cv → rowMap G (N lam q) u = rowMap G (N lam q) x₀ := by
    intro lam q u hu
    obtain ⟨c, hc⟩ := hconst _ (eJ lam q).2
    rw [hval, hval, hc u hu, hc x₀ hx₀]
  have hker : ∀ lam q, rowMap G (N lam q) y = 0 := fun lam q => by
    rw [hydef, rowMap_sub G (hrow lam q), hconst' lam q y₀ hy₀, sub_self]
  -- independence
  have hind : ∀ lam, LinearIndependent (G.E lam) (fun q => rowDiff G (N lam q)) := by
    intro lam
    rw [Fintype.linearIndependent_iff]
    intro g hg q0
    have h := congrFun hg (eJ lam q0).1
    simp only [Finset.sum_apply, Pi.smul_apply, hdiff] at h
    rw [Finset.sum_eq_single q0] at h
    · have hne : dd lam (eJ lam q0) (eJ lam q0).1 ≠ 0 := by
        refine mul_ne_zero ?_ ((map_ne_zero_iff _ ?_).2 ha)
        · have h1 := hej (eJ lam q0).1.1 (eJ lam q0).2
          exact IsMorphG.coeff_zero_ne_zero (he _ _) h1
        · exact (algebraMap (RatFunc Fq) Kb).injective.comp (IsFractionRing.injective _ _)
      rw [Subalgebra.smul_def] at h
      exact Subtype.ext ((mul_eq_zero.1 h).resolve_right hne)
    · intro q _ hq
      have hne : (eJ lam q).1.1 ≠ (eJ lam q0).1.1 := fun h' =>
        hq ((eJ lam).injective (Subtype.ext (Subtype.ext h')))
      have h0 : dd lam (eJ lam q) (eJ lam q0).1 = 0 := by
        simp only [dd]
        rw [hsupp _ _ (fun h' => hne h'.symm) (eJ lam q0).2, Pi.zero_apply, zero_mul]
      rw [h0, smul_zero]
    · simp
  -- the number of rows
  have hk : ∑ lam, k lam + 1 = G.n := by
    have e1 : (Σ lam, Jl lam) ≃ {j : Fin G.n // j ≠ i₀} :=
      { toFun := fun x => ⟨x.2.1.1, x.2.2⟩
        invFun := fun j => ⟨G.cd.cls j.1, ⟨⟨j.1, rfl⟩, j.2⟩⟩
        left_inv := by rintro ⟨lam, ⟨⟨j, hj⟩, hne⟩⟩; subst hj; rfl
        right_inv := fun j => rfl }
    have h1 : ∑ lam, k lam = Fintype.card {j : Fin G.n // j ≠ i₀} := by
      rw [← Fintype.card_congr e1, Fintype.card_sigma]
    have h2 : Fintype.card {j : Fin G.n // j ≠ i₀} + 1 = G.n := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      have : 0 < G.n := Fin.pos i₀
      omega
    omega
  have hnt' : ¬ IsTorsion G Kb y := hnt
  obtain ⟨hbasis, hsd⟩ := isTorsRelBasis_of_rows hP hT G hG hmax y hnt' k N hrow hker hind hk
  have hid := PointClosureProof.idComp_kerRows_eq G hG y hbasis
  -- `C - x₀ ⊆ (ker f_N)^0 = H_{R_y}`
  set D := transl (-x₀) Cv with hDdef
  have hDirr : IsIrred D := WeakZilberPink.ALProof.isIrred_transl (-x₀) hC
  have hD0 : (0 : Fin G.n → Kb) ∈ D := ⟨x₀, hx₀, by simp⟩
  have hDker : D ⊆ kerRows G Kb N := by
    rintro _ ⟨u, hu, rfl⟩ lam q
    show rowMap G (N lam q) (-x₀ + u) = 0
    rw [neg_add_eq_sub, rowMap_sub G (hrow lam q), hconst' lam q u hu, sub_self]
  set R := PointClosureProof.Ry G Kb y
  have hDR : D ⊆ R.specialSet Kb := by
    rw [← hid]; exact fun u hu => Set.mem_sUnion.2 ⟨D, ⟨hDirr, hD0, hDker⟩, hu⟩
  -- `dim H_R ≤ 1`
  obtain ⟨t', R', ht', hR'd, hyR'⟩ := OptimalProofs.specialDim_spec G {y}
  have hsub : R.specialSet Kb ⊆ R'.specialSet Kb :=
    (specialSet_subset_iff_proof G (C := Kb) R R').2
      (WeakZilberPink.ProdModule.subspace_anti G
        (PointClosureProof.relSys_le_Ry hG R' ht' (hyR' rfl)) Kb)
  have hcon := WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R
  have hcon' := WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R'
  have hRle : varDim (R.specialSet Kb) ≤ 1 := by
    refine (varDim_mono hsub).trans ?_
    rw [hcon'.2]; exact_mod_cast hR'd ▸ hsd
  have hHirr : IsIrred (R.specialSet Kb) := ⟨⟨R.specialIdeal Kb, rfl⟩, hcon.1.2⟩
  have hDd : varDim D = 1 := by rw [hDdef, varDim_transl]; exact hd
  have hDeq : D = R.specialSet Kb := by
    by_contra hne
    have hlt := Infra.varDim_lt_of_ssubset hDirr hHirr (ssubset_of_subset_of_ne hDR hne)
    rw [hDd] at hlt
    exact absurd (lt_of_lt_of_le hlt hRle) (lt_irrefl _)
  refine ⟨x₀, R, ?_, ?_⟩
  · have h1 : (R.dim : WithBot ℕ∞) = 1 := by rw [← hcon.2, ← hDeq, hDd]
    have : R.dim = 1 := by exact_mod_cast h1
    omega
  · rw [← hDeq, hDdef]
    ext u
    constructor
    · intro hu; exact ⟨-x₀ + u, ⟨u, hu, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv

/-- **All generators small** (paper l. 482): the type of `BdFin.small_endgame`. -/
theorem small_endgame_proof (hmov : MovingStmt Fq Kb)
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZO : H_ZywinaOpen Fq Kb) (hZS : H_ZywinaStruct Fq Kb)
    (hZN : G.cd.ℓ ≤ 1 ∨ H_ZywinaNorm Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) (hCK : IsDefinedOver K Cv)
    (D₀ : ℕ) (x : ℕ → Fin G.n → Kb) (hinj : Function.Injective x)
    (hopt : ∀ n, x n ∈ optimalPoints G Kb Cv) (hdeg : ∀ n, fullDeg K (x n) ≤ D₀)
    (hsep : ∀ n, Algebra.IsSeparable K (IntermediateField.adjoin K (Set.range (x n))))
    (hS : SmallData G K x) :
    ∃ (y : Fin G.n → Kb) (R : G.RelSys), 1 ≤ R.dim ∧ Cv = transl y (R.specialSet Kb) := by
  classical
  obtain ⟨a, C₁, b, ha, hb, hz, hbd, mβ, β, hβ, hbL⟩ :=
    exists_exact_repr G hG hmax K hK D₀ x hdeg hS
  set M : ℕ → ℝ := fun n => hhat G (x n) + 1 with hMdef
  have hnorth := northcott_hhat G hG K hK D₀ x hinj hdeg
  have hh0 : ∀ n, 0 ≤ hhat G (x n) := fun n =>
    ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
  let U : Ultrafilter ℕ := Ultrafilter.of (cofinite : Filter ℕ)
  have hU : UltraSetting U M := ⟨Ultrafilter.of_le _, fun n => by
    simp only [hMdef]; linarith [hh0 n], tendsto_atTop_add_const_right _ 1 hnorth⟩
  set z : Fin G.n → ℕ → Kb := fun i n => psiAct (G.cd.ψ (G.cd.cls i)) a (x n i) with hzdef
  have hxC : ∀ n, x n ∈ Cv := fun n => (hopt n).2.1 rfl
  -- the hypotheses of `moving_poly`
  have hwsep : ∀ lam l n, hS.w lam l n ∈ Ksep K := by
    intro lam l n
    haveI := hsep n
    have hm := hS.mem lam l n
    rw [mem_separableClosure_iff]
    have h1 := Algebra.IsSeparable.isSeparable K
      (⟨_, hm⟩ : IntermediateField.adjoin K (Set.range (x n)))
    rwa [IsSeparable, IntermediateField.minpoly_eq] at h1
  have hwdeg : ∀ n, fullDeg K (fun q : Σ lam, Fin (hS.t lam) => hS.w q.1 q.2 n) ≤ D₀ := by
    intro n
    have hint : ∀ y : Kb, IsIntegral K y := fun y =>
      ((Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) y).tower_top K).isIntegral
    haveI : Finite (Set.range (x n)) := Set.finite_range (x n) |>.to_subtype
    haveI : FiniteDimensional K (IntermediateField.adjoin K (Set.range (x n))) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => hint y
    have hle : IntermediateField.adjoin K
        (Set.range (fun q : Σ lam, Fin (hS.t lam) => hS.w q.1 q.2 n)) ≤
        IntermediateField.adjoin K (Set.range (x n)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨q, rfl⟩
      exact hS.mem _ _ _
    exact (IntermediateField.finrank_le_of_le_right hle).trans (hdeg n)
  have hsmall : ∀ lam l, Tendsto (fun n => hhatBlock G lam (hS.w lam l n) / M n) atTop (𝓝 0) := by
    intro lam l
    have hev : ∀ᶠ n in atTop, 0 < hhat G (x n) := hnorth.eventually_gt_atTop 0
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
      (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) (by simp only [hMdef]; linarith [hh0 n]))
      ?_ (hS.small lam l)
    filter_upwards [hev] with n hn
    exact div_le_div_of_nonneg_left (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) hn
      (by simp only [hMdef]; linarith)
  have hbd' : ∀ i l n, absE (G.E (G.cd.cls i)) (b i l n) ^ (G.cd.ψ (G.cd.cls i)).r *
      hhatBlock G (G.cd.cls i) (hS.w (G.cd.cls i) l n) ≤ max C₁ 0 * M n := by
    intro i l n
    refine (hbd i l n).trans ?_
    calc C₁ * hhat G (x n) ≤ max C₁ 0 * hhat G (x n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hh0 n)
      _ ≤ max C₁ 0 * M n := mul_le_mul_of_nonneg_left (by simp only [hMdef]; linarith)
          (le_max_right _ _)
  obtain ⟨I, hI, hrel⟩ := exists_indep G U M z
  have hmp := moving_poly hmov G hZO hZS hZN hG hmax K hK U M hU D₀ hS.t hS.w hwsep hwdeg
    hsmall (max C₁ 0) z b hb hz hbd' mβ β hβ hbL I hI
  -- morphisms
  have hφm : ∀ i, IsMorphG (G.cd.ψ (G.cd.cls i)) (G.cd.ψ (G.cd.cls i))
      (phiAG (G.cd.ψ (G.cd.cls i)) a) := fun i =>
    SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s _) a
  have hzpoly : ∀ i y, MvPolynomial.eval y (addPoly (Fq := Fq) (phiAG (G.cd.ψ (G.cd.cls i)) a) i) =
      psiAct (G.cd.ψ (G.cd.cls i)) a (y i) := fun i y => eval_addPoly (hφm i).2.2.1 i y
  have hzh : ∀ i, hgt (Fq := Fq) U M (uSeq U (z i)) = 0 →
      hgt (Fq := Fq) U M (uSeq U fun n => x n i) = 0 := by
    intro i h
    refine hgt_eq_zero_of_endo U M hU _ _ (hφm i) (phiAG_ne_zero _ ha) _ ?_
    rw [uSeq_evalAdd U (hφm i).2.2.1]
    exact h
  -- `I` is nonempty
  obtain ⟨j0, hj0⟩ := exists_coord_hgt_ne_zero G hG U x hU
  have hIne : I.Nonempty := by
    by_contra hIe
    rw [Finset.not_nonempty_iff_eq_empty] at hIe
    obtain ⟨e, hem, he0, hsupp, hh⟩ := hrel j0 (by simp [hIe])
    have hsum : ∑ k, evalAdd (Fintype.card Fq) (e k) (uSeq U (z k.1)) =
        evalAdd (Fintype.card Fq) (e ⟨j0, rfl⟩) (uSeq U (z j0)) := by
      rw [Finset.sum_eq_single ⟨j0, rfl⟩]
      · intro k _ hk
        rw [hsupp k (by simp [hIe]) (fun h => hk (Subtype.ext h))]
        simp [evalAdd]
      · simp
    rw [hsum] at hh
    exact hj0 (hzh j0 (hgt_eq_zero_of_endo U M hU _ _ (hem _) he0 _ hh))
  -- constants have height `0`
  have hconst0 : ∀ c : Kb, hgt (Fq := Fq) U M (uSeq U fun _ => c) = 0 := by
    intro c
    have := hgt_eval_eq_zero (Fq := Fq) U M hU (MvPolynomial.C c : MvPolynomial (Fin 0) Kb)
      Fin.elim0 (fun i => i.elim0)
    simpa using this
  by_cases h2 : 2 ≤ I.card
  · -- two independent coordinates satisfy a relation on the curve
    exfalso
    obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.1 h2
    let f : Fin 2 → MvPolynomial (Fin G.n) Kb :=
      ![addPoly (Fq := Fq) (phiAG (G.cd.ψ (G.cd.cls i1)) a) i1,
        addPoly (Fq := Fq) (phiAG (G.cd.ψ (G.cd.cls i2)) a) i2]
    obtain ⟨P, hP0, hPC⟩ := exists_curve_relation Cv hC hd f
    let ι : Fin 2 → I := ![⟨i1, hi1⟩, ⟨i2, hi2⟩]
    have hι : Function.Injective ι := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [ι, Subtype.ext_iff] <;> exact h12.symm huv
    let Q : MvPolynomial I (MvPolynomial (Fin G.n) Kb) :=
      (MvPolynomial.rename ι P).map MvPolynomial.C
    have hQc : ∀ m, Q.coeff m = MvPolynomial.C ((MvPolynomial.rename ι P).coeff m) := fun m =>
      MvPolynomial.coeff_map _ _ _
    have hQh : ∀ m, hgt (Fq := Fq) U M
        (uSeq U fun n => MvPolynomial.eval (fun i => z i n) (Q.coeff m)) = 0 := by
      intro m
      simp only [hQc, MvPolynomial.eval_C]
      exact hconst0 _
    have hQ0 : ∀ n, MvPolynomial.eval (fun i : I => z i.1 n)
        (Q.map (MvPolynomial.eval (fun i => z i n))) = 0 := by
      intro n
      have hmap : Q.map (MvPolynomial.eval (fun i => z i n)) = MvPolynomial.rename ι P := by
        simp only [Q, MvPolynomial.map_map]
        have : (MvPolynomial.eval fun i => z i n).comp MvPolynomial.C = RingHom.id Kb := by
          ext c; simp
        rw [this, MvPolynomial.map_id]
      rw [hmap, MvPolynomial.eval_rename]
      have hfun : ((fun i : I => z i.1 n) ∘ ι) = fun k => MvPolynomial.eval (x n) (f k) := by
        funext k
        fin_cases k
        · simp [ι, f, hzpoly, hzdef]
        · simp [ι, f, hzpoly, hzdef]
      rw [hfun]
      exact hPC _ (hxC n)
    have hcoef := hmp Q hQh (Eventually.of_forall hQ0)
    apply hP0
    apply MvPolynomial.rename_injective ι hι
    ext m
    obtain ⟨n, hn⟩ := (hcoef m).exists
    simpa [hQc] using hn
  · -- one independent coordinate
    have hcard : I.card = 1 := by
      have := hIne.card_pos
      omega
    obtain ⟨i0, hI0⟩ := Finset.card_eq_one.1 hcard
    have hmemI : ∀ j, j ∈ I ↔ j = i0 := fun j => by rw [hI0, Finset.mem_singleton]
    let E : ∀ j : Fin G.n, G.Idx (G.cd.cls j) → ℕ → Kb := fun j =>
      if h : j ∈ I then 0 else Classical.choose (hrel j h)
    have hEspec : ∀ j (h : j ∉ I),
        (∀ k, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls j)) (E j k)) ∧
        E j ⟨j, rfl⟩ ≠ 0 ∧ (∀ k, k.1 ∉ I → k.1 ≠ j → E j k = 0) ∧
        hgt (Fq := Fq) U M (∑ k, evalAdd (Fintype.card Fq) (E j k) (uSeq U (z k.1))) = 0 := by
      intro j h
      have hEj : E j = Classical.choose (hrel j h) := dif_neg h
      rw [hEj]
      exact Classical.choose_spec (hrel j h)
    have hE : ∀ j k, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls j)) (E j k) := by
      intro j k
      by_cases h : j ∈ I
      · have hEj : E j = 0 := dif_pos h
        rw [hEj, Pi.zero_apply]
        exact QuotientProof.isMorphG_zero' _ (G.cd.ψ_s _)
      · exact (hEspec j h).1 k
    let σ : Fin G.n → MvPolynomial (Fin G.n) Kb := fun j =>
      ∑ k : G.Idx (G.cd.cls j), addPoly (Fq := Fq) (E j k) k.1
    have hσ : ∀ j y, MvPolynomial.eval y (σ j) =
        ∑ k, evalAdd (Fintype.card Fq) (E j k) (y k.1) := by
      intro j y
      simp only [σ, map_sum]
      exact Finset.sum_congr rfl fun k _ => eval_addPoly (hE j k).2.2.1 _ y
    set s : Fin G.n → ℕ → Kb := fun j n => MvPolynomial.eval (fun i => z i n) (σ j) with hsdef
    have hsh : ∀ j, j ∉ I → hgt (Fq := Fq) U M (uSeq U (s j)) = 0 := by
      intro j hj
      have h := (hEspec j hj).2.2.2
      rw [uSeq_sum_evalAdd U _ (fun k => (hE j k).2.2.1)] at h
      have hfs : s j = fun n => ∑ k, evalAdd (Fintype.card Fq) (E j k) (z k.1 n) :=
        funext fun n => hσ j _
      rw [hfs]
      exact h
    let Φa : Fin G.n → MvPolynomial (Fin G.n) Kb := fun i =>
      addPoly (Fq := Fq) (phiAG (G.cd.ψ (G.cd.cls i)) a) i
    let F : Fin G.n → Fin 2 → MvPolynomial (Fin G.n) Kb := fun j =>
      ![MvPolynomial.bind₁ Φa (σ j), Φa i0]
    have hF0 : ∀ j y, MvPolynomial.eval y (F j 0) =
        MvPolynomial.eval (fun i => psiAct (G.cd.ψ (G.cd.cls i)) a (y i)) (σ j) := by
      intro j y
      simp only [F, Matrix.cons_val_zero]
      rw [← MvPolynomial.coe_aeval_eq_eval]
      erw [MvPolynomial.aeval_bind₁]
      have hfun : (fun i => (MvPolynomial.aeval y) (Φa i)) =
          fun i => psiAct (G.cd.ψ (G.cd.cls i)) a (y i) := funext fun i => by
        exact (hzpoly i y)
      rw [hfun]
      rfl
    have hF1 : ∀ j y, MvPolynomial.eval y (F j 1) = psiAct (G.cd.ψ (G.cd.cls i0)) a (y i0) := by
      intro j y
      simp only [F, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hzpoly i0 y
    choose P hP0 hPC using fun j => exists_curve_relation Cv hC hd (F j)
    -- every `s_j`, `j ≠ i₀`, is constant along `U`
    have hconstU : ∀ j, j ∉ I → ∃ c : Kb, ∀ᶠ n in (U : Filter ℕ), s j n = c := by
      intro j hj
      let g : Fin 2 → MvPolynomial I (MvPolynomial (Fin G.n) Kb) := fun k =>
        if k = 0 then MvPolynomial.C (σ j) else MvPolynomial.X ⟨i0, (hmemI i0).2 rfl⟩
      let Q : MvPolynomial I (MvPolynomial (Fin G.n) Kb) := MvPolynomial.aeval g (P j)
      -- evaluation of `Q` after specializing the coefficients
      have hQev : ∀ n (v : I → Kb), MvPolynomial.eval v (Q.map (MvPolynomial.eval (fun i => z i n))) =
          MvPolynomial.eval (fun k : Fin 2 => if k = 0 then s j n else v ⟨i0, (hmemI i0).2 rfl⟩)
            (P j) := by
        intro n v
        let φ₁ : MvPolynomial (Fin 2) Kb →+* Kb := ((MvPolynomial.eval v).comp
          (MvPolynomial.map (MvPolynomial.eval (fun i => z i n)))).comp
          (MvPolynomial.aeval g).toRingHom
        let φ₂ : MvPolynomial (Fin 2) Kb →+* Kb :=
          MvPolynomial.eval (fun k : Fin 2 => if k = 0 then s j n else v ⟨i0, (hmemI i0).2 rfl⟩)
        have hφ : φ₁ = φ₂ := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp [φ₁, φ₂, MvPolynomial.algebraMap_eq]
          · intro k
            fin_cases k
            · simp [φ₁, φ₂, g, hsdef]
            · simp [φ₁, φ₂, g]
        exact RingHom.congr_fun hφ (P j)
      have hQh : ∀ m, hgt (Fq := Fq) U M
          (uSeq U fun n => MvPolynomial.eval (fun i => z i n) (Q.coeff m)) = 0 := by
        intro m
        set A := Algebra.adjoin Kb (Set.range fun _ : Unit => σ j) with hA
        have hσA : σ j ∈ A := Algebra.subset_adjoin ⟨(), rfl⟩
        have hmemA : ∀ (R : MvPolynomial (Fin 2) Kb) m', (MvPolynomial.aeval g R).coeff m' ∈ A := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C c =>
            intro m'
            rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C]
            split_ifs
            · exact A.algebraMap_mem c
            · exact A.zero_mem
          | add p q hp hq => intro m'; rw [map_add, MvPolynomial.coeff_add]; exact A.add_mem (hp m') (hq m')
          | mul_X p k hp =>
            intro m'
            rw [map_mul, MvPolynomial.aeval_X]
            fin_cases k
            · simp only [g, Fin.zero_eta, if_true]
              rw [mul_comm, MvPolynomial.coeff_C_mul]
              exact A.mul_mem hσA (hp m')
            · simp only [g, Fin.mk_one, one_ne_zero, ite_false, MvPolynomial.coeff_mul_X']
              split_ifs
              · exact hp _
              · exact A.zero_mem
        have hQA : Q.coeff m ∈ (MvPolynomial.aeval (R := Kb) fun _ : Unit => σ j).range := by
          rw [← Algebra.adjoin_range_eq_range_aeval]; exact hmemA (P j) m
        obtain ⟨h, hh⟩ := hQA
        have heval : ∀ n, MvPolynomial.eval (fun i => z i n) (Q.coeff m) =
            MvPolynomial.eval (fun _ : Unit => s j n) h := by
          intro n
          rw [← hh, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_bind₁]
          erw [MvPolynomial.aeval_bind₁]
          rfl
        simp only [heval]
        exact hgt_eval_eq_zero U M hU h (fun _ => s j) (fun _ => hsh j hj)
      have hQ0 : ∀ n, MvPolynomial.eval (fun i : I => z i.1 n)
          (Q.map (MvPolynomial.eval (fun i => z i n))) = 0 := by
        intro n
        rw [hQev]
        have h := hPC j (x n) (hxC n)
        have hfun : (fun k : Fin 2 => if k = 0 then s j n else z i0 n) =
            fun k => MvPolynomial.eval (x n) (F j k) := by
          funext k
          fin_cases k
          · simp [hF0, hsdef, hzdef]
          · simp [hF1, hzdef]
        exact hfun ▸ h
      have hcoef := hmp Q hQh (Eventually.of_forall hQ0)
      have hall : ∀ᶠ n in (U : Filter ℕ), Q.map (MvPolynomial.eval (fun i => z i n)) = 0 := by
        have := (Filter.eventually_all_finset Q.support).2 fun m _ => hcoef m
        filter_upwards [this] with n hn
        ext m
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
        by_cases hm : m ∈ Q.support
        · exact hn m hm
        · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]; rfl
      refine ultra_const_of_finite U (finite_bad (hP0 j)) (s j) ?_
      filter_upwards [hall] with n hn
      intro y
      have := hQev n (fun _ => y)
      rw [hn, map_zero] at this
      exact this.symm
    choose! c hc using hconstU
    have hN : ∀ᶠ n in (U : Filter ℕ), ∀ j, j ∉ I → s j n = c j :=
      Filter.eventually_all.2 fun j => by
        by_cases hj : j ∈ I
        · exact Eventually.of_forall fun _ h => absurd hj h
        · filter_upwards [hc j hj] with n hn using fun _ => hn
    -- the set of such `n` is infinite
    have hNinf : {n | ∀ j, j ∉ I → s j n = c j}.Infinite := by
      intro hfin
      have h1 : {n | ∀ j, j ∉ I → s j n = c j}ᶜ ∈ (U : Filter ℕ) :=
        hU.1 (by rw [mem_cofinite, compl_compl]; exact hfin)
      exact U.neBot.ne (empty_mem_iff_bot.1 (by
        have := Filter.inter_mem hN h1
        simpa using this))
    -- so each `s_j` is constant on `C`
    let Z : Set (Fin G.n → Kb) :=
      Cv ∩ {y | ∀ j, j ∉ I → MvPolynomial.eval y (F j 0) = c j}
    have hZcl : IsZarClosed Z := by
      refine ZilberPink.Infra.isZarClosed_inter hC.1 ⟨Ideal.span (Set.range fun j : {j // j ∉ I} =>
        F j.1 0 - MvPolynomial.C (c j.1)), ?_⟩
      ext y
      simp only [Set.mem_setOf_eq, MvPolynomial.zeroLocus_span, Set.mem_range,
        forall_exists_index, forall_apply_eq_imp_iff, map_sub, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, Subtype.forall]
      simp [MvPolynomial.coe_aeval_eq_eval, sub_eq_zero]
    have hZ : Z = Cv := by
      by_contra hne
      have hfin := BdFinLarge.finite_of_closed_of_ssubset_curve hC hd hZcl Set.inter_subset_left hne
      apply hNinf
      refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
      rintro _ ⟨n, hn, rfl⟩
      refine ⟨hxC n, fun j hj => ?_⟩
      rw [← hn j hj, hF0]
    have hconst : ∀ j, j ≠ i0 → ∃ c' : Kb, ∀ y ∈ Cv,
        ∑ k, evalAdd (Fintype.card Fq) (E j k) (psiAct (G.cd.ψ (G.cd.cls j)) a (y k.1)) = c' := by
      intro j hj
      have hjI : j ∉ I := fun h => hj ((hmemI j).1 h)
      refine ⟨c j, fun y hy => ?_⟩
      have hyZ : y ∈ Z := hZ ▸ hy
      rw [← hyZ.2 j hjI, hF0, hσ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [k.2]
    -- a non-torsion difference
    obtain ⟨n1, hn1⟩ := (hnorth.eventually_gt_atTop (hhat G (x 0))).exists
    have hnt : ¬ IsTorsion G Kb (x n1 - x 0) := by
      intro ht
      have h0 := ZilberPinkLowDim.Sec5BHPos.hhat_eq_zero_of_torsion G ht
      have hle := ZilberPink.Infra.FFHeight.canHeightProd_add_le G.φ (x n1 - x 0) (x 0)
      rw [sub_add_cancel] at hle
      have : hhat G (x n1) ≤ hhat G (x n1 - x 0) + hhat G (x 0) := hle
      linarith
    refine curve_of_rows hP hT G hG hmax Cv hC hd a ha i0 E hE ?_ ?_ hconst (x 0) (x n1)
      (hxC 0) (hxC n1) hnt
    · intro j hj
      exact (hEspec j (fun h => hj ((hmemI j).1 h))).2.1
    · intro j k hkj hki
      by_cases h : j ∈ I
      · have hEj : E j = 0 := dif_pos h
        rw [hEj, Pi.zero_apply]
      · exact (hEspec j h).2.2.1 k (fun hk => hki ((hmemI _).1 hk)) hkj

end

end ZilberPinkCurves.BdFinEndgame
