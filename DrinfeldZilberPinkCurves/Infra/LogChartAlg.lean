module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.LogChartSep
public import DrinfeldZilberPinkCurves.Infra.FibreDegree
public import DrinfeldZilberPinkLowDim.Infra.GenDegSubadd
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# A birational hypersurface model of an irreducible variety (algebraic half of `exists_logChart`)

For `X ⊆ k̄^N` irreducible of dimension `d`, over an algebraically closed `k̄`:

* coordinates `y_k = x_{ι k}` (`k < d`) form a separating transcendence basis of `k̄(X)`
  (`k̄` is perfect; Mathlib `exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow`,
  run among the coordinates);
* a primitive element `θ` of the finite separable extension `k̄(X) / k̄(y)` with minimal polynomial
  `P(y, t)` (denominators cleared), and `x_j = R_j(y, θ) / D(y)`;
* a point `(y₀, t₀)` with `P(y₀, t₀) = 0`, `∂_t P(y₀, t₀) ≠ 0`, `D(y₀) ≠ 0`.

The substitution property says: in any domain `S` over `k̄`, at a point `(y, t)` of `P = 0` with
`y` algebraically independent and `D(y)` invertible, the point `x = R(y, t) / D(y)` satisfies every
equation of `X` (`k̄(y)[θ] = k̄(X)` embeds into `Frac S`). The analytic half
(`Infra/LogChartAnalytic.lean`) takes `S = C_∞⟦z⟧`, `y = y₀ + z` and `t = t(z)` from the implicit
function theorem.

Variables of `P`, `R`, `D`: `none` is `t`, `some k` is `y_k`.
-/

universe u v

namespace ZilberPinkCurves.LogChart

open MvPolynomial

open ZilberPinkLowDim.Sec5 ZilberPinkLowDim.GenDegBezout in
/-- The coordinates generate `k̄(X)`. -/
theorem adjoin_coords_eq_top {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {N : ℕ} (V : Set (Fin N → Kb))
    [Fact (vanishingIdeal Kb V).IsPrime] :
    IntermediateField.adjoin Kb (Set.range fun j => toFun V (X j)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := coordRing V) z
  have hmem : ∀ q : MvPolynomial (Fin N) Kb,
      toFun V q ∈ IntermediateField.adjoin Kb (Set.range fun j => toFun V (X j)) := by
    intro q
    rw [ZilberPinkCurves.FibreDegree.toFun_eq_aeval]
    induction q using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact div_mem (hmem qa) (hmem qb)

open ZilberPinkLowDim.Sec5 ZilberPinkLowDim.GenDegBezout in
/-- **Field-level data**: coordinates `y = x_ι` forming a separating transcendence basis, and a
primitive element `θ` of `k̄(X) / k̄(y)`. -/
theorem exists_fieldData {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {N : ℕ}
    (V : Set (Fin N → Kb)) (hV : WeakZilberPink.IsIrred V) [Fact (vanishingIdeal Kb V).IsPrime]
    (d : ℕ) (hd : vdim V = d) :
    ∃ (ι : Fin d → Fin N) (θ : funField V),
      AlgebraicIndependent Kb (fun k => toFun V (X (ι k))) ∧
      IsIntegral (Lg V fun k => X (ι k)) θ ∧
      IntermediateField.adjoin (Lg V fun k => X (ι k)) {θ} = ⊤ ∧
      (minpoly (Lg V fun k => X (ι k)) θ).Separable := by
  classical
  set c : Fin N → funField V := fun j => toFun V (X j) with hcdef
  obtain ⟨t, htc, ht, hsep⟩ := exists_sep_basis_subset (k := Kb) c (adjoin_coords_eq_top V)
  have hcard : t.card = d := by
    have h1 := ht.cardinalMk_eq_trdeg
    rw [ZilberPinkLowDim.GenDegSubadd.trdeg_funField_eq, hd, Cardinal.mk_coe_finset] at h1
    exact_mod_cast h1
  let e : Fin d ≃ t := (Finset.equivFinOfCardEq hcard).symm
  have hex : ∀ k, ∃ j, c j = (e k : funField V) := fun k => htc (e k).2
  choose ι hι using hex
  have hfun : (fun k => toFun V (X (ι k))) = (fun x : t => (x : funField V)) ∘ e :=
    funext fun k => hι k
  have hind : AlgebraicIndependent Kb (fun k => toFun V (X (ι k))) := by
    rw [hfun]; exact ht.1.comp e e.injective
  have hrange : (Set.range fun k => toFun V (X (ι k))) = (t : Set (funField V)) := by
    rw [hfun, Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ]
    simp
  have hLg : (Lg V fun k => X (ι k)) = IntermediateField.adjoin Kb (t : Set (funField V)) := by
    simp only [Lg]; rw [hrange]
  have hfd : FiniteDimensional (Lg V fun k => X (ι k)) (funField V) :=
    ZilberPinkCurves.FibreDegree.finiteDimensional_of_algIndep V hV
      (by rw [Fintype.card_fin, hd]) (fun k => X (ι k)) hind
  have hsep' : Algebra.IsSeparable (Lg V fun k => X (ι k)) (funField V) := by
    rw [hLg]; exact hsep
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (Lg V fun k => X (ι k)) (funField V)
  exact ⟨ι, θ, hind, IsIntegral.of_finite _ _, hθ, Algebra.IsSeparable.isSeparable _ θ⟩

/-- An element of `k̄(y)` is a quotient of polynomials in `y`. -/
theorem exists_frac {Kb K : Type*} [Field Kb] [Field K] [Algebra Kb K] {d : ℕ} {y : Fin d → K}
    (hy : AlgebraicIndependent Kb y) (z : IntermediateField.adjoin Kb (Set.range y)) :
    ∃ a b : MvPolynomial (Fin d) Kb, b ≠ 0 ∧ aeval y b * (z : K) = aeval y a := by
  obtain ⟨a, b, hb, hq⟩ := IsFractionRing.div_surjective
    (A := MvPolynomial (Fin d) Kb) (hy.aevalEquivField.symm z)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hinj := algebraicIndependent_iff_injective_aeval.mp hy
  have hyb : aeval y b ≠ 0 := fun h => hb0 (hinj (by rw [h, map_zero]))
  refine ⟨a, b, hb0, ?_⟩
  have hz : (z : K) = aeval y a / aeval y b := by
    have h1 : z = hy.aevalEquivField (algebraMap _ _ a / algebraMap _ _ b) := by
      rw [hq, AlgEquiv.apply_symm_apply]
    rw [h1, map_div₀, IntermediateField.coe_div, hy.aevalEquivField_algebraMap_apply_coe,
      hy.aevalEquivField_algebraMap_apply_coe]
  rw [hz, mul_div_cancel₀ _ hyb]

/-- **Common denominators** in `k̄(y)`. -/
theorem exists_common_den {Kb K : Type*} [Field Kb] [Field K] [Algebra Kb K] {d : ℕ}
    {y : Fin d → K} (hy : AlgebraicIndependent Kb y) {ι : Type*} (s : Finset ι)
    (z : ι → IntermediateField.adjoin Kb (Set.range y)) :
    ∃ δ : MvPolynomial (Fin d) Kb, δ ≠ 0 ∧
      ∀ i ∈ s, ∃ p : MvPolynomial (Fin d) Kb, aeval y δ * (z i : K) = aeval y p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨δ, hδ, hδs⟩ := ih
    obtain ⟨a, b, hb, hab⟩ := exists_frac hy (z i)
    refine ⟨δ * b, mul_ne_zero hδ hb, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨δ * a, by rw [map_mul, map_mul, mul_assoc, hab]⟩
    · obtain ⟨p, hp⟩ := hδs j hj
      exact ⟨p * b, by rw [map_mul, map_mul, mul_right_comm, hp]⟩

/-- A ring homomorphism fixing `k̄` commutes with polynomial evaluation. -/
theorem ringHom_aeval {Kb A B : Type*} [Field Kb] [CommRing A] [CommRing B] [Algebra Kb A]
    [Algebra Kb B] (Θ : A →+* B) (hΘ : ∀ a : Kb, Θ (algebraMap Kb A a) = algebraMap Kb B a)
    {σ : Type*} (v : σ → A) (f : MvPolynomial σ Kb) :
    Θ (aeval v f) = aeval (fun i => Θ (v i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, hΘ]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

/-- **Clearing the denominator of `θ = a / b`**: an expression `h(y, θ)` in `k̄(X)` times a power
of `b` is a polynomial `H` in the coordinates, and the same identity holds at the points where `b`
does not vanish. -/
theorem exists_hom {Kb K : Type*} [Field Kb] [Field K] [Algebra Kb K] {N d : ℕ}
    (c : Fin N → K) (ι : Fin d → Fin N) (qa qb : MvPolynomial (Fin N) Kb)
    (hqb : aeval c qb ≠ 0) (h : MvPolynomial (Option (Fin d)) Kb) :
    ∃ (H : MvPolynomial (Fin N) Kb) (m : ℕ),
      aeval c H = aeval (fun o => Option.elim o (aeval c qa / aeval c qb) (fun k => c (ι k))) h *
        aeval c qb ^ m ∧
      ∀ v : Fin N → Kb, eval v qb ≠ 0 → eval v H =
        eval (fun o => Option.elim o (eval v qa / eval v qb) (fun k => v (ι k))) h *
          eval v qb ^ m := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp, fun v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨Hp, mp, hp1, hp2⟩ := hp
    obtain ⟨Hq, mq, hq1, hq2⟩ := hq
    refine ⟨Hp * qb ^ mq + Hq * qb ^ mp, mp + mq, ?_, fun v hv => ?_⟩
    · simp only [map_add, map_mul, map_pow, hp1, hq1]; ring
    · simp only [map_add, map_mul, map_pow, hp2 v hv, hq2 v hv]; ring
  | mul_X p o hp =>
    obtain ⟨Hp, mp, hp1, hp2⟩ := hp
    cases o with
    | none =>
      refine ⟨Hp * qa, mp + 1, ?_, fun v hv => ?_⟩
      · simp only [map_mul, aeval_X, Option.elim, hp1]; field_simp; ring
      · simp only [map_mul, eval_X, Option.elim, hp2 v hv]; field_simp; ring
    | some k =>
      refine ⟨Hp * X (ι k), mp, ?_, fun v hv => ?_⟩
      · simp only [map_mul, aeval_X, Option.elim, hp1]; ring
      · simp only [map_mul, eval_X, Option.elim, hp2 v hv]; ring

/-- `∂_t` of `∑_m t^m p_m(y)`. -/
theorem aeval_pderiv_sum {Kb A : Type*} [Field Kb] [CommRing A] [Algebra Kb A] {d : ℕ} (n : ℕ)
    (p : ℕ → MvPolynomial (Fin d) Kb) (v : Option (Fin d) → A) :
    aeval v (pderiv none (∑ m ∈ Finset.range n, X none ^ m * rename some (p m))) =
      ∑ m ∈ Finset.range n, (m : A) * v none ^ (m - 1) * aeval (fun k => v (some k)) (p m) := by
  classical
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hr : pderiv none (rename some (p m) : MvPolynomial (Option (Fin d)) Kb) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (vars_rename some (p m) h)
    exact Option.some_ne_none k hk
  rw [Derivation.leibniz, hr, smul_zero, zero_add, pderiv_pow, pderiv_X, Pi.single_eq_same,
    mul_one, smul_eq_mul, map_mul, map_mul, map_pow, aeval_X, aeval_rename, map_natCast]
  exact mul_comm _ _

/-- `∑_m t^m p_m(y)` evaluated. -/
theorem aeval_sum_tpow {Kb A : Type*} [Field Kb] [CommRing A] [Algebra Kb A] {d : ℕ} (n : ℕ)
    (p : ℕ → MvPolynomial (Fin d) Kb) (v : Option (Fin d) → A) :
    aeval v (∑ m ∈ Finset.range n, X none ^ m * rename some (p m)) =
      ∑ m ∈ Finset.range n, v none ^ m * aeval (fun k => v (some k)) (p m) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  rfl

theorem aeval_derivative_range {F K : Type*} [Field F] [Field K] [Algebra F K] (μ : Polynomial F)
    (θ : K) : Polynomial.aeval θ (Polynomial.derivative μ) =
      ∑ m ∈ Finset.range (μ.natDegree + 1), algebraMap F K (μ.coeff m) * m * θ ^ (m - 1) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_over_range' _ (by simp) _ (lt_add_one _), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [map_mul, Polynomial.aeval_C, map_natCast]

theorem aeval_range {F K : Type*} [Field F] [Field K] [Algebra F K] (μ : Polynomial F)
    (θ : K) : Polynomial.aeval θ μ =
      ∑ m ∈ Finset.range (μ.natDegree + 1), algebraMap F K (μ.coeff m) * θ ^ m := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [Algebra.smul_def]

open ZilberPinkLowDim.Sec5 in
/-- Adapted from `ZilberPinkLowDim.GraphChart.toFun_eq_zero_iff`. -/
theorem toFun_eq_zero_iff' {Kb : Type v} [Field Kb] {N : ℕ} (V : Set (Fin N → Kb))
    [Fact (vanishingIdeal Kb V).IsPrime] (a : MvPolynomial (Fin N) Kb) :
    toFun V a = 0 ↔ a ∈ vanishingIdeal Kb V := by
  simp only [toFun]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_zero (algebraMap (coordRing V) (funField V))]
  exact (IsFractionRing.injective (coordRing V) (funField V)).eq_iff

/-- **Hypersurface model** (TRUE; standard: separating transcendence basis among the coordinates
over a perfect field, primitive element theorem, generic choice of the point; e.g. Shafarevich,
*Basic Algebraic Geometry 1*, II.1.4 and II.4.1, or Matsumura, *Commutative Ring Theory*, 26.2). -/
theorem exists_algParam {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {N : ℕ}
    (V : Set (Fin N → Kb)) (hV : WeakZilberPink.IsIrred V) (d : ℕ)
    (hd : ZilberPinkLowDim.Sec5.vdim V = d) :
    ∃ (ι : Fin d → Fin N) (P D : MvPolynomial (Option (Fin d)) Kb)
      (R : Fin N → MvPolynomial (Option (Fin d)) Kb) (y₀ : Fin d → Kb) (t₀ : Kb),
      (∀ k, R (ι k) = X (some k) * D) ∧
      eval (fun o => Option.elim o t₀ y₀) P = 0 ∧
      eval (fun o => Option.elim o t₀ y₀) (pderiv none P) ≠ 0 ∧
      eval (fun o => Option.elim o t₀ y₀) D ≠ 0 ∧
      ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra Kb S] (y : Fin d → S) (t w : S),
        (∀ c : MvPolynomial (Fin d) Kb, c ≠ 0 → aeval y c ≠ 0) →
        aeval (fun o => Option.elim o t y) P = 0 →
        aeval (fun o => Option.elim o t y) D * w = 1 →
        ∀ f ∈ vanishingIdeal Kb V,
          aeval (fun j => aeval (fun o => Option.elim o t y) (R j) * w) f = 0 := by
  classical
  haveI : Fact (vanishingIdeal Kb V).IsPrime := ⟨hV.2⟩
  obtain ⟨ι, θ, hind, hθint, hθtop, hsep⟩ := exists_fieldData V hV d hd
  set F := ZilberPinkLowDim.GenDegBezout.Lg V fun k => X (ι k) with hF
  set c : Fin N → ZilberPinkLowDim.Sec5.funField V :=
    fun j => ZilberPinkLowDim.Sec5.toFun V (X j) with hc
  set y : Fin d → ZilberPinkLowDim.Sec5.funField V := fun k => c (ι k) with hy
  set μ := minpoly F θ with hμ
  set n := μ.natDegree + 1 with hn
  have hxpoly : ∀ j, ∃ g : Polynomial F, Polynomial.aeval θ g = c j := by
    intro j
    have hmem : c j ∈ IntermediateField.adjoin F {θ} := by rw [hθtop]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, hg⟩
  choose g hg using hxpoly
  set M := Finset.univ.sup (fun j => (g j).natDegree) + 1 with hM
  obtain ⟨δ, hδ0, hδ⟩ := exists_common_den hind (Finset.range n) (fun m => μ.coeff m)
  choose! pμ hpμ using hδ
  obtain ⟨D0, hD00, hD0⟩ := exists_common_den hind (Finset.univ ×ˢ Finset.range M)
    (fun jm : Fin N × ℕ => (g jm.1).coeff jm.2)
  choose! r hr using hD0
  set P : MvPolynomial (Option (Fin d)) Kb :=
    ∑ m ∈ Finset.range n, X none ^ m * rename some (pμ m) with hP
  set D : MvPolynomial (Option (Fin d)) Kb := rename some D0 with hD
  set Rg : Fin N → MvPolynomial (Option (Fin d)) Kb :=
    fun j => ∑ m ∈ Finset.range M, X none ^ m * rename some (r (j, m)) with hRg
  have hιinj : Function.Injective ι := by
    intro k k' h
    exact hind.injective (show y k = y k' by simp only [hy, h])
  set R : Fin N → MvPolynomial (Option (Fin d)) Kb :=
    fun j => if h : ∃ k, ι k = j then X (some h.choose) * D else Rg j with hR
  have hRι : ∀ k, R (ι k) = X (some k) * D := by
    intro k
    have hex : ∃ k', ι k' = ι k := ⟨k, rfl⟩
    simp only [hR, dif_pos hex]
    rw [hιinj hex.choose_spec]
  set Φ := aeval (R := Kb) (fun o => Option.elim o θ y) with hΦ
  have hΦP : Φ P = 0 := by
    rw [hP, aeval_sum_tpow]
    have h1 : ∑ m ∈ Finset.range n, θ ^ m * aeval y (pμ m) =
        aeval y δ * Polynomial.aeval θ μ := by
      rw [aeval_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hpμ m hm]
      simp only [IntermediateField.algebraMap_apply]
      ring
    simp only [Option.elim] at h1 ⊢
    rw [h1, hμ, minpoly.aeval, mul_zero]
  have hΦdP : Φ (pderiv none P) ≠ 0 := by
    rw [hP, aeval_pderiv_sum]
    have h1 : ∑ m ∈ Finset.range n, (m : ZilberPinkLowDim.Sec5.funField V) * θ ^ (m - 1) *
        aeval y (pμ m) = aeval y δ * Polynomial.aeval θ (Polynomial.derivative μ) := by
      rw [aeval_derivative_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hpμ m hm]
      simp only [IntermediateField.algebraMap_apply]
      ring
    simp only [Option.elim] at h1 ⊢
    rw [h1]
    refine mul_ne_zero ?_ ?_
    · intro h0
      exact hδ0 ((algebraicIndependent_iff_injective_aeval.mp hind) (by rw [h0, map_zero]))
    · exact hsep.aeval_derivative_ne_zero (minpoly.aeval F θ)
  have hΦD : Φ D = aeval y D0 := by
    rw [hD, hΦ, aeval_rename]; rfl
  have hyD0 : aeval y D0 ≠ 0 := fun h0 =>
    hD00 ((algebraicIndependent_iff_injective_aeval.mp hind) (by rw [h0, map_zero]))
  have hΦR : ∀ j, Φ (R j) = c j * Φ D := by
    intro j
    by_cases hj : ∃ k, ι k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [hRι k, map_mul, hΦ, aeval_X]
      rfl
    · simp only [hR, dif_neg hj, hRg]
      rw [aeval_sum_tpow, hΦD, ← hg j, Polynomial.aeval_eq_sum_range' (n := M), Finset.sum_mul]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have h1 := hr (j, m) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [Option.elim, Algebra.smul_def, IntermediateField.algebraMap_apply]
        change θ ^ m * aeval y (r (j, m)) = _
        rw [← h1]
        ring
      · rw [hM, Nat.lt_add_one_iff]
        exact Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_univ j)
  -- the point
  have hcq : ∀ q : MvPolynomial (Fin N) Kb, ZilberPinkLowDim.Sec5.toFun V q = aeval c q :=
    fun q => ZilberPinkCurves.FibreDegree.toFun_eq_aeval V q
  obtain ⟨a, b, hb, hθab⟩ := IsFractionRing.div_surjective
    (A := ZilberPinkLowDim.Sec5.coordRing V) θ
  obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hθq : θ = aeval c qa / aeval c qb := by
    rw [← hθab, ← hcq, ← hcq]; rfl
  have hqb : aeval c qb ≠ 0 := by
    rw [← hcq]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hΦθ : (fun o => Option.elim o θ y) =
      (fun o => Option.elim o (aeval c qa / aeval c qb) (fun k => c (ι k))) := by
    rw [hθq]
  obtain ⟨H1, m1, hH1, hH1v⟩ := exists_hom c ι qa qb hqb P
  obtain ⟨H2, m2, hH2, hH2v⟩ := exists_hom c ι qa qb hqb (pderiv none P)
  have hH1I : H1 ∈ vanishingIdeal Kb V := by
    rw [← toFun_eq_zero_iff', hcq, hH1, ← hΦθ, ← hΦ, hΦP, zero_mul]
  have hD0c : aeval c (rename ι D0) = aeval y D0 := by rw [aeval_rename]; rfl
  have hGI : H2 * qb * rename ι D0 ∉ vanishingIdeal Kb V := by
    rw [← toFun_eq_zero_iff', hcq, map_mul, map_mul, hH2, ← hΦθ, ← hΦ, hD0c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hΦdP (pow_ne_zero _ hqb)) hqb) hyD0
  obtain ⟨v, hvV, hv⟩ : ∃ v ∈ V, eval v (H2 * qb * rename ι D0) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hGI (mem_vanishingIdeal_iff.mpr fun x hx => by
      exact hcon x hx)
  rw [map_mul, map_mul] at hv
  have hvqb : eval v qb ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hvH2 : eval v H2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hvD : eval v (rename ι D0) ≠ 0 := right_ne_zero_of_mul hv
  refine ⟨ι, P, D, R, fun k => v (ι k), eval v qa / eval v qb, hRι, ?_, ?_, ?_, ?_⟩
  · have h0 : eval v H1 = 0 := by
      exact mem_vanishingIdeal_iff.mp hH1I v hvV
    rw [hH1v v hvqb] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hvqb)
  · intro h0
    rw [hH2v v hvqb, h0, zero_mul] at hvH2
    exact hvH2 rfl
  · rw [hD, eval_rename]
    rw [eval_rename] at hvD
    exact hvD
  -- the substitution property
  intro S _ _ _ ys ts ws hindS hPS hDw f hf
  have hSL : Function.Injective (algebraMap S (FractionRing S)) := IsFractionRing.injective S _
  have hysinj : Function.Injective (aeval (R := Kb) ys) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hindS p hp0 hp
  let σ0 : MvPolynomial (Fin d) Kb →ₐ[Kb] FractionRing S :=
    (IsScalarTower.toAlgHom Kb S (FractionRing S)).comp (aeval ys)
  have hσ0 : Function.Injective σ0 := hSL.comp hysinj
  let σ : F →ₐ[Kb] FractionRing S :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin d) Kb)) hσ0).comp
      hind.aevalEquivField.symm.toAlgHom
  have hσpoly : ∀ (z : F) (p : MvPolynomial (Fin d) Kb), (z : ZilberPinkLowDim.Sec5.funField V) = aeval y p →
      σ z = σ0 p := by
    intro z p hz
    have h1 : hind.aevalEquivField.symm z = algebraMap _ _ p := by
      apply hind.aevalEquivField.injective
      apply Subtype.ext
      rw [AlgEquiv.apply_symm_apply, hind.aevalEquivField_algebraMap_apply_coe, hz]
    change IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin d) Kb)) hσ0
      (hind.aevalEquivField.symm z) = σ0 p
    rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hσ0ne : σ0 δ ≠ 0 := fun h0 => hδ0 (hσ0 (by rw [h0, map_zero]))
  letI : Algebra F (FractionRing S) := σ.toRingHom.toAlgebra
  have hσalg : ∀ z : F, algebraMap F (FractionRing S) z = σ z := fun _ => rfl
  set tL := algebraMap S (FractionRing S) ts with htL
  set yF : Fin d → F := fun k => ⟨y k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ with hyF
  have hyFval : ∀ p : MvPolynomial (Fin d) Kb,
      ((aeval (R := Kb) yF p : F) : ZilberPinkLowDim.Sec5.funField V) = aeval y p := fun p => by
    exact MvPolynomial.comp_aeval_apply (f := yF) (IntermediateField.val F) p
  have hroot : Polynomial.aeval tL μ = 0 := by
    have h1 : σ0 δ * Polynomial.aeval tL μ =
        algebraMap S (FractionRing S) (aeval (fun o => Option.elim o ts ys) P) := by
      rw [aeval_range, Finset.mul_sum, hP, aeval_sum_tpow, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2 : σ (aeval yF δ * μ.coeff m) = σ0 (pμ m) := by
        apply hσpoly
        rw [IntermediateField.coe_mul, hyFval, hpμ m hm]
      rw [map_mul] at h2
      have h3 : σ (aeval yF δ) = σ0 δ := hσpoly _ _ (hyFval δ)
      rw [h3] at h2
      rw [hσalg, ← mul_assoc, h2]
      simp only [Option.elim, σ0, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_mul,
        map_pow, htL]
      ring
    rw [hPS, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hσ0ne
  let pb := IntermediateField.adjoin.powerBasis hθint
  have hmin : minpoly F pb.gen = μ := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  let Θ0 : IntermediateField.adjoin F {θ} →ₐ[F] FractionRing S :=
    pb.lift tL (by rw [hmin]; exact hroot)
  let eK : IntermediateField.adjoin F {θ} ≃ₐ[F] ZilberPinkLowDim.Sec5.funField V :=
    (IntermediateField.equivOfEq hθtop).trans IntermediateField.topEquiv
  let Θ : ZilberPinkLowDim.Sec5.funField V →+* FractionRing S :=
    Θ0.toRingHom.comp eK.symm.toRingEquiv.toRingHom
  have hΘF : ∀ z : F, Θ (algebraMap F _ z) = σ z := by
    intro z
    change Θ0 (eK.symm (algebraMap F _ z)) = σ z
    rw [AlgEquiv.commutes, AlgHom.commutes]
    rfl
  have hΘθ : Θ θ = tL := by
    have h1 : eK.symm θ = pb.gen := by
      apply eK.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change Θ0 (eK.symm θ) = tL
    rw [h1, PowerBasis.lift_gen]
  have hΘKb : ∀ a : Kb, Θ (algebraMap Kb _ a) = algebraMap Kb (FractionRing S) a := by
    intro a
    rw [IsScalarTower.algebraMap_apply Kb F, hΘF, AlgHom.commutes]
  have hΘy : ∀ k, Θ (y k) = algebraMap S (FractionRing S) (ys k) := by
    intro k
    have h1 : y k = algebraMap F _ (yF k) := rfl
    rw [h1, hΘF, hσpoly (yF k) (X k) (by rw [aeval_X])]
    simp [σ0]
  have hLS : ∀ a : Kb, algebraMap S (FractionRing S) (algebraMap Kb S a) =
      algebraMap Kb (FractionRing S) a := fun a => (IsScalarTower.algebraMap_apply _ _ _ a).symm
  have hΘΦ : ∀ h : MvPolynomial (Option (Fin d)) Kb,
      Θ (Φ h) = algebraMap S (FractionRing S) (aeval (fun o => Option.elim o ts ys) h) := by
    intro h
    rw [hΦ, ringHom_aeval Θ hΘKb, ringHom_aeval (algebraMap S (FractionRing S)) hLS]
    congr 2
    funext o
    cases o with
    | none => exact hΘθ
    | some k => exact hΘy k
  have hΘc : ∀ j, Θ (c j) = algebraMap S (FractionRing S)
      (aeval (fun o => Option.elim o ts ys) (R j) * ws) := by
    intro j
    have h1 := congrArg Θ (hΦR j)
    rw [map_mul, hΘΦ, hΘΦ] at h1
    rw [map_mul, h1, mul_assoc, ← map_mul, hDw, map_one, mul_one]
  have hfK : aeval c f = 0 := by
    rw [← hcq]; exact (toFun_eq_zero_iff' V f).mpr hf
  apply hSL
  rw [map_zero, ringHom_aeval (algebraMap S (FractionRing S)) hLS]
  have h1 := congrArg Θ hfK
  rw [ringHom_aeval Θ hΘKb, map_zero] at h1
  simpa only [hΘc] using h1

end ZilberPinkCurves.LogChart
