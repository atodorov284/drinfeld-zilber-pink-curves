module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Infra.GenDegBezout
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Many points in the fibres over a ball bound the degree (leaf P-POS, step 4)

`le_genDeg_of_ball_fibres_proof`: let `X ⊆ k̄^N` be irreducible of dimension `#ι` and
`f : ι → k̄[y]`. If over every point of a ball of positive radius in `K^ι` (`K ⊇ k̄` a nontrivially
normed field) the fibre of `f` on `X(K)` contains at least `M` points, then `M ≤ [k̄(X) : k̄(f)]`.

Route (differs from the manuscript, which uses that generic fibres have `[k̄(X):k̄(f)]_sep`
points; MANUSCRIPT_ISSUES row P-POS-1). Non-dominant case: a nonzero relation `P(f) = 0` holds on
`X`, and some `ξ` in the ball has `P(ξ) ≠ 0`, so its fibre is empty. Dominant case: let
`R_0 = k̄[f] ⊆ k̄(X)` (a polynomial ring, hence integrally closed) with fraction field `k̄(f)`.
Choose `a ∈ R_0 ∖ 0` with every `a y_i` integral over `R_0`. Pick `ξ` in the ball with
`a(ξ) ≠ 0` (Combinatorial Nullstellensatz), then `c ∈ k̄^N` separating the finitely many points of
the fibre. `v = a ∑ c_i y_i` is integral over `R_0`, and its minimal polynomial over `R_0` is monic
of degree `≤ [k̄(X):k̄(f)]` (Gauss). Specialising its coefficients at `ξ` gives a monic polynomial
over `K` vanishing at the distinct values `a(ξ) ∑ c_i x_i` of the fibre points.
-/

namespace ZilberPinkCurves.FibreDegree

open MvPolynomial

noncomputable section

/-- A nonzero polynomial does not vanish on a product of infinite sets. -/
theorem exists_eval_ne_zero {K : Type*} [Field K] {σ : Type*} [Finite σ] (P : MvPolynomial σ K)
    (hP : P ≠ 0) (T : σ → Set K) (hT : ∀ i, (T i).Infinite) :
    ∃ z : σ → K, (∀ i, z i ∈ T i) ∧ eval z P ≠ 0 := by
  classical
  choose F hFT hFc using fun i => (hT i).exists_subset_card_eq (P.degreeOf i + 1)
  by_contra hcon
  push Not at hcon
  exact hP (eq_zero_of_eval_zero_at_prod_finset P F (fun i => by rw [hFc i]; omega)
    fun x hx => hcon x fun i => hFT i (hx i))

/-- A closed ball of positive radius in a nontrivially normed field is infinite. -/
theorem closedBall_infinite {K : Type*} [NontriviallyNormedField K] (a : K) {r : ℝ} (hr : 0 < r) :
    (Metric.closedBall a r).Infinite :=
  infinite_of_mem_nhds a (Metric.closedBall_mem_nhds a hr)

/-- Some `c ∈ k^N` gives a linear form `x ↦ ∑ c_i x_i` injective on a given finite set of `K^N`
(`k` infinite). -/
theorem exists_separating {k K : Type*} [Field k] [Infinite k] [Field K] [Algebra k K] {N : ℕ}
    (S : Finset (Fin N → K)) :
    ∃ c : Fin N → k, Set.InjOn (fun x : Fin N → K => ∑ i, algebraMap k K (c i) * x i) (S : Set (Fin N → K)) := by
  classical
  set lin : (Fin N → K) → MvPolynomial (Fin N) K := fun w => ∑ i, C (w i) * X i
  have hlin : ∀ w z, eval z (lin w) = ∑ i, w i * z i := fun w z => by simp [lin]
  have hlin0 : ∀ w, w ≠ 0 → lin w ≠ 0 := by
    intro w hw h
    apply hw
    funext i
    have := congrArg (fun q : MvPolynomial (Fin N) K => q.coeff (Finsupp.single i 1)) h
    simpa [lin, coeff_sum, coeff_C_mul, coeff_X', Finsupp.single_eq_single_iff] using this
  set P := ∏ p ∈ S.offDiag, lin (p.1 - p.2)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => hlin0 _ (sub_ne_zero.2
    (Finset.mem_offDiag.1 hp).2.2)
  have hinf : (Set.range (algebraMap k K)).Infinite :=
    Set.infinite_range_of_injective (algebraMap k K).injective
  obtain ⟨z, hz, hne⟩ := exists_eval_ne_zero P hP (fun _ => Set.range (algebraMap k K))
    fun _ => hinf
  choose c hc using hz
  refine ⟨c, fun x hx y hy hxy => ?_⟩
  by_contra hne'
  apply hne
  rw [map_prod]
  refine Finset.prod_eq_zero (i := (x, y)) (Finset.mem_offDiag.2 ⟨hx, hy, hne'⟩) ?_
  rw [hlin]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have e : ∀ w : Fin N → K, ∑ i, w i * z i = ∑ i, algebraMap k K (c i) * w i := fun w =>
    Finset.sum_congr rfl fun i _ => by rw [← hc i, mul_comm]
  rw [e, e]
  exact sub_eq_zero.2 hxy

section Main

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.GenDegBezout

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb]

/-- `toFun` is evaluation at the coordinate functions. -/
theorem toFun_eq_aeval {N : ℕ} (X : Set (Fin N → Kb)) (q : MvPolynomial (Fin N) Kb) :
    toFun X q = aeval (fun i => toFun X (MvPolynomial.X i)) q := by
  have hφ : aeval (fun i => toFun X (MvPolynomial.X i)) =
      (IsScalarTower.toAlgHom Kb (coordRing X) (funField X)).comp
        (Ideal.Quotient.mkₐ Kb (vanishingIdeal Kb X)) := MvPolynomial.algHom_ext fun i => by
    rw [aeval_X]; rfl
  rw [hφ]
  rfl

/-- A polynomial vanishing in `k̄(X)` vanishes at every point of `X(K)`. -/
theorem aeval_eq_zero_of_toFun {N : ℕ} (X : Set (Fin N → Kb)) (q : MvPolynomial (Fin N) Kb)
    (hq : toFun X q = 0) {Ki : Type*} [NormedField Ki] [Algebra Kb Ki] (x : Fin N → Ki)
    (hx : x ∈ ptsOver Ki X) : aeval x q = 0 := by
  have h1 : Ideal.Quotient.mk (vanishingIdeal Kb X) q = 0 :=
    IsLocalization.injective (M := nonZeroDivisors (coordRing X)) (funField X) le_rfl
      (hq.trans (map_zero _).symm)
  have hmem : q ∈ vanishingIdeal Kb X := Ideal.Quotient.eq_zero_iff_mem.1 h1
  have h2 := (MvPolynomial.mem_zeroLocus_iff.1 hx) _
    (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap Kb Ki)) hmem)
  rwa [MvPolynomial.aeval_map_algebraMap] at h2

/-- If `#ι = dim X` functions `f_i` are algebraically independent in `k̄(X)`, then `k̄(X)` is finite
over `k̄(f)` (adapted from `ZilberPinkLowDim.Sec5PosN1.genDeg_projP_pos`). -/
theorem finiteDimensional_of_algIndep {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X) (f : ι → MvPolynomial (Fin N) Kb)
    [Fact (vanishingIdeal Kb X).IsPrime]
    (hind : AlgebraicIndependent Kb (fun k => toFun X (f k))) :
    FiniteDimensional (Lg X f) (funField X) := by
  classical
  set c : Fin N → funField X := fun i => toFun X (MvPolynomial.X i) with hcdef
  set L := Lg X f with hLdef
  have hfin : Algebra.trdeg Kb (coordRing X) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing X)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing X) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing X) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing X) e).2 hcard
  have hv : vdim X = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  have htrK : Algebra.trdeg Kb (funField X) = (vdim X : Cardinal) := by
    have h := trdeg_add_eq (R := Kb) (S := coordRing X) (A := funField X)
    have : Algebra.IsAlgebraic (coordRing X) (funField X) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (coordRing X))
    rw [trdeg_eq_zero (R := coordRing X) (A := funField X), add_zero] at h
    rw [← h, hcard, hv]
  have hbasis : IsTranscendenceBasis Kb (fun k => toFun X (f k)) := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [htrK, Cardinal.mk_fintype, hι]
    simp
  have halg := hbasis.isAlgebraic
  have hle : Algebra.adjoin Kb (Set.range fun k => toFun X (f k)) ≤ L.toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin _ _
  have hint : ∀ z : funField X, IsIntegral L z := fun z =>
    ((halg.isAlgebraic z).tower_top_of_subalgebra_le hle).isIntegral
  have htop : IntermediateField.adjoin L (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := coordRing X) z
    have hmem : ∀ q : MvPolynomial (Fin N) Kb,
        toFun X q ∈ IntermediateField.adjoin L (Set.range c) := by
      intro q
      rw [toFun_eq_aeval]
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C, IsScalarTower.algebraMap_apply Kb L (funField X)]
        exact IntermediateField.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, aeval_X]
        exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem qa) (hmem qb)
  have : FiniteDimensional L (IntermediateField.adjoin L (Set.range c)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => hint z
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := L) (E := funField X)).toLinearEquiv.finiteDimensional

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Step 4 of `prop:pos`.** Many points in every fibre over a ball bound `[k̄(X) : k̄(f)]`. -/
theorem le_genDeg_of_ball_fibres_proof {N : ℕ} (X : Set (Fin N → Kb))
    (hX : WeakZilberPink.IsIrred X) {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (f : ι → MvPolynomial (Fin N) Kb) {Ki : Type*} [NontriviallyNormedField Ki] [Algebra Kb Ki]
    (M : ℝ) (ξ₀ : ι → Ki) (r : ℝ) (hr : 0 < r)
    (h : ∀ ξ : ι → Ki, (∀ k, ‖ξ k - ξ₀ k‖ ≤ r) →
      ∃ S : Finset (Fin N → Ki), (∀ x ∈ S, x ∈ ptsOver Ki X ∧
        ∀ k, MvPolynomial.eval₂ (algebraMap Kb Ki) x (f k) = ξ k) ∧ M ≤ S.card) :
    M ≤ genDeg X f := by
  classical
  haveI : Fact (vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  set τ : MvPolynomial (Fin N) Kb →ₐ[Kb] funField X :=
    aeval (fun i => toFun X (MvPolynomial.X i)) with hτdef
  have hτ : ∀ q, toFun X q = τ q := toFun_eq_aeval X
  set y : ι → funField X := fun k => toFun X (f k) with hy
  have hball : ∀ P : MvPolynomial ι Kb, P ≠ 0 →
      ∃ ξ : ι → Ki, (∀ k, ‖ξ k - ξ₀ k‖ ≤ r) ∧ aeval ξ P ≠ 0 := by
    intro P hP
    obtain ⟨ξ, hξ, hne⟩ := exists_eval_ne_zero (MvPolynomial.map (algebraMap Kb Ki) P)
      (by
        have := (MvPolynomial.map_injective _ (algebraMap Kb Ki).injective).ne_iff.2 hP
        rwa [map_zero] at this)
      (fun k => Metric.closedBall (ξ₀ k) r) (fun k => closedBall_infinite _ hr)
    refine ⟨ξ, fun k => by simpa [dist_eq_norm] using hξ k, ?_⟩
    rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hne
  have htrans : ∀ (q : MvPolynomial ι Kb) (ξ : ι → Ki) (x : Fin N → Ki),
      (∀ k, MvPolynomial.eval₂ (algebraMap Kb Ki) x (f k) = ξ k) →
        aeval x (bind₁ f q) = aeval ξ q := by
    intro q ξ x hx
    have e1 : (fun k => aeval x (f k)) = ξ := funext fun k => by rw [MvPolynomial.aeval_def, hx k]
    rw [MvPolynomial.aeval_bind₁, e1]
  have hbind : ∀ q : MvPolynomial ι Kb, τ (bind₁ f q) = aeval y q := by
    intro q
    have e1 : (fun k => τ (f k)) = y := funext fun k => (hτ (f k)).symm
    rw [MvPolynomial.aeval_bind₁, e1]
  by_cases hind : AlgebraicIndependent Kb y
  swap
  · obtain ⟨P, hPy, hP0⟩ : ∃ P, aeval y P = 0 ∧ P ≠ 0 := by
      rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hind
      push Not at hind
      exact hind
    obtain ⟨ξ, hξ, hne⟩ := hball P hP0
    obtain ⟨S, hS, hM⟩ := h ξ hξ
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      apply hne
      rw [← htrans P ξ x (hS x hx).2]
      exact aeval_eq_zero_of_toFun X _ (by rw [hτ, hbind, hPy]) x (hS x hx).1
    rw [hS0, Finset.card_empty, Nat.cast_zero] at hM
    exact hM.trans (Nat.cast_nonneg _)
  · have := finiteDimensional_of_algIndep X hX hι f hind
    have hD : genDeg X f = Module.finrank (Lg X f) (funField X) := by
      unfold genDeg
      rw [dif_pos hX.2]
    set R0 := Algebra.adjoin Kb (Set.range y)
    let e : MvPolynomial ι Kb ≃ₐ[Kb] R0 := hind.aevalEquiv
    have he : ∀ q, ((e q : R0) : funField X) = aeval y q := fun q => rfl
    haveI : IsIntegrallyClosed R0 := IsIntegrallyClosed.of_equiv e.toRingEquiv
    haveI : Algebra.IsAlgebraic R0 (funField X) :=
      Algebra.IsAlgebraic.trans R0 (Lg X f) (funField X)
    obtain ⟨a, ha0, hai⟩ := Algebra.IsAlgebraic.exists_integral_multiples R0
      (Finset.univ.image fun i : Fin N => toFun X (MvPolynomial.X i))
    set g : MvPolynomial ι Kb := e.symm a
    have hg0 : g ≠ 0 := fun h0 => ha0 (by rw [← e.apply_symm_apply a]; simp [g] at h0; simp [h0])
    obtain ⟨ξ, hξ, hgξ⟩ := hball g hg0
    obtain ⟨S, hS, hM⟩ := h ξ hξ
    obtain ⟨c, hc⟩ := exists_separating (k := Kb) S
    set u : funField X := ∑ i, algebraMap Kb (funField X) (c i) * toFun X (MvPolynomial.X i)
    set v : funField X := (a : funField X) * u
    have hv : IsIntegral R0 v := by
      have hv' : v = ∑ i, c i • (a • toFun X (MvPolynomial.X i)) := by
        simp only [v, u, Finset.mul_sum, Algebra.smul_def]
        exact Finset.sum_congr rfl fun i _ => by
          rw [show (algebraMap R0 (funField X)) a = (a : funField X) from rfl]; ring
      rw [hv']
      exact IsIntegral.sum _ fun i _ =>
        (hai _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).smul (c i)
    set p := minpoly R0 v
    have hpm : p.Monic := minpoly.monic hv
    have hpdeg : p.natDegree ≤ genDeg X f := by
      have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (Lg X f) hv
      haveI : Module.Free (Lg X f) (funField X) := Module.Free.of_divisionRing _ _
      have h2 : (minpoly (Lg X f) v).natDegree ≤ Module.finrank (Lg X f) (funField X) :=
        minpoly.natDegree_le v
      rw [h1, hpm.natDegree_map] at h2
      rw [hD]
      exact h2
    let ψ : R0 →+* Ki := (aeval ξ : MvPolynomial ι Kb →ₐ[Kb] Ki).toRingHom.comp
      e.symm.toRingEquiv.toRingHom
    have hψ : ∀ s : R0, ψ s = aeval ξ (e.symm s) := fun s => rfl
    set Q := p.map ψ
    have hQm : Q.Monic := hpm.map ψ
    have hQdeg : Q.natDegree = p.natDegree := hpm.natDegree_map ψ
    set lin : (Fin N → Ki) → Ki := fun x => ∑ i, algebraMap Kb Ki (c i) * x i
    have hroot : ∀ x ∈ S, Q.eval (aeval ξ g * lin x) = 0 := by
      intro x hx
      set Φ : MvPolynomial (Fin N) Kb := ∑ k ∈ Finset.range (p.natDegree + 1),
        bind₁ f (e.symm (p.coeff k)) *
          (bind₁ f g * ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) ^ k
      have hΦ : toFun X Φ = 0 := by
        have h0 : Polynomial.aeval v p = 0 := minpoly.aeval R0 v
        rw [Polynomial.aeval_eq_sum_range] at h0
        rw [hτ, ← h0]
        simp only [Φ, map_sum, map_mul, map_pow, hbind]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply, Subalgebra.smul_def,
          smul_eq_mul]
        congr 2
        have hC : ∀ b : Kb, τ (MvPolynomial.C b) = algebraMap Kb (funField X) b := fun b => by
          simp [hτdef]
        have hX' : ∀ i, τ (MvPolynomial.X i) = toFun X (MvPolynomial.X i) := fun i => by
          simp [hτdef]
        simp only [v, u, map_sum, map_mul, hC, hX', g]
      have hx0 := aeval_eq_zero_of_toFun X Φ hΦ x (hS x hx).1
      rw [Polynomial.eval_eq_sum_range, hQdeg, ← hx0]
      simp only [Φ, map_sum, map_mul, map_pow, htrans _ ξ x (hS x hx).2, Q,
        Polynomial.coeff_map, hψ]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      simp [lin, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]
    have hQ0 : Q ≠ 0 := hQm.ne_zero
    have hcard : S.card ≤ Q.natDegree := by
      refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
      refine Finset.card_le_card_of_injOn (fun x => aeval ξ g * lin x) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hQ0).2 (hroot x hx)
      · intro x hx x' hx' hxx
        exact hc hx hx' (mul_left_cancel₀ hgξ hxx)
    calc M ≤ S.card := hM
      _ ≤ (genDeg X f : ℝ) := by exact_mod_cast hcard.trans (hQdeg ▸ hpdeg)

end Main

end

end ZilberPinkCurves.FibreDegree
