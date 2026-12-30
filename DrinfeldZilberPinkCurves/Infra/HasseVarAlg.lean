module

public import DrinfeldZilberPinkCurves.Infra.HasseVarHeights
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Absolute

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Heights of coefficients of minimal polynomials (for `lem:hassevar`)

`h_minpoly_coeff`: for `w ∈ k̄` with `[K(w) : K] ≤ D₀`, every coefficient of `minpoly K w` has
height at most `2^{D₀} D₀ h(w)` (Vieta: elementary symmetric functions of the conjugates, which all
have the height of `w`).
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open ZilberPink.Infra.FFHeight TauCeti IntermediateField Module

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

theorem h_multiset_sum_le (s : Multiset Kb) :
    ratFuncAbsLogHeight Fq Kb s.sum ≤ (s.map (ratFuncAbsLogHeight Fq Kb)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (absLogHeight_add_le _ _ _ _ _).trans (by linarith)

theorem h_multiset_prod_le (s : Multiset Kb) :
    ratFuncAbsLogHeight Fq Kb s.prod ≤ (s.map (ratFuncAbsLogHeight Fq Kb)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (absLogHeight_mul_le _ _ _ _ _).trans (by linarith)

/-- Conjugates have the same height. -/
theorem h_conj (K : IntermediateField (RatFunc Fq) Kb) (w r : Kb)
    (hr : Polynomial.aeval r (minpoly K w) = 0) :
    ratFuncAbsLogHeight Fq Kb r = ratFuncAbsLogHeight Fq Kb w := by
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  haveI : IsAlgClosure K Kb := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Kb := IsAlgClosure.normal K Kb
  have hw : IsAlgebraic K w := Algebra.IsAlgebraic.isAlgebraic w
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hw hr
  rw [← hσ]
  exact absLogHeight_algEquiv _ _ _ (σ.restrictScalars (RatFunc Fq)) w

theorem h_minpoly_coeff (K : IntermediateField (RatFunc Fq) Kb) (D0 : ℕ) (w : Kb)
    (hdeg : (minpoly K w).natDegree ≤ D0) (k : ℕ) :
    ratFuncAbsLogHeight Fq Kb (((minpoly K w).coeff k : K) : Kb) ≤
      (2 ^ D0 * D0 : ℝ) * ratFuncAbsLogHeight Fq Kb w := by
  classical
  set f := minpoly K w with hf
  have hw : IsIntegral K w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  set p : Polynomial Kb := f.map (algebraMap K Kb) with hp
  have hmonic : p.Monic := (minpoly.monic hw).map _
  have hnat : p.natDegree = f.natDegree := (minpoly.monic hw).natDegree_map _
  have hh0 : 0 ≤ ratFuncAbsLogHeight Fq Kb w := absLogHeight_nonneg _ _ _ _
  by_cases hk : k ≤ f.natDegree
  · have hco : p.coeff k = ((f.coeff k : K) : Kb) := by rw [hp, Polynomial.coeff_map]; rfl
    have hV := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p) (k := k)
      (by rw [hnat]; exact hk)
    rw [hmonic.leadingCoeff, one_mul, hco, hnat] at hV
    rw [hV]
    set j := f.natDegree - k with hj
    have hroots : ∀ r ∈ p.roots, ratFuncAbsLogHeight Fq Kb r = ratFuncAbsLogHeight Fq Kb w := by
      intro r hr
      apply h_conj K w r
      have := (Polynomial.mem_roots (hmonic.ne_zero)).1 hr
      simpa [hp, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] using this
    have hneg : ratFuncAbsLogHeight Fq Kb ((-1 : Kb) ^ j) = 0 := by
      have := absLogHeight_pow (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) (one_lt_card Fq)
        (-1 : Kb) j
      rw [absLogHeight_neg, absLogHeight_one] at this
      simpa using this
    have hmul := absLogHeight_mul_le (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ)
      (one_lt_card Fq) ((-1 : Kb) ^ j) (p.roots.esymm j)
    suffices hes : ratFuncAbsLogHeight Fq Kb (p.roots.esymm j) ≤
        (2 ^ D0 * D0 : ℝ) * ratFuncAbsLogHeight Fq Kb w by
      change ratFuncAbsLogHeight Fq Kb (((-1 : Kb) ^ j) * p.roots.esymm j) ≤ _
      change ratFuncAbsLogHeight Fq Kb (((-1 : Kb) ^ j) * p.roots.esymm j) ≤
        ratFuncAbsLogHeight Fq Kb ((-1 : Kb) ^ j) + ratFuncAbsLogHeight Fq Kb (p.roots.esymm j) at hmul
      linarith
    unfold Multiset.esymm
    refine (h_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have hterm : ∀ t ∈ p.roots.powersetCard j,
        (ratFuncAbsLogHeight Fq Kb ∘ Multiset.prod) t ≤ j * ratFuncAbsLogHeight Fq Kb w := by
      intro t ht
      have htle : t ≤ p.roots := Multiset.mem_powersetCard.1 ht |>.1
      have hct : Multiset.card t = j := (Multiset.mem_powersetCard.1 ht).2
      refine (h_multiset_prod_le t).trans ?_
      have : (t.map (ratFuncAbsLogHeight Fq Kb)).sum ≤ Multiset.card t • ratFuncAbsLogHeight Fq Kb w := by
        have h := Multiset.sum_le_card_nsmul (t.map (ratFuncAbsLogHeight Fq Kb))
          (ratFuncAbsLogHeight Fq Kb w) fun x hx => by
            obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
            exact (hroots r (Multiset.mem_of_le htle hr)).le
        rwa [Multiset.card_map] at h
      rw [hct, nsmul_eq_mul] at this
      exact this
    refine (Multiset.sum_le_card_nsmul _ (j * ratFuncAbsLogHeight Fq Kb w) ?_).trans ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      exact hterm t ht
    · rw [Multiset.card_map, Multiset.card_powersetCard, nsmul_eq_mul]
      have hcard : Multiset.card p.roots ≤ f.natDegree := by
        rw [← hnat]; exact Polynomial.card_roots' p
      have h1 : ((Multiset.card p.roots).choose j : ℝ) ≤ 2 ^ D0 := by
        have : (Multiset.card p.roots).choose j ≤ 2 ^ Multiset.card p.roots := Nat.choose_le_two_pow _ _
        have h2 : (2 : ℝ) ^ Multiset.card p.roots ≤ 2 ^ D0 :=
          pow_le_pow_right₀ (by norm_num) (hcard.trans hdeg)
        exact (by exact_mod_cast this : ((Multiset.card p.roots).choose j : ℝ) ≤ 2 ^ Multiset.card p.roots).trans h2
      have h3 : (j : ℝ) ≤ D0 := by
        have : j ≤ f.natDegree := by omega
        exact_mod_cast this.trans hdeg
      calc ((Multiset.card p.roots).choose j : ℝ) * (j * ratFuncAbsLogHeight Fq Kb w)
          ≤ 2 ^ D0 * (D0 * ratFuncAbsLogHeight Fq Kb w) := by
            apply mul_le_mul h1 (mul_le_mul_of_nonneg_right h3 hh0) (by positivity) (by positivity)
        _ = _ := by ring
  · have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this]
    simp only [ZeroMemClass.coe_zero, absLogHeight_zero]
    positivity

end

end ZilberPinkCurves.HasseVar
