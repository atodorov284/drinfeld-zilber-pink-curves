module

public import DrinfeldZilberPinkCurves.Infra.HasseVarVand

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `vand` (Vandermonde/Cramer step of `lem:hassevar`)
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Draft
  ZilberPink.Infra.FFHeight TauCeti IntermediateField Module

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

set_option maxHeartbeats 3200000 in
/-- Vandermonde/Cramer step (trace form of a monomial basis of `K(w)`). -/
theorem vand (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K]
    (S : Finset (ValuationSubring K)) (D0 t : ℕ) :
    ∃ A : ℝ, ∀ wv : Fin t → Kb, (∀ l, wv l ∈ Ksep K) → fullDeg K wv ≤ D0 →
      ∀ z ∈ okSAdj K S wv,
        ∃ (n : ℕ) (b : Fin n → K) (ω : Fin n → Kb) (T : Finset (Place Fq K)),
          n ≤ D0 ∧ (∀ i, ω i ∈ Ksep K) ∧
          (∀ i, ∃ s : Multiset (Fin t), Multiset.card s ≤ t * D0 ∧ ω i = (s.map wv).prod) ∧
          z = ∑ i, (b i : Kb) * ω i ∧
          ∑ i, ratFuncAbsLogHeight Fq Kb (b i : Kb) ≤
            (D0 : ℝ) ^ 3 * ratFuncAbsLogHeight Fq Kb z +
              A * (1 + ∑ l, ratFuncAbsLogHeight Fq Kb (wv l)) ∧
          (∀ P ∉ T, ∀ i, 0 ≤ P.ord (b i)) ∧
          ∑ P ∈ T, (P.degree : ℝ) ≤ A * (1 + ∑ l, ratFuncAbsLogHeight Fq Kb (wv l)) := by
  classical
  have hTSfin : {P : Place Fq K | P.integers ∈ S}.Finite :=
    S.finite_toSet.preimage Place.integers_injective.injOn
  set TS : Finset (Place Fq K) := hTSfin.toFinset with hTS
  set CS : ℝ := ∑ P ∈ TS, (P.degree : ℝ) with hCS
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun P _ => Nat.cast_nonneg _
  set c1 : ℝ := Module.finrank (RatFunc Fq) K / Real.log (Fintype.card Fq) with hc1
  have hc10 : 0 ≤ c1 := by
    have : (0 : ℝ) ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
    positivity
  set A1 : ℝ := 2 * (D0 : ℝ) ^ 4 * D0.factorial * (1 + D0) + (D0 : ℝ) ^ 4 with hA1
  set A2 : ℝ := CS + c1 * (2 * D0.factorial * (D0 : ℝ) ^ 3 + (D0 + 1) * (2 ^ D0 * D0)) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  refine ⟨A1 + A2, fun wv hw hdeg z hz => ?_⟩
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  have hint : ∀ l, IsIntegral K (wv l) := fun l =>
    (Algebra.IsAlgebraic.isAlgebraic (wv l)).isIntegral
  set L : IntermediateField K Kb := IntermediateField.adjoin K (Set.range wv) with hL
  haveI : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : Algebra.IsSeparable K L :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable K Kb).2 (by
      rintro x ⟨l, rfl⟩; exact (mem_separableClosure_iff).1 (hw l))
  have hdegl : ∀ l, (minpoly K (wv l)).natDegree ≤ D0 := by
    intro l
    have h1 := natDegree_minpoly_le_fullDeg K wv hw l
    have e : minpoly K (⟨wv l, hw l⟩ : Ksep K) = minpoly K (wv l) :=
      (minpoly.algebraMap_eq (A := K) (algebraMap (Ksep K) Kb).injective
        (⟨wv l, hw l⟩ : Ksep K)).symm
    rw [e] at h1
    exact h1.trans hdeg
  obtain ⟨B, hBm⟩ := exists_mono_basis (K := K) (F := Kb) wv D0 hint hdegl
  have hmono_mem : ∀ e : Fin t → ℕ, mono wv e ∈ okSAdj K S wv := fun e =>
    prod_mem fun l _ => pow_mem (Subring.subset_closure (Or.inr ⟨l, rfl⟩)) _
  have hzL : z ∈ L := by
    have hsub : okS K S ∪ Set.range wv ⊆ (L.toSubring : Set Kb) := by
      rintro x (⟨hxK, -⟩ | ⟨l, rfl⟩)
      · exact L.algebraMap_mem (⟨x, hxK⟩ : K)
      · exact IntermediateField.subset_adjoin K _ ⟨l, rfl⟩
    exact (Subring.closure_le.2 hsub) hz
  set z' : L := ⟨z, hzL⟩ with hz'
  set Sw : ℝ := ∑ l, ratFuncAbsLogHeight Fq Kb (wv l) with hSw
  have hSw0 : 0 ≤ Sw :=
    Finset.sum_nonneg fun l _ => absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _
  have hzh : 0 ≤ ratFuncAbsLogHeight Fq Kb z :=
    absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _
  set W : ℝ := D0 * Sw with hW
  have hW0 : 0 ≤ W := by positivity
  have hBW : ∀ i, ratFuncAbsLogHeight Fq Kb (B i : Kb) ≤ W := by
    intro i
    obtain ⟨e, he, hBe⟩ := hBm i
    rw [hBe]
    exact h_mono_le wv e D0 fun l => (he l).le
  have hvh := vand_heights (Fq := Fq) L rfl B W hW0 hBW z'
  have hdh := vand_det_height (Fq := Fq) L rfl B W hW0 hBW
  set d : K := (Algebra.traceMatrix K B).det with hd
  have hd0 : d ≠ 0 := isUnit_iff_ne_zero.1 (Algebra.discr_isUnit_of_basis K B)
  set Td : Finset (Place Fq K) := Tpole K d⁻¹ with hTd
  set Tb : Finset (Place Fq K) := Finset.univ.biUnion fun l : Fin t =>
    (Finset.range (D0 + 1)).biUnion fun k => Tpole K ((minpoly K (wv l)).coeff k) with hTb
  set T : Finset (Place Fq K) := TS ∪ Td ∪ Tb with hT
  have hnle : (finrank K L : ℝ) ≤ D0 := by exact_mod_cast hdeg
  have hfle : ((finrank K L).factorial : ℝ) ≤ D0.factorial := by
    exact_mod_cast Nat.factorial_le hdeg
  refine ⟨finrank K L, fun i => B.repr z' i, fun i => (B i : Kb), T, hdeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨e, he, hBe⟩ := hBm i
    show (B i : Kb) ∈ Ksep K
    rw [hBe]
    exact prod_mem fun l _ => pow_mem (hw l) _
  · intro i
    obtain ⟨e, he, hBe⟩ := hBm i
    obtain ⟨s, hs, hprod⟩ := mono_eq_multiset wv e
    refine ⟨s, ?_, by show (B i : Kb) = _; rw [hBe, hprod]⟩
    rw [hs]
    have := Finset.sum_le_card_nsmul Finset.univ e D0 fun l _ => (he l).le
    simpa [mul_comm] using this
  · calc z = ((∑ i, B.repr z' i • B i : L) : Kb) := by rw [B.sum_repr]
      _ = _ := by
        push_cast
        simp only [Algebra.smul_def]
        try rfl
  · have h1 : ∑ i, ratFuncAbsLogHeight Fq Kb ((B.repr z' i : K) : Kb) =
        ∑ i, hK (Fq := Fq) K (B.repr z' i) := rfl
    rw [h1]
    refine hvh.trans ?_
    set n : ℝ := (finrank K L : ℝ) with hnn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hf0 : 0 ≤ ((finrank K L).factorial : ℝ) := Nat.cast_nonneg _
    have hmono : n * (((finrank K L).factorial : ℝ) * (n * (2 * n * W)) +
        n * (((finrank K L).factorial : ℝ) * (n * (2 * n * W)) +
          n * (ratFuncAbsLogHeight Fq Kb (z' : Kb) + W))) ≤
        D0 * ((D0.factorial : ℝ) * (D0 * (2 * D0 * W)) +
          D0 * ((D0.factorial : ℝ) * (D0 * (2 * D0 * W)) +
            D0 * (ratFuncAbsLogHeight Fq Kb (z' : Kb) + W))) := by
      have hz'h : 0 ≤ ratFuncAbsLogHeight Fq Kb (z' : Kb) + W := by
        have := absLogHeight_nonneg (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) (one_lt_card Fq) (z' : Kb)
        linarith
      gcongr
    refine hmono.trans ?_
    have e1 : ((D0 : ℝ) * ((D0.factorial : ℝ) * (D0 * (2 * D0 * W)) +
          D0 * ((D0.factorial : ℝ) * (D0 * (2 * D0 * W)) +
            D0 * (ratFuncAbsLogHeight Fq Kb (z' : Kb) + W)))) =
        (D0 : ℝ) ^ 3 * ratFuncAbsLogHeight Fq Kb z + A1 * Sw := by
      rw [hA1, hW]; simp only [hz']; ring
    rw [e1]
    nlinarith [mul_nonneg hA10 hSw0, mul_nonneg hA20 hSw0]
  · intro P hP i
    have hPS : P.integers ∉ S := fun h =>
      hP (Finset.mem_union_left _ (Finset.mem_union_left _ (hTSfin.mem_toFinset.2 h)))
    have hbad : ∀ l k, 0 ≤ P.ord ((minpoly K (wv l)).coeff k) := by
      intro l k
      by_contra hlt
      push Not at hlt
      have hk : k ≤ D0 := by
        by_contra hk
        have : (minpoly K (wv l)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdegl l; omega)
        rw [this, Place.ord_zero] at hlt
        exact lt_irrefl _ hlt
      apply hP
      refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨k, ?_, ?_⟩⟩
      · exact Finset.mem_range.2 (by omega)
      · exact (mem_Tpole K).2 hlt
    have hd' : ¬ 0 < P.ord d := by
      intro hpos
      apply hP
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [hTd, mem_Tpole, Place.ord_inv]
      omega
    have hBint : ∀ i, @IsIntegral P.integers L _ _ (algOL P.integers) (B i) := by
      intro i
      obtain ⟨e, he, hBe⟩ := hBm i
      obtain ⟨hyL, hI⟩ := integral_okSAdj S wv hint P hPS hbad (B i : Kb)
        (by rw [hBe]; exact hmono_mem e)
      exact hI
    have hzint : @IsIntegral P.integers L _ _ (algOL P.integers) z' := by
      obtain ⟨hyL, hI⟩ := integral_okSAdj S wv hint P hPS hbad z hz
      exact hI
    exact good_place L B z' P hBint hzint hd' i
  · have hdeg1 : ∑ P ∈ T, (P.degree : ℝ) ≤ ∑ P ∈ TS, (P.degree : ℝ) + ∑ P ∈ Td, (P.degree : ℝ) +
        ∑ P ∈ Tb, (P.degree : ℝ) := by
      refine (sum_union_le' _ _ _ (fun P => Nat.cast_nonneg _)).trans ?_
      have := sum_union_le' TS Td (fun P : Place Fq K => (P.degree : ℝ)) (fun P => Nat.cast_nonneg _)
      linarith
    have hlq : 0 < Real.log (Fintype.card Fq) := Real.log_pos (one_lt_card Fq)
    have hTd1 : ∑ P ∈ Td, (P.degree : ℝ) ≤
        c1 * ((finrank K L).factorial * (finrank K L * (2 * finrank K L * W))) := by
      refine (sum_deg_Tpole (Kb := Kb) K d⁻¹).trans ?_
      have h1 : ratFuncAbsLogHeight Fq Kb ((d⁻¹ : K) : Kb) = hK (Fq := Fq) K d := hK_inv (Fq := Fq) d
      rw [h1, hc1, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdh (Nat.cast_nonneg _)) hlq.le
    have hTb1 : ∑ P ∈ Tb, (P.degree : ℝ) ≤ (D0 + 1) * (c1 * (2 ^ D0 * D0)) * Sw := by
      refine (sum_biUnion_le' _ _ _ (fun P => Nat.cast_nonneg _)).trans ?_
      have hl : ∀ l : Fin t, ∑ a ∈ (Finset.range (D0 + 1)).biUnion
          (fun k => Tpole K ((minpoly K (wv l)).coeff k)), (a.degree : ℝ) ≤
          (D0 + 1) * (c1 * (2 ^ D0 * D0)) * ratFuncAbsLogHeight Fq Kb (wv l) := by
        intro l
        refine (sum_biUnion_le' _ _ _ (fun P => Nat.cast_nonneg _)).trans ?_
        have hk : ∀ k ∈ Finset.range (D0 + 1), ∑ P ∈ Tpole K ((minpoly K (wv l)).coeff k),
            (P.degree : ℝ) ≤ c1 * (2 ^ D0 * D0 * ratFuncAbsLogHeight Fq Kb (wv l)) := by
          intro k _
          refine (sum_deg_Tpole (Kb := Kb) K _).trans ?_
          have h2 := h_minpoly_coeff K D0 (wv l) (hdegl l) k
          rw [hc1, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hlq.le
        have := sum_le_const (Finset.range (D0 + 1)) _ _ hk
        rw [Finset.card_range] at this
        push_cast at this
        linarith
      rw [hSw, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => hl l
    have hTdb : c1 * ((finrank K L).factorial * (finrank K L * (2 * finrank K L * W))) ≤
        c1 * (2 * D0.factorial * (D0 : ℝ) ^ 3 * Sw) := by
      refine mul_le_mul_of_nonneg_left ?_ hc10
      have hn0 : (0 : ℝ) ≤ finrank K L := Nat.cast_nonneg _
      have hf0 : (0 : ℝ) ≤ (finrank K L).factorial := Nat.cast_nonneg _
      have : ((finrank K L).factorial : ℝ) * (finrank K L * (2 * finrank K L * W)) ≤
          D0.factorial * (D0 * (2 * D0 * W)) := by gcongr
      refine this.trans (le_of_eq ?_)
      rw [hW]; ring
    have hX : 0 ≤ c1 * (2 * D0.factorial * (D0 : ℝ) ^ 3 + (D0 + 1) * (2 ^ D0 * D0)) := by positivity
    have hfin : c1 * (2 * D0.factorial * (D0 : ℝ) ^ 3 * Sw) + (D0 + 1) * (c1 * (2 ^ D0 * D0)) * Sw ≤
        (c1 * (2 * D0.factorial * (D0 : ℝ) ^ 3 + (D0 + 1) * (2 ^ D0 * D0))) * Sw := by
      apply le_of_eq; ring
    have hCSeq : ∑ P ∈ TS, (P.degree : ℝ) = CS := rfl
    have hXA : c1 * (2 * D0.factorial * (D0 : ℝ) ^ 3 + (D0 + 1) * (2 ^ D0 * D0)) ≤ A2 := by
      rw [hA2]; linarith
    nlinarith [mul_nonneg hA10 hSw0, mul_le_mul_of_nonneg_right hXA hSw0]

end

end ZilberPinkCurves.HasseVar
