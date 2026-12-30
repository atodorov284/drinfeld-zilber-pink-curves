module

public import DrinfeldZilberPinkCurves.Infra.HasseVarAlg
public import DrinfeldZilberPinkCurves.Infra.HasseVarVec
public import DrinfeldZilberPinkCurves.Infra.HasseVarImpl
public import DrinfeldZilberPinkCurves.Infra.HasseVarInt
public import DrinfeldZilberPinkCurves.Infra.HasseVarBasis
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight
public import DrinfeldZilberPinkCurves.Defs
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Vandermonde/Cramer step of `lem:hassevar` (trace form of a monomial basis)

Parts: heights of traces, determinants and adjugates of matrices over `K`.
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Draft
  ZilberPink.Infra.FFHeight TauCeti IntermediateField Module

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]
variable (K : IntermediateField (RatFunc Fq) Kb)

section Heights

variable (Fq) in
/-- Height of an element of `K`. -/
def hK (x : K) : ℝ := ratFuncAbsLogHeight Fq Kb (x : Kb)

variable {K}

theorem hK_nonneg (x : K) : 0 ≤ hK (Fq := Fq) K x :=
  absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _

theorem hK_add (x y : K) : hK (Fq := Fq) K (x + y) ≤ hK (Fq := Fq) K x + hK (Fq := Fq) K y := by
  unfold hK; push_cast; exact absLogHeight_add_le _ _ _ _ _

theorem hK_mul (x y : K) : hK (Fq := Fq) K (x * y) ≤ hK (Fq := Fq) K x + hK (Fq := Fq) K y := by
  unfold hK; push_cast; exact absLogHeight_mul_le _ _ _ _ _

theorem hK_neg (x : K) : hK (Fq := Fq) K (-x) = hK (Fq := Fq) K x := by
  unfold hK; push_cast; exact absLogHeight_neg _ _ _ _

theorem hK_inv (x : K) : hK (Fq := Fq) K x⁻¹ = hK (Fq := Fq) K x := by
  unfold hK; push_cast; exact absLogHeight_inv _ _ _ _

theorem hK_zero : hK (Fq := Fq) K (0 : K) = 0 := by unfold hK; simp

theorem hK_one : hK (Fq := Fq) K (1 : K) = 0 := by unfold hK; simp

theorem hK_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    hK (Fq := Fq) K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hK (Fq := Fq) K (f i) := by
  unfold hK; push_cast; exact absLogHeight_sum_le _ _ _ _ _

theorem hK_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    hK (Fq := Fq) K (∏ i ∈ s, f i) ≤ ∑ i ∈ s, hK (Fq := Fq) K (f i) := by
  unfold hK; push_cast; exact absLogHeight_prod_le _ _ _ _ _

/-- Height of a determinant. -/
theorem hK_det {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (g : ℝ) (hg0 : 0 ≤ g)
    (hg : ∀ i j, hK (Fq := Fq) K (N i j) ≤ g) :
    hK (Fq := Fq) K N.det ≤ (n.factorial : ℝ) * (n * g) := by
  rw [Matrix.det_apply]
  refine (hK_sum _ _).trans ?_
  refine (sum_le_const _ _ (n * g) fun σ _ => ?_).trans ?_
  · have hs : ∀ (u : ℤˣ) (x : K), hK (Fq := Fq) K (u • x) = hK (Fq := Fq) K x := by
      intro u x
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp [hK_neg]
    rw [hs]
    refine (hK_prod _ _).trans ?_
    have := sum_le_const (Finset.univ : Finset (Fin n)) (fun i => hK (Fq := Fq) K (N (σ i) i)) g
      (fun i _ => hg _ _)
    simpa using this
  · simp [Fintype.card_perm]

end Heights

section AdjTrace

variable {K}

theorem hK_adj {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (g : ℝ) (hg0 : 0 ≤ g)
    (hg : ∀ i j, hK (Fq := Fq) K (N i j) ≤ g) (i j : Fin n) :
    hK (Fq := Fq) K (N.adjugate i j) ≤ (n.factorial : ℝ) * (n * g) := by
  rw [Matrix.adjugate_apply]
  refine hK_det _ g hg0 fun r c => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [hK_one]; exact hg0
    · rw [hK_zero]; exact hg0
  · exact hg r c

/-- `h(Tr_{L/K} y) ≤ [L : K] h(y)`. -/
theorem hK_trace (L : IntermediateField K Kb) [FiniteDimensional K L] [Algebra.IsSeparable K L] (y : L) :
    hK (Fq := Fq) K (Algebra.trace K L y) ≤ finrank K L * ratFuncAbsLogHeight Fq Kb (y : Kb) := by
  classical
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  have e := trace_eq_sum_embeddings (E := Kb) (K := K) (L := L) (x := y)
  unfold hK
  have e' : ((Algebra.trace K L y : K) : Kb) = ∑ σ : L →ₐ[K] Kb, σ y := e
  rw [e']
  refine (absLogHeight_sum_le _ _ _ _ _).trans ?_
  have hconj : ∀ σ : L →ₐ[K] Kb, ratFuncAbsLogHeight Fq Kb (σ y) = ratFuncAbsLogHeight Fq Kb (y : Kb) := by
    intro σ
    apply h_conj K (y : Kb) (σ y)
    have h1 : minpoly K (y : Kb) = minpoly K y := minpoly.algebraMap_eq (algebraMap L Kb).injective y
    rw [h1]
    have := Polynomial.aeval_algHom_apply σ y (minpoly K y)
    rw [minpoly.aeval, map_zero] at this
    exact this
  simp only [hconj]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _)
  have h2 : Fintype.card (L →ₐ[K] Kb) = finrank K L := by
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed K L Kb,
      Field.finSepDegree_eq_finrank_of_isSeparable]
  rw [h2]

end AdjTrace

section Cramer

variable {K}

theorem rh_mul (x y : Kb) : ratFuncAbsLogHeight Fq Kb (x * y) ≤
    ratFuncAbsLogHeight Fq Kb x + ratFuncAbsLogHeight Fq Kb y := absLogHeight_mul_le _ _ _ _ _

/-- Heights in the Cramer step. -/
theorem vand_heights (L : IntermediateField K Kb) [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {n : ℕ} (hn : finrank K L = n) (B : Module.Basis (Fin n) K L) (W : ℝ) (hW : 0 ≤ W)
    (hB : ∀ i, ratFuncAbsLogHeight Fq Kb (B i : Kb) ≤ W) (z : L) :
    ∑ i, hK (Fq := Fq) K (B.repr z i) ≤
      n * (n.factorial * (n * (2 * n * W)) +
        n * (n.factorial * (n * (2 * n * W)) +
          n * (ratFuncAbsLogHeight Fq Kb (z : Kb) + W))) := by
  classical
  set g : ℝ := 2 * n * W with hg
  have hg0 : 0 ≤ g := by positivity
  set G := Algebra.traceMatrix K B with hG
  have hGb : ∀ i j, hK (Fq := Fq) K (G i j) ≤ g := by
    intro i j
    simp only [hG, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    refine (hK_trace L _).trans ?_
    rw [hn]
    have h1 := rh_mul (Fq := Fq) (B i : Kb) (B j : Kb)
    have : ratFuncAbsLogHeight Fq Kb ((B i * B j : L) : Kb) ≤ W + W := by
      have := hB i; have := hB j
      push_cast
      linarith
    rw [hg]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hd0 : G.det ≠ 0 := by
    have := Algebra.discr_isUnit_of_basis K B
    exact (isUnit_iff_ne_zero.1 this)
  have hdet : hK (Fq := Fq) K G.det ≤ (n.factorial : ℝ) * (n * g) := hK_det G g hg0 hGb
  have hadj : ∀ i j, hK (Fq := Fq) K (G.adjugate i j) ≤ (n.factorial : ℝ) * (n * g) :=
    fun i j => hK_adj G g hg0 hGb i j
  have hτ : ∀ j, hK (Fq := Fq) K (Algebra.trace K L (z * B j)) ≤
      n * (ratFuncAbsLogHeight Fq Kb (z : Kb) + W) := by
    intro j
    refine (hK_trace L _).trans ?_
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have h1 := rh_mul (Fq := Fq) (z : Kb) (B j : Kb)
    have := hB j
    push_cast
    linarith
  have hbi : ∀ i, hK (Fq := Fq) K (B.repr z i) ≤ (n.factorial : ℝ) * (n * g) +
      n * ((n.factorial : ℝ) * (n * g) + n * (ratFuncAbsLogHeight Fq Kb (z : Kb) + W)) := by
    intro i
    have hc := cramer_trace B z i
    have hbz : B.repr z i = G.det⁻¹ * ∑ j, G.adjugate i j * Algebra.trace K L (z * B j) := by
      rw [← hc, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    rw [hbz]
    refine (hK_mul _ _).trans ?_
    rw [hK_inv]
    refine add_le_add hdet ((hK_sum _ _).trans ?_)
    have := sum_le_const (Finset.univ : Finset (Fin n)) (fun j => hK (Fq := Fq) K
        (G.adjugate i j * Algebra.trace K L (z * B j)))
      ((n.factorial : ℝ) * (n * g) + n * (ratFuncAbsLogHeight Fq Kb (z : Kb) + W))
      (fun j _ => (hK_mul _ _).trans (add_le_add (hadj i j) (hτ j)))
    simpa using this
  have := sum_le_const (Finset.univ : Finset (Fin n)) (fun i => hK (Fq := Fq) K (B.repr z i)) _
    (fun i _ => hbi i)
  simpa using this

/-- Height of the discriminant of the basis. -/
theorem vand_det_height (L : IntermediateField K Kb) [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {n : ℕ} (hn : finrank K L = n) (B : Module.Basis (Fin n) K L) (W : ℝ) (hW : 0 ≤ W)
    (hB : ∀ i, ratFuncAbsLogHeight Fq Kb (B i : Kb) ≤ W) :
    hK (Fq := Fq) K (Algebra.traceMatrix K B).det ≤ n.factorial * (n * (2 * n * W)) := by
  classical
  set g : ℝ := 2 * n * W with hg
  have hg0 : 0 ≤ g := by positivity
  have hGb : ∀ i j, hK (Fq := Fq) K (Algebra.traceMatrix K B i j) ≤ g := by
    intro i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    refine (hK_trace L _).trans ?_
    rw [hn]
    have h1 := rh_mul (Fq := Fq) (B i : Kb) (B j : Kb)
    have : ratFuncAbsLogHeight Fq Kb ((B i * B j : L) : Kb) ≤ W + W := by
      have := hB i; have := hB j
      push_cast
      linarith
    rw [hg]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact hK_det _ g hg0 hGb

end Cramer

section Poles

variable [FiniteDimensional (RatFunc Fq) K]

/-- The places where `x` has a pole. -/
def Tpole (x : K) : Finset (Place Fq K) := (Place.finite_setOf_ord_neg (hFK K) x).toFinset

theorem mem_Tpole {x : K} {P : Place Fq K} : P ∈ Tpole K x ↔ P.ord x < 0 := by
  unfold Tpole; simp

theorem sum_deg_Tpole (x : K) :
    ∑ P ∈ Tpole K x, (P.degree : ℝ) ≤
      Module.finrank (RatFunc Fq) K * ratFuncAbsLogHeight Fq Kb (x : Kb) /
        Real.log (Fintype.card Fq) := by
  have hlq : 0 < Real.log (Fintype.card Fq) := Real.log_pos (one_lt_card Fq)
  have hn : (0 : ℝ) < Module.finrank (RatFunc Fq) K := by exact_mod_cast Module.finrank_pos
  by_cases hx : x = 0
  · subst hx
    have : Tpole K (0 : K) = ∅ := by
      ext P; simp [mem_Tpole]
    rw [this]; simp
  · set D := Divisor.poles (hFK K) (Units.mk0 x hx) with hD
    have hsupp : Tpole K x = D.support := by
      ext P
      rw [mem_Tpole, hD, Divisor.mem_support_poles_iff]
      simp
    have h1 : ∑ P ∈ Tpole K x, (P.degree : ℤ) ≤ Divisor.degree D := by
      rw [Divisor.degree_apply, Finsupp.sum, hsupp]
      refine Finset.sum_le_sum fun P hP => ?_
      have : 1 ≤ D.coeff P := by
        have := (Finsupp.mem_support_iff.1 hP)
        have h0 : 0 ≤ D.coeff P := by
          rw [hD, Divisor.coeff_poles]; exact le_sup_right
        have : D.coeff P ≠ 0 := this
        omega
      change (P.degree : ℤ) ≤ D.coeff P * P.degree
      nlinarith [Int.natCast_nonneg P.degree]
    have h2 : ((∑ P ∈ Tpole K x, (P.degree : ℤ) : ℤ) : ℝ) ≤ (Divisor.degree D : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    have h3 := ratFuncAbsLogHeight_eq_poles (Fq := Fq) (Kb := Kb) K hx
    rw [le_div_iff₀ hlq]
    have h4 : Real.log (Fintype.card Fq) * (Divisor.degree D : ℝ) =
        ratFuncAbsLogHeight Fq Kb (x : Kb) * Module.finrank (RatFunc Fq) K := by
      rw [h3]; field_simp; rfl
    nlinarith

end Poles

section Good

variable {K}

theorem good_place [FiniteDimensional (RatFunc Fq) K] (L : IntermediateField K Kb)
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {n : ℕ}
    (B : Module.Basis (Fin n) K L) (z : L) (P : Place Fq K)
    (hBint : ∀ i, @IsIntegral P.integers L _ _ (algOL P.integers) (B i))
    (hzint : @IsIntegral P.integers L _ _ (algOL P.integers) z)
    (hd : ¬ 0 < P.ord (Algebra.traceMatrix K B).det) (i : Fin n) :
    0 ≤ P.ord (B.repr z i) := by
  set O := P.integers with hO
  have hd0 : (Algebra.traceMatrix K B).det ≠ 0 :=
    isUnit_iff_ne_zero.1 (Algebra.discr_isUnit_of_basis K B)
  have hGm : ∀ i j, Algebra.traceMatrix K B i j ∈ O.toSubring := by
    intro i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    exact trace_mem_of_integral O _ (by
      letI := algOL (L := L) O
      exact (hBint i).mul (hBint j))
  have hτ : ∀ j, Algebra.trace K L (z * B j) ∈ O.toSubring := by
    intro j
    exact trace_mem_of_integral O _ (by
      letI := algOL (L := L) O
      exact hzint.mul (hBint j))
  have hmem : (Algebra.traceMatrix K B).det * B.repr z i ∈ O.toSubring := by
    rw [cramer_trace B z i]
    exact Subring.sum_mem _ fun j _ =>
      Subring.mul_mem _ (adj_mem_subring _ hGm i j) (hτ j)
  have hmem' : 0 ≤ P.ord ((Algebra.traceMatrix K B).det * B.repr z i) :=
    (P.mem_integers_iff_ord_nonneg).1 hmem
  by_cases hb : B.repr z i = 0
  · rw [hb, Place.ord_zero]
  · rw [P.ord_mul hd0 hb] at hmem'
    omega

end Good

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (g : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion g, f a ≤ ∑ i ∈ s, ∑ a ∈ g i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have := Finset.sum_union_inter (s₁ := g i) (s₂ := s.biUnion g) (f := f)
    have h2 : 0 ≤ ∑ a ∈ g i ∩ s.biUnion g, f a := Finset.sum_nonneg fun a _ => hf a
    linarith

theorem sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

section IntegralAt

variable {K}

set_option maxHeartbeats 1600000 in
theorem integral_okSAdj [FiniteDimensional (RatFunc Fq) K] (S : Finset (ValuationSubring K)) {t : ℕ}
    (wv : Fin t → Kb) (hint : ∀ l, IsIntegral K (wv l)) (P : Place Fq K)
    (hPS : P.integers ∉ S)
    (hbad : ∀ l k, 0 ≤ P.ord ((minpoly K (wv l)).coeff k))
    (y : Kb) (hy : y ∈ okSAdj K S wv) :
    ∃ hyL : y ∈ IntermediateField.adjoin K (Set.range wv),
      @IsIntegral P.integers (IntermediateField.adjoin K (Set.range wv)) _ _ (algOL P.integers)
        ⟨y, hyL⟩ := by
  set L := IntermediateField.adjoin K (Set.range wv) with hL
  letI := algOL (L := L) P.integers
  unfold okSAdj at hy
  refine Subring.closure_induction (p := fun y _ => ∃ hyL : y ∈ L, IsIntegral P.integers (⟨y, hyL⟩ : L))
    ?_ ?_ ?_ ?_ ?_ ?_ hy
  · rintro x (⟨hxK, hpoles⟩ | ⟨l, rfl⟩)
    · have hxL : x ∈ L := L.algebraMap_mem (⟨x, hxK⟩ : K)
      refine ⟨hxL, ?_⟩
      have hO : (⟨x, hxK⟩ : K) ∈ P.integers :=
        hpoles P.integers P.integers_ne_top hPS
      have : (⟨x, hxL⟩ : L) = algebraMap P.integers L ⟨⟨x, hxK⟩, hO⟩ := rfl
      rw [this]
      exact isIntegral_algebraMap
    · have hxL : wv l ∈ L := IntermediateField.subset_adjoin K _ ⟨l, rfl⟩
      refine ⟨hxL, ?_⟩
      have hmin : minpoly K (⟨wv l, hxL⟩ : L) = minpoly K (wv l) :=
        (minpoly.algebraMap_eq (A := K) (algebraMap L Kb).injective (⟨wv l, hxL⟩ : L)).symm
      have hint' : IsIntegral K (⟨wv l, hxL⟩ : L) := by
        exact (isIntegral_algebraMap_iff (A := L) (B := Kb) (x := (⟨wv l, hxL⟩ : L))).1 (hint l)
      refine isIntegral_of_minpoly_coeff P.integers _ hint' fun k => ?_
      rw [hmin]
      exact (P.mem_integers_iff_ord_nonneg).2 (hbad l k)
  · exact ⟨L.zero_mem, isIntegral_zero⟩
  · exact ⟨L.one_mem, isIntegral_one⟩
  · rintro x y _ _ ⟨hx, ix⟩ ⟨hy, iy⟩
    exact ⟨L.add_mem hx hy, ix.add iy⟩
  · rintro x _ ⟨hx, ix⟩
    exact ⟨L.neg_mem hx, ix.neg⟩
  · rintro x y _ _ ⟨hx, ix⟩ ⟨hy, iy⟩
    exact ⟨L.mul_mem hx hy, ix.mul iy⟩

end IntegralAt

section Aux

theorem mono_eq_multiset {t : ℕ} {F : Type*} [Field F] (wv : Fin t → F) (e : Fin t → ℕ) :
    ∃ s : Multiset (Fin t), Multiset.card s = ∑ l, e l ∧ (s.map wv).prod = mono wv e := by
  refine ⟨Finset.univ.val.bind (fun l => Multiset.replicate (e l) l), ?_, ?_⟩
  · rw [Multiset.card_bind]; simp [Fin.sum_univ_def, List.sum_ofFn]
  · rw [Multiset.map_bind, Multiset.prod_bind]
    simp [mono, Multiset.map_replicate, Multiset.prod_replicate, Fin.prod_univ_def, List.prod_ofFn]

theorem h_mono_le {t : ℕ} (wv : Fin t → Kb) (e : Fin t → ℕ) (D0 : ℕ) (he : ∀ l, e l ≤ D0) :
    ratFuncAbsLogHeight Fq Kb (mono wv e) ≤ D0 * ∑ l, ratFuncAbsLogHeight Fq Kb (wv l) := by
  unfold mono
  refine (absLogHeight_prod_le _ _ _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [absLogHeight_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he l)
    (absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _)

end Aux

end

end ZilberPinkCurves.HasseVar
