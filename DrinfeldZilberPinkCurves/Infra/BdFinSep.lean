module

public import DrinfeldZilberPinkCurves.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option linter.style.haveILetI false

/-!
# The field `K^{p^{-e}}` (reduction to separable extensions in `thm:bdfin`)

For a finite extension `K` of `k = 𝔽_q(T)` inside `k̄` and `e ≥ 0`, the field
`K' = {c : c^{p^e} ∈ K}` is again a finite extension of `k`, contains `K`, and every `x` with
`[K(x) : K] ≤ p^e` generates a separable extension `K'(x)/K'` of degree `≤ [K(x) : K]`.
Used for the first sentence of the proof of `thm:bdfin` (manuscript l. 474).
-/

universe v w

namespace ZilberPinkCurves.BdFinSep

open Polynomial ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (p : ℕ) [Fact p.Prime] [CharP Kb p]

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem expChar : ExpChar Kb p := ExpChar.prime Fact.out

attribute [local instance] expChar

/-- `K^{p^{-e}} = {c ∈ k̄ : c^{p^e} ∈ K}`. -/
def frobPre (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) :
    IntermediateField (RatFunc Fq) Kb :=
  (K.toSubfield.comap (iterateFrobenius Kb p e)).toIntermediateField fun r => by
    show iterateFrobenius Kb p e (algebraMap (RatFunc Fq) Kb r) ∈ K
    rw [iterateFrobenius_def, ← map_pow]
    exact K.algebraMap_mem _

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem mem_frobPre {e : ℕ} {K : IntermediateField (RatFunc Fq) Kb} {c : Kb} :
    c ∈ frobPre p e K ↔ c ^ p ^ e ∈ K := by
  show iterateFrobenius Kb p e c ∈ K ↔ _
  rw [iterateFrobenius_def]

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem le_frobPre (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) : K ≤ frobPre p e K :=
  fun _c hc => (mem_frobPre p).2 (pow_mem hc _)

omit [Fintype Fq] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem frob_injective (e : ℕ) : Function.Injective (iterateFrobenius Kb p e) :=
  (iterateFrobenius Kb p e).injective

omit [Fintype Fq] [Fact p.Prime] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
include Kb in
/-- `𝔽_q` has characteristic `p` as well. -/
theorem charP_Fq : CharP Fq p := by
  have hinj : Function.Injective ((algebraMap (RatFunc Fq) Kb).comp
      (algebraMap Fq (RatFunc Fq))) := by
    rw [RingHom.coe_comp]
    exact (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  haveI := ringChar.charP Fq
  haveI := charP_of_injective_ringHom hinj (ringChar Fq)
  have := CharP.eq Kb (ringChar.charP Kb) ‹CharP Kb (ringChar Fq)›
  have h2 := CharP.eq Kb (ringChar.charP Kb) ‹CharP Kb p›
  rw [← h2, this]
  exact ringChar.charP Fq

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
include Kb in
/-- Every element of `𝔽_q` has a `p^e`-th root in `𝔽_q`. -/
theorem Fq_root (e : ℕ) (c : Fq) : ∃ d : Fq, d ^ p ^ e = c := by
  haveI := charP_Fq (Fq := Fq) (Kb := Kb) p
  haveI : ExpChar Fq p := ExpChar.prime Fact.out
  have hsurj : Function.Surjective (iterateFrobenius Fq p e) :=
    Finite.injective_iff_surjective.1 (iterateFrobenius Fq p e).injective
  obtain ⟨d, hd⟩ := hsurj c
  exact ⟨d, by rw [← iterateFrobenius_def]; exact hd⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- For `u^{p^e} = T`, every polynomial `g(T)` has a `p^e`-th root in `k(u)`. -/
theorem poly_root (e : ℕ) (u : Kb) (hu : u ^ p ^ e = algebraMap (RatFunc Fq) Kb RatFunc.X)
    (g : Polynomial Fq) : ∃ r ∈ IntermediateField.adjoin (RatFunc Fq) {u},
      r ^ p ^ e = algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) g) := by
  induction g using Polynomial.induction_on with
  | C c =>
    obtain ⟨d, hd⟩ := Fq_root (Kb := Kb) p e c
    refine ⟨algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) (C d)),
      IntermediateField.algebraMap_mem _ _, ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, hd]
  | add f g hf hg =>
    obtain ⟨r, hr, hr'⟩ := hf
    obtain ⟨s, hs, hs'⟩ := hg
    exact ⟨r + s, add_mem hr hs, by rw [add_pow_char_pow, hr', hs', map_add, map_add]⟩
  | monomial n c ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    refine ⟨r * u, mul_mem hr (IntermediateField.subset_adjoin _ _ rfl), ?_⟩
    rw [mul_pow, hr', hu, pow_succ, ← mul_assoc, map_mul (algebraMap (Polynomial Fq) (RatFunc Fq))
      (C c * X ^ n) X, map_mul (algebraMap (RatFunc Fq) Kb), RatFunc.algebraMap_X]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- For `u^{p^e} = T`, every element of `k` has a `p^e`-th root in `k(u)`. -/
theorem ratFunc_root (e : ℕ) (u : Kb) (hu : u ^ p ^ e = algebraMap (RatFunc Fq) Kb RatFunc.X)
    (a : RatFunc Fq) : ∃ r ∈ IntermediateField.adjoin (RatFunc Fq) {u},
      r ^ p ^ e = algebraMap (RatFunc Fq) Kb a := by
  obtain ⟨r, hr, hr'⟩ := poly_root p e u hu a.num
  obtain ⟨s, hs, hs'⟩ := poly_root p e u hu a.denom
  refine ⟨r / s, div_mem hr hs, ?_⟩
  rw [div_pow, hr', hs', ← map_div₀, RatFunc.num_div_denom]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Elements of `K^{p^{-e}}` lie in `k(u, β_1, …, β_d)` with `u^{p^e} = T` and `β_i^{p^e} = b_i` for
a `k`-basis `(b_i)` of `K`. -/
theorem frobPre_le_adjoin (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) {d : ℕ}
    (b : Module.Basis (Fin d) (RatFunc Fq) K) (β : Fin d → Kb) (hβ : ∀ i, β i ^ p ^ e = b i)
    (u : Kb) (hu : u ^ p ^ e = algebraMap (RatFunc Fq) Kb RatFunc.X) :
    frobPre p e K ≤ IntermediateField.adjoin (RatFunc Fq) (insert u (Set.range β)) := by
  intro c hc
  rw [mem_frobPre] at hc
  set L := IntermediateField.adjoin (RatFunc Fq) (insert u (Set.range β))
  have hkL : IntermediateField.adjoin (RatFunc Fq) {u} ≤ L :=
    IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hroot : ∀ i, ∃ r ∈ L, r ^ p ^ e = algebraMap (RatFunc Fq) Kb (b.repr ⟨_, hc⟩ i) := by
    intro i
    obtain ⟨r, hr, hr'⟩ := ratFunc_root p e u hu (b.repr ⟨_, hc⟩ i)
    exact ⟨r, hkL hr, hr'⟩
  choose r hr hr' using hroot
  have hsum : c ^ p ^ e = ∑ i, algebraMap (RatFunc Fq) Kb (b.repr ⟨_, hc⟩ i) * (b i : Kb) := by
    have h := congrArg (fun y : K => (y : Kb)) (b.sum_repr ⟨_, hc⟩)
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at h
    exact h.symm
  have hc' : c = ∑ i, r i * β i := by
    apply frob_injective p e
    rw [iterateFrobenius_def, iterateFrobenius_def, sum_pow_char_pow, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, hr', hβ]
  rw [hc']
  exact sum_mem fun i _ => mul_mem (hr i) (IntermediateField.subset_adjoin _ _
    (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- `K^{p^{-e}}` is a finite extension of `k`. -/
theorem frobPre_finiteDimensional (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K] : FiniteDimensional (RatFunc Fq) (frobPre p e K) := by
  have hpe : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let b := Module.finBasis (RatFunc Fq) K
  choose β hβ using fun i => IsAlgClosed.exists_pow_nat_eq ((b i : K) : Kb) hpe
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc Fq) Kb RatFunc.X) hpe
  have hle := frobPre_le_adjoin p e K b β hβ u hu
  haveI : Finite (insert u (Set.range β) : Set Kb) :=
    ((Set.finite_range β).insert u).to_subtype
  haveI : FiniteDimensional (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq) (insert u (Set.range β))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

omit [Fintype Fq] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The ring map `K → K^{p^{-e}}`, `a ↦ a^{p^{-e}}`. -/
theorem exists_root_hom (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) :
    ∃ ψ : K →+* frobPre p e K, ∀ a : K, ((ψ a : frobPre p e K) : Kb) ^ p ^ e = a := by
  let E := RingEquiv.restrict (iterateFrobeniusEquiv Kb p e) (frobPre p e K) K
    (fun x => by rw [iterateFrobeniusEquiv_def]; exact mem_frobPre p)
  refine ⟨E.symm.toRingHom, fun a => ?_⟩
  have h := (iterateFrobeniusEquiv Kb p e).apply_symm_apply (a : Kb)
  rw [iterateFrobeniusEquiv_def] at h
  simpa [E] using h

omit [Fintype Fq] [IsAlgClosed Kb] in
/-- If `[K(c) : K] ≤ p^e`, then `c^{p^e}` is separable over `K`. -/
theorem isSeparable_pow_of_deg (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) (c : Kb)
    (hdeg : (minpoly K c).natDegree ≤ p ^ e) : IsSeparable K (c ^ p ^ e) := by
  have hp : p.Prime := Fact.out
  haveI : CharP K p := (Algebra.charP_iff K Kb p).2 inferInstance
  have hint : IsIntegral K c :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) c).tower_top K).isIntegral
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible p (minpoly.irreducible hint) hp.ne_zero
  have hdegf : (minpoly K c).natDegree = g.natDegree * p ^ n := by
    rw [← hgf, natDegree_expand]
  have hpos := minpoly.natDegree_pos hint
  have hg1 : 1 ≤ g.natDegree := by
    rcases Nat.eq_zero_or_pos g.natDegree with h | h
    · rw [h, zero_mul] at hdegf; omega
    · exact h
  have hne : p ^ n ≤ p ^ e := by
    calc p ^ n ≤ g.natDegree * p ^ n := Nat.le_mul_of_pos_left _ hg1
      _ ≤ p ^ e := hdegf ▸ hdeg
  have hne' : n ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).1 hne
  have h0 : aeval (c ^ p ^ n) g = 0 := by
    rw [← expand_aeval, hgf, minpoly.aeval]
  have hsep : IsSeparable K (c ^ p ^ n) := hg.of_dvd (minpoly.dvd K _ h0)
  have : c ^ p ^ e = (c ^ p ^ n) ^ p ^ (e - n) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hne']
  rw [this, ← mem_separableClosure_iff] at *
  exact pow_mem hsep _

omit [Fintype Fq] in
/-- If `[K(c) : K] ≤ p^e`, then `c` is separable over `K^{p^{-e}}`. -/
theorem isSeparable_frobPre (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) (c : Kb)
    (hdeg : (minpoly K c).natDegree ≤ p ^ e) : IsSeparable (frobPre p e K) c := by
  have hz := isSeparable_pow_of_deg p e K c hdeg
  obtain ⟨ψ, hψ⟩ := exists_root_hom p e K
  set h := minpoly K (c ^ p ^ e)
  have h0 : aeval c (h.map ψ) = 0 := by
    apply frob_injective p e
    rw [map_zero, aeval_def, hom_eval₂, eval₂_map]
    have hcomp : ((iterateFrobenius Kb p e).comp (algebraMap (frobPre p e K) Kb)).comp ψ =
        algebraMap K Kb := by
      ext a
      simp only [RingHom.comp_apply, iterateFrobenius_def]
      exact hψ a
    rw [hcomp, iterateFrobenius_def, ← aeval_def]
    exact minpoly.aeval K _
  exact (Polynomial.Separable.map hz).of_dvd (minpoly.dvd _ c h0)

omit [Fintype Fq] in
/-- **Reduction to separable extensions.** If `[K(x) : K] ≤ p^e`, then `K^{p^{-e}}(x)` is
separable over `K^{p^{-e}}` (for `x` with finitely many coordinates). -/
theorem isSeparable_adjoin_frobPre (e : ℕ) (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*}
    [Finite σ] (x : σ → Kb) (hx : fullDeg K x ≤ p ^ e) :
    Algebra.IsSeparable (frobPre p e K) (IntermediateField.adjoin (frobPre p e K) (Set.range x)) := by
  rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro _ ⟨i, rfl⟩
  apply isSeparable_frobPre
  have hint : ∀ y : Kb, IsIntegral K y := fun y =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) y).tower_top K).isIntegral
  haveI : Finite (Set.range x) := Set.finite_range x |>.to_subtype
  haveI : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => hint y
  rw [← IntermediateField.adjoin.finrank (hint (x i))]
  refine le_trans (IntermediateField.finrank_le_of_le_right ?_) hx
  exact IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

omit [Fintype Fq] [IsAlgClosed Kb] in
/-- `[K'(x) : K'] ≤ [K(x) : K]` for `K ≤ K'`. -/
theorem fullDeg_mono {K K' : IntermediateField (RatFunc Fq) Kb} (h : K ≤ K') {σ : Type*}
    [Finite σ] (x : σ → Kb) : fullDeg K' x ≤ fullDeg K x := by
  have hint : ∀ y : Kb, IsIntegral K y := fun y =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) y).tower_top K).isIntegral
  haveI : Finite (Set.range x) := Set.finite_range x |>.to_subtype
  obtain ⟨L, hL⟩ : ∃ L, L = IntermediateField.adjoin K (Set.range x) := ⟨_, rfl⟩
  haveI : FiniteDimensional K L := hL ▸
    IntermediateField.finiteDimensional_adjoin fun y _ => hint y
  have hfd : fullDeg K x = Module.finrank K L := by rw [hL]; rfl
  rw [hfd]
  letI : Algebra K K' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K K' Kb := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : Module.rank K' (IntermediateField.adjoin K' (L : Set Kb)) ≤ Module.rank K L :=
    IntermediateField.adjoin_rank_le_of_isAlgebraic K' L (Or.inr inferInstance)
  haveI : Module.Free K L := Module.Free.of_divisionRing K L
  haveI : Module.Free K' (IntermediateField.adjoin K' (L : Set Kb)) :=
    Module.Free.of_divisionRing _ _
  have hLfin : Module.rank K L < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.2 inferInstance
  haveI : FiniteDimensional K' (IntermediateField.adjoin K' (L : Set Kb)) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt h1 hLfin)
  have h2 : IntermediateField.adjoin K' (Set.range x) ≤ IntermediateField.adjoin K' (L : Set Kb) :=
    IntermediateField.adjoin.mono _ _ _ (hL ▸ IntermediateField.subset_adjoin K (Set.range x))
  have h3 : Module.finrank K' (IntermediateField.adjoin K' (L : Set Kb)) ≤ Module.finrank K L :=
    Cardinal.toNat_le_toNat h1 hLfin
  exact le_trans (IntermediateField.finrank_le_of_le_right h2) h3

end

end ZilberPinkCurves.BdFinSep
