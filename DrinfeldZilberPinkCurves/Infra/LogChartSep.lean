module

public import Mathlib.FieldTheory.SeparablyGenerated

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# A separating transcendence basis among given generators

Over a perfect field `k`, a field `K = k(c_1, …, c_N)` has a separating transcendence basis
contained in `{c_1, …, c_N}`. This is Mathlib's proof of
`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType` (Stacks 030W),
run with the candidate bases restricted to subsets of the generators: a candidate maximizing the
separable closure of `k(t)` contains every generator in that closure, by the exchange lemma
`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'`.
-/

namespace ZilberPinkCurves.LogChart

open IntermediateField

set_option backward.isDefEq.respectTransparency.types false in
/-- **Separating transcendence basis among generators.** -/
theorem exists_sep_basis_subset {k K : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k]
    {N : ℕ} (c : Fin N → K) (hc : IntermediateField.adjoin k (Set.range c) = ⊤) :
    ∃ t : Finset K, (t : Set K) ⊆ Set.range c ∧ IsTranscendenceBasis k ((↑) : t → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (t : Set K)) K := by
  classical
  set T : Finset K := Finset.univ.image c with hTdef
  have hT : (T : Set K) = Set.range c := by simp [T]
  set S : Set (Finset K) := {t | t ⊆ T ∧ IsTranscendenceBasis k ((↑) : t → K)} with hSdef
  have hSfin : S.Finite :=
    T.powerset.finite_toSet.subset fun t ht => Finset.mem_powerset.mpr ht.1
  have hSne : S.Nonempty := by
    have : Algebra.IsAlgebraic (Algebra.adjoin k (T : Set K)) K := by
      rw [← isAlgebraic_adjoin_iff_top, hT, hc, Algebra.isAlgebraic_iff_isIntegral]
      exact Algebra.isIntegral_of_surjective topEquiv.surjective
    obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (T : Set K)
    lift t to Finset K using T.finite_toSet.subset hts
    exact ⟨t, by exact_mod_cast hts, ht⟩
  obtain ⟨s, hsS, hsmax⟩ := hSfin.exists_maximalFor
    (fun t : Finset K => (separableClosure (adjoin k (t : Set K)) K).restrictScalars k) S hSne
  have hs := hsS.2
  refine ⟨s, by rw [← hT]; exact_mod_cast hsS.1, hs, ?_⟩
  have halg : Algebra.IsAlgebraic (adjoin k (s : Set K)) K := by
    convert! hs.isAlgebraic_field <;> simp
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · have : CharZero (adjoin k (s : Set K)) :=
      charZero_of_injective_algebraMap (algebraMap k _).injective
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : ExpChar k p := .prime hp.out
  have : CharP K p := .of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  have H : ∀ s : Finset K,
      LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K) := by
    intro s hs
    apply hs.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius K p).toAddMonoidHom <;>
      simp [frobenius, Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow]
  have hmem : ∀ j, c j ∈ (separableClosure (adjoin k (s : Set K)) K).restrictScalars k := by
    intro j
    by_contra hn
    set n := c j
    have hns : n ∉ s := fun h => hn (le_restrictScalars_separableClosure _ (subset_adjoin _ _ h))
    obtain ⟨i, hi₁, hi₂⟩ := exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
      p hp.out (a := id) H (s : Set K) n hs hns
    rw [Set.image_id] at hi₂
    set t' : Finset K := (insert n s).erase i with ht'
    have ht'c : (t' : Set K) = insert n (s : Set K) \ {i} := by simp [t']
    have ht'S : t' ∈ S := by
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_erase, Finset.mem_insert] at hx
        rcases hx.2 with rfl | hx'
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        · exact hsS.1 hx'
      · have h1 : IsTranscendenceBasis k ((↑) : ↥(t' : Set K) → K) := by
          rw [ht'c]; exact hi₁
        exact h1
    have hle : (separableClosure (adjoin k (s : Set K)) K).restrictScalars k ≤
        (separableClosure (adjoin k (t' : Set K)) K).restrictScalars k := by
      rw [separableClosure_le_separableClosure_iff, adjoin_le_iff]
      intro x hx
      obtain rfl | ne := eq_or_ne x i
      · rw [ht'c]; exact hi₂
      · exact le_restrictScalars_separableClosure _
          (subset_adjoin _ _ (by rw [ht'c]; exact ⟨.inr hx, ne⟩))
    have hnmem : n ∈ (separableClosure (adjoin k (t' : Set K)) K).restrictScalars k := by
      obtain rfl | ne := eq_or_ne n i
      · rw [ht'c]; exact hi₂
      · exact le_restrictScalars_separableClosure _
          (subset_adjoin _ _ (by rw [ht'c]; exact ⟨.inl rfl, ne⟩))
    exact hn (hsmax ht'S hle hnmem)
  rw [← separableClosure.eq_top_iff, ← (restrictScalars_injective k).eq_iff,
    restrictScalars_top, eq_top_iff, ← hc, adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact hmem j

end ZilberPinkCurves.LogChart
